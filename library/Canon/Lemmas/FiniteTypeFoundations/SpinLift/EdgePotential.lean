/-
Potentials at points on the faces and edges of the decomposition.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Stars
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.EdgeCycle

/-!
# Potentials at faces and edges

Weights of the faces are flat if the two weights of a face are inverse and their product around
every edge is one. Flat weights have a potential at every point whose chain has at least two
cells: the tetrahedra there are the one, the two, or the cycle around the edge.

## Main results

* `FiniteTypeFoundations.SpinLift.IsFlat.exists_potential_starAt`
-/

noncomputable section

open Filter Topology Set
open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites

namespace FiniteTypeFoundations.SpinLift

variable {ι : Type*} {S : Sites ι} (C : S.Centres) {G : Type*} [Group G]

/-- The product of some weights around an edge. -/
def loopProd (u : S.Tetrahedron → Fin 4 → G) (k l : Fin 4) (T : S.Tetrahedron) : ℕ → G
  | 0 => 1
  | r + 1 => u (edgeMid C k l T r) l * u (edgePoint C k l T r) k * loopProd u k l T r

/-- Weights that are inverse at the two sides of a face and have trivial product around each
edge. -/
structure IsFlat (u : S.Tetrahedron → Fin 4 → G) : Prop where
  inv : ∀ T k, u (Tetrahedron.neighbour C T k) k * u T k = 1
  loop : ∀ k l, k < l → ∀ T : S.Tetrahedron, T.orientation C = 1 → ∀ m, 0 < m →
    edgePoint C k l T m = T → (∀ r, 0 < r → r < m → edgePoint C k l T r ≠ T) →
      loopProd C u k l T m = 1

/-- A tetrahedron at a chain has its cells at the same vertices. -/
theorem vertex_eq_of_subset {σ : Finset (Finset ι)} {T T' : S.Tetrahedron} (h' : σ ⊆ T'.cells)
    {i : Fin 4} (hi : T.vertex i ∈ σ) (C : S.Centres) : T'.vertex i = T.vertex i := by
  obtain ⟨j, hj⟩ := T'.mem_cells.1 (h' hi)
  have e := T'.finrank_cellSpace C j
  rw [hj, T.finrank_cellSpace C i] at e
  obtain rfl : i = j := Fin.ext (by omega)
  exact hj

/-- An orientation is plus or minus one. -/
theorem orientation_eq_or (T : S.Tetrahedron) :
    T.orientation C = 1 ∨ T.orientation C = -1 := by
  have h := T.orientation_ne_zero C
  unfold Tetrahedron.orientation at h ⊢
  rcases SignType.trichotomy (SignType.sign (T.volume C)) with e | e | e <;> rw [e] at h ⊢
  · exact Or.inr rfl
  · exact absurd rfl h
  · exact Or.inl rfl

/-- The double step around an edge is injective. -/
theorem edgeStep_injective (k l : Fin 4) : Function.Injective (edgeStep (S := S) C k l) := by
  intro T T' h
  have h1 := congrArg (Tetrahedron.neighbour C · l) h
  simp only [edgeStep, Tetrahedron.neighbour_neighbour] at h1
  have h2 := congrArg (Tetrahedron.neighbour C · k) h1
  simpa only [Tetrahedron.neighbour_neighbour] using h2

/-- The steps inside the tetrahedra at a chain are at the vertices outside it. -/
theorem neighbour_mem_iff {σ : Finset (Finset ι)} {T₀ T : S.Tetrahedron} (h₀ : σ ⊆ T₀.cells)
    (h : σ ⊆ T.cells) (k : Fin 4) :
    σ ⊆ (Tetrahedron.neighbour C T k).cells ↔ T₀.vertex k ∉ σ := by
  constructor
  · intro h' hk
    refine Tetrahedron.neighbour_ne C T k (Sites.Flag.ext (funext fun j => ?_))
    rcases eq_or_ne j k with rfl | hj
    · rw [vertex_eq_of_subset h' hk C, vertex_eq_of_subset h hk C]
    · exact Tetrahedron.neighbour_vertex C T hj
  · intro hk A hA
    obtain ⟨i, rfl⟩ := T₀.mem_cells.1 (h₀ hA)
    rw [← vertex_eq_of_subset h hA C, ← Tetrahedron.neighbour_vertex C T
      (show i ≠ k from fun e => hk (e ▸ hA))]
    exact (Tetrahedron.neighbour C T k).vertex_mem_cells i

variable {C} {u : S.Tetrahedron → Fin 4 → G} (hu : IsFlat C u)
include hu

/-- A cycle of double steps carries a potential. -/
theorem IsFlat.exists_potential_edge {k l : Fin 4} (hkl : k < l) {σ : Finset (Finset ι)}
    {T₀ : S.Tetrahedron} (h₀ : σ ⊆ T₀.cells) (hM : ∀ i, T₀.vertex i ∉ σ ↔ i = k ∨ i = l)
    (hor : T₀.orientation C = 1) (hfin : {T : S.Tetrahedron | σ ⊆ T.cells}.Finite)
    (hconn : IsStepConnected (Tetrahedron.neighbour C) {T : S.Tetrahedron | σ ⊆ T.cells}) :
    ∃ p, IsPotentialOn (Tetrahedron.neighbour C) u {T : S.Tetrahedron | σ ⊆ T.cells} p := by
  classical
  set St := {T : S.Tetrahedron | σ ⊆ T.cells}
  set P := edgePoint C k l T₀ with hP
  set Q := edgeMid C k l T₀ with hQ
  have hstep : ∀ T ∈ St, ∀ j, j = k ∨ j = l → Tetrahedron.neighbour C T j ∈ St := fun T hT j hj =>
    (neighbour_mem_iff C h₀ hT j).2 ((hM j).2 hj)
  have hmem : ∀ r, P r ∈ St ∧ Q r ∈ St := by
    intro r
    induction r with
    | zero => exact ⟨h₀, hstep _ h₀ k (Or.inl rfl)⟩
    | succ r ih =>
      have h : P (r + 1) ∈ St := by
        rw [hP, edgePoint_succ]
        exact hstep _ ih.2 l (Or.inr rfl)
      exact ⟨h, hstep _ h k (Or.inl rfl)⟩
  have hex : ∃ m, 0 < m ∧ P m = T₀ := by
    obtain ⟨a, -, b, -, hab, e⟩ := infinite_univ.exists_lt_map_eq_of_mapsTo
      (fun r (_ : r ∈ (univ : Set ℕ)) => (hmem r).1) hfin
    refine ⟨b - a, by omega, (edgeStep_injective C k l).iterate a ?_⟩
    show _ = P a
    rw [e, hP, edgePoint, edgePoint, ← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
  obtain ⟨hm0, hm⟩ := Nat.find_spec hex
  set m := Nat.find hex
  have hmin : ∀ r, 0 < r → r < m → P r ≠ T₀ := fun r h1 h2 e =>
    Nat.find_min hex h2 ⟨h1, e⟩
  have hL := hu.loop k l hkl T₀ hor m hm0 hm hmin
  set L := loopProd C u k l T₀
  have hinj : ∀ r, r < m → ∀ s, s < m → P r = P s → r = s := by
    suffices H : ∀ r s, r ≤ s → s < m → P r = P s → r = s by
      intro r hr s hs e
      rcases le_total r s with h | h
      exacts [H r s h hs e, (H s r h hr e.symm).symm]
    intro r s hrs hs e
    by_contra hne
    refine hmin (s - r) (by omega) (by omega) ((edgeStep_injective C k l).iterate r ?_)
    rw [hP, edgePoint, ← Function.iterate_add_apply, Nat.add_sub_cancel' hrs]
    exact e.symm
  have hsep : ∀ r s, P r ≠ Q s := fun r s e => by
    have h1 := (orientation_edgePoint C (k := k) (l := l) hor r).1
    have h2 := (orientation_edgePoint C (k := k) (l := l) hor s).2
    rw [show edgeMid C k l T₀ s = P r from e.symm, h1] at h2
    exact absurd h2 (by decide)
  let p : S.Tetrahedron → G := fun T =>
    if h : ∃ r < m, P r = T then L h.choose
    else if h : ∃ r < m, Q r = T then u (P h.choose) k * L h.choose else 1
  have hpP : ∀ r, r ≤ m → p (P r) = L r := by
    have H : ∀ r, r < m → p (P r) = L r := fun r hr => by
      have h : ∃ s < m, P s = P r := ⟨r, hr, rfl⟩
      simp only [p, dif_pos h]
      rw [hinj _ h.choose_spec.1 r hr h.choose_spec.2]
    intro r hr
    rcases hr.lt_or_eq with h | rfl
    · exact H r h
    · rw [hm, show L m = 1 from hL]
      exact H 0 hm0
  have hpQ : ∀ r, r < m → p (Q r) = u (P r) k * L r := fun r hr => by
    have hn : ¬∃ s < m, P s = Q r := fun ⟨s, _, e⟩ => hsep s r e
    have h : ∃ s < m, Q s = Q r := ⟨r, hr, rfl⟩
    simp only [p, dif_neg hn, dif_pos h]
    have e := congrArg (Tetrahedron.neighbour C · k) h.choose_spec.2
    simp only [hQ, edgeMid, Tetrahedron.neighbour_neighbour] at e
    rw [hinj _ h.choose_spec.1 r hr e]
  have hback : ∀ r, r < m → ∃ s < m, P r = P (s + 1) := fun r hr => by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hm0, hm]; rfl⟩
    · exact ⟨r - 1, by omega, by rw [Nat.sub_add_cancel h]⟩
  have hPk : ∀ r, Tetrahedron.neighbour C (P r) k = Q r := fun r => rfl
  have hQk : ∀ r, Tetrahedron.neighbour C (Q r) k = P r := fun r =>
    Tetrahedron.neighbour_neighbour C _ k
  have hQl : ∀ r, Tetrahedron.neighbour C (Q r) l = P (r + 1) := fun r =>
    (edgePoint_succ C k l T₀ r).symm
  have hPl : ∀ s, Tetrahedron.neighbour C (P (s + 1)) l = Q s := fun s => by
    rw [← hQl, Tetrahedron.neighbour_neighbour]
  have hcases : ∀ T ∈ St, ∃ r < m, T = P r ∨ T = Q r := by
    intro T hT
    suffices H : ∀ U, Relation.ReflTransGen
        (fun a b => b ∈ St ∧ ∃ j, Tetrahedron.neighbour C a j = b) T₀ U →
        U ∈ St ∧ ∃ r < m, U = P r ∨ U = Q r from (H T (hconn T₀ h₀ T hT)).2
    intro U h
    induction h with
    | refl => exact ⟨h₀, 0, hm0, Or.inl rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨hb, j, rfl⟩ := hab
      obtain ⟨ha, r, hr, hcase⟩ := ih
      refine ⟨hb, ?_⟩
      rcases (hM j).1 ((neighbour_mem_iff C h₀ ha j).1 hb) with rfl | rfl <;>
        rcases hcase with rfl | rfl
      · exact ⟨r, hr, Or.inr (hPk r)⟩
      · exact ⟨r, hr, Or.inl (hQk r)⟩
      · obtain ⟨s, hs, e⟩ := hback r hr
        exact ⟨s, hs, Or.inr (e ▸ hPl s)⟩
      · rcases (show r + 1 ≤ m from hr).lt_or_eq with h | h
        · exact ⟨r + 1, h, Or.inl (hQl r)⟩
        · exact ⟨0, hm0, Or.inl (by rw [hQl, h, hm]; rfl)⟩
  refine ⟨p, fun T hT j hj => ?_⟩
  obtain ⟨r, hr, hcase⟩ := hcases T hT
  rcases (hM j).1 ((neighbour_mem_iff C h₀ hT j).1 hj) with rfl | rfl <;>
    rcases hcase with rfl | rfl
  · rw [hPk, hpQ r hr, hpP r hr.le]
  · rw [hQk, hpQ r hr, hpP r hr.le, ← mul_assoc, show u (Q r) j * u (P r) j = 1 from hu.inv _ j,
      one_mul]
  · obtain ⟨s, hs, e⟩ := hback r hr
    rw [e, hPl, hpQ s hs, hpP (s + 1) hs]
    show u (P s) k * L s = u (P (s + 1)) j * (u (Q s) j * u (P s) k * L s)
    rw [← hQl, mul_assoc (u (Q s) j), ← mul_assoc (u (Tetrahedron.neighbour C (Q s) j) j), hu.inv,
      one_mul]
  · rw [hQl, hpP (r + 1) hr, hpQ r hr]
    exact mul_assoc _ _ _

/-- **Flat weights have potentials at faces and edges.** -/
theorem IsFlat.exists_potential_starAt {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {x : Space}
    (hr : C.IsRep σ w x) (hx : x ∈ future) (h2 : 2 ≤ σ.card) :
    ∃ p, IsPotentialOn (Tetrahedron.neighbour C) u (starAt C x) p := by
  classical
  obtain ⟨T, hT⟩ := starAt_nonempty C hx
  have hfin := finite_starAt C hx
  have hconn := isStepConnected_starAt C hx
  rw [starAt_eq hr hx] at hfin hconn hT ⊢
  set M : Finset (Fin 4) := (Finset.univ.filter fun i => T.vertex i ∈ σ)ᶜ with hMdef
  have hcard : M.card + σ.card = 4 := by
    have hσ : σ = (Finset.univ.filter fun i => T.vertex i ∈ σ).image T.vertex := by
      ext A
      refine ⟨fun hA => ?_, fun hA => ?_⟩
      · obtain ⟨i, rfl⟩ := T.mem_cells.1 (hT hA)
        exact Finset.mem_image.2 ⟨i, by simpa using hA, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
        simpa using hi
    have hs := congrArg Finset.card hσ
    rw [Finset.card_image_of_injective _ T.strictMono_vertex.injective] at hs
    rw [hMdef, hs, Finset.card_compl_add_card, Fintype.card_fin]
  have hM : ∀ i, T.vertex i ∉ σ ↔ i ∈ M := fun i => by simp [hMdef]
  obtain h0 | h1 | h2' : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  · refine ⟨fun _ => 1, fun T' hT' j hj => ?_⟩
    have := (hM j).1 ((neighbour_mem_iff C hT hT' j).1 hj)
    simp [Finset.card_eq_zero.1 h0] at this
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    set T' := Tetrahedron.neighbour C T i
    have hne : T' ≠ T := Tetrahedron.neighbour_ne C T i
    have hnb : ∀ U ∈ {U : S.Tetrahedron | σ ⊆ U.cells}, ∀ j,
        σ ⊆ (Tetrahedron.neighbour C U j).cells → j = i := fun U hU j hj => by
      have := (hM j).1 ((neighbour_mem_iff C hT hU j).1 hj)
      rwa [hi, Finset.mem_singleton] at this
    have hcases : ∀ U, Relation.ReflTransGen (fun a b => b ∈ {U : S.Tetrahedron | σ ⊆ U.cells} ∧
        ∃ j, Tetrahedron.neighbour C a j = b) T U → σ ⊆ U.cells ∧ (U = T ∨ U = T') := by
      intro U h
      induction h with
      | refl => exact ⟨hT, Or.inl rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨hb, j, rfl⟩ := hab
        obtain ⟨ha, hcase⟩ := ih
        obtain rfl := hnb a ha j hb
        rcases hcase with rfl | rfl
        exacts [⟨hb, Or.inr rfl⟩, ⟨hb, Or.inl (Tetrahedron.neighbour_neighbour C T j)⟩]
    refine ⟨fun U => if U = T then 1 else u T i, fun U hU j hj => ?_⟩
    obtain rfl := hnb U hU j hj
    rcases (hcases U (hconn T hT U hU)).2 with rfl | rfl <;> dsimp only
    · rw [if_pos rfl, if_neg hne, mul_one]
    · rw [Tetrahedron.neighbour_neighbour, if_pos rfl, if_neg hne, hu.inv]
  · obtain ⟨a, b, hab, hMab⟩ := Finset.card_eq_two.1 h2'
    obtain ⟨k, l, hkl, hMkl⟩ : ∃ k l, k < l ∧ ∀ i, T.vertex i ∉ σ ↔ i = k ∨ i = l := by
      have h : ∀ i, T.vertex i ∉ σ ↔ i = a ∨ i = b := fun i => by rw [hM, hMab]; simp
      rcases hab.lt_or_gt with h' | h'
      exacts [⟨a, b, h', h⟩, ⟨b, a, h', fun i => (h i).trans or_comm⟩]
    obtain ⟨T₁, hT₁, hor⟩ : ∃ T₁ : S.Tetrahedron, σ ⊆ T₁.cells ∧ T₁.orientation C = 1 := by
      rcases orientation_eq_or C T with h | h
      · exact ⟨T, hT, h⟩
      · refine ⟨Tetrahedron.neighbour C T k,
          (neighbour_mem_iff C hT hT k).2 ((hMkl k).2 (Or.inl rfl)), ?_⟩
        rw [Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C T k)
          fun j hj => Tetrahedron.neighbour_vertex C T hj, h]
        rfl
    refine hu.exists_potential_edge hkl hT₁ (fun i => ?_) hor hfin hconn
    rw [← hMkl]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rwa [vertex_eq_of_subset hT h C]
    · rwa [vertex_eq_of_subset hT₁ h C]

end FiniteTypeFoundations.SpinLift

end
