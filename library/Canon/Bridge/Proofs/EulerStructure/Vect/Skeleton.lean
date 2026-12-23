/-
Fields on the skeleta of a triangulation.
-/
import Canon.Bridge.Proofs.EulerStructure.Vect.NullHomotopy
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.EulerStructure.Vect.FramedDisc
import Canon.Lemmas.EulerStructure.Vect.SingularField
import Canon.Lemmas.EulerStructure.Vect.Steps

/-!
# Fields on the skeleta

A field without zeros on the skeleta of dimension at most two can be stepped to a given one on
the vertices and the edges, and on the triangles in whose framed discs it has degree `0`.

## Main results

* `EulerVect.exists_simplexFrames`: frames along a simplex.
* `EulerVect.exists_step_edges`: the vertices and edges.
* `EulerVect.exists_step_triangles`: the triangles of degree `0`.
-/

open Set Metric Function Filter AbstractSimplicialComplex PoleDegree
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M] [Nonempty M] {T : TriangulationB M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
/-- Every simplex carries continuous frames. -/
theorem exists_simplexFrames (hι : IsImmersion E3 ι) (hT : T.IsOfClass 𝓘(ℝ, E3) 1)
    (hp : IsPure T) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ∃ A : M → E3 →L[ℝ] E3, (∀ x ∈ T.simplex s, Bijective (A x)) ∧
      ContinuousOn (fun x => ambient ι x ∘L A x) (T.simplex s) := by
  obtain ⟨v, hv, hvT, hsv⟩ := hp s hs
  have hm : MapsTo (fun x => cornerCoord v (coords T x)) (T.simplex s) (cornerSimplex v) :=
    fun x hx => ⟨_, carrier_subset_iff.1 ((mem_simplex_iff_carrier_subset.1 hx).trans hsv), rfl⟩
  refine ⟨fun x => simplexDeriv T v (cornerCoord v (coords T x)),
    fun x hx => bijective_simplexDeriv hT hv hvT (hm hx), ?_⟩
  refine (((continuousOn_ambient_simplexDeriv hι hT hv hvT).comp
    ((cornerCoord v).continuous.comp continuous_coords).continuousOn hm)).congr fun x hx => ?_
  have hxv := carrier_subset_iff.1 ((mem_simplex_iff_carrier_subset.1 hx).trans hsv)
  have e : simplexParam T v (cornerCoord v (coords T x)) = x := by
    rw [simplexParam, corner_cornerCoord hv hxv, extendMap_coords]
  simp only [comp_apply, e]

variable {Z : Set M} {σ : Finset (Fin T.numVertices)} {g v : M → E3}

omit [CompactSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M] [Nonempty M] [T2Space M] in
/-- Points off the root tetrahedron are off the zeros. -/
theorem disjoint_zeros (hZσ : ∀ z ∈ Z, carrier T z = σ) {S : Set M}
    (hS : ∀ x ∈ S, carrier T x ≠ σ) : Disjoint Z S :=
  disjoint_left.2 fun z hz hzS => hS z hzS (hZσ z hz)

/-- A step makes the field the given one at the vertices. -/
theorem exists_step_vertices (hι : IsImmersion E3 ι) (hZ : Z.Finite)
    (hZσ : ∀ z ∈ Z, carrier T z = σ) (hσ : 3 ≤ σ.card)
    (hg : Continuous fun x => ambient ι x (g x)) (hg0 : ∀ x ∉ Z, g x ≠ 0)
    (hv : Continuous fun x => ambient ι x (v x)) (hv0 : ∀ x, v x ≠ 0) :
    ∃ g', Step ι Z g g' ∧ EqOn g' v {x | (carrier T x).card ≤ 1} := by
  classical
  suffices ∀ Q : Finset (Fin T.numVertices), ∃ g', Step ι Z g g' ∧
      EqOn g' v {x | ∃ i ∈ Q, carrier T x = {i}} by
    obtain ⟨g', hs, he⟩ := this Finset.univ
    refine ⟨g', hs, fun x hx => he ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (le_antisymm hx (carrier_nonempty x).card_pos)
    exact ⟨i, Finset.mem_univ _, hi⟩
  intro Q
  induction Q using Finset.induction_on with
  | empty => exact ⟨g, .refl hg hg0, fun x ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)⟩
  | @insert i Q hiQ ih =>
    obtain ⟨g₁, hs₁, he₁⟩ := ih
    obtain ⟨x₀, hx₀⟩ := exists_carrier_eq (M := M) (T.singleton_mem i)
    have hAc : IsClosed {x | ∃ j ∈ Q, carrier T x = {j}} := by
      refine isClosed_setOf_carrier_mem (P := {s | ∃ j ∈ Q, s = {j}}) ?_
      rintro s ⟨j, hj, rfl⟩ t ht htne
      exact ⟨j, hj, (Finset.subset_singleton_iff.1 ht).resolve_left htne.ne_empty⟩
    have huniq : ∀ x, carrier T x = {i} → x = x₀ := fun x hx => by
      refine coords_injective (T := T) (funext fun j => ?_)
      have h : ∀ y, carrier T y = {i} → coords T y = Pi.single i 1 := fun y hy => by
        obtain ⟨hs, hz⟩ := carrier_subset_iff.1 hy.le
        funext k
        rcases eq_or_ne k i with rfl | hk
        · rw [Pi.single_eq_same, ← hs.2,
            Finset.sum_eq_single k (fun b _ hb => hz b (by simpa using hb)) (by simp)]
        · rw [Pi.single_eq_of_ne hk, hz k (by simpa using hk)]
      rw [h x hx, h x₀ hx₀]
    have hd : Disjoint Z ({x | ∃ j ∈ Q, carrier T x = {j}} ∪ {x₀}) := by
      refine disjoint_zeros hZσ fun x hx e => ?_
      have h1 : (carrier T x).card = 1 := by
        rcases hx with ⟨j, -, hj⟩ | rfl
        · rw [hj, Finset.card_singleton]
        · rw [hx₀, Finset.card_singleton]
      rw [e] at h1
      omega
    have hx₀Z : x₀ ∉ Z := fun h => disjoint_left.1 hd h (Or.inr rfl)
    have hpc : IsPathConnected ({(0 : E3)}ᶜ : Set E3) :=
      isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
    obtain ⟨γ, hγ⟩ := hpc.joinedIn (g₁ x₀) (hs₁.2.1 x₀ hx₀Z) (v x₀) (hv0 x₀)
    obtain ⟨g₂, hs₂, he₂⟩ := exists_step hι hZ.isClosed hAc (isClosed_singleton (x := x₀)) hd
      hs₁.1 hs₁.2.1 hv he₁ (fun t _ => γ.extend t)
      (((ambient ι x₀).continuous.comp (γ.continuous_extend.comp continuous_fst)).continuousOn.congr
        fun q hq => by rw [show q.2 = x₀ from hq.2]; rfl)
      (fun t ht x _ => by rw [Path.extend_apply _ ht]; exact hγ ⟨t, ht⟩)
      (fun x hx => by rw [show x = x₀ from hx]; exact γ.extend_zero)
      (fun x hx => by rw [show x = x₀ from hx]; exact γ.extend_one)
      fun t _ x ⟨⟨j, hj, hxj⟩, hx⟩ => by
        rw [show x = x₀ from hx, hx₀, Finset.singleton_inj] at hxj
        exact absurd (hxj ▸ hj) hiQ
    refine ⟨g₂, hs₁.trans hs₂, fun x ⟨j, hj, hxj⟩ => he₂ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Or.inr (huniq x hxj)
    · exact Or.inl ⟨j, hj, hxj⟩

/-- A step makes the field the given one on the vertices and edges. -/
theorem exists_step_edges (hι : IsImmersion E3 ι) (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hp : IsPure T)
    (hZ : Z.Finite) (hZσ : ∀ z ∈ Z, carrier T z = σ) (hσ : 3 ≤ σ.card)
    (hg : Continuous fun x => ambient ι x (g x)) (hg0 : ∀ x ∉ Z, g x ≠ 0)
    (hv : Continuous fun x => ambient ι x (v x)) (hv0 : ∀ x, v x ≠ 0) :
    ∃ g', Step ι Z g g' ∧ EqOn g' v {x | (carrier T x).card ≤ 2} := by
  classical
  obtain ⟨g₀, hs₀, he₀⟩ := exists_step_vertices hι hZ hZσ hσ hg hg0 hv hv0
  suffices ∀ Q : Finset (Finset (Fin T.numVertices)), (∀ e ∈ Q, e ∈ T.faces ∧ e.card = 2) →
      ∃ g', Step ι Z g g' ∧ EqOn g' v {x | (carrier T x).card ≤ 1 ∨ carrier T x ∈ Q} by
    obtain ⟨g', hs, he⟩ := this (Finset.univ.filter fun e => e ∈ T.faces ∧ e.card = 2)
      fun e he => (Finset.mem_filter.1 he).2
    refine ⟨g', hs, fun x hx => he ?_⟩
    rcases Nat.lt_or_ge (carrier T x).card 2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, carrier_mem_faces x, le_antisymm hx h⟩)
  intro Q hQ
  induction Q using Finset.induction_on with
  | empty => exact ⟨g₀, hs₀, fun x hx => he₀ (hx.resolve_right (Finset.notMem_empty _))⟩
  | @insert e Q heQ ih =>
    obtain ⟨hef, hec⟩ := hQ e (Finset.mem_insert_self e Q)
    have hQ' := fun e' he' => hQ e' (Finset.mem_insert_of_mem he')
    obtain ⟨g₁, hs₁, he₁⟩ := ih hQ'
    set A : Set M := {x | (carrier T x).card ≤ 1 ∨ carrier T x ∈ Q}
    have hAc : IsClosed A := by
      refine isClosed_setOf_carrier_mem (P := {s | s.card ≤ 1 ∨ s ∈ Q}) ?_
      rintro s (hs | hs) t ht htne
      · exact Or.inl ((Finset.card_le_card ht).trans hs)
      · rcases Nat.lt_or_ge t.card 2 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Finset.eq_of_subset_of_card_le ht ((hQ' s hs).2.le.trans h) ▸ hs)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hec
    obtain ⟨F, hFb, hFc⟩ := exists_simplexFrames hι hT hp hef
    have hd : Disjoint Z (A ∪ T.simplex {a, b}) := by
      refine disjoint_zeros hZσ fun x hx h => ?_
      have h2 : (carrier T x).card ≤ 2 := by
        rcases hx with (hx | hx) | hx
        · omega
        · exact (hQ' _ hx).2.le
        · exact (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 hx)).trans hec.le
      rw [h] at h2
      omega
    set γ : ℝ → M := fun r =>
      extendMap T ((1 - r) • (Pi.single a 1 : Fin T.numVertices → ℝ) + r • Pi.single b 1)
    have hγf : ∀ r ∈ Icc (0 : ℝ) 1,
        (1 - r) • (Pi.single a 1 : Fin T.numVertices → ℝ) + r • Pi.single b 1 ∈
          closedFace {a, b} := fun r hr =>
      convex_closedFace _ (single_mem_closedFace (by simp)) (single_mem_closedFace (by simp))
        (by linarith [hr.2]) hr.1 (by ring)
    have hγs : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ T.simplex {a, b} := fun r hr =>
      mem_simplex_iff_carrier_subset.2 (carrier_subset_iff.2
        (by rw [coords_extendMap hef (hγf r hr)]; exact hγf r hr))
    have hγc : ContinuousOn γ (Icc 0 1) :=
      continuousOn_extendMap.comp (Continuous.continuousOn (by fun_prop)) fun r hr =>
        closedFace_subset_realization _ hef (hγf r hr)
    have hγx : ∀ x ∈ T.simplex {a, b}, coords T x b ∈ Icc (0 : ℝ) 1 ∧ γ (coords T x b) = x := by
      intro x hx
      obtain ⟨hs, hz⟩ := carrier_subset_iff.1 (mem_simplex_iff_carrier_subset.1 hx)
      have hsum : coords T x a + coords T x b = 1 := by
        rw [← Finset.sum_pair hab, ← hs.2]
        exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hz k hk
      refine ⟨⟨hs.1 b, by linarith [hs.1 a]⟩, ?_⟩
      conv_rhs => rw [← extendMap_coords (T := T) x]
      refine congrArg (extendMap T) (funext fun k => ?_)
      rcases eq_or_ne k a with rfl | hka
      · simp [hab]
        linarith
      rcases eq_or_ne k b with rfl | hkb
      · simp [hka]
      · simp [hka, hkb, hz k (by simp [hka, hkb])]
    have hcoord : ∀ u : M → E3, Continuous (fun x => ambient ι x (u x)) →
        ContinuousOn (fun r => framedCoord ι F u (γ r)) (Icc 0 1) := fun u hu =>
      (continuousOn_framedCoord hι hFc hFb hu).comp hγc hγs
    have hne : ∀ u : M → E3, (∀ r ∈ Icc (0 : ℝ) 1, u (γ r) ≠ 0) →
        ∀ r ∈ Icc (0 : ℝ) 1, framedCoord ι F u (γ r) ≠ 0 := fun u hu r hr h0 =>
      hu r hr (by rw [← apply_framedCoord hι (hFb _ (hγs r hr)) u, h0, map_zero])
    have hends : ∀ c ∈ ({a, b} : Finset (Fin T.numVertices)),
        extendMap T (Pi.single c 1) ∈ A := fun c hc => by
      refine Or.inl (Finset.card_le_one.2 fun i hi j hj => ?_)
      rw [mem_carrier, coords_extendMap hef (single_mem_closedFace hc)] at hi hj
      by_contra hij
      rcases eq_or_ne i c with rfl | hic
      · simp [Ne.symm hij] at hj
      · simp [hic] at hi
    have h00 : γ 0 = extendMap T (Pi.single a 1) := by simp [γ]
    have h11 : γ 1 = extendMap T (Pi.single b 1) := by simp [γ]
    have heA : ∀ x ∈ A, framedCoord ι F g₁ x = framedCoord ι F v x := fun x hx => by
      rw [framedCoord, framedCoord, he₁ hx]
    obtain ⟨H, hH, hH0, hH1, hHe⟩ := exists_pathHomotopy (E := E3) (by simp)
      (hcoord g₁ hs₁.1) (hcoord v hv)
      (hne g₁ fun r hr => hs₁.2.1 _ fun h => disjoint_left.1 hd h (Or.inr (hγs r hr)))
      (hne v fun r _ => hv0 _)
      (heA _ (by rw [h00]; exact hends a (by simp))) (heA _ (by rw [h11]; exact hends b (by simp)))
    obtain ⟨g₂, hs₂, he₂⟩ := exists_step hι hZ.isClosed hAc (isClosed_simplex _) hd hs₁.1 hs₁.2.1
      hv he₁ (fun t x => F x (H t (coords T x b)))
      (continuousOn_ambient_frame hFc (G := fun t x => H t (coords T x b))
        (hH.comp (continuous_fst.prodMk
          ((continuous_apply b).comp (continuous_coords.comp continuous_snd)))).continuousOn)
      (fun t _ x hx h => hH0 t _ ((map_eq_zero_iff (F x) (hFb x hx).injective).1 h))
      (fun x hx => by
        rw [(hH1 _ (hγx x hx).1).1, (hγx x hx).2, apply_framedCoord hι (hFb x hx)])
      (fun x hx => by
        rw [(hH1 _ (hγx x hx).1).2, (hγx x hx).2, apply_framedCoord hι (hFb x hx)])
      fun t _ x ⟨hxA, hx⟩ => by
        have hsub := mem_simplex_iff_carrier_subset.1 hx
        have hcard : (carrier T x).card ≤ 1 := by
          rcases hxA with h | h
          · exact h
          · exact absurd (Finset.eq_of_subset_of_card_le hsub
              (hec.le.trans (hQ' _ h).2.ge) ▸ h) heQ
        obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (le_antisymm hcard (carrier_nonempty x).card_pos)
        have hc' : c ∈ ({a, b} : Finset (Fin T.numVertices)) := hsub (hc ▸ Finset.mem_singleton_self c)
        have hend : coords T x b = 0 ∨ coords T x b = 1 := by
          obtain ⟨hs, hz⟩ := carrier_subset_iff.1 hc.le
          rcases eq_or_ne b c with rfl | hbc
          · right
            rw [← hs.2, Finset.sum_eq_single b (fun k _ hk => hz k (by simpa using hk)) (by simp)]
          · exact Or.inl (hz b (by simpa using hbc))
        obtain ⟨-, hxγ⟩ := hγx x hx
        rcases hend with h | h <;> rw [h] at hxγ ⊢
        · rw [(hHe t).1, hxγ, heA x hxA, apply_framedCoord hι (hFb x hx)]
        · rw [(hHe t).2, hxγ, heA x hxA, apply_framedCoord hι (hFb x hx)]
    refine ⟨g₂, hs₁.trans hs₂, fun x hx => he₂ ?_⟩
    rcases hx with h | h
    · exact Or.inl (Or.inl h)
    rcases Finset.mem_insert.1 h with h | h
    · exact Or.inr (mem_simplex_iff_carrier_subset.2 h.le)
    · exact Or.inl (Or.inr h)

omit [Nonempty M] in
/-- A step makes the field the given one on triangles in whose discs it has degree `0`, when it
already is the given one on the vertices and edges. -/
theorem exists_step_triangles (hι : IsImmersion E3 ι) (hZ : Z.Finite)
    (hZσ : ∀ z ∈ Z, carrier T z = σ) (hσ : 4 ≤ σ.card)
    (hg : Continuous fun x => ambient ι x (g x)) (hg0 : ∀ x ∉ Z, g x ≠ 0)
    (hv : Continuous fun x => ambient ι x (v x))
    (hgv : EqOn g v {x | (carrier T x).card ≤ 2}) (P : Finset (Finset (Fin T.numVertices)))
    (hP : ∀ t ∈ P, t ∈ T.faces ∧ t.card = 3)
    (d : Finset (Fin T.numVertices) → FramedDisc ι)
    (hdim : ∀ t ∈ P, (d t).toFun '' closedBall 0 1 = T.simplex t)
    (hdrim : ∀ t ∈ P, ∀ ζ, ‖ζ‖ = 1 → ∃ i ∈ t, (d t).toFun ζ ∈ T.simplex (t.erase i))
    (hdpos : ∀ t ∈ P, ∀ ζ, ‖ζ‖ < 1 → carrier T ((d t).toFun ζ) = t)
    (hdv : ∀ t ∈ P, ∀ ζ ∈ closedBall (0 : ℂ) 1, (d t).coord v ζ = (1, 0))
    (hdeg : ∀ t ∈ P, HasPoleDegree ((d t).coord g) 0) :
    ∃ g', Step ι Z g g' ∧ EqOn g' v {x | (carrier T x).card ≤ 2 ∨ carrier T x ∈ P} := by
  classical
  set A : Set M := {x | (carrier T x).card ≤ 2}
  have hAc : IsClosed A :=
    isClosed_setOf_carrier_mem (P := {s | s.card ≤ 2}) fun s hs t ht _ =>
      (Finset.card_le_card ht).trans hs
  suffices ∀ Q : Finset (Finset (Fin T.numVertices)), Q ⊆ P →
      ∃ F : ℝ → M → E3, ContinuousOn (fun q : ℝ × M => ambient ι q.2 (F q.1 q.2))
          (Icc 0 1 ×ˢ ⋃ t ∈ Q, T.simplex t) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Q, ∀ x ∈ T.simplex t, F s x ≠ 0 ∧ F 0 x = g x ∧ F 1 x = v x ∧
          (x ∈ A → F s x = v x) by
    obtain ⟨F, hF, hFp⟩ := this P subset_rfl
    have hBc : IsClosed (⋃ t ∈ P, T.simplex t) :=
      P.finite_toSet.isClosed_biUnion fun t _ => isClosed_simplex _
    have hd : Disjoint Z (A ∪ ⋃ t ∈ P, T.simplex t) := by
      refine disjoint_zeros hZσ fun x hx h => ?_
      have h3 : (carrier T x).card ≤ 3 := by
        rcases hx with hx | hx
        · exact le_trans hx (by norm_num)
        · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
          exact (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 hxt)).trans (hP t ht).2.le
      rw [h] at h3
      omega
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have key : ∀ {s x}, s ∈ Icc (0 : ℝ) 1 → x ∈ (⋃ t ∈ P, T.simplex t) →
        F s x ≠ 0 ∧ F 0 x = g x ∧ F 1 x = v x ∧ (x ∈ A → F s x = v x) := fun hs hx => by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      exact hFp _ hs t ht _ hxt
    obtain ⟨g', hs, he⟩ := exists_step hι hZ.isClosed hAc hBc hd hg hg0 hv hgv F hF
      (fun s hs x hx => (key hs hx).1) (fun x hx => (key h01 hx).2.1)
      (fun x hx => (key h01 hx).2.2.1) fun s hs x hx => (key hs hx.2).2.2.2 hx.1
    refine ⟨g', hs, fun x hx => he ?_⟩
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (mem_biUnion h (mem_simplex_iff_carrier_subset.2 subset_rfl))
  intro Q hQ
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => v, (hv.comp continuous_snd).continuousOn, by simp⟩
  | @insert t Q htQ ih =>
    obtain ⟨F, hF, hFp⟩ := ih fun s hs => hQ (Finset.mem_insert_of_mem hs)
    have htP := hQ (Finset.mem_insert_self t Q)
    set D := d t
    set inv := invFunOn D.toFun (closedBall 0 1)
    have hinv : ∀ x ∈ T.simplex t, inv x ∈ closedBall (0 : ℂ) 1 ∧ D.toFun (inv x) = x :=
      fun x hx => by
        rw [← hdim t htP] at hx
        exact ⟨invFunOn_mem hx, invFunOn_eq hx⟩
    have hleft : ∀ ζ ∈ closedBall (0 : ℂ) 1, inv (D.toFun ζ) = ζ := fun ζ hζ =>
      D.injOn.leftInvOn_invFunOn hζ
    have hinvc : ContinuousOn inv (T.simplex t) := by
      refine continuousOn_iff_isClosed.2 fun C hC => ?_
      refine ⟨D.toFun '' (closedBall 0 1 ∩ C),
        (((isCompact_closedBall 0 1).inter_right hC).image_of_continuousOn
          (D.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hxC, hx⟩
        exact ⟨⟨inv x, ⟨(hinv x hx).1, hxC⟩, (hinv x hx).2⟩, hx⟩
      · rintro ⟨⟨ζ, ⟨hζ, hζC⟩, rfl⟩, hx⟩
        exact ⟨by rwa [hleft ζ hζ], hx⟩
    have hgD : ContinuousOn (D.coord g) (closedBall 0 1) :=
      D.continuousOn_coord hι (hg.comp_continuousOn D.continuousOn)
    have hrimA : ∀ ζ, ‖ζ‖ = 1 → D.toFun ζ ∈ A := fun ζ hζ => by
      obtain ⟨i, hi, hx⟩ := hdrim t htP ζ hζ
      exact (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 hx)).trans
        (by rw [Finset.card_erase_of_mem hi, (hP t htP).2])
    have hgne : ∀ ζ ∈ closedBall (0 : ℂ) 1, D.coord g ζ ≠ 0 := fun ζ hζ => by
      refine D.coord_ne_zero hι hζ (hg0 _ fun hz => ?_)
      have hx : D.toFun ζ ∈ T.simplex t := hdim t htP ▸ mem_image_of_mem _ hζ
      have h3 := (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 hx)).trans (hP t htP).2.le
      rw [hZσ _ hz] at h3
      omega
    obtain ⟨G, hG, hG0, hG1, hGb⟩ := exists_discNullHomotopy hgD hgne (hdeg t htP) fun ζ hζ => by
      rw [← hdv t htP ζ (mem_closedBall_zero_iff.2 hζ.le)]
      exact D.coord_eq hι (mem_closedBall_zero_iff.2 hζ.le)
        ((D.frame_coord hι v (mem_closedBall_zero_iff.2 hζ.le)).trans
          (hgv (hrimA ζ hζ)).symm)
    have hGA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.simplex t, x ∈ A →
        D.frame (inv x) (G s (inv x)) = v x := fun s _ x hx hxA => by
      obtain ⟨hi, hix⟩ := hinv x hx
      have h1 : ‖inv x‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 hi) (not_lt.1 fun h => ?_)
        have h2 := hdpos t htP _ h
        rw [hix] at h2
        have h4 : (carrier T x).card ≤ 2 := hxA
        rw [h2, (hP t htP).2] at h4
        omega
      rw [hGb s _ h1, ← hdv t htP _ hi, D.frame_coord hι v hi, hix]
    refine ⟨fun s x => if x ∈ T.simplex t then D.frame (inv x) (G s (inv x)) else F s x, ?_, ?_⟩
    · rw [Finset.set_biUnion_insert, prod_union]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod (isClosed_simplex t))
        (isClosed_Icc.prod (Q.finite_toSet.isClosed_biUnion fun s _ => isClosed_simplex s))
      · have h : ContinuousOn (fun q : ℝ × M =>
            (ambient ι (D.toFun (inv q.2)) ∘L D.frame (inv q.2)) (G q.1 (inv q.2)))
            (Icc 0 1 ×ˢ T.simplex t) :=
          ((D.continuousOn_frame.comp (hinvc.comp continuous_snd.continuousOn fun _ hq => hq.2)
            fun q hq => (hinv q.2 hq.2).1)).clm_apply
            (hG.comp (continuous_fst.continuousOn.prodMk
              (hinvc.comp continuous_snd.continuousOn fun _ hq => hq.2))
              fun q hq => ⟨hq.1, (hinv q.2 hq.2).1⟩)
        refine h.congr fun q hq => ?_
        simp only [if_pos hq.2, (hinv q.2 hq.2).2, ContinuousLinearMap.comp_apply]
      · refine hF.congr fun q hq => ?_
        dsimp only
        split_ifs with h
        · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hq.2
          have hsub := Finset.subset_inter (mem_simplex_iff_carrier_subset.1 h)
            (mem_simplex_iff_carrier_subset.1 hxs)
          have hne : t ≠ s := fun e => htQ (e ▸ hs)
          have hsP := hP s (hQ (Finset.mem_insert_of_mem hs))
          have hA' : q.2 ∈ A := by
            show (carrier T q.2).card ≤ 2
            by_contra hc
            have h3 : 3 ≤ (t ∩ s).card :=
              le_trans (by omega) (Finset.card_le_card hsub)
            exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              ((hP t htP).2.le.trans h3)).symm.trans (Finset.eq_of_subset_of_card_le
                Finset.inter_subset_right (hsP.2.le.trans h3)))
          rw [hGA q.1 hq.1 q.2 h hA', (hFp q.1 hq.1 s hs q.2 hxs).2.2.2 hA']
        · rfl
    · intro s hs t' ht' x hx
      dsimp only
      split_ifs with h
      · obtain ⟨hi, hix⟩ := hinv x h
        refine ⟨fun h0 => hG0 s hs _ hi ((map_eq_zero_iff (D.frame (inv x))
          (D.bijective _ hi).injective).1 h0), ?_, ?_, hGA s hs x h⟩
        · rw [(hG1 _ hi).1, D.frame_coord hι g hi, hix]
        · rw [(hG1 _ hi).2, ← hdv t htP _ hi, D.frame_coord hι v hi, hix]
      · rcases Finset.mem_insert.1 ht' with rfl | ht'
        · exact absurd hx h
        · exact hFp s hs t' ht' x hx

end EulerVect
