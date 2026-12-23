/-
Framed homeomorphisms become piecewise linear at the vertices and on the lines without walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.FramedEdges
import Canon.Lemmas.DefectTQFT.Bord.Proofs.BareEdge
import Canon.Lemmas.DefectTQFT.Bord.Proofs.VertexIsotopy

/-!
# Framed homeomorphisms on lines without walls

A homeomorphism of labelled complexes of dimension three that respects the vertices and the edges
without walls becomes piecewise linear there: first near the midpoints of these edges, then at the
vertices, one after the other.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isotopy_of_finset`: finitely many steps.
* `DefectTQFT.StratifiedComplex.IsTied.exists_isotopy_edge`,
  `DefectTQFT.StratifiedComplex.IsTied.exists_isotopy_vertex`: the steps.
* `DefectTQFT.StratifiedComplex.IsFramed.exists_isotopy_isPLAt`: the isotopy.
-/

open Set Function DecompositionSpace EndProduct Topology Filter
open scoped unitInterval

universe u

namespace DecompositionSpace.SupportedIsotopy

/-- An isotopy with a larger support. -/
def mono {W : Type*} [TopologicalSpace W] {O O' : Set W} (Φ : SupportedIsotopy W O) (h : O ⊆ O') :
    SupportedIsotopy W O' :=
  { Φ with track_of_notMem := fun τ w hw => Φ.track_of_notMem τ w (mt (@h w) hw) }

end DecompositionSpace.SupportedIsotopy

namespace DefectTQFT.StratifiedComplex

section Finset

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- Finitely many conditions are reached by isotopies, one after the other, when the isotopy for
one of them keeps the others. -/
theorem exists_isotopy_of_finset {ι : Type*} {U : Set Q.Space} {p : (P.Space ≃ₜ Q.Space) → Prop}
    {q : ι → (P.Space ≃ₜ Q.Space) → Prop} (s : Finset ι)
    (step : ∀ i ∈ s, ∀ h, p h → ∃ Φ : SupportedIsotopy Q.Space U,
      (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧ p (h.trans (Φ.slice 1)) ∧
      q i (h.trans (Φ.slice 1)) ∧ ∀ j, q j h → q j (h.trans (Φ.slice 1)))
    (h : P.Space ≃ₜ Q.Space) (hp : p h) :
    ∃ Φ : SupportedIsotopy Q.Space U, (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧
      p (h.trans (Φ.slice 1)) ∧ ∀ i ∈ s, q i (h.trans (Φ.slice 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : h.trans ((SupportedIsotopy.refl (O := U)).slice 1) = h := Homeomorph.ext fun _ => rfl
    exact ⟨.refl, fun _ _ => rfl, he.symm ▸ hp, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨Φ, h1, h2, h3⟩ := ih fun j hj => step j (Finset.mem_insert_of_mem hj)
    obtain ⟨Ψ, h4, h5, h6, h7⟩ := step i (Finset.mem_insert_self i s) _ h2
    have he : (h.trans (Φ.slice 1)).trans (Ψ.slice 1) = h.trans ((Φ.trans Ψ).slice 1) :=
      Homeomorph.ext fun x => (SupportedIsotopy.trans_slice _ _ _ _).symm
    rw [he] at h5 h6
    refine ⟨Φ.trans Ψ, fun t y => ?_, h5, fun j hj => ?_⟩
    · rw [SupportedIsotopy.trans_slice, h4, h1]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h6
      · exact he ▸ h7 j (h3 j hj)

end Finset

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} {κ : ℕ → ℕ} {E : Set ℕ}

/-- The vertex `v` and the halves at `v` of the edges without walls. -/
def core (P : StratifiedComplex L 0) (v : ℕ) : Set P.Space :=
  {x | x.1 = Pi.single v 1 ∨ ∃ b, P.IsBareEdge v b ∧ x.1 v + x.1 b = 1 ∧ 1 / 2 ≤ x.1 v}

/-- A map stays piecewise linear when a map that rests near the image is applied. -/
theorem IsPLAt.comp_of_eventually {g : P.Space → Q.Space} {x : P.Space} (h : IsPLAt g x)
    (hg : Continuous g) {T : Q.Space → Q.Space} (hT : ∀ᶠ y in 𝓝 (g x), T y = y) :
    IsPLAt (fun x => T (g x)) x :=
  h.congr_of_eventuallyEq <| by
    filter_upwards [(hg.tendsto x).eventually hT] with y hy
    exact congrArg Subtype.val hy

/-- The homeomorphism `h` respects the vertices and the edges without walls, and is standard and
piecewise linear at the vertices in `E`. -/
structure IsTied (h : P.Space ≃ₜ Q.Space) (κ : ℕ → ℕ) (E : Set ℕ) : Prop where
  labelAt_eq : ∀ x, Q.labelAt (h x) = P.labelAt x
  apply_vertex : ∀ x v, x.1 = Pi.single v 1 → (h x).1 = Pi.single (κ v) 1
  apply_edge : ∀ a b, P.IsBareEdge a b → ∀ x, P.support x.1 = {a, b} →
    Q.support (h x).1 = {κ a, κ b}
  isStandardAt : ∀ a b, P.IsBareEdge a b → a ∈ E ∨ b ∈ E → IsStandardAt h a b (κ a) (κ b)
  isPLAt : ∀ v ∈ E, ∀ x ∈ P.core v, IsPLAt h x

theorem IsFramed.isTied {h : P.Space ≃ₜ Q.Space} (hF : IsFramed h κ E) : IsTied h κ E where
  labelAt_eq := hF.labelAt_eq
  apply_vertex := hF.apply_vertex
  apply_edge a b hab x hx := by
    rw [hF.apply_edge x (by rw [hx, Finset.card_pair hab.1]) (hab.isBareAt hx), hx,
      Finset.image_insert, Finset.image_singleton]
  isStandardAt a b hab hE := hF.isStandardAt hab hE
  isPLAt v hv x hx := hF.isPLAt ⟨v, hv, by
    rcases hx with hx | ⟨b, -, -, hx⟩
    · simp [hx]
    · linarith⟩

theorem IsTied.injOn {h : P.Space ≃ₜ Q.Space} (hT : IsTied h κ E) : InjOn κ P.vertices :=
  injOn_of_apply_vertex hT.apply_vertex

theorem IsBareEdge.mem_vertices {a b : ℕ} (h : P.IsBareEdge a b) :
    a ∈ P.vertices ∧ b ∈ P.vertices := by
  obtain ⟨-, x, hx, -⟩ := h
  exact ⟨mem_vertices_of_mem x.2.2.2.1 (by simp [hx]), mem_vertices_of_mem x.2.2.2.1 (by simp [hx])⟩

theorem mem_vertices_of_mem_core {x : P.Space} {v : ℕ} (hx : x ∈ P.core v) : v ∈ P.vertices := by
  rcases hx with hx | ⟨b, hb, -⟩
  · exact mem_vertices_of_mem x.2.2.2.1 ((ne_zero_iff_mem_support x v).1 (by simp [hx]))
  · exact hb.mem_vertices.1

/-- The points of the core of `v` go near the vertex `κ v`. -/
theorem half_le_apply {h : P.Space ≃ₜ Q.Space} {v : ℕ}
    (hv : ∀ x : P.Space, x.1 = Pi.single v 1 → (h x).1 = Pi.single (κ v) 1)
    (hs : ∀ b, P.IsBareEdge v b → IsStandardAt h v b (κ v) (κ b)) {x : P.Space}
    (hx : x ∈ P.core v) : 1 / 2 ≤ (h x).1 (κ v) := by
  rcases hx with hx | ⟨b, hb, hx, hx'⟩
  · rw [hv x hx, Pi.single_eq_same]
    norm_num
  · rwa [((hs b hb).apply hb hx).1]

section Isotopy

variable {D : DefectData.{u} 3} {P Q : StratifiedComplex D.Label 0} {h : P.Space ≃ₜ Q.Space}

/-- An isotopy makes a tied homeomorphism standard on one edge without walls and keeps it so on the
others. -/
theorem IsTied.exists_isotopy_edge (hT : IsTied h κ E)
    (hP : ∀ v ∈ P.vertices, v ∉ E → IsModelledAt D.adjacency P v)
    (hQ : ∀ v ∈ P.vertices, v ∉ E → IsModelledAt D.adjacency Q (κ v)) {a b : ℕ}
    (hab : P.IsBareEdge a b) :
    ∃ Φ : SupportedIsotopy Q.Space {y | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)},
      (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧ IsTied (h.trans (Φ.slice 1)) κ E ∧
      IsStandardAt (h.trans (Φ.slice 1)) a b (κ a) (κ b) ∧
      ∀ c d, P.IsBareEdge c d → IsStandardAt h c d (κ c) (κ d) →
        IsStandardAt (h.trans (Φ.slice 1)) c d (κ c) (κ d) := by
  by_cases hE : a ∈ E ∨ b ∈ E
  · have he : h.trans ((SupportedIsotopy.refl
        (O := {y : Q.Space | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)})).slice 1) = h :=
      Homeomorph.ext fun _ => rfl
    refine ⟨.refl, fun _ _ => rfl, ?_⟩
    rw [he]
    exact ⟨hT, hT.isStandardAt a b hab hE, fun _ _ _ => id⟩
  obtain ⟨haE, hbE⟩ := not_or.1 hE
  obtain ⟨haV, hbV⟩ := hab.mem_vertices
  obtain ⟨Φ, hl, hsab, hsba⟩ := exists_isotopy_isStandardAt h hT.labelAt_eq hab.1
    (fun x hx => hT.apply_vertex x a hx) (fun x hx => hT.apply_vertex x b hx)
    (fun x hx => ⟨hab.isBareAt hx, hT.apply_edge a b hab x hx⟩)
    (by rintro v (rfl | rfl); exacts [hP _ haV haE, hP _ hbV hbE])
    (by rintro v (rfl | rfl); exacts [hQ _ haV haE, hQ _ hbV hbE])
  have hκ : κ a ≠ κ b := fun e => hab.1 (hT.injOn haV hbV e)
  -- where the isotopy rests
  have h0 : ∀ y : Q.Space, y.1 (κ a) = 0 ∨ y.1 (κ b) = 0 → Φ.slice 1 y = y := fun y hy =>
    Φ.slice_of_notMem 1 fun h => hy.elim h.2.1 h.2.2
  have h1 : ∀ y : Q.Space, y.1 (κ a) + y.1 (κ b) ≤ 1 / 2 → ∀ᶠ y' in 𝓝 y, Φ.slice 1 y' = y' :=
      fun y hy => by
    have hc : Continuous fun y : Q.Space => y.1 (κ a) + y.1 (κ b) :=
      ((continuous_apply _).comp continuous_subtype_val).add
        ((continuous_apply _).comp continuous_subtype_val)
    filter_upwards [(hc.tendsto y).eventually_lt_const
      (hy.trans_lt (by norm_num : _ < (3 / 4 : ℝ)))] with y' hy'
    exact Φ.slice_of_notMem 1 fun h => hy'.not_gt h.1
  -- the other edges
  have hother : ∀ c d, P.IsBareEdge c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
      ∃ v ∈ ({a, b} : Set ℕ), κ v ≠ κ c ∧ κ v ≠ κ d := fun c d hcd => by
    obtain ⟨hcV, hdV⟩ := hcd.mem_vertices
    by_contra! hn
    obtain ⟨h2, h3, h4⟩ := hn
    have h5 : ∀ v ∈ ({a, b} : Set ℕ), v ∈ P.vertices → v = c ∨ v = d := fun v hv hvV =>
      or_iff_not_imp_left.2 fun hc => hT.injOn hvV hdV (h4 v hv fun e => hc (hT.injOn hvV hcV e))
    have ha := h5 a (by simp) haV
    have hb := h5 b (by simp) hbV
    have := hab.1
    have := hcd.1
    grind
  have hstd : ∀ c d, P.IsBareEdge c d → IsStandardAt h c d (κ c) (κ d) →
      IsStandardAt (h.trans (Φ.slice 1)) c d (κ c) (κ d) := fun c d hcd hs => by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v, hv, hvc, hvd⟩ := hother c d hcd
    · exact hsab
    · exact hsba
    have hκ' : κ c ≠ κ d := fun e => hcd.1 (hT.injOn hcd.mem_vertices.1 hcd.mem_vertices.2 e)
    refine hs.comp h.continuous (fun y hy => h0 y ?_) fun y hy hy' => h1 y ?_
    · have := apply_eq_zero_of_add_eq_one hκ' hy hvc hvd
      rcases hv with rfl | rfl
      exacts [.inl this, .inr this]
    · have h2 := apply_eq_zero_of_add_eq_one hκ' (by rw [hy, hy']; norm_num) hvc hvd
      have h3 : ∀ j, y.1 j ≤ 1 / 2 := fun j => by
        by_cases hjc : j = κ c
        · rw [hjc, hy]
        by_cases hjd : j = κ d
        · rw [hjd, hy']
        rw [apply_eq_zero_of_add_eq_one hκ' (by rw [hy, hy']; norm_num) hjc hjd]
        norm_num
      rcases hv with rfl | rfl
      · rw [h2, zero_add]
        exact h3 _
      · rw [h2, add_zero]
        exact h3 _
  have hsub : {y : Q.Space | 3 / 4 < y.1 (κ a) + y.1 (κ b) ∧ y.1 (κ a) ≠ 0 ∧ y.1 (κ b) ≠ 0} ⊆
      {y | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)} := by
    rintro y ⟨hy, -, -⟩
    rcases lt_or_ge (1 / 4) (y.1 (κ a)) with h | h
    · exact ⟨a, haV, haE, h⟩
    · exact ⟨b, hbV, hbE, by linarith⟩
  refine ⟨Φ.mono hsub, hl, ?_, hsab, hstd⟩
  show IsTied (h.trans (Φ.slice 1)) κ E
  refine ⟨fun x => (hl _ _).trans (hT.labelAt_eq x), fun x v hx => ?_,
    fun c d hcd x hx => ?_, fun c d hcd hE => hstd c d hcd (hT.isStandardAt c d hcd hE),
    fun v hv x hx => ?_⟩
  · have h2 := hT.apply_vertex x v hx
    rw [Homeomorph.trans_apply, h0, h2]
    rw [h2]
    by_cases h3 : κ a = κ v
    · exact .inr (Pi.single_eq_of_ne (fun e => hκ (h3.trans e.symm)) _)
    · exact .inl (Pi.single_eq_of_ne h3 _)
  · have hκ' : κ c ≠ κ d := fun e => hcd.1 (hT.injOn hcd.mem_vertices.1 hcd.mem_vertices.2 e)
    have key : IsStandardAt (h.trans (Φ.slice 1)) c d (κ c) (κ d) →
        Q.support ((h.trans (Φ.slice 1)) x).1 = {κ c, κ d} := fun hs => by
      rw [support_eq_pair_iff hcd.1] at hx
      rw [support_eq_pair_iff hκ', (hs.apply hcd hx.1).1, (hs.apply hcd hx.1).2]
      exact hx
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v, hv, hvc, hvd⟩ := hother c d hcd
    · exact key hsab
    · exact key hsba
    · have h2 := hT.apply_edge c d hcd x hx
      have h3 := apply_eq_zero_of_add_eq_one hκ' ((support_eq_pair_iff hκ').1 h2).1 hvc hvd
      rw [Homeomorph.trans_apply, h0, h2]
      rcases hv with rfl | rfl
      exacts [.inl h3, .inr h3]
  · refine (hT.isPLAt v hv x hx).comp_of_eventually h.continuous (h1 _ ?_)
    have h2 := half_le_apply (fun x hx => hT.apply_vertex x v hx)
      (fun b hb => hT.isStandardAt v b hb (.inl hv)) hx
    have hvV := mem_vertices_of_mem_core hx
    have h3 := sum_apply_le_one (h x) {κ v, κ a, κ b}
    rw [Finset.sum_insert, Finset.sum_pair hκ] at h3
    · linarith
    · rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e)
      · exact haE (hT.injOn hvV haV e ▸ hv)
      · exact hbE (hT.injOn hvV hbV e ▸ hv)

/-- An isotopy makes a tied homeomorphism piecewise linear at one vertex, and along the halves at
this vertex of the edges without walls. -/
theorem IsTied.exists_isotopy_vertex (hT : IsTied h κ E)
    (hs : ∀ a b, P.IsBareEdge a b → IsStandardAt h a b (κ a) (κ b))
    (hP : ∀ v ∈ P.vertices, v ∉ E → IsModelledAt D.adjacency P v)
    (hQ : ∀ v ∈ P.vertices, v ∉ E → IsModelledAt D.adjacency Q (κ v)) {v : ℕ}
    (hv : v ∈ P.vertices) (hvE : v ∉ E) :
    ∃ Φ : SupportedIsotopy Q.Space {y | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)},
      (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧ (IsTied (h.trans (Φ.slice 1)) κ E ∧
      ∀ a b, P.IsBareEdge a b → IsStandardAt (h.trans (Φ.slice 1)) a b (κ a) (κ b)) ∧
      (∀ x ∈ P.core v, IsPLAt (h.trans (Φ.slice 1)) x) ∧
      ∀ w, (∀ x ∈ P.core w, IsPLAt h x) → ∀ x ∈ P.core w, IsPLAt (h.trans (Φ.slice 1)) x := by
  let x₀ : P.Space := ⟨_, single_mem_points hv⟩
  obtain ⟨Φ, hl, hx₀, hPL, hrest⟩ := exists_isotopy_isPLAt_vertex h hT.labelAt_eq (x₀ := x₀) rfl
    (hT.apply_vertex x₀ v rfl) (hP v hv hvE) (hQ v hv hvE) fun z hz => by
      obtain ⟨b, -, e⟩ := exists_eq_single_of_isBareAt hz
      obtain ⟨φ, hφ⟩ := hs v b (isBareEdge_iff.2 ⟨z, e, hz⟩)
      exact ⟨φ, (hφ z e).2⟩
  -- where the isotopy rests
  have h0 : ∀ y : Q.Space, y.1 (κ v) = 0 → ∀ᶠ y' in 𝓝 y, Φ.slice 1 y' = y' := fun y hy => by
    have hc : Continuous fun y : Q.Space => y.1 (κ v) :=
      (continuous_apply _).comp continuous_subtype_val
    filter_upwards [(hc.tendsto y).eventually_lt_const
      (hy.trans_lt (by norm_num : _ < (1 / 4 : ℝ)))] with y' hy'
    exact Φ.slice_of_notMem 1 fun h => hy'.not_gt h
  have hκ : ∀ {w}, w ∈ P.vertices → κ v = κ w → v = w := fun hw e => hT.injOn hv hw e
  have h1 : ∀ b, P.IsBareEdge v b → ∀ y : Q.Space, y.1 (κ v) + y.1 (κ b) = 1 →
      Φ.slice 1 y = y ∧ (y.1 (κ v) ≤ 1 / 2 → ∀ᶠ y' in 𝓝 y, Φ.slice 1 y' = y') := fun b hb y hy => by
    obtain ⟨z, hz, hzb⟩ := isBareEdge_iff.1 hb
    let t : I := ⟨y.1 (κ b), y.2.1 _, apply_le_one y⟩
    have he : h (rayPoint z t) = y := by
      have hx : (rayPoint z t).1 v + (rayPoint z t).1 b = 1 := by
        rw [rayPoint_apply_self, rayPoint_apply_of_eq_single hz, sub_add_cancel]
      obtain ⟨h2, h3⟩ := (hs v b hb).apply hb hx
      refine Subtype.ext (eq_of_add_eq_one (h _).2 y.2 (fun e => hb.1 (hκ hb.mem_vertices.2 e))
        (by rw [h2, h3, hx]) hy ?_)
      rw [h3, rayPoint_apply_of_eq_single hz]
    obtain ⟨-, h2, h3⟩ := hrest z hzb
    have h2 := h2 t
    have h3 := h3 t
    rw [he] at h2 h3
    exact ⟨h2, fun h4 => h3 (show (1 / 2 : ℝ) ≤ y.1 (κ b) by linarith)⟩
  have hedge : ∀ a b, P.IsBareEdge a b → ∀ y : Q.Space, y.1 (κ a) + y.1 (κ b) = 1 →
      Φ.slice 1 y = y ∧ (y.1 (κ v) ≤ 1 / 2 → ∀ᶠ y' in 𝓝 y, Φ.slice 1 y' = y') :=
      fun a b hab y hy => by
    by_cases ha : v = a
    · subst ha
      exact h1 b hab y hy
    by_cases hb : v = b
    · subst hb
      exact h1 a hab.symm y (by rwa [add_comm])
    have h2 := h0 y (apply_eq_zero_of_add_eq_one (fun e => hab.1 (hT.injOn hab.mem_vertices.1
      hab.mem_vertices.2 e)) hy (fun e => ha (hκ hab.mem_vertices.1 e))
      fun e => hb (hκ hab.mem_vertices.2 e))
    exact ⟨h2.self_of_nhds, fun _ => h2⟩
  have hstd : ∀ a b, P.IsBareEdge a b → IsStandardAt (h.trans (Φ.slice 1)) a b (κ a) (κ b) :=
      fun a b hab => (hs a b hab).comp h.continuous (fun y hy => (hedge a b hab y hy).1)
        fun y hy hy' => (hedge a b hab y (by rw [hy, hy']; norm_num)).2 <| by
    by_cases ha : κ v = κ a
    · rw [ha, hy]
    by_cases hb : κ v = κ b
    · rw [hb, hy']
    rw [apply_eq_zero_of_add_eq_one (fun e => hab.1 (hT.injOn hab.mem_vertices.1
      hab.mem_vertices.2 e)) (by rw [hy, hy']; norm_num) ha hb]
    norm_num
  have hkeep : ∀ w, w ≠ v → (∀ x ∈ P.core w, IsPLAt h x) →
      ∀ x ∈ P.core w, IsPLAt (h.trans (Φ.slice 1)) x := fun w hw hpl x hx => by
    show IsPLAt (fun x => Φ.slice 1 (h x)) x
    refine (hpl x hx).comp_of_eventually h.continuous ?_
    have hwV := mem_vertices_of_mem_core hx
    rcases hx with hx | ⟨b, hb, hx, hx'⟩
    · refine h0 _ ?_
      rw [hT.apply_vertex x w hx]
      exact Pi.single_eq_of_ne (fun e => hw (hκ hwV e).symm) _
    · obtain ⟨h2, h3⟩ := (hs w b hb).apply hb hx
      refine (hedge w b hb _ (by rw [h2, h3, hx])).2 ?_
      by_cases hvb : κ v = κ b
      · rw [hvb, h3]
        linarith
      · rw [apply_eq_zero_of_add_eq_one (fun e => hb.1 (hT.injOn hb.mem_vertices.1
          hb.mem_vertices.2 e)) (by rw [h2, h3, hx]) (fun e => hw (hκ hwV e).symm) hvb]
        norm_num
  have hnew : ∀ x ∈ P.core v, IsPLAt (h.trans (Φ.slice 1)) x := fun x hx => by
    rcases hx with hx | ⟨b, hb, hx, hx'⟩
    · obtain rfl : x = x₀ := Subtype.ext hx
      exact hPL
    · obtain ⟨z, t, -, hzb, rfl, ht⟩ := hb.exists_rayPoint_eq hx
      exact (hrest z hzb).1 t (show (t : ℝ) ≤ 1 / 2 by linarith)
  have hsub : {y : Q.Space | 1 / 4 < y.1 (κ v)} ⊆
      {y | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)} := fun y hy => ⟨v, hv, hvE, hy⟩
  refine ⟨Φ.mono hsub, hl, ⟨?_, hstd⟩, hnew, fun w hw => ?_⟩
  · show IsTied (h.trans (Φ.slice 1)) κ E
    refine ⟨fun x => (hl _ _).trans (hT.labelAt_eq x), fun x w hx => ?_, fun a b hab x hx => ?_,
      fun a b hab _ => hstd a b hab, fun w hw => hkeep w (fun e => hvE (e ▸ hw)) (hT.isPLAt w hw)⟩
    · have h2 := hT.apply_vertex x w hx
      by_cases hw : w = v
      · obtain rfl : x = x₀ := Subtype.ext (hx.trans (hw ▸ rfl))
        rw [Homeomorph.trans_apply, hx₀, h2]
      · rw [Homeomorph.trans_apply, (h0 _ _).self_of_nhds, h2]
        rw [h2]
        exact Pi.single_eq_of_ne (fun e => hw (hκ (mem_vertices_of_mem_core (.inl hx)) e).symm) _
    · have h2 := hT.apply_edge a b hab x hx
      rw [Homeomorph.trans_apply, (hedge a b hab _ ((support_eq_pair_iff fun e => hab.1 (hT.injOn
        hab.mem_vertices.1 hab.mem_vertices.2 e)).1 h2).1).1, h2]
  · by_cases hwv : w = v
    · exact hwv ▸ hnew
    · exact hkeep w hwv hw

/-- **Framed homeomorphisms on lines without walls.**  An isotopy that keeps the labels and rests
away from the vertices off `E` makes a framed homeomorphism piecewise linear at the vertices and on
the lines without walls; it keeps the images of the vertices. -/
theorem IsFramed.exists_isotopy_isPLAt (hF : IsFramed h κ E)
    (hP : ∀ v ∈ P.vertices, v ∉ E → IsModelledAt D.adjacency P v)
    (hQ : ∀ v ∈ P.vertices, v ∉ E → IsModelledAt D.adjacency Q (κ v)) :
    ∃ Φ : SupportedIsotopy Q.Space {y | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)},
      (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧
      (∀ x, (P.support x.1).card = 1 → Φ.slice 1 (h x) = h x) ∧
      ∀ x, (P.support x.1).card = 1 ∨ P.IsBareAt x → IsPLAt (fun x => Φ.slice 1 (h x)) x := by
  have hrefl : ∀ h' : P.Space ≃ₜ Q.Space, h'.trans ((SupportedIsotopy.refl
      (O := {y : Q.Space | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)})).slice 1) = h' :=
    fun _ => Homeomorph.ext fun _ => rfl
  obtain ⟨Φ, hΦl, hΦT, hΦs⟩ := exists_isotopy_of_finset (p := fun h => IsTied h κ E)
    (q := fun i h => P.IsBareEdge i.1 i.2 → IsStandardAt h i.1 i.2 (κ i.1) (κ i.2))
    (U := {y : Q.Space | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)})
    (P.vertexFinset ×ˢ P.vertexFinset) (fun i _ h' hT => by
      by_cases hi : P.IsBareEdge i.1 i.2
      · obtain ⟨Φ, h1, h2, h3, h4⟩ := hT.exists_isotopy_edge hP hQ hi
        exact ⟨Φ, h1, h2, fun _ => h3, fun j hj hj' => h4 _ _ hj' (hj hj')⟩
      · refine ⟨.refl, fun _ _ => rfl, ?_⟩
        rw [hrefl]
        exact ⟨hT, fun h => absurd h hi, fun _ => id⟩) h hF.isTied
  obtain ⟨Ψ, hΨl, ⟨hΨT, hΨs⟩, hΨ⟩ := exists_isotopy_of_finset
    (p := fun h => IsTied h κ E ∧ ∀ a b, P.IsBareEdge a b → IsStandardAt h a b (κ a) (κ b))
    (q := fun w h => ∀ x ∈ P.core w, IsPLAt h x)
    (U := {y : Q.Space | ∃ v ∈ P.vertices, v ∉ E ∧ 1 / 4 < y.1 (κ v)}) P.vertexFinset
    (fun v hv h' hT => by
      by_cases hvE : v ∈ E
      · refine ⟨.refl, fun _ _ => rfl, ?_⟩
        rw [hrefl]
        exact ⟨hT, hT.1.isPLAt v hvE, fun _ => id⟩
      · exact hT.1.exists_isotopy_vertex hT.2 hP hQ (mem_vertexFinset.1 hv) hvE) _
    ⟨hΦT, fun a b hab => hΦs (a, b) (Finset.mem_product.2 ⟨mem_vertexFinset.2 hab.mem_vertices.1,
      mem_vertexFinset.2 hab.mem_vertices.2⟩) hab⟩
  have he : (h.trans (Φ.slice 1)).trans (Ψ.slice 1) = h.trans ((Φ.trans Ψ).slice 1) :=
    Homeomorph.ext fun x => (SupportedIsotopy.trans_slice _ _ _ _).symm
  rw [he] at hΨT hΨ
  have hcore : ∀ v, ∀ x ∈ P.core v, IsPLAt (fun x => (Φ.trans Ψ).slice 1 (h x)) x := fun v x hx =>
    hΨ v (mem_vertexFinset.2 (mem_vertices_of_mem_core hx)) x hx
  refine ⟨Φ.trans Ψ, fun t y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [SupportedIsotopy.trans_slice, hΨl, hΦl]
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hx
    have hv := eq_single_of_support_subset_singleton x hv.subset
    exact Subtype.ext ((hΨT.apply_vertex x v hv).trans (hF.apply_vertex x v hv).symm)
  · by_cases h1 : (P.support x.1).card = 1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
      exact hcore v x (.inl (eq_single_of_support_subset_singleton x hv.subset))
    have hb := hx.resolve_left h1
    obtain ⟨y, hy, h2, -⟩ := hb
    have h3 := P.card_le hy
    have h4 := Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
    obtain ⟨a, b, hab, h5⟩ := Finset.card_eq_two.1 (by omega : (P.support x.1).card = 2)
    have hbare : P.IsBareEdge a b := ⟨hab, x, h5, hx.resolve_left h1⟩
    obtain ⟨h6, -, -⟩ := (support_eq_pair_iff hab).1 h5
    rcases le_total (1 / 2) (x.1 a) with h7 | h7
    · exact hcore a x (.inr ⟨b, hbare, h6, h7⟩)
    · exact hcore b x (.inr ⟨a, hbare.symm, by rwa [add_comm], by linarith⟩)

end Isotopy

end DefectTQFT.StratifiedComplex
