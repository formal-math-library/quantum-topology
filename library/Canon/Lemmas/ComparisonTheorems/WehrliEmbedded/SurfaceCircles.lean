/-
The components of a surface in the cylinder and their boundary circles.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveRim
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureFinite
import Canon.Lemmas.Surface.EulerType

/-!
# The components of a surface in the cylinder

A compact neat surface in the solid cylinder has finitely many components, which are compact neat
surfaces.  The boundary circles of a component of a cobordism are the circles of the recorded
smoothings on it.

## Main results

* `ComparisonTheorems.WehrliEmbedded.finite_pieces_of_isNeatSurface`: the components of a neat surface.
* `ComparisonTheorems.WehrliEmbedded.eq_circleCount_of_isOfType`: the number of their boundary circles.
-/

open Set Metric Function Topology FurtherNotions BarNatan BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

section Components

variable {E : Type*} [TopologicalSpace E] {A R K : Set E}

/-- The number of components of a subspace. -/
theorem natCard_connectedComponents (A : Set E) :
    Nat.card (ConnectedComponents A) = (pieces A).ncard := by
  have h1 : pieces A = range fun c : ConnectedComponents A =>
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) := by
    ext L
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
      dsimp only
      rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hx]
    · rintro ⟨c, rfl⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      refine ⟨x, x.2, ?_⟩
      dsimp only
      rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image x.2]
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_range_of_injective fun c d h => ?_]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have h2 := (Subtype.val_injective.image_injective h).le
    (rfl : x ∈ ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents A)})
  exact h2

/-- If each component of `R` lies in `K` or misses it, the components of the part in `K` are
components of `R`. -/
theorem pieces_inter (hK : ∀ L ∈ pieces R, L ⊆ K ∨ Disjoint L K) :
    pieces (R ∩ K) = {L ∈ pieces R | L ⊆ K} := by
  have h1 : ∀ x ∈ R ∩ K, connectedComponentIn (R ∩ K) x = connectedComponentIn R x ∧
      connectedComponentIn R x ⊆ K := fun x hx => by
    have h2 : connectedComponentIn R x ⊆ K := (hK _ (mem_image_of_mem _ hx.1)).resolve_right
      fun h => h.le_bot ⟨mem_connectedComponentIn hx.1, hx.2⟩
    exact ⟨(connectedComponentIn_mono x inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx.1) (subset_inter (connectedComponentIn_subset R x) h2)), h2⟩
  ext L
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(h1 x hx).1]
    exact ⟨mem_image_of_mem _ hx.1, (h1 x hx).2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hL⟩
    have hx' : x ∈ R ∩ K := ⟨hx, hL (mem_connectedComponentIn hx)⟩
    exact ⟨x, hx', (h1 x hx').1⟩

/-- A component of a part of a set lies in a given component of the set or misses it. -/
theorem subset_or_disjoint_of_mem_pieces {C : Set E} (hR : R ⊆ C) (hK : K ∈ pieces C) :
    ∀ L ∈ pieces R, L ⊆ K ∨ Disjoint L K := by
  obtain ⟨x, hx, rfl⟩ := hK
  rintro _ ⟨y, hy, rfl⟩
  rw [or_iff_not_imp_right, not_disjoint_iff]
  rintro ⟨z, hzy, hzx⟩
  rw [connectedComponentIn_eq hzx]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzy
    ((connectedComponentIn_subset R y).trans hR)

/-- A retract of a locally connected space is locally connected. -/
theorem locallyConnectedSpace_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace Y] {r : Y → X} {s : X → Y} (hr : Continuous r) (hs : Continuous s)
    (h : LeftInverse r s) : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => ?_
  have h1 : r ⁻¹' U ∈ 𝓝 (s x) := hr.continuousAt.preimage_mem_nhds (by rwa [h x])
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 ‹_› (s x) _ h1
  exact ⟨r '' V, Filter.mem_of_superset (hs.continuousAt.preimage_mem_nhds hV)
    fun y hy => ⟨s y, hy, h y⟩, hVc.image r hr.continuousOn, image_subset_iff.2 hVU⟩

end Components

/-- A neat surface in the cylinder is locally connected. -/
theorem locallyConnectedSpace_of_isNeatSurface {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C)
    (hsub : C ⊆ solidCylinder) : LocallyConnectedSpace C := by
  have hch : ∀ x : double C, ∃ e : OpenPartialHomeomorph (double C) (EuclideanSpace ℝ (Fin 2)),
      x ∈ e.source := fun x => by
    obtain ⟨U, G, hU, hxU, hG, hs, hUG⟩ := exists_equation_double hC x.2
    exact exists_chart_of_equation (F := ℝ × ℝ × ℝ)
      (by simp [DoubleSpace, Complex.finrank_real_complex]) x hU hxU hG hs hUG
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (double C) :=
    { atlas := univ
      chartAt := fun x => (hch x).choose
      mem_chart_source := fun x => (hch x).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (double C)
  have hmem : ∀ p : C, (((p : ℂ × ℝ).1, √(1 - ‖(p : ℂ × ℝ).1‖ ^ 2)),
      2 * (p : ℂ × ℝ).2 - 1, √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2)) ∈ double C := fun p => by
    obtain ⟨h1, h2, h3⟩ := EmbeddedCob3.mem_solidCylinder'.1 (hsub p.2)
    refine ⟨?_, ?_, ?_⟩
    · have h4 := Complex.normSq_eq_norm_sq (p : ℂ × ℝ).1
      rw [Complex.normSq_apply] at h4
      rw [Real.sq_sqrt (by nlinarith [norm_nonneg (p : ℂ × ℝ).1])]
      linarith
    · rw [Real.sq_sqrt (by nlinarith)]
      ring
    · convert p.2
      exact Prod.ext rfl (by simp [fold])
  exact locallyConnectedSpace_of_retract (r := fun x : double C => (⟨fold x, x.2.2.2⟩ : C))
    (s := fun p => ⟨_, hmem p⟩)
    ((contDiff_fold.continuous.comp continuous_subtype_val).subtype_mk _) (by fun_prop)
    fun p => Subtype.ext (Prod.ext rfl (by simp [fold]))

/-- The number of boundary circles of a compact surface in space is the number of components of
the set of its boundary points. -/
theorem ncard_pieces_of_isOfType {E : Type*} [TopologicalSpace E] {K Q : Set E}
    (hQ : ∀ x : K, Surface.IsPlanarAt x ↔ x.1 ∉ Q) {g n : ℕ} (h : Surface.IsOfType K g n 0) :
    (pieces (Q ∩ K)).ncard = n := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨u⟩⟩ := h
  have h1 := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph D
    (P : Set (Surface.standard _)) (fun x => Surface.StandardModel.exists_chart _ x)
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP u
  have h2 : ∀ x : K, ¬ Surface.IsPlanarAt x ↔ x.1 ∈ Q := fun x => by rw [hQ, not_not]
  let e : {s : K // ¬ Surface.IsPlanarAt s} ≃ₜ ↥(Q ∩ K) :=
    { toFun := fun s => ⟨s.1.1, (h2 s.1).1 s.2, s.1.2⟩
      invFun := fun q => ⟨⟨q.1, q.2.2⟩, (h2 _).2 q.2.1⟩
      left_inv := fun s => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [← natCard_connectedComponents, ← FinitePieces.card_connectedComponents_congr e, h1]

/-- **The components of a neat surface** are finitely many compact connected neat surfaces. -/
theorem finite_pieces_of_isNeatSurface {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C) (hc : IsCompact C)
    (hsub : C ⊆ solidCylinder) : (pieces C).Finite ∧
      ∀ K ∈ pieces C, IsCompact K ∧ IsConnected K ∧ IsNeatSurface K := by
  have := locallyConnectedSpace_of_isNeatSurface hC hsub
  refine ⟨finite_pieces hc, fun K hK => ⟨hc.of_isClosed_subset
    (isClosed_of_mem_pieces hc.isClosed hK) (subset_of_mem_pieces hK), ?_, fun q hq => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hK
    exact isConnected_connectedComponentIn_iff.2 hx
  · have hKC := subset_of_mem_pieces hK
    have hV := (isClosed_sdiff_of_mem_pieces hc.isClosed hK).isOpen_compl
    obtain ⟨U, g, hU, hqU, hg, hdg, hCU⟩ := hC q (hKC hq)
    refine ⟨U ∩ (C \ K)ᶜ, g, hU.inter hV, ⟨hqU, fun h => h.2 hq⟩, hg, fun x hx => hdg x hx.1, ?_⟩
    ext x
    have h1 := Set.ext_iff.1 hCU x
    have h2 := @hKC x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_sdiff] at h1 ⊢
    tauto

variable {k : ℕ} {p : Fin k → ℂ} {T T' : Set ℂ} {O O' : Smoothing k} {C K : Set (ℂ × ℝ)}

/-- **The number of boundary circles of a component of a cobordism** is the number of circles that
the recorded smoothings have through the boundary points and the loops on it. -/
theorem eq_circleCount_of_isOfType (hinj : Injective p) (hC : IsCobordism (range p) T T' C)
    (hO : ∀ i, p (O.pair i) ∈ connectedComponentIn T (p i))
    (hO' : ∀ i, p (O'.pair i) ∈ connectedComponentIn T' (p i)) {γ : O.Loop → Set ℂ}
    {γ' : O'.Loop → Set ℂ} (hγ : BijOn γ univ {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1})
    (hγ' : BijOn γ' univ {K ∈ connectedComponentIn T' '' T' | K ⊆ ball 0 1}) (hK : K ∈ pieces C)
    (hpl : ∀ x : K, Surface.IsPlanarAt x ↔ ¬ (‖x.1.1‖ = 1 ∨ x.1.2 = 0 ∨ x.1.2 = 1))
    {S : Finset (Port O O')} (hS : ∀ i, Sum.inl i ∈ S ↔ {p i} ×ˢ Icc (0 : ℝ) 1 ⊆ K)
    (hS0 : ∀ l, Sum.inr (Sum.inl l) ∈ S ↔ γ l ×ˢ {(0 : ℝ)} ⊆ K)
    (hS1 : ∀ l, Sum.inr (Sum.inr l) ∈ S ↔ γ' l ×ˢ {(1 : ℝ)} ⊆ K) {g n : ℕ}
    (h : Surface.IsOfType K g n 0) : n = circleCount O O' S := by
  have h1 := inter_boundary_eq_rim hC
  have h2 : rim p T T' ⊆ C := h1 ▸ sep_subset _ _
  have h3 := subset_or_disjoint_of_mem_pieces h2 hK
  rw [← ncard_pieces_rim hinj hC.1 hC.2.1 hO hO' hγ hγ' h3 hS hS0 hS1, ← pieces_inter h3]
  refine (ncard_pieces_of_isOfType (fun x => (hpl x).trans (not_congr ?_)) h).symm
  rw [← h1]
  exact ⟨fun hx => ⟨subset_of_mem_pieces hK x.2, hx⟩, fun hx => hx.2⟩

end ComparisonTheorems.WehrliEmbedded
