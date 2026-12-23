import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Braided


open Set Topology

noncomputable section

namespace QuadrantChartAgreement

theorem euclideanQuadrant_agreement (m : ℕ) :
    range (Subtype.val : EuclideanQuadrant m → EuclideanSpace ℝ (Fin m)) =
        {x | ∀ i, 0 ≤ x i} ∧
      ∃ h : EuclideanQuadrant m ≃ₜ (Fin m → Ici (0 : ℝ)), ∀ x i, (h x i : ℝ) = x.1 i := by
  refine ⟨Subtype.range_coe_subtype, ?_⟩
  let h : EuclideanQuadrant m ≃ₜ (Fin m → Ici (0 : ℝ)) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i⟩
      invFun := fun y => ⟨WithLp.toLp 2 fun i => (y i : ℝ), fun i => (y i).2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) }
  exact ⟨h, fun x i => rfl⟩

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

theorem exists_openPartialHomeomorph_iff (U : Set X) (φ : X → EuclideanQuadrant m) {x : X}
    (hx : x ∈ U) :
    (∃ e : OpenPartialHomeomorph X (EuclideanQuadrant m), e.source = U ∧ EqOn e φ U) ↔
      IsOpen U ∧ IsOpenEmbedding (U.domRestrict φ) := by
  constructor
  · rintro ⟨e, rfl, he⟩
    refine ⟨e.open_source, ?_⟩
    have hφ : e.source.domRestrict φ = e.source.domRestrict e := by
      funext y
      exact (he y.2).symm
    rw [hφ]
    exact e.isOpenEmbedding_restrict
  · rintro ⟨hU, hφ⟩
    have : Nonempty X := ⟨x⟩
    have hinj : InjOn φ U := fun a ha b hb hab =>
      congrArg Subtype.val (hφ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv φ U)
      (continuousOn_iff_continuous_domRestrict.2 hφ.continuous) hφ.isOpenMap hU, rfl,
      fun y _ => rfl⟩

theorem exists_openPartialHomeomorph_iff_printed (U : Set X) (φ : X → EuclideanQuadrant m)
    {x : X} (hx : x ∈ U) :
    (∃ e : OpenPartialHomeomorph X (EuclideanQuadrant m), e.source = U ∧ EqOn e φ U) ↔
      IsOpen U ∧ ContinuousOn φ U ∧ IsEmbedding (U.domRestrict φ) ∧ IsOpen (φ '' U) := by
  rw [exists_openPartialHomeomorph_iff U φ hx, isOpenEmbedding_iff, range_domRestrict]
  constructor
  · rintro ⟨hU, hE, hO⟩
    exact ⟨hU, continuousOn_iff_continuous_domRestrict.2 hE.continuous, hE, hO⟩
  · rintro ⟨hU, -, hE, hO⟩
    exact ⟨hU, hE, hO⟩

theorem exists_chart_of_index_iff (U : Set X) (φ : X → EuclideanQuadrant m) {x : X}
    (hx : x ∈ U) (p : ℕ) :
    (∃ e : OpenPartialHomeomorph X (EuclideanQuadrant m),
        e.source = U ∧ EqOn e φ U ∧ e.cornerIndex x = p) ↔
      IsOpen U ∧ ContinuousOn φ U ∧ IsEmbedding (U.domRestrict φ) ∧ IsOpen (φ '' U) ∧
        Nat.card {i : Fin m // (φ x).1 i = 0} = p := by
  have hcard : ∀ e : OpenPartialHomeomorph X (EuclideanQuadrant m), EqOn e φ U →
      e.cornerIndex x = Nat.card {i : Fin m // (φ x).1 i = 0} := by
    intro e he
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, OpenPartialHomeomorph.cornerIndex,
      he hx]
  constructor
  · rintro ⟨e, hs, he, hp⟩
    obtain ⟨hU, hc, hE, hO⟩ := (exists_openPartialHomeomorph_iff_printed U φ hx).1 ⟨e, hs, he⟩
    exact ⟨hU, hc, hE, hO, (hcard e he).symm.trans hp⟩
  · rintro ⟨hU, hc, hE, hO, hp⟩
    obtain ⟨e, hs, he⟩ := (exists_openPartialHomeomorph_iff_printed U φ hx).2 ⟨hU, hc, hE, hO⟩
    exact ⟨e, hs, he, (hcard e he).trans hp⟩

theorem not_forall_exists_openPartialHomeomorph_iff_of_no_point (m : ℕ) :
    ¬ ∀ (Y : Type) [TopologicalSpace Y] (U : Set Y) (φ : Y → EuclideanQuadrant m),
      ((∃ e : OpenPartialHomeomorph Y (EuclideanQuadrant m), e.source = U ∧ EqOn e φ U) ↔
        IsOpen U ∧ IsOpenEmbedding (U.domRestrict φ)) := by
  intro h
  obtain ⟨e, -, -⟩ := (h Empty ∅ Empty.elim).2
    ⟨isOpen_empty, IsOpenEmbedding.of_isEmpty _⟩
  exact (e.symm 0).elim

end QuadrantChartAgreement
