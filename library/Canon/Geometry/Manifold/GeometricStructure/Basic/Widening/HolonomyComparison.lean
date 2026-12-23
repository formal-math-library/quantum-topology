import Canon.Geometry.Manifold.GeometricStructure.Basic


open Topology

namespace GeometricStructure.Sanity

theorem loopTrans_one_apply {M : Type*} [TopologicalSpace M] {x : M} (z : UniversalCover M x) :
    UniversalCover.loopTrans 1 z = z := by
  obtain ⟨y, c⟩ := z
  show (⟨y, (Path.Homotopic.Quotient.refl x).trans c⟩ : UniversalCover M x) = ⟨y, c⟩
  rw [Path.Homotopic.Quotient.refl_trans]

theorem loopTrans_mul_apply {M : Type*} [TopologicalSpace M] {x : M}
    (g h : FundamentalGroup.Concat M x) (z : UniversalCover M x) :
    UniversalCover.loopTrans (g * h) z =
      UniversalCover.loopTrans g (UniversalCover.loopTrans h z) := by
  obtain ⟨y, c⟩ := z
  show (⟨y, ((FundamentalGroup.toPath g.unop).trans (FundamentalGroup.toPath h.unop)).trans c⟩ :
      UniversalCover M x) = ⟨y, (FundamentalGroup.toPath g.unop).trans
        ((FundamentalGroup.toPath h.unop).trans c)⟩
  rw [Path.Homotopic.Quotient.trans_assoc]

theorem continuous_loopTrans {M : Type*} [TopologicalSpace M] {x : M}
    (g : FundamentalGroup.Concat M x) :
    Continuous (UniversalCover.loopTrans g : UniversalCover M x → UniversalCover M x) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s ⟨U, y, c, hU, hy, rfl⟩
  have key₁ : ∀ {w : M} (γ : Path.Homotopic.Quotient x x) (z : Path.Homotopic.Quotient x w),
      γ.symm.trans (γ.trans z) = z := fun γ z => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have key₂ : ∀ {u w : M} (γ : Path.Homotopic.Quotient x x) (c : Path.Homotopic.Quotient x u)
      (m : Path.Homotopic.Quotient u w), γ.trans ((γ.symm.trans c).trans m) = c.trans m :=
    fun γ c m => by
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hpre : UniversalCover.loopTrans g ⁻¹' UniversalCover.basicSet U c =
      UniversalCover.basicSet U ((FundamentalGroup.toPath g.unop).symm.trans c) := by
    ext ⟨z₁, z₂⟩
    constructor
    · rintro ⟨η, hη, h⟩
      refine ⟨η, hη, ?_⟩
      change (FundamentalGroup.toPath g.unop).trans z₂ =
        c.trans (Path.Homotopic.Quotient.mk (η : Path y z₁)) at h
      change z₂ = ((FundamentalGroup.toPath g.unop).symm.trans c).trans
        (Path.Homotopic.Quotient.mk (η : Path y z₁))
      rw [Path.Homotopic.Quotient.trans_assoc, ← h]
      exact (key₁ _ z₂).symm
    · rintro ⟨η, hη, h⟩
      refine ⟨η, hη, ?_⟩
      change z₂ = ((FundamentalGroup.toPath g.unop).symm.trans c).trans
        (Path.Homotopic.Quotient.mk (η : Path y z₁)) at h
      change (FundamentalGroup.toPath g.unop).trans z₂ =
        c.trans (Path.Homotopic.Quotient.mk (η : Path y z₁))
      rw [h]
      exact key₂ _ _ _
  rw [hpre]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨U, y, _, hU, hy, rfl⟩

theorem exists_deck_loopTrans {M : Type*} [TopologicalSpace M] {x : M}
    (g : FundamentalGroup.Concat M x) :
    ∃ T : deckTransformations (UniversalCover.proj : UniversalCover M x → M),
      ∀ z, (T : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z :=
  ⟨⟨{ toFun := UniversalCover.loopTrans g
      invFun := UniversalCover.loopTrans g⁻¹
      left_inv := fun z => by
        rw [← loopTrans_mul_apply, inv_mul_cancel, loopTrans_one_apply]
      right_inv := fun z => by
        rw [← loopTrans_mul_apply, mul_inv_cancel, loopTrans_one_apply]
      continuous_toFun := continuous_loopTrans g
      continuous_invFun := continuous_loopTrans g⁻¹ }, rfl⟩, fun _ => rfl⟩

theorem isHolonomyRep_of_isHolonomy {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] (S : GXStructure G X M) {x : M}
    (D : UniversalCover M x → X)
    (ρ : deckTransformations (UniversalCover.proj : UniversalCover M x → M) →* G)
    (H : FundamentalGroup.Concat M x →* G)
    (hρH : ∀ (g : FundamentalGroup.Concat M x)
      (T : deckTransformations (UniversalCover.proj : UniversalCover M x → M)),
      (∀ z, (T : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z) →
        ρ T = H g)
    (h : S.IsHolonomy UniversalCover.proj D ρ) : S.IsHolonomyRep D H := by
  refine ⟨h.1, fun g z => ?_⟩
  obtain ⟨T, hT⟩ := exists_deck_loopTrans g
  rw [← hT z, h.2 T z, hρH g T hT]

theorem isHolonomyRep_iff_isHolonomy {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] (S : GXStructure G X M) {x : M}
    (D : UniversalCover M x → X)
    (ρ : deckTransformations (UniversalCover.proj : UniversalCover M x → M) →* G)
    (H : FundamentalGroup.Concat M x →* G)
    (hρH : ∀ (g : FundamentalGroup.Concat M x)
      (T : deckTransformations (UniversalCover.proj : UniversalCover M x → M)),
      (∀ z, (T : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z) →
        ρ T = H g)
    (hsurj : ∀ T : deckTransformations (UniversalCover.proj : UniversalCover M x → M),
      ∃ g : FundamentalGroup.Concat M x,
        ∀ z, (T : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z) :
    S.IsHolonomyRep D H ↔ S.IsHolonomy UniversalCover.proj D ρ := by
  refine ⟨fun h => ⟨h.1, fun T e => ?_⟩, isHolonomyRep_of_isHolonomy S D ρ H hρH⟩
  obtain ⟨g, hg⟩ := hsurj T
  rw [hg e, h.2 g e, hρH g T hg]

theorem exists_loopTrans_eq_of_isCoveringMap {M : Type*} [TopologicalSpace M] {x : M}
    [PreconnectedSpace (UniversalCover M x)]
    (hcov : IsCoveringMap (UniversalCover.proj : UniversalCover M x → M))
    (T : deckTransformations (UniversalCover.proj : UniversalCover M x → M)) :
    ∃ g : FundamentalGroup.Concat M x,
      ∀ z, (T : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z := by
  have key : ∀ w : UniversalCover M x, w.1 = x →
      ∃ g : FundamentalGroup.Concat M x,
        UniversalCover.loopTrans g (UniversalCover.basepoint x) = w := by
    rintro ⟨y, c⟩ (rfl : y = x)
    refine ⟨MulOpposite.op (FundamentalGroup.fromPath c), ?_⟩
    show (⟨y, (FundamentalGroup.toPath (FundamentalGroup.fromPath c)).trans
      (Path.Homotopic.Quotient.refl y)⟩ : UniversalCover M y) = ⟨y, c⟩
    rw [Path.Homotopic.Quotient.trans_refl]
  obtain ⟨g, hg⟩ := key ((T : UniversalCover M x ≃ₜ UniversalCover M x)
    (UniversalCover.basepoint x)) (congrFun T.2 (UniversalCover.basepoint x))
  refine ⟨g, fun z => ?_⟩
  have hT := hcov.eq_of_comp_eq (T : UniversalCover M x ≃ₜ UniversalCover M x).continuous
    (continuous_loopTrans g) (T.2.trans rfl) (UniversalCover.basepoint x) hg.symm
  exact congrFun hT z

theorem isHolonomyRep_iff_isHolonomy_of_isCoveringMap {G X M : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [TopologicalSpace M] (S : GXStructure G X M) {x : M}
    [PreconnectedSpace (UniversalCover M x)]
    (hcov : IsCoveringMap (UniversalCover.proj : UniversalCover M x → M))
    (D : UniversalCover M x → X)
    (ρ : deckTransformations (UniversalCover.proj : UniversalCover M x → M) →* G)
    (H : FundamentalGroup.Concat M x →* G)
    (hρH : ∀ (g : FundamentalGroup.Concat M x)
      (T : deckTransformations (UniversalCover.proj : UniversalCover M x → M)),
      (∀ z, (T : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z) →
        ρ T = H g) :
    S.IsHolonomyRep D H ↔ S.IsHolonomy UniversalCover.proj D ρ :=
  isHolonomyRep_iff_isHolonomy S D ρ H hρH (exists_loopTrans_eq_of_isCoveringMap hcov)

theorem eq_one_of_loopTrans_eq {M : Type*} [TopologicalSpace M] {x : M}
    (g : FundamentalGroup.Concat M x) (z : UniversalCover M x)
    (h : UniversalCover.loopTrans g z = z) : g = 1 := by
  obtain ⟨y, c⟩ := z
  have h2 : (⟨y, (FundamentalGroup.toPath g.unop).trans c⟩ :
      Σ y : M, Path.Homotopic.Quotient x y) = ⟨y, c⟩ := h
  have h' : (FundamentalGroup.toPath g.unop).trans c = c := eq_of_heq (Sigma.mk.inj h2).2
  have h3 : FundamentalGroup.toPath g.unop = Path.Homotopic.Quotient.refl x := by
    calc FundamentalGroup.toPath g.unop
        = (FundamentalGroup.toPath g.unop).trans (c.trans c.symm) := by
          rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
      _ = ((FundamentalGroup.toPath g.unop).trans c).trans c.symm := by
        rw [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.refl x := by rw [h', Path.Homotopic.Quotient.trans_symm]
  exact MulOpposite.unop_injective h3

theorem exists_mulEquiv_deck_of_isCoveringMap {M : Type*} [TopologicalSpace M] {x : M}
    [PreconnectedSpace (UniversalCover M x)]
    (hcov : IsCoveringMap (UniversalCover.proj : UniversalCover M x → M)) :
    ∃ e : FundamentalGroup.Concat M x ≃*
        deckTransformations (UniversalCover.proj : UniversalCover M x → M),
      ∀ g z, (e g : UniversalCover M x ≃ₜ UniversalCover M x) z = UniversalCover.loopTrans g z := by
  let φ : FundamentalGroup.Concat M x →*
      deckTransformations (UniversalCover.proj : UniversalCover M x → M) :=
    { toFun := fun g => ⟨{ toFun := UniversalCover.loopTrans g
                           invFun := UniversalCover.loopTrans g⁻¹
                           left_inv := fun z => by
                             rw [← loopTrans_mul_apply, inv_mul_cancel, loopTrans_one_apply]
                           right_inv := fun z => by
                             rw [← loopTrans_mul_apply, mul_inv_cancel, loopTrans_one_apply]
                           continuous_toFun := continuous_loopTrans g
                           continuous_invFun := continuous_loopTrans g⁻¹ }, rfl⟩
      map_one' := Subtype.ext (Homeomorph.ext loopTrans_one_apply)
      map_mul' := fun g h => Subtype.ext (Homeomorph.ext (loopTrans_mul_apply g h)) }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun g hg => ?_
    refine eq_one_of_loopTrans_eq g (UniversalCover.basepoint x) ?_
    exact congrArg (fun T : deckTransformations
      (UniversalCover.proj : UniversalCover M x → M) =>
        (T : UniversalCover M x ≃ₜ UniversalCover M x) (UniversalCover.basepoint x)) hg
  have hsurj : Function.Surjective φ := fun T => by
    obtain ⟨g, hg⟩ := exists_loopTrans_eq_of_isCoveringMap hcov T
    exact ⟨g, Subtype.ext (Homeomorph.ext fun z => (hg z).symm)⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

end GeometricStructure.Sanity
