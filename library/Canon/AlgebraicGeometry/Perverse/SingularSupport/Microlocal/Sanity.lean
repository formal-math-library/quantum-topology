import Canon.AlgebraicGeometry.Perverse.SingularSupport.Microlocal
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.ZeroSection

universe w v u u'

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction AlgebraicGeometry

namespace MicrolocalSanity

open ComplementaryLemmas

section SingularSupport

variable {k : Type u} [Field k] {𝒞 : SheafTheoreticContext.{w, v, u} k} (D : 𝒞.TestPairs)
  {X : Over (Spec (.of k))}

/-- The empty set of cotangent vectors is conical. -/
theorem isConical_empty : MicrolocalSheafTheory.IsConical (∅ : Set (CotangentVector X)) :=
  fun _ h => h.elim

/-- `SS(F)` lies in every closed conical set on which `F` is micro-supported.
Catalogue: rt-def-singular-support-7. -/
theorem singularSupport_subset {F : 𝒞.Shv X} {C : Set (CotangentVector X)} (hC : IsClosed C)
    (hCc : MicrolocalSheafTheory.IsConical C) (hF : D.IsMicroSupportedOn F C) :
    D.singularSupport F ⊆ C :=
  Set.sInter_subset_of_mem ⟨hC, hCc, hF⟩

/-- The zero sheaf has empty singular support: every test pair is `0`-acyclic, so `0` is
micro-supported on `∅`. Catalogue: rt-def-singular-support-7. -/
theorem singularSupport_eq_empty_of_isZero {F : 𝒞.Shv X} (hF : IsZero F) :
    D.singularSupport F = ∅ :=
  Set.subset_empty_iff.1 (singularSupport_subset D isClosed_empty isConical_empty
    fun _ _ _ _ _ _ => Functor.map_isZero _ (Functor.map_isZero _ hF))

/-- `(𝟙_X)^*` kills no nonzero sheaf (so `h^* = 0` is not a `TestPairs` instance unless
`Shv(X) = 0`). Catalogue: rt-def-singular-support-7. -/
theorem not_isZero_inverseImage_id {F : 𝒞.Shv X} (hF : ¬ IsZero F) :
    ¬ IsZero ((D.inverseImage (𝟙 X)).obj F) :=
  fun h => hF (h.of_iso ((D.inverseImageId X).app F).symm)

/-- The zero sheaf lies in `SHV_Λ(X)` for every conical Lagrangian `Λ`.
Catalogue: rt-def-singular-support-7. -/
theorem withSingularSupport_of_isZero
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ})
    {F : 𝒞.Shv X} (hF : IsZero F) : D.withSingularSupport Λ F := by
  change D.singularSupport F ⊆ Λ.1
  rw [singularSupport_eq_empty_of_isZero D hF]
  exact Set.empty_subset _

/-- `Shv_Λ(X)` consists of constructible objects of `SHV_Λ(X)`.
Catalogue: rt-def-singular-support-7. -/
theorem constr_and_withSingularSupport_of_constrWithSingularSupport
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ})
    {F : 𝒞.Shv X} (hF : D.constrWithSingularSupport Λ F) :
    𝒞.constr X F ∧ D.withSingularSupport Λ F :=
  ⟨hF.1, hF.2⟩

/-- A conical Lagrangian set is closed. -/
theorem isClosed_of_isConicalLagrangian {Λ : Set (CotangentVector X)}
    (hΛ : MicrolocalSheafTheory.IsConicalLagrangian Λ) : IsClosed Λ := by
  obtain ⟨-, n, Z, i, hZ, -, rfl⟩ := hΛ
  refine LocallyFinite.isClosed_iUnion (LocallyFinite.closure ?_) fun _ => isClosed_closure
  -- the conormals lie over the locally finite family of the `Zⱼ`, and `T*X → X` is continuous
  have hcont : Continuous fun v : CotangentVector X => v.point.image := by
    refine continuous_iSup_dom.2 fun Y => continuous_iSup_dom.2 fun g =>
      continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 ?_
    letI : TopologicalSpace (RationalPoint Y) := RationalPoint.zariskiTopology Y
    have hY : Continuous fun x : RationalPoint Y => x.image := continuous_induced_dom
    refine Continuous.congr ((Scheme.Hom.continuous g.left).comp hY) fun x => ?_
    first
      | rfl
      | simp [RationalPoint.image]
  refine LocallyFinite.subset (hZ.preimage_continuous hcont) fun j => ?_
  rintro _ ⟨q, -, rfl⟩
  refine ⟨q.pullback.point.image, ?_⟩
  first
    | rfl
    | simp [RationalPoint.image, CotangentVectorAlong.vector, CotangentVectorAlong.pullback]

section Smooth

variable [IsAlgClosed k] [Smooth X.hom]

/-- For `X` smooth, every sheaf is micro-supported on the theory's `SingSupp(F)`: a
`SingSupp(F)`-transversal test pair `(h, f)` has `df` avoiding `SingSupp(h^*F) ⊆ h°SingSupp(F)`, so
`Φ_f(h^*F) ≅ 0`. Catalogue: rt-def-singular-support-7. -/
theorem isMicroSupportedOn_singSupp (F : 𝒞.Shv X) : D.IsMicroSupportedOn F (𝒞.singSupp F) :=
  fun _ h f _ ht hf => D.isZero_vanishingCycles f _ fun x hx =>
    hf x (D.singSupp_inverseImage_subset h F ht hx)

/-- `SingSupp(F) ⊆ SS(F)` for `X` smooth (non-vanishing at characteristic points).
Catalogue: rt-def-singular-support-7. -/
theorem singSupp_subset_singularSupport (F : 𝒞.Shv X) : 𝒞.singSupp F ⊆ D.singularSupport F := by
  intro ξ hξ
  rw [SheafTheoreticContext.TestPairs.singularSupport, Set.mem_sInter]
  rintro C ⟨hC, hCc, hF⟩
  by_contra hξC
  obtain ⟨U, h, f, hs, ht, hf, hne⟩ := D.exists_not_isZero_of_mem_singSupp F hC hCc hξ hξC
  exact hne (hF h f hs ht hf)

/-- Test (decision): for `X` smooth and `C` closed conical, `F` is micro-supported on `C` iff
`SingSupp(F) ⊆ C`: it fails on every `C` missing a covector of `SingSupp(F)`.
Catalogue: rt-def-singular-support-7. -/
theorem isMicroSupportedOn_iff (F : 𝒞.Shv X) {C : Set (CotangentVector X)} (hC : IsClosed C)
    (hCc : MicrolocalSheafTheory.IsConical C) :
    D.IsMicroSupportedOn F C ↔ 𝒞.singSupp F ⊆ C := by
  refine ⟨fun hF => (singSupp_subset_singularSupport D F).trans
    (singularSupport_subset D hC hCc hF), fun hsub _ h f hs ht hf => ?_⟩
  exact isMicroSupportedOn_singSupp D F h f hs (fun q hq h0 => ht q (hsub hq) h0)
    fun x hx => hf x (Set.image_mono (Set.preimage_mono hsub) hx)

/-- Beilinson's `SS(F)` is the theory's `SingSupp(F)` for `X` smooth and `F` constructible.
Catalogue: rt-def-singular-support-7. -/
theorem singularSupport_eq_singSupp {F : 𝒞.Shv X} (hF : IsHomCoproductCompact F) :
    D.singularSupport F = 𝒞.singSupp F :=
  (singularSupport_subset D (𝒞.isClosed_singSupp F hF) (𝒞.conical_singSupp F)
    (isMicroSupportedOn_singSupp D F)).antisymm (singSupp_subset_singularSupport D F)

/-- For `X` smooth, `SS(F)` lies in a closed conical `C` exactly if `SingSupp(F)` does, whether `F`
is constructible or not. Catalogue: rt-def-singular-support-7. -/
theorem singularSupport_subset_iff (F : 𝒞.Shv X) {C : Set (CotangentVector X)} (hC : IsClosed C)
    (hCc : MicrolocalSheafTheory.IsConical C) :
    D.singularSupport F ⊆ C ↔ 𝒞.singSupp F ⊆ C :=
  ⟨(singSupp_subset_singularSupport D F).trans, fun h =>
    singularSupport_subset D hC hCc ((isMicroSupportedOn_iff D F hC hCc).2 h)⟩

/-- For `X` smooth, a lisse `F` (`SingSupp(F)` in the zero section) which is nonzero at
every point (`SingSupp(F)` is the whole zero section) has `SS(F)` equal to the zero section of
`T*X`. Catalogue: rt-def-singular-support-7. -/
theorem singularSupport_eq_zeroSection_of_lisse {F : 𝒞.Shv X}
    (hF : 𝒞.singSupp F = CotangentVector.zeroSection X) :
    D.singularSupport F = CotangentVector.zeroSection X :=
  ((singularSupport_subset_iff D F CotangentVector.isClosed_zeroSection
    (hF ▸ 𝒞.conical_singSupp F)).2 hF.le).antisymm
      (hF.ge.trans (singSupp_subset_singularSupport D F))

/-- `Φ_f` kills no sheaf at a characteristic point (so `Φ_f = 𝟭` fails the vanishing law, and
`Φ_f = 0` the non-vanishing law, once `SingSupp(F) ≠ ∅`): for `X` smooth, `ξ ∈ SingSupp(F)` gives a
test pair `(h, f)` with `Φ_f(h^*F) ≠ 0`. Catalogue: rt-def-singular-support-7. -/
theorem exists_not_isZero_of_mem_singSupp {F : 𝒞.Shv X} {ξ : CotangentVector X}
    (hξ : ξ ∈ 𝒞.singSupp F) :
    ∃ (U : Over (Spec (.of k))) (h : U ⟶ X) (f : Γ(U.left, ⊤)),
      ¬ IsZero ((D.vanishingCycles f).obj ((D.inverseImage h).obj F)) := by
  obtain ⟨U, h, f, -, -, -, hne⟩ := D.exists_not_isZero_of_mem_singSupp F isClosed_empty
    isConical_empty hξ (Set.notMem_empty ξ)
  exact ⟨U, h, f, hne⟩

/-- For `X` smooth, `SHV_Λ(X)` consists exactly of the `F` with `SingSupp(F) ⊆ Λ`.
Catalogue: rt-def-singular-support-7. -/
theorem withSingularSupport_iff
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ})
    (F : 𝒞.Shv X) : D.withSingularSupport Λ F ↔ 𝒞.singSupp F ⊆ Λ.1 :=
  singularSupport_subset_iff D F (isClosed_of_isConicalLagrangian Λ.2) Λ.2.1

/-- For `X` smooth, `Shv_Λ(X)` is the library's `Shv_Λ(X)_constr` (`constrWithSingSupp`, AGKRRV
§E.5.5): the constructible `F` with `SingSupp(F) ⊆ Λ`. Catalogue: rt-def-singular-support-7. -/
theorem constrWithSingularSupport_eq
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ}) :
    D.constrWithSingularSupport Λ = 𝒞.constrWithSingSupp X Λ.1 :=
  funext fun F => propext (and_congr_right fun _ => withSingularSupport_iff D Λ F)

/-- Exclusion: for `X` smooth, a covector of `SingSupp(F)` outside `Λ` puts `F` outside
`SHV_Λ(X)`. Catalogue: rt-def-singular-support-7. -/
theorem not_withSingularSupport_of_mem_singSupp
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ})
    {F : 𝒞.Shv X} {ξ : CotangentVector X} (hξ : ξ ∈ 𝒞.singSupp F) (hξΛ : ξ ∉ Λ.1) :
    ¬ D.withSingularSupport Λ F :=
  fun hF => hξΛ ((withSingularSupport_iff D Λ F).1 hF hξ)

end Smooth

end SingularSupport

section Perverse

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k) (Y : Over (Spec (.of k)))

/-- `N = {0}` (the zero section) recovers the lisse perverse sheaves `Perv^lisse(Y)`.
Catalogue: rt-def-perverse-sheaves-prescribed-singular-support. -/
theorem perverseWithSingSupp_zeroSection (h : IsClosed (CotangentVector.zeroSection Y) ∧
      MicrolocalSheafTheory.IsConical (CotangentVector.zeroSection Y)) :
    P.perverseWithSingSupp Y ⟨_, h⟩ = P.perverseLisse Y :=
  rfl

/-- For `k` algebraically closed and `Y` of finite type, `Perv_∅(Y) = 0`: an object with empty
singular support is zero.
Catalogue: rt-def-perverse-sheaves-prescribed-singular-support. -/
theorem isZero_of_perverseWithSingSupp_empty [IsAlgClosed k] [LocallyOfFiniteType Y.hom]
    [CompactSpace Y.left] (F : P.Shv Y)
    (hF : P.perverseWithSingSupp Y ⟨∅, isClosed_empty, isConical_empty⟩ F) : IsZero F :=
  P.isZero_of_singSupp_eq_empty (Set.subset_empty_iff.1 hF.2.2.2)

end Perverse

section QuasiSmooth

variable (Y : QuasiSmoothMicrolocalData.{w, v, u}) {M : Type*} [Category.{v} M] [Preadditive M]
  [MonoidalLeftAction Y.H M]

omit [Preadditive M] in
/-- The unit of `𝒪(T*[1]Y)` acts on every `F` as the identity (through `𝟙 ≅ 𝟙[0]`).
Catalogue: rt-con-singular-support-2. -/
theorem smulId_one (F : M) :
    Y.smulId F ⟨1, SetLike.GradedOne.one_mem⟩ ≫ ((shiftFunctorZero Y.H ℤ).hom.app _ ⊵ₗ F) ≫
      (λₗ F).hom = 𝟙 F := by
  simp only [QuasiSmoothMicrolocalData.smulId, Y.act_one, ShiftedHom.mk₀, shiftFunctorZero',
    eqToIso_refl, Iso.refl_trans, Category.id_comp, Category.assoc]
  rw [← comp_actionHomLeft_assoc, Iso.inv_hom_id_app]
  simp only [Functor.id_obj, id_actionHomLeft, Category.id_comp, Iso.inv_hom_id]

/-- For an additive action, `a ↦ a · id_F` is additive on each `𝒪(T*[1]Y)_n`.
Catalogue: rt-con-singular-support-2. -/
theorem smulId_add [∀ F : M, (actionRight Y.H F).Additive] (F : M) {n : ℤ}
    (a b : Y.grading n) : Y.smulId F (a + b) = Y.smulId F a + Y.smulId F b := by
  have h := (actionRight Y.H F).map_add (f := (Y.act n a : 𝟙_ Y.H ⟶ (𝟙_ Y.H)⟦n⟧))
    (g := (Y.act n b : 𝟙_ Y.H ⟶ (𝟙_ Y.H)⟦n⟧))
  simp only [QuasiSmoothMicrolocalData.smulId, map_add, ← Preadditive.comp_add]
  exact congrArg _ h

variable [∀ F : M, (actionRight Y.H F).Additive]

/-- A crystal of categories (the fibre coordinates of `T*[1]Y`, the homogeneous elements
of positive degree, act by zero) has singular support in the zero section `Y ⊆ T*[1]Y`, whose
ideal the law `zeroSectionIdeal_eq` pins. Catalogue: rt-con-singular-support-2. -/
theorem singSupp_subset_zeroLocus_of_crystal
    (hM : ∀ n : ℤ, 0 < n → ∀ (a : Y.grading n) (F : M),
      ((Y.act n a : 𝟙_ Y.H ⟶ (𝟙_ Y.H)⟦n⟧) ⊵ₗ F) = 0) :
    Y.singSupp M ⊆ PrimeSpectrum.zeroLocus (Y.zeroSectionIdeal.toIdeal : Set Y.A) := by
  intro p hp
  obtain ⟨F, hF⟩ := Set.mem_iUnion.1 hp
  intro x hx
  apply hF
  rw [Y.zeroSectionIdeal_eq] at hx
  refine (Ideal.span_le (I := (Y.annihilator F).toIdeal)).2 ?_ hx
  rintro a ⟨n, hn, ha⟩
  exact Ideal.subset_span ⟨n, ha, by
    simp only [QuasiSmoothMicrolocalData.smulId, hM n hn ⟨a, ha⟩ F, comp_zero]⟩

/-- A zero object has empty microlocal support. Catalogue:
rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem microlocalSupport_eq_empty_of_isZero {F : M} (hF : IsZero F) :
    Y.microlocalSupport F = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (hp (Ideal.subset_span ⟨0, SetLike.GradedOne.one_mem, hF.eq_of_src _ 0⟩)))

/-- An `H(Y)`-module all of whose objects are zero has empty singular support.
Catalogue: rt-con-singular-support-2. -/
theorem singSupp_eq_empty_of_forall_isZero (hM : ∀ F : M, IsZero F) : Y.singSupp M = ∅ :=
  Set.iUnion_eq_empty.2 fun F => microlocalSupport_eq_empty_of_isZero Y (hM F)

omit [Preadditive M] [∀ F : M, (actionRight Y.H F).Additive] in
/-- `End_{H(Y)}(F)` is the internal endomorphism object: `Hom(h, End_{H(Y)}(F)) ≃ Hom(h ⊙ F, F)`.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem nonempty_hom_chainMicrolocalization_equiv (F : M) [(Y.endFunctor F).IsRepresentable]
    (h : Y.H) : Nonempty ((h ⟶ Y.chainMicrolocalization F) ≃ (h ⊙ₗ F ⟶ F)) :=
  ⟨(Y.endFunctor F).representableBy.homEquiv⟩

omit [Preadditive M] [∀ F : M, (actionRight Y.H F).Additive] in
/-- The global sections of `End_{H(Y)}(F)` are the endomorphisms of `F`:
`Hom(𝟙, End_{H(Y)}(F)) ≃ End(F)`. Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem nonempty_unit_hom_chainMicrolocalization_equiv (F : M)
    [(Y.endFunctor F).IsRepresentable] :
    Nonempty ((𝟙_ Y.H ⟶ Y.chainMicrolocalization F) ≃ (F ⟶ F)) := by
  let e : (𝟙_ Y.H ⊙ₗ F ⟶ F) ≃ (F ⟶ F) :=
    ⟨fun g => (λₗ F).inv ≫ g, fun g => (λₗ F).hom ≫ g,
      fun g => by simp only [Iso.hom_inv_id_assoc], fun g => by simp only [Iso.inv_hom_id_assoc]⟩
  exact ⟨(Y.endFunctor F).representableBy.homEquiv.trans e⟩

section MonObj

omit [Preadditive M] [∀ F : M, (actionRight Y.H F).Additive]

variable {F : M} {E : Y.H} (e : ∀ h : Y.H, (h ⟶ E) ≃ (h ⊙ₗ F ⟶ F))
  (he : ∀ {h h' : Y.H} (f : h ⟶ h') (g : h' ⟶ E), e h (f ≫ g) = (f ⊵ₗ F) ≫ e h' g)

/-- The unit of `End_{H(Y)}(F)` corresponds to `λ_F : 𝟙 ⊙ F ⟶ F`.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem monObjOfHomEquiv_one :
    e _ (Y.monObjOfHomEquiv e he).one = (λₗ F).hom :=
  (e _).apply_symm_apply _

/-- The multiplication of `End_{H(Y)}(F)` corresponds to `α ≫ E ⊴ ev ≫ ev`.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem monObjOfHomEquiv_mul :
    e _ (Y.monObjOfHomEquiv e he).mul = (αₗ E E F).hom ≫ E ⊴ₗ e E (𝟙 E) ≫ e E (𝟙 E) :=
  (e _).apply_symm_apply _

/-- `Hom(𝟙, End_{H(Y)}(F)) ≃ End(F)` is multiplicative: the product `s · t = λ⁻¹ ≫ (s ⊗ t) ≫ μ`
of global sections goes to the composite `t` then `s` of endomorphisms, and the unit to `𝟙 F`.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem monObjOfHomEquiv_unit_hom_mul (s t : 𝟙_ Y.H ⟶ E) :
    letI := Y.monObjOfHomEquiv e he
    (λₗ F).inv ≫ e _ ((λ_ (𝟙_ Y.H)).inv ≫ (s ⊗ₘ t) ≫ MonObj.mul) =
      ((λₗ F).inv ≫ e _ t) ≫ ((λₗ F).inv ≫ e _ s) := by
  have hg : ∀ {h : Y.H} (g : h ⟶ E), e h g = (g ⊵ₗ F) ≫ e E (𝟙 E) := fun g => by
    rw [← he, Category.comp_id]
  have h2 := monObjOfHomEquiv_mul Y e he
  rw [hg] at h2
  have nat := actionAssocIso_hom_naturality s t (𝟙 F)
  rw [hg, hg t, hg s]
  have hu : (λ_ (𝟙_ Y.H)).inv ⊵ₗ F ≫ (αₗ (𝟙_ Y.H) (𝟙_ Y.H) F).hom = (λₗ (𝟙_ Y.H ⊙ₗ F)).inv := by
    rw [← cancel_mono (λₗ (𝟙_ Y.H ⊙ₗ F)).hom, Iso.inv_hom_id, Category.assoc,
      ← leftUnitor_actionHom, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]
  simp only [comp_actionHomLeft, Category.assoc, h2]
  rw [← actionHom_id (s ⊗ₘ t), reassoc_of% nat, actionHom_id t, actionHom_def'_assoc,
    ← action_exchange_assoc, ← actionHomRight_comp_assoc, reassoc_of% hu,
    actionUnitIso_inv_naturality_assoc]
  simp only [Category.assoc]

omit [Preadditive M] [∀ F : M, (actionRight Y.H F).Additive] in
/-- The unit `𝟙 ⟶ End_{H(Y)}(F)` of the algebra object corresponds to `λ_F` under
`Hom(𝟙, End_{H(Y)}(F)) ≃ Hom(𝟙 ⊙ F, F)`. Catalogue:
rt-con-chain-level-microlocalization-algebra-end-h. -/
theorem homEquiv_one_chainMicrolocalization (F : M) [(Y.endFunctor F).IsRepresentable] :
    (Y.endFunctor F).representableBy.homEquiv (MonObj.one : _ ⟶ Y.chainMicrolocalization F) =
      (λₗ F).hom :=
  monObjOfHomEquiv_one Y _ fun f g => (Y.endFunctor F).representableBy.homEquiv_comp f g

end MonObj

end QuasiSmooth

end MicrolocalSanity
