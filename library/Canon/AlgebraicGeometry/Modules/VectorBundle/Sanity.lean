import Canon.AlgebraicGeometry.Modules.VectorBundle
import Canon.ClassicalLanglands.Picard.LineBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Data.ZMod.Basic

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- Being a vector bundle is invariant under isomorphism of `O_X`-modules. -/
theorem Modules.IsVectorBundle.of_iso {M N : X.Modules} (e : M ≅ N) (h : M.IsVectorBundle) :
    N.IsVectorBundle := by
  obtain ⟨q, hq, hf⟩ := h
  let e' : Iso (C := SheafOfModules.{u} X.ringCatSheaf) M N := e
  let f (i : q.I) := (SheafOfModules.overFunctor X.ringCatSheaf (q.X i)).mapIso e'
  have hp (i : q.I) : Epi (f i).hom := @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (f i))
  let q' : SheafOfModules.LocalGeneratorsData.{u} (N : SheafOfModules.{u} X.ringCatSheaf) :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i => (q.generators i).ofEpi (f i).hom }
  refine ⟨q', ?_, ?_⟩
  · constructor
    intro i
    change IsIso ((q.generators i).ofEpi (f i).hom).π
    rw [SheafOfModules.GeneratingSections.ofEpi_π (q.generators i) (f i).hom]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hq.isIso i) (Iso.isIso_hom (f i))
  · constructor
    intro i
    exact ⟨(hf.isFiniteType i).finite⟩

/-- A vector bundle is a locally free sheaf (of some rank) that is of finite type: the definition
implies the conjunction of Mathlib's `IsLocallyFree` and `IsFiniteType`. -/
theorem Modules.IsVectorBundle.isLocallyFree_and_isFiniteType {M : X.Modules}
    (h : M.IsVectorBundle) :
    SheafOfModules.IsLocallyFree (M : SheafOfModules.{u} X.ringCatSheaf) ∧
      SheafOfModules.IsFiniteType (M : SheafOfModules.{u} X.ringCatSheaf) := by
  obtain ⟨q, hq, hf⟩ := h
  refine ⟨q.isLocallyFree, ?_⟩
  constructor
  exact ⟨q, hf⟩

/-- The free sheaf `O_X^I` on a finite set `I` is a vector bundle. -/
theorem Modules.isVectorBundle_free (I : Type u) [Finite I] :
    Modules.IsVectorBundle (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) := by
  refine ⟨(SheafOfModules.free.generatingSections I).localGeneratorsData, inferInstance, ?_⟩
  constructor
  intro
  exact ⟨inferInstanceAs (Finite I)⟩

/-- The zero sheaf is a vector bundle (of rank `0`). -/
theorem Modules.isVectorBundle_of_isZero {M : X.Modules} (hM : IsZero M) : M.IsVectorBundle := by
  have h0 : IsZero (C := SheafOfModules.{u} X.ringCatSheaf) (SheafOfModules.free PEmpty.{u + 1}) :=
    (isColimitEquivIsInitialOfIsEmpty _ _ (SheafOfModules.isColimitFreeCofan PEmpty.{u + 1})).isZero
  exact (Modules.isVectorBundle_free PEmpty.{u + 1}).of_iso (h0.iso hM)

/-- Every object of `Vect(X)` is a sheaf of finite type. -/
theorem VectorBundles.isFiniteType_obj (E : X.VectorBundles) :
    SheafOfModules.IsFiniteType.{u, u, u} (E.obj : SheafOfModules.{u} X.ringCatSheaf) :=
  E.property.isLocallyFree_and_isFiniteType.2

/-- `Vect(X)` is replete in `X.Modules`: an `O_X`-module isomorphic to a vector bundle is one. -/
instance Modules.IsVectorBundle.isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (Modules.IsVectorBundle (X := X)) where
  of_iso e h := h.of_iso e

/-- A surjective morphism of vector bundles is strict (its cokernel is `0`). -/
theorem VectorBundles.isStrict_of_epi {E F : X.VectorBundles} (u : E ⟶ F) [Epi u.hom] :
    VectorBundles.IsStrict u :=
  Modules.isVectorBundle_of_isZero (isZero_cokernel_of_epi u.hom)

/-- A morphism from the zero bundle to a vector bundle `E` is strict: its cokernel is `E`. -/
theorem VectorBundles.isStrict_of_isZero_source {Z E : X.VectorBundles} (hZ : IsZero Z.obj)
    (u : Z ⟶ E) : VectorBundles.IsStrict u := by
  have h0 : u.hom = 0 := hZ.eq_of_src _ _
  exact E.property.of_iso ((cokernelIsoOfEq h0).trans cokernelZeroIsoTarget).symm

/-- The sheaf of `ℤ/2` on `Spec ℤ`, which one section generates, is not a vector bundle. -/
theorem Modules.not_isVectorBundle_zmod_two :
    ¬ Modules.IsVectorBundle (tilde (R := CommRingCat.of ℤ) (ModuleCat.of ℤ (ZMod 2))) := by
  intro h
  let R := CommRingCat.of ℤ
  let M := tilde (R := R) (ModuleCat.of ℤ (ZMod 2))
  have := h.projective (isAffineOpen_top (Spec R))
  let e : ZMod 2 ≃+ Γ(M, ⊤) :=
    (tilde.isoTop (R := R) (ModuleCat.of ℤ (ZMod 2))).toLinearEquiv.toAddEquiv
  obtain ⟨s, hs⟩ := Module.projective_def.1 this
  let y : Γ(M, ⊤) := e 1
  have hy : y + y = 0 := (e.map_add 1 1).symm.trans ((congrArg e (by decide)).trans e.map_zero)
  have : IsDomain Γ(Spec R, ⊤) :=
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv.isDomain
  have : CharZero Γ(Spec R, ⊤) := ⟨fun m n hmn => by
    have := congrArg (Scheme.ΓSpecIso R).hom hmn
    rw [map_natCast, map_natCast] at this
    exact Nat.cast_injective (R := ℤ) this⟩
  have h0 : s y = 0 := by
    ext i
    have := congrArg (fun t => t i) ((s.map_add y y).symm.trans ((congrArg s hy).trans s.map_zero))
    simpa using this
  exact one_ne_zero (e.map_eq_zero_iff.1 ((hs y).symm.trans ((congrArg _ h0).trans (map_zero _))))

/-- The module of a quasi-coherent vector bundle on an affine scheme is finite. -/
theorem Modules.moduleFinite_of_isVectorBundle_tilde {R : CommRingCat.{u}} (N : ModuleCat.{u} R)
    (h : (tilde N).IsVectorBundle) : Module.Finite R N := by
  have hΓ := h.moduleFinite (isAffineOpen_top (Spec R))
  have hφ : Function.Surjective (Scheme.ΓSpecIso R).inv :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2
  have hfin : Module.Finite R Γ(tilde N, ⊤) := by
    obtain ⟨t, ht⟩ := hΓ
    refine ⟨t, eq_top_iff.2 fun x _ => ?_⟩
    have hx : x ∈ Submodule.span Γ(Spec R, ⊤) (t : Set Γ(tilde N, ⊤)) := ht ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | smul r x _ hx =>
      obtain ⟨q, rfl⟩ := hφ r
      have e : q • x = (Scheme.ΓSpecIso R).inv q • x := by
        rw [smul_Spec_def]
        congr 1
      exact e ▸ Submodule.smul_mem _ q (hx trivial)
  have : Module.Finite R ((modulesSpecToSheaf.obj (tilde N)).presheaf.obj (Opposite.op ⊤)) := hfin
  exact Module.Finite.equiv (tilde.isoTop N).toLinearEquiv.symm

/-- A free sheaf of infinite rank on `Spec ℚ` is not a vector bundle. -/
theorem Modules.not_isVectorBundle_free_infinite :
    ¬ Modules.IsVectorBundle
      (SheafOfModules.free (ULift.{0} ℕ) : (Spec (CommRingCat.of ℚ)).Modules) := by
  intro h
  have : Module.Finite ℚ (ULift.{0} ℕ →₀ ℚ) :=
    Modules.moduleFinite_of_isVectorBundle_tilde (R := CommRingCat.of ℚ)
      (ModuleCat.of ℚ (ULift.{0} ℕ →₀ ℚ))
      (h.of_iso (tildeFinsupp (R := CommRingCat.of ℚ) (ULift.{0} ℕ)).symm)
  have : Finite (ULift.{0} ℕ) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ULift.{0} ℕ))
  exact not_finite (ULift.{0} ℕ)

section

open ClassicalLanglands.CurveBridge LineBundleSanity TopologicalSpace Opposite

/-- Locally free of finite rank: a vector bundle is a sheaf with a finite frame around each
point. -/
theorem Modules.isVectorBundle_iff_frames (M : X.Modules) :
    M.IsVectorBundle ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (e : Fin n → Γ(M, U)), IsFrame M e :=
  ⟨exists_frame_of_isVectorBundle, Modules.isVectorBundle_of_frames⟩

/-- A line bundle is a vector bundle. -/
theorem Modules.isVectorBundle_of_isInvertible {L : X.Modules}
    (hL : L.IsInvertible) : L.IsVectorBundle := by
  refine Modules.isVectorBundle_of_frames fun x => ?_
  obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
  refine ⟨U, hxU, 1, fun _ => e, fun V hV => ?_⟩
  convert! (he V hV).comp (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
  funext a
  simp [frameMap]

/-- **A vector bundle that is not free**: the ideal `(2, 1 + √-5)` of `ℤ[√-5]`. -/
theorem Modules.exists_isVectorBundle_not_free :
    ∃ (X : Scheme.{0}) (M : X.Modules), M.IsVectorBundle ∧
      ∀ (I : Type) [Finite I], IsEmpty (M ≅ SheafOfModules.free (R := X.ringCatSheaf) I) := by
  refine ⟨_, _, Modules.isVectorBundle_of_isInvertible isInvertible_evenModule,
    fun I _ => ⟨fun e => ?_⟩⟩
  let i : evenModule ≅ ModuleCat.of sqrtNegFive (I →₀ sqrtNegFive) :=
    (tilde.fullyFaithfulFunctor (R := sqrtNegFive)).preimageIso
      (e ≪≫ (tildeFinsupp (R := sqrtNegFive) I).symm)
  let b : Module.Basis I (Zsqrtd (-5)) evenIdeal := ⟨i.toLinearEquiv⟩
  obtain hI | ⟨⟨k⟩⟩ := isEmpty_or_nonempty I
  · have h2 : (⟨2, ⟨1, by rfl⟩⟩ : evenIdeal) = 0 := b.repr.injective (Subsingleton.elim _ _)
    exact two_ne_zero (α := Zsqrtd (-5)) (congrArg Subtype.val h2)
  · have hsub : ∀ l, l = k := fun l => by
      by_contra hlk
      have h0 : (b k).1 • b l - (b l).1 • b k = 0 := Subtype.ext (by
        show (b k).1 * (b l).1 - (b l).1 * (b k).1 = 0
        ring)
      have hc := congrArg (fun z => b.repr z l) h0
      simp [hlk] at hc
      exact b.ne_zero k hc
    have : Subsingleton I := ⟨fun a c => (hsub a).trans (hsub c).symm⟩
    let j : evenModule ≅ ModuleCat.of sqrtNegFive sqrtNegFive :=
      i ≪≫ (Finsupp.uniqueLinearEquiv sqrtNegFive sqrtNegFive k).toModuleIso
    exact isEmpty_iso_evenModule.false
      ((tilde.functor sqrtNegFive).mapIso j ≪≫ tildeSelf (R := sqrtNegFive))

/-- **Being a vector bundle is local.** -/
theorem Modules.isVectorBundle_of_cover (M : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ (M.restrict U.ι).IsVectorBundle) :
    M.IsVectorBundle := by
  refine Modules.isVectorBundle_of_frames fun x => ?_
  obtain ⟨U, hxU, hU⟩ := h x
  obtain ⟨W, hxW, n, e, he⟩ := exists_frame_of_isVectorBundle hU ⟨x, hxU⟩
  refine ⟨U.ι ''ᵁ W, ⟨⟨x, hxU⟩, hxW, rfl⟩, n, fun i => (show Γ(M, U.ι ''ᵁ W) from e i),
    fun V hV => ?_⟩
  obtain ⟨W', rfl⟩ : ∃ W' : U.toScheme.Opens, V = U.ι ''ᵁ W' :=
    ⟨U.ι ⁻¹ᵁ V, by rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι,
      inf_eq_right.2 (hV.trans (U.ι_image_le W))]⟩
  have hW : W' ≤ W := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hV (show U.ι.base y ∈ U.ι ''ᵁ W' from ⟨y, hy, rfl⟩)
    exact Subtype.ext hzy ▸ hz
  convert! he W' hW using 1
  funext a
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Modules.restrict_ι_smul W' (a i) _).symm

end

end AlgebraicGeometry.Scheme
