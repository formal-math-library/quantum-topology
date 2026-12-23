import Canon.AlgebraicTopology.Motivic.VectorBundle
import Canon.Topology.VectorBundle.IsomorphismClass
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  SemiCartesianMonoidalCategory Opposite

namespace AlgebraicGeometry.MotivicSanity

/-- The trivial rank-`r` bundle `O_X^r` (the free module on `r` generators) is locally free of
rank `r`.
Catalogue: ht-def-vectr-x. -/
theorem isLocallyFreeOfRank_free (X : Scheme.{u}) (r : ℕ) :
    Scheme.Modules.IsVectBundleOfRank r
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r)) : X.Modules) :=
  ⟨(SheafOfModules.free.generatingSections (R := X.ringCatSheaf)
      (ULift.{u} (Fin r))).localGeneratorsData, inferInstance, fun _ => ⟨Equiv.ulift⟩⟩

/-- Isomorphic rank-`r` bundles define the same element of `Vect_r(X)`.
Catalogue: ht-def-vectr-x. -/
theorem vectOfRank_mk_eq_of_iso {X : Scheme.{u}} {r : ℕ} {M N : X.Modules}
    (hM : M.IsVectBundleOfRank r) (hN : N.IsVectBundleOfRank r) (e : M ≅ N) :
    Scheme.VectOfRank.mk M hM = Scheme.VectOfRank.mk N hN :=
  Quotient.sound (show IsIsomorphic
      (⟨M, hM⟩ : ObjectProperty.FullSubcategory (Scheme.Modules.IsVectBundleOfRank (X := X) r))
      ⟨N, hN⟩ from Nonempty.intro (ObjectProperty.isoMk _ e))

/-- On a nonempty scheme the structure sheaf `O_X` is not a vector bundle of rank `0`: a rank-`0`
trivialisation over an open `U ∋ x` would make `Γ(U, O_X)` the zero ring.
Catalogue: ht-def-vectr-x. -/
theorem not_isVectBundleOfRank_zero_unit (X : Scheme.{u}) [Nonempty X] :
    ¬ Scheme.Modules.IsVectBundleOfRank 0 (SheafOfModules.unit X.ringCatSheaf) := by
  rintro ⟨q, hq, hr⟩
  obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup (x := Classical.arbitrary X)).1
    ((((Opens.coversTop_iff _ _).1 q.coversTop).iSup_eq_top).symm ▸ trivial :
      Classical.arbitrary X ∈ ⨆ i, q.X i)
  have : IsEmpty (q.generators i).I := (hr i).some.isEmpty
  have hF : IsZero (SheafOfModules.free (R := X.ringCatSheaf.over (q.X i))
      (q.generators i).I) :=
    (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.free _).freeHomEquiv.injective
      (funext fun j => isEmptyElim j))
  have hZ : IsZero ((SheafOfModules.unit X.ringCatSheaf).over (q.X i)) :=
    hF.of_iso (asIso (q.generators i).π).symm
  have hM := ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _
    (op (Over.mk (𝟙 (q.X i))))).map_isZero hZ)
  have : Nonempty (q.X i) := ⟨⟨_, hi⟩⟩
  have hs : Subsingleton Γ(X, q.X i) := (ModuleCat.isZero_iff_subsingleton).1 hM
  exact zero_ne_one (Subsingleton.elim (0 : Γ(X, q.X i)) 1)

/-- On the empty scheme `Vect_r` has at most one element: every `O_X`-module is zero, as its
sections live over the empty open only.
Catalogue: ht-def-vectr-x. -/
theorem subsingleton_vectOfRank_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (r : ℕ) :
    Subsingleton (X.VectOfRank r) := by
  have hZ (M : X.Modules) : IsZero M := by
    rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    have hU : U = ⊥ := Subsingleton.elim _ _
    subst hU
    have : Subsingleton Γ(M, ⊥) := AddCommGrpCat.subsingleton_of_isZero
      (TopCat.Sheaf.isTerminalOfEmpty ⟨M.presheaf, M.isSheaf⟩).isZero
    ext x
    exact Subsingleton.elim _ _
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun M N => Quotient.sound ?_⟩
  exact ⟨ObjectProperty.isoMk _ ((hZ M.obj).iso (hZ N.obj))⟩

open Scheme.Modules in
set_option backward.isDefEq.respectTransparency.types false in
/-- `f^* O^I ≅ O^I`, the pullback of a free module (Mathlib's `pullbackObjFreeIso`; the
module's own copy of this glue is private to its ⸤Definition obligations⸥ block). -/
private noncomputable def pullbackFreeIso {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  have := final_of_representablyFlat (TopologicalSpace.Opens.map f.base)
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (pushforward f).IsRightAdjoint
  SheafOfModules.pullbackObjFreeIso _ I

open Scheme.Modules in
/-- A trivialisation `M.over U ≅ O^I` on the site `Over U` gives one of `M|_U` on the
open subscheme `U` (Mathlib's `overEquiv U`, `overFunctorEquiv U`, `restrictFunctorIsoPullback`). -/
private noncomputable def restrictIsoOfOverIso {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {I : Type u} (e : M.over U ≅ SheafOfModules.free I) :
    (restrictFunctor U.ι).obj M ≅ SheafOfModules.free I :=
  have : PreservesColimitsOfSize.{u, u} (SheafOfModules.overFunctor X.ringCatSheaf U) :=
    (SheafOfModules.overPushforwardOverAdj (R := X.ringCatSheaf) U).leftAdjoint_preservesColimits
  ((overFunctorEquiv U).app M).symm ≪≫
    (overEquiv U).functor.mapIso (e ≪≫
      SheafOfModules.mapFreeIso (SheafOfModules.overFunctor X.ringCatSheaf U) I (Iso.refl _)) ≪≫
    (overFunctorEquiv U).app (SheafOfModules.free I) ≪≫
    (restrictFunctorIsoPullback U.ι).app _ ≪≫ pullbackFreeIso U.ι I

open Scheme.Modules in
/-- A trivialisation `M.over U ≅ O^I` over the open `U = ⊤` gives `M ≅ O^I`: `M|_⊤`
pulled back along `inv ⊤.ι` is `M` (`pullbackComp`, `pullbackId`), and `O^I` stays free. -/
private noncomputable def isoFreeOfOverEqTop {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (hU : U = ⊤) {I : Type u} (e : M.over U ≅ SheafOfModules.free I) :
    M ≅ SheafOfModules.free I := by
  subst hU
  exact ((pullbackId X).app M).symm ≪≫ (pullbackCongr X.toIso_inv_ι.symm).app M ≪≫
    ((pullbackComp X.topIso.inv (⊤ : X.Opens).ι).app M).symm ≪≫
    (Scheme.Modules.pullback X.topIso.inv).mapIso (((restrictFunctorIsoPullback _).app M).symm ≪≫
      restrictIsoOfOverIso e) ≪≫ pullbackFreeIso _ I

/-- Over a field `k`, `Vect_r(Spec k)` is a single point, the class of the
trivial bundle `O^r`. The one point of `Spec k` lies in some member `U_i` of a trivialising cover,
so `U_i = ⊤` and the trivialisation over `U_i` is one of the whole module.
Catalogue: ht-def-vectr-x. -/
theorem vectOfRank_spec_field_unique (k : Type u) [Field k] (r : ℕ) :
    Nonempty ((Spec (CommRingCat.of k)).VectOfRank r) ∧
      Subsingleton ((Spec (CommRingCat.of k)).VectOfRank r) := by
  have h (a : (Spec (CommRingCat.of k)).VectOfRank r) :
      a = Scheme.VectOfRank.mk _ (isLocallyFreeOfRank_free _ r) := by
    induction a using Quotient.inductionOn with
    | h M =>
      obtain ⟨q, hq, hr⟩ := M.property
      obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup
        (x := (default : Spec (CommRingCat.of k)))).1
        ((((Opens.coversTop_iff _ _).1 q.coversTop).iSup_eq_top).symm ▸ trivial :
          (default : Spec (CommRingCat.of k)) ∈ ⨆ i, q.X i)
      have : IsIso (q.generators i).π := hq.isIso i
      have hU : q.X i = ⊤ := eq_top_iff.2 fun x _ => by rwa [Subsingleton.elim x default]
      exact Quotient.sound ⟨ObjectProperty.isoMk _
        (isoFreeOfOverEqTop hU (asIso (q.generators i).π).symm ≪≫
          SheafOfModules.freeFunctor.mapIso ((hr i).some.trans Equiv.ulift.symm).toIso)⟩
  exact ⟨⟨Scheme.VectOfRank.mk _ (isLocallyFreeOfRank_free _ r)⟩,
    ⟨fun a b => (h a).trans (h b).symm⟩⟩

/-- `S` itself, as an object of `Sm_S`. -/
noncomputable def base (S : Scheme.{u}) : SmoothScheme S :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) ((MorphismProperty.inf_iff _ _ _).2
    ⟨(MorphismProperty.inf_iff _ _ _).2 ⟨inferInstance, inferInstance⟩, inferInstance⟩)

/-- The presheaf of sets `U ↦ Γ(U, O_U)` of global functions on `Sm_S`. -/
noncomputable def gammaPresheaf (S : Scheme.{u}) : (SmoothScheme S)ᵒᵖ ⥤ Type u :=
  (MorphismProperty.Over.forget _ ⊤ S ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙ forget CommRingCat

/-- For a nonempty `U ∈ Sm_S`, `Γ(U) → Γ(U × 𝔸¹)` is not onto: the coordinate `t` is not a
pullback, as restricting it along `t = 0` and `t = 1` would give `0 = 1` in `Γ(U)`.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
theorem gammaPresheaf_not_surjective {S : Scheme.{u}} (U : SmoothScheme S)
    (hU : Nonempty U.left) :
    ¬ Function.Surjective ((gammaPresheaf S).map (SmoothScheme.affineLineProj U).op) := by
  intro h
  obtain ⟨a, ha⟩ := h (AffineSpace.coord U.left (PUnit.unit : PUnit.{u + 1}))
  have hsec (c b : Γ(U.left, ⊤)) :
      (AffineSpace.homOfVector (𝟙 U.left) fun _ : PUnit.{u + 1} => c).appTop
        ((𝔸(PUnit.{u + 1}; U.left) ↘ U.left).appTop b) = b := by
    have h3 : (AffineSpace.homOfVector (𝟙 U.left) (fun _ : PUnit.{u + 1} => c) ≫
        𝔸(PUnit.{u + 1}; U.left) ↘ U.left).appTop b = (𝟙 U.left : U.left ⟶ U.left).appTop b := by
      rw [AffineSpace.homOfVector_over]
    rw [Scheme.Hom.comp_appTop] at h3
    exact h3
  have key (c : Γ(U.left, ⊤)) : @Eq Γ(U.left, ⊤) a c :=
    (hsec c a).symm.trans ((congrArg (fun y =>
      (AffineSpace.homOfVector (𝟙 U.left) fun _ : PUnit.{u + 1} => c).appTop y) ha).trans
      (AffineSpace.homOfVector_appTop_coord (𝟙 U.left) (fun _ : PUnit.{u + 1} => c) PUnit.unit))
  have : Nonempty (⊤ : U.left.Opens) := ⟨⟨hU.some, by simp⟩⟩
  have e : (0 : Γ(U.left, ⊤)) = 1 := (key 0).symm.trans (key 1)
  exact zero_ne_one e

/-- A constant presheaf on `Sm_S` is A¹-invariant.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
theorem isA1Invariant_const {S : Scheme.{u}} {C : Type*} [Category C] (A : C) :
    IsA1Invariant ((Functor.const (SmoothScheme S)ᵒᵖ).obj A) := by
  intro U
  show IsIso (𝟙 A)
  exact IsIso.id A

/-- Over a nonempty base `S`, the presheaf `U ↦ Γ(U, O_U)` is not A¹-invariant:
`Γ(S) → Γ(𝔸¹_S)` is not a bijection.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
theorem not_isA1Invariant_gammaPresheaf (S : Scheme.{u}) [Nonempty S] :
    ¬ IsA1Invariant (gammaPresheaf S) := fun h =>
  gammaPresheaf_not_surjective (base S) ‹Nonempty S›
    ((isIso_iff_bijective _).1 (h (base S))).2

/-- An A¹-invariant presheaf satisfies affine A¹-invariance.
Catalogue: ht-def-affine-a1-invariance-of-a-presheaf. -/
theorem isAffineA1Invariant_of_isA1Invariant {S : Scheme.{u}} {C : Type*} [Category C]
    {F : (SmoothScheme S)ᵒᵖ ⥤ C} (h : IsA1Invariant F) : IsAffineA1Invariant F := by
  intro U _
  exact h U

/-- Over a nonempty affine base `S`, the presheaf `U ↦ Γ(U, O_U)` fails affine A¹-invariance, at
the affine object `U = S`.
Catalogue: ht-def-affine-a1-invariance-of-a-presheaf. -/
theorem not_isAffineA1Invariant_gammaPresheaf (S : Scheme.{u}) [IsAffine S] [Nonempty S] :
    ¬ IsAffineA1Invariant (gammaPresheaf S) := fun h =>
  gammaPresheaf_not_surjective (base S) ‹Nonempty S›
    ((isIso_iff_bijective _).1 (h (base S) ‹IsAffine S›)).2

/-- For presheaves of sets, affine A¹-invariance is bijectivity of `F(U) → F(U × 𝔸¹)` at the
affine `U` only; nothing is asked at a non-affine `U`.
Catalogue: ht-def-affine-a1-invariance-of-a-presheaf. -/
theorem isAffineA1Invariant_iff_bijective {S : Scheme.{u}} (F : (SmoothScheme S)ᵒᵖ ⥤ Type*) :
    IsAffineA1Invariant F ↔ ∀ U : SmoothScheme S, IsAffine U.left →
      Function.Bijective (F.map (SmoothScheme.affineLineProj U).op) :=
  forall_congr' fun _ => forall_congr' fun _ => isIso_iff_bijective _

/-- Affine and full A¹-invariance separate: a presheaf whose pullbacks `F(U) → F(U × 𝔸¹)` are
isomorphisms at every affine `U` but not at some `U₀` is affine A¹-invariant and not A¹-invariant.
(For example `Vect_2` on `Sm_k`, with `U₀ = ℙ¹`.)
Catalogue: ht-def-affine-a1-invariance-of-a-presheaf. -/
theorem isAffineA1Invariant_and_not_isA1Invariant {S : Scheme.{u}} {C : Type*} [Category C]
    (F : (SmoothScheme S)ᵒᵖ ⥤ C)
    (h : ∀ U : SmoothScheme S, IsAffine U.left →
      IsIso (F.map (SmoothScheme.affineLineProj U).op))
    (U₀ : SmoothScheme S) (h₀ : ¬ IsIso (F.map (SmoothScheme.affineLineProj U₀).op)) :
    IsAffineA1Invariant F ∧ ¬ IsA1Invariant F :=
  ⟨h, fun hF => h₀ (hF U₀)⟩

/-- The components of `lift f g` of simplicial presheaves are pairs. -/
theorem lift_app_app_apply {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}} (f : F ⟶ G)
    (g : F ⟶ H) (U : J) (n : SimplexCategoryᵒᵖ) (x : (F.obj U).obj n) :
    ((lift f g).app U).app n x = ((f.app U).app n x, (g.app U).app n x) :=
  Prod.ext (congrArg (fun φ : F ⟶ G => (φ.app U).app n x) (lift_fst f g))
    (congrArg (fun φ : F ⟶ H => (φ.app U).app n x) (lift_snd f g))

/-- Multiplication `𝔸¹ × 𝔸¹ → 𝔸¹`, `(x, t) ↦ t x`. -/
noncomputable def affineLineMul (S : Scheme.{u}) :
    SmoothScheme.affineLinePresheaf S ⊗ SmoothScheme.affineLinePresheaf S ⟶
      SmoothScheme.affineLinePresheaf S where
  app U :=
    { app _ := TypeCat.ofHom fun p : Γ(U.unop.left, ⊤) × Γ(U.unop.left, ⊤) =>
        Mul.mul (α := Γ(U.unop.left, ⊤)) p.2 p.1
      naturality _ _ _ := rfl }
  naturality U V g := by
    ext n p
    exact (g.unop.left.appTop.hom.map_mul _ _).symm

/-- The sections `i₀, i₁ : * → 𝔸¹` are A¹-homotopic, by the homotopy `* × 𝔸¹ → 𝔸¹`, `(*, t) ↦ t`.
Catalogue: ht-def-a1-homotopy-equivalence. -/
theorem a1Homotopic_affineLinePoint (S : Scheme.{u}) :
    A1Homotopic (SmoothScheme.affineLinePoint S 0) (SmoothScheme.affineLinePoint S 1) :=
  Nonempty.intro
    { hom := snd _ _
      source := by rw [lift_snd, toUnit_unit, Category.id_comp]
      target := by rw [lift_snd, toUnit_unit, Category.id_comp] }

/-- Over a nonempty base the sections `i₀` and `i₁` of `𝔸¹` are distinct (`0 ≠ 1` in `Γ(S)`).
Catalogue: ht-def-a1-homotopy-equivalence. -/
theorem affineLinePoint_zero_ne_one (S : Scheme.{u}) [Nonempty S] :
    SmoothScheme.affineLinePoint S 0 ≠ SmoothScheme.affineLinePoint S 1 := by
  intro h
  have e := congrArg (fun φ : 𝟙_ ((SmoothScheme S)ᵒᵖ ⥤ SSet.{u}) ⟶
      SmoothScheme.affineLinePresheaf S =>
    (φ.app (op (base S))).app (op (SimplexCategory.mk 0)) PUnit.unit) h
  change ((0 : ℕ) : Γ(S, ⊤)) = ((1 : ℕ) : Γ(S, ⊤)) at e
  have : Nonempty (⊤ : S.Opens) := ⟨⟨Nonempty.some ‹Nonempty S›, by simp⟩⟩
  rw [Nat.cast_zero, Nat.cast_one] at e
  exact zero_ne_one e

/-- `𝔸¹` is A¹-contractible: `𝔸¹ → *` is an A¹-homotopy equivalence with inverse `i₀`, by the
homotopy `(x, t) ↦ t x` from `i₀ ∘ (𝔸¹ → *)` to `id`.
Catalogue: ht-def-a1-homotopy-equivalence. -/
theorem isA1HomotopyEquivalence_toUnit_affineLinePresheaf (S : Scheme.{u}) :
    IsA1HomotopyEquivalence (toUnit (SmoothScheme.affineLinePresheaf S)) := by
  refine Exists.intro (SmoothScheme.affineLinePoint S 0) (And.intro
    (Nonempty.intro { hom := affineLineMul S, source := ?_, target := ?_ })
    (Nonempty.intro { hom := fst _ _, source := ?_, target := ?_ }))
  · ext U n x
    refine (congrArg (fun p => ((affineLineMul S).app U).app n p)
      (lift_app_app_apply (𝟙 _) (toUnit _ ≫ SmoothScheme.affineLinePoint S 0) U n x)).trans ?_
    show ((0 : ℕ) : Γ(U.unop.left, ⊤)) * _ = ((0 : ℕ) : Γ(U.unop.left, ⊤))
    rw [Nat.cast_zero, zero_mul]
  · ext U n x
    refine (congrArg (fun p => ((affineLineMul S).app U).app n p)
      (lift_app_app_apply (𝟙 _) (toUnit _ ≫ SmoothScheme.affineLinePoint S 1) U n x)).trans ?_
    show ((1 : ℕ) : Γ(U.unop.left, ⊤)) * _ = _
    exact (congrArg (· * _) Nat.cast_one).trans (one_mul _)
  · rw [lift_fst]
    exact toUnit_unique _ _
  · rw [lift_fst]

/-- The contraction of `𝔸¹` over any base `S`, the A¹-homotopy `(x, t) ↦ t x` from
`i₀ ∘ (𝔸¹ → *)` to `id_{𝔸¹}`.
Catalogue: ht-def-a1-homotopy-equivalence. -/
noncomputable def a1HomotopyAffineLineContraction (S : Scheme.{u}) :
    A1Homotopy (toUnit (SmoothScheme.affineLinePresheaf S) ≫ SmoothScheme.affineLinePoint S 0)
      (𝟙 (SmoothScheme.affineLinePresheaf S)) where
  hom := affineLineMul S
  source := by
    ext U n x
    refine (congrArg (fun p => ((affineLineMul S).app U).app n p)
      (lift_app_app_apply (𝟙 _) (toUnit _ ≫ SmoothScheme.affineLinePoint S 0) U n x)).trans ?_
    show ((0 : ℕ) : Γ(U.unop.left, ⊤)) * _ = ((0 : ℕ) : Γ(U.unop.left, ⊤))
    rw [Nat.cast_zero, zero_mul]
  target := by
    ext U n x
    refine (congrArg (fun p => ((affineLineMul S).app U).app n p)
      (lift_app_app_apply (𝟙 _) (toUnit _ ≫ SmoothScheme.affineLinePoint S 1) U n x)).trans ?_
    show ((1 : ℕ) : Γ(U.unop.left, ⊤)) * _ = _
    exact (congrArg (· * _) Nat.cast_one).trans (one_mul _)

/-- The contraction of the affine line `𝔸¹_ℤ` on `Sm_{Spec ℤ}`: the A¹-homotopy
`H : 𝔸¹ × 𝔸¹ ⟶ 𝔸¹`, `(x, t) ↦ t x`, from `i₀ ∘ (𝔸¹ → *)` to `id_{𝔸¹}` (the homotopy exhibiting
`𝔸¹` as A¹-contractible, Antieau–Elmanto, Definition 3.61, p. 24). The endpoints differ:
`i₀ ≠ i₁` over the nonempty base `Spec ℤ` (`affineLinePoint_zero_ne_one`).
Catalogue: ht-def-a1-homotopy-equivalence. -/
noncomputable def a1HomotopyContractionInt :
    A1Homotopy
      (toUnit (SmoothScheme.affineLinePresheaf (Spec (CommRingCat.of ℤ))) ≫
        SmoothScheme.affineLinePoint (Spec (CommRingCat.of ℤ)) 0)
      (𝟙 (SmoothScheme.affineLinePresheaf (Spec (CommRingCat.of ℤ)))) :=
  a1HomotopyAffineLineContraction (Spec (CommRingCat.of ℤ))

/-- Over a point every base point lies in the base set of the chosen trivialization at
the point. -/
theorem mem_baseSet_trivializationAt_unit {r : ℕ} (ξ : Bundle.VectorBundleOfRank ℂ Unit r)
    (b : Unit) :
    b ∈ (trivializationAt (EuclideanSpace ℂ (Fin r)) ξ.E ()).baseSet := by
  cases b
  exact FiberBundle.mem_baseSet_trivializationAt' ()

/-- Over a point, the fibrewise map `E(ξ) → E(η)` that goes through the chosen
trivializations `E(ξ)_b ≅ ℂ^r ≅ E(η)_b` is continuous on total spaces. -/
theorem continuous_transport_unit {r : ℕ} (ξ η : Bundle.VectorBundleOfRank ℂ Unit r) :
    Continuous fun p : Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) ξ.E =>
      Bundle.TotalSpace.mk' (EuclideanSpace ℂ (Fin r)) (E := η.E) p.proj
        (((trivializationAt (EuclideanSpace ℂ (Fin r)) η.E ()).continuousLinearEquivAt ℂ p.proj
          (mem_baseSet_trivializationAt_unit η p.proj)).symm
          ((trivializationAt (EuclideanSpace ℂ (Fin r)) ξ.E ()).continuousLinearEquivAt ℂ p.proj
            (mem_baseSet_trivializationAt_unit ξ p.proj) p.snd)) := by
  set eξ := trivializationAt (EuclideanSpace ℂ (Fin r)) ξ.E ()
  set eη := trivializationAt (EuclideanSpace ℂ (Fin r)) η.E ()
  have hfun : (fun p : Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) ξ.E =>
      Bundle.TotalSpace.mk' (EuclideanSpace ℂ (Fin r)) (E := η.E) p.proj
        ((eη.continuousLinearEquivAt ℂ p.proj (mem_baseSet_trivializationAt_unit η p.proj)).symm
          (eξ.continuousLinearEquivAt ℂ p.proj (mem_baseSet_trivializationAt_unit ξ p.proj)
            p.snd))) =
      fun p => eη.toOpenPartialHomeomorph.symm (p.proj, (eξ p).2) := by
    funext p
    exact (eη.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℂ) p.proj
      (mem_baseSet_trivializationAt_unit η p.proj) _).symm
  rw [hfun]
  have hξ : Continuous fun p : Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) ξ.E => eξ p :=
    eξ.continuousOn.comp_continuous continuous_id fun p =>
      eξ.mem_source.2 (mem_baseSet_trivializationAt_unit ξ p.proj)
  exact eη.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    ((FiberBundle.continuous_proj (EuclideanSpace ℂ (Fin r)) ξ.E).prodMk hξ.snd)
    fun p => eη.mem_target.2 (mem_baseSet_trivializationAt_unit η p.proj)

/-- The fibres of a class in `Vecttop_r(B)` are complex vector spaces of dimension `r`, so of real
dimension `2r`: for every class `x` and every point `b`, the fibre at `b` of a representative of
`x` has real dimension `2r`.
Catalogue: ht-def-vecttop-r-x. -/
theorem finrank_real_fiber_complexVectOfRank {B : Type*} [TopologicalSpace B] (r : ℕ)
    (x : Bundle.ComplexVectOfRank B r) (b : B) :
    Module.finrank ℝ (x.out.E b) = 2 * r := by
  rw [finrank_real_of_complex,
    ((trivializationAt (EuclideanSpace ℂ (Fin r)) x.out.E b).continuousLinearEquivAt ℂ b
      (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv.finrank_eq,
    finrank_euclideanSpace_fin]

/-- Over a point, `Vecttop_r` is a single point: there is a class, and any two rank-`r` complex
bundles over the point are isomorphic (each is trivialised over the whole base by its chart at the
point).
Catalogue: ht-def-vecttop-r-x. -/
theorem complexVectOfRank_unit_unique (r : ℕ) :
    Nonempty (Bundle.ComplexVectOfRank Unit r) ∧
      Subsingleton (Bundle.ComplexVectOfRank Unit r) :=
  ⟨⟨default⟩, ⟨fun a b => Quotient.inductionOn₂ a b fun ξ η => Quotient.sound
    ⟨fun c => (((trivializationAt (EuclideanSpace ℂ (Fin r)) ξ.E ()).continuousLinearEquivAt ℂ c
        (mem_baseSet_trivializationAt_unit ξ c)).trans
      ((trivializationAt (EuclideanSpace ℂ (Fin r)) η.E ()).continuousLinearEquivAt ℂ c
        (mem_baseSet_trivializationAt_unit η c)).symm).toLinearEquiv,
      continuous_transport_unit ξ η, continuous_transport_unit η ξ⟩⟩⟩

end AlgebraicGeometry.MotivicSanity
