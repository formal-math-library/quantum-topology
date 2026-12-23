import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Topology.Sheaves.SheafCondition.Sites

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

namespace Scheme

variable {X : Scheme.{u}}

/-- An `O_X`-module `M` is *locally free of rank `r`* (a rank-`r` vector bundle on `X`) if there
is an open cover `X = ⋃ U_i` and, on each `U_i`, `r` sections of `M|_{U_i}` forming a basis: the
induced map `O_{U_i}^r → M|_{U_i}` is an isomorphism.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
def Modules.IsVectBundleOfRank (r : ℕ) (M : X.Modules) : Prop :=
  ∃ q : SheafOfModules.LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧
    ∀ i, Nonempty ((q.generators i).I ≃ Fin r)

variable (X) in
/-- `Vect_r(X)`: the isomorphism classes of vector bundles of rank `r` (locally free
`O_X`-modules of rank `r`) on the scheme `X`, isomorphisms being isomorphisms of `O_X`-modules.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
def VectOfRank (r : ℕ) : Type (u + 1) :=
  Quotient (isIsomorphicSetoid
    (ObjectProperty.FullSubcategory (Modules.IsVectBundleOfRank (X := X) r)))

/-- The class `[M] ∈ Vect_r(X)` of a rank-`r` vector bundle `M`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
def VectOfRank.mk {r : ℕ} (M : X.Modules) (hM : M.IsVectBundleOfRank r) : X.VectOfRank r :=
  Quotient.mk _ ⟨M, hM⟩

namespace Modules

variable {Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- `f^* O^I ≅ O^I`, the pullback of a free module (Mathlib's `pullbackObjFreeIso`; the
local `have`s supply its hypotheses: `f_*` is a right adjoint and `Opens.map f` is final).
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private noncomputable def pullbackFreeIso (f : X ⟶ Y) (I : Type u) :
    (pullback f).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  have := final_of_representablyFlat (TopologicalSpace.Opens.map f.base)
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (pushforward f).IsRightAdjoint
  SheafOfModules.pullbackObjFreeIso _ I

/-- `O^I|_U ≅ O_U^I` for an open `U`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private noncomputable def restrictFreeIso (U : X.Opens) (I : Type u) :
    (restrictFunctor U.ι).obj (SheafOfModules.free I) ≅ SheafOfModules.free I :=
  (restrictFunctorIsoPullback U.ι).app _ ≪≫ pullbackFreeIso U.ι I

/-- The restriction of `O^I` to the site `Over U` is the free module `O^I` there.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private noncomputable def overFreeIso (U : X.Opens) (I : Type u) :
    (SheafOfModules.free (R := X.ringCatSheaf) I).over U ≅ SheafOfModules.free I :=
  have : PreservesColimitsOfSize.{u, u} (SheafOfModules.overFunctor X.ringCatSheaf U) :=
    (SheafOfModules.overPushforwardOverAdj (R := X.ringCatSheaf) U).leftAdjoint_preservesColimits
  (SheafOfModules.mapFreeIso (SheafOfModules.overFunctor X.ringCatSheaf U) I (Iso.refl _)).symm

/-- A trivialisation `M.over U ≅ O^I` on the site `Over U` gives one of `M|_U` on the open
subscheme `U` (through Mathlib's `overEquiv U` and `overFunctorEquiv U`).
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private noncomputable def restrictIsoOfOverIso {M : X.Modules} {U : X.Opens} {I : Type u}
    (e : M.over U ≅ SheafOfModules.free I) :
    (restrictFunctor U.ι).obj M ≅ SheafOfModules.free I :=
  ((overFunctorEquiv U).app M).symm ≪≫
    (overEquiv U).functor.mapIso (e ≪≫ (overFreeIso U I).symm) ≪≫
    (overFunctorEquiv U).app (SheafOfModules.free I) ≪≫ restrictFreeIso U I

/-- A trivialisation of `M|_U` on the open subscheme `U` gives one of `M.over U` on the
site `Over U`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private noncomputable def overIsoOfRestrictIso {M : X.Modules} {U : X.Opens} {I : Type u}
    (e : (restrictFunctor U.ι).obj M ≅ SheafOfModules.free I) :
    M.over U ≅ SheafOfModules.free I :=
  (overEquiv U).fullyFaithfulFunctor.preimageIso ((overFunctorEquiv U).app M ≪≫ e ≪≫
    (restrictFreeIso U I).symm ≪≫ ((overFunctorEquiv U).app (SheafOfModules.free I)).symm) ≪≫
    overFreeIso U I

/-- A trivialisation `M|_V ≅ O_V^I` pulls back along `f : X ⟶ Y` to a trivialisation
`(f^* M)|_{f⁻¹ V} ≅ O^I`, through `f^{-1} V → V`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private noncomputable def restrictPullbackIso (f : X ⟶ Y) {M : Y.Modules} {V : Y.Opens}
    {I : Type u} (e : (restrictFunctor V.ι).obj M ≅ SheafOfModules.free I) :
    (restrictFunctor (f ⁻¹ᵁ V).ι).obj ((pullback f).obj M) ≅ SheafOfModules.free I :=
  (restrictFunctorIsoPullback _).app _ ≪≫ (pullbackComp _ f).app M ≪≫
    (pullbackCongr (f.resLE_comp_ι (U := V) (V := f ⁻¹ᵁ V) le_rfl).symm).app M ≪≫
    ((pullbackComp (f.resLE V _ le_rfl) V.ι).app M).symm ≪≫
    (pullback _).mapIso (((restrictFunctorIsoPullback V.ι).app M).symm ≪≫ e) ≪≫
    pullbackFreeIso _ I

set_option backward.isDefEq.respectTransparency false in
/-- Definition obligation of `VectOfRank.pullback`: the pullback `f^* M` of a rank-`r` vector
bundle `M` on `Y` along `f : X ⟶ Y` is a rank-`r` vector bundle on `X`. A cover `Y = ⋃ V_i`
trivialising `M` pulls back to the cover `X = ⋃ f⁻¹ V_i` trivialising `f^* M`, with the same index
sets of basis sections.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 2, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
private theorem IsVectBundleOfRank.pullback (f : X ⟶ Y) {r : ℕ}
    {M : Y.Modules} (h : M.IsVectBundleOfRank r) :
    ((Modules.pullback f).obj M).IsVectBundleOfRank r := by
  obtain ⟨q, hq, hr⟩ := h
  let q' : SheafOfModules.LocalGeneratorsData.{u} ((Modules.pullback f).obj M) :=
    { I := q.I
      X i := f ⁻¹ᵁ q.X i
      coversTop := (Opens.coversTop_iff X (fun i => f ⁻¹ᵁ q.X i)).2
        (((Opens.coversTop_iff _ _).1 q.coversTop).comap f.base.hom)
      generators i := (SheafOfModules.free.generatingSections _).ofEpi
        (overIsoOfRestrictIso (restrictPullbackIso f
          (restrictIsoOfOverIso (asIso (q.generators i).π).symm))).inv }
  refine ⟨q', ?_, hr⟩
  constructor
  intro i
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  infer_instance

end Modules

/-- The pullback map `f^* : Vect_r(Y) → Vect_r(X)`, `[M] ↦ [f^* M]`, along `f : X ⟶ Y`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
noncomputable def VectOfRank.pullback {Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ) :
    Y.VectOfRank r → X.VectOfRank r :=
  Quotient.map (fun M => ⟨(Modules.pullback f).obj M.obj, M.property.pullback f⟩)
    fun _ _ ⟨e⟩ => ⟨ObjectProperty.isoMk _
      ((Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso e))⟩

/-- `Vect_r` as a presheaf of sets on schemes: `X ↦ Vect_r(X)`, `f ↦ f^*`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
noncomputable def vectOfRankFunctor (r : ℕ) : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj X := X.unop.VectOfRank r
  map f := TypeCat.ofHom (VectOfRank.pullback f.unop r)
  map_id X := by
    ext x
    induction x using Quotient.inductionOn with
    | h M => exact Quotient.sound ⟨ObjectProperty.isoMk _ ((Modules.pullbackId _).app M.obj)⟩
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn with
    | h M =>
      exact Quotient.sound
        ⟨ObjectProperty.isoMk _ ((Modules.pullbackComp g.unop f.unop).app M.obj).symm⟩

end Scheme

/-- `Sm_S`: the category of smooth schemes over `S` of finite presentation (structure morphism
smooth, quasi-compact and quasi-separated), morphisms all `S`-morphisms.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
abbrev SmoothScheme (S : Scheme.{u}) : Type (u + 1) :=
  MorphismProperty.Over
    (@Smooth ⊓ @QuasiCompact ⊓ @QuasiSeparated : MorphismProperty Scheme.{u}) ⊤ S

namespace SmoothScheme

variable {S : Scheme.{u}}

/-- `U × 𝔸¹`: the affine line `𝔸¹_U = 𝔸(PUnit; U)` over `U ∈ Sm_S`, an object of `Sm_S` through
`𝔸¹_U → U → S` (smooth: base change of `Spec ℤ[t] → Spec ℤ`).
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
noncomputable def affineLine (U : SmoothScheme S) : SmoothScheme S :=
  MorphismProperty.Over.mk ⊤ (𝔸(PUnit.{u + 1}; U.left) ↘ U.left ≫ U.hom) (by
    obtain ⟨h₁₂, h₃⟩ := (MorphismProperty.inf_iff _ _ _).1 U.prop
    obtain ⟨h₁, h₂⟩ := (MorphismProperty.inf_iff _ _ _).1 h₁₂
    have hA : Smooth (𝔸(PUnit.{u + 1}; U.left) ↘ U.left) := by
      set_option backward.isDefEq.respectTransparency.types false in
      exact MorphismProperty.pullback_fst _ _ <| by
        have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
        rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom MvPolynomial.C)),
          MorphismProperty.cancel_right_of_respectsIso (P := @Smooth),
          HasRingHomProperty.Spec_iff (P := @Smooth), RingHom.Smooth]
        convert! (({} : Algebra.Smooth (ULift ℤ) (MvPolynomial PUnit.{u + 1} (ULift ℤ))))
        exact Algebra.algebra_ext _ _ fun _ ↦ rfl
    exact (MorphismProperty.inf_iff _ _ _).2
      ⟨(MorphismProperty.inf_iff _ _ _).2 ⟨inferInstance, inferInstance⟩, inferInstance⟩)

/-- The projection `U × 𝔸¹ → U` in `Sm_S`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
noncomputable def affineLineProj (U : SmoothScheme S) : affineLine U ⟶ U :=
  MorphismProperty.Over.homMk (𝔸(PUnit.{u + 1}; U.left) ↘ U.left) rfl

variable (S) in
/-- `Vect_r` as a presheaf of sets on `Sm_S`: `U ↦ Vect_r(U)`, by pullback of bundles.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-vectr-x. -/
noncomputable def vectOfRankPresheaf (r : ℕ) : (SmoothScheme S)ᵒᵖ ⥤ Type (u + 1) :=
  (MorphismProperty.Over.forget _ ⊤ S ⋙ Over.forget S).op ⋙ Scheme.vectOfRankFunctor r

end SmoothScheme

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]

/-- A presheaf `F` on `Sm_S` (values in sets, groups, rings, …) is *A¹-invariant* if for every
`U ∈ Sm_S` the pullback `F(U) → F(U × 𝔸¹)` along the projection is an isomorphism (a bijection
for presheaves of sets).
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 3, prose, unnumbered.
Catalogue: ht-def-a1-invariant-presheaf-2. -/
def IsA1Invariant (F : (SmoothScheme S)ᵒᵖ ⥤ C) : Prop :=
  ∀ U : SmoothScheme S, IsIso (F.map (SmoothScheme.affineLineProj U).op)

/-- A presheaf `F` on `Sm_S` satisfies *affine A¹-invariance* if `F(U) → F(U × 𝔸¹)` is an
isomorphism for every `U ∈ Sm_S` that is an affine scheme (`U = Spec R`).
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, p. 50, prose (end of §8
excerpt).
Catalogue: ht-def-affine-a1-invariance-of-a-presheaf. -/
def IsAffineA1Invariant (F : (SmoothScheme S)ᵒᵖ ⥤ C) : Prop :=
  ∀ U : SmoothScheme S, IsAffine U.left → IsIso (F.map (SmoothScheme.affineLineProj U).op)

namespace SmoothScheme

variable (S)

/-- `𝔸¹` as a simplicial presheaf on `Sm_S`: `U ↦ Γ(U, O_U) = Hom_S(U, 𝔸¹_S)`, a discrete
simplicial set.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.61 (p. 24).
Catalogue: ht-def-a1-homotopy-equivalence. -/
noncomputable def affineLinePresheaf : (SmoothScheme S)ᵒᵖ ⥤ SSet.{u} :=
  (MorphismProperty.Over.forget _ ⊤ S ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙
    forget CommRingCat ⋙ SimplicialObject.const (Type u)

/-- The point `i_c : * → 𝔸¹` given by the constant function `c` (`i₀`, `i₁` the zero and one
sections).
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.61 (p. 24).
Catalogue: ht-def-a1-homotopy-equivalence. -/
noncomputable def affineLinePoint (c : ℕ) : 𝟙_ ((SmoothScheme S)ᵒᵖ ⥤ SSet.{u}) ⟶
    affineLinePresheaf S where
  app U := (SimplicialObject.const (Type u)).map (TypeCat.ofHom fun _ => (c : Γ(U.unop.left, ⊤)))
  naturality U V g := by
    ext n x
    exact (map_natCast g.unop.left.appTop.hom c).symm

end SmoothScheme

variable {F G : (SmoothScheme S)ᵒᵖ ⥤ SSet.{u}}

/-- An *A¹-homotopy* from `f` to `g : F ⟶ G` (maps of simplicial presheaves on `Sm_S`): a map
`H : F × 𝔸¹ ⟶ G` with `H ∘ (id_F, i₀) = f` and `H ∘ (id_F, i₁) = g`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.61 (p. 24).
Catalogue: ht-def-a1-homotopy-equivalence. -/
structure A1Homotopy (f g : F ⟶ G) where
  /-- The homotopy `H : F × 𝔸¹ ⟶ G`. -/
  hom : F ⊗ SmoothScheme.affineLinePresheaf S ⟶ G
  /-- `H ∘ (id_F, i₀) = f`. -/
  source : lift (𝟙 F) (toUnit F ≫ SmoothScheme.affineLinePoint S 0) ≫ hom = f
  /-- `H ∘ (id_F, i₁) = g`. -/
  target : lift (𝟙 F) (toUnit F ≫ SmoothScheme.affineLinePoint S 1) ≫ hom = g

/-- `f` and `g` are *A¹-homotopic* if there is an A¹-homotopy from `f` to `g`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.61 (p. 24).
Catalogue: ht-def-a1-homotopy-equivalence. -/
def A1Homotopic (f g : F ⟶ G) : Prop :=
  Nonempty (A1Homotopy f g)

/-- `g : F ⟶ G` is an *A¹-homotopy equivalence* if there is `h : G ⟶ F` with `h ∘ g` A¹-homotopic
to `id_F` and `g ∘ h` A¹-homotopic to `id_G`.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.61 (p. 24).
Catalogue: ht-def-a1-homotopy-equivalence. -/
def IsA1HomotopyEquivalence (g : F ⟶ G) : Prop :=
  ∃ h : G ⟶ F, A1Homotopic (g ≫ h) (𝟙 F) ∧ A1Homotopic (h ≫ g) (𝟙 G)

end AlgebraicGeometry
