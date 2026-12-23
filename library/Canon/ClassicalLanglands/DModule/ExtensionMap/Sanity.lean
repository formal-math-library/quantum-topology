import Canon.ClassicalLanglands.DModule.ExtensionMap
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.FurtherNotions.DModuleExamples.ImageExtension
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Tests for maps extending an isomorphism on a locally closed subscheme

For a simple integrable connection `L` there is such a map `j_! L → j_* L`, unique up to an
automorphism of `j_* L`, and its image is simple; for `L = O` it is the intermediate extension.

An isomorphism qualifies for every `f`, and nothing else does when the image is closed. For the
punctured affine line, the restriction map `O → j_* O` qualifies and is not an isomorphism.
-/

section

universe w u

noncomputable section

namespace ClassicalLanglands.ExtensionMapTests

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}
  {M N P : SheafOfModules.{u} (differentialOperatorSheaf X)}

section Natural

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [Smooth Z.hom] [ConnectedSpace Z.left] (n : ℕ) [SmoothOfRelativeDimension n X.hom] (j : Z ⟶ X)
  [IsImmersion j.left] [IsAffineHom j.left]

include n

/-- **The natural map `j_! L → j_* L`** of a simple integrable connection has the property, which
singles it out up to an automorphism of `j_* L`; its image is simple. -/
theorem exists_natural_map {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hL : IsIntegrableConnection L) (hLs : IsSimpleDModule L) :
    let P := (DerivedCategory.homologyFunctor _ 0).obj
      ((exceptionalDirectImage j).obj ((DerivedCategory.singleFunctor _ 0).obj L))
    let Q := (DerivedCategory.homologyFunctor _ 0).obj
      ((directImage j).obj ((DerivedCategory.singleFunctor _ 0).obj L))
    ∃ φ : P ⟶ Q, IsExtensionMap j φ ∧ IsSimpleDModule (Limits.image φ) ∧
      ∀ ψ : P ⟶ Q, IsExtensionMap j ψ → ∃ e : Q ≅ Q, φ ≫ e.hom = ψ :=
  exists_isExtensionMap_directImage n j hL hLs

/-- The image of `j_! O → j_* O` is the intermediate extension of the structure sheaf of `Z`. -/
theorem nonempty_iso_image {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X (Set.range j.left) M) :
    let O := (DerivedCategory.singleFunctor _ 0).obj (structureModule Z)
    ∀ φ : (DerivedCategory.homologyFunctor _ 0).obj ((exceptionalDirectImage j).obj O) ⟶
        (DerivedCategory.homologyFunctor _ 0).obj ((directImage j).obj O),
      IsExtensionMap j φ → Nonempty (M ≅ Limits.image φ) :=
  (exists_isExtensionMap_iso_image_of_isIntermediateExtension n j hM).2

end Natural

/-- An isomorphism is bijective on all sections. -/
theorem bijective_app_of_iso (e : M ≅ N) (U : X.left.Opens) :
    Function.Bijective (e.hom.val.app (op U)) := by
  have : IsIso e.hom.val := inferInstanceAs (IsIso ((SheafOfModules.forget _).map e.hom))
  exact (ConcreteCategory.isIso_iff_bijective
    (((PresheafOfModules.evaluation _ (op U)).map e.hom.val))).1 inferInstance

/-- An isomorphism extends an isomorphism on every subscheme. -/
theorem isExtensionMap_of_iso (f : Z ⟶ X) (e : M ≅ N) : IsExtensionMap f e.hom :=
  fun U _ => bijective_app_of_iso e U

/-- The notion does not change under an isomorphism of the target. -/
theorem IsExtensionMap.comp_iso {f : Z ⟶ X} {φ : M ⟶ N} (h : IsExtensionMap f φ) (e : N ≅ P) :
    IsExtensionMap f (φ ≫ e.hom) :=
  fun U hU => (bijective_app_of_iso e U).comp (h U hU)

/-- When the image is closed, only isomorphisms qualify. -/
theorem bijective_of_isClosed {f : Z ⟶ X} (hf : IsClosed (Set.range f.left)) {φ : M ⟶ N}
    (h : IsExtensionMap f φ) (U : X.left.Opens) : Function.Bijective (φ.val.app (op U)) :=
  h U (by simp)

variable (k) in
/-- `Spec k` over itself, and the inclusion of the empty scheme into it. -/
def emptyInclusion :
    Over.mk ((⊥ : (Spec (CommRingCat.of k)).Opens).ι ≫ 𝟙 _) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.homMk (⊥ : (Spec (CommRingCat.of k)).Opens).ι

/-- The zero endomorphism of `O` on a point does not extend an isomorphism on the empty
subscheme: away from it both modules would have to vanish. -/
theorem not_isExtensionMap_zero_emptyInclusion [Nontrivial k] :
    ¬ IsExtensionMap (emptyInclusion k)
      (0 : structureModule (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶
        structureModule (Over.mk (𝟙 (Spec (CommRingCat.of k))))) := by
  intro h
  have hc : IsClosed (Set.range (emptyInclusion k).left) := by
    rw [show Set.range (emptyInclusion k).left = ∅ from
      ((⊥ : (Spec (CommRingCat.of k)).Opens).range_ι).trans Opens.coe_bot]
    exact isClosed_empty
  have : Nontrivial Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have hinj : Function.Injective fun _ : Γ(Spec (CommRingCat.of k), ⊤) =>
      (0 : Γ(Spec (CommRingCat.of k), ⊤)) :=
    (bijective_of_isClosed hc h ⊤).1
  exact zero_ne_one (hinj (a₁ := 0) (a₂ := 1) rfl)

section Restriction

variable (X) (W : X.left.Opens)

/-- The part in `W` of an open set. -/
def inOpen (U : X.left.Opens) : X.left.Opens :=
  W.isOpenEmbedding.functor.obj ((Opens.map W.inclusion').obj U)

theorem inOpen_le (U : X.left.Opens) : inOpen X W U ≤ U := by
  rintro _ ⟨y, hy, rfl⟩
  exact hy

theorem inOpen_mono {U V : X.left.Opens} (h : V ≤ U) : inOpen X W V ≤ inOpen X W U :=
  Set.image_mono fun _ hy => h hy

theorem inOpen_eq {U : X.left.Opens} (h : U ≤ W) : inOpen X W U = U :=
  le_antisymm (inOpen_le X W U) fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩

/-- An operator on `U` acts on the functions on the part of `U` in `W`. -/
@[implicit_reducible]
def inOpenAction (U : X.left.Opens) :
    Module ((differentialOperatorSheaf X).obj.obj (op U)) Γ(X.left, inOpen X W U) :=
  Module.compHom Γ(X.left, inOpen X W U)
    ((Pi.evalRingHom (fun V : {V : X.left.Opens // V ≤ U} => Module.End k Γ(X.left, V.1))
      ⟨inOpen X W U, inOpen_le X W U⟩).comp (differentialOperatorsOn X U).val.toRingHom)

/-- The functions on the part in `W`, as a presheaf of modules over the operators. -/
def inOpenPresheafModule : PresheafOfModules.{u} (differentialOperatorSheaf X).obj where
  obj U :=
    letI := inOpenAction X W U.unop
    ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) Γ(X.left, inOpen X W U.unop)
  map {U V} i :=
    letI := inOpenAction X W U.unop
    letI := inOpenAction X W V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
        (ModuleCat.of ((differentialOperatorSheaf X).obj.obj V) Γ(X.left, inOpen X W V.unop)))
      { toFun := restrictSections X (inOpen_mono X W i.unop.le)
        map_add' := map_add _
        map_smul' := fun P s => P.2.1 ⟨inOpen X W U.unop, inOpen_le X W _⟩
          ⟨inOpen X W V.unop, (inOpen_le X W _).trans i.unop.le⟩
          (inOpen_mono X W i.unop.le) s }
  map_id U := by
    let := inOpenAction X W U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact restrictSections_self X (inOpen X W U.unop) s
  map_comp {U V T} f g := by
    let := inOpenAction X W U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact (restrictSections_restrictSections X (inOpen_mono X W f.unop.le)
      (inOpen_mono X W g.unop.le) s).symm

/-- The direct image of the restriction of `O` to `W`. -/
def inOpenModule : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := inOpenPresheafModule X W
  isSheaf :=
    ((TopCat.Sheaf.pushforward _ W.inclusion').obj
      ⟨_, TopCat.Presheaf.isSheaf_of_isOpenEmbedding W.isOpenEmbedding
        (SheafOfModules.unit X.left.ringCatSheaf).isSheaf⟩).2

/-- Restriction of functions to the part in `W`. -/
def restrictionMap : structureModule X ⟶ inOpenModule X W :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (restrictSections X (inOpen_le X W U.unop)).toLinearMap.toAddMonoidHom
      naturality := fun U V i => by
        ext s
        exact (restrictSections_restrictSections X i.unop.le (inOpen_le X W V.unop) s).trans
          (restrictSections_restrictSections X (inOpen_le X W U.unop)
            (inOpen_mono X W i.unop.le) s).symm }
    fun U P s => P.2.1 ⟨U.unop, le_rfl⟩ ⟨inOpen X W U.unop, inOpen_le X W _⟩
      (inOpen_le X W U.unop) s⟩

/-- The inclusion of `W`. -/
def openInclusion : Over.mk (W.ι ≫ X.hom) ⟶ X :=
  Over.homMk W.ι

theorem range_openInclusion : Set.range (openInclusion X W).left = (W : Set X.left) :=
  W.range_ι

/-- For a dense open `W` in an irreducible scheme, `O → j_* O` extends the identity of `O` on
`W`. -/
theorem isExtensionMap_restrictionMap [IrreducibleSpace X.left] (hW : (W : Set X.left).Nonempty) :
    IsExtensionMap (openInclusion X W) (restrictionMap X W) := by
  intro U hU
  rw [range_openInclusion, Set.disjoint_left] at hU
  have hle : U ≤ W := fun x hx => by_contra fun hxW =>
    hU hx ⟨(W.2.dense hW).closure_eq.symm ▸ Set.mem_univ x, hxW⟩
  change Function.Bijective fun s => restrictSections X (inOpen_le X W U) s
  refine Function.bijective_iff_has_inverse.2
    ⟨fun s => restrictSections X (inOpen_eq X W hle).ge s, fun s => ?_, fun s => ?_⟩
  · exact (restrictSections_restrictSections X _ _ s).trans (restrictSections_self X U s)
  · exact (restrictSections_restrictSections X _ _ s).trans (restrictSections_self X _ s)

end Restriction

variable (k) in
/-- The affine line over `k`. -/
def line : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))

variable (k) in
/-- The affine line without the origin. -/
def punctured : (line k).left.Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)

/-- On the affine line over a field, `O → j_* O` for the punctured line extends an isomorphism
and is not one: the coordinate has an inverse on the punctured line only. -/
theorem isExtensionMap_line (k : Type u) [Field k] :
    IsExtensionMap (openInclusion (line k) (punctured k)) (restrictionMap (line k) (punctured k)) ∧
      ¬ IsIso (restrictionMap (line k) (punctured k)) := by
  have : IsIntegral (Spec (CommRingCat.of (Polynomial k))) := inferInstance
  have : IrreducibleSpace (line k).left :=
    inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of (Polynomial k))))
  refine ⟨isExtensionMap_restrictionMap _ _ ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, fun h => ?_⟩
  · exact Polynomial.X_ne_zero
  let t : Γ((line k).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X
  have hbij : Function.Bijective (restrictSections (line k) (inOpen_le (line k) (punctured k) ⊤)) :=
    bijective_app_of_iso (asIso (restrictionMap (line k) (punctured k))) ⊤
  have hle : inOpen (line k) (punctured k) ⊤ ≤ (line k).left.basicOpen t := by
    rintro _ ⟨y, -, rfl⟩
    rw [show (line k).left.basicOpen t = punctured k from
      basicOpen_eq_of_affine (R := CommRingCat.of (Polynomial k)) (Polynomial.X : Polynomial k)]
    exact y.2
  have hu : IsUnit (restrictSections (line k) (inOpen_le (line k) (punctured k) ⊤) t) :=
    (congrArg IsUnit (restrictSections_restrictSections (line k) le_top hle t)).mp
      ((RingedSpace.isUnit_res_basicOpen (line k).left.toRingedSpace t).map
        (restrictSections (line k) hle))
  have ht : IsUnit t :=
    (isUnit_map_iff (MulEquiv.ofBijective
      (restrictSections (line k) (inOpen_le (line k) (punctured k) ⊤)) hbij) t).1 hu
  refine Polynomial.not_isUnit_X (?_ : IsUnit (Polynomial.X : Polynomial k))
  exact (congrArg IsUnit (Iso.inv_hom_id_apply
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))) Polynomial.X)).mp
      (ht.map (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom)

/-- So for an open immersion a map that extends an isomorphism need not be one. -/
theorem exists_isExtensionMap_not_isIso : ∃ (k : Type) (_ : Field k)
    (X Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ X) (_ : IsOpenImmersion f.left)
    (M N : SheafOfModules.{0} (differentialOperatorSheaf X)) (φ : M ⟶ N),
    IsExtensionMap f φ ∧ ¬ IsIso φ :=
  ⟨ℚ, inferInstance, line ℚ, _, openInclusion (line ℚ) (punctured ℚ),
    inferInstanceAs (IsOpenImmersion (punctured ℚ).ι), _, _, _, isExtensionMap_line ℚ⟩

end ClassicalLanglands.ExtensionMapTests

end

end
