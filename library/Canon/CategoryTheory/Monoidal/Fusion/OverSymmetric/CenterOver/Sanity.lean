import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOver
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled

noncomputable section

namespace CenterOverSanity

open CategoryTheory MonoidalCategory PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

universe w v u v₁ u₁

/-- The inverse self-braiding of the fermion of `sVec` is `-1`.
See more: Lan, Kong, Wen, Modular extensions, sVec with its `Z_2`-graded braiding, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem braiding_odd_inv : (β_ SVecFD.odd SVecFD.odd).inv = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) :=
  Iso.inv_ext (by
    rw [SVecFD.braiding_odd, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
      neg_neg])

/-- `T(f)`, the image of the fermion of `sVec` in `Z(sVec)` under the canonical embedding.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
abbrev Tf : Center SVecFD := (FusionCatOver.self ℂ SVecFD).T.toFunctor.obj SVecFD.odd

/-- In `Z(sVec)` (Mathlib's default braiding), the braiding of `T(f)` with itself is `-1`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem braiding_Tf_Tf : (β_ Tf Tf).hom.f = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  change (β_ SVecFD.odd SVecFD.odd).inv = _
  exact braiding_odd_inv

/-- `T(f)` lies in `Z_{/sVec}(sVec)`, although its braiding with `T(f)` is `-1`: the condition is
on the double braiding `c_{y,x} ∘ c_{x,y}`, which is `(-1)(-1) = 1` here. Reading the condition
as one on the single braiding would fail at `T(f)`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem Tf_mem_centerOver_and_braiding :
    (FusionCatOver.self ℂ SVecFD).centerOver Tf ∧
      (β_ Tf Tf).hom.f = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) :=
  ⟨FusionCatOver.T_obj_mem_centerOver _ _, braiding_Tf_Tf⟩

/-- See more: Lan, Kong, Wen, Modular extensions, Section 3.1, pdf p. 8; Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem tensor_and_unit_mem :
    (FusionCatOver.self ℂ SVecFD).centerOver (Tf ⊗ Tf) ∧
      (FusionCatOver.self ℂ SVecFD).centerOver (𝟙_ (Center SVecFD)) :=
  ⟨ObjectProperty.prop_tensor (FusionCatOver.T_obj_mem_centerOver _ _)
      (FusionCatOver.T_obj_mem_centerOver _ _),
    (FusionCatOver.centerOver_isMonoidal _).prop_unit⟩

/-- `η(f)`, the fermion in `Z_{/sVec}(sVec)`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
abbrev ηf : (FusionCatOver.self ℂ SVecFD).CenterOver :=
  (FusionCatOver.self ℂ SVecFD).centerOverη.obj SVecFD.odd

/-- In the braided category `Z_{/sVec}(sVec)`, the self-braiding of `η(f)` is `-1`: the braiding
of `CenterOver` is the one of `Z(sVec)`, not a trivial (symmetric, `+1`) one.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem braiding_ηf_ηf : (β_ ηf ηf).hom.hom.f = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) :=
  braiding_Tf_Tf

/-- `η(f)` is transparent in `Z_{/sVec}(sVec)`, with self-braiding `-1`: it lies in the Müger
centre of `Z_{/E}(A)`, as the embedding of `E` must (Definition 3.10), and the Müger centre is not
the objects with trivial self-braiding.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10,
  pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem ηf_transparent : BraidedCategory.IsTransparent ηf ∧
    (β_ ηf ηf).hom.hom.f = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) :=
  ⟨FusionCatOver.isTransparent_centerOverη_obj _ _, braiding_ηf_ηf⟩

/-- `η(f) ≇ η(𝟙)` in `Z_{/sVec}(sVec)`: the embedding does not identify the fermion with the
unit.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 5.10.
Catalogue: qt-def-super-witt-group. -/
theorem ηf_not_iso_unit :
    IsEmpty (ηf ≅ (FusionCatOver.self ℂ SVecFD).centerOverη.obj (𝟙_ SVecFD)) :=
  ⟨fun e => SVecFD.odd_not_iso_unit.false
    ((FusionCatOver.self ℂ SVecFD).T.toFunctor.preimageIso
      ((FusionCatOver.self ℂ SVecFD).centerOver.ι.mapIso e))⟩

/-- The tensor structure of `η` at `(f, f)` is the one of `T = ι_0`: its component in `sVec` is
the identity of `f ⊗ f` (the tensor structure of `X ↦ (X, c̃(X, -))` is the identity).
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
theorem μ_ηf_ηf :
    ((FusionCatOver.self ℂ SVecFD).centerOverηCoreMonoidal.μIso SVecFD.odd
      SVecFD.odd).hom.hom.f = 𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  simp only [FusionCatOver.centerOverηCoreMonoidal, FusionCatOver.self, Center.ofReverseBraided,
    ObjectProperty.isoMk, ObjectProperty.homMk]
  rfl

/-- The fusion rule `f ⊗ f ≅ 𝟙` of `sVec` is carried into `Z_{/sVec}(sVec)` by the tensor
structure of `η`: `η(f) ⊗ η(f) ≅ η(f ⊗ f) ≅ η(𝟙) ≅ 𝟙`, through `μ`, `η(f ⊗ f ≅ 𝟙)` and `ε⁻¹`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; sVec, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem ηf_tensor_ηf_iso_unit :
    Nonempty (ηf ⊗ ηf ≅ 𝟙_ (FusionCatOver.self ℂ SVecFD).CenterOver) :=
  ⟨(FusionCatOver.self ℂ SVecFD).centerOverηCoreMonoidal.μIso SVecFD.odd SVecFD.odd ≪≫
    (FusionCatOver.self ℂ SVecFD).centerOverη.mapIso SVecFD.oddSq ≪≫
      (FusionCatOver.self ℂ SVecFD).centerOverηCoreMonoidal.εIso.symm⟩

/-- The braided structure of `η` at `(f, f)`: `μ ≫ η(c_{f,f}) = c_{η f, η f} ≫ μ`, and the braiding
of `Z_{/sVec}(sVec)` at `(η f, η f)` is `-1`; so `η(c_{f,f}) ∘ μ = -μ` (in components in `sVec`).
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem η_braided_odd :
    letI := (FusionCatOver.self ℂ SVecFD).centerOverηBraided
    (Functor.LaxMonoidal.μ (FusionCatOver.self ℂ SVecFD).centerOverη SVecFD.odd SVecFD.odd ≫
        (FusionCatOver.self ℂ SVecFD).centerOverη.map (β_ SVecFD.odd SVecFD.odd).hom).hom.f =
      -(Functor.LaxMonoidal.μ (FusionCatOver.self ℂ SVecFD).centerOverη SVecFD.odd
        SVecFD.odd).hom.f := by
  let _ := (FusionCatOver.self ℂ SVecFD).centerOverηBraided
  rw [Functor.LaxBraided.braided]
  change (β_ ηf ηf).hom.hom.f ≫ _ = _
  rw [braiding_ηf_ηf]
  exact (Preadditive.neg_comp _ _).trans (congrArg Neg.neg (Category.id_comp _))

/-- The embedding `η : sVec ⥤ Z_{/sVec}(sVec)` is full and faithful (Mathlib's instances on a
lift of the full and faithful `T`).
See more: Lan, Kong, Wen, Modular extensions, Definition 3.10, pdf p. 12; Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem η_full_faithful :
    (FusionCatOver.self ℂ SVecFD).centerOverη.Full ∧
      (FusionCatOver.self ℂ SVecFD).centerOverη.Faithful :=
  ⟨show (ObjectProperty.lift _ _ _).Full from inferInstance,
    show (ObjectProperty.lift _ _ _).Faithful from inferInstance⟩

section General

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

/-- Membership in `Z_{/E}(A)` is the same for Mathlib's default braiding on `Z(A)` and for its
reverse (the braiding of DGNO, for which `T` is braided): the convention is immaterial.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.11, pdf p. 27; pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem centerOver_iff_reverse (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    (Z : Center A.carrier) :
    A.centerOver Z ↔ @BraidedCategory.centralizer _ _ _ (reverseBraiding _)
      (fun W => ∃ X, A.T.toFunctor.obj X = W) Z := by
  refine forall₂_congr fun W _ => ?_
  change _ ↔ (β_ Z W).inv ≫ (β_ W Z).inv = 𝟙 _
  constructor
  · intro h
    rw [Iso.hom_comp_eq_id] at h
    rw [← h, Iso.inv_hom_id]
  · intro h
    rw [Iso.comp_inv_eq_id] at h
    rw [← h, Iso.inv_hom_id]

end General

end CenterOverSanity
