import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageBimodule
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormCompose
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftSheaf

/-!
# Composing germs of operators on forms with operators on forms

For maps `g : X ⟶ Z` and `p : Z ⟶ Y` of smooth schemes a section of `g⁻¹D_{Y←Z}` and a section of
`D_{Z←X}` over the same open have a composite in `D_{Y←X}`: near every point it is the composite
of the second with a section of `D_{Y←Z}` having the given germs. It is biadditive, commutes with
restriction, is balanced over `g⁻¹D_Z` and is linear over the operators of `X` and `Y`.

## Main definitions

* `ClassicalLanglands.formComposite`: the composite.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The germ at a point of a family of operators on forms. -/
def formGerm {Z Y : Over (Spec (CommRingCat.of k))} (p : Z ⟶ Y) {V : Z.left.Opens} {z : Z.left}
    (hz : z ∈ V) :
    (formSetting p).operators V →+ ↑(TopCat.Presheaf.stalk (formSetting p).presheaf z) :=
  (TopCat.Presheaf.germ (formSetting p).presheaf V z hz).hom

omit [CharZero k] in
/-- Families of operators on forms with the same germ agree near the point. -/
theorem exists_formRestrict_eq {Z Y : Over (Spec (CommRingCat.of k))} (p : Z ⟶ Y)
    {V V' : Z.left.Opens} {z : Z.left} (hz : z ∈ V) (hz' : z ∈ V')
    (φ : (formSetting p).operators V) (φ' : (formSetting p).operators V')
    (e : formGerm p hz φ = formGerm p hz' φ') :
    ∃ (W : Z.left.Opens) (h : W ≤ V) (h' : W ≤ V'), z ∈ W ∧
      (formSetting p).restrict h φ = (formSetting p).restrict h' φ' := by
  obtain ⟨W, hzW, i, j, he⟩ := TopCat.Presheaf.germ_eq (formSetting p).presheaf z hz hz' φ φ' e
  exact ⟨W, i.le, j.le, hzW, he⟩

/-- Families of operators on forms that agree near every point are equal. -/
theorem formOperators_ext_nhds {Z Y : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth Y.hom]
    {p : Z ⟶ Y} {U : Z.left.Opens} {φ φ' : (formSetting p).operators U}
    (h : ∀ x ∈ U, ∃ (W : Z.left.Opens) (hW : W ≤ U), x ∈ W ∧
      (formSetting p).restrict hW φ = (formSetting p).restrict hW φ') : φ = φ' :=
  (formRelativeAction p).ext_nhds fun x hx =>
    let ⟨W, hW, hx', e⟩ := h x hx
    ⟨W, homOfLE hW, hx', e⟩

variable {X Z Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom]
  (g : X ⟶ Z) (p : Z ⟶ Y)

/-- The sections of `g⁻¹D_{Y←Z}` over an open. -/
abbrev TransferGerms (W : X.left.Opens) : Type u :=
  germSubmodule g.left.base
    ((transferBimoduleLeft p).leftSheaf (isSheaf_transferBimoduleLeft p)) W

/-- The bimodule `g⁻¹D_{Y←Z}` over `g⁻¹p⁻¹D_Y` and `g⁻¹D_Z`. -/
abbrev transferGermsBimodule : RelativeBimodule (𝟙 X.left.toTopCat)
    (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj).obj
    (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj).obj :=
  (transferBimoduleLeft p).inverseImage g.left.base (isSheaf_transferBimoduleLeft p)

/-- The sections of `g⁻¹p⁻¹D_Y` over an open. -/
abbrev TransferScalars (W : X.left.Opens) : Type u :=
  (inverseImageRing g.left.base
    (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj).obj.obj (op W)

/-- On an open the family of germs `s` is given by the operator `φ`. -/
abbrev IsTransferGivenBy {W : X.left.Opens} (s : TransferGerms g p W) (W₀ : X.left.Opens)
    {V : Z.left.Opens} (φ : (formSetting p).operators V) : Prop :=
  IsModuleGivenBy g.left.base
    ((transferBimoduleLeft p).leftSheaf (isSheaf_transferBimoduleLeft p)) s.1 W₀ φ

variable {g p}

omit [Smooth Z.hom] in
/-- Operators on forms of `Z` with the same germs at the image points have the same composites. -/
lemma composeFormOperators_eq_of_germ_eq {W : X.left.Opens} {V V' : Z.left.Opens}
    (h : W ≤ g.left ⁻¹ᵁ V) (h' : W ≤ g.left ⁻¹ᵁ V') (ψ : (formSetting g).operators W)
    (φ : (formSetting p).operators V) (φ' : (formSetting p).operators V')
    (e : ∀ x (hx : x ∈ W), formGerm p (z := g.left x) (h hx) φ =
      formGerm p (z := g.left x) (h' hx) φ') :
    composeFormOperators h ψ φ = composeFormOperators h' ψ φ' :=
  formOperators_ext_nhds fun x hx => by
    have h₀ := exists_formRestrict_eq p (z := g.left x) (h hx) (h' hx) φ φ' (e x hx)
    obtain ⟨V'', hi, hj, hx'', he⟩ := h₀
    have hW : W ⊓ g.left ⁻¹ᵁ V'' ≤ g.left ⁻¹ᵁ V'' := inf_le_right
    refine ⟨W ⊓ g.left ⁻¹ᵁ V'', inf_le_left, ⟨hx, hx''⟩, ?_⟩
    let ψ' := (formSetting g).restrict (inf_le_left : W ⊓ g.left ⁻¹ᵁ V'' ≤ W) ψ
    exact (restrict_composeFormOperators inf_le_left h ψ φ).trans
      ((composeFormOperators_restrict hi hW (inf_le_left.trans h) ψ' φ).symm.trans
        ((congrArg (composeFormOperators hW ψ') he).trans
          ((composeFormOperators_restrict hj hW (inf_le_left.trans h') ψ' φ').trans
            (restrict_composeFormOperators inf_le_left h' ψ φ').symm)))

omit [Smooth Z.hom] in
/-- Composites given on two opens agree where the germs do. -/
lemma restrict_composeFormOperators_eq {W W₁ W₂ W' : X.left.Opens} {V₁ V₂ : Z.left.Opens}
    (hW₁ : W₁ ≤ W) (hW₂ : W₂ ≤ W) (h₁ : W' ≤ W₁) (h₂ : W' ≤ W₂) (hV₁ : W₁ ≤ g.left ⁻¹ᵁ V₁)
    (hV₂ : W₂ ≤ g.left ⁻¹ᵁ V₂) (ψ : (formSetting g).operators W)
    (φ₁ : (formSetting p).operators V₁) (φ₂ : (formSetting p).operators V₂)
    (e : ∀ y (hy : y ∈ W'), formGerm p (hV₁ (h₁ hy)) φ₁ = formGerm p (hV₂ (h₂ hy)) φ₂) :
    (formSetting (g ≫ p)).restrict h₁
        (composeFormOperators hV₁ ((formSetting g).restrict hW₁ ψ) φ₁) =
      (formSetting (g ≫ p)).restrict h₂
        (composeFormOperators hV₂ ((formSetting g).restrict hW₂ ψ) φ₂) := by
  refine (restrict_composeFormOperators h₁ hV₁ ((formSetting g).restrict hW₁ ψ) φ₁).trans
    (Eq.trans ?_ (restrict_composeFormOperators h₂ hV₂ ((formSetting g).restrict hW₂ ψ) φ₂).symm)
  exact composeFormOperators_eq_of_germ_eq (W := W') (h₁.trans hV₁) (h₂.trans hV₂)
    ((formSetting g).restrict (h₁.trans hW₁) ψ) φ₁ φ₂ e

/-- `u` is the composite of `ψ` with the germs `s`. -/
def IsFormComposite {W : X.left.Opens} (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) (u : (formSetting (g ≫ p)).operators W) : Prop :=
  ∀ x ∈ W, ∃ (W₀ : X.left.Opens) (V : Z.left.Opens) (φ : (formSetting p).operators V)
    (hW : W₀ ≤ W) (hV : W₀ ≤ g.left ⁻¹ᵁ V), x ∈ W₀ ∧ IsTransferGivenBy g p s W₀ φ ∧
      (formSetting (g ≫ p)).restrict hW u =
        composeFormOperators hV ((formSetting g).restrict hW ψ) φ

lemma IsFormComposite.restrict_eq {W : X.left.Opens} {s : TransferGerms g p W}
    {ψ : (formSetting g).operators W} {u : (formSetting (g ≫ p)).operators W}
    (hu : IsFormComposite s ψ u) {W₀ : X.left.Opens} {V : Z.left.Opens}
    {φ : (formSetting p).operators V} (hs : IsTransferGivenBy g p s W₀ φ) (hW : W₀ ≤ W)
    (hV : W₀ ≤ g.left ⁻¹ᵁ V) :
    (formSetting (g ≫ p)).restrict hW u =
      composeFormOperators hV ((formSetting g).restrict hW ψ) φ := by
  refine (formRelativeAction (g ≫ p)).ext_nhds fun x hx => ?_
  obtain ⟨W₁, V₁, φ₁, hW₁, hV₁, hx₁, hs₁, e⟩ := hu x (hW hx)
  refine ⟨W₀ ⊓ W₁, homOfLE inf_le_left, ⟨hx, hx₁⟩, ?_⟩
  exact (congrArg ((formSetting (g ≫ p)).restrict (inf_le_right : W₀ ⊓ W₁ ≤ W₁)) e).trans
    (restrict_composeFormOperators_eq hW₁ hW inf_le_right inf_le_left hV₁ hV ψ φ₁ φ
      fun y hy => (hs₁.2.2 y hy.2).symm.trans (hs.2.2 y hy.1))

variable (g p)

theorem existsUnique_isFormComposite {W : X.left.Opens} (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) : ∃! u, IsFormComposite s ψ u := by
  choose W₀ V φ hxW hφ using fun x : W => s.2 x.1 x.2
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨(formRelativeAction (g ≫ p)).carrier, (formRelativeAction (g ≫ p)).isSheaf⟩ W₀ W
    (fun x => homOfLE (hφ x).1) (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩)
    (fun x => composeFormOperators (hφ x).2.1 ((formSetting g).restrict (hφ x).1 ψ) (φ x))
    fun x y => restrict_composeFormOperators_eq (hφ x).1 (hφ y).1 inf_le_left inf_le_right
      (hφ x).2.1 (hφ y).2.1 ψ (φ x) (φ y)
      fun z hz => ((hφ x).2.2 z hz.1).symm.trans ((hφ y).2.2 z hz.2)
  have hu' : IsFormComposite s ψ u := fun x hx =>
    ⟨W₀ ⟨x, hx⟩, V _, φ _, (hφ _).1, (hφ _).2.1, hxW _, hφ _, hu _⟩
  refine ⟨u, hu', fun u' hu'' => (formRelativeAction (g ≫ p)).ext_nhds fun x hx =>
    ⟨W₀ ⟨x, hx⟩, homOfLE (hφ _).1, hxW _, ?_⟩⟩
  exact (hu''.restrict_eq (hφ _) (hφ _).1 (hφ _).2.1).trans
    (hu'.restrict_eq (hφ _) (hφ _).1 (hφ _).2.1).symm

/-- Equality with a composite may be checked where the germs are given by an operator. -/
lemma isFormComposite_unique {W : X.left.Opens} (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) {u u' : (formSetting (g ≫ p)).operators W}
    (h : IsFormComposite s ψ u) (h' : IsFormComposite s ψ u') : u = u' :=
  (existsUnique_isFormComposite g p s ψ).unique h h'

variable {g p}

/-- Composites add in the second map. -/
lemma IsFormComposite.add_right {W : X.left.Opens} {s : TransferGerms g p W}
    {ψ ψ' : (formSetting g).operators W} {u u' : (formSetting (g ≫ p)).operators W}
    (hu : IsFormComposite s ψ u) (hu' : IsFormComposite s ψ' u') :
    IsFormComposite s (ψ + ψ') (u + u') := fun x hx => by
  have h₀ := s.2 x hx
  obtain ⟨W₀, V, φ, hxW, hφ⟩ := h₀
  refine ⟨W₀, V, φ, hφ.1, hφ.2.1, hxW, hφ, ?_⟩
  have e₁ := hu.restrict_eq hφ hφ.1 hφ.2.1
  have e₂ := hu'.restrict_eq hφ hφ.1 hφ.2.1
  refine (map_add ((formSetting (g ≫ p)).restrict hφ.1) u u').trans
    ((congrArg₂ (· + ·) e₁ e₂).trans ?_)
  refine (DFunLike.congr_fun (map_add (composeFormOperators (g := p) hφ.2.1)
    ((formSetting g).restrict hφ.1 ψ) ((formSetting g).restrict hφ.1 ψ')).symm φ).trans ?_
  exact congrArg (fun t => composeFormOperators (g := p) hφ.2.1 t φ)
    (map_add ((formSetting g).restrict hφ.1) ψ ψ').symm

/-- Composites add in the germs. -/
lemma IsFormComposite.add_left {W : X.left.Opens} {s s' : TransferGerms g p W}
    {ψ : (formSetting g).operators W} {u u' : (formSetting (g ≫ p)).operators W}
    (hu : IsFormComposite s ψ u) (hu' : IsFormComposite s' ψ u') :
    IsFormComposite (s + s') ψ (u + u') := fun x hx => by
  have h₁' := s.2 x hx
  have h₂' := s'.2 x hx
  obtain ⟨W₁, V₁, φ₁, hxW₁, hφ₁⟩ := h₁'
  obtain ⟨W₂, V₂, φ₂, hxW₂, hφ₂⟩ := h₂'
  have hle : W₁ ⊓ W₂ ≤ g.left ⁻¹ᵁ (V₁ ⊓ V₂) := le_inf
    (inf_le_left.trans hφ₁.2.1) (inf_le_right.trans hφ₂.2.1)
  have h₁ := hφ₁.mono inf_le_left inf_le_left hle
  have h₂ := hφ₂.mono inf_le_right inf_le_right hle
  have hW : W₁ ⊓ W₂ ≤ W := inf_le_left.trans hφ₁.1
  refine ⟨W₁ ⊓ W₂, V₁ ⊓ V₂, _, hW, hle, ⟨hxW₁, hxW₂⟩,
    ⟨h₁.1, hle, fun y hy =>
      (congrArg₂ (· + ·) (h₁.2.2 y hy) (h₂.2.2 y hy)).trans (map_add _ _ _).symm⟩, ?_⟩
  refine (map_add ((formSetting (g ≫ p)).restrict hW) u u').trans
    ((congrArg₂ (· + ·) (hu.restrict_eq h₁ hW hle) (hu'.restrict_eq h₂ hW hle)).trans ?_)
  exact (map_add (composeFormOperators (g := p) hle ((formSetting g).restrict hW ψ)) _ _).symm

variable (g p)

/-- The composite, as a section. -/
def formCompositeFun {W : X.left.Opens} (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) : (formSetting (g ≫ p)).operators W :=
  (existsUnique_isFormComposite g p s ψ).choose

lemma isFormComposite_formCompositeFun {W : X.left.Opens} (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) : IsFormComposite s ψ (formCompositeFun g p s ψ) :=
  (existsUnique_isFormComposite g p s ψ).choose_spec.1

/-- **The composite of germs of `D_{Y←Z}` with a section of `D_{Z←X}`.** -/
def formComposite (W : X.left.Opens) :
    TransferGerms g p W →+ (formSetting g).operators W →+
      (formSetting (g ≫ p)).operators W :=
  AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (formCompositeFun g p s) fun ψ ψ' =>
      isFormComposite_unique g p s (ψ + ψ') (isFormComposite_formCompositeFun g p s (ψ + ψ'))
        ((isFormComposite_formCompositeFun g p s ψ).add_right
          (isFormComposite_formCompositeFun g p s ψ')))
    fun s s' => AddMonoidHom.ext fun ψ =>
      isFormComposite_unique g p (s + s') ψ (isFormComposite_formCompositeFun g p (s + s') ψ)
        ((isFormComposite_formCompositeFun g p s ψ).add_left
          (isFormComposite_formCompositeFun g p s' ψ))

lemma isFormComposite_formComposite {W : X.left.Opens} (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) : IsFormComposite s ψ (formComposite g p W s ψ) :=
  isFormComposite_formCompositeFun g p s ψ

variable {g p}

/-- Where the germs are given by an operator the composite is the composite with it. -/
theorem restrict_formComposite {W W₀ : X.left.Opens} {V : Z.left.Opens}
    {s : TransferGerms g p W} {φ : (formSetting p).operators V}
    (hs : IsTransferGivenBy g p s W₀ φ) (hW : W₀ ≤ W) (hV : W₀ ≤ g.left ⁻¹ᵁ V)
    (ψ : (formSetting g).operators W) :
    (formSetting (g ≫ p)).restrict hW (formComposite g p W s ψ) =
      composeFormOperators hV ((formSetting g).restrict hW ψ) φ :=
  (isFormComposite_formComposite g p s ψ).restrict_eq hs hW hV

/-- The composite commutes with restriction. -/
theorem formComposite_restrict {W W' : X.left.Opens} (h : W' ≤ W) (s : TransferGerms g p W)
    (ψ : (formSetting g).operators W) :
    (formSetting (g ≫ p)).restrict h (formComposite g p W s ψ) =
      formComposite g p W' (moduleGermRestrict g.left.base
        ((transferBimoduleLeft p).leftSheaf (isSheaf_transferBimoduleLeft p)) h s)
          ((formSetting g).restrict h ψ) := by
  refine isFormComposite_unique g p _ _ (fun x hx => ?_)
    (isFormComposite_formComposite g p _ _)
  have h₀ := s.2 x (h hx)
  obtain ⟨W₀, V, φ, hxW, hφ⟩ := h₀
  refine ⟨W₀ ⊓ W', V, φ, inf_le_right, inf_le_left.trans hφ.2.1, ⟨hxW, hx⟩,
    ⟨inf_le_right, inf_le_left.trans hφ.2.1, fun y hy => hφ.2.2 y hy.1⟩, ?_⟩
  exact restrict_formComposite (W₀ := W₀ ⊓ W')
    ⟨inf_le_left.trans hφ.1, inf_le_left.trans hφ.2.1, fun y hy => hφ.2.2 y hy.1⟩
    (inf_le_right.trans h) (inf_le_left.trans hφ.2.1) ψ

end ClassicalLanglands
