import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Full subcategories of stacks

A property of the objects of a category fibred in groupoids that passes to inverse images gives a
full subcategory that is fibred in groupoids. If objects glue and the property is local, then the
objects with the property glue.

## Main results

* `CategoryTheory.Functor.IsFiberedInGroupoids.of_property`
* `CategoryTheory.Functor.GluesHom.of_property`, `CategoryTheory.Functor.GluesObj.of_property`
-/

noncomputable section

universe w v w' v'

namespace CategoryTheory.Functor

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {P : ObjectProperty 𝒳} (hP : ∀ ⦃z y⦄, (z ⟶ y) → P y → P z)

include hP

omit hP in
/-- Full subcategories that are closed under inverse images are fibred in groupoids. -/
theorem IsFiberedInGroupoids.of_property [p.IsFiberedInGroupoids]
    (hP : ∀ ⦃z y⦄, (z ⟶ y) → P y → P z) : (P.ι ⋙ p).IsFiberedInGroupoids where
  exists_lift {a R} f := by
    obtain ⟨b, φ, h, hφ⟩ := exists_restrict p a.obj f
    let b' : P.FullSubcategory := ⟨b, hP φ a.2⟩
    exact ⟨b', ObjectProperty.homMk φ, IsHomLift.of_fac' (P.ι ⋙ p) f
      (ObjectProperty.homMk φ : b' ⟶ a) h rfl (by simpa using hφ)⟩
  isStronglyCartesian {a b} φ :=
    { toIsHomLift := .map φ
      universal_property' := fun {a'} g f' hf' ↦ by
        obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := existsUnique_lift (p := p) φ.hom f'.hom g
          (IsHomLift.eq_of_isHomLift (P.ι ⋙ p) (g ≫ (P.ι ⋙ p).map φ) f')
        refine ⟨ObjectProperty.homMk χ, ⟨?_, ObjectProperty.hom_ext _ h₂⟩, fun χ' ⟨h, h'⟩ ↦ ?_⟩
        · subst h₁
          exact .map (ObjectProperty.homMk χ : a' ⟶ a)
        · exact ObjectProperty.hom_ext _ (hu _ ⟨(IsHomLift.eq_of_isHomLift (P.ι ⋙ p) g χ').symm,
            congrArg (·.hom) h'⟩) }

/-- Maps glue in full subcategories that are closed under inverse images. -/
theorem GluesHom.of_property {J : GrothendieckTopology 𝒮} (hp : p.GluesHom J) :
    (P.ι ⋙ p).GluesHom J := fun a b g R hR m hm hmm ↦ by
  obtain ⟨n, ⟨hn, hn'⟩, hu⟩ := @hp a.obj b.obj g R hR
    (fun c φ h ↦ (m ⟨c, hP φ a.2⟩ ⟨φ⟩ h).hom) (fun c φ h ↦ hm ⟨c, hP φ a.2⟩ ⟨φ⟩ h)
    fun c c' ψ φ h ↦ congrArg (·.hom) (hmm ⟨c, hP φ a.2⟩ ⟨c', hP ψ (hP φ a.2)⟩ ⟨ψ⟩ ⟨φ⟩ h)
  exact ⟨⟨n⟩, ⟨hn, fun c φ h ↦ ObjectProperty.hom_ext _ (hn' c.obj φ.hom h)⟩, fun n' ⟨h, h'⟩ ↦
    ObjectProperty.hom_ext _ (hu _ ⟨h, fun c φ hφ ↦
      congrArg (·.hom) (h' ⟨c, hP φ a.2⟩ ⟨φ⟩ hφ)⟩)⟩

/-- Objects glue in a full subcategory that is closed under inverse images and given by a local
property. -/
theorem GluesObj.of_property [p.IsFiberedInGroupoids] {J : GrothendieckTopology 𝒮}
    (hp : p.GluesObj J)
    (hPJ : ∀ ⦃b : 𝒳⦄, ∀ R ∈ J (p.obj b), (∀ ⦃c⦄ (φ : c ⟶ b), R (p.map φ) → P c) → P b) :
    (P.ι ⋙ p).GluesObj J := fun S R hR D hD _ ↦ by
  have e (j : R.arrows.category) : p.obj (D.obj j).obj = j.obj.left := congr_obj hD j
  obtain ⟨b, rfl, φ, hφ, hnat⟩ : ∃ (b : 𝒳) (hb : p.obj b = S) (φ : ∀ j, (D.obj j).obj ⟶ b),
      (∀ j, p.map (φ j) = eqToHom (e j) ≫ j.obj.hom ≫ eqToHom hb.symm) ∧
        ∀ {i j : R.arrows.category} (u : i ⟶ j), (D.map u).hom ≫ φ j = φ i := by
    obtain ⟨b, hb, φ, hφ, -, hnat⟩ := hp R hR (D ⋙ P.ι) hD
      fun _ _ _ ↦ IsFiberedInGroupoids.isStronglyCartesian _
    exact ⟨b, hb, φ, hφ, hnat⟩
  have hb : P b := hPJ R hR fun c ψ h ↦ by
    let j : R.arrows.category := R.arrows.categoryMk (p.map ψ) h
    obtain ⟨l, -⟩ := IsFiberedInGroupoids.existsUnique_lift (p := p) (φ j) ψ (eqToHom (e j).symm)
      (by simp [hφ, j])
    exact hP l (D.obj j).property
  have := IsFiberedInGroupoids.of_property (p := p) hP
  exact ⟨⟨b, hb⟩, rfl, fun j ↦ ⟨φ j⟩, hφ, fun j ↦ IsFiberedInGroupoids.isStronglyCartesian _,
    fun u ↦ ObjectProperty.hom_ext _ (hnat u)⟩

end CategoryTheory.Functor
