import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.SmallAcyclic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Grothendieck abelian categories are locally presentable

Every object of a Grothendieck abelian category is presentable, and the category is locally
presentable; in particular so is its category of cochain complexes.
-/

open CategoryTheory Category Limits Opposite

universe w v u

namespace CategoryTheory.IsGrothendieckAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- A map to a `κ`-filtered colimit factors through one of the objects when `κ` bounds the
subobjects of the source and of one coproduct of copies of a separator. -/
lemma exists_factorization_of_isColimit {G X : C} (hG : IsSeparator G) {J : Type w}
    [SmallCategory J] {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hX : HasCardinalLT (Subobject X) κ)
    (hP : HasCardinalLT (Subobject (∐ fun _ : Shrink.{w} (Subobject X) ↦ G)) κ)
    {Y : J ⥤ C} {c : Cocone Y} (hc : IsColimit c) (z : X ⟶ c.pt) :
    ∃ (j : J) (y : X ⟶ Y.obj j), z = y ≫ c.ι.app j := by
  have := isFiltered_of_isCardinalFiltered J κ
  -- the diagram of images of the stages in the colimit
  let S : J ⥤ C :=
    { obj := fun j ↦ image (c.ι.app j)
      map := fun {j k} f ↦ image.lift
        { I := image (c.ι.app k)
          m := image.ι (c.ι.app k)
          e := Y.map f ≫ factorThruImage (c.ι.app k)
          fac := by rw [assoc, image.fac, c.w] }
      map_id := fun j ↦ by
        rw [← cancel_mono (image.ι (c.ι.app j)), image.lift_fac, id_comp]
      map_comp := fun {i j k} f g ↦ by
        rw [← cancel_mono (image.ι (c.ι.app k))]
        refine (image.lift_fac _).trans (Eq.symm ?_)
        rw [assoc]
        erw [image.lift_fac, image.lift_fac] }
  have : ∀ (j k : J) (f : j ⟶ k), Mono (S.map f) := fun j k f ↦ by
    have h : S.map f ≫ image.ι (c.ι.app k) = image.ι (c.ι.app j) := image.lift_fac _
    exact mono_of_mono_fac h
  let α : S ⟶ (Functor.const J).obj c.pt :=
    { app := fun j ↦ image.ι (c.ι.app j)
      naturality := fun j k f ↦ (image.lift_fac _).trans (comp_id _).symm }
  have : ∀ j, Mono (α.app j) := fun j ↦ inferInstanceAs (Mono (image.ι (c.ι.app j)))
  let s : Cocone S := Cocone.mk _ α
  have hs : IsColimit s := by
    have := IsFiltered.isConnected J
    let φ := colimit.desc S s
    have : Mono φ := by
      have := NatTrans.mono_of_mono_app α
      exact colim.map_mono' α (colimit.isColimit S) (isColimitConstCocone J c.pt) φ
        (fun j ↦ (colimit.ι_desc s j).trans (comp_id _).symm)
    have : Epi φ := ⟨fun a b h ↦ hc.hom_ext fun j ↦ by
      have hj := factorThruImage (c.ι.app j) ≫= (colimit.ι S j ≫= h)
      simp only [φ, colimit.ι_desc_assoc] at hj
      change factorThruImage (c.ι.app j) ≫ image.ι (c.ι.app j) ≫ a =
        factorThruImage (c.ι.app j) ≫ image.ι (c.ι.app j) ≫ b at hj
      rwa [image.fac_assoc, image.fac_assoc] at hj⟩
    have : IsIso φ := isIso_of_mono_of_epi φ
    have : IsIso ((colimit.isColimit S).desc s) := this
    exact IsColimit.ofPointIso (colimit.isColimit S)
  obtain ⟨j, y, hy⟩ := IsPresentable.surjectivity hs hX z
  -- lift the factorisation to a cover of `X` by copies of `G`
  let p := pullback.snd (factorThruImage (c.ι.app j)) y
  obtain ⟨r, hr⟩ := Abelian.exists_lifts_indexed_by_subobjects.{w} hG p (𝟙 X) (𝟙 X)
    ⟨_, p, inferInstance, 𝟙 _, by simp⟩
  let e : (∐ fun _ : Shrink.{w} (Subobject X) ↦ G) ⟶ X := r ≫ p
  have : Epi e := Preadditive.epi_of_cancel_zero _ fun h hh ↦ by
    simpa using hr h (by simpa [e] using hh)
  let y₀ := r ≫ pullback.fst (factorThruImage (c.ι.app j)) y
  have hy₀ : y₀ ≫ c.ι.app j = e ≫ z := by
    rw [hy]
    change _ = e ≫ y ≫ image.ι (c.ι.app j)
    simp only [y₀, e, p, assoc, ← pullback.condition_assoc, image.fac]
  -- the relations die at a later stage
  obtain ⟨k, f, hf⟩ := IsPresentable.injectivity₀ hc
    (hP.of_injective _ (Subobject.map_obj_injective (kernel.ι e))) (kernel.ι e ≫ y₀)
    (by rw [assoc, hy₀, kernel.condition_assoc, zero_comp])
  refine ⟨k, Abelian.epiDesc e (y₀ ≫ Y.map f) (by simpa using hf), ?_⟩
  rw [← cancel_epi e, ← hy₀, Abelian.comp_epiDesc_assoc, assoc y₀, c.w]

variable (C) in
/-- Every object of a Grothendieck abelian category is presentable. -/
theorem exists_isCardinalPresentable (X : C) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsCardinalPresentable X κ := by
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{w}
    (Subobject X ⊕ Subobject (∐ fun _ : Shrink.{w} (Subobject X) ↦ separator C))
  have : Fact κ.IsRegular := ⟨hκ'⟩
  refine ⟨κ, inferInstance, ⟨fun J _ _ ↦ ⟨fun {Y} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩⟩
  have := isFiltered_of_isCardinalFiltered J κ
  exact Types.FilteredColimit.isColimitOf' _ _
    (fun z ↦ exists_factorization_of_isColimit (isSeparator_separator C)
      (hκ.of_injective _ Sum.inl_injective) (hκ.of_injective _ Sum.inr_injective) hc z)
    (IsPresentable.injectivity hc (hκ.of_injective _ Sum.inl_injective))

/-- A Grothendieck abelian category is locally presentable. -/
instance isLocallyPresentable : IsLocallyPresentable.{w} C where
  exists_cardinal := by
    obtain ⟨κ, _, hκ⟩ := exists_isCardinalPresentable.{w} C (separator C)
    refine ⟨κ, inferInstance,
      (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).2
        ⟨.singleton (separator C), inferInstance, ?_, ?_⟩⟩
    · rw [ObjectProperty.isStrongGenerator_iff]
      refine ⟨(isSeparator_separator C), fun X Y i _ h ↦ ?_⟩
      have : Epi i := Preadditive.epi_of_cancel_zero _ fun g hg ↦
        IsSeparator.def (isSeparator_separator C) _ _ fun x ↦ by
          obtain ⟨x', hx'⟩ := h _ ((ObjectProperty.singleton_iff _ _).2 rfl) x
          rw [← hx', comp_zero]
          simp [hg]
      exact isIso_of_mono_of_epi i
    · rintro _ h
      obtain rfl := (ObjectProperty.singleton_iff _ _).1 h
      exact hκ

end CategoryTheory.IsGrothendieckAbelian
