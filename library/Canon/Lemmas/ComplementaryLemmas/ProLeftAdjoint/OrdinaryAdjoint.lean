import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.FullyFaithful
import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.Transpose
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Left adjoints with values in a larger quasicategory

Let `i : D ⟶ Y` be fully faithful.  If `F` is left adjoint to `G : D ⟶ C`, then the arrows
`x ⟶ G y` are also the arrows from `i (F x)` to `i y`.

## Main results

* `ComplementaryLemmas.isEquivalenceOver_comp`: equivalences over a base compose.
* `ComplementaryLemmas.exists_isEquivalenceOver_comma_adjunction_comp`: the arrows to `G y`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

/-- Equivalences over a base compose. -/
theorem isEquivalenceOver_comp {X Y Z S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S}
    {r : Z ⟶ S} {a : X ⟶ Y} {b : Y ⟶ Z} (ha : IsEquivalenceOver p q a)
    (hb : IsEquivalenceOver q r b) : IsEquivalenceOver p r (a ≫ b) := by
  obtain ⟨ha₀, a', ha', ha₁, ha₂⟩ := ha
  obtain ⟨hb₀, b', hb', hb₁, hb₂⟩ := hb
  have := ha₁.innerFibration
  have := hb₂.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Z := quasicategory_of_innerFibration r
  refine ⟨by rw [Category.assoc, hb₀, ha₀], b' ≫ a', by rw [Category.assoc, ha', hb'], ?_, ?_⟩
  · refine LanglandsSpectral.areNaturallyEquivalentOver_trans ha₁ ?_
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left a
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) a' ha' hb₁)
  · refine LanglandsSpectral.areNaturallyEquivalentOver_trans ?_ hb₂
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left b'
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := r) b hb₀ ha₂)

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **Left adjoints followed by a fully faithful functor**: the arrows `x ⟶ G y` are equivalent,
over the pairs of objects, to the arrows from `L x` to `i y`, where `L` is `F` followed by `i`. -/
theorem exists_isEquivalenceOver_comma_adjunction_comp {C D : SSet.QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} (adj : InfinityCat.Adjunction F G) {Y : SSet.{u}} [Quasicategory Y]
    {i : D.obj ⟶ Y} (hi : ∀ K : SSet.{u}, (hoEHomMap K i).Full ∧ (hoEHomMap K i).Faithful)
    {L : C.obj ⟶ Y} (hL : F.hom ≫ i = L) : ∃ Φ : comma (𝟙 C.obj) G.hom ⟶ comma L i,
      IsEquivalenceOver (comma.toProd (𝟙 C.obj) G.hom) (comma.toProd L i) Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isEquivalenceOver_comma_adjunction adj
  obtain ⟨Ψ, hΨ⟩ := exists_isEquivalenceOver_comma_comp hi hL (Category.id_comp i)
  have : Quasicategory (C.obj ⊗ D.obj) := quasicategory_tensorObj _ _
  exact ⟨Φ ≫ Ψ, isEquivalenceOver_comp hΦ hΨ⟩

end ComplementaryLemmas
