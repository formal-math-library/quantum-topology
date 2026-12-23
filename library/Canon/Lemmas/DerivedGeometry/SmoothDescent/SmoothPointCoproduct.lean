import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.CoproductWith
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.DerivedGeometry.QCohModel

/-!
# Coproducts of smooth dg points

When semifree algebras model animated algebras, a coproduct of two smooth dg points of a prestack
is a smooth point, and its legs are smooth maps.

## Main results

* `InfinityCat.existsUnique_imageClass`: equivalences preserve coproducts.
* `DerivedGeometry.Prestack.isSmoothPoint_coproduct`: the coproduct of smooth points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

/-- An equivalence preserves coproducts. -/
theorem existsUnique_of_isEquivalence {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.IsEquivalence] {a b m : C} (i₁ : a ⟶ m) (i₂ : b ⟶ m)
    (hw : ∀ (w : C) (p₁ : a ⟶ w) (p₂ : b ⟶ w), ∃! t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂) (w : D)
    (p₁ : F.obj a ⟶ w) (p₂ : F.obj b ⟶ w) :
    ∃! t, F.map i₁ ≫ t = p₁ ∧ F.map i₂ ≫ t = p₂ := by
  obtain ⟨t, ht⟩ := exists_fac_of_isEquivalence F i₁ i₂ (fun w p p' => (hw w p p').exists) w p₁ p₂
  refine ⟨t, ht, fun t' ht' => ?_⟩
  let θ := F.objObjPreimageIso w
  obtain ⟨s, hs⟩ := F.map_surjective (t ≫ θ.inv)
  obtain ⟨s', hs'⟩ := F.map_surjective (t' ≫ θ.inv)
  refine (cancel_mono θ.inv).1 ?_
  rw [← hs, ← hs']
  refine congrArg F.map ((hw _ (i₁ ≫ s) (i₂ ≫ s)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩)
  · refine F.map_injective ?_
    rw [F.map_comp, F.map_comp, hs, hs', ← Category.assoc, ← Category.assoc, ht.1, ht'.1]
  · refine F.map_injective ?_
    rw [F.map_comp, F.map_comp, hs, hs', ← Category.assoc, ← Category.assoc, ht.2, ht'.2]

/-- An equivalence of quasicategories preserves coproducts of its homotopy categories. -/
theorem existsUnique_imageClass {X B : SSet.{u}} {Φ : X ⟶ B} (hΦ : IsEquivalence Φ)
    {a b m : X _⦋0⦌} (i₁ : hoObj a ⟶ hoObj m) (i₂ : hoObj b ⟶ hoObj m)
    (hw : ∀ (w : X _⦋0⦌) (p₁ : hoObj a ⟶ hoObj w) (p₂ : hoObj b ⟶ hoObj w),
      ∃! t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂) (w : B _⦋0⦌)
    (p₁ : hoObj (Φ.app _ a) ⟶ hoObj w) (p₂ : hoObj (Φ.app _ b) ⟶ hoObj w) :
    ∃! t : hoObj (Φ.app _ m) ⟶ hoObj w,
      imageClass Φ i₁ ≫ t = p₁ ∧ imageClass Φ i₂ ≫ t = p₂ :=
  have := isEquivalence_hoFunctor_map hΦ
  existsUnique_of_isEquivalence (SSet.hoFunctor.map Φ).toFunctor i₁ i₂ (fun w => hw w.as.as)
    (hoObj w) p₁ p₂

end InfinityCat

namespace DerivedGeometry.Prestack

open InfinityCat

variable {k : Type u} [CommRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {Y : Prestack k}

/-- A coproduct of two smooth points is smooth, and so is the leg from the second one. -/
theorem isSmoothPoint_of_coproduct {y₁ y₂ d : Y.points _⦋0⦌} (h₁ : IsSmoothPoint Y y₁)
    (h₂ : IsSmoothPoint Y y₂) (A : Edge y₁ d) (B : Edge y₂ d)
    (hd : ∀ (z : Y.points _⦋0⦌) (p₁ : hoObj y₁ ⟶ hoObj z) (p₂ : hoObj y₂ ⟶ hoObj z),
      ∃! t, edgeClass A ≫ t = p₁ ∧ edgeClass B ≫ t = p₂) :
    IsSmoothPoint Y d ∧ animatedAlgebras.IsSmooth (Y.proj.app _ B.edge) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.property : leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hsl : ∀ {p : Y.points _⦋0⦌}, IsSmoothPoint Y p →
      ∃ (Q : SSet.{u + 1}) (ρ : Q ⟶ Y.points) (_ : Quasicategory Q) (ι : Q _⦋0⦌),
        leftFibrations ρ ∧ IsStronglyInitial ι ∧
          IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e} ρ ∧ ρ.app _ ι = p :=
    fun {p} hp => by
      obtain ⟨ι, hι, h⟩ := exists_slice_vertex p
      exact ⟨_, _, inferInstance, ι, altSlice.leftFibrations_forget _, hι, hp, h⟩
  obtain ⟨Q₁, ρ₁, _, ι₁, hρ₁, hι₁, hw₁, rfl⟩ := hsl h₁
  obtain ⟨Q₂, ρ₂, _, ι₂, hρ₂, hι₂, hw₂, rfl⟩ := hsl h₂
  obtain ⟨c, a₀, b₀, hb₀, hc, hc'⟩ := IsAffineMorphismWith.exists_coproduct isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property hρ₁ hρ₂ hw₁ hw₂ hι₁ hι₂
  obtain ⟨u, ⟨hu₁, hu₂⟩, -⟩ := hc' d (edgeClass A) (edgeClass B)
  obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ := hd c (edgeClass a₀) (edgeClass b₀)
  have huv : u ≫ v = 𝟙 _ := (hc' c (edgeClass a₀) (edgeClass b₀)).unique
    ⟨by rw [← Category.assoc, hu₁, hv₁], by rw [← Category.assoc, hu₂, hv₂]⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  have hvu : v ≫ u = 𝟙 _ := (hd d (edgeClass A) (edgeClass B)).unique
    ⟨by rw [← Category.assoc, hv₁, hu₁], by rw [← Category.assoc, hv₂, hu₂]⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq u
  have hu : IsInvertibleEdge u := (isInvertibleEdge_iff_isIso_class u).2 ⟨v, huv, hvu⟩
  refine ⟨IsSmoothPoint.of_isInvertibleEdge hc u hu, ?_⟩
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff b₀ u B).2 hu₂
  exact animatedAlgebras.IsSmooth.comp (e₀₁ := b₀.map Y.proj) (e₁₂ := u.map Y.proj)
    (e₀₂ := B.map Y.proj) (s.map Y.proj) hb₀
    (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (hu.map Y.proj))

include hT

/-- **A coproduct of smooth dg points is smooth, and so is the leg from the second one.** -/
theorem isSmoothPoint_coproduct {x y d : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsSmoothPoint Y ((dgPoints.point Y).app _ x))
    (hy : IsSmoothPoint Y ((dgPoints.point Y).app _ y)) (a : Edge x d) (b : Edge y d)
    (hd : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj x ⟶ hoObj z)
      (p₂ : hoObj y ⟶ hoObj z), ∃! t, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂) :
    IsSmoothPoint Y ((dgPoints.point Y).app _ d) ∧
      animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _ b.edge) :=
  have hte : InfinityCat.IsEquivalence (dgPoints.point Y) := isEquivalence_dgPoints_fst hT Y
  isSmoothPoint_of_coproduct hx hy (a.map (dgPoints.point Y)) (b.map (dgPoints.point Y))
    (existsUnique_imageClass hte (edgeClass a) (edgeClass b) hd)

end DerivedGeometry.Prestack

end
