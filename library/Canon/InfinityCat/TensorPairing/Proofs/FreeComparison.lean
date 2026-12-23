import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.Proofs.ConservativeComparison

/-!
# A comparison over two equivalent bases of free objects

Let `R : D ⟶ D'`, let `G' : D' ⟶ X` and `F : D ⟶ X₀` be conservative and `a : X₀ ⟶ X` an
equivalence with a natural equivalence from `F ≫ a` to `R ≫ G'`.  Each object `k` of `X₀` is
asked for a universal arrow to `F` and one from `a k` to `G'` whose value at the first differs
from it by an invertible arrow.  Then, with the colimits of the comparison of conservative
functors, `R` is an equivalence.  For the tensor product with a category of modules `X₀` is the
linear functors out of the module, `X` the bilinear ones out of the algebra and the module, `F`
and `G'` restrict to free modules and `a` restricts along the action (Lurie, *Higher algebra*,
Theorem 4.8.4.6).

## Main results

* `InfinityCat.exists_common_universalArrow`
* `InfinityCat.isEquivalence_of_free_comparison`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {X₀ X D D' : SSet.{u}} [Quasicategory X₀] [Quasicategory X] [Quasicategory D]
  [Quasicategory D'] {R : D ⟶ D'} {G' : D' ⟶ X} {F : D ⟶ X₀} {a : X₀ ⟶ X}
  {h : D ⊗ Δ[1] ⟶ X}

/-- The transport of universal arrows: each object of `X` has an arrow to a value of `R ≫ G'`
that is universal to it and to `G'`. -/
theorem exists_common_universalArrow (ha : IsEquivalence a) (h₀ : ι₀ ≫ h = F ≫ a)
    (h₁ : ι₁ ≫ h = R ≫ G') (hh : IsInvertibleTransformation h)
    (hk : ∀ k : X₀ _⦋0⦌, ∃ (d : D _⦋0⦌) (e₁ : Edge k (F.app _ d))
      (η : Edge ((F ≫ a).app _ d) ((R ≫ G').app _ d)) (d' : D' _⦋0⦌)
      (e' : Edge (a.app _ k) (G'.app _ d')) (φ : Edge d' (R.app _ d))
      (e : Edge (a.app _ k) ((R ≫ G').app _ d)),
      η.edge = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h) ∧
      IsUniversalArrow F e₁ ∧ IsUniversalArrow G' e' ∧ IsInvertibleEdge φ ∧
      HomotopyCategory.homMk (e₁.map a).toTruncated ≫ HomotopyCategory.homMk η.toTruncated =
        HomotopyCategory.homMk e.toTruncated ∧
      Nonempty (Edge.CompStruct e' (φ.map G') e))
    (x : X _⦋0⦌) :
    ∃ (d : D _⦋0⦌) (e : Edge x ((R ≫ G').app _ d)),
      IsUniversalArrow (R ≫ G') e ∧ IsUniversalArrow G' (d := R.app _ d) e := by
  have hE := isEquivalence_hoFunctor_map ha
  obtain ⟨k', ⟨i⟩⟩ := hE.essSurj.mem_essImage (HomotopyCategory.mk (V := (truncation 2).obj X) x)
  obtain ⟨k, rfl⟩ := k'.mk_surjective
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso (C := X) (a := x) (b := a.app _ k) i.symm
  obtain ⟨d, e₁, η, d', e', φ, e, hη, he₁, he', hφ, hc, ⟨s⟩⟩ := hk k
  have hu : IsUniversalArrow (R ≫ G') e :=
    (he₁.map_of_isEquivalence ha).of_isInvertibleTransformation h₀ h₁ hh hη hc
  have hu' : IsUniversalArrow G' (d := R.app _ d) e := IsUniversalArrow.of_compStruct s hφ he'
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk e.toTruncated)
  exact ⟨d, g, hu.comp_left hf hg.symm, hu'.comp_left hf hg.symm⟩

/-- **The comparison.**  A map between quasicategories with pushouts and sequential colimits
that preserves them is an equivalence if, over equivalent bases of free objects, it matches
universal arrows to two conservative maps, the second preserving sequential colimits. -/
theorem isEquivalence_of_free_comparison (ha : IsEquivalence a) (h₀ : ι₀ ≫ h = F ≫ a)
    (h₁ : ι₁ ≫ h = R ≫ G') (hh : IsInvertibleTransformation h)
    (hcons : IsConservative F) (hcons' : IsConservative G')
    (hk : ∀ k : X₀ _⦋0⦌, ∃ (d : D _⦋0⦌) (e₁ : Edge k (F.app _ d))
      (η : Edge ((F ≫ a).app _ d) ((R ≫ G').app _ d)) (d' : D' _⦋0⦌)
      (e' : Edge (a.app _ k) (G'.app _ d')) (φ : Edge d' (R.app _ d))
      (e : Edge (a.app _ k) ((R ≫ G').app _ d)),
      η.edge = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h) ∧
      IsUniversalArrow F e₁ ∧ IsUniversalArrow G' e' ∧ IsInvertibleEdge φ ∧
      HomotopyCategory.homMk (e₁.map a).toTruncated ≫ HomotopyCategory.homMk η.toTruncated =
        HomotopyCategory.homMk e.toTruncated ∧
      Nonempty (Edge.CompStruct e' (φ.map G') e))
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hDseq : HasColimitsOfShape natNerve.{u} D)
    (hD' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D')
    (hD'seq : HasColimitsOfShape natNerve.{u} D') (hXseq : HasColimitsOfShape natNerve.{u} X)
    (hR : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) R)
    (hRseq : PreservesColimitsOfShape natNerve.{u} R)
    (hG' : PreservesColimitsOfShape natNerve.{u} G') :
    IsEquivalence R := by
  have hconsR : IsConservative (R ≫ G') := by
    refine IsConservative.of_areNaturallyEquivalent (f := F ≫ a) (fun x y e he => hcons e ?_)
      ⟨h, h₀, h₁, hh⟩
    exact ha.isInvertibleEdge_of_map (e.map F) (isInvertibleEdge_of_edge_eq (f := e.map (F ≫ a))
      rfl he)
  exact isEquivalence_of_conservative_comparison R G' hconsR hcons'
    (exists_common_universalArrow ha h₀ h₁ hh hk) hD hDseq hD' hD'seq hXseq hR hRseq hG'

end InfinityCat
