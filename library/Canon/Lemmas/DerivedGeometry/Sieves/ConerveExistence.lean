import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedDescent
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.DerivedGeometry.Sieves.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Animated algebras have Čech conerves

When semifree algebras model animated algebras, a map of animated algebras has, after composing
with an equivalence, an augmented Čech conerve: the image of one of a model of the map under a
comparison that sends the model of the source to the source itself.

## Main results

* `DerivedGeometry.exists_isAugmentedCechConerve`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open InfinityCat.LeftLocalization hiding edgeClass
open MonoidalCategory CartesianMonoidalCategory

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- In a square whose models are `x` and `y`, the map is the model's followed by the comparison. -/
private theorem comp_eq_of_square {E : Type*} [Category E] {A A' B B' M : E} (x : A ≅ A')
    (y : B ≅ M) (e : A ⟶ B) (m : A' ⟶ M) (g : A ⟶ B') (d : B' ⟶ M) (hd : IsIso d) (c : A ⟶ A')
    (h : c ≫ m = g ≫ d) (hm : m = x.inv ≫ e ≫ y.hom) (hc : c = x.hom) :
    e ≫ (y.trans (asIso d).symm).hom = g := by
  subst hm hc
  rw [Iso.hom_inv_id_assoc] at h
  simp [reassoc_of% h]

/-- **Čech conerves of animated algebras exist**: every map is followed by an equivalence to one
that has an augmented Čech conerve. -/
theorem exists_isAugmentedCechConerve (hE : InfinityCat.IsEquivalence (toAnimated k))
    {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b) :
    ∃ (b' : (animatedAlgebras k) _⦋0⦌) (e' : SSet.Edge a b') (q : SSet.Edge b b')
      (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k),
      IsInvertibleEdge q ∧ edgeClass e ≫ edgeClass q = edgeClass e' ∧
        IsAugmentedCechConerve e' X := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, ⟨x⟩⟩ := exists_model hE a
  obtain ⟨S, ⟨y⟩⟩ := exists_model hE b
  obtain ⟨φ, hφ⟩ := exists_modelledMap_eq hE (x.inv ≫ edgeClass e ≫ y.hom)
  obtain ⟨Y, hY, -⟩ := exists_conerve φ
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq x.hom
  -- send the model of the source to the source
  have hchoice : ∀ v, ∃ (z : (animatedAlgebras k) _⦋0⦌)
      (ε : SSet.Edge z ((toAnimated k).app _ v)), IsInvertibleEdge ε ∧
        (v = algebraVertex R → z = a ∧ ε.edge = i.edge) := fun v => by
    by_cases hv : v = algebraVertex R
    · subst hv
      exact ⟨a, i, (isInvertibleEdge_iff_isIso_class i).2 (by rw [hi]; exact Iso.isIso_hom x),
        fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨_, Edge.id _, isInvertibleEdge_id _, fun h => absurd h hv⟩
  choose z ε hε hεR using hchoice
  obtain ⟨H, hH₁, hH₀, hHc⟩ := exists_homotopy_of_components (toAnimated k) z ε hε
  have hJ : AreNaturallyEquivalent (ι₀ ≫ H) (toAnimated k) :=
    ⟨H, rfl, hH₁, fun v => isInvertibleEdge_of_edge_eq (f := ε v) (hHc v).symm (hε v)⟩
  let J := ι₀ ≫ H
  have hJe : InfinityCat.IsEquivalence J := hE.of_areNaturallyEquivalent hJ.symm
  have hc : ∀ v, IsInvertibleEdge (MapEdge.component H rfl hH₁ v) := fun v =>
    isInvertibleEdge_of_edge_eq (f := ε v) (hHc v).symm (hε v)
  have hsq := homMk_component_square H rfl hH₁ (algebraEdge φ)
  have hX := hJe.isAugmentedCechConerve_comp (algebraEdge φ) hY
  obtain ⟨hzR, hεe⟩ := hεR _ rfl
  have hsrc : J.app _ (algebraVertex R) = a := (hH₀ _).trans hzR
  have hcomp : (MapEdge.component H rfl hH₁ (algebraVertex R)).edge = i.edge :=
    (hHc _).trans hεe
  -- the image of the model of the map
  suffices key : ∀ (a' : (animatedAlgebras k) _⦋0⦌) (b' : (animatedAlgebras k) _⦋0⦌)
      (g : SSet.Edge a' b') (c : SSet.Edge a' ((toAnimated k).app _ (algebraVertex R)))
      (d : SSet.Edge b' ((toAnimated k).app _ (algebraVertex S))) (_ : IsInvertibleEdge d),
      a' = a → c.edge = i.edge →
      edgeClass c ≫ edgeClass ((algebraEdge φ).map (toAnimated k)) = edgeClass g ≫ edgeClass d →
      IsAugmentedCechConerve g (Y ≫ J) → _ from
    key _ _ _ _ _ (hc _) hsrc hcomp hsq hX
  rintro a' b' g c d hd rfl hce hgd hg
  obtain rfl : c = i := Edge.ext hce
  have : IsIso (edgeClass d) := (isInvertibleEdge_iff_isIso_class d).1 hd
  have hφ' : edgeClass ((algebraEdge φ).map (toAnimated k)) =
      x.inv ≫ edgeClass e ≫ y.hom := hφ
  let D := y.trans (@asIso _ _ _ _ (edgeClass d) this).symm
  obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq D.hom
  refine ⟨b', g, q, Y ≫ J, (isInvertibleEdge_iff_isIso_class q).2 (hq ▸ D.isIso_hom), ?_, hg⟩
  exact (congrArg (edgeClass e ≫ ·) hq).trans
    (comp_eq_of_square x y (edgeClass e) _ (edgeClass g) (edgeClass d) this (edgeClass c) hgd hφ' hi)

end DerivedGeometry

end
