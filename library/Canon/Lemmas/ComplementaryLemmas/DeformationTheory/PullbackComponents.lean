import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SquareZeroElements
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.FreeSquareZero
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Evaluation
import Canon.Lemmas.InfinityCat.Limits.PullbackSquareFactor
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.AffineLine.PolynomialPoints

/-!
# Pullback squares of animated algebras on `π₀`

The elements of `π₀` of an animated algebra are the components of its value at one variable, and the
polynomial algebra in one variable corepresents this value.  So a pair of elements of `π₀` with the
same image comes from the pullback, and in a pullback square the left map is onto on `π₀` if the
right one is.

## Main definitions and results

* `ComplementaryLemmas.DeformationTheory.elementComponents`: the components of the elements.
* `ComplementaryLemmas.DeformationTheory.homotopyHom_eq_of_point`: edges out of the point.
* `ComplementaryLemmas.DeformationTheory.surjective_piZeroMap_left`: the left map of a pullback square.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  DerivedGeometry
open FurtherTheory.AnimatedEquivalence (animatedValue onePoint)
open SpacesProduct (edgeOfHom exists_edgeOfHom_eq exists_vertexOf_eq)

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

section

variable {Z : InfinityCat.Kan.{u}}

/-- Maps from the point with one effect on components are homotopic. -/
theorem nonempty_homotopy_of_componentsFunctor_map_eq {f g : onePoint.{u} ⟶ Z}
    (h : componentsFunctor.map f = componentsFunctor.map g) :
    Nonempty (SSet.Homotopy f.hom g.hom) := by
  have : KanComplex Z.obj := Z.property
  let p : onePoint.{u}.obj _⦋0⦌ := default
  have hp : π₀.mk (f.hom.app _ p) = π₀.mk (g.hom.app _ p) :=
    ConcreteCategory.congr_hom h (π₀.mk p)
  obtain ⟨ε⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hp
  have hf : ∀ f : onePoint.{u} ⟶ Z, f.hom = SSet.const (f.hom.app _ p) := fun f => by
    ext n x
    exact (congrArg (f.hom.app n) (Subsingleton.elim x _)).trans
      (NatTrans.naturality_apply f.hom (SimplexCategory.const _ ⦋0⦌ 0).op p)
  refine ⟨{ h := snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, ε.src_eq, ← hf]
    rfl
  · rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, ε.tgt_eq, ← hf]
    rfl
  · ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

variable {z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}

/-- **Edges out of the point are known on components**, up to homotopy. -/
theorem homotopyHom_eq_of_point {w w' : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) z}
    (h : w.map componentsMap = w'.map componentsMap) : homotopyHom w = homotopyHom w' := by
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
  obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq w
  obtain ⟨g, rfl⟩ := exists_edgeOfHom_eq w'
  refine (homotopyHom_edgeOfHom_eq_iff f g).2 (nonempty_homotopy_of_componentsFunctor_map_eq ?_)
  exact eq_of_heq ((homEquiv_map_componentsMap_edgeOfHom f).symm.trans
    ((heq_of_eq (congrArg nerve.homEquiv h)).trans (homEquiv_map_componentsMap_edgeOfHom g)))

/-- Every component of a space is that of an edge out of the point. -/
theorem exists_edge_of_component (c : (nerveEquiv (componentsMap.app _ z) : Type u)) :
    ∃ w : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) z,
      ∀ x, nerve.homEquiv (w.map componentsMap) x = c := by
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
  obtain ⟨y, rfl⟩ := π₀.mk_surjective (X := Z.obj) c
  let q : onePoint.{u} ⟶ Z := ObjectProperty.homMk (SSet.yonedaEquiv.symm y)
  refine ⟨edgeOfHom q, fun x => ?_⟩
  have hq := eq_of_heq (homEquiv_map_componentsMap_edgeOfHom q)
  refine (ConcreteCategory.congr_hom hq x).trans ?_
  obtain ⟨p, rfl⟩ := π₀.mk_surjective (X := onePoint.{u}.obj) x
  refine congrArg π₀.mk ?_
  change (SSet.yonedaEquiv.symm y).app _ p = y
  rw [yonedaEquiv_symm_zero]
  exact SSet.const_app_vertex y p

end

section

variable (k : Type u) [CommRing k]

/-- The set of components of the elements of an animated algebra. -/
abbrev elementComponents : animatedAlgebras k ⟶ (nerve (Type u) : SSet.{u + 1}) :=
  animatedValue k ⟨1⟩ ≫ componentsMap

/-- It is the value at one variable of the presheaf of components. -/
theorem componentsPresheaves_evaluation :
    animatedAlgebras.ι k ≫ componentsPresheaves (PolynomialAlgebraCat k) ≫
      nerveMap ((evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj (op ⟨1⟩)) =
        elementComponents k := by
  rw [componentsPresheaves, Category.assoc, FunctorNerve.toFunctorNerve_evaluation,
    elementComponents, animatedValue, Category.assoc]
  refine congrArg (animatedAlgebras.ι k ≫ ·) ?_
  exact (ihom_map_comp_lift_const_ev _ _)

/-- It is the set of `π₀`. -/
theorem piZero_comp_forget :
    animatedAlgebras.piZero k ≫ nerveMap (forget (CommAlgCat.{u} k)) = elementComponents k := by
  rw [piZero_forget, ← componentsPresheaves_evaluation]
  rfl

variable {k}

/-- Surjectivity on `π₀`, on sets of components. -/
theorem surjective_piZeroMap_iff {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    Function.Surjective (animatedAlgebras.piZeroMap e.edge) ↔
      Function.Surjective (nerve.homEquiv (e.map (elementComponents k))) := by
  rw [← piZero_comp_forget,
    ← animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => Function.Surjective f)
      ⟨fun _ i h => i.surjective.comp h, fun _ i h => h.comp i.surjective⟩ e]
  exact iff_of_eq (congrArg (fun f => Function.Surjective (ConcreteCategory.hom f))
    (homEquiv_map_nerveMap (forget (CommAlgCat.{u} k)) (e.map (animatedAlgebras.piZero k))).symm)

/-- **In a pullback square of animated algebras the left map is onto on `π₀`** if the right one
is. -/
theorem surjective_piZeroMap_left {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h : Function.Surjective
      (animatedAlgebras.piZeroMap ((unitSquareEdge 1 0 1 1 le_rfl (by decide)).map z).edge)) :
    Function.Surjective
      (animatedAlgebras.piZeroMap ((unitSquareEdge 0 0 0 1 le_rfl (by decide)).map z).edge) := by
  have := animatedAlgebras.quasicategory k
  rw [surjective_piZeroMap_iff] at h ⊢
  obtain ⟨υ, hυ⟩ := FurtherNotions.exists_isUniversalArrow_polynomials (⟨1⟩ : PolynomialAlgebraCat k)
  let F := animatedValue k ⟨1⟩
  have comp : ∀ {x y : (animatedAlgebras k) _⦋0⦌}
      {w : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) (F.app _ x)} (e : SSet.Edge x y)
      {c : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) (F.app _ y)},
      homotopyHom w ≫ homotopyHom (e.map F) = homotopyHom c → ∀ t,
        nerve.homEquiv (c.map componentsMap) t =
          nerve.homEquiv (e.map (elementComponents k)) (nerve.homEquiv (w.map componentsMap) t) :=
    fun {_ _ w} e {c} hc t => by
      obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff w (e.map F) c).2 hc
      exact (ConcreteCategory.congr_hom (nerve.homEquiv_comp (s.map componentsMap)) t).symm
  have step : ∀ {x y : (animatedAlgebras k) _⦋0⦌}
      {g : hoObj (animatedAlgebras.ofAlgebra (⟨1⟩ : PolynomialAlgebraCat k).Ring) ⟶ hoObj x}
      {w : SSet.Edge (CoherentNerve.vertexOf onePoint.{u}) (F.app _ x)} (e : SSet.Edge x y),
      homotopyHom υ ≫ imageClass F g = homotopyHom w →
        homotopyHom υ ≫ imageClass F (g ≫ edgeClass e) = homotopyHom w ≫ homotopyHom (e.map F) :=
    fun {_ _ g w} e hg => (congrArg (homotopyHom υ ≫ ·) (imageClass_comp F g (edgeClass e))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ homotopyHom (e.map F)) hg))
  intro b
  obtain ⟨w₂, hw₂⟩ := exists_edge_of_component b
  obtain ⟨b₁, hb₁⟩ := h (nerve.homEquiv (((unitSquareEdge 0 1 1 1 (by decide) le_rfl).map z).map
    (elementComponents k)) b)
  obtain ⟨w₁, hw₁⟩ := exists_edge_of_component b₁
  obtain ⟨β, hβ⟩ := (hυ.bijective_homMk _).2 (homotopyHom w₂)
  obtain ⟨α, hα⟩ := (hυ.bijective_homMk _).2 (homotopyHom w₁)
  obtain ⟨γ, -, hγ⟩ := exists_comp_top_eq_and_comp_left_eq hz α β ((hυ.bijective_homMk _).1 (by
    obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq (homotopyHom w₁ ≫
      homotopyHom (((unitSquareEdge 1 0 1 1 le_rfl (by decide)).map z).map F))
    obtain ⟨c₂, hc₂⟩ := TwoCells.exists_homMk_eq (homotopyHom w₂ ≫
      homotopyHom (((unitSquareEdge 0 1 1 1 (by decide) le_rfl).map z).map F))
    refine (step _ hα).trans (hc₁.symm.trans (Eq.trans ?_ (hc₂.trans (step _ hβ).symm)))
    refine homotopyHom_eq_of_point (nerve.homEquiv.injective
      (ConcreteCategory.hom_ext _ _ fun t => ?_))
    rw [comp _ hc₁.symm, comp _ hc₂.symm, hw₁, hw₂, hb₁]))
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (homotopyHom υ ≫ imageClass F γ)
  refine ⟨nerve.homEquiv (w.map componentsMap) (π₀.mk (X := onePoint.{u}.obj) default), ?_⟩
  refine (comp _ ((step _ hw.symm).symm.trans
    ((congrArg (fun g => homotopyHom υ ≫ imageClass F g) hγ).trans hβ)) _).symm.trans (hw₂ _)

end

end ComplementaryLemmas.DeformationTheory

end
