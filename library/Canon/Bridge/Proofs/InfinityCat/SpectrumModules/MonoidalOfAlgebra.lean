import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.PresentablyMonoidalOfValues
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnitValue
import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues

/-!
# The symmetric monoidal infinity-category of an algebra in presentable infinity-categories

A commutative algebra in the operad of presentable infinity-categories whose unit is equivalent
to an object `x` of `T` makes `T`, up to equivalence, a presentably symmetric monoidal
infinity-category with unit `x`: the elements of the diagram of the algebra.

## Main results

* `InfinityCat.PrLTensor.exists_symmetricMonoidal_of_algebra`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace PrLTensor

variable {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T) (x : T _⦋0⦌)

/-- An algebra with unit equivalent to `x` gives a presentably symmetric monoidal
infinity-category equivalent to `T` with unit going to `x`. -/
theorem exists_symmetricMonoidal_of_algebra
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    (h : SSet.VertexIso _ (objectOperation hT x) ((algebraUnit proj.{w, u}).app (op ⦋0⦌) A)) :
    ∃ (D : SymmetricMonoidalInfinityCategory.{u}) (e : (InfinityCat.underlying D.proj : SSet.{u}) ⟶ T)
      (y : (InfinityCat.underlying D.proj : SSet.{u}) _⦋0⦌),
      IsEquivalence e ∧ D.IsPresentablySymmetricMonoidal.{w} ∧ D.IsUnitObject y ∧
        SSet.VertexIso _ (e.app (op ⦋0⦌) y) x := by
  let F₀ := algebraSection proj.{w, u} A
  have hA : IsOperadMap (𝟙 NFin.{u + 1}) proj.{w, u} F₀ := A.2.2 (𝟙 _)
  let p := diagram F₀
  let V : ℕ → SSet.{u} := fun n => (CatInfty.obj (p.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩)).obj
  let ε : ∀ n, V n ⟶ (fibre (catElements.proj p) (NFin.pt n) : SSet.{u}) := fun n =>
    elements.fibreInclusion CatObj.forget p (NFin.pt n)
  have hε : ∀ n, IsEquivalence (ε n) := fun n => isEquivalence_fibreInclusion p (NFin.pt n)
  have hfun : ∀ {s t : NFin.{u} _⦋0⦌} (a : Edge s t) F,
      IsAssociatedFunctor (catElements.proj p) a F →
        AreNaturallyEquivalent (elements.fibreInclusion CatObj.forget p s ≫ F)
          (diagramFunctor F₀ a ≫ elements.fibreInclusion CatObj.forget p t) := fun a F hF =>
    areNaturallyEquivalent_fibreInclusion_comp_associated p a F hF
  let D : SymmetricMonoidalInfinityCategory.{u} :=
    ⟨catElements p, catElements.proj p, isSymmetricMonoidal_of_values
      (isCoCartesianFibration_catElementsProj p) ε hε (fun n i => diagramFunctor F₀ (NFin.rho n i))
      (fun n i F hF => hfun _ F hF) (isEquivalence_pi_diagramFunctor_rho F₀ hA)⟩
  have hQ₁ : Quasicategory (V 1) := (hε 1).1
  have hQ₂ : Quasicategory (V 2) := (hε 2).1
  have hU : Quasicategory (InfinityCat.underlying D.proj : SSet.{u}) := (hε 1).2.1
  obtain ⟨ψ, v, hψ, e₀, he₀⟩ := exists_unitValue hT x A h
  obtain ⟨y, hy, e₁, he₁⟩ := D.exists_isUnitObject_of_values (ε 0) (ε 1)
    (diagramFunctor F₀ (NFin.fold 0)) (fun F hF => hfun _ F hF) v
  obtain ⟨-, -, G, h₁, h₂⟩ := hψ.comp (hε 1)
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩
  refine ⟨D, G, y, hG, ?_, hy, ?_⟩
  · exact D.isPresentablySymmetricMonoidal_of_values (hψ.isPresentable_iff.1 hT) (ε 2) (ε 1) (hε 1)
      (fun i => diagramFunctor F₀ (NFin.rho 2 i)) (diagramFunctor F₀ (NFin.fold 2))
      (fun i F hF => hfun _ F hF) (fun F hF => hfun _ F hF)
      (fun m hm => preservesColimitsInEachVariable_of_diagramFunctor F₀ hA m hm)
  · obtain ⟨e₂, he₂⟩ := h₁.exists_edge x
    have iso : ∀ {a b : T _⦋0⦌} {c : Edge a b}, IsInvertibleEdge c → SSet.VertexIso T a b :=
      fun hc => nonempty_hoIso_of_edge _ hc
    obtain ⟨i₁⟩ := iso (he₁.map G)
    obtain ⟨i₂⟩ := iso ((he₀.map (ε 1)).map G)
    obtain ⟨i₃⟩ := iso he₂
    exact ⟨i₁ ≪≫ i₂ ≪≫ i₃.symm⟩

end PrLTensor

end InfinityCat
