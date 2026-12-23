import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.FurtherNotions.DerivationExamples.PointsTriangle

/-!
# Elements of the square-zero extensions of ordinary algebras

The augmentation `A ⊕ M ⟶ A` of an ordinary algebra with a module that is not zero is not injective
on `π₀`.

## Main results

* `ComplementaryLemmas.DeformationTheory.not_injective_piZero_augmentation`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory MonoidalClosed InfinityCat

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

open DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The underlying set of `π₀`. -/
theorem piZero_forget :
    animatedAlgebras.piZero k ≫ nerveMap (forget (CommAlgCat.{u} k)) =
      animatedAlgebras.ι k ≫ ((ihom _).map componentsMap ≫
        FunctorNerve.toFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)) ≫
        nerveMap ((evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj (op ⟨1⟩)) := by
  rw [piZero_eq]
  rfl

variable {k}

/-- `π₀` of discrete algebras, as a set. -/
theorem piZero_forget_of_discrete {n : ℕ} {e : Δ[n] ⟶ animatedAlgebras k}
    {c : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) n}
    (h : e ≫ animatedAlgebras.ι k =
      SSet.yonedaEquiv.symm c ≫ discretePresheaves (PolynomialAlgebraCat k)) :
    ((animatedAlgebras.piZero k).app _ (SSet.yonedaEquiv e) :
        ComposableArrows (CommAlgCat.{u} k) n) ⋙ forget (CommAlgCat.{u} k) =
      c ⋙ (evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj (op ⟨1⟩) ⋙
        discreteKanComplex ⋙ componentsFunctor := by
  have h' : e ≫ animatedAlgebras.piZero k ≫ nerveMap (forget (CommAlgCat.{u} k)) =
      SSet.yonedaEquiv.symm c ≫ nerveMap
        ((Functor.whiskeringRight (PolynomialAlgebraCat k)ᵒᵖ (Type u) (Type u)).obj
          (discreteKanComplex ⋙ componentsFunctor)) ≫
        nerveMap ((evaluation (PolynomialAlgebraCat k)ᵒᵖ (Type u)).obj (op ⟨1⟩)) := by
    rw [piZero_forget, reassoc_of% h, ← discretePresheaves_components]
    rfl
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h').trans
    ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg _ (Equiv.apply_symm_apply
        (SSet.yonedaEquiv (X := nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u)) (n := ⦋n⦌)) c))))

/-- **The augmentation `A ⊕ M ⟶ A` of an ordinary pair** is not injective on `π₀` if `M` is not
zero. -/
theorem not_injective_piZero_augmentation (A : Type u) [CommRing A] [Algebra k A] (M : Type u)
    [AddCommGroup M] [Module A M] [Nontrivial M] {e : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (he : e ≫ animatedAlgebras.ι k = stdSimplex.δ (0 : Fin 3) ≫
      homOfVertex ((squareZeroTriangle k).app _ (animatedModules.ofModule A M))) :
    let c : ComposableArrows (CommAlgCat.{u} k) 1 :=
      (animatedAlgebras.piZero k).app _ (SSet.yonedaEquiv e)
    ¬ Function.Injective c.hom.hom := by
  intro c hc
  let : Module k M := Module.compHom M (algebraMap k A)
  let : Module Aᵐᵒᵖ M := Module.compHom M ((RingHom.id A).fromOpposite fun x y => mul_comm _ _)
  have : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  have : IsScalarTower k A M := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨C, ⟨i⟩, hC⟩ := exists_iso_squareZeroTriangle k A M
  let c' : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 1 :=
    SimplicialObject.δ (nerve _) 0 C
  have h : e ≫ animatedAlgebras.ι k =
      SSet.yonedaEquiv.symm c' ≫ discretePresheaves (PolynomialAlgebraCat k) := by
    rw [he, hC, homOfVertex_diagramVertex_eq, ← Category.assoc]
    exact congrArg (· ≫ discretePresheaves _) (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _)
  let H := discreteKanComplex.{u} ⋙ componentsFunctor
  have hF : H.Faithful := Functor.Faithful.of_iso componentsConstantIso.symm
  have hm : Mono ((c ⋙ forget (CommAlgCat.{u} k)).map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    (mono_iff_injective _).2 hc
  rw [piZero_forget_of_discrete h] at hm
  let P : PolynomialAlgebraCat k := ⟨1⟩
  let l : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  have hm' : Mono ((C.map l).app (op P)) := H.mono_of_mono_map hm
  let g := PolynomialAlgebraCat.mapPoints (TrivSqZeroExt.fstHom k A M)
  have hg : Mono (g.app (op P)) := by
    have e : g.app (op P) ≫ (i.inv.app 2).app (op P) =
        (i.inv.app 1).app (op P) ≫ (C.map l).app (op P) :=
      NatTrans.congr_app (i.inv.naturality l) (op P)
    have h₃ : Mono ((i.inv.app 1).app (op P)) := inferInstance
    have : Mono (g.app (op P) ≫ (i.inv.app 2).app (op P)) := e ▸ mono_comp' h₃ hm'
    exact mono_of_mono _ ((i.inv.app 2).app (op P))
  obtain ⟨m, m', hmm⟩ := exists_pair_ne M
  let a (m : M) : MvPolynomial (Fin 1) k →ₐ[k] TrivSqZeroExt A M :=
    MvPolynomial.aeval fun _ => TrivSqZeroExt.inr m
  have h₄ : a m = a m' := (mono_iff_injective _).1 hg
    (MvPolynomial.algHom_ext (f := (TrivSqZeroExt.fstHom k A M).comp (a m))
      (g := (TrivSqZeroExt.fstHom k A M).comp (a m')) fun j => by simp [a])
  exact hmm (TrivSqZeroExt.inr_injective (R := A)
    (by simpa [a] using DFunLike.congr_fun h₄ (MvPolynomial.X 0)))

end ComplementaryLemmas.DeformationTheory

end
