import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.Etale
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.HigherCat.Discrete

/-!
# Identity maps are smooth; two copies of the point

An identity map of animated algebras is smooth.  The prestack with two points over every
animated algebra and no maps between the two has no smooth point.

## Main results

* `DerivedGeometry.animatedAlgebras.isSmooth_σ`: identity maps are smooth.
* `DerivedGeometry.Prestack.twoPoints k`: two points over every algebra, with
  `DerivedGeometry.Prestack.twoPoints.label_eq_of_edge`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A bijective semilinear map over a bijective map of rings is a base change. -/
theorem animatedAlgebras.isSemilinearBaseChange_of_bijective {S T M N : Type*} [CommRing S]
    [CommRing T] {φ : S →+* T} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module T N]
    (hφ : Function.Bijective φ) (g : M →ₛₗ[φ] N) (hg : Function.Bijective g) :
    g.IsSemilinearBaseChange := by
  letI := φ.toAlgebra
  letI := Module.compHom N φ
  haveI : IsScalarTower S T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e : S ≃ₗ[S] T := LinearEquiv.ofBijective (Algebra.linearMap S T) hφ
  let g' : M →ₗ[S] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  show Function.Bijective (TensorProduct.lift _)
  refine (?_ : TensorProduct.lift _ = g' ∘ₗ (TensorProduct.lid S M).toLinearMap ∘ₗ
      (LinearEquiv.rTensor M e.symm).toLinearMap) ▸
    hg.comp ((TensorProduct.lid S M).bijective.comp (LinearEquiv.rTensor M e.symm).bijective)
  refine TensorProduct.ext' fun t m => ?_
  obtain ⟨r, rfl⟩ := e.surjective t
  simp [g', e]
  rfl

/-- A map of simplicial sets into a nerve sends a degenerate edge to an invertible arrow. -/
theorem animatedAlgebras.isIso_app_σ {X : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
    (G : X ⟶ nerve C) (x : X _⦋0⦌) :
    IsIso ((show ComposableArrows C 1 from G.app (op ⦋1⦌) (X.σ 0 x)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  have h : G.app (op ⦋1⦌) (X.σ 0 x) = (nerve C).σ 0 (G.app _ x) := NatTrans.naturality_apply G _ x
  rw [h]
  exact inferInstanceAs (IsIso ((show ComposableArrows C 0 from G.app _ x).map (𝟙 (0 : Fin 1))))

/-- An identity map of animated algebras is smooth. -/
theorem animatedAlgebras.isSmooth_σ (A : (animatedAlgebras k) _⦋0⦌) :
    IsSmooth ((animatedAlgebras k).σ 0 A) := by
  set e := (animatedAlgebras k).σ 0 A
  have h₀ : Function.Bijective (piZeroMap e) := by
    have := isIso_app_σ (piZero k) A
    exact ConcreteCategory.bijective_of_isIso
      ((piZeroChain e).map (homOfLE (Fin.zero_le (1 : Fin 2))))
  refine ⟨⟨RingHom.Flat.of_bijective h₀, fun n => ?_⟩, RingHom.Smooth.of_bijective h₀⟩
  have := isIso_app_σ
    (invariantAlgebra (k := k) (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))) A
  have hs : Function.Bijective
      ((sphereClasses n e).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom :=
    ConcreteCategory.bijective_of_isIso
      ((sphereClasses n e).map (homOfLE (Fin.zero_le (1 : Fin 2))))
  refine isSemilinearBaseChange_of_bijective h₀ _
    ⟨fun x y h => Subtype.ext (hs.1 (congrArg Subtype.val h)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hs.2 y.1
  refine ⟨⟨x, RingHom.mem_ker.2 (h₀.1 ?_)⟩, Subtype.ext hx⟩
  have hn := congrArg (fun g => g.hom x)
    ((sphereEvaluation n e).naturality (homOfLE (Fin.zero_le (1 : Fin 2))))
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
  rw [map_zero]
  exact hn.symm.trans ((congrArg _ hx).trans (RingHom.mem_ker.1 y.2))

/-- The two labels, as a discrete simplicial set. -/
noncomputable abbrev Prestack.labels : SSet.{u + 1} :=
  HigherCat.discrete.obj (ULift.{u + 1} Bool)

/-- The prestack with two points over every animated algebra and no maps between the two. -/
noncomputable def Prestack.twoPoints (k : Type u) [CommRing k] : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) Prestack.labels.{u}), by
    rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨d, hd⟩ := SSet.KanComplex.hornFilling (f ≫ snd _ _)
    refine ⟨⟨{ l := lift g d
               fac_left := ?_
               fac_right := lift_fst _ _ }⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact sq.w.symm
    · rw [Category.assoc, lift_snd, hd]⟩

/-- In the prestack with two points the ends of a map carry the same label. -/
theorem Prestack.twoPoints.label_eq_of_edge {v w : (Prestack.twoPoints k).points _⦋0⦌}
    (e : SSet.Edge v w) : v.2 = w.2 :=
  HigherCat.discrete_app_edge (snd (animatedAlgebras k) Prestack.labels.{u}) e

/-- Every point of the prestack with two points has another one over the same algebra. -/
theorem Prestack.twoPoints.exists_ne (v : (Prestack.twoPoints k).points _⦋0⦌) :
    ∃ w : (Prestack.twoPoints k).points _⦋0⦌, v.2 ≠ w.2 :=
  ⟨(v.1, ⟨!(ULift.down (show ULift.{u + 1} Bool from v.2))⟩), fun h =>
    Bool.not_ne_self _ (congrArg ULift.down (show (show ULift.{u + 1} Bool from v.2) = _ from h)).symm⟩

end DerivedGeometry
