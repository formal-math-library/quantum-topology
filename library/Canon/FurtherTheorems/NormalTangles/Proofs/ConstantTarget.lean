import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Delooping
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.HigherCat.Proofs.EndomorphismLooping

/-!
# Endomorphisms in constant diagrams on cocycles

The constant diagram on a Kan complex is a higher category whose morphisms are paths.  The paths
from the zero cocycle to itself are the cocycles of one degree less.  So the `k`-fold endomorphisms
of the zero cocycle are the cocycles of degree less by `k`, and the homotopy classes of maps from a
space to them are its cohomology.

## Main definitions

* `FurtherTheorems.NormalTangles.zeroCocycle A m`: the zero cocycle, as a vertex.

## Main results

* `FurtherTheorems.NormalTangles.exists_isWeakEquivalence_homSpace`: cocycles as arrows.
* `FurtherTheorems.NormalTangles.exists_isWeakEquivalence_kEnd_const`: cocycles as `k`-endomorphisms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismProgram
open SSet (cocycleSpace)

universe u

noncomputable section

namespace FurtherTheorems.NormalTangles

section Constant

variable (n : ℕ) (K : SSet.{u}) (x : K _⦋0⦌)

/-- The identity arrow of a vertex in a constant diagram is the vertex with constant paths. -/
theorem idHom_const : idHom (NUpleSimplicialSpace.const (n + 1) K) x =
    SSet.yonedaEquiv (hoPullback.lift (a := SSet.const (X := Δ[0]) x) (b := 𝟙 Δ[0])
      (f := lift (𝟙 K) (𝟙 K)) (g := lift (SSet.const x) (SSet.const x))
      (by rw [Category.id_comp, comp_lift, Category.comp_id])) :=
  congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.const_comp _ _) rfl)

/-- The constant path gives the identity arrow. -/
theorem objMap_pathToHomSpaceConst : objMap (pathToHomSpaceConst n K x x)
      (SSet.yonedaEquiv (hoPullback.lift (a := 𝟙 Δ[0]) (b := 𝟙 Δ[0]) rfl)) =
    idHom (NUpleSimplicialSpace.const (n + 1) K) x := by
  rw [idHom_const]
  refine (SSet.yonedaEquiv_comp _ (pathToDiagonalFibre (SSet.const x) (SSet.const x))).symm.trans
    (congrArg SSet.yonedaEquiv ?_)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, pathToDiagonalFibre_fst, hoPullback.lift_fst_assoc, Category.id_comp,
      hoPullback.lift_fst]
  · rw [Category.assoc, pathToDiagonalFibre_path, pathSpace.comp_pair, hoPullback.lift_fst_assoc,
      hoPullback.lift_path, hoPullback.lift_path, Category.id_comp, pathSpace.pair_const,
      ← Category.assoc, comp_lift, Category.comp_id]

end Constant

variable (A : Type u) [AddCommGroup A]

/-- The zero cocycle, as a vertex of the simplicial set of cocycles. -/
def zeroCocycle (m : ℕ) : (cocycleSpace A m) _⦋0⦌ :=
  SSet.yonedaEquiv (toUnit _ ≫ cocycleSpace.base A m)

/-- The map at the zero cocycle. -/
theorem const_zeroCocycle (m : ℕ) : SSet.const (X := Δ[0]) (zeroCocycle A m) =
    toUnit _ ≫ cocycleSpace.base A m :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)

/-- The cocycles are the paths from zero to itself of cocycles one degree higher, and the zero
cocycle is the constant path. -/
theorem exists_isWeakEquivalence_paths (m : ℕ) :
    ∃ w : cocycleSpace A m ⟶ hoPullback (SSet.const (X := Δ[0]) (zeroCocycle A (m + 1)))
        (SSet.const (X := Δ[0]) (zeroCocycle A (m + 1))), IsWeakEquivalence w ∧
      SSet.const (X := Δ[0]) (zeroCocycle A m) ≫ w = hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl := by
  rw [const_zeroCocycle, const_zeroCocycle]
  have := isIso_loopToHoPullback (cocycleSpace.base A (m + 1))
  have hw : IsWeakEquivalence (cocycleSpace.adjoint A m) :=
    isWeakEquivalence_of_homotopyInverse _ (cocycleSpace.integrate A m)
      (congrArg HomotopyClass.mk cocycleSpace.adjoint_integrate)
      (HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (cocycleSpace.homotopy A m)
        cocycleSpace.ι₀_homotopy cocycleSpace.ι₁_homotopy))
  refine ⟨cocycleSpace.adjoint A m ≫ loopToHoPullback _, hw.comp (isWeakEquivalence_of_isIso _),
    hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  simp only [Category.assoc, loopToHoPullback, hoPullback.mk_path, hoPullback.lift_path]
  apply MonoidalClosed.uncurry_injective
  have h : cocycleSpace.adjoint A m ▷ Δ[1] ≫ SSet.loopEval = cocycleSpace.σ A m :=
    SSet.whiskerRight_loopLift_loopEval _ _
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc, h, pathSpace.const,
    cocycleSpace.base_whiskerRight_σ, whiskerLeft_snd, whiskerLeft_snd_assoc]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (toUnit_unique _ _)

/-- The cocycles are the arrows from zero to itself in the constant diagram on cocycles one degree
higher, and the zero cocycle is the identity. -/
theorem exists_isWeakEquivalence_homSpace (n m : ℕ) :
    ∃ φ : NUpleSimplicialSpace.const n (cocycleSpace A m) ⟶
        homSpace (NUpleSimplicialSpace.const (n + 1) (cocycleSpace A (m + 1)))
          (zeroCocycle A (m + 1)) (zeroCocycle A (m + 1)),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ objMap φ (zeroCocycle A m) = idHom _ _ := by
  obtain ⟨w, hw, h₀⟩ := exists_isWeakEquivalence_paths A m
  have := cocycleSpace.kanComplex A (m + 1)
  refine ⟨(Functor.const _).map w ≫ pathToHomSpaceConst n _ _ _, fun K =>
    hw.comp (isWeakEquivalence_pathToHomSpaceConst_app n _ _ _ K),
    Eq.trans (congrArg (objMap (pathToHomSpaceConst n _ _ _)) ?_)
      (objMap_pathToHomSpaceConst n _ _)⟩
  rw [← h₀, SSet.const_comp, SSet.yonedaEquiv_const]
  rfl

/-- The cocycles are the objects of the `k`-fold looping of the constant diagram on cocycles `k`
degrees higher. -/
theorem exists_isWeakEquivalence_iteratedLooping (k n m : ℕ) :
    ∃ w : cocycleSpace A m ⟶ (iteratedLooping k (NUpleSimplicialSpace.const (n + k)
        (cocycleSpace A (m + k))) (zeroCocycle A (m + k))).obj (op (zeroIndex n)),
      IsWeakEquivalence w := by
  induction k with
  | zero => exact ⟨𝟙 _, isWeakEquivalence_id _⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨φ, hφ, h₀⟩ := exists_isWeakEquivalence_homSpace A (n + k) (m + k)
    exact ⟨w ≫ (iteratedLoopingMap k φ h₀).app _, hw.comp
      (isWeakEquivalence_iteratedLoopingMap_app k φ h₀ (fun _ => cocycleSpace.kanComplex A (m + k))
        (kanComplex_homSpace_obj (fun _ => cocycleSpace.kanComplex A (m + k + 1)) _ _) hφ _)⟩

/-- **The `k`-endomorphisms of the zero cocycle in the constant diagram on cocycles are the cocycles
of degree less by `k`.** -/
theorem exists_isWeakEquivalence_kEnd_const (k n m : ℕ) :
    ∃ w : cocycleSpace A m ⟶ kEnd k (NUpleSimplicialSpace.const (k + n) (cocycleSpace A (m + k)))
      (zeroCocycle A (m + k)), IsWeakEquivalence w := by
  rw [Nat.add_comm k n]
  let C : NUpleSimplicialSpace.{u} (n + k) := NUpleSimplicialSpace.const _ (cocycleSpace A (m + k))
  have hC (K) : SSet.KanComplex (C.obj K) := cocycleSpace.kanComplex A (m + k)
  obtain ⟨w, hw⟩ := exists_isWeakEquivalence_iteratedLooping A k n m
  obtain ⟨f, hf, -⟩ := exists_kEnd_iteratedLooping hC (zeroCocycle A (m + k))
  have : SSet.KanComplex (kEnd k C (zeroCocycle A (m + k))) :=
    have := Bridge.kanComplex_coherentNat (representable.{u} (cellIndex (n + k) k)) hC
    have := Bridge.kanComplex_coherentNat (representableBoundary.{u} (cellIndex (n + k) k)) hC
    have := kanComplex_stdSimplex_zero.{u}
    kanComplex_hoPullback _ _
  have := kanComplex_iteratedLooping_obj k hC (zeroCocycle A (m + k)) (op (zeroIndex n))
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
  exact ⟨w ≫ g, hw.comp (isWeakEquivalence_of_homotopyInverse g f hgf hfg)⟩

end FurtherTheorems.NormalTangles
