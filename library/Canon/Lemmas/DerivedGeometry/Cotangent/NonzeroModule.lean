import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroComponents
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Ordinary modules that are not zero

The pair of a non-zero ordinary module has more than one component at the pair with no variable and
one generator, so it is no zero module over its algebra.

## Main results

* `DerivedGeometry.Cotangent.nontrivial_components_ofModule`.
* `DerivedGeometry.Cotangent.exists_nonzero_module`: a module between zero modules, the map out of
  which is not invertible.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.Cotangent

/-- The components of a non-zero ordinary module at one generator are not a point. -/
theorem nontrivial_components_ofModule {k : Type u} [CommRing k] (A M : Type u) [CommRing A]
    [Algebra k A] [AddCommGroup M] [Module A M] [Nontrivial M] :
    Nontrivial ((animatedModules.components (animatedModules.ofModule (k := k) A M)).obj
      (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))) := by
  let P : PolynomialModuleCat k := ⟨⟨0⟩, 1⟩
  let pt (m : M) : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M) :=
    (MvPolynomial.aeval fun i : Fin 0 => i.elim0, fun _ => m)
  have hpt : Function.Injective pt := fun m n h =>
    congrFun (congrArg Prod.snd h) ⟨0, Nat.zero_lt_one⟩
  exact (((componentsOfModuleIso (k := k) A M).app (op P)).toEquiv.symm.injective.comp
    hpt).nontrivial

/-- Over the ground ring there is a module with a map from the zero module and a map to it that is
not invertible. -/
theorem exists_nonzero_module (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (g : (animatedAlgebras k) _⦋1⦌) (Y : (modulesOver ((animatedAlgebras k).δ 0 g)) _⦋0⦌)
      (_ : Edge (zeroObject ((animatedAlgebras k).δ 0 g)) Y)
      (b : Edge Y (zeroObject ((animatedAlgebras k).δ 0 g))),
      g = (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 0 g) ∧ IsEmpty b.InvStruct := by
  have := quasicategory_animatedAlgebras k
  let X := animatedModules.ofModule (k := k) k k
  let g := (animatedAlgebras k).σ 0 ((animatedModules.toAlgebra k).app _ X)
  let B := (animatedAlgebras k).δ 0 g
  have := quasicategory_modulesOver B
  have hB : B = (animatedModules.toAlgebra k).app _ X := δ_comp_σ_self_apply (i := 0) _
  let Y : (modulesOver B) _⦋0⦌ := ⟨X, (vertex_mem_fibre_iff _ _ _).2 hB.symm⟩
  have hZ := isZeroVertex_zeroObject B
  obtain ⟨a⟩ := (isStronglyInitial_zeroObject B).nonempty_edge Y
  obtain ⟨b⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hZ.2).nonempty_edge Y
  refine ⟨g, Y, a, b, congrArg ((animatedAlgebras k).σ 0) hB.symm, ⟨fun I => ?_⟩⟩
  have := isIso_homMk_of_invStruct I
  have hY : IsZeroVertex (modulesOver B : SSet.{u + 1}) Y :=
    isZeroVertex_of_iso (asIso (Truncated.HomotopyCategory.homMk b.toTruncated)).symm hZ
  exact not_subsingleton_iff_nontrivial.2 (nontrivial_components_ofModule (k := k) k k)
    (subsingleton_components_of_isZeroVertex hY 1)

end DerivedGeometry.Cotangent
