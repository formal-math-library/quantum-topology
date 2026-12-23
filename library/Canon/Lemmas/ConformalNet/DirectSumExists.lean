import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumNet

/-!
# Direct sums of nets

The direct sum of finitely many nets is formed interval by interval. It is unique up to isomorphism
and conformal when its members are.

## Main results

* `ConformalNet.Net.exists_isDirectSum`: finitely many nets have a direct sum.
* `ConformalNet.Net.IsDirectSum.unique`: any two direct sums of a family are isomorphic.
-/

open FurtherNotions.ConformalNets FurtherNotions.DirectSum TopologicalSpace VonNeumannAlgebra
open TomitaTakesaki.BlockSum hiding diagHom

noncomputable section

namespace ConformalNet.Net

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {I J : Interval}

/-- The net with zero algebras. -/
private def zeroNet : Net where
  alg _ := ZeroDefect.zeroAlgebra
  map _ := 0
  map_one _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _
  map_star _ _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _
  map_mul _ _ _ _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _
  map_mul_rev _ _ _ _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _
  map_normal _ := ZeroDefect.isNormalMap_zeroRep _
  map_injective _ _ _ _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _
  map_id _ _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _
  map_comp _ _ _ := ZeroDefect.subsingleton_zeroAlgebra.elim _ _

/-- The maps of the direct sum of two nets. -/
private def sumMap (A B : Net) (f : Interval.Emb I J) :
    (sumCat (A.alg I) (B.alg I)).Elements →ₗ[ℂ] (sumCat (A.alg J) (B.alg J)).Elements :=
  pairMap (A.map f ∘ₗ (first _ _).toAlgHom.toLinearMap)
    (B.map f ∘ₗ (second _ _).toAlgHom.toLinearMap)

/-- The maps of a net are homomorphisms or antihomomorphisms. -/
private theorem isOrientedHom_map (A : Net) (f : Interval.Emb I J) :
    IsOrientedHom f.IsPreserving (A.map f) :=
  ⟨A.map_one f, A.map_star f, A.map_mul f, A.map_mul_rev f, A.map_normal f⟩

private theorem isOrientedHom_sumMap (A B : Net) (f : Interval.Emb I J) :
    IsOrientedHom f.IsPreserving (sumMap A B f) :=
  isOrientedHom_pairMap (isOrientedHom_comp_first (A.isOrientedHom_map f))
    (isOrientedHom_comp_second (B.isOrientedHom_map f))

@[simp] private theorem first_sumMap (A B : Net) (f : Interval.Emb I J) (x) :
    first _ _ (sumMap A B f x) = A.map f (first _ _ x) := first_pairMap _ _ _

@[simp] private theorem second_sumMap (A B : Net) (f : Interval.Emb I J) (x) :
    second _ _ (sumMap A B f x) = B.map f (second _ _ x) := second_pairMap _ _ _

/-- The direct sum of two nets. -/
private def sumNet (A B : Net) : Net where
  alg I := sumCat (A.alg I) (B.alg I)
  map f := sumMap A B f
  map_one f := (isOrientedHom_sumMap A B f).map_one
  map_star f := (isOrientedHom_sumMap A B f).map_star
  map_mul f := (isOrientedHom_sumMap A B f).map_mul
  map_mul_rev f := (isOrientedHom_sumMap A B f).map_mul_rev
  map_normal f := (isOrientedHom_sumMap A B f).normal
  map_injective f x y h := ext_sumCat
    (A.map_injective f (by simpa using congrArg (first _ _) h))
    (B.map_injective f (by simpa using congrArg (second _ _) h))
  map_id I x := ext_sumCat (by simp [A.map_id]) (by simp [B.map_id])
  map_comp g f x := ext_sumCat (by simp [A.map_comp]) (by simp [B.map_comp])

/-- **Finitely many nets have a direct sum**, and it is conformal when they are. -/
theorem exists_isDirectSum {n : ℕ} (A : Fin n → Net) :
    ∃ C : Net, C.IsDirectSum A ∧ ((∀ i, (A i).IsConformal) → C.IsConformal) := by
  suffices h : ∃ C : Net, C.IsDirectSum A ∧
      ((∀ i I, SeparableSpace ((A i).alg I).space) → ∀ I, SeparableSpace (C.alg I).space) by
    obtain ⟨C, h, hs⟩ := h
    exact ⟨C, h, fun hA => isConformal_of_isDirectSum h (fun i => (hA i).toSatisfiesAxioms)
      (hs fun i => (hA i).separable)⟩
  induction n with
  | zero =>
    refine ⟨zeroNet, ⟨fun i => i.elim0, fun i => i.elim0, fun I => ⟨fun x y _ =>
      ZeroDefect.subsingleton_zeroAlgebra.elim _ _, fun y => ⟨0, funext fun i => i.elim0⟩⟩⟩,
      fun _ I => ?_⟩
    show SeparableSpace ZeroDefect.Z0
    infer_instance
  | succ n ih =>
    obtain ⟨B, ⟨π, hπ, hb⟩, hs⟩ := ih fun i => A i.succ
    refine ⟨sumNet (A 0) B, ⟨Fin.cases (fun I => first _ _) fun i I => (π i I).comp (second _ _),
      fun i {I J} f x => ?_, fun I => ⟨fun x y h => ?_, fun y => ?_⟩⟩, fun h I => ?_⟩
    · cases i using Fin.cases with
      | zero => exact first_sumMap _ _ f x
      | succ i => exact (congrArg (π i J) (second_sumMap _ _ f x)).trans (hπ i f _)
    · exact ext_sumCat (congrFun h 0) ((hb I).1 (funext fun i => congrFun h i.succ))
    · obtain ⟨z, hz⟩ := (hb I).2 fun i => y i.succ
      refine ⟨sumEquiv _ _ (y 0, z), funext (Fin.cases (firstHom_sumEquiv _) fun i => ?_)⟩
      exact (congrArg (π i I) (secondHom_sumEquiv (y 0, z))).trans (congrFun hz i)
    · have := h 0 I
      have := hs (fun i => h i.succ) I
      exact inferInstanceAs (SeparableSpace (WithLp 2 (((A 0).alg I).space × (B.alg I).space)))

/-- Homomorphisms into finitely many algebras, as one into their product. -/
private def productHom {M : VonNeumannAlgCat.{0}} {n : ℕ} {N : Fin n → VonNeumannAlgCat.{0}}
    (π : ∀ i, M.Elements →⋆ₐ[ℂ] (N i).Elements) : M.Elements →⋆ₐ[ℂ] ∀ i, (N i).Elements where
  toFun x i := π i x
  map_one' := funext fun i => _root_.map_one (π i)
  map_mul' x y := funext fun i => _root_.map_mul (π i) x y
  map_zero' := funext fun i => map_zero (π i)
  map_add' x y := funext fun i => map_add (π i) x y
  commutes' c := funext fun i => AlgHomClass.commutes (π i) c
  map_star' x := funext fun i => StarHomClass.map_star (π i) x

/-- **Direct sums are unique up to isomorphism.** -/
theorem IsDirectSum.unique {C D : Net} {n : ℕ} {A : Fin n → Net} (hC : C.IsDirectSum A)
    (hD : D.IsDirectSum A) : C.IsDirectSum fun _ : Fin 1 => D := by
  obtain ⟨π, hπ, hb⟩ := hC
  obtain ⟨ρ, hρ, hb'⟩ := hD
  let e (I : Interval) := StarAlgEquiv.ofBijective (productHom fun i => ρ i I) (hb' I)
  let σ (I : Interval) := (e I).symm.toStarAlgHom.comp (productHom fun i => π i I)
  have hσ (I) (x) (i) : ρ i I (σ I x) = π i I x :=
    congrFun ((e I).apply_symm_apply (productHom (fun i => π i I) x)) i
  refine ⟨fun _ => σ, fun _ I J f x => (hb' J).1 (funext fun i =>
    (hσ J _ i).trans ((hπ i f x).trans ?_)), fun I => ?_⟩
  · exact (congrArg ((A i).map f) (hσ I x i).symm).trans (hρ i f _).symm
  · exact (Equiv.funUnique (Fin 1) _).symm.bijective.comp ((e I).symm.bijective.comp (hb I))

end ConformalNet.Net
