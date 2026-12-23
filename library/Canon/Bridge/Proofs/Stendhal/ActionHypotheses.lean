/-
The first part of Theorem B from a graded lift on the modules over the contents.
-/
import Canon.Bridge.Proofs.Stendhal.ActionAssembly
import Canon.Bridge.Proofs.Stendhal.GeneralEmptyWeights
import Canon.Bridge.Proofs.Stendhal.GeneralModules
import Canon.Bridge.Proofs.Stendhal.Modules
import Canon.Bridge.Proofs.Stendhal.Normalisation

/-!
# Induction and restriction on the blocks from a graded action on all contents

For a graded lift of an action of the generators on the modules over the product of all
`T^λ(ν)`, in which `E_i` is restriction along a black strand, the categories of the weights,
identified with the modules over the blocks and shifted by a potential, satisfy what the first
part of Theorem B asks: `F_i` is induction and `E_i` the shifted restriction.

## Main statements

* `KLR.TensorProductAlgebra.exists_representation_of_restriction_step`: the first part of
  Theorem B from such a lift.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Bicategory
open scoped ModuleCat.Algebra

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup KacMoody PresentedBicategory RouquierBridge
open KacMoody.ActionBridge (model Kills IsNaturalOn)
open Canon.Stendhal.Components (generalWeight contentBlock IsWeightGraded weightEquivalence
  weightShiftIso generalWeight_contentBlock generalWeight_contentBlock_toFinsupp loopIndex)

variable {I : Type u} [DecidableEq I] {X : Type w} [AddCommGroup X] {C : CartanDatum I}
  {W : WeightLattice C X} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {c : X → I → kˣ} {l : ℕ} {lam : Fin l → X}

variable {A : Canon.TwoKacMoody.Action k
    (ModuleCat.{max u v} (Canon.Stendhal.Components hQ.out.toOther
        (fun m i => (W.coroot i (lam m)).toNat))) I}
  {S : (model A W.coroot).GradedLift (act W.root) (Gen.reg (invReg W.coroot))
    (Gen.deg C W.coroot (invDeg C W.coroot))}

variable [Fact (IsBubbleCompatible W.root W.coroot Q c)]

/-- The first part of Theorem B from a graded lift whose graded modules are those of the weights
and in which the letter `E_i` with a shift is the shifted restriction. -/
theorem exists_representation_of_restriction_step (hkill : Kills S Q c) (hnat : IsNaturalOn S)
    (hW : LinearIndependent ℤ W.root) (hlam : ∀ m, W.IsDominant (lam m))
    (hS : ∀ x M Pc, S.IsGraded x M Pc ↔
      IsWeightGraded hQ.out.toOther (fun m i => (W.coroot i (lam m)).toNat)
          W.root (∑ m, lam m) x M Pc)
    (hempty : ∀ μ : X, (∀ ν : Multiset I, ∑ m, lam m - (ν.map W.root).sum ≠ μ) →
      Nonempty (S.Modules μ ≌ Discrete PUnit.{1}))
    (hstep : ∀ (i : I) (ν : I →₀ ℕ) {x x' : X}
      (hx : generalWeight W.root (∑ m, lam m) (contentBlock (ν + Finsupp.single i 1)) = x)
      (hx' : generalWeight W.root (∑ m, lam m) (contentBlock ν) = x')
      (hu : wordAct (act W.root) [((1 : ℤˣ), i)] x = x') (t : ℤ),
      Nonempty ((weightEquivalence hS hW hx).inverse ⋙ S.wordFunctor [((1 : ℤˣ), i)] hu t ⋙
        (weightEquivalence hS hW hx').functor ≅
          Canon.TensorProductAlgebra.restrictAt hQ.out.toOther
              (fun m i => (W.coroot i (lam m)).toNat) ν i ⋙
            Canon.GradedLeftModule.finiteShiftFunctor t)) :
    let α := W.root
    let h := W.coroot
    letI := U.grading k α h Q c C W.coroot_root hQ.out.diag
      fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j
    let n := fun (m : Fin l) (i : I) => (h i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let F := fun (ν : Multiset I) (i : I) => induction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let E := fun (ν : Multiset I) (i : I) => restriction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let ι := fun ν : Multiset I => (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).ι
    let O := fun μ : X =>
      (⟨U.obj k α h Q c μ⟩ : Shifted (KacMoody.U k α h Q c))
    let wt := fun ν : Multiset I => ∑ m, lam m - (ν.map α).sum
    ∃ Φ : Bicategory.LinearRepresentation.{_, _, _, max u v, max u v + 1} k
        (Shifted (KacMoody.U k α h Q c)),
      let V := fun μ : X => Φ.obj (O μ)
      ∃ e : ∀ (μ : X) (ν : Multiset I), wt ν = μ →
        (V μ ≌ (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).FullSubcategory),
      let R := fun (μ μ' : X) (f : O μ ⟶ O μ') (ν ν' : Multiset I) (hν : wt ν = μ)
          (hν' : wt ν' = μ') =>
        (e μ ν hν).inverse ⋙ (Φ.map f).toFunctor ⋙ (e μ' ν' hν').functor ⋙ ι ν'
      (∀ μ : X, (∀ ν : Multiset I, wt ν ≠ μ) → Nonempty (V μ ≌ Discrete PUnit.{1})) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ - α i = μ') (ν : Multiset I) (hν : wt ν = μ)
          (hν' : wt (ν + ({i} : Multiset I)) = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.F k α h Q c i μ μ' hμ) 0) ν _ hν hν' ≅
          ι ν ⋙ F ν i)) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : Multiset I)
          (hν : wt (ν + ({i} : Multiset I)) = μ) (hν' : wt ν = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.E k α h Q c i μ μ' hμ) 0) _ ν hν hν' ≅
          ι (ν + ({i} : Multiset I)) ⋙ E ν i)) ∧
      (∀ (μ : X) (a : ℤ) (ν : Multiset I) (hν : wt ν = μ),
        Nonempty (R μ μ (Shifted.shift (𝟙 (U.obj k α h Q c μ)) a) ν ν hν hν ≅
          ι ν ⋙ shiftFunctor (GradedModuleCatB (𝒜 ν)) a)) ∧
      ∀ (μ : X) (ν : Multiset I) (hν : wt ν = μ),
        ∃ _ : (e μ ν hν).functor.Additive, (e μ ν hν).functor.Linear k := by
  intro α h n 𝒜 F E ι O wt
  classical
  let _ := U.grading k α h Q c C W.coroot_root hQ.out.diag
    fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j
  let Ψ := ActionBridge.gradedRepresentation hkill hnat W.coroot_root hQ.out.diag
    fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j
  let Φ := Ψ.toPseudofunctor
  let wt₀ := fun μ : I →₀ ℕ => generalWeight α (∑ m, lam m) (contentBlock μ)
  have hcoroot : ∀ μ i, h i (wt₀ μ) = loopIndex C.toOther n μ i := fun μ i => by
    simp only [wt₀, generalWeight_contentBlock, map_sub, map_sum, map_finsuppSum, map_zsmul,
      W.coroot_root, loopIndex, α, h, n]
    congr 1
    exact Finset.sum_congr rfl fun m _ => (Int.toNat_of_nonneg (hlam m i)).symm
  obtain ⟨Θ, hlinear, hshift, hF, hE⟩ :=
    KacMoody.exists_normalised_identification W.coroot_root hQ.out.diag
      (fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j) (P := hQ.out.toOther) (lam := n) Φ
      hcoroot (fun μ ν hν => weightEquivalence hS hW hν)
      (fun μ ν hν => ⟨(inferInstance : (weightEquivalence hS hW hν).functor.Additive),
        (inferInstance : Functor.Linear k (weightEquivalence hS hW hν).functor)⟩)
      (fun μ ν hν t => ⟨weightShiftIso hS hW hν (wordAct_nil _) t⟩)
      (fun μ μ' i hμ ν hν hν' t => hstep i ν hν hν' (U.E k α h Q c i μ μ' hμ).2 t)
  have hwt : ∀ ν : Multiset I, wt₀ (Multiset.toFinsupp ν) = wt ν :=
    fun ν => generalWeight_contentBlock_toFinsupp ν
  let e : ∀ ν : Multiset I,
      S.Modules (wt ν) ≌ (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).FullSubcategory :=
    fun ν => (Θ (wt ν) (Multiset.toFinsupp ν) (hwt ν)).trans
      (blockEquivalence (C := C) Q n (Multiset.toFinsupp_toMultiset ν)).symm
  have he : ∀ (ν : Multiset I) (μ : I →₀ ℕ) (hμ : Finsupp.toMultiset μ = ν)
      (hμ' : wt₀ μ = wt ν),
      e ν = (Θ (wt ν) μ hμ').trans (blockEquivalence (C := C) Q n hμ).symm := by
    intro ν μ hμ hμ'
    obtain rfl : μ = Multiset.toFinsupp ν := by rw [← hμ, Finsupp.toMultiset_toFinsupp]
    rfl
  have hsucc : ∀ (ν : Multiset I) (i : I),
      wt₀ (Multiset.toFinsupp ν + Finsupp.single i 1) = wt (ν + {i}) := fun ν i => by
    rw [← hwt, map_add, Multiset.toFinsupp_singleton]
  refine exists_representation_of_gradedLift hkill hnat e (fun ν => ?_) hempty (fun i ν hu => ?_)
    (fun i ν hu => ?_) fun a ν => ?_
  · obtain ⟨_, _⟩ := hlinear (wt ν) (Multiset.toFinsupp ν) (hwt ν)
    exact ⟨inferInstanceAs ((Θ (wt ν) _ (hwt ν)).functor ⋙
        (blockEquivalence (C := C) Q n (Multiset.toFinsupp_toMultiset ν)).inverse).Additive,
      inferInstanceAs (Functor.Linear k ((Θ (wt ν) _ (hwt ν)).functor ⋙
        (blockEquivalence (C := C) Q n (Multiset.toFinsupp_toMultiset ν)).inverse))⟩
  · rw [he (ν + {i}) (Multiset.toFinsupp ν + Finsupp.single i 1)
      (StendhalTriple.toMultiset_add_single (Multiset.toFinsupp_toMultiset ν) i) (hsucc ν i)]
    have hμ : wt ν - α i = wt (ν + {i}) := by simp [wt, sub_sub]
    obtain ⟨adj⟩ := hF (wt ν) (wt (ν + {i})) i hμ (Multiset.toFinsupp ν) (hwt ν) (hsucc ν i)
    exact ⟨blockInductionIso (C := C) Q n (Multiset.toFinsupp_toMultiset ν) i adj⟩
  · rw [he (ν + {i}) (Multiset.toFinsupp ν + Finsupp.single i 1)
      (StendhalTriple.toMultiset_add_single (Multiset.toFinsupp_toMultiset ν) i) (hsucc ν i)]
    have hμ : wt (ν + {i}) + α i = wt ν := by simp [wt, ← sub_sub]
    obtain ⟨g⟩ := hE (wt (ν + {i})) (wt ν) i hμ (Multiset.toFinsupp ν) (hsucc ν i) (hwt ν)
    refine ⟨?_ ≪≫ blockRestrictionIso (C := C) Q n (Multiset.toFinsupp_toMultiset ν) i⟩
    exact Functor.isoWhiskerLeft (blockEquivalence (C := C) Q n
        (StendhalTriple.toMultiset_add_single (Multiset.toFinsupp_toMultiset ν) i)).functor
      (Functor.isoWhiskerRight g
        ((blockEquivalence (C := C) Q n (Multiset.toFinsupp_toMultiset ν)).inverse ⋙ ι ν))
  · obtain ⟨g⟩ := hshift (wt ν) (Multiset.toFinsupp ν) (hwt ν) a
    refine ⟨?_ ≪≫ blockShiftIso (C := C) Q n (Multiset.toFinsupp_toMultiset ν) a⟩
    exact Functor.isoWhiskerLeft
      (blockEquivalence (C := C) Q n (Multiset.toFinsupp_toMultiset ν)).functor
      (Functor.isoWhiskerRight g
        ((blockEquivalence (C := C) Q n (Multiset.toFinsupp_toMultiset ν)).inverse ⋙ ι ν))

end TensorProductAlgebra

end KLR

end
