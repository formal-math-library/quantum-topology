import Canon.Lemmas.AGS.GraphPresentation.Basic
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.CyclicCharacters
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.Ribbon
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Cyclic groups of odd order have the choices of Alekseev and Schomerus

The simplest symmetry of the source is the group algebra of `ℤ/N` for an odd number `N`, with the
R-matrix `N⁻¹ ∑ ψ(a b) [a] ⊗ [b]` of a primitive character `ψ`.  The label `p` stands for the
character `[a] ↦ ψ(p a)`, and the ribbon element has there the value `ψ(p²)`.

## Main results

* `AGS.GraphPresentation.exists_isSymmetry_cyclicData`: this symmetry satisfies `IsSymmetry`.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory HandleCalculus
open ComplementaryLemmas.LatticeGauge

noncomputable section

namespace AGS.GraphPresentation

variable {N : ℕ} [NeZero N] {ψ : AddChar (ZMod N) ℂ} (hψ : ψ.IsPrimitive)

include hψ in
/-- Elements of the group algebra are equal if all characters agree on them. -/
theorem eq_of_cyclicChar_eq {x y : MonoidAlgebra ℂ (Multiplicative (ZMod N))}
    (h : ∀ p, cyclicChar ψ p x = cyclicChar ψ p y) : x = y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have key (z : MonoidAlgebra ℂ (Multiplicative (ZMod N))) (g : Multiplicative (ZMod N)) :
      ∑ p, ψ (p * -g.toAdd) * cyclicChar ψ p z = N * z.coeff g := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, hs, ht, MonoidAlgebra.coeff_add,
        Finsupp.add_apply]
    | single l c =>
      have h1 : MonoidAlgebra.single l c = c • cyclicElt ℂ l.toAdd := by simp [cyclicElt]
      rw [h1]
      simp only [map_smul, cyclicChar_cyclicElt, smul_eq_mul]
      calc ∑ p, ψ (p * -g.toAdd) * (c * ψ (p * l.toAdd))
          = c * ∑ p, ψ (p * (l.toAdd - g.toAdd)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [mul_left_comm, ← AddChar.map_add_eq_mul]
            ring_nf
        _ = _ := by
          rw [sum_addChar_mul hψ]
          simp [Finsupp.single_apply, sub_eq_zero, mul_comm c]
  refine MonoidAlgebra.ext (Finsupp.ext fun g => mul_left_cancel₀ hN ?_)
  rw [← key, ← key]
  exact Finset.sum_congr rfl fun p _ => by rw [h]

include hψ in
/-- Every function of the labels is the family of the values of an element. -/
theorem exists_cyclicChar_eq (f : ZMod N → ℂ) :
    ∃ x : MonoidAlgebra ℂ (Multiplicative (ZMod N)), ∀ p, cyclicChar ψ p x = f p := by
  let F : MonoidAlgebra ℂ (Multiplicative (ZMod N)) →ₗ[ℂ] ZMod N → ℂ :=
    LinearMap.pi fun p => (cyclicChar ψ p).toLinearMap
  have hF : Function.Injective F := fun x y h => eq_of_cyclicChar_eq hψ (congrFun h)
  have hd : Module.finrank ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod N))) =
      Module.finrank ℂ (ZMod N → ℂ) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod N)) ℂ),
      Module.finrank_fintype_fun_eq_card, Fintype.card_congr Multiplicative.toAdd]
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hF f
  exact ⟨x, congrFun hx⟩

omit [NeZero N] in
/-- The characters on the antipode. -/
theorem cyclicChar_antipode (p : ZMod N) (x : MonoidAlgebra ℂ (Multiplicative (ZMod N))) :
    cyclicChar ψ p (HopfAlgebra.antipode ℂ x) = cyclicChar ψ (-p) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | single g c => simp [cyclicChar]

include hψ in
/-- The values of the Drinfeld element. -/
theorem cyclicChar_drinfeldElement (p : ZMod N) :
    cyclicChar ψ p (drinfeldElement ℂ (cyclicRMatrix ψ)) = ψ (p * p) := by
  have h (u : MonoidAlgebra ℂ (Multiplicative (ZMod N)) ⊗[ℂ]
      MonoidAlgebra ℂ (Multiplicative (ZMod N))) : cyclicChar ψ p (drinfeldElement ℂ u) =
        charPair (cyclicChar ψ p) (cyclicChar ψ (-p)) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp [drinfeldElement]
    | add s t hs ht =>
      rw [map_add, ← hs, ← ht, ← map_add]
      simp [drinfeldElement]
    | tmul x y =>
      rw [charPair_tmul, ← cyclicChar_antipode]
      simp [drinfeldElement, mul_comm]
  rw [h, charPair_cyclicChar hψ, mul_neg, neg_neg]

/-- An element of the group algebra multiplies the space of a label by its value there. -/
theorem object_cyclicData (p : ZMod N) (x : MonoidAlgebra ℂ (Multiplicative (ZMod N)))
    (w : (object (cyclicData hψ Unit) p).V) :
    (object (cyclicData hψ Unit) p).ρ x w = cyclicChar ψ p x • w := by
  refine funext fun _ => ?_
  change ∑ b, unitRep (cyclicChar ψ p) x _ b * w b = cyclicChar ψ p x * w _
  rw [Fintype.sum_unique, unitRep_apply]

/-- The representations of the labels are irreducible. -/
theorem simple_object_cyclicData (p : ZMod N) : Simple (object (cyclicData hψ Unit) p) := by
  have : IsSimpleModule ℂ (Unit → ℂ) := isSimpleModule_iff_finrank_eq_one.2 (by simp)
  exact (FDRep.simple_iff _).2 ⟨inferInstanceAs (Nontrivial (Unit → ℂ)), fun W _ =>
    eq_bot_or_eq_top (α := Submodule ℂ (Unit → ℂ)) W⟩

/-- **Example**: the group algebra of a cyclic group of odd order with the R-matrix of a primitive
character has the choices of the source. -/
theorem exists_isSymmetry_cyclicData (hN : Odd N) :
    ∃ v κ, IsSymmetry (cyclicData hψ Unit) v κ := by
  obtain ⟨h, hh⟩ : ∃ h : ZMod N, h + h = 1 := by
    obtain ⟨m, hm⟩ := hN
    refine ⟨m + 1, ?_⟩
    have h0 : ((2 * m + 1 : ℕ) : ZMod N) = 0 := hm ▸ ZMod.natCast_self N
    push_cast at h0
    linear_combination h0
  obtain ⟨κ, hκ⟩ := exists_cyclicChar_eq hψ fun p => ψ (h * (p * p))
  refine ⟨drinfeldElement ℂ (cyclicRMatrix ψ), κ, ?_, fun ξ => mul_comm _ _, ?_,
    ⟨fun p => ψ (h * (p * p)), fun p => ?_, fun I J K hK => ?_⟩, simple_object_cyclicData hψ,
    fun I J ⟨e⟩ => ?_, fun M hM => ?_⟩
  · refine (isUniversalRMatrix_cyclicRMatrix hψ (Nat.cast_ne_zero.2 (NeZero.ne N))
      ).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _) (eq_of_cyclicChar_eq hψ fun p => ?_)
    rw [cyclicChar_antipode, cyclicChar_drinfeldElement hψ, cyclicChar_drinfeldElement hψ,
      neg_mul_neg]
  · refine eq_of_cyclicChar_eq hψ fun p => ?_
    rw [map_mul, hκ, cyclicChar_drinfeldElement hψ, ← AddChar.map_add_eq_mul, ← add_mul, hh,
      one_mul]
  · exact congrArg (algebraMap ℂ _) (hκ p)
  · obtain rfl : I + J = K := by
      by_contra h0
      exact Finsupp.mem_support_iff.1 hK (Finsupp.single_eq_of_ne' h0)
    change charPair (cyclicChar ψ J) (cyclicChar ψ I) (cyclicRMatrix ψ) = _
    rw [charPair_cyclicChar hψ, eq_div_iff (ψ.val_isUnit _).ne_zero, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    exact congrArg ψ (by linear_combination (J * I) * hh)
  · let w : (object (cyclicData hψ Unit) I).V := fun _ => 1
    have hw : e.hom.1 w ≠ 0 := fun h0 => one_ne_zero <| congrFun (a := ()) <|
      (FDRep.bijective_of_isIso e.hom).1 (h0.trans (map_zero e.hom.1).symm)
    have h2 (a : ZMod N) : ψ (I * a) = ψ (J * a) := by
      have h3 := LinearMap.congr_fun (e.hom.2 (cyclicElt ℂ a)) w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, object_cyclicData, object_cyclicData,
        map_smul, cyclicChar_cyclicElt, cyclicChar_cyclicElt] at h3
      exact smul_left_injective ℂ hw h3
    by_contra h0
    refine hψ (sub_ne_zero.2 h0) (DFunLike.ext _ _ fun a => ?_)
    rw [AddChar.mulShift_apply, sub_mul, AddChar.map_sub_eq_div, h2,
      div_self (ψ.val_isUnit _).ne_zero, AddChar.one_apply]
  · choose E hE using fun I => exists_cyclicChar_eq hψ (Pi.single I 1)
    have hsum : ∑ I, E I = 1 := eq_of_cyclicChar_eq hψ fun p => by
      simp [hE, Pi.single_apply]
    have hmul (x : MonoidAlgebra ℂ (Multiplicative (ZMod N))) (I : ZMod N) :
        x * E I = cyclicChar ψ I x • E I := eq_of_cyclicChar_eq hψ fun p => by
      rw [map_mul, map_smul, hE, smul_eq_mul, Pi.single_apply]
      split_ifs with h0
      · rw [h0]
      · simp
    obtain ⟨hnt, -⟩ := (FDRep.simple_iff M).1 hM
    obtain ⟨w, hw⟩ := exists_ne (0 : M.V)
    obtain ⟨I, hI⟩ : ∃ I, M.ρ (E I) w ≠ 0 := by
      by_contra! h0
      refine hw ?_
      have h1 : M.ρ (∑ I, E I) w = w := by rw [hsum, map_one]; rfl
      rw [← h1, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun I _ => h0 I
    let f : object (cyclicData hψ Unit) I ⟶ M :=
      ⟨(LinearMap.toSpanSingleton ℂ M.V (M.ρ (E I) w)).comp (LinearMap.proj ()), fun x =>
        LinearMap.ext fun u => by
          have h1 : M.ρ x (M.ρ (E I) w) = cyclicChar ψ I x • M.ρ (E I) w := by
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_smul, LinearMap.smul_apply]
          have h2 := object_cyclicData hψ I x u
          rw [LinearMap.comp_apply, h2, LinearMap.comp_apply]
          change (cyclicChar ψ I x * u ()) • M.ρ (E I) w = M.ρ x (u () • M.ρ (E I) w)
          rw [map_smul, h1, smul_smul, mul_comm]⟩
    have := simple_object_cyclicData hψ I
    have hf : f ≠ 0 := fun h0 => hI <| (one_smul ℂ _).symm.trans <|
      LinearMap.congr_fun (congrArg Subtype.val h0) fun _ => 1
    have := FDRep.isIso_of_simple f hf
    exact ⟨I, ⟨(asIso f).symm⟩⟩

end AGS.GraphPresentation
