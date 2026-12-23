/-
The Alexander order of the exterior of a knot in a surgered manifold, from a closed braid.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureGroup
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Lescop.CycleRows
import Canon.Knot.LinkingNumber
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Alexander order of an exterior with some parallels filled

Let `L` be a link in the 3-sphere with a tube, and let a group be the quotient of the group of `L`
by the parallels of all the components but the last, as the group of a knot in the result of
surgery is.  Read on a closed braid with the framings of the tube, the parallels are loop words,
so for a homomorphism onto `ℤ` with value `a i` on the meridians of `i` the order of the Alexander
module times the numbers `1 - t ^ (-a i)` is a principal minor of the Artin relators, up to the
factors of the cofactor identity.

## Main results

* `Lescop.exists_order_associated_minor`.
-/

noncomputable section

open AddMonoidAlgebra
open scoped Manifold
open Metric FundamentalGroup

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The parallel of a tube as a free loop. -/
theorem exists_parallelLoop_representsLoop {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)
    (i : Fin n) :
    ∃ γ : C(Circle, L.complement), (∀ t : ℝ, (γ (Circle.exp t) : S3) = T i (t, 1)) ∧
      ∀ {x : L.complement} (P : Path (T.basePoint i) x),
        RepresentsLoop (fundamentalGroupMulEquivOfPath P (T.parallelClass i)) γ := by
  have hper : Function.Periodic
      (fun t : ℝ => (⟨T i (t, 1), T.mem_complement i _ one_ne_zero⟩ : L.complement))
      (2 * Real.pi) := fun t => Subtype.ext (T.periodic i t 1)
  have hc : Continuous hper.lift := continuous_coinduced_dom.2 (Continuous.subtype_mk
    ((T.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const)) _)
  let γ : C(Circle, L.complement) :=
    ⟨hper.lift ∘ AddCircle.homeomorphCircle'.symm, hc.comp (Homeomorph.continuous _)⟩
  have hγ : ∀ t : ℝ, (γ (Circle.exp t) : S3) = T i (t, 1) := fun t => by
    have e : AddCircle.homeomorphCircle'.symm (Circle.exp t) =
        ((t : ℝ) : AddCircle (2 * Real.pi)) :=
      (Homeomorph.symm_apply_eq _).2 (AddCircle.homeomorphCircle'_apply_mk t).symm
    show (hper.lift (AddCircle.homeomorphCircle'.symm (Circle.exp t)) : S3) = _
    rw [e, hper.lift_coe]
  refine ⟨γ, hγ, fun P => (representsLoop_mulEquivOfPath_iff P).2
    (representsLoop_fromPath _ γ fun t => Subtype.ext ?_)⟩
  rw [hγ, T.coe_torusLoop_zero_one]

/-- **The order of the Alexander module with parallels filled, as a minor.** -/
theorem exists_order_associated_minor {n : ℕ} {L : Knot.Link (𝓡 3) S3 (n + 1)}
    (T : Knot.Tube L) {H : Type} [Group H] {x : L.complement}
    (ρ : FundamentalGroup L.complement x →* H) (hρ : Function.Surjective ρ)
    (P : ∀ i : Fin n, Path (T.basePoint i.castSucc) x)
    (hker : ρ.ker = Subgroup.normalClosure (Set.range fun i : Fin n =>
      fundamentalGroupMulEquivOfPath (P i) (T.parallelClass i.castSucc)))
    (φ : H →* Multiplicative ℤ) (hφ : Function.Surjective φ) (a : Fin (n + 1) → ℤ)
    (ha : ∀ i g, L.IsMeridian i g → φ (ρ g) = Multiplicative.ofAdd (a i))
    {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ) :
    ∃ (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool))
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (v : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, Canon.IsFraming (L₀.toPeriodOne.curve c) (v c))
      (g : Fin (N + 1) → Fin (n + 1)),
      L.IsotopicB L₀.toSphere ∧
        Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w) ⟨L₀.toPeriodOne, v, hv⟩ g ∧
        Associated
          ((∏ i : Fin n, (1 - single (-a i.castSucc) (1 : ℤ))) * Δ *
            (single (-a (g (Fin.last N))) 1 - 1))
          ((single 1 1 - 1) * ((Alexander.multiMatrix (Braid.artinRelator w)
              (FreeGroup.lift fun p => Multiplicative.ofAdd (-a (g p)))).submatrix
            Fin.castSucc Fin.castSucc).det) := by
  set F : Knot.IntFramedLink (𝓡 3) S3 (n + 1) :=
    ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨N', w, e, he⟩ := F.exists_isFramedClosure
  obtain ⟨k₀, -⟩ := Quotient.exists_rep (e (Fin.last n))
  obtain ⟨N, rfl⟩ : ∃ N, N' = N + 1 := ⟨N' - 1, by have := k₀.pos; omega⟩
  obtain ⟨L₀, v, hv, g, hiso, hlab, hg, -⟩ := he.exists_isLabelledClosure
  obtain ⟨E, hmer, hpar⟩ := he.exists_mulEquiv_peripheral T (fun _ => rfl) x
  have hinj := he.bijective.1
  choose k hk using fun i : Fin (n + 1) => Quotient.exists_rep (e i)
  have hcyc : ∀ i i', (Braid.strandPerm w).SameCycle (k i) (k i') → i = i' := fun i i' h =>
    hinj ((hk i).symm.trans ((Quotient.sound h).trans (hk i')))
  have hgk : ∀ i, g (k i) = i := fun i => hinj ((hg (k i)).trans (hk i))
  choose γ hγ hγr using fun i : Fin n => exists_parallelLoop_representsLoop T i.castSucc
  let j : FreeGroup (Fin (N + 1)) →* FundamentalGroup L.complement x :=
    E.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w)))
  let π : FreeGroup (Fin (N + 1)) →* H := ρ.comp j
  have hj : Function.Surjective j := Alexander.surjective_comp_presentedGroup_mk _ E
  have hπ : Function.Surjective π := hρ.comp hj
  set r := Sum.elim (Braid.artinRelator w) fun i : Fin n =>
    Dichromatic.loopWord w (k i.castSucc)
  -- the parallels and the loop words have one normal closure
  have hπker : π.ker = Subgroup.normalClosure (Set.range r) := by
    refine le_antisymm (fun z hz => ?_) (Subgroup.normalClosure_le_normal ?_)
    · let q := QuotientGroup.mk' (Subgroup.normalClosure (Set.range r))
      let Ψ₀ : PresentedGroup (Set.range (Braid.artinRelator w)) →*
          FreeGroup (Fin (N + 1)) ⧸ Subgroup.normalClosure (Set.range r) :=
        PresentedGroup.toGroup (f := fun p => q (FreeGroup.of p)) (by
          rintro _ ⟨p, rfl⟩
          rw [← show q = FreeGroup.lift (fun p => q (FreeGroup.of p)) from
            FreeGroup.ext_hom _ _ fun p => by simp]
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨Sum.inl p, rfl⟩))
      have hΨ : ∀ y, Ψ₀ (PresentedGroup.mk _ y) = q y := fun y =>
        DFunLike.congr_fun (FreeGroup.ext_hom (Ψ₀.comp (PresentedGroup.mk _)) q fun p => by
          show Ψ₀ (PresentedGroup.of p) = q (FreeGroup.of p)
          exact PresentedGroup.toGroup.of _) y
      let Ψ := Ψ₀.comp E.symm.toMonoidHom
      have hΨj : ∀ y, Ψ (j y) = q y := fun y => by
        show Ψ₀ (E.symm (E (PresentedGroup.mk _ y))) = q y
        rw [E.symm_apply_apply, hΨ]
      have h1 : ρ.ker ≤ Ψ.ker := by
        rw [hker]
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨i, rfl⟩
        refine ((hpar i.castSucc (γ i) (hγ i) (k i.castSucc) (hk i.castSucc).symm _ Ψ).2 ?_)
          _ (hγr i (P i))
        exact (hΨj _).trans ((QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩))
      have h2 : Ψ (j z) = 1 := h1 hz
      rw [hΨj] at h2
      exact (QuotientGroup.eq_one_iff _).1 h2
    · rintro _ ⟨(p | i), rfl⟩
      · show ρ (E (PresentedGroup.mk _ (Braid.artinRelator w p))) = 1
        rw [(PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure (Set.mem_range_self p)), map_one,
          map_one]
      · exact (hpar i.castSucc (γ i) (hγ i) (k i.castSucc) (hk i.castSucc).symm _ ρ).1
          (KillsLoop.of_representsLoop (hγr i (P i)) (by
            rw [← MonoidHom.mem_ker, hker]
            exact Subgroup.subset_normalClosure ⟨i, rfl⟩))
  have hχ : φ.comp π = FreeGroup.lift fun p => Multiplicative.ofAdd (-a (g p)) :=
    FreeGroup.ext_hom _ _ fun p => by
      have h := ha (g p) _ (hmer (g p) p (hg p))
      rw [map_inv, map_inv, inv_eq_iff_eq_inv, ← ofAdd_neg] at h
      rw [FreeGroup.lift_apply_of]
      exact h
  have hval : ∀ p, φ (π (FreeGroup.of p)) = Multiplicative.ofAdd (-a (g p)) := fun p =>
    (DFunLike.congr_fun hχ (FreeGroup.of p)).trans (FreeGroup.lift_apply_of)
  have h := associated_order_mul_eq_adjugate (w := w) (f := fun i : Fin n => k i.castSucc)
    (K := k (Fin.last n)) (π := π) (φ := φ)
    (fun i i' h => Fin.castSucc_injective _ (hcyc _ _ h))
    (fun i h => (Fin.castSucc_lt_last i).ne (hcyc _ _ h)) hπ hπker hφ hΔ
  simp only [hval, hgk, toAdd_ofAdd, hχ, Matrix.adjugate_fin_succ_eq_det_submatrix,
    Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
  exact ⟨N, w, L₀, v, hv, g, hiso, hlab, h⟩

end Lescop

end
