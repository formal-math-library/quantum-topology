import Canon.CobordismProgram.Retract.Proofs.Double.Homotopy
import Canon.Lemmas.CobordismProgram.Fold.Move

/-!
# Translations of framed bordisms

Adding a multiple of the time of given weights to the first position moves a tuple of framed
bordisms to one, naturally in the spatial structure maps.  At the weights one these are the
translations by constants, which add.

## Main definitions

* `CobordismProgram.Retract.translateTuple w b p`: the translated tuple.

## Main results

* `CobordismProgram.Retract.translateTuple_translateTuple`: translations add.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord
open scoped ContDiff

namespace CobordismProgram.Retract

open Fold

noncomputable section

variable {n d l l' m : ℕ} {k : Fin d → ℕ}

/-- Adding `b` times the time of the weights `w` to the first position. -/
def translateTriple (w : Fin (l + 1) → ℝ) (b : ℝ) (z : FrGraph n d l) : FrGraph n d l :=
  (((Function.update z.1.1.1 0 (z.1.1.1 0 + b * ExtSimplex.stepTime w z.1.1.2.2), z.1.1.2), z.1.2),
    z.2)

/-- It is the move by a function of the parameters. -/
theorem moveTriple_eq_translateTriple (w : Fin (l + 1) → ℝ) (b : ℝ) :
    moveTriple (n := n) (d := d) (fun q => b * weightTime w q.2) = translateTriple w b := by
  have hfn : ∀ (q : (Fin d → ℝ) × (Fin (l + 1) → ℝ)) (v : Fin d → ℝ),
      fderiv ℝ (fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => b * weightTime w q.2) q (v, 0) = 0 :=
    fun q v => by
      have hg := (((contDiff_weightTime w).const_smul b).differentiable (by simp) q.2).hasFDerivAt
      refine (congrArg (fun L => L (v, 0)) (hg.comp q hasFDerivAt_snd).fderiv).trans ?_
      simp
  funext z
  simp only [moveTriple, translateTriple, hfn, add_zero, Function.update_eq_self,
    weightTime_eq_stepTime]

/-- A translated framed family. -/
theorem exists_strSimplex_translate {r : ℕ} (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) d k l)
    (w : Fin (l + 1) → ℝ) (b : ℝ) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      τ.I = σ.I ∧ τ.graphInf = translateTriple w b ⁻¹' σ.graphInf := by
  obtain ⟨σ', hI, hG⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ r) σ
  obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_move σ' (B := |b|)
    (ρ := fun q => b * weightTime w q.2)
    (contDiff_const.mul ((contDiff_weightTime w).comp contDiff_snd)) fun q _ => by
      obtain ⟨h₀, h₁⟩ := weightTime_mem_Icc w q.2.1
      rw [abs_mul, abs_of_nonneg h₀]
      exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg b)).trans_eq (mul_one _)
  exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG, moveTriple_eq_translateTriple])⟩

/-- A tuple of framed bordisms translated at the time of the weights. -/
def translateTuple (w : Fin (l + 1) → ℝ) (b : ℝ)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l :=
  ⟨(p.1.1, fun β => translateTriple w b ⁻¹' p.1.2 β), by
    obtain ⟨⟨r, hσ⟩, hdisj⟩ := p.2
    refine ⟨⟨r + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
    · obtain ⟨σ, hI, hG⟩ := hσ β
      obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_translate σ w b
      exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG])⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
      refine Set.disjoint_left.1 (hdisj hne) ⟨_, hz, rfl⟩ ⟨_, hz', ?_⟩
      exact congrArg (fun y : TotalInf d l =>
        ((Function.update y.1 0 (y.1 0 + b * ExtSimplex.stepTime w y.2.2), y.2) : TotalInf d l))
          hzz⟩

variable (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l)

/-- Translating commutes with the spatial structure maps. -/
theorem translateTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (b : ℝ) :
    (translateTuple w b p).spatial f = translateTuple (w ∘ f) b (p.spatial f) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  show translateTriple w b (GraphInf.map f z) ∈ p.1.2 β ↔
    GraphInf.map f (translateTriple (w ∘ f) b z) ∈ p.1.2 β
  rw [show translateTriple w b (GraphInf.map f z) = GraphInf.map f (translateTriple (w ∘ f) b z)
    from by simp [translateTriple, GraphInf.map, TotalInf.map, ExtSimplex.stepTime_map]]

/-- At time zero nothing moves. -/
theorem translateTuple_zero (b : ℝ) : translateTuple (fun _ => 0) b p = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  show translateTriple _ b z ∈ p.1.2 β ↔ _
  simp [translateTriple, ExtSimplex.stepTime_zero]

/-- A translation by zero moves nothing. -/
theorem translateTuple_by_zero (w : Fin (l + 1) → ℝ) : translateTuple w 0 p = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  show translateTriple w 0 z ∈ p.1.2 β ↔ _
  simp [translateTriple]

/-- Translations add. -/
theorem translateTuple_translateTuple (a b : ℝ) :
    translateTuple (fun _ => 1) a (translateTuple (fun _ => 1) b p) =
      translateTuple (fun _ => 1) (a + b) p := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  show translateTriple _ b (translateTriple _ a z) ∈ p.1.2 β ↔ translateTriple _ (a + b) z ∈ p.1.2 β
  simp [translateTriple, ExtSimplex.stepTime_one, add_assoc]

/-- The first positions of a tuple are bounded above. -/
theorem exists_fst_lt : ∃ N : ℕ, ∀ β, ∀ z ∈ p.1.2 β, z.1.1.1 0 < N := by
  obtain ⟨⟨r, hσ⟩, -⟩ := p.2
  choose σ hI hG using hσ
  choose C hC using fun β => isBounded_iff_forall_norm_le.1 (σ β).isBounded
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ β, max (C β) 0)
  refine ⟨N, fun β z hz => lt_of_le_of_lt ?_ hN⟩
  rw [← hG β] at hz
  obtain ⟨x, hx, -⟩ := (mem_graphInf_iff (σ β) z).1 hz
  refine le_trans ?_ (Finset.single_le_sum (f := fun β => max (C β) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ β))
  rw [hx]
  show extendZero r x.1.1 0 ≤ _
  unfold extendZero
  split_ifs with h
  · exact ((le_abs_self _).trans ((norm_le_pi_norm x.1.1 ⟨0, h⟩).trans
      (hC β _ ⟨_, x.2, rfl⟩))).trans (le_max_left _ _)
  · exact le_max_right _ _

end

end CobordismProgram.Retract
