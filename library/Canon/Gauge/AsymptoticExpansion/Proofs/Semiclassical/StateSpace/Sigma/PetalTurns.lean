/-
Nests in petals: their pushes through the band and the band on one side of the idempotents.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.BandBend
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CircleStrand

/-!
# Nests of petals

Powers of an operator that adds a longitude put a nest of cups in the petal of the hole, and the
band turns a nest of cups over to a nest of caps of the exchanged colours.  Next to the
idempotents of its colours the band is a multiple of them.

## Main results

* `ConjectureProofs.Semiclassical.pow_apply_rowVector_of_adds`
* `ConjectureProofs.Semiclassical.petalBand_mul_arcCup`
* `ConjectureProofs.Semiclassical.petalIdem_comp_petalBand_self`
-/

noncomputable section

open CategoryTheory Finset Function Canon
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open Canon.BHMVPlanar (rowVector longitudeKind)
open Canon.TL (stableOf stableStrands)

namespace ConjectureProofs.Semiclassical

/-- The start of a hole's nest does not see the colour of that hole. -/
private theorem rowOffset_update_self {g : ℕ} (a : Fin g → ℕ) (i : Fin g) (c : ℕ) :
    rowOffset (update a i c) i = rowOffset a i :=
  StrandShift.rowOffset_update_of_le a i c le_rfl

/-- **Powers of an operator adding a longitude.** -/
theorem pow_apply_rowVector_of_adds {K : Type*} [Field K] {A : Kˣ} {δ : K} {g : ℕ}
    (hA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) {i : Fin g}
    {T : Module.End K (bhmvStateSpace K A [g])}
    (hT : (longitudeKind (genera := [g]) 0
      (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T)
    (b : Fin g → ℕ) (x : TL.StableTangle δ) (n : ℕ) :
    (T ^ n) (rowVector A hδ b x) = rowVector A hδ (update b i (b i + n))
      ((stableStrands δ).sh (rowOffset b i + b i) ((stableStrands δ).arcCup n) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, BHMVPlanar.apply_rowVector_of_adds hA hδ hT,
      update_idem, update_self, rowOffset_update_self, StrandShift.arcCup_succ,
      map_mul ((stableStrands δ).sh (rowOffset b i + b i)),
      StrandShift.sh_sh _ (show rowOffset b i + b i + n = rowOffset b i + (b i + n) by omega),
      mul_assoc, add_assoc (b i)]

/-- **A nest of cups moves through the band to a nest of caps.** -/
theorem petalBand_mul_arcCup {K : Type*} [Field K] {δ : K} {g : ℕ} (a b : Fin g → ℕ) (i : Fin g)
    (n : ℕ) :
    stableOf (TL.petalBand δ (update a i (a i + n)) b) *
        (stableStrands δ).sh (rowOffset a i + a i) ((stableStrands δ).arcCup n) =
      (stableStrands δ).sh (rowOffset b i + b i) ((stableStrands δ).arcCap n) *
        stableOf (TL.petalBand δ a (update b i (b i + n))) := by
  induction n generalizing b with
  | zero =>
    simp only [StrandShift.arcCup_zero, StrandShift.arcCap_zero, map_one, mul_one, one_mul]
    rw [show update a i (a i + 0) = a from Function.update_eq_self i a,
      show update b i (b i + 0) = b from Function.update_eq_self i b]
  | succ n ih =>
    have h := TL.stableOf_petalBand_mul_sh_cup (δ := δ) (update a i (a i + n)) b i
    rw [Function.update_self, Function.update_idem, rowOffset_update_self] at h
    rw [StrandShift.arcCup_succ, map_mul,
      StrandShift.sh_sh _ (show rowOffset a i + a i + n = rowOffset a i + (a i + n) by omega),
      ← mul_assoc, show a i + (n + 1) = a i + n + 1 by omega, h, mul_assoc, ih, ← mul_assoc,
      update_idem, update_self, rowOffset_update_self, StrandShift.arcCap_succ', map_mul,
      ← StrandShift.sh_succ, show b i + (n + 1) = b i + 1 + n by omega,
      show rowOffset b i + (b i + 1) = rowOffset b i + b i + 1 by omega]

variable {K : Type*} [Field K] {δ : K} {k : ℕ}
  (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
include hu

/-- A row of matchings after the idempotents vanishes unless all are straight strands. -/
theorem petalIdem_comp_diagram_eq_zero : ∀ {g : ℕ} {a : Fin g → ℕ}, (∀ j, a j ≤ k) →
    ∀ X : (∀ j, PlanarMatching (a j) (a j) × PlanarMatching (a j) (a j)),
      (∃ j, (X j).1 ≠ PlanarMatching.id (a j) ∨ (X j).2 ≠ PlanarMatching.id (a j)) →
        TL.petalIdem δ a ≫ TL.diagram δ (PlanarMatching.petalMatching X) = 0
  | 0, _, _, _, ⟨j, _⟩ => j.elim0
  | g + 1, a, ha, X, ⟨j, hj⟩ => by
    have key : ∀ {n₁ n₂ n₃ : ℕ} (f₁ : TLCat.of δ n₁ ⟶ TLCat.of δ n₁)
        (f₂ : TLCat.of δ n₂ ⟶ TLCat.of δ n₂) (f₃ : TLCat.of δ n₃ ⟶ TLCat.of δ n₃)
        (D₁ : PlanarMatching n₁ n₁) (D₂ : PlanarMatching n₂ n₂) (D₃ : PlanarMatching n₃ n₃),
        TL.tensorHom δ (TL.tensorHom δ f₁ f₂) f₃ ≫ TL.diagram δ ((D₁.tensor D₂).tensor D₃) =
          TL.tensorHom δ (TL.tensorHom δ (f₁ ≫ TL.diagram δ D₁) (f₂ ≫ TL.diagram δ D₂))
            (f₃ ≫ TL.diagram δ D₃) := fun f₁ f₂ f₃ D₁ D₂ D₃ => by
      rw [← TL.tensorHom_diagram, ← TL.tensorHom_diagram, TL.tensorHom_comp, TL.tensorHom_comp]
    refine (key _ _ _ _ _ _).trans ?_
    have hzero : ∀ {n : ℕ}, n ≤ k → ∀ D : PlanarMatching n n, D ≠ PlanarMatching.id n →
        (TL.jonesWenzl δ n).asHom ≫ TL.diagram δ D = 0 := fun {n} hn D hD =>
      (TL.isJonesWenzl_jonesWenzl_of_le hu (show n ≤ k + 1 by omega)).isInternalClasp.diagram_mul
        (D := D) hD
    rcases j.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · rw [petalIdem_comp_diagram_eq_zero (fun i => ha i.castSucc) (fun i => X i.castSucc) ⟨i, hj⟩,
        TL.zero_tensorHom, TL.zero_tensorHom]
      rfl
    · rcases hj with h | h
      · rw [hzero (ha _) _ h, TL.tensorHom_zero, TL.zero_tensorHom]
        rfl
      · rw [hzero (ha _) _ h, TL.tensorHom_zero]
        rfl

/-- **The band next to the idempotents of its colours** is their multiple by the inverse traces. -/
theorem petalIdem_comp_petalBand_self {g : ℕ} {a : Fin g → ℕ} (ha : ∀ j, a j ≤ k)
    (hG : ∀ n ≤ 2 * k, IsUnit (TL.gramMatrix δ n).det) :
    TL.petalIdem δ a ≫ TL.petalBand δ a a =
      (∏ j, (TL.closureTrace (TL.jonesWenzl δ (a j)).asHom)⁻¹) • TL.petalIdem δ a := by
  rw [TL.petalBand, Preadditive.comp_sum,
    Finset.sum_eq_single (fun j => (PlanarMatching.id (a j), PlanarMatching.id (a j)))]
  · rw [Linear.comp_smul, TL.diagram_petalMatching_id, Category.comp_id]
    congr 1
    exact Finset.prod_congr rfl fun j _ => eq_inv_of_mul_eq_one_right
      (TL.closureTrace_jonesWenzl_mul_gramMatrix_inv
        (TL.isJonesWenzl_jonesWenzl_of_le hu (show a j ≤ k + 1 by have := ha j; omega))
        (hG _ (by have := ha j; omega)))
  · intro X _ hX
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hX
    rw [Linear.comp_smul, petalIdem_comp_diagram_eq_zero hu ha X
      ⟨j, not_and_or.1 fun e => hj (Prod.ext e.1 e.2)⟩, smul_zero]
  · exact fun hn => absurd (Finset.mem_univ _) hn

end ConjectureProofs.Semiclassical

end
