/-
Planar diagrams drawn at all banded points of a surface, and the Jones–Wenzl idempotents.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OtherPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripStates
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PictureLift

/-!
# Diagrams drawn at all banded points

A 3-manifold with a tangle that ends at the cables of banded points is continued by a cylinder in
which a planar diagram of the strands is drawn at every point.  This gives linear maps, one for each
choice of diagrams.  Combinations of diagrams that kill the turnbacks, as the Jones–Wenzl
idempotents do, give an operator which does not change the vectors and whose values are orthogonal
to the 3-manifolds with a turnback.

## Main definitions

* `Checks.ColouredGraphs.diagramMap`: the linear map of the diagrams.
* `Checks.ColouredGraphs.weightedMap`: the operator of a combination of diagrams at each point.

## Main results

* `Checks.ColouredGraphs.sum_smul_diagramMap_comp_eq_zero`: relations at one point.
* `Checks.ColouredGraphs.toState_comp_weightedMap`: the vectors do not change.
* `Checks.ColouredGraphs.testEval_eq_zero_of_turnsBackAt`: the values are orthogonal to the
  turnbacks.
-/

noncomputable section

open BordismB CategoryTheory Function Set GilmerMasbaum FurtherNotions.PointAction
open FurtherTheorems.GraphLikeBasis
open Canon (PlanarMatching TLCat)
open Canon.PlanarMatching (capCup loopCount)
open Canon.TL (diagram)
open FurtherTheorems.IntegralForm (reversedTest testValue_reversedTest)
open WRT (BandedPoints PointFilling PointStateSpace)
open WRT.PointFilling (Test testEval testEval_single testValue)

namespace Checks.ColouredGraphs

/-- A sum over families vanishes if the partial sums over one place vanish. -/
theorem sum_prod_smul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ∀ i, α i → ℂ)
    (g : (∀ i, α i) → M) (i : ι) (h : ∀ v, ∑ x, f i x • g (update v i x) = 0) :
    ∑ v, (∏ l, f l (v l)) • g v = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact FurtherTheorems.IntegralForm.sum_prod_mul_eq_zero f (fun v => φ (g v)) i fun v => by
      simpa using congrArg φ (h v)

variable {S : ExtendedSurface} {B : BandedPoints S} {c : Fin B.count → ℕ} {p : ℕ} {A : ℂˣ}
  (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))

/-- A drawing of a planar matching. -/
def drawing {m n : ℕ} (D : PlanarMatching m n) : Set (ℝ × ℝ) := (exists_isDrawing D).choose

/-- It is a drawing. -/
theorem isDrawing_drawing {m n : ℕ} (D : PlanarMatching m n) : IsDrawing D 0 (drawing D) :=
  (exists_isDrawing D).choose_spec

variable (B) in
/-- The drawings at all points make a tangle. -/
theorem exists_drawings (D : ∀ l, PlanarMatching (c l) (c l)) :
    ∃ V, IsDrawnTangle B c c (fun l => drawing (D l)) V :=
  exists_isDrawnTangle B fun l => isDrawing_drawing (D l)

/-- The linear map of the cylinder with the matchings `D l` drawn at the banded points. -/
def diagramMap (D : ∀ l, PlanarMatching (c l) (c l)) :
    RawSpace p A (B.recolour c) →ₗ[ℂ] RawSpace p A (B.recolour c) :=
  drawnMap hp hA (exists_drawings B D).choose_spec

/-- The operator of the combinations `∑ w l x • x` of matchings at the banded points `l`. -/
def weightedMap (w : ∀ l, PlanarMatching (c l) (c l) → ℂ) :
    RawSpace p A (B.recolour c) →ₗ[ℂ] RawSpace p A (B.recolour c) :=
  ∑ D, (∏ l, w l (D l)) • diagramMap hp hA D

/-- The operator is the sum over the diagrams, also after another map. -/
theorem comp_weightedMap {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : RawSpace p A (B.recolour c) →ₗ[ℂ] M) (w : ∀ l, PlanarMatching (c l) (c l) → ℂ) :
    f ∘ₗ weightedMap hp hA w = ∑ D, (∏ l, w l (D l)) • f ∘ₗ diagramMap hp hA D :=
  LinearMap.ext fun v => by simp [weightedMap, LinearMap.sum_apply]

variable {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- All drawings of the matchings have this map. -/
theorem drawnMap_eq_diagramMap {T : Fin B.count → Set (ℝ × ℝ)}
    {V : Set (BordismB.cylinder S.surface).carrier} {D : ∀ l, PlanarMatching (c l) (c l)}
    (hV : IsDrawnTangle B c c T V) (h : ∀ l, IsDrawing (D l) 0 (T l)) :
    drawnMap hp hA hV = diagramMap hp hA D :=
  drawnMap_congr hp hA hδ hδ0 hV _ h fun l => isDrawing_drawing (D l)

/-- The straight strands give the identity. -/
theorem diagramMap_id :
    diagramMap hp hA (fun l => PlanarMatching.id (c l)) =
      (LinearMap.id : RawSpace p A (B.recolour c) →ₗ[ℂ] _) :=
  (drawnMap_eq_diagramMap hp hA hδ hδ0 (isDrawnTangle_strands B c) fun l =>
    isDrawing_strandLines (c l)).symm.trans (drawnMap_strands hp hA B c)

/-- **Relations at one point.**  A relation between products of matchings at the point `i` holds for
the products of the linear maps whose matchings differ at this point only. -/
theorem sum_smul_diagramMap_comp_eq_zero (i : Fin B.count) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    {D D' : ι → ∀ l, PlanarMatching (c l) (c l)} (hD : ∀ j j', ∀ l ≠ i, D j l = D j' l)
    (hD' : ∀ j j', ∀ l ≠ i, D' j l = D' j' l)
    (h : ∑ j ∈ s, a j • diagram δ (D j i) ≫ diagram δ (D' j i) = 0) :
    ∑ j ∈ s, a j • diagramMap hp hA (D j) ∘ₗ diagramMap (B := B) hp hA (D' j) = 0 := by
  have hst := fun j l => (isDrawing_drawing (D j l)).stack (isDrawing_drawing (D' j l))
  choose V hV using fun j => exists_isDrawnTangle B (hst j)
  have hcomp : ∀ j, diagramMap hp hA (D j) ∘ₗ diagramMap hp hA (D' j) = drawnMap hp hA (hV j) :=
    fun j => (throughMap_stack hp hA
      (fun l z hz => tangle_level_mem (isDrawing_drawing (D j l)).isPlanarTangle hz)
      (fun l z hz => tangle_level_mem (isDrawing_drawing (D' j l)).isPlanarTangle hz)
      (exists_drawings B (D j)).choose_spec (exists_drawings B (D' j)).choose_spec (hV j)).symm
  simp only [hcomp]
  have key := sum_smul_drawnMap_eq_zero hp hA i s
    (fun j => a j * δ ^ loopCount (D j i) (D' j i)) hV
    (fun j l z hz => tangle_level_mem (hst j l).isPlanarTangle hz)
    (fun j j' l hl => by rw [hD j j' l hl, hD' j j' l hl]) hδ hδ0 rfl rfl
    (D := fun j => (D j i).comp (D' j i)) (q := fun j => loopCount (D j i) (D' j i))
    (fun j => by simpa using hst j i) (by
      simp only [mul_smul, ← diagram_comp]
      exact h)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) key
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hδ0), mul_one]

/-- A cap with its cup at the point `i` and straight strands at the others. -/
def capCupAt (i : Fin B.count) (r : Fin (c i - 1)) : ∀ l, PlanarMatching (c l) (c l) :=
  update (fun l => PlanarMatching.id (c l)) i (capCup r)

/-- **A cap with its cup makes turnbacks**, and in front of a turnback it is a loop. -/
theorem exists_capCupAt (hodd : Odd p) {i : Fin B.count} {k k' : Fin (c i)} (hk : (k : ℕ) + 1 = k')
    (r : Fin (c i - 1)) (hr : (k : ℕ) = r) :
    (∀ F : PointFilling (B.recolour c), ∃ G : PointFilling (B.recolour c),
      G.TurnsBackAt i k k' ∧ diagramMap hp hA (capCupAt i r) (rawMk p A F) = rawMk p A G) ∧
    ∀ F : PointFilling (B.recolour c), F.TurnsBackAt i k k' →
      ∀ G G' : PointFilling (B.recolour c),
        diagramMap hp hA (capCupAt i r) (rawMk p A G) = rawMk p A G' →
          δ * testValue p A (reversedTest G) F = testValue p A (reversedTest G') F := by
  obtain ⟨T, V, h, hT, hoff, h₁, h₂⟩ := exists_turnbackMap (B := B) hp hA hk hδ hδ0 hodd
  have e : drawnMap hp hA h = diagramMap hp hA (capCupAt i r) :=
    drawnMap_eq_diagramMap hp hA hδ hδ0 h fun l => by
      rcases eq_or_ne l i with rfl | hl
      · have e : (⟨k, by omega⟩ : Fin (c l - 1)) = r := Fin.ext hr
        rw [capCupAt, update_self, ← e]
        exact hT
      · rw [capCupAt, update_of_ne hl, hoff l hl]
        exact isDrawing_strandLines (c l)
  exact e ▸ ⟨h₁, h₂⟩

/-- Diagrams which are not all straight absorb a cap with its cup at some point. -/
theorem exists_capCupAt_comp_eq {D : ∀ l, PlanarMatching (c l) (c l)}
    (hD : D ≠ fun l => PlanarMatching.id (c l)) :
    ∃ (i : Fin B.count) (k k' : Fin (c i)) (r : Fin (c i - 1)), (k : ℕ) + 1 = k' ∧ (k : ℕ) = r ∧
      diagramMap hp hA (capCupAt i r) ∘ₗ diagramMap hp hA D = δ • diagramMap hp hA D := by
  obtain ⟨i, hi⟩ := ne_iff.1 hD
  obtain ⟨k, k', hk, hkD⟩ := PlanarMatching.exists_adjacent_of_ne_id (D i) hi
  let r : Fin (c i - 1) := ⟨k, by omega⟩
  have h := sum_smul_diagramMap_comp_eq_zero (B := B) hp hA hδ hδ0 i Finset.univ
    (fun j => bif j then 1 else -δ)
    (D := fun j => bif j then capCupAt i r else fun l => PlanarMatching.id (c l)) (D' := fun _ => D)
    (by
      have : ∀ l ≠ i, capCupAt i r l = PlanarMatching.id (c l) := fun l hl => update_of_ne hl ..
      rintro (_ | _) (_ | _) l hl
      exacts [rfl, (this l hl).symm, this l hl, rfl]) (fun _ _ _ _ => rfl) (by
      simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, capCupAt, update_self]
      rw [capCup_comp (D i) fun _ => hkD.trans (congrArg _ (Fin.ext hk)), diagram_id,
        Category.id_comp, neg_smul, add_neg_cancel])
  simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, neg_smul, add_neg_eq_zero] at h
  rw [diagramMap_id hp hA hδ hδ0, LinearMap.id_comp] at h
  exact ⟨i, k, k', r, hk.symm, rfl, h⟩

/-- Diagrams which are not all straight give the vector zero. -/
theorem toState_comp_diagramMap (hodd : Odd p) {D : ∀ l, PlanarMatching (c l) (c l)}
    (hD : D ≠ fun l => PlanarMatching.id (c l)) :
    toState p A (B.recolour c) ∘ₗ diagramMap hp hA D = 0 := by
  obtain ⟨i, k, k', r, hk, hr, h⟩ := exists_capCupAt_comp_eq (B := B) hp hA hδ hδ0 hD
  have hU : toState p A (B.recolour c) ∘ₗ diagramMap hp hA (capCupAt i r) = 0 :=
    raw_hom_ext fun F => by
      obtain ⟨G, ⟨ε, hε, hG⟩, h⟩ := (exists_capCupAt (B := B) hp hA hδ hδ0 hodd hk r hr).1 F
      rw [LinearMap.comp_apply, h]
      exact PointStateSpace.mk_eq_zero_of_hasTurnback ⟨i, k, k', ε, hk, hε, hG⟩
  have h' := congrArg (toState p A (B.recolour c) ∘ₗ ·) h
  simp only [← LinearMap.comp_assoc, hU, LinearMap.zero_comp, LinearMap.comp_smul] at h'
  exact (smul_eq_zero_iff_right hδ0).1 h'.symm

variable {w : ∀ l, PlanarMatching (c l) (c l) → ℂ}

/-- **The vectors do not change** if the straight strands have the coefficient one. -/
theorem toState_comp_weightedMap (hodd : Odd p) (hw : ∀ l, w l (PlanarMatching.id (c l)) = 1) :
    toState p A (B.recolour c) ∘ₗ weightedMap hp hA w = toState p A (B.recolour c) := by
  rw [comp_weightedMap]
  refine (Finset.sum_eq_single (fun l => PlanarMatching.id (c l)) (fun D _ hD => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rw [toState_comp_diagramMap hp hA hδ hδ0 hodd hD, smul_zero]
  · rw [diagramMap_id hp hA hδ hδ0, Finset.prod_eq_one fun l _ => hw l, one_smul,
      LinearMap.comp_id]

/-- A cap with its cup kills the operator if it kills the combination at its point. -/
theorem diagramMap_capCupAt_comp_weightedMap {i : Fin B.count} {r : Fin (c i - 1)}
    (hw : ∑ x, w i x • diagram δ (capCup r) ≫ diagram δ x = 0) :
    diagramMap hp hA (capCupAt i r) ∘ₗ weightedMap (B := B) hp hA w = 0 := by
  rw [comp_weightedMap]
  refine sum_prod_smul_eq_zero w (fun D => diagramMap hp hA (capCupAt i r) ∘ₗ diagramMap hp hA D) i
    fun D => sum_smul_diagramMap_comp_eq_zero hp hA hδ hδ0 i Finset.univ (w i)
      (D := fun _ => capCupAt i r) (D' := fun x => update D i x) (fun _ _ _ _ => rfl)
      (fun x y l hl => by rw [update_of_ne hl, update_of_ne hl]) ?_
  simpa only [capCupAt, update_self] using hw

/-- **The values are orthogonal to the turnbacks** if the combinations kill the turnbacks. -/
theorem testEval_eq_zero_of_turnsBackAt (hodd : Odd p)
    (hw : ∀ i (r : Fin (c i - 1)), ∑ x, w i x • diagram δ (capCup r) ≫ diagram δ x = 0)
    {T : PointFilling (B.recolour c)} {i : Fin B.count} {k k' : Fin (c i)} (hk : (k : ℕ) + 1 = k')
    (hT : T.TurnsBackAt i k k') {x : PointFilling (B.recolour c) →₀ ℂ}
    {y : RawSpace p A (B.recolour c)} (hx : toRaw p A _ x = weightedMap hp hA w y) :
    testEval p A (reversedTest T) x = 0 := by
  let r : Fin (c i - 1) := ⟨k, by omega⟩
  obtain ⟨h₁, h₂⟩ := exists_capCupAt (B := B) hp hA hδ hδ0 hodd hk r rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : RawSpace p A (B.recolour c) →ₗ[ℂ] ℂ,
      ∀ b, φ (toRaw p A _ b) = testEval p A (reversedTest T) b :=
    ⟨(WRT.pointKernel p A _).liftQ (testEval p A (reversedTest T)) fun b hb =>
      (toRaw_eq_zero_iff hp hA).1 ((Submodule.Quotient.mk_eq_zero _).2 hb) _, fun b => rfl⟩
  have hφ' : ∀ G, φ (rawMk p A G) = testValue p A (reversedTest T) G := fun G =>
    (hφ _).trans ((testEval_single _ _ _).trans (one_mul _))
  have hc : starRingEnd ℂ δ = δ := by
    have hc := FurtherTheorems.IntegralForm.conj_coe_eq_inv (by omega) hA
    have hc' : starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = A := by rw [← hc, Complex.conj_conj]
    rw [hδ, map_sub, map_neg, map_pow, map_pow, hc, hc']
    ring
  have hU : φ ∘ₗ diagramMap hp hA (capCupAt i r) = δ • φ := raw_hom_ext fun G => by
    obtain ⟨G', -, hG'⟩ := h₁ G
    have h := congrArg (starRingEnd ℂ) (h₂ T hT G G' hG')
    rw [map_mul, hc, ← testValue_reversedTest hodd hp hA, ← testValue_reversedTest hodd hp hA] at h
    rw [LinearMap.comp_apply, hG', hφ', LinearMap.smul_apply, hφ', smul_eq_mul, h]
  have h := LinearMap.congr_fun hU (weightedMap hp hA w y)
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (diagramMap hp hA _),
    diagramMap_capCupAt_comp_weightedMap hp hA hδ hδ0 (hw i r), LinearMap.zero_apply, map_zero,
    LinearMap.smul_apply, eq_comm, smul_eq_zero_iff_right hδ0, ← hx, hφ] at h
  exact h

end Checks.ColouredGraphs
