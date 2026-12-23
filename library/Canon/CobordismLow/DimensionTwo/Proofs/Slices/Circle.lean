import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Elbow
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The coloured circle cut into two elbows

The circle of radius one in a plane whose second coordinate is the time is a curve over the
intervals `[-3, -2]`, `[-1/2, 1/2]`, `[2, 3]`, framed anticlockwise, and may have any colours.
The middle interval cuts it into two elbows, each missing a pole; the stereographic projection
from that pole is a real coordinate on the elbow, so each elbow is a curve with real colours
read along a map of colours, as `colourHomotopy` needs.

## Main definitions

* `CobordismLow.Slices.circleCurve`: the circle as a family of curves with one cut.
* `CobordismLow.Slices.circleColoured g`: the circle with the colours `g`.
* `CobordismLow.Slices.elbowLine`: an elbow with its stereographic coordinate as colour.

## Main results

* `CobordismLow.Slices.isBordismFamily_circlePart`.
* `CobordismLow.Slices.reindex_circleColoured`: the two
  short edges are the elbows.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open scoped ContDiff

noncomputable section

namespace CobordismLow.Slices

variable {l : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory} {Y : Type} [TopologicalSpace Y]

/-- The intervals `[-3, -2]`, `[-1/2, 1/2]`, `[2, 3]`. -/
def circleGrid (l : ℕ) : IntervalGrid (fun _ : Fin 1 ↦ 2) l := fun _ ↦
  { lo := fun j _ ↦ 5 / 2 * (j : ℝ) - 3
    hi := fun j _ ↦ 5 / 2 * (j : ℝ) - 2
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun j _ ↦ by linarith
    monotone_lo := fun _ i j h ↦ by
      have : (i : ℝ) ≤ (j : ℝ) := mod_cast h
      dsimp only
      linarith
    monotone_hi := fun _ i j h ↦ by
      have : (i : ℝ) ≤ (j : ℝ) := mod_cast h
      dsimp only
      linarith }

/-- The unit circle in the plane of the first coordinate and the time. -/
def circlePart (l : ℕ) : Set (Point 1 l) :=
  {p | (∀ j, 1 ≤ j → p.1.1 j = 0) ∧ p.1.1 0 ^ 2 + p.1.2 0 ^ 2 = 1}

/-- The circle of radius one in the plane. -/
abbrev UnitCircle : Type := {z : ℝ × ℝ // z.1 ^ 2 + z.2 ^ 2 = 1}

/-- A point of the circle lies in the square. -/
theorem abs_le_one_of_mem_circlePart {p : Point 1 l} (hp : p ∈ circlePart l) :
    |p.1.1 0| ≤ 1 ∧ |p.1.2 0| ≤ 1 :=
  ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.2, sq_nonneg (p.1.2 0)]),
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.2, sq_nonneg (p.1.1 0)])⟩

/-- The circle is compact. -/
theorem isCompact_circlePart (l : ℕ) : IsCompact (circlePart l) := by
  let ι : (ℝ × ℝ) × TopologicalSimplex l → Point 1 l := fun q ↦
    ((Pi.single 0 q.1.1, fun _ ↦ q.1.2), q.2)
  have hι : Continuous ι := by
    refine ((Continuous.prodMk ?_ ?_).prodMk continuous_snd)
    · exact (continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp (continuous_fst.comp continuous_fst)
    · exact continuous_pi fun _ ↦ continuous_snd.comp continuous_fst
  refine (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ).prod isCompact_univ |>.image hι).of_isClosed_subset ?_ fun p hp ↦ ?_
  · have h : circlePart l = (⋂ (j : ℕ) (_ : 1 ≤ j), (fun p : Point 1 l ↦ p.1.1 j) ⁻¹' {0}) ∩
        (fun p : Point 1 l ↦ p.1.1 0 ^ 2 + p.1.2 0 ^ 2) ⁻¹' {1} := by
      ext p
      simp [circlePart]
    rw [h]
    exact (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (by fun_prop)).inter (isClosed_singleton.preimage (by fun_prop))
  · obtain ⟨hx, ht⟩ := abs_le_one_of_mem_circlePart hp
    refine ⟨((p.1.1 0, p.1.2 0), p.2), ⟨⟨abs_le.1 hx, abs_le.1 ht⟩, trivial⟩, ?_⟩
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)) rfl
    · rcases j with _ | j
      · exact Pi.single_eq_same (M := fun _ : ℕ ↦ ℝ) 0 _
      · exact (Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) j.succ_ne_zero (p.1.1 0)).trans
          (hp.1 _ (Nat.le_add_left 1 j)).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl

/-- The anticlockwise unit tangent. -/
def circleTangent (p : Point 1 l) : Ambient 1 :=
  (Pi.single 0 (-p.1.2 0), fun _ ↦ p.1.1 0)

/-- The circle is a fibrewise submanifold, and its tangent is tangent. -/
theorem exists_chart_circlePart (l : ℕ) :
    IsFibrewiseSubmanifold 1 (inclPoint 1 ⁻¹' circlePart l) ∧
      ∀ p ∈ circlePart l, circleTangent p ∈ verticalTangent (circlePart l) p := by
  let Ψ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l → ℝ :=
    fun q ↦ q.1.1 0 ^ 2 + q.1.2 0 ^ 2 - 1
  let S : Set (ℝ × TopologicalSimplex l) := {q | q.1 = 0}
  have hS : IsFibrewiseSubmanifold 0 S := fun q hq ↦
    ⟨OpenPartialHomeomorph.refl _, ⊥, trivial, finrank_bot ℝ ℝ, fun _ _ ↦ rfl,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      fun x _ ↦ (Submodule.mem_bot ℝ).symm⟩
  have hd : ∀ q v, fibreDeriv Ψ q v = 2 * q.1.1 0 * v.1 0 + 2 * q.1.2 0 * v.2 0 := fun q v ↦ by
    let A : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
    let B : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
    have h := (((A.hasFDerivAt (x := q.1)).pow 2).add ((B.hasFDerivAt (x := q.1)).pow 2)).sub_const
      (1 : ℝ)
    have e : fibreDeriv Ψ q = _ := h.fderiv
    rw [e]
    simp [A, B, mul_assoc]
  have hset : inclPoint 1 ⁻¹' circlePart l = univ ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' S := by
    ext q
    simp only [circlePart, inclPoint, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_univ,
      true_and, Ψ, S, sub_eq_zero]
    exact ⟨fun h ↦ by simpa using h.2, fun h ↦
      ⟨fun j hj ↦ dif_neg (by omega), by simpa using h⟩⟩
  obtain ⟨hsub, htan⟩ := hS.preimage_transverse (d' := 1) (Ψ := Ψ) continuous_id isOpen_univ
    (IsSmoothAlongFibres.of_contDiff (g := fun v : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      v.1 0 ^ 2 + v.2 0 ^ 2 - 1) (by fun_prop))
    (by simp) fun q _ hq ↦ by
      refine eq_top_iff.2 fun w _ ↦ Submodule.mem_sup_left ⟨(w / 2) • q.1, ?_⟩
      have hq' : q.1.1 0 ^ 2 + q.1.2 0 ^ 2 - 1 = 0 := hq
      show fibreDeriv Ψ q ((w / 2) • q.1) = w
      rw [hd]
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      linear_combination w * hq'
  refine ⟨hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint hp.1
  rw [verticalTangent_inclPoint fun p hp ↦ hp.1]
  refine ⟨(fun _ ↦ -q.1.2 0, fun _ ↦ q.1.1 0), ?_, ?_⟩
  · show _ ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint 1 ⁻¹' circlePart l} q.1)
    rw [hset, htan q (hset ▸ hp)]
    show fibreDeriv Ψ q _ ∈ Submodule.span ℝ _
    have : fibreDeriv Ψ q ((fun _ ↦ -q.1.2 0), fun _ ↦ q.1.1 0) = 0 := by
      rw [hd]
      ring
    rw [this]
    exact Submodule.zero_mem _
  · refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · rcases j with _ | j <;> simp [inclLinear, circleTangent, inclPoint]
    · simp [inclLinear, circleTangent, inclPoint]

/-- The circle is a bordism over its intervals. -/
theorem isBordismFamily_circlePart (l : ℕ) : IsBordismFamily (circleGrid l) (circlePart l) where
  mem_box p hp i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨-, ht⟩ := abs_le_one_of_mem_circlePart hp
    rw [abs_le] at ht
    constructor <;> simp [circleGrid, timeParam] <;> linarith
  exists_chart := ⟨1, fun _ hp ↦ hp.1, (exists_chart_circlePart l).1⟩
  isClosed p hp _ := (isCompact_circlePart l).isClosed.closure_subset hp
  proper K hK _ := (isCompact_circlePart l).inter_right (hK.isClosed.preimage continuous_timeParam)
  bounded := Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
    ((((isCompact_circlePart l).image (continuous_fst.comp continuous_fst)).image
      (continuous_apply j)).isBounded)
  submersive p hp i j hj := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨hx, ht⟩ := abs_le_one_of_mem_circlePart hp
    rw [abs_le] at hx ht
    have hne : p.1.1 0 ≠ 0 := fun h0 ↦ by
      have h1 := hp.2
      rw [h0] at h1
      obtain ⟨h₁, h₂⟩ : 5 / 2 * (j : ℝ) - 3 ≤ p.1.2 0 ∧ p.1.2 0 ≤ 5 / 2 * (j : ℝ) - 2 := hj
      fin_cases j <;> norm_num at h₁ h₂ <;> nlinarith
    intro w
    refine ⟨(w 0 / p.1.1 0) • circleTangent p,
      Submodule.smul_mem _ _ ((exists_chart_circlePart l).2 p hp), fun k _ ↦ ?_⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [circleTangent, hne]

/-- The circle as a family of curves with one cut. -/
def circleCurve (l : ℕ) : BordismFamily 1 1 (fun _ ↦ 2) l where
  intervals := circleGrid l
  part _ := circlePart l
  isBordismFamily _ := isBordismFamily_circlePart l
  disjoint x y h := absurd (Subsingleton.elim x y) h

/-- A point of a reindexed circle lies on the circle. -/
theorem mem_circlePart_of_mem_reindex {k : Fin 1 → ℕ} {g : ∀ i, Fin (k i + 1) →o Fin (2 + 1)}
    {φ : Fin 1 → Option (Fin 1)} {f : a ⟶ b} {p : Point 1 a.len}
    (hp : p ∈ ((circleCurve b.len).reindex φ g f).total) :
    p ∈ circlePart a.len := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨-, γ, -, h⟩ := hβ
  exact h

/-- Curves on the circle with colours given at each point. -/
def onCircle {σ : BordismFamily 1 1 k a.len} (hσ : ∀ p ∈ σ.total, p ∈ circlePart a.len)
    (hW : ∀ p ∈ σ.total, circleTangent p ∈ verticalTangent σ.total p)
    (c : C(σ.total, Y)) : TangentField (colouredFrameType Y) σ.total where
  value p := (fun _ ↦ circleTangent p.1, c p)
  continuous_value := by
    refine (continuous_pi fun _ ↦ Continuous.prodMk ?_ ?_).prodMk c.continuous
    · exact (continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp (((continuous_apply 0).comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).neg)
    · exact continuous_pi fun _ ↦ (continuous_apply 0).comp
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  isAdmissible p := by
    refine ⟨⟨linearIndependent_unique_iff.2 fun h0 ↦ ?_, fun _ ↦ hW _ p.2⟩, trivial⟩
    have h : p.1.1.1 0 ^ 2 + p.1.1.2 0 ^ 2 = 1 := (hσ _ p.2).2
    have h₁ : -p.1.1.2 0 = 0 := by
      simpa [circleTangent] using congrFun (congrArg Prod.fst h0) 0
    have h₂ : p.1.1.1 0 = 0 := congrFun (congrArg Prod.snd h0) 0
    rw [neg_eq_zero] at h₁
    rw [h₁, h₂] at h
    norm_num at h

/-- The circle's tangent is tangent to it. -/
theorem circleTangent_mem {p : Point 1 l} (hp : p ∈ (circleCurve l).total) :
    circleTangent p ∈ verticalTangent (circleCurve l).total p := by
  have h : (circleCurve l).total = circlePart l := iUnion_const _
  rw [h] at hp ⊢
  exact (exists_chart_circlePart l).2 p hp

/-- The circle with the colours `g`. -/
def circleColoured (g : C(TopologicalSimplex a.len × UnitCircle, Y)) :
    StructuredFamily (fieldStructure (colouredFrameType Y)) 1 (fun _ ↦ 2) a :=
  ⟨circleCurve a.len, onCircle (fun _ hp ↦ (iUnion_const _).le hp)
    (fun _ hp ↦ circleTangent_mem hp)
    ⟨fun p ↦ g (p.1.2, ⟨(p.1.1.1 0, p.1.1.2 0), ((iUnion_const _).le p.2).2⟩),
      g.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (by fun_prop) _))⟩⟩

/-- The indices of a short edge. -/
def shortEdge (j : Fin 2) : Fin (1 + 1) →o Fin (2 + 1) :=
  ⟨fun i ↦ ⟨j + i, by omega⟩, fun i i' h ↦ Fin.mk_le_mk.2 (by exact Nat.add_le_add_left h _)⟩

/-- The sign of the pole missed by an elbow. -/
def poleSign (j : Fin 2) : ℝ := ![1, -1] j

/-- An elbow does not meet its pole. -/
theorem poleSign_mul_ne_one {j : Fin 2} {p : Point 1 a.len}
    (hp : p ∈ ((circleCurve a.len).reindex some (fun _ ↦ shortEdge j) (𝟙 a)).total) :
    1 - poleSign j * p.1.2 0 ≠ 0 := by
  have hbox := ((circleCurve a.len).reindex some (fun _ ↦ shortEdge j) (𝟙 a)).isBordismFamily_total
    |>.mem_box p hp 0
  obtain ⟨h₁, h₂⟩ := hbox
  change 5 / 2 * ((shortEdge j 0 : Fin 3) : ℝ) - 3 < p.1.2 0 at h₁
  change p.1.2 0 < 5 / 2 * ((shortEdge j 1 : Fin 3) : ℝ) - 2 at h₂
  rw [show ((shortEdge j 0 : Fin 3) : ℕ) = j + 0 from rfl] at h₁
  rw [show ((shortEdge j 1 : Fin 3) : ℕ) = j + 1 from rfl] at h₂
  fin_cases j
  · norm_num at h₂
    norm_num [poleSign]
    linarith
  · norm_num at h₁
    norm_num [poleSign]
    linarith

/-- An elbow coloured by its parameter and the stereographic projection from its pole. -/
def elbowLine (a : SimplexCategory) (j : Fin 2) :
    StructuredFamily (fieldStructure (colouredFrameType (TopologicalSimplex a.len × ℝ))) 1
      (fun _ ↦ 1) a :=
  ⟨(circleCurve a.len).reindex some (fun _ ↦ shortEdge j) (𝟙 a),
    onCircle (fun _ hp ↦ mem_circlePart_of_mem_reindex hp)
      (fun p hp ↦ by
        rw [((circleCurve a.len).isOpenPullback_reindex some (fun _ ↦ shortEdge j) (𝟙 a)
          ).verticalTangent_eq hp]
        have h := circleTangent_mem ((((circleCurve a.len).isOpenPullback_reindex some
          (fun _ ↦ shortEdge j) (𝟙 a)).toBase ⟨p, hp⟩).2)
        exact h)
      ⟨fun p ↦ (p.1.2, p.1.1.1 0 / (1 - poleSign j * p.1.1.2 0)),
        (continuous_snd.comp continuous_subtype_val).prodMk
          ((by fun_prop : Continuous fun p : ((circleCurve a.len).reindex some
            (fun _ ↦ shortEdge j) (𝟙 a)).total ↦ p.1.1.1 0).div (by fun_prop)
              fun p ↦ poleSign_mul_ne_one p.2)⟩⟩

/-- The inverse of the stereographic projection from a pole. -/
def circlePoint (j : Fin 2) : C(ℝ, UnitCircle) :=
  ⟨fun r ↦ ⟨(2 * r / (r ^ 2 + 1), poleSign j * ((r ^ 2 - 1) / (r ^ 2 + 1))), by
      have he : poleSign j ^ 2 = 1 := by fin_cases j <;> simp [poleSign]
      have : r ^ 2 + 1 ≠ 0 := by positivity
      rw [mul_pow, he]
      field_simp
      ring⟩,
    ((Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity).prodMk
      (continuous_const.mul
        (Continuous.div (by fun_prop) (by fun_prop) fun r ↦ by positivity))).subtype_mk _⟩

/-- The inverse of the stereographic projection misses its pole. -/
theorem circlePoint_snd_ne (j : Fin 2) (r : ℝ) : (circlePoint j r).1.2 ≠ poleSign j := by
  have h : r ^ 2 + 1 ≠ 0 := by positivity
  intro e
  change poleSign j * ((r ^ 2 - 1) / (r ^ 2 + 1)) = poleSign j at e
  have he : poleSign j ≠ 0 := by fin_cases j <;> simp [poleSign]
  rw [mul_right_eq_self₀, div_eq_one_iff_eq h] at e
  exact e.elim (fun e ↦ by linarith) he

/-- The stereographic projection is inverted by `circlePoint`. -/
theorem circlePoint_div {j : Fin 2} {x t : ℝ} (h : x ^ 2 + t ^ 2 = 1)
    (hne : 1 - poleSign j * t ≠ 0) : circlePoint j (x / (1 - poleSign j * t)) = ⟨(x, t), h⟩ := by
  have he : poleSign j ^ 2 = 1 := by fin_cases j <;> simp [poleSign]
  set e := poleSign j with he'
  have hs : (x / (1 - e * t)) ^ 2 + 1 = 2 / (1 - e * t) := by
    field_simp
    linear_combination h + t ^ 2 * he
  have h0 : (x / (1 - e * t)) ^ 2 - 1 = 2 / (1 - e * t) - 2 := by linarith
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show 2 * (x / (1 - e * t)) / ((x / (1 - e * t)) ^ 2 + 1) = x
    rw [hs]
    field_simp
  · show e * (((x / (1 - e * t)) ^ 2 - 1) / ((x / (1 - e * t)) ^ 2 + 1)) = t
    rw [hs, h0]
    field_simp
    linear_combination t * he

/-- Reading the line of an elbow as colours of the circle. -/
def elbowColour (g : C(TopologicalSimplex a.len × UnitCircle, Y)) (j : Fin 2) :
    C(TopologicalSimplex a.len × ℝ, Y) :=
  g.comp ((ContinuousMap.id _).prodMap (circlePoint j))

/-- **The short edges of a coloured circle are the elbows with real colours read along maps.** -/
theorem reindex_circleColoured (g : C(TopologicalSimplex a.len × UnitCircle, Y)) (j : Fin 2) :
    (circleColoured g).reindex some (fun _ ↦ shortEdge j) (𝟙 a) =
      Opens.mapValue (D := colouredFrameType (TopologicalSimplex a.len × ℝ))
        (E := colouredFrameType Y)
        ⟨fun v ↦ (v.1, elbowColour g j v.2),
          continuous_fst.prodMk ((elbowColour g j).continuous.comp continuous_snd)⟩
        (elbowLine a j)
        (fun p ↦ ⟨(((elbowLine a j).str : TangentField
          (colouredFrameType (TopologicalSimplex a.len × ℝ)) _).isAdmissible p).1, trivial⟩) := by
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  have hc : p ∈ circlePart a.len := mem_circlePart_of_mem_reindex hp'
  show ((fun _ ↦ circleTangent (p.1, TopologicalSimplex.map (𝟙 a) p.2)),
      g (TopologicalSimplex.map (𝟙 a) p.2, ⟨(p.1.1 0, p.1.2 0), hc.2⟩)) =
    ((fun _ ↦ circleTangent p),
      g (p.2, circlePoint j (p.1.1 0 / (1 - poleSign j * p.1.2 0))))
  rw [circlePoint_div hc.2 (poleSign_mul_ne_one hp'), TopologicalSimplex.map_id]
  rfl

end CobordismLow.Slices
