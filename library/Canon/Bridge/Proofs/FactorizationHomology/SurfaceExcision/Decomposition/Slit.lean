/-
Planes slit along a line and discs with round holes on a line are built by collar-gluings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Glue
import Canon.Lemmas.Surface.DiscBoundaryArcs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Slit planes

A plane from which finitely many closed intervals of the first axis, possibly points, are
removed is cut along what is left of the axis into two half-planes; the collar is a finite
disjoint union of strips. An open disc with round holes and punctures centred on the real axis
is homeomorphic to such a plane, by rescaling the vertical segments.

## Main results

* `FactorizationHomology.IsCollarBuilt.of_convex`
* `FactorizationHomology.IsCollarBuilt.slitPlane`
* `FactorizationHomology.IsCollarBuilt.holedDisc`
-/

universe u

open Set TopologicalSpace Metric

noncomputable section

namespace FactorizationHomology

/-- An open subset of the line is a curve without end points. -/
theorem isManifoldWithCorners_one_of_isOpen {G : Set ℝ} (hG : IsOpen G) :
    IsManifoldWithCorners 1 G := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  have : Nonempty G := ⟨x⟩
  let L : ℝ ≃ₜ (Fin 0 → NNReal) × (Fin 1 → ℝ) :=
    { toFun := fun t => (fun i => i.elim0, fun _ => t)
      invFun := fun p => p.2 0
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (funext fun i => i.elim0)
        (funext fun i => congrArg p.2 (Subsingleton.elim 0 i))
      continuous_toFun := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
      continuous_invFun := (continuous_apply 0).comp continuous_snd }
  exact ⟨0, 1, (hG.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
    L.toOpenPartialHomeomorph, rfl, by simp⟩

namespace IsCollarBuilt

variable {s : Bool}

/-- A convex subset of a real normed space, empty or not, is built by collar-gluings. -/
theorem of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) : IsCollarBuilt.{u} s C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact of_partition (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (eq_univ_of_forall fun x => x.2.elim) fun i => i.elim0
  · have := hC.contractibleSpace hne
    exact of_contractible

section Slit

variable {ι : Type*} [Finite ι] (a b : ι → ℝ)

/-- The part of the line off the intervals `[a i, b i]`. -/
def gaps : Set ℝ := {x | ∀ i, x < a i ∨ b i < x}

theorem isOpen_gaps : IsOpen (gaps a b) := by
  have : gaps a b = ⋂ i, (Iio (a i) ∪ Ioi (b i)) := by
    ext x
    simp [gaps]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Iio.union isOpen_Ioi

/-- The products of the gaps with the line are built by collar-gluings. -/
theorem gaps_prod (hab : ∀ i, a i ≤ b i) : IsCollarBuilt.{u} s (gaps a b × ℝ) := by
  let W : (ι → Bool) → Set (ℝ × ℝ) := fun σ =>
    ⋂ i, (fun p : ℝ × ℝ => p.1) ⁻¹' (if σ i then Iio (a i) else Ioi (b i))
  have hW : ∀ σ, Convex ℝ (W σ) := fun σ => convex_iInter fun i => by
    cases σ i
    · simpa using (convex_Ioi (b i)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    · simpa using (convex_Iio (a i)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hWo : ∀ σ, IsOpen (W σ) := fun σ => isOpen_iInter_of_finite fun i => by
    cases σ i
    · exact isOpen_Ioi.preimage continuous_fst
    · exact isOpen_Iio.preimage continuous_fst
  have hWg : ∀ σ, W σ ⊆ {p | p.1 ∈ gaps a b} := fun σ p hp i => by
    have h := mem_iInter.1 hp i
    cases hσ : σ i with
    | false => exact Or.inr (by simpa [hσ] using h)
    | true => exact Or.inl (by simpa [hσ] using h)
  let emb : gaps a b × ℝ → ℝ × ℝ := fun p => (p.1.1, p.2)
  have hemb : Continuous emb := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine of_partition (fun σ => emb ⁻¹' W σ) (fun σ => (hWo σ).preimage hemb) ?_ ?_ fun σ => ?_
  · intro σ τ hne
    refine Set.disjoint_left.2 fun p h₁ h₂ => hne (funext fun i => ?_)
    have e₁ := mem_iInter.1 h₁ i
    have e₂ := mem_iInter.1 h₂ i
    cases hσ : σ i <;> cases hτ : τ i <;> simp_all [emb] <;> linarith [hab i]
  · refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨fun i => decide (p.1.1 < a i),
      mem_iInter.2 fun i => ?_⟩
    rcases p.1.2 i with h | h
    · simp [emb, h]
    · have : ¬ p.1.1 < a i := fun h' => by linarith [hab i]
      simp [emb, this, h]
  refine (of_convex (hW σ)).congr
    { toFun := fun q => ⟨(⟨q.1.1, hWg σ q.2⟩, q.1.2), q.2⟩
      invFun := fun q => ⟨emb q.1, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The plane slit along the intervals `[a i, b i]` of the first axis. -/
def slitSet : Set (ℝ × ℝ) := {p | p.2 ≠ 0 ∨ p.1 ∈ gaps a b}

/-- A plane slit along finitely many intervals of an axis is built by collar-gluings. -/
theorem slitPlane (hab : ∀ i, a i ≤ b i) : IsCollarBuilt.{u} s (slitSet a b) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : slitSet a b = univ := eq_univ_of_forall fun p => Or.inr fun i => hι.elim i
    rw [this]
    exact of_convex convex_univ
  let E := (gaps a b)ᶜ
  have hE : E.Nonempty := ⟨a i₀, fun h => (h i₀).elim (lt_irrefl _) (hab i₀).not_gt⟩
  let d : ℝ → ℝ := fun x => infDist x E
  have hd : Continuous d := continuous_infDist_pt E
  have hpos : ∀ x, x ∈ gaps a b ↔ 0 < d x := fun x => by
    rw [← (isOpen_gaps a b).isClosed_compl.notMem_iff_infDist_pos hE]
    exact ⟨fun h h' => h' h, fun h => not_not.1 h⟩
  have hd0 : ∀ x, 0 ≤ d x := fun x => infDist_nonneg
  have hm : ∀ p : slitSet a b, 0 < max |p.1.2| (d p.1.1) := fun p =>
    p.2.elim (fun h => lt_max_of_lt_left (abs_pos.2 h))
      fun h => lt_max_of_lt_right ((hpos _).1 h)
  let f : C(slitSet a b, ℝ) := ⟨fun p => p.1.2 / max |p.1.2| (d p.1.1),
    Continuous.div (by fun_prop) (by fun_prop) fun p => (hm p).ne'⟩
  have hf : ∀ p, f p ∈ Icc (-1 : ℝ) 1 := fun p => by
    have h := le_max_left |p.1.2| (d p.1.1)
    have h' := abs_le.1 h
    refine ⟨?_, (div_le_one (hm p)).2 h'.2⟩
    rw [show f p = p.1.2 / max |p.1.2| (d p.1.1) from rfl, le_div_iff₀ (hm p), neg_one_mul]
    exact h'.1
  have hiff : ∀ p : slitSet a b, f p ∈ Ioo (-1 : ℝ) 1 ↔ |p.1.2| < d p.1.1 := fun p => by
    change p.1.2 / max |p.1.2| (d p.1.1) ∈ Ioo (-1 : ℝ) 1 ↔ _
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos (hm p), div_lt_one (hm p), lt_max_iff]
    exact or_iff_right (lt_irrefl _)
  have hmax : ∀ p : slitSet a b, |p.1.2| < d p.1.1 → f p = p.1.2 / d p.1.1 := fun p h => by
    change p.1.2 / _ = _
    rw [max_eq_right h.le]
  have hin : ∀ q : {p : slitSet a b // f p ∈ Ioo (-1 : ℝ) 1},
      q.1.1.2 / d q.1.1.1 ∈ Ioo (-1 : ℝ) 1 := fun q => by
    rw [← hmax _ ((hiff _).1 q.2)]
    exact q.2
  let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  have hlt : ∀ q : gaps a b × ℝ, |d q.1.1 * (ψ q.2 : ℝ)| < d q.1.1 := fun q => by
    have h := (hpos q.1.1).1 q.1.2
    rw [abs_mul, abs_of_pos h]
    exact mul_lt_of_lt_one_right h (abs_lt.2 ⟨(ψ q.2).2.1, (ψ q.2).2.2⟩)
  have hmem : ∀ q : gaps a b × ℝ, ((q.1.1, d q.1.1 * (ψ q.2 : ℝ)) : ℝ × ℝ) ∈ slitSet a b :=
    fun q => Or.inr q.1.2
  have hcol : ∀ q : gaps a b × ℝ, f ⟨_, hmem q⟩ ∈ Ioo (-1 : ℝ) 1 := fun q => (hiff _).2 (hlt q)
  have hgap : ∀ q : {p : slitSet a b // f p ∈ Ioo (-1 : ℝ) 1}, q.1.1.1 ∈ gaps a b := fun q =>
    (hpos _).2 ((abs_nonneg _).trans_lt ((hiff _).1 q.2))
  have hψc : Continuous fun t => (ψ t : ℝ) :=
    continuous_subtype_val.comp ψ.toHomeomorph.continuous
  let g : {p : slitSet a b // f p ∈ Ioo (-1 : ℝ) 1} ≃ₜ gaps a b × ℝ :=
    { toFun := fun q => (⟨q.1.1.1, hgap q⟩, ψ.symm ⟨_, hin q⟩)
      invFun := fun q => ⟨⟨_, hmem q⟩, hcol q⟩
      left_inv := fun q => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        change d q.1.1.1 * (ψ (ψ.symm _) : ℝ) = q.1.1.2
        rw [ψ.apply_symm_apply]
        exact mul_div_cancel₀ _ ((hpos _).1 (hgap q)).ne'
      right_inv := fun q => by
        refine Prod.ext (Subtype.ext rfl) ?_
        rw [ψ.symm_apply_eq]
        exact Subtype.ext (mul_div_cancel_left₀ _ ((hpos _).1 q.1.2).ne')
      continuous_toFun := Continuous.prodMk
        (Continuous.subtype_mk (by fun_prop) hgap)
        (ψ.symm.toHomeomorph.continuous.comp (Continuous.subtype_mk (Continuous.div (by fun_prop)
          (by fun_prop) fun q => ((hpos _).1 (hgap q)).ne') hin))
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) hmem) hcol }
  have hψ : ∀ q : {p : slitSet a b // f p ∈ Ioo (-1 : ℝ) 1}, f q.1 = ψ (g q).2 := fun q => by
    change f q.1 = (ψ (ψ.symm _) : ℝ)
    rw [ψ.apply_symm_apply]
    exact hmax _ ((hiff _).1 q.2)
  have hsign : ∀ p : slitSet a b, (f p < 0 ↔ p.1.2 < 0) ∧ (0 < f p ↔ 0 < p.1.2) := fun p =>
    ⟨⟨fun h => by
      by_contra h'
      exact absurd h (not_lt.2 (div_nonneg (not_lt.1 h') (hm p).le)),
      fun h => div_neg_of_neg_of_pos h (hm p)⟩, div_pos_iff_of_pos_right (hm p)⟩
  refine of_gluing_zero f hf (isManifoldWithCorners_one_of_isOpen (isOpen_gaps a b)) g ψ hψ
    ?_ ?_ (gaps_prod a b hab)
  · refine (of_convex (C := {p : ℝ × ℝ | p.2 < 0})
      ((convex_Iio (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).congr
      { toFun := fun q => ⟨⟨q.1, Or.inl (ne_of_lt q.2)⟩, (hsign _).1.2 q.2⟩
        invFun := fun q => ⟨q.1.1, (hsign _).1.1 q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · refine (of_convex (C := {p : ℝ × ℝ | 0 < p.2})
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).congr
      { toFun := fun q => ⟨⟨q.1, Or.inl (ne_of_gt q.2)⟩, (hsign _).2.2 q.2⟩
        invFun := fun q => ⟨q.1.1, (hsign _).2.1 q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end Slit

section HoledDisc

variable {ι : Type*} [Fintype ι] (c r : ι → ℝ)

/-- The open unit disc without round holes and punctures centred on the first axis. -/
def holedSet : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ ∀ i, r i ^ 2 < (p.1 - c i) ^ 2 + p.2 ^ 2}

/-- The half height of the holes over a point of the axis. -/
def holeHeight (x : ℝ) : ℝ := ∑ i, √(r i ^ 2 - (x - c i) ^ 2)

theorem continuous_holeHeight : Continuous (holeHeight c r) := by
  unfold holeHeight
  fun_prop

/-- A disc with round holes and punctures on the axis is built by collar-gluings. -/
theorem holedDisc (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, |c i| + r i < 1)
    (hd : Pairwise fun i j => r i + r j < |c i - c j|) :
    IsCollarBuilt.{u} s (holedSet c r) := by
  set G := gaps (fun i => c i - r i) (fun i => c i + r i) with hG
  let H : ℝ → ℝ := fun x => √(1 - x ^ 2)
  let h := holeHeight c r
  have hh : Continuous h := continuous_holeHeight c r
  have hH : Continuous H := by fun_prop
  have hh0 : ∀ x, 0 ≤ h x := fun x => Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hgap : ∀ x, x ∈ G ↔ ∀ i, r i ^ 2 < (x - c i) ^ 2 := fun x => forall_congr' fun i => by
    rw [sq_lt_sq, abs_of_nonneg (hr i), lt_abs]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hone : ∀ x i, (x - c i) ^ 2 ≤ r i ^ 2 → h x = √(r i ^ 2 - (x - c i) ^ 2) := fun x i hi =>
    Finset.sum_eq_single i (fun j _ hji => Real.sqrt_eq_zero_of_nonpos (by
      have h₁ := hd hji
      have h₂ : |x - c i| ≤ r i := by rwa [sq_le_sq, abs_of_nonneg (hr i)] at hi
      have h₃ : |c j - c i| ≤ |x - c j| + |x - c i| := by
        rw [abs_sub_comm x (c j)]
        exact abs_sub_le _ _ _
      have h₄ : r j ^ 2 ≤ (x - c j) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (hr j)]
        linarith
      linarith)) fun hn => absurd (Finset.mem_univ i) hn
  have hzero : ∀ x ∈ G, h x = 0 := fun x hx => Finset.sum_eq_zero fun i _ =>
    Real.sqrt_eq_zero_of_nonpos (by linarith [(hgap x).1 hx i])
  have hlt : ∀ x ∈ Ioo (-1 : ℝ) 1, h x < H x := fun x hx => by
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    by_cases hG' : x ∈ G
    · rw [hzero x hG']
      exact Real.sqrt_pos.2 h1
    · obtain ⟨i, hi⟩ := not_forall.1 fun h' => hG' ((hgap x).2 h')
      rw [hone x i (not_lt.1 hi)]
      refine Real.sqrt_lt_sqrt (by linarith [not_lt.1 hi]) ?_
      have h2 : |x - c i| ≤ r i := by
        have := not_lt.1 hi
        rwa [sq_le_sq, abs_of_nonneg (hr i)] at this
      have h3 : |x| ≤ |c i| + r i := by
        calc |x| = |c i + (x - c i)| := by ring_nf
          _ ≤ |c i| + |x - c i| := abs_add_le _ _
          _ ≤ |c i| + r i := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (c i)), abs_mul (x) (c i),
        le_abs_self (x * c i), sq_abs (c i), hc i, hr i, abs_nonneg (c i), abs_nonneg x]
  have hmem : ∀ x y, (x, y) ∈ holedSet c r ↔
      x ∈ Ioo (-1 : ℝ) 1 ∧ |y| < H x ∧ (h x < |y| ∨ (y = 0 ∧ x ∈ G)) := by
    intro x y
    have hcirc : x ^ 2 + y ^ 2 < 1 ↔ x ∈ Ioo (-1 : ℝ) 1 ∧ |y| < H x := by
      constructor
      · intro hxy
        refine ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩, ?_⟩
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
        linarith
      · rintro ⟨-, hy⟩
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at hy
        linarith
    constructor
    · rintro ⟨hxy, hi⟩
      refine ⟨(hcirc.1 hxy).1, (hcirc.1 hxy).2, ?_⟩
      by_cases hy : y = 0
      · exact Or.inr ⟨hy, (hgap x).2 fun i => by simpa [hy] using hi i⟩
      refine Or.inl ?_
      by_cases hG' : x ∈ G
      · rw [hzero x hG']
        exact abs_pos.2 hy
      · obtain ⟨i, hi'⟩ := not_forall.1 fun h' => hG' ((hgap x).2 h')
        rw [hone x i (not_lt.1 hi'), Real.sqrt_lt (by linarith [not_lt.1 hi']) (abs_nonneg _),
          sq_abs]
        linarith [hi i]
    · rintro ⟨hx, hy, hor⟩
      refine ⟨hcirc.2 ⟨hx, hy⟩, fun i => show r i ^ 2 < (x - c i) ^ 2 + y ^ 2 from ?_⟩
      rcases hor with hor | ⟨rfl, hG'⟩
      · by_cases hi : (x - c i) ^ 2 ≤ r i ^ 2
        · rw [hone x i hi, Real.sqrt_lt (by linarith) (abs_nonneg _), sq_abs] at hor
          linarith
        · nlinarith [sq_nonneg y, not_le.1 hi]
      · simpa using (hgap x).1 hG' i
  let φ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  have hend : ∀ i, c i - r i ∈ Ioo (-1 : ℝ) 1 ∧ c i + r i ∈ Ioo (-1 : ℝ) 1 := fun i => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (le_refl |c i|)
    exact ⟨⟨by linarith [hc i], by linarith [hc i, hr i]⟩,
      ⟨by linarith [hc i, hr i], by linarith [hc i]⟩⟩
  let a : ι → ℝ := fun i => φ.symm ⟨_, (hend i).1⟩
  let b : ι → ℝ := fun i => φ.symm ⟨_, (hend i).2⟩
  have hab : ∀ i, a i ≤ b i := fun i => φ.symm.monotone (show c i - r i ≤ c i + r i by
    linarith [hr i])
  have hslit : ∀ t : ℝ, t ∈ gaps a b ↔ (φ t : ℝ) ∈ G := fun t => forall_congr' fun i => by
    simp only [a, b, OrderIso.lt_symm_apply, OrderIso.symm_apply_lt, ← Subtype.coe_lt_coe]
  let up : ℝ → ℝ → ℝ := fun x y => if 0 ≤ y then (y - h x) / (H x - y) else (y + h x) / (H x + y)
  let down : ℝ → ℝ → ℝ := fun x e =>
    if 0 ≤ e then (h x + e * H x) / (1 + e) else (e * H x - h x) / (1 - e)
  have hpos : ∀ {x y}, |y| < H x → 0 < H x - y ∧ 0 < H x + y := fun {x y} hy => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hy
    constructor <;> linarith
  have hup : ∀ {x y}, |y| < H x → (h x < |y| ∨ (y = 0 ∧ x ∈ G)) →
      (up x y ≠ 0 ∨ x ∈ G) ∧ down x (up x y) = y := by
    intro x y hy hor
    obtain ⟨hp, hp'⟩ := hpos hy
    rcases hor with hor | ⟨rfl, hG'⟩
    · rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hor
        have hu : 0 < (y - h x) / (H x - y) := div_pos (by linarith) hp
        simp only [up, down, if_pos hy0, if_pos hu.le]
        refine ⟨Or.inl hu.ne', ?_⟩
        rw [div_eq_iff (by linarith)]
        field_simp
        ring
      · rw [abs_of_neg hy0] at hor
        have hu : (y + h x) / (H x + y) < 0 := div_neg_of_neg_of_pos (by linarith) hp'
        simp only [up, down, if_neg (not_le.2 hy0), if_neg (not_le.2 hu)]
        refine ⟨Or.inl hu.ne, ?_⟩
        rw [div_eq_iff (by linarith)]
        field_simp
        ring
    · exact ⟨Or.inr hG', by simp [up, down, hzero x hG']⟩
  have hdown : ∀ {x e}, x ∈ Ioo (-1 : ℝ) 1 → (e ≠ 0 ∨ x ∈ G) → |down x e| < H x ∧
      (h x < |down x e| ∨ (down x e = 0 ∧ x ∈ G)) ∧ up x (down x e) = e := by
    intro x e hx hor
    have hhH := hlt x hx
    have h0 := hh0 x
    rcases lt_trichotomy e 0 with he | rfl | he
    · have hn : (e * H x - h x) / (1 - e) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) (by linarith)
      simp only [down, if_neg (not_le.2 he), abs_of_neg hn]
      refine ⟨?_, Or.inl ?_, ?_⟩
      · rw [← neg_div, div_lt_iff₀ (by linarith)]
        nlinarith
      · rw [← neg_div, lt_div_iff₀ (by linarith)]
        nlinarith
      · have h₁ : (1 - e) ≠ 0 := by linarith
        have h₂ : H x + (e * H x - h x) / (1 - e) = (H x - h x) / (1 - e) := by
          field_simp
          ring
        simp only [up, if_neg (not_le.2 hn), h₂]
        have h₃ : H x - h x ≠ 0 := by linarith
        field_simp
        ring
    · have hG' : x ∈ G := hor.resolve_left fun hne => hne rfl
      simp [up, down, hzero x hG', h0.trans_lt hhH, hG']
    · have hn : 0 < (h x + e * H x) / (1 + e) := div_pos (by nlinarith) (by linarith)
      simp only [down, if_pos he.le, abs_of_pos hn]
      refine ⟨?_, Or.inl ?_, ?_⟩
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith
      · have h₁ : (1 + e) ≠ 0 := by linarith
        have h₂ : H x - (h x + e * H x) / (1 + e) = (H x - h x) / (1 + e) := by
          field_simp
          ring
        simp only [up, if_pos hn.le, h₂]
        have h₃ : H x - h x ≠ 0 := by linarith
        field_simp
        ring
  have hP : ∀ p : holedSet c r, p.1.1 ∈ Ioo (-1 : ℝ) 1 ∧ |p.1.2| < H p.1.1 ∧
      (h p.1.1 < |p.1.2| ∨ (p.1.2 = 0 ∧ p.1.1 ∈ G)) := fun p => (hmem _ _).1 p.2
  have hfwd : ∀ p : holedSet c r, ((φ.symm ⟨p.1.1, (hP p).1⟩, up p.1.1 p.1.2) : ℝ × ℝ) ∈
      slitSet a b := fun p => (hup (hP p).2.1 (hP p).2.2).1.imp id fun hG' => by
    rw [hslit, φ.apply_symm_apply]
    exact hG'
  have hbwd' : ∀ q : slitSet a b, (q.1.2 ≠ 0 ∨ (φ q.1.1 : ℝ) ∈ G) := fun q =>
    q.2.imp id (hslit _).1
  have hbwd : ∀ q : slitSet a b, (((φ q.1.1 : ℝ), down (φ q.1.1) q.1.2) : ℝ × ℝ) ∈ holedSet c r :=
    fun q => (hmem _ _).2 ⟨(φ q.1.1).2, (hdown (φ q.1.1).2 (hbwd' q)).1,
      (hdown (φ q.1.1).2 (hbwd' q)).2.1⟩
  have hφc : Continuous fun t => (φ t : ℝ) :=
    continuous_subtype_val.comp φ.toHomeomorph.continuous
  refine (slitPlane a b hab).congr (Homeomorph.symm
    { toFun := fun p => ⟨_, hfwd p⟩
      invFun := fun q => ⟨_, hbwd q⟩
      left_inv := fun p => ?_
      right_inv := fun q => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ })
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg Subtype.val (φ.apply_symm_apply _)
    · change down (φ (φ.symm _) : ℝ) _ = _
      rw [φ.apply_symm_apply]
      exact (hup (hP p).2.1 (hP p).2.2).2
  · exact Subtype.ext (Prod.ext (φ.symm_apply_apply _) (hdown (φ q.1.1).2 (hbwd' q)).2.2)
  · refine Continuous.subtype_mk ((φ.symm.toHomeomorph.continuous.comp
      (Continuous.subtype_mk (by fun_prop) fun p => (hP p).1)).prodMk ?_) hfwd
    refine continuous_if_le continuous_const (by fun_prop) ?_ ?_ fun p hp => ?_
    · exact (Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (hpos (hP p).2.1).1.ne').continuousOn
    · exact (Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (hpos (hP p).2.1).2.ne').continuousOn
    · have hor := (hP p).2.2
      rw [← hp] at hor ⊢
      rcases hor with hor | ⟨-, hG'⟩
      · rw [abs_zero] at hor
        linarith [hh0 p.1.1]
      · simp [hzero _ hG']
  · refine Continuous.subtype_mk ((hφc.comp (by fun_prop)).prodMk ?_) hbwd
    refine continuous_if_le continuous_const (by fun_prop) ?_ ?_ fun q hq => ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
      have : (0 : ℝ) ≤ q.1.2 := hq
      linarith
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
      have : q.1.2 ≤ (0 : ℝ) := hq
      linarith
    · have hG' : (φ q.1.1 : ℝ) ∈ G := (hbwd' q).resolve_left (not_not_intro hq.symm)
      simp [hzero _ hG', ← hq]

end HoledDisc

end IsCollarBuilt

end FactorizationHomology
