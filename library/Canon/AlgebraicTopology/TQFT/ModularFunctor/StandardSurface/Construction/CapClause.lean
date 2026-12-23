import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace CapClause

/-- x ↦ x₀ v₀ + x₁ v₁ + x₂ v₂ -/
def lin (v x : Fin 3 → ℝ) : ℝ := x 0 * v 0 + x 1 * v 1 + x 2 * v 2
/-- vertices moving affinely -/
def itp (v w : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ := fun i => (1 - u) * v i + u * w i
/-- the polar triangle about z₀ with angle vertices A and radius vertices R -/
def pt (z₀ : ℂ) (A R x : Fin 3 → ℝ) : ℂ := z₀ + (lin R x : ℂ) * exp ((lin A x : ℂ) * Complex.I)
def det (A R : Fin 3 → ℝ) : ℝ := (A 1 - A 0) * (R 2 - R 0) - (A 2 - A 0) * (R 1 - R 0)

lemma itp_zero (v w : Fin 3 → ℝ) : itp v w 0 = v := by funext i; simp [itp]
lemma itp_one (v w : Fin 3 → ℝ) : itp v w 1 = w := by funext i; simp [itp]

lemma sum3 (x : stdPLTriangle) : x 0 + x 1 + x 2 = 1 := by
  have := stdSimplex.sum_eq_one x; rwa [Fin.sum_univ_three] at this

@[fun_prop] lemma cont_coord {X : Type*} [TopologicalSpace X] {f : X → stdPLTriangle}
    (hf : Continuous f) (i : Fin 3) : Continuous fun p => f p i :=
  (continuous_apply i).comp (continuous_subtype_val.comp hf)

lemma nn (x : stdPLTriangle) (i : Fin 3) : 0 ≤ x i := stdSimplex.zero_le x i

lemma lin_mem (v : Fin 3 → ℝ) (a b : ℝ) (hv : ∀ i, v i ∈ Icc a b) (x : stdPLTriangle) :
    lin v x ∈ Icc a b := by
  have h := sum3 x
  have h0 := nn x 0; have h1 := nn x 1; have h2 := nn x 2
  obtain ⟨a0, b0⟩ := hv 0; obtain ⟨a1, b1⟩ := hv 1; obtain ⟨a2, b2⟩ := hv 2
  have e1 : lin v x - a = x 0 * (v 0 - a) + x 1 * (v 1 - a) + x 2 * (v 2 - a) := by
    unfold lin; linear_combination a * h
  have e2 : b - lin v x = x 0 * (b - v 0) + x 1 * (b - v 1) + x 2 * (b - v 2) := by
    unfold lin; linear_combination (-b) * h
  have := mul_nonneg h0 (sub_nonneg.2 a0); have := mul_nonneg h1 (sub_nonneg.2 a1)
  have := mul_nonneg h2 (sub_nonneg.2 a2); have := mul_nonneg h0 (sub_nonneg.2 b0)
  have := mul_nonneg h1 (sub_nonneg.2 b1); have := mul_nonneg h2 (sub_nonneg.2 b2)
  constructor <;> linarith

lemma lin_pos (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) (x : stdPLTriangle) : 0 < lin v x := by
  have h := sum3 x
  have h0 := nn x 0; have h1 := nn x 1; have h2 := nn x 2
  have := hv 0; have := hv 1; have := hv 2
  unfold lin
  rcases h0.lt_or_eq with h0 | h0
  · nlinarith [mul_pos h0 (hv 0), mul_nonneg h1 (hv 1).le, mul_nonneg h2 (hv 2).le]
  rcases h1.lt_or_eq with h1 | h1
  · nlinarith [mul_pos h1 (hv 1), mul_nonneg h2 (hv 2).le]
  · have : 0 < x 2 := by linarith
    rw [← h0, ← h1]; nlinarith [mul_pos this (hv 2)]

lemma itp_mem (v w : Fin 3 → ℝ) (a b u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : ∀ i, v i ∈ Icc a b)
    (hw : ∀ i, w i ∈ Icc a b) (i : Fin 3) : itp v w u i ∈ Icc a b := by
  obtain ⟨u0, u1⟩ := hu; obtain ⟨a0, b0⟩ := hv i; obtain ⟨a1, b1⟩ := hw i
  unfold itp; constructor <;> nlinarith

lemma itp_pos (v w : Fin 3 → ℝ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) (i : Fin 3) : 0 < itp v w u i := by
  obtain ⟨u0, u1⟩ := hu; have := hv i; have := hw i
  unfold itp; rcases u0.lt_or_eq with h | h
  · nlinarith
  · subst h; simpa

lemma arg_exp_I {θ : ℝ} (h : θ ∈ Ioc (-π) π) : arg (exp (θ * Complex.I)) = θ := by
  rw [arg_exp_mul_I, toIocMod_eq_self]; exact ⟨h.1, by linarith [h.2]⟩

lemma lin_eq (v : Fin 3 → ℝ) (x : stdPLTriangle) : lin v x =
    v 0 + x 1 * (v 1 - v 0) + x 2 * (v 2 - v 0) := by
  have := sum3 x; unfold lin
  rw [show x 0 = 1 - x 1 - x 2 by linarith]; ring

/-- the polar triangle is injective -/
lemma pt_inj (z₀ : ℂ) (A R : Fin 3 → ℝ) (hA : ∀ i, A i ∈ Icc 0 π) (hR : ∀ i, 0 < R i)
    (hd : det A R ≠ 0) : Function.Injective fun x : stdPLTriangle => pt z₀ A R x := by
  intro x y hxy
  simp only [pt, add_right_inj] at hxy
  have hx := lin_pos R hR x; have hy := lin_pos R hR y
  have hnx : ‖(lin R x : ℂ) * exp ((lin A x : ℂ) * Complex.I)‖ = lin R x := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hny : ‖(lin R y : ℂ) * exp ((lin A y : ℂ) * Complex.I)‖ = lin R y := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hr : lin R x = lin R y := by rw [← hnx, ← hny, hxy]
  have hax := lin_mem A 0 π hA x; have hay := lin_mem A 0 π hA y
  have hpi := Real.pi_pos
  have ha : lin A x = lin A y := by
    have := congrArg arg hxy
    rwa [arg_real_mul _ hx, arg_real_mul _ hy, arg_exp_I ⟨by linarith [hax.1], hax.2⟩,
      arg_exp_I ⟨by linarith [hay.1], hay.2⟩] at this
  rw [lin_eq, lin_eq] at hr ha
  have e1 : x 1 = y 1 := by
    have : (x 1 - y 1) * det A R = 0 := by
      unfold det; linear_combination (R 2 - R 0) * ha - (A 2 - A 0) * hr
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hd
  have e2 : x 2 = y 2 := by
    have : (x 2 - y 2) * det A R = 0 := by
      unfold det; linear_combination (A 1 - A 0) * hr - (R 1 - R 0) * ha
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hd
  have e0 : x 0 = y 0 := by linarith [sum3 x, sum3 y]
  apply stdSimplex.ext; funext i; fin_cases i <;> assumption

/-- a path of polar triangles gives one isotopy through embeddings -/
lemma polar_iso {X : Type} [TopologicalSpace X] [T2Space X] (W : Set ℂ) (G : C(W, X))
    (hG : Function.Injective G) (z₀ : ℂ) (A₀ A₁ R₀ R₁ : Fin 3 → ℝ)
    (hA₀ : ∀ i, A₀ i ∈ Icc 0 π) (hA₁ : ∀ i, A₁ i ∈ Icc 0 π) (hR₀ : ∀ i, 0 < R₀ i)
    (hR₁ : ∀ i, 0 < R₁ i) (hd : ∀ u ∈ Icc (0 : ℝ) 1, det (itp A₀ A₁ u) (itp R₀ R₁ u) ≠ 0)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : stdPLTriangle, pt z₀ (itp A₀ A₁ u) (itp R₀ R₁ u) x ∈ W)
    (c c' : C(stdPLTriangle, X)) (hc : ∀ (x : stdPLTriangle) h, G ⟨pt z₀ A₀ R₀ x, h⟩ = c x)
    (hc' : ∀ (x : stdPLTriangle) h, G ⟨pt z₀ A₁ R₁ x, h⟩ = c' x) :
    IsotopicThroughEmbeddings c c' := by
  let P : I × stdPLTriangle → W :=
    fun p => ⟨pt z₀ (itp A₀ A₁ p.1) (itp R₀ R₁ p.1) p.2, hW _ p.1.2 _⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    simp only [pt, lin, itp]
    fun_prop
  refine ⟨⟨fun p => G (P p), G.continuous.comp hP⟩, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · refine IsClosedEmbedding.isEmbedding <| Continuous.isClosedEmbedding
      (G.continuous.comp (hP.comp (Continuous.prodMk_right t))) ?_
    intro x y hxy
    have := congrArg Subtype.val (hG hxy)
    exact pt_inj z₀ _ _ (itp_mem A₀ A₁ 0 π t t.2 hA₀ hA₁) (itp_pos R₀ R₁ t t.2 hR₀ hR₁)
      (hd t t.2) this
  · rw [← hc x (by simpa [itp_zero] using hW 0 ⟨le_rfl, zero_le_one⟩ x)]
    simp only [ContinuousMap.coe_mk, P, Set.Icc.coe_zero, itp_zero]
  · rw [← hc' x (by simpa [itp_one] using hW 1 ⟨zero_le_one, le_rfl⟩ x)]
    simp only [ContinuousMap.coe_mk, P, Set.Icc.coe_one, itp_one]

/-- a positive chart of a realisation on a positive triangle f -/
lemma mkChart (hRF : RealFacts) {V ι : Type} [Fintype V] (K : Tri V ι) (Y : ExtendedSurface)
    (R : Rz K Y) (hK : K.Good) (f : Fin 3 → V) (hf : K.pos f) :
    ∃ c : C(stdPLTriangle, Y.carrier), Y.IsPositiveChart c ∧ ∀ x : stdPLTriangle,
      (Y.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ i, x i • R.vtx (f i) := by
  obtain ⟨-, h2, -, -, h5, -⟩ := hRF V ι K Y R hK
  have hmem : ∀ x : stdPLTriangle,
      (∑ i, x i • R.vtx (f i)) ∈ Y.pl.complex.space := by
    intro x
    let w : V → ℝ := fun v => ∑ i, if f i = v then x i else 0
    obtain ⟨y, -, -, hy⟩ := h2 w f
      (fun v => Finset.sum_nonneg fun i _ => by split_ifs <;> simp [nn x i])
      (by rw [Finset.sum_comm]; simp)
      hf (fun v hv => Finset.sum_eq_zero fun i _ => if_neg fun h => hv ⟨i, h⟩)
    have : ∑ v, w v • R.vtx v = ∑ i, x i • R.vtx (f i) := by
      simp only [w, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]; simp
    rw [← this, ← hy]; exact (Y.pl.homeo.symm y).2
  let c : C(stdPLTriangle, Y.carrier) := ⟨fun x => Y.pl.homeo ⟨_, hmem x⟩,
    Y.pl.homeo.continuous.comp (Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
      (cont_coord continuous_id i).smul continuous_const) _)⟩
  have hc : ∀ x : stdPLTriangle,
      (Y.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ i, x i • R.vtx (f i) := by
    intro x; simp [c]
  exact ⟨c, (h5 c).2 ⟨f, hf, hc⟩, hc⟩

/-- the chart of the outer collar triangle (B 0, B 1, I 1), in polar form -/
lemma outerChart (hRF : RealFacts) (hKG : KnGood) (k : ℕ) (S : StdS (k + 1)) :
    ∃ c : C(stdPLTriangle, S.Q.carrier), S.Q.IsPositiveChart c ∧ ∀ x : stdPLTriangle,
      (S.Q.chart (c x) : ℂ) = ((lin ![1, 1, 1 - dlt (k + 1)] x : ℝ) : ℂ) *
        Complex.exp ((lin ![0, π / 2, π] x : ℝ) * Complex.I) := by
  have hG := (hKG (k + 1) k.succ_pos).1
  have hpos : (Kn (k + 1)).pos ![vB 0 0, vB 0 1, vI 0 1] :=
    Or.inl (Gen.c1 (0 : Fin (k + 1)) 0 (by decide))
  obtain ⟨c, hc, hx⟩ := mkChart hRF (Kn (k + 1)) S.Q.toExtendedSurface S.real hG _ hpos
  refine ⟨c, hc, fun x => ?_⟩
  have h := S.polar 0 0 (x 0) (x 1) 0 (x 2) (c x) (nn x 0) (nn x 1) le_rfl (nn x 2)
    (by linarith [sum3 x]) (by rw [hx x, Fin.sum_univ_three]; simp)
  rw [h, Pol, if_pos (Fin.val_zero _), Circle.coe_exp]
  congr 1
  · congr 1; simp [lin]; linarith [sum3 x]
  · congr 3; simp [lin]; ring

/-- the chart of the triangle (B 0, I 3, B 3) at the last hole, in polar form -/
lemma lastChart (hRF : RealFacts) (hKG : KnGood) (m : ℕ) (S : StdS (m + 2)) :
    ∃ c : C(stdPLTriangle, S.Q.carrier), S.Q.IsPositiveChart c ∧ ∀ x : stdPLTriangle,
      (S.Q.chart (c x) : ℂ) = pt (modelCentre (m + 2) (Fin.last (m + 1))) ![0, π, π / 2]
        ![modelRadius (m + 2), modelRadius (m + 2) + dlt (m + 2), modelRadius (m + 2)] x := by
  have hG := (hKG (m + 2) (by omega)).1
  have hpos : (Kn (m + 2)).pos ![vB (Fin.last (m + 1)) 0, vI (Fin.last (m + 1)) 3,
      vB (Fin.last (m + 1)) 3] :=
    Or.inr (Or.inr (Gen.c3 (Fin.last (m + 1)) 3 (by decide)))
  obtain ⟨c, hc, hx⟩ := mkChart hRF (Kn (m + 2)) S.Q.toExtendedSurface S.real hG _ hpos
  refine ⟨c, hc, fun x => ?_⟩
  have h30 : (3 : Fin 4) + 1 = 0 := rfl
  have h := S.polar (Fin.last (m + 1)) 3 (x 2) (x 0) (x 1) 0 (c x) (nn x 2) (nn x 0) (nn x 1)
    le_rfl (by linarith [sum3 x]) (by rw [hx x, Fin.sum_univ_three, h30]; simp; abel)
  rw [h, Pol, if_neg (by simp), pt, Circle.coe_exp]
  congr 1
  have hs := sum3 x
  congr 1
  · congr 1; simp [lin]; linear_combination (-modelRadius (m + 2)) * hs
  · rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    have hre : -(π / 2 * (((3 : Fin 4) : ℕ) + x 0 + 0 - (x 1 + 0))) =
        lin ![0, π, π / 2] x - 2 * π := by
      simp [lin]; linear_combination (-π / 2) * hs
    have := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hre
    push_cast at this ⊢
    linear_combination this

lemma norm_pt (z₀ : ℂ) (A R x : Fin 3 → ℝ) (h : 0 ≤ lin R x) : ‖pt z₀ A R x - z₀‖ = lin R x := by
  rw [pt, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

lemma vals_mem {a b c lo hi : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (hc : c ∈ Icc lo hi) :
    ∀ i, ![a, b, c] i ∈ Icc lo hi := by
  intro i; fin_cases i <;> assumption

lemma vals_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ i, 0 < ![a, b, c] i := by
  intro i; fin_cases i <;> assumption

lemma dlt_eq (n : ℕ) : dlt n = 1 / (4 * n) := by
  unfold dlt modelRadius; field_simp; ring

lemma centre_norm (n : ℕ) (j : Fin n) (hj : (j : ℕ) ≠ 0) :
    ‖modelCentre n j‖ ≤ ((n : ℝ) - 2) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
  have hj2 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  unfold modelCentre
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hn,
    div_le_div_iff_of_pos_right hn, abs_le]
  constructor <;> linarith

lemma mem_outer (n : ℕ) (z : ℂ) (h1 : 1 - dlt n ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : z ∈ modelSurface n := by
  refine ⟨h2, fun j hj => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc := centre_norm n j hj
  have tri := norm_sub_norm_le z (modelCentre n j)
  have : 1 - dlt n - ((n : ℝ) - 2) / n - modelRadius n = 5 / (4 * n) := by
    unfold dlt modelRadius; field_simp; ring
  have : 0 < 5 / (4 * (n : ℝ)) := by positivity
  linarith

lemma mem_last (m : ℕ) (z : ℂ)
    (h1 : modelRadius (m + 2) ≤ ‖z - modelCentre (m + 2) (Fin.last (m + 1))‖)
    (h2 : ‖z - modelCentre (m + 2) (Fin.last (m + 1))‖ ≤ modelRadius (m + 2) + dlt (m + 2)) :
    z ∈ modelSurface (m + 2) := by
  set c := modelCentre (m + 2) (Fin.last (m + 1)) with hcdef
  have hM : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hcn : ‖c‖ = (m : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    rw [hcdef, modelCentre, Complex.norm_real, Real.norm_eq_abs, Fin.val_last, abs_of_nonneg]
    · congr 1; push_cast; ring
    · apply div_nonneg _ hM.le; push_cast; linarith
  have hr : modelRadius (m + 2) = 1 / (2 * ((m + 2 : ℕ) : ℝ)) := rfl
  have hd : dlt (m + 2) = 1 / (4 * ((m + 2 : ℕ) : ℝ)) := dlt_eq _
  refine ⟨?_, fun j hj => ?_⟩
  · have tri := norm_sub_norm_le z c
    have : (m : ℝ) / ((m + 2 : ℕ) : ℝ) + (1 / (2 * ((m + 2 : ℕ) : ℝ)) +
        1 / (4 * ((m + 2 : ℕ) : ℝ))) ≤ 1 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
        (by positivity), div_le_one (by positivity)]
      push_cast; nlinarith
    linarith
  · by_cases hjl : j = Fin.last (m + 1)
    · subst hjl; exact h1
    have hjm : (j : ℕ) ≤ m := by
      have := Fin.val_lt_last hjl; simp at this; omega
    have hcc : 2 / ((m + 2 : ℕ) : ℝ) ≤ ‖c - modelCentre (m + 2) j‖ := by
      rw [hcdef, modelCentre, modelCentre, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, Fin.val_last, ← sub_div, abs_div, abs_of_pos hM,
        div_le_div_iff_of_pos_right hM]
      have : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast hjm
      rw [abs_of_nonneg] <;> push_cast <;> linarith
    have tri := norm_sub_le_norm_sub_add_norm_sub c z (modelCentre (m + 2) j)
    rw [norm_sub_rev c z] at tri
    have : 1 / (2 * ((m + 2 : ℕ) : ℝ)) + (1 / (2 * ((m + 2 : ℕ) : ℝ)) +
        1 / (4 * ((m + 2 : ℕ) : ℝ))) ≤ 2 / ((m + 2 : ℕ) : ℝ) := by
      have e : 1 / (2 * ((m + 2 : ℕ) : ℝ)) + (1 / (2 * ((m + 2 : ℕ) : ℝ)) +
          1 / (4 * ((m + 2 : ℕ) : ℝ))) = 5 / 4 * (1 / ((m + 2 : ℕ) : ℝ)) := by
        field_simp; ring
      have e2 : 2 / ((m + 2 : ℕ) : ℝ) = 2 * (1 / ((m + 2 : ℕ) : ℝ)) := by ring
      have : 0 < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      rw [e, e2]; linarith
    linarith

/-- MapCrit from one chart isotopic to a positive chart -/
lemma finish (hL : IsoLaws) (hS : Shrink) (hM : MapCrit) (Y Z : ExtendedSurface)
    (g : C(Y.carrier, Z.carrier)) (hg : Function.Injective g) (hI : IntConn Y)
    (c₀ : C(stdPLTriangle, Y.carrier)) (c' : C(stdPLTriangle, Z.carrier))
    (hc₀ : Y.IsPositiveChart c₀) (hc' : Z.IsPositiveChart c') (h : Iso (g.comp c₀) c') :
    ChartClause Y Z g := by
  obtain ⟨c, hc, hr, hiso⟩ := (hS Y).2.1 c₀ ((hS Y).1 c₀ hc₀)
  have := (hL.2.2.2 Z).2
  have h1 := hL.2.2.1 Y.carrier Z.carrier (range c₀) g c₀ c hg.injOn hiso
  exact hM Y Z g hI hg.injOn ⟨c, c', hc, hr, hc', (hL.2.1 _ _ _ h1).trans h⟩

lemma dlt_pos (n : ℕ) (hn : 0 < n) : 0 < dlt n := by
  rw [dlt_eq]; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma dlt_lt (m : ℕ) : dlt (m + 2) < dlt (m + 1) := by
  rw [dlt_eq, dlt_eq]; apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith

lemma dlt_le (n : ℕ) (hn : 0 < n) : dlt n ≤ 1 / 4 := by
  rw [dlt_eq]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply one_div_le_one_div_of_le (by norm_num); linarith

/-- the piece S₂ -/
lemma part1 (hL : IsoLaws) (hS : Shrink) (hM : MapCrit) (hT : TameEx) (hRF : RealFacts)
    (hKG : KnGood) (m : ℕ) (S₂ : StdS (m + 2)) (S₁ : StdS (m + 1)) (F : ℂ ≃ₜ ℂ)
    (g₁ : C(S₂.Q.carrier, S₁.Q.carrier)) (hF : ∀ z, 1 - dlt (m + 2) ≤ ‖z‖ → F z = z)
    (hg : ∀ x, (S₁.Q.chart (g₁ x) : ℂ) = F (S₂.Q.chart x)) :
    Function.Injective g₁ ∧ ChartClause S₂.Q.toExtendedSurface S₁.Q.toExtendedSurface g₁ := by
  have hinj : Function.Injective g₁ := by
    intro x y hxy
    have := hg x; rw [hxy, hg y] at this
    exact (S₂.Q.chart.injective (Subtype.ext (F.injective this))).symm
  refine ⟨hinj, ?_⟩
  have hG2 := hKG (m + 2) (by omega)
  have hI : IntConn S₂.Q.toExtendedSurface := (hT _ _ (Kn (m + 2)) _ S₂.real hG2.1).1 hG2.2.1
  obtain ⟨c₂, hc₂, hx₂⟩ := outerChart hRF hKG (m + 1) S₂
  obtain ⟨c₁, hc₁, hx₁⟩ := outerChart hRF hKG m S₁
  replace hx₂ : ∀ x : stdPLTriangle, (S₂.Q.chart (c₂ x) : ℂ) =
      ((lin ![1, 1, 1 - dlt (m + 2)] x : ℝ) : ℂ) *
        Complex.exp ((lin ![0, π / 2, π] x : ℝ) * Complex.I) := hx₂
  have := (hL.2.2.2 S₁.Q.toExtendedSurface).2
  have hδ := dlt_pos (m + 2) (by omega)
  have hδ' := dlt_lt m
  have hδ1 := dlt_le (m + 1) (by omega)
  have hpi := Real.pi_pos
  have hA : ∀ i, ![0, π / 2, π] i ∈ Icc 0 π :=
    vals_mem ⟨le_rfl, hpi.le⟩ ⟨by positivity, by linarith⟩ ⟨hpi.le, le_rfl⟩
  have hRin : ∀ δ, δ ≤ dlt (m + 1) → 0 ≤ δ → ∀ i, ![1, 1, 1 - δ] i ∈ Icc (1 - dlt (m + 1)) 1 :=
    fun δ h1 h2 => vals_mem ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩
  refine finish hL hS hM _ _ g₁ hinj hI c₂ c₁ hc₂ hc₁ (Relation.ReflTransGen.single ?_)
  refine polar_iso (modelSurface (m + 1)) ⟨S₁.Q.chart.symm, S₁.Q.chart.symm.continuous⟩
    S₁.Q.chart.symm.injective 0 ![0, π / 2, π] ![0, π / 2, π] ![1, 1, 1 - dlt (m + 2)]
    ![1, 1, 1 - dlt (m + 1)] hA hA (vals_pos one_pos one_pos (by linarith))
    (vals_pos one_pos one_pos (by linarith)) ?_ ?_ (g₁.comp c₂) c₁ ?_ ?_
  · intro u hu
    have : det (itp ![0, π / 2, π] ![0, π / 2, π] u) (itp ![1, 1, 1 - dlt (m + 2)]
        ![1, 1, 1 - dlt (m + 1)] u) = -(π / 2) * ((1 - u) * dlt (m + 2) + u * dlt (m + 1)) := by
      simp [det, itp]; ring
    rw [this]
    have : 0 < (1 - u) * dlt (m + 2) + u * dlt (m + 1) := by nlinarith [hu.1, hu.2]
    have : 0 < π / 2 * ((1 - u) * dlt (m + 2) + u * dlt (m + 1)) := by positivity
    linarith
  · intro u hu x
    have hl := lin_mem _ _ _ (itp_mem _ _ _ _ u hu (hRin _ hδ'.le hδ.le)
      (hRin _ le_rfl (dlt_pos _ (by omega)).le)) x
    have := norm_pt 0 (itp ![0, π / 2, π] ![0, π / 2, π] u) _ x (by linarith [hl.1])
    rw [sub_zero] at this
    exact mem_outer (m + 1) _ (this ▸ hl.1) (this ▸ hl.2)
  · intro x h
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [Homeomorph.symm_apply_eq]; apply Subtype.ext
    have hl := lin_mem _ _ _ (hRin _ hδ'.le hδ.le) x
    rw [hg, hx₂, hF]
    · simp [pt]
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hl.1])]
      have := lin_mem ![1, 1, 1 - dlt (m + 2)] (1 - dlt (m + 2)) 1 (vals_mem ⟨by linarith, le_rfl⟩
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩) x
      exact this.1
  · intro x h
    simp only [ContinuousMap.coe_mk]
    rw [Homeomorph.symm_apply_eq]; apply Subtype.ext
    rw [hx₁]; simp [pt]

/-- the piece D -/
lemma part2 (hL : IsoLaws) (hS : Shrink) (hM : MapCrit) (hT : TameEx) (hRF : RealFacts)
    (hKG : KnGood) (m : ℕ) (S₂ : StdS (m + 2)) (S₁ : StdS (m + 1)) (D : StdS 1) (F : ℂ ≃ₜ ℂ)
    (g : C(S₂.Q.carrier ⊕ D.Q.carrier, S₁.Q.carrier))
    (hIm : F '' (modelSurface (m + 2) ∪ Metric.closedBall (modelCentre (m + 2) (Fin.last (m + 1)))
      (modelRadius (m + 2))) = modelSurface (m + 1))
    (hcap : IsCapMap S₂ S₁ D F g)
    (hC1 : ChartClause S₂.Q.toExtendedSurface S₁.Q.toExtendedSurface
      (g.comp ⟨Sum.inl, continuous_inl⟩))
    (hinj1 : Function.Injective (g.comp ⟨Sum.inl, continuous_inl⟩)) :
    ChartClause D.Q.toExtendedSurface S₁.Q.toExtendedSurface
      (g.comp ⟨Sum.inr, continuous_inr⟩) := by
  set c := modelCentre (m + 2) (Fin.last (m + 1)) with hcdef
  set r := modelRadius (m + 2) with hrdef
  set δ := dlt (m + 2) with hδdef
  have hr : 0 < r := by rw [hrdef, modelRadius]; positivity
  have hδ : 0 < δ := dlt_pos (m + 2) (by omega)
  have hd : dlt 1 = 1 / 4 := by rw [dlt_eq]; norm_num
  have hpi := Real.pi_pos
  have hinj : Function.Injective (g.comp ⟨Sum.inr, continuous_inr⟩) := by
    intro x y hxy
    have h := hcap.2 x
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hxy
    rw [hxy, hcap.2 y] at h
    have h' := add_left_cancel (F.injective h)
    have h'' := mul_left_cancel₀ (by exact_mod_cast hr.ne') h'
    exact (D.Q.chart.injective (Subtype.ext h'')).symm
  have hG1 := hKG 1 one_pos
  have hI : IntConn D.Q.toExtendedSurface := (hT _ _ (Kn 1) _ D.real hG1.1).1 hG1.2.1
  obtain ⟨cD, hcD, hxD⟩ := outerChart hRF hKG 0 D
  replace hxD : ∀ x : stdPLTriangle, (D.Q.chart (cD x) : ℂ) =
      ((lin ![1, 1, 1 - dlt 1] x : ℝ) : ℂ) *
        Complex.exp ((lin ![0, π / 2, π] x : ℝ) * Complex.I) := hxD
  obtain ⟨c₃, hc₃, hx₃⟩ := lastChart hRF hKG m S₂
  have hA₀ : ∀ i, ![0, π / 2, π] i ∈ Icc 0 π :=
    vals_mem ⟨le_rfl, hpi.le⟩ ⟨by positivity, by linarith⟩ ⟨hpi.le, le_rfl⟩
  have hA₁ : ∀ i, ![0, π, π / 2] i ∈ Icc 0 π :=
    vals_mem ⟨le_rfl, hpi.le⟩ ⟨hpi.le, le_rfl⟩ ⟨by positivity, by linarith⟩
  have hR₀ : ∀ i, ![r, r, r * (1 - dlt 1)] i ∈ Icc (r * (1 - dlt 1)) (r + δ) :=
    vals_mem ⟨by rw [hd]; nlinarith, by linarith⟩ ⟨by rw [hd]; nlinarith, by linarith⟩
      ⟨le_rfl, by rw [hd]; nlinarith⟩
  have hR₁ : ∀ i, ![r, r + δ, r] i ∈ Icc (r * (1 - dlt 1)) (r + δ) :=
    vals_mem ⟨by rw [hd]; nlinarith, by linarith⟩ ⟨by rw [hd]; nlinarith, le_rfl⟩
      ⟨by rw [hd]; nlinarith, by linarith⟩
  have hpos : 0 < r * (1 - dlt 1) := by rw [hd]; nlinarith
  have hR₀p : ∀ i, 0 < ![r, r, r * (1 - dlt 1)] i := vals_pos hr hr hpos
  have hR₁p : ∀ i, 0 < ![r, r + δ, r] i := vals_pos hr (by linarith) hr
  have hdet : ∀ u ∈ Icc (0 : ℝ) 1, det (itp ![0, π / 2, π] ![0, π, π / 2] u)
      (itp ![r, r, r * (1 - dlt 1)] ![r, r + δ, r] u) ≠ 0 := by
    intro u hu
    have : det (itp ![0, π / 2, π] ![0, π, π / 2] u)
        (itp ![r, r, r * (1 - dlt 1)] ![r, r + δ, r] u) =
        -(π / 2 * r * dlt 1 * (1 + u) * (1 - u) + π * δ * u * (1 - u / 2)) := by
      simp [det, itp]; ring
    rw [this, hd]
    obtain ⟨h0, h1⟩ := hu
    have : 0 < π / 2 * r * (1 / 4) * (1 + u) * (1 - u) + π * δ * u * (1 - u / 2) := by
      rcases le_or_gt u (1 / 2) with h | h
      · have : 0 < π / 2 * r * (1 / 4) * (1 + u) * (1 - u) := by
          apply mul_pos (by positivity) (by linarith)
        have : 0 ≤ π * δ * u * (1 - u / 2) := by
          apply mul_nonneg (by positivity) (by linarith)
        linarith
      · have : 0 ≤ π / 2 * r * (1 / 4) * (1 + u) * (1 - u) := by
          apply mul_nonneg (by positivity) (by linarith)
        have : 0 < π * δ * u * (1 - u / 2) := by
          apply mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
        linarith
    linarith
  have hc₃inj : Function.Injective c₃ := by
    intro x y h
    apply pt_inj c _ _ hA₁ hR₁p (by simpa [itp_one] using hdet 1 ⟨zero_le_one, le_rfl⟩)
    exact (hx₃ x).symm.trans ((congrArg (fun p => (S₂.Q.chart p : ℂ)) h).trans (hx₃ y))
  obtain ⟨c', hc', hiso'⟩ := hC1 c₃ ((hS _).1 c₃ hc₃) (hinj1.comp hc₃inj)
  have := (hL.2.2.2 S₁.Q.toExtendedSurface).2
  refine finish hL hS hM _ _ _ hinj hI cD c' hcD hc' (Relation.ReflTransGen.head ?_ hiso')
  let G : C(F ⁻¹' modelSurface (m + 1), S₁.Q.carrier) :=
    ⟨fun z => S₁.Q.chart.symm ⟨F z, z.2⟩, S₁.Q.chart.symm.continuous.comp
      (Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _)⟩
  have hG : Function.Injective G := by
    intro a b h
    have := S₁.Q.chart.symm.injective h
    exact Subtype.ext (F.injective (congrArg Subtype.val this))
  refine polar_iso _ G hG c ![0, π / 2, π] ![0, π, π / 2] ![r, r, r * (1 - dlt 1)]
    ![r, r + δ, r] hA₀ hA₁ hR₀p hR₁p hdet ?_ _ _ ?_ ?_
  · intro u hu x
    have hl := lin_mem _ _ _ (itp_mem _ _ _ _ u hu hR₀ hR₁) x
    have hn := norm_pt c (itp ![0, π / 2, π] ![0, π, π / 2] u) _ x (by linarith [hl.1])
    show F _ ∈ modelSurface (m + 1)
    rw [← hIm]
    refine ⟨_, ?_, rfl⟩
    rcases le_or_gt (lin (itp ![r, r, r * (1 - dlt 1)] ![r, r + δ, r] u) x) r with h | h
    · right; rw [Metric.mem_closedBall, dist_eq_norm, hn]; exact h
    · left; exact mem_last m _ (by rw [hn]; exact h.le) (by rw [hn]; exact hl.2)
  · intro x h
    simp only [G, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [Homeomorph.symm_apply_eq]; apply Subtype.ext
    show F _ = _
    rw [hcap.2, hxD]
    congr 1
    have : lin ![r, r, r * (1 - dlt 1)] x = r * lin ![1, 1, 1 - dlt 1] x := by
      simp [lin]; ring
    rw [pt, this]; push_cast; ring
  · intro x h
    simp only [G, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [Homeomorph.symm_apply_eq]; apply Subtype.ext
    show F _ = _
    rw [hcap.1, hx₃]

end CapClause

theorem capClause2 : IsoLaws → Shrink → MapCrit → TameEx → RealFacts → KnGood → ModelCover →
    CapClause2 := by
  intro hL hS hM hT hRF hKG _ m S₂ S₁ D F g hF hIm hcap
  obtain ⟨hinj1, hC1⟩ := CapClause.part1 hL hS hM hT hRF hKG m S₂ S₁ F
    (g.comp ⟨Sum.inl, continuous_inl⟩) hF hcap.1
  exact ⟨hC1, CapClause.part2 hL hS hM hT hRF hKG m S₂ S₁ D F g hIm hcap hC1 hinj1⟩

end StandardSurfaceConstruction

end
