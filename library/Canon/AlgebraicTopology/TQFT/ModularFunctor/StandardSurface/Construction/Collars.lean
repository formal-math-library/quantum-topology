import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Collars
variable {n : ℕ}

/-- the diagonal weight of square m -/
def dW (m : Fin 4) (u s : ℝ) : ℝ := if (m : ℕ) < 2 then min u s else max 0 (u + s - 1)
def ind (v y : Vx n) : ℝ := if y = v then 1 else 0
def wf (j : Fin n) (m : Fin 4) (a b c d : ℝ) : Vx n → ℝ := fun y =>
  a * ind (vB j m) y + b * ind (vB j (m + 1)) y + c * ind (vI j m) y + d * ind (vI j (m + 1)) y

lemma sum_wf {E : Type*} [AddCommGroup E] [Module ℝ E] (vtx : Vx n → E) (j : Fin n) (m : Fin 4)
    (a b c d : ℝ) : ∑ y, wf j m a b c d y • vtx y = a • vtx (vB j m) +
      b • vtx (vB j (m + 1)) + c • vtx (vI j m) + d • vtx (vI j (m + 1)) := by
  simp [wf, ind, add_smul, Finset.sum_add_distrib, ite_smul]

lemma sum_wf' (j : Fin n) (m : Fin 4) (a b c d : ℝ) : ∑ y, wf j m a b c d y = a + b + c + d := by
  simp [wf, ind, Finset.sum_add_distrib]

lemma wf_nn (j : Fin n) (m : Fin 4) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (y : Vx n) : 0 ≤ wf j m a b c d y := by
  unfold wf ind; split_ifs <;> positivity

lemma wf_B1 (j : Fin n) (m : Fin 4) (a b c d : ℝ) : wf j m a b c d (vB j (m + 1)) = b := by
  simp [wf, ind, vB, vI]
lemma wf_B0 (j : Fin n) (m : Fin 4) (a b c d : ℝ) : wf j m a b c d (vB j m) = a := by
  simp [wf, ind, vB, vI]
lemma wf_I0 (j : Fin n) (m : Fin 4) (a b c d : ℝ) : wf j m a b c d (vI j m) = c := by
  simp [wf, ind, vB, vI]
lemma wf_I1 (j : Fin n) (m : Fin 4) (a b c d : ℝ) : wf j m a b c d (vI j (m + 1)) = d := by
  simp [wf, ind, vB, vI]

lemma noDiag1 {p q r : Vx n} (h : Gen n p q r) (j : Fin n) (m : Fin 4) (hm : (m : ℕ) < 2)
    (h1 : vB j (m + 1) = p ∨ vB j (m + 1) = q ∨ vB j (m + 1) = r)
    (h2 : vI j m = p ∨ vI j m = q ∨ vI j m = r) : False := by
  cases h <;> simp [vB, vI, vF, vK, vS, Fin.ext_iff, Fin.val_add] at h1 h2 hm ⊢ <;> omega

lemma noDiag2 {p q r : Vx n} (h : Gen n p q r) (j : Fin n) (m : Fin 4) (hm : 2 ≤ (m : ℕ))
    (h1 : vB j m = p ∨ vB j m = q ∨ vB j m = r)
    (h2 : vI j (m + 1) = p ∨ vI j (m + 1) = q ∨ vI j (m + 1) = r) : False := by
  cases h <;> simp [vB, vI, vF, vK, vS, Fin.ext_iff, Fin.val_add] at h1 h2 hm ⊢ <;> omega

lemma mem3 {f : Fin 3 → Vx n} {x : Vx n} (h : x ∈ range f) : x = f 0 ∨ x = f 1 ∨ x = f 2 := by
  obtain ⟨i, rfl⟩ := h; fin_cases i <;> simp

lemma noDiag1' {f : Fin 3 → Vx n} (hf : (Kn n).pos f) (j : Fin n) (m : Fin 4)
    (hm : (m : ℕ) < 2) (h1 : vB j (m + 1) ∈ range f) (h2 : vI j m ∈ range f) : False := by
  have e1 := mem3 h1; have e2 := mem3 h2
  rcases hf with h | h | h
  · exact noDiag1 h j m hm (by tauto) (by tauto)
  · exact noDiag1 h j m hm (by tauto) (by tauto)
  · exact noDiag1 h j m hm (by tauto) (by tauto)

lemma noDiag2' {f : Fin 3 → Vx n} (hf : (Kn n).pos f) (j : Fin n) (m : Fin 4)
    (hm : 2 ≤ (m : ℕ)) (h1 : vB j m ∈ range f) (h2 : vI j (m + 1) ∈ range f) : False := by
  have e1 := mem3 h1; have e2 := mem3 h2
  rcases hf with h | h | h
  · exact noDiag2 h j m hm (by tauto) (by tauto)
  · exact noDiag2 h j m hm (by tauto) (by tauto)
  · exact noDiag2 h j m hm (by tauto) (by tauto)

/-- the weights of the point (u, s) of square m on B m, B (m + 1), I m, I (m + 1) -/
def wa (m : Fin 4) (u s : ℝ) : ℝ := 1 - u - s + dW m u s
def wb (m : Fin 4) (u s : ℝ) : ℝ := u - dW m u s
def wc (m : Fin 4) (u s : ℝ) : ℝ := s - dW m u s

lemma w_nn (m : Fin 4) {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ wa m u s ∧ 0 ≤ wb m u s ∧ 0 ≤ wc m u s ∧ 0 ≤ dW m u s := by
  obtain ⟨hu0, hu1⟩ := hu; obtain ⟨hs0, hs1⟩ := hs
  unfold wa wb wc dW
  split_ifs
  · rcases le_total u s with h | h
    · simp only [min_eq_left h]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · simp only [min_eq_right h]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rcases le_total (u + s - 1) 0 with h | h
    · simp only [max_eq_left h]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · simp only [max_eq_right h]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma w_supp (j : Fin n) (m : Fin 4) {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ f, (Kn n).pos f ∧
      ∀ v, v ∉ range f → wf j m (wa m u s) (wb m u s) (wc m u s) (dW m u s) v = 0 := by
  obtain ⟨hu0, hu1⟩ := hu; obtain ⟨hs0, hs1⟩ := hs
  by_cases hm : (m : ℕ) < 2
  · rcases le_total s u with h | h
    · refine ⟨![vB j m, vB j (m + 1), vI j (m + 1)], Or.inl (Gen.c1 j m hm), fun v hv => ?_⟩
      have h0 : v ≠ vB j m := fun e => hv ⟨0, e.symm⟩
      have h1 : v ≠ vB j (m + 1) := fun e => hv ⟨1, e.symm⟩
      have h2 : v ≠ vI j (m + 1) := fun e => hv ⟨2, e.symm⟩
      have : wc m u s = 0 := by simp [wc, dW, hm, min_eq_right h]
      simp [wf, ind, h0, h1, h2, this]
    · refine ⟨![vB j m, vI j (m + 1), vI j m], Or.inl (Gen.c2 j m hm), fun v hv => ?_⟩
      have h0 : v ≠ vB j m := fun e => hv ⟨0, e.symm⟩
      have h1 : v ≠ vI j (m + 1) := fun e => hv ⟨1, e.symm⟩
      have h2 : v ≠ vI j m := fun e => hv ⟨2, e.symm⟩
      have : wb m u s = 0 := by simp [wb, dW, hm, min_eq_left h]
      simp [wf, ind, h0, h1, h2, this]
  · have hm' : 2 ≤ (m : ℕ) := by omega
    rcases le_total (u + s - 1) 0 with h | h
    · refine ⟨![vB j m, vB j (m + 1), vI j m], Or.inl (Gen.c3 j m hm'), fun v hv => ?_⟩
      have h0 : v ≠ vB j m := fun e => hv ⟨0, e.symm⟩
      have h1 : v ≠ vB j (m + 1) := fun e => hv ⟨1, e.symm⟩
      have h2 : v ≠ vI j m := fun e => hv ⟨2, e.symm⟩
      have : dW m u s = 0 := by simp [dW, hm, max_eq_left h]
      simp [wf, ind, h0, h1, h2, this]
    · refine ⟨![vB j (m + 1), vI j (m + 1), vI j m], Or.inl (Gen.c4 j m hm'), fun v hv => ?_⟩
      have h0 : v ≠ vB j (m + 1) := fun e => hv ⟨0, e.symm⟩
      have h1 : v ≠ vI j (m + 1) := fun e => hv ⟨1, e.symm⟩
      have h2 : v ≠ vI j m := fun e => hv ⟨2, e.symm⟩
      have : wa m u s = 0 := by simp [wa, dW, hm, max_eq_right h]; ring
      simp [wf, ind, h0, h1, h2, this]

/-- recovering the diagonal weight -/
lemma dW_eq (m : Fin 4) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) (h1 : (m : ℕ) < 2 → b = 0 ∨ c = 0)
    (h2 : 2 ≤ (m : ℕ) → a = 0 ∨ d = 0) : dW m (b + d) (c + d) = d := by
  unfold dW
  split_ifs with hm
  · rcases h1 hm with h | h <;> subst h
    · simp [hc]
    · simp [hb]
  · rcases h2 (by omega) with h | h <;> subst h
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]

lemma glue (m : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    wa m 1 s = 0 ∧ wb m 1 s = 1 - s ∧ wc m 1 s = 0 ∧ dW m 1 s = s ∧
    wa (m + 1) 0 s = 1 - s ∧ wb (m + 1) 0 s = 0 ∧ wc (m + 1) 0 s = s ∧ dW (m + 1) 0 s = 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  have e1 : dW m 1 s = s := by
    unfold dW; split_ifs
    · exact min_eq_right hs1
    · rw [max_eq_right (by linarith)]; ring
  have e2 : dW (m + 1) 0 s = 0 := by
    unfold dW; split_ifs
    · exact min_eq_left hs0
    · exact max_eq_left (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wa, wb, wc, e1, e2] <;> ring

section real
variable {Y : ExtendedSurface}

/-- the point (u, s) of square m of collar j, as a vector -/
def sqV (R : Rz (Kn n) Y) (j : Fin n) (m : Fin 4) (u s : ℝ) : EuclideanSpace ℝ (Fin Y.pl.N) :=
  wa m u s • R.vtx (vB j m) + wb m u s • R.vtx (vB j (m + 1)) + wc m u s • R.vtx (vI j m) +
    dW m u s • R.vtx (vI j (m + 1))
def cl (s : ℝ) : ℝ := max 0 (min 1 s)
/-- the residue of k mod 4 -/
def zc (k : ℤ) : Fin 4 := ⟨(k % 4).toNat, by omega⟩
lemma zc_succ (k : ℤ) : zc (k + 1) = zc k + 1 := by
  simp only [zc, Fin.ext_iff, Fin.val_add]; simp only [Fin.val_one]; omega
lemma zc_four (k : ℤ) : zc (k + 4) = zc k := by simp only [zc, Fin.ext_iff]; omega
lemma zc_nat (m : Fin 4) : zc ((m : ℕ) : ℤ) = m := by
  simp only [zc, Fin.ext_iff]; omega
def fl (θ : ℝ) : Fin 4 := zc ⌊θ⌋
/-- the collar coordinates, as a vector -/
def thV (R : Rz (Kn n) Y) (j : Fin n) (θ s : ℝ) : EuclideanSpace ℝ (Fin Y.pl.N) :=
  sqV R j (fl θ) (Int.fract θ) (cl s)

lemma cl_mem (s : ℝ) : cl s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cl_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : cl s = s := by
  simp [cl, hs.1, hs.2]
lemma fract_mem (θ : ℝ) : Int.fract θ ∈ Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩

lemma sqV_glue (R : Rz (Kn n) Y) (j : Fin n) (m : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sqV R j (m + 1) 0 s = sqV R j m 1 s := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := glue m hs
  simp only [sqV, e1, e2, e3, e4, e5, e6, e7, e8, zero_smul, add_zero, zero_add]

lemma thV_strip (R : Rz (Kn n) Y) (j : Fin n) (k : ℤ) {θ : ℝ} (s : ℝ)
    (hθ : θ ∈ Icc (k : ℝ) (k + 1)) : thV R j θ s = sqV R j (zc k) (θ - k) (cl s) := by
  obtain ⟨h0, h1⟩ := hθ
  rcases h1.lt_or_eq with h | h
  · have hf : ⌊θ⌋ = k := Int.floor_eq_iff.2 ⟨h0, h⟩
    simp [thV, fl, Int.fract, hf]
  · have hf : ⌊θ⌋ = k + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (k + 1)
    have hfr : Int.fract θ = 0 := by rw [Int.fract, hf, h]; push_cast; ring
    rw [thV, fl, hf, hfr, h, add_sub_cancel_left, zc_succ]
    exact sqV_glue R j _ (cl_mem s)

lemma thV_sq (R : Rz (Kn n) Y) (j : Fin n) (m : Fin 4) {u : ℝ} (s : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) : thV R j ((m : ℕ) + u) s = sqV R j m u (cl s) := by
  have := thV_strip R j ((m : ℕ) : ℤ) s (θ := (m : ℕ) + u) (by
    push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  rw [this, zc_nat]; push_cast; simp

lemma thV_per (R : Rz (Kn n) Y) (j : Fin n) (θ s : ℝ) : thV R j (θ + 4) s = thV R j θ s := by
  have e : θ + 4 = θ + ((4 : ℤ) : ℝ) := by norm_num
  rw [thV, thV, fl, fl, e, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [zc_four]

lemma dW_cont (m : Fin 4) : Continuous fun q : ℝ × ℝ => dW m q.1 q.2 := by
  by_cases hm : (m : ℕ) < 2 <;> simp only [dW, hm, if_true, if_false] <;> fun_prop

lemma sqV_cont (R : Rz (Kn n) Y) (j : Fin n) (m : Fin 4) :
    Continuous fun q : ℝ × ℝ => sqV R j m q.1 q.2 := by
  have := dW_cont m
  simp only [sqV, wa, wb, wc]; fun_prop

lemma thV_cont (R : Rz (Kn n) Y) (j : Fin n) : Continuous fun q : ℝ × ℝ => thV R j q.1 q.2 := by
  have hl : Filter.Tendsto (fun k : ℤ => (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_intCast_atTop_atTop
  have hu : Filter.Tendsto (fun k : ℤ => (k : ℝ) + 1) Filter.atBot Filter.atBot := by
    refine Filter.tendsto_atBot.2 fun b => Filter.eventually_atBot.2 ⟨⌊b⌋ - 1, fun k hk => ?_⟩
    have h1 : (k : ℝ) ≤ (⌊b⌋ : ℝ) - 1 := by exact_mod_cast hk
    linarith [Int.floor_le b]
  refine ((locallyFinite_Icc_of_tendsto hl hu).prod_right fun _ => (univ : Set ℝ)).continuous
    ?_ (fun k => isClosed_Icc.prod isClosed_univ) fun k => ?_
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ⟨⌊q.1⌋, ?_, mem_univ _⟩
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have hg : Continuous fun q : ℝ × ℝ => ((q.1 - k, cl q.2) : ℝ × ℝ) := by
      unfold cl; fun_prop
    have hc := (sqV_cont R j (zc k)).comp hg
    exact hc.continuousOn.congr fun q hq => thV_strip R j k q.2 hq.1

end real

lemma sqV_mem (hRF : RealFacts) (hG : (Kn n).Good) {Y : ExtendedSurface} (R : Rz (Kn n) Y)
    (j : Fin n) (m : Fin 4) {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    sqV R j m u s ∈ Y.pl.complex.space := by
  obtain ⟨-, F2, -⟩ := hRF _ _ (Kn n) Y R hG
  obtain ⟨h1, h2, h3, h4⟩ := w_nn m hu hs
  obtain ⟨f, hf, hsupp⟩ := w_supp j m hu hs
  have hsum : wa m u s + wb m u s + wc m u s + dW m u s = 1 := by simp only [wa, wb, wc]; ring
  obtain ⟨x, -, -, hx⟩ := F2 _ f (wf_nn j m h1 h2 h3 h4) (by rw [sum_wf', hsum]) hf hsupp
  rw [sum_wf] at hx
  rw [sqV, ← hx]; exact (Y.pl.homeo.symm x).2

/-- the collar coordinates -/
def kap (hRF : RealFacts) (hG : (Kn n).Good) {Y : ExtendedSurface} (R : Rz (Kn n) Y)
    (j : Fin n) (θ s : ℝ) : Y.carrier :=
  Y.pl.homeo ⟨thV R j θ s, sqV_mem hRF hG R j _ (fract_mem θ) (cl_mem s)⟩

end Collars

open StandardSurfaceConstruction.Collars in
theorem collarEx : RealFacts → KnGood → CollarEx := by
  intro hRF KG n Y R hn
  have hG := (KG n hn).1
  obtain ⟨F1, -, -, F4, -⟩ := hRF _ _ (Kn n) Y R hG
  refine ⟨kap hRF hG R, fun j => ?_, fun j m a b c d x hx => ?_, fun j θ s => ?_,
    fun j m u s hu hs => ?_⟩
  · refine Continuous.continuousOn ?_
    exact Y.pl.homeo.continuous.comp ((thV_cont R j).subtype_mk _)
  · obtain ⟨ha, hb, hc, hd, hs, hxv⟩ := hx
    have hw : R.IsPt x (wf j m a b c d) :=
      ⟨wf_nn j m ha hb hc hd, by rw [sum_wf', hs], by rw [sum_wf]; exact hxv⟩
    obtain ⟨w, f, hw', hf, hsupp⟩ := F1 x
    obtain rfl := F4 x _ _ hw' hw
    have mem : ∀ v, wf j m a b c d v ≠ 0 → v ∈ range f := fun v hv => by
      by_contra h; exact hv (hsupp v h)
    have hd' : dW m (b + d) (c + d) = d := by
      refine dW_eq m ha hb hc hd hs (fun hm => ?_) (fun hm => ?_)
      · by_contra h; rw [not_or] at h
        exact noDiag1' hf j m hm (mem _ (by rw [wf_B1]; exact h.1))
          (mem _ (by rw [wf_I0]; exact h.2))
      · by_contra h; rw [not_or] at h
        exact noDiag2' hf j m hm (mem _ (by rw [wf_B0]; exact h.1))
          (mem _ (by rw [wf_I1]; exact h.2))
    have hu : b + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hs' : c + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [← Y.pl.homeo.apply_symm_apply x, kap]
    congr 1; apply Subtype.ext
    rw [hxv]; show _ = thV R j _ _
    rw [add_assoc ((m : ℕ) : ℝ) b d, thV_sq R j m _ hu, cl_eq hs', sqV, wa, wb, wc, hd']
    congr 4 <;> linarith
  · unfold kap; congr 1; exact Subtype.ext (thV_per R j θ s)
  · obtain ⟨h1, h2, h3, h4⟩ := w_nn m hu hs
    have hsum : wa m u s + wb m u s + wc m u s + dW m u s = 1 := by simp only [wa, wb, wc]; ring
    refine ⟨wa m u s, wb m u s, wc m u s, dW m u s, ⟨h1, h2, h3, h4, hsum, ?_⟩,
      by simp [wb], by simp [wc]⟩
    rw [kap, Homeomorph.symm_apply_apply]; show thV R j _ _ = _
    rw [thV_sq R j m s hu, cl_eq hs, sqV]

end StandardSurfaceConstruction

end
