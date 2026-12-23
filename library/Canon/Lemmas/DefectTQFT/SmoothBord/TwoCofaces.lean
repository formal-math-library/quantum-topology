/-
Simplices of codimension one in an oriented stratum have two cofaces.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex

/-!
# Cofaces in an oriented stratum

Where a stratum of a labelled complex with signs has an oriented topological chart, every simplex of
codimension one lies in exactly two simplices of the stratum, and their signs are opposite on it.

## Main definition and results

* `DefectTQFT.StratifiedComplex.foldCoords`: coordinates on two simplices with a common facet.
* `DefectTQFT.StratifiedComplex.IsPart.exists_injOn`: coordinates of the complex in a chart.
* `DefectTQFT.StratifiedComplex.IsOriented.hasTwoCofaces`
-/

open Filter Topology SignedModel Finset

universe u

namespace DefectTQFT.StratifiedComplex

variable {F : Finset ℕ} {d m : ℕ}

/-- The listing of a simplex with a new vertex at the end has the sign that sorts it. -/
theorem frameDet_snoc_single {k : ℕ} (hF : F.card = k) (hd : d ∉ F)
    (hT : (insert d F).card = k + 1) : frameDet (insert d F) hT
      (Fin.snoc (fun j => Pi.single (F.orderEmbOfFin hF j) 1) (Pi.single d 1)) =
        sign (shuffleSign F {d}) := by
  subst hF
  refine (sideDet_single (g := fun l => Pi.single l 1) (f := F) rfl hd hT fun j l hl =>
    Pi.single_eq_of_ne (fun h : l = _ => hl (h ▸ orderEmbOfFin_mem F rfl j)) 1).trans ?_
  have : frameDet F rfl (fun j => Pi.single (F.orderEmbOfFin rfl j) 1) = 1 := by
    refine Eq.trans (congrArg Matrix.det ?_) Matrix.det_one
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, Pi.single_apply,
      (F.orderEmbOfFin rfl).injective.eq_iff, eq_comm]
  rw [this, mul_one]
  rfl

/-- Beside a simplex of codimension one the coordinates of a coface are an affine function of those
of the simplex, without its first vertex, and the new coordinate with a sign. -/
theorem exists_affine_side (hF : F.card = m + 1) (hd : d ∉ F)
    (hT : (insert d F).card = m + 1 + 1) (κ : ℤˣ) :
    ∃ A : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ,
      (∀ v, HasLocalDegree (κ * shuffleSign F {d}) A v) ∧
        ∀ y : ℕ → ℝ, ∑ v ∈ insert d F, y v = 1 → simplexCoords hT y =
          A (Fin.snoc (fun i : Fin m => y (F.orderEmbOfFin hF i.succ)) (sign κ * y d)) := by
  let ℓ : Fin (m + 1 + 1) → ℕ := Fin.snoc (F.orderEmbOfFin hF) d
  let M : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
    Matrix.of fun a b => (Pi.single (ℓ a) 1 : ℕ → ℝ) ((insert d F).orderEmbOfFin hT b)
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun a b => M a.succ b.succ - M 0 b.succ
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal (Fin.snoc (fun _ => 1) (sign κ))
  have hℓ (g : ℕ → ℝ) : ∑ a, g (ℓ a) = ∑ v ∈ insert d F, g v := by
    rw [Fin.sum_univ_castSucc, sum_insert hd, add_comm, ← sum_orderEmbOfFin hF g]
    simp [ℓ]
  have hmem (a) : ℓ a ∈ insert d F := by
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [ℓ]
    · simp [ℓ, orderEmbOfFin_mem]
  have hdet : N.det = sign (shuffleSign F {d}) := by
    refine (det_eq_det_sub fun a => ?_).symm.trans
      (Eq.trans (congrArg Matrix.det ?_) (frameDet_snoc_single hF hd hT))
    · exact (sum_orderEmbOfFin hT (Pi.single (ℓ a) (1 : ℝ))).trans (by simp [hmem a])
    · ext a b
      refine Fin.lastCases ?_ (fun a => ?_) a <;> simp [M, ℓ]
  have hD : D.det = sign κ := by
    rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp
  have hss (σ : ℤˣ) : sign σ * sign σ = 1 := sign_mul_self σ
  refine ⟨_, hasLocalDegree_affine (M := N.transpose * D) (b := fun b => M 0 b.succ) ?_,
    fun y hy => funext fun b => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_transpose, hdet, hD, sign_mul]
    nlinarith [hss κ, hss (shuffleSign F {d})]
  · have h1 : D.mulVec (Fin.snoc (fun i : Fin m => y (F.orderEmbOfFin hF i.succ)) (sign κ * y d)) =
        fun i => y (ℓ i.succ) := by
      ext i
      rw [Matrix.mulVec_diagonal]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, ← mul_assoc, hss, one_mul, Fin.succ_last]
        exact congrArg y (Fin.snoc_last (α := fun _ => ℕ) d _).symm
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, one_mul, Fin.succ_castSucc]
        exact congrArg y (Fin.snoc_castSucc (α := fun _ => ℕ) d _ i.succ).symm
    have h2 : simplexCoords hT y b = ∑ a, y (ℓ a) * M a b.succ := by
      refine Eq.trans ?_ (hℓ fun v =>
        y v * (Pi.single v 1 : ℕ → ℝ) ((insert d F).orderEmbOfFin hT b.succ)).symm
      rw [sum_eq_single _ (fun v _ hv => by rw [Pi.single_eq_of_ne hv.symm, mul_zero])
          fun h => absurd (orderEmbOfFin_mem _ hT b.succ) h]
      simp [simplexCoords]
    have h3 : y (ℓ 0) = 1 - ∑ i : Fin (m + 1), y (ℓ i.succ) := by
      rw [← hy, ← hℓ y, Fin.sum_univ_succ]
      ring
    rw [h2, Fin.sum_univ_succ, h3, ← Matrix.mulVec_mulVec, h1]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, N, Matrix.of_apply,
      sub_mul, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl fun i _ => mul_comm (y (ℓ (Fin.succ i))) _]
    ring


variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {a b : ℕ}

/-- The coordinates of a simplex, without its first vertex, and the difference of two new
coordinates. -/
def foldCoords (hF : F.card = m + 1) (a b : ℕ) (y : ℕ → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun i : Fin m => y (F.orderEmbOfFin hF i.succ)) (y a - y b)

theorem continuous_foldCoords (hF : F.card = m + 1) :
    Continuous fun x : P.Space => foldCoords hF a b x.1 := by
  have h (v : ℕ) : Continuous fun x : P.Space => x.1 v :=
    (continuous_apply v).comp continuous_subtype_val
  exact Continuous.finSnoc (continuous_pi fun i => h _) ((h a).sub (h b))

/-- On two simplices with a common facet these are coordinates. -/
theorem eq_of_foldCoords_eq (hF : F.card = m + 1) (hab : a ≠ b) (ha : a ∉ F) (hb : b ∉ F)
    (hFP : F ∈ P.faces) {x y : P.Space}
    (hx : P.support x.1 ⊆ insert a F ∨ P.support x.1 ⊆ insert b F)
    (hy : P.support y.1 ⊆ insert a F ∨ P.support y.1 ⊆ insert b F)
    (h : foldCoords hF a b x.1 = foldCoords hF a b y.1) : x = y := by
  have hz {x : P.Space} (hx : P.support x.1 ⊆ insert a F ∨ P.support x.1 ⊆ insert b F) :
      (x.1 a = 0 ∨ x.1 b = 0) ∧ ∀ v ∉ F, v ≠ a → v ≠ b → x.1 v = 0 := by
    rcases hx with hx | hx
    · exact ⟨.inr (eq_zero_of_support_subset x hx (by simp [hab.symm, hb])), fun v hv hva _ =>
        eq_zero_of_support_subset x hx (by simp [hv, hva])⟩
    · exact ⟨.inl (eq_zero_of_support_subset x hx (by simp [hab, ha])), fun v hv _ hvb =>
        eq_zero_of_support_subset x hx (by simp [hv, hvb])⟩
  have hlast : x.1 a - x.1 b = y.1 a - y.1 b := by
    simpa [foldCoords] using congrFun h (Fin.last m)
  have hab' : x.1 a = y.1 a ∧ x.1 b = y.1 b := by
    have h1 := x.2.1 a
    have h2 := x.2.1 b
    have h3 := y.2.1 a
    have h4 := y.2.1 b
    rcases (hz hx).1 with h5 | h5 <;> rcases (hz hy).1 with h6 | h6 <;> constructor <;> linarith
  have hne : ∀ v, v ≠ F.orderEmbOfFin hF 0 → x.1 v = y.1 v := fun v hv => by
    by_cases hvF : v ∈ F
    · obtain ⟨j, rfl⟩ := (range_orderEmbOfFin F hF).ge hvF
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : j = 0 => hv (h ▸ rfl)
      simpa [foldCoords] using congrFun h i.castSucc
    · rcases eq_or_ne v a with rfl | hva
      · exact hab'.1
      rcases eq_or_ne v b with rfl | hvb
      · exact hab'.2
      rw [(hz hx).2 v hvF hva hvb, (hz hy).2 v hvF hva hvb]
  refine Subtype.ext (funext fun v => ?_)
  rcases eq_or_ne v (F.orderEmbOfFin hF 0) with rfl | hv
  · have h0 := subset_vertexFinset hFP (orderEmbOfFin_mem F hF 0)
    have h1 := x.2.2.2.2.trans y.2.2.2.2.symm
    rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0,
      sum_congr rfl fun v hv => hne v (ne_of_mem_erase hv)] at h1
    exact add_right_cancel h1
  · exact hne v hv

/-- Near a point inside the common facet they take all values. -/
theorem exists_foldPoint (hF : F.card = m + 1) (hab : a ≠ b) (ha : a ∉ F) (hb : b ∉ F)
    (haP : insert a F ∈ P.faces) (hbP : insert b F ∈ P.faces) {x₀ : P.Space}
    (hx₀ : P.support x₀.1 = F) :
    ∃ (U : Set (Fin (m + 1) → ℝ)) (γ : (Fin (m + 1) → ℝ) → P.Space), IsOpen U ∧
      foldCoords hF a b x₀.1 ∈ U ∧ ContinuousOn γ U ∧ ∀ p ∈ U, foldCoords hF a b (γ p).1 = p ∧
        (P.support (γ p).1 = F ∨ P.support (γ p).1 = insert a F ∨
          P.support (γ p).1 = insert b F) := by
  let r (p : Fin (m + 1) → ℝ) : ℝ := p (Fin.last m)
  let q (p : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
    Fin.cons (1 - ∑ i : Fin m, p i.castSucc - |r p|) fun i => p i.castSucc
  let w (p : Fin (m + 1) → ℝ) (v : ℕ) : ℝ := (∑ i, if F.orderEmbOfFin hF i = v then q p i else 0) +
    ((if v = a then max (r p) 0 else 0) + if v = b then max (-r p) 0 else 0)
  have hr : Continuous r := continuous_apply _
  have hq : Continuous q := by
    refine continuous_pi (Fin.cases ?_ fun i => continuous_apply _)
    simp only [q, Fin.cons_zero]
    fun_prop
  have hw : Continuous w := by
    refine continuous_pi fun v => (continuous_finsetSum _ fun i _ => ?_).add (.add ?_ ?_)
    · split_ifs
      exacts [(continuous_apply i).comp hq, continuous_const]
    · split_ifs
      exacts [hr.max continuous_const, continuous_const]
    · split_ifs
      exacts [hr.neg.max continuous_const, continuous_const]
  have hwF (p) (i) : w p (F.orderEmbOfFin hF i) = q p i := by
    have h1 : F.orderEmbOfFin hF i ≠ a := fun h => ha (h ▸ orderEmbOfFin_mem F hF i)
    have h2 : F.orderEmbOfFin hF i ≠ b := fun h => hb (h ▸ orderEmbOfFin_mem F hF i)
    simp only [w, if_neg h1, if_neg h2, add_zero, (F.orderEmbOfFin hF).injective.eq_iff]
    simp
  have hw0 (p) {v : ℕ} (hv : v ∉ F) :
      w p v = (if v = a then max (r p) 0 else 0) + if v = b then max (-r p) 0 else 0 := by
    refine add_eq_right.2 (sum_eq_zero fun i _ => if_neg fun h : F.orderEmbOfFin hF i = v => ?_)
    exact hv (h ▸ orderEmbOfFin_mem F hF i)
  have hwa (p) : w p a = max (r p) 0 := by rw [hw0 p ha, if_pos rfl, if_neg hab, add_zero]
  have hwb (p) : w p b = max (-r p) 0 := by rw [hw0 p hb, if_pos rfl, if_neg hab.symm, zero_add]
  have hsum (p) : ∑ i, q p i = 1 - |r p| := by
    rw [Fin.sum_univ_succ]
    simp only [q, Fin.cons_zero, Fin.cons_succ]
    ring
  -- the point with the given coordinates
  have hγ : ∀ p ∈ {p | ∀ i, 0 < q p i}, ∃ x : P.Space, x.1 = w p ∧
      (P.support x.1 = F ∨ P.support x.1 = insert a F ∨ P.support x.1 = insert b F) := by
    intro p hp
    have hpos : ∀ v ∈ F, 0 < w p v := fun v hv => by
      obtain ⟨i, rfl⟩ := (range_orderEmbOfFin F hF).ge hv
      exact (hp i).trans_eq (hwF p i).symm
    have key {d : ℕ} (hd : d ∉ F) (hdP : insert d F ∈ P.faces) (hwd : w p d = |r p|)
        (h0 : ∀ v ∉ insert d F, w p v = 0) : ∃ x : P.Space, x.1 = w p ∧
          (P.support x.1 = F ∨ P.support x.1 = insert d F) := by
      have hm : w p ∈ P.points := mem_points_of_mem_faces hdP (fun v => ?_) h0 ?_
      · refine ⟨⟨_, hm⟩, rfl, ?_⟩
        rcases eq_or_ne (r p) 0 with hr0 | hr0
        · left
          ext v
          rw [← ne_zero_iff_mem_support ⟨_, hm⟩]
          refine ⟨fun h => by_contra fun hv => h ?_, fun hv => (hpos v hv).ne'⟩
          rcases eq_or_ne v d with rfl | hvd
          · exact hwd.trans (by rw [hr0, abs_zero])
          · exact h0 v (by simp [hv, hvd])
        · right
          ext v
          rw [← ne_zero_iff_mem_support ⟨_, hm⟩]
          refine ⟨fun h => by_contra fun hv => h (h0 v hv), fun hv => ?_⟩
          rcases mem_insert.1 hv with rfl | hv
          · exact hwd.trans_ne (abs_ne_zero.2 hr0)
          · exact (hpos v hv).ne'
      · by_cases hv : v ∈ insert d F
        · rcases mem_insert.1 hv with rfl | hv
          · exact (abs_nonneg _).trans_eq hwd.symm
          · exact (hpos v hv).le
        · exact (h0 v hv).ge
      · rw [sum_insert hd, hwd, ← sum_orderEmbOfFin hF, sum_congr rfl fun i _ => hwF p i, hsum]
        ring
    rcases le_total 0 (r p) with h | h
    · obtain ⟨x, hx, hs⟩ := key ha haP (by rw [hwa, max_eq_left h, abs_of_nonneg h]) fun v hv => by
        simp only [mem_insert, not_or] at hv
        rw [hw0 p hv.2, if_neg hv.1, max_eq_right (neg_nonpos.2 h), ite_self, add_zero]
      exact ⟨x, hx, hs.imp_right .inl⟩
    · obtain ⟨x, hx, hs⟩ := key hb hbP (by
        rw [hwb, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]) fun v hv => by
          simp only [mem_insert, not_or] at hv
          rw [hw0 p hv.2, if_neg hv.1, max_eq_right h, ite_self, add_zero]
      exact ⟨x, hx, hs.imp_right .inr⟩
  have : Nonempty P.Space := ⟨x₀⟩
  choose! γ hγw hγs using hγ
  refine ⟨{p | ∀ i, 0 < q p i}, γ, ?_, ?_, ?_, fun p hp => ⟨funext fun i => ?_, hγs p hp⟩⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp hq)
  · have h0 {v : ℕ} (hv : v ∉ F) : x₀.1 v = 0 := eq_zero_of_support_subset x₀ hx₀.le hv
    have hpos (i) : 0 < x₀.1 (F.orderEmbOfFin hF i) := (x₀.2.1 _).lt_of_ne
      ((ne_zero_iff_mem_support x₀ _).2 (hx₀.symm ▸ orderEmbOfFin_mem F hF i)).symm
    have h1 := sum_eq_one P x₀ (subset_vertexFinset (hx₀ ▸ x₀.2.2.2.1 : F ∈ P.faces)) hx₀.le
    rw [← sum_orderEmbOfFin hF, Fin.sum_univ_succ] at h1
    refine Fin.cases ?_ fun i => ?_
    · simp only [q, r, foldCoords, Fin.cons_zero, Fin.snoc_castSucc, Fin.snoc_last, h0 ha, h0 hb,
        sub_zero, abs_zero]
      linarith [hpos 0]
    · simpa [q, foldCoords] using hpos i.succ
  · exact IsInducing.subtypeVal.continuousOn_iff.2 (hw.continuousOn.congr hγw)
  · rw [foldCoords, hγw p hp]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, hwa, hwb, max_zero_sub_max_neg_zero_eq_self]
    · rw [Fin.snoc_castSucc, hwF]
      rfl

/-- Points inside a simplex come close to every point of its faces. -/
theorem frequently_support_eq {s : Finset ℕ} (hs : s ∈ P.faces) {x : P.Space}
    (hx : P.support x.1 ⊆ s) : ∃ᶠ y in 𝓝 x, P.support y.1 = s := by
  obtain ⟨w, hw⟩ := exists_support_eq hs
  have h0 (t : ℝ) {v : ℕ} (hv : v ∉ s) : ((1 - t) • x.1 + t • w.1) v = 0 := by
    simp [eq_zero_of_support_subset x hx hv, eq_zero_of_support_subset w hw.le hv]
  have hm (t : unitInterval) : (1 - (t : ℝ)) • x.1 + (t : ℝ) • w.1 ∈ P.points := by
    refine mem_points_of_mem_faces hs (fun v => ?_) (fun v => h0 t) ?_
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (x.2.1 v)) (mul_nonneg t.2.1 (w.2.1 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        sum_eq_one P x (subset_vertexFinset hs) hx, sum_eq_one P w (subset_vertexFinset hs) hw.le]
      ring
  let y (t : unitInterval) : P.Space := ⟨_, hm t⟩
  have hy : Continuous y := by fun_prop
  have hy0 : y 0 = x := Subtype.ext (by simp [y])
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have h1 : ∀ᶠ t in 𝓝[>] (0 : unitInterval), P.support (y t).1 = s := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext v
    rw [← ne_zero_iff_mem_support]
    refine ⟨fun h => by_contra fun hv => h (h0 t hv), fun hv => ne_of_gt ?_⟩
    have hwv : 0 < w.1 v := (w.2.1 v).lt_of_ne ((ne_zero_iff_mem_support w v).2 (hw ▸ hv)).symm
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) (x.2.1 v)) (mul_pos ht hwv)
  exact hy0 ▸ (hy.tendsto 0).frequently (h1.frequently.filter_mono nhdsWithin_le_nhds)

section Charts

variable {k i : ℕ} {Z : Type*} [TopologicalSpace Z] {f : Z → P.Space} {C : Set (Fin k → ℝ)} {z : Z}

/-- Coordinates of the complex near a point of a part are injective continuous functions of a chart
of the part. -/
theorem IsPart.exists_injOn {l : ℕ} (hf : P.IsPart i f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) {q : P.Space → Fin l → ℝ} (hq : Continuous q)
    {W : Set P.Space} (hW : ∀ᶠ y in 𝓝 z, f y ∈ W) (hqW : Set.InjOn q W) :
    ∃ (U : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Fin l → ℝ), IsOpen U ∧
      ((e z).2 : Fin k → ℝ) ∈ U ∧ ContinuousOn g U ∧ Set.InjOn g U ∧
        (∀ v ∈ U, ∃ y, f y ∈ W ∧ g v = q (f y)) ∧ ∀ᶠ y in 𝓝 z, q (f y) = g (e y).2 := by
  obtain ⟨U, γ, hU, hzU, hc, hγ, hγe⟩ := exists_localInverse hz hi
  obtain ⟨V, hVs, hV, hzV⟩ := eventually_nhds_iff.1 hW
  refine ⟨U ∩ γ ⁻¹' V, fun v => q (f (γ v)), hc.isOpen_inter_preimage hU hV,
    ⟨hzU, by rwa [Set.mem_preimage, hγe z hz rfl]⟩,
    (hq.comp hf.continuous).comp_continuousOn (hc.mono Set.inter_subset_left),
    fun v hv w hw hvw => ?_, fun v hv => ⟨γ v, hVs _ hv.2, rfl⟩, ?_⟩
  · rw [← (hγ v hv.1).2, ← (hγ w hw.1).2, hf.injective (hqW (hVs _ hv.2) (hVs _ hw.2) hvw)]
  · filter_upwards [eventually_fst_eq hz] with y hy
    rw [hγe y hy.1 hy.2]

/-- A simplex of codimension one in a part with charts does not have all its cofaces on one side. -/
theorem IsPart.not_eventually_subset (hf : P.IsPart i f) (hF : F.card = m + 1)
    {C : Set (Fin (m + 1) → ℝ)} {e : OpenPartialHomeomorph Z (SignedModel C)} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin (m + 1) → ℝ) ∈ interior C) (hzF : P.support (f z).1 = F) (ha : a ∉ F) :
    ¬ ∀ᶠ y in 𝓝 z, P.support (f y).1 ⊆ insert a F := fun h => by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a F)
  simp only [mem_insert, not_or] at hb
  have hFP : F ∈ P.faces := hzF ▸ (f z).2.2.2.1
  obtain ⟨U, g, hU, hzU, hc, hg, hgU, hge⟩ := hf.exists_injOn hz hi
    (q := fun x => foldCoords hF a b x.1) (continuous_foldCoords hF)
    (W := {x | P.support x.1 ⊆ insert a F}) h fun x hx y hy =>
      eq_of_foldCoords_eq hF (Ne.symm hb.1) ha hb.2 hFP (.inl hx) (.inl hy)
  have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hc hg
  have h0 {v : ℕ} (hv : v ∉ F) : (f z).1 v = 0 := eq_zero_of_support_subset _ hzF.le hv
  let p (t : ℝ) : Fin (m + 1) → ℝ :=
    Fin.snoc (fun i : Fin m => (f z).1 (F.orderEmbOfFin hF i.succ)) t
  have hp : Continuous p := continuous_const.finSnoc continuous_id
  have hp0 : p 0 ∈ g '' U := ⟨_, hzU, by
    rw [← hge.self_of_nhds]
    simp [foldCoords, p, h0 ha, h0 hb.2]⟩
  obtain ⟨t, ht, ht0⟩ := (((hp.continuousAt.eventually (ho.mem_nhds hp0)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
  obtain ⟨v, hv, hvt⟩ := ht
  obtain ⟨y, hy, hgy⟩ := hgU v hv
  have h1 := congrFun (hgy.symm.trans hvt) (Fin.last m)
  simp only [foldCoords, p, Fin.snoc_last] at h1
  rw [eq_zero_of_support_subset (f y) hy (v := b) (by simp [hb]), sub_zero] at h1
  exact absurd ((f y).2.1 a) (by rw [h1]; exact not_le.2 ht0)

/-- Two cofaces of a simplex of codimension one form a chart of the part around its points. -/
theorem IsPart.exists_foldChart (hf : P.IsPart i f) (hF : F.card = m + 1) (hab : a ≠ b)
    (ha : P.IsCoface F a) (hb : P.IsCoface F b) (hzF : P.support (f z).1 = F) :
    ∃ (U : Set (Fin (m + 1) → ℝ)) (δ : (Fin (m + 1) → ℝ) → Z), IsOpen U ∧
      foldCoords hF a b (f z).1 ∈ U ∧ ContinuousOn δ U ∧ δ (foldCoords hF a b (f z).1) = z ∧
        ∀ p ∈ U, foldCoords hF a b (f (δ p)).1 = p ∧ (P.support (f (δ p)).1 = F ∨
          P.support (f (δ p)).1 = insert a F ∨ P.support (f (δ p)).1 = insert b F) := by
  have hFP : F ∈ P.faces := hzF ▸ (f z).2.2.2.1
  have hface {d : ℕ} (hd : P.IsCoface F d) : insert d F ∈ P.faces := by
    rw [mem_faces, hd.2]
    exact hFP
  obtain ⟨U, γ, hU, hzU, hc, hγ⟩ :=
    exists_foldPoint hF hab ha.1 hb.1 (hface ha) (hface hb) hzF
  have hlab : ∀ p ∈ U, ∃ y : P.indexSet i, y.1 = γ p := fun p hp => by
    obtain ⟨y, hy, hyi⟩ := hf.mem_indexSet z
    refine ⟨⟨γ p, y, Eq.trans ?_ hy, hyi⟩, rfl⟩
    rw [labelAt, labelAt, hzF]
    rcases (hγ p hp).2 with h | h | h
    exacts [congrArg _ h, (congrArg _ h).trans ha.2, (congrArg _ h).trans hb.2]
  have : Nonempty (P.indexSet i) := ⟨⟨f z, hf.mem_indexSet z⟩⟩
  choose! σ hσ using hlab
  have hσc : ContinuousOn σ U := IsInducing.subtypeVal.continuousOn_iff.2 (hc.congr hσ)
  let F' (y : Z) : P.indexSet i := ⟨f y, hf.mem_indexSet y⟩
  have hF' : IsOpenEmbedding F' := hf.isOpenEmbedding
  have hlift : ∀ p ∈ U ∩ σ ⁻¹' Set.range F', ∃ y, F' y = σ p := fun p hp => hp.2
  have : Nonempty Z := ⟨z⟩
  choose! δ hδ using hlift
  have hσz : σ (foldCoords hF a b (f z).1) = F' z := Subtype.ext <| (hσ _ hzU).trans <|
    eq_of_foldCoords_eq hF hab ha.1 hb.1 hFP
      ((hγ _ hzU).2.elim (fun h => .inl (h.le.trans (subset_insert _ _)))
        fun h => h.imp Eq.le Eq.le) (.inl (hzF.le.trans (subset_insert _ _))) (hγ _ hzU).1
  have hzU' : foldCoords hF a b (f z).1 ∈ U ∩ σ ⁻¹' Set.range F' := ⟨hzU, z, hσz.symm⟩
  have hfδ : ∀ p ∈ U ∩ σ ⁻¹' Set.range F', f (δ p) = γ p := fun p hp =>
    (congrArg Subtype.val (hδ p hp)).trans (hσ p hp.1)
  refine ⟨_, δ, hσc.isOpen_inter_preimage hU hF'.isOpen_range, hzU', ?_, ?_, fun p hp => ?_⟩
  · exact hF'.isInducing.continuousOn_iff.2 ((hσc.mono Set.inter_subset_left).congr hδ)
  · exact hF'.injective ((hδ _ hzU').trans hσz)
  · rw [hfδ p hp]
    exact hγ p hp.1

/-- A simplex of codimension one in an oriented stratum has two cofaces.  Their signs are opposite:
they are those of the charts in the coordinates of the two cofaces. -/
theorem IsOriented.exists_cofaces {C : Set (Fin (m + 1) → ℝ)} (hf : P.IsPart (m + 1 + c) f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} (he : P.IsOriented f e) (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin (m + 1) → ℝ) ∈ interior C)
    (hl : ∀ᶠ y in 𝓝 z, P.labelAt (f y) = P.labelAt (f z)) (hzF : P.support (f z).1 = F)
    (hk : F.card = m + 1) : ∃ a b τ g, a ≠ b ∧ (∀ d, P.IsCoface F d ↔ d = a ∨ d = b) ∧
      P.cofaceSign F a = τ * (e z).1 ∧ P.cofaceSign F b = -(τ * (e z).1) ∧
        HasLocalDegree τ g (e z).2 ∧ ∀ᶠ y in 𝓝 z, foldCoords hk a b (f y).1 = g (e y).2 := by
  have hc : Tendsto f (𝓝 z) (𝓝 (f z)) := hf.continuous.continuousAt
  have hsub : ∀ᶠ y in 𝓝 z, F ⊆ P.support (f y).1 :=
    hzF ▸ hc.eventually (eventually_support_subset (f z))
  have hcard (y : Z) : (P.support (f y).1).card ≤ m + 1 + 1 := by
    obtain ⟨x, hx, hxk⟩ := hf.mem_indexSet y
    have := P.card_le hx
    omega
  -- off every vertex there is a coface
  have hex (a : ℕ) (ha : a ∉ F) : ∃ b, b ≠ a ∧ P.IsCoface F b := by
    obtain ⟨y, hya, hyF, hyl⟩ := ((not_eventually.1 (hf.not_eventually_subset hk hz hi hzF ha)
      ).and_eventually (hsub.and hl)).exists
    obtain ⟨b, hb, hba⟩ := not_subset.1 hya
    simp only [mem_insert, not_or] at hba
    have hby : insert b F = P.support (f y).1 :=
      eq_of_subset_of_card_le (insert_subset hb hyF) (by
        rw [card_insert_of_notMem hba.2, hk]
        exact hcard y)
    exact ⟨b, hba.1, hba.2, by rw [hby, ← hzF]; exact hyl⟩
  -- there are points inside every coface
  have hfreq {d : ℕ} (hd : P.IsCoface F d) : ∃ᶠ y in 𝓝 z, P.support (f y).1 = insert d F := by
    have hdP : insert d F ∈ P.faces := by
      rw [mem_faces, hd.2, ← hzF]
      exact (f z).2.2.2.1
    have h1 := frequently_support_eq hdP (x := f z) (hzF.le.trans (subset_insert d F))
    have h2 : ∃ᶠ u in 𝓝 (⟨f z, hf.mem_indexSet z⟩ : P.indexSet (m + 1 + c)),
        P.support u.1.1 = insert d F := by
      rw [nhds_subtype_eq_comap, frequently_comap]
      refine h1.mono fun u hu => ⟨⟨u, ?_⟩, rfl, hu⟩
      obtain ⟨x, hx, hxk⟩ := hf.mem_indexSet z
      exact ⟨x, by rw [labelAt, hu, hd.2, ← hzF]; exact hx, hxk⟩
    rwa [← hf.isOpenEmbedding.map_nhds_eq, frequently_map] at h2
  obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset F
  obtain ⟨a, -, ha⟩ := hex a₀ ha₀
  obtain ⟨b, hba, hb⟩ := hex a ha.1
  obtain ⟨U, δ, hU, hzU, hδc, hδz, hδ⟩ := hf.exists_foldChart hk hba.symm ha hb hzF
  have hnear : ∀ᶠ y in 𝓝 z, P.support (f y).1 = F ∨ P.support (f y).1 = insert a F ∨
      P.support (f y).1 = insert b F := by
    have h1 := image_mem_nhds_of_chart (e := e) hU hδc (fun p hp q hq h => by
      rw [← (hδ p hp).1, ← (hδ q hq).1, h]) hzU (hδz.symm ▸ hz)
    rw [hδz] at h1
    filter_upwards [h1]
    rintro _ ⟨p, hp, rfl⟩
    exact (hδ p hp).2
  -- the signs
  obtain ⟨V, g, hV, hzV, hgc, hgi, -, hg⟩ := hf.exists_injOn hz hi
    (q := fun x => foldCoords hk a b x.1) (continuous_foldCoords hk)
    (W := {x | P.support x.1 ⊆ insert a F ∨ P.support x.1 ⊆ insert b F})
    (hnear.mono fun y hy => hy.elim (fun h => .inl (h.le.trans (subset_insert _ _)))
      fun h => h.imp Eq.le Eq.le) fun x hx y hy =>
        eq_of_foldCoords_eq hk hba.symm ha.1 hb.1 (hzF ▸ (f z).2.2.2.1) hx hy
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hV hgc hgi hzV
  have hsign {d : ℕ} (hd : P.IsCoface F d) (κ : ℤˣ)
      (hκ : ∀ y : P.Space, P.support y.1 = insert d F → y.1 a - y.1 b = sign κ * y.1 d) :
      P.cofaceSign F d = κ * (τ * (e z).1) := by
    have hT : (insert d F).card = m + 1 + 1 := by rw [card_insert_of_notMem hd.1, hk]
    obtain ⟨A, hA, hAy⟩ := exists_affine_side hk hd.1 hT κ
    have hez : Tendsto (fun y => ((e y).2 : Fin (m + 1) → ℝ)) (𝓝 z) (𝓝 (e z).2) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hz)
    obtain ⟨y, hyT, ⟨hye, hyz⟩, hyi, hyτ, hyg⟩ := ((hfreq hd).and_eventually
      ((eventually_fst_eq hz).and ((hez.eventually (isOpen_interior.eventually_mem hi)).and
        ((hez.eventually (hτ.eventually hV hgc hgi hzV)).and
          (eventually_eventually_nhds.2 hg))))).exists
    have hTP : P.IsTop (insert d F) := by
      obtain ⟨x, hx, hxk⟩ := hf.mem_indexSet y
      exact ⟨x, hyT ▸ hx, by omega⟩
    have h1 := he.hasLocalDegree hT hTP hye hyi hyT (q := A ∘ g) (by
      filter_upwards [hyg, hf.eventually_support_eq (hyT.symm ▸ hTP)] with w hw hws
      rw [hyT] at hws
      rw [hAy _ (sum_eq_one P _ (subset_vertexFinset hTP.mem_faces) hws.le), ← hκ _ hws]
      exact congrArg A hw)
    have h2 := h1.unique (hyτ.comp (hA _))
    have h3 : P.orient (insert d F) = τ * (κ * shuffleSign F {d}) * (e z).1 := by
      rw [← h2, hyz, mul_assoc, Int.units_mul_self, mul_one]
    have h4 := Int.units_mul_self (shuffleSign F {d})
    calc P.cofaceSign F d = κ * (τ * (e z).1) * (shuffleSign F {d} * shuffleSign F {d}) := by
          rw [cofaceSign_eq, h3]
          ac_rfl
      _ = κ * (τ * (e z).1) := by rw [h4, mul_one]
  refine ⟨a, b, τ, g, hba.symm, fun d => ⟨fun hd => ?_, ?_⟩, ?_, ?_, hτ, hg⟩
  · obtain ⟨y, hy, hy'⟩ := ((hfreq hd).and_eventually hnear).exists
    have hdF : d ∈ P.support (f y).1 := hy ▸ mem_insert_self d F
    rcases hy' with h | h | h <;> rw [h] at hdF
    · exact absurd hdF hd.1
    · exact .inl ((mem_insert.1 hdF).resolve_right hd.1)
    · exact .inr ((mem_insert.1 hdF).resolve_right hd.1)
  · rintro (rfl | rfl) <;> assumption
  · rw [hsign ha 1 fun y hy => ?_, one_mul]
    rw [eq_zero_of_support_subset y hy.le (v := b) (by simp [hba, hb.1]), SignedModel.sign_one]
    ring
  · rw [hsign hb (-1) fun y hy => ?_, neg_one_mul]
    rw [eq_zero_of_support_subset y hy.le (v := a) (by simp [hba.symm, ha.1])]
    simp [sign]

/-- **Simplices of codimension one in an oriented stratum have two cofaces**, with opposite
signs. -/
theorem IsOriented.hasTwoCofaces (hf : P.IsPart (k + c) f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} (he : P.IsOriented f e) (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C)
    (hl : ∀ᶠ y in 𝓝 z, P.labelAt (f y) = P.labelAt (f z))
    (hk : (P.support (f z).1).card = k) : P.HasTwoCofaces (P.support (f z).1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero
    (hk ▸ (nonempty_of_mem_faces (f z).2.2.2.1).card_pos.ne')
  obtain ⟨a, b, τ, -, hab, hiff, ha, hb, -⟩ := he.exists_cofaces hf hz hi hl rfl hk
  exact ⟨a, b, hab, hiff, hb.trans (congrArg _ ha.symm)⟩

end Charts

end DefectTQFT.StratifiedComplex
