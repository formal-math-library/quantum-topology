import Canon.Lemmas.DecompositionSpace.Cellular
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Brown's generalised Schoenflies theorem

A bicollared `(n-1)`-sphere in the `n`-sphere, for `n` at least two, cuts it into two sets each
homeomorphic to the closed `n`-ball, by a homeomorphism extending the given parametrisation of the
common boundary. The two sides are cellular after the collar is removed, by Brown's lemma, and
shrink.
-/

open Set Metric Topology Filter Module Function

namespace DecompositionSpace.Schoenflies

variable {n : ℕ}

/-- The Euclidean model space of dimension `n`. -/
abbrev Model (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The unit sphere of the `n`-dimensional model, of dimension `n - 1`. -/
abbrev SmallSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The `n`-sphere. -/
abbrev BigSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The truncation of twice a real number to the interval from `-1` to `1`. -/
noncomputable def level (t : ℝ) : ℝ := max (-1) (min 1 (2 * t))

/-- The truncated double is odd. -/
theorem level_neg (t : ℝ) : level (-t) = -level t := by
  simp only [level]
  rcases le_total (2 * t) (-1) with h | h <;> rcases le_total (2 * t) 1 with h' | h' <;>
    simp [max_def, min_def] <;> split_ifs <;> linarith

/-- The open collar of half width. -/
def innerCollar (ι : SmallSphere n × ℝ → BigSphere n) : Set (BigSphere n) :=
  ι '' (univ ×ˢ Ioo (-(1 / 2)) (1 / 2))

/-- A bicollared sphere has a continuous side function: the truncated double of the collar
coordinate, of absolute value one off the inner collar. -/
theorem exists_side (hn : 2 ≤ n) {ι : SmallSphere n × ℝ → BigSphere n} (hι : IsOpenEmbedding ι) :
    ∃ v : BigSphere n → ℝ, Continuous v ∧ (∀ s t, v (ι (s, t)) = level t) ∧
      ∀ x ∉ innerCollar ι, v x = 1 ∨ v x = -1 := by
  classical
  have hrank : 1 < Module.rank ℝ (Model n) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn
  have : ConnectedSpace (SmallSphere n) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hrank 0 zero_le_one)
  have : SimplyConnectedSpace (BigSphere n) := EuclideanSpace.simplyConnectedSpace_sphere hn
  have : LocallyPathConnectedSpace (BigSphere n) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) (BigSphere n)
  obtain ⟨s₀⟩ : Nonempty (SmallSphere n) := inferInstance
  set P : SmallSphere n × ℝ → ℝ := fun p => max 0 (min 1 (p.2 + 1 / 2)) with hP
  have hPc : Continuous P := by fun_prop
  set θ : BigSphere n → AddCircle (1 : ℝ) :=
    Function.extend ι (fun p => (P p : AddCircle (1 : ℝ))) (fun _ => 0) with hθ
  have hθι : ∀ p, θ (ι p) = (P p : AddCircle (1 : ℝ)) := fun p => hι.injective.extend_apply _ _ _
  have hzero : ∀ x ∉ ι '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)), θ x = 0 := by
    intro x hx
    by_cases hr : x ∈ range ι
    · obtain ⟨⟨s, t⟩, rfl⟩ := hr
      rw [hθι]
      have ht : t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun h => hx ⟨(s, t), ⟨trivial, h⟩, rfl⟩
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · have : P (s, t) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [this, QuotientAddGroup.mk_zero]
      · have : P (s, t) = 1 := by
          simp only [hP]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [this]; exact AddCircle.coe_period 1
    · exact Function.extend_apply' _ _ _ hr
  have hθc : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ ι '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    · obtain ⟨p, -, rfl⟩ := hx
      refine hι.continuousAt_iff.mp ?_
      -- along the collar it is the given coordinate
      exact ((AddCircle.continuous_mk' 1).comp hPc).continuousAt.congr
        (Eventually.of_forall fun p => (hθι p).symm)
    · refine continuousAt_const.congr (Filter.eventually_of_mem
        ((((isCompact_univ.prod isCompact_Icc).image hι.continuous).isClosed.isOpen_compl).mem_nhds
          hx) fun y hy => (hzero y hy).symm)
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (⟨θ, hθc⟩ : C((BigSphere n), AddCircle (1 : ℝ))) (ι (s₀, 0)) (P (s₀, 0)) (hθι (s₀, 0)).symm
  have hcomm : ∀ x, ((L x : ℝ) : AddCircle (1 : ℝ)) = θ x := congrFun hL
  have hLι : ∀ p, L (ι p) = P p := by
    intro p
    exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (L.continuous.comp hι.continuous) hPc (funext fun p => (hcomm (ι p)).trans (hθι p))
      (s₀, 0) hL0) p
  refine ⟨fun x => max (-1) (min 1 (2 * L x - 1)), by fun_prop, fun s t => ?_, fun x hx => ?_⟩
  · simp only [hLι, hP, level]
    rcases le_total t (-(1 / 2)) with h | h
    · rw [max_eq_left (show min 1 (t + 1 / 2) ≤ 0 from (min_le_right _ _).trans (by linarith)),
        min_eq_right (show 2 * t ≤ 1 by linarith), max_eq_left (show 2 * t ≤ -1 by linarith)]
      norm_num
    · rcases le_total t (1 / 2) with h' | h'
      · rw [min_eq_right (show t + 1 / 2 ≤ 1 by linarith),
          max_eq_right (show 0 ≤ t + 1 / 2 by linarith)]
        ring_nf
      · rw [min_eq_left (show 1 ≤ t + 1 / 2 by linarith), max_eq_right zero_le_one,
          min_eq_left (show (1 : ℝ) ≤ 2 * t by linarith)]
        norm_num
  · by_cases hx' : x ∈ ι '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
    · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
      have : t = -(1 / 2) ∨ t = 1 / 2 := by
        by_contra! hne
        exact hx ⟨(s, t), ⟨trivial, ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩, rfl⟩
      simp only [hLι, hP]
      rcases this with rfl | rfl <;> norm_num
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = L x := by
        obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp ((hcomm x).trans (hzero x hx'))
        exact ⟨m, by simpa using hm⟩
      simp only [← hm]
      rcases le_or_gt m 0 with h | h
      · right
        have : (m : ℝ) ≤ 0 := by exact_mod_cast h
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · left
        have : (1 : ℝ) ≤ m := by exact_mod_cast h
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

section Side

variable {ι : SmallSphere n × ℝ → BigSphere n} {v : BigSphere n → ℝ}

/-- The horizontal coordinate of the collapse of the two sides to the poles. -/
noncomputable def horiz (ι : SmallSphere n × ℝ → BigSphere n) (v : BigSphere n → ℝ)
    (x : BigSphere n) : Model n :=
  √(1 - v x ^ 2) • Function.extend ι (fun p => (p.1 : Model n)) 0 x

variable (hι : IsOpenEmbedding ι) (hvc : Continuous v)
  (hvι : ∀ s t, v (ι (s, t)) = level t) (hout : ∀ x ∉ innerCollar ι, v x = 1 ∨ v x = -1)

include hvι hout in
/-- Where the side function is strictly between `-1` and `1` we are in the inner collar, where it
is twice the collar coordinate. -/
theorem exists_eq_of_ne {x : (BigSphere n)} (h1 : v x ≠ 1) (h2 : v x ≠ -1) :
    ∃ s t, ι (s, t) = x ∧ v x = 2 * t := by
  obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := not_not.mp fun h => (hout x h).elim h1 h2
  refine ⟨s, t, rfl, ?_⟩
  rw [hvι, level, min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]

include hvι hout in
/-- The side function takes values of absolute value at most one. -/
theorem sq_le_one (x : BigSphere n) : v x ^ 2 ≤ 1 := by
  by_cases h1 : v x = 1
  · simp [h1]
  by_cases h2 : v x = -1
  · simp [h2]
  obtain ⟨s, t, rfl, -⟩ := exists_eq_of_ne hvι hout h1 h2
  rw [hvι, level, sq_le_one_iff_abs_le_one, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

include hι hvι hout in
/-- The length of the horizontal coordinate. -/
theorem norm_horiz (x : BigSphere n) : ‖horiz ι v x‖ = √(1 - v x ^ 2) := by
  by_cases h1 : v x = 1
  · simp [horiz, h1]
  by_cases h2 : v x = -1
  · simp [horiz, h2]
  obtain ⟨s, t, rfl, -⟩ := exists_eq_of_ne hvι hout h1 h2
  simp [horiz, hι.injective.extend_apply, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]

include hι hvc hvι hout in
/-- The horizontal coordinate is continuous. -/
theorem continuous_horiz : Continuous (horiz ι v) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ range ι
  · obtain ⟨p, rfl⟩ := hx
    refine hι.continuousAt_iff.mp ?_
    have hvι' : Continuous fun q => v (ι q) := hvc.comp hι.continuous
    refine ((Real.continuous_sqrt.comp (continuous_const.sub (hvι'.pow 2))).smul
      (continuous_subtype_val.comp continuous_fst) :
        Continuous fun q => √(1 - v (ι q) ^ 2) • (q.1 : Model n)).continuousAt.congr
          (Eventually.of_forall fun q => ?_)
    simp [horiz, hι.injective.extend_apply]
  · have h0 : √(1 - v x ^ 2) = 0 := by
      rcases hout x fun h => hx (image_subset_range _ _ h) with h | h <;> simp [h]
    have hx0 : horiz ι v x = 0 := by simp [horiz, h0]
    rw [ContinuousAt, hx0]
    refine squeeze_zero_norm (fun y => (norm_horiz hι hvι hout y).le) ?_
    exact h0 ▸ (show Continuous fun y => √(1 - v y ^ 2) by fun_prop).tendsto x

/-- The collapse of the two sides to the poles. -/
noncomputable def collapse (ι : SmallSphere n × ℝ → BigSphere n) (v : BigSphere n → ℝ)
    (x : BigSphere n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (v x) (horiz ι v x).ofLp)

include hι hvι hout in
/-- The collapse lands in the sphere. -/
theorem collapse_mem (x : BigSphere n) :
    collapse ι v x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have h : ∑ i, ‖(horiz ι v x) i‖ ^ 2 = 1 - v x ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_horiz hι hvι hout,
      Real.sq_sqrt (by linarith [sq_le_one hvι hout x])]
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp [collapse, h]

include hι hvι hout in
/-- The collapse is injective apart from the two extreme levels. -/
theorem eq_or_of_collapse_eq {x y : (BigSphere n)}
    (h : collapse ι v x = collapse ι v y) :
    x = y ∨ (v x = v y ∧ (v x = 1 ∨ v x = -1)) := by
  have h' := congrArg WithLp.ofLp h
  simp only [collapse] at h'
  obtain ⟨hv, hw⟩ := Fin.cons_injective2 h'
  by_cases h1 : v x = 1
  · exact Or.inr ⟨hv, Or.inl h1⟩
  by_cases h2 : v x = -1
  · exact Or.inr ⟨hv, Or.inr h2⟩
  left
  have hpos : 0 < √(1 - v x ^ 2) := by
    refine Real.sqrt_pos.mpr (sub_pos.mpr ((sq_le_one hvι hout x).lt_of_ne ?_))
    simpa [sq_eq_one_iff] using ⟨h1, h2⟩
  obtain ⟨s, t, rfl, ht⟩ := exists_eq_of_ne hvι hout h1 h2
  obtain ⟨s', t', rfl, ht'⟩ := exists_eq_of_ne hvι hout (hv ▸ h1) (hv ▸ h2)
  have hw' : horiz ι v (ι (s, t)) = horiz ι v (ι (s', t')) := WithLp.ofLp_injective 2 hw
  simp only [horiz, hι.injective.extend_apply, ← hv] at hw'
  rw [Subtype.ext (smul_right_injective (Model n) hpos.ne' hw'), show t = t' by linarith]

include hι hvc hvι hout in
/-- Brown's lemma makes the set where the side function is one cellular. -/
theorem isCellular_top (hn : 2 ≤ n) : IsCellular (Model n) {x : BigSphere n | v x = 1} := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hrank : 0 < Module.rank ℝ (Model n) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 0 < n)
  have : Nontrivial (Model n) := rank_pos_iff_nontrivial.mp hrank
  obtain ⟨s₀⟩ : Nonempty (SmallSphere n) :=
    ((NormedSpace.sphere_nonempty (E := (Model n)) (x := 0)).mpr zero_le_one).to_subtype
  set q : BigSphere n → BigSphere n := fun x => ⟨collapse ι v x, collapse_mem hι hvι hout x⟩ with hq
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact hvc.finCons ((PiLp.continuous_ofLp 2 _).comp (continuous_horiz hι hvc hvι hout))
  set c := ι (s₀, 0) with hc
  have hvc0 : v c = 0 := by simp [hc, hvι, level]
  have hqc' : ∀ x, x ≠ c → q x ≠ q c := fun x hx h => by
    rcases eq_or_of_collapse_eq hι hvι hout (congrArg Subtype.val h) with h | ⟨h, h'⟩
    · exact hx h
    · rw [h, hvc0] at h'; norm_num at h'
  set T := stereographic' n c with hT
  set T' := stereographic' n (q c) with hT'
  have hsrc : ∀ x, x ≠ c → x ∈ T.source := fun x hx => by simp [hT, hx]
  have hTsymm : ∀ z, T.symm z ≠ c := fun z => by
    simpa [hT] using T.map_target (show z ∈ T.target by simp [hT])
  set f : Model n → Model n := fun z => T' (q (T.symm z)) with hf
  have hTc : Continuous T.symm := by
    rw [← continuousOn_univ]
    simpa [hT] using T.continuousOn_symm
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (T'.continuousAt (by simp [hT', hqc' _ (hTsymm z)])).comp (hqc.comp hTc).continuousAt
  have hA : IsCompact {x : BigSphere n | v x = 1} := (isClosed_eq hvc continuous_const).isCompact
  have hB : IsCompact {x : BigSphere n | v x = -1} := (isClosed_eq hvc continuous_const).isCompact
  have hAc : ∀ x, v x = 1 ∨ v x = -1 → x ≠ c := by
    rintro x h rfl; rw [hvc0] at h; norm_num at h
  have hAB : IsCompact (T '' ({x | v x = 1} ∪ {x | v x = -1})) :=
    (hA.union hB).image_of_continuousOn (T.continuousOn.mono fun x hx => hsrc x (hAc x hx))
  obtain ⟨R, hR⟩ := hAB.isBounded.subset_ball 0
  set a := ι (s₀, 1) with ha
  set b := ι (s₀, -1) with hb
  have hva : v a = 1 := by norm_num [ha, hvι, level]
  have hvb : v b = -1 := by norm_num [hb, hvι, level]
  set Y : Finset (Model n) := {f (T a), f (T b)} with hY
  have hTT : ∀ x, x ≠ c → T.symm (T x) = x := fun x hx => T.left_inv (hsrc x hx)
  have hTT' : ∀ z, T (T.symm z) = z := fun z => T.right_inv (by simp [hT])
  have hfinj : ∀ z z', f z = f z' → q (T.symm z) = q (T.symm z') := fun z z' h =>
    T'.injOn (by simp [hT', hqc' _ (hTsymm z)]) (by simp [hT', hqc' _ (hTsymm z')]) h
  have hpole : ∀ x y, (v x = 1 ∨ v x = -1) → v y = v x → q x = q y := fun x y h hxy => by
    have hw : ∀ w, v w = 1 ∨ v w = -1 → horiz ι v w = 0 := fun w hw => by
      rcases hw with hw | hw <;> simp [horiz, hw]
    refine Subtype.ext ?_
    simp [hq, collapse, hxy, hw x h, hw y (hxy ▸ h)]
  have hlevel : ∀ z x, (v x = 1 ∨ v x = -1) →
      (f z = f (T x) ↔ v (T.symm z) = v x) := fun z x hx => by
    constructor
    · intro h
      have h' := hfinj _ _ h
      rw [hTT x (hAc x hx)] at h'
      rcases eq_or_of_collapse_eq hι hvι hout (congrArg Subtype.val h') with e | e
      exacts [congrArg v e, e.1]
    · intro h
      simp only [hf]
      rw [hTT x (hAc x hx), hpole _ _ (h ▸ hx) h.symm]
  have hin : ∀ z, v (T.symm z) = 1 ∨ v (T.symm z) = -1 → z ∈ ball (0 : Model n) R := fun z hz =>
    hR ⟨T.symm z, hz, hTT' z⟩
  have key := isCellular_fibre (E := (Model n)) (F := (Model n)) (R := R) (f := f) (Y := Y)
    (a := f (T a)) rfl
    (by simpa using (show 1 < n by omega)) hfc.continuousOn ?_ ?_ (by simp [hY]) ?_
  · have himg : T.symm '' (closedBall (0 : Model n) R ∩ f ⁻¹' {f (T a)}) =
        {x : BigSphere n | v x = 1} := by
      ext x
      constructor
      · rintro ⟨z, ⟨-, hz⟩, rfl⟩
        exact ((hlevel z a (Or.inl hva)).mp hz).trans hva
      · intro hx
        refine ⟨T x, ⟨ball_subset_closedBall (hR (mem_image_of_mem _ (Or.inl hx))), ?_⟩,
          hTT x (hAc x (Or.inl hx))⟩
        refine (hlevel _ a (Or.inl hva)).mpr ?_
        rw [hTT x (hAc x (Or.inl hx)), hva]; exact hx
    exact himg ▸ key.symm_image T fun z _ => by simp [hT]
  · intro z _ hz
    simp only [hY, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · exact hin z (Or.inl (((hlevel z a (Or.inl hva)).mp hz).trans hva))
    · exact hin z (Or.inr (((hlevel z b (Or.inr hvb)).mp hz).trans hvb))
  · intro z _ z' _ h hnY
    rcases eq_or_of_collapse_eq hι hvι hout (congrArg Subtype.val (hfinj z z' h)) with e | e
    · rw [← hTT' z, e, hTT']
    · exfalso
      refine hnY ?_
      simp only [hY, Finset.mem_insert, Finset.mem_singleton]
      exact e.2.imp (fun he => (hlevel z a (Or.inl hva)).mpr (he.trans hva.symm))
        (fun he => (hlevel z b (Or.inr hvb)).mpr (he.trans hvb.symm))
  · exact ⟨T a, ball_subset_closedBall (hR (mem_image_of_mem _ (Or.inl hva))), rfl⟩

include hι hvc hvι hout in
/-- The side where the side function is non-negative is a closed ball, the parametrisation of the
sphere being extended. -/
theorem exists_homeomorph_side (hn : 2 ≤ n) :
    ∃ g : {x : BigSphere n // 0 ≤ v x} ≃ₜ closedBall (0 : Model n) 1,
      ∀ s (h : 0 ≤ v (ι (s, 0))), (g ⟨ι (s, 0), h⟩ : Model n) = s := by
  have hrank : 0 < Module.rank ℝ (Model n) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 0 < n)
  have : Nontrivial (Model n) := rank_pos_iff_nontrivial.mp hrank
  obtain ⟨s₀⟩ : Nonempty (SmallSphere n) :=
    ((NormedSpace.sphere_nonempty (E := (Model n)) (x := 0)).mpr zero_le_one).to_subtype
  have : CompactSpace {x : BigSphere n // 0 ≤ v x} :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const hvc).isCompact
  have hwc := continuous_horiz hι hvc hvι hout
  have hmem : ∀ x, horiz ι v x ∈ closedBall (0 : Model n) 1 := fun x => by
    rw [mem_closedBall_zero_iff, norm_horiz hι hvι hout]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  set f : {x : BigSphere n // 0 ≤ v x} → closedBall (0 : Model n) 1 :=
    fun x => ⟨horiz ι v x, hmem x⟩ with hf
  have hfc : Continuous f := (hwc.comp continuous_subtype_val).subtype_mk _
  have hva : v (ι (s₀, 1)) = 1 := by norm_num [hvι, level]
  have hzero : ∀ x : {x : BigSphere n // 0 ≤ v x}, f x = ⟨0, by simp⟩ ↔ v x = 1 := fun x => by
    simp only [hf, Subtype.mk.injEq]
    rw [← norm_eq_zero, norm_horiz hι hvι hout, Real.sqrt_eq_zero', sub_nonpos]
    exact ⟨fun h => by nlinarith [sq_le_one hvι hout x.1, x.2], fun h => by rw [h]; norm_num⟩
  have hsurj : Surjective f := by
    rintro ⟨z, hz⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨⟨ι (s₀, 1), hva.symm ▸ zero_le_one⟩, (hzero _).mpr hva⟩
    set u := √(1 - ‖z‖ ^ 2) with hu
    have hu2 : u ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    let s : (SmallSphere n) := ⟨‖z‖⁻¹ • z, by simp [norm_smul, norm_ne_zero_iff.mpr hz0]⟩
    have hv : v (ι (s, u / 2)) = u := by
      rw [hvι, level, mul_div_cancel₀ u two_ne_zero, min_eq_right hu1, max_eq_right (by linarith)]
    refine ⟨⟨ι (s, u / 2), hv.symm ▸ hu0⟩, Subtype.ext ?_⟩
    simp only [hf, horiz, hι.injective.extend_apply, hv, hu2, sub_sub_cancel,
      Real.sqrt_sq (norm_nonneg z)]
    simp [s, smul_smul, norm_ne_zero_iff.mpr hz0]
  have hinj : ∀ x x' : {x : BigSphere n // 0 ≤ v x}, f x = f x' → f x ≠ ⟨0, by simp⟩ → x = x' := by
    intro x x' h hne
    have h' : horiz ι v x = horiz ι v x' := congrArg Subtype.val h
    have hv : v x = v x' := by
      have := congrArg norm h'
      rw [norm_horiz hι hvι hout, norm_horiz hι hvι hout, Real.sqrt_inj
        (by linarith [sq_le_one hvι hout x.1]) (by linarith [sq_le_one hvι hout x'.1])] at this
      exact (pow_left_inj₀ x.2 x'.2 two_ne_zero).mp (by linarith)
    have hcol : collapse ι v x = collapse ι v x' := by
      simp [collapse, hv, h']
    rcases eq_or_of_collapse_eq hι hvι hout hcol with e | ⟨-, e | e⟩
    · exact Subtype.ext e
    · exact absurd ((hzero x).mpr e) hne
    · linarith [x.2]
  have H : ∀ V : Set {x : BigSphere n // 0 ≤ v x}, IsOpen V → f ⁻¹' {⟨0, by simp⟩} ⊆ V → ∀ ε > 0,
      ∃ h : {x : BigSphere n // 0 ≤ v x} ≃ₜ {x : BigSphere n // 0 ≤ v x}, EqOn h id Vᶜ ∧
        EqOn h id {x | v x.1 = 0} ∧ diam (h '' (f ⁻¹' {⟨0, by simp⟩})) < ε := by
    intro V hV hAV ε hε
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    have hAW : {x : BigSphere n | v x = 1} ⊆ W ∩ {x | 0 < v x} := fun x (hx : v x = 1) =>
      ⟨@hAV ⟨x, hx.symm ▸ zero_le_one⟩ ((hzero _).mpr hx), by simp [hx]⟩
    obtain ⟨h, hfix, hsmall⟩ := (isCellular_top hι hvc hvι hout hn).exists_shrink
      (isClosed_eq hvc continuous_const).isCompact (hW.inter (isOpen_lt continuous_const hvc)) hAW
      (half_pos hε)
    have hpres : ∀ x, 0 ≤ v x ↔ 0 ≤ v (h x) := fun x => by
      by_cases hx : x ∈ W ∩ {x | 0 < v x}
      · have hhx : h x ∈ W ∩ {x | 0 < v x} := by
          by_contra hn'
          exact hn' ((h.injective (hfix hn')).symm ▸ hx)
        exact iff_of_true (le_of_lt hx.2) (le_of_lt hhx.2)
      · rw [show h x = x from hfix hx]
    refine ⟨h.subtype hpres, fun x hx => Subtype.ext (hfix fun hx' => hx hx'.1),
      fun x (hx : v x = 0) => Subtype.ext (hfix fun hx' => absurd hx'.2 (by simp [hx])), ?_⟩
    refine (diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hsmall x ((hzero x).mp hx) y ((hzero y).mp hy)
  obtain ⟨g, -, hg⟩ := exists_homeomorph_near_of_single hfc hsurj ⟨0, by simp⟩ hinj H one_pos
  refine ⟨g, fun s h => ?_⟩
  have h0 : v (ι (s, 0)) = 0 := by simp [hvι, level]
  rw [hg (show (⟨ι (s, 0), h⟩ : {x : BigSphere n // 0 ≤ v x}) ∈
    {x : {x : BigSphere n // 0 ≤ v x} | v x = 0} from h0)]
  simp [hf, horiz, hι.injective.extend_apply, h0]

end Side

/-- **Brown's generalised Schoenflies theorem.** A bicollared sphere of dimension `n - 1` in the
`n`-sphere, `n ≥ 2`, is the common boundary of two closed balls which together fill the sphere:
two closed sets with union everything and intersection the given sphere, each homeomorphic to the
closed ball by a homeomorphism extending the inverse of the parametrisation. -/
theorem exists_balls_of_bicollared (hn : 2 ≤ n) {ι : SmallSphere n × ℝ → BigSphere n}
    (hι : IsOpenEmbedding ι) :
    ∃ H₁ H₂ : Set (BigSphere n), IsClosed H₁ ∧ IsClosed H₂ ∧ H₁ ∪ H₂ = univ ∧
      H₁ ∩ H₂ = range (fun s => ι (s, 0)) ∧
      (∃ g : H₁ ≃ₜ closedBall (0 : Model n) 1, ∀ s (h : ι (s, 0) ∈ H₁), (g ⟨_, h⟩ : Model n) = s) ∧
      ∃ g : H₂ ≃ₜ closedBall (0 : Model n) 1, ∀ s (h : ι (s, 0) ∈ H₂),
        (g ⟨_, h⟩ : Model n) = s := by
  obtain ⟨v, hvc, hvι, hout⟩ := exists_side hn hι
  let flip : SmallSphere n × ℝ ≃ₜ SmallSphere n × ℝ :=
    (Homeomorph.refl (SmallSphere n)).prodCongr (Homeomorph.neg ℝ)
  have hι' : IsOpenEmbedding (ι ∘ flip) := hι.comp flip.isOpenEmbedding
  obtain ⟨g₁, hg₁⟩ := exists_homeomorph_side hι hvc hvι hout hn
  have hout' : ∀ x ∉ innerCollar (ι ∘ flip), -v x = 1 ∨ -v x = -1 := by
    intro x hx
    refine (hout x fun hx' => hx ?_).symm.imp (fun h => by simp [h]) (fun h => by simp [h])
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
    exact ⟨(s, -t), ⟨trivial, by linarith [ht.2], by linarith [ht.1]⟩, by simp [flip]⟩
  obtain ⟨g₂, hg₂⟩ := exists_homeomorph_side (ι := ι ∘ flip) (v := fun x => -v x) hι' hvc.neg
    (fun s t => by simp [flip, hvι, level_neg]) hout' hn
  refine ⟨{x | 0 ≤ v x}, {x | 0 ≤ -v x}, isClosed_le continuous_const hvc,
    isClosed_le continuous_const hvc.neg, ?_, ?_, ⟨g₁, hg₁⟩, g₂, fun s h => ?_⟩
  · ext x; simpa using le_total 0 (v x)
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : v x = 0 := le_antisymm (neg_nonneg.mp h2) h1
      obtain ⟨s, t, rfl, ht⟩ := exists_eq_of_ne hvι hout (x := x) (by simp [h0]) (by simp [h0])
      exact ⟨s, by rw [show t = 0 by linarith]⟩
    · rintro ⟨s, rfl⟩
      simp [hvι, level]
  · obtain ⟨h0, e⟩ : ∃ h', (⟨ι (s, 0), h⟩ : {x : BigSphere n // 0 ≤ -v x}) =
        ⟨(ι ∘ flip) (s, 0), h'⟩ :=
      ⟨by simp [flip, hvι, level], Subtype.ext (by simp [flip])⟩
    exact (congrArg (fun w => (g₂ w : Model n)) e).trans (hg₂ s h0)

end DecompositionSpace.Schoenflies
