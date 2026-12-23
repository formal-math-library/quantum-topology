/-
Loops of the punctured tori and tubes of stages.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageChart
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Pieces

/-!
# A punctured torus whose lines die

The two lines through `-(1 + Complex.I)/2` carry the boundary of the fundamental square. A punctured
torus is this boundary with a cylinder attached along one end, and its tube is a second cylinder
attached along an end. So when a path transport on an open set is trivial on the two lines, so it
is on all loops of the torus with its tube.

## Main results

* `DiscEmbedding.TubedDiscs.isPotentialPiece_tube_union_punctured`.
-/

open Set Function Metric Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

/-- The norm whose balls are the squares. -/
private def boxNorm (z : ℂ) : ℝ := max |z.re| |z.im|

private theorem continuous_boxNorm : Continuous boxNorm := by unfold boxNorm; fun_prop

private theorem boxNorm_le_norm (z : ℂ) : boxNorm z ≤ ‖z‖ :=
  max_le (abs_re_le_norm z) (abs_im_le_norm z)

private theorem norm_le_boxNorm (z : ℂ) : ‖z‖ ≤ 3 / 2 * boxNorm z := by
  have h1 : |z.re| ≤ boxNorm z := le_max_left _ _
  have h2 : |z.im| ≤ boxNorm z := le_max_right _ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith [abs_nonneg z.re]), Complex.sq_norm,
    Complex.normSq_apply]
  nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]

private theorem boxNorm_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : boxNorm (a • z) = a * boxNorm z := by
  simp [boxNorm, abs_mul, abs_of_nonneg ha, mul_max_of_nonneg, ha]

/-- A point of the closed square about `0` congruent to a point inside it is that point. -/
private theorem eq_of_boxNorm {z z' : ℂ} (hl : z' - z ∈ gaussLattice) (hz : boxNorm z < 1 / 2)
    (hz' : boxNorm z' ≤ 1 / 2) : z' = z := by
  obtain ⟨⟨m, hm⟩, k, hk⟩ := mem_gaussLattice.1 hl
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hz
  obtain ⟨h3, h4⟩ := max_le_iff.1 hz'
  rw [sub_re] at hm
  rw [sub_im] at hk
  rw [abs_lt] at h1 h2
  rw [abs_le] at h3 h4
  have hm' : m = 0 := Int.abs_lt_one_iff.1
    (by exact_mod_cast show |(m : ℝ)| < 1 by rw [abs_lt]; constructor <;> linarith)
  have hk' : k = 0 := Int.abs_lt_one_iff.1
    (by exact_mod_cast show |(k : ℝ)| < 1 by rw [abs_lt]; constructor <;> linarith)
  refine Complex.ext ?_ ?_
  · simp only [hm', Int.cast_zero] at hm
    linarith
  · simp only [hk', Int.cast_zero] at hk
    linarith

/-- The middle lines lie in the punctured plane. -/
private theorem half_mem_puncturedPlane {r : ℝ} (hr : r ≤ 1 / 4) {z : ℂ}
    (hz : z.re = -(1 / 2) ∨ z.im = -(1 / 2)) : z ∈ puncturedPlane r := fun l hl => by
  obtain ⟨⟨m, hm⟩, k, hk⟩ := mem_gaussLattice.1 hl
  have h : ∀ n : ℤ, 1 / 2 ≤ |-(1 / 2 : ℝ) - n| := fun n => by
    rcases le_or_gt 0 n with h0 | h0
    · have : (0 : ℝ) ≤ n := by exact_mod_cast h0
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      rw [abs_of_pos (by linarith)]; linarith
  rcases hz with hz | hz
  · have h' := abs_re_le_norm (z - l)
    rw [sub_re, hz, hm] at h'
    linarith [h m]
  · have h' := abs_im_le_norm (z - l)
    rw [sub_im, hz, hk] at h'
    linarith [h k]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}

/-- **A punctured torus with its tube** in an open set `W` is a piece for a path transport on `W`
trivial on its two lines. -/
theorem isPotentialPiece_tube_union_punctured [T2Space M] {W : Set M} {G : Type*} [Group G]
    (τ : PathTransport ↥W G)
    (hX : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (h : pq ∈ T.pairs) (hW : T.tube pq ∪ T.punctured pq ⊆ W)
    (hlines : ∀ (x : ↥W) (γ : Path x x) (w : ℂ), w = 1 ∨ w = Complex.I →
      (∀ t : I, (γ t : M) = T.torus pq (-(1 + Complex.I) / 2 + ((t : ℝ) : ℂ) * w, 0)) →
      τ.toFun γ = 1) :
    IsPotentialPiece τ (Subtype.val ⁻¹' (T.tube pq ∪ T.punctured pq) : Set ↥W) := by
  set r := T.tubeRadius with hrdef
  have hr : 0 < r := T.tubeRadius_pos.1
  have hr4 : r ≤ 1 / 4 := T.tubeRadius_pos.2.2.le
  set f : ℂ → M := fun z => T.torus pq (z, 0) with hf
  have hfc : Continuous f := (T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)
  have hfeq : ∀ z z', f z = f z' ↔ z' - z ∈ gaussLattice := fun z z' => by
    simpa [hf] using (T.isTube_torus pq h).eq_iff (z, 0) (z', 0)
  have hfP : ∀ z ∈ puncturedPlane r, f z ∈ W := fun z hz =>
    hW (Or.inr ⟨z, hz, rfl⟩)
  set c : ℂ := -(1 + Complex.I) / 2 with hc
  have hcre : c.re = -(1 / 2) := by simp [hc]; ring
  have hcim : c.im = -(1 / 2) := by simp [hc]; ring
  obtain ⟨_, _⟩ := interval_pathConnected
  obtain ⟨_, _⟩ := cylinder_pathConnected
  have hnorm : ∀ (z : Circle) (a : ℝ), 0 ≤ a → ‖a • (z : ℂ)‖ = a := fun z a ha => by
    rw [norm_smul, Real.norm_of_nonneg ha, Circle.norm_coe, mul_one]
  -- the two lines
  have hmem : ∀ w : ℂ, w = 1 ∨ w = Complex.I → ∀ t : I, c + ((t : ℝ) : ℂ) * w ∈ puncturedPlane r :=
    fun w hw t => by
      refine half_mem_puncturedPlane hr4 ?_
      rcases hw with rfl | rfl
      · exact Or.inr (by simp [hcim])
      · exact Or.inl (by simp [hcre])
  let line : ∀ w : ℂ, (w = 1 ∨ w = Complex.I) → C(I, ↥W) := fun w hw =>
    ⟨fun t => ⟨f (c + ((t : ℝ) : ℂ) * w), hfP _ (hmem w hw t)⟩,
      (hfc.comp (by fun_prop)).subtype_mk _⟩
  have hline : ∀ w hw, IsPotentialPiece τ (range (line w hw)) := fun w hw => by
    have hint : ∀ s t : I, line w hw s = line w hw t →
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun s t he => by
      obtain ⟨⟨m, hm⟩, k, hk⟩ := mem_gaussLattice.1 ((hfeq _ _).1 (congrArg Subtype.val he))
      obtain ⟨n, hn⟩ : ∃ n : ℤ, (t : ℝ) - s = n := by
        rcases hw with rfl | rfl
        · exact ⟨m, by simpa using hm⟩
        · exact ⟨k, by simpa using hk⟩
      have h1 : (-1 : ℝ) ≤ n ∧ (n : ℝ) ≤ 1 :=
        ⟨by linarith [s.2.2, t.2.1], by linarith [s.2.1, t.2.2]⟩
      have h2 : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      rcases show n = -1 ∨ n = 0 ∨ n = 1 by omega with rfl | rfl | rfl <;> push_cast at hn
      · exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1]),
          Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])⟩)
      · exact Or.inl (Subtype.ext (show (s : ℝ) = t by linarith))
      · exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [t.2.2, s.2.1]),
          Subtype.ext (show (t : ℝ) = 1 by linarith [t.2.2, s.2.1])⟩)
    let idp : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
    have hend : line w hw 0 = line w hw 1 := Subtype.ext ((hfeq _ _).2 (by
      rcases hw with rfl | rfl
      · exact mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩
      · exact mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩))
    have hid := hlines _ ((idp.map (line w hw).continuous).cast rfl hend) w hw fun t => rfl
    refine IsPotentialPiece.range hX (line w hw) (fun u l => ?_) fun s t he => ?_
    · have : SimplyConnectedSpace I := by
        have : ContractibleSpace I :=
          (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
        infer_instance
      rw [τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic l (Path.refl u)).map (line w hw))]
      exact (τ.toFun_congr _ (Path.refl _) fun _ => rfl).trans (PathTransport.map_refl τ _)
    rcases hint s t he with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Path.refl s, (τ.toFun_congr _ (Path.refl _) fun _ => rfl).trans
        (PathTransport.map_refl τ _)⟩
    · exact ⟨idp, (τ.toFun_congr (idp.map (line w hw).continuous) ((idp.map (line w hw).continuous).cast rfl hend)
        fun _ => rfl).trans hid⟩
    · refine ⟨idp.symm, ?_⟩
      rw [← Path.map_symm, PathTransport.toFun_symm,
        (τ.toFun_congr (idp.map (line w hw).continuous)
          ((idp.map (line w hw).continuous).cast rfl hend) fun _ => rfl).trans hid, inv_one]
  set Gu := range (line 1 (Or.inl rfl))
  set Gv := range (line Complex.I (Or.inr rfl))
  have hG0 : Gu ∩ Gv = {line 1 (Or.inl rfl) 0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self _, 0, ?_⟩)
    · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 ((hfeq _ _).1 (congrArg Subtype.val ht))
      refine Subtype.ext ((hfeq _ _).2 (mem_gaussLattice.2 ⟨⟨-m, ?_⟩, 0, by simp⟩))
      simp at hm ⊢
      linarith
    · exact Subtype.ext (congrArg f (by simp))
  have hG : IsPotentialPiece τ (Gu ∪ Gv) := (hline 1 (Or.inl rfl)).union hX (hline Complex.I (Or.inr rfl))
    (by rw [hG0]; exact isPathConnected_singleton _)
  -- the edge of the square lies in the lines, and the lines on it modulo the periods
  have hedge : ∀ (z : ℂ) (hz : f z ∈ W), boxNorm z = 1 / 2 → (⟨f z, hz⟩ : ↥W) ∈ Gu ∪ Gv := by
    intro z hz hb
    have h1 : |z.re| ≤ 1 / 2 := hb ▸ le_max_left _ _
    have h2 : |z.im| ≤ 1 / 2 := hb ▸ le_max_right _ _
    rw [abs_le] at h1 h2
    rcases max_choice |z.re| |z.im| with he | he
    · refine Or.inr ⟨⟨z.im + 1 / 2, by constructor <;> linarith⟩,
        Subtype.ext ((hfeq _ _).2 (mem_gaussLattice.2 ⟨?_, 0, by simp [hcim]⟩))⟩
      rcases (abs_eq (by norm_num)).1 (he.symm.trans hb) with h' | h'
      · exact ⟨1, by simp [hcre, h']; norm_num⟩
      · exact ⟨0, by simp [hcre, h']⟩
    · refine Or.inl ⟨⟨z.re + 1 / 2, by constructor <;> linarith⟩,
        Subtype.ext ((hfeq _ _).2 (mem_gaussLattice.2 ⟨⟨0, by simp [hcre]⟩, ?_⟩))⟩
      rcases (abs_eq (by norm_num)).1 (he.symm.trans hb) with h' | h'
      · exact ⟨1, by simp [hcim, h']; norm_num⟩
      · exact ⟨0, by simp [hcim, h']⟩
  have hinside : ∀ (z : ℂ) (y : ↥W), boxNorm z < 1 / 2 → (y : M) = f z → y ∉ Gu ∪ Gv := by
    rintro z y hb hy (⟨t, rfl⟩ | ⟨t, rfl⟩)
    all_goals
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hb
      rw [abs_lt] at h1 h2
      obtain ⟨⟨m, hm⟩, k, hk⟩ := mem_gaussLattice.1 ((hfeq _ _).1 hy.symm)
    · simp [hcim] at hk
      have a : (-1 : ℝ) < k ∧ (k : ℝ) < 0 := ⟨by linarith, by linarith⟩
      have : -1 < k ∧ k < 0 := ⟨by exact_mod_cast a.1, by exact_mod_cast a.2⟩
      omega
    · simp [hcre] at hm
      have a : (-1 : ℝ) < m ∧ (m : ℝ) < 0 := ⟨by linarith, by linarith⟩
      have : -1 < m ∧ m < 0 := ⟨by exact_mod_cast a.1, by exact_mod_cast a.2⟩
      omega
  -- the cylinder between the puncture and the edge
  have hbpos : ∀ z : Circle, 0 < boxNorm z := fun z => by
    linarith [norm_le_boxNorm (z : ℂ), Circle.norm_coe z]
  set ρ : Circle × I → ℝ := fun p => (1 - (p.2 : ℝ)) * r + (p.2 : ℝ) * (2 * boxNorm p.1)⁻¹ with hρ
  have hgap : ∀ z : Circle, r < (2 * boxNorm z)⁻¹ := fun z => by
    have h1 : boxNorm z ≤ 1 := (boxNorm_le_norm _).trans (Circle.norm_coe z).le
    calc r < 1 / 2 := by linarith
      _ ≤ (2 * boxNorm z)⁻¹ := by
        rw [one_div]
        exact (inv_le_inv₀ two_pos (by linarith [hbpos z])).2 (by linarith)
  have hρr : ∀ p, r ≤ ρ p := fun p => by nlinarith [hgap p.1, p.2.2.1, hρ]
  have hρb : ∀ p, ρ p * boxNorm p.1 ≤ 1 / 2 ∧
      (p.2 ≠ 1 → ρ p * boxNorm p.1 < 1 / 2) ∧ (p.2 = 1 → ρ p * boxNorm p.1 = 1 / 2) := fun p => by
    have e : ρ p * boxNorm p.1 = (1 - (p.2 : ℝ)) * (r * boxNorm p.1) + (p.2 : ℝ) * (1 / 2) := by
      have := (hbpos p.1).ne'
      simp only [hρ]
      field_simp
    have hlt : r * boxNorm p.1 < 1 / 2 := by
      nlinarith [boxNorm_le_norm (p.1 : ℂ), Circle.norm_coe p.1, hbpos p.1]
    refine ⟨by rw [e]; nlinarith [p.2.2.2], fun hne => ?_, fun he => by rw [e, he]; simp⟩
    have : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun he => hne (Subtype.ext he)
    rw [e]
    nlinarith
  set Q : Circle × I → ℂ := fun p => ρ p • (p.1 : ℂ) with hQ
  have hQb : ∀ p, boxNorm (Q p) = ρ p * boxNorm p.1 := fun p =>
    boxNorm_smul (hr.le.trans (hρr p)) _
  have hQn : ∀ p, ‖Q p‖ = ρ p := fun p => hnorm _ _ (hr.le.trans (hρr p))
  have hQP : ∀ p, Q p ∈ puncturedPlane r := fun p => by
    refine mem_puncturedPlane hr4 (by rw [hQn]; exact hρr p) ?_
    linarith [norm_le_boxNorm (Q p), hQb p, (hρb p).1]
  have hρc : Continuous ρ := by
    simp only [hρ]
    refine (by fun_prop : Continuous fun p : Circle × I => (1 - (p.2 : ℝ)) * r).add
      ((by fun_prop : Continuous fun p : Circle × I => (p.2 : ℝ)).mul (Continuous.inv₀ ?_ ?_))
    · exact continuous_const.mul (continuous_boxNorm.comp (by fun_prop))
    · exact fun p => by linarith [hbpos p.1]
  let φ : C(Circle × I, ↥W) := ⟨fun p => ⟨f (Q p), hfP _ (hQP p)⟩,
    (hfc.comp (hρc.smul (by fun_prop))).subtype_mk _⟩
  have hφG : ∀ p, φ p ∈ Gu ∪ Gv ↔ p.2 = 1 := fun p => by
    refine ⟨fun hp => ?_, fun hp => hedge _ (φ p).2 ((hQb p).trans ((hρb p).2.2 hp))⟩
    by_contra hne
    exact hinside (Q p) (φ p) ((hQb p).trans_lt ((hρb p).2.1 hne)) rfl hp
  let H : φ.Homotopy (φ.comp ⟨fun p => (p.1, 1), by fun_prop⟩) :=
    { toFun := fun q => φ (q.2.1, max q.2.2 q.1)
      continuous_toFun := φ.continuous.comp (by fun_prop)
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [max_eq_right (show p.2 ≤ (1 : I) from p.2.2.2)] }
  have hT : IsPotentialPiece τ (Gu ∪ Gv ∪ range φ) := by
    refine hG.attach_retract hX φ H (fun p => (hφG _).2 rfl) ?_ fun p p' he hp => ?_
    · have : φ ⁻¹' (Gu ∪ Gv) = range fun z : Circle => ((z, 1) : Circle × I) := by
        ext ⟨z, t⟩
        rw [mem_preimage, hφG]
        constructor
        · rintro rfl
          exact ⟨z, rfl⟩
        · rintro ⟨w, hw⟩
          exact (congrArg Prod.snd hw).symm
      rw [this]
      exact isPathConnected_range (by fun_prop)
    · have h1 : p.2 ≠ 1 := fun hh => hp ((hφG p).2 hh)
      have hz : Q p' = Q p := eq_of_boxNorm ((hfeq _ _).1 (congrArg Subtype.val he))
        ((hQb p).trans_lt ((hρb p).2.1 h1)) ((hQb p').trans_le (hρb p').1)
      have hρe : ρ p' = ρ p := by rw [← hQn, ← hQn, hz]
      have hz1 : p.1 = p'.1 := by
        refine Circle.ext (smul_right_injective ℂ (hr.trans_le (hρr p)).ne' ?_)
        change ρ p • (p.1 : ℂ) = ρ p • (p'.1 : ℂ)
        conv_rhs => rw [← hρe]
        exact hz.symm
      refine Prod.ext hz1 (Subtype.ext ?_)
      simp only [hρ, ← hz1] at hρe
      nlinarith [hgap p.1]
  have hTeq : Gu ∪ Gv ∪ range φ = Subtype.val ⁻¹' T.punctured pq := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨p, rfl⟩)
      exacts [⟨_, hmem _ (Or.inl rfl) t, rfl⟩, ⟨_, hmem _ (Or.inr rfl) t, rfl⟩, ⟨_, hQP p, rfl⟩]
    · intro y hy
      obtain ⟨z, ⟨hzP, hzre, hzim⟩, hzy⟩ := (T.punctured_eq h 0).subset hy
      rw [sub_zero] at hzre hzim
      have hb : boxNorm z ≤ 1 / 2 := max_le hzre hzim
      have hn : r ≤ ‖z‖ := by simpa using hzP 0 (zero_mem _)
      have hn0 : 0 < ‖z‖ := hr.trans_le hn
      set u : Circle := ⟨(‖z‖⁻¹ : ℝ) • z, by
        rw [← SetLike.mem_coe, Submonoid.unitSphere, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk,
          mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']⟩
      have hub : boxNorm (u : ℂ) = ‖z‖⁻¹ * boxNorm z := boxNorm_smul (by positivity) z
      set d := (2 * boxNorm (u : ℂ))⁻¹ with hd
      have hzd : ‖z‖ ≤ d := by
        rw [hd, le_inv_comm₀ hn0 (by linarith [hbpos u]), hub]
        calc 2 * (‖z‖⁻¹ * boxNorm z) = ‖z‖⁻¹ * (2 * boxNorm z) := by ring
          _ ≤ ‖z‖⁻¹ := mul_le_of_le_one_right (by positivity) (by linarith)
      have hdr : 0 < d - r := by linarith [hgap u]
      refine Or.inr ⟨(u, ⟨(‖z‖ - r) / (d - r), div_nonneg (by linarith) hdr.le,
        (div_le_one hdr).2 (by linarith)⟩), Subtype.ext ?_⟩
      change f (Q _) = (y : M)
      rw [← hzy]
      refine congrArg f ?_
      have e : (1 - (‖z‖ - r) / (d - r)) * r + (‖z‖ - r) / (d - r) * d = ‖z‖ := by
        field_simp
        ring
      simp only [hQ, hρ, ← hd, e]
      simp [u, hn0.ne']
  -- the tube
  have htubeW : ∀ p : Circle × I,
      T.tubePoint pq (r • (p.1 : ℂ), p.2 * T.height) ∈ T.tube pq := fun p => by
    rw [T.tube_eq]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · exact mem_sphere_zero_iff_norm.2 (hnorm _ _ hr.le)
    · exact ⟨by nlinarith [p.2.2.1, T.height_pos.1], by nlinarith [p.2.2.2, T.height_pos.1]⟩
  let tb : C(Circle × I, ↥W) := ⟨fun p =>
    ⟨T.tubePoint pq (r • (p.1 : ℂ), p.2 * T.height), hW (Or.inl (htubeW p))⟩, by
      refine Continuous.subtype_mk ?_ _
      refine (T.continuousOn_tubePoint h).comp_continuous (by fun_prop) fun p => ?_
      exact ⟨mem_sphere_zero_iff_norm.2 (hnorm _ _ hr.le),
        by nlinarith [p.2.2.1, T.height_pos.1], by nlinarith [p.2.2.2, T.height_pos.1]⟩⟩
  have htbmem : ∀ p : Circle × I, (r • (p.1 : ℂ), (p.2 : ℝ) * T.height) ∈ T.tubeDomain := fun p =>
    ⟨mem_sphere_zero_iff_norm.2 (hnorm _ _ hr.le),
      by nlinarith [p.2.2.1, T.height_pos.1], by nlinarith [p.2.2.2, T.height_pos.1]⟩
  have htbtop : ∀ z : Circle, (tb (z, 1) : M) = f (r • (z : ℂ)) := fun z => by
    have e := T.torus_eq pq h (r • (z : ℂ)) 0 (hnorm _ _ hr.le).le (by simp [hr.le, ← hrdef])
    rw [add_zero] at e
    simpa [tb, tubePoint, hf] using e.symm
  have htbP : ∀ p, tb p ∈ (Subtype.val ⁻¹' T.punctured pq : Set ↥W) ↔ p.2 = 1 := fun p => by
    constructor
    · rintro ⟨z, -, hz⟩
      obtain ⟨-, ht, -⟩ := T.torus_mem_tube pq h pq h z (r • (p.1 : ℂ)) ((p.2 : ℝ) * T.height)
        (htbmem p).2 (hnorm _ _ hr.le).le hz
      exact Subtype.ext (mul_right_cancel₀ T.height_pos.1.ne' (ht.trans (one_mul _).symm))
    · intro hp
      obtain ⟨z, t⟩ := p
      obtain rfl : t = 1 := hp
      refine ⟨r • (z : ℂ), mem_puncturedPlane hr4 ?_ ?_, (htbtop z).symm⟩ <;>
        rw [hnorm _ _ hr.le]
      linarith
  let Htb : tb.Homotopy (tb.comp ⟨fun p => (p.1, 1), by fun_prop⟩) :=
    { toFun := fun q => tb (q.2.1, max q.2.2 q.1)
      continuous_toFun := tb.continuous.comp (by fun_prop)
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [max_eq_right (show p.2 ≤ (1 : I) from p.2.2.2)] }
  have hfin : IsPotentialPiece τ ((Subtype.val ⁻¹' T.punctured pq : Set ↥W) ∪ range tb) := by
    refine (hTeq ▸ hT).attach_retract hX tb Htb (fun p => (htbP _).2 rfl) ?_ fun p p' he _ => ?_
    · have : tb ⁻¹' (Subtype.val ⁻¹' T.punctured pq) =
          range fun z : Circle => ((z, 1) : Circle × I) := by
        ext ⟨z, t⟩
        rw [mem_preimage, htbP]
        constructor
        · rintro rfl
          exact ⟨z, rfl⟩
        · rintro ⟨w, hw⟩
          exact (congrArg Prod.snd hw).symm
      rw [this]
      exact isPathConnected_range (by fun_prop)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (T.injOn_tubePoint h (htbmem p) (htbmem p') (congrArg Subtype.val he))
      exact Prod.ext (Circle.ext (smul_right_injective ℂ hr.ne' h1))
        (Subtype.ext (mul_right_cancel₀ T.height_pos.1.ne' h2))
  convert hfin using 1
  refine Subset.antisymm ?_ ?_
  · rintro y (hy | hy)
    · obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, hat⟩ := hy
      rw [mem_sphere_zero_iff_norm] at ha
      refine Or.inr ⟨(⟨r⁻¹ • a, ?_⟩, ⟨t / T.height, div_nonneg ht.1 T.height_pos.1.le,
        (div_le_one T.height_pos.1).2 ht.2⟩), Subtype.ext ?_⟩
      · rw [← SetLike.mem_coe, Submonoid.unitSphere, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk,
          mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ha,
          hrdef, inv_mul_cancel₀ T.tubeRadius_pos.1.ne']
      · rw [← hat]
        simp [tb, tubePoint, hr.ne', T.height_pos.1.ne']
    · exact Or.inl hy
  · rintro y (hy | ⟨p, rfl⟩)
    exacts [Or.inr hy, Or.inl (htubeW p)]

end TubedDiscs

end DiscEmbedding

end
