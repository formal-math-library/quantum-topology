/-
The straight picture of a cable, and pictures which turn back at the lower edge.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Pictures
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackCylinder
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Straight pictures and turnbacks

The straight bands over the strands of a cable are a flat picture, which is carried to the straight
strands of the cylinder.  A flat picture whose lines keep apart a column over two neighbouring
strands at the lower edge, up to some level, and are connected there turns back in the cylinder,
so that the vectors of its gluings vanish.

## Main definitions

* `GilmerMasbaum.columnBox`, `GilmerMasbaum.columnShare`: a column over two strands of a cable,
  and the open share of the two strands around it.
* `GilmerMasbaum.columnGuard`: the neighbourhoods which keep a column apart.

## Main results

* `GilmerMasbaum.exists_straightPicture`, `GilmerMasbaum.iUnion_straightPictures`
* `GilmerMasbaum.IsFlatPicture.turnback`
* `GilmerMasbaum.isConnected_pictures`, `GilmerMasbaum.mk_pictures_eq_zero`
-/

noncomputable section

open Set Function Manifold BordismB
open scoped Manifold ContDiff Topology

namespace GilmerMasbaum

/-- The boundary of the strip of the pictures consists of its two edges. -/
theorem mem_regionBoundary_pictureRegion {p : ℝ × ℝ} :
    p ∈ Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion ↔ p.2 = -24 ∨ p.2 = 24 := by
  have h : pictureRegion = univ ×ˢ Icc (-24 : ℝ) 24 := by ext; simp [pictureRegion]
  rw [Skein.regionBoundary, h, frontier_univ_prod_eq, frontier_Icc (by norm_num)]
  have hb : (𝓘(ℝ, ℝ × ℝ)).boundary (ℝ × ℝ) = (∅ : Set (ℝ × ℝ)) :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  simp [hb]

variable {c : ℕ}

/-- A point of a strand lies strictly over the interval. -/
theorem abs_strandPlace_sub_lt (r : Fin c) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |strandPlace c r t - 3| < 3 / 2 := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
  have hr : (r : ℝ) + 1 ≤ c := by exact_mod_cast r.isLt
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have e : strandPlace c r t - 3 = 3 / 2 * ((4 * r + 2 - 2 * c + t) / (2 * c)) := by
    simp only [strandPlace, Skein.cableStrand, Skein.cableCentre]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_div, abs_of_pos (by positivity :
    (0 : ℝ) < 2 * c)]
  refine mul_lt_of_lt_one_right (by norm_num) ((div_lt_one (by positivity)).2 ?_)
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **The straight picture**: the bands over the strands of a cable. -/
theorem exists_straightPicture (c : ℕ) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture c c (strandLines c (Icc (-24) 24)) b a ∧
        Skein.bandSet b ∪ Skein.arcSet a = strandBands c (Icc (-24) 24) := by
  set h : ℝ → ℝ := fun s => -24 + s + 47 * Real.smoothTransition (2 * s - 1 / 2)
  have hd : ∀ s, HasDerivAt h
      (1 + 47 * (deriv Real.smoothTransition (2 * s - 1 / 2) * 2)) s := fun s => by
    have h0 := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (2 * s - 1 / 2)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1 / 2) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 / 2)
    have h3 : HasDerivAt (fun s => Real.smoothTransition (2 * s - 1 / 2))
        (deriv Real.smoothTransition (2 * s - 1 / 2) * 2) s :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) s h0 h2
    exact ((hasDerivAt_id s).const_add (-24 : ℝ)).add (h3.const_mul 47)
  have hpos : ∀ s, 0 < deriv h s := fun s => by
    rw [(hd s).deriv]
    have := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * s - 1 / 2)
    positivity
  have hmono : StrictMono h := strictMono_of_deriv_pos hpos
  have hlo : ∀ s, s ≤ 1 / 4 → h s = -24 + s := fun s hs => by
    simp only [h, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * s - 1 / 2 ≤ 0)]
    ring
  have hhi : ∀ s, 3 / 4 ≤ s → h s = 23 + s := fun s hs => by
    simp only [h, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * s - 1 / 2)]
    ring
  have h0 : h 0 = -24 := by rw [hlo 0 (by norm_num)]; norm_num
  have h1 : h 1 = 24 := by rw [hhi 1 (by norm_num)]; norm_num
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, h s ∈ Icc (-24 : ℝ) 24 := fun s hs =>
    ⟨h0.ge.trans (hmono.monotone hs.1), (hmono.monotone hs.2).trans h1.le⟩
  have hsmooth : ContDiff ℝ ∞ h :=
    (contDiff_const.add contDiff_id).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))
  let a : Fin c → ℝ × ℝ → ℝ × ℝ := fun r p => (strandPlace c r (-p.2), h p.1)
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsurj : ∀ v ∈ Icc (-24 : ℝ) 24, ∃ s ∈ Icc (0 : ℝ) 1, h s = v := fun v hv =>
    intermediate_value_Icc zero_le_one hsmooth.continuous.continuousOn (h0.symm ▸ h1.symm ▸ hv)
  have hset : Skein.bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → ℝ × ℝ) ∪ Skein.arcSet a =
      strandBands c (Icc (-24) 24) := by
    ext p
    constructor
    · rintro (⟨i, -⟩ | ⟨r, s, t, hs0, hs1, ht, rfl⟩)
      · exact i.elim0
      · exact ⟨hI s ⟨hs0, hs1⟩, r, -t, hneg (abs_le.1 ht), rfl⟩
    · rintro ⟨hv, r, t, ht, hp⟩
      obtain ⟨s, hs, hsv⟩ := hsurj _ hv
      refine Or.inr ⟨r, s, -t, hs.1, hs.2, abs_le.2 (hneg ht), ?_⟩
      exact Prod.ext (by simp [a, hp]) hsv
  refine ⟨0, c, Fin.elim0, a, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hset⟩
  · refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, fun r => ?_, fun r p hp => ?_, ?_, fun i => i.elim0,
      fun r p hp => ?_, fun r => ?_, fun j => ?_⟩
    · refine (ContDiff.prodMk ?_ (hsmooth.comp contDiff_fst)).contMDiff.contMDiffOn
      simp only [strandPlace, Skein.cableStrand]
      fun_prop
    · have hq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
      have hD : HasFDerivAt (a r)
          (((-(3 / 2) * (1 / (2 * (c : ℝ)))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            ((deriv h p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
        refine HasFDerivAt.prodMk ?_ ?_
        · have := (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg.mul_const
            (1 / (2 * (c : ℝ)))).const_add (Skein.cableCentre c r)).const_mul (3 / 2 : ℝ)
            |>.const_add 3
          refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv
            ?_
          · simp only [strandPlace, Skein.cableStrand, Pi.neg_apply]
            ring
          · ext <;> simp
        · exact ((hsmooth.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
            hasFDerivAt_fst)
      rw [mfderivWithin_eq_fderivWithin, hD.hasFDerivWithinAt.fderivWithin hq]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' : ((-(3 / 2) * (1 / (2 * (c : ℝ)))) * v.2, deriv h p.1 * v.1) = ((0 : ℝ), (0 : ℝ)) :=
        hv
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hv'
      have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
      exact Prod.ext ((mul_eq_zero.1 e₂).resolve_left (hpos p.1).ne')
        ((mul_eq_zero.1 e₁).resolve_left (by positivity))
    · intro r r' p hp p' hp' e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      have e₁' : Skein.cableStrand c r (-p.2) = Skein.cableStrand c r' (-p'.2) := by
        simpa [a, strandPlace] using e₁
      obtain ⟨rfl, et⟩ := Skein.cableStrand_eq_cableStrand (hneg hp.2) (hneg hp'.2) e₁'
      exact ⟨rfl, Prod.ext (hmono.injective e₂) (neg_injective et)⟩
    · refine ⟨hI _ hp.1, mem_regionBoundary_pictureRegion.trans (or_congr ?_ ?_)⟩
      · exact h0 ▸ hmono.injective.eq_iff
      · exact h1 ▸ hmono.injective.eq_iff
    · refine ⟨Fin.castAdd c r, Fin.natAdd c r, fun t ht => ⟨?_, ?_⟩⟩
      · simp [a, pictureEnd, h0]
      · simp only [a, pictureEnd, Fin.append_right, h1]
    · refine Fin.addCases (fun r => ⟨r, Or.inl ?_⟩) (fun r => ⟨r, Or.inr ?_⟩) j
      · simp [a, pictureEnd, h0]
      · simp only [a, pictureEnd, Fin.append_right, h1]
  · ext p
    constructor
    · rintro (⟨i, -⟩ | ⟨r, s, hs, rfl⟩)
      · exact i.elim0
      · exact ⟨hI s hs, r, by simp [a]⟩
    · rintro ⟨hv, r, hp⟩
      obtain ⟨s, hs, hsv⟩ := hsurj _ hv
      exact Or.inr ⟨r, s, hs, Prod.ext (by simp [a, hp]) hsv⟩
  · rw [hset]
    rintro p ⟨-, r, t, ht, hp⟩
    rw [hp]
    exact abs_strandPlace_sub_lt r ht
  · rw [hset]
    ext p
    simp only [strandBands, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, hr⟩, h2⟩; exact ⟨⟨h1, h2⟩, hr⟩
    · rintro ⟨⟨h1, h2⟩, hr⟩; exact ⟨⟨⟨h1, h2.trans (by norm_num)⟩, hr⟩, h2⟩
  · rw [hset]
    ext p
    simp only [strandBands, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨⟨-, h1⟩, hr⟩, h2⟩; exact ⟨⟨h2, h1⟩, hr⟩
    · rintro ⟨⟨h1, h2⟩, hr⟩; exact ⟨⟨⟨le_trans (by norm_num) h1, h2⟩, hr⟩, h1⟩
  · rintro r (_ | _)
    · refine ⟨1, 1 / 4, by norm_num, by norm_num, fun s hs t _ => ?_⟩
      simp [a, Skein.endGerm_false, hlo s hs.2, h0]
    · refine ⟨-1, 1 / 4, by norm_num, by norm_num, fun s hs t _ => ?_⟩
      simp [a, Skein.endGerm_true, hhi (1 - s) (by linarith [hs.2]), h1]
      ring

/-- The column over the strands `k` to `k'` up to the level `v`. -/
def columnBox (c : ℕ) (k k' : Fin c) (v : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ v ∧ p.1 ∈ Icc (strandPlace c k (-1)) (strandPlace c k' 1)}

/-- The open share of the strands `k` to `k'` below the level `v`. -/
def columnShare (c : ℕ) (k k' : Fin c) (v : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 < v ∧ p.1 ∈ Ioo (strandPlace c k (-2)) (strandPlace c k' 2)}

/-- Neighbourhoods which keep the column over the strands `k` to `k'` up to the level `v` apart:
its interior, and the points outside the share or above the level. -/
def columnGuard (c : ℕ) (k k' : Fin c) (v : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 < v ∧ p.1 ∈ Ioo (strandPlace c k (-1)) (strandPlace c k' 1)} ∪
    {p | p.1 ∉ Icc (strandPlace c k (-2)) (strandPlace c k' 2) ∨ v < p.2}

theorem isOpen_columnGuard (c : ℕ) (k k' : Fin c) (v : ℝ) : IsOpen (columnGuard c k k' v) :=
  ((isOpen_lt continuous_snd continuous_const).inter (isOpen_Ioo.preimage continuous_fst)).union
    ((isClosed_Icc.isOpen_compl.preimage continuous_fst).union
      (isOpen_lt continuous_const continuous_snd))

/-- A point of a strand is in the column of two neighbours or outside their share. -/
theorem strandPlace_mem_column_or {k k' : Fin c} (hk : (k : ℕ) + 1 = k') (r : Fin c) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    strandPlace c r t ∈ Icc (strandPlace c k (-1)) (strandPlace c k' 1) ∨
      strandPlace c r t ∉ Icc (strandPlace c k (-2)) (strandPlace c k' 2) := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
  have hk' : (k : ℝ) + 1 = k' := by exact_mod_cast hk
  have e : ∀ (r : Fin c) (t : ℝ), strandPlace c r t =
      3 / 2 + 3 / (4 * c) * (4 * r + 2 + t) := fun r t => by
    simp only [strandPlace, Skein.cableStrand, Skein.cableCentre]
    field_simp
    ring
  have h0 : (0 : ℝ) < 3 / (4 * c) := by positivity
  simp only [e, mem_Icc, add_le_add_iff_left, mul_le_mul_iff_of_pos_left h0]
  rcases lt_trichotomy (r : ℕ) k with h | h | h
  · have : (r : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact Or.inr fun h' => by linarith [h'.1, ht.2]
  · have : (r : ℝ) = k := by exact_mod_cast h
    exact Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rcases eq_or_lt_of_le (show (k' : ℕ) ≤ r by omega) with h' | h'
    · have : (r : ℝ) = k' := by exact_mod_cast h'.symm
      exact Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have : (k' : ℝ) + 1 ≤ r := by exact_mod_cast h'
      exact Or.inr fun h'' => by linarith [h''.2, ht.1]

variable {n N M : ℕ} {S : Set (ℝ × ℝ)} {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}

/-- **A turnback in the plane**: bands which keep a column at the lower edge apart, along lines
connected there, are connected there and apart from the rest. -/
theorem IsFlatPicture.turnback (h : IsFlatPicture c n S b a) {k k' : Fin c}
    (hk : (k : ℕ) + 1 = k') {v : ℝ} (hv : v ∈ Ioo (-22 : ℝ) 22)
    (hU : Skein.bandSet b ∪ Skein.arcSet a ⊆ columnGuard c k k' v ∪
      strandBands c (Icc (-24) (-22)) ∪ strandBands n (Icc 22 24))
    (hS : IsConnected (S ∩ columnShare c k k' v)) :
    IsConnected ((Skein.bandSet b ∪ Skein.arcSet a) ∩ columnBox c k k' v) ∧
      (Skein.bandSet b ∪ Skein.arcSet a) ∩ columnShare c k k' v =
        (Skein.bandSet b ∪ Skein.arcSet a) ∩ columnBox c k k' v := by
  set O := columnShare c k k' v
  set B : Set (ℝ × ℝ) :=
    {p | p.1 ∉ Icc (strandPlace c k (-2)) (strandPlace c k' 2) ∨ v < p.2}
  have hO : IsOpen O :=
    (isOpen_lt continuous_snd continuous_const).inter (isOpen_Ioo.preimage continuous_fst)
  have hB : IsOpen B := (isClosed_Icc.isOpen_compl.preimage continuous_fst).union
    (isOpen_lt continuous_const continuous_snd)
  have hOB : Disjoint O B := Set.disjoint_left.2 fun p hp hp' =>
    hp'.elim (fun h => h (Ioo_subset_Icc_self hp.2)) (fun h => absurd hp.1 h.le.not_gt)
  have hsh : ∀ r : Fin c, strandPlace c r (-2) < strandPlace c r (-1) ∧
      strandPlace c r 1 < strandPlace c r 2 := fun r => by
    have : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
    simp only [strandPlace, Skein.cableStrand]
    constructor <;> (gcongr; norm_num)
  have hkey : ∀ p ∈ Skein.bandSet b ∪ Skein.arcSet a,
      (p ∈ O ∧ p ∈ columnBox c k k' v) ∨ (p ∈ B ∧ p ∉ columnBox c k k' v) := by
    have hBbox : ∀ p ∈ B, p ∉ columnBox c k k' v := by
      rintro p (hp | hp) hp'
      · exact hp ⟨(hsh k).1.le.trans hp'.2.1, hp'.2.2.trans (hsh k').2.le⟩
      · exact absurd hp'.1 hp.not_ge
    intro p hp
    rcases hU hp with ((⟨h1, h2⟩ | hp') | ⟨h1, r, t, ht, h2⟩) | ⟨h1, -⟩
    · exact Or.inl ⟨⟨h1, (hsh k).1.trans h2.1, h2.2.trans (hsh k').2⟩, h1.le,
        Ioo_subset_Icc_self h2⟩
    · exact Or.inr ⟨hp', hBbox p hp'⟩
    · have hpv : p.2 < v := lt_of_le_of_lt h1.2 hv.1
      rcases strandPlace_mem_column_or hk r ht with hc | hc <;> rw [← h2] at hc
      · exact Or.inl ⟨⟨hpv, (hsh k).1.trans_le hc.1, hc.2.trans_lt (hsh k').2⟩, hpv.le, hc⟩
      · exact Or.inr ⟨Or.inl hc, hBbox p (Or.inl hc)⟩
    · exact Or.inr ⟨Or.inr (lt_of_lt_of_le hv.2 h1.1),
        hBbox p (Or.inr (lt_of_lt_of_le hv.2 h1.1))⟩
  have hsub : Skein.bandSet b ∪ Skein.arcSet a ⊆ O ∪ B := fun p hp =>
    (hkey p hp).elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have heq : (Skein.bandSet b ∪ Skein.arcSet a) ∩ O =
      (Skein.bandSet b ∪ Skein.arcSet a) ∩ columnBox c k k' v := Set.ext fun p =>
    ⟨fun hp => ⟨hp.1, (hkey p hp.1).elim (fun h => h.2)
      fun h => absurd hp.2 (hOB.notMem_of_mem_right h.1)⟩,
    fun hp => ⟨hp.1, (hkey p hp.1).elim (fun h => h.1) fun h => absurd hp.2 h.2⟩⟩
  refine ⟨?_, heq⟩
  rw [← heq]
  have hcore : S ⊆ Skein.bandSet b ∪ Skein.arcSet a := by
    rw [← h.core_eq]
    rintro _ (⟨i, s, rfl⟩ | ⟨j, s, hs, rfl⟩)
    · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  refine ⟨⟨x₀, hcore hx₀.1, hx₀.2⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
  -- the band through the point
  obtain ⟨T, hT, hyT, hTsub, m, hmT, hmS⟩ : ∃ T, IsPreconnected T ∧ y ∈ T ∧
      T ⊆ Skein.bandSet b ∪ Skein.arcSet a ∧ ∃ m, m ∈ T ∧ m ∈ S := by
    obtain ⟨⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩, -⟩ := hy
    · refine ⟨b i '' (univ ×ˢ Icc (-1) 1), ?_, mem_image_of_mem _ ⟨trivial, abs_le.1 ht⟩, ?_,
        b i (s, 0), mem_image_of_mem _ ⟨trivial, by norm_num⟩, ?_⟩
      · exact (isPreconnected_univ.prod isPreconnected_Icc).image _
          (h.param.1.1 i).continuous.continuousOn
      · rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩
        exact Or.inl ⟨i, s', t', abs_le.2 ht', rfl⟩
      · rw [← h.core_eq]
        exact Or.inl ⟨i, s, rfl⟩
    · refine ⟨a j '' (Icc 0 1 ×ˢ Icc (-1) 1), ?_,
        mem_image_of_mem _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, ?_,
        a j (s, 0), mem_image_of_mem _ ⟨⟨hs0, hs1⟩, by norm_num⟩, ?_⟩
      · exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
          (h.param.2.2.1 j).continuousOn
      · rintro _ ⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩
        exact Or.inr ⟨j, s', t', hs'.1, hs'.2, abs_le.2 ht', rfl⟩
      · rw [← h.core_eq]
        exact Or.inr ⟨j, s, ⟨hs0, hs1⟩, rfl⟩
  have hTO : T ⊆ O :=
    hT.subset_left_of_subset_union hO hB hOB (hTsub.trans hsub) ⟨y, hyT, hy.2⟩
  refine ⟨(S ∩ O) ∪ T, union_subset (inter_subset_inter_left _ hcore) (subset_inter hTsub hTO),
    Or.inl hx₀, Or.inr hyT, hS.isPreconnected.union' ⟨m, ⟨hmS, hTO hmT⟩, hmT⟩ hT⟩

section Cylinder

open WRT WRT.PointStateSpace

variable {S : ExtendedSurface} {P : BandedPoints S} {θ : ℝ → ℝ} {κ : ℝ}

/-- The levels go strictly down from `1` to `0` on the strip. -/
theorem IsPictureLevels.spec (hθ : IsPictureLevels θ κ) :
    StrictAntiOn θ (Icc (-24) 24) ∧ θ (-24) = 1 ∧ θ 24 = 0 := by
  obtain ⟨δ, hδ, he⟩ := hθ.edges
  obtain ⟨h1, h2⟩ := he 0 (left_mem_Icc.2 hδ.le)
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _) hθ.smooth.continuous.continuousOn
    fun v hv => hθ.deriv_neg v (interior_subset hv), ?_, ?_⟩
  · simpa [collarProfile] using h1
  · simpa [collarProfile] using h2

/-- The coordinates of a point of the strip in the cylinder. -/
theorem pictureChart_spec (hθ : IsPictureLevels θ κ) (i : Fin P.count) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-24 : ℝ) 24) :
    ((cylinderDiffeomorph S.surface (pictureChart P θ i p)).1 : ℝ) = θ p.2 ∧
      (cylinderDiffeomorph S.surface (pictureChart P θ i p)).2 =
        P.interval i ((p.1 - 3) / (3 / 2)) := by
  obtain ⟨hanti, h1, h0⟩ := hθ.spec
  have hI : θ p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨h0.ge.trans (hanti.antitoneOn hp (right_mem_Icc.2 (by norm_num)) hp.2),
      (hanti.antitoneOn (left_mem_Icc.2 (by norm_num)) hp hp.1).trans h1.le⟩
  refine ⟨?_, ?_⟩ <;> simp [pictureChart, projIcc_of_mem zero_le_one hI]

/-- The straight pictures of all cables are carried to the straight strands. -/
theorem iUnion_straightPictures (P : BandedPoints S) {θ : Fin P.count → ℝ → ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) κ) :
    (⋃ i, pictureChart P (θ i) i '' strandBands (P.colour i) (Icc (-24) 24)) = P.strands := by
  ext w
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, p, ⟨hv, r, t, ht, hp⟩, rfl⟩
    refine ⟨finSigmaFinEquiv ⟨i, r⟩, t, ht, ?_⟩
    rw [(pictureChart_spec (hθ i) i hv).2, hp, strandPlace]
    show P.interval (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)).1
      (Skein.cableStrand _ (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)).2 t) = _
    rw [Equiv.symm_apply_apply]
    congr 1
    ring
  · rintro ⟨j, t, ht, hj⟩
    obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    change P.interval (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)).1
      (Skein.cableStrand _ (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, r⟩)).2 t) = _ at hj
    rw [Equiv.symm_apply_apply] at hj
    obtain ⟨-, h1, h0⟩ := (hθ i).spec
    obtain ⟨v, hv, hvt⟩ := intermediate_value_Icc' (by norm_num : (-24 : ℝ) ≤ 24)
      (hθ i).smooth.continuous.continuousOn
      (show ((cylinderDiffeomorph S.surface w).1 : ℝ) ∈ Icc (θ i 24) (θ i (-24)) by
        rw [h0, h1]; exact (cylinderDiffeomorph S.surface w).1.2)
    refine ⟨i, (strandPlace (P.colour i) r t, v), ⟨hv, r, t, ht, rfl⟩,
      (cylinderDiffeomorph S.surface).injective ?_⟩
    refine Prod.ext (Subtype.ext ((pictureChart_spec (hθ i) i hv).1.trans hvt)) ?_
    refine ((pictureChart_spec (p := (strandPlace (P.colour i) r t, v)) (hθ i) i hv).2.trans ?_)
    refine Eq.trans ?_ hj
    rw [strandPlace]
    congr 1
    ring

variable {p : ℕ} {A : ℂˣ} {c' : Fin P.count → ℕ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
  {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
  {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ}

/-- **Pictures which turn back do so in the cylinder**: if the picture of one point turns back at
the lower edge, then the union with the pictures of the other points is connected and isolated in
the box over the two strands. -/
theorem isConnected_pictures {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) κ)
    (h : ∀ i, IsFlatPicture (P.colour i) (c' i) (S₀ i) (b i) (a i))
    {i : Fin P.count} {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k') {v : ℝ}
    (hv : v ∈ Ioo (-22 : ℝ) 22)
    (hU : Skein.bandSet (b i) ∪ Skein.arcSet (a i) ⊆ columnGuard _ k k' v ∪
      strandBands (P.colour i) (Icc (-24) (-22)) ∪ strandBands (c' i) (Icc 22 24))
    (hS : IsConnected (S₀ i ∩ columnShare _ k k' v)) :
    let W := ⋃ l, pictureChart P (θ l) l '' (Skein.bandSet (b l) ∪ Skein.arcSet (a l))
    θ i v ∈ Ioo (0 : ℝ) 1 ∧ IsConnected (W ∩ cylinderBox P i k k' (θ i v)) ∧
      ∃ O, IsOpen O ∧ W ∩ O = W ∩ cylinderBox P i k k' (θ i v) := by
  obtain ⟨hanti, h1, h0⟩ := (hθ i).spec
  set pic := fun l => Skein.bandSet (b l) ∪ Skein.arcSet (a l) with hpic
  have hcpt : ∀ l, IsCompact (pic l) := fun l => by
    refine (Skein.FramedLink.isCompact_coe
      (⟨_, N l, b l, (h l).param.1, rfl⟩ : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))).union ?_
    rw [show Skein.arcSet (a l) = ⋃ j, a l j '' (Icc 0 1 ×ˢ Icc (-1) 1) from Set.ext fun z =>
      ⟨fun ⟨j, s, t, h0, h1, ht, e⟩ => mem_iUnion.2 ⟨j, (s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, e⟩,
        fun hz => by
          obtain ⟨j, ⟨s, t⟩, ⟨hs, ht⟩, e⟩ := mem_iUnion.1 hz
          exact ⟨j, s, t, hs.1, hs.2, abs_le.2 ht, e⟩⟩]
    exact isCompact_iUnion fun j =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((h l).param.2.2.1 j).continuousOn
  have hreg : ∀ l, ∀ z ∈ pic l, z.2 ∈ Icc (-24 : ℝ) 24 ∧ (z.1 - 3) / (3 / 2) ∈ Icc (-1 : ℝ) 1 :=
    fun l z hz => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ((h l).over_interval z hz)
    refine ⟨?_, by constructor <;> linarith⟩
    rcases hz with ⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
    · exact interior_subset (s := pictureRegion) ((h l).param.2.1 j s t ht)
    · exact ((h l).param.2.2.2.2.2.2.1 j _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1
  have hcont : ∀ l, ContinuousOn (pictureChart P (θ l) l) (pic l) := fun l => by
    refine (cylinderDiffeomorph S.surface).symm.continuous.comp_continuousOn (ContinuousOn.prodMk
      (continuous_projIcc.comp ((hθ l).smooth.continuous.comp continuous_snd)).continuousOn ?_)
    exact (P.contMDiffOn_interval l).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun z hz => (hreg l z hz).2
  obtain ⟨hconn, hsep⟩ := (h i).turnback hk hv hU hS
  have hv' : v ∈ Icc (-24 : ℝ) 24 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have ha : θ i v ∈ Ioo (0 : ℝ) 1 :=
    ⟨h0 ▸ hanti hv' (right_mem_Icc.2 (by norm_num)) (by linarith [hv.2]),
      h1 ▸ hanti (left_mem_Icc.2 (by norm_num)) hv' (by linarith [hv.1])⟩
  have hbox : ∀ l, ∀ z ∈ pic l, (pictureChart P (θ l) l z ∈ cylinderBox P i k k' (θ i v) ↔
      l = i ∧ z ∈ columnBox _ k k' v) := fun l z hz => by
    obtain ⟨e1, e2⟩ := pictureChart_spec (P := P) (hθ l) l (hreg l z hz).1
    show _ ≤ _ ∧ _ ∈ _ ↔ _
    rw [e1, e2]
    constructor
    · rintro ⟨hle, s, hs, hse⟩
      have hkc : ∀ (r : Fin (P.colour i)) (u : ℝ), u ∈ Icc (-1 : ℝ) 1 →
          Skein.cableStrand _ r u ∈ Icc (-1 : ℝ) 1 := fun r u hu =>
        Skein.cableStrand_mem_Icc r hu
      obtain ⟨rfl, rfl⟩ := P.interval_injective i l s
        ⟨(hkc k (-1) (by norm_num)).1.trans hs.1, hs.2.trans (hkc k' 1 (by norm_num)).2⟩ _
        (hreg l z hz).2 hse
      refine ⟨rfl, (hanti.le_iff_ge hv' (hreg i z hz).1).1 hle, ?_, ?_⟩ <;>
        simp only [strandPlace] <;> linarith [hs.1, hs.2]
    · rintro ⟨rfl, hle, hs⟩
      refine ⟨hanti.antitoneOn (hreg _ z hz).1 hv' hle, _, ⟨?_, ?_⟩, rfl⟩
      · linarith [hs.1, show strandPlace _ k (-1) = 3 + 3 / 2 * Skein.cableStrand _ k (-1) from rfl]
      · linarith [hs.2, show strandPlace _ k' 1 = 3 + 3 / 2 * Skein.cableStrand _ k' 1 from rfl]
  set T := pictureChart P (θ i) i '' (pic i ∩ columnBox _ k k' v)
  set R := (pictureChart P (θ i) i '' (pic i \ columnShare _ k k' v)) ∪
    ⋃ (l) (_ : l ≠ i), pictureChart P (θ l) l '' pic l
  have hOo : IsOpen (columnShare (P.colour i) k k' v) :=
    (isOpen_lt continuous_snd continuous_const).inter (isOpen_Ioo.preimage continuous_fst)
  have hRc : IsClosed R := by
    refine IsClosed.union ?_ ?_
    · exact ((hcpt i).diff hOo |>.image_of_continuousOn
        ((hcont i).mono sdiff_subset)).isClosed
    · exact isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
        ((hcpt l).image_of_continuousOn (hcont l)).isClosed
  have hRb : Disjoint R (cylinderBox P i k k' (θ i v)) := Set.disjoint_left.2 fun w hw hw' => by
    rcases hw with ⟨z, ⟨hz, hzO⟩, rfl⟩ | hw
    · exact hzO (hsep.ge ⟨hz, ((hbox i z hz).1 hw').2⟩).2
    · obtain ⟨l, hl, z, hz, rfl⟩ := mem_iUnion₂.1 hw
      exact hl ((hbox l z hz).1 hw').1
  have hW : (⋃ l, pictureChart P (θ l) l '' pic l) = T ∪ R := by
    refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset ?_ (union_subset ?_ ?_))
    · by_cases hl : l = i
      · subst hl
        rintro _ ⟨z, hz, rfl⟩
        by_cases hzO : z ∈ columnShare _ k k' v
        exacts [Or.inl ⟨z, hsep.le ⟨hz, hzO⟩, rfl⟩, Or.inr (Or.inl ⟨z, ⟨hz, hzO⟩, rfl⟩)]
      · exact fun w hw => Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, hl, hw⟩))
    · exact (image_mono inter_subset_left).trans
        (subset_iUnion (fun l => pictureChart P (θ l) l '' pic l) i)
    · exact (image_mono sdiff_subset).trans
        (subset_iUnion (fun l => pictureChart P (θ l) l '' pic l) i)
    · exact iUnion₂_subset fun l _ => subset_iUnion (fun l => pictureChart P (θ l) l '' pic l) l
  obtain ⟨hc, O', hO', hWO⟩ := isolated_union (hconn.image _ ((hcont i).mono inter_subset_left))
    (by rintro _ ⟨z, hz, rfl⟩; exact (hbox i z hz.1).2 ⟨rfl, hz.2⟩) hRc hRb
  show _ ∈ _ ∧ IsConnected ((⋃ l, pictureChart P (θ l) l '' pic l) ∩ _) ∧ ∃ O, IsOpen O ∧
    (⋃ l, pictureChart P (θ l) l '' pic l) ∩ O = (⋃ l, pictureChart P (θ l) l '' pic l) ∩ _
  rw [hW]
  exact ⟨ha, hc, O', hO', hWO⟩

/-- **Pictures which turn back have no vectors**: if the picture of one point turns back at the
lower edge, the union with the pictures of the other points kills every filling. -/
theorem mk_pictures_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) κ)
    (h : ∀ i, IsFlatPicture (P.colour i) (c' i) (S₀ i) (b i) (a i))
    {i : Fin P.count} {k k' : Fin (P.colour i)} (hk : (k : ℕ) + 1 = k') {v : ℝ}
    (hv : v ∈ Ioo (-22 : ℝ) 22)
    (hU : Skein.bandSet (b i) ∪ Skein.arcSet (a i) ⊆ columnGuard _ k k' v ∪
      strandBands (P.colour i) (Icc (-24) (-22)) ∪ strandBands (c' i) (Icc 22 24))
    (hS : IsConnected (S₀ i ∩ columnShare _ k k' v))
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} {U : ExtendedBordismB E.1 S}
    {L : Set U.toBordismB.carrier} {X : ExtendedBordismB E.1 S}
    {j₁ : U.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : U.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂)
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    (hset : LX = j₁ '' L ∪
      j₂ '' ⋃ l, pictureChart P (θ l) l '' (Skein.bandSet (b l) ∪ Skein.arcSet (a l))) :
    mk p A (⟨E, X, LX, hLX⟩ : PointFilling P) = 0 := by
  obtain ⟨ha, hc, O, hO, hWO⟩ := isConnected_pictures hθ h hk hv hU hS
  exact mk_cylinder_turnback_eq_zero hp hA hk ha hc hO hWO hj hLX hset

end Cylinder

end GilmerMasbaum

end
