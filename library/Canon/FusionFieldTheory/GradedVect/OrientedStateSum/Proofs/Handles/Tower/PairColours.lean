/-
The colours of a slab with loops on both bridges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabZero
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabColours

/-!
# Colours of a slab with loops on both bridges

A slab of a hole has an upper and a lower bridge, and a pair of loops colours them one each.  To
the left of the slab let the colour be that of a tuple and to the right the base point.  This
colour is homotopic to the colour of a tuple: pushing the loop of the lower bridge through the
right part moves it to the upper one.  So the vector of a tuple extended by `h⁻¹ * s` is that of
the colour with the loops of `s` and `h` on the two bridges, which off the slab depends on the
shorter tuple alone and on the slab on `s` and `h` alone.

## Main definitions and results

* `FusionFieldTheory.Handles.slabGlue`: a map of the plane glued at a slab.
* `FusionFieldTheory.Handles.pairColour`: the colour with two loops.
* `FusionFieldTheory.Handles.homotopic_pairColour_planarColour`: **it is a colour of a tuple.**
* `FusionFieldTheory.Handles.Tower.levelVector_eq_pairColour`: **the vectors of the levels.**
-/

open Function FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
open Surface.StandardModel
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ} {a : ℝ}

/-- The centres of the holes increase. -/
theorem centre_lt_centre {i j : Fin g} (h : i < j) : centre g i < centre g j := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hij : (i : ℝ) < (j : ℝ) := by exact_mod_cast h
  rw [centre, centre]
  have h' : (2 * (i : ℝ) + 1) / g < (2 * (j : ℝ) + 1) / g :=
    div_lt_div_of_pos_right (by linarith) hg
  linarith

/-- A point up to a slab is off the slabs of the holes after it. -/
theorem le_abs_of_re_le (ha : 0 < a) {i j : Fin g} (hij : i ≤ j) {x : ℝ}
    (hx : x ≤ centre g i - a) : a ≤ |x - centre g j| := by
  have h : centre g i ≤ centre g j :=
    hij.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (centre_lt_centre h).le
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- A point from a slab on is off the slabs of the holes before it. -/
theorem le_abs_of_le_re (har : a < radius g) {i j : Fin g} (hji : j < i) {x : ℝ}
    (hx : centre g i - a ≤ x) : a ≤ |x - centre g j| := by
  have h := three_radius_lt_abs_sub_centre hji.ne
  rw [abs_of_nonpos (by linarith [centre_lt_centre hji])] at h
  have hr : (0 : ℝ) < radius g := radius_pos i
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The progress along the slab of a hole. -/
def slabTime (a : ℝ) (i : Fin g) (w : ℂ) : ℝ :=
  (w.re - centre g i + a) / (2 * a)

/-- At the start of a slab no time has passed. -/
theorem slabTime_start {i : Fin g} {w : ℂ} (h : w.re = centre g i - a) :
    slabTime a i w = 0 := by
  rw [slabTime, h, sub_sub_cancel_left, neg_add_cancel, zero_div]

/-- From the end of a slab on the time is over. -/
theorem one_le_slabTime (ha : 0 < a) {i : Fin g} {w : ℂ} (h : centre g i + a ≤ w.re) :
    1 ≤ slabTime a i w := by
  rw [slabTime, one_le_div (by linarith)]
  linarith

section Glue

variable {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B]

/-- A map with parameters glued at a slab from one before it and two functions of the time along
it, above and below the axis. -/
def slabGlue (a : ℝ) (i : Fin g) (f : Y → ℂ → B) (P M : Y → ℝ → B) (z : Y × ℂ) : B :=
  if z.2.re ≤ centre g i - a then f z.1 z.2
  else if 0 < z.2.im then P z.1 (slabTime a i z.2) else M z.1 (slabTime a i z.2)

/-- A glued map is continuous off the slit under the slab when its parts agree at both ends. -/
theorem continuousOn_slabGlue (ha : 0 < a) (i : Fin g) {f : Y → ℂ → B} {P M : Y → ℝ → B}
    (hf : ContinuousOn (uncurry f) (Set.univ ×ˢ slitPlane g a))
    (hP : Continuous (uncurry P)) (hM : Continuous (uncurry M))
    (h₀ : ∀ (y : Y) (w : ℂ), w.re = centre g i - a → f y w = P y 0 ∧ f y w = M y 0)
    (h₁ : ∀ (y : Y) (u : ℝ), 1 ≤ u → P y u = M y u) :
    ContinuousOn (slabGlue a i f P M) (Set.univ ×ˢ slitPlane g a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let T := ↥((Set.univ : Set Y) ×ˢ slitPlane g a)
  have hw : Continuous fun z : T => ((z : Y × ℂ).2) :=
    continuous_snd.comp continuous_subtype_val
  have hre := Complex.continuous_re.comp hw
  have him := Complex.continuous_im.comp hw
  have htime : ∀ F : Y → ℝ → B, Continuous (uncurry F) →
      Continuous fun z : T => F (z : Y × ℂ).1 (slabTime a i (z : Y × ℂ).2) := fun F hF =>
    hF.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (((hre.sub continuous_const).add continuous_const).div_const _))
  let S : Fin 3 → Set T := ![{z | (z : Y × ℂ).2.re ≤ centre g i - a},
    {z | centre g i - a ≤ (z : Y × ℂ).2.re ∧ 0 ≤ (z : Y × ℂ).2.im},
    {z | centre g i - a ≤ (z : Y × ℂ).2.re ∧ (z : Y × ℂ).2.im ≤ 0}]
  have hend : ∀ z : T, centre g i - a < (z : Y × ℂ).2.re → (z : Y × ℂ).2.im = 0 →
      1 ≤ slabTime a i (z : Y × ℂ).2 := fun z h h0 => one_le_slabTime ha <| by
    by_contra hc
    exact z.2.2 i (abs_le.2 ⟨by linarith, by linarith⟩) h0
  refine (locallyFinite_of_finite S).continuous ?_ (fun n => ?_) (fun n => ?_)
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases le_total (z : Y × ℂ).2.re (centre g i - a) with h | h
    · exact Set.mem_iUnion.2 ⟨0, h⟩
    · rcases le_total 0 (z : Y × ℂ).2.im with h' | h'
      · exact Set.mem_iUnion.2 ⟨1, h, h'⟩
      · exact Set.mem_iUnion.2 ⟨2, h, h'⟩
  · fin_cases n
    · exact isClosed_le hre continuous_const
    · exact (isClosed_le continuous_const hre).inter (isClosed_le continuous_const him)
    · exact (isClosed_le continuous_const hre).inter (isClosed_le him continuous_const)
  · fin_cases n
    · exact (continuousOn_iff_continuous_domRestrict.1 hf).continuousOn.congr fun z hz =>
        if_pos hz
    · refine (htime P hP).continuousOn.congr fun z hz => ?_
      rw [Set.domRestrict, slabGlue]
      split_ifs with h h'
      · have he := h.antisymm hz.1
        beta_reduce
        rw [slabTime_start he]
        exact (h₀ _ _ he).1
      · rfl
      · exact (h₁ _ _ (hend z (not_le.1 h) (le_antisymm (not_lt.1 h') hz.2))).symm
    · refine (htime M hM).continuousOn.congr fun z hz => ?_
      rw [Set.domRestrict, slabGlue]
      split_ifs with h h'
      · have he := h.antisymm hz.1
        beta_reduce
        rw [slabTime_start he]
        exact (h₀ _ _ he).2
      · exact absurd hz.2 h'.not_ge
      · rfl

end Glue

variable {B : Type} [TopologicalSpace B] {b : B}

/-- The colour with the loops `p` and `m` on the two bridges of the slab of `i`, that of a tuple
to the left of it and the base point to the right. -/
def pairColour (a : ℝ) (L : Fin g → Path b b) (i : Fin g) (p m : Path b b) (w : ℂ) : B :=
  slabGlue a i (fun _ : Unit => planarColour a L) (fun _ => p.extend) (fun _ => m.extend) ((), w)

variable {L L' : Fin g → Path b b} {i : Fin g} {p m : Path b b} {w : ℂ}

/-- At the ends of the slabs a colour of a tuple is the base point. -/
theorem planarColour_at_start (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b)
    (h : w.re = centre g i - a) : planarColour a L w = b :=
  planarColour_of_forall L fun j => Or.inl <| (lt_or_ge j i).elim
    (fun hj => le_abs_of_le_re har hj h.ge) fun hj => le_abs_of_re_le ha hj h.le

/-- To the left of the slab the colour is that of the tuple. -/
theorem pairColour_of_le (h : w.re ≤ centre g i - a) :
    pairColour a L i p m w = planarColour a L w :=
  if_pos h

/-- To the right of the slab it is the base point. -/
theorem pairColour_of_ge (ha : 0 < a) (h : centre g i + a ≤ w.re) :
    pairColour a L i p m w = b := by
  rw [pairColour, slabGlue, if_neg (by linarith : ¬w.re ≤ centre g i - a)]
  split_ifs
  · exact p.extend_of_one_le (one_le_slabTime ha h)
  · exact m.extend_of_one_le (one_le_slabTime ha h)

/-- From the slab on the colour does not see the tuple. -/
theorem pairColour_congr (ha : 0 < a) (har : a < radius g) (h : centre g i - a ≤ w.re) :
    pairColour a L i p m w = pairColour a L' i p m w := by
  rw [pairColour, pairColour, slabGlue, slabGlue]
  split_ifs with h'
  · exact (planarColour_at_start ha har L (h'.antisymm h)).trans
      (planarColour_at_start ha har L' (h'.antisymm h)).symm
  · rfl
  · rfl

/-- The colour with two loops is continuous on the slit plane. -/
theorem continuousOn_pairColour (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b)
    (i : Fin g) (p m : Path b b) : ContinuousOn (pairColour a L i p m) (slitPlane g a) := by
  have h := continuousOn_slabGlue (Y := Unit) (f := fun _ => planarColour a L)
    (P := fun _ => p.extend) (M := fun _ => m.extend) ha i
    ((continuousOn_planarColour ha har L).comp continuousOn_snd fun z hz => hz.2)
    (p.continuous_extend.comp continuous_snd) (m.continuous_extend.comp continuous_snd)
    (fun _ w hw => ⟨(planarColour_at_start ha har L hw).trans p.extend_zero.symm,
      (planarColour_at_start ha har L hw).trans m.extend_zero.symm⟩)
    fun _ u hu => (p.extend_of_one_le hu).trans (m.extend_of_one_le hu).symm
  exact h.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨trivial, hw⟩

/-- The colour with two loops is continuous on the domain. -/
theorem continuous_pairColour (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b)
    (i : Fin g) (p m : Path b b) :
    Continuous fun w : planarDomain g => pairColour a L i p m w :=
  (continuousOn_pairColour ha har L i p m).comp_continuous continuous_subtype_val fun w =>
    planarDomain_subset_slitPlane har w.2

/-- The colour with two loops as a map of the domain. -/
def pairColourMap (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b) (i : Fin g)
    (p m : Path b b) : C(planarDomain g, B) :=
  ⟨fun w => pairColour a L i p m w, continuous_pairColour ha har L i p m⟩

/-- The colour of a tuple as a map of the domain. -/
def planarColourMap (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b) :
    C(planarDomain g, B) :=
  ⟨fun w => planarColour a L w, continuous_planarColour ha har L⟩

/-- Loops on both bridges may be moved together, with one moving point at the end of the slab. -/
theorem homotopic_pairColour_of_square (ha : 0 < a) (har : a < radius g)
    (L : Fin g → Path b b) (i : Fin g) {p p' m m' : Path b b} (P M : C(I × ℝ, B))
    (hP : ∀ t, P (t, 0) = b) (hM : ∀ t, M (t, 0) = b)
    (hPM : ∀ (t : I) (u : ℝ), 1 ≤ u → P (t, u) = M (t, u))
    (hp : ∀ u, P (0, u) = p.extend u) (hm : ∀ u, M (0, u) = m.extend u)
    (hp' : ∀ u, P (1, u) = p'.extend u) (hm' : ∀ u, M (1, u) = m'.extend u) :
    (pairColourMap ha har L i p m).Homotopic (pairColourMap ha har L i p' m') := by
  have h := continuousOn_slabGlue (Y := I) (f := fun _ => planarColour a L)
    (P := fun t u => P (t, u)) (M := fun t u => M (t, u)) ha i
    ((continuousOn_planarColour ha har L).comp continuousOn_snd fun z hz => hz.2)
    P.continuous M.continuous
    (fun t w hw => ⟨(planarColour_at_start ha har L hw).trans (hP t).symm,
      (planarColour_at_start ha har L hw).trans (hM t).symm⟩)
    hPM
  exact ⟨{
    toFun := fun z => slabGlue a i (fun _ => planarColour a L) (fun t u => P (t, u))
      (fun t u => M (t, u)) (z.1, (z.2 : ℂ))
    continuous_toFun := h.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun z =>
        ⟨trivial, planarDomain_subset_slitPlane har z.2.2⟩
    map_zero_left := fun w => by
      simp [slabGlue, pairColourMap, pairColour, hp, hm]
    map_one_left := fun w => by
      simp [slabGlue, pairColourMap, pairColour, hp', hm'] }⟩

/-- A homotopy of loops at the extended times. -/
def extendHomotopy {p p' : Path b b} (K : p.Homotopy p') : C(I × ℝ, B) :=
  ⟨fun z => K (z.1, Set.projIcc 0 1 zero_le_one z.2),
    K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))⟩

/-- Homotopic loops on the bridges give homotopic colours. -/
theorem homotopic_pairColour (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b)
    (i : Fin g) {p p' m m' : Path b b} (hp : p.Homotopic p') (hm : m.Homotopic m') :
    (pairColourMap ha har L i p m).Homotopic (pairColourMap ha har L i p' m') := by
  obtain ⟨K⟩ := hp
  obtain ⟨J⟩ := hm
  refine homotopic_pairColour_of_square ha har L i (extendHomotopy K) (extendHomotopy J) ?_ ?_
    (fun t u hu => ?_) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp [extendHomotopy, Path.extend, Set.IccExtend, Set.projIcc_of_right_le, *]

/-- **The loop of the lower bridge moves to the upper one**, pushed through the right part. -/
theorem homotopic_pairColour_trans (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b b)
    (i : Fin g) (p m : Path b b) :
    (pairColourMap ha har L i p (Path.refl b)).Homotopic
      (pairColourMap ha har L i (p.trans m) m) := by
  let c : ℝ → ℝ := fun u => (Set.projIcc 0 1 zero_le_one u : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  refine homotopic_pairColour_of_square ha har L i
    ⟨fun z => (p.trans m).extend (c z.2 * ((1 + (z.1 : ℝ)) / 2)),
      (p.trans m).continuous_extend.comp (by fun_prop)⟩
    ⟨fun z => m.extend (c z.2 * (z.1 : ℝ)), m.continuous_extend.comp (by fun_prop)⟩
    ?_ ?_ (fun t u hu => ?_) (fun u => ?_) (fun u => ?_) (fun u => ?_) (fun u => ?_)
  · intro t
    simp [c]
  · intro t
    simp [c]
  · have h1 : c u = 1 := by simp [c, Set.projIcc_of_right_le _ hu]
    simp only [ContinuousMap.coe_mk, h1, one_mul]
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.2.1])]
    congr 1
    ring
  · have h2 := (Set.projIcc (0 : ℝ) 1 zero_le_one u).2
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, add_zero]
    rw [Path.extend_trans_of_le_half _ _ (by nlinarith [h2.2] : c u * (1 / 2) ≤ 1 / 2)]
    rw [show 2 * (c u * (1 / 2)) = c u by ring]
    simp [c, Path.extend, Set.IccExtend]
  · simp
  · simp [c, Path.extend, Set.IccExtend]
  · simp [c, Path.extend, Set.IccExtend]

/-- Without a loop below, the colour with two loops is that of a tuple. -/
theorem pairColour_refl (ha : 0 < a) (har : a < radius g) (hL' : ∀ j, j < i → L' j = L j)
    (hi : L' i = p) (hj : ∀ j, i < j → L' j = Path.refl b) :
    pairColour a L i p (Path.refl b) w = planarColour a L' w := by
  rcases le_or_gt w.re (centre g i - a) with h | h
  · rw [pairColour_of_le h]
    refine planarColour_congr fun j hj' _ => ?_
    rcases lt_or_ge j i with hji | hji
    · exact (hL' j hji).symm
    · exact absurd (le_abs_of_re_le ha hji h) hj'.not_ge
  rw [pairColour, slabGlue, if_neg h.not_ge]
  by_cases him : 0 < w.im
  · rw [if_pos him]
    rcases le_or_gt w.re (centre g i + a) with h' | h'
    · rw [planarColour_of_mem ha har L' (abs_le.2 ⟨by linarith, by linarith⟩) him, hi]
      rfl
    · rw [p.extend_of_one_le (one_le_slabTime ha h'.le), planarColour]
      split_ifs with hex
      · have hne : ∀ j, j ≤ i → ¬|w.re - centre g j| < a := fun j hji => by
          rcases hji.eq_or_lt with rfl | hji
          · rw [abs_of_nonneg (by linarith)]
            linarith
          · exact (le_abs_of_le_re har hji h.le).not_gt
        rw [hj _ (not_le.1 fun hle => hne _ hle hex.choose_spec.1)]
        simp
      · rfl
  · rw [if_neg him, planarColour_of_forall _ fun _ => Or.inr (not_lt.1 him)]
    simp

/-- Colours by homotopic tuples of loops are homotopic. -/
theorem homotopic_planarColour (ha : 0 < a) (har : a < radius g)
    (h : ∀ j, (L j).Homotopic (L' j)) :
    (planarColourMap ha har L).Homotopic (planarColourMap ha har L') := by
  let K := fun j => (h j).some
  let F : Fin g → Path (ContinuousMap.const I b) (ContinuousMap.const I b) := fun j =>
    { toFun := fun u => ⟨fun t => K j (t, u), by fun_prop⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
        ((K j).continuous.comp continuous_swap)
      source' := ContinuousMap.ext fun t => (K j).source t
      target' := ContinuousMap.ext fun t => (K j).target t }
  have heval : ∀ (w : planarDomain g) (t : I) (N : Fin g → Path b b),
      (∀ j u, K j (t, u) = N j u) → planarColour a F w t = planarColour a N w := by
    intro w t N hN
    unfold planarColour
    split_ifs with hw
    · exact hN _ _
    · rfl
  exact ⟨{
    toFun := fun z => planarColour a F z.2 z.1
    continuous_toFun :=
      continuous_eval.comp (((continuous_planarColour ha har F).comp continuous_snd).prodMk
        continuous_fst)
    map_zero_left := fun w => heval w 0 L fun j u => (K j).apply_zero u
    map_one_left := fun w => heval w 1 L' fun j u => (K j).apply_one u }⟩

/-- **The colour with two loops is that of a tuple**, with the loops of the holes before the slab,
the upper loop followed back along the lower one at the slab, and constant loops after it. -/
theorem homotopic_pairColour_planarColour (ha : 0 < a) (har : a < radius g)
    (hL' : ∀ j, j < i → L' j = L j) (hp : p.Homotopic ((L' i).trans m))
    (hj : ∀ j, i < j → (L' j).Homotopic (Path.refl b)) :
    (pairColourMap ha har L i p m).Homotopic (planarColourMap ha har L') := by
  let L₀ : Fin g → Path b b := fun j => if i < j then Path.refl b else L' j
  refine ((homotopic_pairColour ha har L i hp (Path.Homotopic.refl m)).trans
    (homotopic_pairColour_trans ha har L i (L' i) m).symm).trans ?_
  have e : pairColourMap ha har L i (L' i) (Path.refl b) = planarColourMap ha har L₀ :=
    ContinuousMap.ext fun w => pairColour_refl ha har
      (fun j hji => (if_neg hji.asymm).trans (hL' j hji)) (if_neg (lt_irrefl i))
      (fun j hij => if_pos hij)
  refine (ContinuousMap.Homotopic.refl _).trans (e ▸ homotopic_planarColour ha har fun j => ?_)
  by_cases hij : i < j
  · simpa [L₀, hij] using (hj j hij).symm
  · simpa [L₀, hij] using Path.Homotopic.refl (L' j)

/-- Loops with one holonomy in a classifying bundle are homotopic. -/
theorem homotopic_of_holonomy_eq {G : Type} [Group G] (E : PrincipalBundleB G B)
    [Nonempty E.TotalSpace]
    (hE : ∀ (n : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi n E.TotalSpace w))
    (e : E.proj ⁻¹' {b}) {p q : Path b b}
    (h : E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      E.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) :
    p.Homotopic q := by
  have := simplyConnectedSpace_of_subsingleton_pi hE
  exact Quotient.exact (E.isQuotientCoveringMap.fundamentalGroupToMulOpposite_injective e
    (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    ((MulEquiv.opOp G).symm.injective h))

namespace Tower

variable {G : Type} [Group G] (E : PrincipalBundleB G B) [Nonempty E.TotalSpace]
  (hE : ∀ (n : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi n E.TotalSpace w))
  (e : E.proj ⁻¹' {b}) (ℓ : G → Path b b)
  (hℓ : ∀ u, E.holonomy e
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ u))) = u)
  (ha : 0 < a) (har : a < radius g)

/-- The colour of the standard handlebody with two loops at a slab. -/
def pairHandleColour (L : Fin g → Path b b) (i : Fin g) (p m : Path b b) :
    C(smoothHandlebody g, B) :=
  (pairColourMap ha har L i p m).comp (handleShadow g)

include hE hℓ in
/-- **The class of two loops at a slab** is that of the tuple extended by `h⁻¹ * s`. -/
theorem classPullback_pairColour {j : ℕ} (hj : j < g) (z : Fin j → G) (s h : G) :
    classPullback (pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (ℓ s) (ℓ h)) ⟦E⟧ =
      classPullback (handleColour ha har
        (ℓ ∘ levelTuple g (Fin.snoc z (h⁻¹ * s) : Fin (j + 1) → G))) ⟦E⟧ := by
  have := locallyPathConnectedSpace_planarDomain g
  have H := homotopic_pairColour_planarColour (i := ⟨j, hj⟩) (p := ℓ s) (m := ℓ h)
    (L := ℓ ∘ levelTuple g z)
    (L' := ℓ ∘ levelTuple g (Fin.snoc z (h⁻¹ * s) : Fin (j + 1) → G)) ha har
    (fun i hi => congrArg ℓ (levelTuple_snoc_of_ne z _ (Fin.val_ne_of_ne hi.ne)))
    (homotopic_of_holonomy_eq E hE e <| by
      rw [hℓ, Function.comp_apply, levelTuple_snoc, if_pos rfl]
      exact ((map_mul (E.holonomy e) _ _).trans
        ((congrArg₂ (· * ·) (hℓ h) (hℓ _)).trans (mul_inv_cancel_left h s))).symm)
    (fun i hi => homotopic_of_holonomy_eq E hE e <| by
      rw [Function.comp_apply, hℓ, levelTuple_of_le _ (Nat.succ_le_of_lt hi)]
      exact (map_one (E.holonomy e)).symm)
  rw [pairHandleColour, ← classPullback_comp, classPullback_eq_of_homotopic H, classPullback_comp]
  rfl

variable {C : Type*} [CategoryTheory.Category C] {one : C} {O : Fin (g + 1) → C}
  {S : Fin (g + 1) → Type} [∀ l, TopologicalSpace (S l)] (Ψ : ∀ l, C(S l, smoothHandlebody g))
  (vec : ∀ l, BundleClass G (S l) → (one ⟶ O l))

include hE hℓ in
/-- **The vectors at the two levels of a slab.** The vector of the tuple extended by `h⁻¹ * s` is
that of the colour with the loops of `s` and `h` at the slab. -/
theorem levelVector_eq_pairColour {j : ℕ} (hj : j < g) (z : Fin j → G) (s h : G) :
    levelVector Ψ vec E ℓ ha har (j + 1) (Fin.snoc z (h⁻¹ * s)) =
      vec _ (classPullback
        ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (ℓ s) (ℓ h)).comp (Ψ _)) ⟦E⟧) := by
  rw [← classPullback_comp (pairHandleColour ha har _ _ _ _),
    classPullback_pairColour E hE e ℓ hℓ ha har hj, classPullback_comp]
  rfl

include hE hℓ in
/-- The vector of the shorter tuple is that of the colour with one loop on both bridges. -/
theorem levelVector_eq_pairColour_diag {j : ℕ} (hj : j < g) (z : Fin j → G) (h : G) :
    levelVector Ψ vec E ℓ ha har j z =
      vec _ (classPullback
        ((pairHandleColour ha har (ℓ ∘ levelTuple g z) ⟨j, hj⟩ (ℓ h) (ℓ h)).comp (Ψ _)) ⟦E⟧) := by
  rw [← classPullback_comp (pairHandleColour ha har _ _ _ _),
    classPullback_pairColour E hE e ℓ hℓ ha har hj, inv_mul_cancel,
    show levelTuple g (Fin.snoc z (1 : G) : Fin (j + 1) → G) = levelTuple g z from
      funext fun i => by
        rw [levelTuple_snoc]
        split_ifs with hi
        · exact (levelTuple_of_le z hi.ge).symm
        · rfl,
    classPullback_comp]
  rfl

end Tower

end FusionFieldTheory.Handles
