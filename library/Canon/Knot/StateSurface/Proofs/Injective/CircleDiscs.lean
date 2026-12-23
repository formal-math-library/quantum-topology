import Canon.Knot.StateSurface.Proofs.Injective.Pocket
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sides
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction

/-!
# The circle of the all-A state at the rim of a disc

Through its box a strand runs along its axis, once, in the direction that the signs give, and
between the boxes of two successive visits it stays outside all boxes. So the stretches between
boxes and the corner segments fall into closed sets, one for each circle of the all-`A` state of
the code, and the rim of a disc, being connected, lies in one of them.

## Main results

* `SkeinStructure.StateSurface.Drawing.circleAt_eq_of_isEndDisc`: ends of bands on one disc are
  on one circle.
* `SkeinStructure.StateSurface.Drawing.endDisc_ne`: in an adequate code the two ends of a band
  are on different discs.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- The place on an axis of a box: on the first one for the upper strand. -/
def axisBase (b : Bool) (s : ℝ) : ℝ × ℝ := if b then (s, 0) else (0, s)

/-- The point of a strand over a place on its axis. -/
def axisPoint (d : Drawing L F V) (c : Fin C.numCrossings) (b : Bool) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box c (axisBase b s), if b then d.hi c s else d.lo c s)

/-- The direction in which a strand runs along its axis. -/
def forward (C : Canon.LinkDiagram) (c : Fin C.numCrossings) (b : Bool) : ℝ :=
  if b then C.realSign c else 1

variable (d : Drawing L F V) (c : Fin C.numCrossings)

/-- A place on an axis lies in the square. -/
theorem axisBase_mem_square (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    axisBase b s ∈ square := by
  cases b
  exacts [⟨by norm_num [axisBase], hs⟩, ⟨hs, by norm_num [axisBase]⟩]

/-- The direction of a strand is a sign. -/
theorem forward_eq (c : Fin C.numCrossings) (b : Bool) :
    forward C c b = 1 ∨ forward C c b = -1 := by
  cases b
  · exact Or.inl rfl
  · simp only [forward, if_true, Canon.LinkDiagram.realSign]
    split_ifs <;> simp

/-- A point of the link over the square of a box is one of the points over its axes. -/
theorem exists_axisPoint_eq {i : Fin L.toPeriodOne.numComponents} {t : ℝ} {u : ℝ × ℝ}
    (hu : u ∈ square) (h : L.toPeriodOne.shadow i t = d.box c u) :
    ∃ b s, s ∈ Icc (-1 : ℝ) 1 ∧ u = axisBase b s ∧
      L.toPeriodOne.curve i t = d.axisPoint c b s := by
  have hp : L.toPeriodOne.curve i t = planeHeightHomeomorph
      (d.box c u, L.toPeriodOne.curve i t 2) :=
    h ▸ (planeHeightHomeomorph.apply_symm_apply _).symm
  rcases height_cases hu h with ⟨h0, hz⟩ | ⟨h0, hz⟩
  · have e : u = axisBase true u.1 := Prod.ext rfl h0
    exact ⟨true, u.1, hu.1, e, hp.trans (congrArg _ (Prod.ext (congrArg (d.box c) e) hz))⟩
  · have e : u = axisBase false u.2 := Prod.ext h0 rfl
    exact ⟨false, u.2, hu.2, e, hp.trans (congrArg _ (Prod.ext (congrArg (d.box c) e) hz))⟩

/-- Inside a box the points over the two axes are all different. -/
theorem axisPoint_inj {b b' : Bool} {s s' : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (-1 : ℝ) 1) (h : d.axisPoint c b s = d.axisPoint c b' s') :
    b = b' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (planeHeightHomeomorph.injective h)
  have hu := d.injOn_box c (axisBase_mem_square b (Ioo_subset_Icc_self hs))
    (axisBase_mem_square b' hs') h1
  have h0 := d.hi_pos c 0 (by norm_num)
  have h0' := d.lo_neg c 0 (by norm_num)
  cases b <;> cases b' <;> simp [axisBase] at hu h2
  · exact ⟨rfl, hu⟩
  · obtain ⟨rfl, rfl⟩ := hu
    linarith
  · obtain ⟨rfl, rfl⟩ := hu
    linarith
  · exact ⟨rfl, hu⟩

/-- At its time a strand is over the middle of its box. -/
theorem curve_time (b : Bool) :
    L.toPeriodOne.curve (V.comp (c, b)) (V.time (c, b)) = d.axisPoint c b 0 := by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ square := ⟨by norm_num, by norm_num⟩
  have hsh : ∀ b', L.toPeriodOne.shadow (V.comp (c, b')) (V.time (c, b')) = d.box c (0, 0) := by
    rintro (_ | _)
    exacts [(V.meets c).symm.trans (d.box_zero c).symm, (d.box_zero c).symm]
  have hhi := d.hi_pos c 0 (by norm_num)
  have hlo := d.lo_neg c 0 (by norm_num)
  have hhigh := V.higher c
  rw [← planeHeightHomeomorph.apply_symm_apply
    (L.toPeriodOne.curve (V.comp (c, b)) (V.time (c, b)))]
  have hz : ∀ b', L.toPeriodOne.curve (V.comp (c, b')) (V.time (c, b')) 2 = d.hi c 0 ∨
      L.toPeriodOne.curve (V.comp (c, b')) (V.time (c, b')) 2 = d.lo c 0 := fun b' =>
    (height_cases h0 (hsh b')).imp And.right And.right
  refine congrArg planeHeightHomeomorph (Prod.ext ?_ ?_)
  · refine (hsh b).trans (congrArg (d.box c) ?_)
    cases b <;> rfl
  · show L.toPeriodOne.curve (V.comp (c, b)) (V.time (c, b)) 2 = _
    rcases hz true with ht | ht <;> rcases hz false with hf | hf <;> cases b <;>
      simp only [if_true, Bool.false_eq_true, if_false] <;> linarith

/-- The coordinate of a point along an axis of a box. -/
def axisCoord (b : Bool) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if b then (d.coord c p).1 else (d.coord c p).2

/-- The coordinate of the point over a place of an axis is that place. -/
theorem axisCoord_axisPoint (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    d.axisCoord c b (d.axisPoint c b s) = s := by
  rw [axisCoord, coord_eq (axisBase_mem_square b hs) (groundPoint_planeHeightHomeomorph _).1]
  cases b <;> rfl

/-- The coordinate along an axis is continuous over the square of the box. -/
theorem continuousOn_axisCoord (b : Bool) :
    ContinuousOn (d.axisCoord c b) (groundPoint ⁻¹' (d.box c '' square)) := by
  have h : ContinuousOn (d.coord c) (groundPoint ⁻¹' (d.box c '' square)) :=
    (Canon.StateSurface.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (d.continuous_box c).continuousOn (d.injOn_box c)).comp
        Canon.continuous_groundPoint.continuousOn fun _ h => h
  cases b
  exacts [continuous_snd.comp_continuousOn h, continuous_fst.comp_continuousOn h]

/-- Through its box a strand runs once along its axis, forwards. -/
theorem exists_window (b : Bool) : ∃ t₀ t₁, t₀ < V.time (c, b) ∧ V.time (c, b) < t₁ ∧
    t₁ - t₀ ≤ 1 ∧
    L.toPeriodOne.curve (V.comp (c, b)) t₀ = d.axisPoint c b (-forward C c b) ∧
    L.toPeriodOne.curve (V.comp (c, b)) t₁ = d.axisPoint c b (forward C c b) ∧
    ∀ t ∈ Ioo t₀ t₁, ∃ s ∈ Ioo (-1 : ℝ) 1,
      L.toPeriodOne.curve (V.comp (c, b)) t = d.axisPoint c b s := by
  set i := V.comp (c, b)
  set τ := V.time (c, b)
  set γ := L.toPeriodOne.curve i with hγdef
  set ε := forward C c b
  have hγc : Continuous γ := (L.toPeriodOne.smooth i).continuous
  have hground : ∀ t, groundPoint (γ t) = L.toPeriodOne.shadow i t := fun t =>
    L.toPeriodOne.groundPoint_curve i t
  let U : Set ℝ := γ ⁻¹' d.aboveBox c
  have hU : IsOpen U := isOpen_aboveBox.preimage hγc
  have hτU : τ ∈ U := by
    show groundPoint (γ τ) ∈ d.box c '' openSquare
    rw [hγdef, d.curve_time, axisPoint, (groundPoint_planeHeightHomeomorph _).1]
    refine ⟨_, ?_, rfl⟩
    cases b <;> simp [axisBase]
  set K := connectedComponentIn U τ
  have hKU : K ⊆ U := connectedComponentIn_subset _ _
  have hKo : IsOpen K := hU.connectedComponentIn
  have hτK : τ ∈ K := mem_connectedComponentIn hτU
  have hsign : ∀ t ∈ U, ∃ b' s, s ∈ Ioo (-1 : ℝ) 1 ∧ γ t = d.axisPoint c b' s ∧
      if b' then 0 < γ t 2 else γ t 2 < 0 := by
    intro t ht
    obtain ⟨u, hu, e⟩ := (ht : groundPoint (γ t) ∈ d.box c '' openSquare)
    rw [hground] at e
    obtain ⟨b', s, -, rfl, he⟩ := d.exists_axisPoint_eq c (openSquare_subset hu) e.symm
    have hs : s ∈ Ioo (-1 : ℝ) 1 := by
      cases b'
      exacts [hu.2, hu.1]
    refine ⟨b', s, hs, he, ?_⟩
    rw [hγdef, he, axisPoint, (groundPoint_planeHeightHomeomorph _).2]
    cases b'
    exacts [d.lo_neg c s hs, d.hi_pos c s hs]
  -- on the component the strand stays over its axis
  have haxis : ∀ t ∈ K, ∃ s ∈ Ioo (-1 : ℝ) 1, γ t = d.axisPoint c b s := by
    have hz : Continuous fun t => γ t 2 := by fun_prop
    have hsub : K ⊆ {t | 0 < γ t 2} ∪ {t | γ t 2 < 0} := fun t ht => by
      obtain ⟨b', s, -, -, h⟩ := hsign t (hKU ht)
      cases b'
      exacts [Or.inr h, Or.inl h]
    have hτz : if b then 0 < γ τ 2 else γ τ 2 < 0 := by
      rw [hγdef, d.curve_time, axisPoint, (groundPoint_planeHeightHomeomorph _).2]
      cases b
      exacts [d.lo_neg c 0 (by norm_num), d.hi_pos c 0 (by norm_num)]
    intro t ht
    obtain ⟨b', s, hs, he, h⟩ := hsign t (hKU ht)
    have key : if b then 0 < γ t 2 else γ t 2 < 0 := by
      rcases (isPreconnected_connectedComponentIn : IsPreconnected K).subset_or_subset
          (isOpen_lt continuous_const hz) (isOpen_lt hz continuous_const)
          (disjoint_left.2 fun x (h1 : 0 < γ x 2) (h2 : γ x 2 < 0) => lt_asymm h1 h2) hsub
        with h' | h'
      · have h1 : 0 < γ τ 2 := h' hτK
        cases b
        · exact absurd hτz (lt_asymm h1)
        · exact h' ht
      · have h1 : γ τ 2 < 0 := h' hτK
        cases b
        · exact h' ht
        · exact absurd hτz (lt_asymm h1)
    refine ⟨s, hs, ?_⟩
    cases b <;> cases b'
    · exact he
    · exact absurd key (lt_asymm h)
    · exact absurd key (lt_asymm h)
    · exact he
  let g : ℝ → ℝ := fun t => ε * d.axisCoord c b (γ t)
  have hgc : ContinuousOn g (γ ⁻¹' (groundPoint ⁻¹' (d.box c '' square))) :=
    continuousOn_const.mul ((d.continuousOn_axisCoord c b).comp hγc.continuousOn fun t ht => ht)
  have hKsq : K ⊆ γ ⁻¹' (groundPoint ⁻¹' (d.box c '' square)) := fun t ht =>
    image_mono openSquare_subset (hKU ht)
  have hεε : ε * ε = 1 := by rcases forward_eq c b with h | h <;> simp [ε, h]
  have hgK : ∀ t ∈ K, g t ∈ Ioo (-1 : ℝ) 1 ∧ γ t = d.axisPoint c b (ε * g t) := fun t ht => by
    obtain ⟨s, hs, he⟩ := haxis t ht
    have hg : g t = ε * s := by
      simp only [g, he, d.axisCoord_axisPoint c b (Ioo_subset_Icc_self hs)]
    refine ⟨?_, by rw [hg, ← mul_assoc, hεε, one_mul, he]⟩
    rcases forward_eq c b with h | h <;> simp only [hg, ε, h] <;>
      constructor <;> linarith [hs.1, hs.2]
  have hgeq : ∀ s ∈ K, ∀ t ∈ K, g s = g t → ∃ k : ℤ, t = s + k := fun s hs t ht h =>
    (L.toPeriodOne.eq_imp i i s t ((hgK s hs).2.trans ((congrArg (fun x => d.axisPoint c b (ε * x))
      h).trans (hgK t ht).2.symm))).2
  have hKord : ∀ {s t}, s ∈ K → t ∈ K → Icc s t ⊆ K := fun hs ht =>
    isPreconnected_connectedComponentIn.ordConnected.out hs ht
  -- a stretch shorter than a period meets no point twice
  have hmonoK : ∀ s t, s ∈ K → t ∈ K → t - s < 1 → InjOn g (Icc s t) :=
    fun s t hs ht hst a ha a' ha' h => by
      obtain ⟨k, hk⟩ := hgeq a (hKord hs ht ha) a' (hKord hs ht ha') h
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
        exact_mod_cast (show |(k : ℝ)| < 1 from abs_lt.2
          ⟨by linarith [ha.1, ha.2, ha'.1, ha'.2], by linarith [ha.1, ha.2, ha'.1, ha'.2]⟩))
      simp [hk, hk0]
  -- so it is shorter than a period
  have hshort : ∀ s ∈ K, ∀ t ∈ K, t - s < 1 := by
    intro s hs t ht
    by_contra hst
    push Not at hst
    have hsub : Icc s (s + 1) ⊆ K :=
      (Icc_subset_Icc_right (by linarith)).trans (hKord hs ht)
    have hper : g (s + 1) = g s := by simp only [g, hγdef, L.toPeriodOne.periodic i s]
    set m := s + 1 / 2 with hm
    have hinj : ∀ x ∈ Icc s (s + 1), ∀ y ∈ Icc s (s + 1), y - x < 1 → InjOn g (Icc x y) :=
      fun x hx y hy => hmonoK x y (hsub hx) (hsub hy)
    have hms : m ∈ Icc s (s + 1) := ⟨by linarith, by linarith⟩
    have hne : g m ≠ g s := fun h => by
      have := hinj s ⟨le_rfl, by linarith⟩ m hms (by linarith)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ h
      linarith
    have hc₁ := hgc.mono ((Icc_subset_Icc_right hms.2).trans (hsub.trans hKsq) :
      Icc s m ⊆ γ ⁻¹' (groundPoint ⁻¹' (d.box c '' square)))
    have hc₂ := hgc.mono ((Icc_subset_Icc_left hms.1).trans (hsub.trans hKsq) :
      Icc m (s + 1) ⊆ γ ⁻¹' (groundPoint ⁻¹' (d.box c '' square)))
    have hmid : ((g s + g m) / 2) ∈ uIcc (g s) (g m) := by
      rcases le_total (g s) (g m) with h | h
      · rw [uIcc_of_le h]; constructor <;> linarith
      · rw [uIcc_of_ge h]; constructor <;> linarith
    obtain ⟨a, ha, ea⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hms.1]) hmid
    obtain ⟨a', ha', ea'⟩ := intermediate_value_uIcc (a := m) (b := s + 1) (f := g)
      (by rwa [uIcc_of_le hms.2]) (by rw [hper, uIcc_comm]; exact hmid)
    rw [uIcc_of_le hms.1] at ha
    rw [uIcc_of_le hms.2] at ha'
    obtain ⟨k, hk⟩ := hgeq a (hsub ⟨ha.1, by linarith [ha.2]⟩) a'
      (hsub ⟨by linarith [ha'.1], ha'.2⟩) (ea.trans ea'.symm)
    have hk' : (0 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 :=
      ⟨by linarith [ha.2, ha'.1], by linarith [ha.1, ha'.2]⟩
    have : k = 0 ∨ k = 1 := by
      have h1 : (0 : ℤ) ≤ k := by exact_mod_cast hk'.1
      have h2 : k ≤ (1 : ℤ) := by exact_mod_cast hk'.2
      omega
    rcases this with rfl | rfl
    · have : a = m := by push_cast at hk; linarith [ha.2, ha'.1]
      rw [this] at ea
      exact hne (by linarith)
    · have : a = s := by push_cast at hk; linarith [ha.1, ha'.2]
      rw [this] at ea
      exact hne (by linarith)
  have hinjK : InjOn g K := fun s hs t ht h => by
    obtain ⟨k, hk⟩ := hgeq s hs t ht h
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (show |(k : ℝ)| < 1 from abs_lt.2
        ⟨by linarith [hshort t ht s hs], by linarith [hshort s hs t ht]⟩))
    simp [hk, hk0]
  have hbdd : BddBelow K ∧ BddAbove K :=
    ⟨⟨τ - 1, fun t ht => by linarith [hshort t ht τ hτK]⟩,
      ⟨τ + 1, fun t ht => by linarith [hshort τ hτK t ht]⟩⟩
  set t₀ := sInf K
  set t₁ := sSup K
  have hne : K.Nonempty := ⟨τ, hτK⟩
  have hsub : Ioo t₀ t₁ ⊆ K :=
    IsConnected.Ioo_csInf_csSup_subset ⟨hne, isPreconnected_connectedComponentIn⟩ hbdd.1 hbdd.2
  have ht0 : t₀ ∉ K := fun h => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hKo t₀ h
    have := csInf_le hbdd.1 (hball (show dist (t₀ - δ / 2) t₀ < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  have ht1 : t₁ ∉ K := fun h => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hKo t₁ h
    have := le_csSup hbdd.2 (hball (show dist (t₁ + δ / 2) t₁ < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  have hlt₀ : t₀ < τ := lt_of_le_of_ne (csInf_le hbdd.1 hτK) fun h => ht0 (h ▸ hτK)
  have hlt₁ : τ < t₁ := lt_of_le_of_ne (le_csSup hbdd.2 hτK) fun h => ht1 (h ▸ hτK)
  have hlen : t₁ - t₀ ≤ 1 := by
    by_contra h
    push Not at h
    have h' : (t₁ - t₀ - 1) / 2 > 0 := by linarith
    obtain ⟨a, ha, ha'⟩ := exists_lt_of_csInf_lt hne (show t₀ < t₀ + (t₁ - t₀ - 1) / 2 by linarith)
    obtain ⟨z, hz, hz'⟩ := exists_lt_of_lt_csSup hne (show t₁ - (t₁ - t₀ - 1) / 2 < t₁ by linarith)
    linarith [hshort a ha z hz]
  have hcl : closure K ⊆ γ ⁻¹' (groundPoint ⁻¹' (d.box c '' square)) :=
    closure_minimal hKsq ((d.isClosed_overBox c).preimage hγc)
  have hIcl : Icc t₀ t₁ ⊆ closure K := by
    rw [← closure_Ioo (hlt₀.trans hlt₁).ne]
    exact closure_mono hsub
  have hgI : ContinuousOn g (Icc t₀ t₁) := hgc.mono (hIcl.trans hcl)
  -- the ends are over the ends of the axis
  have hgτ : g τ = 0 := by
    show ε * d.axisCoord c b (γ τ) = 0
    rw [hγdef, d.curve_time, d.axisCoord_axisPoint c b (by norm_num), mul_zero]
  have hpos : ∃ t ∈ Ioo τ t₁, 0 < g t := by
    have hdir : ∀ᶠ t in 𝓝[>] τ, t ∈ K → 0 < g t := by
      cases b
      · filter_upwards [(d.axis_direction c).2] with t ht htK
        obtain ⟨hs, he⟩ := hgK t htK
        have := ht (axisBase false (ε * g t)) (axisBase_mem_square _ (by
          simp only [ε, forward, Bool.false_eq_true, if_false, one_mul]
          exact Ioo_subset_Icc_self hs)) (by
            rw [← hground, he, axisPoint, (groundPoint_planeHeightHomeomorph _).1])
        simpa [axisBase, ε, forward] using this
      · filter_upwards [(d.axis_direction c).1] with t ht htK
        obtain ⟨hs, he⟩ := hgK t htK
        have hs' : ε * g t ∈ Icc (-1 : ℝ) 1 := by
          rcases forward_eq c true with h | h <;> simp only [ε, h] <;>
            constructor <;> linarith [hs.1, hs.2]
        have := ht (axisBase true (ε * g t)) (axisBase_mem_square _ hs') (by
          rw [← hground, he, axisPoint, (groundPoint_planeHeightHomeomorph _).1])
        have hε : C.realSign c = ε := by simp [ε, forward]
        simpa [axisBase, hε, ← mul_assoc, hεε] using this
    obtain ⟨t, ht, htI⟩ := (hdir.and (Ioo_mem_nhdsGT hlt₁)).exists
    exact ⟨t, htI, ht (hsub ⟨hlt₀.trans htI.1, htI.2⟩)⟩
  obtain ⟨tp, htp, hgp⟩ := hpos
  have hmono : StrictMonoOn g (Icc τ tp) := by
    have hI : Icc τ tp ⊆ K := hKord hτK (hsub ⟨hlt₀.trans htp.1, htp.2⟩)
    exact ContinuousOn.strictMonoOn_of_injOn_Icc htp.1.le (by rw [hgτ]; exact hgp.le)
      (hgc.mono (hI.trans hKsq)) (hinjK.mono hI)
  have hmonoO : StrictMonoOn g (Ioo t₀ t₁) := by
    intro a ha z hz haz
    have hI : Icc (min a τ) (max z tp) ⊆ Ioo t₀ t₁ := fun x hx =>
      ⟨(lt_min ha.1 hlt₀).trans_le hx.1, hx.2.trans_lt (max_lt hz.2 htp.2)⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by
        exact (min_le_right a τ).trans (htp.1.le.trans (le_max_right z tp)))
        (hgc.mono (hI.trans (hsub.trans hKsq))) (hinjK.mono (hI.trans hsub)) with h | h
    · exact h ⟨min_le_left _ _, haz.le.trans (le_max_left _ _)⟩
        ⟨(min_le_left _ _).trans haz.le, le_max_left _ _⟩ haz
    · have := h ⟨min_le_right a τ, htp.1.le.trans (le_max_right _ _)⟩
        ⟨(min_le_right a τ).trans htp.1.le, le_max_right _ _⟩ htp.1
      linarith [hmono ⟨le_rfl, htp.1.le⟩ ⟨htp.1.le, le_rfl⟩ htp.1]
  have hend : ∀ t ∈ ({t₀, t₁} : Set ℝ), ∃ s ∈ ({-1, 1} : Set ℝ),
      γ t = d.axisPoint c b s ∧ g t = ε * s := by
    intro t ht
    have htcl : t ∈ closure K := hIcl (by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 (hlt₀.trans hlt₁).le, right_mem_Icc.2 (hlt₀.trans hlt₁).le])
    -- the axis arc is closed, so the end is over it
    have harc : IsClosed (d.axisPoint c b '' Icc (-1 : ℝ) 1) :=
      (isCompact_Icc.image (by
        have := d.continuous_box c
        have := d.continuous_hi c
        have := d.continuous_lo c
        cases b <;> unfold axisPoint axisBase <;> simp <;> fun_prop)).isClosed
    obtain ⟨s, hs, he⟩ := closure_minimal (fun x hx => (haxis x hx).imp fun _ h =>
      ⟨Ioo_subset_Icc_self h.1, h.2.symm⟩) (harc.preimage hγc) htcl
    refine ⟨s, ?_, he.symm, by simp only [g, ← he, d.axisCoord_axisPoint c b hs]⟩
    by_contra hsne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hsne
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨hs.1.lt_of_ne (Ne.symm hsne.1), hs.2.lt_of_ne hsne.2⟩
    have htU : t ∈ U := by
      show groundPoint (γ t) ∈ d.box c '' openSquare
      rw [← he, axisPoint, (groundPoint_planeHeightHomeomorph _).1]
      refine ⟨_, ?_, rfl⟩
      cases b
      exacts [⟨by norm_num [axisBase], hs'⟩, ⟨hs', by norm_num [axisBase]⟩]
    have htK : t ∈ K := by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t htU
      obtain ⟨x, hx, hxK⟩ := mem_closure_iff.1 htcl (Metric.ball t δ) Metric.isOpen_ball
        (Metric.mem_ball_self hδ)
      have hKx : K = connectedComponentIn U x := connectedComponentIn_eq hxK
      rw [hKx]
      exact (convex_ball t δ).isPreconnected.subset_connectedComponentIn hx hball
        (Metric.mem_ball_self hδ)
    rcases ht with rfl | rfl
    exacts [ht0 htK, ht1 htK]
  have hle : ∀ {a}, a ∈ Ioo t₀ t₁ → g t₀ ≤ g a ∧ g a ≤ g t₁ := fun {a} ha => by
    constructor
    · refine ContinuousWithinAt.closure_le (f := g) (g := fun _ => g a) (s := Ioo t₀ a) ?_
        ((hgI t₀ ⟨le_rfl, (hlt₀.trans hlt₁).le⟩).mono fun x hx => ⟨hx.1.le, (hx.2.trans ha.2).le⟩)
        continuousWithinAt_const fun x hx => (hmonoO ⟨hx.1, hx.2.trans ha.2⟩ ha hx.2).le
      rw [closure_Ioo ha.1.ne]
      exact left_mem_Icc.2 ha.1.le
    · refine ContinuousWithinAt.closure_le (f := fun _ => g a) (g := g) (s := Ioo a t₁) ?_
        continuousWithinAt_const
        ((hgI t₁ ⟨(hlt₀.trans hlt₁).le, le_rfl⟩).mono fun x hx => ⟨(ha.1.trans hx.1).le, hx.2.le⟩)
        fun x hx => (hmonoO ha ⟨ha.1.trans hx.1, hx.2⟩ hx.1).le
      rw [closure_Ioo ha.2.ne]
      exact right_mem_Icc.2 ha.2.le
  have hmid : (t₀ + τ) / 2 ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  obtain ⟨s₁, hs₁, he₁, hg₁⟩ := hend t₁ (Or.inr rfl)
  obtain ⟨s₀, hs₀, he₀, hg₀⟩ := hend t₀ (Or.inl rfl)
  have hone : g t₁ = 1 := by
    have h := hgp.trans_le (hle ⟨hlt₀.trans htp.1, htp.2⟩).2
    rcases forward_eq c b with h' | h' <;> simp only [mem_insert_iff, mem_singleton_iff] at hs₁ <;>
      rcases hs₁ with rfl | rfl <;> simp only [hg₁, ε, h'] at h ⊢ <;> linarith
  have hneg : g t₀ = -1 := by
    have h := (hle hmid).1.trans_lt (hgτ ▸ hmonoO hmid ⟨hlt₀, hlt₁⟩ (by linarith))
    rcases forward_eq c b with h' | h' <;> simp only [mem_insert_iff, mem_singleton_iff] at hs₀ <;>
      rcases hs₀ with rfl | rfl <;> simp only [hg₀, ε, h'] at h ⊢ <;> linarith
  refine ⟨t₀, t₁, hlt₀, hlt₁, hlen, ?_, ?_, fun t ht => haxis t (hsub ht)⟩
  · rw [hg₀] at hneg
    rw [show -ε = s₀ from by linear_combination -ε * hneg + s₀ * hεε]
    exact he₀
  · rw [hg₁] at hone
    rw [show ε = s₁ from by linear_combination -ε * hone + s₁ * hεε]
    exact he₁

/-- The stretches over the boxes of all visits: each has its own visit alone, and the one of a
visit ends before that of the next visit begins. -/
theorem exists_windows : ∃ (t₀ t₁ : Fin C.numCrossings × Bool → ℝ)
    (k : Fin C.numCrossings × Bool → ℤ),
    (∀ x, t₀ x < V.time x ∧ V.time x < t₁ x) ∧
    (∀ x, L.toPeriodOne.curve (V.comp x) (t₀ x) = d.axisPoint x.1 x.2 (-forward C x.1 x.2)) ∧
    (∀ x, L.toPeriodOne.curve (V.comp x) (t₁ x) = d.axisPoint x.1 x.2 (forward C x.1 x.2)) ∧
    (∀ x, ∀ t ∈ Ioo (t₀ x) (t₁ x), ∃ s ∈ Ioo (-1 : ℝ) 1,
      L.toPeriodOne.curve (V.comp x) t = d.axisPoint x.1 x.2 s) ∧
    (∀ x, V.time x + V.edgeLength x = V.time (V.nextVisit x) + k x) ∧
    (∀ x y (m : ℤ), V.comp y = V.comp x → V.time y + m ∈ Ioo (t₀ x) (t₁ x) → y = x ∧ m = 0) ∧
    ∀ x, t₁ x ≤ t₀ (V.nextVisit x) + k x := by
  classical
  choose t₀ t₁ ht₀ ht₁ hlen he₀ he₁ hin using
    fun x : Fin C.numCrossings × Bool => d.exists_window x.1 x.2
  choose k hk using fun x => (V.edgeLength_spec x).2.2.1
  let γ := L.toPeriodOne.curve
  let sh := L.toPeriodOne.shadow
  have hground : ∀ i t, groundPoint (γ i t) = sh i t := L.toPeriodOne.groundPoint_curve
  have hshift : ∀ i t (m : ℤ), γ i (t + m) = γ i t :=
    fun i t m => by simpa using (L.toPeriodOne.periodic i).int_mul m t
  have hwin : ∀ x i (t : ℝ) (m : ℤ), V.comp x = i → t - m ∈ Ioo (t₀ x) (t₁ x) →
      ∃ s ∈ Ioo (-1 : ℝ) 1, γ i t = d.axisPoint x.1 x.2 s := by
    rintro x i t m rfl ht
    obtain ⟨s, hs, e⟩ := hin x _ ht
    refine ⟨s, hs, Eq.trans ?_ e⟩
    have h := hshift (V.comp x) (t - m) m
    rw [sub_add_cancel] at h
    exact h
  have haxisGround : ∀ c b s, groundPoint (d.axisPoint c b s) = d.box c (axisBase b s) :=
    fun c b s => (groundPoint_planeHeightHomeomorph _).1
  have haxisOpen : ∀ b, ∀ s ∈ Ioo (-1 : ℝ) 1, axisBase b s ∈ openSquare := by
    rintro (_ | _) s hs
    exacts [⟨by norm_num [axisBase], hs⟩, ⟨hs, by norm_num [axisBase]⟩]
  have hopen : ∀ x i (t : ℝ) (m : ℤ), V.comp x = i → t - m ∈ Ioo (t₀ x) (t₁ x) →
      sh i t ∈ d.box x.1 '' openSquare := fun x i t m hx ht => by
    obtain ⟨s, hs, e⟩ := hwin x i t m hx ht
    exact ⟨_, haxisOpen _ _ hs, by rw [← hground, e, haxisGround]⟩
  have hbox : ∀ {c c' : Fin C.numCrossings} {q}, q ∈ d.box c '' square →
      q ∈ d.box c' '' square → c = c' := fun {c c' q} h h' => by_contra fun hne =>
    disjoint_left.1 (d.disjoint_box hne) h h'
  -- a point of two windows is in windows of one visit, and a window has its own visit alone
  have htwo : ∀ x y i (t : ℝ) (m m' : ℤ), V.comp x = i → V.comp y = i →
      t - m ∈ Ioo (t₀ x) (t₁ x) → t - m' ∈ Ioo (t₀ y) (t₁ y) → x = y := by
    intro x y i t m m' hx hy htx hty
    have hc : x.1 = y.1 := hbox (image_mono openSquare_subset (hopen x i t m hx htx))
      (image_mono openSquare_subset (hopen y i t m' hy hty))
    obtain ⟨s, hs, e⟩ := hwin x i t m hx htx
    obtain ⟨s', hs', e'⟩ := hwin y i t m' hy hty
    exact Prod.ext hc
      (d.axisPoint_inj x.1 hs (Ioo_subset_Icc_self hs') (e.symm.trans (hc ▸ e'))).1
  have hown : ∀ x y (m : ℤ), V.comp y = V.comp x → V.time y + m ∈ Ioo (t₀ x) (t₁ x) →
      y = x ∧ m = 0 := by
    intro x y m hcomp ht
    obtain rfl : y = x := htwo y x _ (V.time y + m) m 0 hcomp rfl
      (by rw [add_sub_cancel_right]; exact ⟨ht₀ y, ht₁ y⟩) (by simpa using ht)
    refine ⟨rfl, Int.abs_lt_one_iff.1 ?_⟩
    exact_mod_cast (show |(m : ℝ)| < 1 from abs_lt.2 ⟨by linarith [ht.1, hlen y, ht₁ y],
      by linarith [ht.2, hlen y, ht₀ y]⟩)
  let nx := V.nextVisit
  let δ := V.edgeLength
  have hnx : ∀ x, V.comp (nx x) = V.comp x := V.comp_nextVisit
  have hδ : ∀ x, 0 < δ x ∧ δ x ≤ 1 := fun x => ⟨(V.edgeLength_spec x).1, (V.edgeLength_spec x).2.1⟩
  have hkδ : ∀ x, V.time x + δ x = V.time (nx x) + k x := hk
  -- the window of a visit ends before that of the next one begins
  have horder : ∀ x, t₁ x ≤ t₀ (nx x) + k x := by
    intro x
    have h1 : t₁ x ≤ V.time x + δ x := by
      by_contra h
      push Not at h
      obtain ⟨he, hk0⟩ := hown x (nx x) (k x) (hnx x)
        (by rw [← hkδ x]; exact ⟨by linarith [ht₀ x, (hδ x).1], h⟩)
      have := hkδ x
      rw [hk0, he] at this
      simp at this
      linarith [(hδ x).1]
    have h2 : V.time x ≤ t₀ (nx x) + k x := by
      by_contra h
      push Not at h
      obtain ⟨he, hk0⟩ := hown (nx x) x (-k x) (hnx x).symm (by
        push_cast
        exact ⟨by linarith, by linarith [ht₁ (nx x), hkδ x, (hδ x).1]⟩)
      have := hkδ x
      rw [← he, show k x = 0 by omega] at this
      simp at this
      linarith [(hδ x).1]
    by_contra h
    push Not at h
    obtain ⟨t, hta, htb⟩ := exists_between h
    have hx : x = nx x := htwo x (nx x) _ t 0 (k x) rfl (hnx x)
      (by push_cast; exact ⟨by linarith [ht₀ x], by linarith⟩)
      ⟨by linarith, by linarith [ht₁ (nx x), hkδ x]⟩
    have h' := hkδ x
    rw [← hx] at h h'
    have hk1 : k x = 1 := by
      have h1 : (0 : ℤ) < k x := by exact_mod_cast (by linarith [(hδ x).1] : (0 : ℝ) < k x)
      have h2 : k x ≤ (1 : ℤ) := by exact_mod_cast (by linarith [(hδ x).2] : (k x : ℝ) ≤ 1)
      omega
    rw [hk1] at h
    push_cast at h
    linarith [hlen x]
  exact ⟨t₀, t₁, k, fun x => ⟨ht₀ x, ht₁ x⟩, he₀, he₁, hin, hkδ, hown, horder⟩

/-- The points between successive boxes, and the corner segments of the boxes, each with the
circle of the all-`A` state through it. -/
theorem exists_circlePieces (hfree : ∀ i, ∃ x, V.comp x = i) :
    ∃ Z : Sym2 C.toUnorientedDiagram.Side → Set (ℝ × ℝ), (∀ q, IsClosed (Z q)) ∧
      (Pairwise fun q q' => Disjoint (Z q) (Z q')) ∧
      ((groundPoint '' L.carrier \ ⋃ c, d.box c '' square) ∪
          ⋃ c, d.box c '' Diagram.PlaneDiagram.cornerSegments) ⊆ ⋃ q, Z q ∧
      ∀ c σ, ∀ u ∈ Icc (0 : ℝ) 1, d.box c (bandBase (endCoord σ) u) ∈
        Z (C.toUnorientedDiagram.circleAt (c, if σ then 1 else 3)) := by
  classical
  obtain ⟨t₀, t₁, k, htime, he₀, he₁, hin, hkδ, -, horder⟩ := d.exists_windows
  have ht₀ := fun x => (htime x).1
  have ht₁ := fun x => (htime x).2
  let γ := L.toPeriodOne.curve
  let sh := L.toPeriodOne.shadow
  have hground : ∀ i t, groundPoint (γ i t) = sh i t := L.toPeriodOne.groundPoint_curve
  have hshift : ∀ i t (m : ℤ), γ i (t + m) = γ i t :=
    fun i t m => by simpa using (L.toPeriodOne.periodic i).int_mul m t
  have hopen : ∀ x i (t : ℝ) (m : ℤ), V.comp x = i → t - m ∈ Ioo (t₀ x) (t₁ x) →
      sh i t ∈ d.box x.1 '' openSquare := by
    rintro ⟨c, b⟩ i t m rfl ht
    obtain ⟨s, hs, e⟩ := hin (c, b) _ ht
    refine ⟨axisBase b s, ?_, ?_⟩
    · cases b
      exacts [⟨by norm_num [axisBase], hs⟩, ⟨hs, by norm_num [axisBase]⟩]
    · rw [← hground, ← sub_add_cancel t (m : ℝ), hshift]
      exact ((congrArg groundPoint e).trans (groundPoint_planeHeightHomeomorph _).1).symm
  have hbox : ∀ {c c' : Fin C.numCrossings} {q}, q ∈ d.box c '' square →
      q ∈ d.box c' '' square → c = c' := fun {c c' q} h h' => by_contra fun hne =>
    disjoint_left.1 (d.disjoint_box hne) h h'
  let nx := V.nextVisit
  let δ := V.edgeLength
  have hnx : ∀ x, V.comp (nx x) = V.comp x := V.comp_nextVisit
  have hδ : ∀ x, 0 < δ x ∧ δ x ≤ 1 := fun x => ⟨(V.edgeLength_spec x).1, (V.edgeLength_spec x).2.1⟩
  have hkδ : ∀ x, V.time x + δ x = V.time (nx x) + k x := hkδ
  have horder : ∀ x, t₁ x ≤ t₀ (nx x) + k x := horder
  let J : Fin C.numCrossings × Bool → Set ℝ := fun x => Icc (t₁ x) (t₀ (nx x) + k x)
  have hJ : ∀ x, ∀ t ∈ J x, t ∈ Ioo (V.time x) (V.time x + δ x) := fun x t ht =>
    ⟨by linarith [ht₁ x, ht.1], by linarith [ht₀ (nx x), ht.2, hkδ x]⟩
  let U := C.toUnorientedDiagram
  let K : (Fin C.numCrossings × Bool) ⊕ (Fin C.numCrossings × Bool) → Set (ℝ × ℝ) := Sum.elim
    (fun x => sh (V.comp x) '' J x)
    fun x => (fun u => d.box x.1 (bandBase (endCoord x.2) u)) '' Icc (0 : ℝ) 1
  let κ : (Fin C.numCrossings × Bool) ⊕ (Fin C.numCrossings × Bool) → Sym2 U.Side := Sum.elim
    (fun x => U.circleAt (x.1, C.outSlot x.1 x.2))
    fun x => U.circleAt (x.1, if x.2 then 1 else 3)
  have hK : ∀ P, IsCompact (K P) := by
    rintro (x | x)
    · exact isCompact_Icc.image (L.toPeriodOne.contDiff_shadow _).continuous
    · exact isCompact_Icc.image ((d.continuous_box _).comp (by unfold bandBase; fun_prop))
  have hedge : ∀ x t, t ∈ J x → ∀ y (m : ℤ),
      V.comp y = V.comp x → t - m ∈ Ioo (V.time y) (V.time y + δ y) → x = y := by
    intro x t ht y m hy hm
    have hu : V.OnEdge x (V.comp x) t :=
      ⟨rfl, 0, by push_cast; exact ⟨by linarith [(hJ x t ht).1],
        show t < V.time x + 0 + δ x by linarith [(hJ x t ht).2]⟩⟩
    exact hu.unique ⟨hy, m, by linarith [hm.1], show t < V.time y + m + δ y by linarith [hm.2]⟩
  have hcross : ∀ x c σ z, z ∈ K (.inl x) → z ∈ K (.inr (c, σ)) →
      κ (.inl x) = κ (.inr (c, σ)) := by
    rintro x c σ z ⟨t, ht, rfl⟩ ⟨v, hv, e⟩
    obtain ⟨b, s, -, hu, he⟩ := d.exists_axisPoint_eq c
      (bandBase_mem_square (endCoord_mem σ).1 hv) e.symm
    have hs : (b = true ∧ s = endCoord σ) ∨ b = false ∧ s = -endCoord σ := by
      have hσ := (endCoord_mem σ).2
      cases b <;> simp only [bandBase, axisBase, if_true, Bool.false_eq_true, if_false,
        Prod.mk.injEq, mul_eq_zero, neg_eq_zero, hσ, or_false] at hu
      · have hv1 : v = 1 := by linarith [hu.1]
        subst hv1
        exact Or.inr ⟨rfl, by linarith [hu.2]⟩
      · obtain ⟨h1, rfl⟩ := hu
        exact Or.inl ⟨rfl, by linarith [h1]⟩
    have harc : ∀ i, U.circleAt (c, i) = U.circleAt (c, ![1, 0, 3, 2] i) := fun i => by
      rw [← Canon.UnorientedDiagram.arcPartner_false_apply,
        Canon.UnorientedDiagram.circleAt_arcPartner]
    have hends : s = forward C c b ∨ s = -forward C c b := by
      rcases forward_eq c b with h | h <;> rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases σ <;>
        simp [h, endCoord]
    have hslot : (s = forward C c b → U.circleAt (c, C.outSlot c b) = κ (.inr (c, σ))) ∧
        (s = -forward C c b → U.circleAt (c, C.inSlot c b) = κ (.inr (c, σ))) := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hp : C.isPositive c <;> cases σ <;>
        norm_num [κ, endCoord, forward, Canon.LinkDiagram.realSign, Canon.LinkDiagram.outSlot,
          Canon.LinkDiagram.inSlot, hp] <;>
        first
        | exact harc 0
        | exact harc 2
    rcases hends with h | h
    · obtain ⟨hcomp, m, hm⟩ := L.toPeriodOne.eq_imp _ _ _ _
        ((he₁ (c, b)).trans ((congrArg (d.axisPoint c b) h.symm).trans he.symm))
      have hy := hedge x t ht (c, b) m hcomp
        ⟨by linarith [ht₁ (c, b)], by
          linarith [ht₀ (nx (c, b)), horder (c, b), hkδ (c, b)]⟩
      subst hy
      exact hslot.1 h
    · obtain ⟨hcomp, m, hm⟩ := L.toPeriodOne.eq_imp _ _ _ _
        ((he₀ (c, b)).trans ((congrArg (d.axisPoint c b) h.symm).trans he.symm))
      obtain ⟨y, j, hy, hycomp, hyt⟩ := V.exists_edge_before (c, b) m
      have hny : nx y = (c, b) := hy
      have hj := hkδ y
      rw [hny] at hj
      change V.time y + j + δ y = _ at hyt
      have hx := hedge x t ht y j (hycomp.trans hcomp) ⟨by
        linarith [ht₁ y, hny ▸ horder y], by linarith [ht₀ (c, b)]⟩
      subst hx
      refine Eq.trans ?_ (hslot.2 h)
      show U.circleAt (x.1, C.outSlot x.1 x.2) = _
      rw [← Canon.UnorientedDiagram.circleAt_edge]
      exact congrArg U.circleAt ((V.edge_outSlot x).trans (by rw [hy]))
  have hrel : ∀ P Q z, z ∈ K P → z ∈ K Q → κ P = κ Q := by
    rintro (x | x) (y | y) z hP hQ
    · obtain ⟨t, ht, rfl⟩ := hP
      obtain ⟨u, hu, e⟩ := hQ
      by_cases hsame : V.comp y = V.comp x ∧ ∃ m : ℤ, t = u + m
      · obtain ⟨hyx, m, rfl⟩ := hsame
        rw [hedge x _ ht y m hyx (by simpa using hJ y u hu)]
      · have := V.not_isDoublePoint_edge x (k := 0) (u := t)
          (by simpa using (hJ x t ht : t ∈ Ioo (V.time x) (V.time x + δ x)))
        refine absurd ⟨(V.comp y, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_, ?_⟩
          this
        · rintro ⟨h1, m, hm⟩
          exact hsame ⟨h1, m - ⌊u⌋, by
            push_cast; rw [← Int.self_sub_floor] at hm; linarith⟩
        · show sh (V.comp y) (Int.fract u) = sh (V.comp x) t
          rw [← hground, ← Int.self_sub_floor,
            show u - (⌊u⌋ : ℝ) = u + ((-⌊u⌋ : ℤ) : ℝ) by push_cast; ring, hshift, hground]
          exact e
    · exact hcross x y.1 y.2 z hP hQ
    · exact (hcross y x.1 x.2 z hQ hP).symm
    · obtain ⟨u, hu, rfl⟩ := hP
      obtain ⟨v, hv, e⟩ := hQ
      have hsq : ∀ σ, ∀ w ∈ Icc (0 : ℝ) 1, bandBase (endCoord σ) w ∈ square := fun σ w hw =>
        bandBase_mem_square (endCoord_mem σ).1 hw
      obtain ⟨c, σ⟩ := x
      obtain ⟨c', σ'⟩ := y
      obtain rfl : c' = c := hbox ⟨_, hsq σ' v hv, e⟩ ⟨_, hsq σ u hu, rfl⟩
      have he := d.injOn_box c' (hsq σ' v hv) (hsq σ u hu) e
      have hσ : σ' = σ := by
        have h : endCoord σ' = endCoord σ := by
          have := congrArg (fun w : ℝ × ℝ => w.1 - w.2) he
          simpa [bandBase, sub_mul] using this
        revert h
        cases σ <;> cases σ' <;> norm_num [endCoord]
      rw [hσ]
  refine ⟨fun q => ⋃ P ∈ {P | κ P = q}, K P,
    fun q => (toFinite _).isClosed_biUnion fun P _ => (hK P).isClosed,
    fun q q' hne => disjoint_left.2 fun z h h' => ?_, ?_, fun c σ u hu =>
      mem_biUnion (x := .inr (c, σ)) rfl (mem_image_of_mem _ hu)⟩
  · obtain ⟨P, hP, hzP⟩ := mem_iUnion₂.1 h
    obtain ⟨Q, hQ, hzQ⟩ := mem_iUnion₂.1 h'
    exact hne (hP.symm.trans ((hrel P Q z hzP hzQ).trans hQ))
  rintro q (⟨⟨p, hp, rfl⟩, hout⟩ | hq)
  · obtain ⟨i, t, rfl⟩ : ∃ i t, γ i t = p := by
      rw [← Knot.Link.image_toPeriodOne] at hp
      obtain ⟨i, t, h⟩ := mem_iUnion.1 hp
      exact ⟨i, t, h⟩
    rw [hground] at hout ⊢
    obtain ⟨x, rfl, m, hm⟩ := V.exists_onEdge (hfree i) t
    suffices h : sh (V.comp x) t ∈ K (.inl x) from
      mem_iUnion.2 ⟨κ (.inl x), mem_biUnion (x := .inl x) rfl h⟩
    refine ⟨t - m, ⟨?_, ?_⟩, ?_⟩
    · by_contra h
      push Not at h
      exact hout (mem_iUnion.2 ⟨x.1, image_mono openSquare_subset
        (hopen x _ t m rfl ⟨by linarith [hm.1, ht₀ x], h⟩)⟩)
    · by_contra h
      push Not at h
      refine hout (mem_iUnion.2 ⟨(nx x).1, image_mono openSquare_subset
        (hopen (nx x) _ t (m + k x) (hnx x) ⟨by push_cast; linarith, ?_⟩)⟩)
      have h2 : t < V.time x + m + δ x := hm.2
      push_cast
      linarith [ht₁ (nx x), hkδ x]
    · rw [← hground, show t - (m : ℝ) = t + ((-m : ℤ) : ℝ) by push_cast; ring, hshift, hground]
  · obtain ⟨c, _, ⟨s, u, hs, hu, rfl⟩, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨σ, rfl⟩ : ∃ σ, endCoord σ = s :=
      hs.elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
    exact mem_iUnion.2 ⟨κ (.inr (c, σ)), mem_biUnion (x := .inr (c, σ)) rfl (mem_image_of_mem _ hu)⟩

variable {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- Ends of bands on one disc are on one circle of the all-`A` state. -/
theorem circleAt_eq_of_isEndDisc (he : d.IsEndDisc e) (hfree : ∀ i, ∃ x, V.comp x = i)
    {c c' : Fin C.numCrossings} {σ σ' : Bool} (h : e c σ = e c' σ') :
    C.toUnorientedDiagram.circleAt (c, if σ then 1 else 3) =
      C.toUnorientedDiagram.circleAt (c', if σ' then 1 else 3) := by
  obtain ⟨Z, hZc, hZd, hZcover, hZend⟩ := d.exists_circlePieces hfree
  set j := e c σ
  set S := (fun z => groundPoint (d.disc j z)) '' {z | ‖(z : ℂ)‖ = 1}
  have hS : IsPreconnected S := by
    have hsph : IsPreconnected {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image,
        show Subtype.val '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
          Metric.sphere (0 : ℂ) 1 from ?_]
      · exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
      · ext z
        refine ⟨?_, fun hz => ⟨⟨z, Metric.sphere_subset_closedBall hz⟩, by simpa using hz, rfl⟩⟩
        rintro ⟨z, hz, rfl⟩
        simpa using hz
    exact hsph.image _ (Canon.continuous_groundPoint.comp
      (d.isEmbedding_disc j).continuous).continuousOn
  have hcov : S ⊆ ⋃ q, Z q := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hqz⟩ := d.rims.subset (mem_iUnion.2 ⟨j, z, hz, rfl⟩)
    simp only [← hqz, (groundPoint_planeHeightHomeomorph _).1]
    exact hZcover hq
  have hmem : ∀ c₁ σ₁, e c₁ σ₁ = j →
      (S ∩ Z (C.toUnorientedDiagram.circleAt (c₁, if σ₁ then 1 else 3))).Nonempty := by
    intro c₁ σ₁ h₁
    have hend := he c₁ σ₁ 0 ⟨le_rfl, zero_le_one⟩
    rw [h₁, bandPoint_end] at hend
    obtain ⟨z, hz⟩ := hend
    refine ⟨_, ⟨z, ?_, ?_⟩, hZend c₁ σ₁ 0 ⟨le_rfl, zero_le_one⟩⟩
    · exact (d.disc_height j z).2.1
        (by rw [hz, (groundPoint_planeHeightHomeomorph _).2])
    · simp only [hz, (groundPoint_planeHeightHomeomorph _).1]
  by_contra hne
  set q := C.toUnorientedDiagram.circleAt (c, if σ then 1 else 3)
  obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hS (Z q) (⋃ q' ∈ {q' | q' ≠ q}, Z q')
    (hZc q) ((toFinite _).isClosed_biUnion fun q' _ => hZc q')
    (fun z hz => by
      obtain ⟨q', hq'⟩ := mem_iUnion.1 (hcov hz)
      by_cases hqq : q' = q
      exacts [Or.inl (hqq ▸ hq'), Or.inr (mem_biUnion hqq hq')])
    (hmem c σ rfl) ((hmem c' σ' h.symm).mono (inter_subset_inter_right _
      (subset_biUnion_of_mem (u := Z) (Ne.symm hne))))
  obtain ⟨q', hq', hwq⟩ := mem_iUnion₂.1 hw'
  exact disjoint_left.1 (hZd hq') hwq hw

/-- In an adequate code the two ends of a band are on different discs. -/
theorem endDisc_ne (he : d.IsEndDisc e) (hfree : ∀ i, ∃ x, V.comp x = i)
    (hA : C.toUnorientedDiagram.IsAAdequate) (c : Fin C.numCrossings) :
    e c true ≠ e c false := fun h => by
  have h2 := hA.circleAt_ne (c, 1)
  rw [Canon.UnorientedDiagram.arcPartner_true_apply] at h2
  refine h2 ?_
  rw [← Canon.UnorientedDiagram.circleAt_arcPartner (c, _),
    Canon.UnorientedDiagram.arcPartner_false_apply]
  simpa using (d.circleAt_eq_of_isEndDisc he hfree h).symm

end SkeinStructure.StateSurface.Drawing
