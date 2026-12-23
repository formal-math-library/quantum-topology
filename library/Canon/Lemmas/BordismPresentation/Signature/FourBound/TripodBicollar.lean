/-
Bicollars of the doubles of two fillings in the space of the tripod.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.TripodSpace
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Bicollars in the tripod

A curve of the plane with a normal coordinate whose two ends run straight into two of the arms
gives a bicollar of the double of the two fillings: over the curve it is the plane map times
`Y`, and beyond its ends it runs in the two strips.

## Main definitions and results

* `BordismPresentation.Signature.Tripod.branch`: the half of the bicollar over one filling.
* `BordismPresentation.Signature.Tripod.side`: the bicollar, with
  `isLocalDiffeomorphAt_side`, `preservesAt_side` and `injOn_side`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature.Tripod

open BordismB

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] {A B C : Filling Y}

/-- The mirror of the plane in the line of the first axis. -/
def mirror (q : ℝ × ℝ) : ℝ × ℝ := (q.1, -q.2)

open Classical in
/-- The half of a bicollar over one filling: a plane map over the end, a strip off it. -/
def branch {F : Filling Y} (ι : F.carrier → Arms A B C) (γ : ℝ × ℝ → ℝ × ℝ) (c : ℝ → ℝ)
    (p : ℝ × F.carrier) : Space A B C :=
  if p.2 ∈ range F.endMap then planeIn A B C (lift γ (p.1, F.coord p.2))
  else stripIn A B C (c p.1, ι p.2)

/-- The plane map `γ` runs straight into the arm of `F` beyond `-4`, at the place `c`. -/
structure IsBranch {F : Filling Y} (ι : F.carrier → Arms A B C) (j γ : ℝ × ℝ → ℝ × ℝ)
    (c : ℝ → ℝ) (δ : ℝ) : Prop where
  arm : IsArm A B C F ι j
  abs_place_lt : ∀ s, |s| < δ → |c s| < 2
  isLocalDiffeomorph_place : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c s
  injective_place : Injective c
  far : ∀ s t, |s| < δ → t ≤ -4 → γ (s, t) = j (c s, t)
  smooth : ∀ s t, |s| < δ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (s, t)

variable {F : Filling Y} {ι : F.carrier → Arms A B C} {j γ : ℝ × ℝ → ℝ × ℝ} {c : ℝ → ℝ} {δ : ℝ}

theorem branch_endMap (s : ℝ) (q : ℝ × Y.carrier) :
    branch ι γ c (s, F.endMap q) = planeIn A B C (lift γ (s, q)) := by
  rw [branch, if_pos (mem_range_self q), Filling.coord_endMap]

theorem IsBranch.mem_stripDomain (h : IsBranch ι j γ c δ) {s : ℝ} (hs : |s| < δ)
    {x : F.carrier} (hx : x ∉ F.endMap '' {q | -4 ≤ q.1}) :
    (c s, ι x) ∈ stripDomain A B C :=
  ⟨h.abs_place_lt s hs, fun hT => hx (image_mono (fun _ hq => show (-4 : ℝ) ≤ _ from
    le_trans (by norm_num) hq) ((h.arm.mem_tails x).1 hT))⟩

/-- Off the near part of the end a branch runs in the strip. -/
theorem IsBranch.branch_far (h : IsBranch ι j γ c δ) {s : ℝ} (hs : |s| < δ) {x : F.carrier}
    (hx : x ∉ F.endMap '' {q | -4 ≤ q.1}) :
    branch ι γ c (s, x) = stripIn A B C (c s, ι x) := by
  by_cases hxr : x ∈ range F.endMap
  · obtain ⟨⟨t, z⟩, rfl⟩ := hxr
    have ht : t < -4 := lt_of_not_ge fun h' => hx ⟨(t, z), h', rfl⟩
    rw [branch_endMap, h.arm.stripIn_endMap A B C (h.abs_place_lt s hs) (by linarith) z]
    simp only [lift, h.far s t hs ht.le]
  · exact if_neg hxr

/-- Near a point off the end a branch is the strip. -/
theorem IsBranch.eventually_eq (h : IsBranch ι j γ c δ) {p : ℝ × F.carrier} (hp : |p.1| < δ)
    (hx : p.2 ∉ range F.endMap) :
    branch ι γ c =ᶠ[𝓝 p] fun q => stripIn A B C (Prod.map c ι q) := by
  filter_upwards [(((isOpen_lt continuous_fst.abs continuous_const).inter
    ((F.isClosed_image_ge (-4)).isOpen_compl.preimage continuous_snd)).mem_nhds
      ⟨hp, fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩⟩)] with q hq
  exact h.branch_far hq.1 hq.2

/-- A branch is a local diffeomorphism. -/
theorem IsBranch.isLocalDiffeomorphAt (h : IsBranch ι j γ c δ) {p : ℝ × F.carrier}
    (hp : |p.1| < δ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (branch ι γ c) p := by
  obtain ⟨s, x⟩ := p
  by_cases hx : x ∈ range F.endMap
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := planeIn A B C ∘ lift γ ∘ Prod.map id F.coord)
      (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
          (F.isLocalDiffeomorphAt_coord hx))
        (isLocalDiffeomorphAt_lift (h.smooth s (F.coord x).1 hp)))
        (isLocalDiffeomorph_planeIn A B C _)) ?_
    filter_upwards [(F.isOpenEmbedding_endMap.isOpen_range.preimage continuous_snd).mem_nhds
      (show ((s, x) : ℝ × F.carrier).2 ∈ range F.endMap from hx)] with q hq
    exact (if_pos hq).symm
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_
      (h.eventually_eq (p := (s, x)) hp hx).symm
    exact IsLocalDiffeomorphAt.comp (g := stripIn A B C) _ _
      ((h.isLocalDiffeomorph_place s).prodMap (h.arm.isLocalDiffeomorph x))
      (isLocalDiffeomorphAt_stripIn A B C
        (h.mem_stripDomain hp fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩))

/-- A branch preserves orientation as its place in the strip does. -/
theorem IsBranch.preservesAt (h : IsBranch ι j γ c δ) {o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 4)) (Space A B C)}
    (hc : ∀ s, Manifold.lineOrientation.PreservesAt o c s)
    (ho : ∀ q ∈ stripDomain A B C,
      (o.prod (armsOrientation A B C)).PreservesAt o' (stripIn A B C) q)
    {p : ℝ × F.carrier} (hp : |p.1| < δ) :
    (Manifold.lineOrientation.prod F.orientation).PreservesAt o' (branch ι γ c) p := by
  obtain ⟨s, x⟩ := p
  replace hp : |s| < δ := hp
  have hfar : ∀ {x : F.carrier}, x ∉ F.endMap '' {q | -4 ≤ q.1} →
      (Manifold.lineOrientation.prod F.orientation).PreservesAt o' (branch ι γ c) (s, x) := by
    intro x hx
    have hm := h.mem_stripDomain hp hx
    have hc' := (h.isLocalDiffeomorph_place s).mdifferentiableAt (n := ∞) (by simp)
    have hι := (h.arm.isLocalDiffeomorph x).mdifferentiableAt (n := ∞) (by simp)
    refine (Manifold.Orientation.PreservesAt.comp (g := stripIn A B C) (f := Prod.map c ι)
      (x := (s, x)) (ho _ hm) ((hc s).prodMap (h.arm.preserves x) hc' hι)
      ((isLocalDiffeomorphAt_stripIn A B C hm).mdifferentiableAt (by simp))
      (hc'.prodMap hι)).congr_of_eventuallyEq ?_
    filter_upwards [(((isOpen_lt continuous_fst.abs continuous_const).inter
      ((F.isClosed_image_ge (-4)).isOpen_compl.preimage continuous_snd)).mem_nhds
        (show ((s, x) : ℝ × F.carrier) ∈ {q : ℝ × F.carrier | |q.1| < δ} ∩ _ from ⟨hp, hx⟩))]
      with q hq
    exact (h.branch_far hq.1 hq.2).symm
  by_cases hx : x ∈ range F.endMap
  · obtain ⟨⟨t, z⟩, rfl⟩ := hx
    have hU : IsPreconnected ((fun t => ((s, F.endMap (t, z)) : ℝ × F.carrier)) '' univ) :=
      isPreconnected_univ.image _ (continuous_const.prodMk
        (F.isOpenEmbedding_endMap.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn
    refine (hfar (x := F.endMap (-5, z)) fun ⟨q, hq, he⟩ => ?_
      ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
      (fun q ⟨u, _, hu⟩ => h.isLocalDiffeomorphAt (hu ▸ hp)) ⟨-5, mem_univ _, rfl⟩
      ⟨t, mem_univ _, rfl⟩
    cases F.injective_endMap he
    exact absurd (show (-4 : ℝ) ≤ -5 from hq) (by norm_num)
  · exact hfar fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩

/-- Two branches meet only where their plane maps do or where they are in one place of one
arm. -/
theorem eq_of_branch_eq {F' : Filling Y} {ι' : F'.carrier → Arms A B C} {j' γ' : ℝ × ℝ → ℝ × ℝ}
    {c' : ℝ → ℝ} (h : IsBranch ι j γ c δ) (h' : IsBranch ι' j' γ' c' δ)
    {p : ℝ × F.carrier} {p' : ℝ × F'.carrier} (hp : |p.1| < δ) (hp' : |p'.1| < δ)
    (he : branch ι γ c p = branch ι' γ' c' p') :
    (∃ t t' z, p.2 = F.endMap (t, z) ∧ p'.2 = F'.endMap (t', z) ∧
        γ (p.1, t) = γ' (p'.1, t')) ∨
      (p.2 ∉ range F.endMap ∧ p'.2 ∉ range F'.endMap ∧ c p.1 = c' p'.1 ∧ ι p.2 = ι' p'.2) := by
  obtain ⟨s, x⟩ := p
  obtain ⟨s', x'⟩ := p'
  have hcore : ∀ {F : Filling Y} {ι : F.carrier → Arms A B C} {j γ : ℝ × ℝ → ℝ × ℝ}
      {c : ℝ → ℝ}, IsBranch ι j γ c δ → ∀ {s : ℝ} {x : F.carrier}, |s| < δ →
      x ∉ range F.endMap → ∀ q, branch ι γ c (s, x) ≠ planeIn A B C q := by
    intro F ι j γ c h s x hs hx q
    have hx' : x ∉ F.endMap '' {q | -4 ≤ q.1} := fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
    rw [h.branch_far hs hx']
    exact stripIn_ne_planeIn A B C (h.mem_stripDomain hs hx')
      (fun hE => hx ((h.arm.mem_onEnd x).1 hE)) q
  by_cases hx : x ∈ range F.endMap <;> by_cases hx' : x' ∈ range F'.endMap
  · obtain ⟨⟨t, z⟩, rfl⟩ := hx
    obtain ⟨⟨t', z'⟩, rfl⟩ := hx'
    rw [branch_endMap, branch_endMap] at he
    have he' := injective_planeIn A B C he
    simp only [lift, Prod.mk.injEq] at he'
    obtain ⟨h₁, h₂, rfl⟩ := he'
    exact .inl ⟨t, t', z, rfl, rfl, Prod.ext h₁ h₂⟩
  · obtain ⟨q, rfl⟩ := hx
    rw [branch_endMap] at he
    exact absurd he.symm (hcore h' hp' hx' _)
  · obtain ⟨q, rfl⟩ := hx'
    rw [branch_endMap] at he
    exact absurd he (hcore h hp hx _)
  · have hn : x ∉ F.endMap '' {q | -4 ≤ q.1} := fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
    have hn' : x' ∉ F'.endMap '' {q | -4 ≤ q.1} := fun ⟨q, _, hq⟩ => hx' ⟨q, hq⟩
    rw [h.branch_far hp hn, h'.branch_far hp' hn'] at he
    have he' := injOn_stripIn A B C (h.mem_stripDomain hp hn) (h'.mem_stripDomain hp' hn') he
    exact .inr ⟨hx, hx', congrArg Prod.fst he', congrArg Prod.snd he'⟩

variable {F' : Filling Y} {ι' : F'.carrier → Arms A B C} {j' : ℝ × ℝ → ℝ × ℝ} {c' : ℝ → ℝ}

/-- The bicollar of the double of two fillings. -/
def side (ι : F.carrier → Arms A B C) (ι' : F'.carrier → Arms A B C) (γ : ℝ × ℝ → ℝ × ℝ)
    (c c' : ℝ → ℝ) (p : ℝ × (F.double F').carrier) : Space A B C :=
  (F.doubleGluing F').desc (fun x => branch ι γ c (p.1, x))
    (fun y => branch ι' (γ ∘ mirror) c' (p.1, y)) p.2

theorem branch_flipMap (s : ℝ) {x : F.carrier} (hx : x ∈ range F.endMap) :
    branch ι γ c (s, x) = branch ι' (γ ∘ mirror) c' (s, F.flipMap F' x) := by
  obtain ⟨⟨t, z⟩, rfl⟩ := hx
  simp [branch_endMap, lift, mirror]

theorem side_inl (s : ℝ) (x : F.carrier) :
    side ι ι' γ c c' (s, (F.doubleGluing F').inl x) = branch ι γ c (s, x) :=
  rfl

theorem side_inr (s : ℝ) (y : F'.carrier) :
    side ι ι' γ c c' (s, (F.doubleGluing F').inr y) = branch ι' (γ ∘ mirror) c' (s, y) :=
  (F.doubleGluing F').desc_inr (fun _ hx => branch_flipMap s hx) y

/-- The bicollar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_side (h : IsBranch ι j γ c δ)
    (h' : IsBranch ι' j' (γ ∘ mirror) c' δ) {p : ℝ × (F.double F').carrier} (hp : |p.1| < δ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
      (side ι ι' γ c c') p := by
  obtain ⟨s, q⟩ := p
  obtain ⟨a | b, rfl⟩ := (F.doubleGluing F').surjective_proj q
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id (F.doubleGluing F').inl) (w := (s, a))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (F.isSmooth_doubleGluing F') a))
      (h.isLocalDiffeomorphAt (p := (s, a)) hp) (.of_forall fun u => side_inl u.1 u.2)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id (F.doubleGluing F').inr) (w := (s, b))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
        (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (F.isSmooth_doubleGluing F') b))
      (h'.isLocalDiffeomorphAt (p := (s, b)) hp) (.of_forall fun u => side_inr u.1 u.2)

/-- The bicollar preserves orientation if the first branch does and the second reverses. -/
theorem preservesAt_side (h : IsBranch ι j γ c δ) (h' : IsBranch ι' j' (γ ∘ mirror) c' δ)
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 4)) (Space A B C)}
    (ho : ∀ p : ℝ × F.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod F.orientation).PreservesAt o' (branch ι γ c) p)
    (ho' : ∀ p : ℝ × F'.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod F'.orientation).PreservesAt (-o')
        (branch ι' (γ ∘ mirror) c') p)
    {p : ℝ × (F.double F').carrier} (hp : |p.1| < δ) :
    (Manifold.lineOrientation.prod (F.double F').orientation).PreservesAt o'
      (side ι ι' γ c c') p := by
  have hd := (isLocalDiffeomorphAt_side h h' hp).mdifferentiableAt (n := ∞) (by simp)
  obtain ⟨s, q⟩ := p
  obtain ⟨a | b, rfl⟩ := (F.doubleGluing F').surjective_proj q
  · have hi := (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (F.isSmooth_doubleGluing F')
      a).mdifferentiableAt (n := ∞) (by simp)
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (j := (Prod.map id (F.doubleGluing F').inl : _ → ℝ × (F.double F').carrier)) (w := (s, a))
      ((Manifold.Orientation.preservesAt_id Manifold.lineOrientation s).prodMap
        (F.preserves_inl_double F' a) mdifferentiableAt_id hi) ?_ hd
      (mdifferentiableAt_id.prodMap hi)
    exact (ho (s, a) hp).congr_of_eventuallyEq (.of_forall fun u =>
      side_inl (ι := ι) (ι' := ι') (γ := γ) (c := c) (c' := c') u.1 u.2)
  · have hi := (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (F.isSmooth_doubleGluing F')
      b).mdifferentiableAt (n := ∞) (by simp)
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (j := (Prod.map id (F.doubleGluing F').inr : _ → ℝ × (F.double F').carrier)) (w := (s, b))
      ((Manifold.Orientation.preservesAt_id Manifold.lineOrientation s).prodMap
        (F.preserves_inr_double F' b) mdifferentiableAt_id hi) ?_ hd
      (mdifferentiableAt_id.prodMap hi)
    rw [Manifold.Orientation.prod_neg]
    have hb := Manifold.Orientation.preservesAt_neg_left_iff.2 (ho' (s, b) hp)
    exact hb.congr_of_eventuallyEq (.of_forall fun u =>
      (side_inr (ι := ι) (ι' := ι') (γ := γ) (c := c) (c' := c') u.1 u.2).symm)

/-- A point of the bicollar is on one of the branches. -/
theorem exists_side_eq (p : ℝ × (F.double F').carrier) :
    (∃ x, p.2 = (F.doubleGluing F').inl x ∧ side ι ι' γ c c' p = branch ι γ c (p.1, x)) ∨
      ∃ y, y ∉ range F'.endMap ∧ p.2 = (F.doubleGluing F').inr y ∧
        side ι ι' γ c c' p = branch ι' (γ ∘ mirror) c' (p.1, y) := by
  obtain ⟨s, q⟩ := p
  obtain ⟨a | b, rfl⟩ := (F.doubleGluing F').surjective_proj q
  · exact .inl ⟨a, rfl, side_inl s a⟩
  by_cases hb : b ∈ range F'.endMap
  · exact .inl ⟨_, (F.doubleGluing F').inr_of_mem hb, by
      show side ι ι' γ c c' (s, (F.doubleGluing F').inr b) = _
      rw [(F.doubleGluing F').inr_of_mem hb, side_inl]⟩
  · exact .inr ⟨b, hb, rfl, side_inr s b⟩

/-- The bicollar is injective where the plane map is and the two arms differ. -/
theorem injOn_side (h : IsBranch ι j γ c δ) (h' : IsBranch ι' j' (γ ∘ mirror) c' δ)
    (hγ : InjOn γ {q | |q.1| < δ}) (hne : ∀ x y, ι x ≠ ι' y) :
    InjOn (side ι ι' γ c c') {p | |p.1| < δ} := by
  rintro ⟨s, q⟩ hs ⟨s', q'⟩ hs' he
  replace hs : |s| < δ := hs
  replace hs' : |s'| < δ := hs'
  rcases exists_side_eq (ι := ι) (ι' := ι') (γ := γ) (c := c) (c' := c') (s, q) with
      ⟨x, rfl, hp⟩ | ⟨y, hy, rfl, hp⟩ <;>
    rcases exists_side_eq (ι := ι) (ι' := ι') (γ := γ) (c := c) (c' := c') (s', q') with
      ⟨x', rfl, hp'⟩ | ⟨y', hy', rfl, hp'⟩ <;>
    rw [hp, hp'] at he
  · rcases eq_of_branch_eq h h hs hs' he with ⟨t, t', z, rfl, rfl, hg⟩ | ⟨-, -, hcc, hx⟩
    · cases hγ (x₁ := (s, t)) hs (x₂ := (s', t')) hs' hg
      rfl
    · cases h.injective_place hcc
      cases h.arm.injective hx
      rfl
  · rcases eq_of_branch_eq h h' hs hs' he with ⟨t, t', z, -, hy'', -⟩ | ⟨-, -, -, hx⟩
    · exact absurd ⟨(t', z), hy''.symm⟩ hy'
    · exact absurd hx (hne _ _)
  · rcases eq_of_branch_eq h h' hs' hs he.symm with ⟨t, t', z, -, hy'', -⟩ | ⟨-, -, -, hx⟩
    · exact absurd ⟨(t', z), hy''.symm⟩ hy
    · exact absurd hx (hne _ _)
  · rcases eq_of_branch_eq h' h' hs hs' he with ⟨t, t', z, rfl, -, -⟩ | ⟨-, -, hcc, hx⟩
    · exact absurd (mem_range_self _) hy
    · cases h'.injective_place hcc
      cases h'.arm.injective hx
      rfl

end BordismPresentation.Signature.Tripod
