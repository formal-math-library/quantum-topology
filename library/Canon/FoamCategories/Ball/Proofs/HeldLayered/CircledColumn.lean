/-
Descending arcs and a circle over a disc moved to radial arcs and a small circle in the middle.
-/
import Canon.FoamCategories.Ball.Proofs.Straightenings
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Sublink
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledPair
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.GenericSlots

/-!
# Motions that free a circle

Descending arcs and a descending circle over a disc are moved inside the disc so that the arcs
become radial, their inner slots in any order that does not interlace them, and the circle a simple
curve in a small disc in the middle that no other component meets.

## Main results

* `FloerLinks.LocalMaps.rim_crossed_circled`: the rim round arcs and a circle;
* `FloerLinks.LocalMaps.exists_circledMotion`: **the motion that frees a circle.**
-/

noncomputable section

open Set Filter Real Canon Canon.LinkCobordism
open scoped Topology

namespace FloerLinks.LocalMaps

variable {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- Descending arcs of a link are descending arcs of a link with the same curves numbered
otherwise. -/
def reindexArcs {L L' : Canon.Link} (A : L.DescendingArcs c r m)
    (g : Fin L.numComponents ≃ Fin L'.numComponents) (h : ∀ i, L'.curve (g i) = L.curve i) :
    L'.DescendingArcs c r m :=
  have hsh : ∀ i, L'.shadow (g i) = L.shadow i := fun i =>
    funext fun s => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (congrFun (h i) s)
  { comp := fun j => g (A.comp j)
    lo := A.lo
    hi := A.hi
    dir := A.dir
    dir_eq := A.dir_eq
    radius_pos := A.radius_pos
    lo_lt := A.lo_lt
    hi_lt := A.hi_lt
    cover := fun i s hs => by
      obtain ⟨i, rfl⟩ := g.surjective i
      rw [hsh] at hs
      obtain ⟨j, rfl, hk⟩ := A.cover i s hs
      exact ⟨j, rfl, hk⟩
    inj := fun j j' s hs u hu he => A.inj j j' s hs u hu (by rwa [h, h] at he)
    mem_open := fun j s hs => by
      rw [hsh]
      exact A.mem_open j s hs
    sqDist_lo := fun j => by simpa only [Canon.Link.sqDist, hsh] using A.sqDist_lo j
    sqDist_hi := fun j => by simpa only [Canon.Link.sqDist, hsh] using A.sqDist_hi j
    speed_lo := fun j => by simpa only [Canon.Link.radialSpeed, hsh] using A.speed_lo j
    speed_hi := fun j => by simpa only [Canon.Link.radialSpeed, hsh] using A.speed_hi j
    rim_injective := fun j j' s hs u hu he =>
      A.rim_injective j j' s hs u hu (by rwa [hsh, hsh] at he)
    later_higher := fun j j' s hs u hu hord he => by
      rw [hsh, hsh] at he
      rw [h, h]
      exact A.later_higher j j' s hs u hu hord he
    steady := fun j s hs => by simpa only [hsh, h] using A.steady j s hs }

/-- The rim round arcs and a circle is crossed transversally, at no two points over one. -/
theorem rim_crossed_circled {L : Canon.Link} (A : L.CircledArcs c r m) :
    ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0 ∧
        ∀ l u, L.shadow i s = L.shadow l u → L.curve i s = L.curve l u := by
  intro i s hs
  have hne : i ≠ A.circle := fun h => (show _ < r ^ 2 from h ▸ A.mem_open s).ne hs
  obtain ⟨i, rfl⟩ := L.exists_withoutIndex hne
  obtain ⟨h₁, h₂⟩ := rim_crossed A.arcs i s hs
  refine ⟨h₁, fun l u h => ?_⟩
  have hne' : l ≠ A.circle := fun h' => by
    subst h'
    rw [h] at hs
    exact (show _ < r ^ 2 from A.mem_open u).ne hs
  obtain ⟨l, rfl⟩ := L.exists_withoutIndex hne'
  exact h₂ l u h

/-- **The motion that frees a circle.**  Descending arcs and a circle over a disc are moved inside
a smaller disc to a link in general position with the same arcs, with inner slots in the order
`p`, and the circle simple in a smaller disc met by no other component; if the order is that of
the ends, no two points of these arcs lie over one. -/
theorem exists_circledMotion {L : Canon.Link} (hL : L.IsGeneric) (A : L.CircledArcs c r m) {k : ℕ}
    {e : Fin k → PictureEnd} (σ : Fin k ≃ Fin m × Bool)
    (he : (L.without A.circle).IsRimList c r e)
    (hσ : ∀ i, e i =
      ((L.without A.circle).curve (A.arcs.comp (σ i).1) (A.arcs.endParam (σ i)), (σ i).2))
    (p : Equiv.Perm (Fin k))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ)) :
    ∃ (r₂ : ℝ) (F : CurveFamily) (f : Fin L.numComponents ≃ Fin F.numComponents),
      L.IsRestingMotion c r₂ F f ∧ 0 ≤ r₂ ∧ r₂ < r ∧
      (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric ∧
      ∃ (A₀ : (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).CircledArcs c r m) (ρ₀ : ℝ),
        0 < ρ₀ ∧ ρ₀ < r ∧ A₀.circle = f A.circle ∧
        (∀ i s, L.shadow i s ∉ openRoundDisc c r →
          (F.link ⟨zero_le_one, le_rfl⟩).curve (f i) s = L.curve i s) ∧
        (∀ j, (F.link ⟨zero_le_one, le_rfl⟩).withoutIndex A₀.circle (A₀.arcs.comp j) =
          f (L.withoutIndex A.circle (A.arcs.comp j))) ∧
        A₀.arcs.lo = A.arcs.lo ∧ A₀.arcs.hi = A.arcs.hi ∧ A₀.arcs.dir = A.arcs.dir ∧
        (∀ s, (F.link ⟨zero_le_one, le_rfl⟩).shadow A₀.circle s ∈ openRoundDisc c ρ₀) ∧
        (∀ s u, (F.link ⟨zero_le_one, le_rfl⟩).shadow A₀.circle s =
          (F.link ⟨zero_le_one, le_rfl⟩).shadow A₀.circle u → ∃ n : ℤ, u = s + n) ∧
        (∀ s, deriv ((F.link ⟨zero_le_one, le_rfl⟩).shadow A₀.circle) s ≠ 0) ∧
        (∀ i s, i ≠ A₀.circle →
          (F.link ⟨zero_le_one, le_rfl⟩).shadow i s ∉ roundDisc c ρ₀) ∧
        (p = 1 → ∀ j j', ∀ s ∈ Icc (A₀.arcs.lo j) (A₀.arcs.hi j),
          ∀ u ∈ Icc (A₀.arcs.lo j') (A₀.arcs.hi j'),
          ((F.link ⟨zero_le_one, le_rfl⟩).without A₀.circle).shadow (A₀.arcs.comp j) s =
            ((F.link ⟨zero_le_one, le_rfl⟩).without A₀.circle).shadow (A₀.arcs.comp j') u →
              j = j' ∧ s = u) := by
  classical
  have hr := A.radius_pos
  set M := L.without A.circle
  -- the angles of the ends and the slots
  obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
  obtain ⟨α, hα⟩ : ∃ α, ∀ i, θ i ∈ Ioo α (α + 2 * π) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun i => i.elim0⟩
    refine ⟨(θ ⟨k - 1, by omega⟩ - 2 * π + θ ⟨0, hk⟩) / 2, fun i => ?_⟩
    have e₁ := hmono.monotone (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    have e₂ := hmono.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.isLt))
    constructor <;> linarith [hspan ⟨0, hk⟩ ⟨k - 1, by omega⟩]
  obtain ⟨ε, hε, hεm⟩ := Knot.exists_pos_forall_le_of_finite
    (fun i => min (θ i - α) (α + 2 * π - θ i))
    fun i => lt_min (sub_pos.2 (hα i).1) (sub_pos.2 (hα i).2)
  obtain ⟨inner, hnear, hord, hsimple⟩ :=
    LegTable.exists_isSimple (hmono.injective.comp p.injective) hmono.injective hε
  have hinner : ∀ i l, inner i < inner l ↔ p i < p l := fun i l => by
    refine ⟨fun h => ?_, fun h => hord i l (hmono h)⟩
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with he' | he'
    · exact h.ne (congrArg inner (p.injective he').symm)
    · exact (hord l i (hmono he')).not_gt h
  let φ : Fin m × Bool → ℝ := fun x => inner (σ.symm x)
  let ψ : Fin m × Bool → ℝ := fun x => θ (σ.symm x)
  have hψ : Function.Injective ψ := hmono.injective.comp σ.symm.injective
  have hφ : Function.Injective φ :=
    (hsimple (fun _ => false) fun _ _ => false).inner_injective.comp σ.symm.injective
  have hφmem : ∀ x, φ x ∈ Ioo α (α + 2 * π) := fun x => by
    have h := abs_lt.1 (hnear (σ.symm x))
    have h' := le_min_iff.1 (hεm (p (σ.symm x)))
    simp only [Function.comp_apply] at h
    constructor <;> simp only [φ] <;> linarith [h'.1, h'.2]
  have hφlink : Canon.Link.DescendingArcs.IsUnlinked φ := fun j j' hne => by
    have hle : ∀ x y, φ x ≤ φ y ↔ ((p (σ.symm x) : ℕ) : ℝ) ≤ ((p (σ.symm y) : ℕ) : ℝ) :=
      fun x y => by simp only [φ, ← not_lt, hinner, Nat.cast_lt, Fin.val_fin_lt]
    simpa only [mem_uIcc, hle] using hlink j j' hne
  have hangle : ∀ x, rayAngle c α (M.shadow (A.arcs.comp x.1) (A.arcs.endParam x)) = ψ x ∧
      IsOffRay c α (M.shadow (A.arcs.comp x.1) (A.arcs.endParam x)) := fun x => by
    obtain ⟨i, rfl⟩ := σ.surjective x
    have h : M.shadow (A.arcs.comp (σ i).1) (A.arcs.endParam (σ i)) =
        circlePlanePoint c r (θ i) := by
      have := hθ i
      rw [hσ i] at this
      exact this
    have := rayAngle_circlePlanePoint (c := c) hr (hα i)
    rw [← h] at this
    exact ⟨this.2.trans (by simp [ψ]), this.1⟩
  -- the motion of the arcs
  obtain ⟨a, b, R, Θ, t, r₁, ρ₁, ρ₂, F₀, e₀, hF₀, -, hshape, hradial⟩ :=
    A.arcs.exists_radialMotion (φ := φ) (fun x => (hangle x).2) (fun _ => hα _)
      (fun x y h => by rwa [(hangle x).1, (hangle y).1]) hφmem hφ hφlink
  have hMgen : M.IsGeneric := hL.sublink
  have hgen₀ : hF₀.finalLink.IsGeneric := by
    refine hF₀.isGeneric_final hMgen (σ := σ) hshape hradial ?_
    simpa [Canon.Link.DescendingArcs.legTable, φ, ψ] using hsimple _ _
  -- a disc that the arcs miss
  obtain ⟨ρ₀, hρ₀, hρ₀r, hclear⟩ : ∃ ρ₀, 0 < ρ₀ ∧ ρ₀ < r ∧
      ∀ i s, hF₀.finalLink.shadow i s ∉ roundDisc c ρ₀ := by
    choose u hu hmin using fun j => (isCompact_Icc (a := A.arcs.lo j) (b := A.arcs.hi j))
      |>.exists_isMinOn (nonempty_Icc.2 (A.arcs.lo_lt j).le)
        (hshape.contDiff_radius j).continuous.continuousOn
    obtain ⟨ρ, hρ, hρle⟩ := Knot.exists_pos_forall_le_of_finite (fun j => R j (u j))
      fun j => hshape.radius_pos j _ (hu j)
    refine ⟨min ρ r / 2, by positivity, by linarith [min_le_right ρ r], fun i s hs => ?_⟩
    have hle : min ρ r / 2 ≤ r := by linarith [min_le_right ρ r]
    obtain ⟨j, rfl, n, hn⟩ := hF₀.finalArcs.cover i s
      (le_trans hs (pow_le_pow_left₀ (by positivity) hle 2))
    have hd : ((hF₀.finalLink.shadow (e₀ (A.arcs.comp j)) s).1 - c.1) ^ 2 +
        ((hF₀.finalLink.shadow (e₀ (A.arcs.comp j)) s).2 - c.2) ^ 2 = R j (s + n) ^ 2 := by
      exact (congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2)
        (((hF₀.finalLink.shadow_add_int (e₀ (A.arcs.comp j)) s n).symm.trans
          (hF₀.shadow_finalLink _ _)).trans (hradial j _ hn))).trans (sqDist_circlePlanePoint ..)
    have h1 : ρ ≤ R j (s + n) := (hρle j).trans (hmin j hn)
    have h2 : R j (s + n) ^ 2 ≤ (min ρ r / 2) ^ 2 := by
      rw [← hd]
      exact hs
    have h3 := (sq_le_sq₀ (hρ.le.trans h1) (by positivity)).1 h2
    linarith [min_le_left ρ r]
  -- the motion with the circle
  obtain ⟨r₂, F, eF, hr₂0, hr₂, hF, hrest, hsmall, hsimple', himm⟩ :=
    A.exists_circleMotion hF₀.isRestingMotion hF₀.pos.le hF₀.lt hρ₀
  set V := F.link (τ := 1) ⟨zero_le_one, le_rfl⟩
  set M₀ := hF₀.finalLink
  let ι : Fin M₀.numComponents → Fin V.numComponents := fun i =>
    eF (L.withoutIndex A.circle (e₀.symm i))
  have hVsh : ∀ i s, V.shadow i s = F.plane i (1, s) := fun i s =>
    congrFun (CurveFamily.link_shadow _ i) s
  have hcurve : ∀ i, V.curve (ι i) = M₀.curve i := fun i => funext fun s => by
    obtain ⟨hp, hz⟩ := hrest (e₀.symm i) s
    have hi : e₀ (e₀.symm i) = i := e₀.apply_symm_apply i
    replace hp := hp.trans (congrArg (fun j => F₀.plane j (1, s)) hi)
    replace hz := hz.trans (congrArg (fun j => F₀.height j (1, s)) hi)
    have h1 : V.shadow (ι i) s = M₀.shadow i s :=
      (hVsh _ s).trans (hp.trans (congrFun (CurveFamily.link_shadow _ i) s).symm)
    ext x
    fin_cases x
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact ((CurveFamily.link_height _ (ι i) s).trans hz).trans
        (CurveFamily.link_height _ i s).symm
  have hsh : ∀ i, V.shadow (ι i) = M₀.shadow i := fun i =>
    funext fun s => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1))
      (congrFun (hcurve i) s)
  have hιne : ∀ i, ι i ≠ eF A.circle := fun i h =>
    L.withoutIndex_ne _ _ (eF.injective h)
  have hall : ∀ i, i = eF A.circle ∨ ∃ l, ι l = i := fun i => by
    obtain ⟨i, rfl⟩ := eF.surjective i
    rcases eq_or_ne i A.circle with rfl | hi
    · exact .inl rfl
    obtain ⟨l, rfl⟩ := L.exists_withoutIndex hi
    exact .inr ⟨e₀ l, congrArg (fun j => eF (L.withoutIndex A.circle j))
      (e₀.symm_apply_apply l)⟩
  have hsmall' : ∀ s, V.shadow (eF A.circle) s ∈ openRoundDisc c ρ₀ := fun s =>
    hVsh _ s ▸ hsmall s
  have hdisj : ∀ i s u, M₀.shadow i s ≠ V.shadow (eF A.circle) u := fun i s u h =>
    hclear i s (h ▸ le_of_lt (α := ℝ) (hsmall' u))
  have hinj : ∀ s u, V.shadow (eF A.circle) s = V.shadow (eF A.circle) u →
      ∃ n : ℤ, u = s + n :=
    fun s u h => hsimple' s u ((hVsh _ s).symm.trans (h.trans (hVsh _ u)))
  have himm' : ∀ s, deriv (V.shadow (eF A.circle)) s ≠ 0 := fun s h =>
    himm s ((CurveFamily.deriv_link_shadow _ _ s).symm.trans h)
  have hgen : V.IsGeneric :=
    Canon.Link.IsGeneric.of_addCircle hall hcurve hdisj hinj himm' hgen₀

  -- the arcs and the circle of the first slice
  choose g hg using fun i => V.exists_withoutIndex (hιne i)
  have hgbij : Function.Bijective g := ⟨fun i l h => by
    have h' : ι i = ι l := by rw [← hg i, h, hg l]
    exact e₀.symm.injective (L.withoutIndex_injective _ (eF.injective h')),
    fun l => by
      obtain ⟨i, hi⟩ := (hall _).resolve_left (V.withoutIndex_ne (eF A.circle) l)
      exact ⟨i, V.withoutIndex_injective _ ((hg i).trans hi)⟩⟩
  let arcs₀ : (V.without (eF A.circle)).DescendingArcs c r m :=
    reindexArcs hF₀.finalArcs (Equiv.ofBijective g hgbij) fun i =>
      (congrArg V.curve (hg i)).trans (hcurve i)
  let A₀ : V.CircledArcs c r m :=
    { circle := eF A.circle
      arcs := arcs₀
      base := A.base
      dir := A.dir
      pos := A.pos
      dir_eq := A.dir_eq
      mem_open := fun s => lt_trans (hsmall' s) (pow_lt_pow_left₀ hρ₀r hρ₀.le two_ne_zero)
      base_immersed := himm' _
      later_higher := fun s hs u hu hsu h hne => by
        obtain ⟨n, hn⟩ := hinj _ _ h
        exfalso
        obtain ⟨z, hz⟩ : ∃ z : ℤ, u - s = z := by
          rcases A.dir_eq with hd | hd <;> rw [hd] at hn
          exacts [⟨n, by linarith⟩, ⟨-n, by push_cast; linarith⟩]
        have h1 : 0 < z := Int.cast_pos.1 (hz ▸ sub_pos.2 hsu : (0 : ℝ) < z)
        have h2 : (1 : ℝ) ≤ z := by exact_mod_cast h1
        exact hne ⟨by linarith [hs.1, hu.2], by linarith [hs.1, hu.2]⟩
      steady := fun s _ => .inl (himm' _)
      below := fun j s _ u h => by
        have h' : V.shadow (ι (e₀ (A.arcs.comp j))) s = V.shadow (eF A.circle) u := by
          rw [← hg (e₀ (A.arcs.comp j))]
          exact h
        exact absurd ((congrFun (hsh _) s).symm.trans h') (hdisj _ _ _) }
  refine ⟨r₂, F, eF, hF, hr₂0.le, hr₂, hgen, A₀, ρ₀, hρ₀, hρ₀r, rfl, fun i s hs => ?_,
    fun j => ?_, rfl, rfl, rfl, hsmall', hinj, himm', fun i s hi => ?_,
    fun hp j j' s hs u hu h => ?_⟩
  · obtain ⟨hp, hz⟩ := hF.outside 1 i s fun hlt =>
      hs (lt_trans hlt (pow_lt_pow_left₀ hr₂ hr₂0.le two_ne_zero))
    have h1 : V.shadow (eF i) s = L.shadow i s := (hVsh _ s).trans hp
    ext x
    fin_cases x
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact (CurveFamily.link_height (τ := 1) ⟨zero_le_one, le_rfl⟩ (eF i) s).trans hz
  · exact (hg (e₀ (A.arcs.comp j))).trans
      (congrArg (fun z => eF (L.withoutIndex A.circle z)) (e₀.symm_apply_apply _))
  · obtain ⟨l, rfl⟩ := (hall i).resolve_left hi
    show V.shadow (ι l) s ∉ _
    rw [hsh]
    exact hclear l s
  · have h' : V.shadow (ι (e₀ (A.arcs.comp j))) s = V.shadow (ι (e₀ (A.arcs.comp j'))) u := by
      rw [← hg (e₀ (A.arcs.comp j)), ← hg (e₀ (A.arcs.comp j'))]
      exact h
    replace h' := ((congrFun (hsh _) s).symm.trans h').trans (congrFun (hsh _) u)
    replace h' := ((((hF₀.shadow_finalLink _ s).trans (hradial j s hs)).symm.trans h').trans
      ((hF₀.shadow_finalLink _ u).trans (hradial j' u hu)))
    by_contra hne
    obtain ⟨-, hmem, hleg, hang⟩ := hshape.meeting hψ hs hu h' hne
    set S := smoothTransition ((R j s - ρ₁) / (ρ₂ - ρ₁))
    have hS0 : 0 ≤ S := smoothTransition.nonneg _
    have hS1 : S ≤ 1 := smoothTransition.le_one _
    have hord' : ∀ x y, σ.symm x < σ.symm y →
        legAngle (φ x) (ψ x) ρ₁ ρ₂ (R j s) < legAngle (φ y) (ψ y) ρ₁ ρ₂ (R j s) := fun x y hxy => by
      have h1 : φ x < φ y := (hinner _ _).2 (by simpa [hp] using hxy)
      have h2 : ψ x < ψ y := hmono hxy
      simp only [legAngle]
      nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hS1),
        mul_le_mul_of_nonneg_left h2.le hS0]
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hleg) with hlt | hlt
    exacts [(hord' _ _ hlt).ne hang, (hord' _ _ hlt).ne hang.symm]

end FloerLinks.LocalMaps

end
