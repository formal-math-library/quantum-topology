/-
Two cut balls over one seamed disc form a cut ball.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CylinderCut

/-!
# Stacking cut balls

Two bodies cut into balls meet in a seamed disc which lifts to both balls.  The cylinders over the
disc stack to one ball, and the two squares on an edge of a seam to one disc: the union is cut
into a ball along the curves of both bodies, those of a seam joined off the seam.

## Main definitions

* `BorderedFloer.Gluing.stackUp`, `BorderedFloer.Gluing.stackDown`: the halves of the stack.

## Main result

* `BorderedFloer.Gluing.exists_isBallCut_union`.
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cylinder of heights `[-1, 1]`. -/
abbrev StackedCylinder : Type := Canon.planeDisc × Icc (-1 : ℝ) 1

/-- The upper half of the stack. -/
def stackUp (q : Canon.planeDisc × I) : StackedCylinder :=
  (q.1, ⟨(q.2 : ℝ), by linarith [q.2.2.1], q.2.2.2⟩)

/-- The lower half of the stack. -/
def stackDown (q : Canon.planeDisc × I) : StackedCylinder :=
  (q.1, ⟨-(q.2 : ℝ), by linarith [q.2.2.2], by linarith [q.2.2.1]⟩)

theorem continuous_stackUp : Continuous stackUp :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem continuous_stackDown : Continuous stackDown :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

theorem injective_stackUp : Injective stackUp := fun x y h => by
  have h2 : (x.2 : ℝ) = y.2 := congrArg (fun p : StackedCylinder => (p.2 : ℝ)) h
  exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext h2)

theorem injective_stackDown : Injective stackDown := fun x y h => by
  have h2 : -(x.2 : ℝ) = -(y.2 : ℝ) := congrArg (fun p : StackedCylinder => (p.2 : ℝ)) h
  exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (neg_injective h2))

/-- A height of a stack above the middle is one of the upper half. -/
theorem exists_stackUp {p : StackedCylinder} (h : 0 ≤ (p.2 : ℝ)) : ∃ q, stackUp q = p :=
  ⟨(p.1, ⟨p.2, h, p.2.2.2⟩), rfl⟩

/-- A height of a stack below the middle is one of the lower half. -/
theorem exists_stackDown {p : StackedCylinder} (h : (p.2 : ℝ) ≤ 0) : ∃ q, stackDown q = p :=
  ⟨(p.1, ⟨-p.2, by linarith, by linarith [p.2.2.1]⟩), Prod.ext rfl (Subtype.ext (neg_neg _))⟩

/-- Over the bottom the two halves agree. -/
theorem stackUp_zero (x : Canon.planeDisc) : stackUp (x, 0) = stackDown (x, 0) :=
  Prod.ext rfl (Subtype.ext (by simp [stackUp, stackDown]))

variable {X : Type*} [TopologicalSpace X] {J K₁ K₂ : Type*} {U₁ F₁ U₂ F₂ : Set X}
  {c₁ : K₁ ⊕ J → Set X} {c₂ : K₂ ⊕ J → Set X} {G₁ G₂ : E3 → X}
  {d₁ : (K₁ ⊕ J) × Bool → E2 → E3} {d₂ : (K₂ ⊕ J) × Bool → E2 → E3} {κ : E2 → X}
  {e : J × Bool → ℝ → E2} {l₁ l₂ : E2 → E3}

/-- The rim of a seamed disc off the open seams. -/
def freeRim (e : J × Bool → ℝ → E2) : Set E2 :=
  sphere 0 1 \ ⋃ p, e p '' Ioo 0 1

/-- **Two cut balls over one seamed disc form a cut ball.** -/
theorem exists_isBallCut_union (h₁ : IsBallCut U₁ F₁ c₁ G₁ d₁) (h₂ : IsBallCut U₂ F₂ c₂ G₂ d₂)
    (hκ : IsSeamDisc κ e) (hl₁ : IsSeamLift F₁ c₁ G₁ κ e l₁) (hl₂ : IsSeamLift F₂ c₂ G₂ κ e l₂)
    (hA : κ '' closedBall 0 1 = U₁ ∩ U₂) :
    ∃ G d, IsBallCut (U₁ ∪ U₂)
      ((F₁ \ (U₁ ∩ U₂)) ∪ (F₂ \ (U₁ ∩ U₂)) ∪ κ '' freeRim e)
      (Sum.elim (Sum.elim (fun a => c₁ (.inl a)) fun a => c₂ (.inl a))
        fun s => (c₁ (.inr s) ∪ c₂ (.inr s)) \ κ '' (e (s, true) '' Ioo 0 1)) G d := by
  classical
  obtain ⟨Γ₁, P₁, β₁, ω₁, H₁⟩ := hl₁.exists_isCylinderCut hκ h₁
  obtain ⟨Γ₂, P₂, β₂, ω₂, H₂⟩ := hl₂.exists_isCylinderCut hκ h₂
  have hin : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, e p u ∈ closedBall (0 : E2) 1 := fun p u hu =>
    sphere_subset_closedBall (hκ.mapsTo_edge p hu)
  -- the map of the stack
  let Γ : StackedCylinder → X := fun p =>
    if 0 ≤ (p.2 : ℝ) then Γ₁ (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ))
    else Γ₂ (p.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ)))
  have hup : ∀ q, Γ (stackUp q) = Γ₁ q := fun q => by
    show ite _ _ _ = _
    rw [if_pos (show (0 : ℝ) ≤ ((stackUp q).2 : ℝ) from q.2.2.1)]
    exact congrArg Γ₁ (Prod.ext rfl (projIcc_val zero_le_one q.2))
  have hdown : ∀ q, Γ (stackDown q) = Γ₂ q := by
    intro q
    rcases q.2.2.1.eq_or_lt with h | h
    · obtain ⟨x, t⟩ := q
      obtain rfl : t = 0 := Subtype.ext h.symm
      rw [← stackUp_zero, hup, H₁.apply_bottom, H₂.apply_bottom]
    · show ite _ _ _ = _
      rw [if_neg (show ¬(0 : ℝ) ≤ ((stackDown q).2 : ℝ) by simp [stackDown]; exact h)]
      refine congrArg Γ₂ (Prod.ext rfl ?_)
      show projIcc 0 1 zero_le_one (-(-(q.2 : ℝ))) = q.2
      rw [neg_neg, projIcc_val]
  have hΓc : Continuous Γ := continuous_if_le continuous_const
    (continuous_subtype_val.comp continuous_snd)
    (H₁.continuous_map.comp (continuous_fst.prodMk
      (continuous_projIcc.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn
    (H₂.continuous_map.comp (continuous_fst.prodMk
      (continuous_projIcc.comp (continuous_subtype_val.comp continuous_snd).neg))).continuousOn
    fun p hp => by
      rw [← hp, neg_zero, show projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from projIcc_left _,
        H₁.apply_bottom, H₂.apply_bottom]
  -- strictly above or below, nothing is over the disc
  have hnA₁ : ∀ q, (q.2 : I) ≠ 0 → Γ₁ q ∉ U₁ ∩ U₂ := fun q hq h =>
    hq ((H₁.mem_image_iff q).1 (hA ▸ h))
  have hnA₂ : ∀ q, (q.2 : I) ≠ 0 → Γ₂ q ∉ U₁ ∩ U₂ := fun q hq h =>
    hq ((H₂.mem_image_iff q).1 (hA ▸ h))
  -- the seams as one disc
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_rectangle_closedBall (zero_lt_one (α := ℝ))
    (show (-1 : ℝ) < 1 by norm_num)
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let χ : closedBall (0 : E2) 1 ≃ₜ R :=
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun z => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact iff_of_eq (congrArg (· ≤ 1)
        (Complex.orthonormalBasisOneI.repr.symm.norm_map z).symm)).trans e₂.symm
  have hχ : ∀ z : closedBall (0 : E2) 1, ((χ z : ℝ × ℝ).1 = 0 ∨ (χ z : ℝ × ℝ).1 = 1 ∨
      (χ z : ℝ × ℝ).2 = -1 ∨ (χ z : ℝ × ℝ).2 = 1) ↔ ‖(z : E2)‖ = 1 := fun z => by
    rw [he₂]
    refine iff_of_eq (congrArg (· = 1) ?_)
    simp only [χ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    exact Complex.orthonormalBasisOneI.repr.symm.norm_map (z : E2)
  have hχlt : ∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ < 1 ↔
      (χ z : ℝ × ℝ).1 ∈ Ioo (0 : ℝ) 1 ∧ (χ z : ℝ × ℝ).2 ∈ Ioo (-1 : ℝ) 1 := fun z => by
    rw [(mem_closedBall_zero_iff.1 z.2).lt_iff_ne, ne_eq, ← hχ]
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (χ z).2
    simp only [not_or, mem_Ioo, ← ne_eq]
    exact ⟨fun ⟨p, q, r, s⟩ => ⟨⟨a1.lt_of_ne' p, a2.lt_of_ne q⟩, b1.lt_of_ne' r, b2.lt_of_ne s⟩,
      fun ⟨⟨p, q⟩, r, s⟩ => ⟨p.ne', q.ne, r.ne', s.ne⟩⟩
  let upR : R → unitSquare := fun r =>
    ⟨((r : ℝ × ℝ).1, projIcc 0 1 zero_le_one (r : ℝ × ℝ).2), r.2.1, Subtype.prop _⟩
  let downR : R → unitSquare := fun r =>
    ⟨((r : ℝ × ℝ).1, projIcc 0 1 zero_le_one (-(r : ℝ × ℝ).2)), r.2.1, Subtype.prop _⟩
  have hupR : ∀ r : R, 0 ≤ (r : ℝ × ℝ).2 → (upR r : ℝ × ℝ).2 = (r : ℝ × ℝ).2 := fun r hr => by
    show (projIcc 0 1 zero_le_one (r : ℝ × ℝ).2 : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨hr, r.2.2.2⟩]
  have hdownR : ∀ r : R, (r : ℝ × ℝ).2 ≤ 0 → (downR r : ℝ × ℝ).2 = -(r : ℝ × ℝ).2 := fun r hr => by
    show (projIcc 0 1 zero_le_one (-(r : ℝ × ℝ).2) : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨neg_nonneg.2 hr, by linarith [r.2.2.1]⟩]
  have hupc : Continuous upR := Continuous.subtype_mk ((continuous_fst.comp
    continuous_subtype_val).prodMk (continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_snd.comp continuous_subtype_val)))) _
  have hdownc : Continuous downR := Continuous.subtype_mk ((continuous_fst.comp
    continuous_subtype_val).prodMk (continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_snd.comp continuous_subtype_val).neg))) _
  let A₁ : J × Bool → R → Canon.planeDisc × I := fun p r =>
    P₁ (.inr p.1, β₁ p) (ω₁ p.1 (upR r))
  let A₂ : J × Bool → R → Canon.planeDisc × I := fun p r =>
    P₂ (.inr p.1, β₂ p) (ω₂ p.1 (downR r))
  let seam : J × Bool → R → StackedCylinder := fun p r =>
    if 0 ≤ (r : ℝ × ℝ).2 then stackUp (A₁ p r) else stackDown (A₂ p r)
  have hbot : ∀ p (r : R), (r : ℝ × ℝ).2 = 0 → ∃ x : Canon.planeDisc,
      (x : E2) = e p (r : ℝ × ℝ).1 ∧ A₁ p r = (x, 0) ∧ A₂ p r = (x, 0) := fun p r hr =>
    ⟨⟨e p (r : ℝ × ℝ).1, hin _ _ r.2.1⟩, rfl,
      H₁.square_bottom p.1 p.2 _ ((hupR r hr.ge).trans hr) _ rfl,
      H₂.square_bottom p.1 p.2 _ ((hdownR r hr.le).trans (by rw [hr, neg_zero])) _ rfl⟩
  have hseam₁ : ∀ p (r : R), 0 ≤ (r : ℝ × ℝ).2 → seam p r = stackUp (A₁ p r) := fun p r hr =>
    if_pos hr
  have hseam₂ : ∀ p (r : R), (r : ℝ × ℝ).2 ≤ 0 → seam p r = stackDown (A₂ p r) := by
    intro p r hr
    rcases hr.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · obtain ⟨x, -, h1, h2⟩ := hbot p r h
      rw [hseam₁ p r h.ge, h1, h2, stackUp_zero]
  have hseamc : ∀ p, Continuous (seam p) := fun p => continuous_if_le continuous_const
    (continuous_snd.comp continuous_subtype_val)
    (continuous_stackUp.comp ((H₁.continuous_disc _).comp
      ((ω₁ p.1).continuous.comp hupc))).continuousOn
    (continuous_stackDown.comp ((H₂.continuous_disc _).comp
      ((ω₂ p.1).continuous.comp hdownc))).continuousOn
    fun r hr => by
      obtain ⟨x, -, h1, h2⟩ := hbot p r hr.symm
      show stackUp (A₁ p r) = stackDown (A₂ p r)
      rw [h1, h2, stackUp_zero]
  -- the sign of a point of a seam
  have hA₁0 : ∀ p (r : R), 0 ≤ (r : ℝ × ℝ).2 → (((A₁ p r).2 : ℝ) = 0 ↔ (r : ℝ × ℝ).2 = 0) :=
    fun p r hr => by
      rw [show ((A₁ p r).2 : ℝ) = 0 ↔ (A₁ p r).2 = 0 from
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩,
        H₁.square_mem_iff, hupR r hr]
  have hA₂0 : ∀ p (r : R), (r : ℝ × ℝ).2 ≤ 0 → (((A₂ p r).2 : ℝ) = 0 ↔ (r : ℝ × ℝ).2 = 0) :=
    fun p r hr => by
      rw [show ((A₂ p r).2 : ℝ) = 0 ↔ (A₂ p r).2 = 0 from
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩,
        H₂.square_mem_iff, hdownR r hr, neg_eq_zero]
  have hsgn : ∀ p (r : R), (0 < ((seam p r).2 : ℝ) ↔ 0 < (r : ℝ × ℝ).2) ∧
      (((seam p r).2 : ℝ) < 0 ↔ (r : ℝ × ℝ).2 < 0) := by
    intro p r
    rcases le_total 0 (r : ℝ × ℝ).2 with hr | hr
    · have hv : ((seam p r).2 : ℝ) = (A₁ p r).2 := by rw [hseam₁ p r hr]; rfl
      have h0 := (A₁ p r).2.2.1
      have := hA₁0 p r hr
      refine ⟨⟨fun h => hr.lt_of_ne' fun h' => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
      · linarith [this.2 h']
      · exact hv ▸ h0.lt_of_ne' fun h' => h.ne' (this.1 h')
      · linarith
      · linarith
    · have hv : ((seam p r).2 : ℝ) = -(A₂ p r).2 := by rw [hseam₂ p r hr]; rfl
      have h0 := (A₂ p r).2.2.1
      have := hA₂0 p r hr
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => hr.lt_of_ne fun h' => ?_, fun h => ?_⟩
      · linarith
      · linarith
      · linarith [this.2 h']
      · have : (0 : ℝ) < (A₂ p r).2 := h0.lt_of_ne' fun h' => h.ne (this.1 h')
        linarith
  have hinl₁ : ∀ a b z, (0 : ℝ) < (P₁ (.inl a, b) z).2 := fun a b z =>
    (P₁ (.inl a, b) z).2.2.1.lt_of_ne' fun h => H₁.inl_pos a b z (Subtype.ext h)
  have hinl₂ : ∀ a b z, (0 : ℝ) < (P₂ (.inl a, b) z).2 := fun a b z =>
    (P₂ (.inl a, b) z).2.2.1.lt_of_ne' fun h => H₂.inl_pos a b z (Subtype.ext h)
  let D : ((K₁ ⊕ K₂) ⊕ J) × Bool → closedBall (0 : E2) 1 → StackedCylinder
    | (.inl (.inl a), b), z => stackUp (P₁ (.inl a, b) z)
    | (.inl (.inr a), b), z => stackDown (P₂ (.inl a, b) z)
    | (.inr s, b), z => seam (s, b) (χ z)
  have hDc : ∀ p, Continuous (D p)
    | (.inl (.inl a), b) => continuous_stackUp.comp (H₁.continuous_disc _)
    | (.inl (.inr a), b) => continuous_stackDown.comp (H₂.continuous_disc _)
    | (.inr s, b) => (hseamc _).comp χ.continuous
  have hβ₁ : ∀ s, Injective fun b => β₁ (s, b) := fun s b b' h => by
    by_contra hne
    rw [Bool.eq_not.2 (Ne.symm hne)] at h
    simp only [H₁.apply_not] at h
    exact Bool.self_ne_not _ h
  have hβ₂ : ∀ s, Injective fun b => β₂ (s, b) := fun s b b' h => by
    by_contra hne
    rw [Bool.eq_not.2 (Ne.symm hne)] at h
    simp only [H₂.apply_not] at h
    exact Bool.self_ne_not _ h
  have hDi : ∀ p q z w, D p z = D q w → p = q ∧ z = w := by
    rintro ⟨(a | a) | s, b⟩ ⟨(a' | a') | s', b'⟩ z w h <;>
      have hv := congrArg (fun p : StackedCylinder => (p.2 : ℝ)) h <;>
      simp only [D] at h hv
    · obtain ⟨h1, h2⟩ := H₁.disc_injective (injective_stackUp h)
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h1
      exact ⟨by rw [h1.1, h1.2], h2⟩
    · exact absurd hv (by simp only [stackUp, stackDown]; linarith [hinl₁ a b z, hinl₂ a' b' w])
    · have hpos : 0 < (χ w : ℝ × ℝ).2 := (hsgn (s', b') _).1.1 (hv ▸ hinl₁ a b z)
      rw [hseam₁ _ _ hpos.le] at h
      exact absurd (congrArg Prod.fst (H₁.disc_injective (injective_stackUp h)).1) Sum.inl_ne_inr
    · exact absurd hv (by simp only [stackUp, stackDown]; linarith [hinl₂ a b z, hinl₁ a' b' w])
    · obtain ⟨h1, h2⟩ := H₂.disc_injective (injective_stackDown h)
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h1
      exact ⟨by rw [h1.1, h1.2], h2⟩
    · have hneg : (χ w : ℝ × ℝ).2 < 0 := (hsgn (s', b') _).2.1 (hv ▸ neg_lt_zero.2 (hinl₂ a b z))
      rw [hseam₂ _ _ hneg.le] at h
      exact absurd (congrArg Prod.fst (H₂.disc_injective (injective_stackDown h)).1) Sum.inl_ne_inr
    · have hpos : 0 < (χ z : ℝ × ℝ).2 := (hsgn (s, b) _).1.1 (hv.symm ▸ hinl₁ a' b' w)
      rw [hseam₁ _ _ hpos.le] at h
      exact absurd (congrArg Prod.fst (H₁.disc_injective (injective_stackUp h)).1) Sum.inr_ne_inl
    · have hneg : (χ z : ℝ × ℝ).2 < 0 :=
        (hsgn (s, b) _).2.1 (hv.symm ▸ neg_lt_zero.2 (hinl₂ a' b' w))
      rw [hseam₂ _ _ hneg.le] at h
      exact absurd (congrArg Prod.fst (H₂.disc_injective (injective_stackDown h)).1) Sum.inr_ne_inl
    · obtain ⟨hz1, hz2⟩ := hsgn (s, b) (χ z)
      obtain ⟨hw1, hw2⟩ := hsgn (s', b') (χ w)
      rw [hv] at hz1 hz2
      rcases le_or_gt 0 (χ z : ℝ × ℝ).2 with hr | hr
      · have hr' : 0 ≤ (χ w : ℝ × ℝ).2 := not_lt.1 fun h' => hr.not_gt (hz2.1 (hw2.2 h'))
        rw [hseam₁ _ _ hr, hseam₁ _ _ hr'] at h
        obtain ⟨h1, h2⟩ := H₁.disc_injective (injective_stackUp h)
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        obtain rfl := hβ₁ s h1
        have h3 := congrArg (Subtype.val (p := (· ∈ unitSquare))) ((ω₁ s).injective h2)
        refine ⟨rfl, χ.injective (Subtype.ext (Prod.ext (congrArg Prod.fst h3 :) ?_))⟩
        have h4 := congrArg Prod.snd h3
        rwa [hupR _ hr, hupR _ hr'] at h4
      · have hr' : (χ w : ℝ × ℝ).2 < 0 := hw2.1 (hz2.2 hr)
        rw [hseam₂ _ _ hr.le, hseam₂ _ _ hr'.le] at h
        obtain ⟨h1, h2⟩ := H₂.disc_injective (injective_stackDown h)
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        obtain rfl := hβ₂ s h1
        have h3 := congrArg (Subtype.val (p := (· ∈ unitSquare))) ((ω₂ s).injective h2)
        refine ⟨rfl, χ.injective (Subtype.ext (Prod.ext (congrArg Prod.fst h3 :) ?_))⟩
        have h4 := congrArg Prod.snd h3
        rw [hdownR _ hr.le, hdownR _ hr'.le] at h4
        exact neg_injective h4
  have hDa : ∀ i b z, Γ (D (i, !b) z) = Γ (D (i, b) z) := by
    rintro ((a | a) | s) b z
    · simp only [D, hup]; exact H₁.apply_disc _ b z
    · simp only [D, hdown]; exact H₂.apply_disc _ b z
    · simp only [D]
      rcases le_total 0 (χ z : ℝ × ℝ).2 with hr | hr
      · rw [hseam₁ _ _ hr, hseam₁ _ _ hr, hup, hup]
        simp only [A₁, H₁.apply_not]
        exact H₁.apply_disc _ _ _
      · rw [hseam₂ _ _ hr, hseam₂ _ _ hr, hdown, hdown]
        simp only [A₂, H₂.apply_not]
        exact H₂.apply_disc _ _ _
  -- squares of the halves inside the seams
  have hlift₁ : ∀ s b (z : closedBall (0 : E2) 1), ∃ b' w,
      D (.inr s, b') w = stackUp (P₁ (.inr s, b) z) ∧
      D (.inr s, !b') w = stackUp (P₁ (.inr s, !b) z) ∧ (χ w : ℝ × ℝ).1 =
        ((ω₁ s).symm z : ℝ × ℝ).1 ∧ (χ w : ℝ × ℝ).2 = ((ω₁ s).symm z : ℝ × ℝ).2 := by
    intro s b z
    obtain ⟨b', hb'⟩ := Finite.surjective_of_injective (hβ₁ s) b
    set r : R := ⟨((ω₁ s).symm z : ℝ × ℝ), ((ω₁ s).symm z).2.1,
      by linarith [((ω₁ s).symm z).2.2.1], ((ω₁ s).symm z).2.2.2⟩ with hr
    have hr0 : 0 ≤ (r : ℝ × ℝ).2 := ((ω₁ s).symm z).2.2.1
    have hu : upR r = (ω₁ s).symm z := Subtype.ext (Prod.ext rfl (hupR r hr0))
    refine ⟨b', χ.symm r, ?_, ?_, by rw [χ.apply_symm_apply], by rw [χ.apply_symm_apply]⟩
    all_goals
      simp only [D, χ.apply_symm_apply]
      rw [hseam₁ _ _ hr0]
      simp only [A₁, hu, H₁.apply_not, Homeomorph.apply_symm_apply, show β₁ (s, b') = b from hb']
  have hlift₂ : ∀ s b (z : closedBall (0 : E2) 1), ∃ b' w,
      D (.inr s, b') w = stackDown (P₂ (.inr s, b) z) ∧
      D (.inr s, !b') w = stackDown (P₂ (.inr s, !b) z) ∧ (χ w : ℝ × ℝ).1 =
        ((ω₂ s).symm z : ℝ × ℝ).1 ∧ (χ w : ℝ × ℝ).2 = -((ω₂ s).symm z : ℝ × ℝ).2 := by
    intro s b z
    obtain ⟨b', hb'⟩ := Finite.surjective_of_injective (hβ₂ s) b
    set r : R := ⟨(((ω₂ s).symm z : ℝ × ℝ).1, -((ω₂ s).symm z : ℝ × ℝ).2), ((ω₂ s).symm z).2.1,
      by linarith [((ω₂ s).symm z).2.2.2], by linarith [((ω₂ s).symm z).2.2.1]⟩ with hr
    have hr0 : (r : ℝ × ℝ).2 ≤ 0 := neg_nonpos.2 ((ω₂ s).symm z).2.2.1
    have hu : downR r = (ω₂ s).symm z :=
      Subtype.ext (Prod.ext rfl ((hdownR r hr0).trans (neg_neg _)))
    refine ⟨b', χ.symm r, ?_, ?_, by rw [χ.apply_symm_apply], by rw [χ.apply_symm_apply]⟩
    all_goals
      simp only [D, χ.apply_symm_apply]
      rw [hseam₂ _ _ hr0]
      simp only [A₂, hu, H₂.apply_not, Homeomorph.apply_symm_apply, show β₂ (s, b') = b from hb']
  have heq : ∀ p q, Γ p = Γ q → p = q ∨ ∃ i b z, p = D (i, b) z ∧ q = D (i, !b) z := by
    intro p q h
    rcases le_or_gt 0 (p.2 : ℝ) with hp | hp <;> rcases le_or_gt 0 (q.2 : ℝ) with hq | hq
    · obtain ⟨x, rfl⟩ := exists_stackUp hp
      obtain ⟨y, rfl⟩ := exists_stackUp hq
      rw [hup, hup] at h
      rcases H₁.eq_or_of_apply_eq h with rfl | ⟨(a | s), b, z, rfl, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨.inl (.inl a), b, z, rfl, rfl⟩
      · obtain ⟨b', w, h1, h2, -⟩ := hlift₁ s b z
        exact .inr ⟨.inr s, b', w, h1.symm, h2.symm⟩
    · rcases hp.eq_or_lt with hp0 | hp0
      · obtain ⟨x, rfl⟩ := exists_stackDown hp0.ge
        obtain ⟨y, rfl⟩ := exists_stackDown hq.le
        rw [hdown, hdown] at h
        rcases H₂.eq_or_of_apply_eq h with rfl | ⟨(a | s), b, z, rfl, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨.inl (.inr a), b, z, rfl, rfl⟩
        · obtain ⟨b', w, h1, h2, -⟩ := hlift₂ s b z
          exact .inr ⟨.inr s, b', w, h1.symm, h2.symm⟩
      · obtain ⟨x, rfl⟩ := exists_stackUp hp
        obtain ⟨y, rfl⟩ := exists_stackDown hq.le
        rw [hup, hdown] at h
        refine absurd ⟨H₁.range_eq.le (mem_range_self x), ?_⟩
          (hnA₁ x fun h0 => hp0.ne' (congrArg Subtype.val h0 :))
        exact h ▸ H₂.range_eq.le (mem_range_self y)
    · rcases hq.eq_or_lt with hq0 | hq0
      · obtain ⟨x, rfl⟩ := exists_stackDown hp.le
        obtain ⟨y, rfl⟩ := exists_stackDown hq0.ge
        rw [hdown, hdown] at h
        rcases H₂.eq_or_of_apply_eq h with rfl | ⟨(a | s), b, z, rfl, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨.inl (.inr a), b, z, rfl, rfl⟩
        · obtain ⟨b', w, h1, h2, -⟩ := hlift₂ s b z
          exact .inr ⟨.inr s, b', w, h1.symm, h2.symm⟩
      · obtain ⟨x, rfl⟩ := exists_stackDown hp.le
        obtain ⟨y, rfl⟩ := exists_stackUp hq
        rw [hdown, hup] at h
        refine absurd ⟨H₁.range_eq.le (mem_range_self y), ?_⟩
          (hnA₁ y fun h0 => hq0.ne' (congrArg Subtype.val h0 :))
        exact h ▸ H₂.range_eq.le (mem_range_self x)
    · obtain ⟨x, rfl⟩ := exists_stackDown hp.le
      obtain ⟨y, rfl⟩ := exists_stackDown hq.le
      rw [hdown, hdown] at h
      rcases H₂.eq_or_of_apply_eq h with rfl | ⟨(a | s), b, z, rfl, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨.inl (.inr a), b, z, rfl, rfl⟩
      · obtain ⟨b', w, h1, h2, -⟩ := hlift₂ s b z
        exact .inr ⟨.inr s, b', w, h1.symm, h2.symm⟩
  set F : Set X := (F₁ \ (U₁ ∩ U₂)) ∪ (F₂ \ (U₁ ∩ U₂)) ∪ κ '' freeRim e with hF
  have hfree : freeRim e ⊆ closedBall (0 : E2) 1 := fun x hx => sphere_subset_closedBall hx.1
  have hmem : ∀ p : StackedCylinder, Γ p ∈ F ↔
      (‖(p.1 : E2)‖ = 1 ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1) ∧
        ∀ i (z : closedBall (0 : E2) 1), ‖(z : E2)‖ < 1 → p ≠ D i z := by
    intro p
    rcases lt_trichotomy (p.2 : ℝ) 0 with ht | ht | ht
    · obtain ⟨x, rfl⟩ := exists_stackDown ht.le
      have hxv : (0 : ℝ) < x.2 := by simpa [stackDown] using ht
      have hx0 : x.2 ≠ 0 := fun h => hxv.ne' (congrArg Subtype.val h :)
      have hn := hnA₂ x hx0
      have hmx : Γ₂ x ∈ F ↔ Γ₂ x ∈ F₂ := by
        refine ⟨?_, fun h => .inl (.inr ⟨h, hn⟩)⟩
        rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨y, hy, hyx⟩)
        · exact absurd ⟨h₁.subset h, H₂.range_eq.le (mem_range_self x)⟩ hn
        · exact h
        · exact absurd (hA ▸ ⟨y, hfree hy, hyx⟩) hn
      rw [hdown, hmx, H₂.mem_iff]
      refine and_congr ?_ ⟨fun hP i z hz he => ?_, fun hP i z hz he => ?_⟩
      · show (‖(x.1 : E2)‖ = 1 ∨ x.2 = 0 ∨ x.2 = 1) ↔ _
        simp only [stackDown, hx0, false_or, neg_inj, Subtype.ext_iff, Icc.coe_one]
        refine or_congr_right ⟨Or.inl, fun h => h.resolve_right fun h' => by linarith⟩
      · obtain ⟨(a | a) | s, b⟩ := i
        · have := congrArg (fun p : StackedCylinder => (p.2 : ℝ)) he
          simp only [D, stackUp, stackDown] at this
          linarith [hinl₁ a b z]
        · exact hP _ z hz (injective_stackDown he)
        · simp only [D] at he
          have hneg : (χ z : ℝ × ℝ).2 < 0 := (hsgn (s, b) _).2.1 (by rw [← he]; exact ht)
          rw [hseam₂ _ _ hneg.le] at he
          refine hP _ _ ?_ (injective_stackDown he)
          obtain ⟨hu, ht1, -⟩ := (hχlt z).1 hz
          refine (mem_closedBall_zero_iff.1 (ω₂ s (downR (χ z))).2).lt_of_ne fun h1 => ?_
          rcases (H₂.square_rim s _).2 h1 with h | h | h | h
          · exact hu.1.ne' h
          · exact hu.2.ne h
          · rw [hdownR _ hneg.le] at h; linarith
          · rw [hdownR _ hneg.le] at h; linarith
      · obtain ⟨a | s, b⟩ := i
        · exact hP (.inl (.inr a), b) z hz (by rw [he])
        · obtain ⟨b', w, h1, -, hw1, hw2⟩ := hlift₂ s b z
          refine hP (.inr s, b') w ((hχlt w).2 ?_) (by rw [he, h1])
          have hr := fun h => hz.ne (((ω₂ s).apply_symm_apply z ▸
            H₂.square_rim s ((ω₂ s).symm z)).1 h)
          obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ((ω₂ s).symm z).2
          rw [hw1, hw2]
          refine ⟨⟨a1.lt_of_ne' fun h => hr (.inl h), a2.lt_of_ne fun h => hr (.inr (.inl h))⟩,
            ?_, ?_⟩
          · linarith [b2.lt_of_ne fun h => hr (.inr (.inr (.inr h)))]
          · linarith [b1.lt_of_ne' fun h => hr (.inr (.inr (.inl h)))]
    · obtain ⟨x, rfl⟩ := exists_stackUp ht.ge
      obtain ⟨x, t⟩ := x
      obtain rfl : t = 0 := Subtype.ext ht
      rw [hup, H₁.apply_bottom]
      have hκA : κ x ∈ U₁ ∩ U₂ := hA ▸ mem_image_of_mem κ x.2
      have hfr : κ x ∈ F ↔ (x : E2) ∈ freeRim e := by
        refine ⟨?_, fun h => .inr (mem_image_of_mem κ h)⟩
        rintro ((⟨-, h⟩ | ⟨-, h⟩) | ⟨y, hy, hyx⟩)
        · exact absurd hκA h
        · exact absurd hκA h
        rcases hκ.eq_or_of_apply_eq x.2 (hfree hy) hyx.symm with h | ⟨s, b, u, hu, hx, hy'⟩
        · exact h ▸ hy
        refine ⟨hx ▸ hκ.mapsTo_edge _ hu, fun hm => hy.2 ?_⟩
        obtain ⟨q, v, hv, hq⟩ := mem_iUnion.1 hm
        obtain ⟨-, rfl⟩ := hκ.edge_injective (Ioo_subset_Icc_self hv) hu (hq.trans hx)
        exact mem_iUnion.2 ⟨_, v, hv, hy'.symm⟩
      rw [hfr]
      constructor
      · refine fun ⟨hx1, hx2⟩ => ⟨.inl (mem_sphere_zero_iff_norm.1 hx1), fun i z hz he => hx2 ?_⟩
        have hv := congrArg (fun p : StackedCylinder => (p.2 : ℝ)) he
        obtain ⟨(a | a) | s, b⟩ := i <;> simp only [D] at he hv
        · simp [stackUp] at hv; linarith [hinl₁ a b z]
        · simp [stackUp, stackDown] at hv; exact absurd hv (H₂.inl_pos a b z)
        · have hs := hsgn (s, b) (χ z)
          rw [← he] at hs
          have hr : (χ z : ℝ × ℝ).2 = 0 := le_antisymm
            (not_lt.1 fun h => by simpa [stackUp] using hs.1.2 h)
            (not_lt.1 fun h => by simpa [stackUp] using hs.2.2 h)
          obtain ⟨y, hy, hy1, -⟩ := hbot (s, b) _ hr
          rw [hseam₁ _ _ hr.ge, hy1] at he
          obtain rfl : x = y := (congrArg Prod.fst (injective_stackUp he) :)
          exact mem_iUnion.2 ⟨(s, b), _, ((hχlt z).1 hz).1, hy.symm⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨mem_sphere_zero_iff_norm.2 (hx1.resolve_right (by simp [stackUp])), fun hm => ?_⟩
        obtain ⟨q, u, hu, hq⟩ := mem_iUnion.1 hm
        set r : R := ⟨(u, 0), Ioo_subset_Icc_self hu, by simp⟩
        obtain ⟨y, hy, hy1, -⟩ := hbot q r rfl
        obtain rfl : x = y := Subtype.ext (hq.symm.trans hy.symm)
        refine hx2 (.inr q.1, q.2) (χ.symm r) ((hχlt _).2 ?_) ?_
        · rw [χ.apply_symm_apply]; exact ⟨hu, by norm_num⟩
        · simp only [D, χ.apply_symm_apply]
          rw [hseam₁ _ _ le_rfl, hy1]
    · obtain ⟨x, rfl⟩ := exists_stackUp ht.le
      have hxv : (0 : ℝ) < x.2 := ht
      have hx0 : x.2 ≠ 0 := fun h => hxv.ne' (congrArg Subtype.val h :)
      have hn := hnA₁ x hx0
      have hmx : Γ₁ x ∈ F ↔ Γ₁ x ∈ F₁ := by
        refine ⟨?_, fun h => .inl (.inl ⟨h, hn⟩)⟩
        rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨y, hy, hyx⟩)
        · exact h
        · exact absurd ⟨H₁.range_eq.le (mem_range_self x), h₂.subset h⟩ hn
        · exact absurd (hA ▸ ⟨y, hfree hy, hyx⟩) hn
      rw [hup, hmx, H₁.mem_iff]
      refine and_congr ?_ ⟨fun hP i z hz he => ?_, fun hP i z hz he => ?_⟩
      · show (‖(x.1 : E2)‖ = 1 ∨ x.2 = 0 ∨ x.2 = 1) ↔ _
        simp only [stackUp, hx0, false_or, Subtype.ext_iff, Icc.coe_one]
        refine or_congr_right ⟨Or.inr, fun h => h.resolve_left fun h' => by linarith⟩
      · obtain ⟨(a | a) | s, b⟩ := i
        · exact hP _ z hz (injective_stackUp he)
        · have := congrArg (fun p : StackedCylinder => (p.2 : ℝ)) he
          simp only [D, stackUp, stackDown] at this
          linarith [hinl₂ a b z]
        · simp only [D] at he
          have hpos : 0 < (χ z : ℝ × ℝ).2 := (hsgn (s, b) _).1.1 (by rw [← he]; exact ht)
          rw [hseam₁ _ _ hpos.le] at he
          refine hP _ _ ?_ (injective_stackUp he)
          obtain ⟨hu, -, ht1⟩ := (hχlt z).1 hz
          refine (mem_closedBall_zero_iff.1 (ω₁ s (upR (χ z))).2).lt_of_ne fun h1 => ?_
          rcases (H₁.square_rim s _).2 h1 with h | h | h | h
          · exact hu.1.ne' h
          · exact hu.2.ne h
          · rw [hupR _ hpos.le] at h; linarith
          · rw [hupR _ hpos.le] at h; linarith
      · obtain ⟨a | s, b⟩ := i
        · exact hP (.inl (.inl a), b) z hz (by rw [he])
        · obtain ⟨b', w, h1, -, hw1, hw2⟩ := hlift₁ s b z
          refine hP (.inr s, b') w ((hχlt w).2 ?_) (by rw [he, h1])
          have hr := fun h => hz.ne (((ω₁ s).apply_symm_apply z ▸
            H₁.square_rim s ((ω₁ s).symm z)).1 h)
          obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ((ω₁ s).symm z).2
          rw [hw1, hw2]
          refine ⟨⟨a1.lt_of_ne' fun h => hr (.inl h), a2.lt_of_ne fun h => hr (.inr (.inl h))⟩,
            ?_, b2.lt_of_ne fun h => hr (.inr (.inr (.inr h)))⟩
          linarith [b1.lt_of_ne' fun h => hr (.inr (.inr (.inl h)))]
  -- the rims
  have hbad : ∀ (s : J) b u, u ∈ Icc (0 : ℝ) 1 → (u = 0 ∨ u = 1) →
      κ (e (s, b) u) ∉ κ '' (e (s, true) '' Ioo 0 1) := by
    rintro s b u hu hu' ⟨_, ⟨v, hv, rfl⟩, h⟩
    have hv' := Ioo_subset_Icc_self hv
    have huv : v = u := by
      rcases hκ.eq_or_of_apply_eq (hin _ _ hv') (hin _ _ hu) h with h' | ⟨s', c, w, hw, h1, h2⟩
      · exact (hκ.edge_injective hv' hu h').2
      · exact (hκ.edge_injective hv' hw h1).2.trans (hκ.edge_injective hu hw h2).2.symm
    rcases hu' with rfl | rfl <;> simp [huv] at hv
  have hgood : ∀ (s : J) b u, u ∈ Ioo (0 : ℝ) 1 →
      κ (e (s, b) u) ∈ κ '' (e (s, true) '' Ioo 0 1) := by
    intro s b u hu
    refine ⟨_, mem_image_of_mem _ hu, ?_⟩
    cases b
    · exact hκ.apply_edge s u (Ioo_subset_Icc_self hu)
    · rfl
  have hrim : ∀ p, Γ '' (D p '' {z | ‖(z : E2)‖ = 1}) =
      Sum.elim (Sum.elim (fun a => c₁ (.inl a)) fun a => c₂ (.inl a))
        (fun s => (c₁ (.inr s) ∪ c₂ (.inr s)) \ κ '' (e (s, true) '' Ioo 0 1)) p.1 := by
    rintro ⟨(a | a) | s, b⟩
    · simp only [Sum.elim_inl]
      rw [← H₁.rim_eq (.inl a, b), image_image, image_image]
      exact image_congr fun z _ => hup _
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← H₂.rim_eq (.inl a, b), image_image, image_image]
      exact image_congr fun z _ => hdown _
    simp only [Sum.elim_inr]
    ext v
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [D]
      have hzb := (hχ z).2 hz
      rcases le_total 0 (χ z : ℝ × ℝ).2 with hr | hr
      · rw [hseam₁ _ _ hr, hup]
        have hsq : ‖(ω₁ s (upR (χ z)) : E2)‖ = 1 := (H₁.square_rim s _).1 (by
          rw [hupR _ hr]
          rcases hzb with h | h | h | h
          exacts [.inl h, .inr (.inl h), absurd h (by linarith), .inr (.inr (.inr h))])
        refine ⟨.inl ((H₁.rim_eq (.inr s, β₁ (s, b))).le ⟨_, ⟨_, hsq, rfl⟩, rfl⟩), fun hm => ?_⟩
        by_cases h0 : (χ z : ℝ × ℝ).2 = 0
        · obtain ⟨x, hx, hx1, -⟩ := hbot (s, b) _ h0
          rw [hx1, H₁.apply_bottom, hx] at hm
          refine hbad s b _ (χ z).2.1 ?_ hm
          rcases hzb with h | h | h | h
          exacts [.inl h, .inr h, absurd h (by linarith), absurd h (by linarith)]
        · obtain ⟨_, ⟨w, hw, rfl⟩, hwv⟩ := hm
          have := (H₁.mem_image_iff _).1 ⟨_, hin _ _ (Ioo_subset_Icc_self hw), hwv⟩
          exact h0 ((hA₁0 (s, b) _ hr).1 (congrArg Subtype.val this :))
      · rw [hseam₂ _ _ hr, hdown]
        have hsq : ‖(ω₂ s (downR (χ z)) : E2)‖ = 1 := (H₂.square_rim s _).1 (by
          rw [hdownR _ hr]
          rcases hzb with h | h | h | h
          exacts [.inl h, .inr (.inl h), .inr (.inr (.inr (by linarith))), absurd h (by linarith)])
        refine ⟨.inr ((H₂.rim_eq (.inr s, β₂ (s, b))).le ⟨_, ⟨_, hsq, rfl⟩, rfl⟩), fun hm => ?_⟩
        by_cases h0 : (χ z : ℝ × ℝ).2 = 0
        · obtain ⟨x, hx, -, hx1⟩ := hbot (s, b) _ h0
          rw [hx1, H₂.apply_bottom, hx] at hm
          refine hbad s b _ (χ z).2.1 ?_ hm
          rcases hzb with h | h | h | h
          exacts [.inl h, .inr h, absurd h (by linarith), absurd h (by linarith)]
        · obtain ⟨_, ⟨w, hw, rfl⟩, hwv⟩ := hm
          have := (H₂.mem_image_iff _).1 ⟨_, hin _ _ (Ioo_subset_Icc_self hw), hwv⟩
          exact h0 ((hA₂0 (s, b) _ hr).1 (congrArg Subtype.val this :))
    · rintro ⟨hv | hv, hm⟩
      · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := (H₁.rim_eq (.inr s, β₁ (s, b))).ge hv
        obtain ⟨q, rfl⟩ := (ω₁ s).surjective z
        set r : R := ⟨(q : ℝ × ℝ), q.2.1, by linarith [q.2.2.1], q.2.2.2⟩
        have hu : upR r = q := Subtype.ext (Prod.ext rfl (hupR r q.2.2.1))
        refine ⟨_, ⟨χ.symm r, (hχ _).1 ?_, rfl⟩, ?_⟩
        · rw [χ.apply_symm_apply]
          rcases (H₁.square_rim s q).2 hz with h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · by_contra hne
            simp only [not_or] at hne
            obtain ⟨x, hx, hx1, -⟩ := hbot (s, b) r h
            simp only [A₁, hu] at hx1
            rw [hx1, H₁.apply_bottom, hx] at hm
            exact hm (hgood s b _ ⟨q.2.1.1.lt_of_ne' hne.1, q.2.1.2.lt_of_ne hne.2.1⟩)
          · exact .inr (.inr (.inr h))
        · simp only [D, χ.apply_symm_apply]
          rw [hseam₁ _ _ q.2.2.1, hup]
          simp only [A₁, hu]
      · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := (H₂.rim_eq (.inr s, β₂ (s, b))).ge hv
        obtain ⟨q, rfl⟩ := (ω₂ s).surjective z
        set r : R := ⟨((q : ℝ × ℝ).1, -(q : ℝ × ℝ).2), q.2.1, by linarith [q.2.2.2],
          by linarith [q.2.2.1]⟩
        have hu : downR r = q := Subtype.ext (Prod.ext rfl
          ((hdownR r (neg_nonpos.2 q.2.2.1)).trans (neg_neg _)))
        refine ⟨_, ⟨χ.symm r, (hχ _).1 ?_, rfl⟩, ?_⟩
        · rw [χ.apply_symm_apply]
          rcases (H₂.square_rim s q).2 hz with h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · by_contra hne
            simp only [not_or] at hne
            obtain ⟨x, hx, -, hx1⟩ := hbot (s, b) r (show -(q : ℝ × ℝ).2 = 0 by rw [h, neg_zero])
            simp only [A₂, hu] at hx1
            rw [hx1, H₂.apply_bottom, hx] at hm
            exact hm (hgood s b _ ⟨q.2.1.1.lt_of_ne' hne.1, q.2.1.2.lt_of_ne hne.2.1⟩)
          · exact .inr (.inr (.inl (show -(q : ℝ × ℝ).2 = -1 by rw [h])))
        · simp only [D, χ.apply_symm_apply]
          rw [hseam₂ _ _ (neg_nonpos.2 q.2.2.1), hdown]
          simp only [A₂, hu]
  have hrange : range Γ = U₁ ∪ U₂ := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      rcases le_total 0 (p.2 : ℝ) with hp | hp
      · obtain ⟨x, rfl⟩ := exists_stackUp hp
        exact .inl (hup x ▸ H₁.range_eq.le (mem_range_self x))
      · obtain ⟨x, rfl⟩ := exists_stackDown hp
        exact .inr (hdown x ▸ H₂.range_eq.le (mem_range_self x))
    · intro v hv
      obtain ⟨x, rfl⟩ := H₁.range_eq.ge hv
      exact ⟨_, hup x⟩
    · intro v hv
      obtain ⟨x, rfl⟩ := H₂.range_eq.ge hv
      exact ⟨_, hdown x⟩
  -- into the ball
  obtain ⟨Θ, hΘ⟩ := exists_stackChart
  let G : E3 → X := extend Subtype.val (fun v : closedBall (0 : E3) 1 => Γ (Θ.symm v))
    fun _ => Γ (Θ.symm ⟨0, mem_closedBall_self zero_le_one⟩)
  have hG : ∀ v : closedBall (0 : E3) 1, G v = Γ (Θ.symm v) :=
    Subtype.val_injective.extend_apply _ _
  have hGΘ : ∀ p, G (Θ p) = Γ p := fun p => by rw [hG, Θ.symm_apply_apply]
  let d : ((K₁ ⊕ K₂) ⊕ J) × Bool → E2 → E3 := fun p =>
    extend Subtype.val (fun z : closedBall (0 : E2) 1 => (Θ (D p z) : E3)) 0
  have hd : ∀ p (z : closedBall (0 : E2) 1), d p z = Θ (D p z) := fun p =>
    Subtype.val_injective.extend_apply _ _
  have hsub : ∀ {p : ((K₁ ⊕ K₂) ⊕ J) × Bool} {z : E2} (hz : z ∈ closedBall (0 : E2) 1),
      d p z = Θ (D p ⟨z, hz⟩) := fun {p z} hz => hd p ⟨z, hz⟩
  have hfront : ∀ p z, ‖(Θ (D p z) : E3)‖ = 1 := by
    intro p z
    rw [hΘ]
    obtain ⟨(a | a) | s, b⟩ := p
    · rcases H₁.disc_mem (.inl a, b) z with h | h | h
      exacts [.inl h, absurd h (H₁.inl_pos a b z),
        .inr (.inr (show ((P₁ (.inl a, b) z).2 : ℝ) = 1 by rw [h]; rfl))]
    · rcases H₂.disc_mem (.inl a, b) z with h | h | h
      exacts [.inl h, absurd h (H₂.inl_pos a b z),
        .inr (.inl (show -((P₂ (.inl a, b) z).2 : ℝ) = -1 by rw [h]; rfl))]
    · simp only [D]
      rcases le_total 0 (χ z : ℝ × ℝ).2 with hr | hr
      · rw [hseam₁ _ _ hr]
        rcases H₁.disc_mem (.inr s, β₁ (s, b)) (ω₁ s (upR (χ z))) with h | h | h
        · exact .inl h
        · obtain ⟨x, hx, hx1, -⟩ := hbot (s, b) (χ z) ((hA₁0 (s, b) _ hr).1
            (congrArg Subtype.val h :))
          refine .inl ?_
          rw [hx1]
          show ‖(x : E2)‖ = 1
          rw [hx]
          exact mem_sphere_zero_iff_norm.1 (hκ.mapsTo_edge _ (χ z).2.1)
        · exact .inr (.inr (show ((A₁ (s, b) (χ z)).2 : ℝ) = 1 by simp only [A₁]; rw [h]; rfl))
      · rw [hseam₂ _ _ hr]
        rcases H₂.disc_mem (.inr s, β₂ (s, b)) (ω₂ s (downR (χ z))) with h | h | h
        · exact .inl h
        · obtain ⟨x, hx, -, hx1⟩ := hbot (s, b) (χ z) ((hA₂0 (s, b) _ hr).1
            (congrArg Subtype.val h :))
          refine .inl ?_
          rw [hx1]
          show ‖(x : E2)‖ = 1
          rw [hx]
          exact mem_sphere_zero_iff_norm.1 (hκ.mapsTo_edge _ (χ z).2.1)
        · exact .inr (.inl (show -((A₂ (s, b) (χ z)).2 : ℝ) = -1 by simp only [A₂]; rw [h]; rfl))
  refine ⟨G, d,
    { subset := ?_
      continuousOn_map := ?_
      image_eq := ?_
      continuousOn_disc := fun p => ?_
      mapsTo_disc := fun p z hz => ?_
      disc_injective := fun {p q z w} hz hw h => ?_
      apply_disc := fun i z hz => ?_
      eq_or_of_apply_eq := fun {x y} hx hy h => ?_
      mem_iff := fun {x} hx => ?_
      rim_eq := fun p => ?_ }⟩
  · refine union_subset (union_subset ?_ ?_) ?_
    · exact fun v hv => .inl (h₁.subset hv.1)
    · exact fun v hv => .inr (h₂.subset hv.1)
    · rintro _ ⟨x, hx, rfl⟩
      exact .inl (hA.le (mem_image_of_mem κ (hfree hx))).1
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hΓc.comp Θ.symm.continuous).congr fun v => (hG v).symm
  · rw [← hrange]
    ext v
    exact ⟨fun ⟨x, hx, hxv⟩ => ⟨_, (hG ⟨x, hx⟩).symm.trans hxv⟩,
      fun ⟨p, hp⟩ => ⟨_, (Θ p).2, (hGΘ p).trans hp⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (Θ.continuous.comp (hDc p))).congr fun z => (hd p z).symm
  · rw [hsub hz]
    exact mem_sphere_zero_iff_norm.2 (hfront p _)
  · rw [hsub hz, hsub hw] at h
    obtain ⟨h1, h2⟩ := hDi p q _ _ (Θ.injective (Subtype.ext h))
    exact ⟨h1, congrArg Subtype.val h2⟩
  · rw [hsub hz, hsub hz, hGΘ, hGΘ]
    exact hDa i false _
  · rw [hG ⟨x, hx⟩, hG ⟨y, hy⟩] at h
    rcases heq _ _ h with h' | ⟨i, b, z, h1, h2⟩
    · exact .inl (congrArg Subtype.val (Θ.symm.injective h'))
    · refine .inr ⟨i, b, z, z.2, ?_, ?_⟩
      · rw [hd, ← h1, Θ.apply_symm_apply]
      · rw [hd, ← h2, Θ.apply_symm_apply]
  · obtain ⟨p, hp⟩ := Θ.surjective ⟨x, hx⟩
    have hpx : (Θ p : E3) = x := congrArg Subtype.val hp
    rw [← hpx, hGΘ, hmem, mem_sphere_zero_iff_norm, hΘ]
    refine and_congr_right fun _ => ⟨fun hP i => ?_, fun hP i z hz he => ?_⟩
    · rintro ⟨z, hz, hzp⟩
      rw [hsub (ball_subset_closedBall hz)] at hzp
      exact hP i ⟨z, ball_subset_closedBall hz⟩ (mem_ball_zero_iff.1 hz)
        (Θ.injective (Subtype.ext hzp)).symm
    · exact hP i ⟨z, mem_ball_zero_iff.2 hz, by rw [hd, he]⟩
  · rw [← hrim p, image_image, image_image]
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, ?_⟩
      show Γ _ = G (d p z)
      rw [hsub (sphere_subset_closedBall hz), hGΘ]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, mem_sphere_zero_iff_norm.2 hz, ?_⟩
      show G (d p z) = _
      rw [hd, hGΘ]

end BorderedFloer.Gluing
