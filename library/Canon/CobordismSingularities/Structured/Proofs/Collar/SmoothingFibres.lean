import Canon.CobordismSingularities.Structured.Proofs.Collar.SmoothingWalls
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction

/-!
# The offsets of the walls of a smoothing

Along a simplex of parameters the offsets of the walls of a smoothing, unfolded in the radial
coordinates and read in the coordinates of the link, are the doubles of the moved strata at one
time of the slab of a link.  So they form a fibrewise submanifold that is closed and bounded, and
the moved vectors are tangent to it.

## Main results

* `CobordismSingularities.Collar.mem_offsetFibres_smoothWalls_iff`: the offsets are the doubles.
* `CobordismSingularities.Collar.fibres_smoothWalls`: the clause on the offsets.
-/

open Set Canon.Bordism
open HigherBord (extendZero ExtSimplex shiftInf PBordSimplex Total boxFamily verticalSpace
  bundleSet isFibrewiseSubmanifold_of_submersion span_tangentConeAt_eq_verticalSpace stdToExt
  continuous_stdToExt extendZero_injective)
open CobordismSingularities.Structured.Excision (Walls)
open CobordismSingularities.Excision (fold fold_eq_self mem_range_linkBody
  isFibrewiseSubmanifold_affineSlice)
open CobordismSingularities.StrataSmoothing (padTo padTo_apply extendZero_padTo_of_le padTo_padTo
  slabTime IsSlabTime isSlabTime_slabTime_add span_tangentConeAt_image)

noncomputable section

namespace CobordismSingularities.Collar

open StructuredSingularityDatum

variable {n k l : ℕ}

/-- A coordinate that a fibre does not use is a slot of a bordism. -/
theorem exists_bodySlot_of_notMem_range {q : ℕ} (hq : q ∉ range (linkCoord k k)) :
    ∃ c, bodySlot k c = q := by
  have hqk : k ≤ q := not_lt.1 fun h ↦ hq ⟨q, linkCoord_self_of_lt h⟩
  have hd : 2 ^ (k + 1) ∣ q - k + 1 := by
    by_contra hd
    obtain ⟨b, hb⟩ := mem_range_linkBody.2 hd
    exact hq ⟨k + b, by
      rw [linkCoord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hb]; omega⟩
  obtain ⟨a, ha⟩ := hd
  rcases a with _ | a
  · omega
  · exact ⟨a, by simp only [bodySlot]; omega⟩

/-- The link coordinates of a fibre are not below their index. -/
theorem le_linkCoord_self (p : ℕ) : p ≤ linkCoord k k p := by
  rcases lt_or_ge p k with h | h
  · exact (linkCoord_self_of_lt h).ge
  · rw [linkCoord_of_le h]
    have : p - k ≤ linkBody k (p - k) := by
      unfold linkBody
      split_ifs with hd
      · obtain ⟨a, ha⟩ := hd
        rcases a with _ | a
        · simp at ha
        · rw [ha, Nat.mul_div_cancel_left _ (by positivity)]
          have : 2 ^ k * (a + 1) ≤ 2 ^ k * (2 * (a + 1) - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      · exact le_rfl
    omega

/-- A sequence at the coordinates of a fibre, read back. -/
theorem linkEmb_self_read {r : ℕ} {v : ℕ → ℝ} (hv : ∀ q, r ≤ q → v q = 0)
    (hb : ∀ c, v (bodySlot k c) = 0) :
    linkEmb k k (extendZero r fun p : Fin r ↦ v (linkCoord k k p)) = v := by
  funext q
  by_cases hq : q ∈ range (linkCoord k k)
  · obtain ⟨p, rfl⟩ := hq
    rw [linkEmb_apply_linkCoord le_rfl]
    unfold extendZero
    split_ifs with hp
    · rfl
    · exact (hv _ ((not_lt.1 hp).trans (le_linkCoord_self p))).symm
  · obtain ⟨c, rfl⟩ := exists_bodySlot_of_notMem_range hq
    rw [linkEmb_eq_zero (fun p hp ↦ hq ⟨p, hp⟩), hb]

/-- Folding the radial coordinates commutes with the coordinates of a fibre. -/
theorem linkEmb_self_fold {c : ℕ} (hc : c ≤ k) (v : ℕ → ℝ) :
    linkEmb k k (fold c v) = fold c (linkEmb k k v) := by
  funext q
  by_cases hq : q < k
  · have e : ∀ u : ℕ → ℝ, linkEmb k k u q = u q := fun u ↦ by
      conv_lhs => rw [← linkCoord_self_of_lt hq]
      exact linkEmb_apply_linkCoord le_rfl u q
    rw [e]
    simp only [fold, e]
  · have hq' : ¬q < c := fun h ↦ hq (h.trans_le hc)
    rw [show fold c (linkEmb k k v) q = linkEmb k k v q from if_neg hq']
    by_cases hr : q ∈ range (linkCoord k k)
    · obtain ⟨p, rfl⟩ := hr
      rw [linkEmb_apply_linkCoord le_rfl, linkEmb_apply_linkCoord le_rfl]
      refine if_neg fun hp ↦ hq ?_
      rw [linkCoord_self_of_lt (hp.trans_le hc)]
      exact hp.trans_le hc
    · rw [linkEmb_eq_zero (fun p hp ↦ hr ⟨p, hp⟩), linkEmb_eq_zero (fun p hp ↦ hr ⟨p, hp⟩)]

/-- The coordinates of a fibre in those of the new datum. -/
theorem linkEmb_succ_self (v : ℕ → ℝ) : linkEmb (k + 1) k v = shiftInf 0 (linkEmb k k v) :=
  linkEmb_succ le_rfl v

variable {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l}

/-- A time of the slab of a link is one of the box of a link over every parameter. -/
theorem mem_box_of_isSlabTime {t : Fin n → ℝ}
    (ht : IsSlabTime (Fin.last k) t) (s : ExtSimplex l) :
    ((t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily (linkIntervalsOver n k l) :=
  ht.1 _

include X in
/-- **The offsets of the walls of a smoothing** are the doubles of the moved strata. -/
theorem mem_offsetFibres_smoothWalls_iff (hS : X.IsSmoothing β S) (j : Fin (k + 1)) {r : ℕ}
    {τ : PBordSimplex r (n - (j : ℕ)) n (fun d ↦ (morphismIndex n k d).len) l}
    {F : cornerBundle τ.M (k - (j : ℕ)) → (X.below.bundle j).Total}
    (hsym : IsWallSymmetric τ.M (k - (j : ℕ)))
    (hG : X.smoothedCylinder β S j =
      Set.range fun q ↦ ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q))
    {t : Fin n → ℝ} (ht : IsSlabTime (Fin.last k) t) {T : Type} (c : T → ExtSimplex l)
    (q : (Fin r → ℝ) × T) :
    q ∈ offsetFibres k (fun a ↦ smoothWalls (n := n) S (c a)) j r ↔
      ∃ y : Fin r → ℝ, extendZero r y = linkEmb k k (extendZero r q.1) ∧
        ((y, t, c q.2) : Total r n l) ∈ τ.M := by
  have hjk : k - (j : ℕ) ≤ k := Nat.sub_le _ _
  constructor
  · rintro ⟨e, h, -, p, hp, ho⟩
    obtain ⟨z, hz, hz₁, -, hzs⟩ := exists_mem_smoothedCylinder hS hp
    have hz' := smoothedCylinder_time hz (t := t) (hzs ▸ mem_box_of_isSlabTime ht _)
      fun d hd ↦ ht.2 d hd
    rw [hG] at hz'
    obtain ⟨w, hw⟩ := hz'
    have hy₀ : extendZero r w.1.1.1 = p.1 :=
      (congrArg (fun z ↦ z.1.1.1) hw :).trans hz₁
    have hw₂ : w.1.1.2 = (t, c q.2) := Prod.ext (congrArg (fun z ↦ z.1.1.2.1) hw :)
      ((congrArg (fun z ↦ z.1.1.2.2) hw :).trans hzs)
    have hp₁ : p.1 = fold (k - (j : ℕ)) (linkEmb k k (extendZero r q.1)) := by
      have e₁ : linkEmb (k + 1) k (fold (k - (j : ℕ)) (extendZero r q.1)) = shiftInf 0 p.1 :=
        congrArg Prod.fst ho
      rw [linkEmb_succ_self, linkEmb_self_fold hjk] at e₁
      exact (funext fun i ↦ congrFun e₁ (i + 1) :).symm
    have hvan : ∀ i, r ≤ i → linkEmb k k (extendZero r q.1) i = 0 := fun i hi ↦ by
      have h0 : p.1 i = 0 := by rw [← hy₀]; exact dif_neg (not_lt.2 hi)
      rw [hp₁] at h0
      simp only [fold] at h0
      split_ifs at h0
      · exact abs_eq_zero.1 h0
      · exact h0
    refine ⟨fun i ↦ linkEmb k k (extendZero r q.1) i, extendZero_restrict hvan, ?_⟩
    refine (hsym.mem_abs_iff _).1 ?_
    convert w.2.1.1 using 1
    refine Prod.ext (funext fun i ↦ ?_) hw₂.symm
    have h₁ := congrFun (hy₀.trans hp₁) (i : ℕ)
    simp only [fold, extendZero, dif_pos i.isLt] at h₁
    exact h₁.symm
  · rintro ⟨y, hy, hmem⟩
    have habs := (hsym.mem_abs_iff _).2 hmem
    let y₀ : Fin r → ℝ := fun i ↦ if (i : ℕ) < k - (j : ℕ) then |y i| else y i
    have hpos : ∀ i : Fin r, (i : ℕ) < k - (j : ℕ) → 0 ≤ y₀ i := fun i hi ↦
      (abs_nonneg _).trans_eq (if_pos hi).symm
    let w : cornerBundle τ.M (k - (j : ℕ)) :=
      ⟨((y₀, t, c q.2), 0), ⟨habs, Submodule.zero_mem _⟩, hpos⟩
    obtain ⟨-, -, e, he, -⟩ := (hG ▸ ⟨w, rfl⟩ :
      ((w.1.1.toInf, (extendZero r w.1.2.1, w.1.2.2)), F w) ∈ X.smoothedCylinder β S j)
    obtain ⟨pt, L, hL⟩ := exists_linearMap_smoothing hS j (c q.2) e.1
    obtain ⟨p, hp⟩ := (exists_mem_smoothing_iff hS j (c q.2) (e.1, 0)).2
      ((Extend.isRegularLink_of_isLinkFibre (i := Fin.last k) X.length_le
        (X.isLink (Fin.last k)) j).zero_mem
          ((exists_mem_smoothing_iff hS j (c q.2) e).1 ⟨_, he⟩))
    refine ⟨e.1, j.isLt, fun d _ ↦ rfl, p, hp, ?_⟩
    have h₁ : p.1 = extendZero r y₀ :=
      (congrArg Prod.fst (hL _ _ hp)).trans (congrArg Prod.fst (hL e.2 _ he)).symm
    have h₂ : p.2 = 0 := by rw [hL _ _ hp, map_zero]
    show (linkEmb (k + 1) k (fold (k - (j : ℕ)) (extendZero r q.1)), (0 : ℕ → ℝ)) = _
    rw [h₁, h₂, linkEmb_succ_self, linkEmb_self_fold hjk, ← hy]
    refine Prod.ext (congrArg (shiftInf 0) (funext fun i ↦ ?_))
      (funext fun i ↦ by cases i <;> rfl)
    simp only [fold, extendZero, y₀]
    split_ifs <;> simp

include X in
/-- **The offsets of the walls of a smoothing form a family.**  Along the simplex they are a
closed bounded fibrewise submanifold in finitely many coordinates, with the moved vectors as
tangent vectors. -/
theorem fibres_smoothWalls (hS : X.IsSmoothing β S) (j : Fin (k + 1)) :
    ∃ r : ℕ,
      (∀ s : Canon.TopologicalSimplex l, ∀ x ∈ smoothWalls (n := n) S (stdToExt s) j, ∀ p, r ≤ p →
        x.2.1 (linkCoord (k + 1) k p) = 0 ∧ x.2.2 (linkCoord (k + 1) k p) = 0) ∧
      IsFibrewiseSubmanifold (k - j)
        (offsetFibres k (fun s ↦ smoothWalls (n := n) S (stdToExt (l := l) s)) j r) ∧
      IsClosed (offsetFibres k (fun s ↦ smoothWalls (n := n) S (stdToExt (l := l) s)) j r) ∧
      Bornology.IsBounded (Prod.fst ''
        offsetFibres k (fun s ↦ smoothWalls (n := n) S (stdToExt (l := l) s)) j r) ∧
      ∀ (s : Canon.TopologicalSimplex l) e U x V,
        ((e, U), (linkEmb (k + 1) k (extendZero r x), V)) ∈ smoothWalls (n := n) S (stdToExt s) j →
          (fun q : Fin r ↦ linkBack k V q) ∈ Submodule.span ℝ (tangentConeAt ℝ
            {y | (y, s) ∈ offsetFibres k (fun s ↦ smoothWalls (n := n) S (stdToExt (l := l) s)) j r}
            x) := by
  have hkn : k + 1 ≤ n := X.length_le
  obtain ⟨r, τ, F, hI, hsym, hhalf, htr, hzero, hvert, -, -, hG⟩ := hS.exists_double j
  have ht₀ : IsSlabTime (n := n) (Fin.last k) (slabTime (Fin.last k)) := by
    simpa using isSlabTime_slabTime_add (n := n) (Fin.last k) (δ := 0) (by norm_num)
      fun _ _ ↦ rfl
  have hmove : ∀ {s : ExtSimplex l} {e p : PointVector}, ((s, e), p) ∈ S j →
      ∃ (y u : Fin r → ℝ) (d : Fin n → ℝ), extendZero r y = p.1 ∧ extendZero r u = p.2 ∧
        (∀ i : Fin r, (i : ℕ) < k - (j : ℕ) → 0 ≤ y i) ∧
        (∀ i : Fin n, (i : ℕ) < k → d i = 0) ∧
        ((y, slabTime (Fin.last k), s) : Total r n l) ∈ τ.M ∧
        (u, d) ∈ verticalSpace τ.M (y, slabTime (Fin.last k), s) := by
    intro s e p hp
    obtain ⟨z, hz, hz₁, hz₂, hzs⟩ := exists_mem_smoothedCylinder hS hp
    have hz' := smoothedCylinder_time hz (t := slabTime (Fin.last k))
      (hzs ▸ mem_box_of_isSlabTime ht₀ _) fun d hd ↦ ht₀.2 d hd
    have hd0 := fun d hd ↦ smoothedCylinder_time_eq_zero hz' (d := d) hd
    rw [hG] at hz'
    obtain ⟨w, hw⟩ := hz'
    have hx : w.1.1 = (w.1.1.1, slabTime (Fin.last k), s) :=
      Prod.ext rfl (Prod.ext (congrArg (fun z ↦ z.1.1.2.1) hw :)
        ((congrArg (fun z ↦ z.1.1.2.2) hw :).trans hzs))
    exact ⟨w.1.1.1, w.1.2.1, w.1.2.2, (congrArg (fun z ↦ z.1.1.1) hw :).trans hz₁,
      (congrArg (fun z ↦ z.1.2.1) hw :).trans hz₂, w.2.2,
      fun i hi ↦ (congrArg (fun z ↦ z.1.2.2 i) hw :).trans (hd0 i hi),
      hx ▸ w.2.1.1, hx ▸ w.2.1.2⟩
  refine ⟨r, fun s x hx p hp ↦ ?_, ?_⟩
  · obtain ⟨_, -, q, hq, ho⟩ := hx
    obtain ⟨y, u, d, hy, hu, -, -, -, -⟩ := hmove hq
    have hz : ∀ v : Fin r → ℝ, shiftInf 0 (extendZero r v) (linkCoord (k + 1) k p) = 0 :=
      fun v ↦ by
        rw [linkCoord_succ le_rfl]
        exact dif_neg (not_lt.2 (hp.trans (le_linkCoord_self p)))
    rw [ho]
    exact ⟨hy ▸ hz y, hu ▸ hz u⟩
  -- the room for the moved coordinates of a fibre
  set R : ℕ := max r ((Finset.range r).sup fun p ↦ linkCoord k k p + 1) with hR
  have hlt : ∀ p < r, linkCoord k k p < R := fun p hp ↦
    (Nat.lt_of_succ_le (Finset.le_sup (f := fun p ↦ linkCoord k k p + 1)
      (Finset.mem_range.2 hp))).trans_le (le_max_right _ _)
  let place : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x i ↦ linkEmb k k (extendZero r x) i
      map_add' := fun x y ↦ funext fun i ↦ by
        have e : extendZero r (x + y) = extendZero r x + extendZero r y :=
          funext fun p ↦ by by_cases hp : p < r <;> simp [extendZero, hp]
        rw [e, linkEmb_add le_rfl]
        rfl
      map_smul' := fun a x ↦ funext fun i ↦ by
        show linkEmb k k (extendZero r (a • x)) i = a * linkEmb k k (extendZero r x) i
        by_cases hi : (i : ℕ) ∈ range (linkCoord k k)
        · obtain ⟨p, hp⟩ := hi
          rw [← hp, linkEmb_apply_linkCoord le_rfl, linkEmb_apply_linkCoord le_rfl]
          by_cases hp' : p < r <;> simp [extendZero, hp']
        · simp [linkEmb_eq_zero (fun p hp ↦ hi ⟨p, hp⟩)] }
  let read : (Fin R → ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi fun p ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R ↦ ℝ) ⟨linkCoord k k p, hlt p p.isLt⟩
  have hread : ∀ x, read (place x) = x := fun x ↦ funext fun p ↦ by
    show linkEmb k k (extendZero r x) (linkCoord k k p) = x p
    rw [linkEmb_apply_linkCoord le_rfl]
    exact dif_pos p.isLt
  have hplace : ∀ x, extendZero R (place x) = linkEmb k k (extendZero r x) := fun x ↦
    extendZero_restrict (v := linkEmb k k (extendZero r x)) fun i hi ↦ by
      by_cases hi' : i ∈ range (linkCoord k k)
      · obtain ⟨p, rfl⟩ := hi'
        rw [linkEmb_apply_linkCoord le_rfl]
        exact dif_neg fun hp ↦ absurd (hlt p hp) (not_lt.2 hi)
      · exact linkEmb_eq_zero (fun p hp ↦ hi' ⟨p, hp⟩) _
  have hrR : r ≤ R := le_max_left _ _
  have heq : ∀ (y : Fin r → ℝ) (x : Fin r → ℝ),
      padTo r R y = place x ↔ extendZero r y = linkEmb k k (extendZero r x) := fun y x ↦ by
    rw [← (extendZero_injective R).eq_iff, extendZero_padTo_of_le hrR, hplace]
  have hplaceRead : ∀ y : Fin r → ℝ, (∀ c, extendZero r y (bodySlot k c) = 0) →
      place (read (padTo r R y)) = padTo r R y := fun y hy ↦ by
    refine ((heq y _).2 (Eq.symm (Eq.trans ?_ (linkEmb_self_read
      (fun i hi ↦ (dif_neg (not_lt.2 hi) : extendZero r y i = 0)) hy)))).symm
    exact congrArg (fun v ↦ linkEmb k k (extendZero r v))
      (funext fun p ↦ padTo_apply y ⟨linkCoord k k p, hlt p p.isLt⟩)
  -- the slab about the time of the slice
  let F₀ := (Fin r → ℝ) × (Fin n → ℝ)
  let a : F₀ := (0, slabTime (Fin.last k))
  obtain ⟨hS₁, hT₁⟩ := isFibrewiseSubmanifold_affineSlice (E := F₀)
    (G := Fin 0 → ℝ) (d' := n - (j : ℕ)) (isFibrewiseSubmanifold_of_submersion τ.submersion) a
    (ContinuousLinearMap.id ℝ F₀) (ContinuousLinearMap.id ℝ F₀) (fun _ ↦ rfl) 0 rfl (fun _ ↦ rfl)
    isOpen_univ (fun q _ _ _ ↦ add_sub_cancel _ _) (fun _ _ _ ↦ mem_univ _)
    (fun _ _ _ w ↦ ⟨0, zero_mem _, Subsingleton.elim _ _⟩) (by simp)
  set S₁ : Set (F₀ × ExtSimplex l) :=
    {q | (a + ContinuousLinearMap.id ℝ F₀ q.1, q.2) ∈ bundleSet τ.M} with hS₁def
  have hmem₁ : ∀ (y : Fin r → ℝ) (δ : Fin n → ℝ) (s : ExtSimplex l), (((y, δ) : F₀), s) ∈ S₁ ↔
      ((y, slabTime (Fin.last k) + δ, s) : Total r n l) ∈ τ.M := fun y δ s ↦ by
    show (0 + y, slabTime (Fin.last k) + δ, s) ∈ τ.M ↔ _
    rw [zero_add]
  let E₂ := (Fin R → ℝ) × (Fin n → ℝ)
  let ι₁ : F₀ →L[ℝ] E₂ := (padTo r R).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))
  let ρ₁ : E₂ →L[ℝ] F₀ := (padTo R r).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))
  have hρ₁ : ∀ e, ρ₁ (ι₁ e) = e := fun e ↦ Prod.ext (padTo_padTo hrR _) rfl
  have hS₂ := hS₁.image_of_retraction ι₁ ρ₁ hρ₁
  set S₂ : Set (E₂ × ExtSimplex l) := Prod.map ι₁ id '' S₁
  have hS₂slice : ∀ s, {y | (y, s) ∈ S₂} = ι₁ '' {y | (y, s) ∈ S₁} := fun s ↦ by
    ext y
    constructor
    · rintro ⟨⟨y', s'⟩, h, he⟩
      obtain ⟨rfl, hs : s' = s⟩ := Prod.mk.inj he
      exact ⟨y', hs ▸ h, rfl⟩
    · rintro ⟨y', h, rfl⟩
      exact ⟨(y', s), h, rfl⟩
  let ι : (Fin r → ℝ) →L[ℝ] E₂ :=
    (ContinuousLinearMap.inl ℝ (Fin R → ℝ) (Fin n → ℝ)).comp place
  let ρ : E₂ →L[ℝ] (Fin r → ℝ) := read.comp (ContinuousLinearMap.fst ℝ _ _)
  let κ : E₂ →L[ℝ] (Fin (n - k) → ℝ) :=
    (ContinuousLinearMap.pi fun m : Fin (n - k) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨k + m, by omega⟩).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hmem₂ : ∀ x s, ((0 : E₂) + ι x, s) ∈ S₂ ↔ ∃ y : Fin r → ℝ,
      extendZero r y = linkEmb k k (extendZero r x) ∧
        ((y, slabTime (Fin.last k), s) : Total r n l) ∈ τ.M := fun x s ↦ by
    rw [zero_add]
    constructor
    · rintro ⟨⟨⟨y, δ⟩, s'⟩, hy, he⟩
      obtain ⟨he₁, rfl : s' = s⟩ := Prod.mk.inj he
      obtain rfl : δ = 0 := congrArg Prod.snd he₁
      rw [hmem₁, add_zero] at hy
      exact ⟨y, (heq y x).1 (congrArg Prod.fst he₁ :), hy⟩
    · rintro ⟨y, hy, hM⟩
      exact ⟨((y, 0), s), (hmem₁ y 0 s).2 (by rwa [add_zero]),
        Prod.ext (Prod.ext ((heq y x).2 hy) rfl) rfl⟩
  have hline : ∀ (y : Fin r → ℝ) (s : ExtSimplex l), ((y, (0 : Fin n → ℝ)), s) ∈ S₁ →
      ∀ δ : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → δ d = 0) →
        ((0, δ) : F₀) ∈ Submodule.span ℝ (tangentConeAt ℝ {z | (z, s) ∈ S₁} (y, 0)) := by
    intro y s hy δ hδ
    rw [hmem₁, add_zero] at hy
    let b : ℝ := (1 / 16) / (1 + ‖δ‖)
    have hb : 0 < b := by positivity
    have hseg : segment ℝ ((y, 0) : F₀) ((y, 0) + b • (0, δ)) ⊆ {z | (z, s) ∈ S₁} := by
      rw [segment_eq_image']
      rintro _ ⟨θ, hθ, rfl⟩
      have he : ((y, 0) : F₀) + θ • (((y, 0) : F₀) + b • (0, δ) - (y, 0)) = (y, θ • b • δ) := by
        rw [add_sub_cancel_left, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, Prod.mk_add_mk,
          add_zero, zero_add]
      show (((y, 0) : F₀) + θ • (((y, 0) : F₀) + b • (0, δ) - (y, 0)), s) ∈ S₁
      rw [he, hmem₁]
      have hsl : IsSlabTime (Fin.last k) (slabTime (Fin.last k) + θ • b • δ) := by
        refine isSlabTime_slabTime_add _ (fun d ↦ ?_) fun d hd ↦ by simp [hδ d hd]
        have h1 : |δ d| ≤ ‖δ‖ := norm_le_pi_norm δ d
        have h2 : b * ‖δ‖ < 1 / 16 := by
          show (1 / 16) / (1 + ‖δ‖) * ‖δ‖ < 1 / 16
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith [norm_nonneg δ]
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_pos hb]
        nlinarith [hθ.2, mul_nonneg hb.le (abs_nonneg (δ d))]
      exact htr _ hy _ (fun i hi ↦ (hsl.2 i hi).trans (ht₀.2 i hi).symm)
        (hI.symm ▸ mem_box_of_isSlabTime hsl s)
    have hv := mem_tangentConeAt_of_segment_subset hseg
    rw [add_sub_cancel_left] at hv
    have := Submodule.smul_mem _ b⁻¹ (Submodule.subset_span (R := ℝ) hv)
    rwa [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at this
  have hUS : ∀ q ∈ S₂, q ∈ (univ : Set (E₂ × ExtSimplex l)) → κ q.1 = 0 →
      0 + ι (ρ (q.1 - 0)) = q.1 := by
    rintro q ⟨⟨⟨y, δ⟩, s⟩, hy, rfl⟩ - hκ
    rw [hmem₁] at hy
    obtain rfl : δ = 0 := by
      funext d
      rcases lt_or_ge (d : ℕ) k with hd | hd
      · simpa [slabTime, hd.ne] using hhalf _ hy d hd
      · have h : δ ⟨k + ((d : ℕ) - k), by omega⟩ = 0 := congrFun hκ ⟨(d : ℕ) - k, by omega⟩
        simpa [Nat.add_sub_cancel' hd] using h
    rw [zero_add, sub_zero]
    exact Prod.ext (hplaceRead y fun c ↦ hzero _ hy c) rfl
  have hspan₂ : ∀ (y : Fin r → ℝ) (s : ExtSimplex l),
      Submodule.span ℝ (tangentConeAt ℝ {z | (z, s) ∈ S₂} (ι₁ (y, 0))) =
        (Submodule.span ℝ (tangentConeAt ℝ {z | (z, s) ∈ S₁} (y, 0))).map ι₁.toLinearMap :=
    fun y s ↦ by rw [hS₂slice, span_tangentConeAt_image ι₁ ρ₁ hρ₁]
  have hι : ∀ (y x : Fin r → ℝ), extendZero r y = linkEmb k k (extendZero r x) →
      (0 : E₂) + ι x = ι₁ (y, 0) := fun y x hy ↦ by
    rw [zero_add]
    exact Prod.ext ((heq y x).2 hy).symm rfl
  have hτT : ∀ x s, ((0 : E₂) + ι x, s) ∈ S₂ → ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {z | (z, s) ∈ S₂} ((0 : E₂) + ι x)), κ v = w := by
    intro x s hx w
    obtain ⟨y, hy, hM⟩ := (hmem₂ x s).1 hx
    let δ : Fin n → ℝ := fun d ↦ if h : k ≤ (d : ℕ) then w ⟨(d : ℕ) - k, by omega⟩ else 0
    refine ⟨ι₁ (0, δ), ?_, funext fun m ↦ ?_⟩
    · rw [hι y x hy, hspan₂]
      exact Submodule.mem_map_of_mem
        (hline y s ((hmem₁ y 0 s).2 (by rwa [add_zero])) δ fun d hd ↦ dif_neg hd.not_ge)
    · show δ ⟨k + m, _⟩ = w m
      simp [δ]
  obtain ⟨hS₃, hT₃⟩ := isFibrewiseSubmanifold_affineSlice (E := Fin r → ℝ)
    (G := Fin (n - k) → ℝ) (d' := k - (j : ℕ)) hS₂ 0 ι ρ (fun x ↦ hread x) κ (map_zero κ)
    (fun x ↦ rfl) isOpen_univ hUS (fun _ _ _ ↦ mem_univ _) hτT
    (by rw [Module.finrank_fin_fun]; omega)
  have hiff : ∀ q : (Fin r → ℝ) × Canon.TopologicalSimplex l,
      q ∈ offsetFibres k (fun s ↦ smoothWalls (n := n) S (stdToExt (l := l) s)) j r ↔
        ((0 : E₂) + ι q.1, stdToExt q.2) ∈ S₂ := fun q ↦ by
    rw [hmem₂, mem_offsetFibres_smoothWalls_iff hS j hsym hG ht₀]
  refine ⟨?_, ?_⟩
  · convert hS₃.preimage (continuous_stdToExt (l := l)) using 1
    exact Set.ext fun q ↦ hiff q
  let C : Set ((Fin n → ℝ) × ExtSimplex l) :=
    (fun s ↦ (slabTime (Fin.last k), stdToExt (l := l) s)) '' univ
  have hC : IsCompact C :=
    isCompact_univ.image (continuous_const.prodMk continuous_stdToExt)
  have hK := (τ.proper C (hI ▸ by
    rintro _ ⟨s, -, rfl⟩
    exact mem_box_of_isSlabTime ht₀ _) hC).image
      (f := fun z : Total r n l ↦ (padTo r R z.1, z.2.2))
      (((padTo r R).continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  set K := (fun z : Total r n l ↦ (padTo r R z.1, z.2.2)) '' (τ.M ∩ Prod.snd ⁻¹' C)
  have hKiff : ∀ q : (Fin r → ℝ) × Canon.TopologicalSimplex l,
      q ∈ offsetFibres k (fun s ↦ smoothWalls (n := n) S (stdToExt (l := l) s)) j r ↔
        (place q.1, stdToExt q.2) ∈ K := fun q ↦ by
    rw [mem_offsetFibres_smoothWalls_iff hS j hsym hG ht₀]
    constructor
    · rintro ⟨y, hy, hM⟩
      exact ⟨_, ⟨hM, q.2, mem_univ _, rfl⟩, Prod.ext ((heq y _).2 hy) rfl⟩
    · rintro ⟨z, ⟨hz, s', -, hs'⟩, he⟩
      obtain ⟨he₁, he₂ : z.2.2 = stdToExt q.2⟩ := Prod.mk.inj he
      refine ⟨z.1, (heq _ _).1 he₁, ?_⟩
      have : z.2 = (slabTime (Fin.last k), stdToExt q.2) :=
        Prod.ext (congrArg Prod.fst hs'.symm :) he₂
      exact this ▸ hz
  refine ⟨?_, ?_, fun s e U x V hw ↦ ?_⟩
  · convert hK.isClosed.preimage ((place.continuous.comp continuous_fst).prodMk
      ((continuous_stdToExt (l := l)).comp continuous_snd)) using 1
    exact Set.ext fun q ↦ hKiff q
  · refine ((hK.image continuous_fst).image read.continuous).isBounded.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, ⟨_, (hKiff q).1 hq, rfl⟩, hread q.1⟩
  · obtain ⟨_, -, p, hp, ho⟩ := hw
    obtain ⟨y, u, d, hy, hu, hpos, hd, hM, hv⟩ := hmove hp
    obtain ⟨ho₁, ho₂⟩ := Prod.mk.inj ho
    have hyx : extendZero r y = linkEmb k k (extendZero r x) := by
      rw [hy]
      rw [linkEmb_succ_self] at ho₁
      exact (funext fun i ↦ congrFun ho₁ (i + 1) :).symm
    have hV : (fun q : Fin r ↦ linkBack k V q) = read (padTo r R u) := funext fun q ↦ by
      show V (linkCoord (k + 1) k q) = padTo r R u ⟨linkCoord k k q, _⟩
      rw [ho₂, linkCoord_succ le_rfl, padTo_apply, hu]
      rfl
    have hset : {z | (z, s) ∈ offsetFibres k (fun s ↦ smoothWalls (n := n) S
        (stdToExt (l := l) s)) j r} = {z | ((0 : E₂) + ι z, stdToExt s) ∈ S₂} :=
      Set.ext fun z ↦ hiff (z, s)
    rw [hV, hset, (hT₃ x _ ((hmem₂ x _).2 ⟨y, hyx, hM⟩)).1, Submodule.mem_comap, hι y x hyx,
      hspan₂, Submodule.mem_map]
    refine ⟨(u, 0), ?_, Prod.ext ?_ rfl⟩
    · have h₀ : (((y, 0) : F₀), stdToExt s) ∈ S₁ := (hmem₁ y 0 _).2 (by rwa [add_zero])
      show (u, 0) ∈ Submodule.span ℝ (tangentConeAt ℝ
        {z | (a + ContinuousLinearMap.id ℝ F₀ z, stdToExt s) ∈ bundleSet τ.M} (y, 0))
      rw [(hT₁ (y, 0) (stdToExt s) h₀).1, Submodule.mem_comap,
        show a + ContinuousLinearMap.id ℝ F₀ (y, 0) = ((y, slabTime (Fin.last k)) : F₀) from
          Prod.ext (zero_add _) (add_zero _),
        span_tangentConeAt_eq_verticalSpace hM (τ.submersion _ hM)]
      have := Submodule.sub_mem _ hv (hvert _ hM hpos d hd)
      rwa [show ((u, d) : F₀) - (0, d) = (u, 0) from Prod.ext (sub_zero _) (sub_self _)] at this
    · refine (hplaceRead u fun c ↦ ?_).symm
      rw [hu]
      exact ((hS.1 j).apply_bodySlot hp c).2

end CobordismSingularities.Collar
