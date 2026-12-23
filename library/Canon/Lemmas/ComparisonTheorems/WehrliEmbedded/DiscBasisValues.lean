/-
The values of dotted cobordisms whose boundary circles are closed by disks.
-/
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisFunctions
import Canon.Lemmas.Links3.Khovanov.DottedEntry

/-!
# Closing the boundary circles of a dotted cobordism by disks

When the boundary circles of a dotted cobordism are closed by disks, some of them with a dot, a
closed surface is left.  For an element `t` of a commutative ring `A`, the field theory of
`A[X]/(X² - t)` gives it a value in `A`.  The value respects the relations of Wehrli's category
`KhovanovB.Wehrli.CobEll k`, and it tells families of disks apart.

The value is computed by the field theory for circles: every port of the cobordism is read as a
circle, and the circles that carry a dot are listed.

## Main definitions and results

* `ComparisonTheorems.WehrliEmbedded.capValue t S C`: the value of `C`, with a dot for each port in `S`.
* `ComparisonTheorems.WehrliEmbedded.isLocal_capValue`: it respects the three relations.
* `ComparisonTheorems.WehrliEmbedded.capValue_disks`: its values on families of disks.
-/

open BarNatan Finset Published3
open BarNatan.Cobordism (oldPort newPort)

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {O O' : Smoothing k}

/-! ### Ports read as circles -/

/-- The dotted cobordism `C` with its ports renamed to circles. -/
def reread {P P' : Smoothing 0} (e : Port P P' ≃ Port O O') (C : DottedCobordism O O') :
    DottedCobordism P P' where
  rel := C.rel.comap e
  decRel := fun x y => C.decRel (e x) (e y)
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun x => C.genus (e x)
  genus_congr := fun _ _ h => C.genus_congr _ _ h
  dots := fun x => C.dots (e x)
  dots_congr := fun _ _ h => C.dots_congr _ _ h
  closed := C.closed

section

variable {P P' : Smoothing 0} (e : Port P P' ≃ Port O O')
  (e' : Port (P.addLoops 2) P' ≃ Port (O.addLoops 2) O')
  (hold : ∀ x, e' (oldPort 2 x) = oldPort 2 (e x))
  (hnew : ∀ j, e' (newPort P P' j) = newPort O O' j) (D : DottedCobordism (O.addLoops 2) O')

include hnew in
/-- A port is on the component of a new loop before the renaming exactly when it is afterwards. -/
theorem onNeck_reread (p : Port (P.addLoops 2) P') :
    (reread e' D).toCobordism.OnNeck p ↔ D.toCobordism.OnNeck (e' p) := by
  change D.rel.r (e' _) (e' p) ∨ D.rel.r (e' _) (e' p) ↔ _
  rw [hnew, hnew]
  rfl

include hold hnew

/-- Renaming the ports commutes with gluing a tube to two new loops. -/
theorem neckOff_reread : (reread e' D).neckOff = reread e D.neckOff := by
  have hon : ∀ x, (reread e' D).toCobordism.OnNeck (oldPort 2 x) ↔
      D.toCobordism.OnNeck (oldPort 2 (e x)) := fun x => by
    rw [onNeck_reread e' hnew, hold]
  have hr : (reread e' D).rel.r (newPort P P' 0) (newPort P P' 1) ↔
      D.rel.r (newPort O O' 0) (newPort O O' 1) := by
    change D.rel.r (e' _) (e' _) ↔ _
    rw [hnew, hnew]
  have hg : (reread e' D).toCobordism.neckGenus = D.toCobordism.neckGenus :=
    congrArg₂ (· + ·) (congrArg D.genus (hnew 0)) (if_congr hr rfl (congrArg D.genus (hnew 1)))
  have hd : (reread e' D).neckDots = D.neckDots :=
    congrArg₂ (· + ·) (congrArg D.dots (hnew 0)) (if_congr hr rfl (congrArg D.dots (hnew 1)))
  refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change D.rel.r (e' _) (e' _) ∨ _ ∧ _ ↔ D.rel.r _ _ ∨ _ ∧ _
    rw [hon, hon, hold, hold]
  · change (if (reread e' D).toCobordism.OnNeck _ then _ else D.genus (e' _)) =
      if D.toCobordism.OnNeck _ then _ else _
    rw [if_congr (hon x) hg rfl, hold]
    rfl
  · change (if (reread e' D).toCobordism.OnNeck _ then _ else D.dots (e' _)) =
      if D.toCobordism.OnNeck _ then _ else _
    rw [if_congr (hon x) hd rfl, hold]
  · change D.closed + (if ∀ x, ¬ (reread e' D).toCobordism.OnNeck _ then _ else 0) =
      D.closed + if ∀ x, ¬ D.toCobordism.OnNeck _ then _ else 0
    have h : (∀ x, ¬ (reread e' D).toCobordism.OnNeck (oldPort 2 x)) ↔
        ∀ x, ¬ D.toCobordism.OnNeck (oldPort 2 x) := by
      rw [← e.forall_congr_right]
      exact forall_congr' fun x => not_congr (hon x)
    rw [if_congr h rfl rfl, hg, hd]

/-- Renaming the ports commutes with capping two new loops off. -/
theorem capOff_reread (d : Fin 2 → ℕ) : (reread e' D).capOff d = reread e (D.capOff d) := by
  have hcls : ∀ p, (reread e' D).toCobordism.cls p =
      (D.toCobordism.cls (e' p)).map e'.symm.toEmbedding := fun p => by
    ext q
    rw [Cobordism.mem_cls, mem_map_equiv, Equiv.symm_symm, Cobordism.mem_cls]
    rfl
  have hmem : ∀ (K : Finset (Port (O.addLoops 2) O')) (j : Fin 2),
      newPort P P' j ∈ K.map e'.symm.toEmbedding ↔ newPort O O' j ∈ K := fun K j => by
    rw [mem_map_equiv, Equiv.symm_symm, hnew]
  refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change D.rel.r (e' _) (e' _) ↔ D.rel.r _ _
    rw [hold, hold]
  · exact congrArg D.genus (hold x)
  · change D.dots (e' _) + ∑ j ∈ univ.filter (fun j => newPort P P' j ∈ _), d j =
      D.dots _ + ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ _), d j
    simp only [hcls, hmem, hold]
  · change D.closed + Multiset.map _ (Finset.val _) = D.closed + Multiset.map _ (Finset.val _)
    congr 1
    have himg : univ.image (reread e' D).toCobordism.cls =
        (univ.image D.toCobordism.cls).map
          ⟨Finset.map e'.symm.toEmbedding, map_injective _⟩ := by
      ext K
      simp only [mem_image, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, hcls,
        exists_exists_eq_and]
      exact e'.exists_congr_left.trans (by simp)
    have hfil : ∀ K : Finset (Port (O.addLoops 2) O'),
        (∀ x, oldPort 2 x ∉ K.map e'.symm.toEmbedding) ↔ ∀ x, oldPort 2 x ∉ K := fun K => by
      simp only [mem_map_equiv, Equiv.symm_symm, hold]
      exact e.forall_congr_left.trans (by simp)
    rw [himg, filter_map, map_val, Multiset.map_map]
    have hgen : ∀ x, (reread e' D).genus (e'.symm x) = D.genus x :=
      fun x => congrArg D.genus (e'.apply_symm_apply x)
    have hdots : ∀ x, (reread e' D).dots (e'.symm x) = D.dots x :=
      fun x => congrArg D.dots (e'.apply_symm_apply x)
    simp only [Function.comp_def, Function.Embedding.coeFn_mk, hfil, hmem, sup_map, hgen, hdots]

end

/-- One circle for each port of a cobordism from `O` to `O'`. -/
def portCircles (O O' : Smoothing k) : Smoothing 0 :=
  ⟨fun q => q, fun q => q.elim0, fun q => q.elim0, fun q => q.elim0, Port O O'⟩

/-- The boundary circles of a surface below the empty smoothing, one for each port. -/
def circlesEquiv (O O' : Smoothing k) :
    Port (portCircles O O') (Smoothing.circles 0) ≃ Port O O' where
  toFun
    | Sum.inl i => i.elim0
    | Sum.inr (Sum.inl x) => x
    | Sum.inr (Sum.inr i) => Fin.elim0 i
  invFun x := Sum.inr (Sum.inl x)
  left_inv x := by
    rcases x with i | x | i
    · exact i.elim0
    · rfl
    · exact Fin.elim0 i
  right_inv _ := rfl

/-- The boundary circles of such a surface with two new loops. -/
def circlesEquivTwo (O O' : Smoothing k) :
    Port ((portCircles O O').addLoops 2) (Smoothing.circles 0) ≃ Port (O.addLoops 2) O' where
  toFun
    | Sum.inl i => i.elim0
    | Sum.inr (Sum.inl m) =>
      Sum.elim (oldPort 2 : Port O O' → _) (newPort O O') ((portCircles O O').splitLoop m)
    | Sum.inr (Sum.inr i) => Fin.elim0 i
  invFun := Cobordism.portExt (fun x => Sum.inr (Sum.inl ((portCircles O O').oldLoop 2 x)))
    fun j => newPort _ _ j
  left_inv x := by
    rcases x with i | m | i
    · exact i.elim0
    · rcases (portCircles O O').addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
      · exact Cobordism.portExt_oldPort _ _ _
      · rfl
    · exact Fin.elim0 i
  right_inv x := by
    rcases Cobordism.exists_oldPort_or_newPort x with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [Cobordism.portExt_oldPort]
      rfl
    · rfl

/-! ### The value -/

variable {A : Type*} [CommRing A] (t : A)

/-- The value in `A`, for the field theory of `A[X]/(X² - t)`, of the closed surface that is left of
the dotted cobordism `C` when its boundary circles are closed by disks, with one dot for each port
in `S` on its component. -/
def capValue (S : Finset (portCircles O O').Loop) (C : DottedCobordism O O') : A :=
  dottedEntry 0 t (reread (circlesEquiv O O') C) S ∅

/-- The value respects the three relations of Wehrli's category. -/
theorem isLocal_capValue (S : Finset (portCircles O O').Loop) : IsLocal (capValue t S) where
  sphere C hC := dottedEntry_eq_zero_of_mem_closed 0 t _ hC _ _
  dot C := by
    refine (dottedEntry_addClosed 0 t (reread (circlesEquiv O O') C) 0 1 _ _).trans ?_
    rw [componentValue_zero_one_zero, one_mul]
    rfl
  neck D := by
    have hold : ∀ x, circlesEquivTwo O O' (oldPort 2 x) = oldPort 2 (circlesEquiv O O' x) := by
      rintro (i | x | i)
      · exact i.elim0
      · rfl
      · exact Fin.elim0 i
    have hnew : ∀ j, circlesEquivTwo O O' (newPort _ _ j) = newPort O O' j := fun _ => rfl
    unfold capValue
    rw [← neckOff_reread _ _ hold hnew, ← capOff_reread _ _ hold hnew,
      ← capOff_reread _ _ hold hnew, ← DottedCobordism.neck_comp, ← DottedCobordism.caps_comp,
      ← DottedCobordism.caps_comp]
    rw [dottedEntry_neck_comp, zero_mul, sub_zero]

/-- The circles of the closed curve made of `O`, `O'` and the vertical lines, as an equivalence
relation on the ports. -/
def circleSetoid (O O' : Smoothing k) : Setoid (Port O O') :=
  ⟨O.OnCircle O', O.onCircle_refl O', O.onCircle_symm O', O.onCircle_trans O'⟩

/-- The components of a family of disks are the circles. -/
theorem rel_iff_of_isDisks {C : DottedCobordism O O'} (hC : C.IsDisks) (x y : Port O O') :
    C.rel.r x y ↔ O.OnCircle O' x y :=
  ⟨(hC.2 x).1.2 y, C.rel_of_onCircle⟩

/-- One port on each circle of which the disk in `C` has no dot. -/
noncomputable def markers (C : DottedCobordism O O') : Finset (Port O O') :=
  univ.filter fun x => C.dots x = 0 ∧ (Quotient.mk (circleSetoid O O') x).out = x

open Classical in
/-- A circle has one of these ports if its disk has no dot, and none otherwise. -/
theorem card_markers (C : DottedCobordism O O') (x : Port O O') :
    #{l ∈ markers C | Quotient.mk (circleSetoid O O') l = Quotient.mk _ x} =
      if C.dots x = 0 then 1 else 0 := by
  let q : Port O O' → Quotient (circleSetoid O O') := Quotient.mk _
  have hdots : ∀ l : Port O O', q l = q x → C.dots l = C.dots x := fun l h =>
    C.dots_congr _ _ (C.rel_of_onCircle (Quotient.exact h))
  have hmem : ∀ l, l ∈ markers C ↔ C.dots l = 0 ∧ (q l).out = l := fun l =>
    mem_filter.trans (and_iff_right (mem_univ l))
  split_ifs with h0
  · refine card_eq_one.2 ⟨(q x).out, ext fun l => ?_⟩
    rw [mem_filter, mem_singleton, hmem]
    constructor
    · rintro ⟨⟨-, hl⟩, h⟩
      exact hl.symm.trans (congrArg Quotient.out h)
    · rintro rfl
      have h : q (q x).out = q x := Quotient.out_eq _
      exact ⟨⟨(hdots _ h).trans h0, congrArg Quotient.out h⟩, h⟩
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun l hl h =>
      h0 ((hdots l h).symm.trans ((hmem l).1 hl).1))

/-- The value of a sphere made of two disks, each with at most one dot, of which the second has a
dot exactly when `b = 0`: it is one if the first has `b` dots, and zero otherwise. -/
theorem componentValue_two_disks {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    componentValue 0 t 0 (a + if b = 0 then 1 else 0) 0 = if a = b then 1 else 0 := by
  have h2 : componentValue 0 t 0 2 0 = 0 := by
    simp [componentValue, KhovanovB.rankTwoCounit, pow_two]
  interval_cases a <;> interval_cases b <;>
    simp [componentValue_zero_zero_zero, componentValue_zero_one_zero, h2]

/-- The value of the sphere with three dots is `t`. -/
theorem componentValue_three : componentValue 0 t 0 3 0 = t := by
  simp [componentValue, KhovanovB.rankTwoCounit, pow_succ]

/-- **The values tell families of disks apart.**  For two families of disks with at most one dot
each, close every boundary circle of the first by a disk with a dot exactly when the disk of the
second has none.  The value is zero unless the two families are equal. -/
theorem capValue_disks {C C' : DottedCobordism O O'} (hC : C.IsDisks) (hC' : C'.IsDisks)
    (n : ℕ) : capValue t (markers C') (C.withClosed (Multiset.replicate n (0, 3))) =
      if C = C' then t ^ n else 0 := by
  classical
  let q : Port O O' → Quotient (circleSetoid O O') := Quotient.mk _
  let f : Port (portCircles O O') (Smoothing.circles 0) → Quotient (circleSetoid O O') :=
    fun x => q (circlesEquiv O O' x)
  have key := dottedEntry_eq_prod_label 0 t
    (reread (circlesEquiv O O') (C.withClosed (Multiset.replicate n (0, 3)))) f (fun _ => 0)
    (Quotient.lift C.dots fun x y h => C.dots_congr x y (C.rel_of_onCircle h))
    (fun x y => (rel_iff_of_isDisks hC _ _).trans
      (@Quotient.eq _ (circleSetoid O O') _ _).symm) (fun x => (hC.2 _).1.1)
    (fun x => rfl) (markers C') ∅
  have himg : univ.image f = univ := eq_univ_of_forall fun c => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact mem_image.2 ⟨Sum.inr (Sum.inl x), mem_univ _, rfl⟩
  have hfac : ∀ x : Port O O', componentValue 0 t 0
      (C.dots x + #{l ∈ markers C' | q l = q x})
      #{l ∈ (∅ : Finset (Smoothing.circles 0).Loop)ᶜ | f (Sum.inr (Sum.inr l)) = q x} =
        if C.dots x = C'.dots x then 1 else 0 := fun x => by
    have h0 : ∀ s : Finset (Smoothing.circles 0).Loop, s.card = 0 := fun s =>
      card_eq_zero.2 (eq_empty_of_forall_notMem fun l => Fin.elim0 l)
    rw [card_markers, h0, componentValue_two_disks t (hC.2 x).2 (hC'.2 x).2]
  refine key.trans ?_
  change _ * (Multiset.map _ (Multiset.replicate n (0, 3))).prod = _
  rw [Multiset.map_replicate, Multiset.prod_replicate, componentValue_three, himg]
  split_ifs with h
  · subst h
    refine (congrArg (· * t ^ n) (prod_eq_one fun c _ => ?_)).trans (one_mul _)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact (hfac x).trans (if_pos rfl)
  · obtain ⟨x, hx⟩ : ∃ x, C.dots x ≠ C'.dots x := by
      by_contra hcon
      refine h ?_
      rw [hC.eq_disks, hC'.eq_disks]
      congr 1
      exact funext fun x => not_not.1 fun hx => hcon ⟨x, hx⟩
    exact (congrArg (· * t ^ n) (prod_eq_zero (mem_univ (q x))
      ((hfac x).trans (if_neg hx)))).trans (zero_mul _)

end ComparisonTheorems.WehrliEmbedded
