/-
The flip of a circle in the category of cobordisms modulo the local relations.
-/
import Canon.Lemmas.BarNatan.Surf
import Canon.Lemmas.BarNatan.CapComp
import Canon.Lemmas.BarNatan.Cob3Relations

/-!
# The flip of a circle

For a loop `l` of a smoothing without boundary points, `BarNatan.flipLoop O l` is the product
cobordism minus the cobordism with a disk below on `l` and a punctured torus above on `l`.  It
acts on the circle as Khovanov's involution `v₊ ↦ v₊`, `v₋ ↦ -v₋`.

This file gives the formulas for the composites of a cobordism with a flip, the neck relation
that follows from `4Tu`, and the commutation of flips.
-/

open CategoryTheory Finset

namespace BarNatan

namespace Cobordism

variable {O O' : Smoothing 0} {L : Type} [DecidableEq L]

/-- The labelling in which the port `x` has a label of its own. -/
def cutAt (f : O.Loop ⊕ O'.Loop → L) (x : O.Loop ⊕ O'.Loop) (y : O.Loop ⊕ O'.Loop) : Option L :=
  if y = x then none else some (f y)

/-- The genera after cutting off a port: `a` on the new component, and `b` more on the
component `q` that loses the port. -/
def cutGenus (γ : L → ℕ) (q : L) (a b : ℕ) : Option L → ℕ :=
  fun c => c.elim a fun c => γ c + if c = q then b else 0

/-- The component that is closed up when the port `x` is cut off from a component of its own. -/
def cutClosed (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (x : O.Loop ⊕ O'.Loop) (b : ℕ) :
    Multiset ℕ :=
  if ∀ y, f y = f x → y = x then {γ (f x) + b} else 0

/-- A labelled cobordism with the port `x` cut off: it bounds a surface of genus `a` of its own
and the component it was on gains the genus `b`. -/
def cut (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ) (x : O.Loop ⊕ O'.Loop)
    (a b : ℕ) : Cobordism O O' :=
  surf (cutAt f x) (cutGenus γ (f x) a b) (cl + cutClosed f γ x b)

/-- The piece that is cut off has the first genus. -/
@[simp] theorem cutGenus_none (γ : L → ℕ) (q : L) (a b : ℕ) : cutGenus γ q a b none = a := rfl

/-- The other components keep their genera, up to the handles of the one that is cut. -/
@[simp] theorem cutGenus_some (γ : L → ℕ) (q c : L) (a b : ℕ) :
    cutGenus γ q a b (some c) = γ c + if c = q then b else 0 := rfl

/-- The labels of the cobordism with a disk below and a punctured torus above on the loop `l`. -/
def flipLabel (O : Smoothing 0) (l : O.Loop) : O.Loop ⊕ O.Loop → O.Loop ⊕ Unit :=
  Sum.elim Sum.inl fun y => if y = l then Sum.inr () else Sum.inl y

/-- The cobordism with a disk below and a punctured torus above on the loop `l`, and cylinders
on the other loops. -/
def flipCut (O : Smoothing 0) (l : O.Loop) : Cobordism O O :=
  surf (flipLabel O l) (Sum.elim (fun _ => 0) fun _ => 1) 0

/-- Every label of `flipCut` is in use. -/
theorem image_flipLabel (O : Smoothing 0) (l : O.Loop) :
    univ.image (flipLabel O l) = (univ : Finset (O.Loop ⊕ Unit)) := by
  refine eq_univ_of_forall ?_
  rintro (y | u)
  · exact mem_image.2 ⟨Sum.inl y, mem_univ _, rfl⟩
  · exact mem_image.2 ⟨Sum.inr l, mem_univ _, if_pos rfl⟩

/-- **A flip cobordism below a cobordism** cuts a bottom loop off by a disk. -/
theorem flipCut_comp_surf (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    (l : O.Loop) : (flipCut O l).comp (surf f γ cl) = cut f γ cl (Sum.inl l) 0 1 := by
  unfold flipCut cut
  let μ : O.Loop ⊕ Unit → Option L :=
    Sum.elim (fun a => cutAt f (Sum.inl l) (Sum.inl a)) fun _ => some (f (Sum.inl l))
  have hμ : ∀ y, μ (flipLabel O l (Sum.inr y)) = some (f (Sum.inl y)) := by
    intro y
    by_cases h : y = l
    · simp [μ, flipLabel, h]
    · simp [μ, flipLabel, cutAt, h]
  have hlab : compLabel (flipLabel O l) f μ some = cutAt f (Sum.inl l) := by
    funext x
    rcases x with x | x
    · rfl
    · simp [cutAt]
  rw [surf_comp (μ := μ) (ν := some) (cutGenus γ (f (Sum.inl l)) 0 1) hμ ?_ ?_ ?_, hlab]
  · congr 1
    rw [zero_add]
    congr 1
    unfold cutClosed
    simp only [hμ]
    split_ifs with h
    · have : ((univ.image fun y => some (f (Sum.inl y))).filter
          fun q => ∀ x, cutAt f (Sum.inl l) x ≠ q) = {some (f (Sum.inl l))} := by
        ext q
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨y, rfl⟩, hy⟩
          by_contra hne
          exact hy (Sum.inl y) (if_neg fun hyl => hne (by rw [hyl]))
        · rintro rfl
          refine ⟨⟨l, rfl⟩, fun x hx => ?_⟩
          simp only [cutAt] at hx
          split_ifs at hx with hx'
          exact hx' (h x (Option.some.inj hx))
      rw [this]
      simp
    · have : ((univ.image fun y => some (f (Sum.inl y))).filter
          fun q => ∀ x, cutAt f (Sum.inl l) x ≠ q) = ∅ := by
        refine filter_eq_empty_iff.2 fun q hq hall => ?_
        obtain ⟨y, -, rfl⟩ := mem_image.1 hq
        push Not at h
        obtain ⟨z, hz, hzl⟩ := h
        by_cases hyl : y = l
        · exact hall z (by simp [cutAt, hzl, hz, hyl])
        · exact hall (Sum.inl y) (by simp [cutAt, hyl])
      rw [this]
      simp
  · rintro (x | x)
    · by_cases h : x = l
      · subst h
        refine Or.inr ⟨?_, fun u' hu => ?_⟩
        · rintro (y | y) hy
          · simp only [μ, flipLabel, cutAt, Sum.elim_inl, if_pos] at hy
            split_ifs at hy with hy'
            simpa [flipLabel] using hy'
          · rw [hμ] at hy
            simp [μ, flipLabel, cutAt] at hy
        · simp [μ, flipLabel, cutAt] at hu
      · exact Or.inl ⟨x, by simp [flipLabel, h]⟩
    · exact Or.inl ⟨x, rfl⟩
  · intro u u' h
    exact glue_upPort _ _ (show f u = f u' from Option.some.inj h)
  · intro q hq
    simp only [hμ, image_flipLabel, sum_filter, Fintype.sum_sum_type, Fintype.sum_unique]
    rcases q with _ | a
    · rw [show (univ.filter fun y : O.Loop => some (f (Sum.inl y)) = (none : Option L)) = ∅
        from filter_eq_empty_iff.2 fun y _ => by simp]
      simp [μ, cutAt]
    · have ha : a ∈ univ.image f := by
        rcases hq with ⟨u, hu⟩ | ⟨u, hu⟩
        · rcases u with u | u
          · simp only [μ, flipLabel, Sum.elim_inl, cutAt] at hu
            split_ifs at hu
            exact mem_image.2 ⟨Sum.inl u, mem_univ _, Option.some.inj hu⟩
          · rw [hμ] at hu
            exact mem_image.2 ⟨Sum.inl u, mem_univ _, Option.some.inj hu⟩
        · exact mem_image.2 ⟨u, mem_univ _, Option.some.inj hu⟩
      simp only [Option.some.injEq, sum_ite_eq', ha, if_true]
      have hc : ∀ y : O.Loop, (μ (Sum.inl y) = some a) ↔ (y ≠ l ∧ f (Sum.inl y) = a) := by
        intro y
        by_cases h : y = l <;> simp [μ, cutAt, h]
      simp only [hc]
      simp only [μ, Sum.elim_inr, Option.some.injEq, cutGenus_some, Sum.elim_inl,
        Nat.cast_zero, sub_zero, Nat.cast_one, sub_self, ite_self, add_zero]
      rw [← sum_filter, sum_const, nsmul_one]
      have hsplit : (univ.filter fun y => f (Sum.inl y) = a).card =
          (univ.filter fun y => y ≠ l ∧ f (Sum.inl y) = a).card +
            if a = f (Sum.inl l) then 1 else 0 := by
        by_cases h : f (Sum.inl l) = a
        · rw [if_pos h.symm, ← card_erase_add_one (mem_filter.2 ⟨mem_univ l, h⟩)]
          congr 2
          ext y
          simp
        · rw [if_neg (Ne.symm h), add_zero]
          congr 1
          ext y
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun hy => ⟨fun hyl => h (hyl ▸ hy), hy⟩, And.right⟩
      rw [hsplit]
      split_ifs <;> push_cast <;> ring

/-- **A flip cobordism atop a cobordism** cuts a top loop off by a punctured torus. -/
theorem surf_comp_flipCut (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    (l : O'.Loop) : (surf f γ cl).comp (flipCut O' l) = cut f γ cl (Sum.inr l) 1 0 := by
  unfold flipCut cut
  let ν : O'.Loop ⊕ Unit → Option L := Sum.elim (fun a => some (f (Sum.inr a))) fun _ => none
  have hlab : compLabel f (flipLabel O' l) some ν = cutAt f (Sum.inr l) := by
    funext x
    rcases x with x | x
    · simp [cutAt]
    · by_cases h : x = l <;> simp [ν, flipLabel, cutAt, h]
  rw [surf_comp (μ := some) (ν := ν) (cutGenus γ (f (Sum.inr l)) 1 0) (fun y => rfl) ?_ ?_ ?_,
    hlab]
  · congr 1
    rw [add_zero]
    congr 1
    unfold cutClosed
    split_ifs with h
    · have : ((univ.image fun y => some (f (Sum.inr y))).filter
          fun q => ∀ x, cutAt f (Sum.inr l) x ≠ q) = {some (f (Sum.inr l))} := by
        ext q
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨y, rfl⟩, hy⟩
          by_contra hne
          exact hy (Sum.inr y) (if_neg fun hyl => hne (by rw [hyl]))
        · rintro rfl
          refine ⟨⟨l, rfl⟩, fun x hx => ?_⟩
          simp only [cutAt] at hx
          split_ifs at hx with hx'
          exact hx' (h x (Option.some.inj hx))
      rw [this]
      simp
    · have : ((univ.image fun y => some (f (Sum.inr y))).filter
          fun q => ∀ x, cutAt f (Sum.inr l) x ≠ q) = ∅ := by
        refine filter_eq_empty_iff.2 fun q hq hall => ?_
        obtain ⟨y, -, rfl⟩ := mem_image.1 hq
        push Not at h
        obtain ⟨z, hz, hzl⟩ := h
        by_cases hyl : y = l
        · exact hall z (by simp [cutAt, hzl, hz, hyl])
        · exact hall (Sum.inr y) (by simp [cutAt, hyl])
      rw [this]
      simp
  · intro u
    by_cases h : ∃ y, f (Sum.inr y) = f u
    · exact Or.inl h
    · refine Or.inr ⟨fun u' hu => Option.some.inj hu, fun u' hu => ?_⟩
      rcases hn : flipLabel O' l u' with a | b
      · rw [hn] at hu
        exact h ⟨a, Option.some.inj hu⟩
      · rw [hn] at hu
        simp [ν] at hu
  · intro u u' h
    rcases hu : flipLabel O' l u with a | b <;> rcases hu' : flipLabel O' l u' with a' | b' <;>
      simp only [hu, hu', ν, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Option.some.injEq] at h
    · refine ((surf f γ cl).glue _).trans
        (glue_upPort _ _ (q := Sum.inr (Sum.inl a))
          (show flipLabel O' l u = flipLabel O' l (Sum.inl a) from hu))
        (((surf f γ cl).glue _).trans ?_ (glue_upPort _ _ (p := Sum.inr (Sum.inl a'))
          (show flipLabel O' l (Sum.inl a') = flipLabel O' l u' from hu'.symm)))
      exact glue_lowPort _ _ (p := Sum.inr (Sum.inr a)) (q := Sum.inr (Sum.inr a')) h
    · exact glue_upPort _ _ (show flipLabel O' l u = flipLabel O' l u' by rw [hu, hu'])
  · intro q hq
    simp only [image_flipLabel, sum_filter, Fintype.sum_sum_type, Fintype.sum_unique]
    rcases q with _ | a
    · rw [show (univ.filter fun y : O'.Loop => some (f (Sum.inr y)) = (none : Option L)) = ∅
        from filter_eq_empty_iff.2 fun y _ => by simp]
      simp [ν]
    · have ha : a ∈ univ.image f := by
        rcases hq with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact mem_image.2 ⟨u, mem_univ _, Option.some.inj hu⟩
        · rcases hn : flipLabel O' l u with b | b
          · rw [hn] at hu
            exact mem_image.2 ⟨Sum.inr b, mem_univ _, Option.some.inj hu⟩
          · rw [hn] at hu
            simp [ν] at hu
      simp only [Option.some.injEq, sum_ite_eq', ha, if_true, ν, Sum.elim_inl, Sum.elim_inr,
        cutGenus_some, Nat.cast_zero, sub_zero, Nat.cast_one, sub_self, reduceCtorEq, ite_self,
        add_zero]
      rw [← sum_filter, sum_const, nsmul_one]
      ring

/-- The labels of a cap cobordism: a cylinder on every loop of `O`, and a surface for every
value of `lab`. -/
def capSurfLabel (O : Smoothing 0) {n : ℕ} {J : Type} (lab : Fin n → J) :
    O.Loop ⊕ (O.addLoops n).Loop → O.Loop ⊕ J :=
  Sum.elim Sum.inl fun m => Sum.map id lab (O.splitLoop m)

/-- The cap cobordism in which the further loops with one value of `lab` bound one surface of
genus `0`. -/
def capSurf (O : Smoothing 0) {n : ℕ} {J : Type} [DecidableEq J] (lab : Fin n → J) :
    Cobordism O (O.addLoops n) :=
  surf (capSurfLabel O lab) (fun _ => 0) 0

/-- **A cap cobordism below a cobordism.** -/
theorem capSurf_comp_surf {n : ℕ} {J : Type} [DecidableEq J] [Fintype J] (lab : Fin n → J)
    (hlab : Function.Surjective lab) {M : Type} [DecidableEq M]
    (F : (O.addLoops n).Loop ⊕ O'.Loop → M) (Γ : M → ℕ) (cl : Multiset ℕ)
    (ν : M → L) (ρ : J → L) (δ : L → ℕ)
    (h1 : ∀ j, ρ (lab j) = ν (F (Sum.inl (O.newLoop j))))
    (hup : ∀ u u', ν (F u) = ν (F u') → F u = F u' ∨ ∃ j j', lab j = lab j' ∧
      F (Sum.inl (O.newLoop j)) = F u ∧ F (Sum.inl (O.newLoop j')) = F u')
    (hδ : ∀ u, 1 - (δ (ν (F u)) : ℤ) =
      ∑ b ∈ (univ.image F).filter (fun b => ν b = ν (F u)), (1 - (Γ b : ℤ)) +
        (univ.filter fun a => ρ a = ν (F u)).card -
        (univ.filter fun j => ρ (lab j) = ν (F u)).card) :
    (capSurf O lab).comp (surf F Γ cl) =
      surf (Sum.elim (fun x => ν (F (Sum.inl (O.oldLoop n x)))) fun x => ν (F (Sum.inr x))) δ
        (cl + ((univ.image fun j => ρ (lab j)).filter fun q =>
          (∀ x, ν (F (Sum.inl (O.oldLoop n x))) ≠ q) ∧ ∀ x, ν (F (Sum.inr x)) ≠ q).val.map δ) := by
  unfold capSurf
  let μ : O.Loop ⊕ J → L := Sum.elim (fun x => ν (F (Sum.inl (O.oldLoop n x)))) ρ
  have hμ : ∀ m, μ (capSurfLabel O lab (Sum.inr m)) = ν (F (Sum.inl m)) := by
    intro m
    rcases O.addLoops_cases m with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · rfl
    · exact h1 j
  have hlab' : compLabel (capSurfLabel O lab) F μ ν =
      Sum.elim (fun x => ν (F (Sum.inl (O.oldLoop n x)))) fun x => ν (F (Sum.inr x)) := by
    funext x
    rcases x with x | x <;> rfl
  have himg : univ.image (capSurfLabel O lab) = (univ : Finset (O.Loop ⊕ J)) := by
    refine eq_univ_of_forall ?_
    rintro (x | a)
    · exact mem_image.2 ⟨Sum.inl x, mem_univ _, rfl⟩
    · obtain ⟨j, rfl⟩ := hlab a
      exact mem_image.2 ⟨Sum.inr (O.newLoop j), mem_univ _, rfl⟩
  rw [surf_comp (μ := μ) (ν := ν) δ hμ ?_ ?_ ?_, hlab']
  · congr 1
    rw [zero_add]
    congr 2
    apply congrArg Finset.val
    ext q
    simp only [mem_filter, mem_image, mem_univ, true_and, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨m, hm⟩, hq⟩
      rcases O.addLoops_cases m with ⟨x, rfl⟩ | ⟨j, rfl⟩
      · exact absurd hm (hq.1 x)
      · exact ⟨⟨j, hm⟩, hq⟩
    · rintro ⟨⟨j, hm⟩, hq⟩
      exact ⟨⟨O.newLoop j, hm⟩, hq⟩
  · rintro (x | m)
    · exact Or.inl ⟨O.oldLoop n x, rfl⟩
    · exact Or.inl ⟨m, rfl⟩
  · intro u u' h
    rcases hup u u' h with e | ⟨j, j', hj, hu, hu'⟩
    · exact glue_upPort _ _ (show F u = F u' from e)
    · refine (Cobordism.glue _ _).trans (glue_upPort _ _ (q := Sum.inr (Sum.inl (O.newLoop j)))
        (show F u = F (Sum.inl (O.newLoop j)) from hu.symm)) ((Cobordism.glue _ _).trans ?_
        (glue_upPort _ _ (p := Sum.inr (Sum.inl (O.newLoop j')))
          (show F (Sum.inl (O.newLoop j')) = F u' from hu')))
      exact glue_lowPort _ _ (p := Sum.inr (Sum.inr (O.newLoop j)))
        (q := Sum.inr (Sum.inr (O.newLoop j')))
        (congrArg (Sum.inr (α := O.Loop)) hj)
  · intro q hq
    have hq' : ∃ u, ν (F u) = q := by
      rcases hq with ⟨u, hu⟩ | hu
      · rcases u with x | m
        · exact ⟨Sum.inl (O.oldLoop n x), hu⟩
        · exact ⟨Sum.inl m, (hμ m).symm.trans hu⟩
      · exact hu
    obtain ⟨u, rfl⟩ := hq'
    rw [hδ u, himg]
    have hsum : ∑ a ∈ (univ : Finset (O.Loop ⊕ J)).filter (fun a => μ a = ν (F u)),
        (1 - ((0 : ℕ) : ℤ)) = (univ.filter fun x => μ (Sum.inl x) = ν (F u)).card +
          (univ.filter fun a => ρ a = ν (F u)).card := by
      rw [sum_filter, Fintype.sum_sum_type]
      simp only [μ, Sum.elim_inl, Sum.elim_inr, Nat.cast_zero, sub_zero, sum_boole]
      congr! 4
    rw [hsum]
    have hc : (univ.filter fun m => μ (capSurfLabel O lab (Sum.inr m)) = ν (F u)).card =
        (univ.filter fun x => μ (Sum.inl x) = ν (F u)).card +
          (univ.filter fun j => ρ (lab j) = ν (F u)).card := by
      rw [Smoothing.card_filter_addLoops]
      congr! 4
    rw [hc]
    push_cast
    ring

/-- The tube of the `4Tu` relation as a labelled cobordism. -/
theorem tube_eq_capSurf (O : Smoothing 0) {a b : Fin 4} (h : a ≠ b) :
    Cobordism.tube O a b = capSurf O
      fun j => if hj : j = b then (⟨a, h⟩ : {j : Fin 4 // j ≠ b}) else ⟨j, hj⟩ := by
  set lab : Fin 4 → {j : Fin 4 // j ≠ b} :=
    fun j => if hj : j = b then ⟨a, h⟩ else ⟨j, hj⟩
  refine ext' ?_ ?_ rfl
  · intro x y
    have key : ∀ p, tubeLabel O a b p =
        Sum.inr (Sum.map id Subtype.val (loopLabel (capSurfLabel O lab) p)) := by
      rintro (i | x | m)
      · exact i.elim0
      · rfl
      · rcases O.addLoops_cases m with ⟨x, rfl⟩ | ⟨j, rfl⟩
        · rfl
        · change Sum.inr (Sum.inr (if j = b then a else j)) = _
          by_cases hj : j = b <;>
            simp [loopLabel, capSurfLabel, lab, hj, Sum.map]
    change tubeLabel O a b x = tubeLabel O a b y ↔ _
    rw [key, key, Sum.inr.injEq]
    exact (Function.Injective.sumMap Function.injective_id Subtype.val_injective).eq_iff
  · intro x
    rfl

end Cobordism

end BarNatan
