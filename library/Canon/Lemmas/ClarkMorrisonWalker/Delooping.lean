/-
Delooping circles in the disoriented cobordism category.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Data.Fintype.Pi

/-!
# Delooping circles

The identity of a smoothing of circles without marks is the sum over the ways of putting one dot on
one of the two discs that cut each of its cylinders, and the discs glue to Kronecker deltas.  So a
circle is isomorphic to two copies of the empty smoothing, shifted by one and minus one: the
delooping, for every ring and every unit `ω`.

## Main definitions and results

* `ClarkMorrisonWalker.Delooping.cutProduct`: cylinders, some of them cut.
* `ClarkMorrisonWalker.DisCob.id_eq_sum_caps_cups`, `DisCob.cups_comp_caps`.
* `ClarkMorrisonWalker.DisCob.deloopIso`: the isomorphism, in formal sums.
* `ClarkMorrisonWalker.DisCob.deloopIso_mem_ofDegree`: it has degree zero after the shifts.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum LocalPicture DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A closed surface all of whose regions are spheres with one dot, no seams on them, is the empty
surface. -/
theorem ofSurface_dottedSpheres
    (M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [IsEmpty M.Seam] (h : ∀ r, M.euler r = 2 ∧ M.dots r = 1) :
    (DisCob.ofSurface M : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 𝟙 _ := by
  suffices key : ∀ (n : ℕ)
      (M : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
      [IsEmpty M.Seam], Nat.card M.Region = n → (∀ r, M.euler r = 2 ∧ M.dots r = 1) →
      (DisCob.ofSurface M : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 𝟙 _ from
    key _ M rfl h
  intro n
  induction n with
  | zero =>
    intro M _ hn _
    have : IsEmpty M.Region :=
      (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
      inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1} × Bool))
    have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Seam :=
      inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1}))
    rw [← DisCob.ofSurface_product]
    refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
    exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun m => isEmptyElim m,
      fun p => isEmptyElim (M.regionOf p), fun r => isEmptyElim r, fun r => isEmptyElim r⟩
  | succ n ih =>
    intro M _ hn h
    obtain ⟨r₀⟩ : Nonempty M.Region := (Nat.card_pos_iff.1 (hn ▸ n.succ_pos)).1
    have hr : ∀ p, M.regionOf p ≠ r₀ := fun p => by
      rcases p with c | c | ⟨z, -⟩
      exacts [c.elim, c.elim, isEmptyElim z]
    have : IsEmpty (M.eraseRegion r₀ hr).Seam := inferInstanceAs (IsEmpty M.Seam)
    have hk : Nat.card {r : M.Region // r ≠ r₀} = n := by
      let _ : Fintype M.Region := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hn ⊢
      simp [Fintype.card_subtype_compl, hn]
    rw [ofSurface_eq_erase_of_dottedSphere M r₀ hr (h r₀).1 (h r₀).2]
    exact ih (M.eraseRegion r₀ hr) hk fun r => h r.1

namespace Delooping

variable {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]

local instance : IsEmpty (EndMark S S) :=
  inferInstanceAs (IsEmpty ((S.Source ⊕ S.Sink) ⊕ (S.Source ⊕ S.Sink)))

/-- The region at a circle or seam side of cylinders of which those marked by `f` are cut. -/
def cutRegionOf (f : S.Circle → Option (ℕ × ℕ)) :
    BoundaryPiece S S PEmpty.{1} → S.Circle ⊕ {c // (f c).isSome}
  | inl c => inl c
  | inr (inl c) => if h : (f c).isSome then inr ⟨c, h⟩ else inl c
  | inr (inr z) => z.1.elim

/-- The cylinder over each circle, or, where `f` is `some (a, b)`, a disc with `a` dots below and
one with `b` dots above. -/
def cutProduct (f : S.Circle → Option (ℕ × ℕ)) : DisorientedSurface S S :=
  ofClosedSeams (cutRegionOf f)
    (Sum.elim (fun c => if (f c).isSome then 1 else 0) fun _ => 1)
    (Sum.elim (fun c => (f c).elim 0 Prod.fst) fun c => (f c.1).elim 0 Prod.snd) fun r => by
    refine ⟨0, ?_⟩
    rcases r with c | ⟨c, hc⟩
    · by_cases hs : (f c).isSome
      · rw [Sum.elim_inl, if_pos hs, Nat.card_eq_one_iff_exists.2 ⟨⟨inl c, rfl⟩, ?_⟩]
        · norm_num
        · rintro ⟨p | p | z, hp⟩
          · exact Subtype.ext (congrArg inl (inl.inj hp))
          · simp only [cutRegionOf] at hp
            split_ifs at hp with hq
            exact absurd (inl.inj hp ▸ hs) hq
          · exact z.1.elim
      · let e : Bool ≃ {p : BoundaryPiece S S PEmpty.{1} // cutRegionOf f p = inl c} :=
          { toFun := fun b => bif b then ⟨inl c, rfl⟩ else ⟨inr (inl c), dif_neg hs⟩
            invFun := fun p => p.1.isLeft
            left_inv := fun b => by cases b <;> rfl
            right_inv := by
              rintro ⟨p | p | z, hp⟩
              · exact Subtype.ext (congrArg inl (inl.inj hp).symm)
              · simp only [cutRegionOf] at hp
                split_ifs at hp with hq
                exact Subtype.ext (congrArg (fun y => inr (inl y)) (inl.inj hp).symm)
              · exact z.1.elim }
        rw [Sum.elim_inl, if_neg hs, ← Nat.card_congr e]
        simp
    · rw [Sum.elim_inr, Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inl c), dif_pos hc⟩, ?_⟩]
      · norm_num
      · rintro ⟨p | p | z, hp⟩
        · exact absurd hp inl_ne_inr
        · simp only [cutRegionOf] at hp
          split_ifs at hp with hq
          exact Subtype.ext (congrArg (fun y => inr (inl y)) (congrArg Subtype.val (inr.inj hp)))
        · exact z.1.elim

/-- With nothing cut it is the product. -/
theorem cutProduct_none :
    (cutProduct fun _ : S.Circle => none).IsHomeomorphic (DisorientedSurface.product S) := by
  let f : S.Circle → Option (ℕ × ℕ) := fun _ => none
  have : IsEmpty {c // (f c).isSome} := ⟨fun c => by simpa [f] using c.2⟩
  have : IsEmpty (cutProduct f).Seam := inferInstanceAs (IsEmpty PEmpty.{1})
  have : IsEmpty (DisorientedSurface.product S).Seam :=
    inferInstanceAs (IsEmpty (S.Source ⊕ S.Sink))
  refine ⟨Equiv.equivOfIsEmpty _ _,
    (Equiv.sumEmpty S.Circle _).trans (Equiv.sumEmpty S.Circle (S.Source × Bool)).symm,
    fun m => isEmptyElim m, ?_, ?_, ?_⟩
  · rintro (c | c | ⟨z, -⟩)
    · rfl
    · show ((Equiv.sumEmpty S.Circle _).trans (Equiv.sumEmpty S.Circle (S.Source × Bool)).symm)
        (cutRegionOf f (inr (inl c))) = inl c
      rw [cutRegionOf, dif_neg (by simp [f])]
      rfl
    · exact z.elim
  · rintro (c | c)
    · rfl
    · exact isEmptyElim c
  · rintro (c | c)
    · rfl
    · exact isEmptyElim c

/-- One more cylinder cut. -/
theorem ofSurface_cutProduct_step (f : S.Circle → Option (ℕ × ℕ)) (a : S.Circle)
    (ha : f a = none) :
    (DisCob.ofSurface (cutProduct f) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of S) =
      DisCob.ofSurface (cutProduct (Function.update f a (some (1, 0)))) +
        DisCob.ofSurface (cutProduct (Function.update f a (some (0, 1)))) := by
  let f' : S.Circle → Option (ℕ × ℕ) := Function.update f a (some (0, 0))
  let _ : Fintype S.Circle := Fintype.ofFinite _
  have hiso : ∀ (v : ℕ × ℕ) c,
      (Function.update f a (some v) c).isSome ↔ c = a ∨ (f c).isSome := fun v c => by
    by_cases h : c = a
    · subst h; simp
    · simp [h]
  have hmem : ∀ c, (f' c).isSome ↔ c = a ∨ (f c).isSome := hiso (0, 0)
  let _ : Fintype (cutProduct f').Region :=
    (inferInstance : Fintype (S.Circle ⊕ {c // (f' c).isSome}))
  let A : (cutProduct f').Region := inl a
  let B : (cutProduct f').Region := inr ⟨a, (hmem a).2 (.inl rfl)⟩
  let κ : (cutProduct f').Region → (cutProduct f).Region :=
    Sum.elim inl fun c => if h : (f c.1).isSome then inr ⟨c.1, h⟩ else inl c.1
  let κ' : (cutProduct f).Region → (cutProduct f').Region :=
    Sum.elim inl fun c => inr ⟨c.1, (hmem _).2 (.inr c.2)⟩
  have hκκ' : ∀ r, κ (κ' r) = r := by
    rintro (c | ⟨c, hc⟩)
    exacts [rfl, dif_pos hc]
  have hκA : κ A = inl a := rfl
  have hκB : κ B = inl a := dif_neg (by simp [ha])
  have hfib : ∀ x, κ' (κ x) = x ∨ ((x = A ∨ x = B) ∧ (κ' (κ x) = A ∨ κ' (κ x) = B)) := by
    rintro (c | ⟨c, hc⟩)
    · exact .inl rfl
    · by_cases h : (f c).isSome
      · exact .inl (congrArg κ'
          (show κ (inr ⟨c, hc⟩) = inr ⟨c, h⟩ from dif_pos h))
      · obtain rfl : c = a := ((hmem c).1 hc).resolve_right h
        exact .inr ⟨.inr rfl, .inl (congrArg κ' hκB)⟩
  have hκr : ∀ x r, x ≠ B → (κ x = r ↔ x = κ' r) := by
    intro x r hx
    refine ⟨fun e => ?_, fun e => (congrArg κ e).trans (hκκ' r)⟩
    rcases hfib x with h | ⟨h | h, h'⟩
    · rw [← h, e]
    · rw [← e, h, hκA]
      rfl
    · exact absurd h hx
  have hsum : ∀ {α : Type} [AddCommMonoid α] (g : (cutProduct f').Region → α)
      (r : (cutProduct f).Region),
      (∑ x, if κ x = r then g x else 0) = g (κ' r) + if inl a = r then g B else 0 := by
    intro α _ g r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B), hκB, add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [Finset.sum_eq_single (κ' r)]
    · rw [if_pos (hκκ' r)]
    · intro x hx hne
      exact if_neg fun e => hne ((hκr x r (Finset.ne_of_mem_erase hx)).1 e)
    · intro h
      refine absurd (Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩) h
      rcases r with c | ⟨c, hc⟩
      · exact inl_ne_inr
      · intro e
        have e' : c = a := congrArg Subtype.val (inr.inj e)
        subst e'
        simp [ha] at hc
  have hneck : (DisCob.ofSurface (cutProduct f) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of S) =
      DisCob.ofSurface ((cutProduct f').addDot A) +
        DisCob.ofSurface ((cutProduct f').addDot B) := by
    refine ofSurface_neck A B (Equiv.refl _) (fun m => isEmptyElim m) κ κ' hκκ' ?_
      (hκA.trans hκB.symm) hfib (fun r => ?_) fun r => ?_
    · rintro (c | c | ⟨z, -⟩)
      · rfl
      · show κ (cutRegionOf f' (inr (inl c))) = cutRegionOf f (inr (inl c))
        by_cases h : (f' c).isSome
        · rw [show cutRegionOf f' (inr (inl c)) = inr ⟨c, h⟩ from dif_pos h]
          rfl
        · have h' : ¬(f c).isSome := fun e => h ((hmem c).2 (.inr e))
          rw [show cutRegionOf f' (inr (inl c)) = inl c from dif_neg h,
            show cutRegionOf f (inr (inl c)) = inl c from dif_neg h']
          rfl
      · exact z.elim
    · rw [hsum, hκA]
      rcases r with c | ⟨c, hc⟩
      · by_cases h : c = a
        · subst h
          erw [if_pos rfl, if_pos rfl]
          show (if (f c).isSome then (1 : ℤ) else 0) = (if (f' c).isSome then 1 else 0) + 1 - 2
          simp [ha, f']
        · have hne : ¬(inl a : (cutProduct f).Region) = inl c := fun e => h (inl.inj e).symm
          erw [if_neg hne, if_neg hne, add_zero, sub_zero]
          show (if (f c).isSome then (1 : ℤ) else 0) = if (f' c).isSome then 1 else 0
          simp [f', h]
      · have hne : ¬(inl a : (cutProduct f).Region) = inr ⟨c, hc⟩ := inl_ne_inr
        erw [if_neg hne, if_neg hne, add_zero, sub_zero]
        rfl
    · rw [hsum]
      rcases r with c | ⟨c, hc⟩
      · by_cases h : c = a
        · subst h
          simp only [if_true]
          show (f c).elim 0 Prod.fst = (f' c).elim 0 Prod.fst + (f' c).elim 0 Prod.snd
          simp [ha, f']
        · have hne : ¬(inl a : (cutProduct f).Region) = inl c := fun e => h (inl.inj e).symm
          rw [if_neg hne, add_zero]
          show (f c).elim 0 Prod.fst = (f' c).elim 0 Prod.fst
          simp [f', h]
      · have hne : ¬(inl a : (cutProduct f).Region) = inr ⟨c, hc⟩ := inl_ne_inr
        have h : c ≠ a := fun e => by subst e; simp [ha] at hc
        rw [if_neg hne, add_zero]
        show (f c).elim 0 Prod.snd = (f' c).elim 0 Prod.snd
        simp [f', h]
  have hdot : ∀ (v : ℕ × ℕ) (x : (cutProduct f').Region),
      ((x = A ∧ v = (1, 0)) ∨ (x = B ∧ v = (0, 1))) →
      (DisCob.ofSurface ((cutProduct f').addDot x) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of S) =
        DisCob.ofSurface (cutProduct (Function.update f a (some v))) := fun v x hx => by
    refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
    let e : {c // (f' c).isSome} ≃ {c // (Function.update f a (some v) c).isSome} :=
      Equiv.subtypeEquivRight fun c => (hmem c).trans (hiso v c).symm
    refine ⟨Equiv.refl _, (Equiv.refl S.Circle).sumCongr e, fun m => isEmptyElim m, ?_, ?_, ?_⟩
    · rintro (c | c | ⟨z, -⟩)
      · rfl
      · show ((Equiv.refl S.Circle).sumCongr e) (cutRegionOf f' (inr (inl c))) =
          cutRegionOf (Function.update f a (some v)) (inr (inl c))
        by_cases h : (f' c).isSome
        · rw [show cutRegionOf f' (inr (inl c)) = inr ⟨c, h⟩ from dif_pos h,
            show cutRegionOf (Function.update f a (some v)) (inr (inl c)) =
              inr ⟨c, (hiso v c).2 ((hmem c).1 h)⟩ from dif_pos _]
          rfl
        · rw [show cutRegionOf f' (inr (inl c)) = inl c from dif_neg h,
            show cutRegionOf (Function.update f a (some v)) (inr (inl c)) = inl c from
              dif_neg fun q => h ((hmem c).2 ((hiso v c).1 q))]
          rfl
      · exact z.elim
    · rintro (c | c)
      · show (if (Function.update f a (some v) c).isSome then (1 : ℤ) else 0) =
          if (f' c).isSome then 1 else 0
        exact if_congr ((hiso v c).trans (hmem c).symm) rfl rfl
      · rfl
    · rintro (c | ⟨c, hc⟩)
      · show (Function.update f a (some v) c).elim 0 Prod.fst =
          (f' c).elim 0 Prod.fst + if (inl c : (cutProduct f').Region) = x then 1 else 0
        by_cases h : c = a
        · subst h
          rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [if_pos rfl]
            simp [f']
          · rw [if_neg inl_ne_inr]
            simp [f']
        · rw [if_neg]
          · simp [f', h]
          · rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
            exacts [fun e => h (inl.inj e), inl_ne_inr]
      · show (Function.update f a (some v) c).elim 0 Prod.snd =
          (f' c).elim 0 Prod.snd + if (inr ⟨c, hc⟩ : (cutProduct f').Region) = x then 1 else 0
        by_cases h : c = a
        · subst h
          rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [if_neg inr_ne_inl]
            simp [f']
          · rw [if_pos rfl]
            simp [f']
        · rw [if_neg]
          · simp [f', h]
          · rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
            exacts [inr_ne_inl, fun e => h (congrArg Subtype.val (inr.inj e))]
  rw [hneck, hdot (1, 0) A (.inl ⟨rfl, rfl⟩), hdot (0, 1) B (.inr ⟨rfl, rfl⟩)]

/-- The ways of cutting at the circles in `A`, one dot at each. -/
def choices (A : Finset S.Circle) (c : S.Circle) : Finset (Option (ℕ × ℕ)) :=
  if c ∈ A then {some (1, 0), some (0, 1)} else {none}

/-- The product is the sum over the ways of cutting some of its cylinders. -/
theorem id_eq_sum_cutProduct [Fintype S.Circle] (A : Finset S.Circle) :
    𝟙 (DisCob.of S : DisCob R ω) =
      ∑ f ∈ Fintype.piFinset (choices A),
        (DisCob.ofSurface (cutProduct f) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of S) := by
  induction A using Finset.induction with
  | empty =>
    have : Fintype.piFinset (choices (∅ : Finset S.Circle)) = {fun _ => none} := by
      ext f
      simp [choices, funext_iff]
    rw [this, Finset.sum_singleton, ← DisCob.ofSurface_product]
    exact congrArg DisCob.ofCobordism (Quotient.sound cutProduct_none).symm
  | @insert a A haA ih =>
    let u : ℕ × ℕ → (S.Circle → Option (ℕ × ℕ)) → S.Circle → Option (ℕ × ℕ) :=
      fun v f => Function.update f a (some v)
    let P := Fintype.piFinset (choices A)
    have hP : ∀ f ∈ P, f a = none := fun f hf => by
      simpa [choices, haA] using Fintype.mem_piFinset.1 hf a
    have hset :
        Fintype.piFinset (choices (insert a A)) = P.image (u (1, 0)) ∪ P.image (u (0, 1)) := by
      ext g
      simp only [Finset.mem_union, Finset.mem_image, Fintype.mem_piFinset, P]
      constructor
      · intro hg
        have hga : g a = some (1, 0) ∨ g a = some (0, 1) := by simpa [choices] using hg a
        let f := Function.update g a none
        have hf : ∀ c, f c ∈ choices A c := fun c => by
          by_cases h : c = a
          · subst h
            simp [f, choices, haA]
          · simpa [f, choices, h] using hg c
        rcases hga with h | h
        · exact .inl ⟨f, hf, funext fun c => by by_cases e : c = a <;> simp [u, f, e, h]⟩
        · exact .inr ⟨f, hf, funext fun c => by by_cases e : c = a <;> simp [u, f, e, h]⟩
      · rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) <;> intro c <;>
        · by_cases h : c = a
          · subst h
            simp [u, choices]
          · simpa [u, choices, h] using hf c
    have hinj : ∀ v, Set.InjOn (u v) P := fun v f hf g hg e => funext fun c => by
      by_cases h : c = a
      · subst h
        rw [hP f hf, hP g hg]
      · simpa [u, h] using congrFun e c
    have hdisj : Disjoint (P.image (u (1, 0))) (P.image (u (0, 1))) := by
      rw [Finset.disjoint_left]
      intro g hg hg'
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨f', -, e⟩ := Finset.mem_image.1 hg'
      simpa [u] using congrFun e a
    rw [hset, Finset.sum_union hdisj, Finset.sum_image (hinj _), Finset.sum_image (hinj _), ih,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f hf => ofSurface_cutProduct_step f a (hP f hf)

/-- Discs to nothing followed by discs from nothing are the cylinders all cut. -/
theorem caps_comp_cups (d d' : S.Circle → ℕ) :
    ((DottedDiscs.caps d).comp (DottedDiscs.cups d')).IsHomeomorphic
      (cutProduct fun c => some (d c, d' c)) := by
  let f : S.Circle → Option (ℕ × ℕ) := fun c => some (d c, d' c)
  let L := DottedDiscs.caps d
  let U := DottedDiscs.cups d'
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype L.Region := (inferInstance : Fintype S.Circle)
  let _ : Fintype U.Region := (inferInstance : Fintype S.Circle)
  let _ : Fintype (DisorientedSmoothing.empty.Source × Bool) :=
    (inferInstance : Fintype (PEmpty.{1} × Bool))
  have hl : ∀ {α : Type} [AddCommMonoid α] (g : S.Circle → α) (r : (cutProduct f).Region),
      (∑ c : S.Circle, if (inl c : (cutProduct f).Region) = r then g c else 0) =
        Sum.elim g (fun _ => 0) r := by
    intro α _ g r
    rcases r with c | c
    · exact (Finset.sum_eq_single c (fun x _ hx => if_neg fun e => hx (inl.inj e))
        (by simp)).trans (if_pos rfl)
    · exact Finset.sum_eq_zero fun x _ => if_neg inl_ne_inr
  have hr : ∀ {α : Type} [AddCommMonoid α] (g : S.Circle → α) (r : (cutProduct f).Region),
      (∑ c : S.Circle, if (inr ⟨c, rfl⟩ : (cutProduct f).Region) = r then g c else 0) =
        Sum.elim (fun _ => 0) (fun c => g c.1) r := by
    intro α _ g r
    rcases r with c | ⟨c, hc⟩
    · exact Finset.sum_eq_zero fun x _ => if_neg inr_ne_inl
    · exact (Finset.sum_eq_single c
        (fun x _ hx => if_neg fun e => hx (congrArg Subtype.val (inr.inj e)))
        (by simp)).trans (if_pos rfl)
  refine comp_isHomeomorphic_of (f := L) (g := U) (M := cutProduct f) (Sum.elim id id)
    (fun z => PEmpty.elim z) (Sum.elim inl fun c => inr ⟨c, rfl⟩)
    (Sum.elim inl fun c => inr c.1) (fun m => m.elim PEmpty.elim PEmpty.elim)
    (fun c => c.elim) (fun m => m.elim PEmpty.elim PEmpty.elim) (fun z => z.elim) ?_ ?_ ?_
    (fun m => isEmptyElim (α := EndMark S S) (inl m))
    (fun m => isEmptyElim (α := EndMark S S) (inr m)) (fun _ => rfl)
    (fun c => (show cutRegionOf f (inr (inl c)) = inr ⟨c, rfl⟩ from
      dif_pos (c := (f c).isSome = true)
        (t := fun h => (inr ⟨c, h⟩ : S.Circle ⊕ {c // (f c).isSome}))
        (e := fun _ => inl c) rfl).symm)
    (fun z => z.elim) (fun z => z.elim) ?_ ?_
  · rintro (c | ⟨c, hc⟩) <;> rfl
  · rintro (z | z) <;> exact z.elim
  · rintro (c | c) <;> rfl
  · intro r
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (DisorientedSmoothing.empty.Source × Bool)))
      fun x _ => x.1.elim, sub_zero]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hl (fun _ => (1 : ℤ)) r) (hr (fun _ => (1 : ℤ)) r)).symm
    rcases r with c | ⟨c, hc⟩
    · refine Eq.trans ?_ (add_zero (1 : ℤ)).symm
      exact if_pos (e := (0 : ℤ)) (show (f c).isSome = true from rfl)
    · exact (zero_add (1 : ℤ)).symm
  · intro r
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hl d r) (hr d' r)).symm
    rcases r with c | ⟨c, hc⟩
    · exact (add_zero (d c)).symm
    · exact (zero_add (d' c)).symm

/-- Spheres with dots, one over each circle. -/
def spheres (d : S.Circle → ℕ) :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := PEmpty.{1}
  Region := S.Circle
  seamOf := isEmptyElim
  regionOf := fun p => (match p with
    | inl c => c.elim
    | inr (inl c) => c.elim
    | inr (inr z) => z.1.elim)
  regionOf_step := fun p => (match p with
    | inl c => c.elim
    | inr (inl c) => c.elim
    | inr (inr z) => z.1.elim)
  euler _ := 2
  dots := d
  seam_ends z := z.elim
  exists_genus r := ⟨0, by
    rw [natCard_boundaryCurve_of_isEmpty, Nat.card_eq_zero.2 (.inl ⟨fun p => ?_⟩)]
    · norm_num
    · rcases p with ⟨c | c | z, -⟩
      exacts [c.elim, c.elim, z.1.elim]⟩

/-- Discs from nothing followed by discs to nothing are spheres. -/
theorem cups_comp_caps (d d' : S.Circle → ℕ) :
    ((DottedDiscs.cups d).comp (DottedDiscs.caps d')).IsHomeomorphic
      (spheres fun c => d c + d' c) := by
  let U := DottedDiscs.cups d
  let L := DottedDiscs.caps d'
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype U.Region := (inferInstance : Fintype S.Circle)
  let _ : Fintype L.Region := (inferInstance : Fintype S.Circle)
  let _ : Fintype (S.Source × Bool) := Fintype.ofFinite _
  refine comp_isHomeomorphic_of (f := U) (g := L) (M := spheres fun c => d c + d' c)
    (Sum.elim id id) (fun z => PEmpty.elim z) (Sum.elim id id) inl (fun m => isEmptyElim m)
    (fun _ => rfl) (fun m => isEmptyElim m) (fun z => z.elim) (fun _ => rfl) ?_ ?_
    (fun m => m.elim PEmpty.elim PEmpty.elim) (fun m => m.elim PEmpty.elim PEmpty.elim)
    (fun c => c.elim) (fun c => c.elim) (fun z => z.elim) (fun z => z.elim) ?_ ?_
  · rintro (z | z) <;> exact z.elim
  · rintro (c | c)
    · rfl
    · exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
  · intro r
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (S.Source × Bool)))
      fun x _ => isEmptyElim x.1, sub_zero]
    show (2 : ℤ) =
      (∑ c : S.Circle, if id c = r then (1 : ℤ) else 0) + ∑ c : S.Circle, if id c = r then 1 else 0
    exact (congrArg₂ (· + ·) (sum_ite_id (K := S.Circle) (fun _ => (1 : ℤ)) r)
      (sum_ite_id (K := S.Circle) (fun _ => (1 : ℤ)) r)).symm
  · intro r
    exact (congrArg₂ (· + ·) (sum_ite_id (K := S.Circle) d r)
      (sum_ite_id (K := S.Circle) d' r)).symm

end Delooping

namespace DisCob

variable {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]

/-- The dots of a choice: one where it is true. -/
def dotsOf (d : S.Circle → Bool) (c : S.Circle) : ℕ := if d c then 1 else 0

/-- **Discs glued to discs**: the empty surface if every sphere gets one dot, and zero otherwise. -/
theorem cups_comp_caps [Fintype S.Circle] (d d' : S.Circle → ℕ) :
    (ofSurface (DottedDiscs.cups d) : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) ≫
        ofSurface (DottedDiscs.caps d') =
      (if ∀ c, d c + d' c = 1 then (1 : R) else 0) • 𝟙 _ := by
  let M := Delooping.spheres (S := S) fun c => d c + d' c
  have : IsEmpty M.Seam := inferInstanceAs (IsEmpty PEmpty.{1})
  rw [SplitSlide.ofSurface_comp (Delooping.cups_comp_caps d d')]
  split_ifs with h
  · rw [one_smul]
    exact ofSurface_dottedSpheres M fun c => ⟨rfl, h c⟩
  · obtain ⟨c, hc⟩ := not_forall.1 h
    rw [zero_smul]
    rcases Nat.eq_zero_or_pos (d c + d' c) with h0 | h0
    · refine ofSurface_eq_zero_of_sphere M c (fun p => ?_) rfl h0
      rcases p with p | p | ⟨z, -⟩
      exacts [p.elim, p.elim, z.elim]
    · exact ofSurface_eq_zero_of_two_le_dots M c (by show 2 ≤ d c + d' c; omega)

/-- Discs glued to discs for choices of dots: Kronecker's delta. -/
theorem cups_comp_caps_not [Fintype S.Circle] (d d' : S.Circle → Bool) :
    (ofSurface (DottedDiscs.cups (dotsOf d)) :
        (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) ≫
        ofSurface (DottedDiscs.caps (dotsOf fun c => !d' c)) =
      if d = d' then 𝟙 _ else 0 := by
  rw [cups_comp_caps]
  have h : (∀ c, dotsOf d c + dotsOf (fun c => !d' c) c = 1) ↔ d = d' := by
    refine ⟨fun h => funext fun c => ?_, fun h c => ?_⟩
    · have := h c
      simp only [dotsOf] at this
      cases hd : d c <;> cases hd' : d' c <;> simp [hd, hd'] at this ⊢
    · subst h
      cases hd : d c <;> simp [dotsOf, hd]
  by_cases hd : d = d'
  · rw [if_pos hd, if_pos (h.2 hd), one_smul]
  · rw [if_neg hd, if_neg (mt h.1 hd), zero_smul]

/-- **The identity of circles is the sum over the choices of one dot on each pair of discs.** -/
theorem id_eq_sum_caps_cups [Fintype S.Circle] :
    𝟙 (of S : DisCob R ω) = ∑ d : S.Circle → Bool,
      (ofSurface (DottedDiscs.caps (dotsOf fun c => !d c)) :
          (of S : DisCob R ω) ⟶ of DisorientedSmoothing.empty) ≫
        ofSurface (DottedDiscs.cups (dotsOf d)) := by
  rw [Delooping.id_eq_sum_cutProduct (Finset.univ : Finset S.Circle)]
  refine (Finset.sum_bij' (fun d _ => fun c => some (dotsOf (fun c => !d c) c, dotsOf d c))
    (fun f _ => fun c => f c == some (0, 1)) (fun d _ => ?_) (fun f _ => Finset.mem_univ _)
    (fun d _ => ?_) (fun f hf => ?_) fun d _ => ?_).symm
  · refine Fintype.mem_piFinset.2 fun c => ?_
    cases hd : d c <;> simp [Delooping.choices, dotsOf, hd]
  · funext c
    cases hd : d c <;> simp [dotsOf, hd]
  · funext c
    have := Fintype.mem_piFinset.1 hf c
    rcases (by simpa [Delooping.choices] using this : f c = some (1, 0) ∨ f c = some (0, 1)) with
      h | h <;> simp [dotsOf, h]
  · exact SplitSlide.ofSurface_comp (Delooping.caps_comp_cups _ _)

variable (R ω) in
/-- One circle, in formal sums. -/
abbrev circleSum : Mat_ (DisCob R ω) := ⟨Unit, fun _ => of Discs.circle⟩

variable (R ω) in
/-- Two copies of the empty smoothing, in formal sums. -/
abbrev twoEmpty : Mat_ (DisCob R ω) := ⟨Bool, fun _ => of DisorientedSmoothing.empty⟩

local instance : IsEmpty Discs.circle.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty Discs.circle.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance : Fintype Discs.circle.Circle := inferInstanceAs (Fintype Unit)

/-- A disc under the circle, with a dot if `b` holds. -/
def capDisc (b : Bool) : (of Discs.circle : DisCob R ω) ⟶ of DisorientedSmoothing.empty :=
  ofSurface (DottedDiscs.caps (dotsOf fun _ => b))

/-- A disc over the circle, with a dot if `b` holds. -/
def cupDisc (b : Bool) : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of Discs.circle :=
  ofSurface (DottedDiscs.cups (dotsOf fun _ => b))

theorem cupDisc_comp_capDisc (b b' : Bool) :
    (cupDisc b : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫ capDisc b' =
      if b = !b' then 𝟙 _ else 0 := by
  have h := cups_comp_caps_not (R := R) (ω := ω) (S := Discs.circle) (fun _ => b) fun _ => !b'
  simp only [Bool.not_not] at h
  refine h.trans ?_
  by_cases e : b = !b'
  · rw [if_pos e]
    exact if_pos (funext fun _ => e)
  · rw [if_neg e]
    exact if_neg fun q : (fun _ : Unit => b) = fun _ => !b' => e (congrFun q ())

/-- The two ways of putting a dot make the cylinder. -/
theorem capDisc_comp_cupDisc_add :
    (capDisc false : (of Discs.circle : DisCob R ω) ⟶ _) ≫ cupDisc true +
      capDisc true ≫ cupDisc false = 𝟙 _ := by
  rw [id_eq_sum_caps_cups (R := R) (ω := ω) (S := Discs.circle)]
  let g : (Discs.circle.Circle → Bool) → ((of Discs.circle : DisCob R ω) ⟶ of Discs.circle) :=
    fun d =>
    ofSurface (DottedDiscs.caps (dotsOf (S := Discs.circle) fun c => !d c)) ≫
      ofSurface (DottedDiscs.cups (dotsOf (S := Discs.circle) d))
  refine ((Finset.sum_eq_add (f := g) (fun _ => true) (fun _ => false)
    (fun e => Bool.noConfusion (congrFun e ())) (fun d _ hd => absurd ?_ id)
    (fun h => absurd (Finset.mem_univ (α := Discs.circle.Circle → Bool) _) h)
    (fun h => absurd (Finset.mem_univ (α := Discs.circle.Circle → Bool) _) h)).trans
      rfl).symm
  cases h : d ()
  exacts [hd.2 (funext fun _ => h), hd.1 (funext fun _ => h)]

variable (R ω) in
/-- **Delooping**: a circle is two empty smoothings, by the two discs below and the discs above
with the other number of dots. -/
def deloopIso : circleSum R ω ≅ twoEmpty R ω where
  hom := fun _ b => capDisc b
  inv := fun b _ => cupDisc (!b)
  hom_inv_id := by
    funext i j
    cases i; cases j
    rw [Mat_.id_apply_self]
    show ∑ b : Bool, capDisc b ≫ cupDisc (!b) = _
    rw [Fintype.sum_bool, add_comm]
    exact capDisc_comp_cupDisc_add
  inv_hom_id := by
    funext i j
    show ∑ _u : Unit, cupDisc (!i) ≫ capDisc j = _
    rw [Fintype.sum_unique, cupDisc_comp_capDisc]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, Mat_.id_apply_self]
    · rw [if_neg fun e => h (by simpa using e), Mat_.id_apply_of_ne _ _ _ h]

/-- With the shifts `1` and `-1` of the two empty smoothings delooping has degree zero: the entries
to the first have degree one and minus one back, to the second the opposite. -/
theorem deloopIso_mem_ofDegree (b : Bool) :
    (deloopIso R ω).hom () b ∈
        ofDegree R ω (if b then -1 else 1) Discs.circle DisorientedSmoothing.empty ∧
      (deloopIso R ω).inv b () ∈
        ofDegree R ω (if b then 1 else -1) DisorientedSmoothing.empty Discs.circle := by
  have hz : ∀ {S T : DisorientedSmoothing}, IsEmpty (EndMark S T) →
      Nat.card {m : EndMark S T // m.isEntry = true} = 0 := fun h => Nat.card_of_isEmpty
  have hcap : ∀ t : Bool, (DottedDiscs.caps (dotsOf (S := Discs.circle) fun _ => t)).degree =
      if t then -1 else 1 := fun t => by
    rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, hz inferInstance]
    show ((∑ᶠ _r : Unit, (1 : ℤ)) - 0) - 2 * (∑ᶠ _r : Unit, ((if t then 1 else 0 : ℕ) : ℤ)) = _
    cases t <;> simp [finsum_unique]
  have hcup : ∀ t : Bool, (DottedDiscs.cups (dotsOf (S := Discs.circle) fun _ => t)).degree =
      if t then -1 else 1 := fun t => by
    rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, hz inferInstance]
    show ((∑ᶠ _r : Unit, (1 : ℤ)) - 0) - 2 * (∑ᶠ _r : Unit, ((if t then 1 else 0 : ℕ) : ℤ)) = _
    cases t <;> simp [finsum_unique]
  refine ⟨Submodule.subset_span ⟨DisorientedCobordism.mk _, hcap b, rfl⟩,
    Submodule.subset_span ⟨DisorientedCobordism.mk _, (hcup (!b)).trans ?_, rfl⟩⟩
  cases b <;> rfl

end DisCob

end ClarkMorrisonWalker

end
