/-
The standard discs with dots and handles span the morphisms of smoothings without circles.
-/
import Canon.Lemmas.BarNatan.Proofs.AbstractDiscs
import Canon.Lemmas.BarNatan.Proofs.Spanning

/-!
# The standard dotted discs

Between two smoothings without circles there is one family of discs.  With at most one dot on every
disc, none on the disc at a marked end, and with handles at the marked end, they span the morphisms
modulo the local relations.

## Main results

* `BarNatan.DiskCob3l.comp_dotAt_eq`: dots at two ends of one disc are the same.
* `BarNatan.DiskCob3l.exists_closure_eq_top`: the dotted discs span the morphisms.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3l

open Cobordism (circleOf)
open DiskCob3 (boundaryPoint discs)

section

variable {B : Set ℂ} {S T : DiskCob3 B} {b c : ℂ} (hb : b ∈ B)

/-- There is no dot at the marked end. -/
theorem dotAt_self : dotAt hb S b = 0 :=
  (isDot_dotAt hb S).marked

/-- **Dots at the ends are natural.** -/
theorem dotAt_comp_of_mem (hc : c ∈ B) (x : (proj B).obj S ⟶ (proj B).obj T) :
    dotAt hb S c ≫ x = x ≫ dotAt hb T c := by
  induction mem_closure_homMk x using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    obtain ⟨r, hr, h⟩ := hC.exists_wall
    have h0 : 0 < max r (1 / 2) := lt_max_of_lt_right (by norm_num)
    have h1 : max r (1 / 2) < 1 := max_lt hr (by norm_num)
    refine dotAt_comp hb hC (K := closedBall 0 (max r (1 / 2)))
      ⟨Homeomorph.smulOfNeZero _ h0.ne', ?_⟩ (closedBall_subset_ball h1)
      (fun z hz => h z ?_) (DiskCob3.mem_curve S hc) ?_
    · exact (DiskCob3.image_smul_closedBall h0.le id).trans (image_id _)
    · rw [mem_closedBall_zero_iff, not_le] at hz
      exact (le_max_left _ _).trans_lt hz
    · rw [mem_closedBall_zero_iff, not_le, mem_sphere_zero_iff_norm.1 (S.subset_sphere hc)]
      exact h1
  | zero => rw [Limits.comp_zero, Limits.zero_comp]
  | add x y _ _ hx hy => rw [Preadditive.comp_add, Preadditive.add_comp, hx, hy]
  | neg x _ hx => rw [Preadditive.comp_neg, Preadditive.neg_comp, hx]

end

variable {k : ℕ} {S T : DiskCob3 (circlePoints k)} {O O' : BarNatan.Smoothing k}
  {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ}

theorem boundaryPoint_mem (i : Fin k) : boundaryPoint k i ∈ circlePoints k :=
  mem_range_self i

section

variable {b : ℂ} (hb : b ∈ circlePoints k)

/-- Dots at the two ends of an arc are the same. -/
theorem dotAt_pair (hS : S.IsReading O c) (i : Fin k) :
    dotAt hb S (boundaryPoint k (O.pair i)) = dotAt hb S (boundaryPoint k i) :=
  dotAt_eq_of_isPreconnected hb isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (hS.pair_mem i) (mem_connectedComponentIn (hS.mem i).1)

/-- Dots at two ends of one disc are the same. -/
theorem comp_dotAt_eq (hS : S.IsReading O c) (hT : T.IsReading O' c')
    (x : (proj _).obj S ⟶ (proj _).obj T) {i j : Fin k}
    (h : circleOf (Sum.inl i : Port O O') = circleOf (Sum.inl j)) :
    x ≫ dotAt hb T (boundaryPoint k i) = x ≫ dotAt hb T (boundaryPoint k j) := by
  let φ : Port O O' → ((proj _).obj S ⟶ (proj _).obj T) :=
    Sum.elim (fun i => x ≫ dotAt hb T (boundaryPoint k i)) fun _ => 0
  let Z : Cobordism O O' :=
    { rel := Setoid.ker φ
      decRel := Classical.decRel _
      rel_pair := fun i => by
        have h1 := fun i => dotAt_comp_of_mem hb (boundaryPoint_mem i) x
        exact (h1 i).symm.trans ((congrArg (· ≫ x) (dotAt_pair hb hS i).symm).trans (h1 _))
      rel_pair' := fun i => congrArg (x ≫ ·) (dotAt_pair hb hT i).symm
      genus := fun _ => 0
      genus_congr := fun _ _ _ => rfl
      closed := 0 }
  exact Z.rel_of_circleOf_eq h

end

variable (m : Fin k)

open scoped IsMulCommutative in
/-- **Dotted discs span the morphisms** between two smoothings without circles. -/
theorem exists_closure_eq_top [IsEmpty O.Loop] [IsEmpty O'.Loop] (hSc : S.IsCircleFree)
    (hS : S.IsReading O c) (hT : T.IsReading O' c') :
    ∃ y : Finset (BoundaryCircle O O') → ℕ → ((proj _).obj S ⟶ (proj _).obj T),
      y ∅ 0 = (proj _).map (discs S.finite S T) ∧
      (∀ s n, y s (n + 1) = y s n ≫ handle (boundaryPoint_mem m) T) ∧
      (∀ s n i, circleOf (Sum.inl i) ∉ s → y (insert (circleOf (Sum.inl i)) s) n =
        y s n ≫ dotAt (boundaryPoint_mem m) T (boundaryPoint k i)) ∧
      AddSubgroup.closure (range fun p : {s : Finset (BoundaryCircle O O') //
        circleOf (Sum.inl m) ∉ s} × ℕ => y p.1.1 p.2) = ⊤ := by
  have hb := boundaryPoint_mem m
  -- a boundary point on every circle
  have hrep : ∀ x : BoundaryCircle O O', ∃ i : Fin k, circleOf (Sum.inl i) = x := fun x => by
    obtain ⟨i | l | l, rfl⟩ := Quotient.exists_rep x
    exacts [⟨i, rfl⟩, isEmptyElim l, isEmptyElim l]
  choose r hr using hrep
  let d := (proj _).map (discs S.finite S T)
  let e : BoundaryCircle O O' → dotRing hb T := fun x =>
    ⟨dotAt hb T (boundaryPoint k (r x)),
      dotAt_mem_dotRing (DiskCob3.mem_curve T (boundaryPoint_mem _))⟩
  let h : dotRing hb T := ⟨handle hb T, handle_mem_dotRing⟩
  let y : Finset (BoundaryCircle O O') → ℕ → ((proj _).obj S ⟶ (proj _).obj T) := fun s n =>
    d ≫ ((∏ x ∈ s, e x) * h ^ n : dotRing hb T).1
  have he : ∀ x, e x * e x = -(e x * h) := fun x => Subtype.ext
    (dotAt_comp_dotAt hb (DiskCob3.mem_curve T (boundaryPoint_mem (r x))))
  -- a dot at an end is the dot at the chosen end of its circle
  have hdot : ∀ (a : dotRing hb T) i, (d ≫ a.1) ≫ dotAt hb T (boundaryPoint k i) =
      d ≫ (e (circleOf (Sum.inl i)) * a).1 := fun a i => by
    rw [comp_dotAt_eq hb hS hT _ (j := r (circleOf (Sum.inl i))) (hr _).symm, Category.assoc]
    rfl
  have hh : ∀ a : dotRing hb T, (d ≫ a.1) ≫ handle hb T = d ≫ (h * a).1 := fun a =>
    Category.assoc _ _ _
  have hy : ∀ s n, y s (n + 1) = y s n ≫ handle hb T := fun s n => by
    rw [hh, mul_left_comm, ← pow_succ']
  have hy' : ∀ s n i, circleOf (Sum.inl i) ∉ s → y (insert (circleOf (Sum.inl i)) s) n =
      y s n ≫ dotAt hb T (boundaryPoint k i) := fun s n i hi => by
    rw [hdot, ← mul_assoc, ← Finset.prod_insert hi]
  have hy0 : y ∅ 0 = d := by
    change d ≫ (_ * _ : dotRing hb T).1 = d
    rw [Finset.prod_empty, pow_zero, one_mul]
    exact Category.comp_id d
  refine ⟨y, hy0, hy, hy', ?_⟩
  set W := AddSubgroup.closure (range fun p : {s : Finset (BoundaryCircle O O') //
    circleOf (Sum.inl m) ∉ s} × ℕ => y p.1.1 p.2)
  have hW : ∀ s n, circleOf (Sum.inl m) ∉ s → y s n ∈ W := fun s n hs =>
    AddSubgroup.subset_closure ⟨(⟨s, hs⟩, n), rfl⟩
  have key : ∀ a ∈ dotRing hb T, ∀ w ∈ W, w ≫ a ∈ W := by
    intro a ha
    induction ha using Subring.closure_induction with
    | mem a ha =>
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem w hw =>
        obtain ⟨⟨⟨s, hs⟩, n⟩, rfl⟩ := hw
        rcases ha with rfl | ⟨p, hp, rfl⟩
        · exact hy s n ▸ hW s (n + 1) hs
        obtain ⟨i | l, hi⟩ := hT.exists_mem_part hp
        swap
        · exact isEmptyElim l
        have hp' : dotAt hb T p = dotAt hb T (boundaryPoint k i) :=
          dotAt_eq_of_isPreconnected hb isPreconnected_connectedComponentIn
            (connectedComponentIn_subset _ _) hi (mem_connectedComponentIn (hT.mem i).1)
        rw [hp']
        by_cases him : circleOf (Sum.inl i) = circleOf (Sum.inl m : Port O O')
        · have h0 : d ≫ (e (circleOf (Sum.inl i))).1 = 0 := by
            refine (comp_dotAt_eq hb hS hT d (j := m) ((hr _).trans him)).trans ?_
            rw [dotAt_self hb, Limits.comp_zero]
          rw [hdot, mul_comm]
          change d ≫ (e (circleOf (Sum.inl i))).1 ≫ _ ∈ W
          rw [reassoc_of% h0, Limits.zero_comp]
          exact zero_mem W
        by_cases his : circleOf (Sum.inl i) ∈ s
        · have h1 : e (circleOf (Sum.inl i)) * ((∏ x ∈ s, e x) * h ^ n) =
              -((∏ x ∈ s, e x) * h ^ (n + 1)) := by
            rw [← Finset.mul_prod_erase s e his, ← mul_assoc, ← mul_assoc, he]
            ring
          rw [hdot, h1]
          change d ≫ (-_ : (proj _).obj T ⟶ (proj _).obj T) ∈ W
          rw [Preadditive.comp_neg]
          exact neg_mem (hW s (n + 1) hs)
        · rw [← hy' s n i his]
          exact hW _ n fun h1 => (Finset.mem_insert.1 h1).elim (fun h1 => him h1.symm) hs
      | zero =>
        rw [Limits.zero_comp]
        exact zero_mem W
      | add v w _ _ hv hw => exact (Preadditive.add_comp _ _ _ v w a).symm ▸ add_mem hv hw
      | neg w _ hw => exact (Preadditive.neg_comp w a).symm ▸ neg_mem hw
    | zero =>
      intro w _
      rw [show w ≫ (0 : End ((proj _).obj T)) = 0 from Limits.comp_zero]
      exact zero_mem W
    | one => exact fun w hw => (Category.comp_id w).symm ▸ hw
    | add a a' _ _ h h' =>
      exact fun w hw => (Preadditive.comp_add _ _ _ w a a').symm ▸ add_mem (h w hw) (h' w hw)
    | neg a _ h => exact fun w hw => (Preadditive.comp_neg w a).symm ▸ neg_mem (h w hw)
    | mul a a' _ _ h h' => exact fun w hw => (Category.assoc w a' a) ▸ h _ (h' w hw)
  refine eq_top_iff.2 fun f _ => ?_
  induction mem_closure_homMk f using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨C, hC, rfl⟩ := hf
    obtain ⟨a, ha, h1⟩ := isDotted_map hb (forall_mem_range.2 fun q => Circle.norm_coe _) hSc
      (DiskCob3.homMk C hC)
    have h2 := key a ha _ (hW ∅ 0 (Finset.notMem_empty _))
    rw [hy0] at h2
    have h3 : homMk C hC = d ≫ a := h1
    rwa [h3]
  | zero => exact zero_mem W
  | add f g _ _ hf hg => exact add_mem (hf trivial) (hg trivial)
  | neg f _ hf => exact neg_mem (hf trivial)

end BarNatan.DiskCob3l

end
