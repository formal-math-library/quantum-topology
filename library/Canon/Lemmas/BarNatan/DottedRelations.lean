/-
The local relations of the category of dotted cobordisms as rewrite lemmas.
-/
import Canon.BarNatan.Cob3Dot
import Canon.Lemmas.BarNatan.DottedCap

/-!
# The local relations in the category of dotted cobordisms

The relations (a) to (d) that hold in `BarNatan.Cob3Dotl R k` by construction, in the form of
equations between the morphisms `Cob3Dotl.homMk R C`, the fact that every morphism is an
`R`-linear combination of dotted cobordisms, and the evaluation of closed components.

## Main results

* `BarNatan.Cob3Dotl.homMk_eq_zero_of_sphere`: relation (a).
* `BarNatan.Cob3Dotl.homMk_addClosed_zero_one`: relation (b).
* `BarNatan.Cob3Dotl.homMk_eq_zero_of_two_le_dots`,
  `BarNatan.Cob3Dotl.homMk_eq_zero_of_two_le_closed`: relation (c).
* `BarNatan.Cob3Dotl.homMk_neck_comp`, `BarNatan.Cob3Dotl.homMk_neckOff`: relation (d), neck
  cutting, for the composites and in closed form.
* `BarNatan.Cob3Dotl.exists_eq_sum_homMk`, `BarNatan.Cob3Dotl.hom_induction`: the morphisms of
  `Cob3Dotl R k` are the `R`-linear combinations of dotted cobordisms.
* `BarNatan.Cob3Dotl.homMk_addClosed_succ`: a handle on a closed component is twice a dot.
* `BarNatan.Cob3Dotl.homMk_addClosed`: a closed component of genus `g` with `d` dots is the
  scalar `2 ^ g` if `g + d = 1` and `0` otherwise; in particular a torus is `2`.
-/

open CategoryTheory

namespace BarNatan

namespace DottedCobordism

open Finset
open Cobordism (oldPort newPort portExt)

variable {k : ℕ} {O O' : Smoothing k}

/-- The dotted cobordism `C` together with one more component, bounded by two further loops in
the bottom boundary, of genus `g` and with `d` dots. -/
def withNeck (C : DottedCobordism O O') (g d : ℕ) : DottedCobordism (O.addLoops 2) O' where
  rel := Setoid.ker (portExt (fun x => some (C.toCobordism.cls x)) fun _ => none)
  decRel := fun p q => inferInstanceAs (Decidable
    (portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) p =
      portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) q))
  rel_pair := fun i => congrArg some (C.toCobordism.cls_eq_of_rel (C.rel_pair i))
  rel_pair' := fun i => congrArg some (C.toCobordism.cls_eq_of_rel (C.rel_pair' i))
  genus := portExt C.genus fun _ => g
  genus_congr := fun p q h => by
    have h' : portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) p =
      portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) q := h
    rcases Cobordism.exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases Cobordism.exists_oldPort_or_newPort q with ⟨y, rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort, Option.some.injEq,
        reduceCtorEq] at h' ⊢
    exact C.genus_congr x y (C.rel.symm ((Cobordism.mem_cls _).1
      ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h')))
  dots := portExt C.dots fun _ => d
  dots_congr := fun p q h => by
    have h' : portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) p =
      portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) q := h
    rcases Cobordism.exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases Cobordism.exists_oldPort_or_newPort q with ⟨y, rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort, Option.some.injEq,
        reduceCtorEq] at h' ⊢
    exact C.dots_congr x y (C.rel.symm ((Cobordism.mem_cls _).1
      ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h')))
  closed := C.closed

/-- The components of `C` are kept when the new component is added. -/
theorem withNeck_rel_old (C : DottedCobordism O O') (g d : ℕ) (x y : Port O O') :
    (C.withNeck g d).rel.r (oldPort 2 x) (oldPort 2 y) ↔ C.rel.r x y := by
  change portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) (oldPort 2 x) =
    portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) (oldPort 2 y) ↔ _
  simp only [Cobordism.portExt_oldPort, Option.some.injEq]
  constructor
  · intro h
    exact C.rel.symm ((Cobordism.mem_cls _).1 ((Cobordism.cls_eq_iff_mem C.toCobordism).1 h))
  · intro h
    exact C.toCobordism.cls_eq_of_rel h

/-- The two new loops lie on the new component. -/
theorem withNeck_rel_new (C : DottedCobordism O O') (g d : ℕ) (j j' : Fin 2) :
    (C.withNeck g d).rel.r (newPort O O' j) (newPort O O' j') :=
  rfl

/-- The new component meets no port of `C`. -/
theorem withNeck_not_rel_new_old (C : DottedCobordism O O') (g d : ℕ) (j : Fin 2)
    (x : Port O O') : ¬ (C.withNeck g d).rel.r (newPort O O' j) (oldPort 2 x) := by
  change ¬ portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) (newPort O O' j) =
    portExt (fun x => some (C.toCobordism.cls x)) (fun _ => none) (oldPort 2 x)
  simp only [Cobordism.portExt_oldPort, Cobordism.portExt_newPort, reduceCtorEq,
    not_false_eq_true]

/-- No port of `C` lies on the component through the two new loops. -/
theorem withNeck_not_onNeck (C : DottedCobordism O O') (g d : ℕ) (x : Port O O') :
    ¬ (C.withNeck g d).toCobordism.OnNeck (oldPort 2 x) := by
  rintro (h | h)
  · exact withNeck_not_rel_new_old C g d 0 x h
  · exact withNeck_not_rel_new_old C g d 1 x h

/-- Gluing a tube to the two loops of the new component gives a closed component with one more
handle. -/
theorem neckOff_withNeck (C : DottedCobordism O O') (g d : ℕ) :
    (C.withNeck g d).neckOff = C.addClosed (g + 1) d := by
  refine ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · change (C.withNeck g d).rel.r (oldPort 2 x) (oldPort 2 y) ∨
      ((C.withNeck g d).toCobordism.OnNeck (oldPort 2 x) ∧
        (C.withNeck g d).toCobordism.OnNeck (oldPort 2 y)) ↔ C.rel.r x y
    rw [withNeck_rel_old]
    exact ⟨fun h => h.elim id fun h' => absurd h'.1 (withNeck_not_onNeck C g d x), Or.inl⟩
  · change (if (C.withNeck g d).toCobordism.OnNeck (oldPort 2 x) then _
      else (C.withNeck g d).genus (oldPort 2 x)) = C.genus x
    rw [if_neg (withNeck_not_onNeck C g d x)]
    exact Cobordism.portExt_oldPort _ _ x
  · change (if (C.withNeck g d).toCobordism.OnNeck (oldPort 2 x) then _
      else (C.withNeck g d).dots (oldPort 2 x)) = C.dots x
    rw [if_neg (withNeck_not_onNeck C g d x)]
    exact Cobordism.portExt_oldPort _ _ x
  · change C.closed + (if ∀ x, ¬ (C.withNeck g d).toCobordism.OnNeck (oldPort 2 x) then
      {((C.withNeck g d).toCobordism.neckGenus, (C.withNeck g d).neckDots)} else 0) =
      (g + 1, d) ::ₘ C.closed
    rw [if_pos (withNeck_not_onNeck C g d), add_comm, Multiset.singleton_add]
    have h1 : (C.withNeck g d).toCobordism.neckGenus = g + 1 :=
      congrArg (g + ·) (if_pos (withNeck_rel_new C g d 0 1))
    have h2 : (C.withNeck g d).neckDots = d :=
      (congrArg (d + ·) (if_pos (withNeck_rel_new C g d 0 1))).trans (add_zero d)
    rw [h1, h2]

/-- Capping off the two loops of the new component by disks gives a closed component that
carries the dots of the disks. -/
theorem capOff_withNeck (C : DottedCobordism O O') (g d : ℕ) (e : Fin 2 → ℕ) :
    (C.withNeck g d).capOff e = C.addClosed g (d + (e 0 + e 1)) := by
  have hnew : ∀ x : Port O O', (univ.filter fun j : Fin 2 =>
      newPort O O' j ∈ (C.withNeck g d).toCobordism.cls (oldPort 2 x)) = ∅ := by
    intro x
    refine filter_eq_empty_iff.2 fun j _ hj => ?_
    exact withNeck_not_rel_new_old C g d j x
      ((C.withNeck g d).rel.symm ((Cobordism.mem_cls _).1 hj))
  refine ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · exact withNeck_rel_old C g d x y
  · exact Cobordism.portExt_oldPort _ _ x
  · change (C.withNeck g d).dots (oldPort 2 x) + _ = C.dots x
    rw [hnew x, sum_empty, add_zero]
    exact Cobordism.portExt_oldPort _ _ x
  · have hfil : ((univ.image (C.withNeck g d).toCobordism.cls).filter
        fun K => ∀ x, oldPort 2 x ∉ K) = {(C.withNeck g d).toCobordism.cls (newPort O O' 0)} := by
      ext K
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        rcases Cobordism.exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩
        · exact absurd ((Cobordism.mem_cls _).2 ((C.withNeck g d).rel.refl _)) (hp x)
        · exact (C.withNeck g d).toCobordism.cls_eq_of_rel (withNeck_rel_new C g d j 0)
      · rintro rfl
        refine ⟨⟨_, rfl⟩, fun x hx => ?_⟩
        exact withNeck_not_rel_new_old C g d 0 x ((Cobordism.mem_cls _).1 hx)
    have hall : (univ.filter fun j : Fin 2 => newPort O O' j ∈
        (C.withNeck g d).toCobordism.cls (newPort O O' 0)) = univ :=
      filter_true_of_mem fun j _ => (Cobordism.mem_cls _).2 (withNeck_rel_new C g d 0 j)
    change C.closed + Multiset.map _ (Finset.val _) = (g, d + (e 0 + e 1)) ::ₘ C.closed
    rw [hfil, add_comm]
    change Multiset.map _ {_} + C.closed = _
    rw [Multiset.map_singleton, Multiset.singleton_add, hall, Fin.sum_univ_two, sup_dots_cls]
    have hg : ((C.withNeck g d).toCobordism.cls (newPort O O' 0)).sup (C.withNeck g d).genus =
        g := Cobordism.sup_genus_cls (C.withNeck g d).toCobordism (newPort O O' 0)
    rw [hg]
    rfl

end DottedCobordism

namespace Cob3Dotl

variable {k : ℕ} (R : Type) [CommRing R] {O O' : Smoothing k}

/-- The quotient functor onto `Cob3Dotl R k` commutes with the multiplication by scalars. -/
theorem map_smul (r : R) {X Y : Free R (Cob3Dot k)} (f : X ⟶ Y) :
    (CategoryTheory.Quotient.functor (dottedRel R k)).map (r • f) =
      r • (CategoryTheory.Quotient.functor (dottedRel R k)).map f :=
  rfl

/-- A formal combination of dotted cobordisms listed in `dottedGen` vanishes in
`Cob3Dotl R k`. -/
theorem map_eq_zero_of_mem_dottedGen {x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'}
    (hx : x ∈ dottedGen R O O') : (CategoryTheory.Quotient.functor (dottedRel R k)).map x = 0 := by
  have h : dottedRel R k x 0 := by
    refine AddSubgroup.subset_closure ⟨O, O', 𝟙 _, x, 𝟙 _, hx, ?_⟩
    rw [sub_zero, Category.comp_id, Category.id_comp]
  exact (CategoryTheory.Quotient.sound (dottedRel R k) h).trans
    ((CategoryTheory.Quotient.functor (dottedRel R k)).map_zero _ _)

/-- Relation (a): a dotted cobordism with a closed sphere without dots is zero. -/
theorem homMk_eq_zero_of_sphere (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed) :
    Cob3Dotl.homMk R C = 0 :=
  map_eq_zero_of_mem_dottedGen R (Or.inl ⟨C, h, rfl⟩)

/-- Relation (b): a closed sphere with one dot may be removed. -/
theorem homMk_addClosed_zero_one (C : DottedCobordism O O') :
    Cob3Dotl.homMk R (C.addClosed 0 1) = Cob3Dotl.homMk R C := by
  have h := map_eq_zero_of_mem_dottedGen R (k := k) (O := O) (O' := O')
    (Or.inr (Or.inl ⟨C, rfl⟩))
  rw [Functor.map_sub, sub_eq_zero] at h
  exact h

/-- Relation (c): a dotted cobordism with a component with boundary that carries at least two
dots is zero. -/
theorem homMk_eq_zero_of_two_le_dots (C : DottedCobordism O O') (p : Port O O')
    (h : 2 ≤ C.dots p) : Cob3Dotl.homMk R C = 0 :=
  map_eq_zero_of_mem_dottedGen R (Or.inr (Or.inr (Or.inl ⟨C, Or.inl ⟨p, h⟩, rfl⟩)))

/-- Relation (c): a dotted cobordism with a closed component that carries at least two dots is
zero. -/
theorem homMk_eq_zero_of_two_le_closed (C : DottedCobordism O O') (c : ℕ × ℕ)
    (hc : c ∈ C.closed) (h : 2 ≤ c.2) : Cob3Dotl.homMk R C = 0 :=
  map_eq_zero_of_mem_dottedGen R (Or.inr (Or.inr (Or.inl ⟨C, Or.inr ⟨c, hc, h⟩, rfl⟩)))

/-- Relation (d), neck cutting: a dotted cobordism `D` capped by a tube on its two new loops is
the sum of `D` capped by two disks of which the first carries a dot and of `D` capped by two
disks of which the second carries a dot. -/
theorem homMk_neck_comp (D : DottedCobordism (O.addLoops 2) O') :
    Cob3Dotl.homMk R ((DottedCobordism.neck O).comp D) =
      Cob3Dotl.homMk R ((DottedCobordism.caps O ![1, 0]).comp D) +
        Cob3Dotl.homMk R ((DottedCobordism.caps O ![0, 1]).comp D) := by
  have h := map_eq_zero_of_mem_dottedGen R (k := k) (O := O) (O' := O')
    (Or.inr (Or.inr (Or.inr ⟨D, rfl⟩)))
  rw [Functor.map_sub, Functor.map_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- Neck cutting in closed form: gluing a tube to the two new loops of `D` gives the sum of the
two ways of capping them off by two disks of which one carries a dot. -/
theorem homMk_neckOff (D : DottedCobordism (O.addLoops 2) O') :
    Cob3Dotl.homMk R D.neckOff =
      Cob3Dotl.homMk R (D.capOff ![1, 0]) + Cob3Dotl.homMk R (D.capOff ![0, 1]) := by
  rw [← DottedCobordism.neck_comp, ← DottedCobordism.caps_comp, ← DottedCobordism.caps_comp]
  exact homMk_neck_comp R D

/-- The morphism of `Cob3Dotl R k` given by a formal combination of dotted cobordisms. -/
theorem map_eq_sum_homMk (c : DottedCobordism O O' →₀ R) :
    (CategoryTheory.Quotient.functor (dottedRel R k)).map (X := Cob3Dot.freeOf R O)
      (Y := Cob3Dot.freeOf R O') c = c.sum fun C r => r • Cob3Dotl.homMk R C := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    exact (CategoryTheory.Quotient.functor (dottedRel R k)).map_zero _ _
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (h := fun C r => r • Cob3Dotl.homMk R C) (fun _ => zero_smul R _)
      fun _ _ _ => add_smul _ _ _, ← hf, ← hg]
    exact (CategoryTheory.Quotient.functor (dottedRel R k)).map_add
  | single C r =>
    rw [Finsupp.sum_single_index (h := fun C r => r • Cob3Dotl.homMk R C) (zero_smul R _)]
    have h1 : (Finsupp.single C r : DottedCobordism O O' →₀ R) =
        r • Finsupp.single C (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact map_smul R r (X := Cob3Dot.freeOf R O) (Y := Cob3Dot.freeOf R O')
      (Cob3Dot.freeMk R C)

/-- Every morphism of `Cob3Dotl R k` is an `R`-linear combination of dotted cobordisms. -/
theorem exists_eq_sum_homMk (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    ∃ c : DottedCobordism O O' →₀ R, f = c.sum fun C r => r • Cob3Dotl.homMk R C := by
  obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor (dottedRel R k)).map_surjective
    (X := Cob3Dot.freeOf R O) (Y := Cob3Dot.freeOf R O') f
  exact ⟨c, map_eq_sum_homMk R c⟩

/-- To prove a property of all morphisms of `Cob3Dotl R k` between two smoothings, it suffices
to prove it for zero, for the dotted cobordisms, for sums and for multiples. -/
theorem hom_induction {P : (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') → Prop} (zero : P 0)
    (homMk : ∀ C : DottedCobordism O O', P (Cob3Dotl.homMk R C))
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : R) f, P f → P (r • f))
    (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') : P f := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_homMk R f
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    exact zero
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (h := fun C r => r • Cob3Dotl.homMk R C) (fun _ => zero_smul R _)
      fun _ _ _ => add_smul _ _ _]
    exact add _ _ hf hg
  | single C r =>
    rw [Finsupp.sum_single_index (h := fun C r => r • Cob3Dotl.homMk R C) (zero_smul R _)]
    exact smul r _ (homMk C)

/-- A handle on a closed component may be traded for two copies of the component with one more
dot. -/
theorem homMk_addClosed_succ (C : DottedCobordism O O') (g d : ℕ) :
    Cob3Dotl.homMk R (C.addClosed (g + 1) d) = (2 : R) • Cob3Dotl.homMk R (C.addClosed g (d + 1)) := by
  rw [← DottedCobordism.neckOff_withNeck, homMk_neckOff, DottedCobordism.capOff_withNeck,
    DottedCobordism.capOff_withNeck, two_smul]
  rfl

/-- A closed component of genus `g` with `d` dots evaluates to the scalar `2 ^ g` when
`g + d = 1`, that is, for a sphere with one dot and for a torus without dots, and to zero
otherwise. -/
theorem homMk_addClosed (C : DottedCobordism O O') (g d : ℕ) :
    Cob3Dotl.homMk R (C.addClosed g d) =
      (if g + d = 1 then (2 : R) ^ g else 0) • Cob3Dotl.homMk R C := by
  induction g generalizing d with
  | zero =>
    rcases Nat.lt_trichotomy d 1 with hd | hd | hd
    · have hd0 : d = 0 := by omega
      subst hd0
      rw [if_neg (by omega), zero_smul]
      exact homMk_eq_zero_of_sphere R _ (Multiset.mem_cons_self _ _)
    · subst hd
      rw [if_pos rfl, pow_zero, one_smul]
      exact homMk_addClosed_zero_one R C
    · rw [if_neg (by omega), zero_smul]
      exact homMk_eq_zero_of_two_le_closed R _ (0, d) (Multiset.mem_cons_self _ _) hd
  | succ g ih =>
    rw [homMk_addClosed_succ, ih (d + 1), smul_smul]
    congr 1
    by_cases h : g + (d + 1) = 1
    · rw [if_pos h, if_pos (by omega), pow_succ, mul_comm]
    · rw [if_neg h, if_neg (by omega), mul_zero]

end Cob3Dotl

end BarNatan
