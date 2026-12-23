/-
The degree of the flips of circles and of the twists, in the undotted category.
-/
import Canon.Bridge.Proofs.BarNatan.Twist
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Basic

/-!
# The degree of flips and twists

Reading a cobordism without ends in the other part of the library keeps its degree, so homogeneous
combinations go to homogeneous morphisms.  The flip of a circle is a combination of degree zero,
and so are the entries of a twist.

## Main results

* `BarNatan.degree_otherCob`, `BarNatan.toUndotted_map_mem_homDegree`;
* `BarNatan.flipCircles_mem_homDegree`;
* `Canon.LinkHomology.twistEntry_mem_homDegree`.
-/

noncomputable section

open CategoryTheory

namespace BarNatan

open Canon.BarNatan (UndottedCob)
open Cobordism

variable {O O' : Smoothing 0}

/-- Reading a cobordism in the other part of the library keeps its degree. -/
theorem degree_otherCob (C : Cobordism O O') : (otherCob C).degree = C.degree := by
  classical
  have hdots : ((otherCob C).components.map Canon.BarNatan.ComponentData.dots).sum = 0 :=
    Multiset.sum_eq_zero fun d hd => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
      exact isUndotted_otherCob C p hp
  rw [Canon.BarNatan.Cobordism.degree, hdots, otherCob_components, Multiset.map_add,
    Multiset.sum_add, Nat.cast_zero, mul_zero, sub_zero, Cobordism.degree]
  congr 1
  · rw [Cobordism.otherOpen, Multiset.map_map, Finset.sum_eq_multiset_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun K hK => ?_)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (show K ∈ Finset.univ.image C.cls from hK)
    exact (C.degree_otherPiece_cls x).trans (by rw [Cobordism.weight, sup_genus_cls])
  · rw [Cobordism.otherClosed, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun g _ => ?_)
    simp [surfacePiece]

/-- A homogeneous combination goes to a morphism of its degree. -/
theorem toUndotted_map_mem_homDegree {d : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'}
    (hf : f ∈ Cob3l.homogeneous O O' d) :
    toUndotted.map f ∈ UndottedCob.homDegree ℤ d _ _ := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨C, hC, rfl⟩ := hf
    exact Submodule.subset_span ⟨otherCob C, isUndotted_otherCob C,
      (degree_otherCob C).trans hC, Subtype.ext (toUndotted_map_homMk C).symm⟩
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Functor.map_add]; exact add_mem ha hb
  | neg a _ ha => rw [Functor.map_neg]; exact neg_mem ha

/-- A disk, a punctured torus and cylinders have degree zero together. -/
theorem degree_flipCut (O : Smoothing 0) (l : O.Loop) : (flipCut O l).degree = 0 := by
  classical
  set f := loopLabel (O := O) (O' := O) (flipLabel O l)
  let g : O.Loop ⊕ Unit → Finset (Port O O) := fun a => Finset.univ.filter fun p => f p = a
  have hsurj : ∀ a, ∃ p, f p = a := fun a => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 ((image_flipLabel O l).ge (Finset.mem_univ a))
    exact ⟨.inr x, hx⟩
  have hinj : Function.Injective g := fun a b h => by
    obtain ⟨p, hp⟩ := hsurj a
    have hmem : p ∈ g a := Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩
    rw [h] at hmem
    exact hp.symm.trans (Finset.mem_filter.1 hmem).2
  have hcls : ∀ p, (flipCut O l).cls p = g (f p) := fun p => by
    ext q
    rw [mem_cls, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ q, Eq.symm h⟩, fun h => h.2.symm⟩
  have himg : Finset.univ.image (flipCut O l).cls = Finset.univ.image g := by
    ext K
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hcls]
    exact ⟨fun ⟨p, h⟩ => ⟨f p, h⟩, fun ⟨a, h⟩ => (hsurj a).elim fun p hp => ⟨p, hp ▸ h⟩⟩
  have hpair : ∀ y, y ≠ l → g (.inl y) = {.inr (.inl y), .inr (.inr y)} := fun y hy => by
    ext p
    rcases p with i | q | q
    · exact i.elim0
    · simp [g, f, loopLabel, flipLabel, eq_comm]
    · by_cases hq : q = l <;> simp [g, f, loopLabel, flipLabel, hq, Ne.symm hy]
  have hdisk : g (.inl l) = {.inr (.inl l)} := by
    ext p
    rcases p with i | q | q
    · exact i.elim0
    · simp [g, f, loopLabel, flipLabel]
    · by_cases hq : q = l <;> simp [g, f, loopLabel, flipLabel, hq]
  have htorus : g (.inr ()) = {.inr (.inr l)} := by
    ext p
    rcases p with i | q | q
    · exact i.elim0
    · simp [g, f, loopLabel, flipLabel]
    · by_cases hq : q = l <;> simp [g, f, loopLabel, flipLabel, hq]
  rw [Cobordism.degree, himg, Finset.sum_image hinj.injOn, Fintype.sum_sum_type,
    Finset.sum_eq_single l, Fintype.sum_unique fun a : Unit => _]
  · simp [partWeight, pointCount_eq_zero, circleCount_eq_card, hdisk, htorus, flipCut, surf,
      loopLabel, flipLabel]
  · intro y _ hy
    simp [partWeight, pointCount_eq_zero, circleCount_eq_card, hpair y hy, flipCut, surf,
      loopLabel, flipLabel, hy]
  · simp

/-- The flip of a set of loops has degree zero. -/
theorem toUndotted_map_flipSet_mem (O : Smoothing 0) (S : Finset O.Loop) :
    toUndotted.map (flipSet O S) ∈ UndottedCob.homDegree ℤ 0 _ _ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [flipSet_empty, CategoryTheory.Functor.map_id]
    exact UndottedCob.id_mem_homDegree _
  | insert l S hl ih =>
    rw [flipSet_insert hl, Functor.map_comp]
    have h : toUndotted.map (flipLoop O l) ∈ UndottedCob.homDegree ℤ 0 _ _ := by
      rw [flipLoop, Functor.map_sub, CategoryTheory.Functor.map_id]
      exact sub_mem (UndottedCob.id_mem_homDegree _) (toUndotted_map_mem_homDegree
        (AddSubgroup.subset_closure ⟨flipCut O l, degree_flipCut O l, rfl⟩))
    exact zero_add (0 : ℤ) ▸ UndottedCob.comp_mem_homDegree h ih

/-- The flip of a set of circles has degree zero. -/
theorem flipCircles_mem_homDegree (S : Canon.BarNatan.Smoothing 0) (A : Finset S.Circle) :
    flipCircles S A ∈ UndottedCob.homDegree ℤ 0 _ _ := by
  have key : ∀ {T U : Canon.BarNatan.Smoothing 0} (h : U = T)
      (x : (⟨T⟩ : UndottedCob ℤ 0) ⟶ ⟨T⟩), x ∈ UndottedCob.homDegree ℤ 0 _ _ →
        eqToHom (congrArg UndottedCob.mk h) ≫ x ≫ eqToHom (congrArg UndottedCob.mk h.symm) ∈
          UndottedCob.homDegree ℤ 0 _ _ := fun {_ _} h x hx => by
    subst h
    simpa using hx
  exact key (otherSmoothing_circleLoops S).symm _ (toUndotted_map_flipSet_mem _ _)

end BarNatan

namespace Canon.LinkHomology

/-- The twist at a state has degree zero. -/
theorem twistEntry_mem_homDegree {D : LinkDiagram}
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (δ : MarkedPoint D.toUnorientedDiagram → Bool) (B : Finset (Fin D.numCrossings)) :
    twistEntry hD δ B ∈ _root_.Canon.BarNatan.UndottedCob.homDegree ℤ 0 _ _ :=
  Submodule.smul_mem _ _ (_root_.BarNatan.flipCircles_mem_homDegree _ _)

end Canon.LinkHomology

end
