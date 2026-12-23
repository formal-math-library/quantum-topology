/-
The relations S, T and 4Tu among cobordisms without dots in the category of dotted cobordisms.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.DottedRelations

/-!
# The local relations `S`, `T` and `4Tu` in the category of dotted cobordisms

In the category `BarNatan.Cob3Dotl R k` of dotted cobordisms modulo the relations (a) to (d) of
Section 11.2 of Bar-Natan's *Khovanov's homology for tangles and cobordisms*, the cobordisms
without dots satisfy the relations `S`, `T` and `4Tu`.

## Main results

* `BarNatan.Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere`: the relation `S`.
* `BarNatan.Cob3Dotl.homMk_ofCobordism_addClosed_one`: the relation `T`.
* `BarNatan.Cob3Dotl.homMk_tube_comp`: a tube that joins two of four further loops, with disks
  on the other two, is the sum of the two ways of putting a dot on one of the two disks that
  replace it.
* `BarNatan.Cob3Dotl.homMk_ofCobordism_fourTu`: the relation `4Tu`.

## Implementation notes

The relation `4Tu` follows from neck cutting, relation (d): the tube `Cobordism.tube O a b` is
the annulus on two further loops followed by the cobordism `Cobordism.spread O a b`, which
prolongs the two loops to the loops `a` and `b` among four and caps the other two by disks
(`Cobordism.neckOn_comp_spread`), and the two dotted disks followed by `Cobordism.spread O a b`
are four disks with a dot on the disk of `a`, or of `b` (`DottedCobordism.caps_comp_spread`).
So each of the four terms of `4Tu` is a sum of two terms with four disks, one of them dotted,
and the eight terms cancel in pairs.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-! ### Prolonging two further loops to two of four further loops -/

/-- The component of `Cobordism.spread O a b` through a port: as in the product cobordism for
the ports of `O`; the two further loops of the bottom lie on the components of the further loops
`a` and `b` of the top. -/
def spreadLabel (O : Smoothing k) (a b : Fin 4) :
    Port (O.addLoops 2) (O.addLoops 4) → Fin k ⊕ O.Loop ⊕ Fin 4
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl m) => Sum.inr (Sum.map id (fun j : Fin 2 => if j = 0 then a else b)
      (O.splitLoop m))
  | Sum.inr (Sum.inr m) => Sum.inr (O.splitLoop m)

/-- The cobordism from `O` with two further loops to `O` with four further loops made of the
product `O × I`, of a cylinder from the first further loop of the bottom to the further loop `a`
of the top, of a cylinder from the second to the further loop `b`, and of a disk bounded by each
of the other two further loops of the top. -/
def Cobordism.spread (O : Smoothing k) (a b : Fin 4) :
    Cobordism (O.addLoops 2) (O.addLoops 4) :=
  Cobordism.ofLabel (spreadLabel O a b)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)

namespace Cobordism

variable (O : Smoothing k) (a b : Fin 4)

/-- Through a port that is not one of the two further loops of the bottom, the component of
`Cobordism.spread O a b` is that of the cap cobordism from `O` in which each of the four further
loops of the top has its own component. -/
theorem spreadLabel_oldPort (x : Port O (O.addLoops 4)) :
    spreadLabel O a b (oldPort 2 x) = capLabel O id x := by
  rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl

/-- The two further loops of the bottom lie on the components of the further loops `a` and `b` of
the top. -/
theorem spreadLabel_newPort (j : Fin 2) :
    spreadLabel O a b (newPort O (O.addLoops 4) j) =
      Sum.inr (Sum.inr (if j = 0 then a else b)) :=
  rfl

/-- Two ports of `Cobordism.spread O a b` lie on the same component exactly when they have the same
label. -/
theorem spread_rel (p q : Port (O.addLoops 2) (O.addLoops 4)) :
    (spread O a b).rel.r p q ↔ spreadLabel O a b p = spreadLabel O a b q :=
  Iff.rfl

/-- The further loop `j` of the bottom of `spread O a b` lies on the component of a port of the
product exactly when that port is the loop of the top it is prolonged to. -/
theorem newPort_mem_cls_spread (j : Fin 2) (x : Port O (O.addLoops 4)) :
    newPort O (O.addLoops 4) j ∈ (spread O a b).cls (oldPort 2 x) ↔
      capLabel O id x = Sum.inr (Sum.inr (if j = 0 then a else b)) := by
  rw [mem_cls, spread_rel, spreadLabel_oldPort, spreadLabel_newPort]

/-- Surfaces of genera `g 0` and `g 1` on two further loops, prolonged to the further loops `a`
and `b` among four, are surfaces of these genera on `a` and `b` and disks on the other two. -/
theorem disksOn_comp_spread {a b : Fin 4} (hab : a ≠ b) (g : Fin 2 → ℕ) :
    (disksOn O g).comp (spread O a b) =
      disksOn O fun j => if j = a then g 0 else if j = b then g 1 else 0 := by
  rw [disksOn_comp]
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · change spreadLabel O a b (oldPort 2 x) = spreadLabel O a b (oldPort 2 y) ↔
      capLabel O id x = capLabel O id y
    rw [spreadLabel_oldPort, spreadLabel_oldPort]
  · change 0 + ∑ j ∈ Finset.univ.filter
        (fun j => newPort O (O.addLoops 4) j ∈ (spread O a b).cls (oldPort 2 x)), g j =
      capGenus O id (fun j => if j = a then g 0 else if j = b then g 1 else 0) x
    simp only [newPort_mem_cls_spread, zero_add, Finset.sum_filter, Fin.sum_univ_two]
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, rfl⟩
    · simp [capGenus]
    · simp [capGenus]
    · simp [capGenus]
    · simp only [capLabel_newLoop, id_eq, Sum.inr.injEq, Fin.isValue, ↓reduceIte, one_ne_zero]
      change _ = if c = a then g 0 else if c = b then g 1 else 0
      by_cases hca : c = a
      · simp [hca, hab]
      · by_cases hcb : c = b
        · simp [hcb, hab.symm]
        · simp [hca, hcb]
  · have hempty : ((Finset.univ.image (spread O a b).cls).filter
        fun K => ∀ x, oldPort 2 x ∉ K) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hK
      rcases exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩
      · exact hx x ((mem_cls _).2 ((spread O a b).rel.refl _))
      · refine hx (Sum.inr (Sum.inr (O.newLoop (if j = 0 then a else b)))) ?_
        rw [mem_cls, spread_rel, spreadLabel_oldPort, spreadLabel_newPort]
        rfl
    change (spread O a b).closed + _ = 0
    rw [hempty]
    rfl

/-- Two of four loops are equal or are both among `a` and `b` exactly when they are equal once
`b` is renamed to `a`. -/
theorem tube_join_iff : ∀ a b c c' : Fin 4,
    c = c' ∨ (c = a ∨ c = b) ∧ (c' = a ∨ c' = b) ↔
      (if c = b then a else c) = if c' = b then a else c' := by
  decide

/-- The ports of the product on the components of `spread O a b` through the two further loops
of the bottom are the further loops `a` and `b` of the top. -/
theorem onNeck_spread_oldPort (x : Port O (O.addLoops 4)) :
    (spread O a b).OnNeck (oldPort 2 x) ↔
      capLabel O id x = Sum.inr (Sum.inr a) ∨ capLabel O id x = Sum.inr (Sum.inr b) := by
  unfold OnNeck
  rw [spread_rel, spread_rel, spreadLabel_oldPort, spreadLabel_newPort, spreadLabel_newPort]
  exact or_congr eq_comm eq_comm

/-- An annulus on two further loops, prolonged to the further loops `a` and `b` among four, is
the tube that joins `a` and `b`, together with a disk on each of the other two. -/
theorem neckOn_comp_spread {a b : Fin 4} (hab : a ≠ b) :
    (neckOn O).comp (spread O a b) = tube O a b := by
  have hne : ¬ (spread O a b).rel.r (newPort O (O.addLoops 4) 0) (newPort O (O.addLoops 4) 1) := by
    rw [spread_rel, spreadLabel_newPort, spreadLabel_newPort]
    simpa using hab
  have hg : (spread O a b).neckGenus = 0 := by
    unfold neckGenus
    rw [if_neg hne]
    rfl
  rw [neckOn_comp, tube_eq_capOn]
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · change (spread O a b).rel.r (oldPort 2 x) (oldPort 2 y) ∨
        ((spread O a b).OnNeck (oldPort 2 x) ∧ (spread O a b).OnNeck (oldPort 2 y)) ↔
      capLabel O (fun j => if j = b then a else j) x =
        capLabel O (fun j => if j = b then a else j) y
    rw [spread_rel, spreadLabel_oldPort, spreadLabel_oldPort, onNeck_spread_oldPort,
      onNeck_spread_oldPort]
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases capPort_cases y with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨c', rfl⟩ <;>
      simp only [capLabel_inl, capLabel_inr_inl, capLabel_oldLoop, capLabel_newLoop,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id_eq, or_false, and_false,
        false_and, or_self]
    exact tube_join_iff a b c c'
  · change (if (spread O a b).OnNeck (oldPort 2 x) then (spread O a b).neckGenus else 0) =
      capGenus O (fun j => if j = b then a else j) (fun _ => 0) x
    rw [hg, ite_self]
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, rfl⟩ <;> rfl
  · change (spread O a b).closed +
        (if ∀ x, ¬ (spread O a b).OnNeck (oldPort 2 x) then {(spread O a b).neckGenus} else 0) = 0
    rw [if_neg fun h => h (Sum.inr (Sum.inr (O.newLoop a)))
      ((onNeck_spread_oldPort O a b _).2 (Or.inl rfl))]
    rfl

end Cobordism

namespace DottedCobordism

variable {O O' : Smoothing k}

/-- A cobordism with one more closed component, regarded as a dotted cobordism. -/
theorem ofCobordism_addClosed (C : Cobordism O O') (g : ℕ) :
    ofCobordism (C.addClosed g) = (ofCobordism C).addClosed g 0 := by
  refine ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) ?_
  change (g ::ₘ C.closed).map _ = (g, 0) ::ₘ C.closed.map _
  rw [Multiset.map_cons]

/-- A tube on two further loops, prolonged to the further loops `a` and `b` among four, is the
tube that joins `a` and `b`, together with a disk on each of the other two. -/
theorem neck_comp_spread (O : Smoothing k) {a b : Fin 4} (hab : a ≠ b) :
    (neck O).comp (ofCobordism (Cobordism.spread O a b)) = ofCobordism (Cobordism.tube O a b) :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_neck, weigh_ofCobordism, weigh_ofCobordism,
      Cobordism.neckOn_comp_spread O hab]

/-- Two dotted disks on two further loops, prolonged to the further loops `a` and `b` among
four, are four disks, those of `a` and `b` carrying the dots. -/
theorem caps_comp_spread (O : Smoothing k) {a b : Fin 4} (hab : a ≠ b) (d : Fin 2 → ℕ) :
    (caps O d).comp (ofCobordism (Cobordism.spread O a b)) =
      caps O fun j => if j = a then d 0 else if j = b then d 1 else 0 :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_caps, weigh_ofCobordism, weigh_caps,
      Cobordism.disksOn_comp_spread O hab]
    congr 1
    funext j
    split_ifs <;> simp

end DottedCobordism

namespace Cob3Dotl

variable (R : Type) [CommRing R] {O O' : Smoothing k}

/-- **The relation `S` in the category of dotted cobordisms**: a cobordism without dots that
has a closed sphere is zero. -/
theorem homMk_ofCobordism_eq_zero_of_sphere (C : Cobordism O O') (h : 0 ∈ C.closed) :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) = 0 :=
  homMk_eq_zero_of_sphere R _ (Multiset.mem_map_of_mem (fun g => (g, 0)) h)

/-- **The relation `T` in the category of dotted cobordisms**: on a cobordism without dots, a
closed torus may be traded for a factor of two. -/
theorem homMk_ofCobordism_addClosed_one (C : Cobordism O O') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism (C.addClosed 1)) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) +
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) := by
  rw [DottedCobordism.ofCobordism_addClosed, homMk_addClosed, if_pos rfl, pow_one, two_smul]

/-- A tube that joins two of four further loops, with disks on the other two, may be cut, at
the price of a dot on either of the two disks that replace it. -/
theorem homMk_tube_comp {a b : Fin 4} (hab : a ≠ b) (D : DottedCobordism (O.addLoops 4) O') :
    Cob3Dotl.homMk R ((DottedCobordism.ofCobordism (Cobordism.tube O a b)).comp D) =
      Cob3Dotl.homMk R ((DottedCobordism.caps O fun j => if j = a then 1 else 0).comp D) +
        Cob3Dotl.homMk R ((DottedCobordism.caps O fun j => if j = b then 1 else 0).comp D) := by
  have h1 : (DottedCobordism.ofCobordism (Cobordism.tube O a b)).comp D =
      (DottedCobordism.neck O).comp
        ((DottedCobordism.ofCobordism (Cobordism.spread O a b)).comp D) := by
    rw [← DottedCobordism.comp_assoc, DottedCobordism.neck_comp_spread O hab]
  have h2 : (DottedCobordism.caps O ![1, 0]).comp
      ((DottedCobordism.ofCobordism (Cobordism.spread O a b)).comp D) =
      (DottedCobordism.caps O fun j => if j = a then 1 else 0).comp D := by
    rw [← DottedCobordism.comp_assoc, DottedCobordism.caps_comp_spread O hab]
    congr 2
    funext j
    by_cases hj : j = a
    · simp [hj]
    · simp [hj]
  have h3 : (DottedCobordism.caps O ![0, 1]).comp
      ((DottedCobordism.ofCobordism (Cobordism.spread O a b)).comp D) =
      (DottedCobordism.caps O fun j => if j = b then 1 else 0).comp D := by
    rw [← DottedCobordism.comp_assoc, DottedCobordism.caps_comp_spread O hab]
    congr 2
    funext j
    by_cases hj : j = a
    · simp [hj, hab]
    · simp [hj]
  rw [h1, homMk_neck_comp, h2, h3]

/-- **The relation `4Tu` in the category of dotted cobordisms**: for a cobordism `D` without
dots with four further loops in its bottom boundary, joining the loops `0`, `1` or the loops
`2`, `3` by a tube and capping the other two by disks gives, in total, the same as joining the
loops `0`, `2` or the loops `1`, `3`. -/
theorem homMk_ofCobordism_fourTu (D : Cobordism (O.addLoops 4) O') :
    (fourTuTerms.map fun t => t.1 • Cob3Dotl.homMk R
      (DottedCobordism.ofCobordism ((Cobordism.tube O t.2.1 t.2.2).comp D))).sum = 0 := by
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, DottedCobordism.ofCobordism_comp]
  rw [homMk_tube_comp R (by decide), homMk_tube_comp R (by decide),
    homMk_tube_comp R (by decide), homMk_tube_comp R (by decide)]
  abel

end Cob3Dotl

end BarNatan
