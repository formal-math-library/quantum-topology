/-
Capping off the new loops of a dotted cobordism.
-/
import Canon.Lemmas.BarNatan.CapComp
import Canon.Lemmas.BarNatan.DottedComp

/-!
# Capping off new loops of a dotted cobordism

The two composites of the neck-cutting relation of dotted cobordisms, for an arbitrary dotted
cobordism `D` from a smoothing `O` with further loops to a smoothing `O'`, in closed form:

* `BarNatan.DottedCobordism.caps_comp`: the dotted disks `caps O d` placed below `D` give
  `D.capOff d`, the dotted cobordism `D` with the new loops capped off: a component gains the
  dots of the disks glued to it, and the components of `D` that meet only new loops become closed.
* `BarNatan.DottedCobordism.neck_comp`: the tube `neck O` placed below `D` gives `D.neckOff`:
  the components of `D` through the two new loops are joined into one.

Both follow from the corresponding facts for cobordisms
(`BarNatan.Cobordism.disksOn_comp`, `BarNatan.Cobordism.neckOn_comp`) by replacing every dot by
`N` handles, for all `N`.
-/

namespace BarNatan

namespace DottedCobordism

open Finset
open Cobordism (oldPort newPort)

variable {k : ℕ} {O O' : Smoothing k} {n : ℕ}

/-! ### Dotted disks on the new loops -/

/-- The dotted cobordism `D` with its `n` new bottom loops capped off by disks, the disk on the
new loop `j` carrying `d j` dots: the components of `D` are kept, the component through a new
loop `j` gains `d j` dots, and the components of `D` that meet only new loops become closed
components. -/
def capOff (D : DottedCobordism (O.addLoops n) O') (d : Fin n → ℕ) : DottedCobordism O O' where
  rel := D.rel.comap (oldPort n)
  decRel := fun x y => D.decRel (oldPort n x) (oldPort n y)
  rel_pair := fun i => D.rel_pair i
  rel_pair' := fun i => D.rel_pair' i
  genus := fun x => D.genus (oldPort n x)
  genus_congr := fun x y h => D.genus_congr _ _ h
  dots := fun x => D.dots (oldPort n x) +
    ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.toCobordism.cls (oldPort n x)), d j
  dots_congr := fun x y h => by
    have h' : D.toCobordism.rel.r (oldPort n x) (oldPort n y) := h
    rw [D.dots_congr _ _ h, D.toCobordism.cls_eq_of_rel h']
  closed := D.closed +
    (((univ.image D.toCobordism.cls).filter fun K => ∀ x, oldPort n x ∉ K).val.map
      fun K => (K.sup D.genus,
        K.sup D.dots + ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ K), d j))

/-- Replacing the dots of the dotted disks by handles gives surfaces of genera `N * d j` on the
new loops. -/
theorem weigh_caps (N : ℕ) (O : Smoothing k) (d : Fin n → ℕ) :
    (caps O d).weigh N = Cobordism.disksOn O fun j => N * d j := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) rfl
  change 0 + N * Cobordism.capGenus O id d x = Cobordism.capGenus O id (fun j => N * d j) x
  rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
  · exact (zero_add _).trans (mul_zero N)
  · exact (zero_add _).trans (mul_zero N)
  · exact (zero_add _).trans (mul_zero N)
  · exact zero_add _

/-- Replacing dots by handles is compatible with capping off the new loops. -/
theorem weigh_capOff (N : ℕ) (D : DottedCobordism (O.addLoops n) O') (d : Fin n → ℕ) :
    (D.capOff d).weigh N = (D.weigh N).capOff fun j => N * d j := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
  · change D.genus (oldPort n x) + N * (D.dots (oldPort n x) +
        ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.toCobordism.cls (oldPort n x)), d j) =
      D.genus (oldPort n x) + N * D.dots (oldPort n x) +
        ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.toCobordism.cls (oldPort n x)), N * d j
    rw [mul_add, mul_sum, add_assoc]
  · change (D.closed + _).map _ = D.closed.map _ + _
    rw [Multiset.map_add, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun K hK => ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hK).1
    change (D.toCobordism.cls p).sup D.toCobordism.genus +
        N * ((D.toCobordism.cls p).sup D.dots +
          ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.toCobordism.cls p), d j) =
      ((D.weigh N).cls p).sup (D.weigh N).genus +
        ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.toCobordism.cls p), N * d j
    rw [Cobordism.sup_genus_cls, Cobordism.sup_genus_cls, sup_dots_cls, mul_add, mul_sum,
      ← add_assoc]
    rfl

/-- The dotted disks placed below a dotted cobordism `D` give `D` with its new loops capped
off. -/
theorem caps_comp (D : DottedCobordism (O.addLoops n) O') (d : Fin n → ℕ) :
    (caps O d).comp D = D.capOff d :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_caps, Cobordism.disksOn_comp, weigh_capOff]

/-! ### A tube on two new loops -/

/-- The number of dots on the component that a tube on the two new loops makes of the components
of `D` through them. -/
def neckDots (D : DottedCobordism (O.addLoops 2) O') : ℕ :=
  D.dots (newPort O O' 0) +
    if D.rel.r (newPort O O' 0) (newPort O O' 1) then 0 else D.dots (newPort O O' 1)

/-- The dotted cobordism `D` with a tube glued to its two new bottom loops: the components of
`D` through the two new loops are joined into one component, which carries their dots and is
closed when it meets no other port; the other components of `D` are kept. -/
def neckOff (D : DottedCobordism (O.addLoops 2) O') : DottedCobordism O O' where
  rel := D.toCobordism.neckOff.rel
  decRel := D.toCobordism.neckOff.decRel
  rel_pair := D.toCobordism.neckOff.rel_pair
  rel_pair' := D.toCobordism.neckOff.rel_pair'
  genus := D.toCobordism.neckOff.genus
  genus_congr := D.toCobordism.neckOff.genus_congr
  dots := fun x => if D.toCobordism.OnNeck (oldPort 2 x) then D.neckDots else D.dots (oldPort 2 x)
  dots_congr := fun x y h => by
    have h' : D.toCobordism.neckSetoid.r (oldPort 2 x) (oldPort 2 y) := h
    rcases h' with h' | ⟨hx, hy⟩
    · by_cases hx : D.toCobordism.OnNeck (oldPort 2 x)
      · rw [if_pos hx, if_pos (Cobordism.onNeck_of_rel h' hx)]
      · rw [if_neg hx, if_neg fun hy => hx (Cobordism.onNeck_of_rel (D.rel.symm h') hy)]
        exact D.dots_congr _ _ h'
    · rw [if_pos hx, if_pos hy]
  closed := D.closed + if ∀ x, ¬ D.toCobordism.OnNeck (oldPort 2 x) then
    {(D.toCobordism.neckGenus, D.neckDots)} else 0

/-- Replacing the dots of the tube by handles gives the annulus: it has no dots. -/
theorem weigh_neck (N : ℕ) (O : Smoothing k) : (neck O).weigh N = Cobordism.neckOn O :=
  weigh_ofCobordism N _

/-- Replacing dots by handles is compatible with gluing a tube to the two new loops. -/
theorem weigh_neckOff (N : ℕ) (D : DottedCobordism (O.addLoops 2) O') :
    D.neckOff.weigh N = (D.weigh N).neckOff := by
  have hg : (D.weigh N).neckGenus = D.toCobordism.neckGenus + N * D.neckDots := by
    change D.genus (newPort O O' 0) + N * D.dots (newPort O O' 0) +
        (if D.rel.r (newPort O O' 0) (newPort O O' 1) then 1
          else D.genus (newPort O O' 1) + N * D.dots (newPort O O' 1)) =
      D.genus (newPort O O' 0) +
        (if D.rel.r (newPort O O' 0) (newPort O O' 1) then 1 else D.genus (newPort O O' 1)) +
        N * (D.dots (newPort O O' 0) +
          if D.rel.r (newPort O O' 0) (newPort O O' 1) then 0 else D.dots (newPort O O' 1))
    split_ifs <;> ring
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
  · change (if D.toCobordism.OnNeck (oldPort 2 x) then D.toCobordism.neckGenus
        else D.genus (oldPort 2 x)) +
        N * (if D.toCobordism.OnNeck (oldPort 2 x) then D.neckDots else D.dots (oldPort 2 x)) =
      if D.toCobordism.OnNeck (oldPort 2 x) then (D.weigh N).neckGenus
        else D.genus (oldPort 2 x) + N * D.dots (oldPort 2 x)
    split_ifs
    · exact hg.symm
    · rfl
  · change (D.closed + if ∀ x, ¬ D.toCobordism.OnNeck (oldPort 2 x) then
        {(D.toCobordism.neckGenus, D.neckDots)} else 0).map _ =
      D.closed.map _ + if ∀ x, ¬ D.toCobordism.OnNeck (oldPort 2 x) then
        {(D.weigh N).neckGenus} else 0
    rw [Multiset.map_add]
    congr 1
    split_ifs
    · rw [Multiset.map_singleton, hg]
    · rfl

/-- The tube placed below a dotted cobordism `D` gives `D` with a tube glued to its two new
loops. -/
theorem neck_comp (D : DottedCobordism (O.addLoops 2) O') : (neck O).comp D = D.neckOff :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_neck, Cobordism.neckOn_comp, weigh_neckOff]

end DottedCobordism

end BarNatan
