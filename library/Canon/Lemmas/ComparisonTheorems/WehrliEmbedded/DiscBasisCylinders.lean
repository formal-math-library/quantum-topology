/-
Cylinders beside a dotted cobordism.
-/
import Canon.Lemmas.BarNatan.DisjointUnion
import Canon.Lemmas.BarNatan.DottedCap

/-!
# Cylinders beside a dotted cobordism

A tube or some disks above a dotted cobordism `C` may be put below it: the new loops are then
continued upwards by cylinders beside `C`.  So a local change at the top of a stack of cobordisms
is one at the bottom of another stack.

## Main definitions and results

* `ComparisonTheorems.WehrliEmbedded.withCylinders n C`: the dotted cobordism `C` beside `n` cylinders.
* `ComparisonTheorems.WehrliEmbedded.comp_neck`: a tube above `C` is a tube below `C` and cylinders.
* `ComparisonTheorems.WehrliEmbedded.comp_caps`: the same for disks.
* `ComparisonTheorems.WehrliEmbedded.addClosed_comp`, `ComparisonTheorems.WehrliEmbedded.comp_addClosed`: a
  closed component of a stack.
-/

open BarNatan

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- New loops beside a smoothing may be written on the left or on the right. -/
def loopsIso (n : ℕ) (O : Smoothing k) :
    (((Smoothing.circles 0).addLoops n).union O).Iso (O.addLoops n) :=
  ⟨fun _ => rfl, (Equiv.sumCongr (@Equiv.emptySum (Fin 0) (Fin n) inferInstance)
    (Equiv.refl O.Loop)).trans (Equiv.sumComm _ _)⟩

/-- A cobordism beside `n` cylinders. -/
def cylindersBeside (n : ℕ) (C : Cobordism O O') : Cobordism (O.addLoops n) (O'.addLoops n) :=
  ((Cobordism.id ((Smoothing.circles 0).addLoops n)).disjointUnion C).transport
    (loopsIso n O) (loopsIso n O')

variable {n : ℕ}

/-- A cap cobordism is a product beside surfaces bounded by the new loops. -/
theorem transport_capOn (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ) :
    ((Cobordism.capOn (Smoothing.circles 0) lab g).disjointUnion (Cobordism.id O)).transport
      (Smoothing.emptyUnion O) (loopsIso n O) = Cobordism.capOn O lab g := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · change _ ↔ Cobordism.capLabel O lab x = Cobordism.capLabel O lab y
    rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases Cobordism.capPort_cases y with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [Cobordism.capLabel_inl, Cobordism.capLabel_inr_inl, Cobordism.capLabel_oldLoop,
        Cobordism.capLabel_newLoop, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
      first
      | exact Sum.inl_injective.eq_iff
      | exact (Sum.inr_injective.comp Sum.inl_injective).eq_iff
      | exact (Sum.inr_injective.comp Sum.inr_injective).eq_iff
      | exact iff_of_false id id
      | exact iff_of_false (fun h => nomatch h) id
  · rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl

/-- Surfaces bounded by new loops above a cobordism may be put below it. -/
theorem comp_capOn (C : Cobordism O O') (lab : Fin n → Fin n) (g : Fin n → ℕ) :
    C.comp (Cobordism.capOn O' lab g) = (Cobordism.capOn O lab g).comp (cylindersBeside n C) := by
  conv_lhs => rw [← Cobordism.transport_emptyUnion C]
  rw [← transport_capOn O', ← transport_capOn O, cylindersBeside, ← Cobordism.transport_comp,
    ← Cobordism.transport_comp, Cobordism.disjointUnion_comp, Cobordism.disjointUnion_comp,
    Cobordism.id_comp, Cobordism.comp_id, Cobordism.id_comp, Cobordism.comp_id]

/-- A dotted cobordism beside `n` cylinders without dots. -/
def withCylinders (n : ℕ) (C : DottedCobordism O O') :
    DottedCobordism (O.addLoops n) (O'.addLoops n) :=
  { cylindersBeside n C.toCobordism with
    dots := (cylindersBeside n { C.toCobordism with
      genus := C.dots, genus_congr := C.dots_congr }).genus
    dots_congr := (cylindersBeside n { C.toCobordism with
      genus := C.dots, genus_congr := C.dots_congr }).genus_congr
    closed := C.closed }

/-- Replacing dots by handles is compatible with adding cylinders. -/
theorem weigh_withCylinders (N : ℕ) (C : DottedCobordism O O') :
    (withCylinders n C).weigh N = cylindersBeside n (C.weigh N) := by
  refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) (zero_add _).symm
  change Sum.elim (fun _ => 0) C.genus (unionSide _ _ _ _ _) +
    N * Sum.elim (fun _ => 0) C.dots (unionSide _ _ _ _ _) =
      Sum.elim (fun _ => 0) (C.weigh N).genus (unionSide _ _ _ _ _)
  generalize unionSide _ _ _ _ _ = u
  rcases u with u | u
  · simp
  · rfl

/-- **Disks above a dotted cobordism may be put below it.** -/
theorem comp_caps (C : DottedCobordism O O') (d : Fin n → ℕ) :
    C.comp (DottedCobordism.caps O' d) =
      (DottedCobordism.caps O d).comp (withCylinders n C) :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    rw [DottedCobordism.weigh_comp, DottedCobordism.weigh_comp, DottedCobordism.weigh_caps,
      DottedCobordism.weigh_caps, weigh_withCylinders, comp_capOn]

/-- **A tube above a dotted cobordism may be put below it.** -/
theorem comp_neck (C : DottedCobordism O O') :
    C.comp (DottedCobordism.neck O') = (DottedCobordism.neck O).comp (withCylinders 2 C) :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    rw [DottedCobordism.weigh_comp, DottedCobordism.weigh_comp, DottedCobordism.weigh_neck,
      DottedCobordism.weigh_neck, weigh_withCylinders, comp_capOn]

/-! ### Closed components -/

/-- A closed component of a dotted cobordism stays one when another is placed atop. -/
theorem addClosed_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') (g d : ℕ) :
    (C.addClosed g d).comp C' = (C.comp C').addClosed g d :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) <| by
    change (g, d) ::ₘ C.closed + C'.closed + _ = (g, d) ::ₘ (C.closed + C'.closed + _)
    rw [Multiset.cons_add, Multiset.cons_add]
    rfl

/-- A closed component of a dotted cobordism stays one when it is placed atop another. -/
theorem comp_addClosed (C : DottedCobordism O O') (C' : DottedCobordism O' O'') (g d : ℕ) :
    C.comp (C'.addClosed g d) = (C.comp C').addClosed g d :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) <| by
    change C.closed + (g, d) ::ₘ C'.closed + _ = (g, d) ::ₘ (C.closed + C'.closed + _)
    rw [Multiset.add_cons, Multiset.cons_add]
    rfl

end ComparisonTheorems.WehrliEmbedded
