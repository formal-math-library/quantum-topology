/-
A disc born on a circle without marks, and an empty surface, do not vanish modulo the local relations.
-/
import Canon.Lemmas.ClarkMorrisonWalker.Discs

/-!
# A born disc

Closed by a disc with one dot, a disc from a smoothing without curves to a smoothing of one circle
without marks is a sphere with one dot, of value one.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_ne_zero_of_disc`.
* `ClarkMorrisonWalker.DisCob.ofSurface_ne_zero_of_isEmpty`.
-/

namespace ClarkMorrisonWalker

open CategoryTheory Sum

variable {S T : DisorientedSmoothing}

namespace BornDisc

instance [IsEmpty S.Source] [IsEmpty S.Sink] : IsEmpty (EndMark DisorientedSmoothing.empty S) :=
  ⟨fun m => m.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim isEmptyElim isEmptyElim)⟩

instance [IsEmpty T.Source] [IsEmpty T.Sink] : IsEmpty (EndMark T DisorientedSmoothing.empty) :=
  ⟨fun m => m.elim (Sum.elim isEmptyElim isEmptyElim) (Sum.elim PEmpty.elim PEmpty.elim)⟩

/-- The surface without regions under a smoothing without curves. -/
noncomputable def bottom [IsEmpty S.Circle] [IsEmpty S.Source] [IsEmpty S.Sink] :
    DisorientedSurface DisorientedSmoothing.empty S where
  Seam := PEmpty
  Region := PEmpty
  seamOf := fun m => isEmptyElim (α := EndMark DisorientedSmoothing.empty S) m
  regionOf := Sum.elim PEmpty.elim (Sum.elim isEmptyElim fun z => z.1.elim)
  regionOf_step := fun p => (Sum.elim PEmpty.elim (Sum.elim isEmptyElim fun z => z.1.elim) p :
    PEmpty.{1}).elim
  euler r := r.elim
  dots r := r.elim
  seam_ends z := z.elim
  exists_genus r := r.elim

/-- The disc with one dot on a smoothing of one circle without marks, to nothing. -/
noncomputable def lid [Subsingleton T.Circle] [Nonempty T.Circle] [IsEmpty T.Source]
    [IsEmpty T.Sink] : DisorientedSurface T DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := Unit
  seamOf := fun m => isEmptyElim (α := EndMark T DisorientedSmoothing.empty) m
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 1
  dots _ := 1
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    obtain ⟨c⟩ := ‹Nonempty T.Circle›
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
      Nat.card_eq_one_iff_exists.2 ⟨⟨inl c, rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨p | p | ⟨z, -⟩, h⟩
      · exact Subtype.ext (congrArg inl (Subsingleton.elim p c))
      · exact p.elim
      · exact z.elim

/-- The surface without regions over a smoothing without curves. -/
noncomputable def top [IsEmpty T.Circle] [IsEmpty T.Source] [IsEmpty T.Sink] :
    DisorientedSurface T DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := PEmpty
  seamOf := fun m => isEmptyElim (α := EndMark T DisorientedSmoothing.empty) m
  regionOf := Sum.elim isEmptyElim (Sum.elim PEmpty.elim fun z => z.1.elim)
  regionOf_step := fun p => (Sum.elim isEmptyElim (Sum.elim PEmpty.elim fun z => z.1.elim) p :
    PEmpty.{1}).elim
  euler r := r.elim
  dots r := r.elim
  seam_ends z := z.elim
  exists_genus r := r.elim

end BornDisc

open BornDisc in
/-- A disc without dots from a smoothing without curves to one of one circle without marks is not
zero, over a ring that maps to the field with two elements. -/
theorem DisCob.ofSurface_ne_zero_of_disc {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)
    [IsEmpty S.Circle] [IsEmpty S.Source] [IsEmpty S.Sink] [Subsingleton T.Circle]
    [Nonempty T.Circle] [IsEmpty T.Source] [IsEmpty T.Sink] (Y : DisorientedSurface S T)
    [Subsingleton Y.Region] (hχ : Y.eulerChar = 1) (hd : ∀ r, Y.dots r = 0) :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ≠ 0 := by
  intro h0
  obtain ⟨c⟩ := ‹Nonempty T.Circle›
  let B := (bottom (S := S))
  let L := (lid (T := T))
  let Z := (B.comp Y).comp L
  have hv : ClosedValue.cobordismValue
      (((DisorientedCobordism.mk (bottom (S := S))).comp (DisorientedCobordism.mk Y)).comp
        (DisorientedCobordism.mk (lid (T := T)))) = 1 := by
    let top : Z.Component := Z.compOf (Quot.mk _ (inr ()))
    have glue : ∀ r : Y.Region,
        (Quot.mk _ (inl (Quot.mk _ (inr r))) : Z.Region) = Quot.mk _ (inr ()) := fun r => by
      rw [Subsingleton.elim r (Y.regionOf (inr (inl c)))]
      exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
    have hz : ∀ p : Z.Component, p = top := fun p => Quot.inductionOn p fun r =>
      Quot.inductionOn r fun x => by
        rcases x with x | x
        · induction x using Quot.ind with
          | mk x =>
            rcases x with x | x
            · exact (x : PEmpty).elim
            · exact congrArg Z.compOf (glue x)
        · rfl
    have hall : ∀ (p : Z.Component) r, Z.compOf r = p := fun p r => (hz _).trans (hz p).symm
    have hsum : ∑ᶠ r, Z.dots r = 1 := by
      refine (DisorientedSurface.finsum_fiberSum (Sum.elim (B.comp Y).dots L.dots)
        (Quot.mk ((B.comp Y).RegionJoined L))).trans ?_
      have := Fintype.ofFinite (B.comp Y).Region
      have hBY : ∑ᶠ r, (B.comp Y).dots r = 0 := by
        refine (DisorientedSurface.finsum_fiberSum (Sum.elim B.dots Y.dots)
          (Quot.mk (B.RegionJoined Y))).trans ?_
        refine finsum_eq_zero_of_forall_eq_zero ?_
        rintro (x | x)
        · exact (x : PEmpty).elim
        · exact hd x
      have hsplit : ∑ᶠ x, Sum.elim (B.comp Y).dots L.dots x =
          ∑ᶠ r, (B.comp Y).dots r + ∑ᶠ r, L.dots r := by
        have := Fintype.ofFinite L.Region
        simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
      rw [hsplit, hBY, zero_add]
      show ∑ᶠ _r : Unit, 1 = 1
      simp [finsum_eq_sum_of_fintype]
    refine if_pos ⟨?_, fun p => ?_⟩
    · show Z.eulerChar = 2 * (Nat.card Z.Component : ℤ)
      rw [Nat.card_eq_one_iff_exists.2 ⟨top, hz⟩, DisorientedSurface.eulerChar_comp,
        DisorientedSurface.eulerChar_comp, hχ, DisorientedSurface.eulerChar, DisorientedSurface.eulerChar,
        DisorientedSurface.natCard_entry, DisorientedSurface.natCard_entry]
      show ∑ᶠ r : PEmpty, (r.elim : ℤ) - ((Nat.card PEmpty + Nat.card S.Source : ℕ) : ℤ) + 1 +
        (∑ᶠ _r : Unit, (1 : ℤ) - ((Nat.card T.Sink + Nat.card PEmpty : ℕ) : ℤ)) = _
      norm_num [finsum_eq_sum_of_fintype]
    · show Z.dotsOn p = 1
      rw [← hsum]
      simp only [DisorientedSurface.dotsOn, fiberSum, hall p, if_true]
  refine DisCob.ofCobordism_notMem_ofDegree (R := R) ω (n := 1) one_ne_zero _ hv ?_
  rw [← DisCob.ofCobordism_comp, ← DisCob.ofCobordism_comp]
  show (_ ≫ DisCob.ofSurface Y) ≫ _ ∈ _
  rw [h0, Limits.comp_zero, Limits.zero_comp]
  exact Submodule.zero_mem _

open BornDisc in
/-- A surface without regions is not zero, over a ring that maps to the field with two elements. -/
theorem DisCob.ofSurface_ne_zero_of_isEmpty {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)
    [IsEmpty S.Circle] [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Circle] [IsEmpty T.Source]
    [IsEmpty T.Sink] (Y : DisorientedSurface S T) [IsEmpty Y.Region] :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ≠ 0 := by
  intro h0
  let B := (bottom (S := S))
  let L := (top (T := T))
  let Z := (B.comp Y).comp L
  have hreg : IsEmpty Z.Region := ⟨Quot.ind fun x => by
    rcases x with x | x
    · induction x using Quot.ind with
      | mk x =>
        rcases x with x | x
        · exact (x : PEmpty).elim
        · exact isEmptyElim x
    · exact (x : PEmpty).elim⟩
  have hcomp : IsEmpty Z.Component := ⟨Quot.ind fun r => hreg.false r⟩
  have hv : ClosedValue.cobordismValue
      (((DisorientedCobordism.mk (bottom (S := S))).comp (DisorientedCobordism.mk Y)).comp
        (DisorientedCobordism.mk (top (T := T)))) = 1 := by
    refine if_pos ⟨?_, fun p => hcomp.elim p⟩
    show Z.eulerChar = 2 * (Nat.card Z.Component : ℤ)
    rw [Nat.card_of_isEmpty, DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry,
      finsum_eq_zero_of_forall_eq_zero fun r => hreg.elim r]
    show (0 : ℤ) - ((Nat.card PEmpty + Nat.card PEmpty : ℕ) : ℤ) = _
    simp
  refine DisCob.ofCobordism_notMem_ofDegree (R := R) ω (n := 1) one_ne_zero _ hv ?_
  rw [← DisCob.ofCobordism_comp, ← DisCob.ofCobordism_comp]
  show (_ ≫ DisCob.ofSurface Y) ≫ _ ∈ _
  rw [h0, Limits.comp_zero, Limits.zero_comp]
  exact Submodule.zero_mem _

end ClarkMorrisonWalker
