/-
A sphere with holes does not vanish modulo the local relations.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs

/-!
# Closing a sphere with holes

A connected surface of genus zero without seams and dots is closed by discs on all its circles,
one of them with one dot, to a sphere with one dot, of value one.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_ne_zero_of_sphere`.
-/

namespace ClarkMorrisonWalker

open CategoryTheory Sum DottedDiscs

variable {S T : DisorientedSmoothing}

/-- A connected surface of genus zero without dots between smoothings without marks, one of which
has a circle, is not zero over a ring that maps to the field with two elements. -/
theorem DisCob.ofSurface_ne_zero_of_sphere {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)
    [IsEmpty S.Source] [IsEmpty S.Sink] [Finite S.Circle] [IsEmpty T.Source] [IsEmpty T.Sink]
    [Finite T.Circle] [hne : Nonempty (S.Circle ⊕ T.Circle)] (Y : DisorientedSurface S T)
    [Subsingleton Y.Region] (hχ : Y.eulerChar = 2 - Nat.card (S.Circle ⊕ T.Circle))
    (hd : ∀ r, Y.dots r = 0) :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ≠ 0 := by
  classical
  intro h0
  obtain ⟨c₀⟩ := hne
  have := Fintype.ofFinite S.Circle
  have := Fintype.ofFinite T.Circle
  let d : S.Circle → ℕ := fun c => if (inl c : S.Circle ⊕ T.Circle) = c₀ then 1 else 0
  let d' : T.Circle → ℕ := fun c => if (inr c : S.Circle ⊕ T.Circle) = c₀ then 1 else 0
  let B := cups d
  let L := caps d'
  let Z := (B.comp Y).comp L
  have hv : ClosedValue.cobordismValue
      (((DisorientedCobordism.mk (cups d)).comp (DisorientedCobordism.mk Y)).comp
        (DisorientedCobordism.mk (caps d'))) = 1 := by
    let r₀ : Y.Region := Y.regionOf (Sum.elim inl (fun c => inr (inl c)) c₀)
    let top : Z.Component := Z.compOf (Quot.mk _ (inl (Quot.mk _ (inr r₀))))
    have hz : ∀ p : Z.Component, p = top := fun p => Quot.inductionOn p fun r =>
      Quot.inductionOn r fun x => by
        rcases x with x | x
        · induction x using Quot.ind with
          | mk x =>
            refine congrArg (fun y => Z.compOf (Quot.mk _ (inl y))) ?_
            rcases x with x | x
            · refine (Quot.sound (.inl ⟨x, rfl, rfl⟩)).trans
                (congrArg (fun y => Quot.mk _ (inr y)) ?_)
              exact Subsingleton.elim _ _
            · exact congrArg (fun y => Quot.mk _ (inr y)) (Subsingleton.elim x r₀)
        · refine congrArg Z.compOf (Quot.sound (.inl ⟨x, ?_, rfl⟩) :
            (Quot.mk _ (inl (Quot.mk _ (inr r₀))) : Z.Region) = Quot.mk _ (inr x)).symm
          refine congrArg inl ?_
          exact congrArg (fun y => Quot.mk (B.RegionJoined Y) (inr y)) (Subsingleton.elim _ _)
    have hall : ∀ (p : Z.Component) r, Z.compOf r = p := fun p r => (hz _).trans (hz p).symm
    have hsum : ∑ᶠ r, Z.dots r = 1 := by
      refine (DisorientedSurface.finsum_fiberSum (Sum.elim (B.comp Y).dots L.dots)
        (Quot.mk ((B.comp Y).RegionJoined L))).trans ?_
      have := Fintype.ofFinite (B.comp Y).Region
      have := Fintype.ofFinite L.Region
      have := Fintype.ofFinite B.Region
      have := Fintype.ofFinite Y.Region
      have hBY : ∑ᶠ r, (B.comp Y).dots r = ∑ c, d c := by
        refine (DisorientedSurface.finsum_fiberSum (Sum.elim B.dots Y.dots)
          (Quot.mk (B.RegionJoined Y))).trans ?_
        rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, hd, Finset.sum_const_zero, add_zero]
        exact (finsum_eq_sum_of_fintype _).symm.trans (finsum_eq_sum_of_fintype (α := S.Circle) _)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← finsum_eq_sum_of_fintype, hBY, ← finsum_eq_sum_of_fintype (α := L.Region)]
      show ∑ c, d c + ∑ᶠ c : T.Circle, d' c = 1
      rw [finsum_eq_sum_of_fintype, ← Fintype.sum_sum_type fun x => if x = c₀ then 1 else 0]
      simp
    refine if_pos ⟨?_, fun p => ?_⟩
    · show Z.eulerChar = 2 * (Nat.card Z.Component : ℤ)
      rw [Nat.card_eq_one_iff_exists.2 ⟨top, hz⟩, DisorientedSurface.eulerChar_comp,
        DisorientedSurface.eulerChar_comp, hχ, DisorientedSurface.eulerChar,
        DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry,
        DisorientedSurface.natCard_entry]
      show ∑ᶠ _r : S.Circle, (1 : ℤ) - ((Nat.card PEmpty + Nat.card S.Source : ℕ) : ℤ) +
        (2 - (Nat.card (S.Circle ⊕ T.Circle) : ℤ)) +
        (∑ᶠ _r : T.Circle, (1 : ℤ) - ((Nat.card T.Sink + Nat.card PEmpty : ℕ) : ℤ)) = _
      simp [finsum_eq_sum_of_fintype]
      ring
    · show Z.dotsOn p = 1
      rw [← hsum]
      simp only [DisorientedSurface.dotsOn, fiberSum, hall p, if_true]
  refine DisCob.ofCobordism_notMem_ofDegree (R := R) ω (n := 1) one_ne_zero _ hv ?_
  rw [← DisCob.ofCobordism_comp, ← DisCob.ofCobordism_comp]
  show (_ ≫ DisCob.ofSurface Y) ≫ _ ∈ _
  rw [h0, Limits.comp_zero, Limits.zero_comp]
  exact Submodule.zero_mem _

end ClarkMorrisonWalker
