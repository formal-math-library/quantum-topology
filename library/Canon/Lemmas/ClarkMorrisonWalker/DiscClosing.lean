/-
Two dotted discs on a circle close to a sphere.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.ClarkMorrisonWalker.Discs

/-!
# Closing a dotted disc by a dotted disc

A disc over a circle followed by a disc under it is a sphere with the dots of both, so the discs
with no dot and with one dot pair to the matrix with one off the diagonal.  Over the Gaussian
integers at `ω = i` the two discs over a circle are therefore independent.

## Main results

* `ClarkMorrisonWalker.Discs.cupClass_comp_cap`;
* `ClarkMorrisonWalker.Discs.cupClass_independent`.
-/

noncomputable section

namespace ClarkMorrisonWalker.Discs

open CategoryTheory Sum DisorientedSurface

local instance : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)

/-- Two discs close to the sphere with the dots of both. -/
theorem cup_comp_cap_isHomeomorphic (d e : ℕ) :
    ((cup d).comp (cap e)).IsHomeomorphic
      (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 0 (d + e)) := by
  let : Fintype (cup d).Region := (inferInstance : Fintype Unit)
  let : Fintype (cap e).Region := (inferInstance : Fintype Unit)
  let : Fintype (circle.Source × Bool) := (inferInstance : Fintype (PEmpty × Bool))
  refine comp_isHomeomorphic_of (fun a => (a.elim PEmpty.elim PEmpty.elim : PEmpty.{1}))
    PEmpty.elim (fun _ => ()) (fun _ => inl ()) (fun m => (m.elim PEmpty.elim PEmpty.elim : PEmpty.{1}).elim)
    (fun _ => rfl) (fun _ _ => rfl) (fun z => z.elim) (fun _ => rfl)
    (fun a => (a.elim PEmpty.elim PEmpty.elim : PEmpty.{1}).elim) ?_
    (fun m => isEmptyElim m) (fun m => isEmptyElim m) (fun _ => rfl) (fun _ => rfl)
    (fun z => z.elim) (fun z => z.elim) ?_ ?_
  · rintro (u | u)
    exacts [rfl, (Quot.sound (.inl ⟨(), rfl, rfl⟩)).symm]
  · intro r
    refine Eq.trans ?_ (congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show 2 - 2 * (0 : ℤ) - (Nat.card PEmpty + Nat.card PEmpty : ℕ) =
      (∑ _a : Unit, (1 : ℤ)) + (∑ _a : Unit, (1 : ℤ)) - ∑ _x : PEmpty × Bool, 1
    simp
  · intro r
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show d + e = (∑ _a : Unit, d) + ∑ _a : Unit, e
    simp

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **A disc followed by a disc** is the empty surface if there is one dot and zero otherwise. -/
theorem cupClass_comp_cap (d e : ℕ) :
    (cupClass d : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of circle) ≫
        DisCob.ofSurface (cap e) =
      if d + e = 1 then 𝟙 _ else 0 := by
  rw [show cupClass d = DisCob.ofSurface (cup d) from rfl,
    SplitSlide.ofSurface_comp (cup_comp_cap_isHomeomorphic d e)]
  exact CircleMorphisms.ofSurface_sphere_dots (d + e)

/-- **The two discs over a circle are independent** over the Gaussian integers at `ω = i`. -/
theorem cupClass_independent {a b : GaussianInt}
    (h : a • (cupClass 0 : (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶
        DisCob.of circle) + b • cupClass 1 = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ e, a * (if 0 + e = 1 then 1 else 0) + b * (if 1 + e = 1 then 1 else 0) = 0 := by
    intro e
    refine (DisCob.smul_id_empty_eq_zero_iff _).1 ?_
    have := congrArg (· ≫ DisCob.ofSurface (cap e)) h
    simp only [Preadditive.add_comp, Linear.smul_comp, cupClass_comp_cap, Limits.zero_comp] at this
    rw [add_smul, mul_smul, mul_smul]
    convert this using 3 <;> split_ifs <;> simp
  exact ⟨by simpa using key 1, by simpa using key 0⟩

end ClarkMorrisonWalker.Discs

end
