import Canon.FurtherTheory.StolzTeichner.CohomologyRing

/-!
# The zero ring spectrum

The maps from the empty space to a ring spectrum form a ring spectrum all of whose spaces are
points, and such a ring spectrum has no homotopy groups.
-/

open CategoryTheory Opposite FurtherNotions FurtherTheory

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

variable {A : CommutativeRingSpectrum}

/-- A ring spectrum all of whose spaces are points has no homotopy groups. -/
theorem subsingleton_homotopyPiece (h : ∀ n, Subsingleton (A.obj.X n)) (k : ℤ) :
    Subsingleton (HomotopyPiece A.obj k) := by
  have key (x : HomotopyPiece A.obj k) : x = 0 := by
    obtain ⟨d, n, hd, hn, p, rfl⟩ := HomotopyPiece.exists_ofLoop x
    have := HomotopyPiece.ofLoop_transAt hd hn ⟨0, by omega⟩ p p
    rw [show GenLoop.transAt _ p p = p from GenLoop.ext _ _ fun _ => (h n).elim _ _] at this
    exact left_eq_add.1 this
  exact ⟨fun x y => (key x).trans (key y).symm⟩

variable (A) in
/-- The ring spectrum of maps from the empty space to `A`. -/
def zeroRing : CommutativeRingSpectrum :=
  (commutativeFunctionRing.obj A).obj (op (.of PEmpty))

/-- The map to the zero ring spectrum. -/
def toZeroRing : A ⟶ zeroRing A :=
  ObjectProperty.homMk
    { f _ a := ⟨fun _ => a, continuous_const.continuousGeneratedBy⟩
      continuous_f _ := MapSpace.continuous_iff.2 fun _ => continuous_fst
      f_base _ := rfl
      f_act _ _ _ := rfl
      f_σ _ _ _ _ _ _ := rfl
      f_μ _ _ _ _ _ _ := rfl
      f_ι := rfl }

instance : Subsingleton (FurtherNotions.homotopyRing.obj (zeroRing A)) :=
  ⟨fun _ _ => (homotopyGroupEquiv (zeroRing A) 0).injective
    ((subsingleton_homotopyPiece (A := zeroRing A) (fun _ => ⟨fun _ _ => MapSpace.ext fun x =>
      x.elim⟩) 0).elim _ _)⟩

end ComplementaryLemmas.SpectralScheme
