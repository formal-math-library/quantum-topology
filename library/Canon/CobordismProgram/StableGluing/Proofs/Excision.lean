import Canon.Lemmas.CobordismProgram.StableGluing.Restrict

/-!
# Inclusions of spectra on levelwise subsets

## Main definitions

* `CobordismProgram.StableGluing.restrictInclusion`, `CobordismProgram.StableGluing.restrictMono`
-/

open CategoryTheory Set SequentialSpectrum

noncomputable section

namespace CobordismProgram.StableGluing


variable {Y : SequentialSpectrum.{0}} {R R' : ∀ k, Set (Y.space k)} {hb : ∀ k, Y.base k ∈ R k}
  {hR : ∀ k t y, y ∈ R k → Y.structMap k (t, y) ∈ R (k + 1)} {hb' : ∀ k, Y.base k ∈ R' k}
  {hR' : ∀ k t y, y ∈ R' k → Y.structMap k (t, y) ∈ R' (k + 1)}

/-- The inclusion of the spectrum on levelwise subsets. -/
def restrictInclusion : restrict Y R hb hR ⟶ Y where
  app _ := ⟨Subtype.val, continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The inclusion between spectra on nested levelwise subsets. -/
def restrictMono (h : ∀ n, R n ⊆ R' n) : restrict Y R hb hR ⟶ restrict Y R' hb' hR' where
  app k := ⟨inclusion (h k), continuous_inclusion (h k)⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The inclusion into a bigger subset followed by its inclusion is the inclusion. -/
theorem restrictMono_comp_inclusion (h : ∀ k, R k ⊆ R' k) :
    (restrictMono h : restrict Y R hb hR ⟶ restrict Y R' hb' hR') ≫ restrictInclusion =
      restrictInclusion :=
  rfl

end CobordismProgram.StableGluing
