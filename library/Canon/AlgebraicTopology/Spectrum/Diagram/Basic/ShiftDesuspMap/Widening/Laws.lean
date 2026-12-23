import Canon.AlgebraicTopology.Spectrum.Diagram.Basic.ShiftDesuspMap

universe u

namespace MatrixGroupSpectrum

variable (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))

/-- The map of a based continuous map on `(F_m A)(n)` is continuous (a map of quotients induced
by a continuous map).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
theorem continuous_shiftDesuspMap {A A' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    {a₀ : A} {a₀' : A'} (f : C(A, A')) (hf : f a₀ = a₀') (m n : ℕ) :
    Continuous (shiftDesuspMap G f hf m n) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.sumMap (Continuous.subtype_mk
    ((continuous_subtype_val.fst).prodMk ((f.continuous.comp continuous_subtype_val.snd.fst).prodMk
      continuous_subtype_val.snd.snd)) _) continuous_id))

/-- The identity of `A` acts as the identity on `(F_m A)(n)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
theorem shiftDesuspMap_id {A : Type u} [TopologicalSpace A] (a₀ : A) (m n : ℕ)
    (x : shiftDesusp G a₀ m n) : shiftDesuspMap G (ContinuousMap.id A) rfl m n x = x := by
  induction x using Quot.ind with
  | mk x => rcases x with t | ⟨⟩ <;> rfl

/-- A composite `g ∘ f` acts as the composite of the maps of `f` and `g`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
theorem shiftDesuspMap_comp {A A' A'' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace A''] {a₀ : A} {a₀' : A'} {a₀'' : A''} (f : C(A, A')) (g : C(A', A''))
    (hf : f a₀ = a₀') (hg : g a₀' = a₀'') (m n : ℕ) (x : shiftDesusp G a₀ m n) :
    shiftDesuspMap G (g.comp f) ((congrArg g hf).trans hg) m n x =
      shiftDesuspMap G g hg m n (shiftDesuspMap G f hf m n x) := by
  induction x using Quot.ind with
  | mk x => rcases x with t | ⟨⟩ <;> rfl

end MatrixGroupSpectrum
