/-
The Thom class of a product bundle and its pull-back along a section.
-/
import Canon.Lemmas.OpenCochains.Thom.Fibres

/-!
# The Thom class of a trivialised complex bundle, pulled back along a section

A class of `Y × ℂ^(m + 1)` relative to the points off the zero section which restricts on every
fibre to the class of the complex orientation is the pull-back of that class along the projection to
`ℂ^(m + 1)`.  So if a class `u` of a pair `(Q, D)` restricts to the class of the complex orientation
along every map `Φ (y, ·)` of a family `Φ : Y × ℂ^(m + 1) → Q`, then its pull-back along
`y ↦ Φ (y, f y)` is the pull-back along `f` of the class of the complex orientation.

## Main results

* `ComparisonTheorems.FramingNumber.eq_map_vectorPart`.
* `ComparisonTheorems.FramingNumber.map_eq_map_complexGenerator`.
-/

open AlgebraicTopology OpenCochains Set

namespace ComparisonTheorems.FramingNumber

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

/-- The fibre `v ↦ (y, v)` of the product bundle. -/
def productFibre (y : Y) (m : ℕ) : C(Fin (m + 1) → ℂ, Y × (Fin (m + 1) → ℂ)) :=
  ⟨fun v => (y, v), by fun_prop⟩

/-- The inclusion of a fibre sends vectors other than zero to points off the zero section. -/
theorem mapsTo_productFibre (y : Y) :
    MapsTo (productFibre y m) ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (offZeroSection Y m) :=
  fun _ h => h

/-- **The Thom class of a product bundle is unique**: it is the pull-back of the class of the
complex orientation. -/
theorem eq_map_vectorPart
    (v : relativeCohomology ℤ (Y × (Fin (m + 1) → ℂ)) ℤ (offZeroSection Y m) (2 * (m + 1)))
    (hv : ∀ y, relativeCohomology.map ℤ ℤ (2 * (m + 1)) (productFibre y m) (mapsTo_productFibre y)
      v = relativeCohomology.complexGenerator (m + 1)) :
    v = relativeCohomology.map ℤ ℤ (2 * (m + 1)) (vectorPart Y m) (mapsTo_vectorPart m)
      (relativeCohomology.complexGenerator (m + 1)) := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _
    (relativeCohomology.map ℤ ℤ (2 * (m + 1)) (vectorPart Y m) (mapsTo_vectorPart m)
      (originClass ℤ m))
  have hfib : ∀ y : Y, relativeCohomology.map ℤ ℤ (2 * (m + 1)) (productFibre y m)
      (mapsTo_productFibre y) (relativeCohomology.map ℤ ℤ (2 * (m + 1)) (vectorPart Y m)
        (mapsTo_vectorPart m) (originClass ℤ m)) = originClass ℤ m := fun y => by
    rw [relativeCohomology.map_map ℤ ℤ _ (vectorPart Y m) (productFibre y m) _ _ _
      (fun _ h => h : MapsTo ((vectorPart Y m).comp (productFibre y m))
        ({0}ᶜ : Set (Fin (m + 1) → ℂ)) {0}ᶜ)]
    exact LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ _ _ fun _ h => h) _
  rw [complexGenerator_succ, ← sub_eq_zero]
  refine (hasThomIso_trivial m η hη).eq_zero_of_fibres (j := fun y => productFibre y m)
    (fun y => mapsTo_productFibre y) (b := id) Function.surjective_id (fun _ _ => rfl)
    (fun y r hr => ?_) _ fun y => ?_
  · refine eq_zero_of_smul_originClass (m := m) ?_
    rw [← hfib y, ← hη]
    exact hr
  · refine (map_sub _ _ _).trans ?_
    rw [sub_eq_zero]
    exact ((hv y).trans (complexGenerator_succ m)).trans (hfib y).symm

variable {Q : Type} [TopologicalSpace Q] {D : Set Q}

/-- **The pull-back of a Thom class along a section of a trivialised bundle.** -/
theorem map_eq_map_complexGenerator (u : relativeCohomology ℤ Q ℤ D (2 * (m + 1)))
    (Φ : C(Y × (Fin (m + 1) → ℂ), Q)) (hΦ : MapsTo Φ (offZeroSection Y m) D)
    (hu : ∀ y, relativeCohomology.map ℤ ℤ (2 * (m + 1)) (Φ.comp (productFibre y m))
      (hΦ.comp (mapsTo_productFibre y)) u = relativeCohomology.complexGenerator (m + 1))
    (f : C(Y, Fin (m + 1) → ℂ)) {S : Set Y} (hf : MapsTo f S {0}ᶜ)
    (s : C(Y, Q)) (hs : ∀ y, s y = Φ (y, f y)) (hsS : MapsTo s S D) :
    relativeCohomology.map ℤ ℤ (2 * (m + 1)) s hsS u =
      relativeCohomology.map ℤ ℤ (2 * (m + 1)) f hf
        (relativeCohomology.complexGenerator (m + 1)) := by
  let j : C(Y, Y × (Fin (m + 1) → ℂ)) := ⟨fun y => (y, f y), by fun_prop⟩
  have hj : MapsTo j S (offZeroSection Y m) := fun y hy => hf hy
  have h := eq_map_vectorPart (relativeCohomology.map ℤ ℤ (2 * (m + 1)) Φ hΦ u) fun y => by
    rw [← hu y]
    exact relativeCohomology.map_map ℤ ℤ _ Φ (productFibre y m) _ _ _ _
  have h1 := relativeCohomology.map_map ℤ ℤ (2 * (m + 1)) Φ j hΦ hj u (hΦ.comp hj)
  have h2 := relativeCohomology.map_map ℤ ℤ (2 * (m + 1)) (vectorPart Y m) j (mapsTo_vectorPart m)
    hj (relativeCohomology.complexGenerator (m + 1)) ((mapsTo_vectorPart m).comp hj)
  rw [h] at h1
  refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ _ hsS (hΦ.comp hj)
    (ContinuousMap.ext hs)) u).trans (h1.symm.trans (h2.trans ?_))
  rfl

end ComparisonTheorems.FramingNumber
