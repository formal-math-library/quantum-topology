import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# Extraordinary inverse images along smooth maps of pure relative dimension

Over the part of `Y` of dimension `m` a scheme smooth of relative dimension `d` over `Y` has
dimension `d + m`.  So along such a map `f^!` is the derived inverse image shifted by `d`.

## Main results

* `ClassicalLanglands.eq_add_of_mem_dimensionPairLocus`.
* `ClassicalLanglands.shriekPullbackSmoothIso`: `f^! ≅ Lf^*[d]`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] (d : ℕ) [SmoothOfRelativeDimension d f.left]

omit [Smooth Y.hom] in
/-- Along a map smooth of relative dimension `d` the dimensions differ by `d`. -/
theorem eq_add_of_mem_dimensionPairLocus {p : ℕ × ℕ} {x : X.left}
    (hx : x ∈ dimensionPairLocus f p) : p.1 = d + p.2 := by
  obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 hx.2
  change Y.left.Opens at V
  have hV : SmoothOfRelativeDimension p.2 (V.ι ≫ Y.hom) := hV
  refine dimensionLocus_unique hx.1 (Opens.mem_sSup.2 ⟨f.left ⁻¹ᵁ V, ?_, hxV⟩)
  show SmoothOfRelativeDimension (d + p.2) ((f.left ⁻¹ᵁ V).ι ≫ X.hom)
  have h₁ : SmoothOfRelativeDimension d (f.left ∣_ V) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_morphismRestrict f.left V).flip ‹_›
  have e : (f.left ⁻¹ᵁ V).ι ≫ X.hom = (f.left ∣_ V) ≫ V.ι ≫ Y.hom := by
    rw [morphismRestrict_ι_assoc, Over.w]
  rw [e]
  exact smoothOfRelativeDimension_comp (n := d) (m := p.2) (hf := h₁) (hg := hV) _ _

variable [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`f^! ≅ Lf^*[d]` along a map smooth of relative dimension `d`.** -/
def shriekPullbackSmoothIso :
    shriekPullback f ≅ derivedInverseImage f ⋙ shiftFunctor _ (d : ℤ) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  letI : ∀ p, HasDerivedCategory (SheafOfModules.{u}
      (restrictSheafRing (dimensionPairLocus f p) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  Functor.isoWhiskerLeft (derivedInverseImage f)
    (componentShiftCongr (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f)
      (fun p hp => by
        obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
        show (p.1 : ℤ) - p.2 = d
        rw [eq_add_of_mem_dimensionPairLocus f d hx]
        push_cast
        ring) ≪≫
      componentShiftConstIso _ _ _)

end ClassicalLanglands
