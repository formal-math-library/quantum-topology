/-
Tests for the short complex of an exact couple.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.ShortComplex
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs.Sanity

/-!
# Tests for `ExactCouple.shortComplex`

* the cycles of the complex are `Ker d` and its boundaries are `Im d`, for `d = j ∘ k`; it is
  exact exactly when `Ker d = Im d`, and its homology is `Ker d / Im d`;
* if `d = 0` the complex is exact only when `E = 0`;
* values: for the couple `split ℤ ℤ`, with `d (x, y) = (y, 0)`, the complex is exact; for the
  Bockstein couple, with `E = ℤ/2` and `d = 0`, it is not.
-/

namespace ExactCoupleShortComplexSanity

open CategoryTheory ExactCoupleSanity

universe u v

section General

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- The kernel of the second map is `Ker d`: the elements `z` with `j (k z) = 0`. -/
theorem mem_ker_g_iff (z : C.E) :
    z ∈ LinearMap.ker C.shortComplex.g.hom ↔ C.j.hom (C.k.hom z) = 0 :=
  LinearMap.mem_ker

/-- The image of the first map is `Im d`: the elements `j (k e)`. -/
theorem mem_range_f_iff (z : C.E) :
    z ∈ LinearMap.range C.shortComplex.f.hom ↔ ∃ e, C.j.hom (C.k.hom e) = z :=
  LinearMap.mem_range

/-- The complex `E ⟶ E ⟶ E` is exact exactly when `Ker d = Im d`. -/
theorem exact_iff :
    C.shortComplex.Exact ↔
      ∀ z : C.E, C.differential.hom z = 0 → ∃ e : C.E, C.differential.hom e = z :=
  ShortComplex.moduleCat_exact_iff _

/-- The homology of the complex is `Ker d / Im d`, the boundaries being read in `Ker d`. -/
theorem nonempty_homology_iso :
    Nonempty (C.shortComplex.homology ≅ ModuleCat.of R (LinearMap.ker C.differential.hom ⧸
      (LinearMap.range C.differential.hom).comap (LinearMap.ker C.differential.hom).subtype)) := by
  have h : LinearMap.range C.shortComplex.moduleCatToCycles =
      (LinearMap.range C.differential.hom).comap (LinearMap.ker C.differential.hom).subtype := by
    ext z
    exact ⟨fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩, fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩⟩
  exact ⟨C.shortComplex.moduleCatHomologyIso ≪≫
    (Submodule.quotEquivOfEq _ _ h).toModuleIso⟩

/-- If `d = 0` then the complex is exact only when `E = 0`. -/
theorem subsingleton_of_exact (hd : C.differential = 0) (h : C.shortComplex.Exact) :
    Subsingleton C.E := by
  have h0 : ∀ z : C.E, z = 0 := fun z => by
    obtain ⟨e, he⟩ := (exact_iff C).1 h z (by rw [hd]; rfl)
    rw [← he, hd]
    rfl
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

end General

section Examples

/-- In the couple `split ℤ ℤ` both maps of the complex `E ⟶ E ⟶ E` are `(x, y) ↦ (y, 0)`. -/
theorem split_shortComplex_apply (x y : ℤ) :
    (split ℤ ℤ).shortComplex.f.hom ((x, y) : ℤ × ℤ) = ((y, 0) : ℤ × ℤ) ∧
      (split ℤ ℤ).shortComplex.g.hom ((x, y) : ℤ × ℤ) = ((y, 0) : ℤ × ℤ) :=
  ⟨rfl, rfl⟩

/-- For the couple `split ℤ ℤ` the complex `E ⟶ E ⟶ E` is exact: the cycles `(x, 0)` are the
boundaries `d (0, x)`. -/
theorem split_exact : (split ℤ ℤ).shortComplex.Exact := by
  rw [exact_iff]
  rintro ⟨x, y⟩ h
  have hy : y = 0 := congrArg Prod.fst (show ((y, 0) : ℤ × ℤ) = 0 from h)
  exact ⟨((0, x) : ℤ × ℤ), show ((x, 0) : ℤ × ℤ) = (x, y) by rw [hy]⟩

/-- For the Bockstein couple, in which `E = ℤ/2` and `d = 0`, the complex `E ⟶ E ⟶ E` is not
exact. -/
theorem bockstein_not_exact : ¬ bockstein.shortComplex.Exact := by
  intro h
  obtain ⟨e, he⟩ := (exact_iff bockstein).1 h (1 : ZMod 2) rfl
  have : (0 : ZMod 2) = 1 := he
  exact absurd this (by decide)

end Examples

end ExactCoupleShortComplexSanity
