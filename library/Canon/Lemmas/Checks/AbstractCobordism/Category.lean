/-
The category of smoothings and cobordisms as a category of curves and surfaces.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.Checks.AbstractCobordism.Composition
import Canon.Lemmas.Checks.AbstractCobordism.Realisation

/-!
# The category of abstract cobordisms

The records of cobordisms between smoothings stand for compact oriented surfaces.  So the category
`Cob³(B)` of un-embedded cobordisms lies in the category of all compact oriented curves and
surfaces.

## Main results

* `Checks.AbstractCobordism.exists_functor_cob3`
-/

open CategoryTheory BarNatan OpenClosedTFT

namespace Checks.AbstractCobordism

/-- **The category `Cob³(B)` consists of curves and surfaces.**  The smoothings can be drawn as
curves and the cobordisms as surfaces between them, composition being gluing.  Every surface with a
vertical line over each boundary point is that of a cobordism, its record, and cobordisms with
diffeomorphic surfaces are equal. -/
theorem exists_functor_cob3 (k : ℕ) :
    ∃ (F : Cob3 k ⥤ CompactOrientedCurve) (P : ∀ O, Drawing (Cob3.smoothing O) (F.obj O)),
      F.Faithful ∧ ∀ {O O'} (W : OpenClosedBordism (F.obj O) (F.obj O')),
        (HasSides W (P O) (P O') ↔ ∃ f, F.map f = OpenClosedBordism.Hom.mk W) ∧
          ∀ f, F.map f = OpenClosedBordism.Hom.mk W →
            IsRecord W (P O) (P O') (Cob3.cob f) := by
  choose X P using fun O : Cob3 k => exists_drawing (Cob3.smoothing O)
  replace P := fun O => (P O).some
  choose W hW hWC using fun {O O' : Cob3 k} (f : O ⟶ O') =>
    exists_isRecord (P O) (P O') (Cob3.cob f)
  have key {O O' : Cob3 k} (f : O ⟶ O') {V : OpenClosedBordism (X O) (X O')}
      (hV : HasSides V (P O) (P O')) (hVf : IsRecord V (P O) (P O') (Cob3.cob f)) :
      OpenClosedBordism.Hom.mk (W f) = OpenClosedBordism.Hom.mk V :=
    OpenClosedBordism.Hom.mk_eq_mk_iff.2 ((equiv_iff_of_isRecord (hW f) hV (hWC f) hVf).2 rfl)
  let F : Cob3 k ⥤ CompactOrientedCurve := {
    obj := X
    map := fun f => OpenClosedBordism.Hom.mk (W f)
    map_id := fun O => key _ (isRecord_cylinder (P O)).1 (isRecord_cylinder (P O)).2
    map_comp := fun f g => by
      have hfg := OpenClosedBordism.isGluing_glue (W f) (W g)
      have h := isRecord_comp hfg (hW f) (hWC f) (hW g) (hWC g)
      exact (key (f ≫ g) h.1 h.2).trans (OpenClosedBordism.Hom.mk_comp_mk hfg).symm }
  have h1 {O O' : Cob3 k} {f : O ⟶ O'} {V : OpenClosedBordism (X O) (X O')}
      (h : F.map f = OpenClosedBordism.Hom.mk V) :
      HasSides V (P O) (P O') ∧ IsRecord V (P O) (P O') (Cob3.cob f) := by
    obtain ⟨d, hd⟩ := (MarkedSurface.ofBordism (W f) (P O) (P O').reverse).exists_hasDatum
    have hd' := hd.of_equiv (MarkedSurface.ofBordism_equiv (P O) (P O').reverse
      (OpenClosedBordism.Hom.mk_eq_mk_iff.1 h))
    exact (hasSides_and_isRecord_iff hd').2 ((hasSides_and_isRecord_iff hd).1 ⟨hW f, hWC f⟩)
  refine ⟨F, P, ⟨fun {O O' f g} h => (h1 h).2.unique (hWC g)⟩, fun W =>
    ⟨⟨fun h => ?_, fun ⟨f, hf⟩ => (h1 hf).1⟩, fun f hf => (h1 hf).2⟩⟩
  obtain ⟨C, hC, -⟩ := existsUnique_isRecord h
  exact ⟨C, key C h hC⟩

end Checks.AbstractCobordism
