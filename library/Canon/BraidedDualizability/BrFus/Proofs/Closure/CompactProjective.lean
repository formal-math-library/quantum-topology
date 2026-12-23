import Canon.Lemmas.PrTensor.RightExact
import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Canon.PrTensor.CompactProjective

/-!
# Compact projectives in ind-completions of finite semisimple categories

In the ind-completion of a finite semisimple category every object is projective, so the simple
objects, being compact, are compact projective; there are finitely many of them and every object is
a coproduct of them. So the category has enough compact projectives.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace BraidedDualizability.Closure

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M]

/-- A compact object of the ind-completion of a finite semisimple category is compact
projective. -/
theorem isCompactProjective_of_isFinitelyPresentable [Abelian M] [Linear k M]
    [Canon.IsIndFiniteSemisimple k M] {c : M} (hc : IsFinitelyPresentable.{u} c) :
    PrTensor.IsCompactProjective k c :=
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  have := Canon.IsIndFiniteSemisimple.projective k c
  PrTensorLemmas.preservesColimits_linearCoyoneda_of_preservesFiniteColimits k c hc
    (PrTensorLemmas.preservesFiniteColimits_linearCoyoneda_of_projective k c)

variable [Preadditive M] [Linear k M]

/-- The ind-completion of a finite semisimple category has enough compact projectives: the simple
objects. -/
theorem hasEnoughCompactProjectives_of_ind
    (h : ∃ h : Canon.IsAbelianCategory M, letI := h.abelian; Canon.IsIndFiniteSemisimple k M) :
    PrTensor.HasEnoughCompactProjectives k M := by
  obtain ⟨hab, hM⟩ := h
  let _ := hab.abelian
  have := hM.finite_simpleClass
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Canon.SimpleClass M)
  let G : ULift.{u} (Fin n) → M := fun i => (e.symm i.down).rep
  refine ⟨Canon.IsIndFiniteSemisimple.hasColimits k, ULift.{u} (Fin n), G, fun i => ?_,
    top_unique fun X _ => ?_⟩
  · exact isCompactProjective_of_isFinitelyPresentable
      (hM.isFinitelyPresentable_simple _ inferInstance)
  · obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := hM.exists_simple_cofan X
    refine ObjectProperty.colimitsClosure.of_isoClosure a ?_
    refine ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of (Discrete ι))
      { diag := Discrete.functor f
        ι := c.ι
        isColimit := hc } fun j => ?_
    have := hf j.as
    obtain ⟨i⟩ := Canon.IsIndFiniteSemisimple.nonempty_iso_rep (f j.as)
    refine ObjectProperty.colimitsClosure.of_isoClosure i ?_
    refine ObjectProperty.colimitsClosure.of_mem _ ?_
    rw [ObjectProperty.ofObj_iff]
    exact ⟨⟨e (Canon.SimpleClass.mk (f j.as))⟩, by simp [G]⟩

end BraidedDualizability.Closure
