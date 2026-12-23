import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Simple objects of a Deligne product

Let `T : C × D ⥤ E` exhibit `E` as the Deligne product of two fusion categories over an
algebraically closed field.

* `TensorCat.IsDeligneProduct.simple_obj`: `T (X, Y)` is simple for simple `X` and `Y`.
* `TensorCat.IsDeligneProduct.exists_simple_retract`: every non-zero object of `E` has a
  retract `T (X, Y)` with `X` and `Y` simple.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u₁ u₂ u₃

namespace TensorCat

section Simple

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E} [IsFusion k C] [IsFusion k D]

/-- In a Deligne product of two fusion categories, every object is a finite direct sum of the
objects `T (a, b)` for representatives `a`, `b` of the classes of simple objects of the
factors. -/
theorem IsDeligneProduct.nonempty_decomposition_out (hT : IsDeligneProduct k T) (Z : E) :
    Nonempty (Decomposition
      (fun p : SimpleClass C × SimpleClass D => T.obj (p.1.out, p.2.out)) Z) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  exact hT.nonempty_decomposition SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (TensorCat.nonempty_decomposition_out k) (TensorCat.nonempty_decomposition_out k) Z

/-- In a Deligne product of two fusion categories, `T (X, Y)` is simple for simple objects `X`
and `Y`. -/
theorem IsDeligneProduct.simple_obj (hT : IsDeligneProduct k T) {X : C} {Y : D} (hX : Simple X)
    (hY : Simple Y) : Simple (T.obj (X, Y)) := by
  obtain ⟨a, ⟨ea⟩⟩ := SimpleClass.exists_nonempty_iso_out X hX
  obtain ⟨b, ⟨eb⟩⟩ := SimpleClass.exists_nonempty_iso_out Y hY
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have o : HomOrthogonal (fun p : SimpleClass C × SimpleClass D => T.obj (p.1.out, p.2.out)) :=
    hT.homOrthogonal SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
  have hs : ∀ (p : SimpleClass C × SimpleClass D)
      (f : T.obj (p.1.out, p.2.out) ⟶ T.obj (p.1.out, p.2.out)),
      ∃ c : k, f = c • 𝟙 (T.obj (p.1.out, p.2.out)) := fun p =>
    hT.exists_eq_smul_id
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.1.out inferInstance f)
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.2.out inferInstance f)
  have h1 : Simple (T.obj (a.out, b.out)) :=
    simple_of_forall_decomposition o hs hT.nonempty_decomposition_out (a, b)
      (hT.id_ne_zero (id_nonzero _) (id_nonzero _))
  exact Simple.of_iso (T.mapIso (ea.prod eb))

/-- In a Deligne product of two fusion categories, every non-zero object `Z` has a retract
`T (X, Y)` with `X` and `Y` simple: there are morphisms `g : T (X, Y) ⟶ Z` and
`p : Z ⟶ T (X, Y)` with `g ≫ p = 𝟙`. -/
theorem IsDeligneProduct.exists_simple_retract (hT : IsDeligneProduct k T) {Z : E}
    (hZ : 𝟙 Z ≠ 0) : ∃ (X : C) (Y : D) (g : T.obj (X, Y) ⟶ Z) (p : Z ⟶ T.obj (X, Y)),
      Simple X ∧ Simple Y ∧ g ≫ p = 𝟙 _ := by
  obtain ⟨DZ⟩ := hT.nonempty_decomposition_out Z
  have hn : 0 < DZ.n := by
    by_contra h0
    have h1 : DZ.n = 0 := by omega
    apply hZ
    rw [← DZ.total]
    exact Finset.sum_eq_zero fun j _ => (Fin.elim0 (h1 ▸ j))
  exact ⟨(DZ.idx ⟨0, hn⟩).1.out, (DZ.idx ⟨0, hn⟩).2.out, DZ.ι ⟨0, hn⟩, DZ.π ⟨0, hn⟩,
    inferInstance, inferInstance, DZ.ι_π ⟨0, hn⟩⟩

end Simple

end TensorCat
