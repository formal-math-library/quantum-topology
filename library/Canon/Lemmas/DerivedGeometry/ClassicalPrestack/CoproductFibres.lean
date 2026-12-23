import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Coproduct

/-!
# Rational points under a point of a coproduct

The morphisms from a point of a summand of a coproduct of prestacks in groupoids stay in this
summand.  So finitely many maps carry it to each rational point of the coproduct exactly when this
holds in the summand.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k} {i : ι}

/-- **The maps from a point of a summand to rational points** are finitely many over each rational
point of the coproduct exactly when they are over each rational point of the summand. -/
theorem forall_finite_coproductι_iff (a : (X' i).obj) :
    (∀ b : (coproduct X').obj, Nonempty ((coproduct X').p.obj b ≅ CommAlgCat.of k k) →
      Finite {f : (coproduct X').p.obj ((coproductι i).obj a) ⟶ (coproduct X').p.obj b //
        ∃ φ : (coproductι i).obj a ⟶ b, (coproduct X').p.map φ = f}) ↔
    ∀ b : (X' i).obj, Nonempty ((X' i).p.obj b ≅ CommAlgCat.of k k) →
      Finite {f : (X' i).p.obj a ⟶ (X' i).p.obj b // ∃ φ : a ⟶ b, (X' i).p.map φ = f} := by
  refine ⟨fun h b hb => ?_, ?_⟩
  · have := h ((coproductι i).obj b) hb
    refine Finite.of_injective (β := {f //
      ∃ φ : (coproductι i).obj a ⟶ (coproductι i).obj b, (coproduct X').p.map φ = f})
        (fun f => ⟨f.1, ?_⟩) fun f g e => Subtype.ext (congrArg (·.1) e :)
    obtain ⟨f, φ, rfl⟩ := f
    exact ⟨(coproductι i).map φ, rfl⟩
  · rintro h ⟨j, b⟩ hb
    by_cases hij : i = j
    · subst hij
      have := h b hb
      refine Finite.of_surjective (α := {f // ∃ φ : a ⟶ b, (X' i).p.map φ = f})
        (fun f => ⟨f.1, ?_⟩) ?_
      · obtain ⟨f, φ, rfl⟩ := f
        exact ⟨(coproductι i).map φ, rfl⟩
      · rintro ⟨_, ⟨e, φ⟩, rfl⟩
        exact ⟨⟨(X' i).p.map φ, φ, rfl⟩, rfl⟩
    · have : IsEmpty {f // ∃ φ : (coproductι i).obj a ⟶ (⟨j, b⟩ : (coproduct X').obj),
          (coproduct X').p.map φ = f} := ⟨fun ⟨_, φ, _⟩ => hij φ.index_eq⟩
      infer_instance

end DerivedGeometry.ClassicalPrestack
