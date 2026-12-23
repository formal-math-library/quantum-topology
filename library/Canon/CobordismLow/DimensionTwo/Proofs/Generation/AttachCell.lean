import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachSlots

/-!
# A larger subdiagram with a cell attached

When the new families of a larger subdiagram correspond by weak equivalences to a cell with
parameters outside its boundary, the larger subdiagram is, up to a local map, the cobase change of
the boundary with parameters, and the cell goes to the given families.

## Main results

* `CobordismLow.Local.Sub.exists_attached_cell`: the attachment with the cell exposed.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local.Sub

variable {N : ℕ} {F : Diagram N} {V W : Sub F} {d₀ : Index N} {S : SSet.{0}}
  {B : Sub (corep d₀)}

/-- **A cell attached.** The larger subdiagram is up to a local map the cobase change along the
boundary of the cell with parameters, and the cell maps to it by the given map. -/
theorem exists_attached_cell (hVW : V ≤ W)
    (hV : ∀ {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (z : (F.obj d).obj l),
      W.Mem z → V.Mem ((F.obj d).map f z) → V.Mem z)
    (φ : corep d₀ ⋙ tensorRight S ⟶ F)
    (hφ : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l), W.Mem ((φ.app d).app l z))
    (hB : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l), V.Mem ((φ.app d).app l z) ↔ B.Mem z.1)
    (hnew : ∀ d, Canon.IsWeakEquivalence (newPartMap φ hV d)) :
    ∃ (P : Diagram N) (a : V.toDiagram ⟶ P) (c : corep d₀ ⋙ tensorRight S ⟶ P)
      (e : P ⟶ W.toDiagram),
      IsPushout (lift (Functor.whiskerRight B.ι (tensorRight S) ≫ φ) V fun z ↦ (hB _).2 z.1.2)
          (Functor.whiskerRight B.ι (tensorRight S)) a c ∧
        IsLocal e ∧ a ≫ e = homOfLE hVW ∧ c ≫ e = lift φ W hφ := by
  let a₀ := lift ((preimage φ V).ι ≫ φ) V fun z ↦ z.2
  let b₀ := (preimage φ V).ι
  let j : B.toDiagram ⋙ tensorRight S ⟶ (preimage φ V).toDiagram :=
    lift (Functor.whiskerRight B.ι (tensorRight S)) (preimage φ V) fun z ↦ (hB _).2 z.1.2
  have : IsIso j := by
    have : ∀ d, IsIso (j.app d) := fun d ↦ by
      have : ∀ l, IsIso ((j.app d).app l) := fun l ↦ (isIso_iff_bijective _).2
        ⟨fun x y e ↦ Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e :))
          (congrArg (fun z ↦ z.1.2) e :), fun x ↦ ⟨(⟨x.1.1, (hB x.1).1 x.2⟩, x.1.2), rfl⟩⟩
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have sq : IsPushout j (Functor.whiskerRight B.ι (tensorRight S)) b₀ (𝟙 _) :=
    IsPushout.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  refine ⟨pushout a₀ b₀, pushout.inl a₀ b₀, 𝟙 _ ≫ pushout.inr a₀ b₀, attachComparison φ hVW hφ,
    sq.paste_horiz (IsPushout.of_hasPushout a₀ b₀),
    isLocal_of_levelwise fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_attachComparison φ hVW hV hφ hnew d),
    pushout.inl_desc _ _ _, ?_⟩
  rw [Category.id_comp]
  exact pushout.inr_desc _ _ _

end CobordismLow.Local.Sub
