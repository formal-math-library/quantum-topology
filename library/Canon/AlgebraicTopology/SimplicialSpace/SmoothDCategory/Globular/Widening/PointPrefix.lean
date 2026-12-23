import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory

namespace GlobularPointPrefix

/-- The bisimplex `m = ([0], [1])`, whose globular map `ψ_m` collapses the second slot.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
def bisimplex : Multisimplex 2 := ![⦋0⦌, ⦋1⦌]

/-- `m̂ ≠ m` for `m = ([0], [1])`: its second slot goes to `[0]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
theorem globularize_bisimplex_ne : Multisimplex.globularize bisimplex ≠ bisimplex := by
  intro h
  have h1 : Multisimplex.globularize bisimplex 1 = ⦋0⦌ := by
    simp only [Multisimplex.globularize]
    exact if_pos ⟨0, by decide, rfl⟩
  have h2 := congrFun h 1
  rw [h1] at h2
  exact absurd (congrArg SimplexCategory.len h2) (by simp [bisimplex])

/-- (1) The declaration at the prefix `A = Discrete Unit`: `Y_c ⊠ ψ_m`, `m = ([0], [1])`, lies in
`S_glob` on `Discrete Unit × Δ^{×2}`.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.6, p. 11.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
theorem mem_globularLocalizers_point :
    Multisimplex.globularGenerators (Discrete Unit) 2
      ((Functor.prod' (Prod.fst _ _) (Prod.snd _ _)).whiskerLeft
        ((externalProductBifunctor (Discrete Unit) (Multisimplex 2)ᵒᵖ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr (⟨()⟩ : Discrete Unit)))
            (Multisimplex.globularMap bisimplex)))) :=
  MorphismProperty.ofHoms.mk
    (⟨⟨()⟩, ⟨Arrow.mk (Multisimplex.globularMap bisimplex),
      MorphismProperty.ofHoms.mk bisimplex⟩⟩ :
      Discrete Unit × {f : Arrow ((Multisimplex 2)ᵒᵖ ⥤ SSet.{0}) //
        (MorphismProperty.ofHoms fun m : Multisimplex 2 => Multisimplex.globularMap m) f.hom})

/-- In `Γᵒᵖ` the objects `⟨0⟩` and `⟨1⟩` are not isomorphic (one point against two).

See more: Grady–Pavlov, Extended field theories are local, §2.1.2, p. 7.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
theorem finPointed_zero_not_iso_one : IsEmpty ((FinPointed.of 0 : FinPointed) ≅ FinPointed.of 1) :=
  ⟨fun e => by
    let e' := (inducedFunctor (fun n : ℕ => Pointed.of (none : Option (Fin n)))).mapIso e
    have h0 : ∀ x : Option (Fin 0), x = none := fun x => by
      cases x with
      | none => rfl
      | some a => exact a.elim0
    have h1 : e'.hom.toFun (e'.inv.toFun (some (0 : Fin 1))) = some 0 :=
      congrArg (fun f : Pointed.of (none : Option (Fin 1)) ⟶ Pointed.of none =>
        f.toFun (some (0 : Fin 1))) e'.inv_hom_id
    rw [h0 (e'.inv.toFun (some (0 : Fin 1)))] at h1
    have h3 : (some (0 : Fin 1) : Option (Fin 1)) = none := h1.symm.trans e'.hom.map_point
    exact Option.some_ne_none _ h3⟩

/-- (2) Widened to `Discrete Unit`, the non-smooth prefix, read literally, fails: it is not equivalent to
`Γᵒᵖ` (in `Discrete Unit` all objects are isomorphic, in `Γᵒᵖ` not).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.8, p. 12.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
theorem point_not_equiv_finPointed : IsEmpty (Discrete Unit ≌ FinPointed) :=
  ⟨fun e => by
    have hs : ∀ a b : Discrete Unit, a = b := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ => rfl
    exact finPointed_zero_not_iso_one.false ((e.counitIso.app _).symm ≪≫
      e.functor.mapIso (eqToIso (hs _ _)) ≪≫ e.counitIso.app _)⟩

/-- (2) Read literally, the smooth prefix of the notation is refuted at `Discrete Unit`: it is not equivalent to
`Cartᵒᵖ × Γᵒᵖ`.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.6, p. 11.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
theorem point_not_equiv_cart_finPointed :
    IsEmpty (Discrete Unit ≌ CartesianSpaceᵒᵖ × FinPointed) :=
  ⟨fun e => by
    have hs : ∀ a b : Discrete Unit, a = b := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ => rfl
    let a := (e.functor.obj ⟨()⟩).1
    exact finPointed_zero_not_iso_one.false ((Prod.snd _ _).mapIso
      ((e.counitIso.app (a, FinPointed.of 0)).symm ≪≫
        e.functor.mapIso (eqToIso (hs _ _)) ≪≫ e.counitIso.app (a, FinPointed.of 1)))⟩

/-- The printed case: at `A = Cartᵒᵖ × Γᵒᵖ` the declaration is `≤ globularLocalizingSet d`, by that
set's definition alone.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.7, p. 12.
Catalogue: qt-not-the-set-s-glob-of-globular-localizing-morphisms. -/
theorem globularLocalizers_printed_le (d : ℕ) :
    Multisimplex.globularGenerators (CartesianSpaceᵒᵖ × FinPointed) d ≤
      SmoothMultisimplicialPresheaf.globularLocalizingSet d :=
  le_sup_right

end GlobularPointPrefix

end CategoryTheory
