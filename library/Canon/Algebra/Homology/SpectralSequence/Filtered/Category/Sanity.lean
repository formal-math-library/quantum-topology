import Canon.Algebra.Homology.SpectralSequence.Filtered.Category
import Canon.Algebra.Homology.SpectralSequence.Filtered.Functoriality.Sanity

/-!
# Tests for the category of filtered chain complexes

The forgetful functor to chain complexes is faithful and not full, each `E⁰_p` is a functor on
filtered complexes, an isomorphism of filtered complexes carries `F_pA` onto `G_pB`, and a map
whose chain map is an isomorphism need not be one: the category is not balanced, and two
filtrations of one complex can give filtered complexes that are not isomorphic. No condition on
the filtration is built in: a filtered complex need not be exhaustive.
-/

namespace ChainComplex.FilteredChainComplex.Sanity

open CategoryTheory ChainComplex.Filtration ChainComplex.Filtration.Sanity
  ChainComplex.Filtration.FunctorialitySanity

universe u

/-- A chain complex with its filtration by degree. -/
def ofByDegree {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{u} R) ℤ) :
    FilteredChainComplex R :=
  ⟨A, byDegree A⟩

/-- The filtration of a chain complex all of whose terms are zero. -/
def botFiltration {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{u} R) ℤ) :
    A.Filtration where
  piece _ _ := ⊥
  mono _ _ _ _ := le_rfl
  map_d _ _ _ x hx := by
    rw [(Submodule.mem_bot R).1 hx, map_zero]
    exact zero_mem _

/-- The functor from filtered chain complexes to chain complexes that forgets the filtration. -/
def forget (R : Type u) [Ring R] : FilteredChainComplex R ⥤ ChainComplex (ModuleCat.{u} R) ℤ where
  obj X := X.X
  map φ := φ.toHom

/-- The associated graded complex `E⁰_p`, as a functor on filtered chain complexes. -/
noncomputable def grFunctor (R : Type u) [Ring R] (p : ℤ) :
    FilteredChainComplex R ⥤ ChainComplex (ModuleCat.{u} R) ℤ where
  obj X := X.F.gr p
  map φ := Hom.grMap φ p
  map_id _ := grMap_id p
  map_comp φ ψ := grMap_comp φ ψ p

section General

variable {R : Type u} [Ring R]

/-- The forgetful functor is faithful: a map of filtered complexes is its chain map. -/
theorem forget_faithful : (forget R).Faithful :=
  ⟨fun h => Hom.ext h⟩

/-- An isomorphism of filtered chain complexes carries `F_pA` onto `G_pB`: an element lies in
`F_pA` exactly when its image lies in `G_pB`. -/
theorem mem_piece_iff_of_isIso {X Y : FilteredChainComplex R} (φ : X ⟶ Y) [IsIso φ] (p n : ℤ)
    (x : X.X.X n) : (φ.toHom.f n).hom x ∈ Y.F.piece p n ↔ x ∈ X.F.piece p n := by
  refine ⟨fun h => ?_, φ.map_piece p n x⟩
  have h1 := (inv φ).map_piece p n _ h
  have h2 : (φ ≫ inv φ).toHom = (𝟙 X : X ⟶ X).toHom := congrArg Hom.toHom (IsIso.hom_inv_id φ)
  have h3 : ((inv φ).toHom.f n).hom ((φ.toHom.f n).hom x) = x :=
    congrArg (fun g : X.X ⟶ X.X => (g.f n).hom x) h2
  rwa [h3] at h1

end General

/-- No condition on the filtration is built in: a filtered chain complex need not be exhaustive.
In `twoComplex` with the zero filtration, the terms do not exhaust degree `0`. -/
theorem exists_iSup_piece_ne_top :
    ∃ (X : FilteredChainComplex ℤ) (n : ℤ), ⨆ p, X.F.piece p n ≠ ⊤ := by
  refine ⟨⟨twoComplex, botFiltration twoComplex⟩, 0, fun h => ?_⟩
  have h1 : (coord 0).symm 1 ∈ ⨆ _ : ℤ, (⊥ : Submodule ℤ (twoComplex.X 0)) :=
    h ▸ Submodule.mem_top
  rw [iSup_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h1
  exact one_ne_zero h1

/-- The identity of `twoComplex`, from the one-step filtration moved up by one to the one-step
filtration, is a map of filtered complexes whose chain map is an isomorphism, and it is not an
isomorphism of filtered complexes. -/
theorem not_isIso_ofLE :
    ∃ (X Y : FilteredChainComplex ℤ) (φ : X ⟶ Y), IsIso ((forget ℤ).map φ) ∧ ¬ IsIso φ := by
  refine ⟨⟨twoComplex, shift (oneStep twoComplex) 1⟩, ⟨twoComplex, oneStep twoComplex⟩,
    ofLE fun p n => (oneStep twoComplex).mono (by omega) n,
    (inferInstance : IsIso (𝟙 twoComplex)), fun h => ?_⟩
  have h1 := (mem_piece_iff_of_isIso
    (X := ⟨twoComplex, shift (oneStep twoComplex) 1⟩) (Y := ⟨twoComplex, oneStep twoComplex⟩)
    (ofLE fun p n => (oneStep twoComplex).mono (by omega) n) 0 0 ((coord 0).symm 1)).1
    (by
      rw [oneStep_piece_of_nonneg twoComplex le_rfl 0]
      exact Submodule.mem_top)
  have h2 : (coord 0).symm 1 ∈ (oneStep twoComplex).piece (0 - 1) 0 := h1
  rw [oneStep_piece_of_neg twoComplex (by omega) 0, Submodule.mem_bot,
    LinearEquiv.map_eq_zero_iff] at h2
  exact one_ne_zero h2

/-- Filtered complexes on the same chain complex need not be isomorphic: `twoComplex` with the
one-step filtration and with the one-step filtration moved up by one are not, since an
isomorphism would carry `F_0A = A` into `0`. -/
theorem exists_isEmpty_iso :
    ∃ X Y : FilteredChainComplex ℤ, Nonempty (X.X ≅ Y.X) ∧ IsEmpty (X ≅ Y) := by
  refine ⟨⟨twoComplex, oneStep twoComplex⟩, ⟨twoComplex, shift (oneStep twoComplex) 1⟩,
    ⟨Iso.refl _⟩, ⟨fun e => ?_⟩⟩
  have h1 := (mem_piece_iff_of_isIso e.hom 0 0 ((coord 0).symm 1)).2
    (by
      rw [oneStep_piece_of_nonneg twoComplex le_rfl 0]
      exact Submodule.mem_top)
  have h2 : (e.hom.toHom.f 0).hom ((coord 0).symm 1) ∈ (oneStep twoComplex).piece (0 - 1) 0 := h1
  rw [oneStep_piece_of_neg twoComplex (by omega) 0, Submodule.mem_bot] at h2
  have h3 : (e.hom ≫ e.inv).toHom = (𝟙 _ : (⟨twoComplex, oneStep twoComplex⟩ :
      FilteredChainComplex ℤ) ⟶ _).toHom := congrArg Hom.toHom e.hom_inv_id
  have h4 : (e.inv.toHom.f 0).hom ((e.hom.toHom.f 0).hom ((coord 0).symm 1)) = (coord 0).symm 1 :=
    congrArg (fun g : twoComplex ⟶ twoComplex => (g.f 0).hom ((coord 0).symm 1)) h3
  rw [h2, map_zero] at h4
  exact one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h4.symm)

/-- The forgetful functor is not full: the identity of `twoComplex` is no map of filtered
complexes from the one-step filtration to the one-step filtration moved up by one. -/
theorem not_forget_full : ¬ (forget ℤ).Full := by
  intro h
  obtain ⟨φ, hφ⟩ := h.map_surjective
    (X := ⟨twoComplex, oneStep twoComplex⟩) (Y := ⟨twoComplex, shift (oneStep twoComplex) 1⟩)
    (𝟙 twoComplex)
  exact not_exists_toHom_eq_id ⟨φ, hφ⟩

/-- The functor `E⁰_p` on filtered complexes takes the filtration by degree of `A` to a complex
that is `A_p` in degree `p`. -/
theorem grFunctor_obj_ofByDegree {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{u} R) ℤ)
    (p : ℤ) : Nonempty ((((grFunctor R p).obj (ofByDegree A)).X p) ≃ₗ[R] A.X p) :=
  byDegree_gr_self A p

end ChainComplex.FilteredChainComplex.Sanity
