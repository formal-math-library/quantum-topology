import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary

/-!
# Quasi-isomorphisms of tuples over one algebra compose

A map of tuples over one algebra along a bijection of the positions that is given by
quasi-isomorphisms position by position is a quasi-isomorphism, and every one has this form, so
quasi-isomorphisms of tuples over one algebra are closed under composition.

## Main results

* `DerivedGeometry.ModuleTuple.isQuasiIso_of_maps_eq`: the criterion.
* `DerivedGeometry.ModuleTuple.IsQuasiIso.comp`: composition.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A map along a bijection of positions given by quasi-isomorphisms of modules is a
quasi-isomorphism of tuples. -/
theorem isQuasiIso_of_maps_eq {m n : FinPtd.{u}} {M : Fin m.card → DGModule R.obj}
    {N : Fin n.card → DGModule R.obj} (f : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩)
    [IsIso f.indexHom] (src : Fin n.card → Fin m.card)
    (hsrc : ∀ j, fibre f.indexHom j = {src j}) (g : ∀ j, M (src j) ⟶ N j)
    (hg : ∀ j, DGModule.quasiIsomorphisms R.obj (g j))
    (hf : ∀ j x, (f.maps j).toFun x = (g j).toLinearMap (x (src j)).val) : IsQuasiIso f := by
  refine ⟨inferInstance, fun a j haj l => ?_⟩
  obtain rfl : a = src j := Finset.mem_singleton.1 ((hsrc j) ▸ mem_fibre.2 haj)
  have hs : ∀ (x : (M (src j)).carrier) (hx : x ∈ (M (src j)).deg l),
      (f.maps j).single (src j) l x hx = (g j).toLinearMap x := fun x hx => by
    refine (hf j _).trans ?_
    simp
  obtain ⟨h₁, h₂⟩ := hg j l
  refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx (hs x hx.1 ▸ hb)⟩
  obtain ⟨x, hx, hxy⟩ := h₁ y hy
  exact ⟨x, hx, (hs x hx.1).symm ▸ hxy⟩

/-- Quasi-isomorphisms of tuples over one algebra compose. -/
theorem IsQuasiIso.comp {m n o : FinPtd.{u}} {M : Fin m.card → DGModule R.obj}
    {N : Fin n.card → DGModule R.obj} {P : Fin o.card → DGModule R.obj}
    {f : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩}
    {g : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, o, P⟩} (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (hfA : f.algHom = 𝟙 R) (hgA : g.algHom = 𝟙 R) : IsQuasiIso (f ≫ g) := by
  obtain ⟨sf, hsf, qf, hqf, ef⟩ := exists_unaryHom_of_isQuasiIso f hfA hf
  obtain ⟨sg, hsg, qg, hqg, eg⟩ := exists_unaryHom_of_isQuasiIso g hgA hg
  have := hf.1
  have := hg.1
  have : IsIso (f ≫ g).indexHom := inferInstanceAs (IsIso (f.indexHom ≫ g.indexHom))
  refine isQuasiIso_of_maps_eq (f ≫ g) (fun j => sf (sg j)) (fun j => ?_)
    (fun j => qf (sg j) ≫ qg j)
    (fun j => (DGModule.quasiIsomorphisms R.obj).comp_mem _ _ (hqf _) (hqg j)) fun j x => ?_
  · ext a
    rw [mem_fibre, Finset.mem_singleton]
    constructor
    · intro h
      have h' : (f.indexHom a).bind g.indexHom = some j := h
      obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 h'
      obtain rfl : b = sg j := Finset.mem_singleton.1 (hsg j ▸ mem_fibre.2 hb')
      exact Finset.mem_singleton.1 (hsf (sg j) ▸ mem_fibre.2 hb)
    · rintro rfl
      have hb : f.indexHom (sf (sg j)) = some (sg j) :=
        mem_fibre.1 ((hsf _).symm ▸ Finset.mem_singleton_self _)
      have hb' : g.indexHom (sg j) = some j :=
        mem_fibre.1 ((hsg _).symm ▸ Finset.mem_singleton_self _)
      exact (congrArg (fun o => o.bind g.indexHom) hb).trans hb'
  · refine (congrArg (fun G : (⟨R, n, N⟩ : ModuleTuple.{u} k) ⟶ ⟨R, o, P⟩ =>
      ((f ≫ G).maps j).toFun x) eg).trans ?_
    refine (comp_unaryHom_maps (X := ⟨R, n, N⟩) (Y := ⟨R, o, P⟩) _ _ sg hsg _ f j x).trans ?_
    exact congrArg (qg j).toLinearMap
      (congrArg (fun G : (⟨R, m, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ =>
        (G.maps (sg j)).toFun x) ef)

end DerivedGeometry.ModuleTuple
