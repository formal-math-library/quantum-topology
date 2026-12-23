/-
Associativity of the operations of planar arc diagrams on the categories `Cob3l`.
-/
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# Associativity of the operations of planar arc diagrams on cobordisms

For planar arc diagrams `E i` placed into the holes of a planar arc diagram `D`, the operation
of the substituted diagram `D.subst E` on the categories `Cob3l` is the composite of the
operations of the `E i` and of `D`, through isomorphisms that are natural in all families of
morphisms.

## Main results

* `BarNatan.ArcDiagram.coblNested`: the composite of the operations of the `E i` and of `D`.
* `BarNatan.ArcDiagram.exists_coblOp_subst_iso`: the associativity of the operations.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- The composite of the operations of planar arc diagrams `E i` and of a planar arc diagram
`D` with holes the outer circles of the `E i`: a family of objects indexed by the holes of all
the `E i` is placed into these holes, and the results into the holes of `D`. -/
noncomputable def coblNested (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable) :
    (∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) ⥤ Cob3l k :=
  Functor.pi' (fun i =>
    Functor.pi' (fun j => Pi.eval (fun x : Σ i, κ i => Cob3l (ls x.1 x.2)) ⟨i, j⟩) ⋙
      (E i).coblOp (hE i)) ⋙ D.coblOp hD

/-- The functor `coblNested` sends a family `X` of objects to the value of the operation of `D` on
the values of the operations of the `E i` on the parts of `X`. -/
theorem coblNested_obj (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (X : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) :
    (D.coblNested hD E hE).obj X =
      (D.coblOp hD).obj fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩ :=
  rfl

/-- The functor `coblNested` sends a family `f` of morphisms to the value of the operation of `D` on
the values of the operations of the `E i` on the parts of `f`. -/
theorem coblNested_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    {X Y : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)} (f : ∀ x, X x ⟶ Y x) :
    (D.coblNested hD E hE).map (f : X ⟶ Y) =
      (D.coblOp hD).map (X := fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩)
        (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Y ⟨i, j⟩)
        fun i => ((E i).coblOp (hE i)).map (X := fun j => X ⟨i, j⟩) (Y := fun j => Y ⟨i, j⟩)
          fun j => f ⟨i, j⟩ :=
  rfl

omit [Fintype ι] [∀ i, Fintype (κ i)] in
/-- Replacing one component of a family indexed by the holes of all the `E i`, read hole by
hole of `D`. -/
theorem update_sigma_apply {A : (Σ i, κ i) → Type*} (f : ∀ x, A x) (i₀ : ι) (j₀ : κ i₀)
    (g : A ⟨i₀, j₀⟩) (j : κ i₀) :
    Function.update f ⟨i₀, j₀⟩ g ⟨i₀, j⟩ =
      Function.update (β := fun j => A ⟨i₀, j⟩) (fun j => f ⟨i₀, j⟩) j₀ g j := by
  by_cases h : j = j₀
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (by cases h'; rfl)]

/-- The composite of the operations is additive in each hole. -/
theorem isSlotAdditive_coblNested (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable) :
    IsSlotAdditive (D.coblNested hD E hE) := by
  rintro X Y f ⟨i₀, j₀⟩ g h
  have key : ∀ g' : X ⟨i₀, j₀⟩ ⟶ Y ⟨i₀, j₀⟩,
      (D.coblNested hD E hE).map (Function.update f ⟨i₀, j₀⟩ g' : X ⟶ Y) =
        (D.coblOp hD).map (X := fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩)
          (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Y ⟨i, j⟩)
          (Function.update
            (fun i => ((E i).coblOp (hE i)).map (X := fun j => X ⟨i, j⟩) (Y := fun j => Y ⟨i, j⟩)
              fun j => f ⟨i, j⟩) i₀
            (((E i₀).coblOp (hE i₀)).map (X := fun j => X ⟨i₀, j⟩) (Y := fun j => Y ⟨i₀, j⟩)
              (Function.update (fun j => f ⟨i₀, j⟩) j₀ g'))) := by
    intro g'
    rw [coblNested_map]
    congr 1
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      congr 1
      funext j
      exact update_sigma_apply f i j₀ g' j
    · rw [Function.update_of_ne hi]
      congr 1
      funext j
      exact Function.update_of_ne (fun h' => hi (congrArg Sigma.fst h')) _ _
  rw [key, key, key, (E i₀).isSlotAdditive_coblOp (hE i₀)]
  exact D.isSlotAdditive_coblOp hD _ _ _ i₀ _ _

/-- **The operations of planar arc diagrams on the categories `Cob3l` are associative**: for
planar arc diagrams `E i` placed into the holes of a planar arc diagram `D`, the operation of the
substituted diagram is the composite of the operations of the `E i` and of `D`, through
isomorphisms natural in all families of morphisms. -/
theorem exists_coblOp_subst_iso (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : (D.subst E).IsDrawable) :
    ∃ ψ : ∀ X : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2),
        (D.coblOp hD).obj (fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩) ≅
          ((D.subst E).coblOp h).obj X,
      ∀ (X Y : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) (f : ∀ x, X x ⟶ Y x),
        (D.coblOp hD).map (X := fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩)
            (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Y ⟨i, j⟩)
            (fun i => ((E i).coblOp (hE i)).map (X := fun j => X ⟨i, j⟩)
              (Y := fun j => Y ⟨i, j⟩) fun j => f ⟨i, j⟩) ≫ (ψ Y).hom =
          (ψ X).hom ≫ ((D.subst E).coblOp h).map (f : X ⟶ Y) := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := D.exists_subst_map_iso E hD hE
  refine ⟨fun X => Cob3l.isoMk (ρ fun x => (X x).smoothing) (ρ' fun x => (X x).smoothing)
    (h1 _) (h2 _), fun X Y f => ?_⟩
  refine Cob3l.naturality_of_homMk (G := D.coblNested hD E hE) (G' := (D.subst E).coblOp h)
    (D.isSlotAdditive_coblNested hD E hE) ((D.subst E).isSlotAdditive_coblOp h)
    (fun X => (Cob3l.isoMk (ρ fun x => (X x).smoothing) (ρ' fun x => (X x).smoothing)
      (h1 _) (h2 _)).hom) (fun P P' C => ?_) f
  change (D.coblOp hD).map (X := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P ⟨i, j⟩))
      (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P' ⟨i, j⟩))
      (fun i => ((E i).coblOp (hE i)).map (X := fun j => Cob3l.of (P ⟨i, j⟩))
        (Y := fun j => Cob3l.of (P' ⟨i, j⟩)) fun j => Cob3l.homMk (C ⟨i, j⟩)) ≫
        Cob3l.homMk (ρ P') = Cob3l.homMk (ρ P) ≫ _
  have hE' : (fun i => ((E i).coblOp (hE i)).map (X := fun j => Cob3l.of (P ⟨i, j⟩))
      (Y := fun j => Cob3l.of (P' ⟨i, j⟩)) fun j => Cob3l.homMk (C ⟨i, j⟩)) =
      fun i => Cob3l.homMk ((E i).map fun j => C ⟨i, j⟩) :=
    funext fun i => (E i).coblOp_map (hE i) fun j => C ⟨i, j⟩
  have e₁ : (D.coblOp hD).map (X := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P ⟨i, j⟩))
      (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Cob3l.of (P' ⟨i, j⟩))
      (fun i => ((E i).coblOp (hE i)).map (X := fun j => Cob3l.of (P ⟨i, j⟩))
        (Y := fun j => Cob3l.of (P' ⟨i, j⟩)) fun j => Cob3l.homMk (C ⟨i, j⟩)) =
      Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩) := by
    rw [hE']
    exact D.coblOp_map hD _
  have e₂ : ((D.subst E).coblOp h).map (X := fun x => Cob3l.of (P x))
      (Y := fun x => Cob3l.of (P' x)) (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk ((D.subst E).map C) := (D.subst E).coblOp_map h C
  exact (congrArg (· ≫ Cob3l.homMk (ρ P')) e₁).trans ((Cob3l.homMk_comp _ _).trans
    ((congrArg Cob3l.homMk (hn P P' C).symm).trans ((Cob3l.homMk_comp _ _).symm.trans
      (congrArg (Cob3l.homMk (ρ P) ≫ ·) e₂.symm))))

end ArcDiagram

end BarNatan
