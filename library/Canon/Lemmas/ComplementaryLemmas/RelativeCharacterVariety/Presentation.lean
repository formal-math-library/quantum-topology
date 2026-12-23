/-
Representations of the groupoid of a marked surface and generators of the groupoid.
-/
import Canon.Skein.Stated.Groupoid

/-!
# Representations of a presented groupoid

The representations of the groupoid on the midpoints of the arcs of a marked surface are determined
by the values of a set of generators, and these values only have to satisfy the relations.

## Main results

* `ComplementaryLemmas.RelativeCharacter.map_eq_of_isGenerating`: the values of generators.
* `ComplementaryLemmas.RelativeCharacter.exists_representation`: the values of a presentation.
-/

noncomputable section

open CategoryTheory

namespace ComplementaryLemmas.RelativeCharacter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} (G : S.GroupoidGenerators) {M : Type*} [Group M]

/-- The functor from the free groupoid on a set of generators with given values. -/
def freeRepresentation (c : G.ι → M) : Quiver.FreeGroupoid G.Vertex ⥤ SingleObj M :=
  Quiver.FreeGroupoid.lift
    { obj := fun _ => SingleObj.star _
      map := fun {a b : G.Vertex} (e : a ⟶ b) => (c e.1 : M) }

/-- A representation of the groupoid gives the one of the free groupoid with the same values of the
generators. -/
theorem lift_prefunctor_comp (ρ : S.FundamentalGroupoid ⥤ SingleObj M) {c : G.ι → M}
    (h : ∀ i, ρ.map (ArcMarkedSurface.pathClass (G.path i)) = c i) :
    Quiver.FreeGroupoid.lift G.prefunctor ⋙ ρ = freeRepresentation G c := by
  refine Quiver.FreeGroupoid.lift_unique _ _ ?_
  rw [← Functor.toPrefunctor_comp, ← Prefunctor.comp_assoc, Quiver.FreeGroupoid.lift_spec]
  refine Prefunctor.ext (fun _ => rfl) ?_
  rintro a b ⟨i, rfl, rfl⟩
  refine Eq.trans ?_ (h i)
  exact congrArg ρ.map ((Category.id_comp _).trans (Category.comp_id _))

/-- Two representations that agree on generators are equal on all morphisms. -/
theorem map_eq_of_isGenerating (hG : G.IsGenerating) (ρ ρ' : S.FundamentalGroupoid ⥤ SingleObj M)
    (h : ∀ i, (ρ.map (ArcMarkedSurface.pathClass (G.path i)) : M) =
      ρ'.map (ArcMarkedSurface.pathClass (G.path i))) {a b : S.FundamentalGroupoid} (f : a ⟶ b) :
    (ρ.map f : M) = ρ'.map f := by
  have h1 := (lift_prefunctor_comp G ρ fun _ => rfl).trans
    (lift_prefunctor_comp G ρ' fun i => (h i).symm).symm
  obtain ⟨g, rfl⟩ := hG.map_surjective (X := ⟨a⟩) (Y := ⟨b⟩) f
  exact (Functor.congr_hom h1 g).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The values of the generators extend to a representation of the groupoid as soon as they satisfy
the relations. -/
theorem exists_representation {κ : Type} {base : κ → G.Vertex}
    {word : ∀ j, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base j) (base j)}
    (hG : G.IsPresentation base word) (c : G.ι → M)
    (hc : ∀ j, ((freeRepresentation G c).map (G.wordHom (word j)) : M) = 1) :
    ∃ ρ : S.FundamentalGroupoid ⥤ SingleObj M,
      ∀ i, (ρ.map (ArcMarkedSurface.pathClass (G.path i)) : M) = c i := by
  obtain ⟨-, hfull, hrel⟩ := hG
  have hlift : ∀ {X Y : Quiver.FreeGroupoid G.Vertex} (f g : X ⟶ Y),
      (Quiver.FreeGroupoid.lift G.prefunctor).map f =
        (Quiver.FreeGroupoid.lift G.prefunctor).map g →
      (freeRepresentation G c).map f = (freeRepresentation G c).map g := fun {X Y} f g h => by
    have h' := (hrel f g).1 h
    let Q := CategoryTheory.Quotient.lift (G.relationRel base word) (freeRepresentation G c) (by
      rintro _ _ _ _ ⟨j⟩
      exact (hc j).trans ((freeRepresentation G c).map_id _).symm)
    exact congrArg Q.map h'
  have hsurj := fun (a b : S.FundamentalGroupoid) (f : a ⟶ b) =>
    hfull.map_surjective (X := ⟨a⟩) (Y := ⟨b⟩) f
  choose w hw using hsurj
  refine ⟨{ obj := fun _ => SingleObj.star _
            map := fun {a b} f => (freeRepresentation G c).map (w a b f)
            map_id := fun a => ?_
            map_comp := fun {a b d} f g => ?_ }, fun i => ?_⟩
  · exact (hlift _ (𝟙 _) ((hw a a (𝟙 a)).trans
      ((Quiver.FreeGroupoid.lift G.prefunctor).map_id ⟨a⟩).symm)).trans
      ((freeRepresentation G c).map_id _)
  · exact (hlift _ (w a b f ≫ w b d g) ((hw a d (f ≫ g)).trans
      (((Quiver.FreeGroupoid.lift G.prefunctor).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (hw a b f) (hw b d g))).symm)).trans
      ((freeRepresentation G c).map_comp _ _)
  · refine (hlift _ ((Quiver.FreeGroupoid.of G.Vertex).map ⟨i, rfl, rfl⟩)
      ((hw _ _ _).trans ?_)).trans (mul_one (c i))
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

end ComplementaryLemmas.RelativeCharacter
