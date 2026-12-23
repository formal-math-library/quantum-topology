/-
The pullback of a spatial refinement along a functor.
-/
import Canon.Lemmas.Burnside.IdentityBoxes
import Canon.Lemmas.Burnside.Pullback
import Canon.Lemmas.Burnside.RefinementOfBoxes

/-!
# Pullback of a spatial refinement along a functor

Let `G : C' ⥤ C` be a functor, `F` a strictly unitary lax 2-functor from `C` to the Burnside
category and `R` a spatial refinement of `F`. The pullback of `R` along `G` is the spatial
refinement of the pullback of `F` whose collection of little boxes on a sequence of composable
morphisms of `C'` is the collection of `R` on the image of the sequence under `G`.

## Main definitions

* `Burnside.SpatialRefinement.pullback G R`: the pullback of `R` along `G`.

## Main results

* `Burnside.SpatialRefinement.pullback_map`: its maps are the maps of `R` on the images of the
  sequences.
-/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']

/-- The image of a sequence of composable morphisms under a functor: the sequence of the
images of its morphisms. -/
def mapPath (G : C' ⥤ C) {x : C'} : ∀ {y : C'}, Quiver.Path x y → Quiver.Path (G.obj x) (G.obj y)
  | _, .nil => .nil
  | _, .cons p f => (mapPath G p).cons (G.map f)

/-- The image of a sequence with one more morphism `f` is the image of the sequence with the
image of `f`. -/
@[simp]
theorem mapPath_cons (G : C' ⥤ C) {x y z : C'} (p : Quiver.Path x y) (f : y ⟶ z) :
    mapPath G (p.cons f) = (mapPath G p).cons (G.map f) :=
  rfl

/-- The image of the sequence of one morphism `f` is the sequence of the image of `f`. -/
@[simp]
theorem mapPath_toPath (G : C' ⥤ C) {x y : C'} (f : x ⟶ y) :
    mapPath G f.toPath = (G.map f).toPath :=
  rfl

/-- The image of two sequences put end to end is the images put end to end. -/
@[simp]
theorem mapPath_comp (G : C' ⥤ C) {x y : C'} (p : Quiver.Path x y) :
    ∀ {z : C'} (q : Quiver.Path y z), mapPath G (p.comp q) = (mapPath G p).comp (mapPath G q)
  | _, .nil => rfl
  | _, .cons q f => congrArg (fun r => r.cons (G.map f)) (mapPath_comp G p q)

/-- The image of a sequence of composable morphisms under a functor has the same length. -/
@[simp]
theorem length_mapPath (G : C' ⥤ C) : ∀ {x y : C'} (p : Quiver.Path x y),
    (mapPath G p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons p _ => congrArg (· + 1) (length_mapPath G p)

/-- The composite of the image of a sequence of composable morphisms under a functor is the
image of its composite. -/
theorem composePath_mapPath (G : C' ⥤ C) : ∀ {x y : C'} (p : Quiver.Path x y),
    composePath (mapPath G p) = G.map (composePath p)
  | _, _, .nil => (G.map_id _).symm
  | _, _, .cons p f =>
    (congrArg (· ≫ G.map f) (composePath_mapPath G p)).trans (G.map_comp _ f).symm

variable (G : C' ⥤ C) {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

/-- The 2-morphism of an equality of morphisms for the pullback of `F` is that of `F` for the
images of the morphisms. -/
theorem castHom_pullback {x y : C'} {f f' : x ⟶ y} (h : f = f') :
    castHom (pullback G F) h = castHom F (congrArg G.map h) := by
  subst h
  rfl

/-- The structure 2-morphisms of the pullback of `F`, for composites given up to equality, are
those of `F` for the images of the morphisms. -/
theorem compHom_pullback {x y z : C'} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg) :
    compHom (pullback G F) f g fg h =
      compHom F (G.map f) (G.map g) (G.map fg) (by rw [← G.map_comp, h]) := by
  subst h
  exact (Category.comp_id _).trans ((pullback_mapComp G F f g).trans (Category.comp_id _).symm)

/-- The unit 2-morphism of the pullback of `F` is that of `F`, followed by the 2-morphism of
the equality `𝟙 (G x) = G (𝟙 x)`. -/
theorem mapId_pullback (x : C') :
    (pullback G F).mapId ⟨x⟩ = F.mapId ⟨G.obj x⟩ ≫ castHom F (G.map_id x).symm := by
  have h2 : (functorToLax G).mapId ⟨x⟩ =
      eqToHom (LocallyDiscrete.eq_of_hom ((functorToLax G).mapId ⟨x⟩)) :=
    Subsingleton.elim _ _
  exact (congrArg (fun η => F.mapId ⟨G.obj x⟩ ≫ F.map₂ η) h2).trans
    (congrArg (fun η => F.mapId ⟨G.obj x⟩ ≫ η) (map₂_eqToHom F _))

namespace SpatialRefinement

variable (R : SpatialRefinement F k)

/-- The collections of little boxes of the pullback of a spatial refinement along a functor:
those of the image of the sequence, labelled through the equality of the composites. -/
noncomputable def pullbackBoxes : LittleBoxes (pullback G F) k := fun _ _ p =>
  ⟨fun t => relabel (castHom F (composePath_mapPath G p))
      (R.boxes (mapPath G p)
        fun j => t (Fin.cast (congrArg (· - 1) (length_mapPath G p)) j)),
    (continuous_relabel _).comp ((R.boxes (mapPath G p)).continuous.comp
      (continuous_pi fun _ => continuous_apply _))⟩

/-- The collection of little boxes of the pullback on a sequence `p`, in terms of any sequence
equal to the image of `p`. -/
theorem pullbackBoxes_apply {x y : C'} (p : Quiver.Path x y) (t : ℕ → unitInterval)
    {p' : Quiver.Path (G.obj x) (G.obj y)} (h : mapPath G p = p')
    (hc : composePath p' = G.map (composePath p)) :
    pullbackBoxes G R p (fun j => t j) = relabel (castHom F hc) (R.boxes p' fun j => t j) := by
  subst h
  rfl

/-- The pullback has the full boxes on the empty sequence. -/
theorem pullbackBoxes_nil (x : C')
    (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) :
    pullbackBoxes G R (Quiver.Path.nil : Quiver.Path x x) t =
      relabel ((pullback G F).mapId ⟨x⟩) (unitBox k ((pullback G F).obj ⟨x⟩)) :=
  (congrArg (relabel (castHom F (G.map_id x).symm)) (R.boxes_nil (G.obj x) _)).trans
    (congrArg (fun η => relabel η (unitBox k (F.obj ⟨G.obj x⟩))) (mapId_pullback G x).symm)

/-- The rule for a parameter `0`, for the pullback. -/
theorem pullbackBoxes_zero {w x y z z' : C'} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 0) :
    pullbackBoxes G R ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
      relabel (compHom (pullback G F) (composePath (p.cons f)) (composePath (g.toPath.comp q))
          (composePath ((p.cons f).comp (g.toPath.comp q))) (composePath_split p f g q))
        (boxComp (pullbackBoxes G R (g.toPath.comp q) fun j => t ((p.cons f).length + j))
          (pullbackBoxes G R (p.cons f) fun j => t j)) := by
  have e₁ : mapPath G ((p.cons f).comp (g.toPath.comp q)) =
      ((mapPath G p).cons (G.map f)).comp
        ((G.map g).toPath.comp (mapPath G q)) := by
    simp only [mapPath_comp, mapPath_cons, mapPath_toPath]
  have e₂ : mapPath G (g.toPath.comp q) =
      (G.map g).toPath.comp (mapPath G q) := by
    simp only [mapPath_comp, mapPath_toPath]
  have ht' : t (mapPath G p).length = 0 := by
    rw [length_mapPath]
    exact ht
  have hl : ((mapPath G p).cons (G.map f)).length = (p.cons f).length :=
    length_mapPath G (p.cons f)
  have hc₂ : composePath ((G.map g).toPath.comp (mapPath G q)) =
      G.map (composePath (g.toPath.comp q)) := by
    rw [← e₂]
    exact composePath_mapPath G _
  have hsh : (fun j : Fin (((G.map g).toPath.comp (mapPath G q)).length - 1) =>
      t (((mapPath G p).cons (G.map f)).length + j)) =
      fun j : Fin (((G.map g).toPath.comp (mapPath G q)).length - 1) =>
        t ((p.cons f).length + j) :=
    funext fun j => congrArg (fun a => t (a + j)) hl
  have h₃ : pullbackBoxes G R (g.toPath.comp q) (fun j => t ((p.cons f).length + j)) =
      relabel (castHom F hc₂)
        (R.boxes ((G.map g).toPath.comp (mapPath G q)) fun j => t ((p.cons f).length + j)) :=
    pullbackBoxes_apply G R (g.toPath.comp q) (shift (p.cons f).length t) e₂ hc₂
  rw [pullbackBoxes_apply G R _ t e₁ (by rw [← e₁]; exact composePath_mapPath G _),
    R.boxes_zero _ _ _ _ t ht', hsh, h₃,
    pullbackBoxes_apply G R (p.cons f) t rfl (composePath_mapPath G _),
    compHom_pullback, relabel_castHom_compHom]
  exact ((relabel_compHom_castHom_right F _ hc₂ _ _ _).trans
    (relabel_compHom_castHom_left F _ (composePath_mapPath G (p.cons f)) _ _ _)).symm

/-- The rule for a parameter `1`, for the pullback. -/
theorem pullbackBoxes_one {w x y z z' : C'} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 1) :
    pullbackBoxes G R ((p.cons f).comp (g.toPath.comp q)) (fun j => t j) =
      relabel (castHom (pullback G F) (composePath_contract p f g q))
        (pullbackBoxes G R ((p.cons (f ≫ g)).comp q) fun j => skip p.length t j) := by
  have e₁ : mapPath G ((p.cons f).comp (g.toPath.comp q)) =
      ((mapPath G p).cons (G.map f)).comp ((G.map g).toPath.comp (mapPath G q)) := by
    simp only [mapPath_comp, mapPath_cons, mapPath_toPath]
  have e₂ : mapPath G ((p.cons (f ≫ g)).comp q) =
      ((mapPath G p).cons (G.map f ≫ G.map g)).comp (mapPath G q) := by
    simp only [mapPath_comp, mapPath_cons, G.map_comp]
  have ht' : t (mapPath G p).length = 1 := by
    rw [length_mapPath]
    exact ht
  have hc₂ : composePath (((mapPath G p).cons (G.map f ≫ G.map g)).comp (mapPath G q)) =
      G.map (composePath ((p.cons (f ≫ g)).comp q)) := by
    rw [← e₂]
    exact composePath_mapPath G _
  have h₂ : pullbackBoxes G R ((p.cons (f ≫ g)).comp q) (fun j => skip p.length t j) =
      relabel (castHom F hc₂) (R.boxes (((mapPath G p).cons (G.map f ≫ G.map g)).comp
        (mapPath G q)) fun j => skip (mapPath G p).length t j) := by
    rw [length_mapPath]
    exact pullbackBoxes_apply G R _ (skip p.length t) e₂ hc₂
  rw [pullbackBoxes_apply G R _ t e₁ (by rw [← e₁]; exact composePath_mapPath G _),
    R.boxes_one _ _ _ _ t ht', h₂, castHom_pullback, relabel_castHom_castHom]
  exact (relabel_castHom_castHom F _ _ _).symm

/-- The rule for an identity in first place, for the pullback. -/
theorem pullbackBoxes_id_first {x y : C'} (q : Quiver.Path x y) (t : ℕ → unitInterval) :
    pullbackBoxes G R ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j) =
      relabel (castHom (pullback G F) (composePath_id_first q))
        (pullbackBoxes G R q fun j => skip 0 t j) := by
  have e₁ : mapPath G ((𝟙 x : x ⟶ x).toPath.comp q) =
      (𝟙 (G.obj x) : G.obj x ⟶ G.obj x).toPath.comp (mapPath G q) := by
    simp only [mapPath_comp, mapPath_toPath, G.map_id]
  rw [pullbackBoxes_apply G R _ t e₁ (by rw [← e₁]; exact composePath_mapPath G _),
    R.boxes_id_first _ t,
    pullbackBoxes_apply G R q (skip 0 t) rfl (composePath_mapPath G q), castHom_pullback,
    relabel_castHom_castHom]
  exact (relabel_castHom_castHom F _ _ _).symm

/-- The rule for an identity between two nonempty parts, for the pullback. -/
theorem pullbackBoxes_id_middle {x y z : C'} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (hp : p.length ≠ 0) (hq : q.length ≠ 0) :
    pullbackBoxes G R (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j) =
      relabel (castHom (pullback G F) (composePath_id_middle p q))
        (pullbackBoxes G R (p.comp q) fun j => merge (p.length - 1) t j) := by
  have e₁ : mapPath G (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) =
      (mapPath G p).comp ((𝟙 (G.obj y) : G.obj y ⟶ G.obj y).toPath.comp (mapPath G q)) := by
    simp only [mapPath_comp, mapPath_toPath, G.map_id]
  have hc₂ : composePath ((mapPath G p).comp (mapPath G q)) = G.map (composePath (p.comp q)) := by
    rw [← mapPath_comp]
    exact composePath_mapPath G _
  have h₂ : pullbackBoxes G R (p.comp q) (fun j => merge (p.length - 1) t j) =
      relabel (castHom F hc₂) (R.boxes ((mapPath G p).comp (mapPath G q)) fun j =>
        merge ((mapPath G p).length - 1) t j) := by
    rw [length_mapPath]
    exact pullbackBoxes_apply G R _ (merge (p.length - 1) t) (mapPath_comp G p q) hc₂
  rw [pullbackBoxes_apply G R _ t e₁ (by rw [← e₁]; exact composePath_mapPath G _),
    R.boxes_id_middle _ _ t (by rw [length_mapPath]; exact hp)
      (by rw [length_mapPath]; exact hq),
    h₂, castHom_pullback, relabel_castHom_castHom]
  exact (relabel_castHom_castHom F _ _ _).symm

/-- The rule for an identity in last place, for the pullback. -/
theorem pullbackBoxes_id_last {x y : C'} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    pullbackBoxes G R (p.cons (𝟙 y)) (fun j => t j) =
      relabel (castHom (pullback G F) (composePath_id_last p))
        (pullbackBoxes G R p fun j => t j) := by
  have e₁ : mapPath G (p.cons (𝟙 y)) = (mapPath G p).cons (𝟙 (G.obj y)) := by
    simp only [mapPath_cons, G.map_id]
  rw [pullbackBoxes_apply G R _ t e₁ (by rw [← e₁]; exact composePath_mapPath G _),
    R.boxes_id_last _ t, pullbackBoxes_apply G R p t rfl (composePath_mapPath G p),
    castHom_pullback, relabel_castHom_castHom]
  exact (relabel_castHom_castHom F _ _ _).symm

/-- The pullback of a spatial refinement `R` of `F` along a functor `G`: the spatial
refinement of the pullback of `F` along `G` whose collection of little boxes on a sequence of
composable morphisms is the collection of `R` on the image of the sequence under `G`. -/
noncomputable def pullback : SpatialRefinement (Burnside.pullback G F) k :=
  ofBoxes (pullbackBoxes G R) (pullbackBoxes_nil G R) (pullbackBoxes_zero G R)
    (pullbackBoxes_one G R) (pullbackBoxes_id_first G R) (pullbackBoxes_id_middle G R)
    (pullbackBoxes_id_last G R)

/-- The maps of the pullback of a spatial refinement along `G` are the maps of the refinement
on the images under `G` of the sequences of composable morphisms. -/
theorem pullback_map {x y : C'} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
    (a : Wedge (F.obj ⟨G.obj x⟩).carrier k) :
    (R.pullback G).diagram.map p (t, a) = R.diagram.map (mapPath G p)
      (fun j => t (Fin.cast (congrArg (· - 1) (length_mapPath G p)) j), a) :=
  (induced_relabel (castHom F (composePath_mapPath G p)) _ a).trans (R.map_eq _ _ a).symm

end SpatialRefinement

end Burnside
