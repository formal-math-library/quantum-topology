import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismProgram.Wall.Proofs.Models.Reindex
import Canon.CobordismProgram.Wall.Proofs.Models.WallPositions

/-!
# Maps of diagrams given by profile models across the wall

The families of profile models with the positions of the wall are natural in the simplex of
parameters, in the vertices and in the colour.  So, as for the models themselves, models on the
grid of an index valid on the faces of a diagram over the maps out of that index give a map of
that diagram with parameters into the labelled bordisms.

## Main definitions

* `CobordismProgram.Collar.wallProfileMap`: the map of diagrams.

## Main results

* `IsWallModel.reindex_family`, `IsWallModel.family_congr`: naturality of the families.
* `CobordismProgram.Collar.hasCollar_wallProfileMap`: with the standard frame it is collared.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (vertexMap)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (Coord Rows Forms profileTimes profilePatches IsProfileModel
  colour colour_comp faceGrid)
open CobordismGeneral.Sites (labelled_congr_point)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable {d : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {L : Rows P d}
  {μ : Coord d × P → ℝ} {B : Forms P d}

namespace IsWallModel

variable {m : ℕ} {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}
  (hW : IsWallModel D L μ B) (h : IsProfileModel D L μ B F o)
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- **Models with the same colour, intervals, times, frames and labels along two simplices of
parameters give the same family.** -/
theorem family_congr {P' : Type} [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' k}
    {L' : Rows P' d} {μ' : Coord d × P' → ℝ} {B' : Forms P' d}
    {F' : Coord (d + 1) × P' → Fin (d + 1) → Coord (d + 1)} {o' : Option (Fin m)}
    (hW' : IsWallModel D' L' μ' B') (h' : IsProfileModel D' L' μ' B' F' o')
    {tag' : Coord (d + 1) × P' → Fin (d + 1) → Coord (d + 1)}
    (ha' : ContinuousOn tag' {q | profileTimes L' μ' B' q ∈ D'.span q.2})
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : o = o') (hI : D.grid g = D'.grid g')
    (ht : ∀ u s, profileTimes L' μ' B' (u, g' s) = profileTimes L μ B (u, g s))
    (hF : ∀ u s, profileTimes L μ B (u, g s) ∈ D.span (g s) →
      F' (u, g' s) = F (u, g s) ∧ tag' (u, g' s) = tag (u, g s)) :
    hW.family h ha g = hW'.family h' ha' g' := by
  subst ho
  have hspan : ∀ s, D'.span (g' s) = D.span (g s) := fun s ↦ Set.ext fun t ↦ by
    rw [← D'.mem_box_grid (q := (t, s)) g', ← D.mem_box_grid (q := (t, s)) g, hI]
  refine labelled_congr_point (hW.isPlaced h) (fun _ ↦ ha) g (hW'.isPlaced h') (fun _ ↦ ha') g'
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ u s ↦ ?_) hI (fun i u s _ ↦ ?_)
    (fun _ u s hu ↦ (hF u s hu).1) fun _ u s hu ↦ (hF u s hu).2
  · change profileTimes L' μ' B' (u, g' s) ∈ D'.span (g' s) ↔
      profileTimes L μ B (u, g s) ∈ D.span (g s)
    rw [hspan, ht]
  · change inclLinear (d + 1) (d + 1 + 1)
        (markPositions (fun _ ↦ (1 : ℝ)) (u, g' s), profileTimes L' μ' B' (u, g' s)) =
      inclLinear (d + 1) (d + 1 + 1)
        (markPositions (fun _ ↦ (1 : ℝ)) (u, g s), profileTimes L μ B (u, g s))
    rw [ht]
    rfl

/-- The families are natural in the simplex of parameters. -/
theorem family_comp_map {b : SimplexCategory} (f : b ⟶ a) :
    hW.family h ha (g.comp (Canon.TopologicalSimplex.map f)) =
      (hW.family h ha g).reindex some (fun _ ↦ OrderHom.id) f :=
  CobordismGeneral.Sites.labelled_comp_map (hW.isPlaced h) (tag := fun _ ↦ tag) (fun _ ↦ ha) g f

/-- **A model reindexed in colours and vertices is the model there.** -/
theorem reindex_family {k' : Fin (d + 1) → ℕ} {m' : ℕ} (φ : Fin m → Option (Fin m'))
    (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (h' : IsProfileModel (D.reindex θ) L μ B F (o.bind φ)) :
    (hW.family h ha g).reindex φ θ (𝟙 a) =
      (hW.reindex θ).family h' (ha.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq) g := by
  refine reindex_labelled (A := wallPatches D L μ B F o)
    (A' := wallPatches (D.reindex θ) L μ B F (o.bind φ)) (hW.isPlaced h) (fun _ ↦ ha)
    (fun _ ↦ ha.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq) g φ θ ((hW.reindex θ).isPlaced h')
    (fun i' u p hu ↦ ?_) fun i β u p hβ hu ht ↦ ?_
  · obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1
      ((CobordismLow.Sites.exists_get_toList_iff _ _).1 ⟨i', rfl⟩)
    obtain ⟨i, hi⟩ := (CobordismLow.Sites.exists_get_toList_iff o b).2 hb
    exact ⟨i, (congrArg φ hi).trans hb', D.span_reindex_subset θ _ hu, rfl, rfl, rfl⟩
  · have hb : o.bind φ = some β := by
      rw [(CobordismLow.Sites.exists_get_toList_iff o _).1 ⟨i, rfl⟩]
      exact hβ
    obtain ⟨i', hi'⟩ := (CobordismLow.Sites.exists_get_toList_iff _ β).2 hb
    exact ⟨i', hi', ht, rfl⟩

end IsWallModel

variable {k : Fin (d + 1) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {Fc : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))}
  (tagc : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))) (hW : IsWallModel D L μ B)
  {X : Local.Diagram (d + 1)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {c : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsProfileModel (faceGrid (k := k) D ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)) L μ B Fc
      (colour (k := k) ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- The family of the models at a map out of the index. -/
abbrev faceWallFamily {c : Local.Index (d + 1)} {z : Local.Index.mk 1 k ⟶ c}
    (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z)) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure (labelType (d + 1))) (Bridge.toCanonGamma.obj c.1).card
      (fun r ↦ (c.2.unop r).len) a :=
  (hW.reindex fun r ↦ vertexMap z r).family h tagc.continuous.continuousOn g

/-- Equal maps give equal families. -/
theorem faceWallFamily_congr {c : Local.Index (d + 1)} {z z' : Local.Index.mk 1 k ⟶ c}
    (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z))
    (h' : IsProfileModel (faceGrid D z') L μ B Fc (colour z')) (e : z = z') {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    faceWallFamily tagc hW h g = faceWallFamily tagc hW h' g := by
  subst e
  rfl

/-- The families of composites are the images of the families. -/
theorem reindex_faceWallFamily {c c' : Local.Index (d + 1)} (z : Local.Index.mk 1 k ⟶ c)
    (g : c ⟶ c') (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z))
    (h' : IsProfileModel (faceGrid D (z ≫ g)) L μ B Fc (colour (z ≫ g))) {a : SimplexCategory}
    (w : C(Canon.TopologicalSimplex a.len, P)) :
    (faceWallFamily tagc hW h w).reindex (Bridge.toCanonGamma.map g.1).toFun
        (fun i ↦ (g.2.unop i).toOrderHom) (𝟙 a) =
      faceWallFamily tagc hW h' w :=
  ((hW.reindex _).reindex_family h tagc.continuous.continuousOn w _ _ (colour_comp z g ▸ h')).trans
    (IsWallModel.family_congr _ _ _ w _ h' _ w (colour_comp z g).symm rfl (fun _ _ ↦ rfl)
      fun _ _ _ ↦ ⟨rfl, rfl⟩)

/-- **The map of diagrams given by a profile model with the positions of the wall.** -/
def wallProfileMap : X ⋙ tensorRight S ⟶ fieldBord (labelType (d + 1)) where
  app c :=
    { app := fun l ↦ ↾fun y ↦ (faceWallFamily tagc hW (hρ y.1) (Rd.read y.2) (a := l.unop) :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_ ((hW.reindex _).family_comp_map (hρ y.1) tagc.continuous.continuousOn
          (Rd.read y.2) f.unop)
        refine (faceWallFamily_congr tagc hW (hρ ((X.obj c).map f y.1)) (hρ y.1) ?_ _).trans ?_
        · exact NatTrans.naturality_apply (ρ.app c) f y.1
        · exact congrArg (fun g ↦ faceWallFamily tagc hW (hρ y.1) g) (Rd.read_map f y.2) }
  naturality c c' g := by
    ext l y
    refine Eq.trans ?_ (Opens.fieldBord_map_apply g _).symm
    have e : ((ρ.app c').app l ((X.map g).app l y.1) : Local.Index.mk 1 k ⟶ c') =
        ((ρ.app c).app l y.1 : Local.Index.mk 1 k ⟶ c) ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality g) l) y.1
    exact (faceWallFamily_congr tagc hW (hρ ((X.map g).app l y.1)) (e ▸ hρ ((X.map g).app l y.1))
      e _).trans (reindex_faceWallFamily tagc hW _ g (hρ y.1) _ _).symm

/-- **With the standard frame it lands in the collared bordisms.** -/
theorem hasCollar_wallProfileMap (hF : ∀ q j, Fc q j = Pi.single j 1) {c : Local.Index (d + 1)}
    {l : SimplexCategoryᵒᵖ} (y : ((X ⋙ tensorRight S).obj c).obj l) :
    (collarSub d).Mem (((wallProfileMap tagc hW ρ hρ Rd).app c).app l y) :=
  (hW.reindex _).hasCollar_family (hρ y.1) tagc.continuous.continuousOn _ hF

end CobordismProgram.Collar
