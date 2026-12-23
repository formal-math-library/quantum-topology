import Canon.CobordismGeneral.Generation.Proofs.Models.Profile
import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Evaluation
import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence

/-!
# Maps of diagrams given by profile models

A profile model with a label at each point of its domain gives labelled families, natural in the
simplex of parameters, in the vertices and in the colour.  So models on the grid of an index, valid
on the faces of a diagram over the maps out of that index, give a map of that diagram with
parameters into the labelled bordisms.

## Main definitions

* `CobordismGeneral.Generation.IsProfileModel.family`: the labelled families of a model.
* `CobordismGeneral.Generation.colour`, `faceGrid`: the colour and intervals of a map out of an
  index.
* `CobordismGeneral.Generation.profileMap`: the map of diagrams.

## Main results

* `CobordismGeneral.Generation.IsProfileModel.reindex_family`, `family_congr`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (vertexMap labelMap)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral.Generation

variable {d m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {L : Rows P d}
  {μ : (Fin d → ℝ) × P → ℝ} {B : Forms P d}
  {F : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Fin (d + 1) → ℝ}
  {tag : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Coord (d + 1)}

namespace IsProfileModel

variable {k : Fin (d + 1) → ℕ} {D : MovingGrid P k} {o : Option (Fin m)}
  (h : IsProfileModel D L μ B F o)
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- The labelled family of a model over a simplex of parameters. -/
def family : StructuredFamily (fieldStructure (labelType (d + 1))) m k a :=
  Sites.labelled h.isPlaced (tag := fun _ ↦ tag) (fun _ ↦ ha) g

/-- A model reindexed in colours and vertices is the model there. -/
theorem reindex_family {k' : Fin (d + 1) → ℕ} {m' : ℕ} (φ : Fin m → Option (Fin m'))
    (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (h' : IsProfileModel (D.reindex θ) L μ B F (o.bind φ)) :
    (h.family ha g).reindex φ θ (𝟙 a) =
      h'.family (ha.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq) g := by
  have hid : ∀ p : Point (d + 1) a.len, (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) = p :=
    fun p ↦ Prod.ext rfl (by simp [Canon.TopologicalSimplex.map_id])
  have hI : (D.reindex θ).grid g = (D.grid g).reindex θ (𝟙 a) := funext fun r ↦ by
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
      Canon.TopologicalSimplex.map_id]
  refine Sites.eq_labelled h'.isPlaced (tag := fun _ ↦ tag) _ g hI.symm
    (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · refine Iff.trans ?_ ((profilePatches L μ B (D.reindex θ) F (o.bind φ)).mem_piece_iff g _ p).symm
    change (timeParam p ∈ ((D.grid g).reindex θ (𝟙 a)).box ∧ ∃ β', φ β' = some β ∧
      (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈
        (profilePatches L μ B D F o).piece g fun i ↦ o.toList.get i = β') ↔ _
    rw [← hI, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ :=
        ((profilePatches L μ B D F o).mem_piece_iff g _ p).1 hp
      have hsome : o.bind φ = some β := by
        rw [(CobordismLow.Sites.exists_get_toList_iff o β').1 ⟨i, hi⟩]
        exact hβ
      obtain ⟨i', hi'⟩ := (CobordismLow.Sites.exists_get_toList_iff _ β).2 hsome
      refine ⟨i', u, hi', ?_, he⟩
      have := ((D.reindex θ).mem_box_grid g).1 hbox
      rw [timeParam, ← he] at this
      exact this
    · rintro ⟨i', u, hi', hu, he⟩
      obtain ⟨β', hβ', hβ⟩ := Option.bind_eq_some_iff.1
        ((CobordismLow.Sites.exists_get_toList_iff _ β).1 ⟨i', hi'⟩)
      obtain ⟨i, hi⟩ := (CobordismLow.Sites.exists_get_toList_iff o β').2 hβ'
      refine ⟨((D.reindex θ).mem_box_grid g).2 ?_, β', hβ,
        ((profilePatches L μ B D F o).mem_piece_iff g _ p).2
          ⟨i, u, hi, D.span_reindex_subset θ _ hu, he⟩⟩
      rw [timeParam, ← he]
      exact hu
  · obtain ⟨i₀, u₀, hu₀, he₀⟩ := (h.isPlaced.mem_total_family_iff g
      (Opens.basePoint (h.family ha g) φ θ (𝟙 a) p).1).1
      (Opens.basePoint (h.family ha g) φ θ (𝟙 a) p).2
    refine (Sites.value_labelled h.isPlaced (tag := fun _ ↦ tag) (fun _ ↦ ha) g
      (Opens.basePoint (h.family ha g) φ θ (𝟙 a) p) hu₀ he₀).trans ?_
    have hb : (Opens.basePoint (h.family ha g) φ θ (𝟙 a) p).1 = p.1 := hid p.1
    rw [hb] at hu₀ he₀ ⊢
    obtain rfl : u₀ = u := by
      have e : Patches.markPoint 0 u₀ = Patches.markPoint 0 u :=
        congrArg Prod.fst (LeftInverse.injective projLinear_inclLinear
          (he₀.trans he.symm) : (profilePatches L μ B D F o).param i₀ (u₀, g p.1.2) =
            (profilePatches L μ B (D.reindex θ) F (o.bind φ)).param i (u, g p.1.2))
      exact (Patches.markPoint_eq_iff.1 e).2
    rfl

/-- Models with the same colour, intervals, times, frames and labels along two simplices of
parameters give the same family. -/
theorem family_congr {P' : Type} [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' k}
    {L' : Rows P' d} {μ' : (Fin d → ℝ) × P' → ℝ} {B' : Forms P' d}
    {F' : (Fin (d + 1) → ℝ) × P' → Fin (d + 1) → Fin (d + 1) → ℝ} {o' : Option (Fin m)}
    (h' : IsProfileModel D' L' μ' B' F' o')
    {tag' : (Fin (d + 1) → ℝ) × P' → Fin (d + 1) → Coord (d + 1)}
    (ha' : ContinuousOn tag' {q | profileTimes L' μ' B' q ∈ D'.span q.2})
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : o = o') (hI : D.grid g = D'.grid g')
    (ht : ∀ u s, profileTimes L' μ' B' (u, g' s) = profileTimes L μ B (u, g s))
    (hF : ∀ u s, profileTimes L μ B (u, g s) ∈ D.span (g s) →
      F' (u, g' s) = F (u, g s) ∧ tag' (u, g' s) = tag (u, g s)) :
    h.family ha g = h'.family ha' g' := by
  subst ho
  have hspan : ∀ s, D'.span (g' s) = D.span (g s) := fun s ↦ Set.ext fun t ↦ by
    rw [← D'.mem_box_grid (q := (t, s)) g', ← D.mem_box_grid (q := (t, s)) g, hI]
  refine Sites.labelled_congr_point h.isPlaced (fun _ ↦ ha) g h'.isPlaced (fun _ ↦ ha') g'
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ u s ↦ ?_) hI (fun i u s _ ↦ ?_)
    (fun _ u s hu ↦ (hF u s hu).1) fun _ u s hu ↦ (hF u s hu).2
  · change profileTimes L' μ' B' (u, g' s) ∈ D'.span (g' s) ↔
      profileTimes L μ B (u, g s) ∈ D.span (g s)
    rw [hspan, ht]
  · change inclLinear (d + 1) (d + 1 + 1) (_, profileTimes L' μ' B' (u, g' s)) =
      inclLinear (d + 1) (d + 1 + 1) (_, profileTimes L μ B (u, g s))
    rw [ht]

end IsProfileModel

/-! ### Maps out of an index -/

section Index

variable {N : ℕ} {k : Fin N → SimplexCategory}

/-- The colour of a map out of an index with one label. -/
def colour {c : Local.Index N} (z : Local.Index.mk 1 k ⟶ c) :
    Option (Fin (Bridge.toCanonGamma.obj c.1).card) :=
  finSuccEquiv c.1 (labelMap (m := c.1) (a := c.2) z (Fin.succ (0 : Fin 1)))

/-- A map has a colour exactly when it keeps the label. -/
theorem isSome_colour_iff {c : Local.Index N} (z : Local.Index.mk 1 k ⟶ c) :
    (colour z).isSome ↔ (0 : Fin 1) ∈ (Local.face z).2 := by
  refine Iff.trans ?_ (Local.mem_labels (f := z)).symm
  change (finSuccEquiv c.1 (labelMap (m := c.1) (a := c.2) z (Fin.succ (0 : Fin 1)))).isSome ↔ _
  generalize labelMap (m := c.1) (a := c.2) z (Fin.succ (0 : Fin 1)) = x
  cases x using Fin.cases with
  | zero =>
    rw [finSuccEquiv_zero]
    exact iff_of_false Bool.false_ne_true fun h ↦ h rfl
  | succ j =>
    rw [finSuccEquiv_succ]
    exact iff_of_true rfl (Fin.succ_ne_zero j)

/-- The colour of a composite. -/
theorem colour_comp {c c' : Local.Index N} (z : Local.Index.mk 1 k ⟶ c) (g : c ⟶ c') :
    colour (z ≫ g) = (colour z).bind (Bridge.toCanonGamma.map g.1).toFun := by
  change finSuccEquiv _ (g.1.hom.toFun (labelMap (m := c.1) (a := c.2) z (Fin.succ (0 : Fin 1)))) =
    (finSuccEquiv _ (labelMap (m := c.1) (a := c.2) z (Fin.succ (0 : Fin 1)))).bind
      (fun j ↦ finSuccEquiv _ (g.1.hom.toFun j.succ))
  generalize labelMap (m := c.1) (a := c.2) z (Fin.succ (0 : Fin 1)) = x
  cases x using Fin.cases with
  | zero =>
    rw [finSuccEquiv_zero]
    exact (congrArg (finSuccEquiv _) g.1.hom.map_point).trans finSuccEquiv_zero
  | succ j =>
    rw [finSuccEquiv_succ]
    rfl

/-- An inert map keeping the label keeps the colour. -/
theorem colour_faceHom_comp {q : Fin N → SimplexCategory} {c : Local.Index N}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) (z : Local.Index.mk 1 q ⟶ c) :
    colour (Local.faceHom v (Function.Embedding.refl (Fin 1)) ≫ z) = colour z :=
  congrArg (finSuccEquiv _) (Local.labelMap_faceHom_comp v (Function.Embedding.refl (Fin 1)) z 0)

/-- The intervals of the image of a grid under a map out of its index. -/
abbrev faceGrid {Q : Type} [TopologicalSpace Q] (D : MovingGrid Q fun r ↦ (k r).len)
    {c : Local.Index N} (z : Local.Index.mk 1 k ⟶ c) :
    MovingGrid Q fun r ↦ (c.2.unop r).len :=
  D.reindex fun r ↦ vertexMap z r

end Index

section Map

variable {k : Fin (d + 1) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {Fc : C((Fin (d + 1) → ℝ) × P, Fin (d + 1) → Fin (d + 1) → ℝ)}
  (tagc : C((Fin (d + 1) → ℝ) × P, Fin (d + 1) → Coord (d + 1)))
  {X : Local.Diagram (d + 1)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {c : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsProfileModel (faceGrid (k := k) D ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)) L μ B Fc
      (colour (k := k) ((ρ.app c).app l x : Local.Index.mk 1 k ⟶ c)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- Equal maps give equal intervals and colours, so equal families. -/
theorem family_eq_of_eq {c : Local.Index (d + 1)} {z z' : Local.Index.mk 1 k ⟶ c}
    (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z))
    (h' : IsProfileModel (faceGrid D z') L μ B Fc (colour z')) (e : z = z') {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    h.family tagc.continuous.continuousOn g = h'.family tagc.continuous.continuousOn g := by
  subst e
  rfl

/-- The families of composites are the images of the families. -/
theorem reindex_family_eq {c c' : Local.Index (d + 1)} (z : Local.Index.mk 1 k ⟶ c) (g : c ⟶ c')
    (h : IsProfileModel (faceGrid D z) L μ B Fc (colour z))
    (h' : IsProfileModel (faceGrid D (z ≫ g)) L μ B Fc (colour (z ≫ g))) {a : SimplexCategory}
    (w : C(Canon.TopologicalSimplex a.len, P)) :
    (h.family tagc.continuous.continuousOn w).reindex (Bridge.toCanonGamma.map g.1).toFun
        (fun i ↦ (g.2.unop i).toOrderHom) (𝟙 a) =
      h'.family tagc.continuous.continuousOn w :=
  (h.reindex_family tagc.continuous.continuousOn w _ _ (colour_comp z g ▸ h')).trans
    (IsProfileModel.family_congr _ _ w h' _ w (colour_comp z g).symm rfl (fun _ _ ↦ rfl)
      fun _ _ _ ↦ ⟨rfl, rfl⟩)

/-- The map of diagrams given by a profile model on a grid, over the maps out of the index with
valid intervals. -/
def profileMap : X ⋙ tensorRight S ⟶ fieldBord (labelType (d + 1)) where
  app c :=
    { app := fun l ↦ ↾fun y ↦
        ((hρ y.1).family tagc.continuous.continuousOn (Rd.read y.2) (a := l.unop) :)
      naturality := fun l l' f ↦ by
        ext y
        refine Eq.trans ?_
          (Sites.labelled_comp_map (hρ y.1).isPlaced (tag := fun _ ↦ tagc)
            (fun _ ↦ tagc.continuous.continuousOn) (Rd.read y.2) f.unop)
        refine (family_eq_of_eq tagc (hρ ((X.obj c).map f y.1)) (hρ y.1) ?_ _).trans ?_
        · exact NatTrans.naturality_apply (ρ.app c) f y.1
        · exact congrArg (fun g ↦ (hρ y.1).family tagc.continuous.continuousOn g)
            (Rd.read_map f y.2) }
  naturality c c' g := by
    ext l y
    refine Eq.trans ?_ (Opens.fieldBord_map_apply g _).symm
    have e : ((ρ.app c').app l ((X.map g).app l y.1) : Local.Index.mk 1 k ⟶ c') =
        ((ρ.app c).app l y.1 : Local.Index.mk 1 k ⟶ c) ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality g) l) y.1
    exact (family_eq_of_eq tagc (hρ ((X.map g).app l y.1)) (e ▸ hρ ((X.map g).app l y.1))
      e _).trans
      (reindex_family_eq tagc _ g (hρ y.1) _ _).symm

end Map

end CobordismGeneral.Generation
