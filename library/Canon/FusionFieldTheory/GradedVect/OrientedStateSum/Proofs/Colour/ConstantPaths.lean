/-
Structured bordisms with one colour moving along a path.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Simplices
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Colours constant in space moved along a path

A tuple of structured bordisms at a vertex becomes an edge of coloured ones by giving all its
points at a time the colour of a path there.  Its ends are the tuple with the colours of the ends
of the path, it commutes with the selection of intervals and with the maps of pointed sets, and
without points it is degenerate.

## Main definitions and results

* `HigherBord.StableStrTuple.colourPath`: the edge.
* `HigherBord.StableStrTuple.spatial_colourPath`: **its ends.**
* `HigherBord.StableStrTuple.reindex_colourPath`, `gamma_colourPath`,
  `colourPath_of_isEmpty`: its restrictions.
-/

open CategoryTheory Bundle FusionFieldTheory Set
open scoped unitInterval

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] {F : Type} {E : X → Type}
  {n d m m' : ℕ} {k k' : Fin d → ℕ}

/-- The colour of a path at the time of a point. -/
def TotalInf.pathColour (γ : C(I, B)) (x : TotalInf d 1) : B :=
  γ (projIcc 0 1 zero_le_one (x.2.2.1 1))

/-- It is continuous. -/
theorem TotalInf.continuous_pathColour (γ : C(I, B)) :
    Continuous (TotalInf.pathColour γ : TotalInf d 1 → B) :=
  γ.continuous.comp (continuous_projIcc.comp (((continuous_apply 1).comp
    continuous_subtype_val).comp (continuous_snd.comp continuous_snd)))

variable [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

namespace StableStrTuple

/-- **All points of a tuple coloured along a path.** -/
def colourPath (q : StableStrTuple F E n d m k 0) (γ : C(I, B)) :
    StableStrTuple F (colourBundle B E) n d m k 1 :=
  (q.spatial fun _ : Fin 2 => (0 : Fin 1)).colour (TotalInf.pathColour γ) fun _ =>
    (TotalInf.continuous_pathColour γ).continuousOn

/-- **The ends of the edge** have the colours of the ends of the path. -/
theorem spatial_colourPath (q : StableStrTuple F E n d m k 0) (γ : C(I, B)) (b : Fin 2) :
    (q.colourPath γ).spatial (fun _ : Fin 1 => b) =
      q.colour (fun _ => γ (![0, 1] b)) fun _ => continuousOn_const := by
  have hq : (q.spatial fun _ : Fin 2 => (0 : Fin 1)).spatial (fun _ : Fin 1 => b) = q := by
    rw [← spatial_comp, show ((fun _ : Fin 2 => (0 : Fin 1)) ∘ fun _ : Fin 1 => b) = id from
      funext fun _ => Subsingleton.elim (α := Fin 1) _ _, spatial_id]
  have hc : ∀ x : TotalInf d 0,
      TotalInf.pathColour γ (TotalInf.map (fun _ : Fin 1 => b) x) = γ (![0, 1] b) := fun x => by
    have hv : ExtSimplex.map (fun _ : Fin 1 => b) x.2.2 = ExtSimplex.vertex b := by
      rw [ExtSimplex.eq_vertex_zero x.2.2, ExtSimplex.map_vertex]
    refine congrArg γ ?_
    change projIcc 0 1 zero_le_one ((ExtSimplex.map (fun _ : Fin 1 => b) x.2.2).1 1) = _
    rw [hv]
    fin_cases b <;> simp [ExtSimplex.vertex]
  rw [colourPath, spatial_colour _ _ _ _ fun _ => by simp only [hc]; exact continuousOn_const]
  simp only [hc, hq]

/-- Selecting intervals commutes with colouring along a path. -/
theorem reindex_colourPath (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (q : StableStrTuple F E n d m k 0) (γ : C(I, B)) :
    (q.colourPath γ).reindex g = (q.reindex g).colourPath γ :=
  Subtype.ext (Prod.ext rfl (funext fun _ => (image_inter_preimage
    (GraphInf.colour (TotalInf.pathColour γ)) _
    {z | z.1.1.2 ∈ boxFamily fun i =>
      ((q.spatial fun _ : Fin 2 => (0 : Fin 1)).1.1 i).reindex (g i)}).symm))

/-- Maps of pointed sets commute with colouring along a path. -/
theorem gamma_colourPath (f : Fin (m + 1) → Fin (m' + 1)) (q : StableStrTuple F E n d m k 0)
    (γ : C(I, B)) : (q.colourPath γ).gamma f = (q.gamma f).colourPath γ := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  change (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), GraphInf.colour _ '' (GraphInf.map _ ⁻¹' _)) =
    GraphInf.colour _ '' (GraphInf.map _ ⁻¹' ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), _)
  rw [preimage_iUnion₂, image_iUnion₂]

/-- Without points the edge is degenerate. -/
theorem colourPath_of_isEmpty (q : StableStrTuple F E n d m k 0) (γ : C(I, B)) (b : B)
    (h : ∀ β, q.1.2 β = ∅) :
    q.colourPath γ =
      (q.colour (fun _ => b) fun _ => continuousOn_const).spatial fun _ : Fin 2 => (0 : Fin 1) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  change GraphInf.colour _ '' (GraphInf.map _ ⁻¹' q.1.2 β) =
    GraphInf.map _ ⁻¹' (GraphInf.colour _ '' q.1.2 β)
  simp [h β]

end StableStrTuple

end HigherBord
