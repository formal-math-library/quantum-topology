/-
Coloured bordisms with cuts: the colours of the faces, and homotopies of colours.
-/
import Canon.Bordism.Higher.FrameRestriction
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Simplices
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell

/-!
# Coloured bordisms with cuts

The faces of a coloured tuple of bordisms are its faces with the same colours, and so are its
images under maps of pointed sets. So a coloured bordism cut along slices has as parts the
coloured parts, and it has unit faces where the bordism has no points. A homotopy of colours is a
path of coloured tuples over the constant path, and its faces are constant paths wherever the
homotopy does not move.

## Main results

* `HigherBord.StableStrTuple.reindex_colour`, `HigherBord.StableStrTuple.gamma_colour`.
* `HigherBord.PBordStrGamma.hasUnitFaces_colour`: unit faces of a coloured cell.
* `HigherBord.StableStrTuple.frame_eq_colour`: frames with colours colour by the parameter.
* `HigherBord.StableStrTuple.exists_homotopyEdge`: **homotopic colours give a path**, constant on
  the faces where the homotopy is constant.
-/

open CategoryTheory Opposite Bundle FusionFieldTheory HigherCat Set Simplicial
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] {F : Type} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d m m' l l' : ℕ} {k k' : Fin d → ℕ}

namespace StableStrTuple

/-- A colour of a tuple is a colour of each of its faces. -/
theorem continuousOn_support_reindex (p : StableStrTuple F E n d m k l) {c : TotalInf d l → B}
    (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β)))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (β : Fin m) :
    ContinuousOn c (GraphInf.support F E ((p.reindex g).1.2 β)) :=
  (hc β).mono (image_mono inter_subset_left)

/-- **The faces of a coloured tuple** are its faces with the same colours. -/
theorem reindex_colour (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m k l) (c : TotalInf d l → B)
    (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β))) :
    (p.colour c hc).reindex g = (p.reindex g).colour c (p.continuousOn_support_reindex hc g) :=
  Subtype.ext (Prod.ext rfl (funext fun β => (image_inter_preimage (GraphInf.colour c) (p.1.2 β)
    {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}).symm))

/-- A map of pointed sets sends a coloured tuple to its image with the same colours. -/
theorem gamma_colour (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple F E n d m k l)
    (c : TotalInf d l → B) (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β)))
    (hc' : ∀ β, ContinuousOn c (GraphInf.support F E ((p.gamma f).1.2 β))) :
    (p.colour c hc).gamma f = (p.gamma f).colour c hc' :=
  Subtype.ext (Prod.ext rfl (funext fun _ => (image_iUnion₂ _ _).symm))

/-- A homotopy of colours of a tuple as a colour of the constant path on it: at the time `t` it
is the homotopy at `t`. -/
theorem continuousOn_homotopy (p : StableStrTuple F E n d m k 0) {K : ℝ × TotalInf d 0 → B}
    (hK : ∀ β, ContinuousOn K (univ ×ˢ GraphInf.support F E (p.1.2 β))) (β : Fin m) :
    ContinuousOn (fun y : TotalInf d 1 => K (y.2.2.1 1, TotalInf.map (fun _ => 0) y))
      (GraphInf.support F E ((p.spatial fun _ : Fin 2 => 0).1.2 β)) := by
  refine (hK β).comp (Continuous.continuousOn ?_) ?_
  · exact ((continuous_apply 1).comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk ((ExtSimplex.continuous_map _).comp
          (continuous_snd.comp continuous_snd))))
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨trivial, _, hz, rfl⟩

/-- **Homotopic colours give a path.** A homotopy of colours of a tuple is a path over the
constant path between the coloured tuples at its ends. Its faces are those of the homotopies of
colours of the faces, and a face of the path is the constant path
at the coloured face when the homotopy is constant on the points of that face. -/
theorem exists_homotopyEdge (p : StableStrTuple F E n d m k 0) (K : ℝ × TotalInf d 0 → B)
    (hK : ∀ β, ContinuousOn K (univ ×ˢ GraphInf.support F E (p.1.2 β))) :
    ∃ τ : StableStrTuple F (colourBundle B E) n d m k 1,
      τ.forgetColour = p.spatial (fun _ => 0) ∧
      (∀ (b : Fin 2) (hb : ∀ β, ContinuousOn (fun x => K ((b : ℕ), x))
          (GraphInf.support F E (p.1.2 β))),
        τ.spatial (fun _ : Fin 1 => b) = p.colour (fun x => K ((b : ℕ), x)) hb) ∧
      (∀ {k' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)),
        ∃ hg, τ.reindex g = ((p.reindex g).spatial fun _ : Fin 2 => 0).colour
          (fun y => K (y.2.2.1 1, TotalInf.map (fun _ => 0) y)) hg) ∧
      ∀ {k' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
        (h₀ : ∀ β, ContinuousOn (fun x => K (0, x))
          (GraphInf.support F E ((p.reindex g).1.2 β))),
        (∀ β, ∀ x ∈ GraphInf.support F E ((p.reindex g).1.2 β), ∀ t, K (t, x) = K (0, x)) →
          τ.reindex g = ((p.reindex g).colour (fun x => K (0, x)) h₀).spatial fun _ => 0 := by
  refine ⟨(p.spatial fun _ => 0).colour _ (p.continuousOn_homotopy hK),
    forgetColour_colour _ _ _, fun b hb => ?_, fun {k'} g => ⟨_, reindex_colour g _ _ _⟩,
    fun {k'} g h₀ hrel => ?_⟩
  · have hmap : ∀ y : TotalInf d 0,
        TotalInf.map (fun _ : Fin 2 => 0) (TotalInf.map (fun _ : Fin 1 => b) y) = y := fun y =>
      Prod.ext rfl (Prod.ext rfl ((ExtSimplex.eq_vertex_zero _).trans
        (ExtSimplex.eq_vertex_zero y.2.2).symm))
    have htime : ∀ y : TotalInf d 0,
        (TotalInf.map (fun _ : Fin 1 => b) y).2.2.1 1 = (b : ℕ) := fun y => by
      change (ExtSimplex.map (fun _ : Fin 1 => b) y.2.2).1 1 = _
      rw [ExtSimplex.eq_vertex_zero y.2.2, ExtSimplex.map_vertex]
      fin_cases b <;> simp [ExtSimplex.vertex]
    have hp : (p.spatial fun _ : Fin 2 => 0).spatial (fun _ : Fin 1 => b) = p := by
      rw [← spatial_comp]
      exact (congrArg (fun f => p.spatial f)
        (funext fun i => Subsingleton.elim (α := Fin 1) _ _)).trans
        p.spatial_id
    rw [spatial_colour _ _ _ _ fun β => ?_]
    · refine Subtype.ext (Prod.ext (congrArg (fun q => q.1.1) hp) (funext fun β => ?_))
      change GraphInf.colour _ '' _ = GraphInf.colour _ '' _
      rw [show ((p.spatial fun _ : Fin 2 => 0).spatial fun _ : Fin 1 => b).1.2 β = p.1.2 β from
        congrArg (fun q => q.1.2 β) hp]
      refine image_congr fun z _ => ?_
      exact congrArg (fun u => ((z.1, ⟨ColourBase.mk z.2.proj (K u), z.2.2⟩) :
        GraphInf F (colourBundle B E) d 0)) (Prod.ext (htime z.1.1) (hmap z.1.1))
    · rw [hp]
      exact (hb β).congr fun y _ => congrArg K (Prod.ext (htime y) (hmap y))
  · have hsub : ∀ β, ∀ y ∈ GraphInf.support F E (((p.reindex g).spatial fun _ : Fin 2 => 0).1.2 β),
        TotalInf.map (fun _ : Fin 2 => (0 : Fin 1)) y ∈
          GraphInf.support F E ((p.reindex g).1.2 β) := by
      rintro β _ ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩
    rw [reindex_colour, spatial_colour _ _ _ _ fun β => ?_]
    · exact colour_congr _ _ _ fun β y hy => hrel β _ (hsub β y hy) _
    · exact (h₀ β).comp (Continuous.continuousOn (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk ((ExtSimplex.continuous_map _).comp
          (continuous_snd.comp continuous_snd))))) (hsub β)

end StableStrTuple

variable (F E) in
/-- A coloured cell has unit faces where the bordism has no points. -/
theorem PBordStrGamma.hasUnitFaces_colour (n k : ℕ) {m : ℕ} (K : Fin m → SimplexCategory)
    (p : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅)
    (c : TotalInf (m + k) 0 → B)
    (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β))) :
    closedCells.HasUnitFaces k (n := m) (PBordStrGamma F (colourBundle B E) n (m + k)) K
      (StableStrTuple.colour p c hc) :=
  closedCells.hasUnitFaces_of_haveSameFaces k (n := m) _ _ _ _
    (PBordStrGamma.haveSameFaces_empty F (colourBundle B E) n k K _ fun L φ i hi hφ =>
      (congrArg (fun q => q.1.2 0) (StableStrTuple.reindex_colour
        (fun i => (φ i).toOrderHom) p c hc)).trans
          (image_eq_empty.2 (hp L φ i hi hφ)))

section Frames

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] {E : X → Type}
  {n d m l : ℕ} {k : Fin d → ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The structure given by frames with colours is the structure given by the frames, coloured by
the colour over each parameter. -/
theorem StableStrTuple.frame_eq_colour
    (β : C(ExtSimplex l, OrthonormalFrameB n (colourBundle B E)))
    (β' : C(ExtSimplex l, OrthonormalFrameB n E)) (γ : C(ExtSimplex l, B))
    (h : ∀ s, β s = ⟨ColourBase.mk (β' s).proj (γ s), (β' s).basis⟩)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.frame β = (p.frame β').colour (fun y => γ y.2.2) fun _ =>
      (γ.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  refine Eq.trans ?_ (Set.image_image (GraphInf.colour fun y => γ y.2.2)
    (GraphInf.post (frameTotal β')) (p.1.2 i)).symm
  refine Set.image_congr fun z _ => ?_
  exact congrArg (fun b : OrthonormalFrameB n (colourBundle B E) =>
    ((z.1, TotalSpace.mk' _ b.proj (b.basis.repr.symm z.2.2)) :
      GraphInf (EuclideanSpace ℝ (Fin n)) (colourBundle B E) d l)) (h _)

end Frames

end HigherBord
