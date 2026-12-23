import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeNerve
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Tracks of the points of a realisation to vertices

Every point of the realisation of a simplicial set has a track: the class of the path to it from
the vertex of its last step, inside any simplex that carries it. A property of the arrows between
vertices that holds of identities and edge paths and is closed under composition and inversion
extends, along tracks, to one of all arrows with the same closure which holds of every path class
inside a simplex.

## Main results

* `CobordismGeneral.Monodromy.exists_track`, `exists_track_arrow`: the tracks.
* `CobordismGeneral.Monodromy.exists_tracks`: the extension of a property of arrows.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace CobordismGeneral.Monodromy

variable {X : SSet.{u}}

/-- The only path class between two points of a topological simplex. -/
def segment {n : ℕ} (a b : stdSimplex ℝ (Fin (n + 1))) :
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  have := simplyConnectedSpace_stdSimplex n
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)

/-- Path classes in a topological simplex with the same ends are equal. -/
theorem segment_eq {n : ℕ} {a b : FundamentalGroupoid (stdSimplex ℝ (Fin (n + 1)))} (g : a ⟶ b) :
    g = segment a.as b.as :=
  have := simplyConnectedSpace_stdSimplex n
  Subsingleton.elim (α := Path.Homotopic.Quotient a.as b.as) _ _

/-- The track that a continuous map of a topological simplex gives to the image of a point. -/
def trackOf {n : ℕ} (φ : C(stdSimplex ℝ (Fin (n + 1)), |X|)) (a z : stdSimplex ℝ (Fin (n + 1)))
    (v : X _⦋0⦌) (h : FundamentalGroupoid.mk (X.toTopVertex v) = FundamentalGroupoid.mk (φ a)) :
    Σ (p : |X|) (v : X _⦋0⦌),
      FundamentalGroupoid.mk (X.toTopVertex v) ⟶ FundamentalGroupoid.mk p :=
  ⟨φ z, v, eqToHom h ≫ (FundamentalGroupoid.map φ).map (segment a z)⟩

/-- Tracks do not change along a map of simplices. -/
theorem trackOf_eq {m n : ℕ} {φ : C(stdSimplex ℝ (Fin (m + 1)), |X|)}
    {ψ : C(stdSimplex ℝ (Fin (n + 1)), |X|)}
    {α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))}
    (hφ : φ = ψ.comp α) {a z : stdSimplex ℝ (Fin (m + 1))} {a' : stdSimplex ℝ (Fin (n + 1))}
    (ha : α a = a') {v v' : X _⦋0⦌} (hv : v = v')
    (h : FundamentalGroupoid.mk (X.toTopVertex v) = FundamentalGroupoid.mk (φ a))
    (h' : FundamentalGroupoid.mk (X.toTopVertex v') = FundamentalGroupoid.mk (ψ a')) :
    trackOf φ a z v h = trackOf ψ a' (α z) v' h' := by
  subst hφ ha hv
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  exact congrArg (fun g => eqToHom h ≫ (FundamentalGroupoid.map ψ).map g)
    (segment_eq ((FundamentalGroupoid.map α).map (segment a z)))

/-- The point at a vertex of a simplex is the image of that vertex of the topological simplex. -/
theorem mk_toTopVertex_vertex {n : SimplexCategory} (x : X.obj (op n)) (i : Fin (n.len + 1)) :
    FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex x i)) =
      FundamentalGroupoid.mk (SSet.toTopSimplexMap x (stdSimplex.vertex i)) := by
  refine congrArg FundamentalGroupoid.mk ((SSet.toTopVertex_vertex x i).trans (congrArg _ ?_))
  rw [Subsingleton.elim (default : stdSimplex ℝ (Fin (⦋0⦌.len + 1))) (stdSimplex.vertex 0),
    stdSimplex.map_vertex]
  rfl

variable (X) in
/-- The tracks of the points exist: a point is tracked from the vertex of its last step in every
simplex that carries it. -/
theorem exists_track : ∃ t : |X| → Σ (p : |X|) (v : X _⦋0⦌),
      FundamentalGroupoid.mk (X.toTopVertex v) ⟶ FundamentalGroupoid.mk p,
    ∀ (n : SimplexCategory) (x : X.obj (op n)) (z : stdSimplex ℝ (Fin (n.len + 1))),
      t (SSet.toTopSimplexMap x z) = trackOf (SSet.toTopSimplexMap x)
        (stdSimplex.vertex (stepIndex z lastTime)) z
        (HigherCat.vertex x (stepIndex z lastTime)) (mk_toTopVertex_vertex x _) := by
  let T := Σ (p : |X|) (v : X _⦋0⦌),
    FundamentalGroupoid.mk (X.toTopVertex v) ⟶ FundamentalGroupoid.mk p
  let : TopologicalSpace T := ⊤
  obtain ⟨g, hg⟩ := exists_continuousMap_toTopSimplexMap (X := X) (TopCat.of T)
    (fun {n} x => ⟨fun z => trackOf (SSet.toTopSimplexMap x)
      (stdSimplex.vertex (stepIndex z lastTime)) z
      (HigherCat.vertex x (stepIndex z lastTime)) (mk_toTopVertex_vertex x _), continuous_top⟩)
    (fun θ x z => trackOf_eq (α := ⟨stdSimplex.map θ.toOrderHom, stdSimplex.continuous_map _⟩)
      (ContinuousMap.ext (SSet.toTopSimplexMap_map θ x))
      ((stdSimplex.map_vertex θ.toOrderHom _).trans
        (congrArg stdSimplex.vertex (stepIndex_map θ.toOrderHom z lastTime).symm))
      ((HigherCat.vertex_map θ x _).trans
        (congrArg (HigherCat.vertex x) (stepIndex_map θ.toOrderHom z lastTime).symm)) _ _)
  exact ⟨g, hg⟩

/-- A property of arrows holds of an arrow that differs by its end points from one of which it
holds. -/
theorem mem_of_heq (P : MorphismProperty (FundamentalGroupoid |X|))
    {a b a' b' : FundamentalGroupoid |X|} (g : a ⟶ b) (g' : a' ⟶ b') (ha : a = a') (hb : b = b')
    (hg : HEq g g') (h : P g) : P g' := by
  subst ha hb
  exact eq_of_heq hg ▸ h

/-- A property of arrows between vertices that is closed and holds of edge paths holds of the
classes of the paths between vertices inside a simplex. -/
theorem segment_mem (P : MorphismProperty (FundamentalGroupoid |X|))
    (hinv : ∀ {a b} (g : a ⟶ b), P g → P (inv g))
    (hedge : ∀ s : X _⦋1⦌,
      P (X := FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 0)))
        (Y := FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 1)))
        (Path.Homotopic.Quotient.mk (edgePath s)))
    {n : SimplexCategory} (x : X.obj (op n)) (i j : Fin (n.len + 1)) :
    P (eqToHom (mk_toTopVertex_vertex x i) ≫ (FundamentalGroupoid.map
      (SSet.toTopSimplexMap x)).map (segment (stdSimplex.vertex i) (stdSimplex.vertex j)) ≫
        eqToHom (mk_toTopVertex_vertex x j).symm) := by
  have key : ∀ i j : Fin (n.len + 1), i ≤ j → P (eqToHom (mk_toTopVertex_vertex x i) ≫
      (FundamentalGroupoid.map (SSet.toTopSimplexMap x)).map
        (segment (stdSimplex.vertex i) (stdSimplex.vertex j)) ≫
          eqToHom (mk_toTopVertex_vertex x j).symm) := by
    intro i j hij
    let θ : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe (n := n.len) i j hij
    obtain ⟨h₀, h₁, h⟩ := edgeNerve_app_hom (X.map θ.op x)
    have hv : ∀ k, HigherCat.vertex (X.map θ.op x) k = HigherCat.vertex x (θ.toOrderHom k) :=
      HigherCat.vertex_map θ x
    have hd := congr_arg_heq (fun c : ComposableArrows (FundamentalGroupoid |X|) 1 => c.hom)
      (NatTrans.naturality_apply (edgeNerve X) θ.op x)
    have h0 : X.toTopVertex (HigherCat.vertex (X.map θ.op x) 0) =
        X.toTopVertex (HigherCat.vertex x i) := congrArg _ (hv 0)
    have h1 : X.toTopVertex (HigherCat.vertex (X.map θ.op x) 1) =
        X.toTopVertex (HigherCat.vertex x j) := congrArg _ (hv 1)
    refine mem_of_heq P _ _ (congrArg _ h0) (congrArg _ h1) ?_ (hedge (X.map θ.op x))
    refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    refine HEq.trans (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm.trans
      ((heq_of_eq h.symm).trans hd)) ?_
    exact heq_of_eq (congrArg ((FundamentalGroupoid.map (SSet.toTopSimplexMap x)).map)
      (segment_eq ((vertexChain n.len).map (homOfLE hij))))
  rcases le_total i j with h | h
  · exact key i j h
  · have hs : segment (stdSimplex.vertex i) (stdSimplex.vertex j) =
        inv (segment (stdSimplex.vertex j) (stdSimplex.vertex i)) := (segment_eq _).symm
    rw [hs, Functor.map_inv]
    have hgen : ∀ {a b c d : FundamentalGroupoid |X|} (h₁ : a = b) (g : b ⟶ c) (h₂ : c = d),
        inv (eqToHom h₁ ≫ g ≫ eqToHom h₂) = eqToHom h₂.symm ≫ inv g ≫ eqToHom h₁.symm := by
      rintro a _ c _ rfl g rfl
      simp
    exact cast (congrArg (fun g => P g) (hgen _ _ _)) (hinv _ (key j i h))

variable (X) in
/-- The tracks as arrows: every point has an arrow from a vertex, given in each simplex that
carries it by the segment from the vertex of its last step. -/
theorem exists_track_arrow : ∃ (vtx : |X| → X _⦋0⦌)
    (R : ∀ p, FundamentalGroupoid.mk (X.toTopVertex (vtx p)) ⟶ FundamentalGroupoid.mk p),
    ∀ (n : SimplexCategory) (x : X.obj (op n)) (z : stdSimplex ℝ (Fin (n.len + 1))),
      ∃ h, R (SSet.toTopSimplexMap x z) = eqToHom h ≫
        (FundamentalGroupoid.map (SSet.toTopSimplexMap x)).map
          (segment (stdSimplex.vertex (stepIndex z lastTime)) z) := by
  obtain ⟨t, ht⟩ := exists_track X
  have hpt : ∀ p : |X|, (t p).1 = p := fun p => by
    obtain ⟨n, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq p
    rw [ht]
    rfl
  refine ⟨fun p => (t p).2.1, fun p => (t p).2.2 ≫ eqToHom (congrArg _ (hpt p)), ?_⟩
  intro n x z
  have key : ∀ (w : Σ (p : |X|) (v : X _⦋0⦌),
      FundamentalGroupoid.mk (X.toTopVertex v) ⟶ FundamentalGroupoid.mk p) {m : ℕ}
      (φ : C(stdSimplex ℝ (Fin (m + 1)), |X|)) (a z : stdSimplex ℝ (Fin (m + 1))) (v : X _⦋0⦌)
      (h : FundamentalGroupoid.mk (X.toTopVertex v) = FundamentalGroupoid.mk (φ a))
      (hw : w.1 = φ z), w = trackOf φ a z v h →
        ∃ h' : FundamentalGroupoid.mk (X.toTopVertex w.2.1) = FundamentalGroupoid.mk (φ a),
          w.2.2 ≫ eqToHom (congrArg _ hw) =
            eqToHom h' ≫ (FundamentalGroupoid.map φ).map (segment a z) := by
    rintro w m φ a z v h hw rfl
    exact ⟨h, Category.comp_id _⟩
  exact key _ _ _ _ _ _ (hpt _) (ht n x z)

/-- A property of arrows between vertices that holds of identities and edge paths and is closed
under composition and inversion extends to one that holds of every path class in a simplex. -/
theorem exists_tracks (P : MorphismProperty (FundamentalGroupoid |X|))
    (hcomp : ∀ {a b c} (g : a ⟶ b) (h : b ⟶ c), P g → P h → P (g ≫ h))
    (hinv : ∀ {a b} (g : a ⟶ b), P g → P (inv g))
    (hedge : ∀ s : X _⦋1⦌,
      P (X := FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 0)))
        (Y := FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 1)))
        (Path.Homotopic.Quotient.mk (edgePath s))) :
    ∃ Q : MorphismProperty (FundamentalGroupoid |X|),
      (∀ {a b c} (g : a ⟶ b) (h : b ⟶ c), Q g → Q h → Q (g ≫ h)) ∧
      (∀ {a b} (g : a ⟶ b), Q g → Q (inv g)) ∧
      (∀ (n : SimplexCategory) (x : X.obj (op n))
        {z z' : FundamentalGroupoid (stdSimplex ℝ (Fin (n.len + 1)))} (g : z ⟶ z'),
          Q ((FundamentalGroupoid.map (SSet.toTopSimplexMap x)).map g)) ∧
      ∀ (v w : X _⦋0⦌)
        (g : FundamentalGroupoid.mk (X.toTopVertex v) ⟶ FundamentalGroupoid.mk (X.toTopVertex w)),
          Q g → P g := by
  obtain ⟨vtx, R, hR⟩ := exists_track_arrow X
  have hseg {n : SimplexCategory} (x : X.obj (op n)) (i j : Fin (n.len + 1)) :=
    segment_mem P hinv hedge x i j
  refine ⟨fun a b g => P (R a.as ≫ g ≫ inv (R b.as)), ?_, ?_, ?_, ?_⟩
  · intro a b c g h hg hh
    simpa [MorphismProperty] using hcomp _ _ hg hh
  · intro a b g hg
    simpa using hinv _ hg
  · intro n x z z' g
    obtain ⟨h, hz⟩ := hR n x z.as
    obtain ⟨h', hz'⟩ := hR n x z'.as
    have hv := hseg x (stepIndex z.as lastTime) (stepIndex z'.as lastTime)
    have hg : segment (stdSimplex.vertex (stepIndex z.as lastTime))
        (stdSimplex.vertex (stepIndex z'.as lastTime)) =
          segment _ z.as ≫ g ≫ inv (segment _ z'.as) := (segment_eq _).symm
    rw [hg] at hv
    refine mem_of_heq P _ _ ((mk_toTopVertex_vertex x _).trans h.symm)
      ((mk_toTopVertex_vertex x _).trans h'.symm) ?_ hv
    refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
    have hgen : ∀ {a b c d e w : FundamentalGroupoid |X|} (h₁ : a = b) (p : b ⟶ c) (g : c ⟶ d)
        (h₂ : w = e) (q : e ⟶ d),
        HEq (p ≫ g ≫ inv q) ((eqToHom h₁ ≫ p) ≫ g ≫ inv (eqToHom h₂ ≫ q)) := by
      rintro a _ c d e _ rfl p g rfl q
      simp
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv]
    exact (hgen h _ _ h' _).trans (heq_of_eq (congrArg₂ (fun p q =>
      p ≫ (FundamentalGroupoid.map (SSet.toTopSimplexMap x)).map g ≫ inv q) hz hz').symm)
  · intro v w g hg
    have hid : ∀ v : X _⦋0⦌, P (R (X.toTopVertex v)) := fun v => by
      rw [SSet.toTopVertex_eq v]
      obtain ⟨h, hz⟩ := hR ⦋0⦌ v default
      have hv := hseg v (stepIndex (default : stdSimplex ℝ (Fin (⦋0⦌.len + 1))) lastTime) 0
      have h0 : (default : stdSimplex ℝ (Fin (⦋0⦌.len + 1))) = stdSimplex.vertex 0 :=
        Subsingleton.elim _ _
      refine mem_of_heq P _ _ ((mk_toTopVertex_vertex v _).trans h.symm)
        ((mk_toTopVertex_vertex v 0).trans (by rw [h0])) ?_ hv
      refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
      rw [hz]
      refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
      rw [h0]
      rfl
    have := hcomp _ _ (hinv _ (hid v)) (hcomp _ _ hg (hid w))
    simpa using this

end CobordismGeneral.Monodromy
