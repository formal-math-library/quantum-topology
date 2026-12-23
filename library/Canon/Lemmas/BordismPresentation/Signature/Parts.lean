/-
The connected parts of the bounding manifolds of the cells of the signature bordism bicategory.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.CylinderCollar

/-!
# Every part of a bounding manifold meets its bordism

Every component of a bounding surface has boundary, so every component of a closed-up surface,
of a bounding 3-manifold, of a closed-up 3-manifold and of a bounding 4-manifold contains a point
of the surface, respectively of the bordism, itself.  Hence the signature weight of a
representative can be read at the points of its bordism.

## Main results

* `BordismB.CSig.Hom.exists_inclBordism_mem`,
  `BordismB.CSig.Hom.exists_boundaryIncl_inclBordism_mem`: for surfaces.
* `BordismB.CSig.TwoHom.exists_inclBordism_mem`,
  `BordismB.CSig.TwoHom.exists_boundaryIncl_inclBordism_mem`: for bordisms with corners.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

variable {A B : Obj}

/-- A continuous map carries a connected component into a connected component. -/
theorem mem_connectedComponent_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {a b : X} (h : a ∈ connectedComponent b) :
    f a ∈ connectedComponent (f b) :=
  hf.image_connectedComponent_subset b ⟨a, h, rfl⟩

/-- Membership of connected components is transitive. -/
theorem mem_connectedComponent_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (h : a ∈ connectedComponent b) (h' : b ∈ connectedComponent c) : a ∈ connectedComponent c :=
  (connectedComponent_eq h').symm ▸ h

/-- Every component of the closed-up surface of a 1-morphism contains a point of its surface. -/
theorem Hom.exists_inclBordism_mem (f : Hom A B) (q : f.closed.carrier) :
    ∃ s, f.inclBordism s ∈ connectedComponent q := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hIn, hS⟩ := f.isClosedUp
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  rcases hC.range_union.ge (mem_univ q) with ⟨g, rfl⟩ | ⟨p, rfl⟩
  · rcases hG.range_union.ge (mem_univ g) with ⟨p, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨y, hy⟩ := A.componentwise.1 p
      refine ⟨f.bordism.inCollar (Manifold.halfLineMk 0, y), ?_⟩
      rw [congrFun hS _, comp_apply, ← (hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
      exact mem_connectedComponent_map (hC.continuous_left.comp hG.continuous_left) hy
    · exact ⟨s, by rw [congrFun hS s]; exact mem_connectedComponent⟩
  · obtain ⟨y, hy⟩ := B.componentwise.1 p
    obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    refine ⟨f.bordism.outCollar (Manifold.halfLineMk 0, y), ?_⟩
    rw [congrFun hS _, comp_apply, he _ (h0.trans_lt hε), (hC.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    exact mem_connectedComponent_map hC.continuous_right hy

/-- Every component of the bounding 3-manifold of a 1-morphism contains a point of its
surface. -/
theorem Hom.exists_boundaryIncl_inclBordism_mem (f : Hom A B) (w : f.bounding.carrier) :
    ∃ s, f.boundaryIncl (f.inclBordism s) ∈ connectedComponent w := by
  obtain ⟨q, hq⟩ := f.componentwise.1 w
  obtain ⟨s, hs⟩ := f.exists_inclBordism_mem q
  exact ⟨s, mem_connectedComponent_trans
    (mem_connectedComponent_map
      (f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp (by fun_prop)) hs) hq⟩

variable {f g : Hom A B}

/-- The faces of a bordism in its closed-up 3-manifold lie on the bounding 3-manifolds of the two
surfaces. -/
theorem TwoHom.incl_faces (x : TwoHom f g) :
    (∀ p : f.bordism.carrier,
        x.inclBordism (x.bordism.sourceCollar (Manifold.halfLineMk 0, p)) =
          x.inclSource (f.boundaryIncl (f.inclBordism p))) ∧
      (∀ p : g.bordism.carrier,
        x.inclBordism (x.bordism.targetCollar (Manifold.halfLineMk 0, p)) =
          x.inclTarget (g.boundaryIncl (g.inclBordism p))) ∧
      (∀ p : A.bounding.carrier,
        x.inclIn ((TwoBordism.cylinder A.bounding).sourceCollar (Manifold.halfLineMk 0, p)) =
          x.inclSource (f.boundaryIncl (f.inclIn p))) ∧
      ∀ p : B.bounding.reverse.carrier,
        x.inclOut ((TwoBordism.cylinder B.bounding.reverse).sourceCollar
          (Manifold.halfLineMk 0, p)) = x.inclSource (f.boundaryIncl (f.inclOut p)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨hcI, hcS, -, hdS⟩, hR, hC, eS, eIn, eX, eOut⟩ := x.isClosedUp
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  obtain ⟨ε₁, hε₁, hPs⟩ := hP.2.2.2.2.2.1
  obtain ⟨ε₂, hε₂, hPt⟩ := hP.2.2.2.2.2.2
  obtain ⟨ε₃, hε₃, hQs⟩ := hQ.2.2.2.2.2.1
  obtain ⟨ε₄, hε₄, hQt⟩ := hQ.2.2.2.2.2.2
  obtain ⟨ε₅, hε₅, hRt⟩ := hR.2.2.1
  -- the source face of the middle bordism is the boundary of the bounding manifold of the source
  have hsrc : ∀ q : f.closed.carrier,
      n (l₂ (Q.sourceCollar (Manifold.halfLineMk 0, q))) = n (l₁ (f.boundaryIncl q)) := fun q =>
    congrArg n ((hR.1.2.2.1.2 _ _).2 ⟨q, rfl, rfl⟩).symm
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · simp only [eX, eS, comp_apply]
    rw [(hPs _ (h0.trans_lt hε₁)).2 p, (hQs _ (h0.trans_lt hε₃)).1, ← congrFun hcS p]
    exact hsrc _
  · simp only [eX, comp_apply]
    rw [(hPt _ (h0.trans_lt hε₂)).2 p, (hQt _ (h0.trans_lt hε₄)).1, hRt _ (h0.trans_lt hε₅),
      ← congrFun hdS p]
    exact (hC.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩
  · simp only [eIn, eS, comp_apply]
    rw [(hPs _ (h0.trans_lt hε₁)).1 p, (hQs _ (h0.trans_lt hε₃)).1, ← congrFun hcI p]
    exact hsrc _
  · simp only [eOut, eS, comp_apply]
    rw [(hQs _ (h0.trans_lt hε₃)).2 p]
    exact hsrc _

/-- The five inclusions into the closed-up 3-manifold of a representative are continuous and
cover it. -/
theorem TwoHom.continuous_incl_and_cover (x : TwoHom f g) :
    (Continuous x.inclSource ∧ Continuous x.inclIn ∧ Continuous x.inclBordism ∧
        Continuous x.inclOut ∧ Continuous x.inclTarget) ∧
      ∀ q, q ∈ range x.inclSource ∨ q ∈ range x.inclIn ∨ q ∈ range x.inclBordism ∨
        q ∈ range x.inclOut ∨ q ∈ range x.inclTarget := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    eS, eIn, eX, eOut⟩ := x.isClosedUp
  obtain ⟨⟨cn, cT⟩, -, ⟨hn, -⟩, -⟩ := hC
  obtain ⟨⟨cl₁, cl₂⟩, -, ⟨hl, -⟩, -⟩ := hR.1
  obtain ⟨⟨ck₁, ck₂⟩, -, ⟨hk, -⟩, -⟩ := hQ.2.2.1
  obtain ⟨⟨cj₁, cj₂⟩, -, ⟨hj, -⟩, -⟩ := hP.2.2.1
  refine ⟨⟨eS ▸ cn.comp cl₁, eIn ▸ cn.comp (cl₂.comp (ck₁.comp cj₁)),
    eX ▸ cn.comp (cl₂.comp (ck₁.comp cj₂)), eOut ▸ cn.comp (cl₂.comp ck₂), cT⟩, fun q => ?_⟩
  rcases hn.ge (mem_univ q) with ⟨r, rfl⟩ | h
  · rcases hl.ge (mem_univ r) with ⟨s, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨s, congrFun eS s⟩
    · rcases hk.ge (mem_univ u) with ⟨v, rfl⟩ | ⟨s, rfl⟩
      · rcases hj.ge (mem_univ v) with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact Or.inr (Or.inl ⟨s, congrFun eIn s⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨s, congrFun eX s⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, congrFun eOut s⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- The bottom of a segment lies in the component of each point above it. -/
theorem sourceCollar_cylinder_mem {M N : ClosedOrientedManifold 1} (F : BordismB M N)
    (r : (TwoBordism.cylinder F).carrier) :
    (TwoBordism.cylinder F).sourceCollar (Manifold.halfLineMk 0, r.2) ∈ connectedComponent r := by
  have h : (TwoBordism.cylinder F).sourceCollar (Manifold.halfLineMk 0, r.2) = (0, r.2) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    exact (cylinderInCollar_fst_eq_zero_iff (Manifold.halfLineMk 0, r.2)).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  rw [h]
  exact mem_connectedComponent_map (f := fun u : Icc (0 : ℝ) 1 => ((u, r.2) : _ × F.carrier))
    (by fun_prop) (b := r.1) (PreconnectedSpace.connectedComponent_eq_univ r.1 ▸ mem_univ _)

/-- Every component of the closed-up 3-manifold of a representative contains a point of its
bordism. -/
theorem TwoHom.exists_inclBordism_mem (x : TwoHom f g) (q : x.closed.carrier) :
    ∃ p, x.inclBordism p ∈ connectedComponent q := by
  obtain ⟨hsrc, htgt, hIn, hOut⟩ := x.incl_faces
  obtain ⟨⟨cS, cIn, -, cOut, cT⟩, hcov⟩ := x.continuous_incl_and_cover
  have hS : ∀ w, ∃ p, x.inclBordism p ∈ connectedComponent (x.inclSource w) := fun w => by
    obtain ⟨s, hs⟩ := f.exists_boundaryIncl_inclBordism_mem w
    exact ⟨_, (hsrc s).symm ▸ mem_connectedComponent_map cS hs⟩
  rcases hcov q with ⟨w, rfl⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨r, rfl⟩ | ⟨w, rfl⟩
  · exact hS w
  · obtain ⟨p, hp⟩ := hS (f.boundaryIncl (f.inclIn r.2))
    refine ⟨p, mem_connectedComponent_trans hp ?_⟩
    rw [← hIn]
    exact mem_connectedComponent_map cIn (sourceCollar_cylinder_mem A.bounding r)
  · exact ⟨p, mem_connectedComponent⟩
  · obtain ⟨p, hp⟩ := hS (f.boundaryIncl (f.inclOut r.2))
    refine ⟨p, mem_connectedComponent_trans hp ?_⟩
    rw [← hOut]
    exact mem_connectedComponent_map cOut (sourceCollar_cylinder_mem B.bounding.reverse r)
  · obtain ⟨s, hs⟩ := g.exists_boundaryIncl_inclBordism_mem w
    exact ⟨_, (htgt s).symm ▸ mem_connectedComponent_map cT hs⟩

/-- Every component of the bounding 4-manifold of a representative contains a point of its
bordism. -/
theorem TwoHom.exists_boundaryIncl_inclBordism_mem (x : TwoHom f g) (w : x.bounding.carrier) :
    ∃ p, x.boundaryIncl (x.inclBordism p) ∈ connectedComponent w := by
  obtain ⟨q, hq⟩ := x.componentwise.1 w
  obtain ⟨p, hp⟩ := x.exists_inclBordism_mem q
  exact ⟨p, mem_connectedComponent_trans
    (mem_connectedComponent_map
      (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp (by fun_prop)) hp) hq⟩

end BordismB.CSig

end
