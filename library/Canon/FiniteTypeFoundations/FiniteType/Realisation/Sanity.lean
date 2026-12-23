import Canon.Clasper.GraphRealisation.Sanity
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.AtlasOffClosed
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.ThetaRealisation
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.Lemmas.FiniteTypeFoundations.Realisation.LeafMeridian
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryCollar
import Canon.Lemmas.FurtherTheory.ClasperFission.FissionFamily
import Canon.Lemmas.FurtherTheory.ClasperFission.Untwisted
import Canon.Lemmas.FurtherTheory.ClasperOrientation.Hopf
import Canon.Lemmas.FurtherTheory.ClasperOrientation.Opposite
import Canon.Lemmas.FurtherTheory.ClasperOrientation.Tripod
import Canon.Lemmas.FurtherTheory.ColourCurve.Basis
import Canon.Lemmas.FurtherTheory.ColourCurve.Classes
import Canon.Lemmas.FurtherTheory.ColourCurve.Crossing
import Canon.Lemmas.FurtherTheory.ColourCurve.Discs
import Canon.Lemmas.FurtherNotions.NullFission.LeafLoops
import Canon.Lemmas.FurtherNotions.Realisation.LinkedLeaves

/-!
# Tests for realisations of Jacobi diagrams in cobordisms

* The curves of the colours: values, sense, sides and periodicity; the curve of a bottom colour
  stays in the plane of a meridian disc. The curves of `j⁻` and `j⁺` have the classes `α_j` and
  `β_j`, the first bounds in the handlebody and the second in the cube with tunnels, and they cross
  once, with `α_j · β_j = 1`. The first homology of a Lagrangian cobordism is free on them.
* A topological realisation has a disc, an annulus and a band for each vertex, leg and edge; it is
  connected if the diagram is.
* The inner circle of the annulus at a leg, run as part of the boundary of the oriented surface, is
  homotopic to the boundary curve of the colour. With the other sense of the cores the clasper would
  realise the diagram with the opposite orders, which differs by a sign for each vertex.
* Fission splits every graph clasper without disk-leaves in which no edge joins two leaves. It
  leaves a Y-graph as it is, keeps the nodes and cuts every edge between two of them. Surgery on the
  two leaves that replace an edge links with the same sign as the edge. The new leaves are not
  linked with the given set `γ`: in `ℝ³` a graph clasper splits into Y-graphs into which it does not
  split away from a meridian of one of their leaves.
* Examples: in every cobordism the diagrams with a realisation are those without struts, and every
  topological realisation splits into one. The Y-graphs that realise the tripod are its topological
  realisations.
* Link: the Y-graphs of a realisation of a closed graph can be joined to a topological realisation
  of the diagram without legs.
* Non-examples: a strut is realised by nothing, nor is a graph with two vertices by one clasper
  taken twice.
* The push-offs of two legs have disjoint cores, the parallel of a push-off has the depth of its
  core, and the core of the leaf at a leg is homotopic to the boundary curve of its colour. The two
  leaves at an edge between vertices are a Hopf link in a ball, and have framing zero.
* In a Lagrangian cobordism the colours of a tripod which a Y-graph realises are known up to a
  rotation, and Y-graphs in disjoint simply connected sets realise no edge between two vertices.
-/

noncomputable section

namespace FiniteTypeFoundations.RealisationSanity

open Set Topology
open scoped Manifold ContDiff TensorProduct
open FurtherTheory.ColourCurve

variable {g f n m : ℕ}

/-- Values: the parallel on top starts at the right foot and is at the top of the handle after a
quarter turn; the meridian below starts at the top of the tube and then goes to the back. -/
theorem colourCurve_values :
    (colourCurve (g := 1) (f := 1) (.inl 0) 0 : Space) = !₂[1 / 3, 0, 1] ∧
      (colourCurve (g := 1) (f := 1) (.inl 0) (Real.pi / 2) : Space) = !₂[0, 0, 4 / 3] ∧
      (colourCurve (g := 1) (f := 1) (.inr 0) 0 : Space) = !₂[0, 0, -(2 / 3)] ∧
      (colourCurve (g := 1) (f := 1) (.inr 0) (Real.pi / 2) : Space) = !₂[0, 1 / 12, -(3 / 4)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [colourCurve, modelTop, modelBottom, parallelPoint, meridianPoint, handlePoint,
      vertical]

/-- A top colour stands for a curve at height at least `1`, a bottom one for a curve at height at
most `0`. -/
theorem colourCurve_sides (j : Fin g) (j' : Fin f) (t : ℝ) :
    1 ≤ (colourCurve (g := g) (f := f) (.inl j) t : Space) 2 ∧
      (colourCurve (g := g) (f := f) (.inr j') t : Space) 2 ≤ 0 := by
  constructor
  · simp [colourCurve, modelTop, parallelPoint, handlePoint, vertical]
  · have := Real.cos_le_one t
    simp [colourCurve, modelBottom, meridianPoint, handlePoint, vertical]
    linarith

/-- The curve of a bottom colour stays in the plane across its handle, where it bounds a disc in
the handlebody. -/
theorem colourCurve_inr_plane (j : Fin f) (t : ℝ) :
    handleCoord f j ((colourCurve (g := g) (f := f) (.inr j) t : Space) + vertical) = 0 := by
  simp only [colourCurve, modelBottom, ContinuousMap.coe_mk, sub_add_cancel, meridianPoint,
    handleCoord_handlePoint, sub_self, add_zero]

/-- The curves close up after one turn. -/
theorem colourCurve_periodic (a : Fin g ⊕ Fin f) (t : ℝ) :
    colourCurve a (t + 2 * Real.pi) = colourCurve a t := by
  rcases a with j | j <;> apply Subtype.ext <;>
    simp [colourCurve, modelTop, modelBottom, parallelPoint, meridianPoint]

/-- The curves are simple, and those of different colours are disjoint. -/
theorem colourCurve_eq_iff (a b : Fin g ⊕ Fin f) (s t : ℝ) :
    colourCurve a s = colourCurve b t ↔ a = b ∧ ∃ k : ℤ, s = t + k * (2 * Real.pi) := by
  have hne : ∀ (j : Fin g) (j' : Fin f) (s t : ℝ),
      colourCurve (g := g) (f := f) (.inl j) s ≠ colourCurve (.inr j') t := fun j j' s t h => by
    have e := congrArg (fun q : Space => q 2) (congrArg Subtype.val h)
    have := Real.cos_le_one t
    simp [colourCurve, modelTop, modelBottom, parallelPoint, meridianPoint, handlePoint,
      vertical] at e
    linarith [le_max_left 0 (Real.sin s / 3)]
  rcases a with i | i <;> rcases b with j | j
  · rw [Sum.inl.injEq, ← parallelPoint_eq_iff]
    exact Subtype.ext_iff.trans (add_left_inj vertical)
  · simp [hne]
  · simpa using fun h => (hne _ _ _ _ h.symm).elim
  · rw [Sum.inr.injEq, ← meridianPoint_eq_iff]
    exact Subtype.ext_iff.trans (sub_left_inj (a := vertical))

/-- **The curve of `j⁻` is `α_j`**: as a circle on the bottom surface it has that class. -/
theorem class_colourCurve_inr (j : Fin f) :
    ∃ y : C(Circle, standardSurface f),
      (∀ t, modelBottom g f (y (Circle.exp t)) = colourCurve (.inr j) t) ∧
        firstHomologyMap y (loopClassInt (Circle.loop 0 1)) = meridianClass j := by
  obtain ⟨y, hy⟩ := exists_circle (continuous_meridianPoint j) (meridianPoint_mem j)
    fun t => by simp [meridianPoint]
  exact ⟨y, fun t => congrArg (modelBottom g f) (Subtype.ext (hy t)), circle_class y hy⟩

/-- **The curve of `j⁺` is `β_j`**: as a circle on the top surface it has that class. -/
theorem class_colourCurve_inl (j : Fin g) :
    ∃ y : C(Circle, standardSurface g),
      (∀ t, modelTop g f (y (Circle.exp t)) = colourCurve (.inl j) t) ∧
        firstHomologyMap y (loopClassInt (Circle.loop 0 1)) = parallelClass j := by
  obtain ⟨y, hy⟩ := exists_circle (continuous_parallelPoint j) (parallelPoint_mem j)
    fun t => by simp [parallelPoint]
  exact ⟨y, fun t => congrArg (modelTop g f) (Subtype.ext (hy t)), circle_class y hy⟩

/-- **The curve of `j⁻` bounds in the handlebody** below the bottom surface, as the classes in `A_f`
do, and not in the cube with tunnels above it. -/
theorem disc_colourCurve_inr (j : Fin f) :
    BoundsDisc (standardHandlebody f) (fun t => colourCurve (g := g) (.inr j) t + vertical) ∧
      ¬ BoundsDisc (tunnelCube f) fun t => colourCurve (g := g) (.inr j) t + vertical := by
  have e : (fun t => (colourCurve (g := g) (.inr j) t : Space) + vertical) = meridianPoint j :=
    funext fun t => sub_add_cancel _ _
  rw [e]
  exact ⟨boundsDisc_meridianPoint j, not_boundsDisc_meridianPoint j⟩

/-- **The curve of `j⁺` bounds in the cube with tunnels** above the top surface, as the classes in
`B_g` do, and not in the handlebody below it. -/
theorem disc_colourCurve_inl (j : Fin g) :
    BoundsDisc (tunnelCube g) (fun t => colourCurve (f := f) (.inl j) t - vertical) ∧
      ¬ BoundsDisc (standardHandlebody g) fun t => colourCurve (f := f) (.inl j) t - vertical := by
  have e : (fun t => (colourCurve (f := f) (.inl j) t : Space) - vertical) = parallelPoint j :=
    funext fun t => add_sub_cancel_right _ _
  rw [e]
  exact ⟨boundsDisc_parallelPoint j, not_boundsDisc_parallelPoint j⟩

/-- **`α_i · β_j = δ_ij`**: moved to one surface `F_g`, the curves of `i⁻` and `j⁺` meet only for
`i = j`, and then once, at the top of the handle. -/
theorem crossing_colourCurve (i j : Fin g) (s t : ℝ) :
    (colourCurve (g := g) (f := g) (.inr i) s : Space) + vertical =
        colourCurve (g := g) (f := g) (.inl j) t - vertical ↔
      i = j ∧ Real.cos s = 1 ∧ Real.sin t = 1 := by
  rw [← meridianPoint_eq_parallelPoint_iff]
  simp [colourCurve, modelTop, modelBottom]

/-- There the velocities of `α_i` and `β_i` and the upward normal are a positive frame, and this
normal points out of the handlebody. -/
theorem crossing_colourCurve_pos {i j : Fin g} {s t : ℝ}
    (h : (colourCurve (g := g) (f := g) (.inr i) s : Space) + vertical =
      colourCurve (g := g) (f := g) (.inl j) t - vertical) :
    0 < (Matrix.of
        ![(deriv (fun s => (colourCurve (g := g) (f := g) (.inr i) s : Space)) s).ofLp,
          (deriv (fun t => (colourCurve (g := g) (f := g) (.inl j) t : Space)) t).ofLp,
          vertical.ofLp]).det ∧
      ∀ r > (0 : ℝ), (colourCurve (g := g) (f := g) (.inr i) s : Space) + vertical + r • vertical ∉
        standardHandlebody g := by
  obtain ⟨-, hs, ht⟩ := (crossing_colourCurve i j s t).1 h
  have h1 : HasDerivAt (fun s => (colourCurve (g := g) (f := g) (.inr i) s : Space))
    !₂[0, 1 / 12, 0] s := (hasDerivAt_meridianPoint i hs).sub_const vertical
  have h2 : HasDerivAt (fun t => (colourCurve (g := g) (f := g) (.inl j) t : Space))
    !₂[-(2 / (3 * ((g : ℝ) + 1))), 0, 0] t := (hasDerivAt_parallelPoint j ht).add_const vertical
  constructor
  · rw [h1.deriv, h2.deriv, Matrix.det_fin_three]
    simp [vertical]
    positivity
  · intro r hr
    have e : (colourCurve (g := g) (f := g) (.inr i) s : Space) + vertical = meridianPoint i s :=
      sub_add_cancel _ _
    rw [e]
    exact meridianPoint_add_smul_notMem i hs hr

open CylinderLie in
/-- Link: these are the values of the intersection form on the rational homology of `F_g`. -/
theorem intersectionForm_colourCurve {B : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (hB : IsIntersectionForm B) {i j : Fin g} {a b : C(Circle, standardSurface g)}
    (ha : ∀ t, modelBottom g g (a (Circle.exp t)) = colourCurve (.inr i) t)
    (hb : ∀ t, modelTop g g (b (Circle.exp t)) = colourCurve (.inl j) t) :
    B ((1 : ℚ) ⊗ₜ[ℤ] firstHomologyMap a (loopClassInt (Circle.loop 0 1)))
      ((1 : ℚ) ⊗ₜ[ℤ] firstHomologyMap b (loopClassInt (Circle.loop 0 1))) =
        if i = j then 1 else 0 := by
  have ea : firstHomologyMap a (loopClassInt (Circle.loop 0 1)) = meridianClass i :=
    circle_class a fun t => sub_left_injective (congrArg Subtype.val (ha t))
  have eb : firstHomologyMap b (loopClassInt (Circle.loop 0 1)) = parallelClass j :=
    circle_class b fun t => add_left_injective _ (congrArg Subtype.val (hb t))
  rw [ea, eb]
  exact (hB.2 i j).2.2

/-- **The colours are a basis**: the first homology of a Lagrangian cobordism from `F_g` to `F_f` is
free on the classes of the curves of the colours. -/
theorem basis_colourCurve {M : Cobordism g f} (hM : M.IsLagrangian)
    {a : Fin g ⊕ Fin f → C(Circle, M.carrier)}
    (ha : ∀ x t, a x (Circle.exp t) = M.param (colourCurve x t)) :
    LinearIndependent ℤ (fun x => firstHomologyMap (a x) (loopClassInt (Circle.loop 0 1))) ∧
      Submodule.span ℤ (range fun x =>
        firstHomologyMap (a x) (loopClassInt (Circle.loop 0 1))) = ⊤ := by
  have e : (fun x => firstHomologyMap (a x) (loopClassInt (Circle.loop 0 1))) = M.meridianClass :=
    funext fun x => FurtherTheory.map_colourCircle (ha x)
  rw [e]
  exact ⟨linearIndependent_meridianClass hM, span_meridianClass hM⟩

/-- The core of a leaf lies on the surface of the clasper. -/
theorem core_mem_carrier {M : Cobordism g f} {P : M.InteriorPiece}
    {G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → P.space.carrier}
    (h : Clasper.IsAtlas P.space.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (l : Fin G.numLeaves) (t : ℝ) : χ (Sum.inl l) (0, Complex.exp (t * Complex.I)) ∈ G.carrier := by
  refine Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨l, ?_⟩)))
  rw [h.2.2.1]
  refine ⟨_, ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩, rfl⟩
  · simp [Complex.norm_exp_ofReal_mul_I]; norm_num
  · refine le_trans (Complex.re_le_norm _) ?_
    simp [Clasper.slotDir, Complex.norm_exp]
  · simp [Complex.norm_exp_ofReal_mul_I]; norm_num

/-- The pieces of a topological realisation: a disc for each vertex, an annulus for each leg and a
band for each edge. -/
theorem numEdges_of_isTopologicalRealisation {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsTopologicalRealisation D col P C) :
    C.numNodes = n ∧ C.numLeaves = m ∧ C.numDiskLeaves = 0 ∧ 2 * C.numEdges = 3 * n + m := by
  obtain ⟨node, ends, χ, -, h0, -, leaf, -⟩ := h
  have hn : n = C.numNodes := by simpa using Fintype.card_congr node
  have hm : m = C.numLeaves := by simpa using Fintype.card_congr leaf
  refine ⟨hn.symm, hm.symm, h0, ?_⟩
  have := Fintype.card_congr ends
  simp [h0, ← hn, ← hm] at this
  omega

/-- The thickening of a connected diagram is connected. -/
theorem isConnected_carrier {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
    {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hD : D.Connected) (h : IsTopologicalRealisation D col P C) : IsConnected C.carrier := by
  obtain ⟨node, ends, χ, -, h0, hat, leaf, c, d, he, -⟩ := h
  let k : Fin n ⊕ Fin m → Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes :=
    Sum.elim (fun v => .inr (.inr (node v))) fun l => .inl (leaf l)
  have hk : ∀ x, Clasper.endConstituent (halfEdgePlace node leaf x) =
      k (Jacobi.Diagram.vertexOf x) := by
    rintro (a | l) <;> rfl
  obtain ⟨⟨a⟩, hl⟩ := hD
  refine ⟨?_, hat.isPreconnected_carrier (k a) fun b => ?_⟩
  · rcases a with v | l
    · exact ⟨_, .inl (.inr (mem_iUnion.2 ⟨node v, by
        rw [hat.2.2.2.2.1]; exact ⟨_, Clasper.zero_one_mem_stdDisc, rfl⟩⟩))⟩
    · exact ⟨_, .inl (.inl (.inl (mem_iUnion.2 ⟨leaf l, by
        rw [hat.2.2.1]; exact ⟨_, Clasper.zero_one_mem_stdAnnulus, rfl⟩⟩)))⟩
  · obtain ⟨b, rfl⟩ : ∃ b', k b' = b := by
      rcases b with l | e | v
      · exact ⟨.inr (leaf.symm l), congrArg _ (leaf.apply_symm_apply l)⟩
      · exact (Fin.cast h0 e).elim0
      · exact ⟨.inl (node.symm v), congrArg (Sum.inr ∘ Sum.inr) (node.apply_symm_apply v)⟩
    refine (hl a b).lift k ?_
    rintro _ _ ⟨x, rfl, rfl⟩
    exact ⟨_, _, he x, hk _, hk _⟩

/-- A path round the inner circle of the standard annulus with the orientation of the boundary: its
velocity is the outward normal `-b t` after a positive quarter turn. -/
theorem boundary_eq_exp {b : ℝ → ℂ} (h0 : b 0 = 1 / 2)
    (hb : ∀ t, HasDerivAt b (Complex.I * -b t) t) (t : ℝ) :
    b t = Complex.exp (-(t * Complex.I)) / 2 := by
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := fun t => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => b t * Complex.exp (t * Complex.I)) 0 t := fun t => by
    have := (hb t).mul (he t)
    rwa [show Complex.I * -b t * Complex.exp (t * Complex.I) +
      b t * (Complex.exp (t * Complex.I) * Complex.I) = 0 by ring] at this
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  rw [Complex.exp_neg, eq_div_iff two_ne_zero, ← mul_eq_one_iff_eq_inv₀ (Complex.exp_ne_zero _),
    mul_right_comm, h2]
  simp [h0]

/-- The core of the annulus at a leg runs beside its inner circle `b`, with the orientation of the
boundary. -/
theorem isPushOff_boundary {M : Cobordism g f} {P : M.InteriorPiece}
    {c : modelSurface g f × ℝ → M.carrier} {d : ℝ} {a : Fin g ⊕ Fin f}
    {χ : ℝ × ℂ → P.space.carrier} (h : IsPushOff P c d (colourCurve a) χ) {b : ℝ → ℂ}
    (h0 : b 0 = 1 / 2) (hb : ∀ t, HasDerivAt b (Complex.I * -b t) t) (t : ℝ) :
    P.map (χ (0, 2 * b t)) = c (colourCurve a t, d) := by
  rw [boundary_eq_exp h0 hb, mul_div_cancel₀ _ two_ne_zero]
  exact (h t).1

/-- **The sense of the cores.** In star charts that follow the orders at the vertices, the inner
circle of the annulus at a leg, run as part of the boundary of the oriented surface, is freely
homotopic in the cobordism to the boundary curve of the colour of the leg. -/
theorem homotopic_boundary_of_isTopologicalRealisation {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsTopologicalRealisation D col P C) :
    ∃ (node : Fin n ≃ Fin C.numNodes) (leaf : Fin m ≃ Fin C.numLeaves)
      (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃
        Fin C.numEdges × Bool)
      (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier),
      Clasper.IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false)
        χ ∧
      (∀ x, (ends (halfEdgePlace node leaf x)).1 = (ends (halfEdgePlace node leaf (D.pair x))).1) ∧
      ∀ (l : Fin m) (b : ℝ → ℂ), b 0 = 1 / 2 → (∀ t, HasDerivAt b (Complex.I * -b t) t) →
        ∃ a a₀ : C(Circle, M.carrier),
          (∀ t, a (Circle.exp t) = P.map (χ (.inl (leaf l)) (0, b t))) ∧
          (∀ t, a₀ (Circle.exp t) = M.param (colourCurve (col l) t)) ∧ a.Homotopic a₀ := by
  obtain ⟨node, ends, χ, -, -, hat, leaf, c, d, he, hc, hc0, -, hd, hpush⟩ := h
  refine ⟨node, leaf, ends, χ, hat, he, fun l b h0 hb => ?_⟩
  obtain ⟨a, a₀, ha, ha₀, haa⟩ := FurtherTheory.exists_core_homotopic hc hc0 (hd l) (hpush l)
  let k : unitInterval × Circle → ℂ := fun p =>
    (((1 + p.1 : ℝ) / 2 : ℝ) : ℂ) * ((p.2⁻¹ : Circle) : ℂ)
  have hk : ∀ p, ((0 : ℝ), k p) ∈ Clasper.stdAnnulus := fun p =>
    FurtherNotions.NullFission.mem_stdAnnulus_of_norm (by
      have h0 := p.1.2.1
      have h1 := p.1.2.2
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      constructor <;> linarith)
  have hkc : Continuous k := by fun_prop
  have hχ : ContinuousOn (χ (.inl (leaf l))) Clasper.stdAnnulus :=
    (hat.1 _).continuousOn.mono (Clasper.stdPiece_subset_chartDomain (.inl (leaf l)))
  let H : C(unitInterval × Circle, M.carrier) := ⟨fun p => P.map (χ (.inl (leaf l)) (0, k p)),
    P.isOrientedPiece.1.continuous.comp (hχ.comp_continuous (by fun_prop) hk)⟩
  refine ⟨H.comp ((ContinuousMap.const Circle 0).prodMk (ContinuousMap.id Circle)), a₀, fun t => ?_,
    ha₀, .trans ⟨⟨H, fun z => rfl, fun z => ?_⟩⟩ haa⟩
  · simp [H, k, boundary_eq_exp h0 hb, Complex.exp_neg, div_eq_inv_mul]
  · simp [H, k, ha]

/-- If the cores run the other way, as the outer circles do, the clasper thickens the diagram with
the opposite order at every vertex. -/
theorem isTopologicalRealisation_oppositeOrder_iff {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)} :
    IsTopologicalRealisation (FurtherTheory.oppositeOrder D) col P C ↔
      FurtherTheory.IsThickening D (fun l t => colourCurve (col l) (-t)) P C := by
  rw [← FurtherTheory.isThickening_oppositeOrder_iff]
  exact ⟨fun ⟨node, ends, χ, hD, h0, hat, leaf, c, d, h⟩ =>
    ⟨hD, h0, node, leaf, ends, χ, c, d, hat, h⟩,
    fun ⟨hD, h0, node, leaf, ends, χ, c, d, hat, h⟩ =>
    ⟨node, ends, χ, hD, h0, hat, leaf, c, d, h⟩⟩

/-- In the space of diagrams the two differ by a sign for each vertex. -/
theorem of_oppositeOrder (D : Jacobi.Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin f) :
    DiagramSpace.of ℚ (FurtherTheory.oppositeOrder D) col = (-1) ^ n • DiagramSpace.of ℚ D col := by
  rw [FurtherTheory.of_oppositeOrder, Fintype.card_fin]

/-- **The diagrams that have a topological realisation**, whatever their colours and in every
cobordism, are those without struts. -/
theorem exists_isTopologicalRealisation_iff (M : Cobordism g f) (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) :
    (∃ (P : M.InteriorPiece)
      (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsTopologicalRealisation D col P C) ↔ D.LegsOnVertices :=
  ⟨fun ⟨_, _, _, _, _, h⟩ => h.1, exists_isTopologicalRealisation M D col⟩

/-- The band that fission cuts lies in one coordinate plane on the left and in another on the
right. -/
theorem fissionBand_planes {p : Space} (hp : p ∈ fissionBand) :
    (p 0 ≤ 0 → p 2 = 0 ∧ |p 1| ≤ 4) ∧ (1 ≤ p 0 → p 1 = 0 ∧ |p 2| ≤ 4) := by
  obtain ⟨u, hu, h1, h2⟩ := hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Real.smoothTransition.zero_of_nonpos h] at h1 h2
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, neg_zero] at h1 h2
    exact ⟨h2, h1 ▸ abs_le.2 hu⟩
  · rw [Real.smoothTransition.one_of_one_le h] at h1 h2
    simp only [mul_one, Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two] at h1 h2
    exact ⟨h1, h2 ▸ by rw [abs_neg]; exact abs_le.2 hu⟩

/-- The half of the band on the side of the leaf `0 < y` on the left is the half on the side
`z < 0` on the right, as for the oriented circles of the Hopf link. -/
theorem joinedIn_fissionBand :
    JoinedIn (fissionBand \ {p | p 1 = 0 ∧ p 2 = 0}) !₂[0, 1, 0] !₂[1, 0, -1] := by
  have hc : Continuous fun t : unitInterval => (!₂[(t : ℝ),
      Real.cos (Real.pi / 2 * Real.smoothTransition t),
      -Real.sin (Real.pi / 2 * Real.smoothTransition t)] : Space) := by
    have := Real.smoothTransition.continuous
    fun_prop
  refine ⟨⟨⟨_, hc⟩, by simp, by simp⟩, fun t => ⟨⟨1, by norm_num, by simp, by simp⟩, ?_⟩⟩
  rintro ⟨h1, h2⟩
  have := Real.sin_sq_add_cos_sq (Real.pi / 2 * Real.smoothTransition t)
  simp at h1 h2
  rw [h1, h2] at this
  norm_num at this

/-- The places of the new leaves contain the circles of the Hopf link and their parallels. -/
theorem hopfCircle_mem_fissionLoop (b : Bool) (t : ℝ) :
    Clasper.hopfCircle b 1 t ∈ fissionLoop b ∧ Clasper.hopfCircle b (11 / 10) t ∈ fissionLoop b :=
  ⟨.inl ⟨1, by norm_num, t, rfl⟩, .inl ⟨11 / 10, by norm_num, t, rfl⟩⟩

/-- Their annuli end before the circles of radius `1/2`, which surround the other circle. -/
theorem hopfCircle_notMem_fissionLoop (b : Bool) (t : ℝ) :
    Clasper.hopfCircle b (1 / 2) t ∉ fissionLoop b := by
  have key : ∀ {r u : ℝ}, 1 / 2 < r → 1 / 2 * Real.cos t = r * Real.cos u →
      1 / 2 * Real.sin t ≠ r * Real.sin u := fun {r u} hr h0 h1 => by
    have : r ^ 2 = 1 / 4 := by
      linear_combination 1 / 4 * Real.sin_sq_add_cos_sq t - r ^ 2 * Real.sin_sq_add_cos_sq u -
        (1 / 2 * Real.cos t + r * Real.cos u) * h0 - (1 / 2 * Real.sin t + r * Real.sin u) * h1
    nlinarith
  rintro (⟨r, ⟨hr, -⟩, u, h⟩ | ⟨-, h⟩)
  · have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    have e2 := congrArg (· 2) h
    cases b <;> simp [Clasper.hopfCircle, -mul_eq_mul_left_iff] at e0 e1 e2
    · exact key hr (by simpa using e0) (by simpa using e1)
    · exact key hr (by simpa using e0) (by simpa using e2)
  · have := Real.neg_one_le_cos t
    have := Real.cos_le_one t
    cases b <;> simp [Clasper.hopfCircle] at h <;> linarith

/-- The places of the new leaves with their bands are disjoint, so the band is cut. -/
theorem disjoint_fissionLoop : Disjoint (fissionLoop false) (fissionLoop true) :=
  FurtherTheory.ClasperFission.disjoint_fissionLoop

section Fission

/-- A Y-graph in a 3-manifold with or without boundary has no edge between two nodes, so nothing is
cut: it splits into itself, and into nothing else. -/
theorem isFissionFamily_of_isYGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    {C : Clasper.GraphClasper o γ} (h : C.IsYGraph)
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {twist : Fin C.numEdges → Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M}
    (hat : Clasper.IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ)
    (node : Fin 1 ≃ Fin C.numNodes) :
    (IsFissionFamily C node ends twist χ fun _ => C) ∧
      ∀ S, IsFissionFamily C node ends twist χ S → (S 0).carrier = C.carrier := by
  have hsub : Subsingleton (Fin C.numNodes) := node.symm.subsingleton
  have hleaf : ∀ e, ∃ l, (ends (Sum.inl l)).1 = e := fun e => by
    obtain ⟨l, hl⟩ := FurtherTheory.ClasperFission.exists_leaf_of_isYGraph h e
    exact ⟨l, not_not.1 fun he =>
      hl ((FurtherTheory.ClasperFission.disjoint_edge_leaf_iff hat e l).2 he)⟩
  have hA : {e | ∀ b, ∃ x, ends (Sum.inr (Sum.inr x)) = (e, b)} = ∅ :=
    eq_empty_of_forall_notMem fun e he => by
      obtain ⟨l, hl⟩ := hleaf e
      obtain ⟨x, hx⟩ := he (ends (Sum.inl l)).2
      exact Sum.inr_ne_inl (ends.injective (hx.trans (Prod.ext hl.symm rfl)))
  obtain ⟨x, -⟩ := h.2.2.2.nonempty
  constructor
  · choose leafAt hleafAt using fun i => hleaf (ends (Sum.inr (Sum.inr (node 0, i)))).1
    refine ⟨h.2.2.1, hat, fun _ => h, fun v w hvw => absurd (Subsingleton.elim v w) hvw,
      fun _ => ends, fun _ => twist, fun _ => χ, fun _ => leafAt, fun _ _ => x, fun _ => hat,
      fun v i u => ?_, fun v u => ?_, fun v i l hl => ?_, ?_⟩
    · rw [hleafAt, Subsingleton.elim u (node 0)]
    · rw [Subsingleton.elim u (node v)]
      exact eqOn_refl _ _
    · rw [Subsingleton.elim v 0] at hl
      rcases Clasper.eq_or_eq_of_ends_fst_eq (ends := ends) Sum.inr_ne_inl hl.symm
        (hleafAt i) with h1 | h1
      · exact absurd h1 Sum.inl_ne_inr
      · obtain rfl := Sum.inl_injective h1
        exact ⟨eqOn_refl _ _, rfl⟩
    · simp only [hA, mem_empty_iff_false, iUnion_of_empty, iUnion_empty, iUnion_const,
        pairwiseDisjoint_empty, false_imp_iff, implies_true, and_self]
  · rintro S ⟨-, -, -, -, ends', twist', ψ, leafAt, φ, -, -, -, -, -, h1, -⟩
    simp only [hA, mem_empty_iff_false, iUnion_of_empty, iUnion_empty, sdiff_empty] at h1
    rw [h1]
    exact (iSup_unique (f := fun v => (S v).carrier)).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Space M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **Fission.** A graph clasper for `γ` without disk-leaves, in which no edge joins two leaves,
splits into Y-graphs for `γ`, for every numbering of its nodes. Its edges may have half twists. -/
theorem exists_isFissionFamily {C : Clasper.GraphClasper o γ}
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {twist : Fin C.numEdges → Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M}
    (hat : Clasper.IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ)
    (h0 : C.numDiskLeaves = 0) (hl : ∀ l l', (ends (.inl l)).1 = (ends (.inl l')).1 → l = l')
    (node : Fin n ≃ Fin C.numNodes) : ∃ S, IsFissionFamily C node ends twist χ S :=
  FurtherTheory.ClasperFission.exists_isFissionFamily hat h0 hl node

variable {C : Clasper.GraphClasper o γ}
  {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
  {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M}

omit [T2Space M] in
/-- An edge between two nodes is cut: the new leaves leave its band. -/
theorem carrier_ne_of_isFissionFamily {node : Fin n ≃ Fin C.numNodes}
    {twist : Fin C.numEdges → Bool} {S : Fin n → Clasper.GraphClasper o γ}
    (h : IsFissionFamily C node ends twist χ S)
    {e : Fin C.numEdges} (he : ∀ b, ∃ x, ends (Sum.inr (Sum.inr x)) = (e, b)) :
    ¬ ⋃ v, (S v).carrier ⊆ C.carrier := fun hC => by
  obtain ⟨-, -, -, -, ends', twist', ψ, leafAt, φ, hat, -, -, -, -, -, h1⟩ := h
  obtain ⟨-, hinj, -, -, h2, -, -, h3⟩ := h1 e he
  obtain ⟨⟨w, i⟩, hx⟩ := he false
  obtain ⟨v, rfl⟩ := node.surjective w
  have hmem : φ e (Clasper.hopfCircle false 1 (Real.pi / 3)) ∈ (S v).carrier := by
    rw [← ((h3 v i false hx).2.2 _).1]
    refine .inl (.inl (.inl (mem_iUnion.2 ⟨leafAt v i, ?_⟩)))
    rw [(hat v).2.2.1]
    exact mem_image_of_mem _ (by
      simpa using FurtherTheory.ClasperFusion.mem_stdAnnulus (r := 1) (by norm_num) (Real.pi / 3))
  obtain ⟨p, ⟨u, -, hp1, hp2⟩, hp⟩ : φ e (Clasper.hopfCircle false 1 (Real.pi / 3)) ∈
      φ e '' fissionBand := h2 ▸ ⟨hC (mem_iUnion.2 ⟨v, hmem⟩), mem_range_self _⟩
  obtain rfl := hinj hp
  simp [Clasper.hopfCircle] at hp1 hp2
  have h4 := Real.smoothTransition.pos_of_pos (x := 2⁻¹) (by norm_num)
  have h5 := Real.smoothTransition.le_one 2⁻¹
  have h6 := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 2 * Real.smoothTransition 2⁻¹)
    (by positivity) (by nlinarith [Real.pi_pos])
  rw [hp2.resolve_right h6.ne', zero_mul] at hp1
  exact absurd hp1 (by positivity)

omit [T2Space M] in
/-- The Y-graphs of a fission family have the nodes of the graph clasper. -/
theorem node_eq_of_isFissionFamily {node : Fin n ≃ Fin C.numNodes} {twist : Fin C.numEdges → Bool}
    {S : Fin n → Clasper.GraphClasper o γ} (h : IsFissionFamily C node ends twist χ S) (v : Fin n)
    (u : Fin (S v).numNodes) : (S v).node u = C.node (node v) := by
  obtain ⟨-, hC, -, -, _, _, _, _, _, hat, -, hnode, -⟩ := h
  rw [(hat v).2.2.2.2.1, hC.2.2.2.2.1, (hnode v u).image_eq]

/-- In star charts without twists, which orient the Y-graph `G`, `K i r` is the counterclockwise
circle of radius `r` in the leaf at the slot `i` of the node. The core is `K i 1`, and
`K i (3 / 2)` is its parallel. -/
def AreLeafCircles (G : Clasper.GraphClasper o γ) (K : Fin 3 → ℝ → ℝ → M) : Prop :=
  ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool)
    (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
    (leafAt : Fin 3 → Fin G.numLeaves),
    Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ ∧
    (∀ i u, (ends (Sum.inl (leafAt i))).1 = (ends (Sum.inr (Sum.inr (u, i)))).1) ∧
    ∀ i r t, K i r t = χ (Sum.inl (leafAt i)) (0, (r : ℂ) * Complex.exp (t * Complex.I))

open Clasper.GraphRealisationSanity in
/-- **The linking of the new leaves**: however the manifold lies in `ℝ³`, the oriented cores of the
two leaves that replace an edge between the slots `a` and `b` have linking number `1`, that is Gauss
linking integral `4π`, and each of these leaves has framing zero. -/
theorem linkingIntegral_of_isFissionFamily {node : Fin n ≃ Fin C.numNodes}
    {S : Fin n → Clasper.GraphClasper o γ} (h : IsFissionFamily C node ends (fun _ => false) χ S)
    {ψ : M → Space}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hinj : Function.Injective ψ)
    (hor : o.Preserves (Manifold.Orientation.euclidean 3) ψ) :
    ∃ L : Fin n → Fin 3 → ℝ → ℝ → M, (∀ v, AreLeafCircles (S v) (L v)) ∧
      ∀ a b : Fin n × Fin 3, a ≠ b →
        (ends (.inr (.inr (node a.1, a.2)))).1 = (ends (.inr (.inr (node b.1, b.2)))).1 →
        Knot.linkingIntegral (ψ ∘ L a.1 a.2 1) (ψ ∘ L b.1 b.2 1) = 4 * Real.pi ∧
          Knot.linkingIntegral (ψ ∘ L a.1 a.2 1) (ψ ∘ L a.1 a.2 (3 / 2)) = 0 := by
  obtain ⟨ends', χ', leafAt, φ, hat, hslot, -, -, hball⟩ :=
    FurtherTheory.ClasperFission.exists_untwisted h
  refine ⟨fun v i r t => χ' v (.inl (leafAt v i)) (0, (r : ℂ) * Complex.exp (t * Complex.I)),
    fun v => ⟨ends' v, χ' v, leafAt v, hat v, hslot v, fun _ _ _ => rfl⟩, fun a b hab he => ?_⟩
  have hs : (ends (.inr (.inr (node b.1, b.2)))).2 = !(ends (.inr (.inr (node a.1, a.2)))).2 :=
    Bool.eq_not_of_ne fun hs => by
      have := Prod.ext_iff.1
        (Sum.inr_injective (Sum.inr_injective (ends.injective (Prod.ext he hs.symm))))
      exact hab (Prod.ext (node.injective this.1) this.2)
  obtain ⟨h1, h2, h3, -, -, hin⟩ := hball (ends (.inr (.inr (node a.1, a.2)))).1 fun c => by
    by_cases hc : (ends (.inr (.inr (node a.1, a.2)))).2 = c
    · exact ⟨_, Prod.ext rfl hc⟩
    · exact ⟨_, Prod.ext he.symm (hs.trans (Bool.eq_not_of_ne (Ne.symm hc)).symm)⟩
  have ha := (hin a.1 a.2 _ rfl).2
  have hb := (hin b.1 b.2 (!(ends (.inr (.inr (node a.1, a.2)))).2) (Prod.ext he.symm hs)).2
  generalize (ends (.inr (.inr (node a.1, a.2)))).2 = s at ha hb
  generalize φ (ends (.inr (.inr (node a.1, a.2)))).1 = φ at h1 h2 h3 ha hb
  have hpres : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (ψ ∘ φ) := fun p => (hor (φ p)).comp (h3 p) (hψ.contMDiff.mdifferentiableAt (by simp))
    (h1.contMDiff.mdifferentiableAt (by simp))
  have e : ∀ b b' r r', (∀ x y, Clasper.hopfCircle b r x ≠ Clasper.hopfCircle b' r' y) →
      0 ≤ r → r ≤ 11 / 10 → 0 ≤ r' → r' ≤ 11 / 10 →
      Knot.linkingIntegral (fun t => ψ (φ (Clasper.hopfCircle b r t)))
        (fun t => ψ (φ (Clasper.hopfCircle b' r' t))) =
      Knot.linkingIntegral (Clasper.hopfCircle b r) (Clasper.hopfCircle b' r') :=
    fun b b' r r' hne h0 h1' h0' h1'' => Knot.linkingIntegral_comp_of_preserves
      (fun p => (h1 p).comp _ _ (hψ _)) (hinj.comp h2) hpres
      ((contDiff_hopfCircle b r).of_le ENat.LEInfty.out)
      ((contDiff_hopfCircle b' r').of_le ENat.LEInfty.out) (periodic_hopfCircle b r)
      (periodic_hopfCircle b' r') hne (hopfCircle_mem_ball b h0 h1')
      (hopfCircle_mem_ball b' h0' h1'')
  obtain ⟨v4, v0, v1⟩ := linkingIntegral_hopfCircle
  have hs : ∀ b, ContDiff ℝ 1 (Clasper.hopfCircle b 1) := fun b =>
    (contDiff_hopfCircle b 1).of_le ENat.LEInfty.out
  have hne : ∀ s t, Clasper.hopfCircle true 1 s ≠ Clasper.hopfCircle false 1 t := fun s t =>
    (hopfCircle_ne false t s).1.symm
  simp only [Function.comp_def, Complex.ofReal_one, one_mul, (ha _).1, (ha _).2, (hb _).1]
  cases s
  · exact ⟨(e _ _ _ _ (fun s t => (hopfCircle_ne false s t).1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans v4,
      (e _ _ _ _ (fun s t => (hopfCircle_ne false s t).2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).trans v0⟩
  · exact ⟨(e _ _ _ _ hne (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      ((Knot.linkingIntegral_symm (hs _) (hs _) hne).trans v4),
      (e _ _ _ _ (fun s t => (hopfCircle_ne true s t).2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).trans v1⟩

open Matrix in
/-- **Fission keeps the linking.** Let `s` be the linking number of the two components of the link
of surgery at the ends of an edge, in star charts, and `h` that of the two leaves that replace an
edge of `C`. Surgery on these leaves, whose linking matrix is `!![0, h; h, 0]`, links the components
at the two nodes with the sign `s`, as surgery along `C` does. -/
theorem linking_of_isFissionFamily {node : Fin n ≃ Fin C.numNodes}
    {S : Fin n → Clasper.GraphClasper o γ} (hS : IsFissionFamily C node ends (fun _ => false) χ S)
    {ψ : M → Space}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hinj : Function.Injective ψ)
    (hor : o.Preserves (Manifold.Orientation.euclidean 3) ψ) :
    ∃ s : ℝ, Clasper.modelLinking (fun t => Clasper.stdTube (t, 0))
        (fun t => Clasper.stdFlip false (Clasper.stdTube (t, 0))) = 4 * Real.pi * s ∧
      ∃ L : Fin n → Fin 3 → ℝ → ℝ → M, (∀ v, AreLeafCircles (S v) (L v)) ∧
        ∀ a b : Fin n × Fin 3, a ≠ b →
          (ends (.inr (.inr (node a.1, a.2)))).1 = (ends (.inr (.inr (node b.1, b.2)))).1 →
          ∃ h : ℝ, Knot.linkingIntegral (ψ ∘ L a.1 a.2 1) (ψ ∘ L b.1 b.2 1) = 4 * Real.pi * h ∧
            -(![s, 0] ⬝ᵥ !![0, h; h, 0]⁻¹ *ᵥ ![0, s]) = s := by
  obtain ⟨L, hL, h⟩ := linkingIntegral_of_isFissionFamily hS hψ hinj hor
  refine ⟨-1, by rw [mul_neg_one]; exact Clasper.modelLinking_stdTube_stdFlip, L, hL,
    fun a b hab he => ⟨1, by rw [mul_one]; exact (h a b hab he).1, ?_⟩⟩
  simp [Matrix.inv_def, dotProduct, mulVec]

omit [T2Space M] in
/-- A graph clasper for `γ` is one in the manifold. -/
def forget (C : Clasper.GraphClasper o γ) : Clasper.GraphClasper o (∅ : Set M) where
  numLeaves := C.numLeaves
  numDiskLeaves := C.numDiskLeaves
  numNodes := C.numNodes
  numEdges := C.numEdges
  leaf := C.leaf
  diskLeaf := C.diskLeaf
  node := C.node
  edge := C.edge
  exists_atlas' := let ⟨e, t, χ, h⟩ := C.exists_atlas'
    ⟨e, t, χ, h.empty⟩

omit [T2Space M] in
/-- Without disk-leaves a graph clasper is one for every closed set off its surface. -/
theorem exists_forget_eq (C : Clasper.GraphClasper o (∅ : Set M)) (h0 : C.numDiskLeaves = 0)
    (hγ : IsClosed γ) (h : Disjoint C.carrier γ) :
    ∃ C' : Clasper.GraphClasper o γ, forget C' = C := by
  obtain ⟨e, t, χ, hχ⟩ := C.exists_atlas'
  obtain ⟨χ', h', -⟩ := hχ.exists_isAtlas_of_isClosed h0 hγ h
  exact ⟨⟨_, _, _, _, C.leaf, C.diskLeaf, C.node, C.edge, e, t, χ', h'⟩, rfl⟩

/-- Two Y-graphs with three Hopf links joined to a graph clasper in `ℝ³` without leaves. -/
theorem exists_thetaClasper : ∃ (C : Clasper.GraphClasper (Manifold.Orientation.euclidean 3)
    (∅ : Set Space)) (_ : Fin 2 ≃ Fin C.numNodes), C.numLeaves = 0 ∧ C.numDiskLeaves = 0 := by
  obtain ⟨hY, hd, ends, χ, leafAt, φ, hat, hbij, hband, hdisj, hball⟩ :=
    Clasper.isGraphRealisation_thetaY
  let D : Jacobi.Diagram (Fin 2) (Fin 0) := Clasper.twistedTheta.map
    (Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty Empty (Fin 0)))
  have hpair : ∀ {a b}, D.pair (Sum.inl a) = Sum.inl b → Clasper.twistedTheta.slotPair a = b :=
    fun {a b} hab => by
      revert a b
      decide
  obtain ⟨C, node, leaf, -, -, h0, -⟩ :=
    FurtherTheory.ClasperFusion.exists_fusedClasper (D := D) (fun l => l.elim0) hY hd hat hbij hband
      (φ := φ) (fun a b a' b' ha ha' hab hab' hne => by
        obtain rfl := hpair hab
        obtain rfl := hpair hab'
        exact hdisj (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
          (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩)) hne)
      fun a b ha hab => by
        obtain rfl := hpair hab
        obtain ⟨h1, h2, -, h4, h5, -, -, h6⟩ :=
          hball a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
        exact ⟨h1, h2, h4, h5, fun t => ⟨(h6 t).1, (h6 t).2.2.1⟩⟩
  exact ⟨C, node, by simpa using (Fintype.card_congr leaf).symm, h0⟩

omit [T2Space M] in
/-- In a graph clasper without leaves and disk-leaves every place of an end is at a node. -/
theorem exists_eq_slot (hl : C.numLeaves = 0) (h0 : C.numDiskLeaves = 0)
    (node : Fin n ≃ Fin C.numNodes)
    (y : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3) :
    ∃ v i, .inr (.inr (node v, i)) = y := by
  rcases y with l | d | ⟨w, i⟩
  · exact (Fin.cast hl l).elim0
  · exact (Fin.cast h0 d).elim0
  · exact ⟨node.symm w, i, by simp⟩

omit [T2Space M] in
/-- The new leaves are not linked with `γ`: if all edges join nodes, each leaf of the Y-graphs lies
in a simply connected set away from `γ`. -/
theorem exists_simplyConnected_of_isFissionFamily (hl : C.numLeaves = 0)
    {node : Fin n ≃ Fin C.numNodes} {twist : Fin C.numEdges → Bool}
    {S : Fin n → Clasper.GraphClasper o γ} (h : IsFissionFamily C node ends twist χ S) (v : Fin n)
    (l : Fin (S v).numLeaves) :
    ∃ U : Set M, SimplyConnectedSpace U ∧ (S v).leaf l ⊆ U ∧ Disjoint U γ := by
  obtain ⟨h0, -, hY, -, ends', twist', ψ, leafAt, φ, -, hslot, -, -, -, -, hball⟩ := h
  obtain ⟨i, rfl⟩ := (FurtherTheory.ClasperFission.bijective_leafAt (hY v) (hslot v)).2 l
  obtain ⟨h1, h2, -, h3, -, -, -, h4⟩ := hball (ends (.inr (.inr (node v, i)))).1 fun b => by
    obtain ⟨w, j, h⟩ := exists_eq_slot hl h0 node
      (ends.symm ((ends (.inr (.inr (node v, i)))).1, b))
    exact ⟨_, by rw [h, Equiv.apply_symm_apply]⟩
  have : ContractibleSpace (range (φ (ends (.inr (.inr (node v, i)))).1)) :=
    (h1.isLocalHomeomorph.isOpenEmbedding_of_injective
      h2).isEmbedding.toHomeomorph.symm.contractibleSpace
  exact ⟨_, inferInstance, (h4 v i _ rfl).2.1, h3⟩

/-- **Fission takes place away from the link.** In `ℝ³` there are a graph clasper and Y-graphs for
a closed set `γ` such that the clasper splits into the Y-graphs in `ℝ³`, but not in the complement
of `γ`: there `γ` runs through the annulus of a new leaf. -/
theorem exists_isFissionFamily_forget :
    ∃ (γ : Set Space) (C : Clasper.GraphClasper (Manifold.Orientation.euclidean 3) γ)
      (node : Fin 2 ≃ Fin C.numNodes)
      (S : Fin 2 → Clasper.GraphClasper (Manifold.Orientation.euclidean 3) γ), IsClosed γ ∧
      (∃ ends twist χ, IsFissionFamily (forget C) node ends twist χ fun v => forget (S v)) ∧
      ¬ ∃ ends twist χ, IsFissionFamily C node ends twist χ S := by
  obtain ⟨C, node, hl, h0⟩ := exists_thetaClasper
  obtain ⟨ends, twist, χ, hχ⟩ := C.exists_atlas'
  obtain ⟨S, hS⟩ := exists_isFissionFamily hχ h0 (fun l => (Fin.cast hl l).elim0) node
  obtain ⟨γ, hγ, hC, hSd, v, l, hU⟩ : ∃ γ : Set Space, IsClosed γ ∧ Disjoint C.carrier γ ∧
      (∀ v, Disjoint (S v).carrier γ) ∧ ∃ v l, ∀ (U : Set Space) [SimplyConnectedSpace U],
        (S v).leaf l ⊆ U → ¬ Disjoint U γ := by
    obtain ⟨-, -, -, -, ends', twist', ψ, leafAt, φ, hψ, -, -, -, -, -, hball⟩ := hS
    obtain ⟨v, i, hvi⟩ := exists_eq_slot hl h0 node
      (ends.symm ((ends (.inr (.inr (node 0, 0)))).1, false))
    obtain ⟨h1, h2, -, -, h4, -, h5, h6⟩ := hball (ends (.inr (.inr (node 0, 0)))).1 fun b => by
      obtain ⟨w, j, h⟩ := exists_eq_slot hl h0 node
        (ends.symm ((ends (.inr (.inr (node 0, 0)))).1, b))
      exact ⟨_, by rw [h, Equiv.apply_symm_apply]⟩
    obtain ⟨-, -, hcore⟩ := h6 v i false (by rw [hvi, Equiv.apply_symm_apply])
    obtain ⟨Z, hZ, hZb, hZl, hZU⟩ := exists_leafMeridian
    refine ⟨_, (hZ.image h1.contMDiff.continuous).isClosed, ?_, fun w => ?_, v, leafAt v i,
      fun U _ hU => ?_⟩
    · rw [disjoint_left]
      rintro _ hx ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hpq⟩ := h4.subset ⟨hx, mem_range_self _⟩
      exact disjoint_left.1 hZb hp (h2 hpq ▸ hq)
    · rw [disjoint_left]
      rintro _ hx ⟨p, hp, rfl⟩
      obtain ⟨b, q, hq, hpq⟩ := mem_iUnion.1 (h5 ⟨mem_iUnion.2 ⟨w, hx⟩, mem_range_self _⟩)
      exact disjoint_left.1 (hZl b) hp (h2 hpq ▸ hq)
    · obtain ⟨p, hp, hpU⟩ := hZU (h1.isLocalHomeomorph.isOpenEmbedding_of_injective h2) U
        fun t => by
        rw [← (hcore t).1]
        refine hU ?_
        rw [(hψ v).2.2.1]
        exact mem_image_of_mem _ (by simpa using
          FurtherTheory.ClasperFusion.mem_stdAnnulus (r := 1) (by norm_num) t)
      exact not_disjoint_iff.2 ⟨_, hpU, p, hp, rfl⟩
  obtain ⟨C, rfl⟩ := exists_forget_eq C h0 hγ hC
  choose S' hS' using fun v => exists_forget_eq (S v) (hS.2.2.1 v).2.2.1 hγ (hSd v)
  obtain rfl : (fun v => forget (S' v)) = S := funext hS'
  refine ⟨γ, C, node, S', hγ, ⟨ends, twist, χ, hS⟩, ?_⟩
  rintro ⟨ends', twist', χ', h⟩
  obtain ⟨U, _, hlU, hUγ⟩ := exists_simplyConnected_of_isFissionFamily (C := C) hl h v l
  exact hU U hlU hUγ

end Fission

/-- At a vertex with three legs nothing is cut, and its Y-graph is a topological realisation of the
tripod with their colours. -/
theorem isTopologicalRealisation_tripod {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
    {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsRealisation D col P S) {v : Fin n} {l : Fin 3 → Fin m}
    (hl : ∀ i, D.pair (Sum.inl (v, i)) = Sum.inr (l i)) :
    IsTopologicalRealisation Jacobi.Diagram.tripod (col ∘ l) P (S v) := by
  obtain ⟨ends, χ, leafAt, c, d, hat, hbij, hslot, hc, hc0, hdi, hd, hpush, -⟩ :=
    FurtherNotions.Realisation.exists_linkedLeaves h
  have hY := FurtherNotions.Realisation.isYGraph h v
  have hli : Function.Injective l := fun i j hij => by
    have := (hl i).trans ((congrArg Sum.inr hij).trans (hl j).symm)
    exact (Prod.ext_iff.1 (Sum.inl_injective (D.pair_injective this))).2
  refine ⟨finCongr hY.1.symm, ends v, χ v, fun i => ⟨(0, i), rfl⟩, hY.2.2.1, hat v,
    Equiv.ofBijective _ (hbij v), c, d ∘ l, ?_, hc, hc0, hdi.comp hli, fun i => hd _,
    fun i => hpush v i (l i) (hl i)⟩
  rintro (⟨w, i⟩ | i)
  · exact (hslot v i _).symm
  · exact hslot v i _

/-- The tripod has one vertex, so the Y-graphs that realise it are its topological realisations. -/
theorem isRealisation_tripod_iff {M : Cobordism g f} (col : Fin 3 → Fin g ⊕ Fin f)
    (P : M.InteriorPiece)
    (S : Fin 1 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) :
    IsRealisation Jacobi.Diagram.tripod col P S ↔
      IsTopologicalRealisation Jacobi.Diagram.tripod col P (S 0) := by
  refine ⟨fun h => isTopologicalRealisation_tripod h fun i => rfl, ?_⟩
  rintro ⟨node, ends, χ, h⟩
  obtain ⟨hD, h0, hat, leaf, c, d, he, -⟩ := id h
  have hsub : Subsingleton (Fin (S 0).numNodes) := node.symm.subsingleton
  have hslot : ∀ i u, (ends (Sum.inl (leaf i))).1 = (ends (Sum.inr (Sum.inr (u, i)))).1 :=
    fun i u => by
      rw [Subsingleton.elim u (node 0)]
      exact he (Sum.inr i)
  have hY : (S 0).IsYGraph := by
    refine ⟨by simpa using (Fintype.card_congr node).symm,
      by simpa using (Fintype.card_congr leaf).symm, h0,
      ⟨_, .inl (.inr (mem_iUnion.2 ⟨node 0, by
        rw [hat.2.2.2.2.1]; exact ⟨_, Clasper.zero_one_mem_stdDisc, rfl⟩⟩))⟩,
      hat.isPreconnected_carrier (Sum.inr (Sum.inr (node 0))) fun k => ?_⟩
    rcases k with l | e | u
    · obtain ⟨i, rfl⟩ := leaf.surjective l
      exact .single ⟨Sum.inr (Sum.inr (node 0, i)), Sum.inl (leaf i), (hslot i _).symm, rfl, rfl⟩
    · exact (Fin.cast h0 e).elim0
    · rw [Subsingleton.elim u (node 0)]
  have e : S = fun _ => S 0 := funext fun v => congrArg S (Subsingleton.elim v 0)
  rw [e]
  exact ⟨S 0, node, ends, χ, h, (isFissionFamily_of_isYGraph hY hat node).1⟩

/-- Example: in every cobordism the tripod, whose legs may have any colours, has a realisation. -/
theorem exists_isRealisation_tripod (M : Cobordism g f) (col : Fin 3 → Fin g ⊕ Fin f) :
    ∃ (P : M.InteriorPiece)
      (S : Fin 1 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsRealisation Jacobi.Diagram.tripod col P S :=
  exists_isRealisation M _ col fun l => ⟨(0, l), rfl⟩

/-- In every cobordism the diagrams that have a realisation, whatever their colours, are those
without struts. -/
theorem exists_isRealisation_iff (M : Cobordism g f) (D : Jacobi.Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) :
    (∃ (P : M.InteriorPiece)
      (S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsRealisation D col P S) ↔ D.LegsOnVertices :=
  ⟨fun ⟨_, _, _, _, _, _, h, _⟩ => h.1, exists_isRealisation M D col⟩

/-- **Every topological realisation splits** into Y-graphs that realise the diagram; they have its
nodes. -/
theorem exists_isRealisation_of_isTopologicalRealisation {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsTopologicalRealisation D col P C) :
    ∃ (node : Fin n ≃ Fin C.numNodes)
      (S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsRealisation D col P S ∧ ∀ v u, (S v).node u = C.node (node v) := by
  obtain ⟨node, ends, χ, h⟩ := h
  obtain ⟨S, hS⟩ := FurtherTheory.ClasperFission.exists_isFissionFamily_of_isRealisationAtlas h
  exact ⟨node, S, ⟨C, node, ends, χ, h, hS⟩, node_eq_of_isFissionFamily hS⟩

/-- A diagram without legs as a trivalent graph with the empty type of legs. -/
def closedGraph (D : Jacobi.Diagram (Fin n) (Fin 0)) : Jacobi.Diagram (Fin n) Empty :=
  D.map (Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty (Fin 0) Empty))

/-- Link: Y-graphs that realise a closed trivalent graph can be joined to a topological realisation
of the diagram without legs. It has their nodes. -/
theorem exists_isTopologicalRealisation_of_isGraphRealisation {M : Cobordism g f}
    (D : Jacobi.Diagram (Fin n) (Fin 0)) (col : Fin 0 → Fin g ⊕ Fin f) (P : M.InteriorPiece)
    (S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (h : Clasper.IsGraphRealisation (closedGraph D) S) :
    ∃ C, IsTopologicalRealisation D col P C ∧ range C.node = ⋃ v, range (S v).node := by
  obtain ⟨hY, hd, ends, χ, leafAt, φ, hat, hbij, hband, hdisj, hball⟩ := h
  obtain ⟨c, hc, hc0⟩ := M.exists_collar
  have hpair : ∀ {a b}, D.pair (Sum.inl a) = Sum.inl b → (closedGraph D).slotPair a = b :=
    fun {a b} hab => by simp [Jacobi.Diagram.slotPair, closedGraph, hab]
  obtain ⟨C, node, leaf, ends', ψ, hC, hψ, hplace, -, hnode, -⟩ :=
    FurtherTheory.ClasperFusion.exists_fusedClasper (D := D) (fun l => l.elim0) hY hd hat hbij hband
      (φ := φ) (fun a b a' b' ha ha' hab hab' hne => by
        obtain rfl := hpair hab
        obtain rfl := hpair hab'
        exact hdisj (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
          (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩)) hne)
      fun a b ha hab => by
        obtain rfl := hpair hab
        obtain ⟨h1, h2, -, h4, h5, -, -, h6⟩ :=
          hball a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
        exact ⟨h1, h2, h4, h5, fun t => ⟨(h6 t).1, (h6 t).2.2.1⟩⟩
  exact ⟨C, ⟨node, ends', ψ, fun l => l.elim0, hC, hψ, leaf, c, fun l => l.elim0, hplace, hc, hc0,
    fun l => l.elim0, fun l => l.elim0, fun l => l.elim0⟩, hnode⟩

/-- Non-example: a diagram of one strut is realised by nothing. -/
theorem not_isRealisation_strut {M : Cobordism g f} (D : Jacobi.Diagram (Fin 0) (Fin 2))
    (col : Fin 2 → Fin g ⊕ Fin f) (P : M.InteriorPiece)
    (S : Fin 0 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) :
    ¬ IsRealisation D col P S := fun ⟨_, _, _, _, h, _⟩ => by
  obtain ⟨⟨v, i⟩, hv⟩ := h.1 0
  exact v.elim0

/-- Non-example: one Y-clasper taken for two vertices realises no diagram. -/
theorem not_isRealisation_const {M : Cobordism g f} (D : Jacobi.Diagram (Fin 2) (Fin m))
    (col : Fin m → Fin g ⊕ Fin f) (P : M.InteriorPiece)
    (G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)) :
    ¬ IsRealisation D col P fun _ => G := by
  rintro ⟨-, -, -, -, -, -, -, hY, hd, -⟩
  obtain ⟨x, hx⟩ := (hY 0).2.2.2.nonempty
  exact Set.disjoint_left.1 (hd (show (0 : Fin 2) ≠ 1 by decide)) hx hx

/-- The parallel of a push-off has the depth of its core, so the framing is that of the
surface. -/
theorem isPushOff_parallel {M : Cobordism g f} {P : M.InteriorPiece}
    {c : modelSurface g f × ℝ → M.carrier} {d : ℝ} {a : Fin g ⊕ Fin f}
    {χ : ℝ × ℂ → P.space.carrier} (h : IsPushOff P c d (colourCurve a) χ) (t : ℝ) :
    ∃ y, P.map (χ (0, (3 / 2 : ℝ) * Complex.exp (t * Complex.I))) = c (y, d) := by
  obtain ⟨⟨y, s⟩, ⟨-, hs⟩, hy⟩ := (h (-t)).2 (3 / 2) ⟨by norm_num, le_rfl⟩
  obtain rfl : s = d := hs
  exact ⟨y, by simpa using hy.symm⟩

/-- The push-offs of two curves at two depths have disjoint cores. -/
theorem isPushOff_core_ne {M : Cobordism g f} {P : M.InteriorPiece}
    {c : modelSurface g f × ℝ → M.carrier}
    (hc : IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c)) {d d' : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1) (hne : d ≠ d') {a a' : Fin g ⊕ Fin f}
    {χ χ' : ℝ × ℂ → P.space.carrier} (h : IsPushOff P c d (colourCurve a) χ)
    (h' : IsPushOff P c d' (colourCurve a') χ') (t t' : ℝ) :
    χ (0, Complex.exp (t * Complex.I)) ≠ χ' (0, Complex.exp (t' * Complex.I)) := fun e => hne <| by
  have e' : c (colourCurve a (-t), d) = c (colourCurve a' (-t'), d') := by
    rw [← (h (-t)).1, ← (h' (-t')).1]
    simpa using congrArg P.map e
  exact congrArg Prod.snd (congrArg Subtype.val (hc.injective
    (a₁ := ⟨(colourCurve a (-t), d), mem_univ _, hd.1.le, hd.2⟩)
    (a₂ := ⟨(colourCurve a' (-t'), d'), mem_univ _, hd'.1.le, hd'.2⟩) e'))

/-- The core of the annulus at a leg of a topological realisation is freely homotopic in the
cobordism to the boundary curve of the colour of the leg. -/
theorem homotopic_core_of_isTopologicalRealisation {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsTopologicalRealisation D col P C) (l : Fin m) :
    ∃ a a₀ : C(Circle, M.carrier), (∀ z, a z ∈ P.map '' C.carrier) ∧
      (∀ t, a₀ (Circle.exp t) = M.param (colourCurve (col l) t)) ∧ a.Homotopic a₀ := by
  obtain ⟨node, ends, χ, -, -, hat, leaf, c, d, -, hc, hc0, -, hd, hpush⟩ := h
  obtain ⟨a, a₀, ha, ha₀, haa⟩ := FurtherTheory.exists_core_homotopic hc hc0 (hd l) (hpush l)
  refine ⟨a, a₀, fun z => ?_, ha₀, haa⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [ha, Circle.coe_exp, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg]
  exact mem_image_of_mem _ (core_mem_carrier hat _ _)

/-- The colours and the orientation of the vertex: in a Lagrangian cobordism every topological
realisation of the tripod with the colours `col` is one with the colours `col'` exactly when `col'`
is `col` after a rotation of the legs. -/
theorem forall_isTopologicalRealisation_tripod_iff {M : Cobordism g f} (hM : M.IsLagrangian)
    (col col' : Fin 3 → Fin g ⊕ Fin f) :
    (∀ (P : M.InteriorPiece)
      (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsTopologicalRealisation Jacobi.Diagram.tripod col P C →
        IsTopologicalRealisation Jacobi.Diagram.tripod col' P C) ↔
      ∃ r, ∀ i, col' i = col (i + r) :=
  have hD : Jacobi.Diagram.tripod.LegsOnVertices := fun l => ⟨(0, l), rfl⟩
  ⟨fun h => let ⟨P, _, hC⟩ := (exists_isTopologicalRealisation_iff M _ col).2 hD
    (FurtherTheory.isTopologicalRealisation_tripod_iff hM hC).1 (h P _ hC),
    fun h _ _ hC => (FurtherTheory.isTopologicalRealisation_tripod_iff hM hC).2 h⟩

/-- The same for the Y-graphs. -/
theorem forall_isRealisation_tripod_iff {M : Cobordism g f} (hM : M.IsLagrangian)
    (col col' : Fin 3 → Fin g ⊕ Fin f) :
    (∀ (P : M.InteriorPiece)
      (S : Fin 1 → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsRealisation Jacobi.Diagram.tripod col P S → IsRealisation Jacobi.Diagram.tripod col' P S) ↔
      ∃ r, ∀ i, col' i = col (i + r) := by
  rw [← forall_isTopologicalRealisation_tripod_iff hM]
  simp only [isRealisation_tripod_iff]
  exact forall_congr' fun P => ⟨fun h C => h fun _ => C, fun h S => h (S 0)⟩

/-- **The Y-graph of a vertex sees the colours of its legs**: if in a Lagrangian cobordism every
realisation of a diagram with the colours `col` is one with the colours `col'`, the two agree up to
a rotation at every vertex with three legs. -/
theorem exists_rotation_of_forall_isRealisation {M : Cobordism g f} (hM : M.IsLagrangian)
    {D : Jacobi.Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices) {col col' : Fin m → Fin g ⊕ Fin f}
    (h : ∀ (P : M.InteriorPiece)
      (S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsRealisation D col P S → IsRealisation D col' P S) {v : Fin n} {l : Fin 3 → Fin m}
    (hl : ∀ i, D.pair (Sum.inl (v, i)) = Sum.inr (l i)) :
    ∃ r, ∀ i, col' (l i) = col (l (i + r)) := by
  obtain ⟨P, S, hS⟩ := exists_isRealisation M D col hD
  exact (FurtherTheory.isTopologicalRealisation_tripod_iff hM
    (isTopologicalRealisation_tripod hS hl)).1 (isTopologicalRealisation_tripod (h P S hS) hl)

/-- **The leaves of a realisation.** The core of the leaf at a leg, run clockwise, is freely
homotopic to the boundary curve of the colour of the leg. The two leaves at an edge between vertices
lie in a ball, where they are the circles of the standard Hopf link, with their parallels. -/
theorem exists_leafCircles {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
    {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsRealisation D col P S) :
    ∃ L : Fin n → Fin 3 → ℝ → ℝ → P.space.carrier, (∀ v, AreLeafCircles (S v) (L v)) ∧
      (∀ x l, D.pair (Sum.inl x) = Sum.inr l → ∃ a a₀ : C(Circle, M.carrier),
        (∀ t, a (Circle.exp t) = P.map (L x.1 x.2 1 (-t))) ∧
        (∀ t, a₀ (Circle.exp t) = M.param (colourCurve (col l) t)) ∧ a.Homotopic a₀) ∧
      ∀ a b, D.pair (Sum.inl a) = Sum.inl b → ∃ (φ : Space → P.space.carrier) (s : Bool),
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
        (Manifold.Orientation.euclidean 3).Preserves P.space.orientation φ ∧
        ∀ t, L a.1 a.2 1 t = φ (Clasper.hopfCircle s 1 t) ∧
          L a.1 a.2 (3 / 2) t = φ (Clasper.hopfCircle s (11 / 10) t) ∧
          L b.1 b.2 1 t = φ (Clasper.hopfCircle (!s) 1 t) := by
  obtain ⟨ends, χ, leafAt, c, d, hat, -, hslot, hc, hc0, -, hd, hpush, hedge⟩ :=
    FurtherNotions.Realisation.exists_linkedLeaves h
  refine ⟨fun v i r t => χ v (Sum.inl (leafAt v i)) (0, (r : ℂ) * Complex.exp (t * Complex.I)),
    fun v => ⟨ends v, χ v, leafAt v, hat v, hslot v, fun _ _ _ => rfl⟩, fun x l hl => ?_,
    fun a b hab => ?_⟩
  · obtain ⟨a, a₀, ha, ha₀, haa⟩ :=
      FurtherTheory.exists_core_homotopic hc hc0 (hd l) (hpush x.1 x.2 l hl)
    exact ⟨a, a₀, fun t => by simp [ha, Complex.exp_neg], ha₀, haa⟩
  · obtain ⟨φ, s, h1, h2, h3, -, -, h4⟩ := hedge a b hab
    exact ⟨φ, s, h1, h2, h3, fun t =>
      ⟨by simpa using (h4 t).1, (h4 t).2.1, by simpa using (h4 t).2.2⟩⟩

/-- **The linking of the leaves**: however the interior piece lies in `ℝ³`, the oriented cores of
the two leaves at an edge between vertices have linking number `1`, that is Gauss linking integral
`4π`, and each of these leaves has framing zero. -/
theorem linkingIntegral_of_isRealisation {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
    {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsRealisation D col P S) {ψ : P.space.carrier → Space}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hinj : Function.Injective ψ)
    (hor : P.space.orientation.Preserves (Manifold.Orientation.euclidean 3) ψ) :
    ∃ L : Fin n → Fin 3 → ℝ → ℝ → P.space.carrier, (∀ v, AreLeafCircles (S v) (L v)) ∧
      ∀ a b, D.pair (Sum.inl a) = Sum.inl b →
        Knot.linkingIntegral (ψ ∘ L a.1 a.2 1) (ψ ∘ L b.1 b.2 1) = 4 * Real.pi ∧
          Knot.linkingIntegral (ψ ∘ L a.1 a.2 1) (ψ ∘ L a.1 a.2 (3 / 2)) = 0 := by
  obtain ⟨C, node, ends, χ, ⟨-, -, -, leaf, -, -, hpair, -⟩, hS⟩ := h
  obtain ⟨L, hL, hlink⟩ := linkingIntegral_of_isFissionFamily hS hψ hinj hor
  refine ⟨L, hL, fun a b hab => hlink a b (fun e => D.pair_ne (.inl a) (by rw [hab, e])) ?_⟩
  have := hpair (.inl a)
  rwa [hab] at this

/-- The Hopf links: Y-graphs in disjoint simply connected sets realise only diagrams without edges
between different vertices. -/
theorem fst_eq_of_disjoint {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
    {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {S : Fin n → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsRealisation D col P S) (U : Fin n → Set P.space.carrier)
    (hU : ∀ v, SimplyConnectedSpace (U v)) (hd : Pairwise fun v w => Disjoint (U v) (U w))
    (hS : ∀ v, (S v).carrier ⊆ U v) {a b : Fin n × Fin 3} (hab : D.pair (Sum.inl a) = Sum.inl b) :
    a.1 = b.1 := by
  obtain ⟨L, hL, -, hball⟩ := exists_leafCircles h
  have hmem : ∀ v i t, L v i 1 t ∈ U v := fun v i t => by
    obtain ⟨ends, χ, leafAt, hat, -, hLv⟩ := hL v
    refine hS v (.inl (.inl (.inl (mem_iUnion.2 ⟨leafAt i, ?_⟩))))
    rw [hat.2.2.1, hLv]
    exact mem_image_of_mem _ (FurtherTheory.ClasperFusion.mem_stdAnnulus (by norm_num) t)
  have key : ∀ a b, D.pair (Sum.inl a) = Sum.inl b → (∃ (φ : Space → P.space.carrier),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
      ∀ t, L a.1 a.2 1 t = φ (Clasper.hopfCircle false 1 t) ∧
        L b.1 b.2 1 t = φ (Clasper.hopfCircle true 1 t)) → a.1 = b.1 := by
    rintro a b hab ⟨φ, h1, h2, h3⟩
    have := hU b.1
    obtain ⟨t, ht⟩ := FurtherTheory.exists_hopfCircle_mem
      (h1.isLocalHomeomorph.isOpenEmbedding_of_injective h2) (U := U b.1)
      fun t => (h3 t).2 ▸ hmem b.1 b.2 t
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ((h3 t).1 ▸ hmem a.1 a.2 t) ht
  obtain ⟨φ, s, h1, h2, -, h4⟩ := hball a b hab
  cases s
  · exact key a b hab ⟨φ, h1, h2, fun t => ⟨(h4 t).1, (h4 t).2.2⟩⟩
  · exact (key b a (by rw [← hab, D.pair_pair]) ⟨φ, h1, h2, fun t => ⟨(h4 t).2.2, (h4 t).1⟩⟩).symm

end FiniteTypeFoundations.RealisationSanity

end
