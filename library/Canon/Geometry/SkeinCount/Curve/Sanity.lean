/-
Tests for curves with boundary on a brane.
-/
import Canon.Geometry.SkeinCount.Brane.Sanity
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.Cylinder.Disc
import Canon.Lemmas.SkeinCount.Cylinder.Pierced
import Canon.Lemmas.SkeinCount.DiscBoundary
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.FurtherNotions.SkeinCountTests.BoundaryCircle
import Canon.Lemmas.FurtherNotions.SkeinCountTests.BoundaryGroups
import Canon.Lemmas.FurtherNotions.SkeinCountTests.CircleBands
import Canon.Lemmas.FurtherNotions.SkeinCountTests.CurveClass
import Canon.Lemmas.FurtherNotions.SkeinCountTests.PuncturedPlane
import Canon.Lemmas.FurtherNotions.SkeinCountTests.TransverseClauses
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscBoundary
import Canon.Lemmas.SkeinCount.BoundaryLink
import Canon.Lemmas.SkeinCount.ConstantDisc
import Canon.Lemmas.SkeinCount.DiscHolomorphic
import Canon.Lemmas.SkeinCount.FlatDiscArea
import Canon.Lemmas.SkeinCount.ParallelDisc
import Canon.Lemmas.SkeinCount.Pushed.Linking
import Canon.Lemmas.SkeinCount.Shift.Disc
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SkeinCount.Elliptic.Pieces
import Canon.Lemmas.SkeinCount.DiscMaps
import Canon.Lemmas.Supplements.SkeinCount.Annulus
import Canon.Lemmas.Supplements.SkeinCount.FlatLinking

/-!
# Tests for curves on a brane

A disc on the flat brane is transverse, meets the chain once negatively and is framed by the
vertical band; of two parallel copies of `ℝ³` it is linked only with its own.  The disc of a
standing cylinder misses the chain.  Nodes lower the Euler characteristic by one or two.  The areas
of linear discs are computed.  Constant discs and annuli with nodes are a curve exactly if they are
stable.

The discs `z ↦ (x - i a y, y + i a x, i b)`, with `a` and `b` functions of `|z|²`, show that each
condition of transversality is needed, and which bands frame a boundary.

A curve with boundary on the brane has exactly one class.  The boundary of the class is that of the
curve, so that the disc `z ↦ (zⁿ, 0, 0)` on the cylinder goes `n` times round it.  The boundary of a
transverse embedded curve is one framed link.  The linking numbers count the intersections with the
chain after a shift of the boundary off the brane.
-/

namespace SkeinsOnBranes.CurveSanity

open Set Metric AlgebraicTopology Topology
open Canon.Models.CayleyDisc FurtherNotions.SkeinCountTests
open scoped Manifold ContDiff

/-- The positive frame of the half-plane runs along the boundary, then into the surface. -/
theorem halfPlaneFrame_values :
    halfPlaneFrame ⟨0, by simp⟩ = EuclideanSpace.single 1 1 ∧
      halfPlaneFrame ⟨1, by simp⟩ = EuclideanSpace.single 0 1 := by
  constructor <;>
    simp [halfPlaneFrame]

/-- The boundary point one. -/
noncomputable def east : Surface := pole true

/-- The boundary point minus one. -/
noncomputable def west : Surface := pole false

/-- An interior point other than the middle. -/
noncomputable def half : Surface :=
  ⟨1 / 2, mem_closedBall_zero_iff.2 (by simp; norm_num)⟩

/-- One pair is a set of nodes if its points have one image and are of one kind, equal points
being interior. -/
theorem isNodeSet_singleton {Y : Type} {f : Surface → Y} {a b : Surface} (h : f a = f b)
    (hk : a ∈ (𝓡∂ 2).interior Surface ↔ b ∈ (𝓡∂ 2).interior Surface)
    (hd : a = b → a ∈ (𝓡∂ 2).interior Surface) : IsNodeSet f {s(a, b)} := by
  intro p q hpq
  have e := Finset.mem_singleton.1 hpq
  refine ⟨?_, ?_, ?_, fun q' hq' => Sym2.congr_right.1 ((Finset.mem_singleton.1 hq').trans e.symm)⟩
  · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]
  · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hk, hk.symm]
  · rintro rfl
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hd rfl

/-- The middle and the point a half are different interior points. -/
theorem half_mem_interior : half ∈ (𝓡∂ 2).interior Surface ∧ Disc.middle ≠ half := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
    show ¬ ‖(1 / 2 : ℂ)‖ = 1
    simp
  · have h' : (0 : ℂ) = 1 / 2 := congrArg val h
    norm_num at h'

/-- The points one and minus one are on the boundary. -/
theorem pole_notMem_interior (b : Bool) : pole b ∉ (𝓡∂ 2).interior Surface := fun h =>
  Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) h
    ((mem_boundary_iff _).2 (by simp [val_pole, norm_centre]))

/-- The constant map of the disc at the origin of the flat brane with one pair for node. -/
noncomputable abbrev collapsed (a b : Surface)
    (hk : a ∈ (𝓡∂ 2).interior Surface ↔ b ∈ (𝓡∂ 2).interior Surface)
    (hd : a = b → a ∈ (𝓡∂ 2).interior Surface) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun _ := 0
  contMDiff_toFun := contMDiff_const
  nodes := {s(a, b)}
  isNodeSet := isNodeSet_singleton rfl hk hd

/-- The disc of the standing cylinder with an elliptic node at its middle. -/
noncomputable abbrev ellipticDisc : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { Cylinder.discCurve with
    nodes := {s(Disc.middle, Disc.middle)}
    isNodeSet := isNodeSet_singleton rfl Iff.rfl fun _ => Disc.middle_mem_interior }

/-- The disc has Euler characteristic one. -/
theorem smoothedEuler_disc : Cylinder.discCurve.smoothedEuler = 1 := by
  show eulerCharacteristic Surface - _ = (1 : ℤ)
  rw [Disc.eulerCharacteristic_surface]
  simp [Cylinder.discCurve]

/-- An elliptic node lowers the Euler characteristic by one. -/
theorem smoothedEuler_elliptic : ellipticDisc.smoothedEuler = 0 := by
  classical
  show eulerCharacteristic Surface - ∑ q ∈ ({s(Disc.middle, Disc.middle)} : Finset (Sym2 Surface)),
    (if ¬ q.IsDiag ∧ ∀ p ∈ q, p ∈ (𝓡∂ 2).interior Surface then (2 : ℤ) else 1) = 0
  rw [Disc.eulerCharacteristic_surface]
  simp

/-- The points one and minus one are different. -/
theorem east_ne_west : east ≠ west := fun h => by
  have := congrArg val h
  simp [east, west, val_pole, centre] at this
  norm_num at this

/-- A pair of boundary points lowers the Euler characteristic by one. -/
theorem smoothedEuler_boundary_pair :
    (collapsed east west (iff_of_false (pole_notMem_interior _) (pole_notMem_interior _))
      fun h => absurd h east_ne_west).smoothedEuler = 0 := by
  show eulerCharacteristic Surface - _ = (0 : ℤ)
  rw [Disc.eulerCharacteristic_surface]
  simp [east, pole_notMem_interior]

/-- A pair of interior points lowers the Euler characteristic by two. -/
theorem smoothedEuler_interior_pair :
    (collapsed Disc.middle half (iff_of_true Disc.middle_mem_interior half_mem_interior.1)
      fun h => absurd h half_mem_interior.2).smoothedEuler = -1 := by
  show eulerCharacteristic Surface - _ = (-1 : ℤ)
  rw [Disc.eulerCharacteristic_surface]
  simp [half_mem_interior.1, half_mem_interior.2, Disc.middle_mem_interior]

/-- Points with different images, equal boundary points and points of different kinds are no
nodes, and two nodes have no common point; a boundary pair with one image is a node. -/
theorem isNodeSet_examples :
    ¬ IsNodeSet (fun p : Surface => val p) {s(pole true, pole false)} ∧
      ¬ IsNodeSet (fun _ : Surface => (0 : ℂ)) {s(pole true, pole true)} ∧
      ¬ IsNodeSet (fun _ : Surface => (0 : ℂ)) {s(pole true, Disc.middle)} ∧
      IsNodeSet (fun _ : Surface => (0 : ℂ)) {s(pole true, pole false)} := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, isNodeSet_singleton rfl
    (iff_of_false (pole_notMem_interior _) (pole_notMem_interior _)) fun h => absurd h east_ne_west⟩
  · exact east_ne_west (val_injective (h _ _ (Finset.mem_singleton_self _)).1)
  · exact pole_notMem_interior _ ((h _ _ (Finset.mem_singleton_self _)).2.2.1 rfl)
  · exact pole_notMem_interior _
      (((h _ _ (Finset.mem_singleton_self _)).2.1).2 Disc.middle_mem_interior)

/-- Two nodes have no common point. -/
theorem not_isNodeSet_overlapping : ∀ N : Finset (Sym2 Surface),
    s(Disc.middle, Disc.middle) ∈ N → s(Disc.middle, half) ∈ N →
      ¬ IsNodeSet (fun _ : Surface => (0 : ℂ)) N :=
  fun _ h1 h2 h => half_mem_interior.2 ((h _ _ h1).2.2.2 _ h2).symm

/-- Nodes are part of a curve up to isomorphism. -/
theorem not_isomorphic_node : ¬ Cylinder.discCurve.Isomorphic ellipticDisc := by
  rintro ⟨e, -, -, h⟩
  obtain ⟨q, hq, -⟩ := (Set.ext_iff.1 h _).2
    (Finset.mem_coe.2 (Finset.mem_singleton_self (s(Disc.middle, Disc.middle))))
  exact Finset.notMem_empty q hq

/-- Forgetting the nodes gives back the disc. -/
theorem smoothedEuler_normalisation : ellipticDisc.normalisation.smoothedEuler = 1 :=
  smoothedEuler_disc

/-- An annulus has Euler characteristic zero. -/
theorem eulerCharacteristic_annulus : eulerCharacteristic Canon.Models.Annulus.Ann = 0 := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (eulerCharacteristic_eq_of_homotopyEquiv
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
      (Homeomorph.refl unitInterval)).toHomotopyEquiv).trans
    (Manifold.eulerCharacteristic_circle_prod_eq_zero
      (isHomologyFinite_of_contractibleSpace (X := unitInterval))).2

/-- **Annuli.**  The Euler characteristic of a connected domain can be zero without nodes. -/
theorem exists_annulus : ∃ u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ),
    u.nodes = ∅ ∧ ConnectedSpace u.carrier ∧ u.smoothedEuler = 0 := by
  refine ⟨Elliptic.annulus 1, rfl, inferInstanceAs (ConnectedSpace Canon.Models.Annulus.Ann), ?_⟩
  rw [NodalMap.smoothedEuler, Finset.sum_empty, sub_zero]
  exact eulerCharacteristic_annulus

/-- A constant disc has area zero. -/
theorem componentArea_collapsed (a b : Surface)
    (hk : a ∈ (𝓡∂ 2).interior Surface ↔ b ∈ (𝓡∂ 2).interior Surface)
    (hd : a = b → a ∈ (𝓡∂ 2).interior Surface) (p : Surface) :
    (collapsed a b hk hd).componentArea Flat.symplectic p = 0 := by
  classical
  refine Eq.trans (congrArg (Manifold.integral (𝓡∂ 2) Disc.orientation) (funext fun q => ?_))
    (integral_zero Disc.orientation)
  exact ite_eq_right_iff.2 fun _ => pullbackTwoForm_eq_zero _ .rfl

/-- The maps that are curves with boundary on `L`. -/
theorem exists_curve_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {v : NodalMap E X} :
    (∃ u : Curve σ L, u.toNodalMap = v) ↔ MapsTo v.toFun ((𝓡∂ 2).boundary v.carrier) L ∧
      (∀ p, s(p, p) ∈ v.nodes → v.toFun p ∈ L) ∧
        ∀ p, v.componentArea σ p = 0 → v.IsStableComponent p :=
  ⟨by rintro ⟨u, rfl⟩; exact ⟨u.mapsTo_boundary, u.mapsTo_elliptic, u.isStable⟩,
    fun h => ⟨{ v with mapsTo_boundary := h.1, mapsTo_elliptic := h.2.1, isStable := h.2.2 }, rfl⟩⟩

/-- **Stability.**  A constant disc with one node is stable exactly if two different interior points
are glued.  Without nodes, with two boundary points glued, and with a boundary circle shrunk to a
point, the surface is a disc or an annulus, and has infinitely many automorphisms. -/
theorem exists_curve_collapsed_iff {L : Set (Fin 3 → ℂ)} (a b : Surface)
    (hk : a ∈ (𝓡∂ 2).interior Surface ↔ b ∈ (𝓡∂ 2).interior Surface)
    (hd : a = b → a ∈ (𝓡∂ 2).interior Surface) :
    (∃ u : Curve Flat.symplectic L, u.toNodalMap = collapsed a b hk hd) ↔
      0 ∈ L ∧ a ≠ b ∧ a ∈ (𝓡∂ 2).interior Surface := by
  have hs (p : Surface) : (collapsed a b hk hd).specialPoints p = {a, b} := by
    ext q
    simp [NodalMap.specialPoints]
  have hi : ∀ p ∈ (𝓡∂ 2).interior Surface, p ∉ (𝓡∂ 2).boundary Surface := fun p hp =>
    Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) hp
  have hb : ∀ p ∉ (𝓡∂ 2).interior Surface, p ∈ (𝓡∂ 2).boundary Surface := fun p hp =>
    (𝓡∂ 2).compl_interior (M := Surface) ▸ hp
  have key (p : Surface) : (collapsed a b hk hd).IsStableComponent p ↔
      a ≠ b ∧ a ∈ (𝓡∂ 2).interior Surface := by
    unfold NodalMap.IsStableComponent
    rw [hs, Disc.eulerCharacteristic_connectedComponent_surface p]
    by_cases ha : a ∈ (𝓡∂ 2).interior Surface
    · have h1 : ({a, b} : Set Surface) ∩ (𝓡∂ 2).interior Surface = {a, b} :=
        inter_eq_left.2 (by rintro q (rfl | rfl); exacts [ha, hk.1 ha])
      have h2 : ({a, b} : Set Surface) ∩ (𝓡∂ 2).boundary Surface = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro q ⟨rfl | rfl, h⟩
        exacts [hi _ ha h, hi _ (hk.1 ha) h]
      by_cases hab : a = b
      · subst hab
        rw [h1, h2]
        simp
      · simp [h1, h2, ncard_pair hab, hab, ha]
    · have hab : a ≠ b := fun h => ha (hd h)
      have h1 : ({a, b} : Set Surface) ∩ (𝓡∂ 2).interior Surface = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro q ⟨rfl | rfl, h⟩
        exacts [ha h, ha (hk.2 h)]
      have h2 : ({a, b} : Set Surface) ∩ (𝓡∂ 2).boundary Surface = {a, b} :=
        inter_eq_left.2 (by rintro q (rfl | rfl); exacts [hb _ ha, hb _ (mt hk.2 ha)])
      simp [h1, h2, ncard_pair hab, ha]
  rw [exists_curve_iff]
  exact ⟨fun h => ⟨h.1 (x := east) ((mem_boundary_iff _).2 (by simp [east, val_pole, norm_centre])),
    (key a).1 (h.2.2 a (componentArea_collapsed a b hk hd a))⟩,
    fun h => ⟨fun _ _ => h.1, fun _ _ => h.1, fun p _ => (key p).2 h.2⟩⟩

/-- Two constant discs at the origin, glued at the boundary points in `A`. -/
noncomputable abbrev glued (A : Finset Surface) (hA : ∀ a ∈ A, a ∈ (𝓡∂ 2).boundary Surface) :
    NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface ⊕ Surface
  orientation := Disc.orientation.sum Disc.orientation
  orientation_eq := by rintro (p | p) <;> rfl
  toFun _ := 0
  contMDiff_toFun := contMDiff_const
  nodes := A.map Disc.gluing
  isNodeSet _ _ h := ⟨rfl, Disc.gluing_spec hA h⟩

/-- **Two constant discs glued at boundary points** are a stable curve if there are at least three
of these points.  For one and two points the surface is a disc or an annulus. -/
theorem exists_curve_glued_iff {A : Finset Surface} (hA : ∀ a ∈ A, a ∈ (𝓡∂ 2).boundary Surface) :
    (∃ u : Curve Flat.symplectic {0}, u.toNodalMap = glued A hA) ↔ 3 ≤ A.card := by
  classical
  have h0 (p : Surface ⊕ Surface) : (glued A hA).componentArea Flat.symplectic p = 0 := by
    refine Eq.trans (congrArg (Manifold.integral (𝓡∂ 2) (Disc.orientation.sum Disc.orientation))
      (funext fun q => ?_)) (integral_zero _)
    exact ite_eq_right_iff.2 fun _ => pullbackTwoForm_eq_zero _ .rfl
  have h1 (p : Surface ⊕ Surface) : (glued A hA).IsStableComponent p ↔ 3 ≤ A.card := by
    obtain ⟨hi, hb⟩ := Disc.ncard_gluing hA p
    unfold NodalMap.IsStableComponent NodalMap.specialPoints
    rw [hi, hb, Disc.eulerCharacteristic_connectedComponent]
    omega
  exact exists_curve_iff.trans ⟨fun h => (h1 _).1 (h.2.2 (Sum.inl Disc.middle) (h0 _)),
    fun h => ⟨fun _ _ => rfl, fun _ _ => rfl, fun p _ => (h1 p).2 h⟩⟩

section Annulus

open Canon.Models.Annulus

/-- The constant map of an annulus at the origin with the nodes `N`. -/
noncomputable abbrev constantAnnulus (N : Finset (Sym2 Ann))
    (hN : IsNodeSet (fun _ => (0 : Fin 3 → ℂ)) N) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Ann
  orientation := SkeinCount.BorderedRiemannSurface.orientation Ann
  orientation_eq _ := rfl
  toFun _ := 0
  contMDiff_toFun := contMDiff_const
  nodes := N
  isNodeSet := hN

/-- **A constant annulus** is a stable curve exactly if it has a node: a boundary circle shrunk to a
point is enough, and so are two boundary points or two interior points glued. -/
theorem exists_curve_constantAnnulus_iff {N : Finset (Sym2 Ann)}
    (hN : IsNodeSet (fun _ => (0 : Fin 3 → ℂ)) N) :
    (∃ u : Curve Flat.symplectic {0}, u.toNodalMap = constantAnnulus N hN) ↔ N.Nonempty := by
  classical
  have h0 (p : Ann) :
      (constantAnnulus N hN).componentArea Flat.symplectic p = 0 := by
    refine Eq.trans (congrArg (Manifold.integral (𝓡∂ 2) (constantAnnulus N hN).orientation)
      (funext fun q => ?_)) (integral_zero _)
    exact ite_eq_right_iff.2 fun _ => pullbackTwoForm_eq_zero _ .rfl
  let S : Set Ann := {q | ∃ n ∈ N, q ∈ n}
  have hf : S.Finite := by
    refine (N.finite_toSet.biUnion (t := fun n => {q | q ∈ n}) fun n _ => ?_).subset
      fun q ⟨n, hn, hq⟩ => mem_biUnion hn hq
    induction n with | _ a b
    exact (toFinite {a, b}).subset fun q hq => Sym2.mem_iff.1 hq
  have h1 (p : Ann) : (constantAnnulus N hN).IsStableComponent p ↔ N.Nonempty := by
    have hs : (constantAnnulus N hN).specialPoints p = S := by
      ext q
      simp [NodalMap.specialPoints, S]
    have he : eulerCharacteristic (connectedComponent p) = 0 := by
      rw [PreconnectedSpace.connectedComponent_eq_univ p]
      exact (eulerCharacteristic_congr (Homeomorph.Set.univ _)).trans eulerCharacteristic_annulus
    unfold NodalMap.IsStableComponent
    rw [hs, he]
    change 2 * 0 < 2 * ((S ∩ (𝓡∂ 2).interior Ann).ncard : ℤ) + (S ∩ (𝓡∂ 2).boundary Ann).ncard ↔ _
    refine ⟨fun h => N.nonempty_iff_ne_empty.2 fun h' => ?_, fun ⟨n, hn⟩ => ?_⟩
    · simp [S, h'] at h
    · induction n with | _ a b
      have ha : a ∈ S := ⟨_, hn, Sym2.mem_mk_left a b⟩
      by_cases hi : a ∈ (𝓡∂ 2).interior Ann
      · have := (ncard_pos (hf.inter_of_left _)).2 ⟨a, ha, hi⟩
        omega
      · have := (ncard_pos (hf.inter_of_left _)).2 ⟨a, ha, (𝓡∂ 2).compl_interior.subset hi⟩
        omega
  exact exists_curve_iff.trans ⟨fun h => (h1 _).1 (h.2.2 (0, 0) (h0 _)),
    fun h => ⟨fun _ _ => rfl, fun _ _ => rfl, fun p _ => (h1 p).2 h⟩⟩

end Annulus

/-- The disc `z ↦ (z, 0, 0)` is embedded and bare. -/
theorem isEmbedded_disc : Cylinder.discCurve.IsEmbedded ∧ Cylinder.discCurve.IsBare := by
  have hinj : Function.Injective fun p : Surface => Cylinder.firstAxis (val p) := fun p q h =>
    val_injective (by simpa [Cylinder.firstAxis_apply] using congrFun h 0)
  refine ⟨⟨rfl, hinj, fun p v w h => ?_⟩, fun p => ?_⟩
  · have hv := (Cylinder.mfderiv_discCurve p v).symm.trans
      (h.trans (Cylinder.mfderiv_discCurve p w))
    have h0 := congrFun hv 0
    simp only [Cylinder.firstAxis_apply, Matrix.cons_val_zero] at h0
    refine Disc.planeEquiv.injective (mul_left_cancel₀ ?_ h0)
    refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 2 ?_))
      (mul_ne_zero two_ne_zero (centre_ne_zero _))
    exact sub_ne_zero.2 (Disc.val_ne_centre p).symm
  · by_cases hp : p = east
    · refine ⟨west, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
        fun h => east_ne_west ((hinj h).trans hp).symm⟩
    · exact ⟨east, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
        fun h => hp (hinj h).symm⟩

/-- A disc with an elliptic node is not embedded, though its map is an injective immersion: the node
stands for a boundary circle shrunk to a point. -/
theorem exists_immersion_not_isEmbedded : ∃ u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ),
    Function.Injective u.toFun ∧
      (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p)) ∧ ¬ u.IsEmbedded :=
  ⟨ellipticDisc, isEmbedded_disc.1.2.1, isEmbedded_disc.1.2.2, fun h =>
    Finset.singleton_ne_empty _ h.1⟩

/-- Every map of the disc has the counterclockwise orientation of the disc. -/
theorem orientation_disc_map (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (p : u.carrier) :
    u.orientation.toFun p = Disc.boundaryFrame.orientation :=
  u.orientation_eq p

/-- Some curve with boundary is both transverse and holomorphic along its boundary. -/
theorem exists_transverse_holomorphic :
    ∃ (B : RadialBraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)), u.IsTransverse B.toBraneFamily 0 ∧
        u.IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _) ∧
          ((𝓡∂ 2).boundary u.carrier).Nonempty :=
  ⟨Flat.brane, Disc.curve, Disc.isTransverse, Disc.isHolomorphicAlongBoundary,
    east, (mem_boundary_iff _).2 (by simp [east, val_pole, norm_centre])⟩

/-- The constant curve at the origin of the flat brane. -/
noncomputable def constantCurve : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun _ := 0
  contMDiff_toFun := contMDiff_const
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- A constant curve is not bare, and one lying in the brane is not transverse. -/
theorem not_isTransverse_constant :
    ¬ constantCurve.IsBare ∧ ¬ constantCurve.IsTransverse Flat.brane.toBraneFamily 0 :=
  ⟨fun h => (h Disc.middle).elim fun _ hq => hq.2 rfl, fun h =>
    (h.2.2 Disc.middle ⟨Disc.middle_mem_interior, Set.notMem_empty _⟩).1 ⟨0, map_zero Flat.real⟩⟩

/-- The disc `(z, i(1 - |z|²))` on the flat brane is transverse, is holomorphic along its
boundary and has linking number `-1` with the only component of the brane. -/
theorem flat_disc : Disc.curve.IsTransverse Flat.brane.toBraneFamily 0 ∧
    Disc.curve.IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _) ∧
    Disc.curve.linkingNumber Flat.brane 0 =
      Finsupp.single ((0 : EuclideanSpace ℝ (Fin 3)) : ConnectedComponents _) (-1) :=
  ⟨Disc.isTransverse, Disc.isHolomorphicAlongBoundary, Disc.linkingNumber⟩

/-- **Shifts along `Jν`.**  This disc can be shifted in each neighbourhood of its boundary, and all
slight shifts that are transverse to the chain meet it in the same numbers of points. -/
theorem existsUnique_isShiftNumber :
    (∀ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary Disc.curve.carrier),
      ∃ Φ, Disc.curve.IsShift Flat.brane.toBraneFamily 0 K Φ) ∧
    ∃! N, Disc.curve.IsShiftNumber Flat.brane.toBraneFamily 0 Flat.brane.chainComponent N :=
  ⟨fun _ => Disc.exists_isShift 0, Disc.leavesChain.existsUnique_isShiftNumber
    (fun p hp => (Disc.isTransverse.2.2 p ⟨hp, notMem_empty p⟩).2)
    (fun _ => Disc.exists_isShift 0) _⟩

/-- **Several components.**  On two parallel copies of `ℝ³` the disc on one of them has linking
number `-1` with this copy and zero with the other. -/
theorem linkingNumber_parallel (b c : Bool) :
    (Disc.parallelCurve b).IsTransverse Flat.parallel.toBraneFamily 0 ∧
      (Disc.parallelCurve b).linkingNumber Flat.parallel 0 (Flat.copy c) =
        if b = c then -1 else 0 := by
  classical
  refine ⟨Disc.isTransverse_parallel b, ?_⟩
  rw [Disc.linkingNumber_parallel, Finsupp.single_apply]
  exact if_congr Flat.copy_injective.eq_iff rfl rfl

/-- It is not holomorphic along its boundary for `-i`. -/
theorem not_isHolomorphicOn_neg :
    ¬ Disc.curve.IsHolomorphicOn (fun x => -Flat.complexStructure x) ((𝓡∂ 2).boundary _) := by
  intro h
  have hb : east ∈ (𝓡∂ 2).boundary Surface :=
    (mem_boundary_iff _).2 (by simp [east, val_pole, norm_centre])
  have e : (Disc.curve.partialDeriv east 0 : Fin 3 → ℂ) =
      -(Complex.I • (Disc.curve.partialDeriv east 1 : Fin 3 → ℂ)) := h east hb
  rw [Disc.partialDeriv_zero hb, Disc.partialDeriv_one hb] at e
  have h1 := congrArg Complex.im (congrFun e 1)
  simp [Disc.tangentVector, Flat.real_apply, east, val_pole, centre, Complex.real_smul] at h1
  linarith [Disc.stretch_pos (pole true)]

/-- The disc on the flat brane has a class. -/
theorem exists_hasClass : ∃ A, Disc.curve.HasClass Flat.brane 0 A :=
  ⟨_, Disc.hasClass⟩

/-- The disc of the standing cylinder is transverse, has a class which is not zero, and does not
meet the chain. -/
theorem cylinder_disc :
    Cylinder.discCurve.IsTransverse Cylinder.standing.toBraneFamily 0 ∧
      (∃ A ≠ 0, Cylinder.discCurve.HasClass Cylinder.standing 0 A) ∧
      Cylinder.discCurve.linkingNumber Cylinder.standing 0 = 0 := by
  refine ⟨Cylinder.isTransverse, ⟨_, fun h => ?_, Cylinder.hasClass⟩, Cylinder.linkingNumber⟩
  refine SkeinCount.zsmul_discClass_ne_zero one_ne_zero ((one_zsmul _).trans ?_)
  exact (Cylinder.map_firstCoord_of_hasClass Cylinder.hasClass).symm.trans
    ((congrArg _ h).trans (map_zero _))

/-- The class of a map need not be zero. -/
theorem exists_not_hasClass_zero :
    ∃ (B : RadialBraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) Cylinder.space)
      (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)), (∃ A, u.HasClass B 0 A) ∧ ¬ u.HasClass B 0 0 := by
  obtain ⟨A, hA, h⟩ := cylinder_disc.2.1
  exact ⟨Cylinder.standing, Cylinder.discCurve, ⟨A, h⟩, fun h0 =>
    hA ((existsUnique_hasClass cylinder_disc.1.1).unique h h0)⟩

/-- The vertical band frames the boundary of the disc. -/
theorem isBoundaryBand_disc : Disc.curve.IsBoundaryBand Flat.brane.toBraneFamily 0 Disc.band :=
  Disc.isBoundaryBand

/-- A band about the boundary which points against the field does not. -/
theorem not_isBoundaryBand_flipped :
    ¬ Disc.curve.IsBoundaryBand Flat.brane.toBraneFamily 0 fun i q => Disc.band i (q.1, -q.2) := by
  rintro ⟨-, γ, -, -, h⟩
  obtain ⟨-, r, q, hr, he⟩ := h 0 0
  have hd : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ => Disc.band 0 (p.1, -p.2)) (0, 0) v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Disc.band 0) (0, 0) (v.1, -v.2) := by
    intro v
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    have hg : HasFDerivAt (fun p : ℝ × ℝ => (p.1, -p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
      hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
    have hb : HasFDerivAt (Disc.band 0) (fderiv ℝ (Disc.band 0) (0, 0)) ((0 : ℝ), -(0 : ℝ)) := by
      rw [neg_zero]
      exact ((Disc.contDiff_band 0).differentiable (by norm_num) _).hasFDerivAt
    exact DFunLike.congr_fun (hb.comp ((0 : ℝ), (0 : ℝ)) hg).fderiv v
  have key : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Disc.band 0) (0, 0) (0, -1)) = r • Flat.field +
        q • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Disc.band 0) (0, 0) (1, -0)) :=
    (hd (0, 1)).symm.trans (he.trans (congrArg (fun w => r • Flat.field + q • w) (hd (1, 0))))
  rw [Disc.mfderiv_band, Disc.mfderiv_band] at key
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) key
  simp [Flat.field] at h2
  linarith

/-- Some node of two boundary points lowers the Euler characteristic by one. -/
theorem exists_boundary_node : ∃ (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (p q : u.carrier),
    p ≠ q ∧ u.nodes = {s(p, q)} ∧ u.smoothedEuler + 1 = eulerCharacteristic u.carrier :=
  ⟨collapsed east west _ _, east, west, east_ne_west, rfl,
    (congrArg (· + 1) smoothedEuler_boundary_pair).trans Disc.eulerCharacteristic_surface.symm⟩

/-- **Transversality to `ℝ³` in coordinates.**  The boundary is real, spans positive areas with the
surface and is nowhere parallel to the third axis; inside, the surface is nowhere real, and
`(y₁, y₂)` has a nonzero Jacobian where it vanishes. -/
theorem isTransverse_flat_iff (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) :
    u.IsTransverse Flat.brane.toBraneFamily 0 ↔
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier, (∀ k, (u.toFun p k).im = 0) ∧
        0 < ∑ k, ((u.partialDeriv p 1 k).re * (u.partialDeriv p 0 k).im -
          (u.partialDeriv p 0 k).re * (u.partialDeriv p 1 k).im) ∧
        LinearIndependent ℝ ![u.partialDeriv p 1, ![0, 0, 1]]) ∧
      ∀ p ∈ (𝓡∂ 2).interior u.carrier, (∃ k, (u.toFun p k).im ≠ 0) ∧
        ((u.toFun p 0).im = 0 → (u.toFun p 1).im = 0 →
          (u.partialDeriv p 1 0).im * (u.partialDeriv p 0 1).im ≠
            (u.partialDeriv p 0 0).im * (u.partialDeriv p 1 1).im) := by
  have hr : ∀ p, u.toFun p ∈ range (Flat.brane.map 0) ↔ ∀ k, (u.toFun p k).im = 0 := fun p =>
    mem_range_flat
  have hf : ∀ p, Flat.symplectic.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] = _ :=
    fun p => Flat.form_apply (u.partialDeriv p 1) (u.partialDeriv p 0)
  have hc : ∀ p, (∀ w, u.toFun p = Flat.brane.chainMap 0 w → Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) u.toFun (Flat.brane.chainMap 0) p w)) ↔
      ((u.toFun p 0).im = 0 → (u.toFun p 1).im = 0 →
          (u.partialDeriv p 1 0).im * (u.partialDeriv p 0 1).im ≠
            (u.partialDeriv p 0 0).im * (u.partialDeriv p 1 1).im) := fun p => by
    refine (forall_congr' fun w => forall_congr' fun _ =>
      (surjective_sumDeriv_iff u.toFun p w).trans
        (surjective_imPair_iff (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p))).trans ?_
    refine forall_exists_index.symm.trans ((imp_congr_left exists_chainMap_iff).trans ?_)
    exact ⟨fun h h0 h1 => h (Prod.ext h0 h1), fun h h' =>
      h (congrArg Prod.fst h') (congrArg Prod.snd h')⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun p hp => ⟨(hr p).1 (h0 hp), ?_, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
    · exact (h1 p ⟨hp, notMem_empty p⟩).1.1.trans_eq (hf p)
    · obtain ⟨m, hm⟩ := h0 hp
      have := (h1 p ⟨hp, notMem_empty p⟩).2 m hm
      rwa [mfderiv_field_flat] at this
    · exact not_forall.1 fun h => (h2 p ⟨hp, notMem_empty p⟩).1 ((hr p).2 h)
    · exact (hc p).1 (h2 p ⟨hp, notMem_empty p⟩).2
  · rintro ⟨h0, h1⟩
    refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => (hr p).2 (h0 p hp).1,
      fun p hp => ⟨(h0 p hp.1).2.1.trans_eq (hf p).symm, fun m hm => ?_⟩,
      fun p hp => ⟨fun h => ?_, (hc p).2 (h1 p hp.1).2⟩⟩
    · rw [mfderiv_field_flat]
      exact (h0 p hp.1).2.2
    · obtain ⟨k, hk⟩ := (h1 p hp.1).1
      exact hk ((hr p).1 h k)

/-- The closed unit disc with the restriction of a map of the plane. -/
noncomputable abbrev planeDisc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] (f : ℂ → X) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) :
    NodalMap E X where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun p := f (val p)
  contMDiff_toFun := hf.comp Disc.contMDiff_val
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- **Weights.**  The four-space `{z₁ = 0}` misses the cylinder `|z₁| = 1` and may be added to its
chain with any weight `n`.  It gives the disc `z ↦ (z, 0, 0)` the linking number `n`. -/
theorem linkingNumber_pierced (h : ContDiff ℝ ∞ fun z : ℂ => (![z, 0, 0] : Fin 3 → ℂ)) (n : ℤ)
    (j : ConnectedComponents Cylinder.space) :
    (planeDisc _ h.contMDiff).linkingNumber (Cylinder.pierced n) 0 = Finsupp.single j n := by
  have h0 (f : Surface → Fin 3 → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ f)
      (e : f = fun p => Cylinder.firstAxis (val p) + Cylinder.offset (0, 0)) :
      Cylinder.discCurve.withMap f hf = Cylinder.discAt (0, 0) := by
    subst e
    rfl
  refine (congrArg (fun u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) => u.linkingNumber _ 0)
    (h0 _ (h.contMDiff.comp Disc.contMDiff_val) ?_)).trans (Cylinder.linkingNumber_pierced _ n 0 j)
  funext p k
  fin_cases k <;> simp [Cylinder.firstAxis_apply, Cylinder.offset]

/-- **Embedded discs.**  The disc `z ↦ (zᵐ, zⁿ, 0)` is embedded exactly if one of the exponents is
one.  The cusp `z ↦ (z², z³, 0)` is injective, but it is no immersion. -/
theorem isEmbedded_powers_iff (m n : ℕ)
    (h : ContDiff ℝ ∞ fun z : ℂ => (![z ^ m, z ^ n, 0] : Fin 3 → ℂ)) :
    (planeDisc _ h.contMDiff).IsEmbedded ↔ m = 1 ∨ n = 1 := by
  have hv (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (planeDisc _ h.contMDiff).toFun p v = fun k =>
        (![m * val p ^ (m - 1), n * val p ^ (n - 1), 0] : Fin 3 → ℂ) k *
          (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) := by
    have hd (k : ℕ) : HasFDerivAt (fun z : ℂ => z ^ k)
        ((k * val p ^ (k - 1)) • ContinuousLinearMap.id ℝ ℂ) (val p) :=
      ((hasDerivAt_pow k _).hasFDerivAt.restrictScalars ℝ).congr_fderiv <| by
        ext
        simp [mul_comm]
    have h1 : HasFDerivAt (fun z : ℂ => (![z ^ m, z ^ n, 0] : Fin 3 → ℂ))
        (ContinuousLinearMap.pi fun k => (![m * val p ^ (m - 1), n * val p ^ (n - 1), 0] :
          Fin 3 → ℂ) k • ContinuousLinearMap.id ℝ ℂ) (val p) := hasFDerivAt_pi.2 fun k => by
      fin_cases k
      exacts [hd m, hd n, (hasFDerivAt_const _ _).congr_fderiv (zero_smul ℂ _).symm]
    exact (Disc.mfderiv_comp_val h.contMDiff p v).trans
      (DFunLike.congr_fun h1.hasMFDerivAt.mfderiv _)
  refine ⟨fun he => ?_, fun hmn => ⟨rfl, fun p q hpq => val_injective ?_, fun p v w hvw => ?_⟩⟩
  · by_contra! hmn
    have h0 (k : ℕ) (hk : k ≠ 1) : (k : ℂ) * val Disc.middle ^ (k - 1) = 0 := by
      rcases k with _ | _ | k <;> simp_all [Disc.val_middle]
    have h1 := he.2.2 Disc.middle (a₁ := EuclideanSpace.single 0 (1 : ℝ)) (a₂ := 0) <|
      (hv _ _).trans <| .trans (funext fun k => by
        rw [h0 m hmn.1, h0 n hmn.2]
        fin_cases k <;> simp) (hv _ _).symm
    exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1 h1)
  · rcases hmn with rfl | rfl
    · simpa using congrFun hpq 0
    · simpa using congrFun hpq 1
  · have h1 := (hv p v).symm.trans (hvw.trans (hv p w))
    refine Disc.planeEquiv.injective (mul_left_cancel₀ (Disc.scale_ne_zero p) ?_)
    rcases hmn with rfl | rfl
    · simpa only [Matrix.cons_val_zero, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] using
        congrFun h1 0
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, Nat.sub_self, pow_zero,
        one_mul] using congrFun h1 1

/-- **Holomorphic discs.**  A map of the closed unit disc is `J`-holomorphic everywhere exactly if
it is so in the coordinate of the plane. -/
theorem isHolomorphicOn_univ_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X]
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J x (J x v) = -v) {f : ℂ → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) : (planeDisc f hf).IsHolomorphicOn J univ ↔
      JHolomorphic.IsHolomorphicOn J f (closedBall 0 1) :=
  (forall_congr' fun _ => forall_prop_of_true (mem_univ _)).trans (Disc.isHolomorphicOn_iff hJ hf)

/-- **Area.**  The disc `z ↦ A z` of a linear map has the area `π ω(A 1, A i)`. -/
theorem area_linear (A : ℂ →L[ℝ] Fin 3 → ℂ) :
    (planeDisc A A.contDiff.contMDiff).area Flat.symplectic =
      Flat.form ![A 1, A Complex.I] * Real.pi :=
  Flat.area_linear A

/-- On a connected domain the area of the component is the area. -/
theorem componentArea_eq_area {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {v : NodalMap E X}
    [PreconnectedSpace v.carrier] (p : v.carrier) : v.componentArea σ p = v.area σ :=
  congrArg _ (funext fun q => if_pos (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q))

/-- Two linear discs, as one map of a disconnected surface. -/
noncomputable abbrev twoDiscs (A A' : ℂ →L[ℝ] Fin 3 → ℂ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface ⊕ Surface
  orientation := Disc.orientation.sum Disc.orientation
  orientation_eq := by rintro (p | p) <;> rfl
  toFun := Sum.elim (fun p => A (val p)) fun p => A' (val p)
  contMDiff_toFun := (A.contDiff.contMDiff.comp Disc.contMDiff_val).sumElim
    (A'.contDiff.contMDiff.comp Disc.contMDiff_val)
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- The areas of two discs add up. -/
theorem area_twoDiscs (A A' : ℂ →L[ℝ] Fin 3 → ℂ) : (twoDiscs A A').area Flat.symplectic =
    Flat.form ![A 1, A Complex.I] * Real.pi + Flat.form ![A' 1, A' Complex.I] * Real.pi := by
  have hs : Manifold.IsSmoothForm 𝓘(ℝ, Fin 3 → ℂ) Flat.symplectic.toFun :=
    (Manifold.isSmoothForm_self_iff (E := Fin 3 → ℂ) fun _ => Flat.form).2 contDiff_const
  have hd := ((twoDiscs A A').contMDiff_toFun.mdifferentiable (by simp))
  refine (Manifold.integral_sum_pullback Disc.orientation Disc.orientation
    (hs.pullback (twoDiscs A A').contMDiff_toFun).continuousInCharts).trans
      (congrArg₂ (· + ·) ?_ ?_)
  · exact (congrArg _ (funext fun p => Manifold.pullback_pullback_apply
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) p) (hd _) _)).trans (Flat.area_linear A)
  · exact (congrArg _ (funext fun p => Manifold.pullback_pullback_apply
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) p) (hd _) _)).trans (Flat.area_linear A')

/-- **The area of a component** is that of the disc which it is. -/
theorem componentArea_twoDiscs (A A' : ℂ →L[ℝ] Fin 3 → ℂ) (p : Surface) :
    (twoDiscs A A').componentArea Flat.symplectic (Sum.inl p) =
      Flat.form ![A 1, A Complex.I] * Real.pi := by
  have h := area_twoDiscs A 0
  rw [show Flat.form ![(0 : ℂ →L[ℝ] Fin 3 → ℂ) 1, (0 : ℂ →L[ℝ] Fin 3 → ℂ) Complex.I] = 0 by
    simp [Flat.form_apply], zero_mul, add_zero] at h
  refine (congrArg (Manifold.integral (𝓡∂ 2) _) (funext fun q => ?_)).trans h
  rcases q with q | q
  · exact (if_pos (Disc.connectedComponent_inl p ▸ mem_range_self q)).trans
      (Manifold.pullback_congr (Filter.eventuallyEq_of_mem
        (isClopen_range_inl.isOpen.mem_nhds (mem_range_self q)) fun _ ⟨_, h⟩ => h ▸ rfl) _)
  · refine (if_neg fun h => ?_).trans (pullbackTwoForm_eq_zero (x := 0) _
      (Filter.eventuallyEq_of_mem (isClopen_range_inr.isOpen.mem_nhds (mem_range_self q))
        fun _ ⟨_, h⟩ => h ▸ rfl)).symm
    obtain ⟨_, h⟩ := Disc.connectedComponent_inl p ▸ h
    cases h

/-- The disc `z ↦ A z` with an elliptic node at its middle, if `n` is true. -/
noncomputable abbrev nodalDisc (A : ℂ →L[ℝ] Fin 3 → ℂ) (n : Bool) :
    NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { planeDisc A A.contDiff.contMDiff with
    nodes := if n then {s(Disc.middle, Disc.middle)} else ∅
    isNodeSet := by
      cases n
      exacts [isNodeSet_empty _,
        isNodeSet_singleton rfl Iff.rfl fun _ => Disc.middle_mem_interior] }

/-- **A flat disc is a curve** exactly if its boundary, with the elliptic node, goes to `L` and its
area is not zero: the disc with at most one such node is not a stable curve. -/
theorem exists_curve_nodalDisc_iff {L : Set (Fin 3 → ℂ)} (A : ℂ →L[ℝ] Fin 3 → ℂ) (n : Bool) :
    (∃ u : Curve Flat.symplectic L, u.toNodalMap = nodalDisc A n) ↔
      MapsTo A (sphere 0 1) L ∧ (n → 0 ∈ L) ∧ Flat.form ![A 1, A Complex.I] ≠ 0 := by
  have h1 (p : Surface) : (nodalDisc A n).componentArea Flat.symplectic p =
      Flat.form ![A 1, A Complex.I] * Real.pi :=
    (componentArea_eq_area (v := nodalDisc A n) p).trans (area_linear A)
  have h2 (p : Surface) : ¬ (nodalDisc A n).IsStableComponent p := by
    have h : (nodalDisc A n).specialPoints p ⊆ {Disc.middle} := by
      rintro q ⟨-, m, hm, hq⟩
      cases n
      · exact absurd hm (Finset.notMem_empty m)
      · obtain rfl := Finset.mem_singleton.1 hm
        simpa using hq
    have h3 := ncard_le_ncard
      ((inter_subset_left (t := (𝓡∂ 2).interior (nodalDisc A n).carrier)).trans h)
    have h4 : (nodalDisc A n).specialPoints p ∩ (𝓡∂ 2).boundary Surface = ∅ :=
      Set.disjoint_left.2 (fun q hq => Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (h hq ▸ Disc.middle_mem_interior)) |>.inter_eq
    unfold NodalMap.IsStableComponent
    rw [h4, Disc.eulerCharacteristic_connectedComponent_surface p, ncard_empty]
    rw [ncard_singleton] at h3
    omega
  rw [exists_curve_iff]
  refine ⟨fun h => ⟨fun z hz => ?_, ?_, fun h0 => h2 east (h.2.2 east ?_)⟩,
    fun h => ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => absurd hp ?_⟩⟩
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    exact h.1 (x := (⟨z, mem_closedBall_zero_iff.2 hz'.le⟩ : Surface)) ((mem_boundary_iff _).2 hz')
  · rintro rfl
    have := h.2.1 Disc.middle (Finset.mem_singleton_self _)
    simpa [Disc.val_middle] using this
  · rw [h1, h0, zero_mul]
  · exact h.1 (mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp))
  · cases n
    · exact absurd hp (Finset.notMem_empty _)
    · obtain rfl : p = Disc.middle := by simpa using Finset.mem_singleton.1 hp
      simpa [Disc.val_middle] using h.2.1 rfl
  · rw [h1]
    exact mul_ne_zero h.2.2 Real.pi_ne_zero

/-- The disc `z ↦ (x - i a y, y + i a x, i b)`, with `a` and `b` functions of `|z|²`, after a cyclic
permutation of the coordinates. -/
noncomputable def spunDisc (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3) :
    NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  planeDisc (fun z k => (![⟨z.re, -(a (Complex.normSq z) * z.im)⟩,
    ⟨z.im, a (Complex.normSq z) * z.re⟩, ⟨0, b (Complex.normSq z)⟩] : Fin 3 → ℂ) (k + j))
    (contDiff_spun_add ha hb j).contMDiff

/-- **The discs transverse to `ℝ³`.**  The boundary is real if `a` and `b` vanish at one, it spans
positive areas if `a` decreases there, and it is nowhere parallel to the field if the coordinates
are not permuted; the interior is nowhere real and crosses the chain transversally if `b` does not
vanish at zero and `a` has no zero. -/
theorem isTransverse_spunDisc_iff (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (j : Fin 3) : (spunDisc a b ha hb j).IsTransverse Flat.brane.toBraneFamily 0 ↔
      j = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧ deriv a 1 < 0 ∧ b 0 ≠ 0 ∧ ∀ r ∈ Ico (0 : ℝ) 1, a r ≠ 0 := by
  have hb1 : pole true ∈ (𝓡∂ 2).boundary Surface :=
    (mem_boundary_iff _).2 ((congrArg norm (val_pole true)).trans (norm_centre true))
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨ha1, hb1'⟩ := mapsTo_spunMap_iff.1 h0
    have hj := (linearIndependent_spunMap_iff ha hb j ha1).1 fun p hp => by
      obtain ⟨m, hm⟩ := h0 hp
      have := (h1 p ⟨hp, notMem_empty p⟩).2 m hm
      rwa [mfderiv_field_flat] at this
    subst hj
    refine ⟨rfl, ha1, hb1', ?_, fun h => ?_, (surjective_spunMap_iff ha hb).1 fun p hp h => ?_⟩
    · have h := (h1 _ ⟨hb1, notMem_empty _⟩).1.1.trans_eq (form_spunMap ha hb 0 ha1 hb1)
      exact neg_pos.1 (pos_of_mul_pos_right h (by positivity))
    · refine (h2 Disc.middle ⟨Disc.middle_mem_interior, notMem_empty _⟩).1 (mem_range_flat.2 ?_)
      intro k
      fin_cases k <;> simp [spunDisc, planeDisc, Disc.val_middle, h]
    · obtain ⟨w, hw⟩ := exists_chainMap_iff.2 h
      exact (surjective_sumDeriv_iff _ p w).1 ((h2 p ⟨hp, notMem_empty p⟩).2 w hw)
  · rintro ⟨rfl, ha1, hb1, ha', hb0, ha0⟩
    refine NodalMap.isTransverseOff_of_radial ⟨(mapsTo_spunMap_iff (j := 0)).2 ⟨ha1, hb1⟩,
      fun p hp => ⟨?_, fun m _ => ?_⟩, fun p hp =>
      ⟨notMem_range_spunMap (j := 0) hb0 (fun r hr => ha0 r ⟨hr.1.le, hr.2⟩) hp.1, fun w hw => ?_⟩⟩
    · refine lt_of_lt_of_eq ?_ (form_spunMap ha hb 0 ha1 hp.1).symm
      exact mul_pos (mul_pos two_pos (pow_pos (Disc.stretch_pos p) 2)) (neg_pos.2 ha')
    · rw [mfderiv_field_flat]
      exact (linearIndependent_spunMap_iff ha hb 0 ha1).2 rfl p hp.1
    · exact (surjective_sumDeriv_iff _ p w).2
        ((surjective_spunMap_iff ha hb).2 ha0 p hp.1 (exists_chainMap_iff.1 ⟨w, hw⟩))

open Real in
/-- **The bands that frame the boundary of a disc.**  The boundary is the unit circle of the plane
`x₃ = 0` and the field is vertical.  A band whose centre line runs `m` times along the circle and
which turns `n` times about it frames the boundary only if it runs once, counterclockwise, and does
not turn. -/
theorem isBoundaryBand_spunDisc_iff (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) (m n : ℤ) :
    (spunDisc a b ha hb 0).IsBoundaryBand Flat.brane.toBraneFamily 0 (fun (_ : Fin 1) q =>
      !₂[(1 + q.2 / 2 * sin (2 * π * n * q.1)) * cos (2 * π * m * q.1),
        (1 + q.2 / 2 * sin (2 * π * n * q.1)) * sin (2 * π * m * q.1),
        q.2 / 2 * cos (2 * π * n * q.1)]) ↔ m = 1 ∧ n = 0 := by
  have hu : ∀ {p : Surface}, p ∈ (𝓡∂ 2).boundary Surface → (spunDisc a b ha hb 0).toFun p =
      Flat.real !₂[(val p).re, (val p).im, 0] := spunMap_boundary ha1 hb1
  have hd : ∀ (t : ℝ) (v : ℝ × ℝ), (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (twistedBand m n) (t, 0) v) =
        fderiv ℝ (twistedBand m n) (t, 0) v := fun t v => DFunLike.congr_fun mfderiv_eq_fderiv v
  show (spunDisc a b ha hb 0).IsBoundaryBand Flat.brane.toBraneFamily 0
    (fun _ : Fin 1 => twistedBand m n) ↔ _
  constructor
  · rintro ⟨hband, γ, hγ, -, hcore⟩
    have h1 : γ 0 = fun t : ℝ => SkeinCount.discLoop (m * t) := funext fun t => by
      have h := (twistedBand_zero m n t).symm.trans
        (Flat.real_injective ((hcore 0 t).1.trans (hu ((hγ 0).2 t).2.1)))
      exact (val_injective (Complex.ext (congrFun (congrArg WithLp.ofLp h) 0)
        (congrFun (congrArg WithLp.ofLp h) 1))).symm
    have h2 : (0 : ℝ) < m := by
      have h := ((hγ 0).2 0).2.2
      rw [h1] at h
      exact pos_of_mul_pos_left (h.trans_eq (boundarySpeed_discLoop_mul m 0))
        (SkeinCount.boundarySpeed_discLoop_pos _).le
    refine ⟨?_, by_contra fun hn => ?_⟩
    · obtain ⟨-, -, k, hk⟩ := hband.2.2.2.1 0 0 0 0 (1 / m) 0 (by simp) (by simp) (by
        show twistedBand m n (0, 0) = twistedBand m n (1 / m, 0)
        rw [twistedBand_zero, twistedBand_zero, mul_one_div_cancel h2.ne', mul_zero,
          ← SkeinCount.periodic_discLoop, zero_add])
      rw [zero_add, div_eq_iff h2.ne'] at hk
      exact Int.eq_one_of_mul_eq_one_left (a := k) (by exact_mod_cast h2.le)
        (by exact_mod_cast hk.symm)
    · obtain ⟨r, q, -, he⟩ := (hcore 0 (1 / (4 * n))).2
      have he' := (hd _ (0, 1)).symm.trans
        (he.trans (congrArg (fun w => r • Flat.field + q • w) (hd _ (1, 0))))
      rw [fderiv_twistedBand, fderiv_twistedBand] at he'
      have hs : 2 * π * n * (1 / (4 * n)) = π / 2 := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        field_simp
        norm_num
      have e0 := congrFun (congrArg WithLp.ofLp he') 0
      have e1 := congrFun (congrArg WithLp.ofLp he') 1
      simp only [hs, Flat.field, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sin_pi_div_two, zero_div, zero_mul, mul_one, PiLp.single_apply,
        smul_eq_mul, Fin.reduceEq, if_false] at e0 e1
      set ψ := 2 * π * m * (1 / (4 * n))
      have : (1 / 2 : ℝ) = 0 := by
        linear_combination cos ψ * e0 + sin ψ * e1 - 1 / 2 * cos_sq_add_sin_sq ψ
      norm_num at this
  · rintro ⟨rfl, rfl⟩
    refine ⟨isBandFamily_twistedBand 0 (Or.inl rfl), fun _ t => SkeinCount.discLoop ((1 : ℤ) * t),
      fun _ => ⟨contMDiff_discLoop_mul 1, fun t => ⟨discLoop_mul_add_one 1 t,
        SkeinCount.discLoop_mem_boundary _, ?_⟩⟩,
      fun p hp => existsUnique_discLoop_mul (Or.inl rfl) hp,
      fun _ t => ⟨?_, 1 / 2, 0, by norm_num, ?_⟩⟩
    · refine lt_of_lt_of_eq ?_ (boundarySpeed_discLoop_mul 1 t).symm
      rw [Int.cast_one, one_mul]
      exact SkeinCount.boundarySpeed_discLoop_pos _
    · rw [hu (SkeinCount.discLoop_mem_boundary _), ← twistedBand_zero 1 0]
      rfl
    · exact mfderiv_twistedBand_zero 1 t _

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {u : NodalMap E X} {s : ℝ}

/-- A transverse curve is an immersion along its boundary, which is nowhere tangent to the field and
runs through no zero of it. -/
theorem injective_mfderiv_of_isTransverse (h : u.IsTransverse B.toBraneFamily s) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) ∧
      ∀ m, B.map s m = u.toFun p → B.vectorField s m ≠ 0 ∧ ∀ c : ℝ, u.partialDeriv p 1 ≠
        c • (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m)) := by
  obtain ⟨⟨hpos, -⟩, hind⟩ := h.2.1 p ⟨hp, notMem_empty p⟩
  refine ⟨?_, fun m hm => ⟨fun h0 => ?_, fun c hc => ?_⟩⟩
  · let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
    have hli : LinearIndependent ℝ ![u.partialDeriv p 1, u.partialDeriv p 0] := by_contra fun h =>
      hpos.ne' (AlternatingMap.map_linearDependent ((σ s).toFun (u.toFun p)).toAlternatingMap _ h)
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv' : v = v 1 • EuclideanSpace.single 1 1 + v 0 • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp
    obtain ⟨h1, h0⟩ := LinearIndependent.pair_iff.1 hli (v 1) (v 0) (by
      rw [hv', map_add, map_smul, map_smul] at hv
      exact hv)
    rw [hv', h0, h1, zero_smul, zero_smul, add_zero]
  · let D : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
    exact (hind m hm).ne_zero 1 ((congrArg D h0).trans (map_zero D))
  · exact one_ne_zero (LinearIndependent.pair_iff.1 (hind m hm) 1 (-c)
      (by rw [one_smul, neg_smul, ← hc, add_neg_cancel])).1

/-- There is one band for each boundary circle. -/
theorem card_connectedComponents_boundary {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : u.IsBoundaryBand B.toBraneFamily s b) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary u.carrier)) = n := by
  obtain ⟨-, γ, hγ, hu, -⟩ := h
  let c : Fin n → ℝ → (𝓡∂ 2).boundary u.carrier := fun k θ => ⟨γ k θ, ((hγ k).2 θ).2.1⟩
  have hc : ∀ k, Continuous (c k) := fun k => (hγ k).1.continuous.subtype_mk _
  have hp : ∀ k, Function.Periodic (c k) 1 := fun k θ => Subtype.ext ((hγ k).2 θ).1
  have hcov : ∀ p, ∃ k, p ∈ range (c k) := fun p => by
    obtain ⟨⟨k, θ⟩, ⟨-, h⟩, -⟩ := hu p p.2
    exact ⟨k, θ, Subtype.ext h⟩
  have hdis : ∀ k j θ, c k θ ∈ range (c j) → k = j := by
    rintro k j θ ⟨θ', h⟩
    obtain ⟨q, -, hq⟩ := hu (γ k θ) ((hγ k).2 θ).2.1
    have key : ∀ i τ, c i τ = c k θ → q.1 = i := fun i τ hi => by
      obtain ⟨t, ht, ht'⟩ := (hp i).exists_mem_Ico₀ one_pos τ
      rw [← hq (i, t) ⟨ht, congrArg Subtype.val (ht'.symm.trans hi)⟩]
    exact (key k θ rfl).symm.trans (key j θ' h)
  have hclosed : ∀ k, IsClosed (range (c k)) := fun k => by
    rw [← (hp k).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hc k)).isClosed
  have hopen : ∀ k, IsClopen (range (c k)) := fun k => by
    refine ⟨hclosed k, isClosed_compl_iff.1 ?_⟩
    have e : (range (c k))ᶜ = ⋃ j ∈ {j | j ≠ k}, range (c j) := by
      ext p
      simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := hcov p
        exact ⟨j, fun e => h (e ▸ hj), hj⟩
      · rintro ⟨j, hj, θ, rfl⟩ h
        exact hj (hdis j k θ h)
    rw [e]
    exact (toFinite _).isClosed_biUnion fun j _ => hclosed j
  have hbij : Function.Bijective fun k =>
      (c k 0 : ConnectedComponents ((𝓡∂ 2).boundary u.carrier)) := by
    refine ⟨fun k j h => ?_, fun x => ?_⟩
    · exact hdis k j 0 ((hopen j).connectedComponent_subset (mem_range_self 0)
        (ConnectedComponents.coe_eq_coe'.1 h))
    · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨k, θ, rfl⟩ := hcov p
      have hk := (isPreconnected_range (hc k)).subset_connectedComponent (mem_range_self θ)
      exact ⟨k, ConnectedComponents.coe_eq_coe'.2 (hk (mem_range_self 0))⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin n)

/-- A curve with a framed boundary is embedded along its boundary. -/
theorem injOn_boundary_of_isBoundaryBand {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : u.IsBoundaryBand B.toBraneFamily s b) : InjOn u.toFun ((𝓡∂ 2).boundary u.carrier) := by
  obtain ⟨hb, γ, hγ, hu, hcore⟩ := h
  intro p hp q hq hpq
  obtain ⟨⟨k, θ⟩, ⟨-, rfl⟩, -⟩ := hu p hp
  obtain ⟨⟨j, τ⟩, ⟨-, rfl⟩, -⟩ := hu q hq
  obtain ⟨rfl, -, m, rfl⟩ := hb.2.2.2.1 k j θ 0 τ 0 (by simp) (by simp)
    (congrArg Prod.snd (B.isClosedEmbedding_map.injective (a₁ := (s, b k (θ, 0)))
      (a₂ := (s, b j (τ, 0))) (Prod.ext rfl ((hcore k θ).1.trans (hpq.trans (hcore j τ).1.symm)))))
  have hper : Function.Periodic (γ k) 1 := fun θ => ((hγ k).2 θ).1
  simpa using (hper.int_mul m θ).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A curve whose map is injective has elliptic nodes only, at interior points. -/
theorem exists_interior_of_mem_nodes (u : NodalMap E X) (h : Function.Injective u.toFun)
    {q : Sym2 u.carrier} (hq : q ∈ u.nodes) : ∃ p ∈ (𝓡∂ 2).interior u.carrier, q = s(p, p) := by
  induction q with | h p r
  obtain ⟨h1, -, h2, -⟩ := u.isNodeSet p r hq
  obtain rfl := h h1
  exact ⟨p, h2 rfl, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The pairs of points over different nodes are disjoint. -/
theorem eq_of_mem_nodes (u : NodalMap E X) {p : u.carrier} {q r : Sym2 u.carrier} (hq : q ∈ u.nodes)
    (hr : r ∈ u.nodes) (hpq : p ∈ q) (hpr : p ∈ r) : q = r := by
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hpq
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hpr
  rw [(u.isNodeSet p a hq).2.2.2 b hr]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The fundamental class.**  Exactly one class of the domain of a curve restricts at each
interior point to that of a small holomorphic disc about it. -/
theorem existsUnique_fundamentalClass (u : NodalMap E X) :
    ∃! z : relativeHomology ℤ (univ : Set u.carrier) ((𝓡∂ 2).boundary u.carrier) (subset_univ _) 2,
      IsLocallyDisc z :=
  existsUnique_isLocallyDisc

/-- **The class of a curve.**  A curve with boundary on `L_s` has exactly one class. -/
theorem existsUnique_class (h : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s))) :
    ∃! A, u.HasClass B s A :=
  existsUnique_hasClass h

omit [FiniteDimensional ℝ E] in
/-- **One pair `(X, L)`**, where `L` is the image of any map `i`: the class of a map is its
`u_* [Σ]` in `H₂(X, L)`. -/
theorem hasClass_pair_iff {τ : SymplecticForm 𝓘(ℝ, E) X} {N : Type} {i : N → X}
    {A : relativeHomology ℤ (univ : Set (X × Unit)) (track fun _ => i) (subset_univ _) 2} :
    u.HasClass (fun _ : Unit => (τ, i)) () A ↔ SkeinCount.HasClass (range i) u.toFun
      ((relativeHomology.map ℤ ContinuousMap.fst (subset_univ _) (subset_univ (range i))
        (mapsTo_univ _ _) (fun _ h => h) 2).hom A) :=
  hasClass_const_iff

/-- The class is that of the image of a fundamental cycle of the domain. -/
theorem hasClass_iff_fundamentalCycle {A : B.RelativeClass} : u.HasClass B s A ↔
    SkeinCount.HasClass (track B.map) (fun p => (u.toFun p, s)) A :=
  hasClass_iff_hasClass

/-- Isomorphic curves have one class. -/
theorem hasClass_iff_of_isomorphic {v : NodalMap E X} (h : u.Isomorphic v) {A : B.RelativeClass} :
    u.HasClass B s A ↔ v.HasClass B s A := by
  obtain ⟨e, he, huv, -⟩ := h
  have huv' : (fun p => (u.toFun p, s)) = (fun q => (v.toFun q, s)) ∘ e :=
    funext fun p => congrArg (·, s) (huv p).symm
  exact hasClass_iff_hasClass.trans ((iff_of_eq (congrArg (SkeinCount.HasClass _ · _) huv')).trans
    ((SkeinCount.hasClass_comp_iff he).trans hasClass_iff_hasClass.symm))

/-- A curve in `L_s` has the class zero. -/
theorem hasClass_iff_eq_zero (h : ∀ p, u.toFun p ∈ range (B.map s)) {A : B.RelativeClass} :
    u.HasClass B s A ↔ A = 0 := by
  have h0 : u.HasClass B s 0 := hasClass_iff_hasClass.2
    (SkeinCount.hasClass_zero (u.contMDiff_toFun.continuous.prodMk continuous_const) h)
  exact ⟨fun hA => (existsUnique_hasClass fun p _ => h p).unique hA h0, fun hA => hA ▸ h0⟩

/-- **The class determines the homology class of the link.**  The boundary of the class of a curve
is the sum of the centre lines of its boundary bands. -/
theorem boundaryClass_eq_sum {A : B.RelativeClass} (hA : u.HasClass B s A) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : u.IsBoundaryBand B.toBraneFamily s b) :
    ∃ c : Fin n → C(Circle, track B.map),
      (∀ k θ, (c k (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = (B.map s (b k (θ, 0)), s)) ∧
      B.boundaryClass A = ∑ k, cycleClass ℤ (singularChainComplexB ℤ (track B.map)) 1
        ((singularChainLinearEquivFinsupp ℤ (track B.map) 1).symm (loopChain (c k))) := by
  obtain ⟨-, γ, hγ, hu, hcore⟩ := hb
  obtain ⟨c, hc, hA'⟩ := (hasClass_iff_hasClass.1 hA).boundary_eq_sum
    (fun k => ⟨(hγ k).1, fun θ => ((hγ k).2 θ).1⟩) (fun k θ => ((hγ k).2 θ).2) hu
  exact ⟨c, fun k θ => (hc k θ).trans (congrArg (·, s) (hcore k θ).1.symm), hA'⟩

/-- A band sheared along its centre line frames the boundary as well. -/
theorem isBoundaryBand_sheared {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (h : u.IsBoundaryBand B.toBraneFamily s b)
    (c : ℝ) : u.IsBoundaryBand B.toBraneFamily s fun k q => b k (q.1 + c * q.2, q.2) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, γ, hγ, hu, hcore⟩ := h
  let S : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ +
    c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd (k : Fin n) (q v : ℝ × ℝ) : (show F from mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b k ∘ S) q v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b k) (S q) (S v) := by
    refine (mfderiv_comp_apply q ((h1 k).mdifferentiableAt (by simp))
      S.mdifferentiableAt v).trans ?_
    rw [S.mfderiv_eq]
    rfl
  refine ⟨⟨fun k => (h1 k).comp S.contMDiff, fun k x t => ?_, fun k x t ht v w hvw => ?_,
    fun i j x t x' t' ht ht' he => ?_, fun k x t ht => h5 k _ t ht⟩, γ, hγ, hu, fun k θ => ?_⟩
  · show b k (x + 1 + c * t, t) = b k (x + c * t, t)
    rw [add_right_comm, h2]
  · have h : S v = S w := h3 k (x + c * t) t ht
      ((hd k (x, t) v).symm.trans (hvw.trans (hd k (x, t) w)))
    obtain ⟨hx, ht⟩ := Prod.ext_iff.1 h
    change v.1 + c * v.2 = w.1 + c * w.2 at hx
    change v.2 = w.2 at ht
    exact Prod.ext (by rw [ht] at hx; exact add_right_cancel hx) ht
  · obtain ⟨rfl, rfl, m, hm⟩ := h4 i j _ _ _ _ ht ht' he
    exact ⟨rfl, rfl, m, by linarith⟩
  · obtain ⟨hb, r, q, hr, he⟩ := hcore k θ
    have h0 : S (θ, 0) = (θ, 0) := Prod.ext (by simp [S]) rfl
    refine ⟨(congrArg (B.map s ∘ b k) h0).trans hb, r, q + c, hr, ?_⟩
    let D : ℝ × ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b k) (θ, 0)
    have hv (v : ℝ × ℝ) : (show F from mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b k ∘ S) (θ, 0) v) = D (S v) :=
      (hd k (θ, 0) v).trans (by rw [h0]; rfl)
    refine (hv (0, 1)).trans ?_
    have h01 : S (0, 1) = (0, 1) + c • (1, 0) := by ext <;> simp [S]
    have h10 : S (1, 0) = (1, 0) := by ext <;> simp [S]
    have hξ := congrArg (fun x => (show F from B.vectorField s (b k x))) h0
    have he' : D (0, 1) = r • (show F from B.vectorField s (b k (θ, 0))) + q • D (1, 0) := he
    rw [h01, map_add, map_smul, he', ← hξ, add_assoc, ← add_smul]
    exact congrArg (_ + (q + c) • ·) ((congrArg D h10).symm.trans (hv (1, 0)).symm)

/-- **The framed link of a curve.**  The boundary of a transverse embedded curve is one framed link
up to isotopy, whatever bands are chosen along the field. -/
theorem existsUnique_boundaryLink [T2Space X] [BoundarylessManifold IM M] (hu : u.IsEmbedded)
    (ht : u.IsTransverse B.toBraneFamily s) :
    ∃! L, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsBandFamily IM b),
      u.IsBoundaryBand B.toBraneFamily s b ∧ L = Skein.OrientedLinkClass.mk b hb := by
  have : T2Space M := (B.isLagrangian s).1.isEmbedding.t2Space
  obtain ⟨n, b, hb⟩ := ht.exists_isBoundaryBand hu
  refine ⟨_, ⟨n, b, hb.1, hb, rfl⟩, ?_⟩
  rintro _ ⟨n', b', hb', h, rfl⟩
  exact h.linkClass_eq hb

section Linking

variable [T2Space X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
  (hu : u.IsTransverse B.toBraneFamily s) (hol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))

include hξ hJ hB hu hol

open Classical in
/-- **The linking numbers by a shift.**  Near its boundary, in a collar `K`, shift the curve along
`Jν`, where `ν` is tangent to `L` and independent of the boundary and of `ξ`.  The numbers of
intersections of the shifted curve with the parts of the chain are the linking numbers. -/
theorem exists_collar_linkingNumber :
    ∃ K ∈ nhdsSet ((𝓡∂ 2).boundary u.carrier), ∀ Φ : ℝ × u.carrier → X,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ → (∀ p, Φ (0, p) = u.toFun p) →
      (∀ t, ∀ p ∉ K, Φ (t, p) = u.toFun p) →
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ (m : M) (ν : TangentSpace IM m), B.map s m = u.toFun p ∧
        LinearIndependent ℝ ![u.partialDeriv p 1,
          (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m)),
          (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m ν)] ∧
        (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0 (1 : ℝ)) =
          J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m ν)) →
      ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ∑ᶠ q : u.carrier × B.Chain,
        Finsupp.single (B.chainComponent q.2) (B.chainWeight q.2 *
          Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation
            (fun p => Φ (t, p)) (B.chainMap s) q.1 q.2) = u.linkingNumber B s := by
  obtain ⟨K, hK, hKc, hKu⟩ := hu.exists_mem_nhdsSet hξ hJ hB hol
  exact ⟨K, hK, fun Φ hΦ hΦ0 hΦK hν =>
    hu.eventually_sum_eq_linkingNumber hξ hJ hB hol hΦ hΦ0 hν hKc hKu hΦK⟩

omit hξ hJ in
open Classical in
/-- **The linking numbers of holomorphic curves.**  If the curve is holomorphic along its boundary,
the shift changes nothing: the linking numbers are the numbers of its own interior points on the
parts of the chain. -/
theorem linkingNumber_eq_finsum : u.linkingNumber B s = ∑ᶠ q : u.carrier × B.Chain,
    if q.1 ∈ (𝓡∂ 2).interior u.carrier then Finsupp.single (B.chainComponent q.2)
      (B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
        B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2) else 0 :=
  (hu.leavesChain hB hol).linkingNumber_eq

/-- **The linking numbers add up to that with the whole of `L`**,
`SkeinCount.FourChain.linkingNumber`, if the weights of the chain are one. -/
theorem degree_linkingNumber (hw : ∀ w, B.chainWeight w = 1) :
    Finsupp.degree (u.linkingNumber B s) =
      (B.fourChain hξ hJ hB).linkingNumber hJ.toIsAlmostComplexStructure u.toFun :=
  hu.degree_linkingNumber hξ hJ hB hol hw <| Manifold.Orientation.ext fun x =>
    (BraneSanity.orientation_eq_of_isTamed (B.isPositive_ambientOrientation s) hJ.pos x
      (fun v => DFunLike.congr_fun (hJ.comp_self x) v) _
      (SkeinCount.AlmostComplex.exists_frame hJ.toIsAlmostComplexStructure x).choose_spec).symm

end Linking

/-- **Transversality** to the brane is that to its four-chain, `SkeinCount.FourChain.IsTransverse`,
for curves that are symplectic along the boundary. -/
theorem isTransverse_iff_fourChain
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J) :
    u.IsTransverse B.toBraneFamily s ↔ (B.fourChain hξ hJ hB).IsTransverse u.toFun ∧
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier,
        0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] := by
  refine ⟨fun h => ⟨h.fourChain hξ hJ hB, fun p hp => (h.2.1 p ⟨hp, notMem_empty p⟩).1.1⟩,
    fun ⟨h, h'⟩ => NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_,
      fun p hp => ⟨h' p hp.1, fun m hm => ?_⟩, fun p hp =>
      ⟨h.notMem_range p hp.1, h.surjective_sumDeriv p hp.1⟩⟩⟩
  · obtain ⟨m, hm, -⟩ := h.exists_linearIndependent p hp
    exact ⟨m, hm⟩
  · obtain ⟨m', hm', hl⟩ := h.exists_linearIndependent p hp.1
    obtain rfl : m = m' := (B.isLagrangian s).1.isEmbedding.injective (hm.trans hm'.symm)
    exact hl

end General

/-- **Boundary links.**  In a thickened surface, bands along the link of `SkeinCount.IsBoundaryLink`
in the direction of its framing are the boundary of the curve. -/
theorem isBoundaryBand_of_isBoundaryLink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {R : Set ℂ}
    {B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R)} {u : NodalMap E X} {s : ℝ}
    {D : Homfly.ClosedLink R}
    (h : SkeinCount.IsBoundaryLink (B.map s) (B.vectorField s) u.toFun D)
    {b : Fin D.1.2.1 → ℝ × ℝ → SkeinCount.thickening R} (hb : Skein.IsBandFamily (𝓡 3) b)
    (hD : ∀ k t, (b k (t, 0) : EuclideanSpace ℝ (Fin 3)) = (D.1.2.2.2 k).1 t ∧
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b k) (t, 0) (0, 1)) =
        (D.1.2.2.2 k).2 t) : u.IsBoundaryBand B.toBraneFamily s b := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  refine ⟨hb, γ, fun k => ⟨(h1 k).1, fun θ => ⟨(h1 k).2 θ, h2 k θ⟩⟩, h3, fun k θ => ?_⟩
  obtain ⟨m, hm, hm1, hm2⟩ := h4 k θ
  obtain rfl : b k (θ, 0) = m := Subtype.ext ((hD k θ).1.trans hm1)
  refine ⟨hm, 1, 0, one_pos, ((hD k θ).2.trans hm2).trans ?_⟩
  rw [one_smul, zero_smul, add_zero]

/-- The class of a disc is the push-forward of the class of the unit disc of the plane. -/
theorem hasClass_planeDisc_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {s : ℝ} {f : ℂ → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (h : MapsTo f (sphere 0 1) (range (B.map s)))
    {A : B.RelativeClass} : (planeDisc f hf).HasClass B s A ↔
      A = JHolomorphic.discClass (track B.map) fun z => (f z, s) := by
  have hb : MapsTo (planeDisc f hf).toFun ((𝓡∂ 2).boundary Surface) (range (B.map s)) :=
    fun p hp => h (mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp))
  have h0 : (planeDisc f hf).HasClass B s
      (JHolomorphic.discClass (track B.map) fun z => (f z, s)) := by
    refine ⟨Disc.fundamentalClass, hb, Disc.fundamentalClass_restrict, ?_⟩
    refine (map_discClass' _ hb Disc.retract.continuous.continuousOn
      Disc.mapsTo_retract_sphere).trans (SkeinCount.discClass_congr
        (hf.continuous.prodMk continuous_const).continuousOn (fun z hz => h hz) fun z hz => ?_).symm
    exact congrArg (fun w => (f w, s)) (congrArg val (Disc.retract_val ⟨z, hz⟩)).symm
  exact ⟨fun hA => (existsUnique_hasClass hb).unique hA h0, fun hA => hA ▸ h0⟩

/-- The disc `z ↦ (zⁿ, 0, 0)`. -/
noncomputable def powerDisc (n : ℕ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  planeDisc (fun z => ![z ^ n, 0, 0]) (contDiff_power n).contMDiff

/-- **The boundary of a disc on the cylinder.**  The first homology of the cylinder is `ℤ`,
generated by the unit circle, and the class of the disc `z ↦ (zⁿ, 0, 0)` has `n` times this circle
for boundary. -/
theorem exists_boundaryClass_powerDisc :
    ∃ ψ : Cylinder.standing.BoundaryGroup ≃ₗ[ℤ] ℤ,
      (∀ c : C(Circle, track Cylinder.standing.map),
        (∀ w, (c w : (Fin 3 → ℂ) × ℝ) = (![(w : ℂ), 0, 0], 0)) →
          ψ (cycleClass ℤ (singularChainComplexB ℤ (track Cylinder.standing.map)) 1
            ((singularChainLinearEquivFinsupp ℤ _ 1).symm (loopChain c))) = 1) ∧
      ∀ n A, (powerDisc n).HasClass Cylinder.standing 0 A →
        ψ (Cylinder.standing.boundaryClass A) = n := by
  obtain ⟨ψ, hψ⟩ := exists_boundaryGroup_cylinder_equiv contDiff_const (fun _ => one_pos)
  have hL : ∀ n : ℕ, MapsTo (fun z : ℂ => (![z ^ n, 0, 0] : Fin 3 → ℂ)) (sphere 0 1)
      (range (Cylinder.standing.map 0)) := fun n z hz =>
    (Cylinder.range_cylinderMap one_pos).symm.subset
      ⟨by simp [mem_sphere_zero_iff_norm.1 hz], rfl, rfl⟩
  have key : ∀ n A, (powerDisc n).HasClass Cylinder.standing 0 A →
      ψ (Cylinder.standing.boundaryClass A) = n := fun n A hA => by
    obtain rfl := (hasClass_planeDisc_iff (contDiff_power n).contMDiff (hL n)).1 hA
    have := SkeinCount.turn_boundary_discClass (L := track Cylinder.standing.map)
      (u := fun z => (![z ^ n, 0, 0], 0)) (n := n)
      ((contDiff_power n).continuous.prodMk continuous_const).continuousOn (hL n)
      (direction.comp (restrictPair Cylinder.firstCoord
        (Cylinder.mapsTo_firstCoord (fun _ => 1) fun _ => one_pos))) fun z hz => by
          have h1 : ‖z ^ n‖ = 1 := by rw [norm_pow, mem_sphere_zero_iff_norm.1 hz, one_pow]
          refine (coe_direction _).trans ?_
          show z ^ n / (‖z ^ n‖ : ℂ) = z ^ (n : ℤ)
          rw [h1, Complex.ofReal_one, div_one, zpow_natCast]
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' ((hψ _).symm.trans this)
  refine ⟨ψ, fun c hc => ?_, key⟩
  have hA := (hasClass_planeDisc_iff (B := Cylinder.standing) (contDiff_power 1).contMDiff
    (hL 1)).2 rfl
  obtain ⟨c', hc', he⟩ := exists_boundary_eq_loopChain (f := fun z => (![z ^ 1, 0, 0], 0))
    (hasClass_iff_hasClass.1 hA)
  obtain rfl : c' = c := ContinuousMap.ext fun w => Subtype.ext <| (hc' w).trans <|
    (congrArg (fun z : ℂ => ((![z, 0, 0] : Fin 3 → ℂ), (0 : ℝ))) (pow_one _)).trans (hc w).symm
  exact (congrArg ψ he.symm).trans ((key 1 _ hA).trans Nat.cast_one)

end SkeinsOnBranes.CurveSanity

namespace Supplements.SkeinCountCurve

open Set Metric SkeinsOnBranes SkeinsOnBranes.CurveSanity FurtherNotions.SkeinCountTests
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

/-- **The flat brane** is `ℝ³` in `ℂ³`, with the standard form and complex structure, the field
`∂/∂x₃` and the chain `{y₁ = y₂ = 0}`.  Some curve is transverse to it. -/
theorem exists_isTransverse_flat :
    (∀ x (v w : Fin 3 → ℂ), Flat.symplectic.toFun x ![v, w] =
      ∑ k, ((v k).re * (w k).im - (w k).re * (v k).im)) ∧
    (∀ x (v : Fin 3 → ℂ), Flat.complexStructure x v = Complex.I • v) ∧
    (∀ s x k, Flat.brane.map s x k = x k) ∧
    (∀ s x, Flat.brane.vectorField s x = EuclideanSpace.single 2 1) ∧
    (∀ s, range (Flat.brane.chainMap s) = {z | (z 0).im = 0 ∧ (z 1).im = 0}) ∧
    ∃ u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ), u.IsTransverse Flat.brane.toBraneFamily 0 := by
  refine ⟨fun x v w => Flat.form_apply v w, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun s => ?_, Disc.curve, Disc.isTransverse⟩
  ext z
  exact (exists_congr fun _ => eq_comm).trans (exists_chainMap_iff.trans Prod.ext_iff)

/-- **Linking with `ℝ³` in coordinates.**  The points of the interior with `y₁ = y₂ = 0` count with
the sign of `-y₃` times the sign of the Jacobian of `(y₁, y₂)`, if the form of the first two
coordinates is not zero along the boundary. -/
theorem linkingNumber_flat {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)}
    (hu : u.IsTransverse Flat.brane.toBraneFamily 0)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.partialDeriv p 1 0).re * (u.partialDeriv p 0 0).im +
      (u.partialDeriv p 1 1).re * (u.partialDeriv p 0 1).im ≠ 0)
    (j : ConnectedComponents (EuclideanSpace ℝ (Fin 3))) : u.linkingNumber Flat.brane 0 j =
      ∑ᶠ p ∈ {p ∈ (𝓡∂ 2).interior u.carrier | (u.toFun p 0).im = 0 ∧ (u.toFun p 1).im = 0},
        -(SignType.sign ((u.toFun p 2).im *
          ((u.partialDeriv p 1 0).im * (u.partialDeriv p 0 1).im -
            (u.partialDeriv p 0 0).im * (u.partialDeriv p 1 1).im)) : ℤ) := by
  rw [(SkeinCount.leavesChain_flat hu hb).linkingNumber_eq_single j, Finsupp.single_eq_same,
    SkeinCount.chainNumber_flat hu]

/-- **Linking with `ℝ³` by a shift.**  Shift the curve near its boundary, in a collar `K`, along
`i ν`, where `ν` is tangent to `ℝ³` and independent of the boundary and of `∂/∂x₃`.  The number of
intersections of the shifted curve with the chain is the linking number. -/
theorem exists_collar_flat {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)}
    (hu : u.IsTransverse Flat.brane.toBraneFamily 0)
    (hol : u.IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _)) :
    ∃ K ∈ nhdsSet ((𝓡∂ 2).boundary u.carrier), ∀ Φ : ℝ × u.carrier → Fin 3 → ℂ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ → (∀ p, Φ (0, p) = u.toFun p) →
      (∀ t, ∀ p ∉ K, Φ (t, p) = u.toFun p) →
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ ν : Fin 3 → ℝ,
        LinearIndependent ℝ ![u.partialDeriv p 1, ![0, 0, 1], fun k => (ν k : ℂ)] ∧
          deriv (fun t => Φ (t, p)) 0 = fun k => Complex.I * ν k) →
      ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ j, u.linkingNumber Flat.brane 0 j =
        Manifold.intersectionNumber u.orientation Flat.chainOrientation Flat.ambient
          (fun p => Φ (t, p)) Flat.chainMap := by
  classical
  obtain ⟨K, hK, h⟩ := exists_collar_linkingNumber (B := Flat.brane) (s := 0)
    (fun _ => mt (PiLp.single_eq_zero_iff 2 (2 : Fin 3)).1 (one_ne_zero (α := ℝ))) Flat.isTamed
    ⟨Flat.isTamed, Flat.startsAlongRays⟩ hu hol
  refine ⟨K, hK, fun Φ hΦ h0 hΦK hν => (h Φ hΦ h0 hΦK fun p hp => ?_).mono fun t ht j => ?_⟩
  · obtain ⟨m, hm⟩ := hu.1 hp
    obtain ⟨ν, hν1, hν2⟩ := hν p hp
    have hr (v : EuclideanSpace ℝ (Fin 3)) : (show Fin 3 → ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) m v) = fun k => (v k : ℂ) := by
      show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m v = _
      rw [mfderiv_eq_fderiv, Flat.real.fderiv]
      exact funext (Flat.real_apply v)
    refine ⟨m, WithLp.toLp 2 ν, hm, ?_, ?_⟩
    · rw [mfderiv_field_flat, hr]
      exact hν1
    · refine Eq.trans ?_ (hν2.trans (congrArg Flat.mulI (hr (WithLp.toLp 2 ν))).symm)
      exact DFunLike.congr_fun (mfderiv_eq_fderiv (f := fun t => Φ (t, p))) (1 : ℝ)
  · have h1 := (Finsupp.singleAddHom (M := ℤ) j).map_finsum_of_injective
      (Finsupp.single_injective j) fun q : u.carrier × Flat.Chain => Manifold.intersectionSign
        u.orientation Flat.chainOrientation Flat.ambient (fun p => Φ (t, p)) Flat.chainMap q.1 q.2
    rw [← ht, ← Finsupp.single_eq_same (a := j) (b := Manifold.intersectionNumber _ _ _ _ _)]
    refine DFunLike.congr_fun (Eq.trans (finsum_congr fun q => ?_) h1.symm) j
    rw [Subsingleton.elim (Flat.brane.chainComponent q.2) j]
    exact congrArg (Finsupp.single j) (one_mul _)

/-- **The linking number of a disc.**  The disc `z ↦ (x - i a y, y + i a x, i b)`, with `a` and `b`
functions of `|z|²`, meets the chain at its centre, with the sign of `-b(0)`. -/
theorem linkingNumber_spunDisc {a b : ℝ → ℝ} {ha : ContDiff ℝ ∞ a} {hb : ContDiff ℝ ∞ b}
    (h : (spunDisc a b ha hb 0).IsTransverse Flat.brane.toBraneFamily 0)
    (j : ConnectedComponents (EuclideanSpace ℝ (Fin 3))) :
    (spunDisc a b ha hb 0).linkingNumber Flat.brane 0 j = -SignType.sign (b 0) := by
  obtain ⟨-, h1, -, h1', hb0, ha0⟩ := (isTransverse_spunDisc_iff a b ha hb 0).1 h
  let u := spunDisc a b ha hb 0
  let p₀ : u.carrier := Disc.middle
  have hf (p : u.carrier) (k : Fin 3) : u.toFun p k = spun a b (val p) k :=
    congrArg (spun a b (val p)) (add_zero k)
  have hs : {p ∈ (𝓡∂ 2).interior u.carrier | (u.toFun p 0).im = 0 ∧ (u.toFun p 1).im = 0} =
      {p₀} := by
    ext p
    constructor
    · rintro ⟨hp, h0, h1⟩
      have ha1 := ha0 (Complex.normSq (val p)) ⟨Complex.normSq_nonneg _, by
        rw [Complex.normSq_eq_norm_sq]
        exact (sq_lt_one_iff₀ (norm_nonneg _)).2 (lt_of_le_of_ne (norm_val_le p) fun hn =>
          Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hp ((mem_boundary_iff p).2 hn))⟩
      have h2 : (val p).im = 0 := by
        simpa [spun, ha1] using (congrArg Complex.im (hf p 0)).symm.trans h0
      have h3 : (val p).re = 0 := by
        simpa [spun, ha1] using (congrArg Complex.im (hf p 1)).symm.trans h1
      exact val_injective ((Complex.ext h3 h2).trans Disc.val_middle.symm)
    · rintro rfl
      refine ⟨Disc.middle_mem_interior, ?_, ?_⟩ <;> rw [hf] <;> simp [spun, p₀, Disc.val_middle]
  have hD (k : Fin 2) (l : Fin 3) : u.partialDeriv p₀ k l = fderiv ℝ (spun a b) 0
      (Disc.scale (Disc.index Disc.middle) 0 * Disc.planeEquiv (EuclideanSpace.single k 1)) l := by
    have := mfderiv_spunMap ha hb 0 Disc.middle (EuclideanSpace.single k 1) l
    rw [Disc.val_middle, add_zero] at this
    exact this
  have hc : Disc.scale (Disc.index Disc.middle) 0 ≠ 0 :=
    Disc.val_middle ▸ Disc.scale_ne_zero Disc.middle
  have hpos : 0 < a 0 ^ 2 * Complex.normSq (Disc.scale (Disc.index Disc.middle) 0) :=
    mul_pos (sq_pos_of_ne_zero (ha0 0 ⟨le_rfl, one_pos⟩)) (Complex.normSq_pos.2 hc)
  refine (linkingNumber_flat h (fun (p : Surface) hp => ?_) j).trans ?_
  · have h2 (k : Fin 3) := congrArg Complex.re (mfderiv_spunMap_along ha hb 0 h1 hp k)
    have h3 (k : Fin 3) := mfderiv_spunMap_into ha hb 0 h1 hp k
    have h4 := Disc.sq_add_sq hp
    have h5 := mul_pos (pow_pos (Disc.stretch_pos p) 2) (neg_pos.2 h1')
    refine (lt_of_lt_of_eq (mul_pos two_pos h5) ((congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (h2 0) (h3 0)) (congrArg₂ (· * ·) (h2 1) (h3 1))).trans ?_).symm).ne'
    simp
    linear_combination -2 * Disc.stretch p ^ 2 * deriv a 1 * h4
  rw [hs, finsum_mem_singleton, ← mul_one (SignType.sign (b 0)), ← sign_pos hpos, ← sign_mul]
  refine congrArg (fun x => -(SignType.sign x : ℤ)) ?_
  rw [hf, hD, hD, hD, hD, Disc.planeEquiv_single_zero, Disc.planeEquiv_single_one,
    fderiv_spun ha hb, fderiv_spun ha hb]
  simp only [spun, p₀, Disc.val_middle, map_zero, Complex.normSq_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.zero_re, Complex.zero_im, mul_one, mul_zero,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- **The disc** of a map of the plane is the closed unit disc with this map. -/
theorem exists_homeomorph_planeDisc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] {f : ℂ → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) :
    (planeDisc f hf).nodes = ∅ ∧ (planeDisc f hf).smoothedEuler = 1 ∧
      ∃ e : (planeDisc f hf).carrier ≃ₜ closedBall (0 : ℂ) 1,
        (∀ p, (planeDisc f hf).toFun p = f (e p)) ∧
          ∀ p, p ∈ (𝓡∂ 2).boundary (planeDisc f hf).carrier ↔ ‖(e p : ℂ)‖ = 1 := by
  refine ⟨rfl, ?_, Homeomorph.refl _, fun _ => rfl, fun p => mem_boundary_iff p⟩
  show AlgebraicTopology.eulerCharacteristic Surface - _ = (1 : ℤ)
  rw [Disc.eulerCharacteristic_surface]
  simp

/-- **The cylinder** `S¹ × ℝ²` in `ℂ³`, and the disc `z ↦ (z, 0, 0)` with its boundary on it. -/
theorem exists_isTransverse_cylinder :
    (∀ s, range (Cylinder.standing.map s) = {z | ‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0}) ∧
      (∃ e : Cylinder.discCurve.carrier ≃ₜ closedBall (0 : ℂ) 1,
        ∀ p, Cylinder.discCurve.toFun p = ![(e p : ℂ), 0, 0]) ∧
      Cylinder.discCurve.IsTransverse Cylinder.standing.toBraneFamily 0 :=
  ⟨fun _ => Cylinder.range_cylinderMap one_pos,
    ⟨Homeomorph.refl _, fun p => Cylinder.firstAxis_apply (val p)⟩, Cylinder.isTransverse⟩

/-- An annulus has Euler characteristic zero. -/
theorem exists_annulus : ∃ u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ), u.nodes = ∅ ∧
    Nonempty (u.carrier ≃ₜ Circle × unitInterval) ∧ u.smoothedEuler = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨Elliptic.annulus 1, rfl,
    ⟨(AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl _)⟩, ?_⟩
  show AlgebraicTopology.eulerCharacteristic Canon.Models.Annulus.Ann - _ = (0 : ℤ)
  rw [SkeinCount.eulerCharacteristic_annulus]
  simp

end Supplements.SkeinCountCurve
