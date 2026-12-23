import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.Geometry.Manifold.RiemannSurface.Examples
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.ThreePoints
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Glue
import Canon.Lemmas.ComplementaryLemmas.StableCurveOfConnected

open Set Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

/-- The smoothing glues the arc `ζ₁ e^{it}` at the first branch to the reversed arc `ζ₂ e^{-it}` at
the second (an orientable band, not a Möbius band). -/
theorem BoundaryCoordinates.smoothingRel_arc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {n k : ℕ} (c : BoundaryCoordinates X n) (node : Fin k → (Fin n × Circle) × (Fin n × Circle))
    {ε : ℝ} (j : Fin k) (t : ℝ) (ht : |t| ≤ ε) (x y : c.surface)
    (hx : (x : X) = c.boundaryParam (node j).1.1 ((node j).1.2 * Circle.exp t))
    (hy : (y : X) = c.boundaryParam (node j).2.1 ((node j).2.2 * Circle.exp (-t))) :
    c.SmoothingRel node ε x y :=
  ⟨j, t, ht, hx, hy⟩

namespace MarkedBorderedSurface

variable {g h r s : ℕ}

/-- An interior marked point is never on a boundary circle. -/
theorem interiorMark_ne_boundaryParam (S : MarkedBorderedSurface g h r s) (i : Fin s)
    (j : Fin S.holes) (ζ : Circle) : S.interiorMark i ≠ S.coords.boundaryParam j ζ := by
  intro hij
  refine S.interiorMark_not_mem i j ⟨(ζ : ℂ)⁻¹, ?_, hij.symm⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Circle.norm_coe, inv_one]

/-- Degenerate case: boundary marked points need a boundary circle. -/
theorem eq_zero_of_holes_eq_zero (S : MarkedBorderedSurface g h r s) (h0 : S.holes = 0) :
    r = 0 := by
  by_contra hr
  have := (S.boundaryMark ⟨0, Nat.pos_of_ne_zero hr⟩).1.isLt
  omega

/-- Isomorphic surfaces have the same number of nodes. -/
theorem Iso.nodes_eq {S T : MarkedBorderedSurface g h r s} (hST : S.Iso T) :
    S.nodes = T.nodes := by
  obtain ⟨-, -, -, -, τ, -⟩ := hST
  simpa using Fintype.card_congr τ

/-- The number of nodes is an invariant of the point of `N̄_{g,h,r,s}`. -/
theorem nodes_eq_of_mk_eq {S T : {S : MarkedBorderedSurface g h r s // S.IsStable}}
    (hST : (Quot.mk _ S : Moduli g h r s) = Quot.mk _ T) : S.1.nodes = T.1.nodes :=
  congrArg (Quot.lift (fun S => S.1.nodes) fun _ _ => Iso.nodes_eq) hST

/-- A class lies in the smooth locus `N_{g,h,r,s}` iff its representative has no node. -/
theorem mk_mem_smoothLocus_iff (S : {S : MarkedBorderedSurface g h r s // S.IsStable}) :
    (Quot.mk _ S : Moduli g h r s) ∈ smoothLocus g h r s ↔ S.1.nodes = 0 :=
  ⟨fun ⟨_, hT, h0⟩ => (nodes_eq_of_mk_eq hT).symm.trans h0, fun h0 => ⟨S, rfl, h0⟩⟩

/-- Every surface is isomorphic to itself by the identity. -/
theorem iso_refl (S : MarkedBorderedSurface g h r s) : S.Iso S := by
  refine ⟨id, id, Equiv.refl _, fun _ => Homeomorph.refl _, Equiv.refl _, ?_⟩
  intro f
  exact ⟨bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, mdifferentiableOn_id,
    fun _ _ => rfl, fun _ => Or.inl rfl, fun _ => rfl, fun _ => rfl⟩

/-- The smoothing glues the first branch of each node to its second branch. -/
theorem smoothingRel_branches (S : MarkedBorderedSurface g h r s) (k : Fin S.nodes) {ε : ℝ}
    (hε : 0 ≤ ε) (x y : S.coords.surface)
    (hx : (x : S.carrier) = S.coords.boundaryParam (S.node k).1.1 (S.node k).1.2)
    (hy : (y : S.carrier) = S.coords.boundaryParam (S.node k).2.1 (S.node k).2.2) :
    S.coords.SmoothingRel S.node ε x y :=
  ⟨k, 0, by simpa using hε, by simpa using hx, by simpa using hy⟩

/-- Gluing two boundary marked points adds exactly one node. -/
theorem IsSelfGluing.nodes_eq {g' h' r' : ℕ} {S : MarkedBorderedSurface g h r s} {i j : Fin r}
    {U : MarkedBorderedSurface g' h' r' s} (hU : S.IsSelfGluing i j U) :
    U.nodes = S.nodes + 1 := by
  obtain ⟨-, -, -, τ, -⟩ := hU
  have := Fintype.card_congr τ
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at this
  omega

/-- The disc with three boundary marked points is stable. -/
theorem isStableType_disc_three : IsStableType 0 1 3 0 := by norm_num [IsStableType]

/-- The disc with one interior marked point is unstable (it has the rotations). -/
theorem not_isStableType_disc_one_interior : ¬ IsStableType 0 1 0 1 := by
  norm_num [IsStableType]

/-- The disc with one boundary and one interior marked point is stable. -/
theorem isStableType_disc_one_one : IsStableType 0 1 1 1 := by norm_num [IsStableType]

/-- The unmarked annulus is unstable. -/
theorem not_isStableType_annulus : ¬ IsStableType 0 2 0 0 := by norm_num [IsStableType]

/-- In a surface built from discs, each component has only one boundary circle. -/
theorem IsBuiltFromDiscs.eq_of_mem {S : MarkedBorderedSurface g h r s}
    (hS : S.IsBuiltFromDiscs) (i j : Fin S.holes)
    (hj : S.coords.point j ∈ connectedComponent (S.coords.point i)) : j = i := by
  obtain ⟨-, h1, -⟩ := hS (S.coords.point i)
  have : Subsingleton {k // S.coords.point k ∈ connectedComponent (S.coords.point i)} :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact congrArg Subtype.val (Subsingleton.elim
    (α := {k // S.coords.point k ∈ connectedComponent (S.coords.point i)}) ⟨j, hj⟩
    ⟨i, mem_connectedComponent⟩)

/-- A surface built from discs has at least as many discs as interior marked points. -/
theorem IsBuiltFromDiscs.le_holes {S : MarkedBorderedSurface g h r s}
    (hS : S.IsBuiltFromDiscs) : s ≤ S.holes := by
  have hex : ∀ j, ∃ i, S.coords.point i ∈ connectedComponent (S.interiorMark j) := fun j => by
    obtain ⟨-, h1, -⟩ := hS (S.interiorMark j)
    obtain ⟨⟨i, hi⟩, -⟩ := Nat.card_pos_iff.mp (by omega :
      0 < Nat.card {i // S.coords.point i ∈ connectedComponent (S.interiorMark j)})
    exact ⟨i, hi⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j j' hjj
    have hc : connectedComponent (S.interiorMark j) = connectedComponent (S.interiorMark j') := by
      rw [connectedComponent_eq (hf j), connectedComponent_eq (hf j'), hjj]
    obtain ⟨-, -, h2⟩ := hS (S.interiorMark j)
    have : Subsingleton {l // S.interiorMark l ∈ connectedComponent (S.interiorMark j)} :=
      Finite.card_le_one_iff_subsingleton.mp h2
    have hj' : S.interiorMark j' ∈ connectedComponent (S.interiorMark j) := by
      rw [hc]; exact mem_connectedComponent
    exact (congrArg Subtype.val (Subsingleton.elim
      (α := {l // S.interiorMark l ∈ connectedComponent (S.interiorMark j)}) ⟨j', hj'⟩
      ⟨j, mem_connectedComponent⟩)).symm
  simpa using Fintype.card_le_of_injective f hinj

/-- Gluing two boundary marked points of a surface built from discs gives a surface built from
discs (`D_{g,h,r,s}` is compatible with the gluing). -/
theorem IsBuiltFromDiscs.of_isSelfGluing {g' h' r' : ℕ} {S : MarkedBorderedSurface g h r s}
    {i j : Fin r} {U : MarkedBorderedSurface g' h' r' s} (hS : S.IsBuiltFromDiscs)
    (hU : S.IsSelfGluing i j U) : U.IsBuiltFromDiscs := by
  obtain ⟨-, e, σ, -, -, -, -, hcoord, -, -, hint⟩ := hU
  let E : S.carrier ≃ₜ U.carrier :=
    ⟨e.toEquiv, e.mdifferentiable_toFun.continuous, e.mdifferentiable_invFun.continuous⟩
  have hE : ∀ x, E x = e.toEquiv x := fun _ => rfl
  intro y
  obtain ⟨x, rfl⟩ := E.surjective y
  have hcc : E '' connectedComponent x = connectedComponent (E x) := by
    have := E.image_connectedComponentIn (mem_univ x)
    rwa [connectedComponentIn_univ, image_univ_of_surjective E.surjective,
      connectedComponentIn_univ] at this
  have hmem : ∀ a, E a ∈ connectedComponent (E x) ↔ a ∈ connectedComponent x := fun a => by
    rw [← hcc, E.injective.mem_set_image]
  obtain ⟨⟨B, hB, ⟨φ⟩⟩, h1, h2⟩ := hS x
  refine ⟨⟨B, hB, ⟨((Homeomorph.setCongr hcc).symm.trans (E.image _).symm).trans φ⟩⟩, ?_, ?_⟩
  · rw [← h1]
    refine Nat.card_congr (σ.subtypeEquiv fun k => ?_).symm
    rw [← (hcoord k).1, ← hE, hmem]
  · refine le_of_eq_of_le (Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)) h2
    rw [hint k, ← hE, hmem]

/-- In a stable surface built from discs, a disc without interior marked point carries at least
three boundary special points (marks or node branches). -/
theorem IsStable.three_le_of_isBuiltFromDiscs {S : MarkedBorderedSurface g h r s}
    (hst : S.IsStable) (hd : S.IsBuiltFromDiscs) (x : S.carrier)
    (h0 : Nat.card {j // S.interiorMark j ∈ connectedComponent x} = 0) :
    3 ≤ Nat.card {p // S.coords.point (nodalSpecialPoints S.boundaryMark S.node p).1 ∈
      connectedComponent x} := by
  obtain ⟨hg, h1, -⟩ := hd x
  have hg0 : Surface.genus (connectedComponent x) = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hg)
  have := hst x
  simp only [IsStableType, hg0, h1, h0] at this
  omega

open ComplementaryLemmas.BorderedDisc in
/-- The closed disc with three or more marked points on its boundary is a point of `N̄_{0,1,r,0}`.
It has no nodes and it is built from discs. -/
theorem mk_disc_mem {r : ℕ} (m : Fin r → Circle) (hm : Function.Injective m) (hr : 3 ≤ r) :
    (Quot.mk _ ⟨marked m hm, isStable_marked_iff.2 hr⟩ : Moduli 0 1 r 0) ∈
      smoothLocus 0 1 r 0 ∩ discComplex 0 1 r 0 :=
  ⟨⟨_, rfl, rfl⟩, _, rfl, isBuiltFromDiscs_marked (hm := hm)⟩

open ComplementaryLemmas.BorderedDisc in
/-- The closed disc with at most two marked points on its boundary is not stable. -/
theorem not_isStable_disc {r : ℕ} (m : Fin r → Circle) (hm : Function.Injective m) (hr : r ≤ 2) :
    ¬ (marked m hm).IsStable := fun h => by
  have := isStable_marked_iff.1 h
  omega

/-- The type of a stable surface is stable: the numbers `4 g + 2 h + r + 2 s - 4` of the components
add up. -/
theorem isStableType_of_isStable {S : MarkedBorderedSurface g h r s} (hS : S.IsStable) :
    IsStableType g h r s :=
  ComplementaryLemmas.BorderedDisc.isStableType_of_isStable hS

/-- `N̄_{0,1,r,0}` is empty for `r ≤ 2`: there is no stable disc with at most two marked points on
its boundary, with or without nodes. -/
theorem isEmpty_moduli {r : ℕ} (hr : r ≤ 2) : IsEmpty (Moduli 0 1 r 0) :=
  ComplementaryLemmas.BorderedDisc.isEmpty_moduli fun h => by
    rw [IsStableType] at h
    omega

/-- `N̄_{0,1,3,0}` has exactly two points: the closed disc with three marked points on its boundary,
in one cyclic order or in the other. -/
theorem card_moduli_disc_three : Nat.card (Moduli 0 1 3 0) = 2 :=
  ComplementaryLemmas.BorderedDisc.card_moduli

/-- `N̄_{0,1,3,0}` has no surfaces with nodes. -/
theorem smoothLocus_disc_three : smoothLocus 0 1 3 0 = univ :=
  eq_univ_of_forall <| Quot.ind fun S =>
    ⟨S, rfl, (ComplementaryLemmas.BorderedDisc.eq_of_isStable_three S.2).1⟩

end MarkedBorderedSurface

namespace BorderedNodalSurface

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ}

/-- The 0-skeleton lies in the 1-skeleton. -/
theorem AnnulusCuts.skeleton0_subset_skeleton1 {S : BorderedNodalSurface α β}
    (κ : S.AnnulusCuts) : κ.skeleton0 ⊆ κ.skeleton1 := by
  rintro x (⟨p, -, rfl⟩ | hx)
  · exact Or.inl ⟨p, rfl⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    exact Or.inl hc.2

/-- The cut of the annulus of `c` starts at its closed marked point `p`. -/
theorem AnnulusCuts.closedMark_mem_cut {S : BorderedNodalSurface α β} (κ : S.AnnulusCuts)
    (c : Fin β.numClosed) :
    S.coords.boundaryParam (S.closedOut c) (S.closedMark c) ∈ κ.cut c := by
  have hpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) / 2 := fun k => by positivity
  have hlt : ∀ k : ℕ, 1 / ((k : ℝ) + 1) / 2 < 1 := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith
  have hmem : ∀ k : ℕ, (((1 + 1 / ((k : ℝ) + 1) / 2 : ℝ)) : ℂ) ∈ standardAnnulus 1 := fun k => by
    show ‖(((1 + 1 / ((k : ℝ) + 1) / 2 : ℝ)) : ℂ)‖ ∈ Ioo (1 : ℝ) (1 + 1)
    rw [Complex.norm_of_nonneg (by linarith [hpos k])]
    exact ⟨by linarith [hpos k], by linarith [hlt k]⟩
  have hu : Tendsto (fun k : ℕ => (⟨_, hmem k⟩ : standardAnnulus 1)) atTop
      (comap Subtype.val (𝓝 (1 : ℂ))) := by
    rw [tendsto_comap_iff]
    show Tendsto (fun k : ℕ => (((1 + 1 / ((k : ℝ) + 1) / 2 : ℝ)) : ℂ)) atTop (𝓝 1)
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    rw [zero_div] at h0
    have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add h0
    rw [add_zero] at h1
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    rwa [Complex.ofReal_one] at h2
  refine mem_closure_of_tendsto ((κ.tendsto_symm c).comp hu) (Eventually.of_forall fun k => ?_)
  refine ⟨(κ.chart c).toEquiv.symm ⟨_, hmem k⟩, rfl, 1 + 1 / ((k : ℝ) + 1) / 2,
    by linarith [hpos k], ?_⟩
  rw [Equiv.apply_symm_apply]

/-- Gluing along `β` adds one node per open boundary of `β`. -/
theorem IsGluing.nodes_eq {S : BorderedNodalSurface α β} {T : BorderedNodalSurface β γ}
    {U : BorderedNodalSurface α γ} (hU : S.IsGluing T U) :
    U.nodes = S.nodes + T.nodes + β.numOpen := by
  obtain ⟨-, -, τ, -⟩ := hU
  have := Fintype.card_congr τ
  simp only [Fintype.card_fin, Fintype.card_sum] at this
  omega

/-- Gluing keeps every boundary circle of both surfaces. -/
theorem IsGluing.holes_eq {S : BorderedNodalSurface α β} {T : BorderedNodalSurface β γ}
    {U : BorderedNodalSurface α γ} (hU : S.IsGluing T U) : U.holes = S.holes + T.holes := by
  obtain ⟨-, σ, -⟩ := hU
  have := Fintype.card_congr σ
  simp only [Fintype.card_fin, Fintype.card_sum] at this
  omega

/-- Two gluings of the same pair are the same point of `N(α, γ)`. -/
theorem OpenGluing.mk_eq_of_isGluing (G : OpenGluing Λ) {S : BorderedNodalSurface α β}
    {T : BorderedNodalSurface β γ} {U U' : BorderedNodalSurface α γ} (hU : S.IsGluing T U)
    (hU' : S.IsGluing T U') : Moduli.mk U = Moduli.mk U' :=
  (G.glue_mk S T U hU).symm.trans (G.glue_mk S T U' hU')

/-- The identity laws make every identity surface the same point of `N(β, β)`: glued to each
other, each is the identity on the other. -/
theorem OpenGluing.mk_eq_mk_of_isIdentity (G : OpenGluing Λ)
    {T T' : BorderedNodalSurface β β} (hT : T.IsIdentity) (hT' : T'.IsIdentity) :
    Moduli.mk T = Moduli.mk T' :=
  (G.glue_identity_right (Moduli.mk T) T' hT').symm.trans
    (G.glue_identity_left T (Moduli.mk T') hT)

/-- Costello's identity rule with two strands: gluing on the right two node-free discs, the `o`-th
carrying exactly incoming `o` and outgoing `o`, is the identity. -/
theorem OpenGluing.glue_identity_two_strands (G : OpenGluing Λ) {C : ℕ} {s t : Fin 2 → Λ}
    (x : Moduli α (OpenClosedBoundary.mk C 2 s t))
    (T : BorderedNodalSurface (OpenClosedBoundary.mk C 2 s t) (OpenClosedBoundary.mk C 2 s t))
    (h0 : T.nodes = 0)
    (hdisc : ∀ i, Surface.HasGenus (connectedComponent (T.coords.point i)) 0 ∧
      ∀ j, T.coords.point j ∈ connectedComponent (T.coords.point i) → j = i)
    (hin : Function.Bijective fun o => (T.openIn o).1)
    (hout : ∀ o, (T.openOut o).1 = (T.openIn o).1) : G.glue x (Moduli.mk T) = x := by
  refine G.glue_identity_right x T ⟨⟨h0, hdisc⟩, strictMono_id, by rw [range_id, compl_empty],
    hin.2, fun b b' => ?_, hout⟩
  simp only [mem_empty_iff_false, and_false, or_false]
  exact hin.1.eq_iff

/-- If nothing has to be contracted, the composite is glued by nodes. -/
theorem isStableGluing_of_isGluing {S : BorderedNodalSurface α β} {T : BorderedNodalSurface β γ}
    {U : BorderedNodalSurface α γ} (hU : S.IsGluing T U) : ComplementaryLemmas.IsStableGluing S T U :=
  ComplementaryLemmas.GluingStage.isStableGluing_of_isGluing hU

/-- Discs with one incoming and one outgoing point are contracted, so that the composite with an
identity surface is the other surface. -/
theorem isStableGluing_of_isIdentity {S : BorderedNodalSurface α β} {T : BorderedNodalSurface β β}
    (hT : T.IsIdentity) : ComplementaryLemmas.IsStableGluing S T S :=
  ComplementaryLemmas.GluingStage.isStableGluing_of_isIdentity_right hT

/-- Any two surfaces have a composite: the contraction of unstable discs comes to an end, and then
the surface is stable. -/
theorem exists_isStableGluing (S : BorderedNodalSurface α β) (T : BorderedNodalSurface β γ) :
    ∃ U, ComplementaryLemmas.IsStableGluing S T U :=
  ComplementaryLemmas.GluingStage.exists_isStableGluing S T

/-- There are open gluing maps: composites of isomorphic surfaces are isomorphic. -/
theorem OpenGluing.nonempty : Nonempty (OpenGluing Λ) :=
  ⟨ComplementaryLemmas.GluingStage.openGluing Λ⟩

/-- The laws determine the gluing maps. -/
theorem OpenGluing.glue_eq_glue (G G' : OpenGluing Λ) (x : Moduli α β) (y : Moduli β γ) :
    G.glue x y = G'.glue x y := by
  induction x using Quot.ind with | mk S
  induction y using Quot.ind with | mk T
  obtain ⟨U, hU⟩ := exists_isStableGluing S T
  exact (G.glue_stable S T U hU).trans (G'.glue_stable S T U hU).symm

/-- The first law of `OpenGluing` implies the others. -/
theorem OpenGluing.exists_of_glue_stable
    (glue : ∀ {α β γ : OpenClosedBoundary Λ}, Moduli α β → Moduli β γ → Moduli α γ)
    (h : ∀ {α β γ : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β)
      (T : BorderedNodalSurface β γ) (U : BorderedNodalSurface α γ),
      ComplementaryLemmas.IsStableGluing S T U → glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U) :
    ∃ G : OpenGluing Λ, ∀ {α β γ : OpenClosedBoundary Λ} (x : Moduli α β) (y : Moduli β γ),
      G.glue x y = glue x y :=
  ⟨ComplementaryLemmas.GluingStage.ofStable glue h, fun _ _ => rfl⟩

/-- Self-gluing adds exactly one node. -/
theorem IsSelfGluing.nodes_eq {α' β' : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
    {p p' : Fin α.numOpen ⊕ Fin β.numOpen} {U : BorderedNodalSurface α' β'}
    (hU : S.IsSelfGluing p p' U) : U.nodes = S.nodes + 1 := by
  obtain ⟨-, -, -, τ, -⟩ := hU
  have := Fintype.card_congr τ
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at this
  omega

end BorderedNodalSurface

namespace StableCurve

variable {l m n : ℕ}

/-- Composition in `M` adds one node per glued marked point. -/
theorem IsGluing.nodes_eq {C : StableCurve l m} {D : StableCurve m n} {E : StableCurve l n}
    (hE : C.IsGluing D E) : E.nodes = C.nodes + D.nodes + m := by
  obtain ⟨-, τ, -⟩ := hE
  have := Fintype.card_congr τ
  simp only [Fintype.card_fin, Fintype.card_sum] at this
  omega

/-- A genus-0 component of a stable curve carries at least three special points. -/
theorem three_le_card_of_genus_eq_zero (C : StableCurve m n) (x : C.carrier)
    (hx : Surface.genus (connectedComponent x) = 0) :
    3 ≤ Nat.card {p // nodalSpecialPoints C.mark C.node p ∈ connectedComponent x} := by
  have := C.stable x
  rw [hx] at this
  omega

/-- The number of nodes is an invariant of the point of `M(m, n)`. -/
theorem nodes_eq_of_mk_eq {C D : StableCurve m n} (h : (Quot.mk _ C : Moduli m n) = Quot.mk _ D) :
    C.nodes = D.nodes :=
  congrArg (Quot.lift StableCurve.nodes fun _ _ ⟨_, τ, _⟩ => by simpa using Fintype.card_congr τ) h

/-- The degree of the Gromov–Witten operation is the virtual dimension minus `2 d #I`. -/
theorem gromovWittenDegree_eq (d : ℤ) (C : StableCurve m n) :
    C.gromovWittenDegree d = C.virtualDimension d - 2 * d * m := by
  unfold gromovWittenDegree virtualDimension
  ring

/-- The marked points cancel in the virtual dimension, which counts `2 - 2 g` for a component and
`-2` for a node. -/
theorem virtualDimension_eq (d : ℤ) (C : StableCurve m n) :
    C.virtualDimension d = d * ((∑ᶠ K : ConnectedComponents C.carrier,
      (2 - 2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ))) - 2 * C.nodes) := by
  unfold virtualDimension eulerChar
  ring

/-- The Euler characteristic adds up when curves are composed. -/
theorem IsGluing.eulerChar_eq {C : StableCurve l m} {D : StableCurve m n} {E : StableCurve l n}
    (hE : C.IsGluing D E) : E.eulerChar = C.eulerChar + D.eulerChar :=
  ComplementaryLemmas.StableCurveGluing.eulerNumber_of_isGluing hE

/-- The degree of a composite is the sum of the degrees. -/
theorem IsGluing.gromovWittenDegree_eq {C : StableCurve l m} {D : StableCurve m n}
    {E : StableCurve l n} (hE : C.IsGluing D E) (d : ℤ) :
    E.gromovWittenDegree d = C.gromovWittenDegree d + D.gromovWittenDegree d := by
  unfold gromovWittenDegree
  rw [hE.eulerChar_eq]
  ring

/-- The virtual dimension of a composite: each glued marked point takes away `2 d`. -/
theorem IsGluing.virtualDimension_eq {C : StableCurve l m} {D : StableCurve m n}
    {E : StableCurve l n} (hE : C.IsGluing D E) (d : ℤ) :
    E.virtualDimension d = C.virtualDimension d + D.virtualDimension d - 2 * d * m := by
  unfold virtualDimension
  rw [hE.eulerChar_eq]
  ring

/-- A curve of arithmetic genus `g` (the genera of the components and the loops of the dual graph)
has the Euler characteristic `2 - 2 g - m - n` of a smooth surface of genus `g` without the marked
points, however many nodes it has. -/
theorem eulerChar_of_arithmeticGenus (C : StableCurve m n) (g : ℕ)
    (hg : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier)) : C.eulerChar = 2 - 2 * g - m - n := by
  have := C.compactSpace
  have := ComplementaryLemmas.StableCurveGluing.finite_connectedComponents C.carrier
  have := Fintype.ofFinite (ConnectedComponents C.carrier)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hg
  rw [eulerChar, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hg' : ((∑ K : ConnectedComponents C.carrier,
      (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ)) + C.nodes + 1) =
        g + Fintype.card (ConnectedComponents C.carrier) := by
    exact_mod_cast hg
  linarith

/-- The virtual dimension of a curve of arithmetic genus `g` is `d (2 - 2 g)`. -/
theorem virtualDimension_of_arithmeticGenus (C : StableCurve m n) (g : ℕ)
    (hg : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier)) (d : ℤ) :
    C.virtualDimension d = d * (2 - 2 * g) := by
  rw [virtualDimension, C.eulerChar_of_arithmeticGenus g hg]
  ring

/-- The operation of a curve of arithmetic genus `g` with `m` incoming marked points has degree
`d (2 - 2 g - 2 m)`. -/
theorem gromovWittenDegree_of_arithmeticGenus (C : StableCurve m n) (g : ℕ)
    (hg : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier)) (d : ℤ) :
    C.gromovWittenDegree d = d * (2 - 2 * g - 2 * m) := by
  rw [gromovWittenDegree, C.eulerChar_of_arithmeticGenus g hg]
  ring

/-- A nodal curve of arithmetic genus zero with two incoming and two outgoing marked points: two
spheres joined at a point. Its Euler characteristic is `-2`, its virtual dimension `2 d` and its
degree `-2 d`, as for the smooth sphere with four marked points. -/
theorem exists_nodes_ne_zero_and_eulerChar_eq : ∃ C : StableCurve 2 2, C.nodes ≠ 0 ∧
    C.eulerChar = -2 ∧ ∀ d, C.virtualDimension d = 2 * d ∧ C.gromovWittenDegree d = -2 * d := by
  obtain ⟨C, hC⟩ := ComplementaryLemmas.StableCurveGluing.exists_nodes_ne_zero
  have h := (ComplementaryLemmas.StableCurveGluing.ofConnected C).eulerChar_of_arithmeticGenus 0 C.genus_eq
  refine ⟨_, hC, by rw [h]; norm_num, fun d => ⟨?_, ?_⟩⟩
  · rw [virtualDimension, h]; push_cast; ring
  · rw [gromovWittenDegree, h]; push_cast; ring

end StableCurve

/-- The identity biholomorphism. -/
def ModuliSpaceSanity.biholomorphId (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] :
    RiemannSurface.Biholomorph X X :=
  { Equiv.refl X with
    mdifferentiable_toFun := mdifferentiable_id, mdifferentiable_invFun := mdifferentiable_id }

open ModuliSpaceSanity

/-- `chartDeriv` (Mathlib's `mfderiv` at `1`) is the derivative of `e` read in the charts at `x`
and `e x`. -/
theorem RiemannSurface.Biholomorph.chartDeriv_eq_deriv {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] (e : RiemannSurface.Biholomorph X Y) (x : X) :
    e.chartDeriv x = deriv (chartAt ℂ (e.toEquiv x) ∘ e.toEquiv ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) := by
  have he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x := e.mdifferentiable_toFun x
  simp only [RiemannSurface.Biholomorph.chartDeriv, mfderiv, he, writtenInExtChartAt,
    extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    modelWithCornersSelf_partialEquiv, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    CompTriple.comp_eq]
  rfl

/-- The identity has derivative `1` in charts. -/
theorem RiemannSurface.Biholomorph.chartDeriv_biholomorphId (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] (x : X) : (biholomorphId X).chartDeriv x = 1 := by
  rw [RiemannSurface.Biholomorph.chartDeriv_eq_deriv]
  have hev : (chartAt ℂ x ∘ (biholomorphId X).toEquiv ∘ (chartAt ℂ x).symm) =ᶠ[𝓝 (chartAt ℂ x x)]
      id := Filter.eventually_of_mem ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
        fun z hz => (chartAt ℂ x).right_inv hz
  exact hev.deriv_eq.trans (deriv_id _)

namespace DecoratedStableCurve

variable {m n : ℕ}

/-- The identity identifies two decorations of a curve only if they are equal: `M'` records the
tangent directions. -/
theorem isoVia_biholomorphId_iff (C : DecoratedStableCurve m n) (u : Fin m ⊕ Fin n → Circle) :
    IsoVia C { C with markDirection := u } (biholomorphId C.carrier) (Equiv.refl _) ↔
      u = C.markDirection := by
  have hd : ∀ x : C.carrier, (biholomorphId C.carrier).chartDeriv x = 1 :=
    RiemannSurface.Biholomorph.chartDeriv_biholomorphId C.carrier
  constructor
  · rintro ⟨-, h, -⟩
    funext i
    have hi := h i
    rw [hd, norm_one, Complex.ofReal_one, mul_one, mul_one] at hi
    exact Circle.coe_injective hi
  · rintro rfl
    refine ⟨⟨fun _ => Or.inl rfl, fun _ => rfl⟩, fun i => ?_, fun k => ?_⟩ <;> simp [hd]

/-- Every morphism of `M` lifts to `M'`: the forgetful map is onto. -/
theorem forget_surjective : Function.Surjective (forget (m := m) (n := n)) := by
  intro x
  refine Quot.ind (β := fun x => ∃ a, forget a = x) (fun C => ?_) x
  exact ⟨Quot.mk _ (⟨C, fun _ => 1, fun _ => 1⟩ : DecoratedStableCurve m n), rfl⟩

/-- Forgetting the decorations sends a gluing in `M'` to a gluing in `M`. -/
theorem IsGluing.toStableCurve {l : ℕ} {C : DecoratedStableCurve l m}
    {D : DecoratedStableCurve m n} {E : DecoratedStableCurve l n} (hE : C.IsGluing D E) :
    C.toStableCurve.IsGluing D.toStableCurve E.toStableCurve :=
  let ⟨e, τ, h, _⟩ := hE
  ⟨e, τ, h⟩

/-- `forget : M' → M` commutes with composition on every composable pair that has a gluing (the
natural functor `M' → M`). -/
theorem forget_comp_mk {l : ℕ} (G' : DecoratedDeligneMumfordSegalCategory)
    (G : DeligneMumfordSegalCategory) {C : DecoratedStableCurve l m}
    {D : DecoratedStableCurve m n} {E : DecoratedStableCurve l n} (hE : C.IsGluing D E) :
    forget (G'.comp (Quot.mk _ C) (Quot.mk _ D)) =
      G.comp (forget (Quot.mk _ C)) (forget (Quot.mk _ D)) := by
  rw [G'.comp_mk C D E hE]
  exact (G.comp_mk _ _ _ hE.toStableCurve).symm

end DecoratedStableCurve

namespace ModuliSpaceSanity

/-- The object `(0, 0)` of `M_Λ` over `Bool`: no boundary at all (degenerate witness carrier). -/
def noBoundary : OpenClosedBoundary Bool :=
  ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- The empty type charted over `ℂ` (no charts): the carrier of the degenerate witness below. -/
@[instance_reducible] def emptyChartedSpace : ChartedSpace ℂ Empty :=
  ChartedSpace.empty ℂ Empty

attribute [local instance] emptyChartedSpace

/-- The empty type is, vacuously, a Riemann surface (`IsManifold.empty`, discrete so Hausdorff). -/
theorem riemannSurface_empty : RiemannSurface Empty := ⟨⟩

attribute [local instance] riemannSurface_empty

/-- No holes on the empty surface. -/
def emptyBoundaryCoordinates : BoundaryCoordinates Empty 0 where
  point := Fin.elim0
  coord := Fin.elim0
  coord_mem i := i.elim0
  point_mem i := i.elim0
  coord_point i := i.elim0
  closedBall_subset i := i.elim0
  pairwise_disjoint i := i.elim0

def emptyBorderedNodalSurface : BorderedNodalSurface noBoundary noBoundary where
  numClosed_in_eq_zero := rfl
  carrier := Empty
  holes := 0
  coords := emptyBoundaryCoordinates
  nodes := 0
  node := Fin.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := o.elim0
  label p := p.1.elim0
  injective_special := by
    rintro (o | o | ⟨k, -⟩) <;> first | exact o.elim0 | exact k.elim0
  special_not_closed := by
    rintro (o | o | ⟨k, -⟩) <;> first | exact o.elim0 | exact k.elim0
  label_locallyConstant i := i.elim0
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := x.elim
  stable i := i.elim0

/-- Degenerate witness for `AnnulusCuts`: the empty surface has no closed outgoing boundary, so
the cut data is vacuous. It shows the fields are jointly satisfiable and clears nothing else. -/
def emptyAnnulusCuts : emptyBorderedNodalSurface.AnnulusCuts where
  chart c := c.elim0
  tendsto_symm c := c.elim0

/-- The degenerate witness cuts nothing: its 1-skeleton is empty. -/
theorem emptyAnnulusCuts_skeleton1 : emptyAnnulusCuts.skeleton1 = ∅ := by
  ext x
  exact (show Empty from x).elim

end ModuliSpaceSanity

