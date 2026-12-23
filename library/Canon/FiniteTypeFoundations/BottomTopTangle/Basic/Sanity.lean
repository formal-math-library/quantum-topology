/-
Tests and examples for bottom-top tangles, their equivalence and homology cubes.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.Lemmas.FiniteTypeFoundations.Topology.DoubleHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Linking
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.PushAside
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Tangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.MatchedCollars
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.TopManifold.OrientationPreserving.Sanity

/-!
# Tests for bottom-top tangles

The cube is a homology cube; the empty tangle, the unknotted bottom tangles with every framing,
the standard arcs of every type, the rows of clasps and the tangles of the identities are
bottom-top tangles; equivalence is an equivalence relation which sees the framing.
-/

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangleSanity

open Set Topology Metric AlgebraicTopology
open scoped unitInterval

/-- **Example.**  The cube is a homology cube. -/
theorem cubeCobordism_isHomologyCube : cubeCobordism.IsHomologyCube :=
  have : ContractibleSpace cubeCobordism.carrier :=
    convex_standardCube.contractibleSpace ⟨0, by simp [standardCube]⟩
  hasHomologyOfPoint_of_contractibleSpace ℤ cubeCobordism.carrier

/-- **Counterexample.**  A cobordism between squares need not be a homology cube: the double of
the solid torus along `F_1` is one. -/
theorem exists_not_isHomologyCube_example : ∃ B : Cobordism 0 0, ¬ B.IsHomologyCube :=
  exists_not_isHomologyCube

/-- **Property.**  A cobordism equivalent to a homology cube is one. -/
theorem isHomologyCube_congr {B B' : Cobordism 0 0} (h : B.Equivalent B') :
    B.IsHomologyCube ↔ B'.IsHomologyCube := by
  obtain ⟨F, -, -⟩ := h
  exact hasHomologyOfPoint_congr ℤ F

/-- **Property.**  A homology cube is path connected, and every class of degree one vanishes. -/
theorem isHomologyCube_properties {B : Cobordism 0 0} (h : B.IsHomologyCube) :
    PathConnectedSpace B.carrier ∧
      Subsingleton (singularHomology ℤ 1 B.carrier) :=
  ⟨h.pathConnectedSpace, ((hasHomologyOfPoint_iff (R := ℤ) B.carrier).1 h).2 1 one_ne_zero⟩

/-- **Example.**  The empty tangle and the unknotted bottom tangles are tangles in a homology
cube. -/
theorem exists_bottomTopTangle :
    (∃ T : BottomTopTangle 0 0, T.toCobordism.IsHomologyCube) ∧
      ∀ _ : ℤ, ∃ T : BottomTopTangle 0 1, T.toCobordism.IsHomologyCube :=
  ⟨⟨emptyTangle, cubeCobordism_isHomologyCube⟩,
    fun n => ⟨twistedBottomTangle n, cubeCobordism_isHomologyCube⟩⟩

/-- **Example.**  The unknotted top component is a tangle of type `(1, 0)` in a homology cube. -/
theorem exists_topTangle : ∃ T : BottomTopTangle 1 0, T.toCobordism.IsHomologyCube :=
  ⟨unknottedTopTangle, cubeCobordism_isHomologyCube⟩

/-- **Example.**  There is a tangle in a homology cube of every type `(g, f)`: the standard
arcs in the cube, several feet on both faces. -/
theorem exists_tangle_every_type (g f : ℕ) :
    ∃ T : BottomTopTangle g f, T.toCobordism.IsHomologyCube :=
  ⟨standardTangle g f, cubeCobordism_isHomologyCube⟩

/-- **Example.**  For every `g` the row of `g` clasps is a tangle of type `(g, g)` in the cube. -/
theorem claspBottomTop_isHomologyCube (g : ℕ) :
    (claspBottomTop g).toCobordism.IsHomologyCube :=
  cubeCobordism_isHomologyCube

/-- **Value.**  In a row of clasps the middle of the `i`-th top component is at height `-3/20` and
that of the `i`-th bottom one at height `3/20`, over the same point: they hook. -/
theorem claspBottomTop_middle (g : ℕ) (i : Fin g) :
    let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ((claspBottomTop g).tube (.inl i) (TubeDomain.of t 0) : ↥standardCube).1 =
        handlePoint i 0 0 (-(3 / 20)) ∧
      ((claspBottomTop g).tube (.inr i) (TubeDomain.of t 0) : ↥standardCube).1 =
        handlePoint i 0 0 (3 / 20) := by
  refine ⟨?_, ?_⟩ <;>
    · change claspTube _ (1 / 2, 0) = _
      simp [claspTube, Clasp.hookParam, Clasp.hookSide_zero, Clasp.hookSize, Clasp.hookHeight,
        Clasp.hookRise, Clasp.faceSign, Clasp.pair, Real.smoothTransition.zero_of_nonpos]
      norm_num

/-- **Example.**  For every `g` the identity of `F_g` is presented by a tangle of type `(g, g)`
in a homology cube. -/
theorem exists_identityTangle (g : ℕ) :
    ∃ T : BottomTopTangle g g, T.toCobordism.IsHomologyCube ∧
      T.Presents (Cobordism.identity g) :=
  (Cobordism.isLagrangian_identity g).exists_presents_isHomologyCube

variable {g f : ℕ}

/-- **Property.**  A top component runs from `pⱼ × 1` to `qⱼ × 1`, a bottom one from
`qⱼ × (-1)` to `pⱼ × (-1)`, with `pⱼ` to the left of `qⱼ`. -/
theorem core_ends (T : BottomTopTangle g f) :
    (∀ j : Fin g,
      T.tube (.inl j) (TubeDomain.of 0 0) = T.param (facePoint true (pairPoint g j false) 0) ∧
      T.tube (.inl j) (TubeDomain.of 1 0) = T.param (facePoint true (pairPoint g j true) 0)) ∧
    (∀ j : Fin f,
      T.tube (.inr j) (TubeDomain.of 0 0) = T.param (facePoint false (pairPoint f j true) 0) ∧
      T.tube (.inr j) (TubeDomain.of 1 0) = T.param (facePoint false (pairPoint f j false) 0)) ∧
    ∀ (n : ℕ) (j : Fin n), pairPoint n j false < pairPoint n j true := by
  refine ⟨fun j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun n j => ?_⟩
  iterate 2
    · simp only [TubeDomain.of]
      rw [T.tube_zero]
      simp [endPoint, ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.isTop]
    · simp only [TubeDomain.of]
      rw [T.tube_one]
      simp [endPoint, ArcIndex.endX, ArcIndex.rightEnd, ArcIndex.isTop]
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [pairPoint, Bool.false_eq_true, ↓reduceIte, sub_lt_sub_iff_right]
  gcongr
  norm_num

/-- **Value.**  For one component the end points are `±1/4` on the middle line of the bottom
face, and the framing points to the viewer at both of them. -/
theorem twistedBottomTangle_ends (n : ℤ) :
    ((twistedBottomTangle n).tube theArc (TubeDomain.of 0 0) : ↥standardCube).1 = !₂[1 / 4, 0, -1] ∧
    ((twistedBottomTangle n).tube theArc (TubeDomain.of 1 0) : ↥standardCube).1 =
      !₂[-(1 / 4), 0, -1] ∧
    ((twistedBottomTangle n).tube theArc (TubeDomain.of 0 1) : ↥standardCube).1 =
      !₂[1 / 4, -(1 / 12), -1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · change bottomArcPoint (twistDisc n _) = _
      simp only [TubeDomain.of, twistDisc_zero, twistDisc_one]
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [bottomArcPoint]

/-- **Property.**  Distinct components are disjoint, and each is embedded. -/
theorem tube_eq_iff (T : BottomTopTangle g f) (a b : ArcIndex g f) (p q : TubeDomain) :
    T.tube a p = T.tube b q ↔ a = b ∧ p = q :=
  ⟨fun h => Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a, p)) (a₂ := (b, q)) h),
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- **Property.**  A cylinder meets the boundary in its two end discs and nowhere else. -/
theorem tube_mem_boundary_iff (T : BottomTopTangle g f) (a : ArcIndex g f) (p : TubeDomain) :
    T.tube a p ∈ TopManifold.manifoldBoundary 3 T.carrier ↔ p.1 = 0 ∨ p.1 = 1 := by
  obtain ⟨t, w⟩ := p
  refine ⟨fun h => or_iff_not_imp_left.2 fun h0 => ?_, ?_⟩
  · by_contra h1
    exact T.tube_notMem a t w h0 h1 h
  · rintro (rfl | rfl)
    · rw [T.tube_zero]
      exact T.range_param.subset (mem_range_self _)
    · rw [T.tube_one]
      exact T.range_param.subset (mem_range_self _)

/-- **Property.**  No component is wild: up to and including its ends it is locally flat, its
neighbourhood in the manifold being an open solid cylinder with the component as axis. -/
theorem tube_locallyFlat (T : BottomTopTangle g f) (a : ArcIndex g f) :
    Topology.IsOpenEmbedding fun q : unitInterval × Metric.ball (0 : ℂ) 2 =>
      T.tube a (q.1, ⟨q.2, Metric.ball_subset_closedBall q.2.2⟩) :=
  T.isOpenEmbedding_margin a

/-- **Property.**  The unit circles of the end discs are the feet of the handles of `F_g`: they
lie at distance `1/12` from the cores in the stretched coordinates. -/
theorem endPoint_foot (j : Fin g) (atEnd : Bool) (θ : ℝ) (q : Space)
    (hq : q = !₂[(endPoint (f := f) (.inl j) atEnd (Circle.exp θ) : Space) 0,
      (endPoint (f := f) (.inl j) atEnd (Circle.exp θ) : Space) 1, 0]) :
    coreDistSq g j q = (1 / 12) ^ 2 := by
  subst hq
  have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hs := abs_le.1 (Real.abs_sin_le_one θ)
  have hc := abs_le.1 (Real.abs_cos_le_one θ)
  have him : ((Circle.exp θ : ℂ)).im = Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hre : ((Circle.exp θ : ℂ)).re = Real.cos θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [endPoint, him, hre]
  set u := if ArcIndex.rightEnd (f := f) (Sum.inl j) atEnd then Real.sin θ else -Real.sin θ
    with hu
  have hu1 : -1 ≤ u ∧ u ≤ 1 := by rw [hu]; split_ifs <;> constructor <;> linarith
  have husq : u ^ 2 = Real.sin θ ^ 2 := by rw [hu]; split_ifs <;> ring
  have hx : ArcIndex.endX (f := f) (Sum.inl j) atEnd +
      ArcIndex.footWidth (Sum.inl j : ArcIndex g f) * u =
        2 * ((j : ℕ) + 1 + ((if atEnd then 1 / 4 else -(1 / 4)) + u / 12)) / ((g : ℝ) + 1) - 1 := by
    simp only [ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd, pairPoint]
    field_simp
    ring_nf
  have hX : |(if atEnd then 1 / 4 else -(1 / 4) : ℝ) + u / 12| ≤ 1 := by
    rw [abs_le]; split_ifs <;> constructor <;> linarith [hu1.1, hu1.2]
  have hmem : |2 * (((j : ℕ) : ℝ) + 1 + ((if atEnd then 1 / 4 else -(1 / 4)) + u / 12)) /
      ((g : ℝ) + 1) - 1| ≤ 1 := abs_handlePoint_zero_le j hX (0 : ℝ) 0
  rw [hx, coe_facePoint _ (abs_le.1 hmem) ⟨by linarith, by linarith⟩]
  simp only [coreDistSq, handleCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((g : ℝ) + 1) / 2 * (2 * ((j : ℕ) + 1 + ((if atEnd then 1 / 4 else -(1 / 4)) + u / 12)) /
    ((g : ℝ) + 1) - 1 + 1) - ((j : ℕ) + 1) = (if atEnd then 1 / 4 else -(1 / 4)) + u / 12 by
      field_simp; ring_nf]
  simp only [Matrix.cons_val, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  cases atEnd <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [abs_of_neg (by linarith [hu1.2])]
    linear_combination (1 / 144 : ℝ) * husq + (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ
  · rw [abs_of_pos (by linarith [hu1.1])]
    linear_combination (1 / 144 : ℝ) * husq + (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ

/-- **Property.**  The orientation of the disc coordinate: `1` points to the viewer, and `i` to
the right at a right point, to the left at a left one. -/
theorem endPoint_frame (a : ArcIndex g f) (atEnd : Bool) :
    (endPoint a atEnd 1 : Space) 1 = -(1 / 12) ∧
    endPoint a atEnd Complex.I = facePoint a.isTop
      (a.endX atEnd + if a.rightEnd atEnd then a.footWidth else -a.footWidth) 0 := by
  refine ⟨?_, ?_⟩
  · rw [endPoint, facePoint_apply_one _ _ (by norm_num)]
    simp
  · rw [endPoint]
    congr 1
    · split_ifs <;> simp
    · simp

/-- **Property.**  Every tangle is equivalent to itself. -/
theorem equivalent_refl (T : BottomTopTangle g f) : T.Equivalent T :=
  have := T.isTopologicalManifold.2.1
  ⟨Homeomorph.refl _, fun _ => rfl, TopManifold.preservesOn_id T.orientation univ, fun _ _ => rfl⟩

/-- **Property.**  Equivalence is transitive. -/
theorem equivalent_trans {T T' T'' : BottomTopTangle g f} (h : T.Equivalent T')
    (h' : T'.Equivalent T'') : T.Equivalent T'' := by
  obtain ⟨F, hp, ho, ht⟩ := h
  obtain ⟨G, hp', ho', ht'⟩ := h'
  have := T.isTopologicalManifold.2.1
  have := T'.isTopologicalManifold.2.1
  have hc := TopManifold.PreservesOn.comp ho ho' isOpen_univ (mapsTo_univ _ _)
  exact ⟨F.trans G, fun q => by simp [hp, hp'], hc,
    fun a p => by simp [ht, ht']⟩

/-- **Property.**  Equivalence is symmetric. -/
theorem equivalent_symm {T T' : BottomTopTangle g f} (h : T.Equivalent T') :
    T'.Equivalent T := by
  obtain ⟨F, hp, ho, ht⟩ := h
  have := T.isTopologicalManifold.2.1
  have := T'.isTopologicalManifold.2.1
  obtain ⟨o, ho'⟩ := TopManifold.exists_orientation_preservesOn F.symm.isOpenEmbedding T.orientation
  have hid : o.PreservesOn T'.orientation id univ :=
    TopManifold.PreservesOn.congr
      (TopManifold.PreservesOn.comp ho' ho isOpen_univ (mapsTo_univ _ _))
      fun x _ => F.apply_symm_apply x
  obtain rfl := TopManifold.preservesOn_id_univ_iff.1 hid
  exact ⟨F.symm, fun q => F.injective (by simp [hp]), ho',
    fun a p => F.injective (by simp [ht])⟩

/-- **Property.**  Equivalent tangles lie in equivalent cobordisms. -/
theorem equivalent_toCobordism {T T' : BottomTopTangle g f} (h : T.Equivalent T') :
    T.toCobordism.Equivalent T'.toCobordism := by
  obtain ⟨F, hp, ho, -⟩ := h
  exact ⟨F, hp, ho⟩

/-- **Property.**  Equivalent tangles have the same linking matrices. -/
theorem isLinkingMatrix_of_equivalent {T T' : BottomTopTangle g f} (h : T.Equivalent T')
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hL : T.IsLinkingMatrix L) :
    T'.IsLinkingMatrix L := by
  obtain ⟨F, hp, -, ht⟩ := h
  let G : C(T.exterior, T'.exterior) :=
    ⟨fun x => ⟨F x.1, fun hx => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp', e⟩ := ha
      exact x.2 (mem_iUnion.2 ⟨a, p, hp', F.injective (by rw [ht, e])⟩)⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have key : ∀ (x : T.exterior) (y : T'.exterior) (γ : Path x x) (γ' : Path y y),
      (∀ s, G (γ s) = γ' s) →
        firstHomologyMap G (T.exteriorClass γ) = T'.exteriorClass γ' := by
    intro x y γ γ' hγ
    have hxy : G x = y := by simpa using hγ 0
    subst hxy
    rw [show γ' = γ.map G.continuous from Path.ext (funext fun s => (hγ s).symm)]
    exact firstHomologyMap_loopClassInt G γ
  have happ : ∀ a e t, G (T.approach a e t) = T'.approach a e t :=
    fun a e t => Subtype.ext (hp _)
  have hl : ∀ a, ∀ s, G (T.longitude a s) = T'.longitude a s := by
    intro a s
    simp only [BottomTopTangle.longitude, Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | exact happ _ _ _ | exact Subtype.ext (ht _ _)
  have hm : ∀ a, ∀ s, G (T.meridian a s) = T'.meridian a s := by
    intro a s
    simp only [BottomTopTangle.meridian, Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | exact happ _ _ _ | exact Subtype.ext (ht _ _)
  intro b
  rw [← key _ _ _ _ (hl b), hL b, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, key _ _ _ _ (hm a)]

/-- **Counterexample.**  Framings are seen: unknotted tangles with two framings are not
equivalent. -/
theorem twistedBottomTangle_equivalent_iff (m n : ℤ) :
    (twistedBottomTangle m).Equivalent (twistedBottomTangle n) ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ equivalent_refl _⟩
  have hm : (twistedBottomTangle m).IsLinkingMatrix (fun _ _ => m) :=
    (twistedBottomTangle_isLinkingMatrix_iff m _).2 rfl
  exact (twistedBottomTangle_isLinkingMatrix_iff n _).1 (isLinkingMatrix_of_equivalent h hm)

/-- **Example.**  Pushing the unknotted component aside gives an equivalent tangle which is not
the same: equivalence is coarser than equality. -/
theorem exists_equivalent_ne : ∃ T T' : BottomTopTangle 0 1, T.Equivalent T' ∧ T ≠ T' := by
  obtain ⟨h, hh, hb⟩ := exists_pushAside
  let T := twistedBottomTangle 0
  let h' : T.carrier ≃ₜ T.carrier := h
  let T' : BottomTopTangle 0 1 :=
    { toCobordism := cubeCobordism
      tube := fun a => (h' : C(T.carrier, T.carrier)).comp (T.tube a)
      isEmbedding_tube := h'.isEmbedding.comp T.isEmbedding_tube
      tube_zero := fun a w => (congrArg h' (T.tube_zero a w)).trans (hb _)
      tube_one := fun a w => (congrArg h' (T.tube_one a w)).trans (hb _)
      tube_notMem := fun a t w h0 h1 hm => by
        obtain ⟨p, hp⟩ := cubeCobordism.range_param.symm.subset hm
        refine T.tube_notMem a t w h0 h1 ?_
        rw [← h'.injective ((hb p).trans hp)]
        exact cubeCobordism.range_param.subset (mem_range_self p) }
  have := cubeCobordism.compactSpace
  have := cubeCobordism.connectedSpace
  refine ⟨T, T', ⟨h', hb, preservesOn_of_param cubeCobordism.isTopologicalManifold
    cubeCobordism.isTopologicalManifold cubeCobordism.preservesBoundaryOrientation
    cubeCobordism.preservesBoundaryOrientation h' hb, fun _ _ => rfl⟩, fun e => ?_⟩
  have hz : HEq (T.tube theArc) (T'.tube theArc) := by rw [e]
  let p₀ : TubeDomain := TubeDomain.of ⟨1 / 2, by norm_num, by norm_num⟩ 0
  let q₀ : ↥standardCube := T.tube theArc p₀
  have e1 : (q₀ : Space) 1 = pushAsidePoint q₀ 1 :=
    (congrArg (fun F : C(TubeDomain, ↥standardCube) => (F p₀ : Space) 1) (eq_of_heq hz)).trans
      (congrArg (fun x : Space => x 1) (hh _))
  have hq : (q₀ : Space) = !₂[0, 0, -(3 / 4)] := by
    show bottomArcPoint (twistDisc 0 p₀) = _
    simp [bottomArcPoint, twistDisc, p₀, TubeDomain.of]
    rw [← div_eq_mul_inv]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  rw [hq] at e1
  simp [pushAsidePoint] at e1
  norm_num at e1

end FiniteTypeFoundations.BottomTopTangleSanity

end
