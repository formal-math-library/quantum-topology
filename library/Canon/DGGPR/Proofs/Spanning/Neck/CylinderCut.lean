/-
The identity cylinder over a sphere with a row of points, cut into two balls with coupons.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Figure
import Canon.DGGPR.Proofs.Spanning.Neck.Decomposition
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.Bordism.SphereLagrangian

/-!
# The identity cylinder over a sphere cut along a sphere

The identity cylinder over the sphere with a row of points is cut along a sphere and filled with
two balls to any gluing, along the empty surface, of a ball with a coupon from the row and a ball
with a coupon to the row.  The balls show the two coupons with radial legs, whatever they are.

## Main results

* `DGGPR.Spanning.exists_isSphereCut_of_isGluing`: the cut to a given gluing.
* `DGGPR.Spanning.isCutThroughUnit_rowSphere`: the cuts through the unit, along one sphere.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR.Spanning

variable (M : CGP.UnitBall.Model) {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (row : List (C × Bool)) (hrow : row ≠ [])

section Piece

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W) {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {j : W.carrier → X}

/-- The points of the image of a graph whose chart is defined in the whole cube. -/
theorem figure_map_fst (hN : openCube ⊆ T.nhd) (h : T.nhd.Nonempty)
    (hj : ∀ p ∈ openCube, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart h p)) :
    (T.figure.map j).1 =
      pushPoint (j ∘ T.chart h) '' {w ∈ T.diagram.figure.1 | w.1 ∈ openCube} := by
  ext z
  constructor
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨_, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff _).1 hz
    exact ⟨w, ⟨hw, hc⟩,
      (map_pushPoint w (hj _ hc) (T.mdifferentiableAt_chart h (hN hc))).symm⟩
  · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
    exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, rfl⟩,
      map_pushPoint w (hj _ hc) (T.mdifferentiableAt_chart h (hN hc))⟩

/-- The coupons of the image of a graph. -/
theorem figure_map_snd (h : T.nhd.Nonempty) :
    (T.figure.map j).2 =
      {z | ∃ w ∈ T.diagram.figure.2, z.2 = w.2 ∧ IsSameCoupon (j ∘ T.chart h ∘ w.1) z.1} :=
  Set.ext fun _ => (T.mem_figure_map_snd_iff j _).trans
    ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨h, hw⟩⟩

end Piece

/-- The cut to a cobordism made of two balls with coupons. -/
theorem exists_isSphereCut_of_maps
    {T : CobordismGraph (S := rowSphere row) (S' := rowSphere row)
      (BordismB.cylinder (rowSphere row).surface)}
    (hT : T.figure = verticalFigure (rowSphere row) (CGP.cylinderPoint (rowSphere row).surface))
    (f : rowObj row ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ rowObj row)
    {N : DecoratedCobordism (rowSphere row) (rowSphere row)}
    {j₁ j₂ : M.W.carrier → N.toBordismB.carrier}
    (hg : BordismB.IsGluing M.W.reverse M.W N.toBordismB j₁ j₂)
    (hfst : N.graph.figure.1 =
      pushPoint (j₁ ∘ ballChart M false) ''
          {w ∈ (legDrawing row hrow false f).figure.1 | w.1 ∈ openCube} ∪
        pushPoint (j₂ ∘ ballChart M true) ''
          {w ∈ (legDrawing row hrow true g).figure.1 | w.1 ∈ openCube})
    (hsnd : N.graph.figure.2 =
      {z | ∃ w ∈ (legDrawing row hrow false f).figure.2,
          z.2 = w.2 ∧ IsSameCoupon (j₁ ∘ ballChart M false ∘ w.1) z.1} ∪
        {z | ∃ w ∈ (legDrawing row hrow true g).figure.2,
          z.2 = w.2 ∧ IsSameCoupon (j₂ ∘ ballChart M true ∘ w.1) z.1})
    (hw : N.weight = 0) :
    ∃ e φ₁ φ₂, DecoratedCobordism.IsSphereCut
      (⟨BordismB.cylinder (rowSphere row).surface, T, 0⟩ :
        DecoratedCobordism (rowSphere row) (rowSphere row)) N e
      φ₁ φ₂ (capFigure row hrow f) (cupFigure row hrow g) ∧
      ∀ p ∈ cutShell, e (φ₁ p) = eCut M false (spaceChart M false p) := by
  -- the glued balls are disjoint
  have hne : ∀ (w : M.W.carrier) (w' : M.W.carrier), j₁ w ≠ j₂ w' := fun w w' h => by
    obtain ⟨y, -, -⟩ := (hg.eq_iff w w').1 h
    exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
  have hout : ∀ w : M.W.carrier,
      w ∉ M.W.reverse.outCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _⟩ =>
    isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2
  have hin : ∀ w : M.W.carrier, w ∉ M.W.inCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _⟩ =>
    isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2
  have hl₁ : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ w := fun w =>
    hg.isLocalDiffeomorphAt_left w (hout w)
  have hl₂ : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ w := fun w =>
    hg.isLocalDiffeomorphAt_right w (hin w)
  have hd₁ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w := fun w =>
    (hl₁ w).mdifferentiableAt (by simp)
  have hd₂ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w := fun w =>
    (hl₂ w).mdifferentiableAt (by simp)
  have hcov : ∀ z, (∃ w, j₁ w = z) ∨ ∃ w, j₂ w = z := fun z =>
    (hg.range_union ▸ mem_univ z : z ∈ range j₁ ∪ range j₂)
  have hi₁ : Function.Injective j₁ := hg.injective_left
  have hi₂ : Function.Injective j₂ := hg.injective_right
  -- the exterior map
  set e : N.toBordismB.carrier → (BordismB.cylinder twoSphere).carrier :=
    Function.extend j₁ (eCut M false) (Function.extend j₂ (eCut M true)
      fun _ => CGP.cylinderPoint twoSphere 0 (planePoint 0))
  have he₁ : e ∘ j₁ = eCut M false := Function.extend_comp hi₁ _ _
  have he₂ : e ∘ j₂ = eCut M true := funext fun w => by
    show Function.extend j₁ _ _ (j₂ w) = _
    rw [Function.extend_apply' _ _ _ fun ⟨w', h⟩ => hne w' w h,
      hi₂.extend_apply]
  set φ₁ : ℝ × ℝ × ℝ → N.toBordismB.carrier := j₁ ∘ spaceChart M false
  set φ₂ : ℝ × ℝ × ℝ → N.toBordismB.carrier := j₂ ∘ spaceChart M true
  set K := φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1
  have hK₁ : ∀ w, j₁ w ∈ K ↔ w ∉ ballShell M := fun w => by
    simp only [K, φ₁, φ₂, image_comp, mem_union, image_spaceBall_one, mem_compl_iff,
      hi₁.mem_set_image]
    refine or_iff_left ?_
    rintro ⟨w', -, h⟩
    exact hne w w' h.symm
  have hK₂ : ∀ w, j₂ w ∈ K ↔ w ∉ ballShell M := fun w => by
    simp only [K, φ₁, φ₂, image_comp, mem_union, image_spaceBall_one, mem_compl_iff,
      hi₂.mem_set_image]
    refine or_iff_right ?_
    rintro ⟨w', -, h⟩
    exact hne w' w h
  have hball : ∀ (out : Bool) (φ : (if false = out then rowObj row else 𝟙_ C) ⟶
      (if true = out then rowObj row else 𝟙_ C)) (w), w ∈ (legDrawing row hrow out φ).figure.2 →
      ∀ q, ballChart M out (w.1 q) ∈ spaceChart M out '' spaceBall 4 := by
    intro out φ w hw q
    rw [image_spaceBall]
    exact (coupon_mem_closedBall M out row hrow φ hw q).2.trans (by norm_num)
  refine ⟨e, φ₁, φ₂, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun p _ => congrFun he₁ _⟩
  · -- closed
    have hc : IsClosed (ballShell M)ᶜ := (isOpen_ballShell M).isClosed_compl
    simp only [φ₁, φ₂, image_comp, image_spaceBall_one]
    exact (hc.isCompact.image hg.continuous_left).isClosed.union
      (hc.isCompact.image hg.continuous_right).isClosed
  · exact hw
  · -- classes
    have : Subsingleton (singularCohomologyB ℝ twoSphere.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact fun a b => iff_of_true ⟨0, this.elim _ _, this.elim _ _⟩ ⟨0, this.elim _ _, this.elim _ _⟩
  · -- incoming collar
    obtain ⟨ε, hε, hc⟩ := hg.exists_inCollar
    refine ⟨min ε (1 / 100), by positivity, fun p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
    rw [← hc p hp1]
    exact ⟨(hK₁ _).not.2 (not_not.2 (outCollar_mem_ballShell (by linarith))),
      (congrFun he₁ _).trans (eCut_outCollar false hp2.le)⟩
  · -- outgoing collar
    obtain ⟨ε, hε, hc⟩ := hg.exists_outCollar
    refine ⟨min ε (1 / 100), by positivity, fun p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
    rw [← hc p hp1]
    exact ⟨(hK₂ _).not.2 (not_not.2 (outCollar_mem_ballShell (by linarith))),
      (congrFun he₂ _).trans (eCut_outCollar true hp2.le)⟩
  · -- local diffeomorphism
    intro z hz
    rcases hcov z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact isLocalDiffeomorphAt_of_comp_right (hl₁ w)
        (he₁ ▸ isLocalDiffeomorphAt_eCut false (not_not.1 fun h => hz ((hK₁ w).2 h)))
    · exact isLocalDiffeomorphAt_of_comp_right (hl₂ w)
        (he₂ ▸ isLocalDiffeomorphAt_eCut true (not_not.1 fun h => hz ((hK₂ w).2 h)))
  · -- positive
    intro z hz
    rcases hcov z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hw' : w ∈ ballShell M := not_not.1 fun h => hz ((hK₁ w).2 h)
      exact (hg.preservesAt_left w (hout w)).of_comp_right (he₁ ▸ preservesAt_eCut false hw')
        ((isLocalDiffeomorphAt_of_comp_right (hl₁ w)
          (he₁ ▸ isLocalDiffeomorphAt_eCut false hw')).mdifferentiableAt (by simp)) (hd₁ w)
    · have hw' : w ∈ ballShell M := not_not.1 fun h => hz ((hK₂ w).2 h)
      exact (hg.preservesAt_right w (hin w)).of_comp_right (he₂ ▸ preservesAt_eCut true hw')
        ((isLocalDiffeomorphAt_of_comp_right (hl₂ w)
          (he₂ ▸ isLocalDiffeomorphAt_eCut true hw')).mdifferentiableAt (by simp)) (hd₂ w)
  · -- onto
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨t, ht, hz⟩ := CGP.exists_eq_cylinderPoint twoSphere z
    rcases lt_or_ge t (4 / 5) with h | h
    · obtain ⟨w, hw, hwt⟩ := image_eCut (M := M) false (CGP.cylinderProj twoSphere z)
        (t := t) (show t ∈ Ico (0 : ℝ) (4 / 5) from ⟨ht.1, h⟩)
      exact ⟨j₁ w, fun hk => (hK₁ w).1 hk hw, (congrFun he₁ w).trans (hwt.trans hz.symm)⟩
    · obtain ⟨w, hw, hwt⟩ := image_eCut (M := M) true (CGP.cylinderProj twoSphere z)
        (t := t) (show t ∈ Ioc (1 / 5 : ℝ) 1 from ⟨by linarith, ht.2⟩)
      exact ⟨j₂ w, fun hk => (hK₂ w).1 hk hw, (congrFun he₂ w).trans (hwt.trans hz.symm)⟩
  · -- the graph
    rw [hT]
    refine Prod.ext ?_ (image_eq_empty.2 (eq_empty_iff_forall_notMem.2 fun z hz => ?_))
    · show _ '' {z ∈ N.graph.figure.1 | z.1 ∈ Kᶜ} = _
      rw [verticalFigure_fst, ← sideInterval_union, ribbonsOver_union]
      rw [show (rowSphere row).marks = range (rowPoint row) from rfl]
      refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (image_eCut_legs M false row hrow f)
        (image_eCut_legs M true row hrow g))
      rw [hfst]
      have key : ∀ (out : Bool) (j : M.W.carrier → N.toBordismB.carrier), e ∘ j = eCut M out →
          (∀ w, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j w) →
          ∀ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, w.1 ∈ openCube →
            ballChart M out w.1 ∈ ballShell M →
            (⟨e (pushPoint (j ∘ ballChart M out) w).1,
              mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) e _
                (pushPoint (j ∘ ballChart M out) w).2.1,
              mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) e _
                (pushPoint (j ∘ ballChart M out) w).2.2.1,
              w.2.2.2⟩ : Σ x, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
              pushPoint (eCut M out ∘ ballChart M out) w := by
        intro out j hej hl w hc hsh
        refine (map_pushPoint (j := e) (φ := j ∘ ballChart M out) w ?_ ?_).trans
          (congrArg (fun h => pushPoint (h ∘ ballChart M out) w) hej)
        · exact (isLocalDiffeomorphAt_of_comp_right (hl _)
            (hej ▸ isLocalDiffeomorphAt_eCut out hsh)).mdifferentiableAt (by simp)
        · exact ((hl _).mdifferentiableAt (by simp)).comp _
            (mdifferentiableAt_ballChart M _ (openCube_subset_coneSlab hc))
      ext z
      constructor
      · rintro ⟨_, ⟨⟨w, ⟨hw, hc⟩, rfl⟩ | ⟨w, ⟨hw, hc⟩, rfl⟩, hk⟩, rfl⟩
        · have hsh := not_not.1 fun h => hk ((hK₁ (ballChart M false w.1)).2 h)
          exact Or.inl ⟨w, ⟨hw, hc, hsh⟩, (key false j₁ he₁ hl₁ w hc hsh).symm⟩
        · have hsh := not_not.1 fun h => hk ((hK₂ (ballChart M true w.1)).2 h)
          exact Or.inr ⟨w, ⟨hw, hc, hsh⟩, (key true j₂ he₂ hl₂ w hc hsh).symm⟩
      · rintro (⟨w, ⟨hw, hc, hsh⟩, rfl⟩ | ⟨w, ⟨hw, hc, hsh⟩, rfl⟩)
        · exact ⟨_, ⟨Or.inl ⟨w, ⟨hw, hc⟩, rfl⟩,
            fun hk => (hK₁ (ballChart M false w.1)).1 hk hsh⟩,
            key false j₁ he₁ hl₁ w hc hsh⟩
        · exact ⟨_, ⟨Or.inr ⟨w, ⟨hw, hc⟩, rfl⟩,
            fun hk => (hK₂ (ballChart M true w.1)).1 hk hsh⟩,
            key true j₂ he₂ hl₂ w hc hsh⟩
    · obtain ⟨hz, hk⟩ := hz
      rw [hsnd] at hz
      have hq : (0, 0) ∈ unitSquare := by norm_num [unitSquare]
      rcases hz with ⟨w, hw, -, ρ, hρ, -⟩ | ⟨w, hw, -, ρ, hρ, -⟩
      · refine hk ⟨_, hq⟩ ?_
        rw [hρ]
        exact (hK₁ _).2
          (not_lt.2 ((coupon_mem_closedBall M false row hrow f hw _).2.trans (by norm_num)))
      · refine hk ⟨_, hq⟩ ?_
        rw [hρ]
        exact (hK₂ _).2
          (not_lt.2 ((coupon_mem_closedBall M true row hrow g hw _).2.trans (by norm_num)))
  · -- the first chart
    refine ⟨fun p => (isLocalDiffeomorph_spaceChart M false p).comp _ _ (hl₁ _),
      hi₁.comp (injective_spaceChart M false), fun p => ?_⟩
    exact (hg.preservesAt_left _ (hout _)).comp (preserves_spaceChart M false p) (hd₁ _)
      ((contMDiff_spaceChart M false).mdifferentiable (by simp) p)
  · -- the second chart
    refine ⟨fun p => (isLocalDiffeomorph_spaceChart M true p).comp _ _ (hl₂ _),
      hi₂.comp (injective_spaceChart M true), fun p => ?_⟩
    exact (hg.preservesAt_right _ (hin _)).comp (preserves_spaceChart M true p) (hd₂ _)
      ((contMDiff_spaceChart M true).mdifferentiable (by simp) p)
  · -- disjoint
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact hne _ _ h.symm
  · -- the first ball
    rw [show φ₁ = j₁ ∘ spaceChart M false from rfl, capFigure,
      image_legFigure M false row hrow f j₁ fun w _ => hd₁ w, image_comp]
    refine Prod.ext ?_ ?_
    · show {z ∈ N.graph.figure.1 | _} = _
      rw [hfst]
      ext z
      constructor
      · rintro ⟨⟨w, ⟨hw, hc⟩, rfl⟩ | ⟨w, ⟨hw, hc⟩, rfl⟩, hk⟩
        · exact ⟨w, ⟨hw, hc, (hi₁.mem_set_image).1 hk⟩, rfl⟩
        · obtain ⟨x, -, hx⟩ := hk
          exact (hne x _ hx).elim
      · rintro ⟨w, ⟨hw, hc, hb⟩, rfl⟩
        exact ⟨Or.inl ⟨w, ⟨hw, hc⟩, rfl⟩, mem_image_of_mem _ hb⟩
    · show {z ∈ N.graph.figure.2 | _} = _
      rw [hsnd]
      ext z
      constructor
      · rintro ⟨h | ⟨w, hw, -, ρ, hρ, -⟩, hk⟩
        · exact h
        · obtain ⟨x, -, hx⟩ := hk ⟨(0, 0), by norm_num [unitSquare]⟩
          rw [hρ] at hx
          exact (hne x _ hx).elim
      · rintro ⟨w, hw, h2, hs⟩
        refine ⟨Or.inl ⟨w, hw, h2, hs⟩, fun q => ?_⟩
        obtain ⟨ρ, hρ, -⟩ := hs
        rw [hρ]
        exact mem_image_of_mem _ (hball false f w hw _)
  · -- the second ball
    rw [show φ₂ = j₂ ∘ spaceChart M true from rfl, cupFigure,
      image_legFigure M true row hrow g j₂ fun w _ => hd₂ w, image_comp]
    refine Prod.ext ?_ ?_
    · show {z ∈ N.graph.figure.1 | _} = _
      rw [hfst]
      ext z
      constructor
      · rintro ⟨⟨w, ⟨hw, hc⟩, rfl⟩ | ⟨w, ⟨hw, hc⟩, rfl⟩, hk⟩
        · obtain ⟨x, -, hx⟩ := hk
          exact (hne _ x hx.symm).elim
        · exact ⟨w, ⟨hw, hc, (hi₂.mem_set_image).1 hk⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hc, hb⟩, rfl⟩
        exact ⟨Or.inr ⟨w, ⟨hw, hc⟩, rfl⟩, mem_image_of_mem _ hb⟩
    · show {z ∈ N.graph.figure.2 | _} = _
      rw [hsnd]
      ext z
      constructor
      · rintro ⟨⟨w, hw, -, ρ, hρ, -⟩ | h, hk⟩
        · obtain ⟨x, -, hx⟩ := hk ⟨(0, 0), by norm_num [unitSquare]⟩
          rw [hρ] at hx
          exact (hne _ x hx.symm).elim
        · exact h
      · rintro ⟨w, hw, h2, hs⟩
        refine ⟨Or.inr ⟨w, hw, h2, hs⟩, fun q => ?_⟩
        obtain ⟨ρ, hρ, -⟩ := hs
        rw [hρ]
        exact mem_image_of_mem _ (hball true g w hw _)
  · -- the collars
    intro w hw
    rw [hsnd] at hw
    have hshell : ∀ (out : Bool) (u : M.W.carrier), ballRho M u ≤ 1 / 4 → ∀ z ∈ closedCutShell,
        spaceChart M out z ≠ u := fun out u hu z hz he => by
      rw [← he, ballRho_spaceChart, div_le_iff₀ (by linarith [hz.1])] at hu
      linarith [hz.1]
    rcases hw with ⟨w₀, hw₀, -, ρ, hρ, -⟩ | ⟨w₀, hw₀, -, ρ, hρ, -⟩ <;>
      rintro q (⟨z, hz, he⟩ | ⟨z, hz, he⟩) <;> rw [hρ] at he
    · exact hshell false _ (coupon_mem_closedBall M false row hrow f hw₀ _).2 z hz (hi₁ he)
    · exact hne _ _ he.symm
    · exact hne _ _ he
    · exact hshell true _ (coupon_mem_closedBall M true row hrow g hw₀ _).2 z hz (hi₂ he)
  · -- the turn
    intro p hp
    exact (congrFun he₁ _).trans ((eCut_spaceChart_turn M hp).trans (congrFun he₂ _).symm)
  · -- two points with one image
    intro p hp q hq h
    rcases hcov p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hcov q with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact Or.inl (congrArg j₁ (eCut_injOn false (not_not.1 fun h' => hp ((hK₁ w).2 h'))
        (not_not.1 fun h' => hq ((hK₁ z).2 h'))
        ((congrFun he₁ w).symm.trans (h.trans (congrFun he₁ z)))))
    · obtain ⟨x, hx, rfl, rfl⟩ := exists_turn_of_eCut_eq M
        (not_not.1 fun h' => hp ((hK₁ w).2 h')) (not_not.1 fun h' => hq ((hK₂ z).2 h'))
        ((congrFun he₁ w).symm.trans (h.trans (congrFun he₂ z)))
      exact Or.inr ⟨x, hx, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨x, hx, rfl, rfl⟩ := exists_turn_of_eCut_eq M
        (not_not.1 fun h' => hq ((hK₁ z).2 h')) (not_not.1 fun h' => hp ((hK₂ w).2 h'))
        ((congrFun he₁ z).symm.trans (h.symm.trans (congrFun he₂ w)))
      exact Or.inr ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl (congrArg j₂ (eCut_injOn true (not_not.1 fun h' => hp ((hK₂ w).2 h'))
        (not_not.1 fun h' => hq ((hK₂ z).2 h'))
        ((congrFun he₂ w).symm.trans (h.trans (congrFun he₂ z)))))

/-- **A gluing of the two balls is cut from the identity cylinder.** -/
theorem exists_isSphereCut_of_isGluing
    {T : CobordismGraph (S := rowSphere row) (S' := rowSphere row)
      (BordismB.cylinder (rowSphere row).surface)}
    (hT : T.figure = verticalFigure (rowSphere row) (CGP.cylinderPoint (rowSphere row).surface))
    (f : rowObj row ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ rowObj row)
    {N : DecoratedCobordism (rowSphere row) (rowSphere row)}
    (hN : (capBall M row hrow f).IsGluing (cupBall M row hrow g) N) :
    ∃ e φ₁ φ₂, DecoratedCobordism.IsSphereCut
      (⟨BordismB.cylinder (rowSphere row).surface, T, 0⟩ :
        DecoratedCobordism (rowSphere row) (rowSphere row)) N e
      φ₁ φ₂ (capFigure row hrow f) (cupFigure row hrow g) ∧
      ∀ p ∈ cutShell, e (φ₁ p) = eCut M false (spaceChart M false p) := by
  obtain ⟨j₁, j₂, hg, -, hf1, hf2, β, -, hw⟩ := hN
  have hout : ∀ w : M.W.carrier, w ∉ M.W.reverse.outCollar '' {p | p.1.1 0 = 0} :=
    fun w ⟨p, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2
  have hin : ∀ w : M.W.carrier, w ∉ M.W.inCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _⟩ =>
    isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2
  have hA : (capGraph M row hrow f).nhd.Nonempty :=
    ⟨(0, 0, 1 / 2), by norm_num [capGraph, coneSlab]⟩
  have hB : (cupGraph M row hrow g).nhd.Nonempty :=
    ⟨(0, 0, 1 / 2), by norm_num [cupGraph, coneSlab]⟩
  refine exists_isSphereCut_of_maps M row hrow hT f g hg ?_ ?_ ?_
  · refine ((sep_eq_self_iff_mem_true.2 fun z _ => ?_).symm.trans hf1).trans ?_
    · rintro ⟨y, -⟩
      exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
    exact congrArg₂ (· ∪ ·)
      (figure_map_fst (capGraph M row hrow f) openCube_subset_coneSlab hA fun p _ =>
        (hg.isLocalDiffeomorphAt_left _ (hout _)).mdifferentiableAt (by simp))
      (figure_map_fst (cupGraph M row hrow g) openCube_subset_coneSlab hB fun p _ =>
        (hg.isLocalDiffeomorphAt_right _ (hin _)).mdifferentiableAt (by simp))
  · exact hf2.trans (congrArg₂ (· ∪ ·) (figure_map_snd (capGraph M row hrow f) hA)
      (figure_map_snd (cupGraph M row hrow g) hB))
  · have : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) := by
      have := isEmpty_singularSimplex
        (X := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) 1
      unfold singularCohomologyB
      infer_instance
    rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton]
    simp [capBall, cupBall]

/-- **The identity cylinder over a sphere with a row of points is cut along one sphere into two
balls with any coupons.** -/
theorem isCutThroughUnit_rowSphere (hP : ∃ a ∈ row, Projective a.1) :
    IsCutThroughUnit (rowSphere row)
      (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
      (fun q => cupFigure row hrow q.2) := by
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes (rowSphere row)
  refine ⟨⟨BordismB.cylinder (rowSphere row).surface, D.graph, 0⟩, fun x hx => ?_,
    fun p => eCut M false (spaceChart M false p),
    ⟨BordismB.cylinderDiffeomorph twoSphere, CGP.isCylinderMap_cylinder twoSphere,
      D.figure_graph, rfl⟩,
    fun q => ?_⟩
  · exact absurd hx (CGP.not_disjoint_connectedComponent_inEnd (Diffeomorph.refl _ _ _)
      (fun y => twoSphere.orientation.preservesAt_id y) x)
  · obtain ⟨N, hN⟩ :=
      DecoratedCobordism.exists_isGluing (capBall M row hrow q.1) (cupBall M row hrow q.2)
    obtain ⟨e, φ₁, φ₂, hcut, hι⟩ :=
      exists_isSphereCut_of_isGluing M row hrow D.figure_graph q.1 q.2 hN
    exact ⟨_, isAdmissible_capBall M row hrow q.1, _, isAdmissible_cupBall M row hrow hP q.2,
      N, e, φ₁, φ₂, hN, hcut, hι⟩

end DGGPR.Spanning

end
