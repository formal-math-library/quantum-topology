/-
Isotopies of stacks of ribbon diagrams over a surface.
-/
import Canon.Lemmas.Checks.SkeinCategory.StackFamily
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.FreeEnds
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Stack

/-!
# Isotopies of stacks over a surface

Over every oriented surface an isotopy of one of two stacked diagrams, in its half of the heights,
is an isotopy of the stack. So the stacks of isomorphic diagrams with a fixed diagram are
isomorphic. Over the square this is `RibbonGraphB.Diagram.IsotopicB.stack_left` for motions of space
and `Export.exists_isDeformationStep_stack_left` for families of diagrams.

## Main statements

* `Checks.SkeinCategory.spaceIsotopic_stack_left`, `Checks.SkeinCategory.spaceIsotopic_stack_right`:
  if motions of space join two diagrams, then they join the stacks of these with a fixed diagram.
* `Checks.SkeinCategory.isomorphic_stack_left`, `Checks.SkeinCategory.isomorphic_stack_right`: the
  stacks of isomorphic diagrams with a fixed diagram are isomorphic.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB FurtherNotions FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A smooth map of `M × ℝ` that fixes the points at the heights in a set has the identity as its
differential there. -/
theorem spaceMapDeriv_eq_self {Θ : M × ℝ → M × ℝ} {x : M × ℝ}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ x)
    {I : Set ℝ} (hI : UniqueDiffWithinAt ℝ I x.2) (hx : x.2 ∈ I)
    (h : ∀ y : M × ℝ, y.2 ∈ I → Θ y = y) (v : ℝ × ℝ × ℝ) : spaceMapDeriv Θ x v = v := by
  have hu : UniqueMDiffWithinAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((univ : Set M) ×ˢ I) x :=
    (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hI)
  have hid : HasMFDerivWithinAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ
      ((univ : Set M) ×ˢ I) x (ContinuousLinearMap.id ℝ _) :=
    (hasMFDerivWithinAt_id _ x).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun y hy => h y hy.2) (h x hx)
  rw [spaceMapDeriv_eq_mfderiv hΘ, hu.eq hΘ.hasMFDerivAt.hasMFDerivWithinAt hid]
  rfl

/-- The retraction of `M × ℝ` that carries the heights in `[0, 1]` to a half of them. -/
def squeezeHomeomorph (M : Type*) [TopologicalSpace M] (b : Bool) : M × ℝ ≃ₜ M × ℝ where
  toFun := surfaceSqueeze b
  invFun x := (x.1, 2 * x.2 - level b)
  left_inv x := Prod.ext rfl (by simp only [surfaceSqueeze]; ring)
  right_inv x := Prod.ext rfl (by simp only [surfaceSqueeze]; ring)
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.add continuous_snd).div_const 2)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_const.mul continuous_snd).sub continuous_const)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}

/-- **An isotopy of a half of a stack.** Let the diagram `H` consist of a diagram `T` in one half of
the heights and of a diagram `O` in the other half, which meet in the points at which `T` ends
there, and let every diagram with the bottom and top of `T` form a diagram with `O` in this way.
An isotopy from `T` to `T'`, in its half, is an isotopy from `H` to the diagram formed by `T'`
and `O`. -/
theorem isotopicB_of_half {A D A' B' A'' B'' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {b : Bool}
    {T T' : SurfaceDiagram U A' B'} {O : SurfaceDiagram U A'' B''} {H H' : SurfaceDiagram U A D}
    (hmeet : (if b then B'' else A'') = if !b then B' else A')
    (hex : ∀ E : SurfaceDiagram U A' B', ∃ X : SurfaceDiagram U A D, X.figure =
      E.figure.mapSpace (surfaceSqueeze b) ⊔ O.figure.mapSpace (surfaceSqueeze (!b)))
    (hH : H.figure =
      T.figure.mapSpace (surfaceSqueeze b) ⊔ O.figure.mapSpace (surfaceSqueeze (!b)))
    (hH' : H'.figure =
      T'.figure.mapSpace (surfaceSqueeze b) ⊔ O.figure.mapSpace (surfaceSqueeze (!b)))
    (h : T.IsotopicB T') : H.IsotopicB H' := by
  obtain ⟨K, hK, h0, ⟨B₀, ⟨e⟩, hB₀, hfix⟩, hmid, hend⟩ := h
  set q := squeezeHomeomorph M b with hq
  have hqs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ q :=
    contMDiff_surfaceSqueeze b
  have hqs' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ q.symm :=
    contMDiff_surfaceHeightMap (φ := fun t => 2 * t - level b)
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  -- the isotopy in the half
  set Ψ : ℝ → M × ℝ → M × ℝ := fun t x => q (K t (q.symm x)) with hΨ
  have hΨs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => Ψ z.1 z.2) :=
    hqs.comp (hK.comp (contMDiff_fst.prodMk (hqs'.comp contMDiff_snd)))
  have hKt : ∀ t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (K t) :=
    fun t => hK.comp (contMDiff_const.prodMk contMDiff_id)
  have hΨt : ∀ t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Ψ t) :=
    fun t => hΨs.comp (contMDiff_const.prodMk contMDiff_id)
  -- it fixes the other half
  have hheight : ∀ t, ∀ x : M × ℝ, x.2 ∉ Ioo (0 : ℝ) 1 → K t x = x := fun t x hx => hfix t x
    fun hx' => hx (by
      have := interior_mono hB₀ hx'
      rw [interior_prod_eq, interior_Icc] at this
      exact this.2)
  obtain ⟨I, hI, hI1, hI2⟩ : ∃ I : Set ℝ, UniqueDiffOn ℝ I ∧
      (∀ s ∈ I, 2 * s - level b ∉ Ioo (0 : ℝ) 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (level (!b) + s) / 2 ∈ I := by
    cases b
    · refine ⟨Ici (1 / 2), uniqueDiffOn_Ici _, fun s hs h => ?_, fun s hs => ?_⟩
      · simp only [level, Bool.false_eq_true, if_false, mem_Ici, mem_Ioo] at hs h
        linarith
      · simp only [level, Bool.not_false, if_true, mem_Ici]
        linarith [hs.1]
    · refine ⟨Iic (1 / 2), uniqueDiffOn_Iic _, fun s hs h => ?_, fun s hs => ?_⟩
      · simp only [level, if_true, mem_Iic, mem_Ioo] at hs h
        linarith
      · simp only [level, Bool.not_true, Bool.false_eq_true, if_false, mem_Iic]
        linarith [hs.2]
  have hfar : ∀ t, ∀ x : M × ℝ, x.2 ∈ I → Ψ t x = x := fun t x hx => by
    show q (K t (q.symm x)) = x
    rw [hheight t _ (hI1 _ hx), q.apply_symm_apply]
  have hO : ∀ y ∈ O.support, (surfaceSqueeze (!b) y).2 ∈ I := fun y hy =>
    hI2 _ (O.snd_mem_Icc_of_mem_support hy)
  have hkept : ∀ t, (O.figure.mapSpace (surfaceSqueeze (!b))).mapSpace (Ψ t) =
      O.figure.mapSpace (surfaceSqueeze (!b)) := fun t => by
    refine Prod.ext ?_ ?_
    · refine (image_congr ?_).trans (image_id _)
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hO _ (O.fst_mem_support_of_mem_figure hz)
      have hd := spaceMapDeriv_eq_self ((hΨt t).mdifferentiableAt (by simp)) (hI _ hz') hz'
        (hfar t)
      exact Prod.ext (hfar t _ hz') (Prod.ext (hd _) (Prod.ext (hd _) rfl))
    · refine (image_congr ?_).trans (image_id _)
      rintro _ ⟨w, hw, rfl⟩
      exact Prod.ext (funext fun x => hfar t _ (hO _ (O.apply_mem_support_of_mem_figure hw x))) rfl
  have hmoved : ∀ t, (T.figure.mapSpace q).mapSpace (Ψ t) =
      (T.figure.mapSpace (K t)).mapSpace q := fun t => by
    rw [T.figure.mapSpace_comp (fun _ _ => (hΨt t).mdifferentiableAt (by simp))
        (fun _ _ => hqs.mdifferentiableAt (by simp)),
      T.figure.mapSpace_comp (fun _ _ => hqs.mdifferentiableAt (by simp))
        (fun _ _ => (hKt t).mdifferentiableAt (by simp))]
    exact congrArg (fun f => T.figure.mapSpace f)
      (funext fun y => congrArg (fun z => q (K t z)) (q.symm_apply_apply y))
  have hfig : ∀ t, ∀ E : SurfaceDiagram U A' B', E.figure = T.figure.mapSpace (K t) →
      ∀ X : SurfaceDiagram U A D, X.figure = E.figure.mapSpace (surfaceSqueeze b) ⊔
        O.figure.mapSpace (surfaceSqueeze (!b)) → X.figure = H.figure.mapSpace (Ψ t) :=
    fun t E hE X hX => by
      rw [hX, hE, hH, SurfaceFigure.mapSpace_sup, hkept]
      exact congrArg (· ⊔ _) (hmoved t).symm
  refine ⟨Ψ, hΨs, fun x => ?_, ⟨q '' B₀, ⟨(q.image B₀).symm.trans e⟩, ?_, fun t x hx => ?_⟩,
    fun t ht => ?_, ?_⟩
  · show q (K 0 (q.symm x)) = x
    rw [h0, q.apply_symm_apply]
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hB₀ hx
    have h2 := level_mem_Icc b
    exact ⟨h1.1, show (level b + x.2) / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [h1.2.1, h2.1], by linarith [h1.2.2, h2.2]⟩⟩
  · rw [← q.image_interior] at hx
    show q (K t (q.symm x)) = x
    rw [hfix t _ fun h => hx ⟨_, h, q.apply_symm_apply x⟩, q.apply_symm_apply]
  · obtain ⟨hinj, E, hE⟩ := hmid t ht
    obtain ⟨X, hX⟩ := hex E
    refine ⟨?_, X, hfig t E hE X hX⟩
    have hsupp : H.support = q '' T.support ∪ surfaceSqueeze (!b) '' O.support := by
      rw [H.support_eq_figure, T.support_eq_figure, O.support_eq_figure,
        show (q : M × ℝ → M × ℝ) = surfaceSqueeze b from rfl, ← SurfaceFigure.points_mapSpace,
        ← SurfaceFigure.points_mapSpace, hH]
      simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
      ac_rfl
    have hq' : ∀ x, Ψ t (q x) = q (K t x) := fun x =>
      congrArg (fun z => q (K t z)) (q.symm_apply_apply x)
    -- a moved point that meets the other half is a point of the common boundary
    have hcross : ∀ x ∈ T.support, ∀ y ∈ O.support, q (K t x) = surfaceSqueeze (!b) y →
        q x = surfaceSqueeze (!b) y := fun x hx y hy hxy => by
      have hKx : K t x ∈ E.support := by
        rw [E.support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← T.support_eq_figure]
        exact mem_image_of_mem _ hx
      obtain ⟨h1, h2, h3⟩ := surfaceSqueeze_cross (E.snd_mem_Icc_of_mem_support hKx)
        (O.snd_mem_Icc_of_mem_support hy) hxy
      obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (if b then B'' else A'').pts, y = (a.1.proj, level b) := by
        rcases O.mem_inside_or_mem_face hy with h | ⟨top, a, ha, rfl⟩
        · exact absurd (h3 ▸ h.2) (level_notMem_openUnit b)
        · obtain rfl : top = b := level_injective h3
          exact ⟨a, ha, rfl⟩
      have hP := T.boundary_mem_support (!b) a (hmeet ▸ ha)
      have hKP : K t x = (a.1.proj, level (!b)) := Prod.ext h1 h2
      have hxP : x = (a.1.proj, level (!b)) := hinj hx hP
        (hKP.trans (hheight t _ (level_notMem_openUnit (!b))).symm)
      rw [← hxy, hxP, hheight t _ (level_notMem_openUnit (!b))]
    rw [hsupp]
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) _ (⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩) h
    · rw [hq', hq'] at h
      rw [hinj hx hx' (q.injective h)]
    · rw [hq', hfar t _ (hO y' hy')] at h
      exact hcross x hx y' hy' h
    · rw [hq', hfar t _ (hO y hy)] at h
      exact (hcross x' hx' y hy h.symm).symm
    · rw [hfar t _ (hO y hy), hfar t _ (hO y' hy')] at h
      exact h
  · obtain ⟨-, E, hE⟩ := hmid 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨X, hX⟩ := hex E
    rw [← hfig 1 E hE X hX, hX, hH']
    simp only [forgetParameters_sup, forgetParameters_mapSpace, hend, hE]

/-! ### Isomorphic diagrams -/

/-- Over the empty surface there is at most one diagram between two boundaries. -/
theorem eq_of_forall_notMem {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hU : ∀ p, p ∉ U)
    (S S' : SurfaceDiagram U A B) : S = S' := by
  have hr : ∀ X : SurfaceDiagram U A B, IsEmpty (Fin X.graph.ribbons) ∧
      IsEmpty (Fin X.graph.coupons) := fun X =>
    ⟨⟨fun r => hU _ (X.strand_fst_mem r (left_mem_Icc.2 zero_le_one))⟩,
      ⟨fun c => hU _ (X.plaque_mem c 0 ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩).1⟩⟩
  have hg : ∀ Γ Γ' : RibbonGraphB, IsEmpty (Fin Γ.ribbons) ∧ IsEmpty (Fin Γ.coupons) →
      IsEmpty (Fin Γ'.ribbons) ∧ IsEmpty (Fin Γ'.coupons) → Γ = Γ' := by
    rintro ⟨n, m, d, a, l, _, _, _⟩ ⟨n', m', d', a', l', _, _, _⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    have h0 : ∀ n, IsEmpty (Fin n) → n = 0 := fun n h =>
      by_contra fun hn => h.false ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain rfl := h0 n h1
    obtain rfl := h0 m h2
    obtain rfl := h0 n' h1'
    obtain rfl := h0 m' h2'
    congr <;> exact Subsingleton.elim _ _
  have h1 := hr S
  have h2 := hg _ _ h1 (hr S')
  obtain ⟨Γ, ⟨r, c⟩, s, f, p⟩ := S
  obtain ⟨Γ', ⟨r', c'⟩, s', f', p'⟩ := S'
  obtain rfl : Γ = Γ' := h2
  obtain ⟨h3, h4⟩ := h1
  obtain rfl : r = r' := Subsingleton.elim _ _
  obtain rfl : c = c' := Subsingleton.elim _ _
  obtain rfl : s = s' := Subsingleton.elim _ _
  obtain rfl : f = f' := Subsingleton.elim _ _
  obtain rfl : p = p' := Subsingleton.elim _ _
  rfl

variable [T2Space M]

/-- Over a Hausdorff surface diagrams with the same ribbons and the same coupons, up to the
parameters of the coupons, are joined by motions of space. -/
theorem spaceIsotopic_of_forgetParameters_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {S S' : SurfaceDiagram U A B} (h : forgetParameters S.figure = forgetParameters S'.figure) :
    S.SpaceIsotopic S' := by
  by_cases hU : ∃ p, p ∈ U
  · obtain ⟨p, hp⟩ := hU
    exact .rel _ _ (SurfaceDiagram.isotopicB_of_forgetParameters_eq h hp)
  · rw [eq_of_forall_notMem (not_exists.1 hU) S S']
    exact .refl _

/-- Over a Hausdorff surface diagrams with the same ribbons and the same coupons, up to the
parameters of the coupons, are isomorphic. -/
theorem isomorphic_of_forgetParameters_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {S S' : SurfaceDiagram U A B} (h : forgetParameters S.figure = forgetParameters S'.figure) :
    S.Isomorphic S' :=
  (spaceIsotopic_of_forgetParameters_eq h).isomorphic

/-- Over a Hausdorff surface diagrams with the same figure are isomorphic. -/
theorem isomorphic_of_figure_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {S S' : SurfaceDiagram U A B} (h : S'.figure = S.figure) : S.Isomorphic S' :=
  isomorphic_of_forgetParameters_eq (congrArg forgetParameters h.symm)

/-- Over a Hausdorff surface motions of space join the stacks of two diagrams. -/
theorem spaceIsotopic_of_isStack {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D} {H H' : SurfaceDiagram U A D}
    (h : F.IsStack G H) (h' : F.IsStack G H') : H.SpaceIsotopic H' :=
  spaceIsotopic_of_forgetParameters_eq
    (congrArg forgetParameters (Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)))

/-- Over a Hausdorff surface the stacks of two diagrams are isomorphic. -/
theorem isomorphic_of_isStack {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D} {H H' : SurfaceDiagram U A D}
    (h : F.IsStack G H) (h' : F.IsStack G H') : H.Isomorphic H' :=
  (spaceIsotopic_of_isStack h h').isomorphic

/-! ### Deformations of one of two stacked diagrams -/

open FurtherNotions.RibbonGraphB.SurfaceDiagram in
/-- Up to motions of space a deformation is a family of diagrams with straight ends. -/
theorem exists_straightFamily_of_isDeformationStep {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {F F' : SurfaceDiagram U A B} (h : F.IsDeformationStep F') :
    ∃ Φ : StraightFamily A B, F.SpaceIsotopic (Φ.diagram 0) ∧
      F'.SpaceIsotopic (Φ.diagram 1) := by
  obtain ⟨F₀, F₁, γ, ν, κ, w, h1, h2, hs, hS, h3, h4, hw, hstill⟩ :=
    SurfaceDeformation.exists_still_free_ends h
  obtain ⟨Φ, hΦ⟩ := exists_straightFamily hs hS hw hstill
  have e0 : F₀ = ofData _ (hS 0) := data_injective h3
  have e1 : F₁ = ofData _ (hS 1) := data_injective h4
  exact ⟨Φ, h1.trans _ _ _ (spaceIsotopic_of_forgetParameters_eq (by rw [hΦ, e0])),
    h2.trans _ _ _ (spaceIsotopic_of_forgetParameters_eq (by rw [hΦ, e1]))⟩

open FurtherNotions.RibbonGraphB.SurfaceDiagram in
omit [T2Space M] in
/-- A diagram at all times, with straight ends. -/
theorem exists_straightFamily_const {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (G : SurfaceDiagram U A B) : ∃ Φ : StraightFamily A B, ∀ t, (Φ.diagram t).figure = G.figure :=
  exists_straightFamily (x := G.colouring) (γ := fun r p => G.strand r p.2)
    (ν := fun r p => G.framing r p.2) (κ := fun c p => G.plaque c p.2)
    ⟨fun r => ⟨((G.strand_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((G.strand_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun r => ⟨((G.framing_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((G.framing_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun c => ⟨((G.plaque_contMDiff c).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((G.plaque_contMDiff c).2.comp contDiff_snd).contDiffOn⟩⟩
    (fun _ => ⟨G, rfl⟩) one_pos fun _ _ _ _ _ _ => ⟨rfl, rfl⟩

omit [T2Space M] in
/-- Two families of diagrams form a deformation of their stacks. -/
theorem exists_isDeformationStep_isStack {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (Φ : StraightFamily A B) (Ψ : StraightFamily B D) : ∃ H H' : SurfaceDiagram U A D,
      H.IsDeformationStep H' ∧ (Φ.diagram 0).IsStack (Ψ.diagram 0) H ∧
        (Φ.diagram 1).IsStack (Ψ.diagram 1) H' := by
  let E : Bool → Bool → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C := fun b top =>
    if b then (if top then D else B) else if top then B else A
  let Θ : ∀ b, StraightFamily (E b false) (E b true) := fun b =>
    match b with
    | false => Φ
    | true => Ψ
  obtain ⟨H, H', h, h0, h1⟩ := exists_isDeformationStep_halves rfl Θ
  exact ⟨H, H', h, ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩, congrArg Prod.fst h1,
    congrArg Prod.snd h1⟩

/-! ### Stacks of isomorphic diagrams -/

omit [T2Space M] in
/-- Let the diagrams `X` with `P T X` be determined by the diagram `T` up to an equivalence relation
`Q`. If this holds for related diagrams `T`, it does for those that are joined by the relation. -/
theorem related_of_eqvGen {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {R : SurfaceDiagram U A B → SurfaceDiagram U A B → Prop}
    {Q : SurfaceDiagram U A' B' → SurfaceDiagram U A' B' → Prop} (hQ : Equivalence Q)
    {P : SurfaceDiagram U A B → SurfaceDiagram U A' B' → Prop} (hex : ∀ T, ∃ X, P T X)
    (hP : ∀ T X X', P T X → P T X' → Q X X')
    (hR : ∀ T T' X X', R T T' → P T X → P T' X' → Q X X') {T T' : SurfaceDiagram U A B}
    (h : Relation.EqvGen R T T') {X X' : SurfaceDiagram U A' B'} (hX : P T X) (hX' : P T' X') :
    Q X X' := by
  induction h generalizing X X' with
  | rel T T' h => exact hR T T' X X' h hX hX'
  | refl T => exact hP T X X' hX hX'
  | symm T T' _ ih => exact hQ.symm (ih hX' hX)
  | trans T T₁ T' _ _ ih ih' =>
    obtain ⟨X₁, hX₁⟩ := hex T₁
    exact hQ.trans (ih hX hX₁) (ih' hX₁ hX')

section Stacks

variable {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F F' : SurfaceDiagram U A B}
  {G G' : SurfaceDiagram U B D} {H H' : SurfaceDiagram U A D}

/-- If motions of space join two lower diagrams, then they join the stacks with one upper diagram. -/
theorem spaceIsotopic_stack_left (h : F.SpaceIsotopic F') (hH : F.IsStack G H)
    (hH' : F'.IsStack G H') : H.SpaceIsotopic H' :=
  related_of_eqvGen (Relation.EqvGen.is_equivalence _) (P := fun F H => F.IsStack G H)
    (fun F => exists_isStack F G) (fun _ _ _ => spaceIsotopic_of_isStack)
    (fun _ _ _ _ h hH hH' => .rel _ _ (isotopicB_of_half (b := false) (O := G) rfl
      (fun E => (exists_isStack E G).imp fun _ hX => Prod.ext hX.1 hX.2) (Prod.ext hH.1 hH.2)
      (Prod.ext hH'.1 hH'.2) h)) h hH hH'

/-- If motions of space join two upper diagrams, then they join the stacks with one lower diagram. -/
theorem spaceIsotopic_stack_right (h : G.SpaceIsotopic G') (hH : F.IsStack G H)
    (hH' : F.IsStack G' H') : H.SpaceIsotopic H' := by
  have key : ∀ {G : SurfaceDiagram U B D} {H : SurfaceDiagram U A D}, F.IsStack G H →
      H.figure = G.figure.mapSpace (surfaceSqueeze true) ⊔
        F.figure.mapSpace (surfaceSqueeze !true) := fun h =>
    (Prod.ext h.1 h.2 : _ = F.figure.mapSpace _ ⊔ _).trans (sup_comm _ _)
  exact related_of_eqvGen (Relation.EqvGen.is_equivalence _) (P := fun G H => F.IsStack G H)
    (fun G => exists_isStack F G) (fun _ _ _ => spaceIsotopic_of_isStack)
    (fun _ _ _ _ h hH hH' => .rel _ _ (isotopicB_of_half (b := true) (O := F) rfl
      (fun E => (exists_isStack F E).imp fun _ hX => key hX) (key hH) (key hH') h)) h hH hH'

/-- The stacks of isomorphic lower diagrams with one upper diagram are isomorphic. -/
theorem isomorphic_stack_left (h : F.Isomorphic F') (hH : F.IsStack G H) (hH' : F'.IsStack G H') :
    H.Isomorphic H' := by
  refine related_of_eqvGen (Relation.EqvGen.is_equivalence _) (P := fun F H => F.IsStack G H)
    (fun F => exists_isStack F G) (fun _ _ _ => isomorphic_of_isStack)
    (fun F F' H H' h hH hH' => ?_) h hH hH'
  rcases h with h | h
  · exact (spaceIsotopic_stack_left (.rel _ _ h) hH hH').isomorphic
  · obtain ⟨Φ, h0, h1⟩ := exists_straightFamily_of_isDeformationStep h
    obtain ⟨Ψ, hΨ⟩ := exists_straightFamily_const G
    obtain ⟨X, X', hX, hX0, hX1⟩ := exists_isDeformationStep_isStack Φ Ψ
    unfold SurfaceDiagram.IsStack at hX0 hX1
    rw [hΨ] at hX0 hX1
    exact (spaceIsotopic_stack_left h0 hH hX0).isomorphic.trans _ _ _
      ((Relation.EqvGen.rel _ _ (.inr hX)).trans _ _ _
        (spaceIsotopic_stack_left h1 hH' hX1).isomorphic.symm)

/-- The stacks of one lower diagram with isomorphic upper diagrams are isomorphic. -/
theorem isomorphic_stack_right (h : G.Isomorphic G') (hH : F.IsStack G H) (hH' : F.IsStack G' H') :
    H.Isomorphic H' := by
  refine related_of_eqvGen (Relation.EqvGen.is_equivalence _) (P := fun G H => F.IsStack G H)
    (fun G => exists_isStack F G) (fun _ _ _ => isomorphic_of_isStack)
    (fun G G' H H' h hH hH' => ?_) h hH hH'
  rcases h with h | h
  · exact (spaceIsotopic_stack_right (.rel _ _ h) hH hH').isomorphic
  · obtain ⟨Ψ, h0, h1⟩ := exists_straightFamily_of_isDeformationStep h
    obtain ⟨Φ, hΦ⟩ := exists_straightFamily_const F
    obtain ⟨X, X', hX, hX0, hX1⟩ := exists_isDeformationStep_isStack Φ Ψ
    unfold SurfaceDiagram.IsStack at hX0 hX1
    rw [hΦ] at hX0 hX1
    exact (spaceIsotopic_stack_right h0 hH hX0).isomorphic.trans _ _ _
      ((Relation.EqvGen.rel _ _ (.inr hX)).trans _ _ _
        (spaceIsotopic_stack_right h1 hH' hX1).isomorphic.symm)

end Stacks

end Checks.SkeinCategory

end
