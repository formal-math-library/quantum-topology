/-
The identity cylinder is a left unit for gluing decorated cobordisms.
-/
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.Checks.DecoratedCobordismCat.ColouredGraph
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit

/-!
# The identity cylinder is a left unit

Near its incoming end the graph of a decorated cobordism consists of the vertical ribbons over the
marked points.  So this part of the collar can be stretched and cut off, and what is cut off is an
identity cylinder: gluing an identity cylinder to the incoming end changes nothing.

## Main results

* `Checks.Cob.refl_gluing`: the left unit law for decorated cobordisms.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CGP QuantumGroup.UnrolledSl2 RibbonGraphB Set Manifold

noncomputable section

namespace Checks.Cob

variable {r : ℕ} [NeZero r] {S T : DecoratedSurface r}

/-- Every decorated cobordism is diffeomorphic to one whose graph is straight in a long part of the
incoming collar. -/
theorem exists_isStraightBelow (M : DecoratedCobordism S T) :
    ∃ M' : DecoratedCobordism S T, M.IsDiffeomorphic M' ∧ ∃ ε, 3 < ε ∧
      (coloured M'.graph).IsStraightBelow M'.toBordismB.inCollar false (colouredSurface S).marks
        ε := by
  obtain ⟨ε₀, hε₀, hS₀⟩ := (coloured M.graph).exists_isStraightBelow_inCollar
  obtain ⟨ψ, hψ, ε, hε, hS⟩ := hS₀.exists_long hε₀ M.toBordismB.isLocalDiffeomorph_inCollar
    M.toBordismB.injective_inCollar fun φ Φ δ hδ hΦ ho hv => by
    refine ⟨ho, ⟨δ, hδ, fun p hp => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩
    · rw [hv]
      exact collarTwist_apply_of_eq M.toBordismB.injective_inCollar (hΦ _ (le_of_lt hp))
    · rw [hv]
      exact collarTwist_of_notMem_range
        (fun h => Set.disjoint_right.1 M.toBordismB.disjoint_range ⟨p, rfl⟩ h) _
  exact ⟨M.map M.toBordismB ψ hψ, M.isDiffeomorphic_map M.toBordismB ψ hψ, ε, hε, hS⟩

omit [NeZero r] in
/-- The vertical ribbons of the two theories are the same. -/
theorem verticalFigure_fst {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    (CGP.verticalFigure S j).1 =
      DGGPR.ribbonsOver (fun q => j q.1 q.2) (colouredSurface S).marks (Ioo (0 : ℝ) 1) := by
  refine Eq.trans ?_ (DGGPR.verticalFigure_fst (S := colouredSurface S) j)
  ext z
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨_, ⟨p, hp, rfl⟩, h⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    exact ⟨p, hp, h⟩

/-- A decorated cobordism whose graph is straight in a long part of the incoming collar is a gluing
of the model identity cylinder and itself. -/
theorem isGluing_identityCylinder {n : ℕ} (D : MarkDiscs S n) (M : DecoratedCobordism S T) {ε : ℝ}
    (hε : 3 < ε) (hS : (coloured M.graph).IsStraightBelow M.toBordismB.inCollar false
      (colouredSurface S).marks ε) : D.identityCylinder.IsGluing M M := by
  set W := M.toBordismB
  set c := W.inCollar
  have hcinj : Function.Injective c := W.injective_inCollar
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hm, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id (zero_lt_one (α := ℝ))
  have hΦ3 : ∀ t, 3 ≤ t → Φ t = t := fun t ht => hΦR t (by linarith)
  have hΦ1 : Φ 0 = 1 := by rw [hΦ0 0 zero_le_one, zero_add]
  have hj := BordismB.isGluing_cylinder_left W D.identityCylinder.toBordismB
    (cylinderDiffeomorph S.surface) (fun _ => rfl) (fun _ => rfl) hβ Φ hm hΦ0 hΦ3
  set jC : D.identityCylinder.toBordismB.carrier → W.carrier :=
    c ∘ fun w => (halfLineMk (β (cylinderDiffeomorph S.surface w).1),
      (cylinderDiffeomorph S.surface w).2)
  set jW : W.carrier → W.carrier := collarTwist c Φ
  have hΦd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt Φ d t := fun t => by
    have hd : HasDerivAt Φ (deriv Φ t) t :=
      (Φ.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt
    have hd' : HasDerivAt Φ.symm (deriv Φ.symm (Φ t)) (Φ t) :=
      (Φ.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    refine ⟨_, (hm.monotone.deriv_nonneg).lt_of_ne fun h0 => ?_, hd⟩
    have h1 := (hd'.comp t hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (Φ.symm_apply_apply s).symm : (id : ℝ → ℝ) =ᶠ[𝓝 t] _)
    rw [← h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  have hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint S.surface t x) = c (halfLineMk (β t), x) := fun t ht x => by
    show c (halfLineMk (β (cylinderDiffeomorph S.surface (cylinderPoint S.surface t x)).1),
      (cylinderDiffeomorph S.surface (cylinderPoint S.surface t x)).2) = _
    rw [cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht]
  have hsuppC : ∀ z, z ∈ D.identityCylinder.graph.support ↔
      CGP.cylinderProj S.surface z ∈ MarkedPoint.pt '' S.marks :=
    D.mem_support_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (MarkDiscs.preserves_refl S) (MarkDiscs.map_refl_image_marks S)
  have hfigC : D.identityCylinder.graph.figure = CGP.verticalFigure S (cylinderPoint S.surface) :=
    D.figure_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (MarkDiscs.preserves_refl S) (MarkDiscs.map_refl_image_marks S)
  obtain ⟨hsupp, hfig, -⟩ := hS.absorb hε W.isLocalDiffeomorph_inCollar hcinj
    (s := Φ) (γ := β) hm hΦd hΦ1 hΦ3
    (fun t _ => ⟨_, hβ.deriv_pos t, (hβ.contDiff.differentiable (by simp) t).hasDerivAt⟩)
    (fun t ht => by simpa [outward] using ⟨hβ.nonneg ht.1, hβ.le_one ht.2⟩)
    (by
      rw [DGGPR.image_Ioo_of_hasDerivAt hβ.strictMono (fun t => ⟨_, hβ.deriv_pos t,
        (hβ.contDiff.differentiable (by simp) t).hasDerivAt⟩) zero_le_one, hβ.apply_zero,
        hβ.apply_one]
      simp [outward, Set.Ioo])
    (jC := jC) (fun t ht x => (hjC t ht x).trans (by simp [DGGPR.collarLine, outward]))
    (fun t ht x => (hj.isLocalDiffeomorphAt_left _ fun h0 => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact DGGPR.DecoratedCobordism.cylinderPoint_ne ht (Or.inr rfl) x y
        ((D.identityCylinder_outEnd y).symm.trans hy.symm)).mdifferentiableAt (by simp))
    (fun u hu x => (hj.isLocalDiffeomorphAt_right _ fun ⟨q, hq, e⟩ => by
      rw [hcinj e] at hq
      exact hu.ne ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hq).symm).mdifferentiableAt
        (by simp))
    hj.range_union D.identityCylinder.graph.support
    (fun z => (hsuppC z).trans (Set.ext_iff.1 (image_pt_colouredSurface S).symm _))
  have hseam : ∀ x, (jC ∘ D.identityCylinder.toBordismB.outEnd) x = c (halfLineMk 1, x) :=
    fun x => by
      show jC (D.identityCylinder.toBordismB.outEnd x) = _
      rw [D.identityCylinder_outEnd, hjC 1 ⟨zero_le_one, le_rfl⟩, hβ.apply_one]
  rw [support_coloured] at hsupp
  rw [figure_coloured_fst] at hfig
  refine ⟨jC, jW, hj, hsupp, ?_, ?_, ?_, ?_⟩
  · -- the ribbons
    rw [hfigC, funext hseam]
    refine hfig.trans (congrArg₂ _ ?_ ?_)
    · exact congrArg (fun A => (DGGPR.BordismFigure.map jC (A, (∅ : Set _))).1)
        (verticalFigure_fst (cylinderPoint S.surface)).symm
    · exact congrArg (fun A => (DGGPR.BordismFigure.map jW (A, (∅ : Set _))).1)
        (figure_coloured_fst M.graph)
  · -- the coupons
    have hsame : ∀ w ∈ M.graph.figure.2, jW ∘ w.1 = w.1 := fun w hw => funext fun q =>
      collarTwist_of_notMem_image hcinj hΦ3 fun ⟨p, hp, e⟩ =>
        Set.disjoint_left.1 (hS.2.2 w (figure_snd_subset M.graph hw)) (mem_range_self q)
          ⟨p, lt_of_le_of_lt hp hε, e⟩
    rw [hfigC]
    show M.graph.figure.2 = _ '' ∅ ∪ _ '' M.graph.figure.2
    rw [image_empty, empty_union]
    refine Eq.symm ((image_congr (g := id) fun w hw => ?_).trans (image_id _))
    exact Prod.ext (hsame w hw) rfl
  · -- the class
    have hΦsm : StrictMono Φ.symm := fun a b hab => hm.lt_iff_lt.1 (by simpa using hab)
    have hΦs1 : Φ.symm 1 = 0 := by rw [← hΦ1, Φ.symm_apply_apply]
    let κ : ℝ → ℝ := fun t => Φ.symm (max 1 t)
    have hκ0 : ∀ t, t ≤ 1 → κ t = 0 := fun t ht => by
      simp only [κ, max_eq_left ht, hΦs1]
    have hκΦ : ∀ t, 0 ≤ t → κ (Φ t) = t := fun t ht => by
      simp only [κ, max_eq_right (hΦ1 ▸ hm.monotone ht), Φ.symm_apply_apply]
    have hκ3 : ∀ t, 3 ≤ t → κ t = t := fun t ht => by
      conv_lhs => rw [← hΦ3 t ht]
      exact hκΦ t (by linarith)
    have hκm : Monotone κ := fun a b hab => hΦsm.monotone (max_le_max le_rfl hab)
    have hκnn : ∀ t, 0 ≤ κ t := fun t => hΦs1 ▸ hΦsm.monotone (le_max_left 1 t)
    let f : unitInterval → ℝ → ℝ := fun τ t => (1 - (τ : ℝ)) * t + (τ : ℝ) * κ t
    have hf0 : ∀ τ t, 0 ≤ t → 0 ≤ f τ t := fun τ t ht =>
      add_nonneg (mul_nonneg (by linarith [τ.2.2]) ht) (mul_nonneg τ.2.1 (hκnn t))
    have hf3 : ∀ τ t, 3 ≤ t → f τ t = t := fun τ t ht => by
      simp only [f, hκ3 t ht]
      ring
    have hflt : ∀ τ t, t < ε → f τ t < ε := fun τ t ht => by
      have h1 : κ t < ε := by
        rcases le_total 3 t with h | h
        · rwa [hκ3 t h]
        · exact (hκm h).trans_lt ((hκ3 3 le_rfl).trans_lt hε)
      simp only [f]
      rcases τ.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 h,
          mul_le_mul_of_nonneg_left ht.le (sub_nonneg.2 τ.2.2)]
    -- moving along the straight part does not change membership in the graph
    have hmove : ∀ g : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ g t) → (∀ t, t < ε → g t < ε) →
        (∀ t, 3 ≤ t → g t = t) →
          ∀ w, collarTwist c g w ∈ M.graph.support ↔ w ∈ M.graph.support := by
      intro g hg0 hglt hg3 w
      rw [← support_coloured]
      by_cases hw : w ∈ c '' {q | halfLineCoord q.1 < ε}
      · obtain ⟨q, hq, rfl⟩ := hw
        rw [collarTwist_apply hcinj, hS.1 _ hq, hS.1 _ ?_]
        show halfLineCoord (halfLineMap g q.1) < ε
        rw [halfLineCoord_map (hg0 _ (halfLineCoord_nonneg _))]
        exact hglt _ hq
      · rw [collarTwist_of_notMem_image hcinj hg3]
        rintro ⟨q, hq, hqw⟩
        exact hw ⟨q, lt_of_le_of_lt hq hε, hqw⟩
    let P : Set ↥(M.graph.support)ᶜ := M.graph.basePoints ∪
      Subtype.val ⁻¹' ((jC ∘ D.identityCylinder.toBordismB.outEnd) '' range S.base)
    have hfc : Continuous (Function.uncurry f) := by
      have h1 : Continuous κ := Φ.symm.continuous.comp (continuous_const.max continuous_id)
      unfold Function.uncurry
      fun_prop
    have hfam := continuous_collarTwist_family W.isOpenEmbedding_inCollar hfc hf3
    let K : C(unitInterval × ↥(M.graph.support)ᶜ, ↥(M.graph.support)ᶜ) :=
      ⟨fun x => ⟨collarTwist c (f x.1) x.2.1, fun h =>
          x.2.2 ((hmove _ (hf0 x.1) (hflt x.1) (hf3 x.1) _).1 h)⟩,
        (hfam.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
          _⟩
    let R : C(↥(M.graph.support)ᶜ, ↥(M.graph.support)ᶜ) := K.comp ⟨fun x => (1, x), by fun_prop⟩
    have hRv : ∀ x, (R x : W.carrier) = collarTwist c κ x.1 := fun x => by
      show collarTwist c (f 1) x.1 = _
      congr 1
      funext t
      simp [f]
    have hfix : ∀ g : ℝ → ℝ, g 0 = 0 → ∀ x ∈ M.graph.basePoints, collarTwist c g x.1 = x.1 := by
      rintro g hg x (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
      · rw [← hy]
        refine collarTwist_apply_of_eq hcinj ?_
        show g (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
        rw [halfLineCoord_mk_of_nonneg le_rfl, hg]
      · rw [← hy]
        exact collarTwist_of_notMem_range
          (fun h => Set.disjoint_right.1 W.disjoint_range ⟨_, rfl⟩ h) _
    have hR : MapsTo R P M.graph.basePoints := by
      rintro x (hx | ⟨_, ⟨i, rfl⟩, hxi⟩)
      · have e : R x = x := Subtype.ext ((hRv x).trans (hfix κ (hκ0 0 zero_le_one) x hx))
        rwa [e]
      · refine Or.inl ⟨S.base i, mem_range_self i, ?_⟩
        rw [hRv, ← hxi, hseam, collarTwist_apply hcinj, halfLineMap_mk _ zero_le_one, hκ0 1 le_rfl]
        rfl
    refine ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 R hR
      M.cohomologyClass, ?_, ?_, ?_⟩
    · obtain ⟨ιi, hιi, hιiv, hιim⟩ := M.restrict_in
      have hjCm : ∀ z : ↥(D.identityCylinder.graph.support)ᶜ, jC z.1 ∈ (M.graph.support)ᶜ := by
        intro z h
        obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint S.surface z.1
        have h1 : jC z.1 = c (halfLineMk (β t), CGP.cylinderProj S.surface z.1) := by
          rw [hz, hjC t ht, cylinderProj_cylinderPoint]
        have h2 : halfLineCoord (halfLineMk (β t)) < ε := by
          rw [halfLineCoord_mk_of_nonneg (hβ.nonneg ht.1)]
          linarith [hβ.le_one ht.2]
        exact z.2 ((hsuppC _).2 ((Set.ext_iff.1 (image_pt_colouredSurface S) _).1
          ((hS.1 (halfLineMk (β t), CGP.cylinderProj S.surface z.1) h2).1
            (h1 ▸ (support_coloured M.graph).ge h))))
      let ι : C(↥(D.identityCylinder.graph.support)ᶜ, ↥(M.graph.support)ᶜ) :=
        ⟨fun z => ⟨jC z.1, hjCm z⟩, (hj.continuous_left.comp continuous_subtype_val).subtype_mk _⟩
      have hι : MapsTo ι D.identityCylinder.graph.basePoints P := by
        rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
        · refine Or.inl (Or.inl ⟨y, hy, ?_⟩)
          show W.inEnd y = jC x.1
          rw [← hyx, D.identityCylinder_inEnd, hjC 0 ⟨le_rfl, zero_le_one⟩, hβ.apply_zero]
          rfl
        · exact Or.inr ⟨y, hy, congrArg jC hyx⟩
      let π := D.projCompl (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (MarkDiscs.preserves_refl S)
        (MarkDiscs.map_refl_image_marks S)
      have hπ : MapsTo π D.identityCylinder.graph.basePoints (Subtype.val ⁻¹' range S.base) :=
        D.mapsTo_projCompl _ _ _ (fun i => ⟨i, rfl⟩)
      have hcomp : R.comp ι = ιi.comp π := by
        ext z
        show (R (ι z) : W.carrier) = (ιi (π z) : W.carrier)
        rw [hRv, hιiv]
        show collarTwist c κ (jC z.1) = W.inEnd (CGP.cylinderProj S.surface z.1)
        obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint S.surface z.1
        rw [hz, hjC t ht, cylinderProj_cylinderPoint, collarTwist_apply hcinj,
          halfLineMap_mk _ (hβ.nonneg ht.1), hκ0 _ (hβ.le_one ht.2)]
        rfl
      refine ⟨ι, hι, fun _ => rfl, ?_⟩
      have hRι : MapsTo (R.comp ι) D.identityCylinder.graph.basePoints M.graph.basePoints :=
        hR.comp hι
      have hiπ : MapsTo (ιi.comp π) D.identityCylinder.graph.basePoints M.graph.basePoints :=
        hιi.comp hπ
      rw [relativeCohomology.map_map ℤ _ 1 R ι hR hι M.cohomologyClass hRι,
        relativeCohomology.map_congr ℤ _ 1 hRι hiπ hcomp]
      exact (relativeCohomology.map_map ℤ _ 1 ιi π hιi hπ M.cohomologyClass hiπ).symm.trans
        (congrArg _ hιim)
    · have hjWm : ∀ w : ↥(M.graph.support)ᶜ, jW w.1 ∈ (M.graph.support)ᶜ := fun w h =>
        w.2 ((hmove Φ (fun t ht => zero_le_one.trans (hΦ1 ▸ hm.monotone ht))
          (fun t ht => hΦ3 ε hε.le ▸ hm ht) hΦ3 w.1).1 h)
      let ι : C(↥(M.graph.support)ᶜ, ↥(M.graph.support)ᶜ) :=
        ⟨fun w => ⟨jW w.1, hjWm w⟩, (hj.continuous_right.comp continuous_subtype_val).subtype_mk _⟩
      have hι : MapsTo ι M.graph.basePoints P := by
        rintro x (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
        · refine Or.inr ⟨y, hy, ?_⟩
          show (jC ∘ D.identityCylinder.toBordismB.outEnd) y = jW x.1
          rw [← hyx]
          exact (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩
        · refine Or.inl (Or.inr ⟨y, hy, ?_⟩)
          show W.outEnd y = jW x.1
          rw [← hyx]
          exact (collarTwist_of_notMem_range
            (fun h => Set.disjoint_right.1 W.disjoint_range ⟨_, rfl⟩ h) _).symm
      have hcomp : R.comp ι = ContinuousMap.id _ := by
        ext w
        show (R (ι w) : W.carrier) = w.1
        rw [hRv]
        show collarTwist c κ (collarTwist c Φ w.1) = w.1
        rw [collarTwist_collarTwist hcinj fun t ht => zero_le_one.trans (hΦ1 ▸ hm.monotone ht),
          collarTwist_congr hcinj (φ := κ ∘ Φ) (ψ := id) hκΦ, collarTwist_id hcinj]
        rfl
      refine ⟨ι, hι, fun _ => rfl, ?_⟩
      have hRι : MapsTo (R.comp ι) M.graph.basePoints M.graph.basePoints := hR.comp hι
      have hid : MapsTo (ContinuousMap.id ↥(M.graph.support)ᶜ) M.graph.basePoints
          M.graph.basePoints := fun _ hx => hx
      rw [relativeCohomology.map_map ℤ _ 1 R ι hR hι M.cohomologyClass hRι,
        relativeCohomology.map_congr ℤ _ 1 hRι hid hcomp,
        relativeCohomology.map_id _ _ _ _ hid]
      rfl
    · refine ⟨ContinuousMap.id _, fun x hx => Or.inl hx, fun _ => rfl, ?_⟩
      rw [relativeCohomology.map_map ℤ _ 1 R (ContinuousMap.id _) hR (fun x hx => Or.inl hx)
        M.cohomologyClass (fun x hx => hR (Or.inl hx))]
      refine (relativeCohomology.map_eq_of_homotopyRel (f := ContinuousMap.id _)
        (g := R.comp (ContinuousMap.id _)) (fun _ hx => hx) (fun x hx => hR (Or.inl hx)) ?_
        M.cohomologyClass).symm.trans ?_
      · exact { toContinuousMap := K
                map_zero_left := fun x => Subtype.ext <| by
                  show collarTwist c (f 0) x.1 = x.1
                  rw [collarTwist_congr hcinj (ψ := id) fun t _ => by simp [f],
                    collarTwist_id hcinj]
                  rfl
                map_one_left := fun x => rfl
                prop' := fun τ x hx => Subtype.ext <|
                  hfix (f τ) (by simp [f, hκ0 0 zero_le_one]) x hx }
      · exact LinearMap.congr_fun (relativeCohomology.map_id _ _ _ _ fun _ hx => hx) _
  · -- the weight
    obtain ⟨b, hb, hL⟩ := S.isLagrangian
    refine ⟨b, hb, ?_⟩
    have hcm : IsCylinderMap D.identityCylinder.toBordismB
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (cylinderDiffeomorph S.surface) :=
      isCylinderMap_relabelIn_cylinder _ (MarkDiscs.preserves_refl S)
    have hpush : D.identityCylinder.toBordismB.pushLagrangian S.lagrangian = S.lagrangian := by
      rw [hcm.pushLagrangian_eq_iff S.lagrangian S.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
            C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier from rfl,
        singularCohomologyB.map_id, Submodule.map_id]
    rw [hpush, LinearMap.BilinForm.maslovIndex_eq_zero_of_isotropic b hL.1, sub_zero]
    exact (zero_add _).symm

/-- **The left unit law.**  A gluing of an identity cylinder and a decorated cobordism `M` is
diffeomorphic to `M`. -/
theorem refl_gluing {I : DecoratedCobordism S S} {M X : DecoratedCobordism S T}
    (hI : I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (h : I.IsGluing M X) : X.IsDiffeomorphic M := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  obtain ⟨M', hM, ε, hε, hS⟩ := exists_isStraightBelow M
  exact (h.isDiffeomorphic_congr (hI.isDiffeomorphic D.isMappingCylinder_identityCylinder) hM
    (isGluing_identityCylinder D M' hε hS)).trans hM.symm

end Checks.Cob
