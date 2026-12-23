/-
Dehn fillings of orientable 3-manifolds are orientable.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.CollarOrientation
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.OrientationExtension
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected

/-!
# Fillings of orientable manifolds

A solid torus without its core is an open collar outside its boundary torus.  So the interior of a
filling without the cores is an open part of the manifold with a collar attached, which is
orientable with the manifold, and the orientation extends over the cores.

## Main results

* `Manifold3.IsDehnFilling.isOrientableManifold`: a filling of an orientable manifold is
  orientable.
* `Manifold3.IsDehnFilling.isOrientableB`: in every differentiable structure.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold

namespace Manifold3

/-- The point of the solid torus over `p` at the collar depth `t` inside the boundary. -/
private def shrink (p : closedBall (0 : ℂ) 1 × Circle) (t : ℝ) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨((1 + max t 0)⁻¹ : ℝ) • (p.1 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_one₀ (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_right _ _)))
        (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.2))⟩, p.2)

private theorem continuous_shrink :
    Continuous fun q : (closedBall (0 : ℂ) 1 × Circle) × ℝ => shrink q.1 q.2 := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_fst)
  have h : Continuous fun q : (closedBall (0 : ℂ) 1 × Circle) × ℝ => (1 + max q.2 0)⁻¹ :=
    (continuous_const.add (continuous_snd.max continuous_const)).inv₀ fun q hq => by
      have := le_max_right q.2 0
      simp only [Pi.add_apply] at hq
      linarith
  exact h.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))

private theorem shrink_zero (p : closedBall (0 : ℂ) 1 × Circle) : shrink p 0 = p :=
  Prod.ext (Subtype.ext (by simp [shrink])) rfl

private theorem norm_shrink {p : closedBall (0 : ℂ) 1 × Circle} (hp : ‖(p.1 : ℂ)‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) : ‖((shrink p t).1 : ℂ)‖ = (1 + t)⁻¹ := by
  show ‖((1 + max t 0)⁻¹ : ℝ) • (p.1 : ℂ)‖ = _
  rw [norm_smul, hp, mul_one, max_eq_left ht, Real.norm_of_nonneg (by positivity)]

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {j : N → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {T : ι → Set N}
  {c : ι → Circle → N}

/-- The cores of the attached solid tori. -/
private def cores (g : ι → closedBall (0 : ℂ) 1 × Circle → M) : Set M :=
  ⋃ i, g i '' {p | (p.1 : ℂ) = 0}

/-- **The collar.** An open part of the manifold, with a collar attached, maps openly and
one-to-one onto the interior of the filling without the cores. -/
private theorem exists_collarMap (h : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N) :
    ∃ (X : Set N) (Φ : Canon.OpenCollarExtension 3 X → M), IsOpen X ∧ IsOpenEmbedding Φ ∧
      ∀ y ∈ Canon.manifoldInterior 3 M, y ∉ cores g → y ∈ range Φ := by
  classical
  have hM := h.isTopologicalManifold hN hT
  -- the manifold without the rest of its boundary
  choose O hO hOT using fun i => h.exists_isOpen_inter_boundary hT i
  set X : Set N := (TopManifold.boundary 3 N \ ⋃ i, O i)ᶜ with hXdef
  have hX : IsOpen X := (hN.isClosed_boundary.sdiff (isOpen_iUnion hO)).isOpen_compl
  have hbd : ∀ n ∈ TopManifold.boundary 3 N, n ∈ X ↔ ∃ i, n ∈ T i := fun n hn => by
    simp only [hXdef, mem_compl_iff, Set.mem_sdiff, hn, true_and, not_not, mem_iUnion]
    exact exists_congr fun i =>
      ⟨fun hi => (hOT i).subset ⟨hi, hn⟩, fun hi => ((hOT i).superset hi).1⟩
  have hXm : Canon.IsTopologicalManifoldWithBoundary 3 X :=
    (hN.of_isOpen hX).toOther
  have hXb : ∀ x : X, x ∈ Canon.manifoldBoundary 3 X ↔ ∃ i, (x : N) ∈ T i := fun x => by
    rw [← (hN.of_isOpen hX).boundary_eq_other, TopManifold.boundary_subtype_of_isOpen hX]
    exact ⟨fun hx => (hbd _ hx).1 x.2, fun ⟨i, hi⟩ => hT i hi⟩
  -- the coordinates of a torus in its solid torus
  have hρ : ∀ i, ∃ ρ : T i → closedBall (0 : ℂ) 1 × Circle, Continuous ρ ∧
      ∀ x, g i (ρ x) = j x ∧ ‖((ρ x).1 : ℂ)‖ = 1 := fun i => by
    let e := (h.2.1 i).isEmbedding.toHomeomorph
    have hmem : ∀ x : T i, j x ∈ range (g i) := fun x => (h.preimage_range i).superset x.2
    refine ⟨fun x => e.symm ⟨j x, hmem x⟩, e.symm.continuous.comp
      ((h.1.continuous.comp continuous_subtype_val).subtype_mk _), fun x => ?_⟩
    have hg : g i (e.symm ⟨j x, hmem x⟩) = j x :=
      congrArg Subtype.val (e.apply_symm_apply ⟨j x, hmem x⟩)
    exact ⟨hg, (h.apply_mem_range_iff_norm_eq_one i _).1 (hg ▸ mem_range_self _)⟩
  choose ρ hρc hρg using hρ
  let Φ : Canon.OpenCollarExtension 3 X → M := fun p =>
    if hp : p.1.2 = 0 then j p.1.1 else
      g (((hXb p.1.1).1 (p.2.resolve_left hp).1).choose)
        (shrink (ρ _ ⟨p.1.1, ((hXb p.1.1).1 (p.2.resolve_left hp).1).choose_spec⟩) p.1.2)
  have hΦ0 : ∀ p : Canon.OpenCollarExtension 3 X, p.1.2 = 0 → Φ p = j p.1.1 :=
    fun p hp => dif_pos hp
  have hΦ : ∀ (p : Canon.OpenCollarExtension 3 X) i (hi : (p.1.1 : N) ∈ T i),
      Φ p = g i (shrink (ρ i ⟨p.1.1, hi⟩) p.1.2) := by
    intro p i hi
    by_cases hp : p.1.2 = 0
    · rw [hΦ0 p hp, hp, shrink_zero, (hρg i _).1]
    rw [show Φ p = g (((hXb p.1.1).1 (p.2.resolve_left hp).1).choose)
      (shrink (ρ _ ⟨p.1.1, ((hXb p.1.1).1 (p.2.resolve_left hp).1).choose_spec⟩) p.1.2) from
        dif_neg hp]
    generalize_proofs hex hspec
    generalize hk : hex.choose = k at hspec
    obtain rfl : k = i := by
      by_contra hne
      exact Set.disjoint_left.1 (h.disjoint_torus hne) hspec hi
    rfl
  have hnn : ∀ p : Canon.OpenCollarExtension 3 X, 0 ≤ p.1.2 := fun p =>
    p.2.elim (fun h' => h'.ge) And.right
  have hpos : ∀ p : Canon.OpenCollarExtension 3 X, p.1.2 ≠ 0 → ∃ i, (p.1.1 : N) ∈ T i :=
    fun p hp => (hXb _).1 (p.2.resolve_left hp).1
  -- continuous on each of the closed pieces
  have hcont : Continuous Φ := by
    let K : Option ι → Set (Canon.OpenCollarExtension 3 X) := fun o =>
      o.elim {p | p.1.2 = 0} fun i => {p | (p.1.1 : N) ∈ T i}
    refine (locallyFinite_of_finite K).continuous (eq_univ_of_forall fun p => ?_) (fun o => ?_)
      fun o => ?_
    · by_cases hp : p.1.2 = 0
      · exact mem_iUnion.2 ⟨none, hp⟩
      · obtain ⟨i, hi⟩ := hpos p hp
        exact mem_iUnion.2 ⟨some i, hi⟩
    · cases o with
      | none => exact isClosed_eq (by fun_prop) continuous_const
      | some i => exact (h.isClosed_torus i).preimage (by fun_prop)
    · cases o with
      | none =>
        exact (h.1.continuous.comp (by fun_prop : Continuous fun p : Canon.OpenCollarExtension 3 X
          => (p.1.1 : N))).continuousOn.congr fun p hp => hΦ0 p hp
      | some i =>
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr ((h.2.1 i).continuous.comp (continuous_shrink.comp
          (((hρc i).comp ((by fun_prop : Continuous fun p : K (some i) =>
            (p.1.1.1 : N)).subtype_mk fun p => p.2)).prodMk (by fun_prop : Continuous fun
              p : K (some i) => p.1.1.2)))) fun p => ?_
        exact (hΦ p.1 i p.2).symm
  -- one-to-one
  have hoff : ∀ p : Canon.OpenCollarExtension 3 X, p.1.2 ≠ 0 → ∀ i (hi : (p.1.1 : N) ∈ T i),
      g i (shrink (ρ i ⟨p.1.1, hi⟩) p.1.2) ∉ range j := fun p hp i hi hr => by
    have h1 := (h.apply_mem_range_iff_norm_eq_one i _).1 hr
    rw [norm_shrink (hρg i _).2 (hnn p), inv_eq_one] at h1
    exact hp (by linarith)
  have hinj : Function.Injective Φ := by
    intro p q hpq
    by_cases hp : p.1.2 = 0 <;> by_cases hq : q.1.2 = 0
    · rw [hΦ0 p hp, hΦ0 q hq] at hpq
      exact Subtype.ext (Prod.ext (Subtype.ext (h.1.injective hpq)) (hp.trans hq.symm))
    · obtain ⟨i, hi⟩ := hpos q hq
      rw [hΦ0 p hp, hΦ q i hi] at hpq
      exact (hoff q hq i hi (hpq ▸ mem_range_self _)).elim
    · obtain ⟨i, hi⟩ := hpos p hp
      rw [hΦ0 q hq, hΦ p i hi] at hpq
      exact (hoff p hp i hi (hpq ▸ mem_range_self _)).elim
    · obtain ⟨i, hi⟩ := hpos p hp
      obtain ⟨k, hk⟩ := hpos q hq
      rw [hΦ p i hi, hΦ q k hk] at hpq
      obtain rfl : i = k := by
        by_contra hne
        exact Set.disjoint_left.1 (h.2.2.1 i k hne) ⟨_, hpq⟩ (mem_range_self _)
      have hpq' := (h.2.1 i).injective hpq
      have ht : p.1.2 = q.1.2 := by
        have := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => ‖(z.1 : ℂ)‖) hpq'
        simp only [norm_shrink (hρg i _).2 (hnn _)] at this
        linarith [inv_injective this]
      have hz : ρ i ⟨p.1.1, hi⟩ = ρ i ⟨q.1.1, hk⟩ := by
        refine Prod.ext (Subtype.ext ?_) (congrArg Prod.snd hpq' :)
        have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) hpq'
        simp only [shrink, ht] at h1
        exact smul_right_injective ℂ (inv_ne_zero (by
          have := le_max_right q.1.2 0
          positivity)) h1
      refine Subtype.ext (Prod.ext (Subtype.ext (h.1.injective ?_)) ht)
      exact ((hρg i ⟨p.1.1, hi⟩).1.symm.trans (congrArg (g i) hz)).trans (hρg i ⟨q.1.1, hk⟩).1
  -- open, by invariance of domain
  let := Canon.OpenCollarExtension.chartedSpace hXm
  have hopen : IsOpenMap Φ := fun S hS => isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hpe⟩ => by
    set χ := chartAt (EuclideanSpace ℝ (Fin 3)) p
    have hU := χ.isOpen_inter_preimage_symm hS
    have himg := (Canon.isOpen_image_and_subset_manifoldInterior hM.toOther hU
      (f := Φ ∘ χ.symm) (hcont.comp_continuousOn (χ.continuousOn_symm.mono inter_subset_left))
      fun a ha b hb hab => χ.symm.injOn ha.1 hb.1 (hinj hab)).1
    refine mem_of_superset (himg.mem_nhds
      ⟨χ p, ⟨χ.map_source (mem_chart_source _ p), ?_⟩, ?_⟩) ?_
    · show χ.symm (χ p) ∈ S
      rwa [χ.left_inv (mem_chart_source _ p)]
    · show Φ (χ.symm (χ p)) = _
      rw [χ.left_inv (mem_chart_source _ p), hpe]
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hv.2, rfl⟩
  refine ⟨X, Φ, hX, .of_continuous_injective_isOpenMap hcont hinj hopen, fun y hy hyc => ?_⟩
  -- the rest of the boundary stays outside
  have hkeep : ∀ n, j n ∈ Canon.manifoldInterior 3 M → n ∈ X := fun n hn hnot => by
    rw [← hM.compl_boundary_eq_other, mem_compl_iff, h.boundary_eq hN hT] at hn
    exact hn ⟨n, ⟨hnot.1, fun hnT => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hnT
      exact hnot.2 (mem_iUnion.2 ⟨i, ((hOT i).superset hi).1⟩)⟩, rfl⟩
  rcases (h.2.2.2.1 ▸ mem_univ y : y ∈ range j ∪ ⋃ i, range (g i)) with ⟨n, rfl⟩ | hy'
  · exact ⟨⟨(⟨n, hkeep n hy⟩, 0), Or.inl rfl⟩, hΦ0 _ rfl⟩
  obtain ⟨i, ⟨⟨z, hz⟩, v⟩, rfl⟩ := mem_iUnion.1 hy'
  have hz0 : z ≠ 0 := fun h0 => hyc (mem_iUnion.2 ⟨i, _, h0, rfl⟩)
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have hu : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  set q : closedBall (0 : ℂ) 1 × Circle :=
    (⟨(‖z‖⁻¹ : ℝ) • z, mem_closedBall_zero_iff.2 hu.le⟩, v)
  obtain ⟨n, hnT, hn⟩ : g i q ∈ j '' T i := by
    rw [← h.2.2.2.2.2.1 i]
    exact mem_image_of_mem _ hu
  have hnX : n ∈ X := (hbd n (hT i hnT)).2 ⟨i, hnT⟩
  refine ⟨⟨(⟨n, hnX⟩, ‖z‖⁻¹ - 1), Or.inr ⟨(hXb _).2 ⟨i, hnT⟩, ?_⟩⟩, ?_⟩
  · exact sub_nonneg.2 (one_le_inv₀ (norm_pos_iff.2 hz0) |>.2 hz1)
  rw [hΦ _ i hnT]
  have hρn : ρ i ⟨n, hnT⟩ = q := (h.2.1 i).injective ((hρg i _).1.trans hn)
  rw [hρn]
  refine congrArg (g i) (Prod.ext (Subtype.ext ?_) rfl)
  show ((1 + max (‖z‖⁻¹ - 1) 0)⁻¹ : ℝ) • ((‖z‖⁻¹ : ℝ) • z) = z
  rw [max_eq_left (sub_nonneg.2 ((one_le_inv₀ (norm_pos_iff.2 hz0)).2 hz1)), add_sub_cancel,
    inv_inv, smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)]

/-- **A filling of an orientable manifold is orientable.** -/
theorem IsDehnFilling.isOrientableManifold (h : IsDehnFilling N T c M)
    (hor : Canon.IsOrientableManifold 3 N) : Canon.IsOrientableManifold 3 M := by
  classical
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  have hM := h.isTopologicalManifold_filling.toOther
  obtain ⟨X, Φ, hX, hΦ, hcov⟩ := exists_collarMap hg h.isTopologicalManifold h.subset_boundary
  -- an oriented atlas off the cores
  obtain ⟨A, hA, hAA⟩ : ∃ A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
      (∀ y ∈ Canon.manifoldInterior 3 M, y ∉ cores g → ∃ e ∈ A, y ∈ e.source) ∧
      ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.source ∩ e'.source,
        Canon.IsOrientationPreservingAt (e' ∘ e.symm) (e y) := by
    rcases isEmpty_or_nonempty (Canon.OpenCollarExtension 3 X) with hE | hne
    · exact ⟨∅, fun y hy hyc => isEmptyElim (hcov y hy hyc).choose,
        fun e he => absurd he (notMem_empty e)⟩
    have : Nonempty X := ⟨hne.some.1.1⟩
    obtain ⟨hEm, B, hB, hBB⟩ := Export.isOrientableManifold_openCollarExtension (by norm_num)
      (hor.of_isOpenEmbedding hX.isOpenEmbedding_subtypeVal)
    let φ := hΦ.toOpenPartialHomeomorph Φ
    refine ⟨(φ.symm.trans ·) '' B, fun y hy hyc => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := hcov y hy hyc
      have hp : p ∈ Canon.manifoldInterior 3 (Canon.OpenCollarExtension 3 X) :=
        (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff φ
          (by simp [φ] : p ∈ φ.source)).2 hy
      obtain ⟨e, he, hpe⟩ := hB p hp
      refine ⟨_, mem_image_of_mem _ he, φ.map_source (by simp [φ]), ?_⟩
      show φ.symm (φ p) ∈ e.source
      rwa [φ.left_inv (by simp [φ])]
    · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ y ⟨hy, hy'⟩
      refine Canon.HasLocalClass.congr (hBB e he e' he' (φ.symm y) ⟨hy.2, hy'.2⟩) ?_
      refine Eventually.of_forall fun z => ?_
      show e' (e.symm z) = e' (φ.symm (φ (e.symm z)))
      rw [φ.left_inv (by simp [φ])]
  refine Canon.isOrientableManifold_of_atlas_compl (by norm_num) hM (C := cores g) ?_ ?_ A hA hAA
    fun x ⟨_, hx⟩ => ?_
  · exact isClosed_iUnion_of_finite fun i => (hg.2.1 i).isClosedMap _
      (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const)
  · intro y
    by_cases hy : y ∈ cores g
    swap
    · exact subset_closure hy
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
    let γ : ℕ → closedBall (0 : ℂ) 1 × Circle := fun k =>
      (⟨((1 / (k + 1) : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).2 (by simp))⟩, p.2)
    have hγ : Tendsto γ atTop (𝓝 p) := by
      refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) tendsto_const_nhds
      rw [show (p.1 : ℂ) = 0 from hp]
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine mem_closure_of_tendsto (((hg.2.1 i).continuous.tendsto p).comp hγ)
      (Eventually.of_forall fun k hk => ?_)
    obtain ⟨i', p', hp', he⟩ := mem_iUnion.1 hk
    obtain rfl : i' = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hg.2.2.1 i' i hne) ⟨_, he⟩ (mem_range_self _)
    have := (hg.2.1 i').injective he
    rw [this] at hp'
    have h0 : ((1 / (k + 1) : ℝ) : ℂ) = 0 := hp'
    rw [Complex.ofReal_eq_zero] at h0
    exact absurd h0 (by positivity)
  -- a chart around a point of a core
  obtain ⟨i, ⟨w, v⟩, hw, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let S : Set (ℂ × ℝ) := ball 0 1 ×ˢ Ioo (θ - Real.pi) (θ + Real.pi)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := L ⁻¹' S
  have hU : IsOpen U := (isOpen_ball.prod isOpen_Ioo).preimage L.continuous
  let F : EuclideanSpace ℝ (Fin 3) → M := fun a =>
    if ha : (L a).1 ∈ closedBall (0 : ℂ) 1 then g i (⟨(L a).1, ha⟩, Circle.exp (L a).2)
    else g i (w, Circle.exp θ)
  have hFU : ∀ a (ha : a ∈ U), F a =
      g i (⟨(L a).1, ball_subset_closedBall ha.1⟩, Circle.exp (L a).2) := fun a ha =>
    dif_pos (ball_subset_closedBall ha.1)
  have hFc : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ((hg.2.1 i).continuous.comp
      (((continuous_fst.comp (L.continuous.comp continuous_subtype_val)).subtype_mk
        fun a : U => ball_subset_closedBall a.2.1).prodMk
        (Circle.exp.continuous.comp (continuous_snd.comp (L.continuous.comp
          continuous_subtype_val))))) fun a => (hFU a.1 a.2).symm
  have hFi : InjOn F U := fun a ha b hb hab => by
    rw [hFU a ha, hFU b hb] at hab
    have hab' := (hg.2.1 i).injective hab
    refine L.injective (Prod.ext (congrArg (fun p => (p.1 : ℂ)) hab') ?_)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd hab')
    have h1 := ha.2
    have h2 := hb.2
    have h3 : (m : ℝ) = 0 := by
      have h4 : -1 < (m : ℝ) := by nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      have h5 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      norm_cast at h4 h5 ⊢
      omega
    rw [hm, h3]
    ring
  have hFo : ∀ S' ⊆ U, IsOpen S' → IsOpen (F '' S') := fun S' hS hS' =>
    (Canon.isOpen_image_and_subset_manifoldInterior hM hS' (hFc.mono hS) (hFi.mono hS)).1
  let ψ' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hFi.toPartialEquiv F U) hFc
      (fun V hV => by
        rw [Set.domRestrict_eq, image_comp]
        exact hFo _ (Subtype.coe_image_subset _ _) (hU.isOpenMap_subtype_val V hV)) hU
  refine ⟨ψ'.symm, ⟨L.symm ((w : ℂ), θ), ?_, ?_⟩, ?_⟩
  · show L (L.symm _) ∈ S
    rw [L.apply_symm_apply]
    exact ⟨by simp [show (w : ℂ) = 0 from hw], by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  · have hmem : L.symm ((w : ℂ), θ) ∈ U := by
      show L (L.symm _) ∈ S
      rw [L.apply_symm_apply]
      exact ⟨by simp [show (w : ℂ) = 0 from hw], by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
    rw [hFU _ hmem]
    simp
  have hset : ψ'.source ∩ F ⁻¹' (cores g)ᶜ =
      L ⁻¹' ((ball 0 1 \ {0}) ×ˢ Ioo (θ - Real.pi) (θ + Real.pi)) := by
    ext a
    constructor
    · rintro ⟨ha, hac⟩
      refine ⟨⟨ha.1, fun h0 => hac ?_⟩, ha.2⟩
      show F a ∈ cores g
      rw [hFU a ha]
      exact mem_iUnion.2 ⟨i, _, h0, rfl⟩
    · rintro ⟨⟨ha, ha0⟩, ha2⟩
      refine ⟨⟨ha, ha2⟩, fun hac => ha0 ?_⟩
      rw [hFU a ⟨ha, ha2⟩] at hac
      obtain ⟨i', p', hp', he⟩ := mem_iUnion.1 hac
      obtain rfl : i' = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hg.2.2.1 i' i hne) ⟨_, he⟩ (mem_range_self _)
      have := (hg.2.1 i').injective he
      rw [this] at hp'
      exact hp'
  show IsPreconnected (ψ'.source ∩ F ⁻¹' (cores g)ᶜ)
  rw [hset]
  exact L.toHomeomorph.isPreconnected_preimage.2 ((Canon.isPreconnected_ball_diff_center
    (by rw [Complex.rank_real_complex]; norm_num) 0 1).prod isPreconnected_Ioo)

/-- A filling of an orientable manifold is orientable in each differentiable structure. -/
theorem IsDehnFilling.isOrientableB {N W : Type} [TopologicalSpace N] [TopologicalSpace W]
    [T2Space W] [SecondCountableTopology W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) 1 W] {ι : Type*} [Finite ι] {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFilling N T c W) (hor : Canon.IsOrientableManifold 3 N) :
    Manifold.IsOrientableB (𝓡∂ 3) W :=
  Bridge.isOrientableB_halfSpace_of_isOrientableManifold (h.isOrientableManifold hor)

end Manifold3

end
