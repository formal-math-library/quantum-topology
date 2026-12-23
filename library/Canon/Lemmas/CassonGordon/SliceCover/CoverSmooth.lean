/-
The smooth part of a finite covering of the double covering branched along a slice plane.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.SliceCover.BranchedPlane
import Canon.Lemmas.CassonGordon.SliceCover.CoverEnd
import Canon.Lemmas.CassonGordon.SliceCover.KnotEndHomology
import Canon.Lemmas.CassonGordon.SliceCover.RadialVanishing
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SphereCone

/-!
# The smooth part of a covering of the branched double covering

Let `f` be a flat plane in `ℝ⁴` which outside the unit ball is the cone on a knot, `U` the
completion of a double covering of its complement and `q : B → U` a regular covering with finite
group.  Off the branch plane `U` is étale over `ℝ⁴`, and outside the unit ball it is the product
of the root cover of the knot with a line; the two structures agree where both are defined.  So
`B` is a smooth manifold, with smooth deck transformations, off the part over the compact piece of
the branch plane in the ball, and that part has a neighbourhood with disjoint translates.

## Main results

* `CassonGordon.exists_isOpen_disjoint_smul`.
* `CassonGordon.exists_smooth_endCompl`: the smooth structure of `U` off the compact piece.
* `CassonGordon.exists_coverSmooth`: the smooth part of `B`.
-/

open Set Metric Topology Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- A compact set disjoint from its translates has an open neighbourhood disjoint from its
translates. -/
theorem exists_isOpen_disjoint_smul {G B : Type*} [Group G] [Finite G] [TopologicalSpace B]
    [T2Space B] [MulAction G B] [ContinuousConstSMul G B] {A : Set B} (hA : IsCompact A)
    (hd : ∀ g : G, ∀ x ∈ A, g • x ∈ A → g = 1) :
    ∃ O : Set B, IsOpen O ∧ A ⊆ O ∧ ∀ g : G, ∀ x ∈ O, g • x ∈ O → g = 1 := by
  have hsep : ∀ g : {g : G // g ≠ 1}, ∃ V W : Set B, IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧
      (g.1 • ·) '' A ⊆ W ∧ Disjoint V W := fun g =>
    SeparatedNhds.of_isCompact_isCompact hA (hA.image (continuous_const_smul g.1))
      (disjoint_left.2 fun y hy ⟨x, hx, hxy⟩ => g.2 (hd g.1 x hx (by
        show g.1 • x ∈ A
        rw [show g.1 • x = y from hxy]
        exact hy)))
  choose V W hVo hWo hAV hAW hVW using hsep
  refine ⟨⋂ g, V g ∩ (g.1 • ·) ⁻¹' W g, isOpen_iInter_of_finite fun g =>
    (hVo g).inter ((hWo g).preimage (continuous_const_smul g.1)), fun x hx => mem_iInter.2 fun g =>
    ⟨hAV g hx, hAW g ⟨x, hx, rfl⟩⟩, fun g x hx hgx => by_contra fun hg => ?_⟩
  exact disjoint_left.1 (hVW ⟨g, hg⟩) ((mem_iInter.1 hgx ⟨g, hg⟩).1)
    ((mem_iInter.1 hx ⟨g, hg⟩).2)

/-- A transition between two openly embedded manifolds over which one map to a manifold restricts
to local diffeomorphisms is smooth. -/
theorem exists_contMDiffAt_transition {X M M' Y : Type} [TopologicalSpace Y] [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace X] {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [ChartedSpace H M'] [ChartedSpace H X] {j : M → Y} {j' : M' → Y} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') {P : Y → X} {a : M} {b : M'}
    (ha : IsLocalDiffeomorphAt I I ∞ (P ∘ j) a) (hb : IsLocalDiffeomorphAt I I ∞ (P ∘ j') b)
    (hab : j a = j' b) :
    ∃ φ : M → M', ContMDiffAt I I ∞ φ a ∧ φ a = b ∧ ∀ᶠ z in 𝓝 a, j' (φ z) = j z := by
  have : Nonempty M' := ⟨b⟩
  let e := hj'.toOpenPartialHomeomorph j'
  have hmem : j a ∈ e.target := by simp [e, hab]
  have hφa : e.symm (j a) = b := by
    rw [hab]
    exact e.left_inv (by simp [e])
  have hev : ∀ᶠ z in 𝓝 a, j' (e.symm (j z)) = j z := by
    filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)]
      with z hz
    exact e.right_inv hz
  refine ⟨fun z => e.symm (j z), ?_, hφa, hev⟩
  have hc : ContinuousAt (fun z => e.symm (j z)) a :=
    (e.continuousAt_symm hmem).comp hj.continuous.continuousAt
  have hb' : IsLocalDiffeomorphAt I I ∞ (P ∘ j') (e.symm (j a)) := by rwa [hφa]
  refine (IsLocalDiffeomorphAt.contMDiffAt_comp_iff_left (f := fun z => e.symm (j z)) hb' hc).1
    (ha.contMDiffAt.congr_of_eventuallyEq ?_)
  filter_upwards [hev] with z hz
  exact congrArg P hz

/-- The map `(v, t) ↦ (1 + exp t) • v` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_heightPolar :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (fun a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ =>
        (1 + Real.exp a.2) • (a.1 : EuclideanSpace ℝ (Fin 4))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro a
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t => by positivity
  have hnorm : ∀ b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ,
      ‖(1 + Real.exp b.2) • (b.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 + Real.exp b.2 := fun b => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hpos _).le]
  have hne : ∀ z : EuclideanSpace ℝ (Fin 4), 1 < ‖z‖ → z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (one_pos.trans hz)
  let Ψ : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (EuclideanSpace ℝ (Fin 4)) ∞ :=
    { toFun := fun b => (1 + Real.exp b.2) • (b.1 : EuclideanSpace ℝ (Fin 4))
      invFun := fun z => (Manifold.SphereCone.radial a.1 z, Real.log (‖z‖ - 1))
      source := univ
      target := {z | 1 < ‖z‖}
      map_source' := fun b _ => show 1 < ‖_‖ by
        rw [hnorm]
        exact lt_add_of_pos_right 1 (Real.exp_pos _)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun b _ => by
        refine Prod.ext (Manifold.SphereCone.radial_smul a.1 (hpos b.2) b.1) ?_
        show Real.log (‖_‖ - 1) = b.2
        rw [hnorm, add_sub_cancel_left, Real.log_exp]
      right_inv' := fun z hz => by
        show (1 + Real.exp (Real.log (‖z‖ - 1))) •
          (Manifold.SphereCone.radial a.1 z : EuclideanSpace ℝ (Fin 4)) = z
        rw [Real.exp_log (sub_pos.2 hz), add_sub_cancel,
          Manifold.SphereCone.norm_smul_radial a.1 (hne z hz)]
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const continuous_norm
      contMDiffOn_toFun := ((contDiff_const.add Real.contDiff_exp).contMDiff.comp
        contMDiff_snd |>.smul (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn
      contMDiffOn_invFun := by
        refine ((Manifold.SphereCone.contMDiffOn_radial (n := 3) a.1).mono hne).prodMk ?_
        exact ContDiffOn.contMDiffOn fun z (hz : 1 < ‖z‖) =>
          (((contDiffAt_norm ℝ (hne z hz)).sub contDiffAt_const).log
            (sub_pos.2 hz).ne').contDiffWithinAt }
  exact ⟨Ψ, mem_univ a, fun _ _ => rfl⟩

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : Knot.CutOut K)
  {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hf : IsClosedEmbedding f)
  (hcone : ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ →
    (x ∈ range f ↔ ∃ y ∈ K.carrier, (y : EuclideanSpace ℝ (Fin 4)) = ‖x‖⁻¹ • x))
  {E : Type} [TopologicalSpace E] {p : E → ↥(range f)ᶜ} (hp : IsCoveringMap p)
  {Φ : ↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)) → Completion p}
  (hΦ : IsOpenEmbedding Φ)
  (hΦp : ∀ a, Completion.proj (Φ a) = (a.2 : ℝ) • (C.proj 2 a.1 : EuclideanSpace ℝ (Fin 4)))

/-- Off the knot the end is a local diffeomorphism to Euclidean space. -/
theorem isLocalDiffeomorphAt_endProj {a : ↥(C.rootCover 2) × ℝ}
    (ha : C.proj 2 a.1 ∉ K.carrier) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (fun a : ↥(C.rootCover 2) × ℝ =>
        (lineHeight a.2 : ℝ) • (C.proj 2 a.1 : EuclideanSpace ℝ (Fin 4))) a := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) (Eventually.of_forall fun _ => C.contMDiff_proj 2 _)
    (C.bijective_mfderiv_proj 2 ha)).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph a.2)).comp _ _
        (isLocalDiffeomorph_heightPolar (C.proj 2 a.1, a.2))

/-- The completion less the part of the branch plane in the closed unit ball. -/
def endCompl (p : E → ↥(range f)ᶜ) : Set (Completion p) :=
  Completion.proj ⁻¹' (range f ∩ closedBall 0 1)ᶜ

omit [TopologicalSpace E] in
/-- A point of the end lies off the compact piece. -/
theorem mem_endCompl_of_one_lt {u : Completion p} (h : 1 < ‖Completion.proj u‖) :
    u ∈ endCompl p :=
  fun h' => h.not_ge (mem_closedBall_zero_iff.1 h'.2)

include hΦp in
omit [TopologicalSpace E] in
/-- The end maps into the part off the compact piece. -/
theorem apply_mem_endCompl (a : ↥(C.rootCover 2) × ↥(Ioi (1 : ℝ))) : Φ a ∈ endCompl p := by
  refine mem_endCompl_of_one_lt ?_
  rw [hΦp, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (zero_le_one.trans a.2.2.le)]
  exact a.2.2

include hf hcone hp hΦ hΦp in
/-- **The smooth structure off the compact piece**, for which the end is smooth. -/
theorem exists_smooth_endCompl
    (hΦr : range Φ = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖}) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (endCompl p))
      (_ : IsManifold (𝓡 4) ∞ (endCompl p)),
      IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (fun a : ↥(C.rootCover 2) × ℝ =>
        (⟨Φ (a.1, lineHeight a.2), apply_mem_endCompl C hΦp _⟩ : endCompl p)) := by
  have hAo : IsOpen (endCompl p) :=
    ((hf.isClosed_range.inter isClosed_closedBall).isOpen_compl).preimage Completion.continuous_proj
  -- the part off the branch plane
  let ρ : E → EuclideanSpace ℝ (Fin 4) := fun a => (p a : EuclideanSpace ℝ (Fin 4))
  have hρ : IsLocalHomeomorph ρ :=
    hf.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      hp.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) E := hρ.pullbackChartedSpace
  have := hρ.isManifold_pullbackChartedSpace (𝓡 4) ∞
  have hρd := hρ.isLocalDiffeomorph_pullbackChartedSpace (𝓡 4) ∞
  let j₁ : E → endCompl p := fun a => ⟨Completion.ofCover a, fun h => (p a).2 h.1⟩
  have hj₁ : IsOpenEmbedding j₁ := IsOpenEmbedding.of_comp _ hAo.isOpenEmbedding_subtypeVal
    (Completion.isOpenEmbedding_ofCover hp.continuous)
  -- the end, in Euclidean charts
  obtain ⟨P', _, _, _, ⟨δ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace ((𝓡 3).prod 𝓘(ℝ, ℝ))
    (n := 4) (by simp) ∞ (↥(C.rootCover 2) × ℝ)
  let Je : ↥(C.rootCover 2) × ℝ → endCompl p := fun a =>
    ⟨Φ (a.1, lineHeight a.2), apply_mem_endCompl C hΦp _⟩
  have hJe : IsOpenEmbedding Je := IsOpenEmbedding.of_comp _ hAo.isOpenEmbedding_subtypeVal
    (hΦ.comp (IsOpenEmbedding.id.prodMap lineHeight.isOpenEmbedding))
  let j₂ : P' → endCompl p := Je ∘ δ.symm
  have hj₂ : IsOpenEmbedding j₂ := hJe.comp δ.symm.toHomeomorph.isOpenEmbedding
  let π : endCompl p → EuclideanSpace ℝ (Fin 4) := fun u => Completion.proj u.1
  have hd₁ : ∀ a, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (π ∘ j₁) a := hρd
  have hd₂ : ∀ a b, j₁ a = j₂ b → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (π ∘ j₂) b := by
    intro a b hab
    have hK : C.proj 2 (δ.symm b).1 ∉ K.carrier := fun h => (p a).2 (by
      have h1 : (p a : EuclideanSpace ℝ (Fin 4)) = Completion.proj (j₂ b).1 := by rw [← hab]; rfl
      rw [h1]
      show Completion.proj (Φ _) ∈ range f
      rw [hΦp]
      exact (smul_mem_range_iff K hcone _ (lineHeight (δ.symm b).2).2.le).2 h)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((δ.symm.isLocalDiffeomorph b).comp _ _ (isLocalDiffeomorphAt_endProj C hK)) ?_
    exact Eventually.of_forall fun z => (hΦp ((δ.symm z).1, lineHeight (δ.symm z).2)).symm
  -- glue
  have hq : IsLocalHomeomorph (Sum.elim j₁ j₂) :=
    Manifold.isLocalHomeomorph_sumElim hj₁.isLocalHomeomorph hj₂.isLocalHomeomorph
  have hs : Surjective (Sum.elim j₁ j₂) := by
    rintro ⟨u, hu⟩
    by_cases h : Completion.proj u ∈ range f
    · have h1 : 1 < ‖Completion.proj u‖ :=
        not_le.1 fun h1 => hu ⟨h, mem_closedBall_zero_iff.2 h1⟩
      obtain ⟨⟨y, r⟩, hyr⟩ : u ∈ range Φ := hΦr ▸ h1
      refine ⟨Sum.inr (δ (y, lineHeight.symm r)), Subtype.ext ?_⟩
      show Φ ((δ.symm (δ _)).1, lineHeight (δ.symm (δ _)).2) = u
      rw [δ.symm_apply_apply, lineHeight.apply_symm_apply]
      exact hyr
    · obtain ⟨a, rfl⟩ := Completion.exists_ofCover_of_proj_notMem h
      exact ⟨Sum.inl a, rfl⟩
  have htr : Manifold.HasContMDiffTransitions (𝓡 4) ∞ (Sum.elim j₁ j₂) :=
    Manifold.hasContMDiffTransitions_sumElim
      (Manifold.hasContMDiffTransitions_of_injective hj₁.injective)
      (Manifold.hasContMDiffTransitions_of_injective hj₂.injective)
      (fun a b h => exists_contMDiffAt_transition hj₁ hj₂ (P := π) (hd₁ a) (hd₂ a b h) h)
      fun b a h => exists_contMDiffAt_transition hj₂ hj₁ (P := π) (hd₂ a b h.symm) (hd₁ a) h
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (endCompl p) := hq.chartedSpace hs
  refine ⟨inferInstance, Manifold.isManifold_chartedSpace hq hs htr, fun a => ?_⟩
  have h2 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j₂ (δ a) :=
    (isLocalDiffeomorphAt_inr (δ a)).comp _ _
      (Manifold.isLocalDiffeomorph_chartedSpace hq hs htr (Sum.inr (δ a)))
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((δ.isLocalDiffeomorph a).comp _ _ h2) (Eventually.of_forall fun z => ?_)
  show Je (δ.symm (δ z)) = Je z
  rw [δ.symm_apply_apply]

include hf hcone hp hΦ hΦp in
/-- **The smooth part of the covering.**  See the module docstring; every lift of the end of `U`
to `B` is a local diffeomorphism into the smooth part. -/
theorem exists_coverSmooth
    (hΦr : range Φ = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖})
    (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) {G B : Type} [Group G] [Finite G]
    [TopologicalSpace B] [T2Space B] [MulAction G B] {q : C(B, Completion p)}
    (hq : IsQuotientCoveringMap q G) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] {π : S → ↥(C.rootCover 2)}
    (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π) :
    ∃ Cb UC : Set B, IsCompact Cb ∧ (∀ g : G, ∀ x ∈ Cb, g • x ∈ Cb) ∧ IsOpen UC ∧
      (∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) ∧ (∀ x ∈ Cb, ∃ g : G, g • x ∈ UC) ∧
      (∀ x ∈ Cb, ‖Completion.proj (q x)‖ ≤ 1) ∧
      ∃ (NB : Type) (_ : TopologicalSpace NB) (_ : T2Space NB) (_ : SigmaCompactSpace NB)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) NB) (_ : IsManifold (𝓡 4) ∞ NB)
        (_ : MulAction G NB),
        (∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : NB → NB)) ∧
        ∃ eN : NB → B, IsOpenEmbedding eN ∧ (∀ (g : G) (y : NB), eN (g • y) = g • eN y) ∧
          range eN = Cbᶜ ∧
          ∀ ε : C(S × ℝ, B), (∀ y t, q (ε (y, t)) = Φ (π y, lineHeight t)) →
            ∃ e' : S × ℝ → NB, IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ e' ∧
              ∀ a, eN (e' a) = ε a := by
  have := hq.toContinuousConstSMul
  have hqg : ∀ (g : G) (b : B), q (g • b) = q b := fun g b =>
    hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hproper : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨q.continuous, hq.isClosedMap_of_finite, fun y => by
      obtain ⟨b, rfl⟩ := hq.surjective y
      refine ((finite_range fun g : G => g • b).subset fun b' hb' => ?_).isCompact
      exact hq.apply_eq_iff_mem_orbit.1 (hb' : q b' = q b)⟩
  have hP : IsProperMap (Completion.proj ∘ q) :=
    (Completion.isProperMap_proj hp hf.isClosed_range fun x =>
      Nat.finite_of_card_ne_zero (by rw [h2 x]; norm_num)).comp hproper
  -- a lift of the plane
  obtain ⟨b₀, hb₀⟩ := hq.surjective (Completion.branchPlane p 0)
  have hbp := Completion.isClosedEmbedding_branchPlane (p := p) hf
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨Completion.branchPlane p, hbp.continuous⟩ 0 b₀ hb₀
  let Z : Set (EuclideanSpace ℝ (Fin 4)) := range f ∩ closedBall 0 1
  have hZ : IsCompact Z := (isCompact_closedBall _ _).inter_left hf.isClosed_range
  have hA : IsCompact (σ '' (f ⁻¹' Z)) :=
    (hf.isCompact_preimage hZ).image σ.continuous
  obtain ⟨UC, hUCo, hAU, hUC⟩ := exists_isOpen_disjoint_smul (G := G) hA (by
    rintro g _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    have hba : b = a := hbp.injective (by
      have := congrArg q hb
      rw [hqg] at this
      exact ((congrFun hσ b).symm.trans this).trans (congrFun hσ a))
    subst hba
    exact hq.isCancelSMul.right_cancel' g 1 (σ b) (by rw [one_smul]; exact hb.symm))
  refine ⟨(Completion.proj ∘ q) ⁻¹' Z, UC, hP.isCompact_preimage hZ, fun g x hx => ?_, hUCo, hUC,
    fun x hx => ?_, fun x hx => mem_closedBall_zero_iff.1 hx.2, ?_⟩
  · show Completion.proj (q (g • x)) ∈ Z
    rwa [hqg]
  · obtain ⟨a, ha⟩ : q x ∈ range (Completion.branchPlane p) :=
      Completion.range_branchPlane.ge (show Completion.proj (q x) ∈ range f from hx.1)
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1
      ((congrFun hσ a).trans ha : q (σ a) = q x)
    refine ⟨g, hAU ⟨a, ?_, hg.symm⟩⟩
    show f a ∈ Z
    rw [← Completion.proj_branchPlane (p := p) a, ha]
    exact hx
  let N : SubMulAction G B :=
    { carrier := q ⁻¹' endCompl p
      smul_mem' := fun g x hx => by rwa [mem_preimage, hqg] }
  obtain ⟨cN, mN, hend⟩ := exists_smooth_endCompl C hf hcone hp hΦ hΦp hΦr
  let qN : N → endCompl p := (endCompl p).restrictPreimage q
  have hqN : IsLocalHomeomorph qN := (hq.isCoveringMap.restrictPreimage _).isLocalHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N := hqN.pullbackChartedSpace
  have : IsManifold (𝓡 4) ∞ N := hqN.isManifold_pullbackChartedSpace (𝓡 4) ∞
  have hqd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ qN :=
    hqN.isLocalDiffeomorph_pullbackChartedSpace (𝓡 4) ∞
  have hZo : IsOpen Zᶜ := hZ.isClosed.isOpen_compl
  have : LocallyCompactSpace ↥Zᶜ := hZo.locallyCompactSpace
  have hsigma : IsSigmaCompact (q ⁻¹' endCompl p) :=
    ⟨fun n => (Completion.proj ∘ q) ⁻¹' (Subtype.val '' compactCovering ↥Zᶜ n),
      fun n => hP.isCompact_preimage ((isCompact_compactCovering _ n).image continuous_subtype_val),
      by rw [← preimage_iUnion, ← image_iUnion, iUnion_compactCovering, image_univ,
        Subtype.range_coe]; rfl⟩
  have : SigmaCompactSpace N := isSigmaCompact_iff_sigmaCompactSpace.1 hsigma
  refine ⟨N, inferInstance, inferInstanceAs (T2Space ↥(q ⁻¹' endCompl p)), inferInstance,
    inferInstance, inferInstance, inferInstance, fun g => ?_, Subtype.val,
    ((hf.isClosed_range.inter isClosed_closedBall).isOpen_compl.preimage
      (Completion.continuous_proj.comp q.continuous)).isOpenEmbedding_subtypeVal,
    fun _ _ => rfl, Subtype.range_coe, fun ε hε => ?_⟩
  · have hc : Continuous (g • · : N → N) :=
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
    refine (hqd.contMDiff_comp_iff_left hc).1 ?_
    rw [show qN ∘ (g • ·) = qN from funext fun x => Subtype.ext (hqg g x.1)]
    exact hqd.contMDiff
  · have hmem : ∀ a, ε a ∈ N := fun a => by
      show q (ε a) ∈ endCompl p
      rw [hε]
      exact apply_mem_endCompl C hΦp _
    let e' : S × ℝ → N := fun a => ⟨ε a, hmem a⟩
    refine ⟨e', fun a => ?_, fun _ => rfl⟩
    refine IsLocalDiffeomorphAt.of_comp_left (ε.continuous.subtype_mk _).continuousAt
      (hqd (e' a)) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (((hπ a.1).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph a.2)).comp _ _
        (hend _)) (Eventually.of_forall fun z => Subtype.ext (hε z.1 z.2).symm)

end CassonGordon

end
