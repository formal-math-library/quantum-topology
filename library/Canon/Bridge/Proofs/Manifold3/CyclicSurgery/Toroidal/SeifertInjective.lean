/-
Tori which stay injective in the filled piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Filling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutFilling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Near
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBandSplitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tori which stay injective in the filled piece

If every inner torus of the piece stays injective in some quotient of the group of the piece in
which the slope dies, the tori are injective in the filled piece.  They are injective in their far
sides, so they are injective in the filling of the manifold, whose group then is not cyclic.

## Main results

* `Manifold3.CyclicSurgery.TorusSplit.not_isCyclic_filling_of_injective`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3.CyclicSurgery

/-- A loop of a product with a discrete space stays in its slice. -/
theorem map_prodMk_map_snd {K Y : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace Y] (i : K) (a : Y) (g : FundamentalGroup (K × Y) (i, a)) :
    map (⟨fun y => (i, y), by fun_prop⟩ : C(Y, K × Y)) a (map ContinuousMap.snd (i, a) g) = g := by
  induction g using Path.Homotopic.Quotient.ind with | mk l =>
  refine congrArg qmk (Path.ext (funext fun t => Prod.ext ?_ rfl))
  show i = (l t).1
  refine (congrArg Prod.fst l.source).symm.trans ?_
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun u => (l u).1) (continuous_fst.comp l.continuous)

/-- On a path connected space injectivity on fundamental groups at one point gives it at all. -/
theorem injective_map_of_injective_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y)) {x : X} (h : Injective (map f x)) (y : X) :
    Injective (map f y) := by
  let p := PathConnectedSpace.somePath y x
  intro a b hab
  refine (fundamentalGroupMulEquivOfPath p).injective (h ?_)
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hab]

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {TM : BoundaryTori M 1}
  {P : Type} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [CompactSpace P]
  [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] [IsManifold (𝓡∂ 3) ∞ P]
  {k : ℕ} {T : BoundaryTori P (k + 1)}

omit [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M]
  [T2Space P] [SecondCountableTopology P] [CompactSpace P] [ConnectedSpace P]
  [IsManifold (𝓡∂ 3) ∞ P] in
/-- The collars of the tori of a split are disjoint at small heights. -/
theorem TorusSplit.exists_disjoint_heights (S : TorusSplit TM T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i l, i ≠ l → ∀ x y s t, |s| < δ → |t| < δ →
      S.collar i (x, s) ≠ S.collar l (y, t) := by
  have hzero : ∀ i l, i ≠ l → ∀ x, S.collar i (x, 0) ∉
      S.collar l '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    rintro i l hil x ⟨⟨y, t⟩, -, h⟩
    have hi : S.collar l (y, t) ∈ S.far i := h ▸ (S.collar_mem_far_iff i (x, 0)).2 le_rfl
    rcases lt_or_ge t 0 with ht | ht
    · -- heights above zero of the one collar would lie below zero in the other
      have hU : IsOpen (S.collar i ⁻¹' (S.collar l '' {p | p.2 < 0})) :=
        ((S.isOpenEmbedding_collar l).isOpenMap _ (isOpen_Iio.preimage continuous_snd)).preimage
          (S.isOpenEmbedding_collar i).continuous
      obtain ⟨U, V, -, hV, hxU, h0V, hUV⟩ := isOpen_prod_iff.1 hU x 0 ⟨(y, t), ht, h⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
      obtain ⟨q, hq, hqe⟩ := hUV (⟨hxU, hball (by
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)⟩ : (x, ε / 2) ∈ U ×ˢ V)
      have h' := (S.collar_mem_range_iff l q).2 hq.le
      rw [hqe, S.collar_mem_range_iff] at h'
      linarith
    · exact disjoint_left.1 (S.pairwise_disjoint_far hil) hi ((S.collar_mem_far_iff l (y, t)).2 ht)
  have hopen : ∀ i, IsOpen (⋂ l ∈ ({i}ᶜ : Set (Fin k)),
      S.collar i ⁻¹' (S.collar l '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ) := fun i =>
    (toFinite _).isOpen_biInter fun l _ =>
      (((isCompact_univ.prod isCompact_Icc).image
        (S.isOpenEmbedding_collar l).continuous).isClosed.isOpen_compl).preimage
          (S.isOpenEmbedding_collar i).continuous
  have hδ : ∀ i : Fin k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x s, |s| < δ → ∀ l ≠ i,
      S.collar i (x, s) ∉ S.collar l '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    intro i
    obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : ℝ))) (hopen i) (by
        rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩
        exact mem_iInter₂.2 fun l hl => hzero i l (Ne.symm hl) x)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x s hs l hl
    exact mem_iInter₂.1 (hUV (⟨hU (mem_univ x), hball (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs]
      exact hs.trans hδ.2)⟩ : (x, s) ∈ U ×ˢ V)) l hl
  obtain ⟨δ, hδ', hδ0, hδ1⟩ :=
    ((Filter.eventually_all.2 hδ).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨δ, hδ0, fun i l hil x y s t hs ht h => hδ' i x s hs l (Ne.symm hil) ?_⟩
  exact ⟨(y, t), ⟨mem_univ _, abs_le.1 (ht.le.trans hδ1)⟩, h.symm⟩

omit [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace P] [IsManifold (𝓡∂ 3) ∞ P] in
/-- **All tori injective.** If each inner torus of the piece is injective in a quotient of the
group of the piece in which the slope dies, and in its far side, the filling has no cyclic
group. -/
theorem TorusSplit.not_isCyclic_filling_of_injective
    (S : TorusSplit TM T) (hk : 1 ≤ k) (hfar : ∀ i x, Injective (map (S.farTorus i) x))
    {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hinj : ∀ j : Fin k, ∃ (G : Type) (_ : Group G)
      (ψ : FundamentalGroup P (boundaryTorusMap T 0 (1, 1)) →* G)
      (γ : Path (boundaryTorusMap T 0 (1, 1)) (boundaryTorusMap T j.succ (1, 1))),
      ψ (torusClassHom (boundaryTorusMap T 0) (Multiplicative.ofAdd r)) = 1 ∧
        Injective (ψ.comp (boundaryClassHom T j.succ γ)))
    {W : Type} [TopologicalSpace W]
    (hW : IsDehnFilling M (fun _ : Unit => range (TM.torus 0)) (fun _ => TM.curve 0 r.1 r.2) W)
    (w₀ : W) : ¬ IsCyclic (FundamentalGroup W w₀) := by
  classical
  intro hcyc
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace
    (n := 3) (X := M)).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace
    (n := 3) (X := P)).locallyPathConnectedSpace
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨j, g, hg⟩ := hW.exists_gluing
  obtain ⟨hWc, -, -⟩ := TM.fillingMap_of_gluing 0 hr hW hg
  have : T2Space W := hg.t2Space
  have hj := hg.1
  -- the filled piece and its tori
  let Q : Set W := j '' range S.incl ∪ range (g ())
  have hQ : IsClosed Q :=
    (hj.isClosedMap _ S.isClosedEmbedding_incl.isClosed_range).union (hg.2.1 ()).isClosed_range
  let jQ : C(P, Q) := ⟨fun p => ⟨j (S.incl p), Or.inl (mem_image_of_mem j (mem_range_self p))⟩,
    (hj.continuous.comp S.incl.continuous).subtype_mk _⟩
  let g' : Unit → closedBall (0 : ℂ) 1 × Circle → Q := fun _ x =>
    ⟨g () x, Or.inr (mem_range_self x)⟩
  have hgQ : IsDehnFillingGluing jQ g' (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r.1 r.2) := by
    refine ⟨(hQ.isClosedEmbedding_subtypeVal.of_comp_iff).1 (hj.comp S.isClosedEmbedding_incl),
      fun _ => (hQ.isClosedEmbedding_subtypeVal.of_comp_iff).1 (hg.2.1 ()),
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
      fun _ u => ?_⟩
    · refine eq_univ_of_forall fun y => ?_
      rcases y.2 with ⟨_, ⟨p, rfl⟩, h⟩ | ⟨x, h⟩
      · exact Or.inl ⟨p, Subtype.ext h⟩
      · exact Or.inr (mem_iUnion.2 ⟨(), x, Subtype.ext h⟩)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨p, rfl⟩, x, hx⟩
        obtain ⟨z, hz⟩ := (hg.preimage_range ()).subset
          (show j (S.incl p) ∈ range (g ()) from ⟨x, congrArg Subtype.val hx⟩)
        refine ⟨p, ⟨z, S.isClosedEmbedding_incl.injective ?_⟩, rfl⟩
        exact (S.incl_torus_zero z).trans hz
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨x, hx⟩ := (hg.preimage_range ()).superset (mem_range_self z)
        exact ⟨mem_range_self _, x, Subtype.ext (hx.trans (congrArg j (S.incl_torus_zero z).symm))⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hg.2.2.2.2.2.1 ()).subset (mem_image_of_mem (g ()) hx)
        exact ⟨T.torus 0 z, mem_range_self z,
          Subtype.ext ((congrArg j (S.incl_torus_zero z)).trans hz)⟩
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨x, hx, hxz⟩ := (hg.2.2.2.2.2.1 ()).superset
          (mem_image_of_mem j (mem_range_self z))
        exact ⟨x, hx, Subtype.ext (hxz.trans (congrArg j (S.incl_torus_zero z).symm))⟩
    · exact Subtype.ext ((hg.2.2.2.2.2.2 () u).trans (congrArg j (S.incl_torus_zero _).symm))
  have hsub : range (T.torus 0) ⊆ TopManifold.boundary 3 P := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact subset_iUnion (fun i => range (T.torus i)) 0
  have hfill : IsDehnFilling P (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r.1 r.2) Q :=
    hgQ.isDehnFilling TopManifold.IsTopologicalManifold.of_chartedSpace fun _ =>
      exists_eq_component_of_torus (T.isEmbedding 0).continuous (T.isEmbedding 0).injective hsub
  obtain ⟨-, -, hker⟩ := T.fillingMap_of_gluing 0 hr hfill hgQ
  have hinjQ : ∀ (i : Fin k) a, Injective (map (jQ.comp (boundaryTorusMap T i.succ)) a) := by
    intro i
    obtain ⟨G, _, ψ, γ, hψr, hψ⟩ := hinj i
    refine injective_map_of_injective_map _ (x := (1, 1))
      ((injective_iff_map_eq_one _).2 fun z hz => ?_)
    obtain ⟨s, rfl⟩ := exists_slopeClass_eq z
    have hkills : Canon.KillsLoopsThrough ψ
        ((boundaryTorusMap T 0).comp (circlesCurve r.1 r.2)) := by
      refine killsLoopsThrough_of_slopeClass (boundaryTorusMap T 0) r (Path.refl _) ψ ?_
      rw [Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
      exact hψr
    have h1 : (ψ.comp (boundaryClassHom T i.succ γ)) (Multiplicative.ofAdd s) = 1 := by
      refine (hker _).2 ψ hkills ?_
      show map jQ _ (boundaryClassHom T i.succ γ (Multiplicative.ofAdd s)) = 1
      refine (fundamentalGroupMulEquivOfPath (γ.map jQ.continuous)).injective ?_
      rw [map_one, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      show map jQ _ (fundamentalGroupMulEquivOfPath γ
        ((fundamentalGroupMulEquivOfPath γ).symm _)) = 1
      rw [MulEquiv.apply_symm_apply, torusClassHom_ofAdd]
      exact (FundamentalGroup.map_comp_apply jQ (boundaryTorusMap T i.succ) _ _).symm.trans hz
    rw [← map_one (ψ.comp (boundaryClassHom T i.succ γ))] at h1
    rw [show s = 0 from Multiplicative.ofAdd.injective (hψ h1)]
    exact map_one (FundamentalGroup.torusEquiv (1 : Circle) 1).symm
  -- the collared tori in the filling
  have hbdM := TM.boundary_eq_range.symm
  have hU : IsOpen ((⋃ _ : Unit, range (TM.torus 0))ᶜ : Set M) :=
    (isClosed_iUnion_of_finite hg.isClosed_torus).isOpen_compl
  have hcol : ∀ i, IsOpenEmbedding (j ∘ S.collar i) := fun i => by
    let e₁ : (Circle × Circle) × ℝ → ((⋃ _ : Unit, range (TM.torus 0))ᶜ : Set M) :=
      fun x => ⟨S.collar i x, fun h =>
        (hbdM ▸ (S.isTorusCut_near i).notMem_boundary x) (by rwa [iUnion_const] at h)⟩
    exact hg.isOpenEmbedding_compl.1.comp
      (IsOpenEmbedding.of_comp e₁ hU.isOpenEmbedding_subtypeVal (S.isOpenEmbedding_collar i) :
        IsOpenEmbedding e₁)
  obtain ⟨δ, hδ0, hδ⟩ := S.exists_disjoint_heights
  let ρ : ℝ → ℝ := fun t => δ / Real.pi * Real.arctan t
  have hρ : IsOpenEmbedding ρ := (Homeomorph.mulLeft₀ (δ / Real.pi)
    (div_ne_zero hδ0.ne' Real.pi_ne_zero)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        Real.tanOrderIso.toHomeomorph.symm.isOpenEmbedding)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρlt : ∀ t, |ρ t| < δ := fun t => by
    have h1 : |Real.arctan t| < Real.pi := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos],
        by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩
    rw [abs_mul, abs_of_pos (div_pos hδ0 Real.pi_pos), div_mul_eq_mul_div,
      div_lt_iff₀ Real.pi_pos]
    exact mul_lt_mul_of_pos_left h1 hδ0
  have hρmono : StrictMono ρ :=
    Real.arctan_strictMono.const_mul (div_pos hδ0 Real.pi_pos)
  let core : C(Fin k × (Circle × Circle), W) := ⟨fun z => j (S.incl (T.torus z.1.succ z.2)),
    hj.continuous.comp (S.incl.continuous.comp
      (continuous_prod_of_discrete_left.2 fun i => (T.isEmbedding i.succ).continuous))⟩
  have hcore : IsClosedEmbedding core := by
    refine core.continuous.isClosedEmbedding fun z z' h => ?_
    obtain ⟨i, a⟩ := z
    obtain ⟨i', a'⟩ := z'
    have h' := S.isClosedEmbedding_incl.injective (hj.injective h)
    by_cases hii : i.succ = i'.succ
    · obtain rfl := Fin.succ_injective _ hii
      exact Prod.ext rfl ((T.isEmbedding _).injective h')
    · exact absurd (h' ▸ mem_range_self a) (disjoint_left.1 (T.disjoint (Ne.symm hii))
        (mem_range_self a'))
  let hE : Fin k × (Circle × Circle) ≃ₜ range core := hcore.isEmbedding.toHomeomorph
  let col : (Fin k × (Circle × Circle)) × ℝ → W := fun p => j (S.collar p.1.1 (p.1.2, ρ p.2))
  have hcolc : Continuous col := by
    have hsc : Continuous fun q : Fin k × ((Circle × Circle) × ℝ) => S.collar q.1 q.2 :=
      continuous_prod_of_discrete_left.2 fun i => (S.isOpenEmbedding_collar i).continuous
    exact hj.continuous.comp (hsc.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (hρ.continuous.comp continuous_snd))))
  have hcolo : IsOpenEmbedding col := by
    refine .of_continuous_injective_isOpenMap hcolc (fun p p' h => ?_) fun U hUo => ?_
    · obtain ⟨⟨i, a⟩, t⟩ := p
      obtain ⟨⟨i', a'⟩, t'⟩ := p'
      have h' := hj.injective h
      obtain rfl : i = i' := by_contra fun hii => hδ i i' hii a a' _ _ (hρlt t) (hρlt t') h'
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 ((S.isOpenEmbedding_collar i).injective h')
      obtain rfl : a = a' := h1
      obtain rfl : t = t' := hρ.injective h2
      rfl
    · have e : col '' U = ⋃ i, (j ∘ S.collar i) ''
          (Prod.map id ρ '' ((fun q : (Circle × Circle) × ℝ => ((i, q.1), q.2)) ⁻¹' U)) := by
        ext w
        constructor
        · rintro ⟨⟨⟨i, a⟩, t⟩, h, rfl⟩
          exact mem_iUnion.2 ⟨i, (a, ρ t), ⟨(a, t), h, rfl⟩, rfl⟩
        · intro hw
          obtain ⟨i, _, ⟨⟨a, t⟩, h, rfl⟩, rfl⟩ := mem_iUnion.1 hw
          exact ⟨((i, a), t), h, rfl⟩
      rw [e]
      exact isOpen_iUnion fun i => (hcol i).isOpenMap _
        ((IsOpenEmbedding.id.prodMap hρ).isOpenMap _ (hUo.preimage (by fun_prop)))
  have hcol0 : ∀ z, col (z, 0) = core z := fun z => by
    show j (S.collar z.1 (z.2, ρ 0)) = _
    rw [hρ0, S.collar_zero]
    rfl
  let C : Canon.TwoSidedCut W :=
    { surface := range core
      collar := col ∘ Prod.map hE.symm id
      isCompact := isCompact_range core.continuous
      isOpenEmbedding := hcolo.comp (hE.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)
      collar_zero := fun y => (hcol0 _).trans (congrArg Subtype.val (hE.apply_symm_apply y)) }
  -- the far sides
  let F : Set W := ⋃ l, j '' S.far l
  have hF : IsClosed F := isClosed_iUnion_of_finite fun l => hj.isClosedMap _ (S.isClosed_far l)
  have hFQ : F ∪ Q = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases hg.2.2.2.1.symm.subset (mem_univ y) with ⟨x, rfl⟩ | hy
    · rcases S.range_union_far.symm.subset (mem_univ x) with h | h
      · exact Or.inr (Or.inl (mem_image_of_mem j h))
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨l, mem_image_of_mem j hl⟩)
    · obtain ⟨_, hy⟩ := mem_iUnion.1 hy
      exact Or.inr (Or.inr hy)
  have hsurf : C.surface ⊆ F ∩ Q := by
    rintro _ ⟨⟨i, a⟩, rfl⟩
    exact ⟨mem_iUnion.2 ⟨i, mem_image_of_mem j
      ((S.range_inter_far i).superset ⟨_, mem_range_self a, rfl⟩).2⟩,
      Or.inl (mem_image_of_mem j (mem_range_self _))⟩
  have hint : F ∩ Q ⊆ C.surface := by
    rintro y ⟨hyF, hyQ⟩
    obtain ⟨l, x, hx, rfl⟩ := mem_iUnion.1 hyF
    have hxP : x ∈ range S.incl := by
      rcases hyQ with ⟨x', hx', h⟩ | h
      · rwa [← hj.injective h]
      · obtain ⟨z, hz⟩ := (hg.preimage_range ()).subset h
        exact ⟨_, (S.incl_torus_zero z).trans hz⟩
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (S.range_inter_far l).subset ⟨hxP, hx⟩
    exact ⟨(l, a), rfl⟩
  have hnice : ∀ y : W, ∀ O ∈ 𝓝 y,
      ∃ N : Set W, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := fun y O hO => by
    obtain ⟨N, hNO, hN, hyN, hNs⟩ :=
      hW.isTopologicalManifold_filling.toOther.exists_isSimplyConnected_nhds y O hO
    exact ⟨N, hN, hyN, hNO, hNs⟩
  -- a torus is injective in a side as soon as it is so in the piece of the side around it
  have hside : ∀ {A : Set W} (h : C.surface ⊆ A),
      (∀ i a, Injective (map ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(C.surface, A)).comp
        ((hE : C(Fin k × (Circle × Circle), range core)).comp ⟨fun b => (i, b), by fun_prop⟩))
          a)) →
      ∀ y, Injective (map (⟨Set.inclusion h, continuous_inclusion h⟩ : C(C.surface, A)) y) := by
    intro A h hA y
    obtain ⟨⟨i, a⟩, rfl⟩ := hE.surjective y
    refine (injective_iff_map_eq_one _).2 fun z hz => ?_
    obtain ⟨z, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective hE (i, a)).2 z
    rw [← map_prodMk_map_snd i a z] at hz ⊢
    have hq : map ContinuousMap.snd (i, a) z = 1 := by
      refine hA i a (((FundamentalGroup.map_comp_apply _ _ _ _).trans ?_).trans (map_one _).symm)
      exact (congrArg _ (FundamentalGroup.map_comp_apply _ _ _ _)).trans hz
    exact (congrArg (map (hE : C(Fin k × (Circle × Circle), range core)) (i, a))
      ((congrArg _ hq).trans (map_one _))).trans (map_one _)
  have hinjF : ∀ y, Injective (map (⟨Set.inclusion (hsurf.trans inter_subset_left),
      continuous_inclusion _⟩ : C(C.surface, F)) y) := by
    refine hside _ fun i a => ?_
    let jinv := hj.isEmbedding.toHomeomorph
    -- the other far sides go to a point
    let Z : Set F := Subtype.val ⁻¹' (j '' S.far i)
    have hZc : IsClosed Z := (hj.isClosedMap _ (S.isClosed_far i)).preimage continuous_subtype_val
    have hZo : IsOpen Z := by
      rw [show Z = (Subtype.val ⁻¹' ⋃ l ∈ ({i}ᶜ : Set (Fin k)), j '' S.far l)ᶜ from by
        ext ⟨w, hw⟩
        constructor
        · rintro ⟨x, hx, hxw⟩ hwl
          obtain ⟨l, hl, x', hx', hxw'⟩ := mem_iUnion₂.1 hwl
          rw [← hj.injective (hxw'.trans hxw.symm)] at hx
          exact disjoint_left.1 (S.pairwise_disjoint_far hl) hx' hx
        · intro hw'
          obtain ⟨l, hl⟩ := mem_iUnion.1 hw
          by_cases h : l = i
          · subst h
            exact hl
          · exact absurd (mem_iUnion₂.2 ⟨l, h, hl⟩) hw']
      exact (((toFinite _).isClosed_biUnion fun l _ => hj.isClosedMap _ (S.isClosed_far l)).preimage
        continuous_subtype_val).isOpen_compl
    have hmemr : ∀ w : Z, (w.1 : W) ∈ range j := fun w => image_subset_range _ _ w.2
    have hmem : ∀ w : Z, jinv.symm ⟨w.1, hmemr w⟩ ∈ S.far i := fun w => by
      obtain ⟨x, hx, hxw⟩ := w.2
      rwa [show (⟨w.1.1, hmemr w⟩ : range j) = jinv x from Subtype.ext hxw.symm,
        jinv.symm_apply_apply]
    let R₀ : C(Z, S.far i) := ⟨fun w => ⟨_, hmem w⟩, (jinv.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
    let R : F → S.far i := fun w => if h : w ∈ Z then R₀ ⟨w, h⟩ else S.farTorus i (1, 1)
    have hR : Continuous R := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      by_cases hw : w ∈ Z
      · refine ContinuousOn.continuousAt ?_ (hZo.mem_nhds hw)
        refine continuousOn_iff_continuous_domRestrict.2 (R₀.continuous.congr fun z => ?_)
        show _ = R z.1
        simp only [R]
        rw [dif_pos z.2]
      · refine ContinuousAt.congr (f := fun _ => S.farTorus i (1, 1)) continuousAt_const ?_
        filter_upwards [hZc.isOpen_compl.mem_nhds hw] with z hz
        show S.farTorus i (1, 1) = R z
        simp only [R]
        rw [dif_neg hz]
    refine Canon.fundamentalGroup_map_injective_of_comp (g := (⟨R, hR⟩ : C(F, S.far i))) ?_
    rw [show (⟨R, hR⟩ : C(F, S.far i)).comp _ = S.farTorus i from ContinuousMap.ext fun b => by
      have hm : j (S.incl (T.torus i.succ b)) ∈ j '' S.far i :=
        mem_image_of_mem j ((S.range_inter_far i).superset ⟨_, mem_range_self b, rfl⟩).2
      show R ⟨j (S.incl (T.torus i.succ b)), _⟩ = S.farTorus i b
      refine (dif_pos (show (⟨j (S.incl (T.torus i.succ b)), _⟩ : F) ∈ Z from hm)).trans
        (Subtype.ext ?_)
      show jinv.symm _ = S.collar i (b, 0)
      rw [S.collar_zero]
      exact jinv.symm_apply_eq.2 rfl]
    exact hfar i a
  have hinjP : ∀ y, Injective (map (⟨Set.inclusion (hsurf.trans inter_subset_right),
      continuous_inclusion _⟩ : C(C.surface, Q)) y) := by
    refine hside _ fun i a => ?_
    exact hinjQ i a
  -- a torus would be injective in a cyclic group
  let i₀ : Fin k := ⟨0, hk⟩
  have hρsign : ∀ t, (0 ≤ t → 0 ≤ ρ t) ∧ (t ≤ 0 → ρ t ≤ 0) := fun t =>
    ⟨fun ht => hρ0 ▸ hρmono.monotone ht, fun ht => hρ0 ▸ hρmono.monotone ht⟩
  have hW' := _root_.CyclicSurgery.injective_map_of_sides hnice C hF hQ hFQ hsurf hint
    (fun y t ht => mem_iUnion.2 ⟨_, mem_image_of_mem j
      ((S.collar_mem_far_iff _ _).2 ((hρsign t).1 ht))⟩)
    (fun y t ht => Or.inl (mem_image_of_mem j
      ((S.collar_mem_range_iff _ _).2 ((hρsign t).2 ht))))
    hinjF hinjP (hE (i₀, (1, 1)))
  have : IsCyclic (FundamentalGroup W (core (i₀, (1, 1)))) :=
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath w₀ _)).isCyclic.1 hcyc
  let ι₀ : C(Circle × Circle, Fin k × (Circle × Circle)) := ⟨fun b => (i₀, b), by fun_prop⟩
  have hι₀ : Injective (map ι₀ ((1 : Circle), (1 : Circle))) :=
    FundamentalGroup.map_injective_of_comp_eq_id _ ContinuousMap.snd (ContinuousMap.ext fun _ => rfl) _
  have hci : Injective (map core (i₀, (1, 1))) := fun u u' huu => by
    refine (FundamentalGroup.map_homeomorph_bijective hE (i₀, (1, 1))).1 (hW' ?_)
    exact ((FundamentalGroup.map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ :
      C(C.surface, W)) (hE : C(Fin k × (Circle × Circle), range core)) _ u).symm.trans huu).trans
        (FundamentalGroup.map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, W))
          (hE : C(Fin k × (Circle × Circle), range core)) _ u')
  exact IsTorusCut.not_injective_torus (1 : Circle) 1
    (G := FundamentalGroup W (core (i₀, (1, 1))))
    ((map core (i₀, (1, 1))).comp (map ι₀ (1, 1))) fun a b h => hι₀ (hci h)

end Manifold3.CyclicSurgery
