/-
A smooth level band parallel to a given band of the boundary.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BoundaryBand
import Canon.Bridge.Proofs.AnnulusLemma.CylinderCurve
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Smooth levels for bands

A band of the boundary need not have smooth circles. A regular level of a smooth approximation of
its height meets the band between two of its circles in a curve that goes once round it, and the
product neighbourhood of the level over a collar of that curve is a smooth level of a band round
the curve.

## Main results

* `AnnulusLemma.fromPath_mem_zpowers_of_range`: loops in an embedded thickened circle.
* `AnnulusLemma.exists_bandLevel_of_height`: one in the separating layer of a height function.
* `AnnulusLemma.exists_bandLevel`: a band parallel to a given one with a smooth level.
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (IsSmoothTwoSidedSurface manifoldBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- The loops in an embedded product of the circle with a simply connected space are powers of
the circle. -/
theorem fromPath_mem_zpowers_of_range {C : Type*} [TopologicalSpace C] [SimplyConnectedSpace C]
    (Φ : C(Circle × C, X)) (hΦ : IsEmbedding Φ) (c₀ : C) (γ : Path (Φ (1, c₀)) (Φ (1, c₀)))
    (hγ : ∀ u, γ u ∈ range Φ) :
    FundamentalGroup.fromPath (qmk γ) ∈ Subgroup.zpowers
      (Canon.curveClass (Φ.comp ((ContinuousMap.id Circle).prodMk (.const Circle c₀)))) := by
  let i : C(Circle, Circle × C) := (ContinuousMap.id Circle).prodMk (.const Circle c₀)
  let f : C(unitInterval, range Φ) := ⟨fun u => ⟨γ u, hγ u⟩, by fun_prop⟩
  let g : unitInterval → Circle × C := fun u => hΦ.toHomeomorph.symm (f u)
  have hg : ∀ u, Φ (g u) = γ u := fun u =>
    congrArg Subtype.val (hΦ.toHomeomorph.apply_symm_apply (f u))
  let l : Path ((1 : Circle), c₀) (1, c₀) :=
    ⟨⟨g, by fun_prop⟩, hΦ.injective ((hg 0).trans γ.source), hΦ.injective ((hg 1).trans γ.target)⟩
  have hl : γ = l.map Φ.continuous := Path.ext (funext fun u => (hg u).symm)
  obtain ⟨n, hn⟩ := Canon.exists_zpow_circlePath
    (FundamentalGroup.map (ContinuousMap.fst : C(Circle × C, Circle)) (1, c₀)
      (FundamentalGroup.fromPath (qmk l)))
  refine ⟨n, ?_⟩
  have h2 : ∀ k, FundamentalGroup.map Φ (1, c₀) (FundamentalGroup.map i 1 k) =
      FundamentalGroup.map (Φ.comp i) 1 k := fun k => by
    induction k using Path.Homotopic.Quotient.ind with | mk l => rfl
  let l' : Path ((1 : Circle), c₀) (1, c₀) := (l.map continuous_fst).map i.continuous
  have hfac : qmk l = qmk l' := by
    rw [← Path.Homotopic.prod_projLeft_projRight (qmk l),
      ← Path.Homotopic.prod_projLeft_projRight (qmk l')]
    congr 1
    exact Subsingleton.elim _ _
  show Canon.curveClass (Φ.comp i) ^ n = FundamentalGroup.fromPath (qmk γ)
  rw [hl]
  refine Eq.symm ((congrArg (FundamentalGroup.map Φ (1, c₀)) hfac).trans
    ((h2 (FundamentalGroup.map (ContinuousMap.fst : C(Circle × C, Circle)) (1, c₀)
      (FundamentalGroup.fromPath (qmk l)))).trans ?_))
  refine (congrArg (FundamentalGroup.map (Φ.comp i) 1) hn).trans ?_
  exact map_zpow _ _ n

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X]

/-- **A band with a smooth level in a separating layer of a band**: when `F` is at most `-1` at
height `0` and at least `1` at height `1`, the image of the layer `|F| < 1` holds a band with a
smooth level whose core has the class of that of the band up to sign. -/
theorem exists_bandLevel_of_height (η₀ : C(Circle × ℝ, X)) (hη₀ : IsEmbedding η₀)
    (hη₀B : range η₀ ⊆ manifoldBoundary 3 X)
    (hη₀o : IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 X)))
    (F₀ : C(Circle × ℝ, ℝ)) (hF0 : ∀ z, F₀ (z, 0) ≤ -1) (hF1 : ∀ z, 1 ≤ F₀ (z, 1)) :
    ∃ (η : C(Circle × ℝ, X)) (U : Set X) (σ : X → ℝ) (φ : ℝ → ℝ)
      (α : Path (η₀ (1, 0)) (η (1, 0))), IsEmbedding η ∧ range η ⊆ η₀ '' {z | |F₀ z| < 1} ∧
        IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)) ∧ IsBandLevel η U σ φ ∧
        (∀ u, α u ∈ range η₀) ∧
        (FundamentalGroup.fromPath (((qmk α).trans (coreClass η).toPath).trans (qmk α).symm) =
            coreClass η₀ ∨
          FundamentalGroup.fromPath (((qmk α).trans (coreClass η).toPath).trans (qmk α).symm) =
            (coreClass η₀)⁻¹) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  let κ₀ : C(↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1), X) := ⟨fun z => η₀ z.1, by fun_prop⟩
  have hκ₀ : IsClosedEmbedding κ₀ := κ₀.continuous.isClosedEmbedding fun a b h =>
    Subtype.ext (hη₀.injective h)
  -- a regular level of the smoothed height
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' hκ₀
    (⟨fun z => F₀ z.1, by fun_prop⟩ : C(↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1), ℝ))
  have hFη : ∀ z : Circle × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → F (η₀ z) = F₀ z := fun z hz =>
    congrFun hF ⟨z, trivial, hz⟩
  obtain ⟨g, hg, -⟩ := F.continuous.exists_contMDiff_approx (𝓡∂ 3) ⊤
    (continuous_const (y := (1 / 4 : ℝ))) fun _ => by norm_num
  obtain ⟨c, hc, hS⟩ := Canon.exists_isSmoothTwoSidedSurface_level (M := X) isOpen_univ
    g.contMDiff.contMDiffOn (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
    (isClosed_univ.inter (isClosed_Icc.preimage g.contMDiff.continuous)).isCompact
  set S : Set X := {x ∈ univ | g x = c}
  let G : C(Circle × ℝ, ℝ) := ⟨fun z => g (η₀ z), g.contMDiff.continuous.comp η₀.continuous⟩
  have hG0 : ∀ z, G (z, 0) < c := fun z => by
    have h := (abs_lt.1 (show |g (η₀ (z, 0)) - F (η₀ (z, 0))| < 1 / 4 from hg _)).2
    rw [hFη (z, 0) (by norm_num)] at h
    show g (η₀ (z, 0)) < c
    linarith [hc.1, hF0 z]
  have hG1 : ∀ z, c < G (z, 1) := fun z => by
    have h := (abs_lt.1 (show |g (η₀ (z, 1)) - F (η₀ (z, 1))| < 1 / 4 from hg _)).1
    rw [hFη (z, 1) (by norm_num)] at h
    show c < g (η₀ (z, 1))
    linarith [hc.2, hF1 z]
  have hGS : ∀ z, G z = c ↔ η₀ z ∈ S := fun z => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  obtain ⟨P, hPo, hP⟩ : ∃ P : Set X, IsOpen P ∧
      Subtype.val ⁻¹' P = (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 X)) :=
    isOpen_induced_iff.1 hη₀o
  have hmemP : ∀ x ∈ manifoldBoundary 3 X, x ∈ P ↔ x ∈ range η₀ := fun x hx =>
    Set.ext_iff.1 hP ⟨x, hx⟩
  obtain ⟨O, hO, hO'⟩ := hη₀.isInducing.isOpen_iff.1
    (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : Circle × ℝ | |F₀ z| < 1})
  have hlayer : ∀ u : Circle × ℝ, u.2 ∈ Icc (0 : ℝ) 1 → G u = c → η₀ u ∈ O := fun u hu hu' => by
    refine (Set.ext_iff.1 hO' u).2 (show |F₀ u| < 1 from ?_)
    have h := abs_lt.1 (show |g (η₀ u) - F (η₀ u)| < 1 / 4 from hg _)
    rw [hFη u hu, show g (η₀ u) = c from hu'] at h
    rw [abs_lt]
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- the bands in the cylinder
  let B : Set C(Circle × ℝ, Circle × ℝ) := {b | IsOpenEmbedding b ∧ (∀ z, G (b z) = c ↔ z.2 = 0) ∧
    ∃ (η : C(Circle × ℝ, X)) (U : Set X) (σ : X → ℝ) (φ : ℝ → ℝ), IsEmbedding η ∧
      IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)) ∧ IsBandLevel η U σ φ ∧
      ∀ z, η₀ (b z) = η z ∧ |F₀ (b z)| < 1}
  have hband : ∀ w, G w = c → w.2 ∈ Ioo (0 : ℝ) 1 → ∃ b ∈ B, b (1, 0) = w := by
    intro w hw hw2
    obtain ⟨Φ, σ, φ, hΦ, hφc, hφm, hφ0, hσ, hσφ, hΦB, hΦS, hΦw⟩ :=
      exists_level_band hS ((hGS w).1 hw) (hη₀B (mem_range_self w))
    let o : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩
    let core : Circle → X := fun z => Φ (z, (o, 0))
    -- the core stays between the two circles
    have hcore : ∀ z, core z ∈ η₀ '' (univ ×ˢ Icc (0 : ℝ) 1) := by
      set A : Set X := P ∩ (η₀ '' (univ ×ˢ {(0 : ℝ), 1}))ᶜ
      have hmidopen : IsOpen {u : Circle × ℝ | u.2 ∈ Ioo (0 : ℝ) 1} :=
        isOpen_Ioo.preimage continuous_snd
      obtain ⟨O₁, hO₁, hO₁'⟩ := hη₀.isInducing.isOpen_iff.1 hmidopen
      set M : Set X := η₀ '' (univ ×ˢ Icc (0 : ℝ) 1)
      have hM : IsClosed M := ((isCompact_univ.prod isCompact_Icc).image η₀.continuous).isClosed
      have hcc : IsPreconnected (range core) :=
        (isPreconnected_range (by fun_prop : Continuous core))
      intro z
      by_contra hz
      obtain ⟨x, hx, hx1, hx2⟩ := hcc (P ∩ O₁) Mᶜ (hPo.inter hO₁) hM.isOpen_compl (by
          rintro _ ⟨z', rfl⟩
          by_cases hm : core z' ∈ M
          · obtain ⟨u, ⟨-, hu⟩, hue⟩ := hm
            refine Or.inl ?_
            have huB : η₀ u ∈ manifoldBoundary 3 X := hη₀B (mem_range_self u)
            have hc' : G u = c := (hGS u).2 (hue ▸ (hΦS (z', (o, 0))).2 rfl)
            rw [← hue]
            refine ⟨(hmemP _ huB).2 (mem_range_self u), (Set.ext_iff.1 hO₁' u).2
              ⟨hu.1.lt_of_ne fun e => ?_, hu.2.lt_of_ne fun e => ?_⟩⟩
            · exact (hG0 u.1).ne (by rw [show (u.1, (0 : ℝ)) = u from Prod.ext rfl e]; exact hc')
            · exact (hG1 u.1).ne'
                (by rw [show (u.1, (1 : ℝ)) = u from Prod.ext rfl e.symm]; exact hc')
          · exact Or.inr hm)
        ⟨core 1, mem_range_self 1, by
          show Φ (1, (o, 0)) ∈ P ∩ O₁
          rw [hΦw]
          exact ⟨(hmemP _ (hη₀B (mem_range_self w))).2 (mem_range_self w),
            (Set.ext_iff.1 hO₁' w).2 hw2⟩⟩
        ⟨core z, mem_range_self z, hz⟩
      obtain ⟨z', rfl⟩ := hx
      obtain ⟨u, hu⟩ := (hmemP _ ((hΦB (z', (o, 0))).2 rfl)).1 hx1.1
      have hu' : η₀ u = core z' := hu
      exact hx2 ⟨u, ⟨trivial, Ioo_subset_Icc_self ((Set.ext_iff.1 hO₁' u).1
        (show η₀ u ∈ O₁ from hu' ▸ hx1.2))⟩, hu'⟩
    -- shrink into the band
    let b₀ : C(Circle × ℝ, X) := Φ.comp ⟨fun u => (u.1, (o, u.2)), by fun_prop⟩
    obtain ⟨u, v, -, hv, hcu, hcv, huv⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton ((hPo.inter hO).preimage b₀.continuous)
      (s := (univ : Set Circle)) (t := ({0} : Set ℝ)) fun z hz => by
        obtain ⟨z, r⟩ := z
        obtain rfl : r = 0 := hz.2
        obtain ⟨u, ⟨-, hu⟩, hue⟩ := hcore z
        refine ⟨(hmemP _ ((hΦB _).2 rfl)).2 ⟨u, hue⟩, ?_⟩
        show core z ∈ O
        rw [← hue]
        exact hlayer u hu ((hGS u).2 (hue ▸ (hΦS (z, (o, 0))).2 rfl))
    obtain ⟨j, hj, hjm, hj0, hjv⟩ := exists_shrink (hv.mem_nhds (hcv rfl))
    let Φ' : C(Circle × (Ico (0 : ℝ) 1 × ℝ), X) :=
      Φ.comp ⟨Prod.map id (Prod.map id j),
        continuous_id.prodMap (continuous_id.prodMap hj.continuous)⟩
    have hΦ' : IsOpenEmbedding Φ' :=
      hΦ.comp (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap hj))
    let η : C(Circle × ℝ, X) := Φ'.comp ⟨fun u => (u.1, (o, u.2)), by fun_prop⟩
    have hηe : IsEmbedding η := hΦ'.isEmbedding.comp
      (.of_leftInverse (f := fun p => (p.1, p.2.2)) (fun _ => rfl) (by fun_prop) (by fun_prop))
    have hηB : ∀ u, η u ∈ manifoldBoundary 3 X := fun u => (hΦB _).2 rfl
    have hηr : ∀ u, η u ∈ range η₀ := fun u =>
      (hmemP _ (hηB u)).1 (@huv (u.1, j u.2) ⟨hcu (mem_univ u.1), hjv u.2⟩).1
    have hηO : ∀ u, η u ∈ O := fun u => (@huv (u.1, j u.2) ⟨hcu (mem_univ u.1), hjv u.2⟩).2
    have hUB : range Φ' ∩ manifoldBoundary 3 X = range η := by
      refine Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨mem_range_self _, hηB u⟩)
      rintro _ ⟨⟨p, rfl⟩, hp⟩
      exact ⟨(p.1, p.2.2), congrArg Φ' (Prod.ext rfl
        (Prod.ext (Subtype.ext ((hΦB _).1 hp).symm) rfl))⟩
    have : ContractibleSpace (Ico (0 : ℝ) 1) :=
      (convex_Ico 0 1).contractibleSpace ⟨0, le_rfl, one_pos⟩
    have hlev : IsBandLevel η (range Φ') σ (φ ∘ j) :=
      { isOpen := hΦ'.isOpen_range
        isPathConnected := by
          have : PathConnectedSpace Circle :=
            Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
          exact isPathConnected_range Φ'.continuous
        inter_boundary := hUB
        contMDiffOn := hσ.mono (range_subset_iff.2 fun p => mem_range_self _)
        mem_Ioo := forall_mem_range.2 fun p => by
          show σ (Φ _) ∈ _
          rw [(hσφ _).1]
          exact (hσφ (Prod.map id (Prod.map id j) p)).2
        apply_band := fun u => (hσφ _).1
        continuous := hφc.comp hj.continuous
        strictMono := hφm.comp hjm
        map_zero := by rw [comp_apply, hj0, hφ0]
        loop_mem := fun γ hγ => fromPath_mem_zpowers_of_range Φ' hΦ'.isEmbedding (o, 0) γ hγ }
    have hηo : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)) := by
      convert hΦ'.isOpen_range.preimage continuous_subtype_val using 1
      ext ⟨x, hx⟩
      exact ⟨fun h => (hUB.ge h).1, fun h => hUB.le ⟨h, hx⟩⟩
    let b : Circle × ℝ → Circle × ℝ := fun u => hη₀.toHomeomorph.symm ⟨η u, hηr u⟩
    have hbη : ∀ u, η₀ (b u) = η u := fun u =>
      congrArg Subtype.val (hη₀.toHomeomorph.apply_symm_apply ⟨η u, hηr u⟩)
    have hbc : Continuous b := by fun_prop
    have hbo : IsOpenEmbedding b := by
      refine ⟨.of_comp hbc η₀.continuous ((funext hbη : η₀ ∘ b = η) ▸ hηe), ?_⟩
      convert hΦ'.isOpen_range.preimage η₀.continuous using 1
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        show η₀ (b u) ∈ range Φ'
        rw [hbη]
        exact (hUB.ge (mem_range_self u)).1
      · intro hz
        obtain ⟨u, hu⟩ := hUB.le ⟨hz, hη₀B (mem_range_self z)⟩
        exact ⟨u, hη₀.injective ((hbη u).trans hu)⟩
    refine ⟨⟨b, hbc⟩, ⟨hbo, fun u => ?_, η, range Φ', σ, φ ∘ j, hηe, hηo, hlev,
      fun z => ⟨hbη z, (Set.ext_iff.1 hO' (b z)).1 (show η₀ (b z) ∈ O by rw [hbη]; exact hηO z)⟩⟩,
      ?_⟩
    · show G (b u) = c ↔ _
      rw [hGS, hbη]
      exact (hΦS _).trans (hj.injective.eq_iff' hj0)
    · refine hη₀.injective ((hbη _).trans ?_)
      show Φ (1, (o, j 0)) = η₀ w
      rw [hj0, hΦw]
  obtain ⟨b, hbB, -, hne⟩ := exists_essential_band hG0 hG1 B (fun b hb => ⟨hb.1, hb.2.1⟩) hband
  obtain ⟨hbo, -, η, U, σ, φ, hηe, hηo, hlev, hbη'⟩ := hbB
  have hbη : ∀ z, η₀ (b z) = η z := fun z => (hbη' z).1
  let e : C(Circle, Circle × ℝ) :=
    b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))
  obtain ⟨α, hα⟩ := exists_conj_curveClass e
    (fun z z' h => congrArg Prod.fst (hbo.injective h)) hne
  refine ⟨η, U, σ, φ, (α.map η₀.continuous).cast rfl (hbη (1, 0)).symm, hηe,
    range_subset_iff.2 fun z => ⟨b z, (hbη' z).2, hbη z⟩, hηo, hlev, fun u => mem_range_self _, ?_⟩
  obtain rfl : η = η₀.comp b := ContinuousMap.ext fun z => (hbη z).symm
  have key : qmk (((α.trans (Canon.circlePath.map e.continuous)).trans α.symm).map η₀.continuous) =
      ((qmk (α.map η₀.continuous)).trans (qmk (Canon.circlePath.map
        (η₀.comp e).continuous))).trans (qmk (α.map η₀.continuous)).symm := by
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm]
    rfl
  have hα' : ∀ c', FundamentalGroup.fromPath
      (((qmk α).trans (Canon.curveClass e).toPath).trans (qmk α).symm) = c' →
      qmk (((α.trans (Canon.circlePath.map e.continuous)).trans α.symm).map η₀.continuous) =
        FundamentalGroup.map η₀ ((1 : Circle), (0 : ℝ)) c' := by
    rintro _ rfl
    rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rfl
  rcases hα with h | h
  · exact Or.inl (key.symm.trans (hα' _ h))
  · exact Or.inr ((key.symm.trans (hα' _ h)).trans
      (map_inv (FundamentalGroup.map η₀ ((1 : Circle), (0 : ℝ))) _))

/-- **A band parallel to a given one with a smooth level**: its core is joined to that of the
given band inside it and has its class up to sign. -/
theorem exists_bandLevel (η₀ : C(Circle × ℝ, X)) (hη₀ : IsEmbedding η₀)
    (hη₀B : range η₀ ⊆ manifoldBoundary 3 X)
    (hη₀o : IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 X))) :
    ∃ (η : C(Circle × ℝ, X)) (U : Set X) (σ : X → ℝ) (φ : ℝ → ℝ)
      (α : Path (η₀ (1, 0)) (η (1, 0))), IsEmbedding η ∧ range η ⊆ range η₀ ∧
        IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)) ∧ IsBandLevel η U σ φ ∧
        (∀ u, α u ∈ range η₀) ∧
        (FundamentalGroup.fromPath (((qmk α).trans (coreClass η).toPath).trans (qmk α).symm) =
            coreClass η₀ ∨
          FundamentalGroup.fromPath (((qmk α).trans (coreClass η).toPath).trans (qmk α).symm) =
            (coreClass η₀)⁻¹) := by
  obtain ⟨η, U, σ, φ, α, hη, hsub, h⟩ := exists_bandLevel_of_height η₀ hη₀ hη₀B hη₀o
    ⟨fun z => 2 * z.2 - 1, by fun_prop⟩ (fun z => by norm_num) fun z => by norm_num
  exact ⟨η, U, σ, φ, α, hη, hsub.trans (image_subset_range _ _), h⟩

end AnnulusLemma
