/-
Fillings of carried walls have equivalent models.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.BandSmoothing
import Canon.DefectTQFT.RTDefect.Proofs.Topology.IsotopicPreserves
import Canon.DefectTQFT.RTDefect.Proofs.Topology.Motions
import Canon.DefectTQFT.RTDefect.Proofs.Value.SheetMatch

/-!
# Two fillings of carried walls differ by a diffeomorphism

When a homeomorphism relative to the ends, preserving orientation, carries tame walls to walls,
the models of any two fillings of the two systems over the same marks differ by a diffeomorphism
of the bordisms that keeps the collars, carries sheets to sheets of the same colour, and near the
middles is the product of diffeomorphisms of the sheets with the identity.

## Main results

* `FieldTheoryResults.RTDefect.exists_isBordismEquiv_of_fillings`.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {V V' : BordismB S.surface S'.surface} {W : WallPattern θ V.carrier}
  {W' : WallPattern θ V'.carrier} {Wᵢ : WallPattern θ S.surface.carrier}
  {Wₒ : WallPattern θ S'.surface.carrier} {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ}
  {e : V.carrier ≃ₜ V'.carrier} {F : WallFilling k W a b} {F' : WallFilling k W' a b}
  {η : ℝ} {g : V.carrier ≃ₜ V'.carrier} {σ : Fin F.model.count ≃ Fin F'.model.count}
  {ψ : ∀ i, (F.model.sheet i).carrier ≃ₜ (F'.model.sheet (σ i)).carrier}

/-- A homeomorphism isotopic to the identity relative to a set fixes it. -/
theorem apply_eq_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X} {f : X ≃ₜ X}
    (hf : Canon.IsIsotopicToIdRel A f) {x : X} (hx : x ∈ A) : f x = x := by
  obtain ⟨G, -, -, hG1, hGA⟩ := hf
  exact congrArg Prod.snd ((hG1 x).symm.trans (hGA 1 x hx))

/-- A point of the boundary is a foot of the collars. -/
theorem exists_foot_eq {y : V.carrier} (hy : y ∈ (𝓡∂ (2 + 1)).boundary V.carrier) :
    ∃ v, V.doubleCollar (Manifold.halfLineMk 0, v) = y := by
  rw [← V.range_boundaryMap] at hy
  obtain ⟨v, hv⟩ := hy
  exact ⟨v, (V.doubleCollar_zero v).trans hv⟩

/-- After motions in the bands, a straight match carries thin bands to bands by diffeomorphisms of
the sheets times the identity. -/
theorem exists_bands_motion (hη : 0 < η) (hM : IsStraightMatch e F F' η g σ ψ)
    (s : Finset (Fin F.model.count)) :
    ∃ T : V.carrier ≃ₜ V.carrier,
      Canon.IsIsotopicToIdRel ((⋃ i ∈ s, range (F.model.band i))ᶜ ∪
        V.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η / 4}) T ∧
      ∃ ρ > (0 : ℝ), ∀ i ∈ s,
        ∃ φ : (F.model.sheet i).carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ (F'.model.sheet (σ i)).carrier,
          ∀ x r, |r| ≤ ρ → g (T (F.model.band i (x, r))) = F'.model.band (σ i) (φ x, r) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, Canon.isIsotopicToIdRel_refl _, 1, one_pos, by simp⟩
  | insert i s his ih =>
    obtain ⟨T₀, hT₀, ρ₀, hρ₀, hband₀⟩ := ih
    set A := V.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η / 4} with hA
    have hAc : IsClosed A :=
      ((isCompact_depth_le _).image V.isOpenEmbedding_doubleCollar.continuous).isClosed
    let U : Set (F.model.sheet i).carrier :=
      {x | F.model.band i (x, 0) ∈ V.doubleCollar '' {p | Manifold.halfLineCoord p.1 < η / 2}}
    have hU : IsOpen U := (V.isOpenEmbedding_doubleCollar.isOpenMap _
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)).preimage
        ((isOpenEmbedding_band F.model i).continuous.comp (Continuous.prodMk_left 0))
    have hfoot : ∀ y ∈ (𝓡∂ (2 + 1)).boundary V.carrier,
        y ∈ V.doubleCollar '' {p | Manifold.halfLineCoord p.1 < η / 2} := fun y hy => by
      obtain ⟨v, rfl⟩ := exists_foot_eq hy
      exact ⟨_, by simpa using hη, rfl⟩
    obtain ⟨ρ₁, hρ₁, T₁, hT₁, φ, hφ⟩ := exists_smooth_band_motion (isOpenEmbedding_band F.model i)
      (isOpenEmbedding_band F'.model (σ i)) g (ψ i) (hM.middle i) (hM.side i) hAc hU
      (fun x hx => by
        obtain ⟨p, hp, hpe⟩ := hx
        exact ⟨p, (hp : Manifold.halfLineCoord p.1 ≤ η / 4).trans_lt (show η / 4 < η / 2 by linarith), hpe⟩)
      (fun x hx => (hM.agree i x hx).1) (fun x hx => (hM.agree i x hx).2)
      (fun x hx => hfoot _ ((band_mem_boundary_iff F.model i x 0).2 hx))
      (fun x hx => hfoot _ ((Manifold3.mem_boundary_iff_of_homeomorph g _).1
        (hM.middle i x ▸ (band_mem_boundary_iff F'.model (σ i) (ψ i x) 0).2 hx)))
    have hdisj : ∀ j ∈ s, ∀ p q, F.model.band i p ≠ F.model.band j q := fun j hj p q h => by
      have hij : i = j :=
        congrArg Sigma.fst (F.model.injective_band (a₁ := ⟨i, p⟩) (a₂ := ⟨j, q⟩) h)
      exact his (hij.symm ▸ hj)
    refine ⟨T₁.trans T₀, (hT₁.mono ?_).trans (hT₀.mono ?_), min ρ₀ ρ₁, lt_min hρ₀ hρ₁,
      fun j hj => ?_⟩
    · exact union_subset_union_left _ (compl_subset_compl.2 fun y hy =>
        mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i s, hy⟩)
    · exact union_subset_union_left _ (compl_subset_compl.2 fun y hy => by
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
        exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hy⟩)
    rcases Finset.mem_insert.1 hj with rfl | hj
    · refine ⟨φ, fun x r hr => ?_⟩
      have hin : T₁ (F.model.band j (x, r)) ∈ range (F.model.band j) := by
        by_contra h
        have h' := apply_eq_of_isIsotopicToIdRel hT₁ (Or.inl h)
        exact h (by rw [T₁.injective h']; exact mem_range_self _)
      obtain ⟨q, hq⟩ := hin
      change g (T₀ (T₁ (F.model.band j (x, r)))) = _
      rw [apply_eq_of_isIsotopicToIdRel hT₀ (Or.inl fun h => ?_)]
      · exact hφ x r (hr.trans (min_le_right _ _))
      · obtain ⟨l, hl, q', hq'⟩ := mem_iUnion₂.1 h
        exact hdisj l hl q q' (hq.trans hq'.symm)
    · obtain ⟨φ', hφ'⟩ := hband₀ j hj
      refine ⟨φ', fun x r hr => ?_⟩
      change g (T₀ (T₁ (F.model.band j (x, r)))) = _
      rw [apply_eq_of_isIsotopicToIdRel hT₁ (Or.inl fun ⟨p, hp⟩ => hdisj j hj p _ hp)]
      exact hφ' x r (hr.trans (min_le_left _ _))

/-- A diffeomorphism between the sheets which is a product with the identity along the bands of a
diffeomorphism that preserves orientation preserves orientation. -/
theorem preserves_of_band {P : CircleModel θ S} {P' : CircleModel θ S'}
    {M : WallModel k P P' V} {M' : WallModel k P P' V'}
    {d : V.carrier ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier}
    (hd : V.orientation.Preserves V'.orientation d) {i : Fin M.count} {j : Fin M'.count}
    {φ : (M.sheet i).carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ (M'.sheet j).carrier} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x r, |r| < ρ → d (M.band i (x, r)) = M'.band j (φ x, r)) :
    (M.sheet i).orientation.Preserves (M'.sheet j).orientation φ := by
  intro x
  have hband := (M'.isLocalDiffeomorph_band j (φ x, 0)).mdifferentiableAt (by simp)
  have hprod : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) (Prod.map φ id)
      (x, (0 : ℝ)) := (φ.mdifferentiable (by simp) x).prodMap mdifferentiableAt_id
  have hev : (M'.band j ∘ Prod.map φ id : (M.sheet i).carrier × ℝ → V'.carrier) =ᶠ[𝓝 (x, 0)]
      d ∘ M.band i := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ)]
      with p hp
    exact (h p.1 p.2 (by simpa [Real.dist_eq] using hp)).symm
  have hcomp := ((hd _).comp (M.preserves_band i (x, 0)) (d.mdifferentiable (by simp) _)
    ((M.isLocalDiffeomorph_band i _).mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
  refine Manifold.Orientation.PreservesAt.fst_of_prodMap (o₂ := FRS.realLine)
    (o₂' := FRS.realLine) (g := id)
    (Manifold.Orientation.PreservesAt.of_comp_left (M'.preserves_band j _) hcomp hband hprod) (FRS.realLine.preservesAt_id 0) ?_ (φ.mdifferentiable (by simp) x)
    mdifferentiableAt_id
  exact (φ.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- **Fillings are unique up to diffeomorphisms.**  If a homeomorphism relative to the ends which
preserves orientation carries tame walls to walls, then for any two fillings over the same marks
an equivalence of the bordisms carries the sheets of the one model to those of the other, with
their colours, circles and bicollars near the middles. -/
theorem exists_isBordismEquiv_of_fillings (he : IsOrientedRelEnds e)
    (hW' : W'.IsTameOn 3 ((𝓡∂ (2 + 1)).interior V'.carrier)) (hcar : W.IsCarried e W')
    (F : WallFilling k W a b) (F' : WallFilling k W' a b) :
    ∃ (d : V.carrier ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.carrier)
      (σ : Fin F.model.count ≃ Fin F'.model.count)
      (φ : ∀ i, (F.model.sheet i).carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ (F'.model.sheet (σ i)).carrier),
      CGP.IsBordismEquiv V V' d ∧ (∀ i, F'.model.algebra (σ i) = F.model.algebra i) ∧
      (∀ i, (F.model.sheet i).orientation.Preserves (F'.model.sheet (σ i)).orientation (φ i)) ∧
      (∃ δ > (0 : ℝ), ∀ i x r, |r| < δ →
        d (F.model.band i (x, r)) = F'.model.band (σ i) (φ i x, r)) ∧
      ∃ ε > (0 : ℝ), ∀ c u, Manifold.halfLineCoord u < ε → ∀ z,
        (⟨σ (F.model.owner c), φ _ (F.model.rim c (u, z))⟩ :
          Σ j, (F'.model.sheet j).carrier) = ⟨F'.model.owner c, F'.model.rim c (u, z)⟩ := by
  obtain ⟨η, hη, g, σ, ψ, hM⟩ := exists_straightMatch (F := F) (F' := F') he.apply_inEnd
    he.apply_outEnd hW' hcar
  obtain ⟨T, hT, ρ, hρ, hband⟩ := exists_bands_motion hη hM Finset.univ
  choose φ hφ using fun i => hband i (Finset.mem_univ i)
  set dC := V.doubleCollar with hdC
  set dC' := V'.doubleCollar with hdC'
  have hTA : ∀ p, Manifold.halfLineCoord p.1 ≤ η / 4 → T (dC p) = dC p := fun p hp =>
    apply_eq_of_isIsotopicToIdRel hT (Or.inr ⟨p, hp, rfl⟩)
  have hexact : ∀ p, Manifold.halfLineCoord p.1 < η / 4 → g (T (dC p)) = dC' p := fun p hp => by
    rw [hTA p hp.le]
    exact hM.collar p (by linarith)
  have hnear : ∀ p : EuclideanHalfSpace 1 × (S.surface.sum S'.surface).carrier,
      Manifold.halfLineCoord p.1 ≤ η / 8 →
      ∀ᶠ q in 𝓝 p, g (T (dC q)) = dC' q := fun p hp =>
    ((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_const (show _ < η / 4 by simp only [comp_apply]; linarith)).mono hexact
  have hinl : Continuous fun q : EuclideanHalfSpace 1 × S.surface.carrier =>
      ((q.1, Sum.inl q.2) : EuclideanHalfSpace 1 × (S.surface.sum S'.surface).carrier) :=
    continuous_fst.prodMk (continuous_inl.comp continuous_snd)
  have hinr : Continuous fun q : EuclideanHalfSpace 1 × S'.surface.carrier =>
      ((q.1, Sum.inr q.2) : EuclideanHalfSpace 1 × (S.surface.sum S'.surface).carrier) :=
    continuous_fst.prodMk (continuous_inr.comp continuous_snd)
  -- where `g ∘ T` is smooth
  set A : Set V.carrier := dC '' {p | Manifold.halfLineCoord p.1 ≤ η / 8} ∪
    ⋃ i, F.model.band i '' (univ ×ˢ Icc (-(ρ / 2)) (ρ / 2)) with hA
  have hAc : IsClosed A :=
    ((isCompact_depth_le _).image V.isOpenEmbedding_doubleCollar.continuous).isClosed.union
      (isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod isCompact_Icc).image
        (isOpenEmbedding_band F.model i).continuous).isClosed)
  have hbdA : (𝓡∂ (2 + 1)).boundary V.carrier ⊆ A := fun y hy => by
    obtain ⟨v, rfl⟩ := exists_foot_eq hy
    refine Or.inl ⟨_, ?_, rfl⟩
    simp only [mem_ofPred_eq, Manifold.halfLineCoord_mk, max_self]
    positivity
  have hreg : ∀ y ∈ A, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (T.trans g) y := by
    rintro y (⟨⟨u, x | x⟩, hp, rfl⟩ | hy)
    · exact (V.isLocalDiffeomorph_inCollar (u, x)).of_comp_right
        ((V'.isLocalDiffeomorph_inCollar (u, x)).congr_of_eventuallyEq
          ((hinl.tendsto (u, x)).eventually (hnear (u, Sum.inl x) hp)))
    · exact (V.isLocalDiffeomorph_outCollar (u, x)).of_comp_right
        ((V'.isLocalDiffeomorph_outCollar (u, x)).congr_of_eventuallyEq
          ((hinr.tendsto (u, x)).eventually (hnear (u, Sum.inr x) hp)))
    · obtain ⟨i, ⟨x, r⟩, ⟨-, hr⟩, rfl⟩ := mem_iUnion.1 hy
      refine (F.model.isLocalDiffeomorph_band i (x, r)).of_comp_right
        ((((φ i).isLocalDiffeomorph x).prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r)).comp
          (K := 𝓡∂ (2 + 1)) (P := V'.carrier) (F'.model.isLocalDiffeomorph_band (σ i) _)
          |>.congr_of_eventuallyEq ?_)
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
        (show -ρ < r by linarith [hr.1]) (show r < ρ by linarith [hr.2]))] with q hq
      exact hφ i q.1 q.2 (abs_le.2 ⟨hq.1.le, hq.2.le⟩)
  obtain ⟨d, R, hR, hdR, hde⟩ := exists_diffeomorph_rel (T.trans g) hAc hbdA hreg
  have hdA : ∀ y ∈ A, d y = g (T y) := fun y hy => (hde y hy).eq_of_nhds
  have hdC0 : ∀ p, Manifold.halfLineCoord p.1 ≤ η / 8 → d (dC p) = dC' p := fun p hp => by
    rw [hdA _ (Or.inl ⟨p, hp, rfl⟩)]
    exact hexact p (by linarith)
  -- orientation, component by component
  have hpres : V.orientation.Preserves V'.orientation d := by
    refine DefectTQFT.preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_
    by_cases hx : ∃ p, dC p ∈ connectedComponent x
    · obtain ⟨⟨u, v⟩, hp⟩ := hx
      have hfoot : dC (Manifold.halfLineMk 0, v) ∈ connectedComponent x := by
        rw [connectedComponent_eq hp]
        refine (isPreconnected_range (V.isOpenEmbedding_doubleCollar.continuous.comp
          ((Manifold.continuous_halfLineMk.comp continuous_id).prodMk continuous_const)))
            |>.subset_connectedComponent ⟨Manifold.halfLineCoord u, ?_⟩ ⟨0, rfl⟩
        exact congrArg (fun t => dC (t, v)) (Manifold.halfLineMk_coord u)
      refine ⟨_, hfoot, ?_⟩
      have hev : ∀ᶠ q in 𝓝 (Manifold.halfLineMk 0, v), d (dC q) = dC' q :=
        ((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt
          continuousAt_const (show _ < η / 8 by simp [hη])).mono fun q hq => hdC0 q hq.le
      rcases v with x' | x'
      · exact Manifold.Orientation.PreservesAt.of_comp_right
          (j := V.inCollar) (V.preserves_inCollar (Manifold.halfLineMk 0, x'))
          ((V'.preserves_inCollar _).congr_of_eventuallyEq
            (((hinl.tendsto (Manifold.halfLineMk 0, x')).eventually hev).mono fun _ h => h.symm))
          (d.mdifferentiable (by simp) _)
          ((V.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
      · exact Manifold.Orientation.preservesAt_neg_neg_iff.1
          (Manifold.Orientation.PreservesAt.of_comp_right
            (j := V.outCollar) (V.reverses_outCollar (Manifold.halfLineMk 0, x'))
            ((V'.reverses_outCollar _).congr_of_eventuallyEq
              (((hinr.tendsto (Manifold.halfLineMk 0, x')).eventually hev).mono fun _ h => h.symm))
            (d.mdifferentiable (by simp) _)
            ((V.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)))
    -- a component without ends: there `d` is isotopic to `e`
    obtain ⟨y, hy, hyint, hyd, hyo⟩ := he.preservesAt x
    obtain ⟨m', hm'⟩ := exists_motion_symm F'.motion
    obtain ⟨m₁, hm₁⟩ := exists_motion_of_isIsotopicToIdRel hT.symm
    obtain ⟨m₂, hm₂⟩ := exists_motion_of_isIsotopicToIdRel hR.symm
    obtain ⟨m₃, hm₃⟩ := exists_motion_conj d.toHomeomorph m'
    let m := F.motion.trans ((m₁.trans m₂).trans m₃)
    have hmy : F.motion.last y ∈ connectedComponent x := by
      rw [connectedComponent_eq hy]
      exact (isPreconnected_range (F.motion.continuous_uncurry.comp
        (Continuous.prodMk_left y))).subset_connectedComponent ⟨0, F.motion.zero_apply y⟩ ⟨1, rfl⟩
    have haway : F.motion.last y ∉ dC '' {p | Manifold.halfLineCoord p.1 ≤ η} := by
      rintro ⟨p, -, hp⟩
      exact hx ⟨p, hp.symm ▸ hmy⟩
    have haway' : transport e F F' (F.motion.last y) ∉
        dC' '' {p | Manifold.halfLineCoord p.1 ≤ η} := by
      rintro ⟨⟨u, v⟩, -, hp⟩
      have hfoot := transport_foot (F := F) (F' := F') he.apply_inEnd he.apply_outEnd v
      refine hx ⟨(Manifold.halfLineMk 0, v), ?_⟩
      rw [connectedComponent_eq hmy]
      have hline := (isPreconnected_range ((transport e F F').symm.continuous.comp
        (V'.isOpenEmbedding_doubleCollar.continuous.comp
          ((Manifold.continuous_halfLineMk.comp continuous_id).prodMk
            (continuous_const (y := v)))))).subset_connectedComponent
        (x := F.motion.last y) ⟨Manifold.halfLineCoord u, (transport e F F').symm_apply_eq.2
          ((congrArg (fun t => dC' (t, v)) (Manifold.halfLineMk_coord u)).trans hp)⟩
      exact hline ⟨0, (transport e F F').symm_apply_eq.2 hfoot.symm⟩
    have hK : ∀ X : BordismB S.surface S'.surface,
        IsClosed (X.doubleCollar '' {p | Manifold.halfLineCoord p.1 ≤ η}) := fun X =>
      ((isCompact_depth_le η).image X.isOpenEmbedding_doubleCollar.continuous).isClosed
    have heq : (d ∘ m.last : V.carrier → V'.carrier) =ᶠ[𝓝 y] e := by
      filter_upwards [F.motion.last.continuous.continuousAt.eventually_mem
          ((hK V).isOpen_compl.mem_nhds haway),
        ((transport e F F').continuous.comp F.motion.last.continuous).continuousAt.eventually_mem
          ((hK V').isOpen_compl.mem_nhds haway')] with w hw hw'
      change d (m₃.last (m₂.last (m₁.last (F.motion.last w)))) = e w
      rw [show ∀ z, d (m₃.last z) = m'.last (d z) from fun z => hm₃ 1 z, hdR, hm₂, hm₁]
      change m'.toHomeomorph 1 (g (T (R (R.symm (T.symm (F.motion.last w)))))) = e w
      rw [R.apply_symm_apply, T.apply_symm_apply, hM.away _ hw hw', hm']
      refine (F'.motion.last.symm_apply_apply _).trans ?_
      exact congrArg e (F.motion.last.symm_apply_apply w)
    obtain ⟨z, hz, hzo⟩ := exists_preservesAt_of_isotopy d m.toHomeomorph m.continuous_uncurry
      m.zero_apply hyint (hyd.congr_of_eventuallyEq heq) (hyo.congr_of_eventuallyEq heq.symm)
    exact ⟨z, connectedComponent_eq hy ▸ hz, hzo⟩
  have hdband : ∀ i x r, |r| < ρ / 2 →
      d (F.model.band i (x, r)) = F'.model.band (σ i) (φ i x, r) := fun i x r hr => by
    rw [hdA _ (Or.inr (mem_iUnion.2 ⟨i, (x, r), ⟨mem_univ _, abs_le.1 hr.le⟩, rfl⟩)),
      hφ i x r (by linarith)]
  refine ⟨d, σ, φ, ⟨hpres, ⟨η / 8, by positivity, fun p hp => hdC0 (p.1, Sum.inl p.2) hp.le⟩,
    η / 8, by positivity, fun p hp => hdC0 (p.1, Sum.inr p.2) hp.le⟩, hM.algebra_eq,
    fun i => preserves_of_band hpres (half_pos hρ) (hdband i), ⟨ρ / 2, half_pos hρ, hdband⟩,
    ?_⟩
  obtain ⟨η₁, hη₁, hprod, -⟩ := exists_trace F.model
  refine ⟨min (η / 8) η₁, lt_min (by positivity) hη₁, fun c u hu z => ?_⟩
  have hu1 : Manifold.halfLineCoord u ≤ η / 8 := (hu.trans_le (min_le_left _ _)).le
  have h1 : g (F.model.band (F.model.owner c) (F.model.rim c (u, z), 0)) =
      F'.model.band (σ (F.model.owner c)) (φ _ (F.model.rim c (u, z)), 0) := by
    refine Eq.trans (congrArg g (Eq.symm ?_)) (hφ _ (F.model.rim c (u, z)) 0 (by simp [hρ.le]))
    rw [hprod c u (hu.trans_le (min_le_right _ _)).le]
    exact hTA _ (hu1.trans (by linarith))
  have h2 := h1.symm.trans (hM.product c u (hu1.trans (by linarith)) z 0)
  exact congrArg (fun q : Σ j, (F'.model.sheet j).carrier × ℝ =>
      (⟨q.1, q.2.1⟩ : Σ j, (F'.model.sheet j).carrier))
    (F'.model.injective_band (a₁ := ⟨_, (φ _ (F.model.rim c (u, z)), 0)⟩)
      (a₂ := ⟨_, (F'.model.rim c (u, z), 0)⟩) h2)

end FieldTheoryResults.RTDefect

end
