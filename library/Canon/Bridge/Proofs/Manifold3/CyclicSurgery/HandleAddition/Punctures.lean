/-
The group of a punctured surface is indecomposable with respect to its punctures.
-/
import Canon.Lemmas.GroupTheory.TreeAction.Ends
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Fold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Punctured surfaces and trees with free edges

When the group of a closed surface with finitely many punctures acts freely on the edges of a tree
and the loops round each puncture fix a vertex, the whole group fixes one: the plane covering the
surface, labelled near the lifts of the punctures by these vertices, has only one end.

## Main results

* `CyclicSurgery.finite_setOf_deck_meets`: deck transformations that keep a compact set near;
* `CyclicSurgery.exists_forall_smul_eq_of_punctures`
-/

open Set Metric Filter Topology Canon MulAction
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Pointwise

noncomputable section

namespace CyclicSurgery

/-- Only finitely many deck transformations carry a point of a compact set back into it. -/
theorem finite_setOf_deck_meets {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {q : E → X} (hq : IsCoveringMap q)
    {D : Set E} (hD : IsCompact D) :
    {δ : deckTransformations q | ∃ a ∈ D, δ • a ∈ D}.Finite := by
  classical
  let R : Set (E × E) := (D ×ˢ D) ∩ {z | q z.1 = q z.2}
  have hR : IsCompact R := (hD.prod hD).inter_right
    (isClosed_eq (hq.continuous.comp continuous_fst) (hq.continuous.comp continuous_snd))
  have huniq : ∀ (δ ε : deckTransformations q) (a : E), δ • a = ε • a → δ = ε := fun δ ε a h =>
    Subtype.ext (Homeomorph.ext (congrFun (hq.eq_of_comp_eq δ.1.continuous ε.1.continuous
      (funext fun y => (δ.2 y).trans (ε.2 y).symm) a h)))
  have hnear : ∀ z ∈ R, ∃ O ∈ 𝓝 z, ∃ δ : deckTransformations q,
      ∀ w ∈ O ∩ R, ∀ ε : deckTransformations q, ε • w.1 = w.2 → ε = δ := by
    rintro ⟨a, b⟩ ⟨-, hab⟩
    obtain ⟨φ, hb, hφ⟩ := hq.isLocalHomeomorph b
    obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hq hab.symm
    refine ⟨((fun e => δ • e) ⁻¹' φ.source) ×ˢ φ.source, prod_mem_nhds
      (δ.1.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds
        (show δ • a ∈ φ.source by rwa [hδ]))) (φ.open_source.mem_nhds hb), δ, ?_⟩
    rintro w ⟨⟨h1, h2⟩, -, h3⟩ ε hε
    exact huniq ε δ w.1 (hε.trans ((hφ ▸ φ.injOn) h2 h1 (((δ.2 w.1).trans h3).symm)))
  choose! O hO δ hδ using hnear
  obtain ⟨t, ht, hcov⟩ := hR.elim_nhds_subcover O hO
  refine ((t.finite_toSet).image δ).subset ?_
  rintro ε ⟨a, ha, hεa⟩
  have hmem : (a, ε • a) ∈ R := ⟨⟨ha, hεa⟩, (ε.2 a).symm⟩
  obtain ⟨z, hz, haz⟩ := mem_iUnion₂.1 (hcov hmem)
  exact ⟨z, hz, (hδ z (ht z hz) _ ⟨haz, hmem⟩ ε rfl).symm⟩

/-- A connected punctured disc lifts to each point over it, in the piece of the first point. -/
theorem exists_pieceAt_eq_of_joinedIn {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {q : W → M} (hq : IsUniversalCover q) (w₀ : W) {A : Set M} {w : W} (hw : q w ∈ A) {x : M}
    (hx : JoinedIn A (q w) x) :
    ∃ (z : W) (hz : q z ∈ A), q z = x ∧ hq.pieceAt w₀ A z hz = hq.pieceAt w₀ A w hw := by
  have := hq.simplyConnectedSpace
  obtain ⟨η, hη⟩ := hx
  have cov := hq.isCoveringMap
  set Γ := cov.liftPath η w η.source
  have hΓ : ∀ t, q (Γ t) = η t := fun t => congrFun (cov.liftPath_lifts ..) t
  let Γ' : Path w (Γ 1) := ⟨Γ, cov.liftPath_zero .., rfl⟩
  refine ⟨Γ 1, (hΓ 1).symm ▸ hη 1, (hΓ 1).trans η.target, ((hq.pieceAt_eq_iff w₀ hw _).2 ?_).symm⟩
  exact ⟨Γ', fun t => show q (Γ t) ∈ A from (hΓ t).symm ▸ hη t⟩

/-- The complement of a closed disc in the plane is connected. -/
theorem isConnected_norm_gt (R : ℝ) : IsConnected {z : ℂ | max R 0 < ‖z‖} := by
  have h : {z : ℂ | max R 0 < ‖z‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi (max R 0) ×ˢ univ) := by
    refine Subset.antisymm (fun z hz => ⟨(‖z‖, z.arg), ⟨hz, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩) ?_
    rintro _ ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    have hr0 : 0 ≤ r := (le_max_right R 0).trans (le_of_lt hr)
    show max R 0 < ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
    exact hr
  rw [h]
  exact ((isConnected_Ioi).prod isConnected_univ).image _ (by fun_prop)

/-- **A punctured surface is indecomposable with respect to its punctures.** -/
theorem exists_forall_smul_eq_of_punctures {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [SecondCountableTopology S] (hS : HasPlaneCharts S) {P : Set S}
    (hP : P.Finite) (hne : P.Nonempty) [PathConnectedSpace (Pᶜ : Set S)]
    (d : S → ℂ → S) (hd : ∀ p ∈ P, IsOpenEmbedding (d p)) (hd0 : ∀ p ∈ P, d p 0 = p)
    (hdP : ∀ p ∈ P, range (d p) ∩ P ⊆ {p})
    (hdis : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Disjoint (range (d p)) (range (d p')))
    (x₀ : (Pᶜ : Set S)) {Y : Type*} [MulAction (FundamentalGroup (Pᶜ : Set S) x₀) Y]
    {T : SimpleGraph Y} (hT : TreeAction.IsFreeOnEdges (FundamentalGroup (Pᶜ : Set S) x₀) T)
    (hper : ∀ p ∈ P, ∀ v : Piece x₀ (Subtype.val ⁻¹' range (d p) : Set (Pᶜ : Set S)),
      ∃ y : Y, ∀ g ∈ stabilizer (FundamentalGroup (Pᶜ : Set S) x₀) v, g • y = y) :
    ∃ y : Y, ∀ g : FundamentalGroup (Pᶜ : Set S) x₀, g • y = y := by
  classical
  have hopen : IsOpen (Pᶜ : Set S) := hP.isClosed.isOpen_compl
  have hX : HasPlaneCharts (Pᶜ : Set S) := hS.subtype hopen
  have := hX.locallyPathConnectedSpace
  obtain ⟨E, _, q, hq, hsurj, _, _⟩ :=
    exists_simplyConnected_covering (X := (Pᶜ : Set S))
      fun x => hX.exists_nhds_loops_nullhomotopic x
  have hu : IsUniversalCover q := ⟨hq, hsurj, inferInstance⟩
  obtain ⟨w₀, rfl⟩ := hsurj x₀
  -- the group of deck transformations acts on the tree
  have htriv : ∀ g : FundamentalGroup (Pᶜ : Set S) (q w₀),
      g • hu.pieceAt w₀ {q w₀} w₀ (mem_singleton _) = hu.pieceAt w₀ {q w₀} w₀ (mem_singleton _) →
        g = 1 := by
    intro g hg
    unfold IsUniversalCover.pieceAt at hg
    rw [Piece.smul_of, Piece.of_eq_of_iff] at hg
    obtain ⟨η, hη, he⟩ := hg
    have hη1 : qmk η = Quotient.refl _ := congrArg qmk (Path.ext (funext hη))
    rw [hη1, Path.Homotopic.Quotient.trans_refl] at he
    have h1 := congrArg (fun r => r.trans (hu.pathClass w₀ w₀).symm) he
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h1
    exact inv_eq_one.1 h1.symm
  let φ : deckTransformations q →* FundamentalGroup (Pᶜ : Set S) (q w₀) :=
    MonoidHom.mk' (hu.deckLoop w₀) fun δ ε => (inv_mul_eq_one.1 (htriv _ (by
      rw [mul_smul, inv_smul_eq_iff, hu.deckLoop_mul_smul w₀, ← mul_smul]))).symm
  have hφ : ∀ δ, φ δ = 1 → δ = 1 := fun δ h => by
    have hv : q (δ • w₀) ∈ ({q w₀} : Set (Pᶜ : Set S)) := δ.2 w₀
    have h1 := hu.pieceAt_deck w₀ δ w₀ (mem_singleton _) hv
    rw [show hu.deckLoop w₀ δ = 1 from h, one_smul] at h1
    obtain ⟨Γ, hΓ⟩ := (hu.pieceAt_eq_iff w₀ hv (mem_singleton _)).1 h1
    have hc := congrFun (hq.eq_of_comp_eq Γ.continuous continuous_const
      (funext fun t => (show q (Γ t) = q w₀ from hΓ t).trans (δ.2 w₀).symm) 0 Γ.source) 1
    refine Subtype.ext (Homeomorph.ext (congrFun (hq.eq_of_comp_eq δ.1.continuous continuous_id
      (funext δ.2) w₀ ?_)))
    exact (hc.symm.trans Γ.target : _)
  let : MulAction (deckTransformations q) Y := MulAction.compHom Y φ
  have hTE : TreeAction.IsFreeOnEdges (deckTransformations q) T :=
    ⟨hT.isTree, fun δ x y h => hT.adj (φ δ) h, fun δ x y h hg => hφ δ (hT.eq_one h hg)⟩
  have : ContinuousConstSMul (deckTransformations q) E := ⟨fun δ => δ.1.continuous⟩
  have := t2Space_of_isCoveringMap hq
  have := secondCountableTopology_of_isCoveringMap hq
  -- the labels of the lifts of the punctured discs
  let V : S → Set (Pᶜ : Set S) := fun p => Subtype.val ⁻¹' range (d p)
  have hsame : ∀ p ∈ P, ∀ u v : Piece (q w₀) (V p),
      ∃ g : FundamentalGroup (Pᶜ : Set S) (q w₀), g • u = v := by
    intro p hp u v
    obtain ⟨x, hx, r, rfl⟩ := u.exists_of
    obtain ⟨y, hy, r', rfl⟩ := v.exists_of
    obtain ⟨z, hz⟩ := id hx
    obtain ⟨z', hz'⟩ := id hy
    have hV : IsPathConnected (d p '' ({0}ᶜ : Set ℂ)) :=
      (isPathConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0).image
        (hd p hp).continuous
    have hz0 : ∀ {w : ℂ} {a : (Pᶜ : Set S)}, d p w = a → w ∈ ({0}ᶜ : Set ℂ) := fun {w a} h h0 =>
      a.2 (by rw [← h, show w = 0 from h0, hd0 p hp]; exact hp)
    obtain ⟨η, hη⟩ := hV.joinedIn x ⟨z, hz0 hz, hz⟩ y ⟨z', hz0 hz', hz'⟩
    have hmem : ∀ t, η t ∈ (Pᶜ : Set S) := fun t hP' => by
      obtain ⟨w, hw0, hw⟩ := hη t
      exact hw0 ((hd p hp).injective
        ((hw.trans (hdP p hp ⟨⟨w, hw⟩, hP'⟩)).trans (hd0 p hp).symm))
    let η' : Path x y := ⟨⟨fun t => ⟨η t, hmem t⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    refine ⟨(FundamentalGroup.fromPath (r'.trans (r.trans (qmk η')).symm))⁻¹, ?_⟩
    rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
    refine ⟨η', fun t => image_subset_range _ _ (hη t), ?_⟩
    show r' = ((r'.trans (r.trans (qmk η')).symm).trans r).trans (qmk η')
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  obtain ⟨y₀⟩ := hT.isTree.connected.nonempty
  have : Nonempty Y := ⟨y₀⟩
  have hlabel : ∀ p ∈ P, ∃ f : Piece (q w₀) (V p) → Y,
      ∀ (g : FundamentalGroup (Pᶜ : Set S) (q w₀)) v, f (g • v) = g • f v := by
    intro p hp
    by_cases hv : Nonempty (Piece (q w₀) (V p))
    · obtain ⟨v₀⟩ := hv
      obtain ⟨y, hy⟩ := hper p hp v₀
      choose g hg using hsame p hp v₀
      refine ⟨fun v => g v • y, fun h v => ?_⟩
      show g (h • v) • y = h • g v • y
      refine (inv_smul_eq_iff.1 ?_).symm
      rw [← mul_smul, ← mul_smul]
      exact hy _ (mem_stabilizer_iff.2 (by rw [mul_smul, mul_smul, hg, inv_smul_eq_iff, hg]))
    · exact ⟨fun v => (hv ⟨v⟩).elim, fun g v => (hv ⟨v⟩).elim⟩
  choose! f hf using hlabel
  -- a compact set whose translates cover the surface off smaller discs
  let K : Set (Pᶜ : Set S) := Subtype.val ⁻¹' (⋃ p ∈ P, d p '' ball 0 (1 / 2))ᶜ
  have hK : IsCompact K := by
    refine (IsInducing.subtypeVal.isCompact_iff).2 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2]
    · exact (isOpen_biUnion fun p hp => (hd p hp).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    · exact fun x hx hxP => hx (mem_biUnion hxP ⟨0, by simp, hd0 x hxP⟩)
  obtain ⟨D, hD, hDK⟩ : ∃ D : Set E, IsCompact D ∧ K ⊆ q '' interior D := by
    have : LocallyCompactSpace E := by
      have : LocallyCompactSpace (Pᶜ : Set S) := hopen.locallyCompactSpace
      exact locallyCompactSpace_of_isCoveringMap hq
    choose e he using hsurj
    choose N hN hNe using fun x => exists_compact_mem_nhds (e x)
    obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => q '' interior (N x)) fun x _ =>
      (hq.isOpenMap _ isOpen_interior).mem_nhds ⟨e x, mem_interior_iff_mem_nhds.2 (hNe x), he x⟩
    refine ⟨⋃ x ∈ t, N x, t.isCompact_biUnion fun x _ => hN x, fun x hx => ?_⟩
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨w, interior_mono (subset_biUnion_of_mem (u := N) hz) hw, rfl⟩
  -- the labels of the plane
  let Vd : S → Set E := fun p => q ⁻¹' (Subtype.val ⁻¹' (d p '' ball 0 1))
  let inDisc : E → Prop := fun x => ∃ p ∈ P, x ∈ Vd p
  have hmemV : ∀ {p x}, x ∈ Vd p → q x ∈ V p := fun {p x} ⟨z, _, hz⟩ => ⟨z, hz⟩
  let home : E → deckTransformations q := fun x =>
    if h : ∃ δ : deckTransformations q, δ⁻¹ • x ∈ D then h.choose else 1
  let lab : E → Y := fun x =>
    if h : inDisc x then f h.choose (hu.pieceAt w₀ (V h.choose) x (hmemV h.choose_spec.2))
    else home x • y₀
  have hchoose : ∀ {x : E} {p : S}, p ∈ P → x ∈ Vd p → ∀ h : inDisc x, h.choose = p :=
    fun {x p} hp hx h => by
      by_contra hne
      exact Set.disjoint_left.1 (hdis _ h.choose_spec.1 p hp hne) (hmemV h.choose_spec.2) (hmemV hx)
  have hlabp : ∀ (p : S) (hp : p ∈ P) (x : E) (hx : x ∈ Vd p),
      lab x = f p (hu.pieceAt w₀ (V p) x (hmemV hx)) := by
    intro p hp x hx
    have h : inDisc x := ⟨p, hp, hx⟩
    have he := hchoose hp hx h
    simp only [lab, dif_pos h]
    subst he
    rfl
  -- finitely many labels near the compact set
  let Δ := {δ : deckTransformations q | ∃ a ∈ D, δ • a ∈ D}
  let Q : S → Set E := fun p =>
    D ∩ q ⁻¹' (Subtype.val ⁻¹' (d p '' (closedBall 0 1 ∩ (ball 0 (1 / 2))ᶜ)))
  have hQfin : ∀ p ∈ P,
      ((fun x => if h : q x ∈ V p then f p (hu.pieceAt w₀ (V p) x h) else y₀) '' Q p).Finite := by
    intro p hp
    have hQ : IsCompact (Q p) := hD.inter_right <| IsClosed.preimage hq.continuous <|
      IsClosed.preimage continuous_subtype_val <| IsCompact.isClosed <|
        ((isCompact_closedBall 0 1).inter_right isOpen_ball.isClosed_compl).image
          (hd p hp).continuous
    have hQV : Q p ⊆ q ⁻¹' V p := fun x ⟨_, z, _, hz⟩ => ⟨z, hz⟩
    have := isCompact_iff_compactSpace.1 hQ
    have hlc : IsLocallyConstant fun x : Q p =>
        if h : q (x : E) ∈ V p then f p (hu.pieceAt w₀ (V p) x h) else y₀ :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (hu.eventually_pieceAt_eq w₀ ((hd p hp).isOpen_range.preimage continuous_subtype_val)
            (hQV x.2))] with z hz
        obtain ⟨hz1, hz2⟩ := hz
        rw [dif_pos hz1, dif_pos (show q (x : E) ∈ V p from hQV x.2), hz2]
    rw [image_eq_range]
    exact hlc.range_finite
  let Fin' : Set Y := ((fun δ : deckTransformations q => δ • y₀) '' Δ) ∪
    ⋃ p ∈ P, (fun x => if h : q x ∈ V p then f p (hu.pieceAt w₀ (V p) x h) else y₀) '' Q p
  have hFin : Fin'.Finite :=
    ((finite_setOf_deck_meets hq hD).image _).union (hP.biUnion hQfin)
  have hlabeq : ∀ (δ : deckTransformations q) (p : S), p ∈ P → ∀ x (h : q x ∈ V p)
      (h' : q (δ • x) ∈ V p),
      f p (hu.pieceAt w₀ (V p) (δ • x) h') = δ • f p (hu.pieceAt w₀ (V p) x h) := by
    intro δ p hp x h h'
    rw [hu.pieceAt_deck w₀ δ x h h', hf p hp]
    rfl
  have hloc : ∀ x, (∀ᶠ y in 𝓝 x, lab y = lab x) ∨
      ∃ δ : deckTransformations q, x ∈ δ • D ∧ ∀ᶠ y in 𝓝 x, δ⁻¹ • lab y ∈ Fin' := by
    intro x
    by_cases hx : inDisc x
    · obtain ⟨p, hp, hxp⟩ := hx
      refine .inl ?_
      have hVo : IsOpen (Vd p) := ((hd p hp).isOpenMap _ isOpen_ball).preimage
        continuous_subtype_val |>.preimage hq.continuous
      filter_upwards [hVo.mem_nhds hxp, hu.eventually_pieceAt_eq w₀
        ((hd p hp).isOpen_range.preimage continuous_subtype_val) (hmemV hxp)] with y hy hy'
      rw [hlabp p hp y hy, hlabp p hp x hxp]
      exact congrArg (f p) hy'.2
    · have hxK : q x ∈ K := fun h => by
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 h
        exact hx ⟨p, hp, image_mono (ball_subset_ball (by norm_num)) hxp⟩
      obtain ⟨a, ha, hax⟩ := hDK hxK
      obtain ⟨δ, rfl⟩ := exists_deckTransformation_apply_eq hq hax.symm
      refine .inr ⟨δ, smul_mem_smul_set (interior_subset ha), ?_⟩
      have hfar : ∀ᶠ y in 𝓝 (δ • a), ∀ p ∈ P,
          (q y : S) ∉ d p '' closedBall 0 (1 / 2) := by
        refine hP.eventually_all.2 fun p hp => ?_
        refine (continuous_subtype_val.comp hq.continuous).continuousAt.eventually
          ((((isCompact_closedBall 0 (1 / 2)).image (hd p hp).continuous).isClosed.isOpen_compl
            ).mem_nhds fun h => hx ⟨p, hp, image_mono (closedBall_subset_ball (by norm_num)) h⟩)
      have hin : ∀ᶠ y in 𝓝 (δ • a), δ⁻¹ • y ∈ interior D :=
        (δ⁻¹).1.continuous.continuousAt.eventually
          (isOpen_interior.mem_nhds (show δ⁻¹ • δ • a ∈ interior D by rwa [inv_smul_smul]))
      filter_upwards [hfar, hin] with y hy hyD
      by_cases hyd : inDisc y
      · obtain ⟨p, hp, hyp⟩ := hyd
        have h' : q (δ⁻¹ • y) ∈ V p := ((δ⁻¹).2 y).symm ▸ hmemV hyp
        refine Or.inr (mem_biUnion hp ⟨δ⁻¹ • y, ⟨interior_subset hyD, ?_⟩, ?_⟩)
        · obtain ⟨z, hz, hzy⟩ := hyp
          simp only [mem_preimage]
          rw [show q (δ⁻¹ • y) = q y from (δ⁻¹).2 y]
          exact ⟨z, ⟨ball_subset_closedBall hz, fun hz' =>
            hy p hp ⟨z, ball_subset_closedBall hz', hzy⟩⟩, hzy⟩
        · simp only [dif_pos h', hlabp p hp y hyp]
          exact hlabeq δ⁻¹ p hp y (hmemV hyp) h'
      · refine Or.inl ⟨δ⁻¹ * home y, ?_, ?_⟩
        · have hex : ∃ ε : deckTransformations q, ε⁻¹ • y ∈ D := ⟨δ, interior_subset hyD⟩
          refine ⟨(home y)⁻¹ • y, ?_, ?_⟩
          · simp only [home, dif_pos hex]
            exact hex.choose_spec
          · rw [mul_smul, smul_inv_smul]
            exact interior_subset hyD
        · show (δ⁻¹ * home y) • y₀ = δ⁻¹ • lab y
          simp only [lab, dif_neg hyd, mul_smul]
  -- the plane has one end
  have hnc : ¬ CompactSpace E := fun _ => by
    have hc : IsCompact (range fun x : E => (q x : S)) :=
      isCompact_range (continuous_subtype_val.comp hq.continuous)
    have hrange : (range fun x : E => (q x : S)) = Pᶜ := by
      show range (Subtype.val ∘ q) = _
      rw [range_comp, hsurj.range_eq, image_univ, Subtype.range_coe]
    rw [hrange] at hc
    obtain ⟨p, hp⟩ := hne
    have h0 : (0 : ℂ) ∈ interior (d p ⁻¹' P) := by
      refine mem_interior_iff_mem_nhds.2 (((isClopen_compl_iff.1 ⟨hc.isClosed, hopen⟩).isOpen
        ).preimage (hd p hp).continuous |>.mem_nhds ?_)
      show d p 0 ∈ P
      rw [hd0 p hp]
      exact hp
    rw [show d p ⁻¹' P = {0} from Subset.antisymm
      (fun z hz => (hd p hp).injective ((hdP p hp ⟨⟨z, rfl⟩, hz⟩).trans (hd0 p hp).symm))
      (singleton_subset_iff.2 (show d p 0 ∈ P by rw [hd0 p hp]; exact hp)),
      interior_singleton] at h0
    exact h0
  have hsc : SigmaCompactSpace E := by
    have : LocallyCompactSpace E := by
      have : LocallyCompactSpace (Pᶜ : Set S) := hopen.locallyCompactSpace
      exact locallyCompactSpace_of_isCoveringMap hq
    infer_instance
  obtain ⟨e⟩ := (show HasPlaneCharts E from fun x => by
    obtain ⟨φ, hφx, -⟩ := hq.isLocalHomeomorph x
    obtain ⟨c, hc⟩ := hX (φ x)
    exact ⟨φ.trans c, ⟨hφx, hc⟩⟩).nonempty_homeomorph_complex hnc
  let ι := Σ p : P, Piece (q w₀) (V p)
  let L : ι → Set E := fun i =>
    {x | x ∈ Vd i.1 ∧ ∃ h : q x ∈ V i.1, hu.pieceAt w₀ (V i.1) x h = i.2}
  have hends : ∀ C : Set E, IsCompact C →
      ∃ U : Set E, IsPreconnected U ∧ Disjoint U C ∧ ∀ i, (U ∩ L i).Nonempty := by
    intro C hC
    obtain ⟨R, hR⟩ := (e.isClosedEmbedding.isCompact_preimage hC).isBounded.subset_closedBall 0
    refine ⟨e '' {z | max R 0 < ‖z‖}, ((isConnected_norm_gt R).image _
      e.continuous.continuousOn).isPreconnected, Set.disjoint_left.2 ?_, fun ⟨⟨p, hp⟩, v⟩ => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzC
      exact (not_lt.2 ((mem_closedBall_zero_iff.1 (hR hzC)).trans (le_max_left R 0))) hz
    by_contra hempty
    obtain ⟨w, hw, rfl⟩ := hu.exists_pieceAt_eq w₀ v
    let C' := e '' closedBall 0 (max R 0)
    have hC' : IsCompact C' := (isCompact_closedBall _ _).image e.continuous
    have hsub : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → d p z ∈ (fun x : E => (q x : S)) '' C' := by
      intro z hz0 hz1
      have hzP : d p z ∉ P := fun h =>
        hz0 ((hd p hp).injective ((hdP p hp ⟨⟨z, rfl⟩, h⟩).trans (hd0 p hp).symm))
      obtain ⟨z', hz'⟩ := hw
      have hz'0 : z' ≠ 0 := fun h => (q w).2 (by rw [← hz', h, hd0 p hp]; exact hp)
      obtain ⟨η, hη⟩ := (isPathConnected_compl_singleton_of_one_lt_rank
        (by simp [Complex.rank_real_complex]) (0 : ℂ)).joinedIn z' hz'0 z hz0
      let η' : Path (q w) (⟨d p z, hzP⟩ : (Pᶜ : Set S)) :=
        ⟨⟨fun t => ⟨d p (η t), fun h => hη t ((hd p hp).injective
          ((hdP p hp ⟨⟨η t, rfl⟩, h⟩).trans (hd0 p hp).symm))⟩,
          ((hd p hp).continuous.comp η.continuous).subtype_mk _⟩,
          Subtype.ext ((congrArg (d p) η.source).trans hz'),
          Subtype.ext (congrArg (d p) η.target)⟩
      obtain ⟨x, hx, hqx, hxw⟩ :=
        exists_pieceAt_eq_of_joinedIn hu w₀ (A := V p) ⟨z', hz'⟩ ⟨η', fun t => ⟨η t, rfl⟩⟩
      have hxL : x ∈ L ⟨⟨p, hp⟩, hu.pieceAt w₀ (V p) w ⟨z', hz'⟩⟩ :=
        ⟨⟨z, mem_ball_zero_iff.2 hz1, by rw [hqx]⟩, hx, hxw⟩
      refine ⟨x, ⟨e.symm x, mem_closedBall_zero_iff.2 (not_lt.1 fun h => hempty
        ⟨x, ⟨e.symm x, h, e.apply_symm_apply x⟩, hxL⟩), e.apply_symm_apply x⟩,
          congrArg Subtype.val hqx⟩
    have hclosed := (hC'.image (continuous_subtype_val.comp hq.continuous)).isClosed
    have hp0 : d p 0 ∈ (fun x : E => (q x : S)) '' C' := by
      refine hclosed.closure_subset_iff.2 ?_ (mem_closure_of_tendsto
        (f := fun n : ℕ => d p ((2 : ℂ)⁻¹ ^ (n + 1))) ((hd p hp).continuous.tendsto' 0 _ rfl |>.comp
          ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)).comp
            (tendsto_add_atTop_nat 1))) (Eventually.of_forall fun n => subset_closure (hsub _
          (pow_ne_zero _ (by norm_num)) ?_)))
      · exact hclosed.closure_subset
      · rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (by norm_num) (by omega)
    obtain ⟨x, -, hx⟩ := hp0
    exact (q x).2 (by rw [show (q x : S) = p from hx.trans (hd0 p hp)]; exact hp)
  have hval : ∀ i : ι, ∀ x ∈ L i, lab x = f i.1 i.2 := by
    rintro ⟨⟨p, hp⟩, v⟩ x ⟨hx, h, hv⟩
    rw [hlabp p hp x hx]
    exact congrArg (f p) hv
  have hconst := hTE.label_eq_of_ends lab hD hFin hloc L hends (fun i => f i.1 i.2) hval
  obtain ⟨p, hp⟩ := hne
  obtain ⟨v⟩ : Nonempty (Piece (q w₀) (V p)) := by
    have hz : d p 1 ∉ P := fun h => one_ne_zero
      ((hd p hp).injective ((hdP p hp ⟨⟨1, rfl⟩, h⟩).trans (hd0 p hp).symm))
    exact ⟨Piece.of (x := ⟨d p 1, hz⟩) ⟨1, rfl⟩ (qmk (PathConnectedSpace.somePath _ _))⟩
  exact ⟨f p v, fun g => by rw [← hf p hp]; exact hconst ⟨⟨p, hp⟩, g • v⟩ ⟨⟨p, hp⟩, v⟩⟩

end CyclicSurgery

end
