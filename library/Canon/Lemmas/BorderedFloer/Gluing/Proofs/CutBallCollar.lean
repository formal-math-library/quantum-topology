/-
Collars of the rims of a cut ball from a parametrisation of its surface.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBall
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.LiftAlong

/-!
# Collars for cut balls

If the surface of a cut ball is the image of the surface of a cutting map, curves to curves, the
collars of that cutting map lift: a lift is unique off the curves, and near a curve it stays on one
of the two rims.  So the cut ball is a cutting map.

## Main result

* `BorderedFloer.Gluing.IsBallCut.nonempty_cuttingMap`.
-/

noncomputable section

open Set Metric Function Topology Filter

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {m : ℕ}
  {U F : Set X} {c : Fin m → Set X} {G : E3 → X} {d : Fin m × Bool → E2 → E3}

/-- Near every point of a band over the circle its part of positive height is connected. -/
theorem exists_preconnected_nhds {x : E2 × ℝ} (hx : x ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1)
    {V : Set (E2 × ℝ)} (hV : V ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ V ∧ IsPreconnected (N ∩ sphere (0 : E2) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  have : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyConnectedSpace (sphere (0 : E2) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨O, ⟨hO, hxO, hOc⟩, hOA⟩ :=
    (LocallyConnectedSpace.open_connected_basis (⟨x.1, hx.1⟩ : sphere (0 : E2) 1)).mem_iff.1
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hA))
  obtain ⟨O', hO', rfl⟩ := hO
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨(O' ∩ interior A) ×ˢ ball x.2 ε,
    prod_mem_nhds ((hO'.inter isOpen_interior).mem_nhds ⟨hxO, hOA hxO⟩) (ball_mem_nhds _ hε),
    (Set.prod_mono (inter_subset_right.trans interior_subset) hεB).trans hAB, ?_⟩
  rw [prod_inter_prod]
  refine IsPreconnected.prod ?_ ((convex_ball x.2 ε).inter (convex_Ioc 0 1)).isPreconnected
  convert hOc.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn using 1
  ext z
  exact ⟨fun hz => ⟨⟨z, hz.2⟩, hz.1.1, rfl⟩, by
    rintro ⟨z, hz, rfl⟩; exact ⟨⟨hz, hOA hz⟩, z.2⟩⟩

/-- **A cut ball over the surface of a cutting map is a cutting map.** -/
theorem IsBallCut.nonempty_cuttingMap (h : IsBallCut U F c G d) {U' F' : Set Y}
    {c' : Fin m → Set Y} (P' : Canon.CuttingMap U' F' c') (hF' : IsClosed F') {f : Y → X}
    (hf : ContinuousOn f F') (hbij : BijOn f F' F) (hc : ∀ i, f '' c' i = c i) :
    Nonempty (Canon.CuttingMap U F c) := by
  classical
  set S : Set E2 := sphere 0 1 with hS
  set A : Set (E2 × ℝ) := S ×ˢ Icc (0 : ℝ) 1 with hA
  have hAc : IsCompact A := (isCompact_sphere _ _).prod isCompact_Icc
  have hA0 : ∀ θ ∈ S, ((θ, 0) : E2 × ℝ) ∈ A := fun θ hθ => Canon.mk_zero_mem_sphere_prod hθ
  -- the collars, seen in the surface
  set g : Fin m × Bool → E2 × ℝ → X := fun q a => f (P'.toFun (P'.collar q a)) with hg
  have hgm : ∀ q, ∀ a ∈ A, P'.toFun (P'.collar q a) ∈ F' := fun q a ha =>
    (P'.mapsTo_collar q ha).2
  have hgc : ∀ q, ContinuousOn (g q) A := fun q => hf.comp
    (P'.continuousOn_toFun.comp (P'.continuousOn_collar q) fun a ha => (P'.mapsTo_collar q ha).1)
    fun a ha => hgm q a ha
  have hgF : ∀ q, ∀ a ∈ A, g q a ∈ F := fun q a ha => hbij.mapsTo (hgm q a ha)
  have hcI : ∀ {i : Fin m} {y : Y}, y ∈ F' → f y ∈ c i → y ∈ c' i := by
    intro i y hy hy'
    rw [← hc i] at hy'
    obtain ⟨z, hz, e⟩ := hy'
    exact hbij.injOn (P'.curve_subset i hz) hy e ▸ hz
  have hg0 : ∀ q, ∀ θ ∈ S, g q (θ, 0) ∈ c q.1 := fun q θ hθ => by
    rw [← hc q.1, hg]
    exact mem_image_of_mem f (P'.collar_zero q θ hθ ▸ (P'.apply_rim_mem q hθ).2)
  have hgpos : ∀ q, ∀ a ∈ A, 0 < a.2 → g q a ∉ ⋃ i, c i := fun q a ha hpos hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact P'.collar_notMem_curve q ha hpos (mem_iUnion.2 ⟨i, hcI (hgm q a ha) hi⟩)
  have hgzero : ∀ q, ∀ a ∈ A, g q a ∈ ⋃ i, c i → a.2 = 0 := fun q a ha hm =>
    le_antisymm (not_lt.1 fun hpos => hgpos q a ha hpos hm) ha.2.1
  have hginj : ∀ {q q' a a'}, a ∈ A → a' ∈ A → 0 < a.2 → g q a = g q' a' → q = q' ∧ a = a' := by
    intro q q' a a' ha ha' hpos e
    have e' := hbij.injOn (hgm q a ha) (hgm q' a' ha') e
    have hu := (P'.unique_of_notMem_curve (P'.mapsTo_collar q ha).1 (P'.mapsTo_collar q' ha').1
      (hgm q a ha) (P'.collar_notMem_curve q ha hpos) e'.symm).1
    exact P'.collar_injective ha ha' hu.symm
  -- the lifts
  have hlift : ∀ q, ∃ L : E2 × ℝ → E3, ContinuousOn L A ∧ MapsTo L A (closedBall 0 1) ∧
      ∀ a ∈ A, G (L a) = g q a := fun q => by
    refine exists_continuousOn_lift (D := S ×ˢ Ioc (0 : ℝ) 1) (isCompact_closedBall _ _)
      h.continuousOn_map (hgc q) (fun a ha => h.image_eq ▸ h.subset (hgF q a ha))
      (Set.prod_mono subset_rfl Ioc_subset_Icc_self) ?_
      (fun x hx V hV => exists_preconnected_nhds hx hV)
      ?_ fun a _ => h.finite_fibre _
    · rw [closure_prod_eq, closure_Ioc zero_ne_one]
      exact Set.prod_mono subset_closure subset_rfl
    · intro a ha y hy y' hy' e e'
      have ha' : a ∈ A := Set.prod_mono subset_rfl Ioc_subset_Icc_self ha
      exact ((h.unique_of_notMem_curve hy hy' (e ▸ hgF q a ha') (e ▸ hgpos q a ha' ha.2.1)
        (e'.trans e.symm)).1).symm
  choose L hLc hLm hLg using hlift
  -- each starts on one rim
  have hrim : ∀ q, ∀ θ ∈ S, ∃ s, L q (θ, 0) ∈ d (q.1, s) '' S := fun q θ hθ => by
    obtain ⟨s, θ', hθ', e⟩ := h.exists_eq_disc_of_mem_curve (hLm q (hA0 θ hθ))
      ((hLg q _ (hA0 θ hθ)).symm ▸ hg0 q θ hθ)
    exact ⟨s, θ', hθ', e.symm⟩
  have hrimc : ∀ p, IsClosed (d p '' S) := fun p =>
    ((isCompact_sphere _ _).image_of_continuousOn
      ((h.continuousOn_disc p).mono sphere_subset_closedBall)).isClosed
  have hrimd : ∀ {p p' : Fin m × Bool} {y : E3}, y ∈ d p '' S → y ∈ d p' '' S → p = p' := by
    rintro p p' y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    exact ((h.disc_injective (sphere_subset_closedBall hz') (sphere_subset_closedBall hz) e).1).symm
  obtain ⟨θ₀, hθ₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  choose σ hσ₀ using fun q => hrim q θ₀ hθ₀
  have hσ : ∀ q, ∀ θ ∈ S, L q (θ, 0) ∈ d (q.1, σ q) '' S := fun q θ hθ => by
    have hSc : IsPreconnected S := (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isPreconnected
    have hpre := hSc.image (fun z => L q (z, 0)) ((hLc q).comp
      (continuousOn_id.prodMk continuousOn_const) fun z hz => hA0 z hz)
    by_contra hne
    obtain ⟨s, hs⟩ := hrim q θ hθ
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hpre (d (q.1, σ q) '' S)
      (d (q.1, !σ q) '' S) (hrimc _) (hrimc _) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨s', hs'⟩ := hrim q z hz
        rcases eq_or_ne s' (σ q) with rfl | hne'
        · exact .inl hs'
        · exact .inr (Bool.eq_not.2 hne' ▸ hs'))
      ⟨_, ⟨θ₀, hθ₀, rfl⟩, hσ₀ q⟩
      ⟨_, ⟨θ, hθ, rfl⟩, Bool.eq_not.2 (fun hs' : s = σ q => hne (hs' ▸ hs)) ▸ hs⟩
    exact Bool.not_ne_self (σ q) (congrArg Prod.snd (hrimd hy2 hy1))
  have hband : ∀ i, ∃ O : Set Y, IsOpen O ∧ P'.band i = O ∩ F' := P'.exists_isOpen_band hF'
  choose O hO hband using hband
  set K₀ : Fin m → Set X := fun i => f '' (F' \ O i) with hK₀
  have hF'c : IsCompact F' := by
    refine ((isCompact_closedBall (0 : E3) 1).image_of_continuousOn
      P'.continuousOn_toFun).of_isClosed_subset hF' ?_
    rw [P'.image_eq]; exact P'.subset
  have hK₀c : ∀ i, IsClosed (K₀ i) := fun i =>
    ((hF'c.diff (hO i)).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hcK₀ : ∀ i, ∀ x ∈ c i, x ∉ K₀ i := by
    rintro i x hx ⟨y, ⟨hy, hyO⟩, rfl⟩
    refine hyO (((hband i).le ?_).1)
    obtain ⟨_, ⟨θ, hθ, rfl⟩, e⟩ := (P'.rim_eq (i, true)).ge (hcI hy hx)
    exact mem_iUnion.2 ⟨true, _, ⟨(θ, 0), ⟨hθ, le_rfl, zero_lt_one⟩,
      P'.collar_zero _ θ hθ⟩, e⟩
  -- a point over the surface near a curve, off the curves, is on a lift
  have hnear : ∀ i, ∀ z ∈ closedBall (0 : E3) 1, G z ∈ F → G z ∉ K₀ i → G z ∉ ⋃ j, c j →
      ∃ b, ∃ a ∈ A, a.2 < 1 ∧ 0 < a.2 ∧ L (i, b) a = z := by
    intro i z hz hzF hzK hzc
    obtain ⟨y, hy, hyz⟩ := hbij.surjOn hzF
    have hyO : y ∈ O i := by
      by_contra hn
      exact hzK ⟨y, ⟨hy, hn⟩, hyz⟩
    obtain ⟨b, _, ⟨a, ha, rfl⟩, e⟩ := mem_iUnion.1 ((hband i).ge ⟨hyO, hy⟩)
    have haA : a ∈ A := ⟨ha.1, Ico_subset_Icc_self ha.2⟩
    have hgz : g (i, b) a = G z := by rw [hg, ← hyz, ← e]
    refine ⟨b, a, haA, ha.2.2, ha.2.1.lt_of_ne fun h0 => hzc ?_, ?_⟩
    · rw [← hgz, show a = (a.1, 0) from Prod.ext rfl h0.symm]
      exact mem_iUnion.2 ⟨i, hg0 (i, b) _ ha.1⟩
    · exact (h.unique_of_notMem_curve hz (hLm _ haA) hzF hzc ((hLg _ a haA).trans hgz)).1
  -- both rims of a curve are met
  have hsurj : ∀ i s, ∃ b, σ (i, b) = s := by
    intro i s
    set y := d (i, s) θ₀ with hy
    have hyb := h.disc_mem_closedBall (i, s) (sphere_subset_closedBall hθ₀)
    set R := ⋃ b, L (i, b) '' A
    have hR : IsClosed R :=
      isClosed_iUnion_of_finite fun b => (hAc.image_of_continuousOn (hLc _)).isClosed
    have hyR : y ∈ R := by
      refine hR.closure_subset (mem_closure_iff_nhds.2 fun V hV => ?_)
      obtain ⟨W, hW, hWK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (((h.continuousOn_map) y hyb).preimage_mem_nhdsWithin
          ((hK₀c i).isOpen_compl.mem_nhds (hcK₀ i _ (h.apply_rim_mem (i, s) hθ₀).2)))
      obtain ⟨z, ⟨hzV, hzW⟩, hzs, hzd⟩ := mem_closure_iff_nhds.1
        (h.rim_subset_closure (i, s) (mem_image_of_mem _ hθ₀)) _ (inter_mem hV hW)
      have hzb := sphere_subset_closedBall hzs
      have hzF : G z ∈ F := (h.mem_iff hzb).2 ⟨hzs, fun p hp =>
        hzd (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩)⟩
      have hzc : G z ∉ ⋃ j, c j := fun hm => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        obtain ⟨b, θ, hθ, e⟩ := h.exists_eq_disc_of_mem_curve hzb hj
        exact hzd (mem_iUnion.2 ⟨(j, b), θ, sphere_subset_closedBall hθ, e.symm⟩)
      obtain ⟨b, a, ha, -, -, e⟩ := hnear i z hzb hzF (hWK ⟨hzW, hzb⟩) hzc
      exact ⟨z, hzV, mem_iUnion.2 ⟨b, a, ha, e⟩⟩
    obtain ⟨b, a, ha, e⟩ := mem_iUnion.1 hyR
    have h0 : a.2 = 0 := hgzero _ a ha (by
      rw [← hLg _ a ha, e]
      exact mem_iUnion.2 ⟨i, (h.apply_rim_mem (i, s) hθ₀).2⟩)
    have hm := hσ (i, b) a.1 ha.1
    rw [show (a.1, (0 : ℝ)) = a from Prod.ext rfl h0.symm, e] at hm
    exact ⟨b, congrArg Prod.snd (hrimd hm (mem_image_of_mem _ hθ₀))⟩
  choose β hβ using hsurj
  set src : Fin m × Bool → Fin m × Bool := fun p => (p.1, β p.1 p.2) with hsrc
  have hsrcσ : ∀ p, σ (src p) = p.2 := fun p => hβ p.1 p.2
  have hsrci : Injective src := fun p q e => by
    have h1 : p.1 = q.1 := (congrArg Prod.fst e :)
    exact Prod.ext h1 (by rw [← hsrcσ p, e, hsrcσ q])
  -- the maps of the rims
  have hρ : ∀ q, ∀ θ : S, ∃ θ' : S, d (q.1, σ q) θ' = L q ((θ : E2), 0) := fun q θ => by
    obtain ⟨θ', hθ', e⟩ := hσ q θ θ.2
    exact ⟨⟨θ', hθ'⟩, e⟩
  choose ρ hρ using hρ
  have hρc : ∀ q, Continuous (ρ q) := fun q => by
    refine Continuous.subtype_mk (f := fun θ : S => (ρ q θ : E2)) ?_ fun θ => (ρ q θ).2
    refine continuous_iff_continuousAt.2 fun θ => ?_
    refine Canon.tendsto_of_unique_fibre (isCompact_closedBall (0 : E2) 1)
      (Eventually.of_forall fun z => sphere_subset_closedBall (ρ q z).2)
      (h.continuousOn_disc (q.1, σ q)) ?_ fun z hz e =>
        (h.disc_injective hz (sphere_subset_closedBall (ρ q θ).2) e).2
    have hcont : Continuous fun z : S => L q ((z : E2), 0) :=
      (hLc q).comp_continuous (continuous_subtype_val.prodMk continuous_const) fun z => hA0 _ z.2
    exact (hcont.tendsto θ).congr' (Eventually.of_forall fun z => (hρ q z).symm) |>.trans
      (by rw [hρ q θ])
  have hρb : ∀ q, Bijective (ρ q) := by
    intro q
    refine ⟨fun θ θ' e => Subtype.ext ?_, fun θ' => ?_⟩
    · have e1 : g q ((θ : E2), 0) = g q ((θ' : E2), 0) := by
        rw [← hLg q _ (hA0 _ θ.2), ← hLg q _ (hA0 _ θ'.2), ← hρ, ← hρ, e]
      have e2 := hbij.injOn (hgm q _ (hA0 _ θ.2)) (hgm q _ (hA0 _ θ'.2)) e1
      rw [P'.collar_zero q θ θ.2, P'.collar_zero q θ' θ'.2] at e2
      exact (isBallCut_of_cuttingMap P').rim_eq_or θ.2 θ'.2 e2
    · have hm := (h.apply_rim_mem (q.1, σ q) θ'.2).2
      rw [← hc q.1, ← P'.rim_eq q] at hm
      obtain ⟨_, ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩, e⟩ := hm
      refine ⟨⟨θ, hθ⟩, Subtype.ext (h.rim_eq_or (i := q.1) (b := σ q) (b' := σ q) (ρ q ⟨θ, hθ⟩).2
        θ'.2 ?_)⟩
      rw [hρ q ⟨θ, hθ⟩, hLg q _ (hA0 θ hθ), hg]
      simp only [P'.collar_zero q θ hθ]
      exact e
  let ρh : Fin m × Bool → sphere (0 : E2) 1 ≃ₜ sphere (0 : E2) 1 := fun q =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hρb q)) (hρc q)
  set R : Fin m × Bool → E2 → E2 := fun q => Canon.radialHomeomorph (ρh q).symm with hR
  have hRS : ∀ q, ∀ θ ∈ S, R q θ ∈ S := fun q θ hθ => by
    rw [hS, mem_sphere_zero_iff_norm, hR, Canon.norm_radialHomeomorph]
    exact mem_sphere_zero_iff_norm.1 hθ
  have hRA : ∀ q, ∀ a ∈ A, (R q a.1, a.2) ∈ A := fun q a ha => ⟨hRS q _ ha.1, ha.2⟩
  set col : Fin m × Bool → E2 × ℝ → E3 := fun p a => L (src p) (R (src p) a.1, a.2) with hcol
  have hcolg : ∀ p, ∀ a ∈ A, G (col p a) = g (src p) (R (src p) a.1, a.2) := fun p a ha =>
    hLg _ _ (hRA _ a ha)
  have hcol0 : ∀ p, ∀ θ ∈ S, col p (θ, 0) = d p θ := by
    intro p θ hθ
    have e : R (src p) θ = ((ρh (src p)).symm ⟨θ, hθ⟩ : E2) :=
      Canon.radialHomeomorph_coe (ρh (src p)).symm ⟨θ, hθ⟩
    have e' := hρ (src p) ((ρh (src p)).symm ⟨θ, hθ⟩)
    rw [show ρ (src p) ((ρh (src p)).symm ⟨θ, hθ⟩) = ⟨θ, hθ⟩ from
      (ρh (src p)).apply_symm_apply ⟨θ, hθ⟩, hsrcσ] at e'
    show L (src p) (R (src p) θ, 0) = d p θ
    rw [e, ← e']
  refine ⟨{
    toFun := G
    disc := d
    collar := col
    subset := h.subset
    continuousOn_toFun := h.continuousOn_map
    image_eq := h.image_eq
    continuousOn_disc := h.continuousOn_disc
    mapsTo_disc := h.mapsTo_disc
    disc_injective := h.disc_injective
    apply_disc := h.apply_disc
    eq_or_of_apply_eq := h.eq_or_of_apply_eq
    mem_iff := h.mem_iff
    rim_eq := h.rim_eq
    continuousOn_collar := fun p => (hLc _).comp (Continuous.continuousOn
      (((Canon.radialHomeomorph _).continuous.comp continuous_fst).prodMk continuous_snd))
      fun a ha => hRA _ a ha
    mapsTo_collar := fun p a ha =>
      ⟨hLm _ (hRA _ a ha), show G (col p a) ∈ F from hcolg p a ha ▸ hgF _ _ (hRA _ a ha)⟩
    collar_injective := ?_
    collar_zero := hcol0
    exists_isOpen := ?_ }⟩
  · intro p q a b ha hb e
    rcases ha.2.1.lt_or_eq with hpos | h0
    · obtain ⟨e1, e2⟩ := hginj (hRA (src p) a ha) (hRA (src q) b hb) hpos
        (by rw [← hcolg p a ha, ← hcolg q b hb, e])
      obtain rfl := hsrci e1
      exact ⟨rfl, Prod.ext ((Canon.radialHomeomorph _).injective (congrArg Prod.fst e2))
        (congrArg Prod.snd e2 :)⟩
    · have hb0 : b.2 = 0 := hgzero (src q) (R (src q) b.1, b.2) (hRA (src q) b hb) (by
        rw [← hcolg q b hb, ← e, hcolg p a ha,
          show (R (src p) a.1, a.2) = (R (src p) a.1, (0 : ℝ)) from Prod.ext rfl h0.symm]
        exact mem_iUnion.2 ⟨_, hg0 _ _ (hRS _ _ ha.1)⟩)
      have ea : a = (a.1, 0) := Prod.ext rfl h0.symm
      have eb : b = (b.1, 0) := Prod.ext rfl hb0
      rw [ea, eb, hcol0 p _ ha.1, hcol0 q _ hb.1] at e
      obtain ⟨e1, e2⟩ := h.disc_injective (sphere_subset_closedBall ha.1)
        (sphere_subset_closedBall hb.1) e
      exact ⟨e1, by rw [ea, eb, e2]⟩
  · intro p
    obtain ⟨O₁, hO₁, hO₁e⟩ : ∃ O₁, IsOpen O₁ ∧
        G ⁻¹' (K₀ p.1)ᶜ ∩ closedBall 0 1 = O₁ ∩ closedBall (0 : E3) 1 :=
      continuousOn_iff'.1 h.continuousOn_map _ (hK₀c p.1).isOpen_compl
    set N : Set E3 := ⋃ q : {q // q ≠ p}, col q.1 '' A
    have hcolc : ∀ q, ContinuousOn (col q) A := fun q => (hLc _).comp (Continuous.continuousOn
      (((Canon.radialHomeomorph _).continuous.comp continuous_fst).prodMk continuous_snd))
      fun a ha => hRA _ a ha
    have hN : IsClosed N := isClosed_iUnion_of_finite fun q =>
      (hAc.image_of_continuousOn (hcolc _)).isClosed
    refine ⟨O₁ \ N, hO₁.sdiff hN, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      have haA : a ∈ A := ⟨ha.1, Ico_subset_Icc_self ha.2⟩
      have hmem : col p a ∈ closedBall (0 : E3) 1 := hLm _ (hRA _ a haA)
      refine ⟨⟨(hO₁e.le ⟨?_, hmem⟩).1, ?_⟩, hmem, show G (col p a) ∈ F from
        hcolg p a haA ▸ hgF _ _ (hRA _ a haA)⟩
      · rintro ⟨y, ⟨hy, hyO⟩, e⟩
        rw [hcolg p a haA] at e
        have := hbij.injOn hy (hgm _ _ (hRA _ a haA)) e
        refine hyO (((hband p.1).le (mem_iUnion.2 ⟨(src p).2, ?_⟩)).1)
        exact ⟨_, ⟨(R (src p) a.1, a.2), ⟨hRS _ _ ha.1, ha.2⟩, rfl⟩, this.symm⟩
      · intro hm
        obtain ⟨⟨q, hq⟩, b, hb, e⟩ := mem_iUnion.1 hm
        rcases haA.2.1.lt_or_eq with hpos | h0
        · obtain ⟨e1, -⟩ := hginj (hRA (src p) a haA) (hRA (src q) b hb) hpos
            (by rw [← hcolg p a haA, ← hcolg q b hb, e])
          exact hq (hsrci e1).symm
        · have hb0 : b.2 = 0 := hgzero (src q) (R (src q) b.1, b.2) (hRA (src q) b hb) (by
            rw [← hcolg q b hb, e, hcolg p a haA,
              show (R (src p) a.1, a.2) = (R (src p) a.1, (0 : ℝ)) from Prod.ext rfl h0.symm]
            exact mem_iUnion.2 ⟨_, hg0 _ _ (hRS _ _ ha.1)⟩)
          rw [show b = (b.1, (0 : ℝ)) from Prod.ext rfl hb0,
            show a = (a.1, (0 : ℝ)) from Prod.ext rfl h0.symm, hcol0 q _ hb.1,
            hcol0 p _ ha.1] at e
          exact hq (h.disc_injective (sphere_subset_closedBall hb.1)
            (sphere_subset_closedBall ha.1) e).1
    · rintro z ⟨⟨hz1, hzN⟩, hzb, hzF⟩
      have hzK : G z ∉ K₀ p.1 := (hO₁e.ge ⟨hz1, hzb⟩).1
      by_cases hzc : G z ∈ ⋃ j, c j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hzc
        obtain ⟨s, θ, hθ, rfl⟩ := h.exists_eq_disc_of_mem_curve hzb hj
        by_cases hjp : (j, s) = p
        · exact ⟨(θ, 0), ⟨hθ, le_rfl, zero_lt_one⟩, hjp ▸ hcol0 _ θ hθ⟩
        · exact (hzN (mem_iUnion.2 ⟨⟨(j, s), hjp⟩, (θ, 0), hA0 θ hθ, hcol0 _ θ hθ⟩)).elim
      · obtain ⟨b, a, ha, ha1, -, rfl⟩ := hnear p.1 z hzb hzF hzK hzc
        have hq : src (p.1, σ (p.1, b)) = (p.1, b) := by
          obtain ⟨i, s⟩ := p
          refine Prod.ext rfl ?_
          show β i (σ (i, b)) = b
          have hinj : Injective fun b' => σ (i, b') :=
            Finite.injective_iff_surjective.2 fun s' => ⟨β i s', hβ i s'⟩
          exact hinj (hβ i (σ (i, b)))
        have hRs : ∀ θ ∈ S, R (p.1, b) (Canon.radialHomeomorph (ρh (p.1, b)) θ) = θ := by
          intro θ hθ
          rw [Canon.radialHomeomorph_coe (ρh (p.1, b)) ⟨θ, hθ⟩, hR]
          simp only [Canon.radialHomeomorph_coe, Homeomorph.symm_apply_apply]
        have hmem : ((Canon.radialHomeomorph (ρh (p.1, b)) a.1, a.2) : E2 × ℝ) ∈
            S ×ˢ Ico (0 : ℝ) 1 := ⟨by
          rw [hS, mem_sphere_zero_iff_norm, Canon.norm_radialHomeomorph]
          exact mem_sphere_zero_iff_norm.1 ha.1, ha.2.1, ha1⟩
        have e : col (p.1, σ (p.1, b)) (Canon.radialHomeomorph (ρh (p.1, b)) a.1, a.2) =
            L (p.1, b) a := by
          show L (src _) (R (src _) _, a.2) = _
          rw [hq, hRs _ ha.1]
        by_cases hp : (p.1, σ (p.1, b)) = p
        · exact ⟨_, hmem, hp ▸ e⟩
        · exact (hzN (mem_iUnion.2 ⟨⟨_, hp⟩, _, ⟨hmem.1, Ico_subset_Icc_self hmem.2⟩, e⟩)).elim

end BorderedFloer.Gluing
