import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Thickening
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Loops of a manifold in the product between two dual thickened graphs

In a connected manifold with two dual thickened graphs whose stars lie in charts the preimage of
the shell in the universal covering is path connected: the stars lift, two lifted stars meet over
a tube only, which meets the middle level, and so the path component in the shell of the middle
level of a lifted star is locally constant on the whole covering. So every loop at a point of the
shell is homotopic to a loop in the shell.

## Main results

* `Canon.GraphThickening.surjective_map_shell`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.GraphThickening

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace E] {p : E → X}

/-- On the lifted stars the path component, over the points of height between zero and one, of
their middle levels is locally constant, and at a point of such height it is the component of the
point. -/
theorem exists_levelComponent (T : GraphThickening X) (hp : IsCoveringMap p)
    (hs : T.IsSubordinate) {W : Set E} (hW : W = p ⁻¹' (T.height ⁻¹' Ioo 0 1))
    (hjoin : ∀ x ∈ T.height ⁻¹' Ioo 0 1,
      ∃ y, T.height y = 1 / 2 ∧ JoinedIn (T.height ⁻¹' Ioo 0 1) x y) :
    ∃ G : p ⁻¹' (T.height ⁻¹' Iio 1) → Set E, IsLocallyConstant G ∧
      ∀ z : p ⁻¹' (T.height ⁻¹' Iio 1), (z : E) ∈ W → G z = pathComponentIn W (z : E) := by
  classical
  have hhalf : ∀ {y : X}, T.height y = 1 / 2 → y ∈ T.height ⁻¹' Ioo 0 1 := fun {y} hy => by
    simp only [mem_preimage, mem_Ioo, hy]
    norm_num
  -- the sections over the stars
  choose c _ ht hsub _ using hs
  have hsec : ∀ (v : Fin T.nodeCount) (z : E), p z ∈ T.star v →
      ∃ σ : C((c v).source, E), (∀ y, p (σ y) = y) ∧ ∀ h, σ ⟨p z, h⟩ = z := by
    intro v z hz
    let C := (c v).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (ht v)).trans (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 3))))
    have : SimplyConnectedSpace (c v).source := C.toHomotopyEquiv.simplyConnectedSpace
    have : LocallyPathConnectedSpace (c v).source :=
      locallyPathConnectedSpace_of_isLocalHomeomorph C.isLocalHomeomorph
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      (⟨Subtype.val, continuous_subtype_val⟩ : C((c v).source, X)) ⟨p z, hsub v hz⟩ z rfl
    exact ⟨F, fun y => congrFun hF y, fun h => hF0⟩
  choose σ hσp hσz using hsec
  -- the component of the middle level of a lifted star
  let A : ∀ (v : Fin T.nodeCount) (z : E), p z ∈ T.star v → Set E := fun v z hz =>
    pathComponentIn W (σ v z hz ⟨(T.isPathConnected_level v).nonempty.choose,
      hsub v (T.isPathConnected_level v).nonempty.choose_spec.1⟩)
  have hAq : ∀ (v : Fin T.nodeCount) (z : E) (hz : p z ∈ T.star v) (q : X) (hq : q ∈ T.star v),
      T.height q = 1 / 2 → A v z hz = pathComponentIn W (σ v z hz ⟨q, hsub v hq⟩) := by
    intro v z hz q hq hq2
    obtain ⟨γ, hγ⟩ := (T.isPathConnected_level v).joinedIn q ⟨hq, hq2⟩ _
      (T.isPathConnected_level v).nonempty.choose_spec
    refine pathComponentIn_congr ⟨?_, fun t => ?_⟩
    · exact
        { toFun := fun t => σ v z hz ⟨γ t, hsub v (hγ t).1⟩
          continuous_toFun := (σ v z hz).continuous.comp (by fun_prop)
          source' := congrArg (σ v z hz) (Subtype.ext γ.source)
          target' := congrArg (σ v z hz) (Subtype.ext γ.target) }
    · rw [hW]
      change p (σ v z hz ⟨γ t, hsub v (hγ t).1⟩) ∈ T.height ⁻¹' Ioo 0 1
      rw [hσp]
      exact hhalf (hγ t).2
  -- two lifted stars at one point share the middle level over a tube
  have hshare : ∀ (v w : Fin T.nodeCount) (z : E) (hv : p z ∈ T.star v) (hw : p z ∈ T.star w),
      A v z hv = A w z hw := by
    intro v w z hv hw
    rcases eq_or_ne v w with rfl | hne
    · rfl
    obtain ⟨i, hi, hz⟩ := (T.star_inter v w hne (p z)).1 ⟨hv, hw⟩
    have htube : (T.tube i).target ⊆ T.star v ∩ T.star w := fun y hy =>
      (T.star_inter v w hne y).2 ⟨i, hi, hy⟩
    have hconn : IsPreconnected (T.tube i).target := by
      rw [← (T.tube i).image_source_eq_target, T.source_tube]
      exact ((convex_ball _ _).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.image _
        ((T.tube i).continuousOn.mono (T.source_tube i).ge)
    have : PreconnectedSpace (T.tube i).target := Subtype.preconnectedSpace hconn
    have hfun : (fun y : (T.tube i).target => σ v z hv ⟨y, hsub v (htube y.2).1⟩) =
        fun y : (T.tube i).target => σ w z hw ⟨y, hsub w (htube y.2).2⟩ :=
      hp.eq_of_comp_eq ((σ v z hv).continuous.comp (continuous_subtype_val.subtype_mk _))
        ((σ w z hw).continuous.comp (continuous_subtype_val.subtype_mk _))
        (funext fun y => (hσp v z hv ⟨y, hsub v (htube y.2).1⟩).trans
          (hσp w z hw ⟨y, hsub w (htube y.2).2⟩).symm) ⟨p z, hz⟩
        ((hσz v z hv _).trans (hσz w z hw _).symm)
    have hpt : ((EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ), (1 / 2 : ℝ)) :
        EuclideanSpace ℝ (Fin 2) × ℝ) ∈ (T.tube i).source := by
      rw [T.source_tube]
      refine ⟨?_, by norm_num, by norm_num⟩
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]
      norm_num
    set q := T.tube i (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ), (1 / 2 : ℝ))
    have hq : q ∈ (T.tube i).target := (T.tube i).map_source hpt
    have hq2 : T.height q = 1 / 2 := by
      rw [T.height_tube i _ hpt, PiLp.norm_single]
      norm_num
    rw [hAq v z hv q (htube hq).1 hq2, hAq w z hw q (htube hq).2 hq2]
    exact congrArg (pathComponentIn W) (congrFun hfun ⟨q, hq⟩)
  have hstar : ∀ z : p ⁻¹' (T.height ⁻¹' Iio 1), ∃ v, p z ∈ T.star v := fun z =>
    mem_iUnion.1 (T.iUnion_star.ge z.2)
  choose node hnode using hstar
  let G := fun z : p ⁻¹' (T.height ⁻¹' Iio 1) => A (node z) z (hnode z)
  have hG : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    set v := node z
    obtain ⟨O, hzO, hpO⟩ : ∃ O : OpenPartialHomeomorph E X, (z : E) ∈ O.source ∧ p = O :=
      hp.isLocalHomeomorph z
    set P := p ⁻¹' T.star v
    have hP : IsOpen P := (T.isOpen_star v).preimage hp.continuous
    let s : P → E := fun y => σ v z (hnode z) ⟨p y, hsub v y.2⟩
    have hs' : Continuous s := (σ v z (hnode z)).continuous.comp
      ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
    have hev : ∀ᶠ y : P in 𝓝 ⟨z, hnode z⟩, s y = y := by
      filter_upwards [hs'.continuousAt.preimage_mem_nhds (O.open_source.mem_nhds
          (show s ⟨z, hnode z⟩ ∈ O.source by simp only [s]; rwa [hσz])),
        continuous_subtype_val.continuousAt.preimage_mem_nhds (O.open_source.mem_nhds hzO)]
        with y hy hy'
      refine O.injOn hy hy' ?_
      rw [← hpO]
      exact hσp v z (hnode z) _
    rw [nhds_subtype_eq_comap, eventually_comap] at hev
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hP.mem_nhds (hnode z)),
      continuous_subtype_val.continuousAt.eventually hev] with y hy hyσ
    change A (node y) y (hnode y) = A v z (hnode z)
    rw [hshare (node y) v y (hnode y) hy]
    have hyσ' : s ⟨y, hy⟩ = y := hyσ ⟨y, hy⟩ rfl
    have : PreconnectedSpace (c v).source := Subtype.preconnectedSpace <| by
      rw [← (c v).symm_image_target_eq_source, ht v]
      exact isPreconnected_univ.image _ ((c v).continuousOn_symm.mono (ht v).ge)
    exact congrArg (pathComponentIn W) (congrFun
      (hp.eq_of_comp_eq (σ v y hy).continuous (σ v z (hnode z)).continuous
        (funext fun a => (hσp v y hy a).trans (hσp v z (hnode z) a).symm) ⟨p y, hsub v hy⟩
        ((hσz v y hy _).trans hyσ'.symm)) _)
  refine ⟨G, hG, fun z hzW => ?_⟩
  · rw [hW] at hzW
    obtain ⟨y, hy, γ, hγ⟩ := hjoin (p z) hzW
    have hγ0 : γ.toContinuousMap 0 = p z := γ.source
    set Γ := hp.liftPath γ.toContinuousMap z hγ0
    have hΓ : ∀ t, p (Γ t) = γ t := fun t => congrFun (hp.liftPath_lifts _ _ _) t
    have hΓW : ∀ t, Γ t ∈ W := fun t => by
      rw [hW, mem_preimage, hΓ]
      exact hγ t
    have hΓ1 : ∀ t, Γ t ∈ p ⁻¹' (T.height ⁻¹' Iio 1) := fun t => by
      rw [mem_preimage, hΓ]
      exact (hγ t).2
    let Γ' : Path (z : E) (Γ 1) := ⟨Γ, hp.liftPath_zero _ _ _, rfl⟩
    have h1 : G ⟨Γ 1, hΓ1 1⟩ = G z := by
      have e : (⟨Γ 0, hΓ1 0⟩ : p ⁻¹' (T.height ⁻¹' Iio 1)) = z :=
        Subtype.ext (hp.liftPath_zero _ _ _)
      conv_rhs => rw [← e]
      exact (hG.comp_continuous (f := fun t => (⟨Γ t, hΓ1 t⟩ : p ⁻¹' (T.height ⁻¹' Iio 1)))
        (Γ.continuous.subtype_mk _)).apply_eq_of_preconnectedSpace 1 0
    change G z = _
    rw [← h1]
    set w : p ⁻¹' (T.height ⁻¹' Iio 1) := ⟨Γ 1, hΓ1 1⟩
    have hw : T.height (p w) = 1 / 2 := by
      change T.height (p (Γ 1)) = _
      rw [hΓ, γ.target, hy]
    change A (node w) w (hnode w) = _
    rw [hAq _ _ _ _ (hnode w) hw, hσz]
    exact pathComponentIn_congr ⟨Γ', fun t => hΓW _⟩

/-- In a connected manifold with two dual thickened graphs whose stars lie in charts, every loop at
a point of height strictly between zero and one is homotopic to a loop at such heights. -/
theorem surjective_map_shell [T2Space X] [ConnectedSpace X] (T T' : GraphThickening X)
    (hT : T.IsSubordinate) (hT' : T'.IsSubordinate) (hTT' : ∀ x, T'.height x = 1 - T.height x)
    (hjoin : ∀ x ∈ T.height ⁻¹' Ioo 0 1,
      ∃ y, T.height y = 1 / 2 ∧ JoinedIn (T.height ⁻¹' Ioo 0 1) x y)
    (x : T.height ⁻¹' Ioo 0 1) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T.height ⁻¹' Ioo 0 1, X)) x) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := X) fun a => by
    obtain ⟨V, -, hV, haV, hsc⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) a univ
        Filter.univ_mem
    refine ⟨V, hV.mem_nhds haV, fun b l hl => ?_⟩
    have := hsc.simplyConnectedSpace
    let l' : Path (⟨b, l.source ▸ hl (mem_range_self 0)⟩ : V)
        ⟨b, l.source ▸ hl (mem_range_self 0)⟩ :=
      { toFun := fun t => ⟨l t, hl (mem_range_self t)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  set W := p ⁻¹' (T.height ⁻¹' Ioo 0 1) with hWdef
  have hsh : T'.height ⁻¹' Ioo 0 1 = T.height ⁻¹' Ioo 0 1 := by
    ext y
    simp only [mem_preimage, mem_Ioo, hTT']
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  obtain ⟨G₀, hG₀, hG₀W⟩ := T.exists_levelComponent hp hT (W := W) rfl hjoin
  obtain ⟨G₁, hG₁, hG₁W⟩ := T'.exists_levelComponent hp hT' (W := W) (by rw [hsh]) fun a ha => by
    obtain ⟨y, hy, h⟩ := hjoin a (hsh ▸ ha)
    exact ⟨y, by rw [hTT', hy]; norm_num, hsh.symm ▸ h⟩
  classical
  -- the two functions glue
  let G : E → Set E := fun z =>
    if h : T.height (p z) < 1 then G₀ ⟨z, h⟩ else G₁ ⟨z, by
      have := (T.height_mem (p z)).2
      change T'.height (p z) < 1
      rw [hTT']
      linarith⟩
  have hagree : ∀ (z : E) (h₀ : T.height (p z) < 1) (h₁ : T'.height (p z) < 1),
      G₀ ⟨z, h₀⟩ = G₁ ⟨z, h₁⟩ := fun z h₀ h₁ => by
    have hzW : z ∈ W := ⟨by have := hTT' (p z); linarith, h₀⟩
    rw [hG₀W _ hzW, hG₁W _ hzW]
  have hU₀ : IsOpen {z | T.height (p z) < 1} :=
    isOpen_lt (T.height.continuous.comp hp.continuous) continuous_const
  have hU₁ : IsOpen {z | T'.height (p z) < 1} :=
    isOpen_lt (T'.height.continuous.comp hp.continuous) continuous_const
  have hG : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq G).2 fun z => ?_
    by_cases h : T.height (p z) < 1
    · rw [← map_nhds_subtype_coe_eq_nhds (p := fun z => T.height (p z) < 1) h (hU₀.mem_nhds h),
        Filter.eventually_map]
      filter_upwards [(IsLocallyConstant.iff_eventually_eq G₀).1 hG₀ ⟨z, h⟩] with y hy
      simp only [G, dif_pos h, dif_pos (show T.height (p y.1) < 1 from y.2)]
      exact hy
    · have h' : T'.height (p z) < 1 := by
        rw [hTT']
        linarith
      rw [← map_nhds_subtype_coe_eq_nhds (p := fun z => T'.height (p z) < 1) h' (hU₁.mem_nhds h'),
        Filter.eventually_map]
      filter_upwards [(IsLocallyConstant.iff_eventually_eq G₁).1 hG₁ ⟨z, h'⟩] with y hy
      simp only [G, dif_neg h]
      split_ifs with hy'
      · exact (hagree _ hy' y.2).trans hy
      · exact hy
  intro γ
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨z, hz⟩ := hps x
  have hγ0 : γ.toContinuousMap 0 = p z := γ.source.trans hz.symm
  set Γ := hp.liftPath γ.toContinuousMap z hγ0
  have hΓ1 : p (Γ 1) = x := (congrFun (hp.liftPath_lifts _ _ _) 1).trans γ.target
  have hzW : z ∈ W := by
    rw [hWdef, mem_preimage, hz]
    exact x.2
  have hwW : Γ 1 ∈ W := by
    rw [hWdef, mem_preimage, hΓ1]
    exact x.2
  have hj : JoinedIn W z (Γ 1) := by
    have he : G z = G (Γ 1) := hG.apply_eq_of_preconnectedSpace _ _
    have hG' : ∀ a ∈ W, G a = pathComponentIn W a := fun a ha => by
      simp only [G, dif_pos (show T.height (p a) < 1 from ha.2)]
      exact hG₀W _ ha
    rw [hG' z hzW, hG' _ hwW] at he
    change Γ 1 ∈ pathComponentIn W z
    rw [he]
    exact mem_pathComponentIn_self hwW
  obtain ⟨δ, hδ⟩ := hj
  let δ' : Path x x :=
    { toFun := fun t => ⟨p (δ t), hδ t⟩
      continuous_toFun := (hp.continuous.comp δ.continuous).subtype_mk _
      source' := Subtype.ext ((congrArg p δ.source).trans hz)
      target' := Subtype.ext ((congrArg p δ.target).trans hΓ1) }
  refine ⟨Path.Homotopic.Quotient.mk δ', ?_⟩
  let Γ' : Path z (Γ 1) := ⟨Γ, hp.liftPath_zero _ _ _, rfl⟩
  have h := (SimplyConnectedSpace.paths_homotopic δ Γ').map ⟨p, hp.continuous⟩
  refine (Path.Homotopic.Quotient.mk_map _ _).symm.trans (Path.Homotopic.Quotient.eq.2 ?_)
  have e1 : (δ'.map (continuous_subtype_val)) =
      (δ.map hp.continuous).cast hz.symm hΓ1.symm := Path.ext rfl
  have e2 : γ = (Γ'.map hp.continuous).cast hz.symm hΓ1.symm :=
    Path.ext (hp.liftPath_lifts γ.toContinuousMap z hγ0).symm
  rw [show (δ'.map _ : Path (x : X) x) = _ from e1, e2]
  obtain ⟨H⟩ := h
  exact ⟨H.cast (by ext; rfl) (by ext; rfl)⟩

end Canon.GraphThickening

end
