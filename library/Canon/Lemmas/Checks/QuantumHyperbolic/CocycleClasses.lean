/-
Cocycles of a triangulation with values in `PSL(2, ℂ)` and representations of the fundamental
group.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.SpineCalculus.ColouringClass

/-!
# The first cohomology set of a triangulation

The simplicial 1-cocycles of a quasi-regular triangulation of a closed 3-manifold with values in
`PSL(2, ℂ)`, up to 0-cochains, are the flat `PSL(2, ℂ)`-bundles on the manifold, that is the
representations of the fundamental group up to conjugation.

## Main results

* `Checks.CocycleClasses.isCocycle_iff`: the cocycles are the cochains that represent some
  representation.
* `Checks.CocycleClasses.exists_cochain_iff`: two cocycles differ by a 0-cochain exactly when the
  representations are conjugate.
* `Checks.CocycleClasses.exists_equiv`: the bijection between the two sets of classes.
-/

open Set Filter Topology TuraevViro QuantumHyperbolic SpineCalculus
open scoped unitInterval Manifold

namespace Checks.CocycleClasses

universe u

variable {W : Type u} [TopologicalSpace W] {T : GluedTetrahedra W}
  {z z' : T.Tet → Fin 4 → Fin 4 → PSL2} {x₀ : W} {ρ ρ' : FundamentalGroup W x₀ →* PSL2}

/-! ### From cocycles to flat bundles -/

section Existence

variable (hT : T.IsQuasiRegular) (z)

/-- The values of a cochain between two vertices of the simplex of a point. -/
noncomputable def edgeValues (u w q : W) : Set PSL2 :=
  descend hT (fun t x => {g | ∃ a b, (x : Fin 4 → ℝ) a ≠ 0 ∧ (x : Fin 4 → ℝ) b ≠ 0 ∧
    cornerPoint hT t a = u ∧ cornerPoint hT t b = w ∧ z t a b = g}) q

variable {z}

/-- A cocycle has one value between two vertices of the simplex of a point. -/
theorem edgeValues_eq (hz : IsCocycle T z) {t : T.Tet} {x : stdSimplex ℝ (Fin 4)} {a b : Fin 4}
    (ha : (x : Fin 4 → ℝ) a ≠ 0) (hb : (x : Fin 4 → ℝ) b ≠ 0) :
    edgeValues z hT (cornerPoint hT t a) (cornerPoint hT t b) (tetMap hT t x) = {z t a b} := by
  rw [edgeValues, descend_tetMap hT (fun f x y hx hy => ?_)]
  · ext g
    constructor
    · rintro ⟨c, d, -, -, hc, hd, rfl⟩
      rw [cornerPoint_injective hT t hc, cornerPoint_injective hT t hd]
      rfl
    · rintro rfl
      exact ⟨a, b, ha, hb, rfl, rfl, rfl⟩
  have hne {c : Fin 4} (hc : (x : Fin 4 → ℝ) c ≠ 0) : c ≠ (T.side (f, false)).2 :=
    fun e => hc (e ▸ hx)
  ext g
  constructor
  · rintro ⟨c, d, hc, hd, hu, hw, rfl⟩
    exact ⟨T.perm f c, T.perm f d, by simpa [hy] using hc, by simpa [hy] using hd,
      (cornerPoint_perm hT f (hne hc)).trans hu, (cornerPoint_perm hT f (hne hd)).trans hw,
      hz.2 f c d (hne hc) (hne hd)⟩
  · rintro ⟨c, d, hc, hd, hu, hw, rfl⟩
    obtain ⟨c, rfl⟩ := (T.perm f).surjective c
    obtain ⟨d, rfl⟩ := (T.perm f).surjective d
    simp only [hy, Function.comp_apply, Equiv.symm_apply_apply] at hc hd
    exact ⟨c, d, hc, hd, (cornerPoint_perm hT f (hne hc)).symm.trans hu,
      (cornerPoint_perm hT f (hne hd)).symm.trans hw, (hz.2 f c d (hne hc) (hne hd)).symm⟩

variable (z) in
/-- The value between the chosen vertices of the simplices of two near points. -/
noncomputable def localValue (p q : W) : PSL2 :=
  Classical.epsilon (· ∈ edgeValues z hT (anchor hT p) (anchor hT q) q)

/-- The local value in a tetrahedron at the second point. -/
theorem localValue_eq (hz : IsCocycle T z) {p : W} {t : T.Tet} {x : stdSimplex ℝ (Fin 4)}
    {a b : Fin 4} (ha : (x : Fin 4 → ℝ) a ≠ 0) (hb : (x : Fin 4 → ℝ) b ≠ 0)
    (hu : cornerPoint hT t a = anchor hT p) (hw : cornerPoint hT t b = anchor hT (tetMap hT t x)) :
    localValue z hT p (tetMap hT t x) = z t a b := by
  have e := edgeValues_eq hT hz (t := t) ha hb
  rw [hu, hw] at e
  exact e.subset (Classical.epsilon_spec (p := (· ∈ edgeValues z hT (anchor hT p)
    (anchor hT (tetMap hT t x)) (tetMap hT t x))) ⟨z t a b, e.symm.subset rfl⟩)

/-- The values of a cocycle near a point form a local cocycle. -/
theorem isLocalCocycle_localValue [T2Space W] (hz : IsCocycle T z) :
    IsLocalCocycle (localValue z hT) where
  self p := by
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
    obtain ⟨a, ha, hu⟩ := exists_corner_anchor hT t x
    rw [localValue_eq hT hz ha ha hu hu]
    simpa using hz.1 t a a a
  trans p := by
    have hp := eventually_eventually_nhds.2 (eventually_exists_coords hT p)
    filter_upwards [hp] with y hy
    filter_upwards [hy, eventually_exists_coords hT y] with q hq hq'
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
    obtain ⟨v, rfl, hv⟩ := hq' t x rfl
    obtain ⟨w, rfl, hw⟩ := hy.self_of_nhds t v rfl
    obtain ⟨a, ha, hua⟩ := exists_corner_anchor hT t w
    obtain ⟨b, hb, hub⟩ := exists_corner_anchor hT t v
    obtain ⟨c, hc, huc⟩ := exists_corner_anchor hT t x
    rw [localValue_eq hT hz (hv a (hw a ha)) hc hua huc, localValue_eq hT hz (hw a ha) hb hua hub,
      localValue_eq hT hz (hv b hb) hc hub huc, hz.1]

/-- **Every cocycle gives a flat bundle** with its values on the edges. -/
theorem exists_transport [T2Space W] (hz : IsCocycle T z) :
    ∃ τ : PathTransport W PSL2, ∀ t a b, τ.toFun (edgePath T hT.1 t a b) = z t a b := by
  have hφ := isLocalCocycle_localValue hT hz
  refine ⟨⟨fun {x y} γ => (hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value,
    fun {x y s} γ γ' => ?_, fun {x y γ γ'} h => ?_⟩, fun t a b => ?_⟩
  · rw [Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    generalize hp : hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩ = e
    obtain ⟨⟨q, g⟩, hq⟩ := e
    obtain rfl : q = y := hq
    exact hφ.monodromy_mul_left _ _
  · rw [Path.Homotopic.Quotient.eq.2 h]
  · let seg : I → stdSimplex ℝ (Fin 4) := fun s =>
      ⟨segmentPoint hT.1 t a b s, (segmentPoint hT.1 t a b s).2.1⟩
    choose c hc hu using fun s => exists_corner_anchor hT t (seg s)
    have hh : ∀ r, ∀ᶠ s in 𝓝 r, z t a (c s) =
        z t a (c r) * localValue z hT (edgePath T hT.1 t a b r) (edgePath T hT.1 t a b s) := by
      intro r
      filter_upwards [(edgePath T hT.1 t a b).continuous.continuousAt.eventually
        (eventually_exists_coords hT _)] with s hs
      obtain ⟨y, hy, hle⟩ := hs t (seg s) rfl
      obtain rfl : y = seg r := tetMap_injective hT t (hy.trans rfl)
      change _ = _ * localValue z hT (tetMap hT t (seg r)) (tetMap hT t (seg s))
      rw [localValue_eq hT hz (hle _ (hc r)) (hc s) (hu r) (hu s), hz.1]
    have h0 : c 0 = a := eq_of_apply_single_ne_zero (by simpa [seg, segmentPoint] using hc 0)
    have h1 : c 1 = b := eq_of_apply_single_ne_zero (by simpa [seg, segmentPoint] using hc 1)
    have key := hφ.monodromy_mk (edgePath T hT.1 t a b) (fun s => z t a (c s)) hh
    have haa : z t a a = 1 := by simpa using hz.1 t a a a
    simp only [h0, h1, haa] at key
    exact congrArg (fun e => e.value) key

/-- The values of a flat bundle on the edges are a cocycle. -/
theorem isCocycle_edges (τ : PathTransport W PSL2) :
    IsCocycle T fun t a b => τ.toFun (edgePath T hT.1 t a b) :=
  ⟨fun t a b c => (τ.map_trans _ _).symm.trans
      (τ.map_homotopic (edgePath_homotopic_trans T hT.1 t a b c)).symm,
    fun f _ _ ha hb => τ.toFun_congr _ _ (edgePath_perm hT.1 f ha hb)⟩

end Existence

/-! ### A flat bundle is determined by its values on the edges -/

section Uniqueness

variable (hT : T.IsQuasiRegular) {τ τ' : PathTransport W PSL2}

/-- The transports along the sides of a triangle in a tetrahedron. -/
theorem tetSegment_mul (τ : PathTransport W PSL2) (t : T.Tet) (x y w : stdSimplex ℝ (Fin 4)) :
    τ.toFun (tetSegment hT t x y) * τ.toFun (tetSegment hT t y w) =
      τ.toFun (tetSegment hT t x w) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h := (SimplyConnectedSpace.paths_homotopic (simplexSegment x w)
    ((simplexSegment x y).trans (simplexSegment y w))).map ⟨_, continuous_tetMap hT t⟩
  simp only [ContinuousMap.coe_mk, Path.map_trans] at h
  exact ((τ.map_homotopic h).trans (τ.map_trans _ _)).symm

variable (τ τ') in
/-- The comparison of two flat bundles at a point of the space, along a segment from a vertex. -/
noncomputable def comparison (p : W) : PSL2 :=
  descend hT (fun t x =>
    (τ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ 0⟩ x))⁻¹ *
      τ'.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ 0⟩ x)) p

/-- The comparison does not depend on the vertex. -/
theorem inv_mul_eq (h : ∀ t a b, τ'.toFun (edgePath T hT.1 t a b) =
    τ.toFun (edgePath T hT.1 t a b)) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) (a b : Fin 4) :
    (τ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩ x))⁻¹ *
      τ'.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩ x) =
    (τ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ b⟩ x))⁻¹ *
      τ'.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ b⟩ x) := by
  have e : τ'.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩
      ⟨_, single_mem_stdSimplex ℝ b⟩) = τ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩
      ⟨_, single_mem_stdSimplex ℝ b⟩) :=
    ((τ'.toFun_congr _ _ fun _ => rfl).trans (h t a b)).trans (τ.toFun_congr _ _ fun _ => rfl)
  rw [← tetSegment_mul hT τ t ⟨_, single_mem_stdSimplex ℝ a⟩ ⟨_, single_mem_stdSimplex ℝ b⟩ x,
    ← tetSegment_mul hT τ' t ⟨_, single_mem_stdSimplex ℝ a⟩ ⟨_, single_mem_stdSimplex ℝ b⟩ x, e]
  group

/-- The comparison at a point of a tetrahedron, along the segment from any vertex. -/
theorem comparison_eq (h : ∀ t a b, τ'.toFun (edgePath T hT.1 t a b) =
    τ.toFun (edgePath T hT.1 t a b)) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    comparison hT τ τ' (tetMap hT t x) =
      (τ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩ x))⁻¹ *
        τ'.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩ x) := by
  rw [comparison, descend_tetMap hT (fun f x y hx hy => ?_), inv_mul_eq hT h t x 0 a]
  obtain ⟨b, hb⟩ := exists_ne (T.side (f, false)).2
  rw [inv_mul_eq hT h _ x 0 b, inv_mul_eq hT h _ y 0 (T.perm f b)]
  have e (s : I) :
      tetSegment hT (T.side (f, true)).1 ⟨_, single_mem_stdSimplex ℝ (T.perm f b)⟩ y s =
      tetSegment hT (T.side (f, false)).1 ⟨_, single_mem_stdSimplex ℝ b⟩ x s := by
    refine tetMap_perm hT f ?_ ?_
    · change (1 - (s : ℝ)) * (Pi.single b 1 : Fin 4 → ℝ) _ + (s : ℝ) * (x : Fin 4 → ℝ) _ = 0
      rw [Pi.single_eq_of_ne hb.symm, hx, mul_zero, mul_zero, add_zero]
    · funext c
      change (1 - (s : ℝ)) * (Pi.single (T.perm f b) 1 : Fin 4 → ℝ) c +
          (s : ℝ) * (y : Fin 4 → ℝ) c =
        (1 - (s : ℝ)) * (Pi.single b 1 : Fin 4 → ℝ) ((T.perm f).symm c) +
          (s : ℝ) * (x : Fin 4 → ℝ) ((T.perm f).symm c)
      simp [hy, Pi.single_apply, Equiv.symm_apply_eq]
  rw [τ.toFun_congr _ _ e, τ'.toFun_congr _ _ e]

/-- In a tetrahedron two flat bundles with the same values on the edges differ by the
comparison. -/
theorem toFun_tetSegment (h : ∀ t a b, τ'.toFun (edgePath T hT.1 t a b) =
    τ.toFun (edgePath T hT.1 t a b)) (t : T.Tet) (x y : stdSimplex ℝ (Fin 4)) :
    τ'.toFun (tetSegment hT t x y) =
      (τ.gauge (comparison hT τ τ')).toFun (tetSegment hT t x y) := by
  rw [PathTransport.gauge_toFun, comparison_eq hT h t x 0, comparison_eq hT h t y 0,
    ← tetSegment_mul hT τ t ⟨_, single_mem_stdSimplex ℝ 0⟩ x y,
    ← tetSegment_mul hT τ' t ⟨_, single_mem_stdSimplex ℝ 0⟩ x y]
  group

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [T2Space W]

/-- **A flat bundle on a triangulated 3-manifold is determined by its values on the edges**, up to
a change of the frames that is trivial at the vertices. -/
theorem exists_eq_gauge (h : ∀ t a b, τ'.toFun (edgePath T hT.1 t a b) =
    τ.toFun (edgePath T hT.1 t a b)) :
    ∃ c : W → PSL2, (∀ t a, c (corner T hT.1 t a) = 1) ∧ τ' = τ.gauge c := by
  refine ⟨comparison hT τ τ', fun t a => ?_, PathTransport.ext' fun γ =>
    PathTransport.eq_of_forall_nhds _ _ (fun p => ?_) γ⟩
  · have e (τ : PathTransport W PSL2) : τ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩
        ⟨_, single_mem_stdSimplex ℝ a⟩) = 1 := by
      simpa using tetSegment_mul hT τ t ⟨_, single_mem_stdSimplex ℝ a⟩
        ⟨_, single_mem_stdSimplex ℝ a⟩ ⟨_, single_mem_stdSimplex ℝ a⟩
    refine (comparison_eq hT h t ⟨_, single_mem_stdSimplex ℝ a⟩ a).trans ?_
    rw [e, e, inv_one, one_mul]
  obtain ⟨U, hU, hp, hom⟩ := exists_isOpen_paths_homotopic p
  have hO (t : T.Tet) : IsOpen {y : stdSimplex ℝ (Fin 4) | ∃ w, tetMap hT t w = p ∧
      ∀ u, tetMap hT t (simplexSegment w y u) ∈ U} := by
    simp only [ofPred_exists]
    refine isOpen_iUnion fun w => ?_
    by_cases hw : tetMap hT t w = p
    · simp only [hw, true_and]
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hc : Continuous fun q : stdSimplex ℝ (Fin 4) × I =>
          tetMap hT t (simplexSegment w q.1 q.2) :=
        (continuous_tetMap hT t).comp (Continuous.subtype_mk (by fun_prop) _)
      filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
        (x₀ := y) (P := fun y u => tetMap hT t (simplexSegment w y u) ∈ U)
        fun u _ => hc.continuousAt (hU.mem_nhds (hy u))] with y' hy' u
      exact hy' u (mem_univ u)
    · simp [hw]
  have hV : ∀ᶠ q in 𝓝 p, ∀ t y, tetMap hT t y = q → ∃ w, tetMap hT t w = p ∧
      ∀ u, tetMap hT t (simplexSegment w y u) ∈ U :=
    eventually_all.2 fun t => eventually_coords_mem hT t (hO t) fun y hy => ⟨y, hy, fun u => by
      have : simplexSegment y y u = y := Subtype.ext (by
        change (1 - (u : ℝ)) • (y : Fin 4 → ℝ) + (u : ℝ) • (y : Fin 4 → ℝ) = y
        rw [← add_smul, sub_add_cancel, one_smul])
      rwa [this, hy]⟩
  refine ⟨_, inter_mem hV (hU.mem_nhds hp), fun a b γ hγ => ?_⟩
  have spoke {q : W} (hq : ∀ t y, tetMap hT t y = q → ∃ w, tetMap hT t w = p ∧
      ∀ u, tetMap hT t (simplexSegment w y u) ∈ U) : ∃ δ : Path p q, range δ ⊆ U ∧
      τ'.toFun δ = (τ.gauge (comparison hT τ τ')).toFun δ := by
    obtain ⟨t, y, rfl⟩ := exists_tetMap_eq hT q
    obtain ⟨w, rfl, hw⟩ := hq t y rfl
    exact ⟨tetSegment hT t w y, range_subset_iff.2 hw, toFun_tetSegment hT h t w y⟩
  obtain ⟨δ, hδ, eδ⟩ := spoke (γ.source ▸ (hγ 0).1)
  obtain ⟨ε, hε, eε⟩ := spoke (γ.target ▸ (hγ 1).1)
  have hh := hom ε (δ.trans γ) hε (by
    rw [Path.trans_range]
    exact union_subset hδ (range_subset_iff.2 fun t => (hγ t).2))
  have e' := (τ'.map_homotopic hh).trans (τ'.map_trans _ _)
  have e := ((τ.gauge (comparison hT τ τ')).map_homotopic hh).trans
    ((τ.gauge (comparison hT τ τ')).map_trans _ _)
  rw [eε, e, eδ] at e'
  exact (mul_left_cancel e').symm

end Uniqueness

/-! ### Classes of cocycles and classes of representations -/

section Classes

variable {h : ∀ t a, ¬ T.ideal t a}

/-- **The class of a cochain, by flat bundles**: a cochain is in the class of `ρ` exactly when its
values are those on the edges of a flat bundle whose holonomy is a conjugate of `ρ`. -/
theorem represents_iff [PathConnectedSpace W] : Represents T h z ρ ↔
    ∃ τ : PathTransport W PSL2, (∀ t a b, τ.toFun (edgePath T h t a b) = z t a b) ∧
      ∃ g, ∀ ℓ, ρ ℓ = g * τ.holonomyHom x₀ ℓ * g⁻¹ := by
  constructor
  · rintro ⟨F, h1, h2⟩
    have key {p q : W} (ξ ξ' : Path.Homotopic.Quotient x₀ p) (γ : Path.Homotopic.Quotient p q) :
        (F p ξ)⁻¹ * F q (ξ.trans γ) = (F p ξ')⁻¹ * F q (ξ'.trans γ) := by
      have e : ξ' = (ξ'.trans ξ.symm).trans ξ := by
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      rw [e, h2, Path.Homotopic.Quotient.trans_assoc, h2]
      group
    let r (p : W) : Path.Homotopic.Quotient x₀ p := .mk (PathConnectedSpace.somePath x₀ p)
    let τ : PathTransport W PSL2 :=
      { toFun := fun {p q} γ => (F p (r p))⁻¹ * F q ((r p).trans (.mk γ))
        map_trans := fun {p q s} γ γ' => by
          rw [key (r q) ((r p).trans (.mk γ)) (.mk γ'), Path.Homotopic.Quotient.trans_assoc,
            mul_assoc, mul_inv_cancel_left, Path.Homotopic.Quotient.mk_trans]
        map_homotopic := fun {p q γ γ'} hγ => by
          rw [Path.Homotopic.Quotient.eq.2 hγ] }
    refine ⟨τ, fun t a b => (congrArg _ (h1 t a b _)).trans (inv_mul_cancel_left _ _),
      F x₀ (.refl x₀), fun ℓ => ?_⟩
    obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective ℓ
    have e := h2 x₀ (.mk ℓ) (.refl x₀)
    rw [Path.Homotopic.Quotient.trans_refl] at e
    change ρ (FundamentalGroup.fromPath (.mk ℓ)) =
      _ * ((F _ (r _))⁻¹ * F _ ((r _).trans (.mk ℓ)))⁻¹ * _
    rw [key (r x₀) (.refl x₀), Path.Homotopic.Quotient.refl_trans, e]
    group
  · rintro ⟨τ, h1, g, h2⟩
    refine ⟨fun p ξ => g * Quotient.lift (fun γ : Path x₀ p => τ.toFun γ)
      (fun _ _ hγ => τ.map_homotopic hγ) ξ, fun t a b => ?_, fun p => ?_⟩
    · rintro ⟨ξ⟩
      change g * τ.toFun (ξ.trans _) = g * τ.toFun ξ * _
      rw [τ.map_trans, h1, mul_assoc]
    · rintro ⟨ℓ⟩ ⟨ξ⟩
      have e : ρ (FundamentalGroup.fromPath (Quot.mk _ ℓ)) = g * (τ.toFun ℓ)⁻¹ * g⁻¹ :=
        h2 (FundamentalGroup.fromPath (.mk ℓ))
      change g * τ.toFun (ℓ.trans ξ) = (ρ (FundamentalGroup.fromPath (Quot.mk _ ℓ)))⁻¹ *
        (g * τ.toFun ξ)
      rw [τ.map_trans, e]
      group

variable (hT : T.IsQuasiRegular) [T2Space W] [PathConnectedSpace W]
include hT

/-- The cocycles are the cochains in the class of a representation. -/
theorem isCocycle_iff : IsCocycle T z ↔
    ∃ ρ : FundamentalGroup W x₀ →* PSL2, Represents T hT.1 z ρ := by
  refine ⟨fun hz => ?_, fun ⟨ρ, hρ⟩ => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_transport hT hz
    exact ⟨τ.holonomyHom x₀, represents_iff.2 ⟨τ, hτ, 1, fun ℓ => by group⟩⟩
  · obtain ⟨τ, hτ, -⟩ := represents_iff.1 hρ
    obtain rfl : _ = z := funext fun t => funext fun a => funext fun b => hτ t a b
    exact isCocycle_edges hT τ

/-- Two cochains in the classes of two representations differ by a 0-cochain exactly when the
representations are conjugate. -/
theorem exists_cochain_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hz : Represents T hT.1 z ρ) (hz' : Represents T hT.1 z' ρ') :
    (∃ c : W → PSL2, ∀ t a b,
      z' t a b = (c (corner T hT.1 t a))⁻¹ * z t a b * c (corner T hT.1 t b)) ↔
      ∃ g, ∀ ℓ, ρ' ℓ = g * ρ ℓ * g⁻¹ := by
  obtain ⟨τ, hτ, g, hg⟩ := represents_iff.1 hz
  obtain ⟨τ', hτ', g', hg'⟩ := represents_iff.1 hz'
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, -, rfl⟩ := exists_eq_gauge hT (τ := τ.gauge c) (τ' := τ') fun t a b => by
      rw [PathTransport.gauge_toFun, hτ, hτ', hc]
    refine ⟨g' * (d x₀)⁻¹ * (c x₀)⁻¹ * g⁻¹, fun ℓ => ?_⟩
    rw [hg', hg, PathTransport.holonomyHom_gauge, PathTransport.holonomyHom_gauge]
    group
  · rintro ⟨k, hk⟩
    obtain ⟨c, rfl⟩ := τ.exists_gauge_eq_of_conj τ' fun x =>
      ⟨x₀, PathConnectedSpace.joined x₀ x, g⁻¹ * k⁻¹ * g', fun ℓ => by
        have e := hk (FundamentalGroup.fromPath (.mk ℓ))
        rw [hg, hg', PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at e
        have e' : τ'.toFun ℓ = g'⁻¹ * (g' * (τ'.toFun ℓ)⁻¹ * g'⁻¹)⁻¹ * g' := by group
        rw [e', e]
        group⟩
    exact ⟨c, fun t a b => by rw [← hτ', ← hτ, PathTransport.gauge_toFun]⟩

/-- **The first cohomology set of a triangulation.** For a quasi-regular triangulation of a
connected 3-manifold, the cocycles with values in `PSL(2, ℂ)` up to 0-cochains are in bijection with
the representations of the fundamental group up to conjugation, each with those that it
represents. -/
theorem exists_equiv [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (x₀ : W) :
    ∃ e : Quot (fun z z' : {z : T.Tet → Fin 4 → Fin 4 → PSL2 // IsCocycle T z} =>
        ∃ c : W → PSL2, ∀ t a b, z'.1 t a b =
          (c (corner T hT.1 t a))⁻¹ * z.1 t a b * c (corner T hT.1 t b)) ≃
      Quot (fun ρ ρ' : FundamentalGroup W x₀ →* PSL2 => ∃ g, ∀ ℓ, ρ' ℓ = g * ρ ℓ * g⁻¹),
      ∀ z ρ, e (Quot.mk _ z) = Quot.mk _ ρ ↔ Represents T hT.1 z.1 ρ := by
  have heq : Equivalence fun ρ ρ' : FundamentalGroup W x₀ →* PSL2 =>
      ∃ g, ∀ ℓ, ρ' ℓ = g * ρ ℓ * g⁻¹ :=
    ⟨fun ρ => ⟨1, fun ℓ => by group⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, fun ℓ => by rw [hg]; group⟩,
      fun ⟨g, hg⟩ ⟨k, hk⟩ => ⟨k * g, fun ℓ => by rw [hk, hg]; group⟩⟩
  choose R hR using fun z : {z : T.Tet → Fin 4 → Fin 4 → PSL2 // IsCocycle T z} =>
    (isCocycle_iff hT (x₀ := x₀)).1 z.2
  have hiff (z : {z : T.Tet → Fin 4 → Fin 4 → PSL2 // IsCocycle T z})
      (ρ : FundamentalGroup W x₀ →* PSL2) :
      (∃ g, ∀ ℓ, ρ ℓ = g * R z ℓ * g⁻¹) ↔ Represents T hT.1 z.1 ρ := by
    refine ⟨fun ⟨k, hk⟩ => ?_,
      fun h => (exists_cochain_iff hT (hR z) h).1 ⟨1, fun t a b => by simp⟩⟩
    obtain ⟨τ, hτ, g, hg⟩ := represents_iff.1 (hR z)
    exact represents_iff.2 ⟨τ, hτ, k * g, fun ℓ => by rw [hk, hg]; group⟩
  refine ⟨Equiv.ofBijective (Quot.map R fun z z' => (exists_cochain_iff hT (hR z) (hR z')).1)
    ⟨?_, ?_⟩, fun z ρ => (heq.quot_mk_eq_iff _ _).trans (hiff z ρ)⟩
  · rintro ⟨z⟩ ⟨z'⟩ h
    exact Quot.sound ((exists_cochain_iff hT (hR z) (hR z')).2 ((heq.quot_mk_eq_iff _ _).1 h))
  · rintro ⟨ρ⟩
    obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq x₀ ρ
    have hz : Represents T hT.1 (fun t a b => τ.toFun (edgePath T hT.1 t a b)) ρ :=
      represents_iff.2 ⟨τ, fun _ _ _ => rfl, 1, fun ℓ => by rw [hτ]; group⟩
    exact ⟨Quot.mk _ ⟨_, isCocycle_edges hT τ⟩, (heq.quot_mk_eq_iff _ _).2 ((hiff _ ρ).2 hz)⟩

end Classes

end Checks.CocycleClasses
