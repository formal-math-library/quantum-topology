/-
Loops along which a point can be pushed by the members of a group of homeomorphisms.
-/
import Canon.Lemmas.Surface.PointPush.ContinuousPush
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The subgroup of pushes, and pushing two points

For a subgroup `Γ` of the homeomorphisms of `S` and a point `x`, `pushes Γ x` consists of the
classes of the loops along which an isotopy from the identity with end in `Γ` moves `x`.

* `Surface.DehnLickorish.mapOfEq_mem_pushes`: conjugation moves pushes by its map.
* `Surface.DehnLickorish.exists_mem_isotopicThrough_fixing_pair`: if all loops at `p`, and all
  loops at `q` of the surface without `p`, are pushes of `Γ`, then a homeomorphism fixing `p`, `q`
  that is isotopic to the identity is isotopic fixing `p`, `q` to a member of `Γ`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter
open Homeomorph (fixing IsotopicThrough)
open FundamentalGroup (fromPath)

noncomputable section

namespace Surface.DehnLickorish

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

/-- In a locally compact, locally connected Hausdorff space the inverses of a continuous family
of homeomorphisms form a continuous family. -/
theorem continuous_symm_family [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    {F : T → X ≃ₜ X} (hF : Continuous fun p : T × X => F p.1 p.2) :
    Continuous fun p : T × X => (F p.1).symm p.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t₀, y₀⟩ U hU
  obtain ⟨x₀, rfl⟩ : ∃ x₀, F t₀ x₀ = y₀ := ⟨_, (F t₀).apply_symm_apply y₀⟩
  change (fun p : T × X => (F p.1).symm p.2) ⁻¹' U ∈ 𝓝 (t₀, F t₀ x₀)
  replace hU : U ∈ 𝓝 x₀ := by simpa using hU
  obtain ⟨D, hD, hDU, hDc⟩ := local_compact_nhds hU
  -- near `t₀` the image of the frontier of `D` keeps away from `F t₀ x₀`
  have h1 : ∀ᶠ q : T × X in 𝓝 (t₀, F t₀ x₀), ∀ x ∈ frontier D, F q.1 x ≠ q.2 := by
    refine (hDc.of_isClosed_subset isClosed_frontier
      hDc.isClosed.frontier_subset).eventually_forall_of_forall_eventually fun x hx => ?_
    have hne : F t₀ x ≠ F t₀ x₀ := fun h => by
      rw [(F t₀).injective h] at hx
      exact hx.2 (mem_interior_iff_mem_nhds.2 hD)
    exact ((isOpen_ne_fun (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)).mem_nhds
        (show ((t₀, F t₀ x₀), x) ∈ {q : (T × X) × X | F q.1.1 q.2 ≠ q.1.2} from hne))
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVQ⟩ :=
    (LocallyConnectedSpace.open_connected_basis (F t₀ x₀)).mem_iff.1 hQ
  have h2 : ∀ᶠ t in 𝓝 t₀, F t x₀ ∈ V :=
    ((hF.comp (continuous_id.prodMk continuous_const)).tendsto t₀).eventually (hVo.mem_nhds hxV)
  rw [nhds_prod_eq]
  filter_upwards [(hP.and h2).prod_mk (hVo.mem_nhds hxV)]
  rintro ⟨t, y⟩ ⟨⟨hPt, htV⟩, hy⟩
  -- the connected set `V` misses the image of the frontier and meets that of the interior
  have hsub : V ⊆ F t '' interior D := by
    refine hVc.isPreconnected.subset_left_of_subset_union ((F t).isOpenMap _ isOpen_interior)
      ((F t).isOpenMap _ hDc.isClosed.isOpen_compl) ?_ ?_
      ⟨_, htV, mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hD)⟩
    · exact (disjoint_compl_right.mono_left interior_subset).image (F t).injective.injOn
        (subset_univ _) (subset_univ _)
    · intro z hz
      obtain ⟨x, rfl⟩ := (F t).surjective z
      by_cases hx : x ∈ interior D
      · exact Or.inl (mem_image_of_mem _ hx)
      · refine Or.inr (mem_image_of_mem _ fun hxD => hPQ hPt (hVQ hz) x ?_ rfl)
        exact ⟨subset_closure hxD, hx⟩
  obtain ⟨x, hx, rfl⟩ := hsub hy
  change (F t).symm (F t x) ∈ U
  rw [Homeomorph.symm_apply_apply]
  exact hDU (interior_subset hx)

section Pushes

variable {Γ Γ' : Subgroup (X ≃ₜ X)} {x : X}

/-- An isotopy from the identity with end in `Γ` moves `x` along a loop of class `γ`. -/
def IsPush (Γ : Subgroup (X ≃ₜ X)) (x : X) (γ : FundamentalGroup X x) : Prop :=
  ∃ F : I → X ≃ₜ X, Continuous (fun p : I × X => F p.1 p.2) ∧ F 0 = 1 ∧ F 1 ∈ Γ ∧
    ∃ q : Path x x, (∀ t, q t = F t x) ∧ fromPath (Path.Homotopic.Quotient.mk q) = γ

/-- Two isotopies are run one after the other. -/
theorem IsPush.mul {γ γ' : FundamentalGroup X x} (h : IsPush Γ x γ) (h' : IsPush Γ x γ') :
    IsPush Γ x (γ' * γ) := by
  obtain ⟨F, hF, hF0, hF1, q, hq, rfl⟩ := h
  obtain ⟨L, hL, hL0, hL1, r, hr, rfl⟩ := h'
  have hFx : F 1 x = x := by rw [← hq, q.target]
  set π' : ℝ → I := projIcc 0 1 zero_le_one
  have hc : Continuous π' := continuous_projIcc
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then F (π' (2 * t)) else L (π' (2 * t - 1)) * F 1,
    ?_, ?_, ?_, q.trans r, fun t => ?_, FundamentalGroup.fromPath_mk_trans q r⟩
  · have e : (fun p : I × X =>
        (if (p.1 : ℝ) ≤ 1 / 2 then F (π' (2 * p.1)) else L (π' (2 * p.1 - 1)) * F 1) p.2) =
        fun p : I × X => if (p.1 : ℝ) ≤ 1 / 2 then F (π' (2 * p.1)) p.2
          else L (π' (2 * p.1 - 1)) (F 1 p.2) := by
      funext p
      split_ifs <;> rfl
    rw [e]
    have h2 : Continuous fun p : I × X => 2 * (p.1 : ℝ) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    refine Continuous.if_le (hF.comp ((hc.comp h2).prodMk continuous_snd))
      (hL.comp ((hc.comp (h2.sub continuous_const)).prodMk
        ((F 1).continuous.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    norm_num [π', hp, hL0]
  · simp [π', hF0]
  · norm_num [π']
    exact Γ.mul_mem hL1 hF1
  · rw [Path.trans_apply]
    beta_reduce
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h1, if_pos h1, ← hq]
      exact congrArg q (projIcc_of_mem zero_le_one _).symm
    · rw [dif_neg h1, if_neg h1]
      change _ = L _ (F 1 x)
      rw [hFx, ← hr]
      exact congrArg r (projIcc_of_mem zero_le_one _).symm

/-- An isotopy run backwards. -/
theorem IsPush.inv {γ : FundamentalGroup X x} (h : IsPush Γ x γ) : IsPush Γ x γ⁻¹ := by
  obtain ⟨F, hF, hF0, hF1, q, hq, rfl⟩ := h
  have hFx : (F 1).symm x = x := by rw [Homeomorph.symm_apply_eq, ← hq, q.target]
  refine ⟨fun t => F (σ t) * (F 1)⁻¹, ?_, ?_, ?_, q.symm, fun t => ?_, rfl⟩
  · exact hF.comp (((unitInterval.continuous_symm).comp continuous_fst).prodMk
      ((F 1).symm.continuous.comp continuous_snd))
  · simp
  · simp [hF0, hF1]
  · change q (σ t) = F (σ t) ((F 1).symm x)
    rw [hFx, ← hq]

variable (Γ x) in
/-- The classes of the loops along which `x` is pushed by isotopies with end in `Γ`. -/
def pushes : Subgroup (FundamentalGroup X x) where
  carrier := {γ | IsPush Γ x γ}
  one_mem' := ⟨fun _ => 1, continuous_snd, rfl, Γ.one_mem, Path.refl x, fun _ => rfl, rfl⟩
  mul_mem' h h' := IsPush.mul h' h
  inv_mem' h := IsPush.inv h

/-- Conjugation by `h` moves the pushes of `Γ` at `x` by the map of `h` to pushes of `Γ'`. -/
theorem mapOfEq_mem_pushes (h : X ≃ₜ X) (hΓ : ∀ g ∈ Γ, h * g * h⁻¹ ∈ Γ') {y : X} (hy : h x = y)
    {γ : FundamentalGroup X x} (hγ : γ ∈ pushes Γ x) :
    FundamentalGroup.mapOfEq (h : C(X, X)) hy γ ∈ pushes Γ' y := by
  obtain ⟨F, hF, hF0, hF1, q, hq, rfl⟩ := hγ
  subst hy
  have hc : Continuous fun p : I × X => (h * F p.1 * h⁻¹ : X ≃ₜ X) p.2 :=
    h.continuous.comp (hF.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))
  refine ⟨fun t => h * F t * h⁻¹, hc, by simp [hF0], hΓ _ hF1, q.map h.continuous,
    fun t => ?_, ?_⟩
  · change h (q t) = h (F t (h.symm (h x)))
    rw [h.symm_apply_apply, hq]
  · rw [FundamentalGroup.mapOfEq_apply]
    rfl

end Pushes

section Puncture

variable [T2Space X] (p : X)

/-- The space without the point `p`. -/
def puncturedAt : TopologicalSpace.Opens X := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- A point other than `p` lies in the space without `p`. -/
theorem mem_puncturedAt {y : X} : y ∈ puncturedAt p ↔ y ≠ p := Iff.rfl

/-- A map fixing `p` restricted to the space without `p`. -/
def puncture : ↥(fixing ({p} : Set X)) →* (puncturedAt p ≃ₜ puncturedAt p) where
  toFun f := (f : X ≃ₜ X).subtype fun y => not_congr ⟨fun h => by rw [h]; exact f.2 p rfl,
    fun h => (f : X ≃ₜ X).injective (h.trans (f.2 p rfl).symm)⟩
  map_one' := Homeomorph.ext fun _ => rfl
  map_mul' _ _ := Homeomorph.ext fun _ => rfl

/-- The restriction at a point is the map. -/
theorem coe_puncture_apply (f : ↥(fixing ({p} : Set X))) (y : puncturedAt p) :
    (puncture p f y : X) = (f : X ≃ₜ X) y := rfl

/-- The members of `Γ` fixing `p`, as homeomorphisms of the space without `p`. -/
def punctureGroup (Γ : Subgroup (X ≃ₜ X)) : Subgroup (puncturedAt p ≃ₜ puncturedAt p) :=
  (Γ.subgroupOf (fixing {p})).map (puncture p)

/-- A self-map of the space without `p`, extended by `p`. -/
def extendFun (f : puncturedAt p → puncturedAt p) : X → X :=
  extend Subtype.val (Subtype.val ∘ f) id

variable {p}

/-- An isotopy from the identity through maps fixing `p` whose end is in `Γ` gives a push of the
space without `p`. -/
theorem fromPath_mem_pushes_puncture {Γ : Subgroup (X ≃ₜ X)} {F : I → X ≃ₜ X}
    (hF : Continuous fun q : I × X => F q.1 q.2) (hFp : ∀ t, F t p = p) (hF0 : F 0 = 1)
    (hF1 : F 1 ∈ Γ) {y : puncturedAt p} {q : Path y y} (hq : ∀ t, (q t : X) = F t y) :
    fromPath (Path.Homotopic.Quotient.mk q) ∈
      pushes (punctureGroup p Γ) y := by
  have hm : ∀ t, F t ∈ fixing ({p} : Set X) := fun t z hz => by
    rw [mem_singleton_iff.1 hz, hFp]
  exact ⟨fun t => puncture p ⟨F t, hm t⟩,
    (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _,
    Homeomorph.ext fun z => Subtype.ext (congrArg (fun g : X ≃ₜ X => g z) hF0),
    Subgroup.mem_map.2 ⟨⟨F 1, hm 1⟩, hF1, rfl⟩, q, fun t => Subtype.ext (hq t), rfl⟩

/-- The extension at a point other than `p`. -/
theorem extendFun_coe (f : puncturedAt p → puncturedAt p) (y : puncturedAt p) :
    extendFun p f y = f y :=
  Subtype.val_injective.extend_apply _ _ y

/-- The extension fixes `p`. -/
theorem extendFun_self (f : puncturedAt p → puncturedAt p) : extendFun p f p = p :=
  extend_apply' _ _ _ fun ⟨y, hy⟩ => y.2 hy

variable [CompactSpace X] [LocallyConnectedSpace X]

/-- The extensions of a continuous family of homeomorphisms of the space without `p` form a
continuous family. -/
theorem continuous_extendFun {F : T → puncturedAt p ≃ₜ puncturedAt p}
    (hF : Continuous fun q : T × puncturedAt p => F q.1 q.2) :
    Continuous fun q : T × X => extendFun p (F q.1) q.2 := by
  have := (puncturedAt p).isOpen.locallyConnectedSpace
  have := (puncturedAt p).isOpen.locallyCompactSpace
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t₀, y⟩
  by_cases hy : y ∈ puncturedAt p
  · refine ((Topology.IsOpenEmbedding.id.prodMap (puncturedAt p).isOpen.isOpenEmbedding_subtypeVal
      ).continuousAt_iff (x := (t₀, (⟨y, hy⟩ : puncturedAt p)))).1 ?_
    refine Continuous.continuousAt ?_
    simp only [comp_def, Prod.map, id_eq, extendFun_coe]
    exact continuous_subtype_val.comp hF
  · obtain rfl : y = p := by simpa [mem_puncturedAt] using hy
    intro U hU
    change (fun q : T × X => extendFun y (F q.1) q.2) ⁻¹' U ∈ 𝓝 (t₀, y)
    replace hU : U ∈ 𝓝 y := by simpa [extendFun_self] using hU
    obtain ⟨O, hOU, hO, hyO⟩ := mem_nhds_iff.1 hU
    have hK : IsCompact ((Subtype.val : puncturedAt y → X) ⁻¹' Oᶜ) := by
      refine Subtype.isCompact_iff.2 ?_
      have hsub : (Oᶜ : Set X) ⊆ range (Subtype.val : puncturedAt y → X) := fun z hz =>
        ⟨⟨z, fun e => hz (by rw [e]; exact hyO)⟩, rfl⟩
      rw [image_preimage_eq_of_subset hsub]
      exact hO.isClosed_compl.isCompact
    -- near `(t₀, y)` no point of the compact set comes from `q.2`
    have h1 : ∀ᶠ q : T × X in 𝓝 (t₀, y), ∀ z ∈ (Subtype.val : puncturedAt y → X) ⁻¹' Oᶜ,
        ((F q.1).symm z : X) ≠ q.2 :=
      hK.eventually_forall_of_forall_eventually fun z _ =>
        (isOpen_ne_fun (continuous_subtype_val.comp ((continuous_symm_family hF).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
          (continuous_snd.comp continuous_fst)).mem_nhds
          (show ((F t₀).symm z : X) ≠ y from ((F t₀).symm z).2)
    refine mem_of_superset h1 fun q hq => ?_
    change extendFun y (F q.1) q.2 ∈ U
    by_cases hq' : q.2 ∈ puncturedAt y
    · refine hOU ?_
      rw [show q.2 = ((⟨q.2, hq'⟩ : puncturedAt y) : X) from rfl, extendFun_coe]
      refine by_contra fun hn => hq _ hn ?_
      rw [Homeomorph.symm_apply_apply]
    · obtain h : q.2 = y := by simpa [mem_puncturedAt] using hq'
      rw [h, extendFun_self]
      exact mem_of_mem_nhds hU

/-- A homeomorphism of the space without `p`, extended to fix `p`. -/
def extendHomeomorph (f : puncturedAt p ≃ₜ puncturedAt p) : X ≃ₜ X where
  toFun := extendFun p f
  invFun := extendFun p f.symm
  left_inv y := by
    by_cases hy : y ∈ puncturedAt p
    · lift y to puncturedAt p using hy
      rw [extendFun_coe, extendFun_coe, f.symm_apply_apply]
    · obtain rfl : y = p := by simpa [mem_puncturedAt] using hy
      simp only [extendFun_self]
  right_inv y := by
    by_cases hy : y ∈ puncturedAt p
    · lift y to puncturedAt p using hy
      rw [extendFun_coe, extendFun_coe, f.apply_symm_apply]
    · obtain rfl : y = p := by simpa [mem_puncturedAt] using hy
      simp only [extendFun_self]
  continuous_toFun := (continuous_extendFun (T := Unit) (F := fun _ => f)
    (f.continuous.comp continuous_snd)).comp ((continuous_const (y := ())).prodMk continuous_id)
  continuous_invFun := (continuous_extendFun (T := Unit) (F := fun _ => f.symm)
    (f.symm.continuous.comp continuous_snd)).comp
      ((continuous_const (y := ())).prodMk continuous_id)

/-- The extension of the restriction is the map. -/
theorem extendHomeomorph_puncture (f : ↥(fixing ({p} : Set X))) :
    extendHomeomorph (puncture p f) = f := by
  ext y
  change extendFun p (puncture p f) y = (f : X ≃ₜ X) y
  by_cases hy : y ∈ puncturedAt p
  · lift y to puncturedAt p using hy
    rw [extendFun_coe, coe_puncture_apply]
  · obtain rfl : y = p := by simpa [mem_puncturedAt] using hy
    rw [extendFun_self, f.2 y rfl]

/-- An isotopy of the space without `p` fixing a point extends to one fixing both points. -/
theorem isotopicThrough_fixing_pair_of_puncture {y : puncturedAt p}
    {f g : ↥(fixing ({p} : Set X))}
    (h : IsotopicThrough (fixing ({y} : Set (puncturedAt p))) (puncture p f) (puncture p g)) :
    IsotopicThrough (fixing ({p, (y : X)} : Set X)) f g := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose F hF hFK using hK
  have hc : Continuous fun q : I × puncturedAt p => F q.1 q.2 := by
    simpa only [hFK] using K.continuous
  have h0 : F 0 = puncture p f := Homeomorph.ext fun z => (hFK 0 z).trans (hK0 z)
  have h1 : F 1 = puncture p g := Homeomorph.ext fun z => (hFK 1 z).trans (hK1 z)
  have := Homeomorph.isotopicThrough_of_family (G := fixing ({p, (y : X)} : Set X))
    (F := fun t => extendHomeomorph (F t)) (continuous_extendFun hc) fun t z hz => ?_
  · simpa only [h0, h1, extendHomeomorph_puncture] using this
  rcases hz with rfl | rfl
  · exact extendFun_self _
  · exact (extendFun_coe (F t) y).trans (congrArg Subtype.val (hF t y rfl))

omit [T2Space X] [CompactSpace X] [LocallyConnectedSpace X] in
/-- An isotopy fixing a set `A` gives a homotopy of maps of the complement of `A`. -/
theorem exists_homotopic_mapsTo_compl {A : Set X} {f g : X ≃ₜ X}
    (h : IsotopicThrough (fixing A) f g) :
    ∃ K : C(I × ↥Aᶜ, ↥Aᶜ), (∀ z, (K (0, z) : X) = f z) ∧ ∀ z, (K (1, z) : X) = g z := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h
  have hm : ∀ q : I × ↥Aᶜ, K (q.1, q.2) ∈ Aᶜ := fun q hq => by
    obtain ⟨k, hk, hkK⟩ := hK q.1
    refine q.2.2 ?_
    rw [← hkK] at hq
    have := (fixing A).inv_mem hk _ hq
    rw [show (k⁻¹ : X ≃ₜ X) (k q.2) = q.2 from k.symm_apply_apply _] at this
    rwa [this]
  exact ⟨⟨fun q => ⟨K (q.1, q.2), hm q⟩, Continuous.subtype_mk (K.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩,
    fun z => hK0 _, fun z => hK1 _⟩

/-- A push in the space without `p` is a push in the space. -/
theorem map_mem_pushes {Γ : Subgroup (X ≃ₜ X)} {y : puncturedAt p}
    {γ : FundamentalGroup (puncturedAt p) y} (h : γ ∈ pushes (punctureGroup p Γ) y) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(puncturedAt p, X)) y γ ∈
      pushes Γ (y : X) := by
  obtain ⟨F, hF, hF0, hF1, q, hq, rfl⟩ := h
  obtain ⟨g, hg, hgF⟩ := Subgroup.mem_map.1 hF1
  refine ⟨fun t => extendHomeomorph (F t), continuous_extendFun hF, ?_, ?_,
    q.map continuous_subtype_val, fun t => ?_, rfl⟩
  · beta_reduce
    rw [hF0, ← map_one (puncture p), extendHomeomorph_puncture]
    rfl
  · beta_reduce
    rw [← hgF, extendHomeomorph_puncture]
    exact hg
  · exact (congrArg Subtype.val (hq t)).trans (extendFun_coe (F t) y).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  [ChartedSpace H X] [IsManifold J ∞ X] (o : Manifold.Orientation J X)

include o in
/-- **Pushing two points.** If every loop at `p`, and every loop at `y` of the space without
`p`, is a push of `Γ`, then a homeomorphism fixing the two points that is isotopic to the
identity is isotopic, fixing the two points, to a member of `Γ`. -/
theorem exists_mem_isotopicThrough_fixing_pair {Γ : Subgroup (X ≃ₜ X)} {y : puncturedAt p}
    (hΓ : Γ ≤ fixing ({p, (y : X)} : Set X)) (hp : pushes Γ p = ⊤)
    (hy : pushes (punctureGroup p Γ) y = ⊤) {f : X ≃ₜ X}
    (hf : f ∈ fixing ({p, (y : X)} : Set X)) (h : IsotopicThrough ⊤ f 1) :
    ∃ g ∈ Γ, IsotopicThrough (fixing ({p, (y : X)} : Set X)) f g := by
  have hfp : f p = p := hf p (mem_insert _ _)
  obtain ⟨F, hF, hFG, hF0, hF1, q, hq⟩ := Surface.exists_track_of_isotopicThrough_one h hfp
  obtain ⟨F', hF', hF0', hg, q', hq', hqq⟩ :=
    show fromPath (Path.Homotopic.Quotient.mk q) ∈ pushes Γ p from hp ▸ Subgroup.mem_top _
  have hi : IsotopicThrough (fixing ({p} : Set X)) f (F' 1) := by
    have := Surface.isotopicThrough_fixing_of_homotopic_tracks (o := o) (G := ⊤) le_top
      (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
      BoundarylessManifold.isInteriorPoint hF hFG hF0 hF' (fun _ => trivial) hF0' hq hq'
      (FundamentalGroup.fromPath_mk_eq_iff.1 hqq).symm
    rwa [top_inf_eq, hF1] at this
  have hgp : F' 1 ∈ fixing ({p} : Set X) := hi.mem_right
  set k : ↥(fixing ({p} : Set X)) := ⟨(F' 1)⁻¹ * f, mul_mem (inv_mem hgp) hi.mem_left⟩ with hk
  have hky : puncture p k y = y := Subtype.ext ((fixing ({p, (y : X)} : Set X)).mul_mem
    (inv_mem (hΓ hg)) hf _ (mem_insert_of_mem _ rfl))
  have hi' : IsotopicThrough ⊤ (puncture p k) 1 := by
    obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1
      ((IsotopicThrough.refl (inv_mem hgp)).mul hi)
    choose L hL hLK using hK
    have := Homeomorph.isotopicThrough_of_family
      (G := (⊤ : Subgroup (puncturedAt p ≃ₜ puncturedAt p)))
      (F := fun t => puncture p ⟨L t, hL t⟩) ?_ fun _ => trivial
    · rwa [show (⟨L 0, hL 0⟩ : ↥(fixing ({p} : Set X))) = k from
          Subtype.ext (Homeomorph.ext fun z => (hLK 0 z).trans (hK0 z)),
        show (⟨L 1, hL 1⟩ : ↥(fixing ({p} : Set X))) = 1 from
          Subtype.ext (Homeomorph.ext fun z => by
            rw [hLK 1 z, hK1 z, inv_mul_cancel]; rfl),
        map_one] at this
    refine Continuous.subtype_mk ?_ _
    refine Continuous.congr ?_ fun z => (hLK z.1 z.2).symm
    exact K.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨L, hL, hLG, hL0, hL1, r, hr⟩ := Surface.exists_track_of_isotopicThrough_one hi' hky
  obtain ⟨L', hL', hL0', hL1', r', hr', hrr⟩ :=
    show fromPath (Path.Homotopic.Quotient.mk r) ∈ pushes (punctureGroup p Γ) y from
      hy ▸ Subgroup.mem_top _
  obtain ⟨g', hg', hgL⟩ := Subgroup.mem_map.1 hL1'
  have hi'' : IsotopicThrough (fixing ({y} : Set (puncturedAt p))) (puncture p k)
      (puncture p g') := by
    have := Surface.isotopicThrough_fixing_of_homotopic_tracks
      (o := o.restrictOpens (puncturedAt p)) (G := ⊤) le_top
      (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
      BoundarylessManifold.isInteriorPoint hL hLG hL0 hL' (fun _ => trivial) hL0' hr hr'
      (FundamentalGroup.fromPath_mk_eq_iff.1 hrr).symm
    rwa [top_inf_eq, hL1, ← hgL] at this
  refine ⟨F' 1 * (g' : X ≃ₜ X), mul_mem hg hg', ?_⟩
  have h2 := (IsotopicThrough.refl (hΓ hg)).mul (isotopicThrough_fixing_pair_of_puncture hi'')
  rwa [hk, show F' 1 * ((F' 1)⁻¹ * f) = f from mul_inv_cancel_left _ _] at h2

end Puncture

end Surface.DehnLickorish
