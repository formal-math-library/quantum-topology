/-
The sewing covector is central: neighbouring maximal tori.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.HandleFixed
import Canon.Goldman.Ergodicity.Proofs.Compact.SewingSpan
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Neighbouring tori of the sewing argument

Along a family of regular values through a torus `exp t` the torus of the value is
`Ad (ex (v q)) t`, with a smooth `v` orthogonal to `t` that is open at the base point when the
velocities fill everything modulo `t`.  The second letter of a fibre of the commutator and the
conjugate `c e c⁻¹` of the next fibre are two such families, so near a pair of points with values
in one torus every nearby torus carries values of both.  A covector killing the twist rates on a
dense open set of pairs kills them on dense parts of almost all slices, so all small conjugates of
its transport lie in `t` and it is central.

## Main results

* `Goldman.CompactErgodicity.exists_torusCoordinate`: the torus of a regular value.
* `Goldman.CompactErgodicity.exists_open_dense_slices`: slices of an open dense set.
* `Goldman.CompactErgodicity.mem_centerSubmodule_of_orthogonal_pairRates`: the covector is central.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

/-- Most slices of an open set that is dense in a product of open sets are dense. -/
theorem exists_open_dense_slices {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] {O : Set (X × Y)} (hO : IsOpen O)
    {U : Set X} {V : Set Y} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ×ˢ V ⊆ closure O) :
    U ⊆ closure {x | x ∈ U ∧ V ⊆ closure {y | (x, y) ∈ O}} := by
  let S : Set Y → Set X := fun W => {x | ∃ y ∈ W, (x, y) ∈ O} ∪ (closure U)ᶜ
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Y
  let b' := {W ∈ b | W ⊆ V ∧ W.Nonempty}
  have hSo : ∀ W ∈ b', IsOpen (S W) := fun W _ => by
    refine IsOpen.union ?_ isClosed_closure.isOpen_compl
    rw [show {x | ∃ y ∈ W, (x, y) ∈ O} = ⋃ y ∈ W, (fun x => (x, y)) ⁻¹' O by ext; simp]
    exact isOpen_biUnion fun y _ => hO.preimage (by fun_prop)
  have hSd : ∀ W ∈ b', Dense (S W) := fun W hW => dense_iff_inter_open.2 fun A hA hne => by
    obtain ⟨a, ha⟩ := hne
    by_cases haU : a ∈ closure U
    · obtain ⟨a', ha'A, ha'U⟩ := mem_closure_iff.1 haU A hA ha
      obtain ⟨y, hy⟩ := hW.2.2
      obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hO'⟩ := mem_closure_iff.1
        (hUV (show (a', y) ∈ U ×ˢ V from ⟨ha'U, hW.2.1 hy⟩))
        (A ×ˢ W) (hA.prod (hb.isOpen hW.1)) ⟨ha'A, hy⟩
      exact ⟨x', hx', Or.inl ⟨y', hy', hO'⟩⟩
    · exact ⟨a, ha, Or.inr haU⟩
  have hdense := dense_biInter_of_isOpen hSo (hbc.mono (sep_subset _ _)) hSd
  refine ((hdense.open_subset_closure_inter hUo)).trans (closure_mono ?_)
  rintro x ⟨hxU, hx⟩
  refine ⟨hxU, fun y hy => mem_closure_iff.2 fun W hW hyW => ?_⟩
  obtain ⟨B, hB, hyB, hBW⟩ := hb.exists_subset_of_mem_open (show y ∈ W ∩ V from ⟨hyW, hy⟩)
    (hW.inter hVo)
  rcases mem_iInter₂.1 hx B ⟨hB, fun z hz => (hBW hz).2, ⟨y, hyB⟩⟩ with ⟨z, hzB, hz⟩ | h
  · exact ⟨z, (hBW hzB).1, hz⟩
  · exact absurd (subset_closure hxU) h

/-- A map with derivative onto a subspace is open onto it after a projection. -/
theorem map_nhds_zero_of_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {W : Submodule ℝ E} (pW : E →L[ℝ] W) (hpW : ∀ x : W, pW x = x)
    {v : P → E} {q : P} (hs : ContDiffAt ℝ ∞ v q) (h0 : v q = 0)
    (hd : ∀ x : W, ∃ u, fderiv ℝ v q u = x) :
    Filter.map (fun r => pW (v r)) (𝓝 q) = 𝓝 0 := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have h := (pW.hasStrictFDerivAt.comp q (hs.hasStrictFDerivAt (by simp))).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun x => by
      obtain ⟨u, hu⟩ := hd x
      exact ⟨u, by simp [hu, hpW]⟩)
  simpa [h0, Function.comp_def] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include hB in
/-- If `Ad g` fixes exactly `t`, then `q - Ad g q` is orthogonal to `t`. -/
theorem apply_sub_chartAd_eq_zero {g : G} (hg : ∀ v, chartAd 𝓘(ℝ, E) g v = v ↔ v ∈ t) (q : E)
    {v : E} (hv : v ∈ t) : Bc (q - chartAd 𝓘(ℝ, E) g q) v = 0 := by
  have h := hB g q v
  rw [(hg v).2 hv] at h
  simp [h]

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **Velocities of the second letter along a fibre of the commutator.**  If `b` fixes exactly
`t`, some variation of `(a, b)` that keeps the commutator moves `b` at a rate equal to `x` modulo
`t`. -/
theorem exists_fibre_velocity_snd {a b : G}
    (hb : ∀ v, chartAd 𝓘(ℝ, E) b v = v ↔ v ∈ t) (x : E) :
    ∃ α ε : E, handleMap (chartAdRep 𝓘(ℝ, E)) a b (α, ε) = 0 ∧ ε - x ∈ t := by
  have hAd : ∀ (g k : G) v, chartAd 𝓘(ℝ, E) (g * k) v =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k v) := fun g k v => by rw [chartAd_mul]; rfl
  obtain ⟨τ, hτ, horth⟩ :=
    exists_mem_orthogonal_sub_chartAd Bc hB hsym hpos (t := t) (b * a⁻¹ * b⁻¹) x
  obtain ⟨v, q, hvfix, hv⟩ := exists_fixed_add_sub_chartAd Bc hB hpos b
    ((x + τ) - chartAd 𝓘(ℝ, E) (b * a⁻¹ * b⁻¹) (x + τ))
  have hvt := (hb v).1 hvfix
  have hv0 : v = 0 := by_contra fun hne => (hpos v hne).ne' <| by
    have h1 := horth v hvt
    rw [hv, map_add, add_apply, apply_sub_chartAd_eq_zero Bc hB hb q hvt, add_zero] at h1
    exact h1
  rw [hv0, zero_add] at hv
  refine ⟨-chartAd 𝓘(ℝ, E) a q, x + τ, ?_, by simpa using hτ⟩
  have h2 := congrArg (chartAd 𝓘(ℝ, E) a) hv
  have e1 : a * (b * a⁻¹ * b⁻¹) = ⁅a, b⁆ := by simp [commutatorElement_def, mul_assoc]
  have e2 : a * b * a⁻¹ * a = a * b := by group
  rw [map_sub, map_sub, ← hAd, e1, ← hAd] at h2
  simp only [handleMap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply, chartAdRep_apply, map_neg]
  rw [← hAd, e2, h2]
  abel

variable (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  {ex : E → G} (hex : ∀ v, ι (ex v) = NormedSpace.exp (repDeriv ι v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)
  (hexd : rightLogDeriv 𝓘(ℝ, E) ex (0 : E) = ContinuousLinearMap.id ℝ E)

include hB hpos habel hι hinj hex hexs hex0 hexd in
/-- **The torus of a regular value.**  For a family whose value at `p` fixes exactly `t`, with
velocities in directions of `D` filling everything modulo `t`, the nearby values fix exactly
`Ad (ex (v q)) t`, where `v` is smooth, vanishes at `p`, is orthogonal to `t` and has all these
vectors as derivatives in directions of `D`. -/
theorem exists_torusCoordinate {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {η : P → G}
    {p : P} (hη : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ η p)
    (h0 : ∀ v, chartAd 𝓘(ℝ, E) (η p) v = v ↔ v ∈ t)
    {D : Set P} (hcov : ∀ x : E, ∃ u ∈ D, rightLogDeriv 𝓘(ℝ, E) η p u - x ∈ t) :
    ∃ v : P → E, ContDiffAt ℝ ∞ v p ∧ v p = 0 ∧ (∀ q, ∀ y ∈ t, Bc (v q) y = 0) ∧
      (∀ x, (∀ y ∈ t, Bc x y = 0) → ∃ u ∈ D, fderiv ℝ v p u = x) ∧
      ∀ᶠ q in 𝓝 p, ∀ z,
        chartAd 𝓘(ℝ, E) (η q) z = z ↔ chartAd 𝓘(ℝ, E) (ex (v q))⁻¹ z ∈ t := by
  have hAd : ∀ (g k : G) y, chartAd 𝓘(ℝ, E) (g * k) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k y) := fun g k y => by rw [chartAd_mul]; rfl
  obtain ⟨π, e, hπ, hπ', hπa, he, hep, hev, hvel⟩ :=
    exists_conjugationSlice hexs hex0 Bc hB hpos hexd hη
  let π₁ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - π
  have horth : ∀ y, ∀ z ∈ t, Bc (π₁ y) z = 0 := fun y z hz => by
    obtain ⟨a, ha⟩ := hπa y
    rw [show π₁ y = y - π y from rfl, ha]
    exact apply_sub_chartAd_eq_zero Bc hB h0 a hz
  have hv : ContDiffAt ℝ ∞ (fun q => π₁ (e q)) p := π₁.contDiff.contDiffAt.comp p he
  refine ⟨fun q => π₁ (e q), hv, by simp [hep], fun q => horth _, fun x hx => ?_, ?_⟩
  · obtain ⟨u, huD, hu⟩ := hcov (x - chartAd 𝓘(ℝ, E) (η p) x)
    refine ⟨u, huD, ?_⟩
    rw [fderiv_fun_comp p π₁.differentiableAt (he.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, π₁.fderiv]
    rw [hvel] at hu
    set d := fderiv ℝ e p u
    have hdt : π₁ d - x - chartAd 𝓘(ℝ, E) (η p) (π₁ d - x) ∈ t := by
      have h := t.sub_mem hu ((h0 _).1 (hπ d))
      convert h using 1
      simp only [map_sub, π₁, sub_apply, ContinuousLinearMap.id_apply]
      abel
    have hfix : chartAd 𝓘(ℝ, E) (η p) (π₁ d - x) = π₁ d - x := by
      refine by_contra fun hne => (hpos _ (sub_ne_zero.2 fun h => hne h.symm)).ne' ?_
      exact apply_sub_chartAd_eq_zero Bc hB h0 _ hdt
    refine sub_eq_zero.1 (by_contra fun hne => (hpos _ hne).ne' ?_)
    have hmem := (h0 _).1 hfix
    rw [show Bc (π₁ d - x) = Bc (π₁ d) - Bc x from map_sub _ _ _, sub_apply, horth d _ hmem,
      hx _ hmem, sub_self]
  · -- near `p` the value moved back fixes exactly `t`
    have hcg : ∀ y, Tendsto (fun q => y - chartAd 𝓘(ℝ, E) (η q) y) (𝓝 p)
        (𝓝 (y - chartAd 𝓘(ℝ, E) (η p) y)) := fun y =>
      tendsto_const_nhds.sub ((contDiffAt_chartAd 𝓘(ℝ, E) hη).continuousAt.clm_apply
        continuousAt_const).tendsto
    have hle := eventually_finrank_ker_le (l := 𝓝 p)
      (T := fun q => LinearMap.id - (chartAd 𝓘(ℝ, E) (η q)).toLinearMap)
      (L := LinearMap.id - (chartAd 𝓘(ℝ, E) (η p)).toLinearMap) hcg
    filter_upwards [hev, hle] with q hq hdim z
    have hker : ∀ g : G, ∀ y, y ∈ (LinearMap.id - (chartAd 𝓘(ℝ, E) g).toLinearMap).ker ↔
        chartAd 𝓘(ℝ, E) g y = y := fun g y => by simp [sub_eq_zero, eq_comm (a := y)]
    have hsub : t.map (chartAd 𝓘(ℝ, E) (ex (π₁ (e q)))).toLinearMap ≤
        (LinearMap.id - (chartAd 𝓘(ℝ, E) (η q)).toLinearMap).ker := by
      rintro _ ⟨y, hy, rfl⟩
      refine (hker _ _).2 ?_
      show chartAd 𝓘(ℝ, E) (η q) (chartAd 𝓘(ℝ, E) (ex (π₁ (e q))) y) = _
      have hyc : structureForm 𝓘(ℝ, E) G (π (e q)) y = 0 :=
        habel _ ((h0 _).1 (hπ _)) y hy
      rw [hq, ← hAd]
      show chartAd 𝓘(ℝ, E) (ex (π₁ (e q)) * (η p * ex (π (e q))) * (ex (π₁ (e q)))⁻¹ *
        ex (π₁ (e q))) y = _
      rw [mul_assoc, inv_mul_cancel, mul_one, hAd, hAd, chartAd_exp_eq_self hι hinj hex hyc,
        (h0 y).2 hy]
      rfl
    have heq := Submodule.eq_of_le_of_finrank_le hsub (by
      refine hdim.trans ?_
      rw [((t.equivMapOfInjective _ (LeftInverse.injective
        (g := chartAd 𝓘(ℝ, E) (ex (π₁ (e q)))⁻¹) fun x => by
          simpa using chartAd_apply_inv 𝓘(ℝ, E) (ex (π₁ (e q)))⁻¹ x)).finrank_eq).symm]
      exact (le_of_eq (congrArg (fun s : Submodule ℝ E => finrank ℝ s)
        (Submodule.ext fun y => (hker _ y).trans (h0 y)))))
    rw [← hker, ← heq, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, h⟩ => by
        rw [← h]
        show chartAd 𝓘(ℝ, E) (ex (π₁ (e q)))⁻¹ (chartAd 𝓘(ℝ, E) (ex (π₁ (e q))) y) ∈ t
        rwa [← hAd, inv_mul_cancel, chartAd_one],
      fun h => ⟨_, h, chartAd_apply_inv _ _ z⟩⟩

variable (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hB hsym hpos habel hmax in
/-- **The covector is central.**  Let `(a, b)` and `(c, e)` run through fibres of the commutator
with velocities the whole kernel, `b p₁` and `c e c⁻¹` at `p₂` fixing exactly `t`, and let `κ` kill
the twist rates at the pairs of an open set that is dense near `(p₁, p₂)`.  Then `κ` is central. -/
theorem mem_centerSubmodule_of_orthogonal_pairRates
    {P₁ P₂ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁]
    [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₂]
    {a b : P₁ → G} {p₁ : P₁} {c e : P₂ → G} {p₂ : P₂}
    (hbs : ContMDiffAt 𝓘(ℝ, P₁) 𝓘(ℝ, E) ∞ b p₁)
    (hm : ∀ᶠ q in 𝓝 p₁, ⁅a q, b q⁆ = ⁅a p₁, b p₁⁆)
    (hfull₁ : ∀ α ε : E, handleMap (chartAdRep 𝓘(ℝ, E)) (a p₁) (b p₁) (α, ε) = 0 →
      ∃ u, rightLogDeriv 𝓘(ℝ, E) a p₁ u = α ∧ rightLogDeriv 𝓘(ℝ, E) b p₁ u = ε)
    (hb : ∀ v, chartAd 𝓘(ℝ, E) (b p₁) v = v ↔ v ∈ t)
    (hc : ∀ᶠ q in 𝓝 p₂, ContMDiffAt 𝓘(ℝ, P₂) 𝓘(ℝ, E) ∞ c q)
    (he : ∀ᶠ q in 𝓝 p₂, ContMDiffAt 𝓘(ℝ, P₂) 𝓘(ℝ, E) ∞ e q)
    (hfull₂ : ∀ᶠ q in 𝓝 p₂, ∀ α ε : E, handleMap (chartAdRep 𝓘(ℝ, E)) (c q) (e q) (α, ε) = 0 →
      ∃ u, rightLogDeriv 𝓘(ℝ, E) c q u = α ∧ rightLogDeriv 𝓘(ℝ, E) e q u = ε)
    (hy : ∀ v, chartAd 𝓘(ℝ, E) (c p₂ * e p₂ * (c p₂)⁻¹) v = v ↔ v ∈ t)
    {O : Set (P₁ × P₂)} (hO : IsOpen O) (hOd : ∀ᶠ x in 𝓝 (p₁, p₂), x ∈ closure O) {κ : E}
    (hκ : ∀ x ∈ O, ∀ ζ,
      chartAd 𝓘(ℝ, E) ((b x.1)⁻¹ * (c x.2 * e x.2 * (c x.2)⁻¹)) ζ = ζ →
      Bc κ (chartAd 𝓘(ℝ, E) ⁅a x.1, b x.1⁆ (ζ - chartAd 𝓘(ℝ, E) (b x.1) ζ)) = 0) :
    κ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -, -, -, hexvel⟩ :=
    exists_smooth_exponential (E := E) (φ := ι) hι hinj
  have hexd := rightLogDeriv_exp_zero hexs hexvel
  have hAd : ∀ (g k : G) y, chartAd 𝓘(ℝ, E) (g * k) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k y) := fun g k y => by rw [chartAd_mul]; rfl
  have hhandle : ∀ (g k : G) α ε, handleMap (chartAdRep 𝓘(ℝ, E)) g k (α, ε) =
      α - chartAd 𝓘(ℝ, E) (g * k * g⁻¹) α +
        (chartAd 𝓘(ℝ, E) g ε - chartAd 𝓘(ℝ, E) ⁅g, k⁆ ε) := fun g k α ε => by
    simp [handleMap, chartAdRep_apply, ← hAd, mul_assoc]
  -- the two torus coordinates
  obtain ⟨v₁, hv₁s, hv₁p, hv₁o, hv₁d, hv₁t⟩ :=
    exists_torusCoordinate Bc hB hpos habel hι hinj hex hexs hex0 hexd (D := univ) hbs hb
      fun x => by
      obtain ⟨α, ε, h0, hmem⟩ := exists_fibre_velocity_snd Bc hB hsym hpos (a := a p₁) hb x
      obtain ⟨u, -, hu⟩ := hfull₁ α ε h0
      exact ⟨u, mem_univ u, hu.symm ▸ hmem⟩
  let y : P₂ → G := fun q => c q * e q * (c q)⁻¹
  have hys : ContMDiffAt 𝓘(ℝ, P₂) 𝓘(ℝ, E) ∞ y p₂ :=
    (hc.self_of_nhds.mul he.self_of_nhds).mul hc.self_of_nhds.inv
  obtain ⟨v₂, hv₂s, hv₂p, hv₂o, hv₂d, hv₂t⟩ :=
    exists_torusCoordinate Bc hB hpos habel hι hinj hex hexs hex0 hexd (D := univ) hys hy
      fun x => by
      obtain ⟨α, ε, h0, hmem⟩ := exists_fibre_velocity Bc hB hsym hpos hy x
      obtain ⟨u, hu₁, hu₂⟩ := hfull₂.self_of_nhds α ε ((hhandle _ _ _ _).trans h0)
      refine ⟨u, mem_univ u, ?_⟩
      rw [show y = fun q => c q * e q * (c q)⁻¹ from rfl,
        rightLogDeriv_conj hc.self_of_nhds he.self_of_nhds, hu₁, hu₂]
      exact hmem
  -- both are open onto the orthogonal of `t`
  let W : Submodule ℝ E :=
    { carrier := {x | ∀ y ∈ t, Bc x y = 0}
      add_mem' := fun hu hv y hy => by simp [hu y hy, hv y hy]
      zero_mem' := fun y _ => by simp
      smul_mem' := fun r u hu y hy => by simp [hu y hy] }
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let pW : E →L[ℝ] W := LinearMap.toContinuousLinearMap (W.projectionOnto W' hW')
  have hpW : ∀ x (hx : x ∈ W), pW x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hW' ⟨x, hx⟩
  -- good first points
  have hy₂ : ∀ᶠ q in 𝓝 p₂, ∀ z,
      chartAd 𝓘(ℝ, E) (y q) z = z ↔ chartAd 𝓘(ℝ, E) (ex (v₂ q))⁻¹ z ∈ t := hv₂t
  obtain ⟨U₂, hU₂, hU₂o, hpU₂⟩ :=
    mem_nhds_iff.1 (((hy₂.and hfull₂).and (hc.and he)))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hOd
  obtain ⟨U', hU', hU'o, hpU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨V', hV', hV'o, hpV'⟩ := mem_nhds_iff.1 (inter_mem hV (hU₂o.mem_nhds hpU₂))
  have hsl := exists_open_dense_slices hO hU'o hV'o
    ((prod_mono hU' fun q hq => (hV' hq).1).trans hUV)
  set m := ⁅a p₁, b p₁⁆
  set κ₀ := chartAd 𝓘(ℝ, E) m⁻¹ κ
  have himg : ∀ᶠ q in 𝓝 p₁, ∃ q₂ ∈ V', v₂ q₂ = v₁ q := by
    have h := image_mem_map (m := fun r => pW (v₂ r)) (hV'o.mem_nhds hpV')
    rw [map_nhds_zero_of_surjective pW (fun x => hpW x x.2) hv₂s hv₂p fun x =>
      (hv₂d x x.2).imp fun u hu => hu.2] at h
    have ht : Tendsto (fun q => pW (v₁ q)) (𝓝 p₁) (𝓝 0) := by
      have := (pW.continuous.continuousAt.comp hv₁s.continuousAt).tendsto
      simpa [hv₁p, Function.comp_def] using this
    filter_upwards [ht.eventually h] with q ⟨q₂, hq₂, heq⟩
    exact ⟨q₂, hq₂, by simpa [hpW _ (hv₂o q₂), hpW _ (hv₁o q)] using heq⟩
  obtain ⟨U₁, hU₁, hU₁o, hpU₁⟩ :=
    mem_nhds_iff.1 ((hm.and hv₁t).and (himg.and (hU'o.mem_nhds hpU')))
  -- the transported covector lies in all tori near `t`
  have hmem : ∀ᶠ q in 𝓝 p₁, chartAd 𝓘(ℝ, E) (ex (v₁ q))⁻¹ κ₀ ∈ t := by
    have hcont : ∀ᶠ q in 𝓝 p₁, ContinuousAt v₁ q :=
      ((hv₁s.of_le (m := 1) (by simp)).eventually (by simp)).mono fun q hq => hq.continuousAt
    filter_upwards [hU₁o.mem_nhds hpU₁, hcont] with q hq hqc
    have hcq : ContinuousAt (fun r => chartAd 𝓘(ℝ, E) (ex (v₁ r))⁻¹ κ₀) q :=
      (continuous_chartAd.continuousAt.comp
        ((hexs.continuous.continuousAt.comp hqc).inv)).clm_apply continuousAt_const
    refine t.closed_of_finiteDimensional.closure_subset
      (closure_mono ?_ (hcq.continuousWithinAt.mem_closure_image
        (hU₁o.inter_closure ⟨hq, hsl (hU₁ hq).2.2⟩)))
    rintro _ ⟨r, ⟨hr₁, -, hrs⟩, rfl⟩
    obtain ⟨⟨hrm, hrb⟩, ⟨q₂, hq₂, hv⟩, -⟩ := hU₁ hr₁
    obtain ⟨⟨hy2, hf2⟩, hc2, he2⟩ := hU₂ (hV' hq₂).2
    obtain ⟨habel', hmax'⟩ := maximalAbelian_map habel hmax (ex (v₁ r))
    have hset : ∀ z, z ∈ t.map (chartAd 𝓘(ℝ, E) (ex (v₁ r))).toLinearMap ↔
        chartAd 𝓘(ℝ, E) (ex (v₁ r))⁻¹ z ∈ t := fun z =>
      ⟨fun ⟨y, hy, h⟩ => by
          rw [← h]
          show chartAd 𝓘(ℝ, E) (ex (v₁ r))⁻¹ (chartAd 𝓘(ℝ, E) (ex (v₁ r)) y) ∈ t
          rwa [← hAd, inv_mul_cancel, chartAd_one],
        fun h => ⟨_, h, chartAd_apply_inv _ _ z⟩⟩
    have hU₂e : ∀ᶠ q' in 𝓝 q₂, q' ∈ U₂ ∧ q' ∈ V' :=
      inter_mem (hU₂o.mem_nhds (hV' hq₂).2) (hV'o.mem_nhds hq₂)
    have hκr := chartAd_mem_of_orthogonal_twistRates Bc hB hsym hpos habel' hmax'
      (a := a r) (b := b r) (fun z => (hrb z).trans (hset z).symm)
      (c := c) (e := e) (p := q₂) (hU₂e.mono fun q' h => (hU₂ h.1).2.1)
      (hU₂e.mono fun q' h => (hU₂ h.1).2.2)
      (fun z => (hy2 z).trans (by rw [hv]; exact (hset z).symm))
      (fun α ε h => hf2 α ε ((hhandle _ _ _ _).trans h))
      (κ := κ) (hU₂e.mono fun q' h => closure_mono (fun w hw ζ hζ => hκ (r, w) hw ζ hζ)
        (hrs h.2))
    rw [hrm] at hκr
    exact (hset _).1 hκr
  have hκ₀ : κ₀ ∈ t := by simpa [hv₁p, hex0] using hmem.self_of_nhds
  -- so it commutes with everything
  have hW : ∀ x ∈ W, structureForm 𝓘(ℝ, E) G κ₀ x = 0 := fun x hx => by
    have hev : Filter.Eventually (fun z : W => chartAd 𝓘(ℝ, E) (ex (z : E))⁻¹ κ₀ ∈ t)
        (𝓝 (0 : W)) := by
      rw [← map_nhds_zero_of_surjective pW (fun x => hpW x x.2) hv₁s hv₁p fun x =>
        (hv₁d x x.2).imp fun u hu => hu.2,
        Filter.eventually_map]
      filter_upwards [hmem] with q hq
      simpa [hpW _ (hv₁o q)] using hq
    have hline : HasFDerivAt (fun s : ℝ => s • x) ((1 : ℝ →L[ℝ] ℝ).smulRight x) 0 :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight x).hasFDerivAt
    have hxs : ∀ᶠ s in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r : ℝ => ex (r • x)) s :=
      Eventually.of_forall fun s =>
        (hexs _).comp s (contDiff_id.smul contDiff_const).contDiffAt.contMDiffAt
    have hd : HasDerivAt (fun s : ℝ => chartAd 𝓘(ℝ, E) (ex (s • x))⁻¹ κ₀)
        (structureForm 𝓘(ℝ, E) G x κ₀) 0 := by
      have hdiff : DifferentiableAt ℝ (fun s : ℝ => chartAd 𝓘(ℝ, E) (ex (s • x))⁻¹) 0 :=
        (contDiffAt_chartAd 𝓘(ℝ, E) hxs.self_of_nhds.inv).differentiableAt (by simp)
      refine ((hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const κ₀ 0)).hasDerivAt).congr_deriv ?_
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
        map_zero, zero_add, ContinuousLinearMap.flip_apply]
      rw [fderiv_chartAd_inv 𝓘(ℝ, E) hxs]
      have h1 := DFunLike.congr_fun
        (rightLogDeriv_comp 𝓘(ℝ, E) (y := ex) (hexs _) hline.differentiableAt) 1
      rw [hexvel, hline.fderiv, zero_smul] at h1
      have h2 : ChartCalculus.logDeriv 𝓘(ℝ, E) (fun r : ℝ => ex (r • x)) 0 1 = x := by
        simpa [rightLogDeriv, hex0] using hexvel x
      simp [h2, hex0]
    have hlim : structureForm 𝓘(ℝ, E) G x κ₀ ∈ t := by
      refine t.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero ?_
      have hct : Tendsto (fun s : ℝ => s • (⟨x, hx⟩ : W)) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _))
      filter_upwards [hct.eventually hev] with s hs
      simpa [hex0] using t.smul_mem s⁻¹ (t.sub_mem hs hκ₀)
    refine by_contra fun hne => (hpos _ hne).ne' ?_
    have h := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB κ₀ x (structureForm 𝓘(ℝ, E) G κ₀ x)
    rw [structureForm_swap 𝓘(ℝ, E) G κ₀ x, map_neg (structureForm 𝓘(ℝ, E) G κ₀),
      habel κ₀ hκ₀ _ hlim, neg_zero, map_zero, add_zero] at h
    rw [structureForm_swap 𝓘(ℝ, E) G κ₀ x]
    exact h
  have hκ₀c : κ₀ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
    refine (Goldman.mem_centerSubmodule 𝓘(ℝ, E)).2 fun z => ?_
    obtain ⟨h, q, hhfix, rfl⟩ := exists_fixed_add_sub_chartAd Bc hB hpos (b p₁) z
    rw [structureForm_swap, map_add, habel κ₀ hκ₀ h ((hb h).1 hhfix),
      hW _ fun y hy => apply_sub_chartAd_eq_zero Bc hB hb q hy, add_zero, neg_zero]
  have := chartAd_mem_centerSubmodule 𝓘(ℝ, E) m hκ₀c
  rwa [chartAd_apply_inv] at this

end Goldman.CompactErgodicity
