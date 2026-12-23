/-
The exceptional values of the commutator against a maximal torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SingularElements
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Rotations

/-!
# The exceptional values of the commutator against a maximal torus

Let `t` be a maximal abelian subspace of the Lie algebra of a compact group.  Up to the
exponentials of central vectors, a critical value of `(a, x) ↦ ⁅a, ex x⁆` on `G × t` either fixes
a non-central vector of `t` or has `ex x` singular.  An element near `g₀` that fixes a vector
near `η₀` commuting with `η₀` lies in `g₀` times the exponential of the centraliser of `η₀`, so
the first kind has codimension two.  For the second kind `x` moves in a proper subspace `D` of
`t`, and `a` matters only up to the common centraliser of `ex x₀` and `D`, which is larger
than `t`.

## Main results

* `Goldman.CompactErgodicity.exceptionalValues`: the set.
* `Goldman.CompactErgodicity.exists_cover_exceptionalValues`: it is covered by countably many
  continuously differentiable images of a space of dimension `dim G - 2`.
-/

open Filter Function Set Module
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The values `⁅a, ex x⁆ * ex ζ`, for `x ∈ t` with singular exponential and central `ζ`, and the
elements that fix a non-central vector of `t`. -/
def exceptionalValues (t : Submodule ℝ E) (ex : E → G) : Set G :=
  {g | (∃ η ∈ t, η ∉ Goldman.centerSubmodule 𝓘(ℝ, E) G ∧ chartAd 𝓘(ℝ, E) g η = η) ∨
    ∃ (a : G) (x : E), x ∈ t ∧ (∃ y, y ∉ t ∧ chartAd 𝓘(ℝ, E) (ex x) y = y) ∧
      ∃ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, g = ⁅a, ex x⁆ * ex ζ}

variable [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinj : Injective φ) {ex : E → G}
  (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)

include hφ hinj hex in
/-- The exponential is additive on commuting vectors. -/
theorem expMap_add {x y : E} (h : structureForm 𝓘(ℝ, E) G x y = 0) :
    ex (x + y) = ex x * ex y := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hc : Commute (repDeriv φ x) (repDeriv φ y) := by
    have h' := repDeriv_structureForm hφ x y
    rw [h, map_zero] at h'
    exact (sub_eq_zero.1 h'.symm).symm
  exact hinj (by rw [map_mul, hex, hex, hex, map_add, NormedSpace.exp_add_of_commute hc])

include hφ hinj hex in
/-- An element commutes with the exponential of a vector that it fixes. -/
theorem commute_expMap {k : G} {v : E} (h : chartAd 𝓘(ℝ, E) k v = v) : Commute k (ex v) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hc : Commute (φ k) (repDeriv φ v) := by
    have h' := repDeriv_chartAd hφ k v
    rw [h] at h'
    change φ k * repDeriv φ v = repDeriv φ v * φ k
    conv_rhs => rw [h']
    rw [mul_assoc _ (φ k⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]
  exact hinj (by rw [map_mul, map_mul, hex]; exact hc.exp_right)

include hφ hinj in
/-- A map into the group with surjective derivative in the representation is locally onto. -/
theorem image_mem_nhds_of_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {Φ : X → G} {p : X} {F' : X →L[ℝ] E} (hc : ContinuousAt Φ p)
    (hd : HasStrictFDerivAt (fun q => φ ((Φ p)⁻¹ * Φ q)) ((repDeriv φ).comp F') p)
    (hsurj : Surjective F') {N : Set X} (hN : N ∈ 𝓝 p) : Φ '' N ∈ 𝓝 (Φ p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have hLR : ∀ u, Lc (repDeriv φ u) = u := fun u => LinearMap.congr_fun hL u
  obtain ⟨U, hU, hUinj⟩ := exists_nhds_one_injOn hφ (L := Lc) hLR
  have hd' : HasStrictFDerivAt (fun q => Lc (φ ((Φ p)⁻¹ * Φ q))) F' p :=
    (Lc.hasStrictFDerivAt.comp p hd).congr_fderiv (ContinuousLinearMap.ext fun u => hLR (F' u))
  have hpre : ∀ᶠ q in 𝓝 p, (Φ p)⁻¹ * Φ q ∈ U :=
    ((continuousAt_const.mul hc).tendsto.congr' (by rfl)).eventually
      (by rwa [inv_mul_cancel] : U ∈ 𝓝 ((Φ p)⁻¹ * Φ p))
  have himg := image_mem_map (m := fun q => Lc (φ ((Φ p)⁻¹ * Φ q))) (inter_mem hN hpre)
  rw [hd'.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj), inv_mul_cancel] at himg
  have hgi : Tendsto (fun h : G => (Φ p)⁻¹ * h) (𝓝 (Φ p)) (𝓝 1) :=
    (continuous_const_mul _).tendsto' _ _ (inv_mul_cancel _)
  refine mem_of_superset (inter_mem (hgi.eventually hU)
    (((Lc.continuous.comp hφ).tendsto 1).comp hgi himg)) ?_
  rintro h ⟨hhU, q, ⟨hqN, hqU⟩, hq⟩
  exact ⟨q, hqN, mul_left_cancel (hUinj hqU hhU hq)⟩

include hφ hinj hex hexs hex0 in
/-- The products `g * (ex v * ex u)`, for small `v` and `u` in two spanning subspaces, fill a
neighbourhood of `g`. -/
theorem expMap_mul_image_mem_nhds {V C : Submodule ℝ E} (h : V ⊔ C = ⊤) (g : G)
    {N : Set (V × C)} (hN : N ∈ 𝓝 0) :
    (fun p : V × C => g * (ex (p.1 : E) * ex (p.2 : E))) '' N ∈ 𝓝 g := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let fs := V.subtypeL.comp (ContinuousLinearMap.fst ℝ V C)
  let sn := C.subtypeL.comp (ContinuousLinearMap.snd ℝ V C)
  have he : ∀ S : V × C →L[ℝ] A, HasStrictFDerivAt (fun p => NormedSpace.exp (S p)) S 0 := fun S =>
    ((show HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (S 0) by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero).comp (0 : V × C)
        S.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
  have h0 : g * (ex ((0 : V) : E) * ex ((0 : C) : E)) = g := by simp [hex0]
  have := image_mem_nhds_of_hasStrictFDerivAt hφ hinj (p := 0) (N := N)
    (Φ := fun p : V × C => g * (ex (p.1 : E) * ex (p.2 : E))) (F' := fs + sn)
    (continuous_const.mul ((hexs.continuous.comp fs.continuous).mul
      (hexs.continuous.comp sn.continuous))).continuousAt ?_ ?_ hN
  · simpa [hex0] using this
  · have hfun : (fun q : V × C => φ ((g * (ex ((0 : V × C).1 : E) * ex ((0 : V × C).2 : E)))⁻¹ *
        (g * (ex (q.1 : E) * ex (q.2 : E))))) = fun q => NormedSpace.exp ((repDeriv φ).comp fs q) *
        NormedSpace.exp ((repDeriv φ).comp sn q) := funext fun q => by simp [hex, hex0, fs, sn]
    rw [hfun]
    exact ((he _).mul' (he _)).congr_fderiv (ContinuousLinearMap.ext fun q => by simp [add_comm])
  · intro e
    obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := e))
    exact ⟨(⟨v, hv⟩, ⟨u, hu⟩), by simp [fs, sn]⟩

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ E] in
include hB hpos in
/-- The image of the bracket with a vector meets its kernel trivially. -/
theorem eq_zero_of_mem_range_of_mem_ker {η x : E}
    (hr : x ∈ LinearMap.range (structureForm 𝓘(ℝ, E) G η).toLinearMap)
    (hk : x ∈ LinearMap.ker (structureForm 𝓘(ℝ, E) G η).toLinearMap) : x = 0 := by
  obtain ⟨y, rfl⟩ := hr
  by_contra hne
  refine (hpos _ hne).ne' ?_
  have h := structureForm_invariant 𝓘(ℝ, E) Bc hB η y (structureForm 𝓘(ℝ, E) G η y)
  have hk' : structureForm 𝓘(ℝ, E) G η (structureForm 𝓘(ℝ, E) G η y) = 0 := hk
  simpa [hk'] using h

omit [T2Space G] [CompactSpace G] in
include hB hpos in
/-- The centraliser of a non-central vector has codimension at least two. -/
theorem finrank_ker_add_two_le {η : E} (hη : η ∉ Goldman.centerSubmodule 𝓘(ℝ, E) G) :
    finrank ℝ (LinearMap.ker (structureForm 𝓘(ℝ, E) G η).toLinearMap) + 2 ≤ finrank ℝ E := by
  set β := structureForm 𝓘(ℝ, E) G
  obtain ⟨y, hy⟩ : ∃ y, β η y ≠ 0 := by
    by_contra! h
    exact hη ((mem_centerSubmodule 𝓘(ℝ, E)).2 fun a => by
      rw [structureForm_swap, h a, neg_zero])
  have hq : β η (β η y) ≠ 0 := fun h => hy (eq_zero_of_mem_range_of_mem_ker Bc hB hpos ⟨y, rfl⟩ h)
  have hli : LinearIndependent ℝ ![β η y, β η (β η y)] := by
    rw [LinearIndependent.pair_iff' hy]
    intro c hc
    have h := structureForm_invariant 𝓘(ℝ, E) Bc hB η (β η y) (β η y)
    rw [show β η (β η y) = c • β η y from hc.symm] at h
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    have hp := hpos _ hy
    exact hq (by rw [← hc, show c = 0 by nlinarith, zero_smul])
  have h2 : 2 ≤ finrank ℝ (LinearMap.range (β η).toLinearMap) := by
    have := Submodule.finrank_mono (R := ℝ)
      (s := Submodule.span ℝ (Set.range ![β η y, β η (β η y)]))
      (t := LinearMap.range (β η).toLinearMap)
      (Submodule.span_le.2 <| range_subset_iff.2 fun i => by
        fin_cases i
        · exact ⟨y, rfl⟩
        · exact ⟨_, rfl⟩)
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
  have := (β η).toLinearMap.finrank_range_add_finrank_ker
  omega

include hφ hinj hex hexs hex0 hB hpos in
/-- **Fixing a vector near `η₀`.** Near `g₀` fixing `η₀`, what fixes a vector near `η₀` commuting
with it lies in `g₀` times the exponential of the centraliser of `η₀`. -/
theorem exists_nhds_fixed_eq_mul_expMap {g₀ : G} {η₀ : E}
    (h₀ : chartAd 𝓘(ℝ, E) g₀ η₀ = η₀) :
    ∃ O ∈ 𝓝 (g₀, η₀), ∀ q ∈ O, chartAd 𝓘(ℝ, E) q.1 q.2 = q.2 →
      structureForm 𝓘(ℝ, E) G η₀ q.2 = 0 →
      ∃ u, structureForm 𝓘(ℝ, E) G η₀ u = 0 ∧ q.1 = g₀ * ex u := by
  set β := structureForm 𝓘(ℝ, E) G with hβ
  set C := LinearMap.ker (β η₀).toLinearMap with hC
  set V := LinearMap.range (β η₀).toLinearMap
  have hVC : IsCompl V C := (Submodule.isCompl_iff_disjoint _ _
    (β η₀).toLinearMap.finrank_range_add_finrank_ker.ge).2 (Submodule.disjoint_def.2
      fun x hr hk => eq_zero_of_mem_range_of_mem_ker Bc hB hpos hr hk)
  have hAd : ∀ (a b : G) (x : E), chartAd 𝓘(ℝ, E) (a * b) x =
      chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) b x) := fun a b x => by rw [chartAd_mul]; rfl
  have hmC : ∀ {x}, x ∈ C ↔ β η₀ x = 0 := Iff.rfl
  let π : E →L[ℝ] V := LinearMap.toContinuousLinearMap (V.projectionOnto C hVC)
  -- the component off the centraliser sees the factor in `V`
  let ψ : V × C → V × C := fun p => (π (chartAd 𝓘(ℝ, E) (ex (p.1 : E)) (p.2 : E)), p.2)
  let η₀' : C := ⟨η₀, structureForm_self η₀⟩
  have hinjd : Injective (π.comp ((β η₀).comp V.subtypeL)) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : β η₀ v ∈ V := ⟨v, rfl⟩
    have h2 : π (β η₀ v) = ⟨_, h1⟩ := V.projectionOnto_apply_left hVC ⟨_, h1⟩
    refine Subtype.ext (eq_zero_of_mem_range_of_mem_ker Bc hB hpos v.2 ?_)
    exact congrArg Subtype.val (h2.symm.trans hv)
  let T : V × C →ₗ[ℝ] V × C := ((π.comp ((β η₀).comp V.subtypeL)).toLinearMap.comp
    (LinearMap.fst ℝ V C)).prod (LinearMap.snd ℝ V C)
  have hT : Injective T := fun p q h => Prod.ext
    (hinjd (show π (β η₀ (p.1 : E)) = π (β η₀ (q.1 : E)) from by
      have h' := congrArg Prod.fst h
      exact h'))
    (congrArg Prod.snd h :)
  let e : (V × C) ≃L[ℝ] V × C :=
    (LinearEquiv.ofInjectiveEndo T hT).toContinuousLinearEquiv
  have hπC : ∀ x ∈ C, π x = 0 := fun x hx => V.projectionOnto_apply_right hVC ⟨x, hx⟩
  have hψ : HasStrictFDerivAt ψ (e : V × C →L[ℝ] V × C) (0, η₀') := by
    have h := ((contDiff_chartAd_expMap hφ hinj hex).2 η₀).comp ((0, η₀') : V × C)
      (((V.subtypeL.comp (ContinuousLinearMap.fst ℝ V C)).prod
        (C.subtypeL.comp (ContinuousLinearMap.snd ℝ V C))).hasStrictFDerivAt)
    refine ((π.hasStrictFDerivAt.comp _ h).prodMk
      (ContinuousLinearMap.snd ℝ V C).hasStrictFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun p => ?_)
    refine Prod.ext ?_ rfl
    change π ((p.2 : E) + β η₀ p.1) = π (β η₀ p.1)
    rw [map_add, hπC _ p.2.2, zero_add]
  obtain ⟨W, hW, M, hM, hWM⟩ : ∃ W ∈ 𝓝 (0 : V), ∃ M ∈ 𝓝 η₀', ∀ w ∈ W, ∀ ξ ∈ M,
      π (chartAd 𝓘(ℝ, E) (ex (w : E)) (ξ : E)) = 0 → w = 0 := by
    have hli := hψ.eventually_left_inverse
    rw [nhds_prod_eq, eventually_prod_iff] at hli
    obtain ⟨pa, ha, pb, hb, hab⟩ := hli
    refine ⟨{w | pa w}, ha, {ξ | pb ξ}, hb, fun w hw ξ hξ h => ?_⟩
    have h0 : π (chartAd 𝓘(ℝ, E) (ex ((0 : V) : E)) (ξ : E)) = 0 := by
      simp [hex0, hπC _ ξ.2]
    have h1 := hab hw hξ
    rw [show ψ (w, ξ) = ψ (0, ξ) from Prod.ext (h.trans h0.symm) rfl,
      hab ha.self_of_nhds hξ] at h1
    exact (congrArg Prod.fst h1).symm
  obtain ⟨M', hM', hMM'⟩ : ∃ M' ∈ 𝓝 η₀, ∀ ξ (hξ : ξ ∈ C), ξ ∈ M' → (⟨ξ, hξ⟩ : C) ∈ M := by
    obtain ⟨M', hM', hsub⟩ := (mem_nhds_subtype _ _ _).1 hM
    exact ⟨M', hM', fun ξ hξ h => hsub h⟩
  -- the two parts of an element near `g₀`
  obtain ⟨Ou, hOu, Oη, hOη, hMu⟩ : ∃ Ou ∈ 𝓝 (0 : C), ∃ Oη ∈ 𝓝 η₀, ∀ u ∈ Ou, ∀ η ∈ Oη,
      chartAd 𝓘(ℝ, E) (ex (u : E)) η ∈ M' ∧ chartAd 𝓘(ℝ, E) g₀⁻¹ η ∈ M' := by
    have hlim : Tendsto (fun p : C × E => chartAd 𝓘(ℝ, E) (ex (p.1 : E)) p.2) (𝓝 (0, η₀))
        (𝓝 η₀) := (((contDiff_chartAd_expMap hφ hinj hex).1.continuous).comp
      ((C.subtypeL.continuous.comp continuous_fst).prodMk continuous_snd)).tendsto' _ _
        (by simp [hex0])
    have hlim' : Tendsto (fun η => chartAd 𝓘(ℝ, E) g₀⁻¹ η) (𝓝 η₀) (𝓝 η₀) :=
      (chartAd 𝓘(ℝ, E) g₀⁻¹).continuous.tendsto' _ _ (by
        conv_lhs => rw [← h₀, ← hAd, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply])
    have h := hlim.eventually hM'
    rw [nhds_prod_eq, eventually_prod_iff] at h
    obtain ⟨pa, ha, pb, hb, hab⟩ := h
    exact ⟨{u | pa u}, ha, _, inter_mem hb (hlim' hM'), fun u hu η hη => ⟨hab hu hη.1, hη.2⟩⟩
  refine ⟨_, prod_mem_nhds (expMap_mul_image_mem_nhds hφ hinj hex hexs hex0 hVC.sup_eq_top g₀
    (prod_mem_nhds hW hOu)) hOη, fun ⟨g, η⟩ ⟨hg, hη⟩ hgη hη₀ => ?_⟩
  obtain ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := hMu u hu η hη
  set b := chartAd 𝓘(ℝ, E) (ex (u : E)) η
  have hu0 : chartAd 𝓘(ℝ, E) (ex (u : E)) η₀ = η₀ := chartAd_expMap_eq_self hφ hinj hex (by
    rw [structureForm_swap]; exact neg_eq_zero.2 (hmC.1 u.2))
  have hbC : b ∈ C := hmC.2 (by
    rw [← hu0, hβ, ← chartAd_structureForm, ← hβ, show β η₀ η = 0 from hη₀, map_zero])
  have hgC : chartAd 𝓘(ℝ, E) g₀⁻¹ η ∈ C := hmC.2 (by
    have h := congrArg (chartAd 𝓘(ℝ, E) g₀⁻¹) hη₀
    rwa [map_zero, chartAd_structureForm, show chartAd 𝓘(ℝ, E) g₀⁻¹ η₀ = η₀ by
      conv_lhs => rw [← h₀, ← hAd, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply]]
      at h)
  have hkey : π (chartAd 𝓘(ℝ, E) (ex (w : E)) b) = 0 := by
    have h : chartAd 𝓘(ℝ, E) g₀ (chartAd 𝓘(ℝ, E) (ex (w : E)) b) = η := by
      rw [← hAd (ex (w : E)), ← hAd g₀]; exact hgη
    rw [show chartAd 𝓘(ℝ, E) (ex (w : E)) b = chartAd 𝓘(ℝ, E) g₀⁻¹ η by
      rw [← h, ← hAd g₀⁻¹, inv_mul_cancel, chartAd_one]; rfl]
    exact hπC _ hgC
  obtain rfl : w = 0 := hWM w hw ⟨b, hbC⟩ (hMM' b hbC h1) hkey
  exact ⟨u, hmC.1 u.2, by simp [hex0]⟩

include hφ hinj hex hexs hex0 in
/-- **A chart for commutators.** If the exponentials of `F` commute with `ex (x₀ + δ)` for
`δ ∈ D ⊇ centre`, the values `⁅a, ex (x₀ + δ)⁆ * ex ζ` with `a` near `a₀` are covered by an image
of a space of dimension `dim D + dim E - dim F`. -/
theorem exists_nhds_commutator_mem_range {x₀ : E} (a₀ : G) {D F : Submodule ℝ E}
    (hzD : Goldman.centerSubmodule 𝓘(ℝ, E) G ≤ D)
    (hF : ∀ u ∈ F, ∀ δ ∈ D, Commute (ex (x₀ + δ)) (ex u))
    (hfix : ∀ (k : G), ∀ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, chartAd 𝓘(ℝ, E) k ζ = ζ) {k : ℕ}
    (hk : finrank ℝ D + finrank ℝ E ≤ k + finrank ℝ F) :
    ∃ f : EuclideanSpace ℝ (Fin k) → G,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 f ∧
      ∃ O ∈ 𝓝 a₀, ∀ a ∈ O, ∀ δ ∈ D, ∀ ζ ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G,
        ⁅a, ex (x₀ + δ)⁆ * ex ζ ∈ range f := by
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  obtain ⟨V, hVF⟩ := F.exists_isCompl
  obtain ⟨P, hP⟩ := z.subtype.exists_leftInverse_of_injective z.ker_subtype
  let Pc : E →L[ℝ] E := z.subtypeL.comp (LinearMap.toContinuousLinearMap P)
  have hPz : ∀ ζ ∈ z, Pc ζ = ζ := fun ζ hζ =>
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨ζ, hζ⟩)
  obtain ⟨L, hL⟩ := exists_clm_surjective (V × D) (k := k) (by
    rw [finrank_prod]; have := Submodule.finrank_add_eq_of_isCompl hVF; omega)
  refine ⟨fun q => ⁅a₀ * ex ((L q).1 : E), ex (x₀ + ((L q).2 : E))⁆ * ex (Pc ((L q).2 : E)), ?_,
    _, expMap_mul_image_mem_nhds hφ hinj hex hexs hex0 (by rw [sup_comm]; exact hVF.sup_eq_top) a₀
      (univ_mem (f := 𝓝 (0 : V × F))), ?_⟩
  · have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have h1 := hexs.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)
    have hA := (contMDiff_const (c := a₀)).mul (h1.comp (V.subtypeL.contDiff.comp
      (contDiff_fst.comp L.contDiff)).contMDiff)
    have hb := h1.comp ((contDiff_const (c := x₀)).add (D.subtypeL.contDiff.comp
      (contDiff_snd.comp L.contDiff))).contMDiff
    have hc := h1.comp (Pc.contDiff.comp (D.subtypeL.contDiff.comp
      (contDiff_snd.comp L.contDiff))).contMDiff
    simp only [commutatorElement_def]
    exact (((hA.mul hb).mul hA.inv).mul hb.inv).mul hc
  · rintro _ ⟨⟨v, u⟩, -, rfl⟩ δ hδ ζ hζ
    set δ' : E := δ + (ζ - Pc δ)
    have hζ' : ζ - Pc δ ∈ z := z.sub_mem hζ (SetLike.coe_mem _)
    have hδ' : δ' ∈ D := D.add_mem hδ (hzD hζ')
    obtain ⟨q, hq⟩ := hL (v, ⟨δ', hδ'⟩)
    refine ⟨q, ?_⟩
    have hP' : Pc δ' = ζ := by
      simp only [δ', map_add, map_sub, hPz ζ hζ, hPz (Pc δ) (P δ).2]
      abel
    have hb : ex (x₀ + δ') = ex (x₀ + δ) * ex (ζ - Pc δ) := by
      rw [← expMap_add hφ hinj hex ((mem_centerSubmodule 𝓘(ℝ, E)).1 hζ' _), add_assoc]
    have hcz : ∀ k : G, Commute k (ex (ζ - Pc δ)) := fun k =>
      commute_expMap hφ hinj hex (hfix k _ hζ')
    have hcu := (hF u u.2 δ hδ).eq
    simp only [hq, hP', hb, commutatorElement_def]
    congr 1
    calc a₀ * ex (v : E) * (ex (x₀ + δ) * ex (ζ - Pc δ)) * (a₀ * ex (v : E))⁻¹ *
          (ex (x₀ + δ) * ex (ζ - Pc δ))⁻¹
        = a₀ * ex (v : E) * ex (x₀ + δ) * (ex (ζ - Pc δ) * (a₀ * ex (v : E))⁻¹ *
          (ex (ζ - Pc δ))⁻¹) * (ex (x₀ + δ))⁻¹ := by group
      _ = a₀ * ex (v : E) * ex (x₀ + δ) * (a₀ * ex (v : E))⁻¹ * (ex (x₀ + δ))⁻¹ := by
          rw [← (hcz _).eq, mul_inv_cancel_right]
      _ = a₀ * ex (v : E) * (ex (x₀ + δ) * ex (u : E) * (ex (u : E))⁻¹) *
          (a₀ * ex (v : E))⁻¹ * (ex (x₀ + δ))⁻¹ := by rw [mul_inv_cancel_right]
      _ = _ := by rw [hcu]; group

include hφ hinj hex hexs hB hpos in
/-- **Nearby exponentials.** For `x` near `x₀` commuting with it, a vector fixed by `ex x` is
fixed by `ex x₀` and commutes with `x - x₀`. -/
theorem eventually_fixed_of_fixed_expMap (x₀ : E) : ∀ᶠ x in 𝓝 x₀,
    structureForm 𝓘(ℝ, E) G x₀ x = 0 → ∀ y, chartAd 𝓘(ℝ, E) (ex x) y = y →
      chartAd 𝓘(ℝ, E) (ex x₀) y = y ∧ structureForm 𝓘(ℝ, E) G (x - x₀) y = 0 := by
  set b := ex x₀
  have hAd : ∀ (a b : G) (x : E), chartAd 𝓘(ℝ, E) (a * b) x =
      chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) b x) := fun a b x => by rw [chartAd_mul]; rfl
  let T : E →L[ℝ] E := chartAd 𝓘(ℝ, E) b - ContinuousLinearMap.id ℝ E
  have hTy : ∀ y, T y = chartAd 𝓘(ℝ, E) b y - y := fun y => rfl
  set m := LinearMap.range T.toLinearMap
  have hdisj : ∀ w ∈ m, T w = 0 → w = 0 := by
    rintro _ ⟨y, rfl⟩ hw
    by_contra hne
    refine (hpos _ hne).ne' ?_
    have hw' : chartAd 𝓘(ℝ, E) b (T y) = T y := sub_eq_zero.1 hw
    have h := hB b y (T y)
    rw [hw'] at h
    change Bc (chartAd 𝓘(ℝ, E) b y - y) (T y) = 0
    rw [map_sub, sub_apply, h, sub_self]
  obtain ⟨K, hK⟩ := (T.toLinearMap.domRestrict m).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hdisj v v.2 hv))
  let Kc : E →L[ℝ] m := LinearMap.toContinuousLinearMap K
  let Q : G → m →L[ℝ] m := fun k => Kc.comp ((chartAd 𝓘(ℝ, E) k).comp m.subtypeL - m.subtypeL)
  have hN₁ : ∀ᶠ x in 𝓝 x₀, IsUnit (Q (ex x)) := by
    have hQc : Continuous Q := by
      have := continuous_chartAd (E := E) (G := G)
      fun_prop
    refine (((Units.isOpen (R := m →L[ℝ] m)).preimage hQc).preimage hexs.continuous).mem_nhds ?_
    change IsUnit (Q b)
    rw [show Q b = 1 from ContinuousLinearMap.ext fun v => LinearMap.congr_fun hK v]
    exact isUnit_one
  have hN₂ := ((continuous_sub_right x₀).tendsto' x₀ 0 (sub_self x₀)).eventually
    (eventually_bracket_eq_zero_of_chartAd_expMap_eq hφ hinj hex)
  filter_upwards [hN₁, hN₂] with x hu hsmall hx y hy
  obtain ⟨u, hu⟩ := hu
  have hcb : Commute b (ex x) :=
    commute_expMap hφ hinj hex (chartAd_expMap_eq_self hφ hinj hex hx)
  have hfixT : chartAd 𝓘(ℝ, E) (ex x) (T y) = T y := by
    rw [hTy, map_sub, ← hAd, ← hcb.eq, hAd, hy]
  have h2 : (u : m →L[ℝ] m) ⟨T y, y, rfl⟩ = 0 := by
    rw [hu]
    change K (chartAd 𝓘(ℝ, E) (ex x) (T y) - T y) = 0
    rw [hfixT, sub_self, map_zero]
  have h3 := congrArg (fun e => (↑u⁻¹ : m →L[ℝ] m) e) h2
  rw [← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self, map_zero] at h3
  have hby : chartAd 𝓘(ℝ, E) b y = y := sub_eq_zero.1 (congrArg Subtype.val h3)
  refine ⟨hby, hsmall y ?_⟩
  have hadd : ex x = ex (x - x₀) * b := by
    rw [← expMap_add hφ hinj hex (by simp [structureForm_swap 𝓘(ℝ, E) G x x₀, hx,
      structureForm_self]), sub_add_cancel]
  rwa [hadd, hAd, hby] at hy

variable {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

include hφ hinj hex hexs hex0 hB hpos habel hmax in
/-- **The exceptional values have codimension two.** -/
theorem exists_cover_exceptionalValues [ConnectedSpace G] (hsym : ∀ a b, Bc a b = Bc b a) :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E - 2)) → G)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 2)))),
      (∀ i, IsOpen (D i) ∧ ContMDiffOn
        𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 2))) 𝓘(ℝ, E) 1 (f i) (D i)) ∧
      exceptionalValues t ex ⊆ ⋃ i, f i '' D i := by
  classical
  have : SecondCountableTopology G := secondCountableTopology_of_compact E G
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  set β := structureForm 𝓘(ℝ, E) G
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  set k := finrank ℝ E - 2
  have hzt : z ≤ t := fun ζ hζ => hmax ζ fun x _ => (mem_centerSubmodule 𝓘(ℝ, E)).1 hζ x
  obtain ⟨X₀, hX₀, hreg⟩ := exists_regular_vector Bc hB hpos habel hmax
  obtain ⟨n, α, J, hαX, -, hJ, -, hJ3, hJJ, -, hdec, hform, -⟩ :=
    exists_rotations Bc hB hsym hpos habel hmax hX₀ fun y hy => (hreg y).1 hy
  have hproj : ∀ (δ : E), δ ∈ t → ∀ y, β δ y = 0 → ∀ i, α i δ = 0 ∨ J i y = 0 := by
    intro δ hδ y hy i
    have h := congrArg (fun w => J i (J i w)) ((hform δ hδ y).symm.trans hy)
    simp only [map_sum, map_smul, map_zero] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hJJ i j hj.symm, map_zero, smul_zero])
      (by simp), hJ3, smul_neg, neg_eq_zero, smul_eq_zero] at h
    exact h
  have hαz : ∀ ζ ∈ z, ∀ i, α i ζ = 0 := fun ζ hζ i => by
    obtain ⟨y, hy⟩ : ∃ y, J i y ≠ 0 := by
      by_contra! h
      exact hJ i (ContinuousLinearMap.ext h)
    refine (hproj ζ (hzt hζ) y ?_ i).resolve_right hy
    rw [structureForm_swap, (mem_centerSubmodule 𝓘(ℝ, E)).1 hζ, neg_zero]
  -- the vectors fixed by a value
  have hloc₂ : ∀ q : G × E, q.2 ∈ t ∧ q.2 ∉ z ∧ chartAd 𝓘(ℝ, E) q.1 q.2 = q.2 →
      ∃ f : EuclideanSpace ℝ (Fin k) → G,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 f ∧ ∃ O ∈ 𝓝 q,
          ∀ p ∈ O, p.2 ∈ t → chartAd 𝓘(ℝ, E) p.1 p.2 = p.2 → p.1 ∈ range f := fun q hq => by
    obtain ⟨O, hO, hsub⟩ := exists_nhds_fixed_eq_mul_expMap hφ hinj hex hexs hex0 Bc hB hpos
      hq.2.2
    obtain ⟨L, hL⟩ := exists_clm_surjective (LinearMap.ker (β q.2).toLinearMap) (k := k) (by
      have := finrank_ker_add_two_le Bc hB hpos hq.2.1
      simp only [k, β]
      omega)
    exact ⟨fun s => q.1 * ex (L s : E), contMDiff_const.mul ((hexs.of_le
      (WithTop.coe_le_coe.2 le_top)).comp (ContMDiff.comp (g := Subtype.val)
        (LinearMap.ker (β q.2).toLinearMap).subtypeL.contDiff.contMDiff L.contDiff.contMDiff)),
      O, hO, fun p hp hpt hfix => by
        obtain ⟨u, hu, hpu⟩ := hsub p hp hfix (habel _ hq.1 _ hpt)
        obtain ⟨s, hs⟩ := hL ⟨u, hu⟩
        exact ⟨s, by simp [hs, hpu]⟩⟩
  choose! f₂ hf₂ O₂ hO₂ hsub₂ using hloc₂
  obtain ⟨T₂, hT₂, hT₂c, hcov₂⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := O₂)
    (s := {q : G × E | q.2 ∈ t ∧ q.2 ∉ z ∧ chartAd 𝓘(ℝ, E) q.1 q.2 = q.2})
    fun q hq => mem_nhdsWithin_of_mem_nhds (hO₂ q hq)
  -- singular exponentials
  let D : Finset (Fin n) → Submodule ℝ E :=
    fun S => t ⊓ ⨅ i ∈ S, LinearMap.ker (α i).toLinearMap
  have hDm : ∀ {S δ}, δ ∈ D S ↔ δ ∈ t ∧ ∀ i ∈ S, α i δ = 0 := fun {S δ} => by
    simp [D, Submodule.mem_iInf]
  let F : E → Finset (Fin n) → Submodule ℝ E := fun x₀ S =>
    LinearMap.ker ((chartAd 𝓘(ℝ, E) (ex x₀)).toLinearMap - LinearMap.id) ⊓
      ⨅ δ ∈ D S, LinearMap.ker (β δ).toLinearMap
  have hFm : ∀ {x₀ S u}, u ∈ F x₀ S ↔
      chartAd 𝓘(ℝ, E) (ex x₀) u = u ∧ ∀ δ ∈ D S, β δ u = 0 := fun {x₀ S u} => by
    simp [F, Submodule.mem_iInf, sub_eq_zero]
  have hloc₁ : ∀ q : G × E, q.2 ∈ t → ∀ S : Finset (Fin n), ∃ f : EuclideanSpace ℝ (Fin k) → G,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 f ∧ ∃ O ∈ 𝓝 q.1,
        finrank ℝ (D S) + finrank ℝ E ≤ k + finrank ℝ (F q.2 S) →
          ∀ a ∈ O, ∀ δ ∈ D S, ∀ ζ ∈ z, ⁅a, ex (q.2 + δ)⁆ * ex ζ ∈ range f := fun q hq S => by
    by_cases hk : finrank ℝ (D S) + finrank ℝ E ≤ k + finrank ℝ (F q.2 S)
    · obtain ⟨f, hf, O, hO, hsub⟩ := exists_nhds_commutator_mem_range hφ hinj hex hexs hex0
        (x₀ := q.2) q.1 (D := D S) (F := F q.2 S)
        (fun ζ hζ => hDm.2 ⟨hzt hζ, fun i _ => hαz ζ hζ i⟩)
        (fun u hu δ hδ => commute_expMap hφ hinj hex (by
          rw [expMap_add hφ hinj hex (habel _ hq _ (hDm.1 hδ).1), chartAd_mul,
            ContinuousLinearMap.comp_apply,
            chartAd_expMap_eq_self hφ hinj hex ((hFm.1 hu).2 δ hδ), (hFm.1 hu).1]))
        (fun g ζ hζ => chartAd_apply_of_mem_centerSubmodule _ hζ g) hk
      exact ⟨f, hf, O, hO, fun _ => hsub⟩
    · exact ⟨fun _ => 1, contMDiff_const, univ, univ_mem, fun h => absurd h hk⟩
  choose! f₁ hf₁ O₁ hO₁ hsub₁ using hloc₁
  let N : G × E → Set (G × E) := fun q => (⋂ S, O₁ q S) ×ˢ {x | structureForm 𝓘(ℝ, E) G q.2 x = 0 →
    ∀ y, chartAd 𝓘(ℝ, E) (ex x) y = y → chartAd 𝓘(ℝ, E) (ex q.2) y = y ∧ β (x - q.2) y = 0}
  obtain ⟨T₁, hT₁, hT₁c, hcov₁⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := N)
    (s := {q : G × E | q.2 ∈ t ∧ ∃ y, y ∉ t ∧ chartAd 𝓘(ℝ, E) (ex q.2) y = y}) fun q hq =>
      mem_nhdsWithin_of_mem_nhds <| prod_mem_nhds (iInter_mem.2 fun S => hO₁ q hq.1 S)
        (eventually_fixed_of_fixed_expMap hφ hinj hex hexs Bc hB hpos q.2)
  have := hT₂c.to_subtype
  have := hT₁c.to_subtype
  obtain ⟨g, D', hg, hsubg⟩ := exists_nat_family (ι := T₂ ⊕ T₁ × Finset (Fin n))
    (p := fun (h : EuclideanSpace ℝ (Fin k) → G) R => IsOpen R ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) 1 h R)
    (fun _ => ⟨isOpen_empty, fun _ h => h.elim⟩)
    (f := Sum.elim (fun q => f₂ q.1) fun p => f₁ p.1.1 p.2) (D := fun _ => univ) (by
      rintro (q | p)
      exacts [⟨isOpen_univ, (hf₂ _ (hT₂ q.2)).contMDiffOn⟩,
        ⟨isOpen_univ, (hf₁ _ (hT₁ p.1.2).1 p.2).contMDiffOn⟩])
  refine ⟨g, D', hg, fun v hv => hsubg ?_⟩
  simp only [mem_iUnion, image_univ]
  rcases hv with ⟨η, hη, hηz, hfix⟩ | ⟨a, x, hx, ⟨y, hyt, hy⟩, ζ, hζ, rfl⟩
  · obtain ⟨q, hq, hvq⟩ := mem_iUnion₂.1 (hcov₂ (show (v, η) ∈ _ from ⟨hη, hηz, hfix⟩))
    exact ⟨.inl ⟨q, hq⟩, hsub₂ q (hT₂ hq) _ hvq hη hfix⟩
  · obtain ⟨q, hq, hax⟩ := mem_iUnion₂.1 (hcov₁ (show (a, x) ∈ _ from ⟨hx, y, hyt, hy⟩))
    have hq0 := (hT₁ hq).1
    obtain ⟨hy₀, hyδ⟩ := hax.2 (habel _ hq0 _ hx) y hy
    set S := Finset.univ.filter fun i => J i y ≠ 0 with hS
    have hmemS : ∀ {i}, i ∈ S ↔ J i y ≠ 0 := fun {i} => by simp [hS]
    have hδ : x - q.2 ∈ D S := hDm.2 ⟨t.sub_mem hx hq0, fun i hi =>
      (hproj _ (t.sub_mem hx hq0) y hyδ i).resolve_right (hmemS.1 hi)⟩
    refine ⟨.inr (⟨q, hq⟩, S), ?_⟩
    have h := hsub₁ q hq0 S ?_ a (mem_iInter.1 hax.1 S) _ hδ ζ hζ
    · rwa [add_sub_cancel] at h
    -- the dimensions
    obtain ⟨i, hi⟩ : ∃ i, J i y ≠ 0 := by
      by_contra! h
      exact hyt (by simpa [h] using hdec y)
    have hDt : D S < t := lt_of_le_of_ne inf_le_left fun he =>
      (hαX i).ne' ((hDm.1 (he.ge hX₀)).2 i (hmemS.2 hi))
    have htF : t < F q.2 S := lt_of_le_of_ne (fun u hu => hFm.2
      ⟨chartAd_expMap_eq_self hφ hinj hex (habel _ hq0 _ hu),
        fun δ hδ => habel _ (hDm.1 hδ).1 _ hu⟩) fun he => hyt (he.ge (hFm.2 ⟨hy₀, fun δ hδ => by
      obtain ⟨hδt, hδS⟩ := hDm.1 hδ
      rw [hform δ hδt]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : J j y = 0
      · rw [hj, smul_zero]
      · rw [hδS j (hmemS.2 hj), zero_smul]⟩))
    have h1 := Submodule.finrank_lt_finrank_of_lt hDt
    have h2 := Submodule.finrank_lt_finrank_of_lt htF
    have h3 := Submodule.finrank_le (R := ℝ) (F q.2 S)
    omega

end Goldman.CompactErgodicity
