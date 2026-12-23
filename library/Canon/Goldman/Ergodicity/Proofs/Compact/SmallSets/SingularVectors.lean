/-
Singular vectors of a compact Lie algebra have codimension at least three.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SmallExponentials
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Elliptic
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Singular vectors

Call a vector of a subalgebra `z` of the Lie algebra of a compact Lie group singular in `z` if two
non-commuting vectors of `z` commute with it.  Near a singular `w₀` that is not central in `z`
every singular vector is conjugate to one that is singular in the centraliser of `w₀`, a smaller
subalgebra, and the central vectors form a subspace of codimension at least three.  By induction
the singular vectors are covered by countably many continuously differentiable images of a space
of dimension `dim z - 3`.  No maximal torus is used.

## Main results

* `Goldman.CompactErgodicity.exists_cover_singularVectors`
-/

open Filter Function Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

/-- There is a surjection from a coordinate space to every space of at most its dimension. -/
theorem exists_clm_surjective (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (h : finrank ℝ V ≤ k) :
    ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] V, Surjective L := by
  let e := (Module.finBasis ℝ V).equivFun
  refine ⟨LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ (Fin.castLE h) ∘ₗ
      (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.toLinearMap), ?_⟩
  exact e.symm.surjective.comp
    ((LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective h)).comp
      (EuclideanSpace.equiv (Fin k) ℝ).surjective)

/-- A countable family of partial maps re-indexed by the natural numbers. -/
theorem exists_nat_family {ι P X : Type*} [Countable ι] [Nonempty X]
    {p : (P → X) → Set P → Prop} (h0 : ∀ g, p g ∅) {f : ι → P → X} {D : ι → Set P}
    (hf : ∀ i, p (f i) (D i)) :
    ∃ (g : ℕ → P → X) (D' : ℕ → Set P),
      (∀ n, p (g n) (D' n)) ∧ ⋃ i, f i '' D i ⊆ ⋃ n, g n '' D' n := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun n => if h : ∃ i, e i = n then f h.choose else fun _ => x₀,
    fun n => if h : ∃ i, e i = n then D h.choose else ∅, fun n => ?_, iUnion_subset fun i => ?_⟩
  · by_cases h : ∃ i, e i = n
    · simp only [dif_pos h]
      exact hf _
    · simp only [dif_neg h]
      exact h0 _
  · refine subset_iUnion_of_subset (e i) ?_
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [dif_pos h]
    rw [he h.choose_spec]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {φ : G →* A} (hφ : Continuous φ) (hinj : Injective φ)
  {ex : E → G} (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
include hB hpos in
/-- The kernel and the range of the bracket with a vector meet only in `0`. -/
theorem eq_zero_of_bracket_bracket_eq_zero (w a : E)
    (h : structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G w a) = 0) :
    structureForm 𝓘(ℝ, E) G w a = 0 := by
  by_contra hne
  have h1 := structureForm_invariant 𝓘(ℝ, E) Bc hB w a (structureForm 𝓘(ℝ, E) G w a)
  rw [h, map_zero, add_zero] at h1
  exact (hpos _ hne).ne' h1

omit [CompactSpace G] [T2Space G] in
include hB hpos in
/-- In a subalgebra with two non-commuting vectors the central vectors have codimension at least
three. -/
theorem finrank_center_add_three_le {z c : Submodule ℝ E}
    (hclosed : ∀ x ∈ z, ∀ y ∈ z, structureForm 𝓘(ℝ, E) G x y ∈ z) (hcz : c ≤ z)
    (hc : ∀ w ∈ c, ∀ x ∈ z, structureForm 𝓘(ℝ, E) G x w = 0) {x y : E} (hx : x ∈ z) (hy : y ∈ z)
    (hxy : structureForm 𝓘(ℝ, E) G x y ≠ 0) : finrank ℝ c + 3 ≤ finrank ℝ z := by
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hinv : ∀ d a b, Bc (β d a) b + Bc a (β d b) = 0 := structureForm_invariant 𝓘(ℝ, E) Bc hB
  have hswap : ∀ a b, β a b = -β b a := structureForm_swap 𝓘(ℝ, E) G
  have hself : ∀ a, β a a = 0 := structureForm_self
  set u := β x y with hu
  have hu0 := hpos u hxy
  have huc : ∀ w ∈ c, Bc u w = 0 := fun w hw => by
    have h1 := hinv x y w
    rwa [hc w hw x hx, map_zero, add_zero] at h1
  let L : c × (Fin 3 → ℝ) →ₗ[ℝ] z :=
    (Submodule.inclusion hcz).coprod (Fintype.linearCombination ℝ
      ![(⟨x, hx⟩ : z), ⟨y, hy⟩, ⟨u, hclosed x hx y hy⟩])
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun ⟨w, s⟩ hw => by
    have h0 : (w : E) + (s 0 • x + s 1 • y + s 2 • u) = 0 := by
      simpa [L, Fintype.linearCombination_apply, Fin.sum_univ_three] using congrArg Subtype.val hw
    have hx0 : s 1 • u + s 2 • β x u = 0 := by
      simpa [hc w w.2 x hx, hself, hu] using congrArg (β x) h0
    have hy0 : -(s 0 • u) + s 2 • β y u = 0 := by
      simpa [hc w w.2 y hy, hself, hu, hswap y x, smul_neg] using congrArg (β y) h0
    have hskew : ∀ d, Bc u (β d u) + Bc (β d u) u = 0 := fun d => by
      rw [add_comm]; exact hinv d u u
    have hs1 : s 1 = 0 := by
      have h1 := congrArg (fun e => Bc u e + Bc e u) hx0
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_zero, zero_apply,
        add_zero] at h1
      have : s 2 * (Bc u (β x u) + Bc (β x u) u) = 0 := by rw [hskew, mul_zero]
      nlinarith
    have hs0 : s 0 = 0 := by
      have h1 := congrArg (fun e => Bc u e + Bc e u) hy0
      simp only [map_add, map_smul, map_neg, add_apply, smul_apply, neg_apply, smul_eq_mul,
        map_zero, zero_apply, add_zero] at h1
      have : s 2 * (Bc u (β y u) + Bc (β y u) u) = 0 := by rw [hskew, mul_zero]
      nlinarith
    rw [hs0, hs1, zero_smul, zero_smul, zero_add, zero_add] at h0
    have hs2 : s 2 = 0 := by
      have h1 := congrArg (Bc u) h0
      rw [map_add, huc w w.2, map_smul, smul_eq_mul, map_zero, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_right hu0.ne'
    rw [hs2, zero_smul, add_zero] at h0
    refine Prod.ext (Subtype.ext h0) (funext fun i => ?_)
    fin_cases i <;> assumption
  simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_injective hL

include hφ hinj hex hB hpos in
/-- **The local step.** Near a vector `w₀` of `z` that is not central there, the singular vectors
of `z` are images of those of the centraliser of `w₀` under a map from the product with a
complement. -/
theorem exists_local_step {z : Submodule ℝ E}
    (hclosed : ∀ x ∈ z, ∀ y ∈ z, structureForm 𝓘(ℝ, E) G x y ∈ z)
    (hpres : ∀ v ∈ z, ∀ x ∈ z, chartAd 𝓘(ℝ, E) (ex v) x ∈ z) {w₀ : E} (hw₀ : w₀ ∈ z)
    (hnc : ∃ x ∈ z, structureForm 𝓘(ℝ, E) G x w₀ ≠ 0) :
    ∃ z' m : Submodule ℝ E, finrank ℝ z' < finrank ℝ z ∧
      finrank ℝ m + finrank ℝ z' = finrank ℝ z ∧
      (∀ x ∈ z', ∀ y ∈ z', structureForm 𝓘(ℝ, E) G x y ∈ z') ∧
      (∀ v ∈ z', ∀ x ∈ z', chartAd 𝓘(ℝ, E) (ex v) x ∈ z') ∧
      ∃ O ∈ 𝓝 w₀, ∀ w ∈ O, w ∈ z →
        (∃ x ∈ z, ∃ y ∈ z, structureForm 𝓘(ℝ, E) G w x = 0 ∧
          structureForm 𝓘(ℝ, E) G w y = 0 ∧ structureForm 𝓘(ℝ, E) G x y ≠ 0) →
        ∃ v ∈ m, ∃ u ∈ z', chartAd 𝓘(ℝ, E) (ex v) u = w ∧
          ∃ x ∈ z', ∃ y ∈ z', structureForm 𝓘(ℝ, E) G u x = 0 ∧
            structureForm 𝓘(ℝ, E) G u y = 0 ∧ structureForm 𝓘(ℝ, E) G x y ≠ 0 := by
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hswap : ∀ a b, β a b = -β b a := structureForm_swap 𝓘(ℝ, E) G
  let T : z →ₗ[ℝ] E := (β w₀).toLinearMap.domRestrict z
  set m := LinearMap.range T
  set z' := (LinearMap.ker T).map z.subtype
  have hmem' : ∀ x, x ∈ z' ↔ x ∈ z ∧ β w₀ x = 0 := fun x =>
    ⟨fun ⟨a, ha, hax⟩ => hax ▸ ⟨a.2, ha⟩, fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, h, rfl⟩⟩
  have hmz : m ≤ z := by rintro _ ⟨a, rfl⟩; exact hclosed _ hw₀ _ a.2
  have hz'z : z' ≤ z := fun x hx => ((hmem' x).1 hx).1
  have hdim : finrank ℝ m + finrank ℝ z' = finrank ℝ z := by
    rw [Submodule.finrank_map_subtype_eq]
    exact LinearMap.finrank_range_add_finrank_ker T
  have hdisj : ∀ v ∈ m, β w₀ v = 0 → v = 0 := by
    rintro _ ⟨a, rfl⟩ h
    exact eq_zero_of_bracket_bracket_eq_zero Bc hB hpos w₀ a h
  have hw0' : w₀ ∈ z' := (hmem' w₀).2 ⟨hw₀, structureForm_self w₀⟩
  have hlt : finrank ℝ z' < finrank ℝ z := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hz'z fun h => ?_)
    obtain ⟨x, hx, hne⟩ := hnc
    exact hne (by rw [hswap, ((hmem' x).1 (h.symm ▸ hx)).2, neg_zero])
  have hclosed' : ∀ x ∈ z', ∀ y ∈ z', β x y ∈ z' := fun x hx y hy =>
    (hmem' _).2 ⟨hclosed x (hz'z hx) y (hz'z hy), by
      rw [hβ, structureForm_derivation w₀ x y, ← hβ, ((hmem' x).1 hx).2, ((hmem' y).1 hy).2]
      simp⟩
  have hpres' : ∀ v ∈ z', ∀ x ∈ z', chartAd 𝓘(ℝ, E) (ex v) x ∈ z' := fun v hv x hx =>
    (hmem' _).2 ⟨hpres v (hz'z hv) x (hz'z hx), by
      rw [← chartAd_expMap_eq_self hφ hinj hex (w := w₀)
        (by rw [← hβ, hswap, ((hmem' v).1 hv).2, neg_zero]), hβ, ← chartAd_structureForm, ← hβ,
        ((hmem' x).1 hx).2, map_zero]⟩
  refine ⟨z', m, hlt, hdim, hclosed', hpres', ?_⟩
  -- the local parametrisation
  obtain ⟨π, hπ⟩ := z.subtype.exists_leftInverse_of_injective z.ker_subtype
  have hπ' : ∀ (a : E) (ha : a ∈ z), π a = ⟨a, ha⟩ := fun a ha => LinearMap.congr_fun hπ ⟨a, ha⟩
  let πc : E →L[ℝ] z := LinearMap.toContinuousLinearMap π
  let ι₂ : m × z' →L[ℝ] E × E := m.subtypeL.prodMap z'.subtypeL
  have hd : HasStrictFDerivAt (fun p : m × z' => πc (chartAd 𝓘(ℝ, E) (ex (ι₂ p).1) (ι₂ p).2))
      (πc.comp ((ContinuousLinearMap.snd ℝ E E + (β w₀).comp (ContinuousLinearMap.fst ℝ E E)).comp
        ι₂)) (0, ⟨w₀, hw0'⟩) := by
    refine πc.hasStrictFDerivAt.comp _ ?_
    exact (show HasStrictFDerivAt (fun p : E × E => chartAd 𝓘(ℝ, E) (ex p.1) p.2) _
        (ι₂ (0, ⟨w₀, hw0'⟩)) by
      simpa [ι₂] using (contDiff_chartAd_expMap hφ hinj hex).2 w₀).comp _ ι₂.hasStrictFDerivAt
  have hsurj : LinearMap.range (πc.comp ((ContinuousLinearMap.snd ℝ E E +
      (β w₀).comp (ContinuousLinearMap.fst ℝ E E)).comp ι₂)).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, hdim])).1 ((injective_iff_map_eq_zero _).2 fun ⟨v, u⟩ h => ?_)
    have hz : (u : E) + β w₀ v ∈ z := z.add_mem (hz'z u.2) (hclosed _ hw₀ _ (hmz v.2))
    have h0 : (u : E) + β w₀ v = 0 := by
      have h1 : π ((u : E) + β w₀ v) = 0 := h
      rw [hπ' _ hz] at h1
      exact congrArg Subtype.val h1
    have h2 : β w₀ (β w₀ (v : E)) = 0 := by
      rw [eq_neg_of_add_eq_zero_right h0, map_neg, ((hmem' u).1 u.2).2, neg_zero]
    have hv : (v : E) = 0 :=
      hdisj _ v.2 (eq_zero_of_bracket_bracket_eq_zero Bc hB hpos w₀ _ h2)
    have hu : (u : E) = 0 := by simpa [hv] using h0
    exact Prod.ext (Subtype.ext hv) (Subtype.ext hu)
  -- near `w₀` the bracket with a vector is one to one on `m`
  obtain ⟨K, hK⟩ := ((β w₀).toLinearMap.domRestrict m).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hdisj v v.2 hv))
  let Kc : E →L[ℝ] m := LinearMap.toContinuousLinearMap K
  have hopen : IsOpen {u : E | IsUnit (Kc.comp ((β u).comp m.subtypeL))} :=
    Units.isOpen.preimage ((((ContinuousLinearMap.compL ℝ m E m) Kc).comp
      ((((ContinuousLinearMap.compL ℝ m E E).flip) m.subtypeL).comp β)).continuous)
  have hN : {p : m × z' | IsUnit (Kc.comp ((β (p.2 : E)).comp m.subtypeL))} ∈
      𝓝 ((0 : m), (⟨w₀, hw0'⟩ : z')) := by
    refine (hopen.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds ?_
    change IsUnit (Kc.comp ((β w₀).comp m.subtypeL))
    rw [show Kc.comp ((β w₀).comp m.subtypeL) = 1 from
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hK v]
    exact isUnit_one
  have himg := hd.map_nhds_eq_of_surj hsurj
  have himg' : (fun p : m × z' => πc (chartAd 𝓘(ℝ, E) (ex (ι₂ p).1) (ι₂ p).2)) ''
      {p : m × z' | IsUnit (Kc.comp ((β (p.2 : E)).comp m.subtypeL))} ∈
        𝓝 (πc (chartAd 𝓘(ℝ, E) (ex 0) w₀)) := by
    have := image_mem_map (m := fun p : m × z' => πc (chartAd 𝓘(ℝ, E) (ex (ι₂ p).1) (ι₂ p).2)) hN
    rw [himg] at this
    simpa [ι₂] using this
  rw [chartAd_expMap_eq_self hφ hinj hex (show structureForm 𝓘(ℝ, E) G (0 : E) w₀ = 0 by simp)]
    at himg'
  have hπw : πc w₀ = (⟨w₀, hw₀⟩ : z) := hπ' w₀ hw₀
  rw [hπw, mem_nhds_subtype] at himg'
  obtain ⟨O, hO, hsub⟩ := himg'
  refine ⟨O, hO, fun w hwO hwz ⟨x, hx, y, hy, hwx, hwy, hxy⟩ => ?_⟩
  obtain ⟨⟨v, u⟩, hu, heq⟩ := hsub (show (⟨w, hwz⟩ : z) ∈ _ from hwO)
  have hwz' : chartAd 𝓘(ℝ, E) (ex v) u ∈ z := hpres _ (hmz v.2) _ (hz'z u.2)
  have hw : chartAd 𝓘(ℝ, E) (ex v) u = w := by
    have h1 : π (chartAd 𝓘(ℝ, E) (ex v) u) = ⟨w, hwz⟩ := heq
    rw [hπ' _ hwz'] at h1
    exact congrArg Subtype.val h1
  refine ⟨v, v.2, u, u.2, hw, ?_⟩
  -- pull the two vectors back
  have hpre : ∀ a ∈ z, β w a = 0 →
      ∃ b ∈ z', β (u : E) b = 0 ∧ chartAd 𝓘(ℝ, E) (ex v) b = a := fun a ha hwa => by
    let Q : z →ₗ[ℝ] z := (chartAd 𝓘(ℝ, E) (ex v)).toLinearMap.restrict
      fun b hb => hpres _ (hmz v.2) b hb
    have hQ : Injective Q := fun p q h => Subtype.ext <| by
      have h1 := congrArg (fun e : z => chartAd 𝓘(ℝ, E) (ex v)⁻¹ (e : E)) h
      simpa [Q, ← ContinuousLinearMap.comp_apply, ← chartAd_mul] using h1
    obtain ⟨⟨b, hb⟩, hba⟩ := LinearMap.surjective_of_injective hQ ⟨a, ha⟩
    have hba' : chartAd 𝓘(ℝ, E) (ex v) b = a := congrArg Subtype.val hba
    have hub : β (u : E) b = 0 := by
      have h1 := congrArg (chartAd 𝓘(ℝ, E) (ex v)⁻¹) (show β w a = 0 from hwa)
      rwa [← hw, ← hba', hβ, ← chartAd_structureForm, ← hβ, map_zero,
        ← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel, chartAd_one,
        ContinuousLinearMap.id_apply] at h1
    refine ⟨b, ?_, hub, hba'⟩
    -- split `b` along the kernel and the range of the bracket with `w₀`
    have hcomm : β w₀ (β (u : E) b) = β (u : E) (β w₀ b) := by
      rw [hβ, structureForm_derivation w₀ (u : E) b, ← hβ, ((hmem' u).1 u.2).2]
      simp
    have hm : β w₀ b ∈ m := ⟨⟨b, hb⟩, rfl⟩
    rw [hub, map_zero] at hcomm
    obtain ⟨U, hU⟩ := hu
    have h2 : (U : m →L[ℝ] m) ⟨β w₀ b, hm⟩ = 0 := by
      rw [hU]
      change K (β (u : E) (β w₀ b)) = 0
      rw [← hcomm, map_zero]
    have h3 := congrArg (fun e => (↑U⁻¹ : m →L[ℝ] m) e) h2
    rw [← mul_apply_eq_comp, U.inv_mul, one_apply_eq_self, map_zero] at h3
    exact (hmem' b).2 ⟨hb, congrArg Subtype.val h3⟩
  obtain ⟨x', hx', hux, hx''⟩ := hpre x hx hwx
  obtain ⟨y', hy', huy, hy''⟩ := hpre y hy hwy
  refine ⟨x', hx', y', hy', hux, huy, fun h => hxy ?_⟩
  rw [← hx'', ← hy'', hβ, ← chartAd_structureForm, ← hβ, h, map_zero]

include hφ hinj hex hB hpos in
/-- **Singular vectors have codimension at least three.** The vectors of a subalgebra that commute
with two non-commuting vectors of it are covered by countably many continuously differentiable
images of a space of its dimension less three. -/
theorem exists_cover_singularVectors (z : Submodule ℝ E)
    (hclosed : ∀ x ∈ z, ∀ y ∈ z, structureForm 𝓘(ℝ, E) G x y ∈ z)
    (hpres : ∀ v ∈ z, ∀ x ∈ z, chartAd 𝓘(ℝ, E) (ex v) x ∈ z) :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ z - 3)) → E)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ z - 3)))),
      (∀ i, IsOpen (D i) ∧ ContDiffOn ℝ 1 (f i) (D i)) ∧
      {w | w ∈ z ∧ ∃ x ∈ z, ∃ y ∈ z, structureForm 𝓘(ℝ, E) G w x = 0 ∧
        structureForm 𝓘(ℝ, E) G w y = 0 ∧ structureForm 𝓘(ℝ, E) G x y ≠ 0} ⊆ ⋃ i, f i '' D i := by
  induction hn : finrank ℝ z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  set W := {w | w ∈ z ∧ ∃ x ∈ z, ∃ y ∈ z, structureForm 𝓘(ℝ, E) G w x = 0 ∧
        structureForm 𝓘(ℝ, E) G w y = 0 ∧ structureForm 𝓘(ℝ, E) G x y ≠ 0} with hW
  rcases W.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · exact ⟨fun _ _ => 0, fun _ => ∅, fun _ => ⟨isOpen_empty, contDiffOn_empty⟩, by simp [h]⟩
  obtain ⟨-, x, hx, y, hy, -, -, hxy⟩ := hw
  -- the central vectors
  let c : Submodule ℝ E :=
    { carrier := {w | w ∈ z ∧ ∀ x ∈ z, structureForm 𝓘(ℝ, E) G x w = 0}
      add_mem' := fun ha hb => ⟨z.add_mem ha.1 hb.1, fun x hx => by
        rw [map_add, ha.2 x hx, hb.2 x hx, add_zero]⟩
      zero_mem' := ⟨z.zero_mem, fun x _ => map_zero _⟩
      smul_mem' := fun r a ha => ⟨z.smul_mem r ha.1, fun x hx => by
        rw [map_smul, ha.2 x hx, smul_zero]⟩ }
  have hc3 : finrank ℝ c + 3 ≤ n :=
    hn ▸ finrank_center_add_three_le Bc hB hpos (c := c) hclosed (fun a ha => ha.1)
      (fun a ha => ha.2) hx hy hxy
  obtain ⟨Lc, hLc⟩ := exists_clm_surjective c (k := n - 3) (by omega)
  -- near the others the singular vectors of smaller centralisers
  have hloc : ∀ w₀ ∈ W \ c, ∃ (f : ℕ → EuclideanSpace ℝ (Fin (n - 3)) → E)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (n - 3)))),
      (∀ i, IsOpen (D i) ∧ ContDiffOn ℝ 1 (f i) (D i)) ∧
      ∃ O ∈ 𝓝 w₀, W ∩ O ⊆ ⋃ i, f i '' D i := by
    rintro w₀ ⟨hw₀, hw₀c⟩
    have hnc : ∃ x ∈ z, structureForm 𝓘(ℝ, E) G x w₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hw₀c ⟨hw₀.1, h⟩
    obtain ⟨z', m, hlt, hdim, hcl', hpr', O, hO, hsub⟩ :=
      exists_local_step hφ hinj hex Bc hB hpos hclosed hpres hw₀.1 hnc
    obtain ⟨f, D, hfD, hcov⟩ := ih _ (hn ▸ hlt) z' hcl' hpr' rfl
    by_cases h3 : finrank ℝ z' < 3
    · refine ⟨fun _ _ => 0, fun _ => ∅, fun _ => ⟨isOpen_empty, contDiffOn_empty⟩, O, hO,
        fun w ⟨hwW, hwO⟩ => ?_⟩
      obtain ⟨v, -, u, -, -, a, ha, b, hb, -, -, hab⟩ := hsub w hwO hwW.1 hwW.2
      have := finrank_center_add_three_le Bc hB hpos (c := ⊥) hcl' bot_le
        (fun e he a _ => by rw [(Submodule.mem_bot ℝ).1 he, map_zero]) ha hb hab
      omega
    obtain ⟨L, hL⟩ := exists_clm_surjective (m × EuclideanSpace ℝ (Fin (finrank ℝ z' - 3)))
      (k := n - 3) (by rw [finrank_prod, finrank_euclideanSpace_fin]; omega)
    refine ⟨fun i q => chartAd 𝓘(ℝ, E) (ex ((L q).1 : E)) (f i (L q).2),
      fun i => L ⁻¹' (univ ×ˢ D i), fun i => ⟨(isOpen_univ.prod (hfD i).1).preimage L.continuous,
        (contDiff_chartAd_expMap hφ hinj hex).1.comp_contDiffOn
          ((m.subtypeL.contDiff.comp (contDiff_fst.comp L.contDiff)).contDiffOn.prodMk
            ((hfD i).2.comp (contDiff_snd.comp L.contDiff).contDiffOn fun q hq => hq.2))⟩,
      O, hO, fun w ⟨hwW, hwO⟩ => ?_⟩
    obtain ⟨v, hv, u, hu, huw, hsing⟩ := hsub w hwO hwW.1 hwW.2
    obtain ⟨i, q, hq, hqu⟩ := mem_iUnion.1 (hcov ⟨hu, hsing⟩)
    obtain ⟨p, hp⟩ := hL (⟨v, hv⟩, q)
    exact mem_iUnion.2 ⟨i, p, by simp [hp, hq], by simp [hp, hqu, huw]⟩
  choose! f D hfD O hO hsub using hloc
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := O)
    (s := W \ c) fun w hw => mem_nhdsWithin_of_mem_nhds (hO w hw)
  have := htc.to_subtype
  obtain ⟨g, D', hg, hgcov⟩ := exists_nat_family (ι := Option (t × ℕ))
    (p := fun (g : EuclideanSpace ℝ (Fin (n - 3)) → E) S => IsOpen S ∧ ContDiffOn ℝ 1 g S)
    (fun _ => ⟨isOpen_empty, contDiffOn_empty⟩)
    (f := fun o => o.elim (fun q => (Lc q : E)) fun j => f j.1 j.2)
    (D := fun o => o.elim univ fun j => D j.1 j.2) (by
      rintro (_ | ⟨w, i⟩)
      · exact ⟨isOpen_univ, (c.subtypeL.contDiff.comp Lc.contDiff).contDiffOn⟩
      · exact hfD _ (hts w.2) i)
  refine ⟨g, D', hg, fun w hw => hgcov ?_⟩
  by_cases hwc : w ∈ c
  · obtain ⟨q, hq⟩ := hLc ⟨w, hwc⟩
    exact mem_iUnion.2 ⟨none, q, mem_univ _, congrArg Subtype.val hq⟩
  · obtain ⟨w₀, hw₀, hwO⟩ := mem_iUnion₂.1 (hcov ⟨hw, hwc⟩)
    obtain ⟨i, q, hq, hqw⟩ := mem_iUnion.1 (hsub w₀ (hts hw₀) ⟨hw, hwO⟩)
    exact mem_iUnion.2 ⟨some (⟨w₀, hw₀⟩, i), q, hq, hqw⟩

end Goldman.CompactErgodicity
