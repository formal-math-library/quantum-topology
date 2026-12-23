/-
Translates and products of Schwartz–Bruhat functions.
-/
import Canon.Lemmas.Analysis.SchwartzProduct
import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.Real
import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.TotallyDisconnected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Translates and products of Schwartz–Bruhat functions

Translates and products of Schwartz–Bruhat functions are Schwartz–Bruhat functions, and so are the
functions `f(x)g(y)` on a product of two groups. They separate the points of a real vector space and
of a totally disconnected group.

## Main results

* `ComplementaryLemmas.comp_add_mem_schwartzBruhat`: translates.
* `ComplementaryLemmas.mul_mem_schwartzBruhat_prod`: functions on a product.
* `ComplementaryLemmas.mul_mem_schwartzBruhat`: products.
-/

open scoped SchwartzMap

noncomputable section

namespace ComplementaryLemmas

variable {G G' : Type*} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup G']
  [TopologicalSpace G']

/-- The functions that span the Schwartz–Bruhat space, with any real vector space in place of
`ℝⁿ`. -/
theorem mem_schwartzBruhat_of_isOpenQuotientMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (a : G) {H : AddSubgroup G} (hH : IsOpen (H : Set G))
    {π : H →+ V} (hπ : IsOpenQuotientMap π) (hc : IsCompact (π.ker : Set H)) (φ : 𝓢(V, ℂ))
    {f : G → ℂ} (hf : ∀ x : H, f (a + x) = φ (π x)) (h0 : ∀ x, x - a ∉ H → f x = 0) :
    f ∈ schwartzBruhat G := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  have hk : (AddMonoidHom.comp e.toLinearMap.toAddMonoidHom π).ker = π.ker := by
    ext x
    exact map_eq_zero_iff e e.injective
  refine Submodule.subset_span ⟨a, H, _, AddMonoidHom.comp e.toLinearMap.toAddMonoidHom π,
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm φ, hH,
    e.toHomeomorph.isOpenQuotientMap.comp hπ, hk ▸ hc, fun x => ?_, h0⟩
  rw [hf]
  exact congrArg φ (e.symm_apply_apply _).symm

/-- Translates of Schwartz–Bruhat functions are Schwartz–Bruhat functions. -/
theorem comp_add_mem_schwartzBruhat {f : G → ℂ} (hf : f ∈ schwartzBruhat G) (b : G) :
    (fun x => f (x + b)) ∈ schwartzBruhat G := by
  suffices h : schwartzBruhat G ≤ (schwartzBruhat G).comap (LinearMap.funLeft ℂ ℂ (· + b)) from h hf
  refine Submodule.span_le.2 ?_
  rintro f ⟨a, H, n, π, φ, hH, hπ, hc, hf, h0⟩
  refine Submodule.subset_span ⟨a - b, H, n, π, φ, hH, hπ, hc, fun x => ?_, fun x hx => h0 _ ?_⟩
  · rw [← hf]
    exact congrArg f ((add_right_comm _ _ _).trans (congrArg (· + (x : G)) (sub_add_cancel a b)))
  · rwa [← sub_sub_eq_add_sub]

/-- The functions `f(x)g(y)` on a product of two groups are Schwartz–Bruhat functions. -/
theorem mul_mem_schwartzBruhat_prod {f : G → ℂ} {g : G' → ℂ} (hf : f ∈ schwartzBruhat G)
    (hg : g ∈ schwartzBruhat G') :
    (fun x : G × G' => f x.1 * g x.2) ∈ schwartzBruhat (G × G') := by
  suffices h : (schwartzBruhat G).map (LinearMap.funLeft ℂ ℂ Prod.fst) *
      (schwartzBruhat G').map (LinearMap.funLeft ℂ ℂ Prod.snd) ≤ schwartzBruhat (G × G') from
    h (Submodule.mul_mem_mul (Submodule.mem_map_of_mem hf) (Submodule.mem_map_of_mem hg))
  rw [schwartzBruhat, schwartzBruhat, Submodule.map_span, Submodule.map_span,
    Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨f, ⟨a, H, n, π, φ, hH, hπ, hc, hf, h0⟩, rfl⟩, _,
    ⟨g, ⟨b, K, m, ρ, ψ, hK, hρ, hc', hg, h0'⟩, rfl⟩, rfl⟩
  obtain ⟨χ, hχ⟩ := SchwartzMap.exists_eq_mul_comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (ContinuousLinearMap.snd ℝ _ _) Function.injective_id φ ψ
  let t : H.prod K ≃ₜ H × K := Homeomorph.Set.prod (H : Set G) (K : Set G')
  let σ : H.prod K →+ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    (π.prodMap ρ).comp (AddSubgroup.prodEquiv H K).toAddMonoidHom
  refine mem_schwartzBruhat_of_isOpenQuotientMap (a, b) (hH.prod hK) (π := σ)
    ((hπ.prodMap hρ).comp t.isOpenQuotientMap) ?_ χ (fun x => ?_) fun x hx => ?_
  · have h : (σ.ker : Set (H.prod K)) = t ⁻¹' ((π.ker : Set H) ×ˢ (ρ.ker : Set K)) :=
      Set.ext fun x => Prod.ext_iff
    rw [h, t.isCompact_preimage]
    exact hc.prod hc'
  · rw [hχ]
    exact congrArg₂ (· * ·) (hf (t x).1) (hg (t x).2)
  · by_cases h : x.1 - a ∈ H
    · exact mul_eq_zero_of_right _ (h0' _ fun h' => hx ⟨h, h'⟩)
    · exact mul_eq_zero_of_left (h0 _ h) _

/-- A continuous homomorphism to a real vector space vanishes where a continuous homomorphism with
compact kernel does. -/
theorem eq_zero_of_isCompact_ker {V W : Type*} [AddGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {π : G →+ V} (hc : IsCompact (π.ker : Set G)) {ρ : G →+ W} (hρ : Continuous ρ) {x : G}
    (hx : π x = 0) : ρ x = 0 := by
  by_contra h
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 (hc.image hρ).isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt (r / ‖ρ x‖)
  have hkx := hr _ ⟨k • x, π.ker.nsmul_mem hx k, rfl⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast,
    ← le_div_iff₀ (norm_pos_iff.2 h)] at hkx
  exact hk.not_ge hkx

/-- The restriction to an open subgroup of an open continuous homomorphism onto a real vector space
with compact kernel is one too. -/
theorem isOpenQuotientMap_comp_inclusion [IsTopologicalAddGroup G] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {H L : AddSubgroup G} (hLH : L ≤ H)
    (hL : IsOpen (L : Set G)) {π : H →+ V} (hπ : IsOpenQuotientMap π)
    (hc : IsCompact (π.ker : Set H)) :
    IsOpenQuotientMap (π.comp (AddSubgroup.inclusion hLH)) ∧
      IsCompact ((π.comp (AddSubgroup.inclusion hLH)).ker : Set L) := by
  have hcl : IsClosed (L : Set G) := OpenAddSubgroup.isClosed ⟨L, hL⟩
  let ρ : L →+ V := π.comp (AddSubgroup.inclusion hLH)
  have hρ : IsOpenMap ρ := hπ.isOpenMap.comp (Topology.IsOpenEmbedding.inclusion hLH
    (hL.preimage continuous_subtype_val)).isOpenMap
  have hr : IsOpen (ρ.range : Set V) := hρ.isOpen_range
  refine ⟨⟨fun y => ?_, hπ.continuous.comp (continuous_inclusion hLH), hρ⟩, ?_⟩
  · exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨OpenAddSubgroup.isClosed ⟨_, hr⟩, hr⟩
      (ZeroMemClass.coe_nonempty ρ.range)) y
  · exact (Topology.IsClosedEmbedding.inclusion hLH
      (hcl.preimage continuous_subtype_val)).isCompact_preimage hc

/-- **Products of Schwartz–Bruhat functions are Schwartz–Bruhat functions.** -/
theorem mul_mem_schwartzBruhat [IsTopologicalAddGroup G] {f g : G → ℂ} (hf : f ∈ schwartzBruhat G)
    (hg : g ∈ schwartzBruhat G) : f * g ∈ schwartzBruhat G := by
  suffices h : schwartzBruhat G * schwartzBruhat G ≤ schwartzBruhat G from
    h (Submodule.mul_mem_mul hf hg)
  rw [schwartzBruhat, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨f, ⟨a, H, n, π, φ, hH, hπ, hc, hf, h0⟩, g, ⟨b, K, m, ρ, ψ, hK, hρ, hc', hg, h0'⟩, rfl⟩
  by_cases hab : ∃ c, c - a ∈ H ∧ c - b ∈ K
  · obtain ⟨c, ha, hb⟩ := hab
    obtain ⟨hπ', hcπ⟩ := isOpenQuotientMap_comp_inclusion inf_le_left (hH.inter hK) hπ hc
    obtain ⟨hρ', -⟩ := isOpenQuotientMap_comp_inclusion inf_le_right (hH.inter hK) hρ hc'
    generalize hπ₁ : π.comp (AddSubgroup.inclusion (inf_le_left : H ⊓ K ≤ H)) = π' at *
    generalize hρ₁ : ρ.comp (AddSubgroup.inclusion (inf_le_right : H ⊓ K ≤ K)) = ρ' at *
    -- one of the two maps to a real vector space is a linear function of the other
    let T₀ := AddMonoidHom.liftOfSurjective π' hπ'.surjective
      ⟨ρ', fun x hx => eq_zero_of_isCompact_ker hcπ hρ'.continuous hx⟩
    have hT₀ (x) : T₀ (π' x) = ρ' x := AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
    let T := T₀.toRealLinearMap (hπ'.isQuotientMap.continuous_iff.2 <| by
      rw [show T₀ ∘ π' = ρ' from funext hT₀]
      exact hρ'.continuous)
    obtain ⟨χ, hχ⟩ := SchwartzMap.exists_eq_mul_comp (ContinuousLinearMap.id ℝ _) T
      (fun x y h => congrArg Prod.fst h) (SchwartzMap.compSubConstCLM ℂ (-π ⟨_, ha⟩) φ)
      (SchwartzMap.compSubConstCLM ℂ (-ρ ⟨_, hb⟩) ψ)
    refine Submodule.subset_span ⟨c, H ⊓ K, n, π', χ, hH.inter hK, hπ', hcπ, fun x => ?_,
      fun x hx => ?_⟩
    · have h1 := hf (⟨c - a, ha⟩ + ⟨x, x.2.1⟩)
      have h2 := hg (⟨c - b, hb⟩ + ⟨x, x.2.2⟩)
      rw [map_add, AddSubgroup.coe_add, ← add_assoc, add_sub_cancel] at h1 h2
      rw [add_comm (π _)] at h1
      rw [add_comm (ρ _)] at h2
      rw [hχ, SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
        sub_neg_eq_add]
      refine (congrArg₂ (· * ·) h1 h2).trans (congrArg₂ (fun y z => φ (y + _) * ψ (z + _)) ?_ ?_)
      · exact DFunLike.congr_fun hπ₁ x
      · exact (DFunLike.congr_fun hρ₁ x).trans (hT₀ x).symm
    · by_cases h : x - a ∈ H
      · refine mul_eq_zero_of_right _ (h0' _ fun h' => hx ⟨?_, ?_⟩)
        · simpa using H.sub_mem h ha
        · simpa using K.sub_mem h' hb
      · exact mul_eq_zero_of_left (h0 _ h) _
  · have h : f * g = 0 := funext fun x => by
      by_cases h : x - a ∈ H
      · exact mul_eq_zero_of_right _ (h0' _ fun h' => hab ⟨x, h, h'⟩)
      · exact mul_eq_zero_of_left (h0 _ h) _
    change f * g ∈ schwartzBruhat G
    rw [h]
    exact zero_mem _

/-- Schwartz–Bruhat functions separate the points of a real vector space. -/
theorem exists_mem_schwartzBruhat_of_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {x y : V} (h : x ≠ y) : ∃ f ∈ schwartzBruhat V, f x = 1 ∧ f y = 0 := by
  obtain ⟨f, hf, hc, hs, -, hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (isOpen_ne.mem_nhds h)
  refine ⟨fun z => f z, mem_schwartzBruhat_iff_exists_schwartzMap.2 ⟨HasCompactSupport.toSchwartzMap
    (hc.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hs), rfl⟩, ?_, ?_⟩
  · simp only [hx, Complex.ofReal_one]
  · simp only [image_eq_zero_of_notMem_tsupport fun hy => hf hy rfl, Complex.ofReal_zero]

/-- Schwartz–Bruhat functions separate the points of a totally disconnected locally compact
group. -/
theorem exists_mem_schwartzBruhat_of_totallyDisconnected [IsTopologicalAddGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {x y : G} (h : x ≠ y) :
    ∃ f ∈ schwartzBruhat G, f x = 1 ∧ f y = 0 := by
  obtain ⟨V, hV, hc, hN⟩ := exists_isCompact_isOpen_addSubgroup (isOpen_ne.mem_nhds
    (sub_ne_zero.2 h.symm).symm)
  refine ⟨_, indicator_mem_schwartzBruhat hV hc x 1, Set.indicator_of_mem ?_ _,
    Set.indicator_of_notMem (s := {z | z - x ∈ V}) (fun hy => hN hy rfl) _⟩
  rw [Set.mem_ofPred_eq, sub_self]
  exact V.zero_mem

end ComplementaryLemmas

end
