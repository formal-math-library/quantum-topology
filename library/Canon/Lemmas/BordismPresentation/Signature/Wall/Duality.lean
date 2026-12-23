/-
Duality on a half of a glued manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Value
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Duality on a half of a glued manifold

Let `z` be a fundamental cycle of an oriented manifold and let `φ` be a real cocycle whose cup
products with the rational cocycles with compact support in an open set `U` of interior points
all have value zero on `z`.  By Poincaré duality of `U` the cocycle vanishes on the cycles of `U`,
hence on those of every set which can be moved inside itself into `U`, and is there a coboundary.

## Main results

* `BordismPresentation.SignatureLayer.linearCombination_eq_zero_of_forall_cup_eq_zero`.
* `BordismPresentation.SignatureLayer.exists_isVanishingOn_sub_of_forall_cup_eq_zero`.
-/

open Set Module AlgebraicTopology TopologicalSpace Topology
open scoped Manifold

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- Real cochains composed with a `ℚ`-linear function give rational cup products with the
function applied to the real ones. -/
theorem cup_comp_linearMap {X : Type} [TopologicalSpace X] {p q n : ℕ} (f : ℝ →ₗ[ℚ] ℚ)
    (φ : singularCochain X ℝ p) (χ : singularCochain X ℚ q) :
    cochainCupAux (LinearMap.mul ℚ ℚ) p q n (f.toAddMonoidHom ∘ φ : singularCochain X ℚ p) χ =
      (f.toAddMonoidHom ∘ cochainCupAux (LinearMap.mul ℝ ℝ) p q n φ (realCochain χ) :
        singularCochain X ℚ n) := by
  funext σ
  simp only [cochainCupAux_apply, Function.comp_apply, LinearMap.mul_apply',
    LinearMap.toAddMonoidHom_coe, realCochain]
  rw [show ∀ (x : ℝ) (r : ℚ), f (x * ((Rat.castHom ℝ).toAddMonoidHom r)) = f x * r from
    fun x r => by
      rw [show x * ((Rat.castHom ℝ).toAddMonoidHom r) = r • x from
        (Rat.smul_def r x).symm ▸ mul_comm x _, map_smul, smul_eq_mul, mul_comm]]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {j q n : ℕ} {z : singularChain M n}

/-- **A cocycle orthogonal to the classes supported in an open set vanishes on its cycles.** -/
theorem linearCombination_eq_zero_of_forall_cup_eq_zero (hz : Manifold.IsFundamentalCycle o z)
    (hn : n ≠ 0) (hjq : j + (q + 1) = n) (U : Opens M) (hU : ∀ x ∈ U, I.IsInteriorPoint x)
    {φ : singularCochain M ℝ j} (hφ : singularCoboundary ℝ M ℝ j φ = 0)
    (h : ∀ χ ∈ compactSupportCocycles (U : Set M) (q + 1), Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) j (q + 1) n φ (realCochain χ)) z = 0)
    {c : singularChain M j} (hc : c ∈ singularChainsIn M (U : Set M) j)
    (hdc : singularChainBoundary M j c = 0) : Finsupp.linearCombination ℤ φ c = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := U.2.isOpenEmbedding_subtypeVal
  have hιU : range ι = (U : Set M) := Subtype.range_val
  let O : singularChain U n → U → Prop := fun c x =>
    Manifold.IsLocalCycleAt (o.restrictOpens U) c x
  have hO : IsOrientation O := Manifold.isOrientation_isLocalCycleAt _ hz.1 hn fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hU x x.2)
  set ψ : singularCochain U ℚ j :=
    f.toAddMonoidHom ∘ singularCochainMap ℝ ℝ j ι φ with hψdef
  have hψ : ψ ∈ cocyclesOn (univ : Set U) j := by
    rw [cocyclesOn_univ]
    refine mem_singularCocycles_iff.2 ?_
    rw [hψdef, singularCoboundary_comp_addMonoidHom_ringChange ℝ ℚ,
      ← singularCochainMap_singularCoboundary, hφ, map_zero]
    funext τ
    simp
  have hkey : ψ ∈ coboundariesOn (univ : Set U) j := by
    refine (Oriented.isPoincareDualityOn_univ hO hn).mem_coboundariesOn hψ fun q' hq' χ hχ => ?_
    obtain rfl : q' = q + 1 := by omega
    -- extend the test cocycle by zero
    obtain ⟨K, hK, -, hχK⟩ := hχ.1
    have hK' : IsCompact (ι '' K) := hK.image ι.continuous
    have hpre : ι ⁻¹' (ι '' K)ᶜ = Kᶜ := by rw [preimage_compl, preimage_image_eq _ hι.injective]
    have hmem : χ ∈ relativeCocycles ℚ U ℚ (ι ⁻¹' (ι '' K)ᶜ) (q + 1) := by
      rw [hpre]
      exact ⟨mem_relativeCochains_iff_isVanishingOn.2 hχK, hχ.2⟩
    have hUV : interior (range ι) ∪ interior (ι '' K)ᶜ = univ := by
      rw [hι.isOpen_range.interior_eq, hK'.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
      exact fun x => (em (x ∈ ι '' K)).imp (fun hx => image_subset_range _ _ hx) id
    obtain ⟨w, hw⟩ := (relativeCohomology.bijective_map_excision ℚ ℚ ι hι.isEmbedding
      (ι '' K)ᶜ hUV (q + 1) (mapsTo_preimage ι _)).2 (Submodule.Quotient.mk ⟨χ, hmem⟩)
    obtain ⟨⟨χ', hχ'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hw
    obtain ⟨η, hη, hηd⟩ := mem_relativeCoboundaries_succ_iff.1 hw
    rw [hpre] at hη
    have hχ'K : IsVanishingOn χ' (ι '' K)ᶜ := mem_relativeCochains_iff_isVanishingOn.1 hχ'.1
    have hcs : singularCochainMap ℚ ℚ (q + 1) ι χ' - χ ∈
        compactSupportCoboundaries (univ : Set U) (q + 1) :=
      mem_compactSupportCoboundaries_succ.2
        ⟨η, ⟨K, hK, subset_univ _, mem_relativeCochains_iff_isVanishingOn.1 hη⟩, hηd⟩
    have hι' : singularCochainMap ℚ ℚ (q + 1) ι χ' ∈
      compactSupportCocycles (univ : Set U) (q + 1) :=
      singularCochainMap_mem_compactSupportCocycles_of_subset hι
        ⟨⟨ι '' K, hK', image_subset_range _ _, hχ'K⟩, hχ'.2⟩
    have h0 := Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ
      (q := q + 1) hjq hψ hcs
    have h1 := Oriented.cupPairing_add_right hO isOpen_univ hjq hψ
      (φ := singularCochainMap ℚ ℚ (q + 1) ι χ' - χ) (φ' := χ)
      (Submodule.sub_mem _ hι' hχ) hχ
    rw [sub_add_cancel, h0, zero_add] at h1
    rw [← h1]
    obtain ⟨zK, hzK⟩ := exists_isOrientedFundamentalChain hO hK
    rw [Oriented.cupPairing_eq hO isOpen_univ hjq hψ hι'.2 hK (subset_univ _)
      (hpre ▸ IsVanishingOn.singularCochainMap ℚ ι hχ'K)
      ((mem_singularChainsIn_iff zK).2 fun _ _ _ => mem_univ _) hzK, hψdef, cup_comp_linearMap,
      linearCombination_comp_addMonoidHom]
    have hreal : realCochain (singularCochainMap ℚ ℚ (q + 1) ι χ') =
        singularCochainMap ℝ ℝ (q + 1) ι (realCochain χ') := rfl
    rw [hreal, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq (R := ℝ)]
    have hχ'd : singularCoboundary ℝ M ℝ (q + 1) (realCochain χ') = 0 := by
      rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
        (show singularCoboundary ℚ M ℚ (q + 1) χ' = 0 from hχ'.2)]
      funext τ
      simp
    subst hjq
    have hKi : ∀ x ∈ ι '' K, I.IsInteriorPoint x := fun x ⟨y, _, hy⟩ => hy ▸ hU y y.2
    have hΦ : singularCoboundary ℝ M ℝ (j + (q + 1))
        (cochainCupAux (LinearMap.mul ℝ ℝ) j (q + 1) (j + (q + 1)) φ (realCochain χ')) = 0 :=
      mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ)
        (mem_singularCocycles_iff.2 hφ) (mem_singularCocycles_iff.2 hχ'd))
    rw [linearCombination_eq_of_forall_isLocalCycleAt (o := o) hz.1 hK' hKi (z' := z) ?_
      (singularChainsIn_mono (fun x hx hxK => disjoint_left.1 I.disjoint_interior_boundary
        (hKi x hxK) hx) _ hz.2.1) ?_ (fun x hx => hz.2.2 x (hKi x hx)) hΦ
      (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℝ ℝ) j _ φ fun σ hσ => by
        simp [realCochain, hχ'K σ hσ]),
      h χ' ⟨⟨ι '' K, hK', (image_subset_range _ _).trans hιU.le, hχ'K⟩, hχ'.2⟩]
    · simp
    · rw [singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn _ ι (S := Kᶜ) (T := (ι '' K)ᶜ)
        (fun y hy hy' => hy ?_) hzK.1
      rwa [← hι.injective.mem_set_image]
    · rintro _ ⟨y, hy, rfl⟩
      exact Manifold.IsLocalCycleAt.push hz.1 ι
        (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hU y y.2)) (hU y y.2)
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero y)
        (o.restrictOpens_preserves U y) (fun x hx => Subtype.ext hx) (hzK.2 y hy)
  obtain ⟨c', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hι.isEmbedding
    (c := c) (by rwa [hιU])
  have hdc' : singularChainBoundary U j c' = 0 := by
    refine singularChainPush_injective _ (f := ι) hι.injective ?_
    rw [← singularChainBoundary_singularChainPush, hdc, map_zero]
  have h2 := linearCombination_eq_zero_of_mem_coboundariesOn hkey
    ((mem_singularChainsIn_iff c').2 fun _ _ _ => mem_univ _) hdc'
  rw [hψdef, linearCombination_comp_addMonoidHom,
    linearCombination_singularCochainMap_eq (R := ℝ)] at h2
  exact h2

/-- A real cochain which vanishes on the cycles of a subset is a coboundary there. -/
theorem exists_isVanishingOn_sub_coboundary {X : Type} [TopologicalSpace X] {A : Set X} {m : ℕ}
    {φ : singularCochain X ℝ (m + 1)}
    (h : ∀ c ∈ singularChainsIn X A (m + 1), singularChainBoundary X (m + 1) c = 0 →
      Finsupp.linearCombination ℤ φ c = 0) :
    ∃ β : singularCochain X ℝ m, IsVanishingOn (φ - singularCoboundary ℝ X ℝ m β) A := by
  let v := subsetInclusion A
  obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) (Module.Baer.of_divisible ℝ)
    (S := (∅ : Set A)) (φ := singularCochainMap ℝ ℝ (m + 1) v φ) fun c hc => by
      rw [linearCombination_singularCochainMap_eq]
      refine h _ ⟨c, rfl⟩ ?_
      have h0 : singularChainBoundary A (m + 1) c = 0 := by
        rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        exact fun σ hσ => (mem_singularChainsIn_iff _).1 (mem_relativeCycles.1 hc) σ hσ
          (stdSimplex.vertex 0)
      rw [singularChainBoundary_singularChainPush, h0, map_zero]
  refine ⟨singularCochainExtend ℝ ℝ m v χ, (singularCochainMap_restrict_eq_zero_iff ℝ).1 ?_⟩
  show singularCochainMap ℝ ℝ (m + 1) v _ = 0
  rw [map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_singularCochainExtend (R := ℝ) m v Subtype.val_injective, hχ, sub_self]

/-- **A cocycle orthogonal to the classes supported in `U` is a coboundary on every set which
can be moved inside itself into `U`.** -/
theorem exists_isVanishingOn_sub_of_forall_cup_eq_zero (hz : Manifold.IsFundamentalCycle o z)
    (hn : n ≠ 0) {m : ℕ} (hjq : m + 1 + (q + 1) = n) (U : Opens M)
    (hU : ∀ x ∈ U, I.IsInteriorPoint x) {φ : singularCochain M ℝ (m + 1)}
    (hφ : singularCoboundary ℝ M ℝ (m + 1) φ = 0)
    (h : ∀ χ ∈ compactSupportCocycles (U : Set M) (q + 1), Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) (m + 1) (q + 1) n φ (realCochain χ)) z = 0)
    {A : Set M} (G : C(unitInterval × A, A)) (h0 : ∀ x, G (0, x) = x)
    (h1 : ∀ x, (G (1, x) : M) ∈ U) :
    ∃ β : singularCochain M ℝ m, IsVanishingOn (φ - singularCoboundary ℝ M ℝ m β) A := by
  refine exists_isVanishingOn_sub_coboundary fun c hc hdc => ?_
  obtain ⟨c', rfl⟩ := hc
  let v := subsetInclusion A
  change singularChainBoundary M (m + 1) (singularChainPush (m + 1) v c') = 0 at hdc
  show Finsupp.linearCombination ℤ φ (singularChainPush (m + 1) v c') = 0
  have hdc' : singularChainBoundary A (m + 1) c' = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hdc, map_zero]
  let F : C(unitInterval × A, M) := v.comp G
  have e0 : homotopySlice F 0 = v := ContinuousMap.ext fun x => congrArg Subtype.val (h0 x)
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator F (m + 1) c'
  rw [hr0 hdc', sub_zero, e0] at hr
  have h2 := congrArg (Finsupp.linearCombination ℤ φ) hr
  rw [Manifold.IntersectionForm.linearCombination_singularChainBoundary_real, hφ,
    Finsupp.linearCombination_zero, LinearMap.zero_apply, map_sub,
    linearCombination_eq_zero_of_forall_cup_eq_zero hz hn hjq U hU hφ h
      (singularChainPush_mem_singularChainsIn_of_forall _ _ h1 c')
      (by rw [singularChainBoundary_singularChainPush, hdc', map_zero]), zero_sub] at h2
  exact neg_eq_zero.1 h2.symm

end BordismPresentation.SignatureLayer
