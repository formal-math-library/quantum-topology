/-
The Mayer–Vietoris step of Poincaré duality on an oriented manifold.
-/
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.Duality.Oriented.ConnectingSquare
import Canon.Lemmas.LinearAlgebra.FunctionalRelation

/-!
# The Mayer–Vietoris step of Poincaré duality on an oriented manifold

Let `M` be a Hausdorff manifold with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`).  Poincaré duality on an open subset `W` of `M` is taken in
the pairing form `AlgebraicTopology.Oriented.IsPoincareDualityOn O W`.  It passes from two open
sets `U`, `V` and their intersection to their union
(`AlgebraicTopology.Oriented.IsPoincareDualityOn.union`), by the comparison of the Mayer–Vietoris
sequence of the cohomology with the dual of the Mayer–Vietoris sequence of the cohomology with
compact support, written as two chases on representatives:

* injectivity on `U ∪ V` uses injectivity on `U` and `V`, the connecting square
  (`AlgebraicTopology.Oriented.cupPairing_sub_eq`), surjectivity on `U` and `V` and injectivity
  on `U ∩ V`, all one degree lower;
* surjectivity on `U ∪ V` uses surjectivity on `U` and `V`, injectivity on `U ∩ V`, the
  connecting square and surjectivity on `U ∩ V` one degree lower (in degree `0`: the vanishing of
  the cohomology with compact support of `U ∩ V` above the dimension).

The statements on cochains which do not involve the orientation are those of
`Canon.Lemmas.Duality.MayerVietorisDuality`.

## Main results

* `AlgebraicTopology.Oriented.IsPoincareDualityOn.union`: the Mayer–Vietoris step.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}
  {U V : Set M}

/-- **Injectivity of the duality map passes to unions.**  If Poincaré duality in pairing form
holds on the open sets `U`, `V` and `U ∩ V`, then a cocycle on `U ∪ V` whose cup pairing with
every cocycle with compact support in `U ∪ V` vanishes is a coboundary on `U ∪ V`. -/
theorem IsPoincareDualityOn.mem_coboundariesOn_union (hO : IsOrientation O) (hU : IsOpen U)
    (hV : IsOpen V) (dU : IsPoincareDualityOn O U) (dV : IsPoincareDualityOn O V)
    (dI : IsPoincareDualityOn O (U ∩ V)) {j : ℕ} {Ψ : singularCochain M ℚ j}
    (hΨ : Ψ ∈ cocyclesOn (U ∪ V) j)
    (hP : ∀ q, j + q = n → ∀ φ ∈ compactSupportCocycles (U ∪ V) q,
      cupPairing O (U ∪ V) Ψ φ = 0) : Ψ ∈ coboundariesOn (U ∪ V) j := by
  have hΨU : Ψ ∈ coboundariesOn U j :=
    dU.mem_coboundariesOn (cocyclesOn_anti Set.subset_union_left j hΨ) fun q hq φ hφ => by
      rw [cupPairing_eq_of_subset hO hq hU (hU.union hV) Set.subset_union_left hΨ hφ]
      exact hP q hq φ (compactSupportCocycles_mono Set.subset_union_left q hφ)
  have hΨV : Ψ ∈ coboundariesOn V j :=
    dV.mem_coboundariesOn (cocyclesOn_anti Set.subset_union_right j hΨ) fun q hq φ hφ => by
      rw [cupPairing_eq_of_subset hO hq hV (hU.union hV) Set.subset_union_right hΨ hφ]
      exact hP q hq φ (compactSupportCocycles_mono Set.subset_union_right q hφ)
  cases j with
  | zero =>
    exact mem_coboundariesOn_zero.2 (isVanishingOn_union_of_isVanishingOn_zero (R := ℚ) hU hV Ψ
      (mem_coboundariesOn_zero.1 hΨU) (mem_coboundariesOn_zero.1 hΨV) (mem_cocyclesOn.1 hΨ))
  | succ i =>
    obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1 hΨU
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hΨV
    have hθ : α - β ∈ cocyclesOn (U ∩ V) i := sub_mem_cocyclesOn_inter hα hβ
    -- it suffices to correct `α` and `β` by cocycles on `U` and on `V`
    suffices h : ∃ α' ∈ cocyclesOn U i, ∃ β' ∈ cocyclesOn V i,
        (α - β) - (α' - β') ∈ coboundariesOn (U ∩ V) i by
      obtain ⟨α', hα', β', hβ', h⟩ := h
      refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn hU hV hΨ (α := α - α')
        (β := β - β') ?_ ?_ (by rwa [sub_sub_sub_comm])
      · have h1 := hα.add (mem_cocyclesOn.1 hα')
        rwa [sub_add, ← map_sub] at h1
      · have h1 := hβ.add (mem_cocyclesOn.1 hβ')
        rwa [sub_add, ← map_sub] at h1
    by_cases hin : i ≤ n
    · obtain ⟨q', hq'⟩ : ∃ q', i + q' = n := ⟨n - i, by omega⟩
      obtain ⟨F₀, hF₀⟩ := exists_linearMap_eq_cupPairing (q := q') hO (hU.inter hV) hq' hθ
      -- the pairing with `α - β` kills the image of the connecting map
      have hZ : ∀ χ ∈ compactSupportCocycles (U ∩ V) q',
          χ ∈ compactSupportCoboundaries U q' ⊓ compactSupportCoboundaries V q' → F₀ χ = 0 := by
        intro χ hχ hχUV
        cases q' with
        | zero => rw [mem_compactSupportCoboundaries_zero.1 hχUV.1, map_zero]
        | succ q =>
          obtain ⟨μ, hμ, hμχ⟩ := mem_compactSupportCoboundaries_succ.1 hχUV.1
          obtain ⟨ν, hν, hνχ⟩ := mem_compactSupportCoboundaries_succ.1 hχUV.2
          have hsq := cupPairing_sub_eq hO hU hV (show i + 1 + q = n by omega) hΨ hα hβ hμ hν
            (hμχ.trans hνχ.symm) (by rw [hμχ]; exact hχ.1)
          have hμν : μ - ν ∈ compactSupportCocycles (U ∪ V) q :=
            mem_compactSupportCocycles.2 ⟨Submodule.sub_mem _
              (compactSupportCochains_mono Set.subset_union_left q hμ)
              (compactSupportCochains_mono Set.subset_union_right q hν),
              by rw [map_sub, hμχ, hνχ, sub_self]⟩
          rw [hP q (by omega) (μ - ν) hμν, hμχ] at hsq
          rw [hF₀ χ hχ]
          rcases neg_one_pow_eq_or ℤ (i + 1) with h | h
          · rw [h, one_smul] at hsq
            exact hsq.symm
          · rw [h, neg_smul, one_smul, eq_comm, neg_eq_zero] at hsq
            exact hsq
      obtain ⟨F, hFY, hFX⟩ := Submodule.exists_linearMap_eqOn_of_inf
        (compactSupportCocycles (U ∩ V) q')
        (compactSupportCoboundaries U q' ⊓ compactSupportCoboundaries V q') F₀ hZ
      obtain ⟨lU, hlU, hlUV⟩ := Submodule.exists_linearMap_eqOn_of_inf
        (compactSupportCoboundaries V q') (compactSupportCoboundaries U q') F
        fun x hxV hxU => hFY x ⟨hxU, hxV⟩
      obtain ⟨α', hα', hPα'⟩ := dU.exists_cupPairing_eq hq' lU fun x hx => hlU x hx
      obtain ⟨β', hβ', hPβ'⟩ := dV.exists_cupPairing_eq hq' (lU - F) fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, hlUV x hx, sub_self]
      have hα'I : α' ∈ cocyclesOn (U ∩ V) i := cocyclesOn_anti Set.inter_subset_left i hα'
      have hβ'I : β' ∈ cocyclesOn (U ∩ V) i := cocyclesOn_anti Set.inter_subset_right i hβ'
      refine ⟨α', hα', β', hβ', dI.mem_coboundariesOn
        (Submodule.sub_mem _ hθ (Submodule.sub_mem _ hα'I hβ'I)) fun q'' hq'' χ hχ => ?_⟩
      obtain rfl : q'' = q' := by omega
      rw [cupPairing_sub_left hO (hU.inter hV) hq' hθ (Submodule.sub_mem _ hα'I hβ'I) hχ,
        cupPairing_sub_left hO (hU.inter hV) hq' hα'I hβ'I hχ, ← hF₀ χ hχ,
        cupPairing_eq_of_subset hO hq' (hU.inter hV) hU Set.inter_subset_left hα' hχ,
        cupPairing_eq_of_subset hO hq' (hU.inter hV) hV Set.inter_subset_right hβ' hχ,
        hPα' χ (compactSupportCocycles_mono Set.inter_subset_left q'' hχ),
        hPβ' χ (compactSupportCocycles_mono Set.inter_subset_right q'' hχ), LinearMap.sub_apply,
        hFX χ hχ]
      ring
    · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by
        rw [sub_zero, sub_zero]
        exact dI.mem_coboundariesOn hθ fun q hq => by omega⟩

/-- **Surjectivity of the duality map passes to unions.**  If Poincaré duality in pairing form
holds on the open sets `U`, `V` and `U ∩ V`, then every linear functional on the `q`-cochains
which vanishes on the coboundaries of the cochains with compact support in `U ∪ V` is, on the
cocycles with compact support in `U ∪ V`, the cup pairing with a cocycle on `U ∪ V` of the
complementary degree. -/
theorem IsPoincareDualityOn.exists_cupPairing_eq_union (hO : IsOrientation O)
    (hU : IsOpen U) (hV : IsOpen V) (dU : IsPoincareDualityOn O U)
    (dV : IsPoincareDualityOn O V) (dI : IsPoincareDualityOn O (U ∩ V)) {j q : ℕ}
    (hjq : j + q = n) (l : singularCochain M ℚ q →ₗ[ℚ] ℚ)
    (hl : compactSupportCoboundaries (U ∪ V) q ≤ LinearMap.ker l) :
    ∃ Ψ ∈ cocyclesOn (U ∪ V) j, ∀ φ ∈ compactSupportCocycles (U ∪ V) q,
      cupPairing O (U ∪ V) Ψ φ = l φ := by
  obtain ⟨ψU, hψU, hPU⟩ := dU.exists_cupPairing_eq hjq l
    ((compactSupportCoboundaries_mono Set.subset_union_left q).trans hl)
  obtain ⟨ψV, hψV, hPV⟩ := dV.exists_cupPairing_eq hjq l
    ((compactSupportCoboundaries_mono Set.subset_union_right q).trans hl)
  have hψUI : ψU ∈ cocyclesOn (U ∩ V) j := cocyclesOn_anti Set.inter_subset_left j hψU
  have hψVI : ψV ∈ cocyclesOn (U ∩ V) j := cocyclesOn_anti Set.inter_subset_right j hψV
  -- the two cocycles agree on the intersection up to a coboundary
  have hI : ψU - ψV ∈ coboundariesOn (U ∩ V) j :=
    dI.mem_coboundariesOn (Submodule.sub_mem _ hψUI hψVI) fun q' hq' φ hφ => by
      obtain rfl : q' = q := by omega
      rw [cupPairing_sub_left hO (hU.inter hV) hjq hψUI hψVI hφ,
        cupPairing_eq_of_subset hO hjq (hU.inter hV) hU Set.inter_subset_left hψU hφ,
        cupPairing_eq_of_subset hO hjq (hU.inter hV) hV Set.inter_subset_right hψV hφ,
        hPU φ (compactSupportCocycles_mono Set.inter_subset_left q' hφ),
        hPV φ (compactSupportCocycles_mono Set.inter_subset_right q' hφ), sub_self]
  obtain ⟨Ψ₁, hΨ₁, hΨ₁U, hΨ₁V⟩ :=
    exists_mem_cocyclesOn_union_of_sub_mem_coboundariesOn hU hV hψU hψV hI
  -- the glued cocycle has the right pairing with the cocycles supported in `U` or in `V`
  have h1U : ∀ φ ∈ compactSupportCocycles U q, cupPairing O (U ∪ V) Ψ₁ φ = l φ := by
    intro φ hφ
    have h := cupPairing_sub_left hO hU hjq (cocyclesOn_anti Set.subset_union_left j hΨ₁) hψU hφ
    rw [cupPairing_eq_zero_of_mem_coboundariesOn hO hU hjq hΨ₁U hφ, eq_comm, sub_eq_zero,
      cupPairing_eq_of_subset hO hjq hU (hU.union hV) Set.subset_union_left hΨ₁ hφ,
      hPU φ hφ] at h
    exact h
  have h1V : ∀ φ ∈ compactSupportCocycles V q, cupPairing O (U ∪ V) Ψ₁ φ = l φ := by
    intro φ hφ
    have h := cupPairing_sub_left hO hV hjq (cocyclesOn_anti Set.subset_union_right j hΨ₁) hψV hφ
    rw [cupPairing_eq_zero_of_mem_coboundariesOn hO hV hjq hΨ₁V hφ, eq_comm, sub_eq_zero,
      cupPairing_eq_of_subset hO hjq hV (hU.union hV) Set.subset_union_right hΨ₁ hφ,
      hPV φ hφ] at h
    exact h
  obtain ⟨F₁, hF₁⟩ := exists_linearMap_eq_cupPairing (q := q) hO (hU.union hV) hjq hΨ₁
  -- the defect `l - F₁` vanishes on the cocycles supported in `U` or in `V`
  have hkey : ∀ μ ∈ compactSupportCochains U q, ∀ ν ∈ compactSupportCochains V q,
      singularCoboundary ℚ M ℚ q μ = singularCoboundary ℚ M ℚ q ν →
      singularCoboundary ℚ M ℚ q μ ∈ compactSupportCoboundaries (U ∩ V) (q + 1) →
        (l - F₁) (μ - ν) = 0 := by
    intro μ hμ ν hν hμν hB
    obtain ⟨zU, hzU, zV, hzV, hz⟩ := exists_compactSupportCocycles_add_of_coboundary_mem hμ
      (Submodule.neg_mem _ hν) (by rw [map_add, map_neg, hμν, add_neg_cancel]) hB
    rw [show μ - ν = zU + zV by rw [hz, sub_eq_add_neg], map_add, LinearMap.sub_apply,
      LinearMap.sub_apply,
      hF₁ zU (compactSupportCocycles_mono Set.subset_union_left q hzU),
      hF₁ zV (compactSupportCocycles_mono Set.subset_union_right q hzV), h1U zU hzU, h1V zV hzV,
      sub_self, sub_self, add_zero]
  -- a cocycle with compact support in `U ∪ V` is a difference `μ - ν` as above
  have hsplit : ∀ φ ∈ compactSupportCocycles (U ∪ V) q,
      ∃ μ ∈ compactSupportCochains U q, ∃ ν ∈ compactSupportCochains V q, μ - ν = φ ∧
        singularCoboundary ℚ M ℚ q μ = singularCoboundary ℚ M ℚ q ν ∧
        singularCoboundary ℚ M ℚ q μ ∈ compactSupportCochains (U ∩ V) (q + 1) := by
    intro φ hφ
    obtain ⟨φU, hφU, φV, hφV, rfl, hδ⟩ :=
      exists_add_coboundary_mem_compactSupportCochains_inter hU hV hφ
    refine ⟨φU, hφU, -φV, Submodule.neg_mem _ hφV, sub_neg_eq_add _ _, ?_, hδ⟩
    have h := (mem_compactSupportCocycles.1 hφ).2
    rw [map_add] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h
  cases j with
  | zero =>
    refine ⟨Ψ₁, hΨ₁, fun φ hφ => ?_⟩
    obtain ⟨μ, hμ, ν, hν, rfl, hμν, hδ⟩ := hsplit φ hφ
    have h := hkey μ hμ ν hν hμν (dI.compactSupportCocycles_le (q + 1) (by omega)
      (mem_compactSupportCocycles.2 ⟨hδ, singularCoboundary_singularCoboundary q μ⟩))
    rw [LinearMap.sub_apply, hF₁ _ hφ, sub_eq_zero] at h
    exact h.symm
  | succ i =>
    -- the connecting map of the cohomology with compact support, as a linear relation
    let T : singularCochain M ℚ q × singularCochain M ℚ q →ₗ[ℚ]
        singularCochain M ℚ (q + 1) × singularCochain M ℚ q :=
      LinearMap.prod (singularCoboundary ℚ M ℚ q ∘ₗ LinearMap.fst ℚ _ _)
        (LinearMap.fst ℚ _ _ - LinearMap.snd ℚ _ _)
    let S : Submodule ℚ (singularCochain M ℚ q × singularCochain M ℚ q) :=
      ((compactSupportCochains U q).prod (compactSupportCochains V q) ⊓
          LinearMap.ker (singularCoboundary ℚ M ℚ q ∘ₗ
            (LinearMap.fst ℚ _ _ - LinearMap.snd ℚ _ _))) ⊓
        (compactSupportCochains (U ∩ V) (q + 1)).comap
          (singularCoboundary ℚ M ℚ q ∘ₗ LinearMap.fst ℚ _ _)
    have hS : ∀ μ ∈ compactSupportCochains U q, ∀ ν ∈ compactSupportCochains V q,
        singularCoboundary ℚ M ℚ q μ = singularCoboundary ℚ M ℚ q ν →
        singularCoboundary ℚ M ℚ q μ ∈ compactSupportCochains (U ∩ V) (q + 1) →
          (singularCoboundary ℚ M ℚ q μ, μ - ν) ∈ S.map T := fun μ hμ ν hν hμν hδ =>
      ⟨(μ, ν), ⟨⟨⟨hμ, hν⟩, LinearMap.mem_ker.2 (by
        rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          map_sub]
        exact sub_eq_zero.2 hμν)⟩, hδ⟩, rfl⟩
    obtain ⟨Λ, hΛY, hΛG⟩ := Submodule.exists_linearMap_of_relation (S.map T)
      (compactSupportCoboundaries (U ∩ V) (q + 1)) (l - F₁) (by
        rintro _ ⟨⟨μ, ν⟩, ⟨⟨⟨hμ, hν⟩, hμν⟩, -⟩, rfl⟩ hB
        have hμν' := LinearMap.mem_ker.1 hμν
        rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          map_sub] at hμν'
        exact hkey μ hμ ν hν (sub_eq_zero.1 hμν') hB)
    obtain ⟨θ, hθ, hPθ⟩ := dI.exists_cupPairing_eq (show i + (q + 1) = n by omega)
      (((-1 : ℚ) ^ (i + 1)) • Λ) fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.smul_apply, hΛY x hx, smul_zero]
    obtain ⟨Ψ₂, hΨ₂, hΨ₂U, hΨ₂V⟩ := exists_mem_cocyclesOn_union_of_mem_cocyclesOn_inter hU hV hθ
    refine ⟨Ψ₁ + Ψ₂, Submodule.add_mem _ hΨ₁ hΨ₂, fun φ hφ => ?_⟩
    obtain ⟨μ, hμ, ν, hν, rfl, hμν, hδ⟩ := hsplit φ hφ
    have hsq := cupPairing_sub_eq hO hU hV (show i + 1 + q = n by omega) hΨ₂ hΨ₂U (β := 0)
      (by rwa [map_zero, sub_zero]) hμ hν hμν hδ
    have hG := hΛG _ (hS μ hμ ν hν hμν hδ)
    rw [sub_zero, hPθ _ (mem_compactSupportCocycles.2
      ⟨hδ, singularCoboundary_singularCoboundary q μ⟩), LinearMap.smul_apply, hG,
      LinearMap.sub_apply, hF₁ _ hφ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_eq_mul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hsq
    rw [cupPairing_add_left hO (hU.union hV) hjq hΨ₁ hΨ₂ hφ, hsq]
    ring

/-- **The Mayer–Vietoris step of Poincaré duality.**  Let `U` and `V` be open subsets of a
Hausdorff oriented manifold.  If Poincaré duality in pairing form holds on `U`, on `V` and on
`U ∩ V`, then it holds on `U ∪ V`. -/
theorem IsPoincareDualityOn.union (hO : IsOrientation O) (hU : IsOpen U) (hV : IsOpen V)
    (dU : IsPoincareDualityOn O U) (dV : IsPoincareDualityOn O V)
    (dI : IsPoincareDualityOn O (U ∩ V)) : IsPoincareDualityOn O (U ∪ V) where
  mem_coboundariesOn hΨ hP := dU.mem_coboundariesOn_union hO hU hV dV dI hΨ hP
  exists_cupPairing_eq hjq l hl := dU.exists_cupPairing_eq_union hO hU hV dV dI hjq l hl
  compactSupportCocycles_le q hq := compactSupportCocycles_union_le hU hV
    (dI.compactSupportCocycles_le (q + 1) (by omega)) (dU.compactSupportCocycles_le q hq)
    (dV.compactSupportCocycles_le q hq)

end Oriented

end AlgebraicTopology
