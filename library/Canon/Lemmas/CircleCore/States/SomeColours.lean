/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.ColourParts
import Canon.Lemmas.CircleCore.Geometry.FramedGraphs
import Canon.Lemmas.CircleCore.States.SurfaceStacks

/-!
# Some colours of a surface

Some of the colours of a planar surface form a planar surface: the other ones are lifted above its
levels.

## Main results

* `AdditionalLemmas.CircleCore.Colouring.exists_isFold`: the surface of some colours.
* `AdditionalLemmas.CircleCore.Colouring.IsFold.bordism_eq`: it is a change of colours.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Manifold Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Colouring

variable {b m m' : ℕ} {Z Z' : Stack b}

/-- Where the whole surface is low, a colour is low. -/
theorem exists_mem_interior (Y : Colouring Z m) {q : ℝ × ℝ} (hq : Z.M q ≤ Z.c (Fin.last b) + 1) :
    ∃ β, q ∈ interior (Y.part β) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (interior_subset (Y.isInside_iUnion q hq))
  refine ⟨β, Y.isInside β q (le_of_not_gt fun h => ?_)⟩
  rw [Y.c_eq] at h
  exact ((Y.agree β).gt q hβ h).not_ge hq

/-- **Some of the colours of a surface** as a surface. -/
theorem exists_isFold (Y : Colouring Z m) (γ : Fin m → Fin 2) :
    ∃ (Z' : Stack b) (Y' : Colouring Z' 1), Y.IsFold Y' γ := by
  let P (i : Fin 2) : Set (ℝ × ℝ) := ⋃ β, ⋃ (_ : γ β = i), Y.part β
  have hP (i) : IsCompact (P i) :=
    isCompact_iUnion fun β => isCompact_iUnion fun _ => Y.isCompact β
  have hd : Disjoint (P 1) (P 0) := disjoint_left.2 fun q hq hq' => by
    obtain ⟨β, hβ, h⟩ := mem_iUnion₂.1 hq
    obtain ⟨β', hβ', h'⟩ := mem_iUnion₂.1 hq'
    obtain rfl := part_eq h h'
    exact one_ne_zero (hβ.symm.trans hβ')
  obtain ⟨ψ, h₁, h₀, hψ⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ × ℝ) (n := ⊤)
    (hP 1).isClosed (hP 0).isClosed hd
  obtain ⟨S, hS⟩ := (hP 0).exists_bound_of_continuousOn Z.contDiff.continuous.continuousOn
  let K := |Z.c (Fin.last b)| + |S| + 2
  have hK : 0 < K := by positivity
  let M (q : ℝ × ℝ) : ℝ := Z.M q + K * ψ q
  have hM : ContDiff ℝ ∞ M := Z.contDiff.add (contDiff_const.mul ψ.contMDiff.contDiff)
  have key {q : ℝ × ℝ} (hq : M q ≤ Z.c (Fin.last b) + 1) :
      ∃ β, γ β = 1 ∧ q ∈ interior (Y.part β) := by
    obtain ⟨β, hβ⟩ := Y.exists_mem_interior ((le_add_of_nonneg_right
      (mul_nonneg hK.le (hψ q).1)).trans hq)
    refine ⟨β, ?_, hβ⟩
    by_contra h
    have h' : q ∈ P 0 := mem_iUnion₂.2 ⟨β, by
      generalize γ β = i at h
      fin_cases i
      exacts [rfl, absurd rfl h], interior_subset hβ⟩
    have e : M q = Z.M q + K := by
      change Z.M q + K * ψ q = _
      rw [h₀ h']
      simp
    have := (abs_le.1 (hS q h')).1
    have := le_abs_self (Z.c (Fin.last b))
    have := le_abs_self S
    change _ ≤ _ at hq
    rw [e] at hq
    linarith [show K = |Z.c (Fin.last b)| + |S| + 2 from rfl]
  have hin {q : ℝ × ℝ} {β} (hβ : γ β = 1) (hq : q ∈ Y.part β) : M q = Z.M q := by
    change Z.M q + K * ψ q = _
    rw [h₁ (mem_iUnion₂.2 ⟨β, hβ, hq⟩ : q ∈ P 1)]
    simp
  let Z' : Stack b :=
    { M := M
      c := Z.c
      contDiff := hM
      mono := Z.mono
      regular := fun j q hq => by
        obtain ⟨β, hβ, hq'⟩ := key (hq.2.trans (add_le_add_left (Z.mono (Fin.le_last j)) 1))
        have e : M =ᶠ[𝓝 q] Z.M :=
          Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hq') fun p hp => hin hβ hp
        rw [e.fderiv_eq]
        exact Z.regular j q (e.self_of_nhds ▸ hq) }
  have hZ' : Z'.IsInside (P 1) := fun q hq => by
    obtain ⟨β, hβ, hq'⟩ := key hq
    exact interior_mono (subset_iUnion₂_of_subset β hβ subset_rfl) hq'
  refine ⟨Z', Z'.colouring hZ' (hP 1) (iUnion₂_subset fun β _ => Y.subset β), rfl, fun j => ?_,
    fun j q t ht => ⟨fun e => ?_, ?_⟩⟩
  · obtain rfl := Fin.fin_one_eq_zero j
    rfl
  · obtain rfl := Fin.fin_one_eq_zero j
    obtain ⟨β, hβ, hq⟩ := key ((show M q = t from e).trans_le ht.2.le)
    exact ⟨β, hβ, (Y.eq_iff (Ioo_subset_Icc_self ht)).2
      ⟨interior_subset hq, (hin hβ (interior_subset hq)).symm.trans e⟩⟩
  · rintro ⟨β, hβ, e⟩
    obtain rfl := Fin.fin_one_eq_zero j
    have h := (Y.eq_iff (Ioo_subset_Icc_self ht)).1 e
    exact (hin hβ h.1).trans h.2

/-- The surface of some of the colours is a change of colours. -/
theorem IsFold.bordism_eq {Y : Colouring Z m} {Y' : Colouring Z' m'} {γ : Fin m → Fin (m' + 1)}
    (h : Y.IsFold Y' γ) {N : (Discs.Bord m b).Obj} (hN : Y.bordism 0 = N) :
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = Y'.bordism 0 := by
  subst hN
  have key {J} (hJ : Z'.IsCutAt (⋃ β, Y'.part β) J) (e : levelCuts Z.c Z.mono 0 = J) :
      StableStrTuple.gamma (Fin.cases 0 γ : Fin (m + 1) → Fin (m' + 1)) (Y.bordism 0) =
        (Y'.family hJ).toTuple := by
    subst e
    exact Y.toTuple_gamma _ hJ _ fun j q t ht => h.graph j q t ht
  refine (objMap_fold γ _).trans (key _ ?_)
  congr 1
  exact h.c_eq.symm

end AdditionalLemmas.CircleCore.Colouring

end
