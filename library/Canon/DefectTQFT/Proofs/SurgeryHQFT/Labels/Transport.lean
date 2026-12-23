/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.PL.Transport
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.CarrierChains

/-!
# Degrees along a piecewise linear homeomorphism

Two complexes joined by a piecewise linear homeomorphism that keeps the names over `P`, with flat
degrees on both, are joined by a chain of oriented complexes with degrees when, at vertices chosen
in the two carriers of a common subdivision, the degrees differ by a gauge that is trivial over
`P`.

## Main results

* `DefectTQFT.exists_labelledChain_transport`: the chain, and the chain of the subdivision.
-/

open Finset Function Pachner DefectTQFT.Away
open Canon.Stellar (IsCycle baseFaces push)
open StateSum (gaugeDeg)

noncomputable section

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {G : Type*} [Group G] {P : Finset V} {N N' : ℕ}

/-- At vertices chosen in the carriers of every subdivision positioned in both complexes the two
degrees differ by a gauge that is trivial over `P`. -/
def GaugeAlong (P : Finset V) (θ : Fin N ↪ V) (θ' : Fin N' ↪ V)
    {L : AbstractSimplicialComplex (Fin N)} {K : AbstractSimplicialComplex (Fin N')}
    (g : Canon.PLHomeomorph L K) (D D' : Option V → Option V → G) : Prop :=
  ∀ (A : Set (Finset V)) (car car' : V → Finset V) (p : V → Fin N → ℝ),
    IsPositionedSubdivision P θ θ' g A car car' p → IsFiniteComplex A →
    ∀ gch : Finset V → V, (∀ S : Finset V, S.Nonempty → gch S ∈ S) → ∃ l : V → G,
      (∀ x ∈ vertexSet A, car x ⊆ P → l x = 1) ∧
      ∀ y z, {y, z} ∈ A → D' (some (gch (car' y))) (some (gch (car' z))) =
        l z * D (some (gch (car y))) (some (gch (car z))) * (l y)⁻¹

/-- **Degrees along a piecewise linear homeomorphism.** -/
theorem exists_labelledChain_transport [Infinite V] [Nonempty (Fin N)] [Nonempty (Fin N')] {n : ℕ}
    (hn : 2 ≤ n) {L : AbstractSimplicialComplex (Fin N)} {K : AbstractSimplicialComplex (Fin N')}
    (θ : Fin N ↪ V) (θ' : Fin N' ↪ V) (g : Canon.PLHomeomorph L K)
    (hagree : ∀ x ∈ Canon.geometricRealization L,
      (univ.filter (x · ≠ 0)).image θ ⊆ P ∨ (univ.filter (g.toFun x · ≠ 0)).image θ' ⊆ P →
        (univ.filter (x · ≠ 0)).image θ = (univ.filter (g.toFun x · ≠ 0)).image θ')
    (hlink : ∀ u ∈ P, {u} ∈ rename θ (baseFaces L) →
      IsConeable P (Pachner.link (rename θ (baseFaces L)) {u}))
    (hlink' : ∀ u ∈ P, {u} ∈ rename θ' (baseFaces K) →
      IsConeable P (Pachner.link (rename θ' (baseFaces K)) {u}))
    (hBn : ∀ b ∈ boundaryPart P (rename θ (baseFaces L)), b.card ≤ n)
    (hspheres : SphereLinks none (n + 1) (coned (P : Set V) (rename θ (baseFaces L))))
    {D D' : Option V → Option V → G}
    (hD : IsFlatOff none (coned (P : Set V) (rename θ (baseFaces L))) D)
    (hD' : IsFlatOff none (coned (P : Set V) (rename θ' (baseFaces K))) D')
    (hP : ∀ x y, {x, y} ∈ boundaryPart P (rename θ (baseFaces L)) →
      D' (some x) (some y) = D (some x) (some y))
    (hgauge : GaugeAlong P θ θ' g D D')
    {c : (Fin (n + 1) → Option V) →₀ ℤ} (hc : IsCycle (coned P (rename θ (baseFaces L))) c) :
    ∃ (z : (Fin (n + 1) → V) →₀ ℤ) (φ : V → Fin N) (ψ : V → Fin N') (p : V → Fin N → ℝ)
      (c' : (Fin (n + 1) → Option V) →₀ ℤ),
      IsCarriedChain P θ θ' g z φ ψ p ∧ push θ (push φ z) = baseChain c ∧
      push θ' (push ψ z) = baseChain c' ∧ IsCycle (coned P (rename θ' (baseFaces K))) c' ∧
      LabelledChain none (coned (P : Set V) (rename θ (baseFaces L)), ⇑c, D)
        (coned (P : Set V) (rename θ' (baseFaces K)), ⇑c', D') := by
  classical
  obtain ⟨A, car, car', ι, ι', p, hι, hι', hA, hA', hpos⟩ :=
    exists_positionedSubdivision (P := P) θ θ' g
  obtain ⟨r, hr⟩ := exists_injOn_nat P
  obtain ⟨gch, hgch, hgU⟩ := exists_carrierChoice (V := V)
  have hfinC : ∀ {k : ℕ} (X : AbstractSimplicialComplex (Fin k)) (η : Fin k ↪ V),
      IsFiniteComplex (rename η (baseFaces X)) := fun X η =>
    (isFiniteComplex_of_isComplex (PreAbstractSimplicialComplex.isComplex_baseFaces X)).rename η
  have hKL := hfinC L θ
  have hKK := hfinC K θ'
  have hAfin : IsFiniteComplex A := hA.isFiniteComplex (hKL.rename ι)
  have hagreeA : ∀ x ∈ vertexSet A, car x ⊆ P ∨ car' x ⊆ P → car x = car' x := fun x hx => by
    rw [hpos.car_eq x hx, hpos.car'_eq x hx]
    exact hagree _ (hpos.mem_realization x hx)
  have hBeq := boundaryPart_eq_of_plHomeomorph θ θ' g hagree
  set B := boundaryPart P (rename θ (baseFaces L))
  have hB : IsFiniteComplex B := isFiniteComplex_boundaryPart hKL P
  set ψ₀ := carrierMap P gch car
  set ψ₁ := carrierMap P gch car'
  -- down from the first complex to the subdivision
  obtain ⟨hF, eF⟩ := hι.folds hKL hr hgch hlink
  set S₀ := staircase P B car r (rename ι (rename θ (baseFaces L)))
  have hS₀ : IsFiniteComplex S₀ := isFiniteComplex_staircase (hKL.rename ι) hB r car
  have hch : RelChain P (rename θ (baseFaces L)) S₀ := (eF ▸ hF.relChain hS₀ : _).symm
  have hl₀ := (hch.moves hKL (by omega) hspheres).sphereLinks hspheres
  have hlab := hF.labelledPush (G := G) hS₀ hn hl₀
  obtain ⟨-, -, hbwd⟩ := hF.carriesPush hS₀ (by omega) hl₀
  rw [eF] at hbwd
  obtain ⟨c₀, hc₀, hpush₀⟩ := hbwd c hc
  have hdown := hlab c₀ hc₀ D (eF.symm ▸ hD)
  rw [hpush₀, eF] at hdown
  have hflat₀ : IsFlatOff none (coned (P : Set V) S₀) (pullDeg (Option.map ψ₀) D) :=
    isFlatOff_pullDeg_map (fun _ hs => hF.image_map_mem_coned hS₀ hs) (eF.symm ▸ hD)
  obtain ⟨cA, hcA, hflatA, hmA, hpushA⟩ := exists_labelledChain_of_foldSteps
    (hA.foldSteps hB r hgU) hn hS₀ hl₀ hflat₀ hc₀
  have hSA : IsFiniteComplex (staircase P B car r A) := isFiniteComplex_staircase hAfin hB r car
  have hlA := ((hA.relChain_staircase hB r).moves hS₀ (by omega) hl₀).sphereLinks hl₀
  -- the gauge between the two choices
  obtain ⟨l, hl, hle⟩ := hgauge A car car' p hpos hAfin gch hgch
  let m : Option V → G := fun o => o.elim 1 fun x => if x ∈ P then 1 else l x
  have hout : ∀ {s : Finset V}, s ∈ staircase P B car r A → ∀ x ∈ s, x ∉ P → x ∈ vertexSet A :=
    fun hs x hx hxP => hAfin.subset_vertexSet hs.1 (mem_sdiff.2 ⟨hx, hxP⟩)
  have hne : ∀ x ∈ vertexSet A, (car x).Nonempty := fun x hx => by
    rw [hpos.car_eq x hx]
    exact ((L.isRelLowerSet_faces (support_mem_faces (hpos.mem_realization x hx))).1).image _
  have hge : GaugeEquiv none (coned (P : Set V) (staircase P B car r A))
      (pullDeg (Option.map ψ₀) D) (pullDeg (Option.map ψ₁) D') := by
    refine ⟨m, fun o ho => ?_, fun u v hu hv huv => ?_⟩
    · cases o with
      | none => rfl
      | some x =>
        have : x ∈ P := mem_coe.1 (ho.2 (mem_insert_self _ _) (by simp))
        simp [m, this]
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hu
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 hv
    have hxy : ({x, y} : Finset V) ∈ staircase P B car r A := by
      convert huv.1 using 1
      ext w
      simp
    have hfix : ∀ w ∈ P, ψ₀ w = w ∧ ψ₁ w = w := fun w hw =>
      ⟨if_pos hw, if_pos hw⟩
    -- an edge from a vertex over `P` lies over a face in `P`
    have hcross : ∀ w z, ({w, z} : Finset V) ∈ staircase P B car r A → w ∈ P → z ∉ P →
        l z = 1 ∧ ψ₁ z = ψ₀ z ∧ ({w, ψ₀ z} : Finset V) ∈ B := fun w z hwz hw hz => by
      obtain ⟨-, h⟩ := id hwz
      obtain ⟨hmem, -⟩ := h.resolve_left
        (ne_empty_of_mem (mem_inter.2 ⟨mem_insert_self w _, hw⟩))
      have hzv := hout hwz z (mem_insert_of_mem (mem_singleton_self z)) hz
      have hsub : car z ⊆ P := (subset_biUnion_of_mem car (mem_sdiff.2
        ⟨mem_insert_of_mem (mem_singleton_self z), hz⟩)).trans (subset_union_right.trans hmem.2)
      refine ⟨hl z hzv hsub, ?_, hB.mem_of_subset hmem (insert_subset
        (mem_union_left _ (mem_inter.2 ⟨mem_insert_self w _, hw⟩)) (singleton_subset_iff.2 ?_))⟩
      · simp only [ψ₀, ψ₁, carrierMap, if_neg hz, ← hagreeA z hzv (Or.inl hsub)]
      · refine mem_union_right _ (mem_biUnion.2 ⟨z, mem_sdiff.2
          ⟨mem_insert_of_mem (mem_singleton_self z), hz⟩, ?_⟩)
        simp only [ψ₀, carrierMap, if_neg hz]
        exact hgch _ (hne z hzv)
    simp only [pullDeg, gaugeDeg, Option.map_some, m, Option.elim]
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · rw [if_pos hx, if_pos hy, (hfix x hx).1, (hfix x hx).2, (hfix y hy).1, (hfix y hy).2, hP x y,
        one_mul, inv_one, mul_one]
      obtain ⟨-, h⟩ := id hxy
      have hm := (h.resolve_left
        (ne_empty_of_mem (mem_inter.2 ⟨mem_insert_self x _, hx⟩))).1
      exact hB.mem_of_subset hm (insert_subset (mem_union_left _ (by simp [hx]))
        (singleton_subset_iff.2 (mem_union_left _ (by simp [hy]))))
    · obtain ⟨h1, h2, h3⟩ := hcross x y hxy hx hy
      rw [if_pos hx, if_neg hy, (hfix x hx).1, (hfix x hx).2, h2, hP _ _ h3, h1, one_mul, inv_one,
        mul_one]
    · obtain ⟨h1, h2, h3⟩ := hcross y x (by rwa [pair_comm]) hy hx
      rw [if_neg hx, if_pos hy, (hfix y hy).1, (hfix y hy).2, h2,
        hP _ _ (by rwa [pair_comm] : ({ψ₀ x, y} : Finset V) ∈ B), h1, one_mul, inv_one, mul_one]
    · simp only [ψ₀, ψ₁, carrierMap, if_neg hx, if_neg hy]
      refine hle x y ?_
      have h := hxy.1
      rwa [sdiff_eq_self_of_disjoint (by simp [hx, hy])] at h
  have hflatA' := hflatA.of_gaugeEquiv (isFiniteComplex_coned hSA) hge
  have hmid : LabelledChain none
      (coned (P : Set V) (staircase P B car r A), ⇑cA, pullDeg (Option.map ψ₀) D)
      (coned (P : Set V) (staircase P B car r A), ⇑cA, pullDeg (Option.map ψ₁) D') :=
    .single ⟨hflatA, hflatA', Or.inr (Or.inl ⟨rfl, rfl, hge⟩)⟩
  -- and up to the second
  have hcongr : staircase P B car r A = staircase P B car' r A :=
    staircase_congr hAfin (fun b hb => hb.2) hagreeA
  obtain ⟨hF', eF'⟩ := hι'.folds hKK hr hgch hlink'
  rw [← hBeq] at hF' eF'
  have hS₀' : IsFiniteComplex (staircase P B car' r (rename ι' (rename θ' (baseFaces K)))) :=
    isFiniteComplex_staircase (hKK.rename ι') hB r car'
  have hl₀' := ((hA'.relChain_staircase hB r).symm.moves
    (hcongr ▸ hSA) (by omega) (hcongr ▸ hlA)).sphereLinks (hcongr ▸ hlA)
  obtain ⟨c₁, hc₁, hflat₁, hm₁, hpush₁⟩ := exists_labelledChain_of_foldSteps
    (Relation.EqvGen.symm _ _ (hA'.foldSteps hB r hgU)) hn (hcongr ▸ hSA) (hcongr ▸ hlA)
    (hcongr ▸ hflatA') (hcongr ▸ hcA)
  have hup := hF'.labelledPush (G := G) hS₀' hn hl₀' c₁ hc₁ D' (eF'.symm ▸ hD')
  have hc' := hF'.isCycle_push hS₀' hc₁
  rw [eF'] at hup hc'
  rw [← hcongr] at hm₁
  obtain ⟨z, φ, ψ, hz, e, e'⟩ := isCarriedChain_of_cycle hpos hAfin hagree hBn hgch hcA
  rw [hpushA, hpush₀] at e
  rw [← hpush₁] at e'
  exact ⟨z, φ, ψ, p, _, hz, e, e', hc',
    hdown.symm.trans (hmA.trans (hmid.trans (hm₁.trans hup)))⟩

end DefectTQFT
