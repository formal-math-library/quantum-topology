/-
Resolutions of the constants, and the singular cochains as one.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Constants
import Canon.Lemmas.DeligneWeight.Comparison.Germs
import Canon.Lemmas.DeligneWeight.Comparison.Singular
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Resolutions of the constants

A map from the constants to a complex with local conditions is a local quasi-isomorphism if near
each point the constants are the cohomology of this complex.  On a locally contractible space the
singular cochains are such a complex.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.constantsToSingular U G`: the constants as singular
  cochains of degree `0`.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.isLocalQuasiIso_of_constants`
* `FurtherNotions.DeligneWeight.LocalComplex.isLocalQuasiIso_constantsToSingular`
-/

open AlgebraicTopology Set Topology

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

variable {U : Type u} [TopologicalSpace U] {G : Type v} [AddCommGroup G]

/-- A map from the constants is a **local quasi-isomorphism** if a constant is zero when it is a
coboundary near a point, and if each cocycle near a point is a constant up to a coboundary. -/
theorem isLocalQuasiIso_of_constants {F : LocalComplex.{u, v'} U} {φ : (constants U G).Hom F}
    (h₀ : ∀ x g, φ.f g ∈ (F.germComplex x).coboundaries 0 0 (-1) → g = 0)
    (h : ∀ x n, ∀ a ∈ (F.germComplex x).cocycles n 0 (-1), ∃ g, (n ≠ 0 → g = 0) ∧
      a - φ.f g ∈ (F.germComplex x).coboundaries n 0 (-1)) : φ.IsLocalQuasiIso 0 := by
  refine Hom.isLocalQuasiIso_iff.2 fun x => ⟨fun n g hg hφ => ?_, fun n a ha => ?_⟩
  · obtain ⟨N, -, hN⟩ := hg.1
    have hg0 : g = 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · exact h₀ x g hφ
      · exact (mem_constants.1 hN).1 hn
    exact hg0 ▸ zero_mem _
  · obtain ⟨g, hg, hag⟩ := h x n a ha
    exact ⟨g, ⟨⟨univ, Filter.univ_mem, mem_constants.2 ⟨hg, fun h => h.false.elim⟩⟩,
      univ, Filter.univ_mem, zero_mem _⟩, hag⟩

variable {x : U} {N : Set U}

/-- In a locally contractible space a cochain of degree `0` that is closed near a point is constant
near this point. -/
theorem exists_isVanishingOn_sub_const (hU : LocallyContractibleSpace U) (hN : N ∈ 𝓝 x)
    {φ : singularCochain U G 0} (hφ : IsVanishingOn (singularCoboundary ℤ U G 0 φ) N) :
    ∃ V ∈ 𝓝 x, ∃ g : G, IsVanishingOn (φ - fun _ => g) V := by
  obtain ⟨V, hVN, hV, y, ⟨H⟩⟩ := hU x N hN
  have h : singularCoboundary ℤ N G 0 (singularCochainMap ℤ G 0 (subsetInclusion N) φ) = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 hφ τ
  have h1 := sub_eq_zero.1 (mem_singularCoboundaries_zero_iff.1
    (singularCochainMap_sub_mem_singularCoboundaries ℤ G 0 H ⟨_, h⟩))
  exact ⟨V, hV, φ (SingularSimplex.vertexAt y), (isVanishingOn_iff_comp_singularSimplexMap _).2
    fun τ => sub_eq_zero.2 (congrFun h1 τ)⟩

/-- In a locally contractible space a cochain of positive degree that is closed near a point is a
coboundary near this point. -/
theorem exists_isVanishingOn_sub_coboundary (hU : LocallyContractibleSpace U) (hN : N ∈ 𝓝 x) {q : ℕ}
    {φ : singularCochain U G (q + 1)} (hφ : IsVanishingOn (singularCoboundary ℤ U G (q + 1) φ) N) :
    ∃ V ∈ 𝓝 x, ∃ ψ, IsVanishingOn (φ - singularCoboundary ℤ U G q ψ) V := by
  obtain ⟨V, hVN, hV, y, ⟨H⟩⟩ := hU x N hN
  have h : singularCoboundary ℤ N G (q + 1)
      (singularCochainMap ℤ G (q + 1) (subsetInclusion N) φ) = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 hφ τ
  have h1 := singularCohomologyB.map_eq_of_homotopy ℤ G (q + 1) H
  rw [singularCohomologyB.map_const ℤ G q.succ_ne_zero y] at h1
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (LinearMap.congr_fun h1 (Submodule.Quotient.mk ⟨_, h⟩)))
  refine ⟨V, hV, extendByZero V ψ, (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_⟩
  have h2 : singularCochainMap ℤ G q (subsetInclusion V) (extendByZero V ψ) = ψ :=
    funext fun τ => extendByZero_singularSimplexMap ψ τ
  have h3 := singularCochainMap_singularCoboundary ℤ G q (subsetInclusion V) (extendByZero V ψ)
  rw [h2, hψ] at h3
  exact sub_eq_zero.2 (congrFun h3 τ).symm

variable (U G) in
/-- The **constants as singular cochains** of degree `0`. -/
abbrev constantsToSingular : (constants U G).Hom (locallySingular U G) where
  f := (AddMonoidHom.single (fun q => singularCochain U G q) 0).comp (Pi.constAddMonoidHom _ G)
  f_d g := by
    funext q
    rcases q with _ | _ | q
    · rfl
    · funext σ
      refine Eq.trans ?_ (singularCoboundary_apply (R := ℤ) 0 (fun _ => g) σ).symm
      simp [Fin.sum_univ_two]
    · exact (map_zero (singularCoboundary ℤ U G (q + 1))).symm
  f_mem {V n m g} hg := by
    obtain ⟨h, h'⟩ := mem_constants.1 hg
    refine mem_locallySingular.2 ⟨fun q hq => ?_, fun hm q y hy => ⟨univ, Filter.univ_mem, ?_⟩⟩
    · cases q with
      | zero => exact funext fun _ => h (by simpa using hq.symm)
      | succ q => rfl
    · cases q with
      | zero => exact fun _ _ => h' hm ⟨y, hy⟩
      | succ q => exact isVanishingOn_zero _ _

/-- The cochains that vanish near the point `x`. -/
theorem mem_germComplex_locallySingular {q : ℕ} {a : ∀ q, singularCochain U G q} :
    a ∈ ((locallySingular U G).germComplex x).weight q (-1) ↔
      a ∈ singularDegree U G q ∧ ∃ N ∈ 𝓝 x, IsVanishingOn (a q) N := by
  refine ⟨fun ⟨N, hN, ha⟩ => ?_, fun ⟨ha, N, hN, h⟩ => ?_⟩
  · obtain ⟨ha, h⟩ := mem_locallySingular.1 ha
    exact ⟨ha, nhdsWithin_eq_nhds.2 hN ▸ h (by decide) q x (mem_of_mem_nhds hN)⟩
  · refine ⟨N, hN, mem_locallySingular.2 ⟨ha, fun _ p _ _ => ⟨N, self_mem_nhdsWithin, ?_⟩⟩⟩
    rcases eq_or_ne p q with rfl | hp
    · exact h
    · exact ha p (by exact_mod_cast hp) ▸ isVanishingOn_zero p N

/-- **On a locally contractible space the singular cochains are a resolution of the constants.** -/
theorem isLocalQuasiIso_constantsToSingular (hU : LocallyContractibleSpace U) :
    (constantsToSingular U G).IsLocalQuasiIso 0 := by
  refine isLocalQuasiIso_of_constants (fun x g hg => ?_) fun x n a ha => ?_
  · obtain ⟨b, -, h⟩ := FilteredComplex.mem_coboundaries.1 hg
    obtain ⟨N, hN, h⟩ := (mem_germComplex_locallySingular (q := 0).1 h).2
    simpa using h (SingularSimplex.vertexAt x) fun t => by
      simpa [SingularSimplex.vertexAt] using mem_of_mem_nhds hN
  · obtain ⟨⟨N, hN, haN⟩, hda⟩ := FilteredComplex.mem_cocycles.1 ha
    have hn := (mem_locallySingular.1 haN).1
    obtain hn' | ⟨q, rfl⟩ : n < 0 ∨ ∃ q : ℕ, n = q :=
      (lt_or_ge n 0).imp_right Int.eq_ofNat_of_zero_le
    · have h0 : a = 0 := funext fun q => hn q (by omega)
      exact ⟨0, fun _ => rfl, by simp [h0, zero_mem]⟩
    obtain ⟨M, hM, h⟩ := (mem_germComplex_locallySingular (q := q + 1).1 hda).2
    cases q with
    | zero =>
      obtain ⟨V, hV, g, h⟩ := exists_isVanishingOn_sub_const hU hM h
      refine ⟨g, fun h => (h rfl).elim, FilteredComplex.mem_coboundaries_of_weight
        (mem_germComplex_locallySingular.2 ⟨sub_mem hn fun q hq => ?_, V, hV, h⟩)⟩
      exact Pi.single_eq_of_ne (by exact_mod_cast hq) _
    | succ q =>
      obtain ⟨V, hV, ψ, h⟩ := exists_isVanishingOn_sub_coboundary hU hM h
      have hψ : Pi.single q ψ ∈ singularDegree U G q := fun p hp =>
        Pi.single_eq_of_ne (by exact_mod_cast hp) _
      refine ⟨0, fun _ => rfl, FilteredComplex.mem_coboundaries.2 ⟨Pi.single q ψ,
        ⟨univ, Filter.univ_mem, mem_locallySingular.2 ⟨by simpa using hψ, fun h => h.false.elim⟩⟩,
        mem_germComplex_locallySingular.2 ⟨sub_mem (by simpa using hn) (singularD_mem hψ), V, hV,
          ?_⟩⟩⟩
      simpa [singularD_succ] using h

end FurtherNotions.DeligneWeight.LocalComplex
