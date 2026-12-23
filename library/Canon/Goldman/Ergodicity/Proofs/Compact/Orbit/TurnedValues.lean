/-
A connected dense set of tuples met by representations with all handles turned to one torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingPoints
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.ValueDensity

/-!
# Tuples of turned handles

The tuples of lifted commutators with all entries, and the closing one, off the values exceptional
for a maximal torus or for its inverses form a connected dense set.  Over each of them lies a
representation all of whose conjugates `a b a⁻¹` of handles fix exactly the torus and all of whose
handles fix only central vectors.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_turnedValues`
-/

open Set Filter Function Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {n : ℕ} (e : π ≃* SurfaceGroup (n + 1))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [SimplyConnectedSpace P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hj : Continuous j) (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)

include e hB hsym hpos habel hmax hι hinj hp hj hjp hc hcomm in
/-- **Tuples of turned handles.**  Over `k` in the kernel of `j` a connected dense set of tuples
consists of tuples of representations all of whose handles `(a, b)` fix only central vectors and
have `a * b * a⁻¹` fixing exactly `t`. -/
theorem exists_turnedValues (hn : 1 ≤ n) {k : P} (hk : j k = 1) :
    ∃ V : Set (Fin n → P), IsPreconnected V ∧ Dense V ∧ ∀ M ∈ V, ∃ φ : π →* G,
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k ∧
      (∀ i : Fin n, c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc)) = M i) ∧
      (∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i) * genValues e φ (.inr i) *
        (genValues e φ (.inl i))⁻¹) y = y ↔ y ∈ t) ∧
      ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
        chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) (φ := ι) hι hinj
  obtain ⟨S, hSc, -, hdim, ⟨f, D, hfD, hcov⟩, hS⟩ := exists_sewingValues Bc hB hsym hpos habel hmax
    hι hinj hex hexs hex0 hp hj hjp hc hcomm
  set V : Set (Fin n → P) := {x | (∀ i, p (x i) ∉ S) ∧ p ((List.ofFn x).prod⁻¹ * k) ∉ S} with hV
  have hq : IsOpenQuotientMap (QuotientGroup.mk' (Subgroup.center G)) :=
    QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨hVp, hVd⟩ : IsPreconnected V ∧ Dense V := by
    rcases S.eq_empty_or_nonempty with hS0 | hS0
    · have : V = univ := by simp [hV, hS0]
      rw [this]
      exact ⟨isPreconnected_univ, dense_univ⟩
    have hdim' : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E - 2))) + 1 < finrank ℝ E := by
      rw [finrank_euclideanSpace_fin]
      exact hdim hS0
    have : IsManifold 𝓘(ℝ, E) 1 G := IsManifold.of_le (n := ∞) (by simp)
    refine ⟨isPreconnected_setOf_tuples hp.isLocalHomeomorph hq hdim' hSc (fun i => (hfD i).1)
      (fun i => (hfD i).2) hcov k n, dense_setOf_tuples (O := (p ⁻¹' S)ᶜ)
      (hSc.preimage hp.continuous).isOpen_compl ?_ k hn⟩
    exact dense_compl_preimage hp.isLocalHomeomorph hq hdim' (fun i => (hfD i).1)
      (fun i => (hfD i).2) hcov
  refine ⟨V, hVp, hVd, fun M hM => ?_⟩
  set Mk : Fin (n + 1) → P := Fin.snoc M ((List.ofFn M).prod⁻¹ * k)
  have hMk : ∀ i, p (Mk i) ∉ S := fun i => by
    induction i using Fin.lastCases with
    | last => simpa [Mk] using hM.2
    | cast i => simpa [Mk] using hM.1 i
  choose x y hxy hxt hxf using fun i => (hS (Mk i) (hMk i)).2
  have hprod : (List.ofFn Mk).prod = k := ((prod_eq_and_init_eq_iff k).2 rfl).1
  have hrel : FreeGroup.lift (Sum.elim x y) (freeRelator (n + 1)) = 1 := by
    have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hcomm (Sum.elim x y)
    simp only [Sum.elim_inl, Sum.elim_inr, hxy, hprod, hk] at h
    simpa using h.symm
  have hgv : genValues e (homOfValues e (Sum.elim x y) hrel) = Sum.elim x y :=
    genValues_homOfValues e _ hrel
  refine ⟨homOfValues e (Sum.elim x y) hrel, ?_, fun i => ?_, fun i v => ?_, fun i v => ?_⟩ <;>
    rw [hgv]
  · simpa [hxy] using hprod
  · simp [hxy, Mk]
  · simpa using hxt i v
  · simpa using hxf i v

end Goldman.CompactErgodicity.Orbit
