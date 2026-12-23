/-
Every open set of irreducible representations over a label meets a fibre with a full point.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullExists
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.TurnedValues

/-!
# Full fibres are dense

Over a dense set of tuples lie representations all of whose handles are turned to one torus, and
near each of those the tuples of full fibres accumulate.  The tuples of an open set of
representations whose handles fix only central vectors form an open set, so one of them is the
tuple of a fibre with a full point.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_mem_isFullAt_fibre`
-/

open Filter Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {n : ℕ} (hn : 1 ≤ n) (e : π ≃* SurfaceGroup (n + 1))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E} (hΛa : AnalyticOnNhd ℝ Λ univ)
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)
  (hΛreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x)
  (hΛzero : ∀ k : G, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → Λ (ι k) = 0)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [SimplyConnectedSpace P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hj : Continuous j) (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hconn : ∀ y, IsPreconnected {q : G × G | c q.1 q.2 = y})
  {k : P}

include hn hB hsym hpos hι hinj hu hΛa hΛ hΛreg hΛzero hp hj hjp hc hcomm hconn in
/-- **Full fibres are dense.**  A non-empty open set of representations over `k` whose handles
fix only central vectors contains one with a full point in its fibre. -/
theorem exists_mem_isFullAt_fibre {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U)
    (hne : U.Nonempty)
    (hUk : ∀ φ ∈ U,
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k ∧
      ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
        chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G) :
    ∃ ψ ∈ U, ∃ x ∈ range (fun φ : π →* G => ι ∘ genValues e φ),
      liftValues ι c x = liftValues ι c (ι ∘ genValues e ψ) ∧
        IsFullAt (pairFlow (g := n + 1) (repDeriv (E := E) ι) fun v M => Λ M v)
          (range fun φ : π →* G => ι ∘ genValues e φ) x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let val : (π →* G) → Fin n → P := fun φ i =>
    c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))
  obtain ⟨φ₁, hφ₁⟩ := hne
  have hk : j k = 1 :=
    (congrArg j (hUk φ₁ hφ₁).1).symm.trans (map_prod_commutatorLift_genValues e j hcomm φ₁)
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  obtain ⟨V, -, hVd, hV⟩ :=
    exists_turnedValues e hB hsym hpos habel hmax hι hinj hp hj hjp hc hcomm hn hk
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) (φ := ι) hι hinj
  have hUv : IsOpen (val '' U) := isOpen_image_commutatorTuple e j hcomm k hU
    (fun φ hφ => (hUk φ hφ).1) fun φ hφ i T hT =>
      commutatorLift_image_mem_nhds hι hinj hex hexs hex0 Bc hB hsym hpos hp hc
        (fun a b => by rw [← hjp, hcomm]) ((hUk φ hφ).2 i) hT
  obtain ⟨M, hMU, hMV⟩ := hVd.inter_open_nonempty _ hUv ⟨_, φ₁, hφ₁, rfl⟩
  obtain ⟨φ, hφk, hφM, ht, hirr⟩ := hV M hMV
  obtain ⟨ψ, hψk, ⟨ψ', hψ', hval⟩, hfull⟩ :=
    exists_isFullAt_near e Bc hB hsym hpos hι hinj hu hΛa hΛ hΛreg hΛzero habel hmax j hc hcomm
      hconn hn ht hirr (T := val '' U) (hUv.mem_nhds (by convert hMU; exact hφM _))
  refine ⟨ψ', hψ', _, ⟨ψ, rfl⟩, ?_, hfull⟩
  rw [liftValues_comp hinj, liftValues_comp hinj]
  exact ((prod_eq_and_init_eq_iff k).1 ⟨hψk.trans hφk, rfl⟩).trans
    (((prod_eq_and_init_eq_iff k).1 ⟨(hUk ψ' hψ').1, hval⟩).symm)

end Goldman.CompactErgodicity.Orbit
