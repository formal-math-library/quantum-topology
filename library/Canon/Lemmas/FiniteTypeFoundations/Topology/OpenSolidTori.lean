/-
Maps which embed disjoint open solid tori.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.TopManifold.Basic

/-!
# Embedded open solid tori

By invariance of domain a continuous map of the open solid torus into a 3-manifold which is
injective modulo the period of the angle is open, so it embeds an open solid torus.

## Main results

* `FiniteTypeFoundations.isOpenSolidTori_of_injective`.
* `FiniteTypeFoundations.IsOpenSolidTori.reindex`, `IsOpenSolidTori.sumElim`.
* `FiniteTypeFoundations.isOpenSolidTori_comp_of_isFramedTubes`,
  `isOpenSolidTori_comp_of_isTubeExchange`.
-/

open Set Metric Topology Clasper
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

/-- An angle interval of length `2π` maps injectively, modulo the period. -/
theorem injOn_angleSlab {M : Type*} {a : ℝ × ℂ → M}
    (hi : ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      a q = a q' → q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (t : ℝ) : InjOn a (Ioo (t - Real.pi) (t + Real.pi) ×ˢ ball (0 : ℂ) 1) := by
  rintro ⟨s, v⟩ ⟨hs, hv⟩ ⟨s', v'⟩ ⟨hs', hv'⟩ e
  obtain ⟨h2, h3⟩ := hi (s, v) ⟨trivial, hv⟩ (s', v') ⟨trivial, hv'⟩ e
  obtain ⟨k, hk'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have hk : s - s' = 2 * Real.pi * k := by
    have := congrArg Complex.im hk'
    simp at this
    linarith
  have hlt : |2 * Real.pi * (k : ℝ)| < 2 * Real.pi * 1 := by
    rw [← hk, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
  have hk0 : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_left hlt (by positivity)
  rw [Int.abs_lt_one_iff.1 hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact Prod.ext hk h2

variable {ι ι' : Type*} {M : Type} [TopologicalSpace M]

/-- **Invariance of domain for open solid tori.** -/
theorem isOpenSolidTori_of_injective
    (hM : ∀ p : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∈ ψ.source)
    {κ : ι → ℝ × ℂ → M} (hc : ∀ x, ContinuousOn (κ x) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))
    (hinj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q = κ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) :
    IsOpenSolidTori κ := by
  refine ⟨fun x => ⟨hc x, fun W hW => isOpen_iff_mem_nhds.2 ?_⟩, hinj⟩
  rintro _ ⟨⟨⟨t, v⟩, ht, hv⟩, hWt, rfl⟩
  let D : Set (ℝ × ℂ) := Ioo (t - Real.pi) (t + Real.pi) ×ˢ ball (0 : ℂ) 1
  have hsub : D ⊆ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun q hq => ⟨trivial, hq.2⟩
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have ho : IsOpenMap (D.domRestrict (κ x)) :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3))
      (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin])
      continuous_subtype_val Subtype.val_injective
      (fun p => by
        have : Nonempty D := ⟨p⟩
        exact ⟨hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩)
      hM ((hc x).mono hsub).domRestrict
      (injOn_iff_injective.1 (injOn_angleSlab
        (fun q hq q' hq' e => ((hinj x x q hq q' hq').1 e).2) t))
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  change (t, v) ∈ O at hWt
  refine Filter.mem_of_superset ((ho _ (hO.preimage continuous_subtype_val)).mem_nhds
    ⟨⟨(t, v), ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hv⟩, hWt, rfl⟩) ?_
  rintro _ ⟨⟨q, hq⟩, hqO, rfl⟩
  exact ⟨⟨q, hsub hq⟩, hqO, rfl⟩

omit [TopologicalSpace M] in
/-- Renumbering keeps embedded open solid tori. -/
theorem IsOpenSolidTori.reindex {M : Type*} [TopologicalSpace M] {κ : ι → ℝ × ℂ → M}
    (h : IsOpenSolidTori κ) {e : ι' → ι} (he : Function.Injective e) :
    IsOpenSolidTori fun x => κ (e x) :=
  ⟨fun x => h.1 (e x), fun x x' q hq q' hq' => by rw [h.2 _ _ q hq q' hq', he.eq_iff]⟩

omit [TopologicalSpace M] in
/-- Two families with disjoint solid tori make one. -/
theorem IsOpenSolidTori.sumElim {M : Type*} [TopologicalSpace M] {κ : ι → ℝ × ℂ → M}
    {κ' : ι' → ℝ × ℂ → M} (h : IsOpenSolidTori κ) (h' : IsOpenSolidTori κ')
    (hd : ∀ x y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ≠ κ' y q') :
    IsOpenSolidTori (Sum.elim κ κ') := by
  refine ⟨fun x => x.rec h.1 h'.1, ?_⟩
  rintro (x | y) (x' | y') q hq q' hq' <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [h.2 x x' q hq q' hq', Sum.inl.injEq]
  · exact iff_of_false (hd x y' q hq q' hq') fun e => Sum.inl_ne_inr e.1
  · exact iff_of_false (fun e => hd x' y q' hq' q hq e.symm) fun e => Sum.inr_ne_inl e.1
  · rw [h'.2 y y' q hq q' hq', Sum.inr.injEq]

/-- Framed solid tori of a smooth manifold, carried by an open embedding, embed open solid
tori. -/
theorem isOpenSolidTori_comp_of_isFramedTubes {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) 1 W]
    {o : Manifold.Orientation (𝓡 3) W} {κ : ι → ℝ × ℂ → W} (h : IsFramedTubes o κ)
    {j : W → M} (hj : IsOpenEmbedding j) : IsOpenSolidTori fun x => j ∘ κ x := by
  have hb : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ univ ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  have h' : IsOpenSolidTori κ := isOpenSolidTori_of_injective
    (fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩)
    (fun x => (h.2.1 x).continuousOn.mono hb)
    fun x x' q hq q' hq' => h.2.2.2 x x' q (hb hq) q' (hb hq')
  exact ⟨fun x => ⟨hj.continuous.comp_continuousOn (h'.1 x).1, hj.isOpenMap.comp (h'.1 x).2⟩,
    fun x x' q hq q' hq' => hj.injective.eq_iff.trans (h'.2 x x' q hq q' hq')⟩

/-- The new solid tori of an exchange in the model, carried by a continuous injection into a
boundaryless smooth manifold and an open embedding of it, embed open solid tori. -/
theorem isOpenSolidTori_comp_of_isTubeExchange {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} {κ ν : ι → ℝ × ℂ → ℝ × ℂ} {F : ℝ × ℂ → ℝ × ℂ}
    (hF : IsTubeExchange o κ ν F) {j : ℝ × ℂ → W} (hj : Continuous j) (hinj : Function.Injective j)
    {ι₀ : W → M} (hι : IsOpenEmbedding ι₀) :
    IsOpenSolidTori fun x => (ι₀ ∘ j) ∘ ν x := by
  obtain ⟨-, -, -, hνs, -, hνinj, -⟩ := hF
  have h : IsOpenSolidTori fun x => j ∘ ν x := isOpenSolidTori_of_injective
    (fun p => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩)
    (fun x => hj.comp_continuousOn (hνs x).continuousOn)
    fun x x' q hq q' hq' => hinj.eq_iff.trans (hνinj x x' q hq q' hq')
  exact ⟨fun x => ⟨hι.continuous.comp_continuousOn (h.1 x).1, hι.isOpenMap.comp (h.1 x).2⟩,
    fun x x' q hq q' hq' => hι.injective.eq_iff.trans (h.2 x x' q hq q' hq')⟩

end FiniteTypeFoundations

end
