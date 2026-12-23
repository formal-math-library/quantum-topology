import Canon.AlgebraicTopology.KTheory.Basic

open Bundle Bundle.ComplexVectorBundle

namespace StableVectNoncompact

/-- The coordinates of `v ∈ ℂⁿ` as a sequence `ℕ → ℂ`, zero from `n` on.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
def seqOfFin (n : ℕ) (v : Fin n → ℂ) : ℕ → ℂ := fun i => if h : i < n then v ⟨i, h⟩ else 0

/-- The linear map `ℂⁿ → ℂᵐ` keeping the first `min n m` coordinates, padding by `0`.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
def finTrunc (n m : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun i : Fin m => if h : (i : ℕ) < n then LinearMap.proj ⟨i, h⟩ else 0

/-- The coordinates of `finTrunc n m v` are those of `v`, padded by zeros.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
theorem finTrunc_apply (n m : ℕ) (v : Fin n → ℂ) (i : Fin m) :
    finTrunc n m v i = seqOfFin n v i := by
  unfold finTrunc seqOfFin
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- `finTrunc n n` is the identity.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
theorem finTrunc_self (n : ℕ) (v : Fin n → ℂ) : finTrunc n n v = v := funext fun i => by
  rw [finTrunc_apply, seqOfFin, dif_pos i.isLt]

/-- The complex vector bundle over the discrete, non-compact `ℕ` with fibre `ℂⁿ` over `n` (total
space `⊆ ℕ × (ℕ → ℂ)`, coordinates padded by zeros); its rank `n` at `n` is unbounded, which no
bundle over a compact base has.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-con-bu. -/
noncomputable def natRankBundle : ComplexVectorBundle ℕ :=
  letI : TopologicalSpace (TotalSpace ℂ fun n : ℕ => Fin n → ℂ) :=
    TopologicalSpace.induced (fun p => (p.proj, seqOfFin p.proj p.snd)) inferInstance
  have hc : Topology.IsInducing fun p : TotalSpace ℂ (fun n : ℕ => Fin n → ℂ) =>
      (p.proj, seqOfFin p.proj p.snd) := Topology.IsInducing.induced _
  { E := fun n => Fin n → ℂ
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      refine ⟨Fin x → ℂ, inferInstance, inferInstance, inferInstance, {x},
        fun y => finTrunc y x, fun y => finTrunc x y, isOpen_discrete _, rfl, ?_, ?_, ?_, ?_⟩
      · rintro y (rfl : y = x) v
        rw [finTrunc_self, finTrunc_self]
      · rintro y (rfl : y = x) w
        rw [finTrunc_self, finTrunc_self]
      · refine ((continuous_fst.comp hc.continuous).prodMk
          (continuous_pi fun i => ?_)).continuousOn
        exact ((continuous_apply (i : ℕ)).comp (continuous_snd.comp hc.continuous)).congr
          fun p => (finTrunc_apply _ _ _ _).symm
      · have g : Continuous fun q : ℕ × (Fin x → ℂ) => (q.1, seqOfFin x q.2) :=
          continuous_fst.prodMk (continuous_pi fun i => by
            by_cases h : i < x
            · simp only [seqOfFin, dif_pos h]
              exact (continuous_apply _).comp continuous_snd
            · simp only [seqOfFin, dif_neg h]
              exact continuous_const)
        refine hc.continuousOn_iff.2 (g.continuousOn.congr ?_)
        rintro ⟨y, w⟩ ⟨(rfl : y = x), -⟩
        show (y, seqOfFin y (finTrunc y y w)) = (y, seqOfFin y w)
        rw [finTrunc_self] }

/-- The rank of `natRankBundle` at `n` is `n`.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-con-bu. -/
theorem finrank_natRankBundle (n : ℕ) : Module.finrank ℂ (natRankBundle.E n) = n :=
  Module.finrank_fin_fun ℂ

/-- The rank of `εⁿ` is `n` at every point.

See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203).
Catalogue: ht-con-bu. -/
theorem finrank_trivial {X : Type*} [TopologicalSpace X] (n : ℕ) (x : X) :
    Module.finrank ℂ ((trivial n : ComplexVectorBundle X).E x) = n :=
  Module.finrank_fin_fun ℂ

/-- The dropped assumption fails of the instance: the discrete space `ℕ` is not compact.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 203), where the
base space is assumed compact; that assumption fails for `ℕ`.
Catalogue: ht-con-bu. -/
theorem not_compactSpace_nat : ¬ CompactSpace ℕ := fun _ =>
  Set.infinite_univ (α := ℕ) isCompact_univ.finite_of_discrete

/-- Stable equivalence holds over the non-compact `ℕ`, between bundles of unbounded rank:
`natRankBundle ⊕ ε¹` is stably equivalent to `natRankBundle` (`(ν ⊕ ε¹) ⊕ ε⁰ ≅ ν ⊕ ε¹`, the ranks
`n + 1 + 0 = n + 1` at every `n`).
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
theorem stablyEquivalent_natRankBundle_whitneySum_trivial_one :
    (natRankBundle.whitneySum (trivial 1)).StablyEquivalent natRankBundle := by
  have e : Vect.mk ((natRankBundle.whitneySum (trivial 1)).whitneySum (trivial 0)) =
      Vect.mk (natRankBundle.whitneySum (trivial 1)) :=
    add_zero (Vect.mk (natRankBundle.whitneySum (trivial 1)))
  refine ⟨0, 1, fun n => ?_, Quotient.exact e⟩
  show Module.finrank ℂ ((Fin n → ℂ) × (Fin 1 → ℂ)) + 0 = Module.finrank ℂ (Fin n → ℂ) + 1
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- In `EU(ℕ)`, over the non-compact `ℕ`, the class of `natRankBundle` is the class of no trivial
bundle `εᵠ`: the difference of the ranks at `1` and at `0` is a stable invariant, `1` for
`natRankBundle` and `0` for `εᵠ`.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
theorem stableVect_natRankBundle_ne_trivial (q : ℕ) :
    (Quot.mk _ natRankBundle : StableVect ℕ) ≠ Quot.mk _ (trivial q) := by
  intro h
  let f : StableVect ℕ → ℤ := Quot.lift
    (fun ξ : ComplexVectorBundle ℕ =>
      (Module.finrank ℂ (ξ.E 1) : ℤ) - (Module.finrank ℂ (ξ.E 0) : ℤ))
    (fun ξ η ⟨a, b, hd, _⟩ => by
      have h0 := hd 0
      have h1 := hd 1
      omega)
  have e := congrArg f h
  change (Module.finrank ℂ (natRankBundle.E 1) : ℤ) -
      (Module.finrank ℂ (natRankBundle.E 0) : ℤ) =
    (Module.finrank ℂ ((trivial q : ComplexVectorBundle ℕ).E 1) : ℤ) -
      (Module.finrank ℂ ((trivial q : ComplexVectorBundle ℕ).E 0) : ℤ) at e
  rw [finrank_natRankBundle, finrank_natRankBundle, finrank_trivial, finrank_trivial] at e
  omega

/-- The printed case given back: over the compact point `Unit`, `ε¹ ∼ ε⁰`
(`ε¹ ⊕ ε⁰ ≅ ε⁰ ⊕ ε¹`).
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 204).
Catalogue: ht-con-bu. -/
theorem compactSpace_unit_and_stablyEquivalent_trivial_one_zero :
    CompactSpace Unit ∧ (trivial 1 : ComplexVectorBundle Unit).StablyEquivalent (trivial 0) :=
  ⟨inferInstance, 0, 1, fun x => by rw [finrank_trivial, finrank_trivial],
    Quotient.exact
      (add_comm (Vect.mk (trivial 1 : ComplexVectorBundle Unit)) (Vect.mk (trivial 0)))⟩

end StableVectNoncompact
