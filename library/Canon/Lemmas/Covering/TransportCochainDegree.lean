/-
The singular cochain of a path transport and a group cochain, in every degree.
-/
import Canon.GroupCohomology.Cocycle
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.GroupCohomology.Cocycle
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The singular cochain of a path transport and a group cochain of any degree

A path transport `τ` on a space `X` with values in a group `G` sends a singular `n`-simplex of
`X` to the `n` transports along its edges from the vertex `i` to the vertex `i + 1`; this is the
simplicial map from the singular simplices of `X` to the nerve of `G` that `τ` defines.  A
function `ω` of `n` elements of `G` with values in a commutative group `A`, a cochain of degree
`n` of the standard complex of `G` with constant coefficients, pulls back along this map to a
singular `n`-cochain of `X`.

## Main definitions

* `PathTransport.cochain τ ω`: the singular `n`-cochain `s ↦ ω (τ e₀₁, …, τ e₍ₙ₋₁₎ₙ)`.

## Main results

* `PathTransport.singularCoboundary_cochain`: the singular coboundary of the cochain of `ω` is
  the cochain of the coboundary of `ω`: the pull-back is a map of complexes.
* `PathTransport.cochain_mem_singularCocycles`: the cochain of a group cocycle is a singular
  cocycle.
* `PathTransport.cochain_gauge_sub_mem_singularCoboundaries`: a gauge transformation changes
  the cochain of a group cocycle by a singular coboundary.  The proof uses the homotopy
  invariance of singular cohomology on the cylinder over `X`, where the two transports are the
  restrictions to the two ends of one transport.
* `PathTransport.cochain₃_eq_cochain`, `PathTransport.cochain_three`: in degree three this is
  the cochain `PathTransport.cochain₃` of a function of three arguments.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace PathTransport

open SingularSimplex AlgebraicTopology groupCohomology

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {A : Type w}

/-- The singular `n`-cochain of a path transport `τ` and a function `ω` of `n` group elements
with values in a commutative group `A`, written additively: its value on a singular
`n`-simplex is `ω` of the transports along the edges of the simplex from its vertex `i` to its
vertex `i + 1`, for `i = 0, …, n - 1`. -/
noncomputable def cochain {n : ℕ} (ω : (Fin n → G) → A) : singularCochain X (Additive A) n :=
  fun s => Additive.ofMul (ω fun i => τ.edgeValue s i.castSucc i.succ)

/-- The value of the cochain of a path transport on a singular simplex. -/
theorem cochain_apply {n : ℕ} (ω : (Fin n → G) → A) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    τ.cochain ω s = Additive.ofMul (ω fun i => τ.edgeValue s i.castSucc i.succ) :=
  rfl

/-- The cochain of a function of three arguments is the cochain of the function on triples. -/
theorem cochain₃_eq_cochain (ω : G → G → G → A) :
    τ.cochain₃ ω = τ.cochain fun g : Fin 3 → G => ω (g 0) (g 1) (g 2) :=
  rfl

/-- In degree three the cochain of a function on triples is the cochain of the function of
three arguments. -/
theorem cochain_three (ω : (Fin 3 → G) → A) :
    τ.cochain ω = τ.cochain₃ fun a b c => ω ![a, b, c] := by
  funext s
  rw [cochain_apply, cochain₃_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The edges of the face of a singular simplex opposite to its first vertex. -/
theorem edgeValue_δ_zero {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (k : Fin n) :
    τ.edgeValue ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) k.castSucc k.succ =
      τ.edgeValue s k.succ.castSucc k.succ.succ := by
  rw [edgeValue_δ, Fin.succAbove_zero, Fin.succ_castSucc]

/-- The transports along the consecutive edges of the face of a singular simplex opposite to its
vertex `j + 1` are those of the simplex with the entries `j` and `j + 1` multiplied together. -/
theorem edgeValue_δ_succ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (j : Fin (n + 1)) :
    (fun k : Fin n => τ.edgeValue ((TopCat.toSSet.obj (TopCat.of X)).δ j.succ s)
        k.castSucc k.succ) =
      Fin.contractNth j (· * ·) fun k : Fin (n + 1) => τ.edgeValue s k.castSucc k.succ := by
  funext k
  rw [edgeValue_δ]
  rcases lt_trichotomy (k : ℕ) (j : ℕ) with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
      Fin.succAbove_of_castSucc_lt _ _ (by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega),
      Fin.succ_castSucc]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h,
      Fin.succAbove_of_castSucc_lt _ _ (by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega)]
    rw [Fin.succ_castSucc, τ.edgeValue_mul]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
      Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega),
      Fin.succ_castSucc]

/-- The cochain of the image of a path transport under a group homomorphism `φ` is the cochain
of the transport for the pull-back of the function along `φ`. -/
theorem cochain_map {H : Type*} [Group H] (φ : G →* H) {n : ℕ} (ω : (Fin n → H) → A) :
    (τ.map φ).cochain ω = τ.cochain fun g => ω fun i => φ (g i) :=
  rfl

variable [CommGroup A]

/-- The singular coboundary of the cochain of a path transport and a group cochain `ω` is the
cochain of the transport and the coboundary of `ω`, for constant coefficients. -/
theorem singularCoboundary_cochain {n : ℕ} (ω : (Fin n → G) → A) :
    singularCoboundary ℤ X (Additive A) n (τ.cochain ω) =
      τ.cochain (mulCoboundaryOf (1 : G →* MulAut A) ω) := by
  funext s
  rw [singularCoboundary_apply_eq_sum, cochain_apply, ofMul_mulCoboundaryOf_one,
    Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, cochain_apply, edgeValue_δ_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [cochain_apply, τ.edgeValue_δ_succ s j, Fin.val_succ]

/-- The cochain of a path transport and a group cocycle, for constant coefficients, is a
singular cocycle. -/
theorem cochain_mem_singularCocycles {n : ℕ} {ω : (Fin n → G) → A}
    (hω : IsMulCocycleOf (1 : G →* MulAut A) ω) :
    τ.cochain ω ∈ singularCocyclesB ℤ X (Additive A) n := by
  rw [mem_singularCocycles_iff, singularCoboundary_cochain]
  funext s
  rw [cochain_apply, hω]
  rfl

/-- The cochain of a path transport and the coboundary of a group cochain is a singular
coboundary. -/
theorem cochain_mulCoboundaryOf_mem_singularCoboundaries {n : ℕ} (β : (Fin n → G) → A) :
    τ.cochain (mulCoboundaryOf (1 : G →* MulAut A) β) ∈
      singularCoboundariesB ℤ X (Additive A) (n + 1) :=
  mem_singularCoboundaries_succ_iff.2 ⟨_, τ.singularCoboundary_cochain β⟩

/-- The cochain of the pull-back of a path transport along a continuous map `f` is the pull-back
of the cochain of the transport. -/
theorem cochain_comap {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) {n : ℕ}
    (ω : (Fin n → G) → A) :
    (τ.comap f).cochain ω = singularCochainMap ℤ (Additive A) n f (τ.cochain ω) :=
  rfl

/-- The cochain of a pointwise product of group cochains is the sum of the cochains. -/
theorem cochain_mul {n : ℕ} (ω ω' : (Fin n → G) → A) :
    τ.cochain (ω * ω') = τ.cochain ω + τ.cochain ω' :=
  rfl

/-- The cochain of the trivial group cochain vanishes. -/
theorem cochain_one {n : ℕ} : τ.cochain (1 : (Fin n → G) → A) = 0 :=
  rfl

/-- A gauge transformation changes the cochain of a path transport and a group cocycle, for
constant coefficients, by a singular coboundary.  The two transports are the restrictions to
the two ends of the cylinder over the space of one transport, the pull-back of `τ` transformed
by the function that is `h` on the upper end and trivial elsewhere, and the two ends are
homotopic. -/
theorem cochain_gauge_sub_mem_singularCoboundaries {n : ℕ} {ω : (Fin n → G) → A}
    (hω : IsMulCocycleOf (1 : G →* MulAut A) ω) (h : X → G) :
    (τ.gauge h).cochain ω - τ.cochain ω ∈ singularCoboundariesB ℤ X (Additive A) n := by
  classical
  let π : C(X × unitInterval, X) := ContinuousMap.fst
  let i₀ : C(X, X × unitInterval) := ⟨fun x => (x, 0), by fun_prop⟩
  let i₁ : C(X, X × unitInterval) := ⟨fun x => (x, 1), by fun_prop⟩
  let k : X × unitInterval → G := fun p => if p.2 = 1 then h p.1 else 1
  let σ : PathTransport (X × unitInterval) G := (τ.comap π).gauge k
  have hid : τ.comap (ContinuousMap.id X) = τ :=
    ext' fun _ => τ.toFun_congr _ _ fun _ => rfl
  have h0 : σ.comap i₀ = τ := by
    change ((τ.comap π).comap i₀).gauge (k ∘ i₀) = τ
    rw [← comap_comp]
    have hk : k ∘ i₀ = fun _ => 1 := by
      funext x
      change (if (0 : unitInterval) = 1 then h x else 1) = 1
      rw [if_neg zero_ne_one]
    rw [hk, gauge_one]
    exact hid
  have h1 : σ.comap i₁ = τ.gauge h := by
    change ((τ.comap π).comap i₁).gauge (k ∘ i₁) = τ.gauge h
    rw [← comap_comp]
    have hk : k ∘ i₁ = h := by
      funext x
      change (if (1 : unitInterval) = 1 then h x else 1) = h x
      rw [if_pos rfl]
    rw [hk]
    exact congrArg (fun ρ : PathTransport X G => ρ.gauge h) hid
  let H : i₁.Homotopy i₀ :=
    { toFun := fun p => (p.2, unitInterval.symm p.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by
        change (x, unitInterval.symm 0) = (x, 1)
        rw [unitInterval.symm_zero]
      map_one_left := fun x => by
        change (x, unitInterval.symm 1) = (x, 0)
        rw [unitInterval.symm_one] }
  have key := singularCochainMap_sub_mem_singularCoboundaries ℤ (Additive A) n H
    ⟨σ.cochain ω, σ.cochain_mem_singularCocycles hω⟩
  rw [← h0, ← h1] at *
  exact key

end PathTransport
