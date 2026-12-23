/-
The graph sum of Givental's action does not depend on the basis at the edges.
-/
import Canon.AlgebraicGeometry.Moduli.GiventalAction
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph

/-!
# The graph term in two bases

For classes that are multilinear at every vertex, the class of a stable graph in the action of an
`R`-matrix is the same in every basis: a change of basis at the half-edges is undone by the
change of the coordinates of the edge series.

## Main results

* `ModuliIntersectionData.graphTerm_eq_of_basis`: independence of the basis.
-/

open Finset TensorProduct

noncomputable section

namespace ModuliIntersectionData

universe u

variable {M : ModuliIntersectionData.{u}} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {r r' : ℕ}

omit [FiniteDimensional ℂ V] in
/-- The coordinates of a tensor in a second basis. -/
theorem sum_tensor_repr_mul (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V)
    (t : V ⊗[ℂ] V) (j j' : Fin r') :
    ∑ i : Fin r × Fin r,
        (b.tensorProduct b).repr t i * (b'.repr (b i.1) j * b'.repr (b i.2) j') =
      (b'.tensorProduct b').repr t (j, j') := by
  conv_rhs => rw [← (b.tensorProduct b).sum_repr t, map_sum]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_apply',
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm (b'.repr _ j')]

omit [FiniteDimensional ℂ V] in
/-- A sum over colourings of half-edges, for any expression that is multilinear in the vectors at
the half-edges, is the same in two bases. -/
theorem sum_edge_contraction_eq {A : Type*} [AddCommGroup A] [Module ℂ A] {E : ℕ}
    (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V) (t : Fin E → V ⊗[ℂ] V)
    (Φ : MultilinearMap ℂ (fun _ : Fin E × Bool => V) A) :
    ∑ i : Fin E × Bool → Fin r,
        (∏ e, (b.tensorProduct b).repr (t e) (i (e, false), i (e, true))) • Φ (fun h => b (i h)) =
      ∑ j : Fin E × Bool → Fin r',
        (∏ e, (b'.tensorProduct b').repr (t e) (j (e, false), j (e, true))) •
          Φ fun h => b' (j h) := by
  classical
  let φ : (Fin E × Bool → Fin r) ≃ (Fin E → Fin r × Fin r) :=
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd _)
  have hexp : ∀ i : Fin E × Bool → Fin r, Φ (fun h => b (i h)) =
      ∑ j : Fin E × Bool → Fin r', (∏ h, b'.repr (b (i h)) (j h)) • Φ fun h => b' (j h) := by
    intro i
    conv_lhs => rw [show (fun h => b (i h)) = fun h => ∑ k, b'.repr (b (i h)) k • b' k from
      funext fun h => (b'.sum_repr _).symm]
    rw [Φ.map_sum]
    exact Finset.sum_congr rfl fun j _ => Φ.map_smul_univ _ _
  simp only [hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • Φ fun h => b' (j h)) ?_
  simp only [← sum_tensor_repr_mul b b', Fintype.prod_sum]
  refine Fintype.sum_equiv φ _ _ fun i => ?_
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by simp [φ, Equiv.boolArrowEquivProd, mul_comm]

/-- **The term of a graph does not depend on the basis**, for a family that is multilinear at
every vertex of the graph. -/
theorem graphTerm_eq_of_basis {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) (R : RMatrix η)
    (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V) (Θ : M.ClassFamily V)
    {g n : ℕ} (Γ : StableGraph g n)
    (hΘ : ∀ w, ∃ W : MultilinearMap ℂ (fun _ : Fin (Γ.valence w) => V)
      (ComplexCohomology (M.space (Γ.genus w) (Γ.valence w))),
        ∀ x, Θ (Γ.genus w) (Γ.valence w) x = W x)
    (v : Fin n → V) :
    M.graphTerm hη R b Θ Γ v = M.graphTerm hη R b' Θ Γ v := by
  classical
  choose W hW using hΘ
  refine Finset.sum_congr rfl fun k _ => ?_
  let π : ∀ w, C((∀ w, M.space (Γ.genus w) (Γ.valence w)),
      M.space (Γ.genus w) (Γ.valence w)) := fun w => ⟨fun x => x w, continuous_apply w⟩
  let vec : (Fin Γ.numEdges × Bool → V) → Γ.Slot → V := fun x =>
    Sum.elim (fun l => R.invCoeff (k (.inl l)) (v l)) x
  let F : (Fin Γ.numEdges × Bool → V) → ∀ w,
      ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) := fun x w =>
    ComplexCohomology.pullback (π w) (W w (fun a => vec x (Γ.slot w a)) *
      (List.ofFn fun a : Fin (Γ.valence w) => M.psiClass a ^ (k (Γ.slot w a) : ℕ)).prod)
  -- a half-edge occurs at one place of one vertex, and there the factor is linear
  have hupd : ∀ (x : Fin Γ.numEdges × Bool → V) h, ∃ (w₀ : Fin Γ.numVertices)
      (L : V →ₗ[ℂ] ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w))),
      ∀ y, F (Function.update x h y) = Function.update (F x) w₀ (L y) := by
    intro x h
    obtain ⟨⟨w₀, a₀⟩, hw₀⟩ := (StableMappingClass.Moduli.bijective_slot Γ).2 (.inr h)
    dsimp only at hw₀
    have hne : ∀ w a, (⟨w, a⟩ : Σ w, Fin (Γ.valence w)) ≠ ⟨w₀, a₀⟩ → ∀ y,
        vec (Function.update x h y) (Γ.slot w a) = vec x (Γ.slot w a) := by
      intro w a hwa y
      rcases hs : Γ.slot w a with l | h'
      · rfl
      · refine Function.update_of_ne (fun e => hwa ?_) _ _
        exact (StableMappingClass.Moduli.bijective_slot Γ).1
          (show Γ.slot w a = Γ.slot w₀ a₀ by rw [hs, hw₀, e])
    refine ⟨w₀, (ComplexCohomology.pullback (π w₀)).toLinearMap.comp
      ((LinearMap.mulRight ℂ (List.ofFn fun a : Fin (Γ.valence w₀) =>
          M.psiClass a ^ (k (Γ.slot w₀ a) : ℕ)).prod).comp
        ((W w₀).toLinearMap (fun a => vec x (Γ.slot w₀ a)) a₀)), fun y => funext fun w => ?_⟩
    rcases eq_or_ne w w₀ with rfl | hw
    · rw [Function.update_self]
      show ComplexCohomology.pullback (π w) (W w _ * _) =
        ComplexCohomology.pullback (π w) (W w _ * _)
      refine congrArg (fun z => ComplexCohomology.pullback (π w) (z * _))
        (congrArg (W w) (funext fun a => ?_))
      rcases eq_or_ne a a₀ with rfl | ha
      · rw [Function.update_self, hw₀]
        exact Function.update_self h y x
      · rw [Function.update_of_ne ha]
        exact hne w a (fun e => ha (eq_of_heq (Sigma.mk.inj e).2)) y
    · rw [Function.update_of_ne hw]
      simp only [F]
      rw [funext fun a => hne w a (fun e => hw (congrArg Sigma.fst e)) y]
  let P := MultilinearMap.mkPiAlgebraFin ℂ Γ.numVertices
    (ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)))
  let Φ : MultilinearMap ℂ (fun _ : Fin Γ.numEdges × Bool => V)
      (ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w))) :=
    { toFun := fun x => P (F x)
      map_update_add' := fun {inst} x h y z => by
        obtain ⟨w₀, L, hL⟩ := hupd x h
        have hL' : ∀ y, F (Function.update x h y) = Function.update (F x) w₀ (L y) := fun y => by
          convert hL y
        simp only [hL', map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun {inst} x h c y => by
        obtain ⟨w₀, L, hL⟩ := hupd x h
        have hL' : ∀ y, F (Function.update x h y) = Function.update (F x) w₀ (L y) := fun y => by
          convert hL y
        simp only [hL', map_smul, MultilinearMap.map_update_smul] }
  have hterm : ∀ x : Fin Γ.numEdges × Bool → V,
      (List.ofFn fun w => ComplexCohomology.pullback (π w)
        (Θ (Γ.genus w) (Γ.valence w) (fun a => vec x (Γ.slot w a)) *
          (List.ofFn fun a : Fin (Γ.valence w) =>
            M.psiClass a ^ (k (Γ.slot w a) : ℕ)).prod)).prod = Φ x := fun x => by
    simp only [hW]
    exact (MultilinearMap.mkPiAlgebraFin_apply (R := ℂ) _).symm
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((sum_edge_contraction_eq b b' (fun e => R.edgeCoeff hη (k (.inr (e, false)))
      (k (.inr (e, true)))) Φ).trans (Finset.sum_congr rfl fun i _ => ?_))
  · exact congrArg _ (hterm fun h => b (i h))
  · exact congrArg _ (hterm fun h => b' (i h)).symm

end ModuliIntersectionData

end
