import Canon.AlgebraicGeometry.HodgeStructure.Polarization
import Canon.AlgebraicGeometry.HodgeStructure.PeriodDomain

noncomputable section

open TensorProduct Topology Manifold

namespace Complex

/-- The punctured polydisk `D₁^{*r} × D₁^s ⊆ ℂ^{r+s}`: the polydisk `|zᵢ| < 1` with the first `r`
coordinate hyperplanes `zᵢ = 0` removed (Milne's `D₁^{r×s}`).
See more: Milne, *Introduction to Shimura Varieties*, p. 39, footnote 26.
Catalogue: nt-not-notation-d1-r-d1-s-for-a-punctured-polydisk-product. -/
def puncturedPolydisk (r s : ℕ) : TopologicalSpace.Opens (Fin (r + s) → ℂ) where
  carrier := {z | (∀ i, ‖z i‖ < 1) ∧ ∀ i : Fin r, z (Fin.castAdd s i) ≠ 0}
  is_open' := by
    rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm
      continuous_const).inter (isOpen_iInter_of_finite fun i =>
        isOpen_ne_fun (continuous_apply _) continuous_const)

end Complex

namespace Submodule

/-- The topology of the Grassmannian `G_d(E)` on `Submodule K E`: the quotient topology of the
Stiefel space of linearly independent `d`-frames `e ∈ E^d` under `e ↦ span(e)`.
See more: Clay Math. Proc. 4 (Milne), §2, unnumbered, p. 285.
See more: Milne, *Introduction to Shimura Varieties*, p. 29, prose (preceding Theorem 2.14).
Catalogue: nt-con-parameter-space-s-d-t-of-hodge-structures-with-fixed-dimensi. -/
@[instance_reducible]
def grassmannTopology (K : Type*) {E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [TopologicalSpace E] (d : ℕ) : TopologicalSpace (Submodule K E) :=
  TopologicalSpace.coinduced
    (fun e : {e : Fin d → E // LinearIndependent K e} => span K (Set.range e.1)) inferInstance

end Submodule

namespace HodgeStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The parameter space `S(d, T)`: the Hodge structures `h` on `V` of weight `n` with
`dim V_h^{p,q} = d(p,q)` for all `p, q`, every `t ∈ T` a Hodge tensor for `h`, and `t₀` a
polarization of `h`.
See more: Clay Math. Proc. 4 (Milne), §2, unnumbered, p. 285.
See more: Milne, *Introduction to Shimura Varieties*, p. 29, prose (preceding Theorem 2.14).
Catalogue: nt-con-parameter-space-s-d-t-of-hodge-structures-with-fixed-dimensi. -/
def parameterSpace (n : ℤ) (d : ℤ × ℤ → ℕ)
    (T : Set (Σ r : ℕ, MultilinearMap ℝ (fun _ : Fin r => V) ℝ))
    (t₀ : LinearMap.BilinForm ℝ V) : Set (HodgeStructure ℝ V) :=
  {h | h.IsOfWeight n ∧ (∀ pq, Module.rank ℂ (h.component pq) = d pq) ∧
    (∀ t ∈ T, h.IsHodgeTensor t.2) ∧ h.IsPolarization n t₀}

/-- The topology of `S(d, T)`: induced by `h ↦ (V_h^{p,q})_{p,q} ∈ ∏_{p,q} G_{d(p,q)}(V(ℂ))`, each
factor with the Grassmann topology for the module topology of `V(ℂ)`.
See more: Clay Math. Proc. 4 (Milne), §2, unnumbered, p. 285.
See more: Milne, *Introduction to Shimura Varieties*, p. 29, prose (preceding Theorem 2.14).
Catalogue: nt-con-parameter-space-s-d-t-of-hodge-structures-with-fixed-dimensi. -/
instance parameterSpace.instTopologicalSpace (n : ℤ) (d : ℤ × ℤ → ℕ)
    (T : Set (Σ r : ℕ, MultilinearMap ℝ (fun _ : Fin r => V) ℝ))
    (t₀ : LinearMap.BilinForm ℝ V) : TopologicalSpace (parameterSpace n d T t₀) :=
  TopologicalSpace.induced (fun h pq => (h : HodgeStructure ℝ V).component pq)
    (@Pi.topologicalSpace (ℤ × ℤ) (fun _ => Submodule ℂ (ℂ ⊗[ℝ] V)) fun pq =>
      @Submodule.grassmannTopology ℂ _ _ _ _ (moduleTopology ℂ (ℂ ⊗[ℝ] V)) (d pq))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- `e₁, …, e_d : S → V(ℂ)` is a holomorphic frame of `F^p` on `U ⊆ S`: at every `s ∈ U` each
`φ ∘ eᵢ` (`φ` a `ℂ`-linear functional) is holomorphic and `e₁(s), …, e_d(s)` is a basis of `F_s^p`.
See more: Clay Math. Proc. 4 (Milne), §2, Variations of Hodge structures, unnumbered, p. 284.
See more: Milne, *Introduction to Shimura Varieties*, §Variations of Hodge structures, unnumbered,
p. 29.
Catalogue: nt-def-holomorphic-family-of-hodge-structures. -/
def IsHolomorphicFrame (h : S → HodgeStructure ℝ V) (p : ℤ) (U : Set S) {d : ℕ}
    (e : Fin d → S → ℂ ⊗[ℝ] V) : Prop :=
  ∀ s ∈ U, (∀ (i : Fin d) (φ : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ), MDifferentiableAt I 𝓘(ℂ) (fun t => φ (e i t)) s) ∧
    LinearIndependent ℂ (fun i => e i s) ∧
      Submodule.span ℂ (Set.range fun i => e i s) = (h s).filtration p

/-- A holomorphic family of Hodge structures of weight `n` on `V` over `S`: a continuous family
whose Hodge filtration `s ↦ F_s^•` is holomorphic, i.e. each `F_s^p` has holomorphic local frames
of a fixed size `d(p) = dim F_s^p`.
See more: Clay Math. Proc. 4 (Milne), §2, Variations of Hodge structures, unnumbered, p. 284.
See more: Milne, *Introduction to Shimura Varieties*, §Variations of Hodge structures, unnumbered,
p. 29.
Catalogue: nt-def-holomorphic-family-of-hodge-structures. -/
structure IsHolomorphicFamily (h : S → HodgeStructure ℝ V) (n : ℤ) : Prop
    extends IsContinuousFamily h n where
  /-- `F_s^p` has holomorphic frames of size `d(p)` near every point. -/
  exists_holomorphicFrame : ∀ p : ℤ, ∃ d : ℕ, ∀ s₀ : S, ∃ U ∈ 𝓝 s₀,
    ∃ e : Fin d → S → ℂ ⊗[ℝ] V, IsHolomorphicFrame I h p U e

/-- A variation of Hodge structures on `V` over `S`, `h_s` of weight `n(s)`: near every point `h` is
a holomorphic family of one weight satisfying Griffiths transversality
`dφ_s(T_s S) ⊆ ⊕_p Hom(F_s^p, F_s^{p-1}/F_s^p)`. The weight `n` is locally constant, `V_s^{p,q}`
has continuous local frames of locally chosen size, and near every point `F^p` has a holomorphic
frame `eᵢ` with `deᵢ(s) ∈ F_s^{p-1}`, i.e. `d(φ ∘ eᵢ)_s = 0` whenever `φ` kills `F_s^{p-1}`. So
the weight and the Hodge numbers are locally constant: on a non-connected `S` this is a variation
on each connected component. `IsVariationOfWeight` is the connected case.
See more: Clay Math. Proc. 4 (Milne), §2, Variations of Hodge structures, unnumbered, p. 284.
See more: Milne, *Introduction to Shimura Varieties*, §Variations of Hodge structures, unnumbered,
p. 29.
Catalogue: nt-def-variation-of-hodge-structures. -/
structure IsVariation (h : S → HodgeStructure ℝ V) (n : S → ℤ) : Prop where
  /-- The weight is locally constant: one weight on each connected component. -/
  isLocallyConstant : IsLocallyConstant n
  /-- Every `h_s` has weight `n(s)`. -/
  isOfWeight : ∀ s, (h s).IsOfWeight (n s)
  /-- `V_s^{p,q}` has continuous local frames, of a size that may change between components. -/
  exists_local_frame : ∀ (pq : ℤ × ℤ) (s₀ : S), ∃ d : ℕ, ∃ U ∈ 𝓝 s₀,
    ∃ e : Fin d → S → ℂ ⊗[ℝ] V,
      (∀ i, @ContinuousOn S (ℂ ⊗[ℝ] V) _ (moduleTopology ℂ (ℂ ⊗[ℝ] V)) (e i) U) ∧
      ∀ s ∈ U, LinearIndependent ℂ (fun i => e i s) ∧
        Submodule.span ℂ (Set.range fun i => e i s) = (h s).component pq
  /-- Griffiths transversality on holomorphic frames of `F^p`. -/
  griffiths : ∀ (p : ℤ) (s₀ : S), ∃ U ∈ 𝓝 s₀, ∃ (d : ℕ) (e : Fin d → S → ℂ ⊗[ℝ] V),
    IsHolomorphicFrame I h p U e ∧ ∀ s ∈ U, ∀ φ : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ,
      (∀ x ∈ (h s).filtration (p - 1), φ x = 0) → ∀ i, mfderiv I 𝓘(ℂ) (fun t => φ (e i t)) s = 0

/-- A variation of Hodge structures of weight `n` on all of `S` (the source's connected `S`): a
holomorphic family of weight `n`, so with one set of Hodge numbers on `S`, that is a variation of
Hodge structures. On a connected `S` every variation of Hodge structures is one.
See more: Clay Math. Proc. 4 (Milne), §2, Variations of Hodge structures, unnumbered, p. 284.
See more: Milne, *Introduction to Shimura Varieties*, §Variations of Hodge structures, unnumbered,
p. 29.
Catalogue: nt-def-variation-of-hodge-structures. -/
def IsVariationOfWeight (h : S → HodgeStructure ℝ V) (n : ℤ) : Prop :=
  IsHolomorphicFamily I h n ∧ IsVariation I h fun _ => n

end HodgeStructure
