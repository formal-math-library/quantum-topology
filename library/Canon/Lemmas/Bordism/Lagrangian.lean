/-
Lagrangian subspaces of the empty surface and of disjoint unions of surfaces.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Lagrangian subspaces of disjoint unions

The intersection form of a closed oriented surface is skew-symmetric, and alternating for real
coefficients.  The direct sum of two Lagrangian subspaces is a Lagrangian subspace of the first
cohomology of the disjoint union, and in a surface without points every subspace is Lagrangian.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Simplicial Opposite

universe u v w

namespace AlgebraicTopology

section Maps

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map of singular `n`-simplices induced by a continuous map `f`: a simplex `σ` goes to
`f ∘ σ`. -/
noncomputable abbrev singularSimplexMap (n : ℕ) (f : C(X, Y)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)

/-- The continuous map underlying the image of a simplex `σ` under `f` is `f ∘ σ`. -/
theorem toMap_singularSimplexMap (n : ℕ) (f : C(X, Y))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    SingularSimplex.toMap (singularSimplexMap n f σ) = f.comp (SingularSimplex.toMap σ) := rfl

/-- The faces of the image of a simplex are the images of its faces. -/
theorem δ_singularSimplexMap (n : ℕ) (f : C(X, Y)) (i : Fin (n + 2))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    (TopCat.toSSet.obj (TopCat.of Y)).δ i (singularSimplexMap (n + 1) f σ) =
      singularSimplexMap n f ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) :=
  (SSet.δ_naturality_apply _ _ _).symm

/-- An injective continuous map induces an injective map of singular simplices. -/
theorem singularSimplexMap_injective (n : ℕ) {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (singularSimplexMap n f) := by
  intro σ σ' h
  refine SingularSimplex.ext_toMap fun z => hf ?_
  exact congrArg (fun τ => SingularSimplex.toMap τ z) h

/-- The map of singular `n`-chains induced by a continuous map. -/
noncomputable def singularChainPush (n : ℕ) (f : C(X, Y)) :
    singularChain X n →ₗ[ℤ] singularChain Y n :=
  Finsupp.lmapDomain ℤ ℤ (singularSimplexMap n f)

/-- The image of the chain `a • σ` is `a • (f ∘ σ)`. -/
theorem singularChainPush_single (n : ℕ) (f : C(X, Y))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (a : ℤ) :
    singularChainPush n f (Finsupp.single σ a) = Finsupp.single (singularSimplexMap n f σ) a :=
  Finsupp.mapDomain_single

/-- The map of chains induced by a composition is the composition of the induced maps. -/
theorem singularChainPush_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (c : singularChain X n) :
    singularChainPush n (g.comp f) c = singularChainPush n g (singularChainPush n f c) := by
  simp only [singularChainPush, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  rfl

/-- The boundary of singular chains commutes with the maps induced by a continuous map. -/
theorem singularChainBoundary_singularChainPush (n : ℕ) (f : C(X, Y)) (c : singularChain X n) :
    singularChainBoundary Y n (singularChainPush n f c) =
      singularChainPush (n - 1) f (singularChainBoundary X n c) := by
  cases n with
  | zero => simp [singularChainBoundary]
  | succ m =>
    simp only [singularChainBoundary, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [singularChainPush, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (fun g => Finsupp.mapDomain g c)
      (funext fun σ => δ_singularSimplexMap m f i σ)

/-- The value of a cochain on the image of a chain is the value of the pulled back cochain on the
chain. -/
theorem linearCombination_singularChainPush {A : Type v} [AddCommGroup A] (n : ℕ) (f : C(X, Y))
    (φ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ → A) (c : singularChain X n) :
    Finsupp.linearCombination ℤ φ (singularChainPush n f c) =
      Finsupp.linearCombination ℤ (φ ∘ singularSimplexMap n f) c := by
  simp only [singularChainPush, Finsupp.lmapDomain_apply]
  exact Finsupp.linearCombination_mapDomain _ _ _

/-- A continuous map which sends `S` into `T` sends the chains carried by `S` to chains carried
by `T`. -/
theorem singularChainPush_mem_singularChainsIn (n : ℕ) (f : C(X, Y)) {S : Set X} {T : Set Y}
    (h : ∀ x ∈ S, f x ∈ T) {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) :
    singularChainPush n f c ∈ singularChainsIn Y T n := by
  obtain ⟨c', rfl⟩ := hc
  let g : C(S, T) := ⟨fun x => ⟨f x, h x x.2⟩, by fun_prop⟩
  refine ⟨singularChainPush n g c', ?_⟩
  change singularChainPush n ((ContinuousMap.id Y).restrict T) (singularChainPush n g c') =
    singularChainPush n f (singularChainPush n ((ContinuousMap.id X).restrict S) c')
  rw [← singularChainPush_comp, ← singularChainPush_comp]
  rfl

/-- A continuous map with values in `T` sends every chain to a chain carried by `T`. -/
theorem singularChainPush_mem_singularChainsIn_of_forall (n : ℕ) (f : C(X, Y)) {T : Set Y}
    (h : ∀ x, f x ∈ T) (c : singularChain X n) :
    singularChainPush n f c ∈ singularChainsIn Y T n := by
  let g : C(X, T) := ⟨fun x => ⟨f x, h x⟩, by fun_prop⟩
  refine ⟨singularChainPush n g c, ?_⟩
  change singularChainPush n ((ContinuousMap.id Y).restrict T) (singularChainPush n g c) =
    singularChainPush n f c
  rw [← singularChainPush_comp]
  rfl

end Maps

section Empty

variable {X : Type u} [TopologicalSpace X]

/-- A space without points has no singular simplices. -/
theorem isEmpty_singularSimplex [IsEmpty X] (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :=
  ⟨fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩

end Empty

section Sum

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of the first summand into a disjoint union, as a continuous map. -/
def _root_.ContinuousMap.sumInl : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩

/-- The inclusion of the second summand into a disjoint union, as a continuous map. -/
def _root_.ContinuousMap.sumInr : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩

/-- A singular simplex of a disjoint union lies in one of the two summands, because the standard
simplex is connected. -/
theorem exists_singularSimplexMap_inl_or_inr (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of (X ⊕ Y))) _⦋n⦌) :
    (∃ σ', singularSimplexMap n (ContinuousMap.sumInl : C(X, X ⊕ Y)) σ' = σ) ∨
      ∃ σ', singularSimplexMap n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) σ' = σ := by
  have : ConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.connectedSpace ((convex_stdSimplex ℝ (Fin (n + 1))).isConnected
      ⟨_, (stdSimplex.vertex (0 : Fin (n + 1))).2⟩)
  set g := SingularSimplex.toMap σ with hg
  have hclopen : IsClopen (g ⁻¹' Set.range (Sum.inl : X → X ⊕ Y)) :=
    ⟨isClosed_range_inl.preimage g.continuous, isOpen_range_inl.preimage g.continuous⟩
  rcases isClopen_iff.1 hclopen with h | h
  · right
    have hr : ∀ z, ∃ y, Sum.inr y = g z := by
      intro z
      have hz : z ∉ g ⁻¹' Set.range (Sum.inl : X → X ⊕ Y) := by
        rw [h]
        exact Set.notMem_empty z
      rcases hgz : g z with x | y
      · exact absurd ⟨x, hgz.symm⟩ hz
      · exact ⟨y, rfl⟩
    choose k hk using hr
    have hkc : Continuous k :=
      Topology.IsEmbedding.inr.continuous_iff.2 (by
        have : (Sum.inr : Y → X ⊕ Y) ∘ k = g := funext hk
        rw [this]; exact g.continuous)
    refine ⟨SingularSimplex.ofMap ⟨k, hkc⟩, SingularSimplex.ext_toMap fun z => ?_⟩
    rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
    exact hk z
  · left
    have hr : ∀ z, ∃ x, Sum.inl x = g z := by
      intro z
      have hz : z ∈ g ⁻¹' Set.range (Sum.inl : X → X ⊕ Y) := by
        rw [h]
        exact Set.mem_univ z
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, hx⟩
    choose k hk using hr
    have hkc : Continuous k :=
      Topology.IsEmbedding.inl.continuous_iff.2 (by
        have : (Sum.inl : X → X ⊕ Y) ∘ k = g := funext hk
        rw [this]; exact g.continuous)
    refine ⟨SingularSimplex.ofMap ⟨k, hkc⟩, SingularSimplex.ext_toMap fun z => ?_⟩
    rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
    exact hk z

/-- No singular simplex lies in both summands of a disjoint union. -/
theorem singularSimplexMap_inl_ne_inr (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (σ' : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    singularSimplexMap n (ContinuousMap.sumInl : C(X, X ⊕ Y)) σ ≠
      singularSimplexMap n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) σ' := by
  intro h
  have h' := congrArg (fun τ => SingularSimplex.toMap τ (stdSimplex.vertex 0)) h
  exact Sum.inl_ne_inr h'

end Sum

section Extension

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- The coboundary of the extension by zero of a cochain of the first summand of a disjoint union
is the extension by zero of its coboundary. -/
theorem singularCoboundary_extend_inl (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundary R (X ⊕ Y) A n
        (Function.extend (singularSimplexMap n (ContinuousMap.sumInl : C(X, X ⊕ Y))) φ 0) =
      Function.extend (singularSimplexMap (n + 1) (ContinuousMap.sumInl : C(X, X ⊕ Y)))
        (singularCoboundary R X A n φ) 0 := by
  have hinj : ∀ k,
      Function.Injective (singularSimplexMap k (ContinuousMap.sumInl : C(X, X ⊕ Y))) :=
    fun k => singularSimplexMap_injective k Sum.inl_injective
  funext σ
  rcases exists_singularSimplexMap_inl_or_inr (n + 1) σ with ⟨σ', rfl⟩ | ⟨σ', rfl⟩
  · rw [(hinj (n + 1)).extend_apply]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [δ_singularSimplexMap, (hinj n).extend_apply]
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨τ, hτ⟩
      exact singularSimplexMap_inl_ne_inr (n + 1) τ σ' hτ)]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [δ_singularSimplexMap, Function.extend_apply' _ _ _ (by
      rintro ⟨τ, hτ⟩
      exact singularSimplexMap_inl_ne_inr n τ _ hτ)]
    simp

/-- The coboundary of the extension by zero of a cochain of the second summand of a disjoint
union is the extension by zero of its coboundary. -/
theorem singularCoboundary_extend_inr (n : ℕ) (φ : singularCochain Y A n) :
    singularCoboundary R (X ⊕ Y) A n
        (Function.extend (singularSimplexMap n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) φ 0) =
      Function.extend (singularSimplexMap (n + 1) (ContinuousMap.sumInr : C(Y, X ⊕ Y)))
        (singularCoboundary R Y A n φ) 0 := by
  have hinj : ∀ k,
      Function.Injective (singularSimplexMap k (ContinuousMap.sumInr : C(Y, X ⊕ Y))) :=
    fun k => singularSimplexMap_injective k Sum.inr_injective
  funext σ
  rcases exists_singularSimplexMap_inl_or_inr (n + 1) σ with ⟨σ', rfl⟩ | ⟨σ', rfl⟩
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨τ, hτ⟩
      exact singularSimplexMap_inl_ne_inr (n + 1) σ' τ hτ.symm)]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [δ_singularSimplexMap, Function.extend_apply' _ _ _ (by
      rintro ⟨τ, hτ⟩
      exact singularSimplexMap_inl_ne_inr n _ τ hτ.symm)]
    simp
  · rw [(hinj (n + 1)).extend_apply]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [δ_singularSimplexMap, (hinj n).extend_apply]

/-- Every cohomology class of the first summand of a disjoint union extends by zero: it is the
restriction of a class of the union whose restriction to the second summand vanishes. -/
theorem singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero (n : ℕ)
    (c : singularCohomologyB R X A n) :
    ∃ b : singularCohomologyB R (X ⊕ Y) A n,
      singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y)) b = c ∧
        singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hφ : singularCoboundary R X A n φ.1 = 0 := φ.2
  have hψ :
      Function.extend (singularSimplexMap n (ContinuousMap.sumInl : C(X, X ⊕ Y))) φ.1 0 ∈
        singularCocyclesB R (X ⊕ Y) A n := by
    rw [singularCocyclesB, LinearMap.mem_ker, singularCoboundary_extend_inl, hφ]
    funext σ
    by_cases h : ∃ τ, singularSimplexMap (n + 1) (ContinuousMap.sumInl : C(X, X ⊕ Y)) τ = σ
    · obtain ⟨τ, rfl⟩ := h
      rw [(singularSimplexMap_injective (n + 1) Sum.inl_injective).extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
  refine ⟨Submodule.Quotient.mk ⟨_, hψ⟩, ?_, ?_⟩
  · rw [singularCohomologyB.map_mk]
    refine congrArg _ (Subtype.ext (funext fun σ => ?_))
    rw [coe_singularCocycleMap]
    exact (singularSimplexMap_injective n Sum.inl_injective).extend_apply _ _ _
  · rw [singularCohomologyB.map_mk]
    have h0 : singularCocycleMap R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) ⟨_, hψ⟩ = 0 := by
      refine Subtype.ext (funext fun σ => ?_)
      rw [coe_singularCocycleMap]
      exact Function.extend_apply' _ _ _ (by
        rintro ⟨τ, hτ⟩
        exact singularSimplexMap_inl_ne_inr n τ σ hτ)
    rw [h0]
    rfl

/-- Every cohomology class of the second summand of a disjoint union extends by zero: it is the
restriction of a class of the union whose restriction to the first summand vanishes. -/
theorem singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero (n : ℕ)
    (c : singularCohomologyB R Y A n) :
    ∃ b : singularCohomologyB R (X ⊕ Y) A n,
      singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b = c ∧
        singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y)) b = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hφ : singularCoboundary R Y A n φ.1 = 0 := φ.2
  have hψ :
      Function.extend (singularSimplexMap n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) φ.1 0 ∈
        singularCocyclesB R (X ⊕ Y) A n := by
    rw [singularCocyclesB, LinearMap.mem_ker, singularCoboundary_extend_inr, hφ]
    funext σ
    by_cases h : ∃ τ, singularSimplexMap (n + 1) (ContinuousMap.sumInr : C(Y, X ⊕ Y)) τ = σ
    · obtain ⟨τ, rfl⟩ := h
      rw [(singularSimplexMap_injective (n + 1) Sum.inr_injective).extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
  refine ⟨Submodule.Quotient.mk ⟨_, hψ⟩, ?_, ?_⟩
  · rw [singularCohomologyB.map_mk]
    refine congrArg _ (Subtype.ext (funext fun σ => ?_))
    rw [coe_singularCocycleMap]
    exact (singularSimplexMap_injective n Sum.inr_injective).extend_apply _ _ _
  · rw [singularCohomologyB.map_mk]
    have h0 : singularCocycleMap R A n (ContinuousMap.sumInl : C(X, X ⊕ Y)) ⟨_, hψ⟩ = 0 := by
      refine Subtype.ext (funext fun σ => ?_)
      rw [coe_singularCocycleMap]
      exact Function.extend_apply' _ _ _ (by
        rintro ⟨τ, hτ⟩
        exact singularSimplexMap_inl_ne_inr n σ τ hτ.symm)
    rw [h0]
    rfl

end Extension

section SumForm

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type w} [CommRing R]

/-- The orthogonal sum of two bilinear forms on the first cohomology of two spaces, as a form on
the first cohomology of their disjoint union: the sum of the pull-backs under the restrictions to
the two summands. -/
noncomputable def singularCohomologyB.sumForm
    (β₁ : LinearMap.BilinForm R (singularCohomologyB R X R 1))
    (β₂ : LinearMap.BilinForm R (singularCohomologyB R Y R 1)) :
    LinearMap.BilinForm R (singularCohomologyB R (X ⊕ Y) R 1) :=
  β₁.compl₁₂ (singularCohomologyB.map R R 1 ContinuousMap.sumInl)
      (singularCohomologyB.map R R 1 ContinuousMap.sumInl) +
    β₂.compl₁₂ (singularCohomologyB.map R R 1 ContinuousMap.sumInr)
      (singularCohomologyB.map R R 1 ContinuousMap.sumInr)

/-- The orthogonal sum of two forms, evaluated on two classes of the disjoint union. -/
theorem singularCohomologyB.sumForm_apply
    (β₁ : LinearMap.BilinForm R (singularCohomologyB R X R 1))
    (β₂ : LinearMap.BilinForm R (singularCohomologyB R Y R 1))
    (a b : singularCohomologyB R (X ⊕ Y) R 1) :
    singularCohomologyB.sumForm β₁ β₂ a b =
      β₁ (singularCohomologyB.map R R 1 ContinuousMap.sumInl a)
          (singularCohomologyB.map R R 1 ContinuousMap.sumInl b) +
        β₂ (singularCohomologyB.map R R 1 ContinuousMap.sumInr a)
          (singularCohomologyB.map R R 1 ContinuousMap.sumInr b) :=
  rfl

/-- If two forms are given on cocycles by the value of the cup product on chains `z₁` and `z₂`,
their orthogonal sum is given by the value of the cup product on the sum of the images of `z₁`
and `z₂` in the disjoint union. -/
theorem singularCohomologyB.sumForm_mk_mk
    {β₁ : LinearMap.BilinForm R (singularCohomologyB R X R 1)}
    {β₂ : LinearMap.BilinForm R (singularCohomologyB R Y R 1)}
    {z₁ : singularChain X (1 + 1)} {z₂ : singularChain Y (1 + 1)}
    (h₁ : ∀ φ ψ : singularCocyclesB R X R 1,
      β₁ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1) z₁)
    (h₂ : ∀ φ ψ : singularCocyclesB R Y R 1,
      β₂ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1) z₂)
    (φ ψ : singularCocyclesB R (X ⊕ Y) R 1) :
    singularCohomologyB.sumForm β₁ β₂ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1)
        (singularChainPush (1 + 1) (ContinuousMap.sumInl : C(X, X ⊕ Y)) z₁ +
          singularChainPush (1 + 1) (ContinuousMap.sumInr : C(Y, X ⊕ Y)) z₂) := by
  erw [singularCohomologyB.sumForm_apply]
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk,
    singularCohomologyB.map_mk, singularCohomologyB.map_mk, h₁, h₂, map_add,
    linearCombination_singularChainPush, linearCombination_singularChainPush]
  rfl

/-- If `L` and `L'` are their own orthogonals for two forms, the classes of the disjoint union
whose restrictions lie in `L` and in `L'` form a subspace which is its own orthogonal for the
orthogonal sum of the forms. -/
theorem singularCohomologyB.mem_comap_inl_inf_comap_inr_iff
    {β₁ : LinearMap.BilinForm R (singularCohomologyB R X R 1)}
    {β₂ : LinearMap.BilinForm R (singularCohomologyB R Y R 1)}
    {L : Submodule R (singularCohomologyB R X R 1)} {L' : Submodule R (singularCohomologyB R Y R 1)}
    (hL : ∀ a, a ∈ L ↔ ∀ b ∈ L, β₁ a b = 0) (hL' : ∀ a, a ∈ L' ↔ ∀ b ∈ L', β₂ a b = 0)
    (a : singularCohomologyB R (X ⊕ Y) R 1) :
    a ∈ L.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
        L'.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))) ↔
      ∀ b ∈ L.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
        L'.comap (singularCohomologyB.map R R 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y))),
        singularCohomologyB.sumForm β₁ β₂ a b = 0 := by
  simp only [Submodule.mem_inf, Submodule.mem_comap]
  refine ⟨fun ha b hb => ?_, fun h => ⟨(hL _).2 fun c hc => ?_, (hL' _).2 fun c hc => ?_⟩⟩
  · rw [singularCohomologyB.sumForm_apply, (hL _).1 ha.1 _ hb.1, (hL' _).1 ha.2 _ hb.2, add_zero]
  · obtain ⟨b, hb1, hb2⟩ :=
      singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero (Y := Y) R R 1 c
    have h0 := h b ⟨by rw [hb1]; exact hc, by rw [hb2]; exact L'.zero_mem⟩
    rw [singularCohomologyB.sumForm_apply, hb1, hb2, map_zero, add_zero] at h0
    exact h0
  · obtain ⟨b, hb1, hb2⟩ :=
      singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero (X := X) R R 1 c
    have h0 := h b ⟨by rw [hb2]; exact L.zero_mem, by rw [hb1]; exact hc⟩
    rw [singularCohomologyB.sumForm_apply, hb1, hb2, map_zero, zero_add] at h0
    exact h0

end SumForm

section Skew

variable {X : Type u} [TopologicalSpace X] {R : Type w} [CommRing R]

/-- The value of the coboundary of a cochain on a chain is the value of the cochain on the
boundary of the chain. -/
theorem linearCombination_singularCoboundary_eq {A : Type v} [AddCommGroup A] [Module R A]
    (n : ℕ) (φ : singularCochain X A n) (w : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ (singularCoboundary R X A n φ) w =
      Finsupp.linearCombination ℤ φ (singularChainBoundary X (n + 1) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s k =>
    simp only [singularChainBoundary, singularCoboundary_apply_eq_sum, LinearMap.sum_apply,
      LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum,
      map_zsmul, Finsupp.linearCombination_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The cup product of two singular `1`-cocycles with coefficients in a commutative ring is
skew-symmetric up to a coboundary: `φ ⌣ ψ + ψ ⌣ φ = -δ (φ ψ)`, where `φ ψ` is the product of the
values on each singular `1`-simplex. -/
theorem cochainCup_add_cochainCup_swap (φ ψ : singularCocyclesB R X R 1) :
    cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1 + cochainCup (LinearMap.mul R R) 1 1 ψ.1 φ.1 =
      -singularCoboundary R X R 1 (fun e => φ.1 e * ψ.1 e) := by
  funext s
  have hφ := congrFun (mem_singularCocycles_iff.1 φ.2) s
  have hψ := congrFun (mem_singularCocycles_iff.1 ψ.2) s
  rw [singularCoboundary_one_apply] at hφ hψ
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hφ hψ ⊢
  rw [TorusCup.cochainCup_one_one_apply, TorusCup.cochainCup_one_one_apply,
    singularCoboundary_one_apply, LinearMap.mul_apply', LinearMap.mul_apply']
  linear_combination (φ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) +
      φ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s)) * hψ +
    ψ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) * hφ

end Skew

end AlgebraicTopology

namespace Manifold

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']

/-- The target of the extended chart of `M ⊕ M'` at a point of the left summand is the target of
the extended chart of `M`. -/
theorem extChartAt_inl_target (x : M) :
    (extChartAt I (Sum.inl x : M ⊕ M')).target = (extChartAt I x).target := by
  have : Nonempty H := nonempty_of_chartedSpace x
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

/-- The target of the extended chart of `M ⊕ M'` at a point of the right summand is the target of
the extended chart of `M'`. -/
theorem extChartAt_inr_target (x : M') :
    (extChartAt I (Sum.inr x : M ⊕ M')).target = (extChartAt I x).target := by
  have : Nonempty H := nonempty_of_chartedSpace x
  simp [extChartAt, ChartedSpace.sum_chartAt_inr]

variable [IsManifold I 1 M] [IsManifold I 1 M']

/-- The sum of fundamental cycles of two oriented manifolds, pushed into their disjoint union, is
a fundamental cycle of the disjoint union. -/
theorem IsFundamentalCycle.sum {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    {z : singularChain M n} {z' : singularChain M' n}
    (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o' z') :
    IsFundamentalCycle (o.sum o')
      (singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z +
        singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z') := by
  obtain ⟨hn, hb, hloc⟩ := hz
  obtain ⟨-, hb', hloc'⟩ := hz'
  refine ⟨hn, ?_, ?_⟩
  · rw [map_add, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
    refine Submodule.add_mem _ (singularChainPush_mem_singularChainsIn _ _ ?_ hb)
      (singularChainPush_mem_singularChainsIn _ _ ?_ hb')
    · intro x hx
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inl ⟨x, hx, rfl⟩
    · intro x hx
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inr ⟨x, hx, rfl⟩
  · rintro (x | x) hx
    · have hx' : I.IsInteriorPoint x :=
        ModelWithCorners.isInteriorPoint_disjointUnion_left hx rfl
      obtain ⟨a, b, t₀, τ, w, u, c, hab, hbo, ht₀, hsum, hτ, hu, hw⟩ := hloc x hx'
      refine ⟨a, b, t₀, singularSimplexMap n ContinuousMap.sumInl τ,
        singularChainPush (n + 1) ContinuousMap.sumInl w,
        singularChainPush n ContinuousMap.sumInl u + singularChainPush n ContinuousMap.sumInr z',
        c, hab, hbo, ht₀, ?_, ?_, ?_, ?_⟩
      · rw [hsum]
        exact extChartAt_inl_apply.symm
      · intro t
        obtain ⟨h1, h2⟩ := hτ t
        refine ⟨by rw [extChartAt_inl_target]; exact h1, ?_⟩
        rw [extChartAt_inl_symm]
        change Sum.inl (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t) = _
        rw [h2]
        rfl
      · refine Submodule.add_mem _ (singularChainPush_mem_singularChainsIn _ _ ?_ hu)
          (singularChainPush_mem_singularChainsIn_of_forall _ _ ?_ _)
        · intro y hy
          simpa [ContinuousMap.sumInl] using hy
        · intro y
          simp [ContinuousMap.sumInr]
      · rw [singularChainBoundary_singularChainPush, hw]
        simp only [map_sub, singularChainPush_single]
        abel
    · have hx' : I.IsInteriorPoint x :=
        ModelWithCorners.isInteriorPoint_disjointUnion_right hx rfl
      obtain ⟨a, b, t₀, τ, w, u, c, hab, hbo, ht₀, hsum, hτ, hu, hw⟩ := hloc' x hx'
      refine ⟨a, b, t₀, singularSimplexMap n ContinuousMap.sumInr τ,
        singularChainPush (n + 1) ContinuousMap.sumInr w,
        singularChainPush n ContinuousMap.sumInl z + singularChainPush n ContinuousMap.sumInr u,
        c, hab, hbo, ht₀, ?_, ?_, ?_, ?_⟩
      · rw [hsum]
        exact extChartAt_inr_apply.symm
      · intro t
        obtain ⟨h1, h2⟩ := hτ t
        refine ⟨by rw [extChartAt_inr_target]; exact h1, ?_⟩
        rw [extChartAt_inr_symm]
        change Sum.inr (TopCat.toSSetObjEquiv (TopCat.of M') (op ⦋n⦌) τ t) = _
        rw [h2]
        rfl
      · refine Submodule.add_mem _ (singularChainPush_mem_singularChainsIn_of_forall _ _ ?_ _)
          (singularChainPush_mem_singularChainsIn _ _ ?_ hu)
        · intro y
          simp [ContinuousMap.sumInl]
        · intro y hy
          simpa [ContinuousMap.sumInr] using hy
      · rw [singularChainBoundary_singularChainPush, hw]
        simp only [map_sub, singularChainPush_single]
        abel

/-- On a manifold without boundary the boundary of a fundamental cycle vanishes. -/
theorem IsFundamentalCycle.boundary_eq_zero [BoundarylessManifold I M] {o : Orientation I M}
    {n : ℕ} {z : singularChain M n} (h : IsFundamentalCycle o z) :
    singularChainBoundary M n z = 0 := by
  obtain ⟨c, hc⟩ := h.2.1
  have hempty : IsEmpty ((TopCat.toSSet.obj (TopCat.of (I.boundary M))) _⦋n - 1⦌) := by
    refine ⟨fun s => ?_⟩
    exact Set.eq_empty_iff_forall_notMem.1 ModelWithCorners.Boundaryless.boundary_eq_empty _
      (SingularSimplex.toMap s (stdSimplex.vertex 0)).2
  rw [← hc, Subsingleton.elim c 0, map_zero]

end Manifold

namespace BordismB

/-- The intersection form of a closed oriented surface, with coefficients in a commutative ring,
is skew-symmetric. -/
theorem ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply
    {S : ClosedOrientedManifold 2} {R : Type*} [CommRing R]
    {β : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1)}
    (h : S.IsCupPairing (p := 1) (q := 1) R β) (a b : singularCohomologyB R S.carrier R 1) :
    β a b = -β b a := by
  obtain ⟨z, hz, hβ⟩ := h
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have hsum : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1) z +
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 ψ.1 φ.1) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1 +
        cochainCup (LinearMap.mul R R) 1 1 ψ.1 φ.1) z := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  have hneg : Finsupp.linearCombination ℤ
      (-singularCoboundary R S.carrier R 1 (fun e => φ.1 e * ψ.1 e)) z =
      -Finsupp.linearCombination ℤ
        (singularCoboundary R S.carrier R 1 (fun e => φ.1 e * ψ.1 e)) z := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.neg_apply, smul_neg,
      Finset.sum_neg_distrib]
  rw [hβ φ ψ, hβ ψ φ, eq_neg_iff_add_eq_zero, hsum, cochainCup_add_cochainCup_swap φ ψ, hneg,
    neg_eq_zero, linearCombination_singularCoboundary_eq 1 _ z, hz.boundary_eq_zero, map_zero]

/-- The intersection form of a closed oriented surface, with coefficients in a domain of
characteristic zero such as the real numbers, is alternating. -/
theorem ClosedOrientedManifold.IsCupPairing.isAlt
    {S : ClosedOrientedManifold 2} {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    {β : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1)}
    (h : S.IsCupPairing (p := 1) (q := 1) R β) : β.IsAlt := by
  intro a
  have h2 : (2 : R) * β a a = 0 := by
    have := h.apply_eq_neg_apply a a
    linear_combination this
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- In the first cohomology of a surface without points every subspace is Lagrangian for an
intersection form of the surface. -/
theorem ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_of_isEmpty
    (S : ClosedOrientedManifold 2) [IsEmpty S.carrier]
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      S.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB L := by
  have hempty : ∀ n, IsEmpty ((TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋n⦌) :=
    isEmpty_singularSimplex
  have hsub : Subsingleton (singularCohomologyB ℝ S.carrier ℝ 1) := by
    have := hempty 1
    unfold singularCohomologyB
    infer_instance
  refine ⟨0, ⟨0, ⟨?_, ?_, fun x => isEmptyElim x⟩, fun φ ψ => rfl⟩,
    LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun a => ?_⟩
  · simp
  · simp
  · rw [Subsingleton.elim a 0]
    simp

/-- The direct sum of two subspaces that are Lagrangian for intersection forms of two surfaces
is Lagrangian for an intersection form of the disjoint union. -/
theorem ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sum
    {S S' : ClosedOrientedManifold 2}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ S'.carrier ℝ 1)}
    (hL : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      S.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB L)
    (hL' : ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.carrier ℝ 1),
      S'.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB L') :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (S.sum S').carrier ℝ 1),
      (S.sum S').IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsLagrangianB (sumLagrangian L L') := by
  obtain ⟨β₁, h₁, hL⟩ := hL
  obtain ⟨β₂, h₂, hL'⟩ := hL'
  have hL₁ := hL.mem_iff h₁.isAlt
  have hL₂ := hL'.mem_iff h₂.isAlt
  obtain ⟨z₁, hz₁, hβ₁⟩ := h₁
  obtain ⟨z₂, hz₂, hβ₂⟩ := h₂
  exact ⟨singularCohomologyB.sumForm β₁ β₂,
    ⟨_, hz₁.sum hz₂, singularCohomologyB.sumForm_mk_mk hβ₁ hβ₂⟩,
    LinearMap.BilinForm.isLagrangian_of_forall_mem_iff
      (singularCohomologyB.mem_comap_inl_inf_comap_inr_iff hL₁ hL₂)⟩

end BordismB
