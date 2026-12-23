/-
Cohomology classes of the pieces of a gluing, their restrictions to the seam and their extensions.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Manifold.DeRhamMap
import Canon.FurtherTheorems.DeRhamCup
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.ZeroExtension

/-!
# Classes on the pieces of a gluing

Let `M` be glued from `M₁` and `M₂` along `Σ`.  The residual fields `a₁` and `b₂` restrict to `Σ`,
where they are paired by integration.  Classes on `M` restrict to the pieces, and classes on a piece
that vanish on `Σ` extend to `M` by zero.

## Main definitions

* `BVBFV.BoundaryGluing.seamA`, `seamB`: the restrictions `τ₁`, `τ₂` of classes to `Σ`.
* `BVBFV.BoundaryGluing.orthogonalA`, `orthogonalB`: the orthogonal complements of their images.
* `BVBFV.BoundaryGluing.unpairedA`, `unpairedB`: the classes that restrict to these complements.
* `BVBFV.BoundaryGluing.restrictA`, `restrictB`: restriction of classes from `M` to a piece.
* `BVBFV.BoundaryGluing.extendA`, `extendB`: extension of classes by zero from a piece to `M`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

namespace PolarisedManifold

/-- The restriction of classes relative to a part `s` of the boundary along a smooth map
`f : S → M`. -/
def restrictClass (P : PolarisedManifold n) (s : TopologicalSpace.Opens P.N)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
    [IsManifold (𝓡 n) ∞ S] (f : C^∞⟮𝓡 n, S; 𝓡∂ (n + 1), P.M⟯) (q : ℕ) :
    P.dirichletCohomology s q →ₗ[ℝ] Manifold.deRhamCohomology (𝓡 n) S q :=
  Manifold.deRhamCohomologyMap f q ∘ₗ Submodule.mapQ _ _
    { toFun := fun α => ⟨⟨α.1.1, α.1.2.1⟩, α.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } fun _ hα => by
    cases q with
    | zero => exact hα
    | succ q =>
      obtain ⟨η, hη⟩ := hα
      exact ⟨⟨η.1, η.2.1⟩, hη⟩

variable {P' P : PolarisedManifold n} {s' : TopologicalSpace.Opens P'.N}
  {s : TopologicalSpace.Opens P.N} {f : P'.M → P.M}

/-- The pull-back of relative forms along a smooth map `f : M' → M` that takes the part `s'` of the
boundary to the part `s`. -/
def pullbackForms (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hs : ∀ z ∈ (s' : Set P'.N), f (P'.incl z) ∈ P.incl '' s) (q : ℕ) :
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q →ₗ[ℝ]
      Manifold.relativeForms (𝓡∂ (n + 1)) P'.M (𝓡 n) P'.incl s' q where
  toFun α := ⟨Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f α.1,
    Manifold.LocalCohomology.pullback_mem_relativeForms P'.smooth_incl P'.incl_spec.2.1
      P'.incl_spec.2.2 P'.incl_spec.1.injective s'.2 P.smooth_incl P.incl_spec.2.1.subset
      P.incl_spec.2.2 hf hs α.2⟩
  map_add' α β := Subtype.ext (Manifold.pullback_add f α.1 β.1)
  map_smul' c α := Subtype.ext (Manifold.pullback_smul f c α.1)

/-- The pull-back of relative classes along such a map. -/
def pullbackClass (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hs : ∀ z ∈ (s' : Set P'.N), f (P'.incl z) ∈ P.incl '' s) (q : ℕ) :
    P.dirichletCohomology s q →ₗ[ℝ] P'.dirichletCohomology s' q :=
  Submodule.mapQ _ _ ((pullbackForms hf hs q).restrict fun α hα => LinearMap.mem_ker.2 <|
      (Manifold.extDeriv_pullback α.2.1 hf).trans <| by
        rw [show Manifold.extDeriv (𝓡∂ (n + 1)) α.1 = 0 from hα, Manifold.pullback_zero])
    fun α hα => by
      show Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f α.1.1 ∈
        Manifold.relativeExactForms (𝓡∂ (n + 1)) P'.M (𝓡 n) P'.incl s' q
      cases q with
      | zero =>
        rw [show α.1.1 = 0 from (Submodule.mem_bot ℝ).1 hα, Manifold.pullback_zero]
        exact zero_mem _
      | succ q =>
        obtain ⟨η, hη⟩ := hα
        exact ⟨pullbackForms hf hs q η, (Manifold.extDeriv_pullback η.2.1 hf).trans
          (congrArg (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f) hη)⟩

end PolarisedManifold

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

namespace BoundaryGluing

/-- The restriction `τ₁ : H(M₁, ∂₁M₁) → H(Σ)` of classes to the seam. -/
def seamA (p : ℕ) : P₁.cohomologyA p →ₗ[ℝ] Manifold.deRhamCohomology (𝓡 n) G.S p :=
  P₁.restrictClass _ (P₁.smooth_incl.comp G.seam₁_spec.1).toContMDiffMap p

/-- The restriction `τ₂ : H(M₂, ∂₂M₂) → H(Σ)` of classes to the seam. -/
def seamB (q : ℕ) : P₂.cohomologyB q →ₗ[ℝ] Manifold.deRhamCohomology (𝓡 n) G.S q :=
  P₂.restrictClass _ (P₂.smooth_incl.comp G.seam₂_spec.1).toContMDiffMap q

/-- The integral over the seam of a class of forms, zero unless they have top degree. -/
def seamIntegral (m : ℕ) : Manifold.deRhamCohomology (𝓡 n) G.S m →ₗ[ℝ] ℝ :=
  Submodule.liftQ _
    { toFun := fun α => Manifold.integral (𝓡 n) G.seamOrientation α.1.1
      map_add' := fun α β => by
        by_cases h : m = n
        · subst h
          exact CechDeRham.integral_add _ α.1.2 β.1.2
        · simp [Manifold.integral, h]
      map_smul' := fun c α => by
        by_cases h : m = n
        · subst h
          exact CechDeRham.integral_smul _ α.1.2 c
        · simp [Manifold.integral, h] } fun α hα => by
    show Manifold.integral (𝓡 n) G.seamOrientation α.1.1 = 0
    by_cases h : m = n
    swap
    · simp [Manifold.integral, h]
    subst h
    cases m with
    | zero =>
      rw [show α.1.1 = 0 from (Submodule.mem_bot ℝ).1 hα]
      exact CechDeRham.integral_zero _
    | succ m =>
      obtain ⟨η, hη⟩ := hα
      rw [show α.1.1 = Manifold.extDeriv (𝓡 (m + 1)) η.1 from hη.symm]
      exact Manifold.integral_extDeriv_eq_zero _ finrank_euclideanSpace_fin.symm η.2

/-- The Poincaré pairing `∫_Σ β ∧ α` of the classes on the seam. -/
def poincare (q p : ℕ) : Manifold.deRhamCohomology (𝓡 n) G.S q →ₗ[ℝ]
    Manifold.deRhamCohomology (𝓡 n) G.S p →ₗ[ℝ] ℝ :=
  (FurtherTheorems.DeRhamCup.wedgeClass (𝓡 n) G.S q p).compr₂ (G.seamIntegral (q + p))

/-- The orthogonal complement `L₂^⊥` of the image of `τ₂`. -/
def orthogonalA (p : ℕ) : Submodule ℝ (Manifold.deRhamCohomology (𝓡 n) G.S p) :=
  ⨅ (q) (y), LinearMap.ker (G.poincare q p (G.seamB q y))

/-- The orthogonal complement `L₁^⊥` of the image of `τ₁`. -/
def orthogonalB (q : ℕ) : Submodule ℝ (Manifold.deRhamCohomology (𝓡 n) G.S q) :=
  ⨅ (p) (x), LinearMap.ker ((G.poincare q p).flip (G.seamA p x))

/-- The restriction `H(M, ∂₁M) → H(M₁, ∂₁M₁)` of classes to the first piece. -/
def restrictA (p : ℕ) : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p :=
  PolarisedManifold.pullbackClass G.contMDiff_fold_inl G.fold_inl_mem_aPart p

/-- The restriction `H(M, ∂₂M) → H(M₂, ∂₂M₂)` of classes to the second piece. -/
def restrictB (q : ℕ) : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q :=
  PolarisedManifold.pullbackClass G.contMDiff_fold_inr G.fold_inr_mem_bPart q

/-- **Extension by zero** `H(M₂, ∂₁M₂) → H(M, ∂₁M)`: when a closed form on `M` vanishes on the first
piece, the class of its restriction to the second is extended to its class. -/
def extendA (p : ℕ) : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p :=
  Classical.choose (p := fun κ : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p =>
    ∀ (α : P.closedA p) (α₂ : P₂.closedA p),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
      α₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
      κ (P₂.classA p α₂) = P.classA p α) (G.exists_classExtensionA p)

/-- **Extension by zero** `H(M₁, ∂₂M₁) → H(M, ∂₂M)`: when a closed form on `M` vanishes on the second
piece, the class of its restriction to the first is extended to its class. -/
def extendB (q : ℕ) : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q :=
  Classical.choose (p := fun κ : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q =>
    ∀ (β : P.closedB q) (β₁ : P₁.closedB q),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
      β₁.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
      κ (P₁.classB q β₁) = P.classB q β) (G.exists_classExtensionB q)

/-- The classes `H(M₁, ∂₁M₁)'` whose restriction to the seam is in `L₁ ∩ L₂^⊥`. -/
def unpairedA (p : ℕ) : Submodule ℝ (P₁.cohomologyA p) :=
  (G.orthogonalA p).comap (G.seamA p)

/-- The classes `H(M₂, ∂₂M₂)'` whose restriction to the seam is in `L₁^⊥ ∩ L₂`. -/
def unpairedB (q : ℕ) : Submodule ℝ (P₂.cohomologyB q) :=
  (G.orthogonalB q).comap (G.seamB q)

end BoundaryGluing

end BVBFV
