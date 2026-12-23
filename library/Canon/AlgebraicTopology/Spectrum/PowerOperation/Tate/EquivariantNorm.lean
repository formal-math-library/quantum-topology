import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal

/-!
# The norm map of an `E∞`-ring with an action of a finite group

An `E∞`-ring `R` with an action of a group `G` has a norm map `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ gⱼ(rⱼ)`, where `G`
permutes the `n` factors freely and transitively and `gⱼ` is the element that takes a fixed place to
the place `j`.

## Main definitions

* `ComplementaryLemmas.CommAlgebraStructure`: an `E∞`-ring structure on an object with an action.
* `ComplementaryLemmas.IsEquivariantNorm`: the norm map.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet

noncomputable section

namespace ComplementaryLemmas

variable {O : SSet.{u}} (q : O ⟶ finPointedNerve.{u}) {B : SSet.{u}}

/-- The underlying object `A(⟨1⟩)` of a commutative algebra `A` of `q`. -/
def commAlgebraForget :
    (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u}) ⟶ underlyingCategory q :=
  (operadAlgebras (𝟙 finPointedNerve.{u}) q).ι ≫
    relativeFunctorSpace.eval (𝟙 _) q (finStarVertex 1)

/-- An `E∞`-ring structure on a functor `X : B ⟶ C` to the underlying ∞-category `C` of `q`: a
functor from `B` to the commutative algebras of `q` whose underlying functor is `X`.  For `B = BG`
the functor `X` is an object with an action of `G`, which then acts by maps of `E∞`-rings. -/
class CommAlgebraStructure (X : ((ihom B).obj (underlyingCategory q)) _⦋0⦌) where
  /-- The functor to the commutative algebras. -/
  algebra : B ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})
  algebra_forget : algebra ≫ commAlgebraForget q = homOfVertex X

variable {q}

/-- The functor `(⟨n⟩, b) ↦ (A_b, …, A_b)` of a functor `b ↦ A_b` to the commutative algebras of
`q`.  On the maps `⟨m⟩ ⟶ ⟨n⟩` it multiplies. -/
def commAlgebraFamily
    (A : B ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})) :
    finPointedNerve.{u} ⊗ B ⟶ O :=
  uncurry (A ≫ (operadAlgebras (𝟙 finPointedNerve.{u}) q).ι ≫ pullback.fst _ _)

/-- `norm : R ⊗ ⋯ ⊗ R ⟶ A` is the *norm map* `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ gⱼ(rⱼ)` of an `E∞`-ring `A` with an
action of `G`.  Here `R` is `A` without its action, `G` permutes the `n` factors through `ρ`, and
`gⱼ` takes the place `i` to the place `j`.  In the source this action on the places is free and
transitive, so that the `gⱼ` are determined.

The composite `(R, …, R) ⟶ R ⊗ ⋯ ⊗ R ⟶ A` with `norm`, in `τ`, is the composite of an equivariant
map `u : (R, …, R) ⟶ (A, …, A)` and the multiplication of `A`, in `σ`.  The group acts on
`(R, …, R)` by permuting the entries, and on `(A, …, A)` by its action on `A` as well.  The
component of `u` at the place `i` is the identity, by `ω`, so its component at the place `ρ(g) i` is
the action of `g`. -/
class IsEquivariantNorm {G : Type u} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)}
    (P : EquivariantTensorProduct q ρ fun _ => 𝟙 (underlyingCategory q)) (i : Fin n)
    (A : nerve (SingleObj G) ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u}))
    (norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory q) : Prop where
  exists_factorisation :
    let B := nerve (SingleObj G)
    let R := (A ≫ commAlgebraForget q).app _ (baseVertex G)
    let fold := (lift (𝟙 B) (const R) ▷ Δ[1]) ≫ P.foldTransport
    ∃ (σ τ : B ⊗ Δ[2] ⟶ O) (ω : O _⦋2⦌),
      (B ◁ stdSimplex.δ 2) ≫ σ ≫ q = fst B Δ[1] ≫ permNerveMap ρ ∧
      (B ◁ stdSimplex.δ 0) ≫ σ = lift (fold ≫ q) (fst B Δ[1]) ≫ commAlgebraFamily A ∧
      (B ◁ stdSimplex.δ 2) ≫ τ = fold ∧
      (B ◁ stdSimplex.δ 0) ≫ τ = norm ≫ underlyingι q ∧
      (B ◁ stdSimplex.δ 1) ≫ σ = (B ◁ stdSimplex.δ 1) ≫ τ ∧
      faceOf 2 ω =
        yonedaEquiv (lift (const (baseVertex G)) (𝟙 Δ[1]) ≫ (B ◁ stdSimplex.δ 2) ≫ σ) ∧
      faceOf 0 ω = yonedaEquiv (lift (yonedaEquiv.symm (finStarEdge (FinPointed.proj n i)))
        (const (baseVertex G)) ≫ commAlgebraFamily A) ∧
      faceOf 1 ω = yonedaEquiv (lift (const R) (𝟙 Δ[1]) ≫ P.componentTransport i)

/-! ### The trivial symmetric monoidal ∞-category

In the symmetric monoidal ∞-category `𝟙 : N(Fin∗) ⟶ N(Fin∗)` with one object, this object is an
`E∞`-ring and its only map is the norm map. -/

/-- The values of a commutative algebra lie over the finite pointed sets. -/
theorem commAlgebraFamily_proj
    (A : B ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})) :
    commAlgebraFamily A ≫ q = fst _ _ := by
  have h (v : Δ[0] ⟶ (ihom finPointedNerve.{u}).obj finPointedNerve.{u}) :
      const (X := B) (yonedaEquiv v) = stdSimplex.isTerminalObj₀.from B ≫ v := by
    rw [← comp_const (stdSimplex.isTerminalObj₀.from B), ← yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  rw [commAlgebraFamily, ← uncurry_natural_right, Category.assoc, Category.assoc,
    pullback.condition, comp_const, comp_const, comp_const, h, uncurry_natural_left,
    uncurry_curry, whiskerLeft_fst_assoc, Category.comp_id]

/-- The underlying ∞-category of the identity is a point. -/
theorem hom_underlyingCategory_id_ext {K : SSet.{u}}
    (f g : K ⟶ underlyingCategory (𝟙 finPointedNerve.{u})) : f = g := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h (f : K ⟶ underlyingCategory (𝟙 finPointedNerve.{u})) :
      f ≫ pullback.fst _ _ = f ≫ pullback.snd _ _ ≫ const (finStarVertex 1) := by
    rw [← pullback.condition, Category.comp_id]
  rw [h f, h g, comp_const, comp_const, comp_const]

/-- Over the identity every functor is an algebra. -/
theorem operadAlgebras_id_id :
    operadAlgebras (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u}) = ⊤ := by
  refine top_unique (le_sSup fun s _ e he => ?_)
  have h : relativeFunctorSpace.toHom s ≫ 𝟙 finPointedNerve.{u} = 𝟙 _ := by
    have hc := congrArg (fun φ => yonedaEquiv.symm s ≫ φ) (pullback.condition
      (f := (ihom finPointedNerve.{u}).map (𝟙 finPointedNerve.{u}))
      (g := const (X := Δ[0]) (yonedaEquiv (curry (fst finPointedNerve.{u} Δ[0] ≫ 𝟙 _)))))
    simp only [← Category.assoc, yonedaEquiv_symm_comp, comp_const] at hc
    rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
      yonedaEquiv_symm_comp, hc, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_curry,
      lift_fst_assoc, Category.comp_id]
  rwa [← Category.comp_id (relativeFunctorSpace.toHom s), h]

instance (X : ((ihom B).obj (underlyingCategory (𝟙 finPointedNerve.{u}))) _⦋0⦌) :
    CommAlgebraStructure (𝟙 finPointedNerve.{u}) X where
  algebra := Subcomplex.lift (pullback.lift (const (yonedaEquiv (curry (fst _ Δ[0] ≫ 𝟙 _))))
    (stdSimplex.isTerminalObj₀.from B) (by
      rw [(ihom _).map_id, Category.comp_id, comp_const]))
    (operadAlgebras_id_id.{u}.symm ▸ le_top)
  algebra_forget := hom_underlyingCategory_id_ext _ _

/-- The faces of the interval. -/
theorem stdSimplex_δ_zero (i : Fin 2) : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
    const (stdSimplex.obj₀Equiv.symm (i + 1)) := by
  rw [← yonedaEquiv_symm_zero, Equiv.eq_symm_apply]
  refine stdSimplex.obj₀Equiv.injective ?_
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

/-- The product with a constant map. -/
theorem whiskerLeft_const (v : Δ[1] _⦋0⦌) {K : SSet.{u}} :
    B ◁ (const v : K ⟶ Δ[1]) = fst B K ≫ lift (𝟙 B) (const v) := by
  ext1 <;> simp [comp_const]

instance {G : Type u} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)}
    (P : EquivariantTensorProduct (𝟙 finPointedNerve.{u}) ρ fun _ => 𝟙 (underlyingCategory _))
    (i : Fin n)
    (A : nerve (SingleObj G) ⟶
      (operadAlgebras (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u}) : SSet.{u}))
    (norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory (𝟙 finPointedNerve.{u})) :
    IsEquivariantNorm P i A norm where
  exists_factorisation := by
    intro B R fold
    have hA : commAlgebraFamily A = fst _ _ := by
      rw [← commAlgebraFamily_proj A, Category.comp_id]
    have h₀ : (stdSimplex.δ 2 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        const (stdSimplex.obj₀Equiv.symm 0) :=
      (CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)).trans (by
        rw [← comp_const (stdSimplex.σ 0)]; exact congrArg _ (stdSimplex_δ_zero 1))
    have h₁ : (stdSimplex.δ 0 ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        const (stdSimplex.obj₀Equiv.symm 1) :=
      (CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)).trans (by
        rw [← comp_const (stdSimplex.σ 0)]; exact congrArg _ (stdSimplex_δ_zero 0))
    have h₂ : (stdSimplex.δ 0 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    have h₃ : (stdSimplex.δ 2 ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    have h₄ : (stdSimplex.δ 1 ≫ stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    have h₅ : (stdSimplex.δ 1 ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    have hv (v : Δ[1] _⦋0⦌) : lift (𝟙 B) (const v) ≫ fold =
        lift (𝟙 B) (const R) ≫ lift (𝟙 _) (const v) ≫ P.foldTransport := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    have hf : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ fold = permNerveMap ρ := by
      rw [hv, P.foldTransport_spec.1, ← Category.comp_id P.tuple, P.tuple_proj, lift_fst_assoc,
        Category.id_comp]
    refine ⟨(B ◁ stdSimplex.σ 0) ≫ fold, (B ◁ stdSimplex.σ 1) ≫ fold,
      finPointedNerve.σ 0 (finStarEdge (FinPointed.proj n i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.comp_id, ← whiskerLeft_comp_assoc, h₀, whiskerLeft_const, Category.assoc, hf]
    · rw [← whiskerLeft_comp_assoc, h₂, hA, whiskerLeft_id, Category.id_comp, Category.comp_id,
        lift_fst]
    · rw [← whiskerLeft_comp_assoc, h₃, whiskerLeft_id, Category.id_comp]
    · rw [← whiskerLeft_comp_assoc, h₁, whiskerLeft_const, Category.assoc, hv,
        P.foldTransport_spec.2.1, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ underlyingι _) (hom_underlyingCategory_id_ext _ _)
    · rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h₄, h₅]
    · rw [← whiskerLeft_comp_assoc, h₀, whiskerLeft_const, Category.assoc, hf, lift_fst_assoc,
        const_comp, ← comp_const (stdSimplex.σ 0), ← yonedaEquiv_symm_zero,
        stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
      exact (finPointedNerve.{u}.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        (congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))
    · rw [hA, lift_fst, Equiv.apply_symm_apply]
      exact finPointedNerve.{u}.δ_comp_σ_self_apply (i := 0) _
    · rw [← Category.comp_id (P.componentTransport i), (P.componentTransport_spec i).2.2.1,
        lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact finPointedNerve.{u}.δ_comp_σ_succ_apply (i := 0) _

end ComplementaryLemmas
