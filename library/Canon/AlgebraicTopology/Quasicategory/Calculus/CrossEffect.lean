import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Finset.Option
/-!
# Cross-effects

Cubes of substitutions and reductions of functors of several variables, symmetric functors of `n`
variables between quasi-categories, and the symmetric cross-effects of a functor with their
coinvariants.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- A transformation `α : id ⟶ const ∗` to a final vertex `∗`, as `X ⊗ Δ¹ ⟶ X`.
See more: Lurie, Higher Algebra, Construction 6.1.3.15.
Catalogue: ht-con-reduction-red-f-of-a-multivariate-functor. -/
structure TransToFinal (X : SSet.{u}) where
  /-- The final vertex `∗`. -/
  pt : X _⦋0⦌
  isFinal : IsHomTerminal X pt
  /-- The transformation `α`. -/
  hom : X ⊗ Δ[1] ⟶ X
  hom_zero : ι₀ ≫ hom = 𝟙 X
  hom_one : ι₁ ≫ hom = const pt

/-- A transformation `α : const ∗ ⟶ id` from a zero vertex `∗`, as `X ⊗ Δ¹ ⟶ X`.
See more: Lurie, Higher Algebra, Construction 6.2.3.6.
Catalogue: ht-con-coreduction-of-a-multivariable-functor. -/
structure TransFromZero (X : SSet.{u}) where
  /-- The zero vertex `∗`. -/
  pt : X _⦋0⦌
  isZero : IsHomInitial X pt ∧ IsHomTerminal X pt
  /-- The transformation `α`. -/
  hom : X ⊗ Δ[1] ⟶ X
  hom_zero : ι₀ ≫ hom = const pt
  hom_one : ι₁ ≫ hom = 𝟙 X

variable {ι : Type u} {C : ι → SSet.{u}} {D : SSet.{u}}

open scoped Classical in
/-- The `i`-th coordinate `N(P(S)) ⟶ Δ¹`, `T ↦ [i ∈ T]`.
See more: Lurie, Higher Algebra, Construction 6.1.3.15.
Catalogue: ht-con-reduction-red-f-of-a-multivariate-functor. -/
noncomputable def cubeCoord (i : ι) : nerve (Finset ι) ⟶ Δ[1] :=
  nerveMap (Monotone.functor (f := fun T : Finset ι ↦ ULift.up (if i ∈ T then (1 : Fin 2) else 0))
    fun T T' h ↦ ULift.up_le.2 (by
      split_ifs with h₁ h₂ h₂ <;>
        first | exact le_rfl | exact absurd ((show T ⊆ T' from h) h₁) h₂ | decide)) ≫
    (stdSimplex.isoNerve 1).inv

/-- The cube of substitutions `(X, T) ↦ X''`, `X''_i = α_i(X_i, [i ∈ T])`.
See more: Lurie, Higher Algebra, Construction 6.1.3.15.
Catalogue: ht-con-reduction-red-f-of-a-multivariate-functor. -/
noncomputable def substCube (h : ∀ i, C i ⊗ Δ[1] ⟶ C i) : (∏ᶜ C) ⊗ nerve (Finset ι) ⟶ ∏ᶜ C :=
  Pi.lift fun i ↦ lift (fst _ _ ≫ Pi.π C i) (snd _ _ ≫ cubeCoord i) ≫ h i

/-- The cube `F̄ : N(P(S)) ⟶ Fun(∏ C_i, D)`, `T ↦ F^T = F ∘ X''`, in curried form: the
value is `curry (substCube h ≫ F)`. The maps `h i` are unconstrained here; the users supply the
regime (`TransToFinal` for HA 6.1.3.15, `TransFromZero` for 6.2.3.6). When `h i` has ends `id`
and `const ∗_i`, the vertex at `T` is `F^T`. This is `F̄`, not `Red(F)`.
See more: Lurie, Higher Algebra, Construction 6.1.3.15.
Catalogue: ht-con-reduction-red-f-of-a-multivariate-functor. -/
noncomputable def reductionCube (h : ∀ i, C i ⊗ Δ[1] ⟶ C i) (F : ∏ᶜ C ⟶ D) :
    nerve (Finset ι) ⟶ (ihom (∏ᶜ C)).obj D :=
  curry (substCube h ≫ F)

/-- `obj : B ⟶ X` is a *pointwise left Kan extension* of `p : B ⊗ K ⟶ X` along
`B ⊗ K ⟶ B`: a transformation `legs : p ⟶ obj ∘ pr`, a colimit cocone on each `{b} ⊗ K`.
See more: Lurie, Higher Algebra, Construction 6.1.3.20.
Catalogue: ht-con-cross-effect. -/
structure FiberwiseColimit {B K X : SSet.{u}} (p : B ⊗ K ⟶ X) where
  /-- The extension `B ⟶ X`. -/
  obj : B ⟶ X
  /-- The transformation `p ⟶ obj ∘ pr`, `0` the diagram and `1` the apex. -/
  legs : Δ[1] ⊗ (B ⊗ K) ⟶ X
  legs_zero : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ legs = p
  legs_one : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ legs = fst B K ≫ obj
  isColimit (b : B _⦋0⦌) : ∃ c : (coconeSpace (lift (const b) (𝟙 K) ≫ p)) _⦋0⦌,
    coconeApex c = obj.app _ b ∧ legsMap (coconeLegs c) = Δ[1] ◁ lift (const b) (𝟙 K) ≫ legs ∧
      IsColimitCocone c

/-- The diagram `Cᵏ ⊗ ∐_κ Δ⁰ ⟶ C`, the `i`-th projection on the `i`-th point.
See more: Lurie, Higher Algebra, Construction 6.1.3.20.
Catalogue: ht-con-cross-effect. -/
noncomputable def coprodDiagram (κ : Type u) (X : SSet.{u}) :
    (∏ᶜ fun _ : κ ↦ X) ⊗ ∐ (fun _ : κ ↦ (Δ[0] : SSet.{u})) ⟶ X :=
  uncurry (Sigma.desc fun i ↦ curry (fst _ _ ≫ Pi.π _ i))

/-- A *coproduct functor* `q : Cᵏ ⟶ C`, `(X_i) ↦ ⊔_i X_i`, with its natural coproduct cocone.
See more: Lurie, Higher Algebra, Construction 6.1.3.20.
Catalogue: ht-con-cross-effect. -/
abbrev CoproductFunctor (κ : Type u) (X : SSet.{u}) := FiberwiseColimit (coprodDiagram κ X)

/-- `EΣₙ`, the nerve of the codiscrete groupoid on `Σₙ`; its `m`-simplices are the maps
`Fin (m + 1) → Σₙ`, as in the Čech nerve of `Σₙ → ∗`.
See more: Lurie, Higher Algebra, Notation 6.1.4.1.
Catalogue: ht-def-symmetric-n-ary-functor-and-symfun-n-c-d. -/
abbrev eSigma (n : ℕ) : SSet.{u} := nerve (Codiscrete (ULift.{u} (Equiv.Perm (Fin n))))

/-- `Cⁿ × EΣₙ`, whose quotient by `Σₙ` is the extended power `C^(n)`. This is the space
before the quotient, the `Σₙ`-cover of `C^(n)`, not `C^(n)` itself.
See more: Lurie, Higher Algebra, Notation 6.1.4.1.
Catalogue: ht-def-symmetric-n-ary-functor-and-symfun-n-c-d. -/
noncomputable abbrev symDomain (n : ℕ) (X : SSet.{u}) : SSet.{u} :=
  (∏ᶜ fun _ : ULift.{u} (Fin n) ↦ X) ⊗ eSigma n

/-- `σ ∈ Σₙ` acting on `Cⁿ × EΣₙ` by `(x, g) ↦ (x ∘ σ⁻¹, σ g)`.
See more: Lurie, Higher Algebra, Notation 6.1.4.1.
Catalogue: ht-def-symmetric-n-ary-functor-and-symfun-n-c-d. -/
noncomputable def symAction {n : ℕ} (X : SSet.{u}) (σ : Equiv.Perm (Fin n)) :
    symDomain n X ⟶ symDomain n X :=
  Pi.lift (fun i : ULift.{u} (Fin n) ↦ Pi.π (fun _ : ULift.{u} (Fin n) ↦ X) ⟨σ.symm i.down⟩) ⊗ₘ
    nerveMap (Codiscrete.functorOfFun fun g : ULift.{u} (Equiv.Perm (Fin n)) ↦ ⟨σ * g.down⟩)

/-- A *symmetric `n`-ary functor* `C^(n) ⟶ D`, as a `Σₙ`-invariant map `F : Cⁿ × EΣₙ ⟶ D`.
See more: Lurie, Higher Algebra, §6.1.4, unnumbered (prose following Notation 6.1.4.1).
See more: Lurie, Higher Algebra, Notation 6.1.4.1.
Catalogue: ht-def-symmetric-n-ary-functor-and-symfun-n-c-d. -/
def IsSymmetricFunctor {n : ℕ} {X : SSet.{u}} (F : symDomain n X ⟶ D) : Prop :=
  ∀ σ, symAction X σ ≫ F = F

/-- `SymFun^n(C, D) = Fun(C^(n), D)`: the `Σₙ`-fixed simplices of `Fun(Cⁿ × EΣₙ, D)`.
See more: Lurie, Higher Algebra, §6.1.4, unnumbered (prose following Notation 6.1.4.1).
See more: Lurie, Higher Algebra, Notation 6.1.4.1.
Catalogue: ht-def-symmetric-n-ary-functor-and-symfun-n-c-d. -/
noncomputable def symFun (n : ℕ) (X D : SSet.{u}) : ((ihom (symDomain n X)).obj D).Subcomplex where
  obj _ := {s | ∀ σ, symAction X σ ▷ _ ≫ uncurry (yonedaEquiv.symm s) =
    uncurry (yonedaEquiv.symm s)}
  map θ := by
    intro s hs σ
    have h := yonedaEquiv_symm_naturality_left θ.unop s
    rw [Quiver.Hom.op_unop] at h
    rw [← h, uncurry_natural_left, ← Category.assoc, ← whisker_exchange, Category.assoc, hs σ]

/-- The underlying `n`-ary functor `Cⁿ ⟶ D`, `x ↦ F(x, 1)`.
See more: Lurie, Higher Algebra, §6.1.4, unnumbered (prose following Example 6.1.4.2).
Catalogue: ht-def-reduced-symmetric-n-ary-functor-and-symfun-n-c-d. -/
noncomputable def symUnderlying {n : ℕ} {X : SSet.{u}} (F : symDomain n X ⟶ D) :
    (∏ᶜ fun _ : ULift.{u} (Fin n) ↦ X) ⟶ D :=
  lift (𝟙 _) (const (nerveEquiv.symm (Codiscrete.mk (ULift.up 1)))) ≫ F

/-- `SymFun^n_*(C, D)`: the full subcategory of the *reduced* symmetric `n`-ary functors, those
whose underlying functor `Cⁿ ⟶ D` is reduced in each variable.
See more: Lurie, Higher Algebra, §6.1.4, unnumbered (prose following Example 6.1.4.2).
See more: Lurie, Higher Algebra, Notation 6.1.4.1.
Catalogue: ht-def-reduced-symmetric-n-ary-functor-and-symfun-n-c-d. -/
noncomputable def symFunReduced (n : ℕ) (X D : SSet.{u}) : (symFun n X D : SSet.{u}).Subcomplex :=
  fullSubcomplex _ fun F ↦
    IsReducedInEachVariable (fun _ : ULift.{u} (Fin n) ↦ X) (symUnderlying (homOfVertex F.1))

/-- A cone `c : y ⟶ x` *exhibits a coreflection of `x` into `S`*: it is a final object of
the full subcategory of cones over `x` with apex in `S` (dual of `SSet.IsReflection`).
See more: Lurie, Higher Algebra, Remark 6.1.4.4.
Catalogue: ht-con-red-extended-to-symmetric-n-ary-functors. -/
def IsCoreflection {X : SSet.{u}} (S : X _⦋0⦌ → Prop) {x : X _⦋0⦌}
    (c : (coneSpace (yonedaEquiv.symm x)) _⦋0⦌) : Prop :=
  ∃ h : c ∈ (fullSubcomplex (coneSpace (yonedaEquiv.symm x)) fun d ↦ S (coneApex d)).obj _,
    IsHomTerminal (fullSubcomplex (coneSpace (yonedaEquiv.symm x)) fun d ↦ S (coneApex d)) ⟨c, h⟩

/-- `Red(F) ⟶ F` for a symmetric `n`-ary functor `F`: a coreflection into `SymFun^n_*(C, D)`, the
value of the right adjoint to the inclusion; `Red(F)` is `coneApex c`.
See more: Lurie, Higher Algebra, Remark 6.1.4.4.
Catalogue: ht-con-red-extended-to-symmetric-n-ary-functors. -/
def IsSymmetricReduction {n : ℕ} {X : SSet.{u}} {F : (symFun n X D : SSet.{u}) _⦋0⦌}
    (c : (coneSpace (yonedaEquiv.symm F)) _⦋0⦌) : Prop :=
  IsCoreflection (fun G ↦ G ∈ (symFunReduced n X D).obj (op ⦋0⦌)) c

/-- The diagram `(Cⁿ × EΣₙ) ⊗ ∐_n Δ⁰ ⟶ C`, `((x, g), i) ↦ x_i`, colimit of `⊔^(n)`.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
noncomputable def symCoprodDiagram (n : ℕ) (X : SSet.{u}) :
    symDomain n X ⊗ ∐ (fun _ : ULift.{u} (Fin n) ↦ (Δ[0] : SSet.{u})) ⟶ X :=
  fst _ _ ▷ _ ≫ coprodDiagram (ULift.{u} (Fin n)) X

/-- A pointwise left Kan extension of `p` restricted along `f : B' ⟶ B`, for
`p' = p ∘ (f × K)`: the extension `obj ∘ f` with the cocones at the points `f(b')`.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
noncomputable def FiberwiseColimit.restrict {B B' K X : SSet.{u}} {p : B ⊗ K ⟶ X}
    (P : FiberwiseColimit p) (f : B' ⟶ B) {p' : B' ⊗ K ⟶ X} (hp : f ▷ K ≫ p = p') :
    FiberwiseColimit p' where
  obj := f ≫ P.obj
  legs := Δ[1] ◁ f ▷ K ≫ P.legs
  legs_zero := by
    rw [← hp, ← Category.assoc, show lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (B' ⊗ K)) ≫
        Δ[1] ◁ f ▷ K = f ▷ K ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (B ⊗ K)) by
      simp only [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id],
      Category.assoc, P.legs_zero]
  legs_one := by
    rw [← Category.assoc, show lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (B' ⊗ K)) ≫
        Δ[1] ◁ f ▷ K = f ▷ K ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (B ⊗ K)) by
      simp only [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id],
      Category.assoc, P.legs_one, whiskerRight_fst_assoc]
  isColimit b := by
    subst hp
    have e : lift (const b) (𝟙 K) ≫ f ▷ K = lift (const (f.app _ b)) (𝟙 K) := by
      rw [lift_whiskerRight, const_comp]
    have e' : lift (const b) (𝟙 K) ≫ f ▷ K ≫ p = lift (const (f.app _ b)) (𝟙 K) ≫ p := by
      rw [← Category.assoc, e]
    obtain ⟨c, h₁, h₂, h₃⟩ := P.isColimit (f.app _ b)
    rw [e']
    refine ⟨c, h₁, ?_, h₃⟩
    rw [h₂, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e]

/-- `⊔^(n) : C^(n) ⟶ C` (HA Example 6.1.4.2), a `Σₙ`-invariant functor `Cⁿ × EΣₙ ⟶ C`
with its natural coproduct cocone `x_i ⟶ ⊔^(n)(x, g)` (a pointwise left Kan extension of
`((x, g), i) ↦ x_i`), the cocone itself `Σₙ`-invariant: the `i`-th leg at `(x, g)` is the `σ(i)`-th
leg at `(x ∘ σ⁻¹, σ g)`. The invariant legs make the edges `⊔^(n)(x, g ⟶ h)` the comparison maps of
the cocones (HA's equivariance); the underlying coproduct functor is `coproduct`, at `g = 1`.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
structure SymmetricCoproduct (n : ℕ) (X : SSet.{u}) extends
    FiberwiseColimit (symCoprodDiagram n X) where
  isSymmetric : IsSymmetricFunctor obj
  legs_perm (σ : Equiv.Perm (Fin n)) : Δ[1] ◁ (symAction X σ ⊗ₘ
      Sigma.desc fun i : ULift.{u} (Fin n) ↦
        Sigma.ι (fun _ : ULift.{u} (Fin n) ↦ (Δ[0] : SSet.{u})) ⟨σ i.down⟩) ≫ legs = legs

/-- The underlying coproduct functor `Cⁿ ⟶ C` of `⊔^(n)`, its restriction to `g = 1` with
the restricted cocones; its functor is `symUnderlying Q.obj`.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
noncomputable def SymmetricCoproduct.coproduct {n : ℕ} {X : SSet.{u}}
    (Q : SymmetricCoproduct n X) : CoproductFunctor (ULift.{u} (Fin n)) X :=
  Q.toFiberwiseColimit.restrict
    (lift (𝟙 _) (const (nerveEquiv.symm (Codiscrete.mk (ULift.up 1))))) (by
      rw [symCoprodDiagram, ← Category.assoc, ← comp_whiskerRight, lift_fst, id_whiskerRight,
        Category.id_comp])

/-- A symmetric `F` as a vertex of `SymFun^n(C, D)`.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
noncomputable def symFunVertex {n : ℕ} {X : SSet.{u}} (F : symDomain n X ⟶ D)
    (hF : IsSymmetricFunctor F) : (symFun n X D : SSet.{u}) _⦋0⦌ :=
  ⟨diagramVertex F, by
    intro σ
    simp only [diagramVertex, Equiv.symm_apply_apply, uncurry_curry, whiskerRight_fst_assoc, hF σ]⟩

/-- `F ∘ ⊔^(n)` as a vertex of `SymFun^n(C, D)`.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
noncomputable def SymmetricCoproduct.compVertex {n : ℕ} {X : SSet.{u}}
    (Q : SymmetricCoproduct n X) (F : X ⟶ D) : (symFun n X D : SSet.{u}) _⦋0⦌ :=
  symFunVertex (Q.obj ≫ F) (by intro σ; rw [← Category.assoc, Q.isSymmetric σ])

/-- `cr^(n)(F) = Red(F ∘ ⊔^(n))`, the *symmetric cross-effect* of `F : C ⟶ D`: `c` exhibits its apex
`cr^(n)(F) ∈ SymFun^n_*(C, D)` as the reduction of `F ∘ ⊔^(n)`. HA's regime is dropped here: `C`
an ∞-category with finite coproducts and a final object, `D` pointed with finite limits; statements
of HA Proposition 6.1.4.3, Remark 6.1.4.6 and Theorem 6.1.4.7 must carry it. Not claimed: that a
`c` exists, nor that `⊔^(n)` exists.
See more: Lurie, Higher Algebra, Construction 6.1.4.5.
Catalogue: ht-con-symmetric-cross-effect-cr-n-f-of-a-functor. -/
def IsSymmetricCrossEffect {n : ℕ} {X : SSet.{u}} (Q : SymmetricCoproduct n X) (F : X ⟶ D)
    (c : (coneSpace (yonedaEquiv.symm (Q.compVertex F))) _⦋0⦌) : Prop :=
  IsSymmetricReduction c

section

attribute [local instance] uliftCategory

/-- `BΣₙ`, the nerve of `Σₙ` as a one-object category.
See more: Lurie, Higher Algebra, p. 1052, prose (within the proof of Theorem 6.1.4.7).
Catalogue: ht-con-the-functor-extracting-coinvariants-of-a-symmetric-n-ary-fun. -/
abbrev bSigma (n : ℕ) : SSet.{u} := nerve (ULift.{u} (SingleObj (Equiv.Perm (Fin n))))

/-- The quotient functor `Σₙ^codisc ⥤ Σₙ`, `(g ⟶ h) ↦ h⁻¹ g`, invariant under `σ ·`.
See more: Lurie, Higher Algebra, p. 1052, prose (within the proof of Theorem 6.1.4.7).
Catalogue: ht-con-the-functor-extracting-coinvariants-of-a-symmetric-n-ary-fun. -/
def eSigmaQuotFunctor (n : ℕ) :
    Codiscrete (ULift.{u} (Equiv.Perm (Fin n))) ⥤ ULift.{u} (SingleObj (Equiv.Perm (Fin n))) where
  obj _ := ⟨SingleObj.star _⟩
  map {g h} _ := h.as.down⁻¹ * g.as.down
  map_id g := show g.as.down⁻¹ * g.as.down = 1 from inv_mul_cancel _
  map_comp {g h k} _ _ := show k.as.down⁻¹ * g.as.down =
      (k.as.down⁻¹ * h.as.down) * (h.as.down⁻¹ * g.as.down) by
    rw [mul_assoc, mul_inv_cancel_left]

/-- The quotient `EΣₙ ⟶ BΣₙ = EΣₙ/Σₙ`.
See more: Lurie, Higher Algebra, p. 1052, prose (within the proof of Theorem 6.1.4.7).
Catalogue: ht-con-the-functor-extracting-coinvariants-of-a-symmetric-n-ary-fun. -/
noncomputable def eSigmaQuot (n : ℕ) : eSigma.{u} n ⟶ bSigma n :=
  nerveMap (eSigmaQuotFunctor n)

end

/-- `ψ F`, the *coinvariants* of a symmetric `n`-ary functor `F` (`hF`, a vertex of
`SymFun^n(C, D)`): `(ψF)(X) = F(X, …, X)_{hΣₙ}`. HA defines `ψ` on `SymFun^n(C, D)` as the left
Kan extension along the symmetric coproduct functor `C^(n) ⟶ C`. The carrier here is instead HA
p. 1052's identification of `ψ(F)` with the colimit of `χ : BΣₙ ⟶ Fun(C, D)`, `F` restricted to
`C × BΣₙ = (C × EΣₙ)/Σₙ` (`diag`): the pointwise left Kan extension of `diag` along
`C × BΣₙ ⟶ C`; `ψ F` is `lke.obj`.
See more: Lurie, Higher Algebra, p. 1052, prose (within the proof of Theorem 6.1.4.7).
Catalogue: ht-con-the-functor-extracting-coinvariants-of-a-symmetric-n-ary-fun. -/
structure Coinvariants {n : ℕ} {X : SSet.{u}} (F : symDomain n X ⟶ D)
    (hF : IsSymmetricFunctor F) where
  /-- `F` on `C × BΣₙ`, fixed by `diag ∘ (id × quotient) = F ∘ (diagonal × id)`. -/
  diag : X ⊗ bSigma n ⟶ D
  diag_fac : X ◁ eSigmaQuot n ≫ diag = Pi.lift (fun _ : ULift.{u} (Fin n) ↦ 𝟙 X) ▷ eSigma n ≫ F
  /-- The left Kan extension `ψ F : C ⟶ D`. -/
  lke : FiberwiseColimit diag

end SSet
