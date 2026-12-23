import Canon.AlgebraicTopology.Operad.Colored
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

universe u v

namespace ColoredOperad

open CategoryTheory

variable {O : ColoredOperad.{u, v}}

/-- `relabel` along a bijection of `I` with itself that fixes every point is heterogeneously the
identity.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (action of bijections).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem relabel_heq_self {I : Type} [Finite I] {X : I → O.Color} {Y : O.Color} (E : I ≃ I)
    (hE : ∀ i, E i = i) (φ : O.Mul I X Y) : O.str.relabel E φ ≍ φ := by
  obtain rfl : E = Equiv.refl I := Equiv.ext hE
  exact heq_of_eq (O.str.relabel_refl φ)

/-- `relabel` along equal bijections gives heterogeneously equal operations.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (action of bijections).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem relabel_heq_of_eq {I I' : Type} [Finite I] [Finite I'] {X : I' → O.Color}
    {Y : O.Color} {E E' : I ≃ I'} (h : E = E') (φ : O.Mul I' X Y) :
    O.str.relabel E φ ≍ O.str.relabel E' φ := by
  subst h; rfl

/-- `relabel` of heterogeneously equal operations over equal color families gives heterogeneously
equal operations.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (action of bijections).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem relabel_heq_congr {I I' : Type} [Finite I] [Finite I'] {X X' : I' → O.Color}
    {Y : O.Color} (E : I ≃ I') (hX : X = X') {φ : O.Mul I' X Y} {φ' : O.Mul I' X' Y}
    (h : φ ≍ φ') : O.str.relabel E φ ≍ O.str.relabel E φ' := by
  subst hX; cases h; rfl

/-- Composition in `O` respects heterogeneous equality of the operations, over equal index
families and equal color families.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (composition).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem comp_heq_congr {J : Type} [Finite J] {I I' : J → Type} [∀ j, Finite (I j)]
    [∀ j, Finite (I' j)] {X : ∀ j, I j → O.Color} {X' : ∀ j, I' j → O.Color} {Y Y' : J → O.Color}
    {Z : O.Color} (hI : I = I') (hX : X ≍ X') (hY : Y = Y')
    {φ : ∀ j, O.Mul (I j) (X j) (Y j)} {φ' : ∀ j, O.Mul (I' j) (X' j) (Y' j)}
    (hφ : ∀ j, φ j ≍ φ' j) {ω : O.Mul J Y Z} {ω' : O.Mul J Y' Z} (hω : ω ≍ ω') :
    O.str.comp φ ω ≍ O.str.comp φ' ω' := by
  subst hI hY
  cases hX
  cases hω
  obtain rfl : φ = φ' := funext fun j ↦ eq_of_heq (hφ j)
  rfl

/-- An object of the category `O⊗` of a colored operad `O`: a finite sequence of colors
`X₁, …, Xₙ ∈ O`, the `i`-th color at `i - 1 : Fin n`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (1), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
structure Tensor (O : ColoredOperad.{u, v}) where
  /-- The length `n` of the sequence. -/
  len : ℕ
  /-- The colors `X₁, …, Xₙ`. -/
  color : Fin len → O.Color

namespace Tensor

/-- The fibre `α⁻¹{j} ⊆ ⟨m⟩°` of a map `α : ⟨m⟩ → ⟨n⟩` of `Fin∗` over `j ∈ ⟨n⟩°`, as a subtype
of `Fin m`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (2), pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
abbrev fiber {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n) (j : Fin n) : Type :=
  {i : Fin m // α.hom.toFun (some i) = some j}

/-- A map of `Fin∗` fixes the base point.
See more: Lurie, Higher Algebra, Notation 2.0.0.2, pdf p. 165.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem map_none {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n) :
    α.hom.toFun none = none :=
  α.hom.map_point

/-- If `(βα)(i) = k ≠ ∗` then `α(i) ≠ ∗`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem isSome_of_comp {l m n : ℕ} (α : FinPointed.of l ⟶ FinPointed.of m)
    (β : FinPointed.of m ⟶ FinPointed.of n) {i : Fin l} {k : Fin n}
    (h : (α ≫ β).hom.toFun (some i) = some k) : (α.hom.toFun (some i)).isSome := by
  change β.hom.toFun (α.hom.toFun (some i)) = some k at h
  cases hα : α.hom.toFun (some i) with
  | none => rw [hα, map_none] at h; exact absurd h (by simp)
  | some j => rfl

/-- The bijection `(βα)⁻¹{k} ≃ Σ_{j ∈ β⁻¹{k}} α⁻¹{j}` along which Lurie's composition of
operations is taken: `i ↦ (α(i), i)`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def compFiberEquiv {l m n : ℕ} (α : FinPointed.of l ⟶ FinPointed.of m)
    (β : FinPointed.of m ⟶ FinPointed.of n) (k : Fin n) :
    fiber (α ≫ β) k ≃ Σ j : fiber β k, fiber α j.1 where
  toFun i := ⟨⟨(α.hom.toFun (some i.1)).get (isSome_of_comp α β i.2), by
      rw [Option.some_get]; exact i.2⟩, ⟨i.1, (Option.some_get _).symm⟩⟩
  invFun p := ⟨p.2.1, by
    change β.hom.toFun (α.hom.toFun (some p.2.1)) = some k
    rw [p.2.2]; exact p.1.2⟩
  left_inv _ := rfl
  right_inv p := Sigma.subtype_ext (Subtype.ext (Option.some_injective _
    ((Option.some_get _).trans p.2.2))) rfl

/-- The identity `id_{c i₀} ∈ Mul_O({c i}_{i ∈ I}, c i₀)` over a one-point index type `I = {i₀}`:
`id_{c i₀}` relabelled along `I ≃ PUnit`, its color family `i ↦ c i₀` transported to `c`.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (4).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def unitMul {I : Type} [Finite I] (c : I → O.Color) (i₀ : I) (h : ∀ i, i = i₀) :
    O.Mul I c (c i₀) :=
  cast (congrArg (fun c' ↦ O.Mul I c' (c i₀)) (funext fun i ↦ (congrArg c (h i)).symm))
    (O.str.relabel (I := I) (I' := PUnit)
      ⟨fun _ ↦ PUnit.unit, fun _ ↦ i₀, fun i ↦ (h i).symm, fun _ ↦ rfl⟩ (O.str.id (c i₀)))

/-- `unitMul` is heterogeneously `id_{c i₀}` relabelled along any bijection `I ≃ PUnit`.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (4).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem unitMul_heq {I : Type} [Finite I] (c : I → O.Color) (i₀ : I) (h : ∀ i, i = i₀)
    (e : I ≃ PUnit) : unitMul c i₀ h ≍ O.str.relabel e (O.str.id (c i₀)) := by
  refine (cast_heq _ _).trans (relabel_heq_of_eq ?_ _)
  exact Equiv.ext fun _ ↦ rfl

/-- A morphism `{X_i}_{1≤i≤m} → {Y_j}_{1≤j≤n}` of `O⊗`: a map `α : ⟨m⟩ → ⟨n⟩` in `Fin∗` together
with operations `φ_j ∈ Mul_O({X_i}_{i∈α⁻¹{j}}, Y_j)` for `1 ≤ j ≤ n`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (2), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
structure Hom (X Y : Tensor O) where
  /-- The map `α : ⟨m⟩ → ⟨n⟩` of `Fin∗`. -/
  base : FinPointed.of X.len ⟶ FinPointed.of Y.len
  /-- The operations `φ_j ∈ Mul_O({X_i}_{i∈α⁻¹{j}}, Y_j)`. -/
  mul (j : Fin Y.len) : O.Mul (fiber base j) (fun i ↦ X.color i.1) (Y.color j)

/-- The identity of `{X_i}` in `O⊗`: `α = id_⟨n⟩` and `φ_j = id_{X_j}`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def Hom.id (X : Tensor O) : Hom X X where
  base := 𝟙 _
  mul j := unitMul (fun i : fiber (𝟙 (FinPointed.of X.len)) j ↦ X.color i.1) ⟨j, rfl⟩
    fun i ↦ Subtype.ext (Option.some_injective _ i.2)

/-- The composite in `O⊗` of `(α, φ) : X → Y` and `(β, ψ) : Y → Z`: the map `βα` of `Fin∗` and,
at `k`, the composite in `O` of `ψ_k` with the `φ_j`, `j ∈ β⁻¹{k}`, indexed by
`(βα)⁻¹{k} ≃ Σ_{j ∈ β⁻¹{k}} α⁻¹{j}`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def Hom.comp {X Y Z : Tensor O} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  mul k := O.str.relabel (compFiberEquiv f.base g.base k)
    (O.str.comp (fun j : fiber g.base k ↦ f.mul j.1) (g.mul k))

/-- Morphisms of `O⊗` with the same map of `Fin∗` and heterogeneously equal operations are equal.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (2), pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem Hom.ext' {X Y : Tensor O} {f g : Hom X Y} (hb : f.base = g.base)
    (hm : ∀ j, f.mul j ≍ g.mul j) : f = g := by
  obtain ⟨b, m⟩ := f
  obtain ⟨b', m'⟩ := g
  cases hb
  obtain rfl : m = m' := funext fun j ↦ eq_of_heq (hm j)
  rfl

/-- Left unit law in `O⊗`: `(α, φ) ∘ id = (α, φ)`, from the unit law of `O`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem Hom.id_comp {X Y : Tensor O} (f : Hom X Y) : (Hom.id X).comp f = f := by
  refine Hom.ext' rfl fun k ↦ ?_
  let e : ∀ j : fiber f.base k, fiber (𝟙 (FinPointed.of X.len)) j.1 ≃ PUnit := fun j ↦
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨j.1, rfl⟩,
      fun i ↦ Subtype.ext (Option.some_injective _ i.2).symm, fun _ ↦ rfl⟩
  have h1 : O.str.comp (fun j : fiber f.base k ↦ (Hom.id X).mul j.1) (f.mul k) ≍
      O.str.comp (fun j ↦ O.str.relabel (e j) (O.str.id (X.color j.1))) (f.mul k) :=
    comp_heq_congr rfl
      (heq_of_eq (funext fun j ↦ funext fun i ↦ congrArg X.color (Option.some_injective _ i.2)))
      rfl (fun j ↦ unitMul_heq _ _ (fun i ↦ Subtype.ext (Option.some_injective _ i.2)) (e j))
      HEq.rfl
  have h2 : O.str.comp (fun j ↦ O.str.relabel (e j) (O.str.id (X.color j.1))) (f.mul k) =
      O.str.relabel (Equiv.sigmaCongrRight e) (O.str.relabel (Equiv.sigmaPUnit _) (f.mul k)) :=
    (O.str.comp_relabel_inner e (fun j ↦ O.str.id (X.color j.1)) (f.mul k)).trans
      (congrArg _ (O.str.id_comp (f.mul k)))
  have s1 : O.str.relabel (compFiberEquiv (𝟙 _) f.base k)
        (O.str.comp (fun j : fiber f.base k ↦ (Hom.id X).mul j.1) (f.mul k)) ≍
      O.str.relabel (compFiberEquiv (𝟙 _) f.base k)
        (O.str.comp (fun j ↦ O.str.relabel (e j) (O.str.id (X.color j.1))) (f.mul k)) :=
    relabel_heq_congr _ (funext fun p ↦ congrArg X.color (Option.some_injective _ p.2.2)) h1
  have s2 : O.str.relabel (compFiberEquiv (𝟙 _) f.base k)
        (O.str.comp (fun j ↦ O.str.relabel (e j) (O.str.id (X.color j.1))) (f.mul k)) =
      O.str.relabel ((compFiberEquiv (𝟙 _) f.base k).trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaPUnit _))) (f.mul k) := by
    rw [h2, O.str.relabel_trans]
    exact O.str.relabel_trans _ _ _
  exact s1.trans ((heq_of_eq s2).trans (relabel_heq_self _ (fun _ ↦ rfl) _))

/-- The right unit law of `O` in the form used for `O⊗`: composing `φ_{k₀}` with a relabelled
identity over a one-point index type, and relabelling back, returns `φ_{k₀}`.
See more: Lurie, Higher Algebra, §2.1.1, Definition 2.1.1.1 (4).

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem relabel_comp_unit_heq {J K : Type} [Finite J] {I : K → Type} [∀ k, Finite (I k)]
    {X : ∀ k, I k → O.Color} {Y : K → O.Color} (p : J → K) (k₀ : K) (hp : ∀ j, p j = k₀)
    (e : J ≃ PUnit) (φ : ∀ k, O.Mul (I k) (X k) (Y k)) (ω : O.Mul J (fun j ↦ Y (p j)) (Y k₀))
    (hω : ω ≍ O.str.relabel e (O.str.id (Y k₀))) (E : I k₀ ≃ Σ j, I (p j))
    (hE : ∀ i, (E i).2 ≍ i) :
    O.str.relabel E (O.str.comp (fun j ↦ φ (p j)) ω) ≍ φ k₀ := by
  obtain rfl : p = fun _ ↦ k₀ := funext hp
  obtain rfl : ω = O.str.relabel e (O.str.id (Y k₀)) := eq_of_heq hω
  have h : O.str.comp (fun _ : J ↦ φ k₀) (O.str.relabel e (O.str.id (Y k₀))) =
      O.str.relabel (Equiv.sigmaCongrLeft e)
        (O.str.relabel (⟨Sigma.snd, fun i ↦ ⟨⟨⟩, i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          (Σ _ : PUnit, I k₀) ≃ I k₀) (φ k₀)) :=
    (O.str.comp_relabel_outer e (fun _ ↦ φ k₀) (O.str.id (Y k₀))).trans
      (congrArg _ (O.str.comp_id (φ k₀)))
  have h' : O.str.relabel E (O.str.comp (fun _ : J ↦ φ k₀) (O.str.relabel e (O.str.id (Y k₀)))) =
      O.str.relabel (E.trans ((Equiv.sigmaCongrLeft e).trans
        (⟨Sigma.snd, fun i ↦ ⟨⟨⟩, i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          (Σ _ : PUnit, I k₀) ≃ I k₀))) (φ k₀) := by
    rw [h, O.str.relabel_trans]
    exact O.str.relabel_trans _ _ _
  exact (heq_of_eq h').trans (relabel_heq_self _ (fun i ↦ eq_of_heq (hE i)) _)

/-- Right unit law in `O⊗`: `id ∘ (α, φ) = (α, φ)`, from the unit law of `O`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem Hom.comp_id {X Y : Tensor O} (f : Hom X Y) : f.comp (Hom.id Y) = f := by
  refine Hom.ext' rfl fun k ↦ ?_
  let e : fiber (𝟙 (FinPointed.of Y.len)) k ≃ PUnit :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨k, rfl⟩,
      fun i ↦ Subtype.ext (Option.some_injective _ i.2).symm, fun _ ↦ rfl⟩
  have key : ∀ (j : Fin Y.len) (_ : j = k) (x : fiber f.base j) (y : fiber f.base k),
      x.1 = y.1 → x ≍ y := by
    rintro j rfl x y h
    exact heq_of_eq (Subtype.ext h)
  exact relabel_comp_unit_heq (I := fiber f.base) (X := fun _ i ↦ X.color i.1) (Y := Y.color)
    Subtype.val k (fun j ↦ Option.some_injective _ j.2) e f.mul ((Hom.id Y).mul k)
    (unitMul_heq (fun i : fiber (𝟙 (FinPointed.of Y.len)) k ↦ Y.color i.1) ⟨k, rfl⟩
      (fun i ↦ Subtype.ext (Option.some_injective _ i.2)) e)
    (compFiberEquiv f.base (𝟙 _) k)
    (fun i ↦ key _ (Option.some_injective _ (compFiberEquiv f.base (𝟙 _) k i).1.2) _ _ rfl)

/-- Points of `Σ_{(k, j)} α⁻¹{j}` over `k ∈ γ⁻¹{q}`, `j ∈ β⁻¹{k}` are determined by `k`, `j`, `i`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.

Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem sigma_fiber_ext {l m n p : ℕ} {α : FinPointed.of l ⟶ FinPointed.of m}
    {β : FinPointed.of m ⟶ FinPointed.of n} {γ : FinPointed.of n ⟶ FinPointed.of p} {q : Fin p}
    {x y : Σ r : (Σ k : fiber γ q, fiber β k.1), fiber α r.2.1} (h1 : x.1.1.1 = y.1.1.1)
    (h2 : x.1.2.1 = y.1.2.1) (h3 : x.2.1 = y.2.1) : x = y := by
  obtain ⟨⟨⟨k, hk⟩, ⟨j, hj⟩⟩, ⟨i, hi⟩⟩ := x
  obtain ⟨⟨⟨k', hk'⟩, ⟨j', hj'⟩⟩, ⟨i', hi'⟩⟩ := y
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- Associativity in `O⊗`, from the associativity and equivariance of composition in `O`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7 (3), pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
theorem Hom.assoc {W X Y Z : Tensor O} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine Hom.ext' rfl fun l ↦ ?_
  have hL := (congrArg (O.str.relabel (compFiberEquiv (f.base ≫ g.base) h.base l))
    ((O.str.comp_relabel_inner (fun k : fiber h.base l ↦ compFiberEquiv f.base g.base k.1)
      (fun k ↦ O.str.comp (fun j : fiber g.base k.1 ↦ f.mul j.1) (g.mul k.1)) (h.mul l)).trans
      (congrArg _ (O.str.comp_assoc (fun (k : fiber h.base l) (j : fiber g.base k.1) ↦ f.mul j.1)
        (fun k ↦ g.mul k.1) (h.mul l))))).trans
    ((O.str.relabel_trans _ _ _).trans (O.str.relabel_trans _ _ _))
  have hR := (congrArg (O.str.relabel (compFiberEquiv f.base (g.base ≫ h.base) l))
    (O.str.comp_relabel_outer (compFiberEquiv g.base h.base l)
      (fun q : Σ k : fiber h.base l, fiber g.base k.1 ↦ f.mul q.2.1)
      (O.str.comp (fun k : fiber h.base l ↦ g.mul k.1) (h.mul l)))).trans
    (O.str.relabel_trans _ _ _)
  refine (heq_of_eq hL).trans ((relabel_heq_of_eq ?_ _).trans (heq_of_eq hR.symm))
  refine Equiv.ext fun i ↦ sigma_fiber_ext ?_ rfl rfl
  exact Option.some_injective _ ((Option.some_get _).trans
    ((congrArg g.base.hom.toFun (Option.some_get _).symm).trans (Option.some_get _).symm))

/-- The category `O⊗` of a colored operad `O`: finite sequences of colors, morphisms `(α, {φ_j})`,
composition built from the composition of `Fin∗` and that of `O`.
See more: Lurie, Higher Algebra, §2.1.1, Construction 2.1.1.7, pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
instance instCategory : Category.{v} (Tensor O) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The forgetful functor `π : O⊗ → Fin∗`, `{X_i}_{1≤i≤n} ↦ ⟨n⟩` and `(α, {φ_j}) ↦ α`.
See more: Lurie, Higher Algebra, §2.1.1, the paragraph after Construction 2.1.1.7, pdf p. 173.
Catalogue: ht-con-category-o-associated-to-a-colored-operad. -/
def forget : Tensor O ⥤ FinPointed where
  obj X := FinPointed.of X.len
  map f := Hom.base f
  map_id _ := rfl
  map_comp _ _ := rfl

end Tensor

end ColoredOperad
