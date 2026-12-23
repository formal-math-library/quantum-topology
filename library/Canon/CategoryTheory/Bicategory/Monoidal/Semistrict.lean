import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.GroupTheory.Perm.Fin

universe w v u w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Equiv.Perm

/-- The deletion `d_k : Σₙ₊₁ → Σₙ`: erase the letter `k` from the one-line word of `σ` and close
up (positions `≠ σ⁻¹ k` to letters `≠ k`, renumbered monotonically). Not a group homomorphism: it
is the face map of the crossed simplicial group `Σ_•`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 120, prose
(recalled before Lemma 2.31).
Catalogue: qt-not-deletion-homomorphism-on-symmetric-groups. -/
def deleteLetter {n : ℕ} (k : Fin (n + 1)) (σ : Perm (Fin (n + 1))) : Perm (Fin n) :=
  (finSuccAboveEquiv (σ.symm k)).trans <|
    (σ.subtypeEquiv (p := (· ≠ σ.symm k)) (q := (· ≠ k))
      fun _ => not_congr σ.eq_symm_apply).trans (finSuccAboveEquiv k).symm

/-- The map from slots to letters of the blocks `m` laid out in the order given by `σ`: slot `k`
of the `j`-th block, which has size `m (σ j)`, goes to the letter `τ (σ j) k` of block `σ j`.  This
indexing convention is inverse to that of operadic composition: the permutation is
`(σ⁻¹ ∘ (τ₀⁻¹, …, τₙ₋₁⁻¹))⁻¹`. -/
def blockSlotMap {n : ℕ} (m : Fin n → ℕ) (σ : Perm (Fin n)) (τ : ∀ i, Perm (Fin (m i))) :
    Perm (Fin (∑ i, m i)) :=
  (finCongr (Equiv.sum_comp σ m)).symm.trans <| finSigmaFinEquiv.symm.trans <|
    (Equiv.sigmaCongrRight fun j => τ (σ j)).trans <|
      (Equiv.sigmaCongrLeft (β := fun i => Fin (m i)) σ).trans finSigmaFinEquiv

/-- The permutation `σ ⊔ id ∈ Σₙ₊₁`, fixing the last letter.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 125, prose.
Catalogue: qt-con-tensoring-an-unbiased-string-diagram-with-an-object. -/
abbrev sumOneRight {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ (1 : Perm (Fin 1)))

/-- The partial composition `σ ∘ᵢ τ ∈ Σₙ₊ₖ₋₁` of the associative operad: the block composition
`σ ∘ (1, …, τ, …, 1)` with block sizes `(1, …, k, …, 1)` (`k` at `i`), transported along
`1 + ⋯ + k + ⋯ + 1 = n + k - 1`. On one-line words it substitutes the word of `τ` for the letter
`i` of the word of `σ`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Remark 2.33.
Catalogue: qt-con-e-operad-2. -/
def partialComp {n k : ℕ} (i : Fin n) (σ : Perm (Fin n)) (τ : Perm (Fin k)) :
    Perm (Fin (n + k - 1)) :=
  (finCongr (by
      have := i.pos
      rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
      simp only [Pi.one_apply, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ_sdiff,
        Fintype.card_fin, Finset.card_singleton]
      omega : ∑ j, Function.update (1 : Fin n → ℕ) i k j = n + k - 1)).permCongr
    (blockSlotMap (Function.update 1 i k) σ fun j =>
      if h : j = i then cast (by subst h; rw [Function.update_self]) τ
      else cast (by rw [Function.update_of_ne h, Pi.one_apply]) (1 : Perm (Fin 1)))

end Equiv.Perm

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- A homomorphism `F : A × B ⥤ᵖ C` is *cubical*: strictly unital, and the
composition cell `F(f₁, g₁) ≫ F(f₂, g₂) ≅ F(f₁ ≫ f₂, g₁ ≫ g₂)` is an identity when `f₂` or `g₁` is
an identity; so `(f ⊗ 1) ≫ (1 ⊗ g) = f ⊗ g`, while `(1 ⊗ g) ≫ (f ⊗ 1) ≅ f ⊗ g` may be non-trivial.
Compare Schommer-Pries, Def. 2.26(3), pdf p. 144, where the cell is an identity if `f` or `g′`
is an identity (here `f₂` or `g₁`); this is the cubical, not the opcubical, hand. Strict
unitality is a clause of our own (after Gordon–Power–Street),
carried on its own, not printed in that sentence; Remark 2.33 uses the word and defines nothing.
Two-variable only; the `n`-ary notion for `⊗ⁿ` is not covered.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Remark 2.33.
Catalogue: qt-con-gray-tensor-product. -/
def IsCubical (F : A × B ⥤ᵖ C) : Prop :=
  (∀ x, ∃ e, F.mapId x = eqToIso e) ∧
  (∀ {a a' b b' b'' : _} (f : a ⟶ a') (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
    ∃ e, F.mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂) = eqToIso e) ∧
  (∀ {a a' a'' b b' : _} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'') (g : b ⟶ b'),
    ∃ e, F.mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g) = eqToIso e)

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

/-- A *Gray tensor product* of strict 2-categories `A`, `B`: a strict 2-category `A ⊗_G B` with a
cubical homomorphism `A × B ⥤ᵖ A ⊗_G B` through which every cubical homomorphism into a strict
2-category factors by a unique strict 2-functor. This is the characterisation as a representing
object for cubical homomorphisms, not the generators-and-relations construction; test objects
`D` lie only in the same universes `(u, v, w)`. The symmetric monoidal closed structure
(unit, associativity, symmetry, internal hom) is not carried here.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Remark 2.33.
Catalogue: qt-con-gray-tensor-product. -/
structure GrayTensorProduct (A : Type u) [Bicategory.{w, v} A] [Bicategory.Strict A]
    (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] where
  /-- The 2-category `A ⊗_G B`. -/
  carrier : Type u
  [bicategory : Bicategory.{w, v} carrier]
  [strict : Bicategory.Strict carrier]
  /-- The universal cubical homomorphism. -/
  univ : A × B ⥤ᵖ carrier
  univ_isCubical : univ.IsCubical
  /-- The strict 2-functor induced by a cubical homomorphism. -/
  lift {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D] (F : A × B ⥤ᵖ D) :
    F.IsCubical → StrictPseudofunctor carrier D
  univ_comp_lift {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D] (F : A × B ⥤ᵖ D)
    (hF : F.IsCubical) : univ.comp (lift F hF).toPseudofunctor = F
  lift_unique {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    (G G' : StrictPseudofunctor carrier D) :
    univ.comp G.toPseudofunctor = univ.comp G'.toPseudofunctor → G = G'

attribute [instance] GrayTensorProduct.bicategory GrayTensorProduct.strict

variable {M : Type u} [Bicategory.{w, v} M]

/-- The monoidal bicategory `(S, π, U, ν)` on a strict 2-category is a *Gray monoid* (Def. 2.26):
`⊗` is strictly associative and unital on objects; `a, a•, l, l•, r, r•` have identity components,
pseudonaturality cells and adjunction data; `π, λ, μ, ρ` are identities; `⊗` is cubical.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, §C.1, unnumbered.
Catalogue: qt-def-crans-semistrict-symmetric-monoidal-bicategory.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
structure IsGrayMonoid [Bicategory.Strict M] (S : TensorAssociator M) (π : Pentagonator S)
    {U : TensorUnit S} (ν : TwoUnitors U) : Prop where
  tensorObj_assoc (A B C : M) : S.tensorObj (S.tensorObj A B) C = S.tensorObj A (S.tensorObj B C)
  tensorObj_unit_left (A : M) : S.tensorObj U.unit A = A
  tensorObj_unit_right (A : M) : S.tensorObj A U.unit = A
  assocApp (A B C : M) : S.assocApp A B C = eqToHom (tensorObj_assoc A B C)
  assocInvApp (A B C : M) : S.assocInvApp A B C = eqToHom (tensorObj_assoc A B C).symm
  assocNat {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ∃ e, S.assocNat f g h = eqToIso e
  assocInvNat {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ∃ e, S.assocInvNat f g h = eqToIso e
  assocUnit (A B C : M) : ∃ e, S.associator.unit.hom.as.app ((A, B), C) = eqToHom e
  assocCounit (A B C : M) : ∃ e, S.associator.counit.hom.as.app ((A, B), C) = eqToHom e
  lApp (A : M) : U.lApp A = eqToHom (tensorObj_unit_left A)
  rApp (A : M) : U.rApp A = eqToHom (tensorObj_unit_right A)
  lInvApp (A : M) : U.leftUnitor.inv.app A = eqToHom (tensorObj_unit_left A).symm
  rInvApp (A : M) : U.rightUnitor.inv.app A = eqToHom (tensorObj_unit_right A).symm
  lNat {A A' : M} (f : A ⟶ A') : ∃ e, U.lNat f = eqToIso e
  rNat {A A' : M} (f : A ⟶ A') : ∃ e, U.rNat f = eqToIso e
  lUnit (A : M) : ∃ e, U.leftUnitor.unit.hom.as.app A = eqToHom e
  lCounit (A : M) : ∃ e, U.leftUnitor.counit.hom.as.app A = eqToHom e
  rUnit (A : M) : ∃ e, U.rightUnitor.unit.hom.as.app A = eqToHom e
  rCounit (A : M) : ∃ e, U.rightUnitor.counit.hom.as.app A = eqToHom e
  pentagonator (A B C D : M) : ∃ e, π.app A B C D = eqToIso e
  leftApp (A B : M) : ∃ e, ν.leftApp A B = eqToIso e
  middleApp (A B : M) : ∃ e, ν.middleApp A B = eqToIso e
  rightApp (A B : M) : ∃ e, ν.rightApp A B = eqToIso e
  isCubical : S.tensor.IsCubical

/-- The symmetric monoidal bicategory `Sm` on the strict 2-category `M` is a *Crans semistrict
symmetric monoidal 2-category*: its underlying monoidal bicategory is a Gray monoid (CSS.1), the
braiding 1-morphisms `β_{1,x}` and `β_{x,1}` with the unit object are identities, and the six
hexagonators with a unit argument, `R_{1,x|y}`, `R_{x,1|y}`, `R_{x,y|1}`, `S_{1|x,y}`,
`S_{x|1,y}` and `S_{x|y,1}`, are identity 2-cells (CSS.2).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.27.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, §C.1, unnumbered.
Catalogue: qt-def-crans-semistrict-symmetric-monoidal-bicategory. -/
structure IsCransSemistrict [Bicategory.Strict M] {S : TensorAssociator M} {π : Pentagonator S}
    {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
    (Sm : SymmetricMonoidalBicategory S π hπ U ν) : Prop where
  isGrayMonoid : IsGrayMonoid S π ν
  bApp_unit_left (x : M) : ∃ e, Sm.braiding.bApp U.unit x = eqToHom e
  bApp_unit_right (x : M) : ∃ e, Sm.braiding.bApp x U.unit = eqToHom e
  hexR_unit₁ (x y : M) : ∃ e, Sm.hexagonators.hexR U.unit x y = eqToIso e
  hexR_unit₂ (x y : M) : ∃ e, Sm.hexagonators.hexR x U.unit y = eqToIso e
  hexR_unit₃ (x y : M) : ∃ e, Sm.hexagonators.hexR x y U.unit = eqToIso e
  hexS_unit₁ (x y : M) : ∃ e, Sm.hexagonators.hexS U.unit x y = eqToIso e
  hexS_unit₂ (x y : M) : ∃ e, Sm.hexagonators.hexS x U.unit y = eqToIso e
  hexS_unit₃ (x y : M) : ∃ e, Sm.hexagonators.hexS x y U.unit = eqToIso e

section Unbiased

variable (S : TensorAssociator M) (U : TensorUnit S)

/-- The `n`-fold tensor `⊗ⁿ x = x₀ ⊗ (x₁ ⊗ ⋯ ⊗ (xₙ₋₁ ⊗ I))`, `⊗⁰ = I`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.32.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, framed surfaces and the
Cobordism Hypothesis, p. 54, prose.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
def tensorPow : {n : ℕ} → (Fin n → M) → M
  | 0, _ => U.unit
  | _ + 1, x => S.tensorObj (x 0) (tensorPow (Fin.tail x))

/-- `⊗ⁿ` on 1-cells: `f₀ ⊗ (f₁ ⊗ ⋯ ⊗ (fₙ₋₁ ⊗ 1_I))`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.32.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, framed surfaces and the
Cobordism Hypothesis, p. 54, prose.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
def tensorPowHom : {n : ℕ} → {x y : Fin n → M} → (∀ i, x i ⟶ y i) →
    (tensorPow S U x ⟶ tensorPow S U y)
  | 0, _, _, _ => 𝟙 U.unit
  | _ + 1, _, _, f => S.tensorHom (f 0) (tensorPowHom fun i => f i.succ)

/-- `⊗ⁿ` on 2-cells.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.32.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, framed surfaces and the
Cobordism Hypothesis, p. 54, prose.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
def tensorPowMap₂ : {n : ℕ} → {x y : Fin n → M} → {f g : ∀ i, x i ⟶ y i} → (∀ i, f i ⟶ g i) →
    (tensorPowHom S U f ⟶ tensorPowHom S U g)
  | 0, _, _, _, _, _ => 𝟙 _
  | _ + 1, _, _, _, _, η => S.tensor.map₂ (η 0 ×ₘ tensorPowMap₂ fun i => η i.succ)

/-- The composition cell `⊗ⁿ(f ≫ g) ≅ ⊗ⁿ f ≫ ⊗ⁿ g`, from the tensorator.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.32.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, framed surfaces and the
Cobordism Hypothesis, p. 54, prose.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
def tensorPowComp : {n : ℕ} → {x y z : Fin n → M} → (f : ∀ i, x i ⟶ y i) →
    (g : ∀ i, y i ⟶ z i) →
    (tensorPowHom S U (fun i => f i ≫ g i) ≅ tensorPowHom S U f ≫ tensorPowHom S U g)
  | 0, _, _, _, _, _ => (λ_ _).symm
  | _ + 1, _, _, _, f, g =>
    S.tensorHomIso (Iso.refl _) (tensorPowComp (fun i => f i.succ) fun i => g i.succ) ≪≫
      (tensorator S.tensor _ _ _ _).symm

/-- The concatenation `x₀ ⋯ xₙ₋₁ : Fin (m₀ + ⋯ + mₙ₋₁) → M` of words `xᵢ : Fin mᵢ → M`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.32.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
def concatWord {n : ℕ} {m : Fin n → ℕ} (xs : ∀ i, Fin (m i) → M) : Fin (∑ i, m i) → M :=
  fun p => xs (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

variable {S U}

/-- An *unbiased semistrict symmetric monoidal 2-category* on a Gray monoid: transformations
`β^σ : ⊗ⁿ ⟶ ⊗ⁿ ∘ σ` (components, naturality cells and the transformation laws) for `σ ∈ Σₙ`,
invertible modifications `X^{σ,σ'} : β^σ ≫ β^{σ'}σ ≅ β^{σσ'}` and `X^e : 1 ≅ β^e`; (USS.1),
(USS.2) on the components, the naturality cells and `X` (with `β^e` trivial on the empty word: an
identity 1-cell, and `X^e` its identity 2-cell), (USS.3) (`X^{σ⊔id,id⊔σ'}` is `φ⊗` followed by
`X^{id⊔σ',σ⊔id}`, up to the transports of (USS.2)), (USS.4) on the components, the naturality cells,
`X` and `X^e`, and (USS.5): the canonical isomorphism `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` (`blockIso`, defined by
recursion over the arity from `X` and the (USS.2) identifications), `β^σ_{(β^{τᵢ})}` as the
composite of canonical isomorphisms and `X`'s (`braidNat_braid`), and `β^σ` at identities an
identity (`braidNat_id`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.32.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, p. 54, prose.
Catalogue: qt-def-unbiased-semistrict-symmetric-monoidal-2-category. -/
structure UnbiasedSemistrictSymmetricMonoidal [Bicategory.Strict M] (S : TensorAssociator M)
    (π : Pentagonator S) {U : TensorUnit S} (ν : TwoUnitors U) where
  isGrayMonoid : IsGrayMonoid S π ν
  /-- The component `β^σ_x : ⊗ⁿ x ⟶ ⊗ⁿ (x ∘ σ)`. -/
  braid {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M) : tensorPow S U x ⟶ tensorPow S U (x ∘ σ)
  /-- The naturality cell `β^σ_f`. -/
  braidNat {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) :
    tensorPowHom S U f ≫ braid σ y ≅ braid σ x ≫ tensorPowHom S U fun j => f (σ j)
  braidNat_id {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M) :
    ∃ e, braidNat σ (fun i => 𝟙 (x i)) = eqToIso e
  braidNat_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z : Fin n → M} (f : ∀ i, x i ⟶ y i)
    (g : ∀ i, y i ⟶ z i) : (braidNat σ fun i => f i ≫ g i).hom =
      (tensorPowComp S U f g).hom ▷ braid σ z ≫ (α_ _ _ _).hom ≫
        tensorPowHom S U f ◁ (braidNat σ g).hom ≫ (α_ _ _ _).inv ≫
        (braidNat σ f).hom ▷ tensorPowHom S U (fun j => g (σ j)) ≫ (α_ _ _ _).hom ≫
        braid σ x ◁ (tensorPowComp S U (fun j => f (σ j)) fun j => g (σ j)).inv
  braidNat_naturality {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin n → M}
    {f g : ∀ i, x i ⟶ y i} (η : ∀ i, f i ⟶ g i) :
    tensorPowMap₂ S U η ▷ braid σ y ≫ (braidNat σ g).hom =
      (braidNat σ f).hom ≫ braid σ x ◁ tensorPowMap₂ S U fun j => η (σ j)
  /-- The component `X^{σ,σ'}_x`. -/
  X {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin n → M) :
    braid σ x ≫ braid σ' (x ∘ σ) ≅ braid (σ * σ') x
  X_naturality {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) :
    tensorPowHom S U f ◁ (X σ σ' y).hom ≫ (braidNat (σ * σ') f).hom =
      (pasteNat (braidNat σ f) (braidNat σ' fun j => f (σ j))).hom ≫
        (X σ σ' x).hom ▷ tensorPowHom S U fun j => f ((σ * σ') j)
  /-- The component `X^e_x`. -/
  Xe {n : ℕ} (x : Fin n → M) : 𝟙 (tensorPow S U x) ≅ braid 1 x
  Xe_naturality {n : ℕ} {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) :
    tensorPowHom S U f ◁ (Xe y).hom ≫ (braidNat 1 f).hom =
      (idNat _).hom ≫ (Xe x).hom ▷ tensorPowHom S U f
  X_assoc {n : ℕ} (σ σ' σ'' : Equiv.Perm (Fin n)) (x : Fin n → M) :
    HEq ((X σ σ' x).hom ▷ braid σ'' ((x ∘ σ) ∘ σ') ≫ (X (σ * σ') σ'' x).hom)
      ((α_ _ _ _).hom ≫ braid σ x ◁ (X σ' σ'' (x ∘ σ)).hom ≫ (X σ (σ' * σ'') x).hom)
  X_right_unit {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M) :
    braid σ x ◁ (Xe (x ∘ σ)).hom ≫ (X σ 1 x).hom = (ρ_ _).hom
  X_left_unit {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → M) :
    (Xe x).hom ▷ braid σ x ≫ (X 1 σ x).hom = (λ_ _).hom
  braid_sum_left {k n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (k + n) → M) :
    HEq (braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ)) x)
      (S.tensorHom (𝟙 (tensorPow S U fun i => x (Fin.castAdd n i)))
        (braid σ fun i => x (Fin.natAdd k i)))
  braid_sum_right {n k : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin (n + k) → M) :
    HEq (braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) x)
      (S.tensorHom (braid σ fun i => x (Fin.castAdd k i))
        (𝟙 (tensorPow S U fun i => x (Fin.natAdd n i))))
  /-- (USS.2) on naturality cells: `β^{id⊔σ}_{(f)}` is the naturality cell of `id ⊗ β^σ`. -/
  braidNat_sum_left {k n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin (k + n) → M}
    (f : ∀ i, x i ⟶ y i) :
    HEq (braidNat (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ)) f).hom
      (S.tensorNat (idNat (tensorPowHom S U fun i => f (Fin.castAdd n i)))
        (braidNat σ fun i => f (Fin.natAdd k i))).hom
  /-- (USS.2) on naturality cells: `β^{σ⊔id}_{(f)}` is the naturality cell of `β^σ ⊗ id`. -/
  braidNat_sum_right {n k : ℕ} (σ : Equiv.Perm (Fin n)) {x y : Fin (n + k) → M}
    (f : ∀ i, x i ⟶ y i) :
    HEq (braidNat (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) f).hom
      (S.tensorNat (braidNat σ fun i => f (Fin.castAdd k i))
        (idNat (tensorPowHom S U fun i => f (Fin.natAdd n i)))).hom
  X_sum_left {k n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin (k + n) → M) :
    HEq (X (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ))
        (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x).hom
      (S.tensorHomIso (Iso.refl (𝟙 (tensorPow S U fun i => x (Fin.castAdd n i))))
        (X σ σ' fun i => x (Fin.natAdd k i))).hom
  X_sum_right {n k : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin (n + k) → M) :
    HEq (X (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
        (finSumFinEquiv.permCongr (Equiv.sumCongr σ' 1)) x).hom
      (S.tensorHomIso (X σ σ' fun i => x (Fin.castAdd k i))
        (Iso.refl (𝟙 (tensorPow S U fun i => x (Fin.natAdd n i))))).hom
  /-- (USS.2), `n = 0`: `β^e` on the empty word is the identity 1-cell of the unit. -/
  braid_zero (x : Fin 0 → M) : ∃ e, braid 1 x = eqToHom e
  /-- (USS.2), `n = 0`: `X^e` on the empty word is an identity 2-cell. -/
  Xe_zero (x : Fin 0 → M) (e : 𝟙 (tensorPow S U x) = braid 1 x) : (Xe x).hom = eqToHom e := by
    intros; rfl
  /-- (USS.3): with `L = σ ⊔ id`, `R = id ⊔ σ'`, `X^{L,R}` equals the interchanger
  `φ⊗ : (β^σ ⊗ 1) ≫ (1 ⊗ β^{σ'}) ⟶ (1 ⊗ β^{σ'}) ≫ (β^σ ⊗ 1)` followed by `X^{R,L}`, for any
  transports `c`, `φ`, `ψ` of `β^R ≫ β^L`, `φ⊗`, `X^{R,L}` to the boundary of `X^{L,R}`. -/
  X_interchange {n k : ℕ} (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin k))
    (x : Fin (n + k) → M)
    {c : tensorPow S U x ⟶ tensorPow S U ((x ∘ finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) ∘
      finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))}
    (hc : HEq c (braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x ≫
      braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
        (x ∘ finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))))
    (φ : braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) x ≫
      braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))
        (x ∘ finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) ⟶ c)
    (hφ : HEq φ (S.tensorNat (idNat (braid σ fun i => x (Fin.castAdd k i)))
      (idNat (braid σ' fun i => x (Fin.natAdd n i))).symm).hom)
    {d : tensorPow S U x ⟶ tensorPow S U ((x ∘ finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) ∘
      finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))}
    (hd : HEq d (braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ') *
      finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) x))
    (ψ : c ⟶ d) (hψ : HEq ψ (X (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))
      (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) x).hom) :
    HEq (X (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
      (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x).hom (φ ≫ ψ)
  braid_blockComp {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin (∑ i, m i) → M) :
    HEq (braid (Equiv.Perm.blockSlotMap m σ fun _ => 1) x)
      (braid σ fun j => tensorPow S U fun t => x (finSigmaFinEquiv ⟨j, t⟩))
  /-- (USS.4) on naturality cells: `β^{σ̃}_{(f)}` is `β^σ` at the blockwise tensors of `f`. -/
  braidNat_blockComp {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    {x y : Fin (∑ i, m i) → M} (f : ∀ i, x i ⟶ y i) :
    HEq (braidNat (Equiv.Perm.blockSlotMap m σ fun _ => 1) f).hom
      (braidNat σ fun j => tensorPowHom S U fun t => f (finSigmaFinEquiv ⟨j, t⟩)).hom
  Xe_blockComp {n : ℕ} (m : Fin n → ℕ) (x : Fin (∑ i, m i) → M) :
    HEq (Xe x).hom (Xe fun j => tensorPow S U fun t => x (finSigmaFinEquiv ⟨j, t⟩)).hom
  X_blockComp {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n)) (x : Fin (∑ i, m i) → M) :
    HEq (X (Equiv.Perm.blockSlotMap m σ fun _ => 1) ((finCongr (Equiv.sum_comp σ m)).permCongr
        (Equiv.Perm.blockSlotMap (fun j => m (σ j)) σ' fun _ => 1)) x).hom
      (X σ σ' fun j => tensorPow S U fun t => x (finSigmaFinEquiv ⟨j, t⟩)).hom
  /-- The canonical 2-isomorphism `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` onto any transport `c` of `β^{⊔τᵢ}` (at the
  concatenated word) to the boundary of `⊗ⁿ β^{τᵢ}`; `blockIso_zero`, `blockIso_succ` define it by
  recursion over the arity. -/
  blockIso {n : ℕ} (m : Fin n → ℕ) (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M)
    {c : tensorPow S U (fun i => tensorPow S U (xs i)) ⟶
      tensorPow S U (fun i => tensorPow S U (xs i ∘ τ i))}
    (hc : HEq c (braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord xs))) :
    tensorPowHom S U (fun i => braid (τ i) (xs i)) ≅ c
  /-- Arity `0`: the canonical isomorphism is the identity of `1_I`. -/
  blockIso_zero (m : Fin 0 → ℕ) (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M)
    {c : tensorPow S U (fun i => tensorPow S U (xs i)) ⟶
      tensorPow S U (fun i => tensorPow S U (xs i ∘ τ i))}
    (hc : HEq c (braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord xs))) :
    HEq (blockIso m τ xs hc).hom (𝟙 (𝟙 U.unit))
  /-- Arity `n + 1`: `β^{τ₀} ⊗ ⊗ⁿ β^{τᵢ₊₁} ≅ β^{τ₀} ⊗ β^{⊔τᵢ₊₁} = β^{τ₀ ⊔ id} ≫ β^{id ⊔ (⊔τᵢ₊₁)}`
  (cubicality and (USS.2)) followed by `X^{τ₀ ⊔ id, id ⊔ (⊔τᵢ₊₁)}`, for any transport `ψ` of that
  `X` to the boundary. -/
  blockIso_succ {n : ℕ} (m : Fin (n + 1) → ℕ) (τ : ∀ i, Equiv.Perm (Fin (m i)))
    (xs : ∀ i, Fin (m i) → M)
    {c : tensorPow S U (fun i => tensorPow S U (xs i)) ⟶
      tensorPow S U (fun i => tensorPow S U (xs i ∘ τ i))}
    (hc : HEq c (braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord xs)))
    {c' : tensorPow S U (fun i => tensorPow S U (xs i.succ)) ⟶
      tensorPow S U (fun i => tensorPow S U (xs i.succ ∘ τ i.succ))}
    (hc' : HEq c' (braid (Equiv.Perm.blockSlotMap (fun i => m i.succ) 1 fun i => τ i.succ)
      (concatWord fun i => xs i.succ)))
    (ψ : S.tensorHom (braid (τ 0) (xs 0)) c' ⟶ c)
    (hψ : HEq ψ (X (finSumFinEquiv.permCongr (Equiv.sumCongr (τ 0) 1))
      (finSumFinEquiv.permCongr
        (Equiv.sumCongr 1 (Equiv.Perm.blockSlotMap (fun i => m i.succ) 1 fun i => τ i.succ)))
      (Fin.append (xs 0) (concatWord fun i => xs i.succ))).hom) :
    (blockIso m τ xs hc).hom =
      (S.tensorHomIso (Iso.refl _) (blockIso _ _ _ hc')).hom ≫ ψ
  /-- (USS.5), first clause: the naturality cell `β^σ_{(β^{τᵢ})}` is the composite
  `⊗ⁿ β^{τᵢ} ≫ β^σ ≅ β^{⊔τᵢ} ≫ β^{σ̃} ≅ β^{(⊔τᵢ) σ̃} = β^{σ̃ (⊔τ_{σ i})} ≅ β^{σ̃} ≫ β^{⊔τ_{σ i}}
  ≅ β^σ ≫ ⊗ⁿ β^{τ_{σ i}}` of canonical isomorphisms and `X`'s (`σ̃` the block permutation, (USS.4)),
  for any transports `ψ`, `ψ'` of `X` and `X⁻¹` to the boundaries. -/
  braidNat_braid {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M)
    {c : tensorPow S U (fun i => tensorPow S U (xs i)) ⟶
      tensorPow S U (fun i => tensorPow S U (xs i ∘ τ i))}
    (hc : HEq c (braid (Equiv.Perm.blockSlotMap m 1 τ) (concatWord xs)))
    {c' : tensorPow S U (fun i => tensorPow S U (xs (σ i))) ⟶
      tensorPow S U (fun i => tensorPow S U (xs (σ i) ∘ τ (σ i)))}
    (hc' : HEq c' (braid (Equiv.Perm.blockSlotMap (fun i => m (σ i)) 1 fun i => τ (σ i))
      (concatWord fun i => xs (σ i))))
    {e : tensorPow S U (fun i => tensorPow S U (xs i)) ⟶
      tensorPow S U (fun i => tensorPow S U (xs (σ i) ∘ τ (σ i)))}
    (ψ : c ≫ braid σ (fun i => tensorPow S U (xs i ∘ τ i)) ⟶ e)
    (hψ : HEq ψ (X (Equiv.Perm.blockSlotMap m 1 τ) (Equiv.Perm.blockSlotMap m σ fun _ => 1)
      (concatWord xs)).hom)
    (ψ' : e ⟶ braid σ (fun i => tensorPow S U (xs i)) ≫ c')
    (hψ' : HEq ψ' (X (Equiv.Perm.blockSlotMap m σ fun _ => 1)
      ((finCongr (Equiv.sum_comp σ m)).permCongr
        (Equiv.Perm.blockSlotMap (fun i => m (σ i)) 1 fun i => τ (σ i))) (concatWord xs)).inv) :
    (braidNat σ fun i => braid (τ i) (xs i)).hom =
      (blockIso m τ xs hc).hom ▷ _ ≫ ψ ≫ ψ' ≫ _ ◁ (blockIso _ _ (fun i => xs (σ i)) hc').inv

end Unbiased

/-- A category is *free on a graph*: a prefunctor `φ : V ⥤q C` out of a quiver, bijective on
objects, whose extension `Paths.lift φ : Paths V ⥤ C` to the path category is full and faithful
(an isomorphism of categories `Paths V ≅ C`). By Lack's characterisation, an outside theorem that
the source does not print and that is not proved here, a strict 2-category is cofibrant in Lack's
model structure on `2Cat` exactly when its underlying 1-category is free on a graph.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Remark 2.33
(cofibrant 2-categories in the Lack model structure, read by Lack's characterisation).
Catalogue: qt-con-e-operad-2. -/
def _root_.CategoryTheory.IsFreeOnGraph (C : Type u) [Category.{v} C] : Prop :=
  ∃ (V : Type u) (_ : Quiver.{v} V) (φ : V ⥤q C),
    Function.Bijective φ.obj ∧ (Paths.lift φ).Full ∧ (Paths.lift φ).Faithful

/-- An *E∞ operad in Gray*: cofibrant strict 2-categories `E(n)`, each biequivalent to the point,
with a free strict `Σₙ`-action, a unit `1 ∈ E(1)` and partial compositions
`∘ᵢ : E(n) ⊗_G E(k) → E(n + k - 1)` given as cubical homomorphisms out of `E(n) × E(k)`. The operad
laws hold as equalities of homomorphisms, so on the composition and identity cells too (as `HEq`
where the arities agree only propositionally): both unit laws (`(1, -) ∘₀` and `(-, 1) ∘ᵢ` are the
identity), sequential associativity (`(a ∘ᵢ b) ∘_{i+j} c = a ∘ᵢ (b ∘ⱼ c)`), and equivariance
(`(σ a) ∘ᵢ (τ b) = (σ ∘ᵢ τ) (a ∘_{σ⁻¹ i} b)`, with `σ ∘ᵢ τ` the partial composition of the
associative operad, `Equiv.Perm.partialComp`); their values on objects, 1-cells and 2-cells are
also listed. Parallel associativity `(a ∘ᵢ b) ∘_{i'+k-1} c = (a ∘_{i'} c) ∘ᵢ b` (`i < i'`) is
precomposed with the Gray symmetry of the last two factors, which keeps the order of the moves:
on objects; on a 1-cell `(f, g, h)` the left side, which moves `f`, then `g`, then `h`, is the
right side's composite of the move of `f` and `g` followed by the move of `h`; on 2-cells the
horizontal composite of the two; and the interchanger of the `h`- and `g`-moves on the left is the
inverse of the interchanger of the `g`- and `h`-moves on the right.
Cofibrancy of `E(n)` in Lack's model structure is carried in Lack's characterisation (not proved
here): the underlying 1-category of each `E(n)` is free on a graph (`IsFreeOnGraph`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Remark 2.33.
Catalogue: qt-con-e-operad-2. -/
structure GrayEInfinityOperad where
  /-- The 2-category `E(n)` of `n`-ary operations. -/
  ops : ℕ → Type u
  [bicategory (n : ℕ) : Bicategory.{w, v} (ops n)]
  [strict (n : ℕ) : Bicategory.Strict (ops n)]
  /-- The `Σₙ`-action. -/
  act {n : ℕ} (σ : Equiv.Perm (Fin n)) : StrictPseudofunctor (ops n) (ops n)
  act_one (n : ℕ) : act (1 : Equiv.Perm (Fin n)) = StrictPseudofunctor.id _
  act_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : act (σ * τ) = (act τ).comp (act σ)
  act_free {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ops n) : (act σ).obj a = a → σ = 1
  nonempty (n : ℕ) : Nonempty (ops n)
  hom_nonempty {n : ℕ} (a b : ops n) : Nonempty (a ⟶ b)
  iso_nonempty {n : ℕ} {a b : ops n} (f g : a ⟶ b) : Nonempty (f ≅ g)
  hom₂_subsingleton {n : ℕ} {a b : ops n} (f g : a ⟶ b) : Subsingleton (f ⟶ g)
  /-- `E(n)` is a cofibrant 2-category (in the Lack model structure), in Lack's characterisation:
  its underlying 1-category is free on a graph. -/
  cofibrant (n : ℕ) : IsFreeOnGraph (ops n)
  /-- The unit `1 ∈ E(1)`. -/
  unit : ops 1
  /-- The partial composition `∘ᵢ`. -/
  partialComp {n k : ℕ} (i : Fin n) : ops n × ops k ⥤ᵖ ops (n + k - 1)
  partialComp_isCubical {n k : ℕ} (i : Fin n) : (partialComp (k := k) i).IsCubical
  unit_comp {k : ℕ} (a : ops k) : HEq ((partialComp (0 : Fin 1)).obj (unit, a)) a
  comp_unit {n : ℕ} (i : Fin n) (a : ops n) : HEq ((partialComp i).obj (a, unit)) a
  unit_comp_map {k : ℕ} {a b : ops k} (f : a ⟶ b) :
    HEq ((partialComp (0 : Fin 1)).map (𝟙 unit ×ₘ f)) f
  comp_unit_map {n : ℕ} (i : Fin n) {a b : ops n} (f : a ⟶ b) :
    HEq ((partialComp i).map (f ×ₘ 𝟙 unit)) f
  unit_comp_map₂ {k : ℕ} {a b : ops k} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq ((partialComp (k := k) (0 : Fin 1)).map₂
      (f := 𝟙 unit ×ₘ f) (g := 𝟙 unit ×ₘ g) (𝟙 (𝟙 unit), η)) η
  comp_unit_map₂ {n : ℕ} (i : Fin n) {a b : ops n} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq ((partialComp (k := 1) i).map₂
      (f := f ×ₘ 𝟙 unit) (g := g ×ₘ 𝟙 unit) (η, 𝟙 (𝟙 unit))) η
  /-- The unit law `(1, -) ∘₀ = id` as homomorphisms. -/
  unit_comp_pseudofunctor {k : ℕ} :
    HEq ((Prod.sectR unit (ops k)).toPseudofunctor.comp (partialComp (0 : Fin 1)))
      (Pseudofunctor.id (ops k))
  /-- The unit law `(-, 1) ∘ᵢ = id` as homomorphisms. -/
  comp_unit_pseudofunctor {n : ℕ} (i : Fin n) :
    HEq ((Prod.sectL (ops n) unit).toPseudofunctor.comp (partialComp (k := 1) i))
      (Pseudofunctor.id (ops n))
  /-- Sequential associativity as homomorphisms `(E(n) × E(k)) × E(l) ⥤ᵖ E(n + k + l - 2)`. -/
  assoc_seq_pseudofunctor {n k l : ℕ} (i : Fin n) (j : Fin k) :
    HEq (((partialComp (k := k) i).prod (Pseudofunctor.id (ops l))).comp
        (partialComp (n := n + k - 1) (k := l) ⟨i + j, by omega⟩))
      ((Bicategory.Prod.reassoc (ops n) (ops k) (ops l)).toPseudofunctor.comp
        (((Pseudofunctor.id (ops n)).prod (partialComp (k := l) j)).comp
          (partialComp (n := n) (k := k + l - 1) i)))
  assoc_seq {n k l : ℕ} (i : Fin n) (j : Fin k) (a : ops n) (b : ops k) (c : ops l) :
    HEq ((partialComp (n := n + k - 1) (k := l) ⟨i + j, by omega⟩).obj
        ((partialComp i).obj (a, b), c))
      ((partialComp i).obj (a, (partialComp j).obj (b, c)))
  assoc_seq_map {n k l : ℕ} (i : Fin n) (j : Fin k) {a a' : ops n} {b b' : ops k} {c c' : ops l}
    (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    HEq ((partialComp (n := n + k - 1) (k := l) ⟨i + j, by omega⟩).map
        ((partialComp i).map (f ×ₘ g) ×ₘ h))
      ((partialComp i).map (f ×ₘ (partialComp j).map (g ×ₘ h)))
  assoc_seq_map₂ {n k l : ℕ} (i : Fin n) (j : Fin k) {a a' : ops n} {b b' : ops k}
    {c c' : ops l} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {h h' : c ⟶ c'} (η : f ⟶ f') (θ : g ⟶ g')
    (ζ : h ⟶ h') :
    HEq ((partialComp (n := n + k - 1) (k := l) ⟨i + j, by omega⟩).map₂
        (f := (partialComp i).map (f ×ₘ g) ×ₘ h) (g := (partialComp i).map (f' ×ₘ g') ×ₘ h')
        ((partialComp i).map₂ (η ×ₘ θ), ζ))
      ((partialComp i).map₂ (f := f ×ₘ (partialComp j).map (g ×ₘ h))
        (g := f' ×ₘ (partialComp j).map (g' ×ₘ h')) (η, (partialComp j).map₂ (θ ×ₘ ζ)))
  assoc_par {n k l : ℕ} (i i' : Fin n) (hi : i < i') (a : ops n) (b : ops k) (c : ops l) :
    HEq ((partialComp (n := n + k - 1) (k := l) ⟨i' + k - 1, by omega⟩).obj
        ((partialComp i).obj (a, b), c))
      ((partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).obj ((partialComp i').obj (a, c), b))
  assoc_par_map {n k l : ℕ} (i i' : Fin n) (hi : i < i') {a a' : ops n} {b b' : ops k}
    {c c' : ops l} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    HEq ((partialComp (n := n + k - 1) (k := l) ⟨i' + k - 1, by omega⟩).map
        ((partialComp i).map (f ×ₘ g) ×ₘ h))
      ((partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).map
          ((partialComp i').map (f ×ₘ 𝟙 c) ×ₘ g) ≫
        (partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).map
          ((partialComp i').map (𝟙 a' ×ₘ h) ×ₘ 𝟙 b'))
  assoc_par_map₂ {n k l : ℕ} (i i' : Fin n) (hi : i < i') {a a' : ops n} {b b' : ops k}
    {c c' : ops l} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {h h' : c ⟶ c'} (η : f ⟶ f') (θ : g ⟶ g')
    (ζ : h ⟶ h') :
    HEq ((partialComp (n := n + k - 1) (k := l) ⟨i' + k - 1, by omega⟩).map₂
        (f := (partialComp i).map (f ×ₘ g) ×ₘ h) (g := (partialComp i).map (f' ×ₘ g') ×ₘ h')
        ((partialComp i).map₂ (η ×ₘ θ), ζ))
      (((partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).map₂
          (f := (partialComp i').map (f ×ₘ 𝟙 c) ×ₘ g)
          (g := (partialComp i').map (f' ×ₘ 𝟙 c) ×ₘ g')
          ((partialComp i').map₂ (η ×ₘ 𝟙 (𝟙 c)), θ) ▷
            (partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).map
              ((partialComp i').map (𝟙 a' ×ₘ h) ×ₘ 𝟙 b')) ≫
        ((partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).map
            ((partialComp i').map (f' ×ₘ 𝟙 c) ×ₘ g') ◁
          (partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩).map₂
            (f := (partialComp i').map (𝟙 a' ×ₘ h) ×ₘ 𝟙 b')
            (g := (partialComp i').map (𝟙 a' ×ₘ h') ×ₘ 𝟙 b')
            ((partialComp i').map₂ (𝟙 (𝟙 a') ×ₘ ζ), 𝟙 (𝟙 b'))))
  /-- The interchanger of the `h`- and `g`-moves of `(a ∘ᵢ b) ∘_{i'+k-1} c` is the inverse of the
  interchanger of the `g`- and `h`-moves of `(a ∘_{i'} c) ∘ᵢ b`. -/
  assoc_par_mapComp {n k l : ℕ} (i i' : Fin n) (hi : i < i') (a : ops n) {b b' : ops k}
    {c c' : ops l} (g : b ⟶ b') (h : c ⟶ c') :
    HEq ((((partialComp (k := k) i).prod (Pseudofunctor.id (ops l))).comp
        (partialComp (n := n + k - 1) (k := l) ⟨i' + k - 1, by omega⟩)).mapComp
          ((𝟙 a ×ₘ 𝟙 b) ×ₘ h) ((𝟙 a ×ₘ g) ×ₘ 𝟙 c')).hom
      ((((partialComp (k := l) i').prod (Pseudofunctor.id (ops k))).comp
        (partialComp (n := n + l - 1) (k := k) ⟨i, by omega⟩)).mapComp
          ((𝟙 a ×ₘ 𝟙 c) ×ₘ g) ((𝟙 a ×ₘ h) ×ₘ 𝟙 b')).inv
  partialComp_act {n k : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (a : ops n) (b : ops k) :
    (partialComp i).obj ((act σ).obj a, (act τ).obj b) =
      (act (σ.partialComp i τ)).obj ((partialComp (σ⁻¹ i)).obj (a, b))
  partialComp_act_map {n k : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    {a a' : ops n} {b b' : ops k} (f : a ⟶ a') (g : b ⟶ b') :
    HEq ((partialComp i).map ((act σ).map f ×ₘ (act τ).map g))
      ((act (σ.partialComp i τ)).map ((partialComp (σ⁻¹ i)).map (f ×ₘ g)))
  partialComp_act_map₂ {n k : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    {a a' : ops n} {b b' : ops k} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f') (θ : g ⟶ g') :
    HEq ((partialComp i).map₂ (f := (act σ).map f ×ₘ (act τ).map g)
        (g := (act σ).map f' ×ₘ (act τ).map g') ((act σ).map₂ η, (act τ).map₂ θ))
      ((act (σ.partialComp i τ)).map₂
        ((partialComp (σ⁻¹ i)).map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η, θ)))
  /-- Equivariance as homomorphisms `E(n) × E(k) ⥤ᵖ E(n + k - 1)`. -/
  partialComp_act_pseudofunctor {n k : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) :
    ((act σ).toPseudofunctor.prod (act τ).toPseudofunctor).comp (partialComp i) =
      (partialComp (σ⁻¹ i)).comp (act (σ.partialComp i τ)).toPseudofunctor

attribute [instance] GrayEInfinityOperad.bicategory GrayEInfinityOperad.strict

end CategoryTheory.Bicategory
