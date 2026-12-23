/-
A pair of bimodule categories of families with both zigzags, without the association.
-/
import Canon.Lemmas.BraidedDualizability.UnitActionProducts
import Canon.Lemmas.BraidedDualizability.FamilyDual.Externals
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# A non-duality with both zigzags in permuted bracketings

On the families indexed by two points, let the evaluation and the coevaluation be the vector
spaces, acted on through one index `(kept, kept)` of the pairs. They are not a duality: an
idempotent that is zero at `kept` and not zero acts by zero on the evaluation. When the two
bracketings of the triples are matched with the outer indices exchanged, both zigzags are
nevertheless the identity. So the association of the two bracketings is needed in a duality.

* `FamilyDual.pointEv`, `FamilyDual.pointCoev`.
* `FamilyDual.exists_pointZigzag`, `FamilyDual.exists_pointZigzag'`: the zigzags, the association
  left out.
* `FamilyDual.unitActLeft_otherPoint`: the idempotent acts by zero.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open TensorCat (unitEndMap IsCentralUnitEnd)
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

attribute [local instance] famPreadditive famLinear

/-- Two points. -/
abbrev Two : Type u :=
  ULift.{u} Bool

/-- The point of the two that the evaluation keeps. -/
abbrev kept : Two.{u} :=
  ULift.up false

/-- The pair of indices through which the evaluation is acted on. -/
abbrev keptPair : Two.{u} × Two.{u} :=
  (kept, kept)

variable (k) in
/-- The vector spaces, acted on by the pairs of families through `(kept, kept)`. -/
noncomputable abbrev pointEv :
    BimodCatB (famTens k (Two.{u} × Two.{u})) (BrTensCat.vect k).toTensCat :=
  famBimodRight fun _ : PUnit.{u + 1} => keptPair.{u}

variable (k) in
/-- The vector spaces, acting to the pairs of families through `(kept, kept)`. -/
noncomputable abbrev pointCoev :
    BimodCatB (BrTensCat.vect k).toTensCat (famTens k (Two.{u} × Two.{u})) :=
  famBimodLeft fun _ : PUnit.{u + 1} => keptPair.{u}

/-- The triple in which an index is completed by `(kept, kept)`. -/
abbrev keptTriple (s : Two.{u}) : Two.{u} × (Two.{u} × Two.{u}) :=
  (s, keptPair.{u})

/-- The completion is injective. -/
theorem injective_keptTriple : Function.Injective keptTriple.{u} :=
  fun _ _ h => congrArg Prod.fst h

variable (k) in
/-- The first factor of either zigzag. -/
noncomputable abbrev pointFirst :
    BimodCatB (famTens k Two.{u}) (famTens k (Two.{u} × (Two.{u} × Two.{u}))) :=
  famBimod id keptTriple.{u}

variable (k) in
/-- The second factor of either zigzag. -/
noncomputable abbrev pointSecond :
    BimodCatB (famTens k (Two.{u} × (Two.{u} × Two.{u}))) (famTens k Two.{u}) :=
  famBimod keptTriple.{u} id

variable (k) in
/-- A product presenting `id ⊠ coev`. -/
noncomputable def pointIdCoev :
    BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u})) (pointCoev k)
      (famUnitRight k Two.{u}) (famProduct (Equiv.refl _)) (pointFirst k) where
  functor := Functor.curry.obj
    (famTensor (fun s : Two.{u} => s) (fun _ : Two.{u} => PUnit.unit.{u + 1}))
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.prodPUnit.{u} Two.{u}).symm
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ s) a₂ (m s) (n PUnit.unit)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s) (n PUnit.unit) (b₁ s) (b₂ keptPair.{u})
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ s) f₂ (g s) (h PUnit.unit)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s) (h PUnit.unit) (f₁ s) (f₂ keptPair.{u})
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ s) (a₁' s) a₂ a₂' (m s) (n PUnit.unit)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s) (n PUnit.unit)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s) (n PUnit.unit) (b₁ s) (b₁' s) (b₂ keptPair.{u}) (b₂' keptPair.{u})
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s) (n PUnit.unit)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ s) a₂ (m s) (n PUnit.unit) (b₁ s) (b₂ keptPair.{u})

variable (k) in
/-- A product presenting `ev ⊠ id`, with the outer indices exchanged. -/
noncomputable def pointEvId :
    BimodCatB.ExternalProduct (pointEv k) (BimodCatB.regular (famTens k Two.{u}))
      (famProduct (reverseLeft Two.{u})) (famUnitLeft k Two.{u}) (pointSecond k) where
  functor := Functor.curry.obj
    (famTensor (fun _ : Two.{u} => PUnit.unit.{u + 1}) (fun s : Two.{u} => s))
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.punitProd.{u} Two.{u}).symm
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ keptPair.{u}) (a₂ s) (m PUnit.unit) (n s)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m PUnit.unit) (n s) b₁ (b₂ s)
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ keptPair.{u}) (f₂ s) (g PUnit.unit) (h s)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g PUnit.unit) (h s) f₁ (f₂ s)
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ keptPair.{u}) (a₁' keptPair.{u}) (a₂ s) (a₂' s) (m PUnit.unit) (n s)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m PUnit.unit) (n s)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m PUnit.unit) (n s) b₁ b₁' (b₂ s) (b₂' s)
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m PUnit.unit) (n s)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ keptPair.{u}) (a₂ s) (m PUnit.unit) (n s) b₁ (b₂ s)

variable (k) in
/-- A product presenting `coev ⊠ id`, with the outer indices exchanged. -/
noncomputable def pointCoevId :
    BimodCatB.ExternalProduct (pointCoev k) (BimodCatB.regular (famTens k Two.{u}))
      (famUnitLeft k Two.{u}) (famProduct (reverseLeft Two.{u})) (pointFirst k) where
  functor := Functor.curry.obj
    (famTensor (fun _ : Two.{u} => PUnit.unit.{u + 1}) (fun s : Two.{u} => s))
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.punitProd.{u} Two.{u}).symm
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      a₁ (a₂ s) (m PUnit.unit) (n s)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m PUnit.unit) (n s) (b₁ keptPair.{u}) (b₂ s)
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      f₁ (f₂ s) (g PUnit.unit) (h s)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g PUnit.unit) (h s) (f₁ keptPair.{u}) (f₂ s)
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      a₁ a₁' (a₂ s) (a₂' s) (m PUnit.unit) (n s)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m PUnit.unit) (n s)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m PUnit.unit) (n s) (b₁ keptPair.{u}) (b₁' keptPair.{u}) (b₂ s) (b₂' s)
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m PUnit.unit) (n s)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      a₁ (a₂ s) (m PUnit.unit) (n s) (b₁ keptPair.{u}) (b₂ s)

variable (k) in
/-- A product presenting `id ⊠ ev`. -/
noncomputable def pointIdEv :
    BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u})) (pointEv k)
      (famProduct (Equiv.refl _)) (famUnitRight k Two.{u}) (pointSecond k) where
  functor := Functor.curry.obj
    (famTensor (fun s : Two.{u} => s) (fun _ : Two.{u} => PUnit.unit.{u + 1}))
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.prodPUnit.{u} Two.{u}).symm
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ s) (a₂ keptPair.{u}) (m s) (n PUnit.unit)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s) (n PUnit.unit) (b₁ s) b₂
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ s) (f₂ keptPair.{u}) (g s) (h PUnit.unit)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s) (h PUnit.unit) (f₁ s) f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ s) (a₁' s) (a₂ keptPair.{u}) (a₂' keptPair.{u}) (m s) (n PUnit.unit)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s) (n PUnit.unit)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s) (n PUnit.unit) (b₁ s) (b₁' s) b₂ b₂'
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s) (n PUnit.unit)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ s) (a₂ keptPair.{u}) (m s) (n PUnit.unit) (b₁ s) b₂

variable (k) in
/-- The two factors compose to the identity bimodule category. -/
noncomputable def pointComposite :
    BimodCatB.Composite (pointFirst.{u} k) (pointSecond k)
      (BimodCatB.regular (famTens k Two.{u})) :=
  famComposite (α := id) (β := id) id id (fun _ => rfl) Function.injective_id
    injective_keptTriple fun i _ _ => ⟨i, rfl⟩

variable (k) in
/-- The first zigzag of `pointEv` and `pointCoev`, the association of the bracketings left out. -/
theorem exists_pointZigzag :
    ∃ (W : TensCat k) (T : TensCat.Product (famTens k Two.{u}) (famTens k (Two.{u} × Two.{u})) W)
      (T' : TensCat.Product (famTens k (Two.{u} × Two.{u})) (famTens k Two.{u}) W)
      (U : TensCat.Product (famTens k Two.{u}) (BrTensCat.vect k).toTensCat (famTens k Two.{u}))
      (U' : TensCat.Product (BrTensCat.vect k).toTensCat (famTens k Two.{u}) (famTens k Two.{u}))
      (I : BimodCatB (famTens k Two.{u}) W) (J : BimodCatB W (famTens k Two.{u}))
      (Z : BimodCatB (famTens k Two.{u}) (famTens k Two.{u})),
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u}))
          (pointCoev k) U T I) ∧
          Nonempty (BimodCatB.ExternalProduct (pointEv k)
            (BimodCatB.regular (famTens k Two.{u})) T' U' J) ∧
            Nonempty (BimodCatB.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatB.regular (famTens k Two.{u}))) :=
  ⟨_, famProduct (Equiv.refl _), famProduct (reverseLeft Two.{u}), famUnitRight k Two.{u},
    famUnitLeft k Two.{u}, pointFirst k, pointSecond k, BimodCatB.regular (famTens k Two.{u}),
    isRightUnitProduct_famTensorRight, isLeftUnitProduct_famTensorLeft,
    ⟨pointIdCoev k⟩, ⟨pointEvId k⟩, ⟨pointComposite k⟩,
    ⟨Bicategory.Equivalence.id _⟩⟩

variable (k) in
/-- The second zigzag of `pointEv` and `pointCoev`, the association left out. -/
theorem exists_pointZigzag' :
    ∃ (W : TensCat k) (T : TensCat.Product (famTens k Two.{u}) (famTens k (Two.{u} × Two.{u})) W)
      (T' : TensCat.Product (famTens k (Two.{u} × Two.{u})) (famTens k Two.{u}) W)
      (U : TensCat.Product (famTens k Two.{u}) (BrTensCat.vect k).toTensCat (famTens k Two.{u}))
      (U' : TensCat.Product (BrTensCat.vect k).toTensCat (famTens k Two.{u}) (famTens k Two.{u}))
      (I : BimodCatB (famTens k Two.{u}) W) (J : BimodCatB W (famTens k Two.{u}))
      (Z : BimodCatB (famTens k Two.{u}) (famTens k Two.{u})),
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (BimodCatB.ExternalProduct (pointCoev k)
          (BimodCatB.regular (famTens k Two.{u})) U' T' I) ∧
          Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u}))
            (pointEv k) T U J) ∧
            Nonempty (BimodCatB.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatB.regular (famTens k Two.{u}))) :=
  ⟨_, famProduct (Equiv.refl _), famProduct (reverseLeft Two.{u}), famUnitRight k Two.{u},
    famUnitLeft k Two.{u}, pointFirst k, pointSecond k, BimodCatB.regular (famTens k Two.{u}),
    isRightUnitProduct_famTensorRight, isLeftUnitProduct_famTensorLeft,
    ⟨pointCoevId k⟩, ⟨pointIdEv k⟩, ⟨pointComposite k⟩,
    ⟨Bicategory.Equivalence.id _⟩⟩

variable (k) in
/-- The idempotent endomorphism of the unit family on two points that vanishes at `kept`. -/
noncomputable def otherPoint : 𝟙_ (Fam k Two.{u}) ⟶ 𝟙_ (Fam k Two.{u}) :=
  fun s => cond s.down (𝟙 _) 0

/-- The idempotent is central. -/
theorem isCentralUnitEnd_otherPoint :
    IsCentralUnitEnd (C := (famTens k Two.{u}).carrier) (otherPoint k) := by
  intro x
  funext s
  change (λ_ (x s)).inv ≫ otherPoint k s ▷ x s ≫ (λ_ (x s)).hom =
    (ρ_ (x s)).inv ≫ x s ◁ otherPoint k s ≫ (ρ_ (x s)).hom
  obtain ⟨_ | _⟩ := s <;> simp [otherPoint]

/-- The idempotent is not zero. -/
theorem otherPoint_ne_zero : otherPoint.{u} k ≠ 0 := by
  intro h
  have h1 : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 := congrFun h (ULift.up true)
  exact one_ne_zero (congrArg (fun f => f.hom (1 : k)) h1)

/-- The idempotent of the second factor acts by zero on the evaluation. -/
theorem unitActLeft_otherPoint (m : (pointEv.{u} k).carrier) :
    unitActLeft (unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
      (Prod.mkHom (𝟙 (𝟙_ (Fam k Two.{u}))) (otherPoint k))) m = 0 := by
  have h0 : unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
      (Prod.mkHom (𝟙 (𝟙_ (Fam k Two.{u}))) (otherPoint k)) keptPair.{u} = 0 := by
    change ε (tensor (ModuleCat.{u} k)) ≫ (𝟙 _ ⊗ₘ (0 : 𝟙_ (ModuleCat.{u} k) ⟶ _)) ≫
      η (tensor (ModuleCat.{u} k)) = 0
    simp
  funext s
  change (λ_ (m s)).inv ≫ (unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
      (Prod.mkHom (𝟙 (𝟙_ (Fam k Two.{u}))) (otherPoint k)) keptPair.{u}) ▷ m s ≫
        (λ_ (m s)).hom = 0
  rw [h0]
  simp
  exact Limits.zero_comp

end BraidedDualizability.FamilyDual
