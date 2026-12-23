/-
A pair of bimodule categories of families with both zigzags, once unit products are twisted.
-/
import Canon.Lemmas.BraidedDualizability.UnitActionProducts
import Canon.Lemmas.BraidedDualizability.FamilyDual.Externals
import Canon.Lemmas.BraidedDualizability.FamilyDual.Permuted
import Canon.Lemmas.BraidedDualizability.FamilyDual.PullbackComposite
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# A non-duality with both zigzags when the unit constraints are left out

On the families indexed by two points, let the evaluation be the diagonal and the coevaluation
the families acted on through the pairs `(i, flipTwo i)`. The evaluation carries the idempotent
at one point to itself and the coevaluation carries it to the idempotent at the other point, so
they are not a duality. When one unit product in each zigzag is read through the exchange of
the two points, both zigzags are nevertheless the identity.

* `FamilyDual.twistedCoev`: the coevaluation.
* `FamilyDual.exists_twistedZigzag`, `FamilyDual.exists_twistedZigzag'`: the zigzags, the unit
  constraints left out.
* `FamilyDual.unitActLeft_famEv_otherPoint`, `FamilyDual.unitActMul_twistedCoev_otherPoint`:
  the matching of idempotents.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open TensorCat (unitEndMap unitActMul IsCentralUnitEnd)
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

attribute [local instance] famPreadditive famLinear

/-- The exchange of the two points. -/
abbrev flipTwo : Two.{u} ≃ Two.{u} where
  toFun i := ULift.up (!i.down)
  invFun i := ULift.up (!i.down)
  left_inv i := by cases i; simp
  right_inv i := by cases i; simp

/-- Exchanging twice does nothing. -/
theorem flipTwo_flipTwo (i : Two.{u}) : flipTwo (flipTwo i) = i :=
  flipTwo.left_inv i

/-- Families times vector spaces, read at the exchanged point, are a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_flipTensorRight :
    IsDeligneKellyProduct k
      (Functor.curry.obj (famTensorRight (k := k) fun s : Two.{u} => flipTwo s)) :=
  have : (CategoryTheory.Equivalence.refl (C := Fam k Two.{u})).functor.Additive :=
    inferInstanceAs (𝟭 (Fam k Two.{u})).Additive
  have : (CategoryTheory.Equivalence.refl (C := Fam k Two.{u})).functor.Linear k :=
    inferInstanceAs ((𝟭 (Fam k Two.{u})).Linear k)
  ((isDeligneKellyProduct_famTensor (k := k)
      (flipTwo.trans (Equiv.prodPUnit.{u} Two.{u}).symm)).precomp_equivalence
    CategoryTheory.Equivalence.refl (unitEquivalence k)).of_iso
    (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Vector spaces times families, read at the exchanged point, are a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_flipTensorLeft :
    IsDeligneKellyProduct k
      (Functor.curry.obj (famTensorLeft (k := k) fun s : Two.{u} => flipTwo s)) :=
  have : (CategoryTheory.Equivalence.refl (C := Fam k Two.{u})).functor.Additive :=
    inferInstanceAs (𝟭 (Fam k Two.{u})).Additive
  have : (CategoryTheory.Equivalence.refl (C := Fam k Two.{u})).functor.Linear k :=
    inferInstanceAs ((𝟭 (Fam k Two.{u})).Linear k)
  ((isDeligneKellyProduct_famTensor (k := k)
      (flipTwo.trans (Equiv.punitProd.{u} Two.{u}).symm)).precomp_equivalence
    (unitEquivalence k) CategoryTheory.Equivalence.refl).of_iso
    (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

variable (k) in
/-- The families on two points times the vector spaces, read at the exchanged point. It is not
a right unit constraint. -/
noncomputable def flipUnitRight :
    TensCat.Product (famTens k Two.{u}) (BrTensCat.vect k).toTensCat (famTens k Two.{u}) where
  functor := famTensorRight fun s => flipTwo s
  monoidal := (inferInstance : (famTensorRight (k := k) fun s : Two.{u} => flipTwo s).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_flipTensorRight

variable (k) in
/-- The vector spaces times the families on two points, read at the exchanged point. It is not
a left unit constraint. -/
noncomputable def flipUnitLeft :
    TensCat.Product (BrTensCat.vect k).toTensCat (famTens k Two.{u}) (famTens k Two.{u}) where
  functor := famTensorLeft fun s => flipTwo s
  monoidal := (inferInstance : (famTensorLeft (k := k) fun s : Two.{u} => flipTwo s).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_flipTensorLeft

variable (k) in
/-- The families on two points, acting to the pairs through `(i, flipTwo i)`. -/
noncomputable abbrev twistedCoev :
    BimodCatB (BrTensCat.vect k).toTensCat (famTens k (Two.{u} × Two.{u})) :=
  famBimodLeft fun i : Two.{u} => (i, flipTwo i)

variable (k) in
/-- The first factor of the first zigzag. -/
noncomputable abbrev twistedFirst :
    BimodCatB (famTens k Two.{u}) (famTens k (Two.{u} × (Two.{u} × Two.{u}))) :=
  famBimod Prod.fst fun s : Two.{u} × Two.{u} => (flipTwo s.1, (s.2, flipTwo s.2))

variable (k) in
/-- The first factor of the second zigzag. -/
noncomputable abbrev twistedFirstReverse :
    BimodCatB (famTens k Two.{u}) (famTens k (Two.{u} × (Two.{u} × Two.{u}))) :=
  famBimod Prod.fst fun s : Two.{u} × Two.{u} => (flipTwo s.1, (flipTwo s.2, s.2))

variable (k) in
/-- A product presenting `id ⊠ coev` with the twisted unit product. -/
noncomputable def twistedFirstProduct :
    BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u})) (twistedCoev k)
      (flipUnitRight k) (famProduct (Equiv.refl _)) (twistedFirst k) where
  functor := Functor.curry.obj (famTensor (fun s : Two.{u} × Two.{u} => (flipTwo s.1)) fun s => s.2)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (flipTwo.{u}.prodCongr (Equiv.refl _))
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ (flipTwo s.1)) a₂ (m (flipTwo s.1)) (n s.2)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m (flipTwo s.1)) (n s.2) (b₁ (flipTwo s.1)) (b₂ (s.2, flipTwo s.2))
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ (flipTwo s.1)) f₂ (g (flipTwo s.1)) (h s.2)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g (flipTwo s.1)) (h s.2) (f₁ (flipTwo s.1)) (f₂ (s.2, flipTwo s.2))
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ (flipTwo s.1)) (a₁' (flipTwo s.1)) a₂ a₂' (m (flipTwo s.1)) (n s.2)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m (flipTwo s.1)) (n s.2)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m (flipTwo s.1)) (n s.2) (b₁ (flipTwo s.1)) (b₁' (flipTwo s.1)) (b₂ (s.2, flipTwo s.2)) (b₂' (s.2, flipTwo s.2))
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m (flipTwo s.1)) (n s.2)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ (flipTwo s.1)) a₂ (m (flipTwo s.1)) (n s.2) (b₁ (flipTwo s.1)) (b₂ (s.2, flipTwo s.2))

variable (k) in
/-- A product presenting `coev ⊠ id` with the twisted unit product, in the reverse order. -/
noncomputable def twistedFirstProductReverse :
    BimodCatB.ExternalProduct (twistedCoev k) (BimodCatB.regular (famTens k Two.{u}))
      (flipUnitLeft k) (famProduct (reverseLeft Two.{u})) (twistedFirstReverse k) where
  functor := Functor.curry.obj (famTensor (fun s : Two.{u} × Two.{u} => s.2) fun s => (flipTwo s.1))
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor ((Equiv.prodComm Two.{u} Two.{u}).trans ((Equiv.refl _).prodCongr flipTwo.{u}))
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      a₁ (a₂ (flipTwo s.1)) (m s.2) (n (flipTwo s.1))
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s.2) (n (flipTwo s.1)) (b₁ (s.2, flipTwo s.2)) (b₂ (flipTwo s.1))
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      f₁ (f₂ (flipTwo s.1)) (g s.2) (h (flipTwo s.1))
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s.2) (h (flipTwo s.1)) (f₁ (s.2, flipTwo s.2)) (f₂ (flipTwo s.1))
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      a₁ a₁' (a₂ (flipTwo s.1)) (a₂' (flipTwo s.1)) (m s.2) (n (flipTwo s.1))
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s.2) (n (flipTwo s.1))
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s.2) (n (flipTwo s.1)) (b₁ (s.2, flipTwo s.2)) (b₁' (s.2, flipTwo s.2)) (b₂ (flipTwo s.1)) (b₂' (flipTwo s.1))
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s.2) (n (flipTwo s.1))
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      a₁ (a₂ (flipTwo s.1)) (m s.2) (n (flipTwo s.1)) (b₁ (s.2, flipTwo s.2)) (b₂ (flipTwo s.1))

variable (k) in
/-- The two factors of the first zigzag compose to the identity. -/
noncomputable def twistedComposite :
    BimodCatB.Composite (twistedFirst k) (zigzagSecond k Two.{u})
      (BimodCatB.regular (famTens k Two.{u})) :=
  famComposite (α := fun p : Two.{u} => (p, flipTwo p)) (β := fun p : Two.{u} => (flipTwo p, p))
    Prod.fst Prod.snd (fun p => by simp only [diagLeft, flipTwo_flipTwo])
    (fun _ _ h => congrArg Prod.fst h)
    (fun s t h => Prod.ext (congrArg (fun w => w.1) h) (congrArg (fun w => w.2.2) h))
    fun s t h => by
      simp only [diagLeft, Prod.ext_iff] at h
      exact ⟨s.1, Prod.ext rfl (h.1.trans h.2.1.symm)⟩

variable (k) in
/-- The two factors of the second zigzag compose to the identity. -/
noncomputable def twistedCompositeReverse :
    BimodCatB.Composite (twistedFirstReverse k) (zigzagSecond k Two.{u})
      (BimodCatB.regular (famTens k Two.{u})) :=
  famComposite (α := fun p : Two.{u} => (p, p)) (β := fun p : Two.{u} => (flipTwo p, p))
    Prod.fst Prod.snd (fun _ => rfl)
    (fun _ _ h => congrArg Prod.fst h)
    (fun s t h => Prod.ext (congrArg (fun w => w.1) h) (congrArg (fun w => w.2.2) h))
    fun s t h => by
      simp only [diagLeft, Prod.ext_iff] at h
      exact ⟨s.1, Prod.ext rfl (flipTwo.injective (h.1.trans h.2.1.symm))⟩

variable (k) in
/-- The idempotent endomorphism of the unit family on two points that is the identity at
`kept` only. -/
noncomputable def keptPoint : 𝟙_ (Fam k Two.{u}) ⟶ 𝟙_ (Fam k Two.{u}) :=
  fun s => cond s.down 0 (𝟙 _)

/-- The idempotent at `kept` is central. -/
theorem isCentralUnitEnd_keptPoint :
    IsCentralUnitEnd (C := (famTens k Two.{u}).carrier) (keptPoint k) := by
  intro x
  funext s
  change (λ_ (x s)).inv ≫ keptPoint k s ▷ x s ≫ (λ_ (x s)).hom =
    (ρ_ (x s)).inv ≫ x s ◁ keptPoint k s ≫ (ρ_ (x s)).hom
  obtain ⟨_ | _⟩ := s <;> simp [keptPoint]

/-- The two idempotents differ. -/
theorem otherPoint_ne_keptPoint : otherPoint.{u} k ≠ keptPoint k := by
  intro h
  have h1 : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 := congrFun h (ULift.up true)
  exact one_ne_zero (congrArg (fun f => f.hom (1 : k)) h1)

/-- The idempotent acts on the diagonal evaluation in the same way from either factor. -/
theorem unitActLeft_famEv_otherPoint (m : (famEv k Two.{u}).carrier) :
    unitActLeft (unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
        (Prod.mkHom (otherPoint k) (𝟙 (𝟙_ (Fam k Two.{u}))))) m =
      unitActLeft (unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
        (Prod.mkHom (𝟙 (𝟙_ (Fam k Two.{u}))) (otherPoint k))) m := by
  funext i
  refine congrArg (fun f => (λ_ (m i)).inv ≫ f ▷ m i ≫ (λ_ (m i)).hom) ?_
  change ε (tensor (ModuleCat.{u} k)) ≫ (otherPoint k i ⊗ₘ 𝟙 _) ≫ η (tensor (ModuleCat.{u} k)) =
    ε (tensor (ModuleCat.{u} k)) ≫ (𝟙 _ ⊗ₘ otherPoint k i) ≫ η (tensor (ModuleCat.{u} k))
  obtain ⟨_ | _⟩ := i <;> simp [otherPoint]

/-- On the twisted coevaluation the idempotent in one factor acts as the other idempotent in
the other factor. -/
theorem unitActMul_twistedCoev_otherPoint (m : (twistedCoev k).carrier) :
    unitActMul (unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
        (Prod.mkHom (otherPoint k) (𝟙 (𝟙_ (Fam k Two.{u}))))) m =
      unitActMul (unitEndMap (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
        (Prod.mkHom (𝟙 (𝟙_ (Fam k Two.{u}))) (keptPoint k))) m := by
  funext i
  refine congrArg (fun f => (ρ_ (m i)).inv ≫ m i ◁ f ≫ (ρ_ (m i)).hom) ?_
  change ε (tensor (ModuleCat.{u} k)) ≫ (otherPoint k i ⊗ₘ 𝟙 _) ≫ η (tensor (ModuleCat.{u} k)) =
    ε (tensor (ModuleCat.{u} k)) ≫ (𝟙 _ ⊗ₘ keptPoint k (flipTwo i)) ≫
      η (tensor (ModuleCat.{u} k))
  obtain ⟨_ | _⟩ := i <;> simp [otherPoint, keptPoint]

variable (k) in
/-- The first zigzag of `famEv` and `twistedCoev`, the unit constraints left out. -/
theorem exists_twistedZigzag :
    ∃ (W : TensCat k) (T : TensCat.Product (famTens k Two.{u}) (famTens k (Two.{u} × Two.{u})) W)
      (T' : TensCat.Product (famTens k (Two.{u} × Two.{u})) (famTens k Two.{u}) W)
      (U : TensCat.Product (famTens k Two.{u}) (BrTensCat.vect k).toTensCat (famTens k Two.{u}))
      (U' : TensCat.Product (BrTensCat.vect k).toTensCat (famTens k Two.{u}) (famTens k Two.{u}))
      (I : BimodCatB (famTens k Two.{u}) W) (J : BimodCatB W (famTens k Two.{u}))
      (Z : BimodCatB (famTens k Two.{u}) (famTens k Two.{u})),
      IsAssociatedProduct (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
          (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor T.functor T'.functor ∧
        Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u}))
          (twistedCoev k) U T I) ∧
          Nonempty (BimodCatB.ExternalProduct (famEv k Two.{u})
            (BimodCatB.regular (famTens k Two.{u})) T' U' J) ∧
            Nonempty (BimodCatB.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatB.regular (famTens k Two.{u}))) :=
  ⟨_, famProduct (Equiv.refl _), famProduct (tripleLeft Two.{u}), flipUnitRight k,
    famUnitLeft k Two.{u}, twistedFirst k, zigzagSecond k Two.{u},
    BimodCatB.regular (famTens k Two.{u}),
    isAssociatedProduct_famTensor (fun w : Two.{u} × (Two.{u} × Two.{u}) => w.1) (fun w => w.2.1)
      (fun w => w.2.2),
    ⟨twistedFirstProduct k⟩, ⟨externalSecond k Two.{u}⟩, ⟨twistedComposite k⟩,
    ⟨Bicategory.Equivalence.id _⟩⟩

variable (k) in
/-- The second zigzag of `famEv` and `twistedCoev`, the unit constraints left out. -/
theorem exists_twistedZigzag' :
    ∃ (W : TensCat k) (T : TensCat.Product (famTens k Two.{u}) (famTens k (Two.{u} × Two.{u})) W)
      (T' : TensCat.Product (famTens k (Two.{u} × Two.{u})) (famTens k Two.{u}) W)
      (U : TensCat.Product (famTens k Two.{u}) (BrTensCat.vect k).toTensCat (famTens k Two.{u}))
      (U' : TensCat.Product (BrTensCat.vect k).toTensCat (famTens k Two.{u}) (famTens k Two.{u}))
      (I : BimodCatB (famTens k Two.{u}) W) (J : BimodCatB W (famTens k Two.{u}))
      (Z : BimodCatB (famTens k Two.{u}) (famTens k Two.{u})),
      IsAssociatedProduct (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor
          (famProduct (Equiv.refl (Two.{u} × Two.{u}))).functor T.functor T'.functor ∧
        Nonempty (BimodCatB.ExternalProduct (twistedCoev k)
          (BimodCatB.regular (famTens k Two.{u})) U' T' I) ∧
          Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular (famTens k Two.{u}))
            (famEv k Two.{u}) T U J) ∧
            Nonempty (BimodCatB.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatB.regular (famTens k Two.{u}))) :=
  ⟨_, famProduct (reverseRight Two.{u}), famProduct (reverseLeft Two.{u}), famUnitRight k Two.{u},
    flipUnitLeft k, twistedFirstReverse k, zigzagSecond k Two.{u},
    BimodCatB.regular (famTens k Two.{u}),
    isAssociatedProduct_famTensor (fun w : Two.{u} × (Two.{u} × Two.{u}) => w.2.2)
      (fun w => w.2.1) (fun w => w.1),
    ⟨twistedFirstProductReverse k⟩, ⟨externalSecondReverse k Two.{u}⟩,
    ⟨twistedCompositeReverse k⟩, ⟨Bicategory.Equivalence.id _⟩⟩

end BraidedDualizability.FamilyDual
