/-
Products of tensor categories of families of vector spaces.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Lemmas.BraidedDualizability.FamilyDual.Universal

/-!
# Products of families of vector spaces

* `FamilyDual.famProduct`, `FamilyDual.famUnitRight`, `FamilyDual.famUnitLeft`: the families
  indexed by `R ≅ S × T` as the product of those indexed by `S` and by `T`, and the families
  indexed by `S` as a product with vector spaces.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {R S T : Type u}

attribute [local instance] famPreadditive famLinear

/-- The tensor product of the members of degrees `s` and `t`. -/
def pairAt (a : S) (b : T) : Fam k S × Fam k T ⥤ ModuleCat.{u} k :=
  (eval a).prod (eval b) ⋙ tensor (ModuleCat.{u} k)

/-- The member of degree `s` times a vector space. -/
def pairRightAt (a : S) : Fam k S × ModuleCat.{u} k ⥤ ModuleCat.{u} k :=
  (eval a).prod (𝟭 (ModuleCat.{u} k)) ⋙ tensor (ModuleCat.{u} k)

/-- A vector space times the member of degree `t`. -/
def pairLeftAt (b : T) : ModuleCat.{u} k × Fam k T ⥤ ModuleCat.{u} k :=
  (𝟭 (ModuleCat.{u} k)).prod (eval b) ⋙ tensor (ModuleCat.{u} k)

/- The components are monoidal with the tensorators of the tensor product of vector spaces,
without the identities of a composite of monoidal functors. -/
noncomputable instance pairAtMonoidal (a : S) (b : T) : (pairAt (k := k) a b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (tensor (ModuleCat.{u} k))
      μIso := fun x y =>
        Functor.Monoidal.μIso (tensor (ModuleCat.{u} k)) (x.1 a, x.2 b) (y.1 a, y.2 b)
      μIso_hom_natural_left := fun f z =>
        μ_natural_left (tensor (ModuleCat.{u} k)) (Prod.mkHom (f.1 a) (f.2 b)) (z.1 a, z.2 b)
      μIso_hom_natural_right := fun z f =>
        μ_natural_right (tensor (ModuleCat.{u} k)) (z.1 a, z.2 b) (Prod.mkHom (f.1 a) (f.2 b))
      associativity := fun x y z =>
        associativity (tensor (ModuleCat.{u} k)) (x.1 a, x.2 b) (y.1 a, y.2 b) (z.1 a, z.2 b)
      left_unitality := fun x => left_unitality (tensor (ModuleCat.{u} k)) (x.1 a, x.2 b)
      right_unitality := fun x => right_unitality (tensor (ModuleCat.{u} k)) (x.1 a, x.2 b) }

noncomputable instance pairRightAtMonoidal (a : S) :
    (pairRightAt (k := k) a).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (tensor (ModuleCat.{u} k))
      μIso := fun x y =>
        Functor.Monoidal.μIso (tensor (ModuleCat.{u} k)) (x.1 a, x.2) (y.1 a, y.2)
      μIso_hom_natural_left := fun f z =>
        μ_natural_left (tensor (ModuleCat.{u} k)) (Prod.mkHom (f.1 a) (f.2)) (z.1 a, z.2)
      μIso_hom_natural_right := fun z f =>
        μ_natural_right (tensor (ModuleCat.{u} k)) (z.1 a, z.2) (Prod.mkHom (f.1 a) (f.2))
      associativity := fun x y z => associativity (tensor (ModuleCat.{u} k))
        (x.1 a, x.2) (y.1 a, y.2) (z.1 a, z.2)
      left_unitality := fun x => left_unitality (tensor (ModuleCat.{u} k)) (x.1 a, x.2)
      right_unitality := fun x =>
        right_unitality (tensor (ModuleCat.{u} k)) (x.1 a, x.2) }

noncomputable instance pairLeftAtMonoidal (b : T) :
    (pairLeftAt (k := k) b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (tensor (ModuleCat.{u} k))
      μIso := fun x y =>
        Functor.Monoidal.μIso (tensor (ModuleCat.{u} k)) (x.1, x.2 b) (y.1, y.2 b)
      μIso_hom_natural_left := fun f z =>
        μ_natural_left (tensor (ModuleCat.{u} k)) (Prod.mkHom (f.1) (f.2 b)) (z.1, z.2 b)
      μIso_hom_natural_right := fun z f =>
        μ_natural_right (tensor (ModuleCat.{u} k)) (z.1, z.2 b) (Prod.mkHom (f.1) (f.2 b))
      associativity := fun x y z => associativity (tensor (ModuleCat.{u} k))
        (x.1, x.2 b) (y.1, y.2 b) (z.1, z.2 b)
      left_unitality := fun x => left_unitality (tensor (ModuleCat.{u} k)) (x.1, x.2 b)
      right_unitality := fun x =>
        right_unitality (tensor (ModuleCat.{u} k)) (x.1, x.2 b) }

/-- The exterior tensor product of families, read at the indices `(p r, q r)`. -/
abbrev famTensor (p : R → S) (q : R → T) : Fam k S × Fam k T ⥤ Fam k R :=
  Functor.pi' fun r => pairAt (p r) (q r)

/-- A family times a vector space. -/
abbrev famTensorRight (p : R → S) : Fam k S × ModuleCat.{u} k ⥤ Fam k R :=
  Functor.pi' fun r => pairRightAt (p r)

/-- A vector space times a family. -/
abbrev famTensorLeft (q : R → T) : ModuleCat.{u} k × Fam k T ⥤ Fam k R :=
  Functor.pi' fun r => pairLeftAt (q r)

/-- The exterior tensor product is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_famTensor (p : R → S) (q : R → T) :
    IsCocontinuousBilinear k (Functor.curry.obj (famTensor (k := k) p q)) :=
  ⟨fun x => isCocontinuousLinear_of_eval fun r =>
      (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval (q r)) (x (p r))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm),
    fun y => isCocontinuousLinear_of_eval fun r =>
      (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval (p r)) (y (q r))).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm)⟩

/-- The exterior tensor product is a Deligne–Kelly product when the indices correspond
bijectively to the pairs of indices. -/
theorem isDeligneKellyProduct_famTensor (e : R ≃ S × T) :
    IsDeligneKellyProduct k
      (Functor.curry.obj (famTensor (k := k) (fun r => (e r).1) fun r => (e r).2)) := by
  classical
  refine isDeligneKellyProduct_of_points (isCocontinuousBilinear_famTensor _ _) e fun r =>
    isoMk fun r' => if h : r = r' then ?_ else Limits.IsZero.iso ?_ (isZero_point h)
  · exact eqToIso (by subst h; rfl) ≪≫ (pointIso (e r).1 ⊗ᵢ pointIso (e r).2) ≪≫
      λ_ (ModuleCat.of k k) ≪≫ (pointIso r).symm ≪≫ eqToIso (by subst h; rfl)
  · have he : (e r).1 ≠ (e r').1 ∨ (e r).2 ≠ (e r').2 := by
      by_contra hc
      exact h (e.injective (Prod.ext (not_not.1 fun h₁ => hc (Or.inl h₁))
        (not_not.1 fun h₂ => hc (Or.inr h₂))))
    rcases he with h₁ | h₂
    · exact (tensorRight (point k (e r).2 (e r').2)).map_isZero (isZero_point h₁)
    · exact (tensorLeft (point k (e r).1 (e r').1)).map_isZero (isZero_point h₂)

variable (k) in
/-- Vector spaces are the families indexed by one element. -/
noncomputable def unitEquivalence : ModuleCat.{u} k ≌ Fam k PUnit.{u + 1} where
  functor := Functor.pi' fun _ => 𝟭 _
  inverse := eval PUnit.unit
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun _ => isoMk fun _ => Iso.refl _) fun f =>
    funext fun u => by
      cases u
      change f PUnit.unit ≫ 𝟙 _ = 𝟙 _ ≫ f PUnit.unit
      simp

instance unitEquivalence_additive : (unitEquivalence k).functor.Additive where
  map_add {_ _ _ _} := funext fun _ => rfl

instance unitEquivalence_linear : (unitEquivalence k).functor.Linear k where
  map_smul _ _ := funext fun _ => rfl

/-- Families times vector spaces are a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_famTensorRight :
    IsDeligneKellyProduct k
      (Functor.curry.obj (famTensorRight (k := k) (fun s : S => s))) :=
  have : (CategoryTheory.Equivalence.refl (C := Fam k S)).functor.Additive :=
    inferInstanceAs (𝟭 (Fam k S)).Additive
  have : (CategoryTheory.Equivalence.refl (C := Fam k S)).functor.Linear k :=
    inferInstanceAs ((𝟭 (Fam k S)).Linear k)
  ((isDeligneKellyProduct_famTensor (k := k)
      ((Equiv.prodPUnit S : S × PUnit.{u + 1} ≃ S).symm)).precomp_equivalence
    CategoryTheory.Equivalence.refl (unitEquivalence k)).of_iso
    (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Vector spaces times families are a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_famTensorLeft :
    IsDeligneKellyProduct k
      (Functor.curry.obj (famTensorLeft (k := k) (fun s : S => s))) :=
  have : (CategoryTheory.Equivalence.refl (C := Fam k S)).functor.Additive :=
    inferInstanceAs (𝟭 (Fam k S)).Additive
  have : (CategoryTheory.Equivalence.refl (C := Fam k S)).functor.Linear k :=
    inferInstanceAs ((𝟭 (Fam k S)).Linear k)
  ((isDeligneKellyProduct_famTensor (k := k)
      ((Equiv.punitProd S : PUnit.{u + 1} × S ≃ S).symm)).precomp_equivalence
    (unitEquivalence k) CategoryTheory.Equivalence.refl).of_iso
    (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The families indexed by `R ≅ S × T` as a product. -/
noncomputable def famProduct (e : R ≃ S × T) :
    TensCat.Product (famTens k S) (famTens k T) (famTens k R) where
  functor := famTensor (fun r => (e r).1) fun r => (e r).2
  monoidal := (inferInstance : (famTensor (fun r => (e r).1) fun r => (e r).2).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor e

/-- The families indexed by `S` as a product with the vector spaces. -/
noncomputable def famUnitRight (k : Type u) [Field k] (S : Type u) :
    TensCat.Product (famTens k S) (BrTensCat.vect k).toTensCat (famTens k S) where
  functor := famTensorRight fun s => s
  monoidal := (inferInstance : (famTensorRight (k := k) fun s : S => s).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensorRight

/-- The families indexed by `S` as a product of the vector spaces with them. -/
noncomputable def famUnitLeft (k : Type u) [Field k] (S : Type u) :
    TensCat.Product (BrTensCat.vect k).toTensCat (famTens k S) (famTens k S) where
  functor := famTensorLeft fun s => s
  monoidal := (inferInstance : (famTensorLeft (k := k) fun s : S => s).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensorLeft

/-- The products of three families associate. -/
theorem isAssociatedProduct_famTensor {S₁ S₂ S₃ : Type u} (a : R → S₁) (b : R → S₂)
    (c : R → S₃) :
    IsAssociatedProduct (famTensor (k := k) (Prod.fst : S₁ × S₂ → S₁) Prod.snd)
      (famTensor (k := k) (Prod.fst : S₂ × S₃ → S₂) Prod.snd)
      (famTensor (k := k) a fun r => (b r, c r))
      (famTensor (k := k) (fun r => (a r, b r)) c) := by
  obtain ⟨φ, hn, hμ, hε⟩ := isAssociatedProduct_tensor (ModuleCat.{u} k)
  exact ⟨fun x y z => isoMk fun r => φ (x (a r)) (y (b r)) (z (c r)),
    fun f g h => funext fun r => hn (f (a r)) (g (b r)) (h (c r)),
    fun x x' y y' z z' => funext fun r =>
      hμ (x (a r)) (x' (a r)) (y (b r)) (y' (b r)) (z (c r)) (z' (c r)),
    funext fun _ => hε⟩

/-- The product with vector spaces on the right is a right unit constraint. -/
theorem isRightUnitProduct_famTensorRight :
    IsRightUnitProduct (famTensorRight (k := k) fun s : S => s) := by
  obtain ⟨ψ, hn, hμ, hε⟩ := isRightUnitProduct_tensor (ModuleCat.{u} k)
  exact ⟨fun x => isoMk fun s => ψ (x s), fun f => funext fun s => hn (f s),
    fun x x' => funext fun s => hμ (x s) (x' s), funext fun _ => hε⟩

/-- The product with vector spaces on the left is a left unit constraint. -/
theorem isLeftUnitProduct_famTensorLeft :
    IsLeftUnitProduct (famTensorLeft (k := k) fun s : S => s) := by
  obtain ⟨ψ, hn, hμ, hε⟩ := isLeftUnitProduct_tensor (ModuleCat.{u} k)
  exact ⟨fun x => isoMk fun s => ψ (x s), fun f => funext fun s => hn (f s),
    fun x x' => funext fun s => hμ (x s) (x' s), funext fun _ => hε⟩

end BraidedDualizability.FamilyDual
