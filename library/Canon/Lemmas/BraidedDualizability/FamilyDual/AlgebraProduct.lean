/-
Products of the central algebras of families of vector spaces with regular central algebras.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Regular
import Canon.PrTensor.CentralProduct

/-!
# Products of central algebras of families

For a map `g : K → T` of index types and `R ≅ S × T`, the families indexed by `S × K` are the
product of the regular central algebra of the families indexed by `S` with the families indexed by
`K` as a central algebra from, or to, the vector spaces along `g`; likewise on the other side.

* `FamilyDual.product_regular_coev`, `FamilyDual.product_ev_regular`,
  `FamilyDual.product_coev_regular`, `FamilyDual.product_regular_ev`.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

attribute [local instance] famPreadditive famLinear

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The exchange of middle factors undoes itself. -/
theorem tensorμ_tensorμ (p q r s : C) : tensorμ p q r s ≫ tensorμ p r q s = 𝟙 _ := by
  have h : p ◁ (β_ q r).hom ▷ s ≫ p ◁ (β_ r q).hom ▷ s = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  simp [tensorμ, reassoc_of% h]

/-- The exchange of middle factors, as an isomorphism. -/
def exchangeIso (p q r s : C) : (p ⊗ q) ⊗ (r ⊗ s) ≅ (p ⊗ r) ⊗ (q ⊗ s) where
  hom := tensorμ p q r s
  inv := tensorμ p r q s
  hom_inv_id := tensorμ_tensorμ p q r s
  inv_hom_id := tensorμ_tensorμ p r q s

/-- The exchanges of middle factors commute with each other. -/
theorem tensorμ_exchange (a b a' b' c d c' d' : C) :
    tensorμ (a ⊗ b) (a' ⊗ b') (c ⊗ d) (c' ⊗ d') ≫
        (tensorμ a b c d ⊗ₘ tensorμ a' b' c' d') ≫
          tensorμ (a ⊗ c) (b ⊗ d) (a' ⊗ c') (b' ⊗ d') =
      (tensorμ a b a' b' ⊗ₘ tensorμ c d c' d') ≫
        tensorμ (a ⊗ a') (b ⊗ b') (c ⊗ c') (d ⊗ d') ≫
          (tensorμ a a' c c' ⊗ₘ tensorμ b b' d d') := by
  have hδ : ∀ p q r s : C, tensorδ p q r s = tensorμ p r q s := fun p q r s => by
    rw [← Category.comp_id (tensorδ p q r s), ← tensorμ_tensorμ p q r s,
      tensorδ_tensorμ_assoc]
  have h := μ_comp_map_tensorμ_reverse_comp_δ_of_isProdBraided (T := tensor C)
    (fun p p' q q' => (TensorCat.tensor_braiding_iff (C := C)).2 SymmetricCategory.symmetry
      p p' q q') (a, a') (b, b') (c, c') (d, d')
  rw [tensorμ_reverse, tensorμ_reverse, tensorμ_reverse] at h
  change tensorμ (a ⊗ b) (a' ⊗ b') (c ⊗ d) (c' ⊗ d') ≫
      (tensorμ a b c d ⊗ₘ tensorμ a' b' c' d') ≫
        tensorδ (a ⊗ c) (a' ⊗ c') (b ⊗ d) (b' ⊗ d') =
    (tensorδ a a' b b' ⊗ₘ tensorδ c c' d d') ≫
      tensorμ (a ⊗ a') (b ⊗ b') (c ⊗ c') (d ⊗ d') ≫
        (tensorμ a a' c c' ⊗ₘ tensorμ b b' d d') at h
  rwa [hδ, hδ, hδ] at h

/-- The exchange of four unit objects is trivial. -/
theorem tensorμ_unit :
    (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
        tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) =
      (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) := by
  have h : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simp [tensorμ, h]

section At

variable {α β α' β' : Type*} {s₀ s : α} {t₀ t : β} {s₀' s' : α'} {t₀' t' : β'}
  (hs : s₀ = s) (ht : t₀ = t) (hs' : s₀' = s') (ht' : t₀' = t')

/-- The exchange of middle factors of members of families, along equalities of indices. -/
def exchangeAt (x : α → C) (y : β → C) (x' : α' → C) (y' : β' → C) :
    (x s₀ ⊗ y t₀) ⊗ (x' s₀' ⊗ y' t₀') ≅ (x s ⊗ x' s') ⊗ (y t ⊗ y' t') :=
  exchangeIso _ _ _ _ ≪≫ tensorIso
    (tensorIso (eqToIso (congrArg x hs)) (eqToIso (congrArg x' hs')))
    (tensorIso (eqToIso (congrArg y ht)) (eqToIso (congrArg y' ht')))

/-- The exchange of middle factors of members is natural in the families. -/
theorem exchangeAt_naturality {x z : α → C} {y w : β → C} {x' z' : α' → C} {y' w' : β' → C}
    (f : ∀ i, x i ⟶ z i) (g : ∀ i, y i ⟶ w i) (f' : ∀ i, x' i ⟶ z' i)
    (g' : ∀ i, y' i ⟶ w' i) :
    ((f s₀ ⊗ₘ g t₀) ⊗ₘ (f' s₀' ⊗ₘ g' t₀')) ≫ (exchangeAt hs ht hs' ht' z w z' w').hom =
      (exchangeAt hs ht hs' ht' x y x' y').hom ≫ ((f s ⊗ₘ f' s') ⊗ₘ (g t ⊗ₘ g' t')) := by
  subst hs ht hs' ht'
  simp only [exchangeAt, exchangeIso, Iso.trans_hom, tensorIso_hom, eqToIso_refl, Iso.refl_hom,
    id_tensorHom_id, Category.comp_id]
  exact tensorμ_natural _ _ _ _

/-- The exchange of middle factors of members is compatible with tensor products of families. -/
theorem exchangeAt_tensor {x z : α → C} {y w : β → C} {x' z' : α' → C} {y' w' : β' → C}
    {m : (x s₀ ⊗ y t₀) ⊗ (z s₀ ⊗ w t₀) ⟶ (x s₀ ⊗ z s₀) ⊗ (y t₀ ⊗ w t₀)}
    {m' : (x' s₀' ⊗ y' t₀') ⊗ (z' s₀' ⊗ w' t₀') ⟶ (x' s₀' ⊗ z' s₀') ⊗ (y' t₀' ⊗ w' t₀')}
    {n : ((x s ⊗ x' s') ⊗ (y t ⊗ y' t')) ⊗ ((z s ⊗ z' s') ⊗ (w t ⊗ w' t')) ⟶
      ((x s ⊗ x' s') ⊗ (z s ⊗ z' s')) ⊗ ((y t ⊗ y' t') ⊗ (w t ⊗ w' t'))}
    (h : m = tensorμ (x s₀) (y t₀) (z s₀) (w t₀))
    (h' : m' = tensorμ (x' s₀') (y' t₀') (z' s₀') (w' t₀'))
    (hn : n = tensorμ (x s ⊗ x' s') (y t ⊗ y' t') (z s ⊗ z' s') (w t ⊗ w' t')) :
    tensorμ (x s₀ ⊗ y t₀) (x' s₀' ⊗ y' t₀') (z s₀ ⊗ w t₀) (z' s₀' ⊗ w' t₀') ≫ (m ⊗ₘ m') ≫
        (exchangeAt hs ht hs' ht' (fun i => x i ⊗ z i) (fun i => y i ⊗ w i)
          (fun i => x' i ⊗ z' i) (fun i => y' i ⊗ w' i)).hom =
      ((exchangeAt hs ht hs' ht' x y x' y').hom ⊗ₘ (exchangeAt hs ht hs' ht' z w z' w').hom) ≫
        n ≫ (tensorμ (x s) (x' s') (z s) (z' s') ⊗ₘ tensorμ (y t) (y' t') (w t) (w' t')) := by
  subst h h' hn
  subst hs ht hs' ht'
  simp only [exchangeAt, exchangeIso, Iso.trans_hom, tensorIso_hom, eqToIso_refl, Iso.refl_hom,
    id_tensorHom_id, Category.comp_id]
  exact tensorμ_exchange _ _ _ _ _ _ _ _

/-- The exchange of middle factors of members of unit families is trivial. -/
theorem exchangeAt_unit
    {m m' : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C} {n : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C}
    (h : m = (λ_ (𝟙_ C)).inv) (h' : m' = (λ_ (𝟙_ C)).inv) (hn : n = (λ_ (𝟙_ C)).inv) :
    (λ_ (𝟙_ C)).inv ≫ (m ⊗ₘ m') ≫
        (exchangeAt hs ht hs' ht' (fun _ => 𝟙_ C) (fun _ => 𝟙_ C) (fun _ => 𝟙_ C)
          (fun _ => 𝟙_ C)).hom =
      n ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) := by
  subst h h' hn
  subst hs ht hs' ht'
  simp only [exchangeAt, exchangeIso, Iso.trans_hom, tensorIso_hom, eqToIso_refl, Iso.refl_hom,
    id_tensorHom_id, Category.comp_id]
  exact tensorμ_unit

/-- The exchange of middle factors of members carries pairs of symmetries to the symmetry. -/
theorem exchangeAt_braiding (x : α → C) (y : β → C) (x' : α' → C) (y' : β' → C) {c c' : C}
    {b : (x s₀ ⊗ y t₀) ⊗ c ⟶ c ⊗ (x s₀ ⊗ y t₀)}
    {b' : (x' s₀' ⊗ y' t₀') ⊗ c' ⟶ c' ⊗ (x' s₀' ⊗ y' t₀')}
    (h : b = (β_ (x s₀ ⊗ y t₀) c).hom) (h' : b' = (β_ (x' s₀' ⊗ y' t₀') c').hom) :
    ((exchangeAt hs ht hs' ht' x y x' y').hom ▷ (c ⊗ c')) ≫
        (β_ ((x s ⊗ x' s') ⊗ (y t ⊗ y' t')) (c ⊗ c')).hom =
      tensorμ (x s₀ ⊗ y t₀) (x' s₀' ⊗ y' t₀') c c' ≫ (b ⊗ₘ b') ≫
        tensorδ c c' (x s₀ ⊗ y t₀) (x' s₀' ⊗ y' t₀') ≫
          ((c ⊗ c') ◁ (exchangeAt hs ht hs' ht' x y x' y').hom) := by
  subst h h'
  have hβ : tensorμ (x s₀ ⊗ y t₀) (x' s₀' ⊗ y' t₀') c c' ≫
      ((β_ (x s₀ ⊗ y t₀) c).hom ⊗ₘ (β_ (x' s₀' ⊗ y' t₀') c').hom) =
      (β_ ((x s₀ ⊗ y t₀) ⊗ (x' s₀' ⊗ y' t₀')) (c ⊗ c')).hom ≫
        tensorμ c c' (x s₀ ⊗ y t₀) (x' s₀' ⊗ y' t₀') :=
    (TensorCat.tensor_braiding_iff (C := C)).2 SymmetricCategory.symmetry _ _ _ _
  rw [BraidedCategory.braiding_naturality_left, reassoc_of% hβ, tensorμ_tensorδ_assoc]

end At

end Symmetric

variable {k : Type u} [Field k] {K S T R : Type u}

/-- The first index of an inverse image of a pair. -/
theorem fst_symm (e : R ≃ S × T) (a : S) (b : T) : a = (e (e.symm (a, b))).1 :=
  (congrArg Prod.fst (e.apply_symm_apply (a, b))).symm

/-- The second index of an inverse image of a pair. -/
theorem snd_symm (e : R ≃ S × T) (a : S) (b : T) : b = (e (e.symm (a, b))).2 :=
  (congrArg Prod.snd (e.apply_symm_apply (a, b))).symm

/-- The tensorator of a family algebra, on underlying morphisms. -/
theorem comp_ofBraided_μ_f {A : Type*} [Category A] [MonoidalCategory A] (P : A ⥤ Fam k K)
    [P.Monoidal] (p q : A) : (μ (P ⋙ Center.ofBraided (Fam k K)) p q).f = μ P p q :=
  Category.id_comp _

/-- The unit map of a family algebra, on underlying morphisms. -/
theorem comp_ofBraided_ε_f {A : Type*} [Category A] [MonoidalCategory A] (P : A ⥤ Fam k K)
    [P.Monoidal] : (ε (P ⋙ Center.ofBraided (Fam k K))).f = ε P :=
  Category.id_comp _

/-- The regular algebra times an algebra from the vector spaces. -/
theorem product_regular_coev (g : K → T) (e : R ≃ S × T) :
    Nonempty (CentralAlg.Product (CentralAlg.regular (famBr k S)) (famAlgLeft (k := k) g)
      (famBrUnitRight k S) (famBrProduct e)
      (famAlg (k := k) (Prod.fst : S × K → S) fun p => e.symm (p.1, g p.2))) :=
  ⟨{ toProduct := famProduct (Equiv.refl (S × K))
     centralIso := fun p p' => isoMk fun r =>
      exchangeAt (C := ModuleCat.{u} k)
        (Eq.refl r.1) (fst_symm e r.1 (g r.2))
        (Eq.refl (g r.2)) (snd_symm e r.1 (g r.2))
        p.1 p.2 (fun _ => p'.1) p'.2
     centralIso_naturality := fun f f' => funext fun r =>
      exchangeAt_naturality (C := ModuleCat.{u} k)
        (Eq.refl r.1) (fst_symm e r.1 (g r.2))
        (Eq.refl (g r.2)) (snd_symm e r.1 (g r.2))
        f.1 f.2 (fun _ => f'.1) f'.2
     centralIso_tensor := fun p q p' q' => funext fun r =>
      exchangeAt_tensor (C := ModuleCat.{u} k)
        (Eq.refl r.1) (fst_symm e r.1 (g r.2))
        (Eq.refl (g r.2)) (snd_symm e r.1 (g r.2))
        (x := p.1) (y := p.2) (x' := fun _ => p'.1) (y' := p'.2)
        (z := q.1) (w := q.2) (z' := fun _ => q'.1) (w' := q'.2)
        (regular_μ_f p q r.1)
        (congrFun (comp_ofBraided_μ_f (famTensorLeft g) p' q') r.2)
        (congrFun (comp_ofBraided_μ_f
          (famTensor (Prod.fst : S × K → S) fun p => e.symm (p.1, g p.2)) _ _) r)
     centralIso_unit := funext fun r =>
      exchangeAt_unit (C := ModuleCat.{u} k)
        (Eq.refl r.1) (fst_symm e r.1 (g r.2))
        (Eq.refl (g r.2)) (snd_symm e r.1 (g r.2))
        (regular_ε_f (k := k) r.1)
        (congrFun (comp_ofBraided_ε_f (k := k) (famTensorLeft g)) r.2)
        (congrFun (comp_ofBraided_ε_f (k := k)
          (famTensor (Prod.fst : S × K → S) fun p => e.symm (p.1, g p.2))) r)
     centralIso_halfBraiding := fun p p' c c' => funext fun r =>
      exchangeAt_braiding (C := ModuleCat.{u} k)
        (Eq.refl r.1) (fst_symm e r.1 (g r.2))
        (Eq.refl (g r.2)) (snd_symm e r.1 (g r.2))
        p.1 p.2 (fun _ => p'.1) p'.2
        (c := c r.1) (c' := c' r.2) (regular_β p c r.1) rfl }⟩

/-- An algebra to the vector spaces times the regular algebra. -/
theorem product_ev_regular (g : K → T) (e : R ≃ T × S) :
    Nonempty (CentralAlg.Product (famAlgRight (k := k) g) (CentralAlg.regular (famBr k S))
      (famBrProduct e) (famBrUnitLeft k S)
      (famAlg (k := k) (fun p : K × S => e.symm (g p.1, p.2)) Prod.snd)) :=
  ⟨{ toProduct := famProduct (Equiv.refl (K × S))
     centralIso := fun p p' => isoMk fun r =>
      exchangeAt (C := ModuleCat.{u} k)
        (fst_symm e (g r.1) r.2) (Eq.refl (g r.1))
        (snd_symm e (g r.1) r.2) (Eq.refl r.2)
        p.1 (fun _ => p.2) p'.1 p'.2
     centralIso_naturality := fun f f' => funext fun r =>
      exchangeAt_naturality (C := ModuleCat.{u} k)
        (fst_symm e (g r.1) r.2) (Eq.refl (g r.1))
        (snd_symm e (g r.1) r.2) (Eq.refl r.2)
        f.1 (fun _ => f.2) f'.1 f'.2
     centralIso_tensor := fun p q p' q' => funext fun r =>
      exchangeAt_tensor (C := ModuleCat.{u} k)
        (fst_symm e (g r.1) r.2) (Eq.refl (g r.1))
        (snd_symm e (g r.1) r.2) (Eq.refl r.2)
        (x := p.1) (y := fun _ => p.2) (x' := p'.1) (y' := p'.2)
        (z := q.1) (w := fun _ => q.2) (z' := q'.1) (w' := q'.2)
        (congrFun (comp_ofBraided_μ_f (famTensorRight g) p q) r.1)
        (regular_μ_f p' q' r.2)
        (congrFun (comp_ofBraided_μ_f
          (famTensor (fun p : K × S => e.symm (g p.1, p.2)) Prod.snd) _ _) r)
     centralIso_unit := funext fun r =>
      exchangeAt_unit (C := ModuleCat.{u} k)
        (fst_symm e (g r.1) r.2) (Eq.refl (g r.1))
        (snd_symm e (g r.1) r.2) (Eq.refl r.2)
        (congrFun (comp_ofBraided_ε_f (k := k) (famTensorRight g)) r.1)
        (regular_ε_f (k := k) r.2)
        (congrFun (comp_ofBraided_ε_f (k := k)
          (famTensor (fun p : K × S => e.symm (g p.1, p.2)) Prod.snd)) r)
     centralIso_halfBraiding := fun p p' c c' => funext fun r =>
      exchangeAt_braiding (C := ModuleCat.{u} k)
        (fst_symm e (g r.1) r.2) (Eq.refl (g r.1))
        (snd_symm e (g r.1) r.2) (Eq.refl r.2)
        p.1 (fun _ => p.2) p'.1 p'.2
        (c := c r.1) (c' := c' r.2) rfl (regular_β p' c' r.2) }⟩

/-- An algebra from the vector spaces times the regular algebra. -/
theorem product_coev_regular (g : K → T) (e : R ≃ T × S) :
    Nonempty (CentralAlg.Product (famAlgLeft (k := k) g) (CentralAlg.regular (famBr k S))
      (famBrUnitLeft k S) (famBrProduct e)
      (famAlg (k := k) (Prod.snd : K × S → S) fun p => e.symm (g p.1, p.2))) :=
  ⟨{ toProduct := famProduct (Equiv.refl (K × S))
     centralIso := fun p p' => isoMk fun r =>
      exchangeAt (C := ModuleCat.{u} k)
        (Eq.refl (g r.1)) (fst_symm e (g r.1) r.2)
        (Eq.refl r.2) (snd_symm e (g r.1) r.2)
        (fun _ => p.1) p.2 p'.1 p'.2
     centralIso_naturality := fun f f' => funext fun r =>
      exchangeAt_naturality (C := ModuleCat.{u} k)
        (Eq.refl (g r.1)) (fst_symm e (g r.1) r.2)
        (Eq.refl r.2) (snd_symm e (g r.1) r.2)
        (fun _ => f.1) f.2 f'.1 f'.2
     centralIso_tensor := fun p q p' q' => funext fun r =>
      exchangeAt_tensor (C := ModuleCat.{u} k)
        (Eq.refl (g r.1)) (fst_symm e (g r.1) r.2)
        (Eq.refl r.2) (snd_symm e (g r.1) r.2)
        (x := fun _ => p.1) (y := p.2) (x' := p'.1) (y' := p'.2)
        (z := fun _ => q.1) (w := q.2) (z' := q'.1) (w' := q'.2)
        (congrFun (comp_ofBraided_μ_f (famTensorLeft g) p q) r.1)
        (regular_μ_f p' q' r.2)
        (congrFun (comp_ofBraided_μ_f
          (famTensor (Prod.snd : K × S → S) fun p => e.symm (g p.1, p.2)) _ _) r)
     centralIso_unit := funext fun r =>
      exchangeAt_unit (C := ModuleCat.{u} k)
        (Eq.refl (g r.1)) (fst_symm e (g r.1) r.2)
        (Eq.refl r.2) (snd_symm e (g r.1) r.2)
        (congrFun (comp_ofBraided_ε_f (k := k) (famTensorLeft g)) r.1)
        (regular_ε_f (k := k) r.2)
        (congrFun (comp_ofBraided_ε_f (k := k)
          (famTensor (Prod.snd : K × S → S) fun p => e.symm (g p.1, p.2))) r)
     centralIso_halfBraiding := fun p p' c c' => funext fun r =>
      exchangeAt_braiding (C := ModuleCat.{u} k)
        (Eq.refl (g r.1)) (fst_symm e (g r.1) r.2)
        (Eq.refl r.2) (snd_symm e (g r.1) r.2)
        (fun _ => p.1) p.2 p'.1 p'.2
        (c := c r.1) (c' := c' r.2) rfl (regular_β p' c' r.2) }⟩

/-- The regular algebra times an algebra to the vector spaces. -/
theorem product_regular_ev (g : K → T) (e : R ≃ S × T) :
    Nonempty (CentralAlg.Product (CentralAlg.regular (famBr k S)) (famAlgRight (k := k) g)
      (famBrProduct e) (famBrUnitRight k S)
      (famAlg (k := k) (fun p : S × K => e.symm (p.1, g p.2)) Prod.fst)) :=
  ⟨{ toProduct := famProduct (Equiv.refl (S × K))
     centralIso := fun p p' => isoMk fun r =>
      exchangeAt (C := ModuleCat.{u} k)
        (fst_symm e r.1 (g r.2)) (Eq.refl r.1)
        (snd_symm e r.1 (g r.2)) (Eq.refl (g r.2))
        p.1 p.2 p'.1 (fun _ => p'.2)
     centralIso_naturality := fun f f' => funext fun r =>
      exchangeAt_naturality (C := ModuleCat.{u} k)
        (fst_symm e r.1 (g r.2)) (Eq.refl r.1)
        (snd_symm e r.1 (g r.2)) (Eq.refl (g r.2))
        f.1 f.2 f'.1 (fun _ => f'.2)
     centralIso_tensor := fun p q p' q' => funext fun r =>
      exchangeAt_tensor (C := ModuleCat.{u} k)
        (fst_symm e r.1 (g r.2)) (Eq.refl r.1)
        (snd_symm e r.1 (g r.2)) (Eq.refl (g r.2))
        (x := p.1) (y := p.2) (x' := p'.1) (y' := fun _ => p'.2)
        (z := q.1) (w := q.2) (z' := q'.1) (w' := fun _ => q'.2)
        (regular_μ_f p q r.1)
        (congrFun (comp_ofBraided_μ_f (famTensorRight g) p' q') r.2)
        (congrFun (comp_ofBraided_μ_f
          (famTensor (fun p : S × K => e.symm (p.1, g p.2)) Prod.fst) _ _) r)
     centralIso_unit := funext fun r =>
      exchangeAt_unit (C := ModuleCat.{u} k)
        (fst_symm e r.1 (g r.2)) (Eq.refl r.1)
        (snd_symm e r.1 (g r.2)) (Eq.refl (g r.2))
        (regular_ε_f (k := k) r.1)
        (congrFun (comp_ofBraided_ε_f (k := k) (famTensorRight g)) r.2)
        (congrFun (comp_ofBraided_ε_f (k := k)
          (famTensor (fun p : S × K => e.symm (p.1, g p.2)) Prod.fst)) r)
     centralIso_halfBraiding := fun p p' c c' => funext fun r =>
      exchangeAt_braiding (C := ModuleCat.{u} k)
        (fst_symm e r.1 (g r.2)) (Eq.refl r.1)
        (snd_symm e r.1 (g r.2)) (Eq.refl (g r.2))
        p.1 p.2 p'.1 (fun _ => p'.2)
        (c := c r.1) (c' := c' r.2) (regular_β p c r.1) rfl }⟩

end BraidedDualizability.FamilyDual
