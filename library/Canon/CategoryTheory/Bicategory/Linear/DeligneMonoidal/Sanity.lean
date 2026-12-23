import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.Algebra.SemisimpleTensorPerfect
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Algebras
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.DeligneMonoidal.IsEqToHom
import Canon.Lemmas.DeligneMonoidal.SymmetricAxioms
import Canon.Lemmas.DeligneMonoidal.TwoUnitors
import Canon.Lemmas.DeligneMonoidal.ZeroCategory
import Canon.Lemmas.TensorCat.RetractExtension
import Canon.Morita.Rep.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the Deligne symmetric monoidal structure on finite semisimple linear categories

The tests are consequences of the two structures, for an arbitrary `B : DeligneBox S` and an
arbitrary `V : DeligneSymMonBicat k`, followed by an example and a non-example:

* Over an algebraically closed field, as `ℂ`, formal sums of pairs give such a structure
  (`exampleStructure`); in it `(F ⊗ G)(x ⊠ y) = F x ⊠ G y` and `b(x ⊠ y) = y ⊠ x`, on morphisms
  too.  Over `ℂ` all the identifications of pure tensors can be taken to be identities, on the
  standard tensor, associator, unitors and braiding.
* The projection to the first factor, with the identity as associator, is no Deligne product:
  the product with the zero category is zero.

For `DeligneBox`:

* Values: `Hom(x, x') ⊗ₖ Hom(y, y') ≃ Hom(x ⊠ y, x' ⊠ y')` by `f ⊗ g ↦ f ⊠ g`; the dimension of
  `Hom(x ⊠ y, x' ⊠ y')` is the product of the dimensions of `Hom(x, x')` and `Hom(y, y')`;
  `f ⊠ g` vanishes exactly when `f` or `g` does; `x ⊠ y` is a zero object exactly when `x` or
  `y` is.  So the tensor product is not the product category, in which `(x, y)` is zero only
  if both are.
* Every object of `C ⊗ D` is a direct summand of a finite direct sum of pure tensors, and over an
  algebraically closed field it is such a sum itself.  The box is a Deligne product without direct
  summands exactly when direct sums suffice.
* The pure tensors determine the cells out of a tensor product: a 2-cell by its components at
  the objects `x ⊠ y`, a 1-cell up to isomorphism by its composite with `box`; and likewise the
  `(x ⊠ y) ⊠ z` for the cells out of `(C ⊗ D) ⊗ E`.  So `F ⊗ G` is, up to isomorphism, the only
  1-cell with `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` naturally.
* The universal property: linear functors out of `C ⊗ D` and their transformations are the same
  as bilinear functors on `C × D` and theirs.
* Uniqueness: for two Deligne products, on the same or on different tensor homomorphisms,
  the categories `C ⊗ D` are linearly equivalent, compatibly with the functors `box`.
* The counit of the product of two equivalences, or adjunctions, is at `x ⊠ y` the pair of their
  counits.
* `rep(A) ⊠ rep(A') = rep(A ⊗ A')` for finite-dimensional semisimple algebras `A` and `A'` over a
  perfect field, with `x ⊠ y` the tensor product of the modules `x` and `y`; the product of two
  functors given by bimodules is given by the tensor product of the bimodules.

For `DeligneSymMonBicat`:

* The unit category is that of finite-dimensional vector spaces: the endomorphisms of its
  generator are the field `k`, with composition as multiplication, and act on every category by
  scalars through the unitors; the generator is not zero; `Hom(1, z)` has as dimension the number
  of copies of the generator in `z`; the 1-cells out of the unit are the objects of the target.
* Evaluation at the generator is an equivalence `Fun(1, C) ≃ C`.  Over a field with no copy in
  the universe of the morphisms there is no such structure, as no category there is `vect_k`.
* The bicategory is that of finite-dimensional semisimple algebras: every object is some `rep(A)`,
  every 1-cell from `rep(A)` to `rep(B)` is the tensor product with a bimodule, and the 2-cells
  between two of these are the maps of bimodules.
* Some pure tensor is nonzero: the product is not the zero operation.
* In the underlying symmetric monoidal bicategory the braiding exchanges factors and squares to
  the identity, and the unit is `vect_k`.
* The isomorphisms on pure tensors are natural isomorphisms of functors; the left unitor is
  faithful on the objects `1 ⊠ x`.
* The associator, the unitors and the braiding are the only 1-cells, up to isomorphism, with their
  values at pure tensors, as `b(x ⊠ y) ≅ y ⊠ x`, and each 2-cell of the structure is the only one
  with its components there; the braiding does not fix `x ⊠ y` for nonzero `x`, `y` with no
  morphisms from `x` to `y`.
* The left unitor `l(1 ⊠ x) ≅ x` is determined by the associator and the right unitor.
* The unit satisfies all four equations of the unit of a monoidal bicategory.
-/

namespace TensorCat.IsKaroubiDeligneProduct

open CategoryTheory Limits TensorProduct
open scoped CategoryTheory.Prod

universe w v u v₂ u₂

variable {k : Type w} [Field k] {C D X : Type u} [Category.{v} C] [Category.{v} D]
  [Category.{v} X] [Preadditive C] [Preadditive D] [Preadditive X] [Linear k C] [Linear k D]
  [Linear k X] {P : C × D ⥤ X} {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E]

private theorem exists_equiv (h : IsKaroubiDeligneProduct k P) (x x' : C) (y y' : D) :
    ∃ e : ((x ⟶ x') ⊗[k] (y ⟶ y')) ≃ₗ[k] (P.obj (x, y) ⟶ P.obj (x', y')),
      ∀ (f : x ⟶ x') (g : y ⟶ y'), e (f ⊗ₜ[k] g) = P.map (f ×ₘ g) :=
  h.exists_homEquiv x x' y y'

private theorem exists_retract_pair (h : IsKaroubiDeligneProduct k P) (Z : X) :
    ∃ (n : ℕ) (p : Fin n → C × D) (i : ∀ j, Z ⟶ P.obj (p j)) (r : ∀ j, P.obj (p j) ⟶ Z),
      ∑ j, i j ≫ r j = 𝟙 Z := by
  obtain ⟨n, x, y, i, r, hs⟩ := h.exists_retract Z
  exact ⟨n, fun j => (x j, y j), i, r, hs⟩

private theorem finrank_hom (h : IsKaroubiDeligneProduct k P) (x x' : C) (y y' : D) :
    Module.finrank k (P.obj (x, y) ⟶ P.obj (x', y')) =
      Module.finrank k (x ⟶ x') * Module.finrank k (y ⟶ y') := by
  obtain ⟨e, -⟩ := h.exists_equiv x x' y y'
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

private theorem map_add_left (h : IsKaroubiDeligneProduct k P) {x x' : C} {y y' : D}
    (f f' : x ⟶ x') (g : y ⟶ y') :
    P.map ((f + f') ×ₘ g) = P.map (f ×ₘ g) + P.map (f' ×ₘ g) := by
  obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
  rw [← he (f + f') g, ← he f g, ← he f' g, TensorProduct.add_tmul, map_add]

private theorem map_add_right (h : IsKaroubiDeligneProduct k P) {x x' : C} {y y' : D}
    (f : x ⟶ x') (g g' : y ⟶ y') :
    P.map (f ×ₘ (g + g')) = P.map (f ×ₘ g) + P.map (f ×ₘ g') := by
  obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
  rw [← he f (g + g'), ← he f g, ← he f g', TensorProduct.tmul_add, map_add]

private theorem map_smul_left (h : IsKaroubiDeligneProduct k P) (a : k) {x x' : C} {y y' : D}
    (f : x ⟶ x') (g : y ⟶ y') : P.map ((a • f) ×ₘ g) = a • P.map (f ×ₘ g) := by
  obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
  rw [← he (a • f) g, ← he f g, ← TensorProduct.smul_tmul', map_smul]

private theorem map_smul_right (h : IsKaroubiDeligneProduct k P) (a : k) {x x' : C} {y y' : D}
    (f : x ⟶ x') (g : y ⟶ y') : P.map (f ×ₘ (a • g)) = a • P.map (f ×ₘ g) := by
  obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
  rw [← he f (a • g), ← he f g, TensorProduct.tmul_smul, map_smul]

private theorem map_eq_zero_iff (h : IsKaroubiDeligneProduct k P) {x x' : C} {y y' : D}
    (f : x ⟶ x') (g : y ⟶ y') : P.map (f ×ₘ g) = 0 ↔ f = 0 ∨ g = 0 := by
  obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
  rw [← he f g, e.map_eq_zero_iff]
  refine ⟨fun h0 => ?_, ?_⟩
  · by_contra! hn
    obtain ⟨φ, hφ⟩ : ∃ φ : (x ⟶ x') →ₗ[k] k, φ f ≠ 0 := by
      by_contra! hφ
      exact hn.1 ((Module.forall_dual_apply_eq_zero_iff k f).1 hφ)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (y ⟶ y') →ₗ[k] k, ψ g ≠ 0 := by
      by_contra! hψ
      exact hn.2 ((Module.forall_dual_apply_eq_zero_iff k g).1 hψ)
    have h1 := congrArg (fun t => TensorProduct.lid k k (TensorProduct.map φ ψ t)) h0
    simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero, smul_eq_mul] at h1
    exact mul_ne_zero hφ hψ h1
  · rintro (rfl | rfl)
    · exact TensorProduct.zero_tmul _ _
    · exact TensorProduct.tmul_zero _ _

private theorem hom_induction (h : IsKaroubiDeligneProduct k P) {p q : C × D}
    {m : (P.obj p ⟶ P.obj q) → Prop} (h0 : m 0) (h1 : ∀ φ : p ⟶ q, m (P.map φ))
    (h2 : ∀ a b, m a → m b → m (a + b)) (a : P.obj p ⟶ P.obj q) : m a := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
  obtain ⟨t, rfl⟩ := e.surjective a
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact h0
  | tmul f g => rw [he]; exact h1 _
  | add s t hs ht => rw [map_add]; exact h2 _ _ hs ht

private theorem congr_of_map (h : IsKaroubiDeligneProduct k P) {p q : C × D} {M : Type*}
    [AddCommGroup M] [Module k M] {s s' : (P.obj p ⟶ P.obj q) →ₗ[k] M}
    (hs : ∀ φ : p ⟶ q, s (P.map φ) = s' (P.map φ)) (a : P.obj p ⟶ P.obj q) : s a = s' a :=
  h.hom_induction (m := fun a => s a = s' a) ((map_zero s).trans (map_zero s').symm) hs
    (fun a b ha hb => (map_add s a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add s' a b).symm)) a

private theorem map_comp_eq (h : IsKaroubiDeligneProduct k P) (F G : X ⥤ E) [F.Additive]
    [G.Additive] {p q : C × D} (s : F.obj (P.obj p) ⟶ G.obj (P.obj p))
    (t : F.obj (P.obj q) ⟶ G.obj (P.obj q))
    (ht : ∀ φ : p ⟶ q, F.map (P.map φ) ≫ t = s ≫ G.map (P.map φ)) (a : P.obj p ⟶ P.obj q) :
    F.map a ≫ t = s ≫ G.map a := by
  have h0 : F.map (0 : P.obj p ⟶ P.obj q) ≫ t = s ≫ G.map (0 : P.obj p ⟶ P.obj q) := by
    rw [F.map_zero, G.map_zero, zero_comp, comp_zero]
  have h2 : ∀ a b : P.obj p ⟶ P.obj q, F.map a ≫ t = s ≫ G.map a → F.map b ≫ t = s ≫ G.map b →
      F.map (a + b) ≫ t = s ≫ G.map (a + b) := fun a b ha hb => by
    rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  exact h.hom_induction (m := fun a => F.map a ≫ t = s ≫ G.map a) h0 ht h2 a

private theorem bijective_whiskerLeft (h : IsKaroubiDeligneProduct k P) (F G : X ⥤ E)
    [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] :
    Function.Bijective fun η : F ⟶ G => Functor.whiskerLeft P η :=
  TensorCat.bijective_whiskerLeft_of_retract _ F G (fun Z => h.exists_retract_pair Z)
    fun τ a b φ => h.map_comp_eq F G (τ.app a) (τ.app b) (fun ψ => τ.naturality ψ) φ

private theorem nonempty_iso_of_comp_iso (h : IsKaroubiDeligneProduct k P) {F G : X ⥤ E}
    [F.Additive] [F.Linear k] [G.Additive] [G.Linear k] (i : P ⋙ F ≅ P ⋙ G) :
    Nonempty (F ≅ G) := by
  obtain ⟨η, hη⟩ := (h.bijective_whiskerLeft F G).2 i.hom
  obtain ⟨θ, hθ⟩ := (h.bijective_whiskerLeft G F).2 i.inv
  have hη' : Functor.whiskerLeft P η = i.hom := hη
  have hθ' : Functor.whiskerLeft P θ = i.inv := hθ
  have h1 : Functor.whiskerLeft P η ≫ Functor.whiskerLeft P θ = 𝟙 (P ⋙ F) := by
    rw [hη', hθ', i.hom_inv_id]
  have h2 : Functor.whiskerLeft P θ ≫ Functor.whiskerLeft P η = 𝟙 (P ⋙ G) := by
    rw [hη', hθ', i.inv_hom_id]
  exact ⟨⟨η, θ, (h.bijective_whiskerLeft F F).1 h1, (h.bijective_whiskerLeft G G).1 h2⟩⟩

private theorem exists_retract_biproduct (h : IsKaroubiDeligneProduct k P)
    (hX : HasFiniteBiproducts X) (Z : X) :
    ∃ (n : ℕ) (x : Fin n → C) (y : Fin n → D) (b : Bicone fun i => P.obj (x i, y i))
      (i : Z ⟶ b.pt) (r : b.pt ⟶ Z), Nonempty b.IsBilimit ∧ i ≫ r = 𝟙 Z := by
  obtain ⟨n, x, y, i, r, hs⟩ := h.exists_retract Z
  exact ⟨n, x, y, biproduct.bicone fun j => P.obj (x j, y j),
    biproduct.lift (f := fun j => P.obj (x j, y j)) i,
    biproduct.desc (f := fun j => P.obj (x j, y j)) r,
    ⟨biproduct.isBilimit _⟩, biproduct.lift_desc.trans hs⟩

private theorem isDeligneProduct_iff (h : IsKaroubiDeligneProduct k P)
    (hX : HasFiniteBiproducts X) :
    IsDeligneProduct k P ↔ ∀ Z : X,
      ∃ (n : ℕ) (x : Fin n → C) (y : Fin n → D) (b : Bicone fun i => P.obj (x i, y i)),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  refine ⟨fun h' Z => h'.exists_biproduct Z, fun hZ => ?_⟩
  constructor
  all_goals first
    | exact hX
    | exact h.exists_homEquiv
    | exact hZ

private theorem comp_eq_sum {A Z B : E} {n : ℕ} {W : Fin n → E} {i : ∀ j, Z ⟶ W j}
    {r : ∀ j, W j ⟶ Z} (hs : ∑ j, i j ≫ r j = 𝟙 Z) (f : A ⟶ Z) (g : Z ⟶ B) :
    f ≫ g = ∑ j, (f ≫ i j) ≫ r j ≫ g := by
  have h : f ≫ g = f ≫ (∑ j, i j ≫ r j) ≫ g := by rw [hs, Category.id_comp]
  rw [h]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

private theorem exists_extension (h : IsKaroubiDeligneProduct k P) (T : C × D ⥤ E)
    (hT : ∀ (x x' : C) (y y' : D),
      ∃ b : ((x ⟶ x') ⊗[k] (y ⟶ y')) →ₗ[k] (T.obj (x, y) ⟶ T.obj (x', y')),
        ∀ (f : x ⟶ x') (g : y ⟶ y'), b (f ⊗ₜ[k] g) = T.map (f ×ₘ g)) :
    ∃ t : ∀ p q : C × D, (P.obj p ⟶ P.obj q) →ₗ[k] (T.obj p ⟶ T.obj q),
      (∀ (p q : C × D) (φ : p ⟶ q), t p q (P.map φ) = T.map φ) ∧
      ∀ (p q r : C × D) (f : P.obj p ⟶ P.obj q) (g : P.obj q ⟶ P.obj r),
        t p r (f ≫ g) = t p q f ≫ t q r g := by
  have key : ∀ p q : C × D, ∃ t : (P.obj p ⟶ P.obj q) →ₗ[k] (T.obj p ⟶ T.obj q),
      ∀ φ : p ⟶ q, t (P.map φ) = T.map φ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
    obtain ⟨b, hb⟩ := hT x x' y y'
    refine ⟨b ∘ₗ e.symm.toLinearMap, fun φ => ?_⟩
    have h1 : e.symm (P.map φ) = (φ.1 : x ⟶ x') ⊗ₜ[k] (φ.2 : y ⟶ y') :=
      e.symm_apply_eq.2 (he φ.1 φ.2).symm
    exact (congrArg b h1).trans (hb φ.1 φ.2)
  choose t ht using key
  have h1 : ∀ (p q r : C × D) (φ : p ⟶ q) (g : P.obj q ⟶ P.obj r),
      t p r (P.map φ ≫ g) = T.map φ ≫ t q r g := fun p q r φ g =>
    h.congr_of_map (s := t p r ∘ₗ Linear.leftComp k (P.obj r) (P.map φ))
      (s' := Linear.leftComp k (T.obj r) (T.map φ) ∘ₗ t q r)
      (fun ψ => by
        change t p r (P.map φ ≫ P.map ψ) = T.map φ ≫ t q r (P.map ψ)
        rw [← P.map_comp, ht p r, ht q r, T.map_comp]) g
  exact ⟨t, ht, fun p q r f g =>
    h.congr_of_map (s := t p r ∘ₗ Linear.rightComp k (P.obj p) g)
      (s' := Linear.rightComp k (T.obj p) (t q r g) ∘ₗ t p q)
      (fun φ => (h1 p q r φ g).trans (congrArg (· ≫ t q r g) (ht p q φ).symm)) f⟩

private theorem exists_image [HasFiniteBiproducts E] [IsIdempotentComplete E] (T : C × D ⥤ E)
    (t : ∀ p q : C × D, (P.obj p ⟶ P.obj q) →ₗ[k] (T.obj p ⟶ T.obj q))
    (hc : ∀ (p q r : C × D) (f : P.obj p ⟶ P.obj q) (g : P.obj q ⟶ P.obj r),
      t p r (f ≫ g) = t p q f ≫ t q r g)
    {Z : X} {n : ℕ} (p : Fin n → C × D) (i : ∀ j, Z ⟶ P.obj (p j)) (r : ∀ j, P.obj (p j) ⟶ Z)
    (hs : ∑ j, i j ≫ r j = 𝟙 Z) :
    ∃ (Y : E) (a : ∀ q : C × D, (P.obj q ⟶ Z) →ₗ[k] (T.obj q ⟶ Y))
      (b : ∀ q : C × D, (Z ⟶ P.obj q) → (Y ⟶ T.obj q)),
      (∀ (q q' : C × D) (u : P.obj q ⟶ P.obj q') (f : P.obj q' ⟶ Z),
        t q q' u ≫ a q' f = a q (u ≫ f)) ∧
      (∀ (q q' : C × D) (f : P.obj q ⟶ Z) (g : Z ⟶ P.obj q'),
        a q f ≫ b q' g = t q q' (f ≫ g)) ∧
      ∑ j, b (p j) (i j) ≫ a (p j) (r j) = 𝟙 Y := by
  obtain ⟨S, a, b, h1, h2⟩ : ∃ (S : E) (a : ∀ q : C × D, (P.obj q ⟶ Z) →ₗ[k] (T.obj q ⟶ S))
      (b : ∀ q : C × D, (Z ⟶ P.obj q) → (S ⟶ T.obj q)),
      (∀ (q q' : C × D) (u : P.obj q ⟶ P.obj q') (f : P.obj q' ⟶ Z),
        t q q' u ≫ a q' f = a q (u ≫ f)) ∧
      (∀ (q q' : C × D) (f : P.obj q ⟶ Z) (g : Z ⟶ P.obj q'),
        a q f ≫ b q' g = t q q' (f ≫ g)) := by
    refine ⟨⨁ fun j => T.obj (p j), fun q =>
      { toFun := fun f => biproduct.lift fun j => t q (p j) (f ≫ i j)
        map_add' := fun f g => biproduct.hom_ext _ _ fun j => by simp
        map_smul' := fun c f => biproduct.hom_ext _ _ fun j => by simp },
      fun q g => biproduct.desc fun j => t (p j) q (r j ≫ g), fun q q' u f => ?_,
      fun q q' f g => ?_⟩
    · refine biproduct.hom_ext _ _ fun j => ?_
      change (t q q' u ≫ biproduct.lift fun j => t q' (p j) (f ≫ i j)) ≫ biproduct.π _ j =
        biproduct.lift (fun j => t q (p j) ((u ≫ f) ≫ i j)) ≫ biproduct.π _ j
      rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, Category.assoc,
        hc q q' (p j) u (f ≫ i j)]
    · change biproduct.lift (fun j => t q (p j) (f ≫ i j)) ≫
        biproduct.desc (fun j => t (p j) q' (r j ≫ g)) = _
      rw [biproduct.lift_desc, comp_eq_sum hs f g, map_sum]
      exact Finset.sum_congr rfl fun j _ => (hc _ _ _ _ _).symm
  have h3 : ∀ (q : C × D) (f : P.obj q ⟶ Z),
      a q f ≫ (∑ j, b (p j) (i j) ≫ a (p j) (r j)) = a q f := fun q f => by
    rw [Preadditive.comp_sum]
    calc ∑ j, a q f ≫ b (p j) (i j) ≫ a (p j) (r j) = ∑ j, a q (f ≫ i j ≫ r j) :=
          Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, h2, h1, Category.assoc]
      _ = a q f := by rw [← map_sum, ← Preadditive.comp_sum, hs, Category.comp_id]
  obtain ⟨Y, m, e, h4, h5⟩ := IsIdempotentComplete.idempotents_split S
    (∑ j, b (p j) (i j) ≫ a (p j) (r j)) (by
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, h3])
  refine ⟨Y, fun q => Linear.rightComp k (T.obj q) e ∘ₗ a q, fun q g => m ≫ b q g,
    fun q q' u f => ?_, fun q q' f g => ?_, ?_⟩
  · change t q q' u ≫ a q' f ≫ e = a q (u ≫ f) ≫ e
    rw [← Category.assoc, h1]
  · change (a q f ≫ e) ≫ m ≫ b q' g = t q q' (f ≫ g)
    rw [Category.assoc, ← Category.assoc e, h5, ← Category.assoc, h3, h2]
  · change ∑ j, (m ≫ b (p j) (i j)) ≫ a (p j) (r j) ≫ e = 𝟙 Y
    have h6 : ∑ j, (m ≫ b (p j) (i j)) ≫ a (p j) (r j) ≫ e =
        m ≫ (∑ j, b (p j) (i j) ≫ a (p j) (r j)) ≫ e := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [h6, ← h5, Category.assoc, h4, Category.comp_id, h4]

private theorem exists_lift (h : IsKaroubiDeligneProduct k P)
    (hE : HasFiniteBiproducts E ∧ IsIdempotentComplete E) (T : C × D ⥤ E)
    (hT : ∀ (x x' : C) (y y' : D),
      ∃ b : ((x ⟶ x') ⊗[k] (y ⟶ y')) →ₗ[k] (T.obj (x, y) ⟶ T.obj (x', y')),
        ∀ (f : x ⟶ x') (g : y ⟶ y'), b (f ⊗ₜ[k] g) = T.map (f ×ₘ g)) :
    ∃ (F : X ⥤ E) (_ : F.Additive) (_ : F.Linear k), Nonempty (P ⋙ F ≅ T) := by
  have := hE.1
  have := hE.2
  obtain ⟨t, ht, hc⟩ := h.exists_extension T hT
  choose n p i r hs using h.exists_retract_pair
  have key := fun Z : X => exists_image T t hc (p Z) (i Z) (r Z) (hs Z)
  choose Y a b h1 h2 h3 using key
  obtain ⟨M, hM⟩ : ∃ M : ∀ Z W : X, (Z ⟶ W) →ₗ[k] (Y Z ⟶ Y W), ∀ (Z W : X) (f : Z ⟶ W),
      M Z W f = ∑ j, b Z (p Z j) (i Z j) ≫ a W (p Z j) (r Z j ≫ f) :=
    ⟨fun Z W => ∑ j, Linear.leftComp k (Y W) (b Z (p Z j) (i Z j)) ∘ₗ a W (p Z j) ∘ₗ
      Linear.leftComp k W (r Z j), fun Z W f => LinearMap.sum_apply _ _ _⟩
  have h4 : ∀ (Z W : X) (q : C × D) (g : P.obj q ⟶ Z) (f : Z ⟶ W),
      a Z q g ≫ M Z W f = a W q (g ≫ f) := fun Z W q g f => by
    rw [hM, Preadditive.comp_sum, comp_eq_sum (hs Z) g f, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Category.assoc, h2, h1]
  have hid : ∀ Z : X, M Z Z (𝟙 Z) = 𝟙 (Y Z) := fun Z => by
    rw [hM]
    simpa only [Category.comp_id] using h3 Z
  have hcomp : ∀ (Z W V : X) (f : Z ⟶ W) (g : W ⟶ V), M Z V (f ≫ g) = M Z W f ≫ M W V g :=
    fun Z W V f g => by
      rw [hM Z V (f ≫ g), hM Z W f, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, h4, Category.assoc]
  have e1 : ∀ q : C × D, a (P.obj q) q (𝟙 (P.obj q)) ≫ b (P.obj q) q (𝟙 (P.obj q)) =
      𝟙 (T.obj q) := fun q => by
    rw [h2, Category.comp_id, ← P.map_id, ht, T.map_id]
  have e2 : ∀ q : C × D, b (P.obj q) q (𝟙 (P.obj q)) ≫ a (P.obj q) q (𝟙 (P.obj q)) =
      𝟙 (Y (P.obj q)) := fun q => by
    refine (Category.id_comp _).symm.trans ((comp_eq_sum (h3 (P.obj q)) _ _).trans
      (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h3 (P.obj q))))
    rw [Category.id_comp, ← Category.assoc (a (P.obj q) (p (P.obj q) j) (r (P.obj q) j)), h2, h1,
      Category.comp_id, Category.comp_id]
  have e3 : ∀ (q q' : C × D) (φ : q ⟶ q'), T.map φ ≫ a (P.obj q') q' (𝟙 (P.obj q')) =
      a (P.obj q) q (𝟙 (P.obj q)) ≫ M (P.obj q) (P.obj q') (P.map φ) := fun q q' φ => by
    rw [h4, ← ht q q' φ, h1, Category.comp_id, Category.id_comp]
  let F : X ⥤ E :=
    { obj := Y
      map := fun {Z W} f => M Z W f
      map_id := hid
      map_comp := fun {Z W V} f g => hcomp Z W V f g }
  let α : T ≅ P ⋙ F := NatIso.ofComponents
    (fun q => ⟨a (P.obj q) q (𝟙 (P.obj q)), b (P.obj q) q (𝟙 (P.obj q)), e1 q, e2 q⟩)
    (fun {q q'} φ => e3 q q' φ)
  exact ⟨F, ⟨fun {Z W f g} => map_add (M Z W) f g⟩, ⟨fun {Z W} f c => map_smul (M Z W) c f⟩,
    ⟨α.symm⟩⟩

private theorem exists_equivalence (h : IsKaroubiDeligneProduct k P) {X' : Type u}
    [Category.{v} X'] [Preadditive X'] [Linear k X'] {P' : C × D ⥤ X'}
    (h' : IsKaroubiDeligneProduct k P') (hX : HasFiniteBiproducts X ∧ IsIdempotentComplete X)
    (hX' : HasFiniteBiproducts X' ∧ IsIdempotentComplete X') :
    ∃ (F : X ≌ X') (_ : F.functor.Additive) (_ : F.functor.Linear k),
      Nonempty (P ⋙ F.functor ≅ P') := by
  obtain ⟨F, hF, hF', ⟨i⟩⟩ := h.exists_lift hX' P' fun x x' y y' => by
    obtain ⟨e, he⟩ := h'.exists_equiv x x' y y'
    exact ⟨e.toLinearMap, he⟩
  obtain ⟨G, hG, hG', ⟨j⟩⟩ := h'.exists_lift hX P fun x x' y y' => by
    obtain ⟨e, he⟩ := h.exists_equiv x x' y y'
    exact ⟨e.toLinearMap, he⟩
  obtain ⟨η⟩ := h.nonempty_iso_of_comp_iso (F := 𝟭 X) (G := F ⋙ G)
    (Functor.rightUnitor P ≪≫ j.symm ≪≫ Functor.isoWhiskerRight i.symm G ≪≫
      Functor.associator P F G)
  obtain ⟨ε⟩ := h'.nonempty_iso_of_comp_iso (F := G ⋙ F) (G := 𝟭 X')
    ((Functor.associator P' G F).symm ≪≫ Functor.isoWhiskerRight j F ≪≫ i ≪≫
      (Functor.rightUnitor P').symm)
  exact ⟨CategoryTheory.Equivalence.mk F G η ε, hF, hF', ⟨i⟩⟩

private theorem exists_bicone_of_equivalence (F : E ≌ X) [F.functor.Additive] {n : ℕ}
    {W : Fin n → E} {W' : Fin n → X} {Z : X} {b : Bicone W} (hb : b.IsBilimit)
    (e : b.pt ≅ F.inverse.obj Z) (i : ∀ j, F.functor.obj (W j) ≅ W' j) :
    ∃ b' : Bicone W', Nonempty b'.IsBilimit ∧ Nonempty (b'.pt ≅ Z) := by
  let b' : Bicone W' :=
    { pt := F.functor.obj b.pt
      π := fun j => F.functor.map (b.π j) ≫ (i j).hom
      ι := fun j => (i j).inv ≫ F.functor.map (b.ι j)
      ι_π := fun j j' => by
        change ((i j).inv ≫ F.functor.map (b.ι j)) ≫ F.functor.map (b.π j') ≫ (i j').hom = _
        rw [Category.assoc, ← Functor.map_comp_assoc, b.ι_π]
        split_ifs with h
        · subst h
          simp
        · simp }
  have h1 : ∀ j, (F.functor.map (b.π j) ≫ (i j).hom) ≫ (i j).inv ≫ F.functor.map (b.ι j) =
      F.functor.map (b.π j ≫ b.ι j) := fun j => by
    rw [Category.assoc, Iso.hom_inv_id_assoc, F.functor.map_comp]
  refine ⟨b', ⟨isBilimitOfTotal b' ?_⟩, ⟨F.functor.mapIso e ≪≫ F.counitIso.app Z⟩⟩
  change ∑ j, (F.functor.map (b.π j) ≫ (i j).hom) ≫ (i j).inv ≫ F.functor.map (b.ι j) =
    𝟙 (F.functor.obj b.pt)
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Functor.map_sum, IsBilimit.total hb,
    F.functor.map_id]

end TensorCat.IsKaroubiDeligneProduct

namespace CategoryTheory.FinSemisimpleLinCat

open CategoryTheory Bicategory Limits TensorProduct
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w v v' u u₁ u₂

variable {k : Type w} [Field k] {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}
  (B : DeligneBox S) {C C' D D' E : FinSemisimpleLinCat.{w, v, u} k}

private theorem complete_carrier (C : FinSemisimpleLinCat.{w, v, u} k) :
    HasFiniteBiproducts C.carrier ∧ IsIdempotentComplete C.carrier := by
  have h := C.finiteSemisimple
  first
  | exact ⟨inferInstance, inferInstance⟩
  | exact ⟨h.hasFiniteBiproducts, h.isIdempotentComplete⟩
  | (cases h; exact ⟨inferInstance, inferInstance⟩)
  | (cases h; constructor <;> assumption)

/-- The isomorphism `Hom(x, x') ⊗ₖ Hom(y, y') ≃ Hom(x ⊠ y, x' ⊠ y')` of a Deligne product. -/
noncomputable def DeligneBox.homEquiv (x x' : C) (y y' : D) :
    ((x ⟶ x') ⊗[k] (y ⟶ y')) ≃ₗ[k] (B.pure x y ⟶ B.pure x' y') :=
  ((B.isDeligneProduct C D).exists_homEquiv x x' y y').choose

/-- The isomorphism `Hom ⊗ₖ Hom ≃ Hom` sends `f ⊗ g` to the pure tensor `f ⊠ g`. -/
theorem DeligneBox.homEquiv_tmul {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    B.homEquiv x x' y y' (f ⊗ₜ[k] g) = B.pureHom f g :=
  ((B.isDeligneProduct C D).exists_homEquiv x x' y y').choose_spec f g

/-- The dimension of `Hom(x ⊠ y, x' ⊠ y')` is the product of the dimensions of `Hom(x, x')`
and `Hom(y, y')`. -/
theorem DeligneBox.finrank_hom (x x' : C) (y y' : D) :
    Module.finrank k (B.pure x y ⟶ B.pure x' y') =
      Module.finrank k (x ⟶ x') * Module.finrank k (y ⟶ y') :=
  (B.isDeligneProduct C D).finrank_hom x x' y y'

/-- A pure tensor `f ⊠ g` of morphisms vanishes exactly when `f` or `g` does. -/
theorem DeligneBox.pureHom_eq_zero_iff {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    B.pureHom f g = 0 ↔ f = 0 ∨ g = 0 :=
  (B.isDeligneProduct C D).map_eq_zero_iff f g

/-- A pure tensor `x ⊠ y` is a zero object exactly when `x` or `y` is one. -/
theorem DeligneBox.isZero_pure_iff (x : C) (y : D) :
    IsZero (B.pure x y) ↔ IsZero x ∨ IsZero y := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero,
    ← B.pureHom_eq_zero_iff (𝟙 x) (𝟙 y)]
  exact ⟨fun h => ((B.box C D).map_id (x, y)).trans h,
    fun h => ((B.box C D).map_id (x, y)).symm.trans h⟩

/-- The pure tensor of morphisms is `k`-linear in its first variable. -/
theorem DeligneBox.pureHom_smul_left (a : k) {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    B.pureHom (a • f) g = a • B.pureHom f g :=
  (B.isDeligneProduct C D).map_smul_left a f g

/-- The pure tensor of morphisms is additive in its second variable. -/
theorem DeligneBox.pureHom_additive_right {x x' : C} {y y' : D} (f : x ⟶ x') (g g' : y ⟶ y') :
    B.pureHom f (g + g') = B.pureHom f g + B.pureHom f g' :=
  (B.isDeligneProduct C D).map_add_right f g g'

/-- A 2-cell between 1-cells out of a tensor product `C ⊗ D` is determined by its components
at the pure tensors `x ⊠ y`. -/
theorem DeligneBox.hom₂_ext_pure {F G : S.tensorObj C D ⟶ E} {η θ : F ⟶ G}
    (h : ∀ (x : C) (y : D), NatTrans.app η (B.pure x y) = NatTrans.app θ (B.pure x y)) :
    η = θ :=
  ((B.isDeligneProduct C D).bijective_whiskerLeft F.functor G.functor).1
    (NatTrans.ext (funext fun p => h p.1 p.2))

/-- A 1-cell out of a tensor product `C ⊗ D` is determined, up to an invertible 2-cell, by its
composite with `box C D`. -/
theorem DeligneBox.nonempty_iso_of_box_iso {F G : S.tensorObj C D ⟶ E}
    (i : B.box C D ⋙ F.functor ≅ B.box C D ⋙ G.functor) : Nonempty (F ≅ G) := by
  obtain ⟨e⟩ := (B.isDeligneProduct C D).nonempty_iso_of_comp_iso i
  exact ⟨Hom.isoMk e⟩

/-- The tensor product `F ⊗ G` of two 1-cells is, up to an invertible 2-cell, the only 1-cell
`T` with `T (x ⊠ y) ≅ F x ⊠ G y` naturally in `x` and `y`. -/
theorem DeligneBox.nonempty_iso_tensorHom (F : C ⟶ C') (G : D ⟶ D')
    (T : S.tensorObj C D ⟶ S.tensorObj C' D')
    (i : B.box C D ⋙ T.functor ≅ F.functor.prod G.functor ⋙ B.box C' D') :
    Nonempty (T ≅ S.tensorHom F G) :=
  B.nonempty_iso_of_box_iso (i ≪≫ (B.boxMap F G).symm)

/-- The universal property (3.46): restriction along `box C D` is a bijection on transformations
between 1-cells out of `C ⊗ D`, and every bilinear functor `C × D ⥤ E` to a finite semisimple
category comes from a 1-cell `C ⊗ D ⟶ E`, up to isomorphism. -/
theorem DeligneBox.bijective_restriction_and_exists_lift (T : C × D ⥤ E)
    (hT : ∀ (x x' : C) (y y' : D),
      ∃ b : ((x ⟶ x') ⊗[k] (y ⟶ y')) →ₗ[k] (T.obj (x, y) ⟶ T.obj (x', y')),
        ∀ (f : x ⟶ x') (g : y ⟶ y'), b (f ⊗ₜ[k] g) = T.map (f ×ₘ g)) :
    (∀ F G : S.tensorObj C D ⟶ E,
      Function.Bijective fun η : F.functor ⟶ G.functor => Functor.whiskerLeft (B.box C D) η) ∧
      ∃ F : S.tensorObj C D ⟶ E, Nonempty (B.box C D ⋙ F.functor ≅ T) := by
  refine ⟨fun F G => (B.isDeligneProduct C D).bijective_whiskerLeft F.functor G.functor, ?_⟩
  obtain ⟨F, _, _, i⟩ := (B.isDeligneProduct C D).exists_lift (complete_carrier E) T hT
  exact ⟨⟨F⟩, i⟩

/-- The Deligne product is unique: for two Deligne products `B`, `B'`, of two tensor
homomorphisms, the categories `C ⊗ D` and `C ⊗' D` are equivalent by a `k`-linear equivalence
that carries `box` to `box`. -/
theorem DeligneBox.exists_equivalence {S' : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}
    (B' : DeligneBox S') (C D : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ (F : (S.tensorObj C D).carrier ≌ (S'.tensorObj C D).carrier) (_ : F.functor.Additive)
      (_ : F.functor.Linear k), Nonempty (B.box C D ⋙ F.functor ≅ B'.box C D) :=
  (B.isDeligneProduct C D).exists_equivalence (B'.isDeligneProduct C D)
    (complete_carrier (S.tensorObj C D)) (complete_carrier (S'.tensorObj C D))

/-- The number of pure tensors in a chosen presentation of an object of `C ⊗ D` as a direct
summand of a finite direct sum of pure tensors. -/
noncomputable def DeligneBox.pureRank (Z : S.tensorObj C D) : ℕ :=
  ((B.isDeligneProduct C D).exists_retract_biproduct
    (complete_carrier (S.tensorObj C D)).1 Z).choose

/-- Every object of `C ⊗ D` is a direct summand of a direct sum of `pureRank` pure tensors. -/
theorem DeligneBox.exists_retract_pure (Z : S.tensorObj C D) :
    ∃ (x : Fin (B.pureRank Z) → C) (y : Fin (B.pureRank Z) → D)
      (b : Bicone fun i => B.pure (x i) (y i)) (i : Z ⟶ b.pt) (r : b.pt ⟶ Z),
      Nonempty b.IsBilimit ∧ i ≫ r = 𝟙 Z :=
  ((B.isDeligneProduct C D).exists_retract_biproduct
    (complete_carrier (S.tensorObj C D)).1 Z).choose_spec

/-- A Deligne box is a Deligne product in the form without direct summands exactly when every
object of `C ⊗ D` is a finite direct sum of pure tensors. -/
theorem DeligneBox.isDeligneProduct_iff (C D : FinSemisimpleLinCat.{w, v, u} k) :
    TensorCat.IsDeligneProduct k (B.box C D) ↔ ∀ Z : S.tensorObj C D,
      ∃ (n : ℕ) (x : Fin n → C) (y : Fin n → D) (b : Bicone fun i => B.pure (x i) (y i)),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) :=
  TensorCat.IsKaroubiDeligneProduct.isDeligneProduct_iff (B.isDeligneProduct C D)
    (complete_carrier (S.tensorObj C D)).1

/-- Over an algebraically closed field every object of `C ⊗ D` is a finite direct sum of pure
tensors. -/
theorem DeligneBox.exists_biproduct_pure [IsAlgClosed k] (Z : S.tensorObj C D) :
    ∃ (n : ℕ) (x : Fin n → C) (y : Fin n → D) (b : Bicone fun i => B.pure (x i) (y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  obtain ⟨F, _, _, ⟨i⟩⟩ := (TensorCat.DeligneSum.isKaroubiDeligneProduct_box k C.carrier
    D.carrier).exists_equivalence (B.isDeligneProduct C D)
      (complete_carrier ((Deligne.assocData.{w, v, u} k).tensorObj C D))
      (complete_carrier (S.tensorObj C D))
  obtain ⟨n, x, y, b, ⟨hb⟩, ⟨e⟩⟩ := (TensorCat.DeligneSum.isDeligneProduct_box k C.carrier
    D.carrier).exists_biproduct (F.inverse.obj Z)
  exact ⟨n, x, y, TensorCat.IsKaroubiDeligneProduct.exists_bicone_of_equivalence F hb e
    fun j => i.app (x j, y j)⟩

/-- The pure tensors `(x ⊠ y) ⊠ z` determine the cells out of `(C ⊗ D) ⊗ E`: a 2-cell is the same as
a natural family of morphisms at them, and two 1-cells that agree at them, up to a natural
isomorphism, are isomorphic. -/
theorem DeligneBox.triple_determines (F G : S.tensorObj (S.tensorObj C D) E ⟶ C') :
    (Function.Bijective fun η : F ⟶ G =>
      Functor.whiskerLeft ((B.box C D).prod (𝟭 E.carrier) ⋙ B.box (S.tensorObj C D) E) η) ∧
    ((((B.box C D).prod (𝟭 E.carrier) ⋙ B.box (S.tensorObj C D) E) ⋙ F.functor ≅
        ((B.box C D).prod (𝟭 E.carrier) ⋙ B.box (S.tensorObj C D) E) ⋙ G.functor) →
      Nonempty (F ≅ G)) := by
  have h := B.isDeligneProduct (S.tensorObj C D) E
  have : TensorCat.IsBilinearCurried k (Functor.curry.obj (B.box (S.tensorObj C D) E)) :=
    ⟨fun f f' y => h.map_add_left f f' (𝟙 y), fun a f y => h.map_smul_left a f (𝟙 y),
      fun x _ _ g g' => h.map_add_right (𝟙 x) g g', fun x _ _ a g => h.map_smul_right a (𝟙 x) g⟩
  have hd := TensorCat.IsLinearDense.prod
    (fun _ _ _ _ F G _ _ _ _ => h.bijective_whiskerLeft F G)
    (fun _ _ _ _ F G _ _ _ _ => (B.isDeligneProduct C D).bijective_whiskerLeft F G)
    (TensorCat.IsLinearDense.id (k := k) (C := E.carrier))
  exact ⟨hd _ F.functor G.functor, fun i => ⟨Hom.isoMk (hd.liftIso i)⟩⟩

/-- The counit of the product of two adjunctions, or of two equivalences, is at a pure tensor the
pair of the counits: for 2-cells `η : F ≫ F' ⟶ 𝟙` and `θ : G ≫ G' ⟶ 𝟙` the 2-cell
`(F ⊗ G) ≫ (F' ⊗ G') ⟶ 𝟙` made from them has at `x ⊠ y` the component `η_x ⊠ θ_y`. -/
theorem DeligneBox.counit_pure {F : C ⟶ C'} {F' : C' ⟶ C} {G : D ⟶ D'} {G' : D' ⟶ D}
    (η : F ≫ F' ⟶ 𝟙 C) (θ : G ≫ G' ⟶ 𝟙 D) (x : C) (y : D) :
    NatTrans.app ((tensorator S.tensor F F' G G').hom ≫ S.tensor.map₂ (η ×ₘ θ) ≫
        (S.tensorIdIso C D).hom) (B.pure x y) =
      (S.tensorHom F' G').functor.map (B.mapPure F G x y).hom ≫
        (B.mapPure F' G' (F.functor.obj x) (G.functor.obj y)).hom ≫
          B.pureHom (NatTrans.app η x) (NatTrans.app θ y) := by
  have h1 := B.boxMap_comp F F' G G' x y
  have h2 := B.boxMap_map₂ η θ x y
  have h3 := B.boxMap_id C D x y
  change NatTrans.app (tensorator S.tensor F F' G G').hom (B.pure x y) ≫
    NatTrans.app (S.tensor.map₂ (η ×ₘ θ)) (B.pure x y) ≫
      NatTrans.app (S.tensorIdIso C D).hom (B.pure x y) = _
  rw [h3]
  refine (congrArg (_ ≫ ·) h2).trans ?_
  rw [← Category.assoc, h1, Category.assoc]
  rfl

include B in
/-- The tensor product of two 2-cells vanishes exactly when one of them does: its component at
`x ⊠ y` is `η_x ⊠ θ_y`. -/
theorem DeligneBox.map₂_eq_zero_iff {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G') :
    S.tensor.map₂ (η ×ₘ θ) = (0 : (S.tensorHom F G).functor ⟶ (S.tensorHom F' G').functor) ↔
      η = (0 : F.functor ⟶ F'.functor) ∨ θ = (0 : G.functor ⟶ G'.functor) := by
  let t : (S.tensorHom F G).functor ⟶ (S.tensorHom F' G').functor := S.tensor.map₂ (η ×ₘ θ)
  have h (x : C) (y : D) : t.app (B.pure x y) = 0 ↔
      NatTrans.app η x = 0 ∨ NatTrans.app θ y = 0 := by
    rw [← B.pureHom_eq_zero_iff, ← cancel_mono ((B.boxMap F' G').hom.app (x, y)), zero_comp,
      show t.app _ ≫ _ = _ from B.boxMap_map₂ η θ x y,
      ← cancel_epi ((B.boxMap F G).hom.app (x, y)), comp_zero]
  refine ⟨fun h₀ => ?_, fun h₀ => B.hom₂_ext_pure fun x y => (h x y).2
    (h₀.imp (congrArg (NatTrans.app · x)) (congrArg (NatTrans.app · y)))⟩
  by_contra! hn
  obtain ⟨x, hx⟩ : ∃ x, NatTrans.app η x ≠ 0 := by
    by_contra! hx
    exact hn.1 (NatTrans.ext (funext hx))
  obtain ⟨y, hy⟩ : ∃ y, NatTrans.app θ y ≠ 0 := by
    by_contra! hy
    exact hn.2 (NatTrans.ext (funext hy))
  exact ((h x y).1 (congrArg (NatTrans.app · (B.pure x y)) h₀)).elim hx hy

/-- The pure tensor `f ⊠ g` of two isomorphisms. -/
def DeligneBox.pureIso {x x' : C} {y y' : D} (f : x ≅ x') (g : y ≅ y') :
    B.pure x y ≅ B.pure x' y' :=
  (B.box C D).mapIso (f.prod g)

/-- If families of objects `P i` of `C` and `Q j` of `D` determine the cells out of `C` and `D`,
then the `P i ⊠ Q j` determine those out of `C ⊗ D`. -/
theorem DeligneBox.isLinearDense_prod {I : Type u₁} [Category.{v'} I] {J : Type u₂}
    [Category.{v'} J] {P : I ⥤ C.carrier} {Q : J ⥤ D.carrier} (hP : TensorCat.IsLinearDense k P)
    (hQ : TensorCat.IsLinearDense k Q) : TensorCat.IsLinearDense k (P.prod Q ⋙ B.box C D) := by
  have h := B.isDeligneProduct C D
  have : TensorCat.IsBilinearCurried k (Functor.curry.obj (B.box C D)) :=
    ⟨fun f f' y => h.map_add_left f f' (𝟙 y), fun a f y => h.map_smul_left a f (𝟙 y),
      fun x _ _ g g' => h.map_add_right (𝟙 x) g g', fun x _ _ a g => h.map_smul_right a (𝟙 x) g⟩
  exact TensorCat.IsLinearDense.prod (fun _ _ _ _ F G _ _ _ _ => h.bijective_whiskerLeft F G) hP hQ

variable (V : DeligneSymMonBicat.{w, v, u} k)

/-- Composition of endomorphisms of the generator of the unit category is multiplication of
their scalars, and the identity has scalar one: the endomorphism ring of the generator is the
field `k`, the endomorphisms of the distinguished object `⋆ = vect_k`. -/
theorem DeligneSymMonBicat.unitScalar_id_and_comp :
    (Equiv.ofBijective _ V.unitObj_scalar).symm (𝟙 V.unitObj) = 1 ∧
      ∀ f g, (Equiv.ofBijective _ V.unitObj_scalar).symm (f ≫ g) =
        (Equiv.ofBijective _ V.unitObj_scalar).symm f *
          (Equiv.ofBijective _ V.unitObj_scalar).symm g := by
  let e := Equiv.ofBijective _ V.unitObj_scalar
  refine ⟨e.symm_apply_eq.2 (one_smul k _).symm, fun f g => e.symm_apply_eq.2 ?_⟩
  change f ≫ g = (e.symm f * e.symm g) • 𝟙 V.unitObj
  conv_lhs => rw [← e.apply_symm_apply f, ← e.apply_symm_apply g]
  change (e.symm f • 𝟙 V.unitObj) ≫ (e.symm g • 𝟙 V.unitObj) = _
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

/-- The unit category acts by scalars: under `l(1 ⊠ x) ≅ x` the morphism `f ⊠ g` is `g` times the
scalar of `f`. -/
theorem DeligneSymMonBicat.lApp_map_pureHom_scalar {x x' : C} (f : V.unitObj ⟶ V.unitObj)
    (g : x ⟶ x') :
    (V.monoidal.tensorUnit.lApp C).functor.map (V.box.pureHom f g) ≫ (V.leftPure x').hom =
      (V.leftPure x).hom ≫ ((Equiv.ofBijective _ V.unitObj_scalar).symm f • g) := by
  let c : k := (Equiv.ofBijective _ V.unitObj_scalar).symm f
  have hf : c • 𝟙 V.unitObj = f :=
    (Equiv.ofBijective _ V.unitObj_scalar).apply_symm_apply f
  have h : V.box.pureHom f g = c • V.box.pureHom (𝟙 V.unitObj) g := by
    rw [← V.box.pureHom_smul_left, hf]
  rw [h, (V.monoidal.tensorUnit.lApp C).functor.map_smul, Linear.smul_comp, V.leftPure_natural,
    Linear.comp_smul]

/-- The unit category acts by scalars on the right too: under `r(x ⊠ 1) ≅ x` the morphism `g ⊠ f`
is `g` times the scalar of `f`. -/
theorem DeligneSymMonBicat.rApp_map_pureHom_scalar {x x' : C} (g : x ⟶ x')
    (f : V.unitObj ⟶ V.unitObj) :
    (V.monoidal.tensorUnit.rApp C).functor.map (V.box.pureHom g f) ≫ (V.rightPure x').hom =
      (V.rightPure x).hom ≫ ((Equiv.ofBijective _ V.unitObj_scalar).symm f • g) := by
  let c : k := (Equiv.ofBijective _ V.unitObj_scalar).symm f
  have hf : c • 𝟙 V.unitObj = f :=
    (Equiv.ofBijective _ V.unitObj_scalar).apply_symm_apply f
  have h : V.box.pureHom g f = c • V.box.pureHom g (𝟙 V.unitObj) := by
    conv_lhs => rw [← hf]
    exact (V.box.isDeligneProduct C _).map_smul_right c g (𝟙 V.unitObj)
  rw [h, (V.monoidal.tensorUnit.rApp C).functor.map_smul, Linear.smul_comp, V.rightPure_natural,
    Linear.comp_smul]

/-- A 2-cell between 1-cells out of the unit category is the same as a morphism between their
values at the generator. -/
theorem DeligneSymMonBicat.bijective_app_unitObj (F G : V.monoidal.tensorUnit.unit ⟶ C) :
    Function.Bijective fun η : F ⟶ G => NatTrans.app η V.unitObj := by
  have h : Function.Bijective fun τ : F.functor ⟶ G.functor =>
      Functor.whiskerLeft (Functor.fromPUnit.{v} V.unitObj) τ := by
    refine TensorCat.bijective_whiskerLeft_of_retract _ F.functor G.functor (fun Z => ?_)
      fun τ a b φ => ?_
    · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := V.unitObj_generates Z
      refine ⟨n, fun _ => ⟨⟨⟩⟩, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
      have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h
    · obtain ⟨⟨⟩⟩ := a
      obtain ⟨⟨⟩⟩ := b
      obtain ⟨c, rfl⟩ := V.unitObj_scalar.2 φ
      simp only [Functor.fromPUnit, Functor.const_obj_obj, F.functor.map_smul, G.functor.map_smul,
        F.functor.map_id, G.functor.map_id, Linear.smul_comp, Linear.comp_smul]
      exact congrArg (c • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨fun η θ e => h.1 (NatTrans.ext (funext fun _ => e)), fun t => ?_⟩
  obtain ⟨η, hη⟩ := h.2 { app := fun _ => t, naturality := fun _ _ _ => by simp }
  exact ⟨η, congrArg (fun m => NatTrans.app m ⟨⟨⟩⟩) hη⟩

/-- Every object `x` of `C` is the value at the generator of a 1-cell out of the unit category:
with the bijection on 2-cells, evaluation is an equivalence from the category of 1-cells `1 ⟶ C`
to `C`.  For `C = 1` the endofunctors of `vect_k` are `vect_k` again. -/
theorem DeligneSymMonBicat.exists_hom_unit_eval (x : C) :
    ∃ F : V.monoidal.tensorUnit.unit ⟶ C, Nonempty (F.functor.obj V.unitObj ≅ x) := by
  let P := V.box.isDeligneProduct V.monoidal.tensorUnit.unit C
  let T : V.monoidal.tensorUnit.unit.carrier ⥤ (V.monoidal.tensorObj _ C).carrier :=
    Prod.sectL V.monoidal.tensorUnit.unit.carrier x ⋙ V.box.box V.monoidal.tensorUnit.unit C
  have : T.Additive := ⟨fun {a b f g} => P.map_add_left f g (𝟙 x)⟩
  have : T.Linear k := ⟨fun {a b} f r => P.map_smul_left r f (𝟙 x)⟩
  exact ⟨{ functor := T ⋙ (V.monoidal.tensorUnit.lApp C).functor }, ⟨V.leftPure x⟩⟩

/-- Evaluation at the generator, from the category of 1-cells `1 ⟶ C` to `C`. -/
def DeligneSymMonBicat.evalUnit (C : FinSemisimpleLinCat.{w, v, u} k) :
    (V.monoidal.tensorUnit.unit ⟶ C) ⥤ C.carrier where
  obj F := F.functor.obj V.unitObj
  map η := NatTrans.app η V.unitObj
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The linear functors out of the unit category are the objects of the target: evaluation at the
generator is an equivalence of categories.  For `C = 1` this is `Fun(vect_k, vect_k) ≃ vect_k`. -/
theorem DeligneSymMonBicat.isEquivalence_evalUnit (C : FinSemisimpleLinCat.{w, v, u} k) :
    (V.evalUnit C).IsEquivalence where
  faithful := ⟨fun {F G _ _} h => (V.bijective_app_unitObj F G).1 h⟩
  full := ⟨fun {F G} t => (V.bijective_app_unitObj F G).2 t⟩
  essSurj := ⟨V.exists_hom_unit_eval⟩

/-- The scalars inject into the endomorphisms of the generator, so the field is no bigger than the
morphism spaces. -/
theorem DeligneSymMonBicat.small_scalars (V : DeligneSymMonBicat.{w, v, u} k) : Small.{v} k :=
  small_of_injective V.unitObj_scalar.1

/-- Non-example: over a field with no copy in `Type` the finite semisimple categories with
morphisms in `Type` contain no category of finite-dimensional vector spaces, so they have no
Deligne structure.  All these categories are zero, so without the scalar endomorphisms of the
generator the zero category would serve as unit. -/
theorem isEmpty_deligneSymMonBicat_bigField :
    IsEmpty (DeligneSymMonBicat.{1, 0, 0} (FractionRing (MvPolynomial Cardinal.{0} ℚ))) := by
  refine ⟨fun V => ?_⟩
  have := V.small_scalars
  exact not_small_cardinal.{0} <| small_of_injective
    (f := fun c : Cardinal.{0} => algebraMap (MvPolynomial Cardinal.{0} ℚ)
      (FractionRing (MvPolynomial Cardinal.{0} ℚ)) (MvPolynomial.X c))
    ((IsFractionRing.injective (MvPolynomial Cardinal.{0} ℚ) _).comp
      (MvPolynomial.X_injective (R := ℚ)))

/-- The generator of the unit category is not a zero object. -/
theorem DeligneSymMonBicat.not_isZero_unitObj : ¬ IsZero V.unitObj := fun h =>
  one_ne_zero (V.unitObj_scalar.1 (show (1 : k) • 𝟙 V.unitObj = (0 : k) • 𝟙 V.unitObj from
    h.eq_of_src _ _))

/-- The product is not the zero operation: in every Deligne structure some object of some
`C ⊠ D` is nonzero. -/
theorem DeligneSymMonBicat.exists_not_isZero_pure :
    ∃ (C D : FinSemisimpleLinCat.{w, v, u} k) (x : C) (y : D), ¬ IsZero (V.box.pure x y) :=
  ⟨_, _, V.unitObj, V.unitObj, fun h =>
    ((V.box.isZero_pure_iff _ _).1 h).elim V.not_isZero_unitObj V.not_isZero_unitObj⟩

/-- The same for fields in `Type 1` and morphisms in `Type`: also there no Deligne product sends
every pair of objects to zero. -/
theorem exists_not_isZero_pure_type_one :
    ∀ {k : Type 1} [Field k] (V : DeligneSymMonBicat.{1, 0, 0} k),
      ∃ (C D : FinSemisimpleLinCat.{1, 0, 0} k) (x : C) (y : D), ¬ IsZero (V.box.pure x y) :=
  fun V => V.exists_not_isZero_pure

/-- The endomorphisms of the generator of the unit category form a line. -/
theorem DeligneSymMonBicat.finrank_unitObj_end :
    Module.finrank k (V.unitObj ⟶ V.unitObj) = 1 := by
  have e : k ≃ₗ[k] (V.unitObj ⟶ V.unitObj) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 V.unitObj)) V.unitObj_scalar
  rw [← e.finrank_eq, Module.finrank_self]

/-- The number of copies of the generator in a chosen decomposition of an object of the unit
category as a finite direct sum of copies of the generator. -/
noncomputable def DeligneSymMonBicat.unitRank (z : V.monoidal.tensorUnit.unit) : ℕ :=
  (V.unitObj_generates z).choose

/-- The dimension of the space of morphisms from the generator of the unit category to an
object `z` is the number of copies of the generator in `z`: the unit category is the category
of finite-dimensional vector spaces, by `z ↦ Hom(1, z)`. -/
theorem DeligneSymMonBicat.finrank_unitObj_hom (z : V.monoidal.tensorUnit.unit) :
    Module.finrank k (V.unitObj ⟶ z) = V.unitRank z := by
  have hspec : ∃ b : Bicone fun _ : Fin (V.unitRank z) => V.unitObj,
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ z) := (V.unitObj_generates z).choose_spec
  obtain ⟨b, ⟨hb⟩, ⟨i⟩⟩ := hspec
  have e : (V.unitObj ⟶ z) ≃ₗ[k] (Fin (V.unitRank z) → (V.unitObj ⟶ V.unitObj)) :=
    { toFun := fun g j => g ≫ i.inv ≫ b.π j
      map_add' := fun g g' => funext fun j => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun a g => funext fun j => Linear.smul_comp _ _ _ _ _ _
      invFun := fun h => (∑ j, h j ≫ b.ι j) ≫ i.hom
      left_inv := fun g => by
        have h1 : ∀ j, (g ≫ i.inv ≫ b.π j) ≫ b.ι j = (g ≫ i.inv) ≫ b.π j ≫ b.ι j :=
          fun j => by simp only [Category.assoc]
        change (∑ j, (g ≫ i.inv ≫ b.π j) ≫ b.ι j) ≫ i.hom = g
        rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, IsBilimit.total hb,
          Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      right_inv := fun h => funext fun j => by
        have h2 : ∀ j', (h j' ≫ b.ι j') ≫ b.π j = if j' = j then h j' else 0 := fun j' => by
          rw [Category.assoc, b.ι_π]
          split_ifs with hj
          · subst hj
            simp
          · simp
        change ((∑ j', h j' ≫ b.ι j') ≫ i.hom) ≫ i.inv ≫ b.π j = h j
        rw [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.sum_comp,
          Finset.sum_congr rfl fun j' _ => h2 j', Finset.sum_ite_eq' Finset.univ j h,
          if_pos (Finset.mem_univ j)] }
  have : ∀ x y : V.monoidal.tensorUnit.unit.carrier, Module.Finite k (x ⟶ y) := fun x y =>
    Linear.HomFinite.finiteDimensional_hom x y
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, V.finrank_unitObj_end, smul_eq_mul, mul_one]

/-- The isomorphisms `l(1 ⊠ x) ≅ x` form a natural isomorphism from the functor
`x ↦ l(1 ⊠ x)` to the identity functor of `C`. -/
def DeligneSymMonBicat.leftPureIso (C : FinSemisimpleLinCat.{w, v, u} k) :
    Prod.sectR V.unitObj C ⋙ V.box.box V.monoidal.tensorUnit.unit C ⋙
      (V.monoidal.tensorUnit.lApp C).functor ≅ 𝟭 C :=
  NatIso.ofComponents (fun x => V.leftPure x) fun f => V.leftPure_natural f

/-- The isomorphisms `r(x ⊠ 1) ≅ x` form a natural isomorphism from the functor
`x ↦ r(x ⊠ 1)` to the identity functor of `C`. -/
def DeligneSymMonBicat.rightPureIso (C : FinSemisimpleLinCat.{w, v, u} k) :
    Prod.sectL C V.unitObj ⋙ V.box.box C V.monoidal.tensorUnit.unit ⋙
      (V.monoidal.tensorUnit.rApp C).functor ≅ 𝟭 C :=
  NatIso.ofComponents (fun x => V.rightPure x) fun f => V.rightPure_natural f

/-- The isomorphisms `a((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)` form a natural isomorphism between functors
on `(C × D) × E`. -/
def DeligneSymMonBicat.assocPureIso (C D E : FinSemisimpleLinCat.{w, v, u} k) :
    ((V.box.box C D).prod (𝟭 E) ⋙ V.box.box _ E) ⋙ (V.monoidal.assocApp C D E).functor ≅
      prod.associator C D E ⋙ (𝟭 C).prod (V.box.box D E) ⋙ V.box.box C _ :=
  NatIso.ofComponents (fun p => V.assocPure p.1.1 p.1.2 p.2) fun f =>
    V.assocPure_natural f.1.1 f.1.2 f.2

/-- The component at `x` of the natural isomorphism of the left unitor is `l(1 ⊠ x) ≅ x`. -/
theorem DeligneSymMonBicat.leftPureIso_hom_app (x : C) :
    (V.leftPureIso C).hom.app x = (V.leftPure x).hom :=
  rfl

/-- The component at `x` of the natural isomorphism of the right unitor is `r(x ⊠ 1) ≅ x`. -/
theorem DeligneSymMonBicat.rightPureIso_hom_app (x : C) :
    (V.rightPureIso C).hom.app x = (V.rightPure x).hom :=
  rfl

/-- The isomorphisms `b(x ⊠ y) ≅ y ⊠ x` are the components of a natural isomorphism between
functors on `C × D`, from `box` followed by the braiding to the exchange of the variables
followed by `box`. -/
theorem DeligneSymMonBicat.braidPure_natIso_app (x : C) (y : D) :
    (NatIso.ofComponents (fun p : C × D => V.braidPure p.1 p.2)
        (fun f => V.braidPure_natural f.1 f.2) :
      V.box.box C D ⋙ (V.symmetric.braiding.bApp C D).functor ≅
        Prod.swap C D ⋙ V.box.box D C).hom.app (x, y) = (V.braidPure x y).hom :=
  rfl

/-- The component at `((x, y), z)` of the natural isomorphism of the associator is
`a((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)`. -/
theorem DeligneSymMonBicat.assocPureIso_hom_app (x : C) (y : D) (z : E) :
    (V.assocPureIso C D E).hom.app ((x, y), z) = (V.assocPure x y z).hom :=
  rfl

/-- The left unitor is faithful on the pure tensors `1 ⊠ x`. -/
theorem DeligneSymMonBicat.lApp_map_pureHom_eq_zero_iff {x x' : C} (f : x ⟶ x') :
    (V.monoidal.tensorUnit.lApp C).functor.map (V.box.pureHom (𝟙 V.unitObj) f) = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have h1 : (V.leftPure x).hom ≫ f = 0 := by
      rw [← V.leftPure_natural f, h0, zero_comp]
    exact (cancel_epi (V.leftPure x).hom).1 (h1.trans comp_zero.symm)
  · rintro rfl
    have h0 : V.box.pureHom (𝟙 V.unitObj) (0 : x ⟶ x') = 0 :=
      ((V.box.isDeligneProduct _ C).map_eq_zero_iff _ _).2 (Or.inr rfl)
    rw [h0, Functor.map_zero]

/-- The braiding is determined by the Deligne product: a 1-cell `T : C ⊗ D ⟶ D ⊗ C` with
`T (x ⊠ y) ≅ y ⊠ x` naturally in `x` and `y` is isomorphic to the braiding. -/
theorem DeligneSymMonBicat.nonempty_iso_bApp
    (T : V.monoidal.tensorObj C D ⟶ V.monoidal.tensorObj D C)
    (i : V.box.box C D ⋙ T.functor ≅ Prod.swap C D ⋙ V.box.box D C) :
    Nonempty (T ≅ V.symmetric.braiding.bApp C D) :=
  V.box.nonempty_iso_of_box_iso (i ≪≫ (NatIso.ofComponents
    (fun p : C × D => V.braidPure p.1 p.2) (fun f => V.braidPure_natural f.1 f.2) :
      V.box.box C D ⋙ (V.symmetric.braiding.bApp C D).functor ≅
        Prod.swap C D ⋙ V.box.box D C).symm)

/-- The associator is determined by the Deligne product: a 1-cell `T : (C ⊗ D) ⊗ E ⟶ C ⊗ (D ⊗ E)`
with `T ((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)` naturally is isomorphic to the associator. -/
theorem DeligneSymMonBicat.nonempty_iso_assocApp
    (T : V.monoidal.tensorObj (V.monoidal.tensorObj C D) E ⟶
      V.monoidal.tensorObj C (V.monoidal.tensorObj D E))
    (i : ((V.box.box C D).prod (𝟭 E) ⋙ V.box.box _ E) ⋙ T.functor ≅
      prod.associator C D E ⋙ (𝟭 C).prod (V.box.box D E) ⋙ V.box.box C _) :
    Nonempty (T ≅ V.monoidal.assocApp C D E) :=
  (V.box.triple_determines _ _).2 (i ≪≫ (V.assocPureIso C D E).symm)

/-- A 1-cell that agrees with an equivalence `L` on a section of `L` is isomorphic to `L`. -/
theorem nonempty_iso_of_section {L T : C ⟶ D} {L' : D ⟶ C} (η : 𝟙 C ≅ L ≫ L')
    (P : D.carrier ⥤ C.carrier) (j : P ⋙ L.functor ≅ 𝟭 D.carrier)
    (i : P ⋙ T.functor ≅ 𝟭 D.carrier) : Nonempty (T ≅ L) := by
  let η' : 𝟭 C.carrier ≅ L.functor ⋙ L'.functor := ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩
  exact ⟨Hom.isoMk (Functor.isoWhiskerRight η' T.functor ≪≫ Functor.isoWhiskerLeft L.functor
    (Functor.isoWhiskerRight ((Functor.isoWhiskerRight j L'.functor).symm ≪≫
      Functor.isoWhiskerLeft P η'.symm) T.functor ≪≫ i))⟩

/-- The left unitor is determined by the Deligne product: a 1-cell `T : 1 ⊗ C ⟶ C` with
`T (1 ⊠ x) ≅ x` naturally is isomorphic to it. -/
theorem DeligneSymMonBicat.nonempty_iso_lApp
    (T : V.monoidal.tensorObj V.monoidal.tensorUnit.unit C ⟶ C)
    (i : Prod.sectR V.unitObj C ⋙ V.box.box V.monoidal.tensorUnit.unit C ⋙ T.functor ≅ 𝟭 C) :
    Nonempty (T ≅ V.monoidal.tensorUnit.lApp C) :=
  let l := V.monoidal.tensorUnit.leftUnitor
  nonempty_iso_of_section (L' := l.inv.app C) ⟨l.unit.hom.as.app C, l.unit.inv.as.app C,
    congrArg (fun m => m.as.app C) l.unit.hom_inv_id,
    congrArg (fun m => m.as.app C) l.unit.inv_hom_id⟩
    (Prod.sectR V.unitObj C ⋙ V.box.box V.monoidal.tensorUnit.unit C) (V.leftPureIso C) i

/-- The right unitor is determined by the Deligne product: a 1-cell `T : C ⊗ 1 ⟶ C` with
`T (x ⊠ 1) ≅ x` naturally is isomorphic to it. -/
theorem DeligneSymMonBicat.nonempty_iso_rApp
    (T : V.monoidal.tensorObj C V.monoidal.tensorUnit.unit ⟶ C)
    (i : Prod.sectL C V.unitObj ⋙ V.box.box C V.monoidal.tensorUnit.unit ⋙ T.functor ≅ 𝟭 C) :
    Nonempty (T ≅ V.monoidal.tensorUnit.rApp C) :=
  let r := V.monoidal.tensorUnit.rightUnitor
  nonempty_iso_of_section (L' := r.inv.app C) ⟨r.unit.hom.as.app C, r.unit.inv.as.app C,
    congrArg (fun m => m.as.app C) r.unit.hom_inv_id,
    congrArg (fun m => m.as.app C) r.unit.inv_hom_id⟩
    (Prod.sectL C V.unitObj ⋙ V.box.box C V.monoidal.tensorUnit.unit) (V.rightPureIso C) i

/-- The syllepsis is determined by the Deligne product: it is the only 2-cell from the
braiding to the inverse braiding whose components at pure tensors are the composites of
`b(x ⊠ y) ≅ y ⊠ x` and of the inverse of `b⁻¹(x ⊠ y) ≅ y ⊠ x`. -/
theorem DeligneSymMonBicat.syllepsis_unique (A A' : FinSemisimpleLinCat.{w, v, u} k)
    (t : V.symmetric.braiding.bApp A A' ⟶ V.symmetric.braiding.bInvApp A' A)
    (h : ∀ (x : A) (y : A'), NatTrans.app t (V.box.pure x y) ≫
        (V.box.braidInvPure V.symmetric.braiding (V.braidPure y x)).hom = (V.braidPure x y).hom) :
    t = (V.symmetric.syllepsis.app A A').hom :=
  V.box.hom₂_ext_pure fun x y =>
    (cancel_mono (V.box.braidInvPure V.symmetric.braiding (V.braidPure y x)).hom).1
      ((h x y).trans (V.syllepsis_pure x y).symm)

/-- As in a monoidal category, the left unitor is determined by the associator and the right
unitor: two Deligne structures with the same monoidal structure and pure tensors, the same
`a((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)` and the same `r(x ⊠ 1) ≅ x` have the same `l(1 ⊠ x) ≅ x`. -/
theorem DeligneSymMonBicat.leftPure_unique {V V' : DeligneSymMonBicat.{w, v, u} k}
    (hm : V'.monoidal = V.monoidal) (hb : HEq V'.box V.box) (hu : HEq V'.unitObj V.unitObj)
    (ha : HEq (@V'.assocPure) (@V.assocPure)) (hr : HEq (@V'.rightPure) (@V.rightPure)) :
    HEq (@V'.leftPure) (@V.leftPure) := by
  obtain ⟨_, _, box, one, hs, _, aP, _, _, lP, _, _, rP, _, _, _, _, _, _, _, mU, _⟩ := V
  obtain ⟨_, _, box', one', hs', _, aP', _, _, lP', _, _, rP', _, _, _, _, _, _, _, mU', _⟩ := V'
  dsimp only at hm hb hu ha hr ⊢
  subst hm
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hr
  refine heq_of_eq (funext fun C => funext fun y => Iso.ext ?_)
  have h := (mU one' y).symm.trans (mU' one' y)
  rw [← Category.assoc, ← Category.assoc] at h
  have h1 : box'.pureHom (𝟙 one') (lP y).hom = box'.pureHom (𝟙 one') (lP' y).hom :=
    (cancel_epi _).1 h
  have h2 := box'.pureHom_additive_right (𝟙 one') ((lP' y).hom - (lP y).hom) (lP y).hom
  rw [sub_add_cancel, ← h1, eq_comm, add_eq_right] at h2
  obtain h0 | h0 := (box'.pureHom_eq_zero_iff _ _).1 h2
  · exact absurd (hs'.1 (show (1 : k) • 𝟙 one' = (0 : k) • 𝟙 one' by
      rw [h0, smul_zero, smul_zero])) one_ne_zero
  · exact sub_eq_zero.1 h0

/-- The multiples of the generator determine the cells out of the unit category. -/
theorem DeligneSymMonBicat.isLinearDense_unitObj :
    TensorCat.IsLinearDense k (Functor.fromPUnit.{v} V.unitObj) := by
  intro E _ _ _ F G _ _ _ _
  refine TensorCat.bijective_whiskerLeft_of_retract _ F G (fun Z => ?_) fun τ a b φ => ?_
  · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := V.unitObj_generates Z
    refine ⟨n, fun _ => ⟨⟨⟩⟩, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
    have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h
  · obtain ⟨⟨⟩⟩ := a
    obtain ⟨⟨⟩⟩ := b
    obtain ⟨c, rfl⟩ := V.unitObj_scalar.2 φ
    simp only [Functor.fromPUnit, Functor.const_obj_obj, F.map_smul, G.map_smul,
      F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The naturality cell of the associator at three 1-cells is the only 2-cell that at pure tensors
is compatible with `a((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)`. -/
theorem DeligneSymMonBicat.assocNat_unique {E' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C')
    (G : D ⟶ D') (K : E ⟶ E')
    (t : V.monoidal.tensorHom (V.monoidal.tensorHom F G) K ≫ V.monoidal.assocApp C' D' E' ⟶
      V.monoidal.assocApp C D E ≫ V.monoidal.tensorHom F (V.monoidal.tensorHom G K))
    (h : ∀ (x : C) (y : D) (z : E),
      NatTrans.app t (V.box.pure (V.box.pure x y) z) ≫
          (V.monoidal.tensorHom F (V.monoidal.tensorHom G K)).functor.map (V.assocPure x y z).hom ≫
          (V.box.mapPure F (V.monoidal.tensorHom G K) x (V.box.pure y z)).hom ≫
          V.box.pureHom (𝟙 (F.functor.obj x)) (V.box.mapPure G K y z).hom =
        (V.monoidal.assocApp C' D' E').functor.map
            ((V.box.mapPure (V.monoidal.tensorHom F G) K (V.box.pure x y) z).hom ≫
              V.box.pureHom (V.box.mapPure F G x y).hom (𝟙 (K.functor.obj z))) ≫
          (V.assocPure (F.functor.obj x) (G.functor.obj y) (K.functor.obj z)).hom) :
    t = (V.monoidal.assocNat F G K).hom :=
  (V.box.isLinearDense_prod (V.box.isLinearDense_prod .id .id) .id).ext fun i =>
    (cancel_mono ((V.monoidal.tensorHom F (V.monoidal.tensorHom G K)).functor.mapIso
        (V.assocPure i.1.1 i.1.2 i.2) ≪≫ V.box.mapPure F _ i.1.1 _ ≪≫
          V.box.pureIso (.refl _) (V.box.mapPure G K i.1.2 i.2)).hom).1
      ((h i.1.1 i.1.2 i.2).trans (V.assocPure_map F G K i.1.1 i.1.2 i.2).symm)

/-- The naturality cell of the left unitor is the only 2-cell that is compatible with
`l(1 ⊠ x) ≅ x`. -/
theorem DeligneSymMonBicat.lNat_unique (F : C ⟶ C')
    (t : V.monoidal.tensorHom (𝟙 V.monoidal.tensorUnit.unit) F ≫ V.monoidal.tensorUnit.lApp C' ⟶
      V.monoidal.tensorUnit.lApp C ≫ F)
    (h : ∀ x : C, NatTrans.app t (V.box.pure V.unitObj x) ≫ F.functor.map (V.leftPure x).hom =
      (V.monoidal.tensorUnit.lApp C').functor.map
          (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) F V.unitObj x).hom ≫
        (V.leftPure (F.functor.obj x)).hom) :
    t = (V.monoidal.tensorUnit.lNat F).hom :=
  (V.box.isLinearDense_prod V.isLinearDense_unitObj .id).ext fun i =>
    (cancel_mono _).1 ((h i.2).trans (V.leftPure_map F i.2).symm)

/-- The naturality cell of the right unitor is the only 2-cell that is compatible with
`r(x ⊠ 1) ≅ x`. -/
theorem DeligneSymMonBicat.rNat_unique (F : C ⟶ C')
    (t : V.monoidal.tensorHom F (𝟙 V.monoidal.tensorUnit.unit) ≫ V.monoidal.tensorUnit.rApp C' ⟶
      V.monoidal.tensorUnit.rApp C ≫ F)
    (h : ∀ x : C, NatTrans.app t (V.box.pure x V.unitObj) ≫ F.functor.map (V.rightPure x).hom =
      (V.monoidal.tensorUnit.rApp C').functor.map
          (V.box.mapPure F (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj).hom ≫
        (V.rightPure (F.functor.obj x)).hom) :
    t = (V.monoidal.tensorUnit.rNat F).hom :=
  (V.box.isLinearDense_prod .id V.isLinearDense_unitObj).ext fun i =>
    (cancel_mono _).1 ((h i.1).trans (V.rightPure_map F i.1).symm)

/-- The naturality cell of the braiding is the only 2-cell that at pure tensors is compatible with
`b(x ⊠ y) ≅ y ⊠ x`. -/
theorem DeligneSymMonBicat.bNat_unique (F : C ⟶ C') (G : D ⟶ D')
    (t : V.monoidal.tensorHom F G ≫ V.symmetric.braiding.bApp C' D' ⟶
      V.symmetric.braiding.bApp C D ≫ V.monoidal.tensorHom G F)
    (h : ∀ (x : C) (y : D),
      NatTrans.app t (V.box.pure x y) ≫
          (V.monoidal.tensorHom G F).functor.map (V.braidPure x y).hom ≫
            (V.box.mapPure G F y x).hom =
        (V.symmetric.braiding.bApp C' D').functor.map (V.box.mapPure F G x y).hom ≫
          (V.braidPure (F.functor.obj x) (G.functor.obj y)).hom) :
    t = (V.symmetric.braiding.bNat F G).hom :=
  V.box.hom₂_ext_pure fun x y => (cancel_mono _).1 ((h x y).trans (V.braidPure_map F G x y).symm)

/-- The pentagonator is determined by the Deligne product: it is the only 2-cell whose components at
the objects `((x ⊠ y) ⊠ z) ⊠ t` are composites of the identifications of pure tensors.  So it cannot
be multiplied by a scalar. -/
theorem DeligneSymMonBicat.pentagonator_unique (A A' C D : FinSemisimpleLinCat.{w, v, u} k)
    (p : V.monoidal.tensorHom (V.monoidal.assocApp A A' C) (𝟙 D) ≫
        V.monoidal.assocApp A (V.monoidal.tensorObj A' C) D ≫
          V.monoidal.tensorHom (𝟙 A) (V.monoidal.assocApp A' C D) ⟶
      V.monoidal.assocApp (V.monoidal.tensorObj A A') C D ≫
        V.monoidal.assocApp A A' (V.monoidal.tensorObj C D))
    (h : ∀ (x : A) (y : A') (z : C) (t : D),
      NatTrans.app p (V.box.pure (V.box.pure (V.box.pure x y) z) t) ≫
          (V.monoidal.assocApp A A' (V.monoidal.tensorObj C D)).functor.map
            (V.assocPure (V.box.pure x y) z t).hom ≫ (V.assocPure x y (V.box.pure z t)).hom =
        (V.monoidal.tensorHom (𝟙 A) (V.monoidal.assocApp A' C D)).functor.map
            ((V.monoidal.assocApp A (V.monoidal.tensorObj A' C) D).functor.map
                ((V.box.mapPure (V.monoidal.assocApp A A' C) (𝟙 D)
                    (V.box.pure (V.box.pure x y) z) t).hom ≫
                  V.box.pureHom (V.assocPure x y z).hom (𝟙 t)) ≫
              (V.assocPure x (V.box.pure y z) t).hom) ≫
          (V.box.mapPure (𝟙 A) (V.monoidal.assocApp A' C D) x
              (V.box.pure (V.box.pure y z) t)).hom ≫ V.box.pureHom (𝟙 x) (V.assocPure y z t).hom) :
    p = (V.monoidal.pentagonator.app A A' C D).hom :=
  (V.box.isLinearDense_prod (V.box.isLinearDense_prod (V.box.isLinearDense_prod .id .id) .id)
    .id).ext fun i => (cancel_mono _).1
      ((h i.1.1.1 i.1.1.2 i.1.2 i.2).trans (V.pentagonator_pure i.1.1.1 i.1.1.2 i.1.2 i.2).symm)

/-- The 2-unitor `λ` is the only 2-cell whose components at the objects `(1 ⊠ x) ⊠ y` are composites
of the identifications of pure tensors. -/
theorem DeligneSymMonBicat.lambda_unique (A A' : FinSemisimpleLinCat.{w, v, u} k)
    (t : V.monoidal.assocApp V.monoidal.tensorUnit.unit A A' ≫
        V.monoidal.tensorUnit.lApp (V.monoidal.tensorObj A A') ⟶
      V.monoidal.tensorHom (V.monoidal.tensorUnit.lApp A) (𝟙 A'))
    (h : ∀ (x : A) (y : A'),
      NatTrans.app t (V.box.pure (V.box.pure V.unitObj x) y) ≫
          (V.box.mapPure (V.monoidal.tensorUnit.lApp A) (𝟙 A') (V.box.pure V.unitObj x) y).hom ≫
          V.box.pureHom (V.leftPure x).hom (𝟙 y) =
        (V.monoidal.tensorUnit.lApp (V.monoidal.tensorObj A A')).functor.map
            (V.assocPure V.unitObj x y).hom ≫ (V.leftPure (V.box.pure x y)).hom) :
    t = (V.monoidal.twoUnitors.lambda A A').inv :=
  (V.box.isLinearDense_prod (V.box.isLinearDense_prod V.isLinearDense_unitObj .id) .id).ext
    fun i => (cancel_mono (V.box.mapPure _ (𝟙 A') _ i.2 ≪≫
        V.box.pureIso (V.leftPure i.1.2) (.refl i.2)).hom).1
      ((h i.1.2 i.2).trans (V.leftUnitor_pure i.1.2 i.2).symm)

/-- The 2-unitor `μ` is the only 2-cell whose components at the objects `(x ⊠ 1) ⊠ y` are composites
of the identifications of pure tensors. -/
theorem DeligneSymMonBicat.mu_unique (A A' : FinSemisimpleLinCat.{w, v, u} k)
    (t : V.monoidal.assocApp A V.monoidal.tensorUnit.unit A' ≫
        V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.lApp A') ⟶
      V.monoidal.tensorHom (V.monoidal.tensorUnit.rApp A) (𝟙 A'))
    (h : ∀ (x : A) (y : A'),
      NatTrans.app t (V.box.pure (V.box.pure x V.unitObj) y) ≫
          (V.box.mapPure (V.monoidal.tensorUnit.rApp A) (𝟙 A') (V.box.pure x V.unitObj) y).hom ≫
          V.box.pureHom (V.rightPure x).hom (𝟙 y) =
        (V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.lApp A')).functor.map
            (V.assocPure x V.unitObj y).hom ≫
          (V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.lApp A') x (V.box.pure V.unitObj y)).hom ≫
          V.box.pureHom (𝟙 x) (V.leftPure y).hom) :
    t = (V.monoidal.twoUnitors.mu A A').inv :=
  (V.box.isLinearDense_prod (V.box.isLinearDense_prod .id V.isLinearDense_unitObj) .id).ext
    fun i => (cancel_mono (V.box.mapPure _ (𝟙 A') _ i.2 ≪≫
        V.box.pureIso (V.rightPure i.1.1) (.refl i.2)).hom).1
      ((h i.1.1 i.2).trans (V.middleUnitor_pure i.1.1 i.2).symm)

/-- The 2-unitor `ρ` is the only 2-cell whose components at the objects `(x ⊠ y) ⊠ 1` are composites
of the identifications of pure tensors. -/
theorem DeligneSymMonBicat.rho_unique (A A' : FinSemisimpleLinCat.{w, v, u} k)
    (t : V.monoidal.assocApp A A' V.monoidal.tensorUnit.unit ≫
        V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.rApp A') ⟶
      V.monoidal.tensorUnit.rApp (V.monoidal.tensorObj A A'))
    (h : ∀ (x : A) (y : A'),
      NatTrans.app t (V.box.pure (V.box.pure x y) V.unitObj) ≫
          (V.rightPure (V.box.pure x y)).hom =
        (V.monoidal.tensorHom (𝟙 A) (V.monoidal.tensorUnit.rApp A')).functor.map
            (V.assocPure x y V.unitObj).hom ≫
          (V.box.mapPure (𝟙 A) (V.monoidal.tensorUnit.rApp A') x (V.box.pure y V.unitObj)).hom ≫
          V.box.pureHom (𝟙 x) (V.rightPure y).hom) :
    t = (V.monoidal.twoUnitors.rho A A').inv :=
  (V.box.isLinearDense_prod (V.box.isLinearDense_prod .id .id) V.isLinearDense_unitObj).ext
    fun i => (cancel_mono _).1 ((h i.1.1 i.1.2).trans (V.rightUnitor_pure i.1.1 i.1.2).symm)

/-- The hexagonator `R` is the only 2-cell whose components at the objects `(x ⊠ y) ⊠ z` are
composites of the identifications of pure tensors. -/
theorem DeligneSymMonBicat.hexR_unique (A A' C : FinSemisimpleLinCat.{w, v, u} k)
    (t : V.monoidal.assocApp A A' C ≫ V.symmetric.braiding.bApp A (V.monoidal.tensorObj A' C) ≫
        V.monoidal.assocApp A' C A ⟶
      V.monoidal.tensorHom (V.symmetric.braiding.bApp A A') (𝟙 C) ≫
        V.monoidal.assocApp A' A C ≫ V.monoidal.tensorHom (𝟙 A') (V.symmetric.braiding.bApp A C))
    (h : ∀ (x : A) (y : A') (z : C),
      NatTrans.app t (V.box.pure (V.box.pure x y) z) ≫
          (V.monoidal.tensorHom (𝟙 A') (V.symmetric.braiding.bApp A C)).functor.map
            ((V.monoidal.assocApp A' A C).functor.map
                ((V.box.mapPure (V.symmetric.braiding.bApp A A') (𝟙 C) (V.box.pure x y) z).hom ≫
                  V.box.pureHom (V.braidPure x y).hom (𝟙 z)) ≫
              (V.assocPure y x z).hom) ≫
          (V.box.mapPure (𝟙 A') (V.symmetric.braiding.bApp A C) y (V.box.pure x z)).hom ≫
          V.box.pureHom (𝟙 y) (V.braidPure x z).hom =
        (V.monoidal.assocApp A' C A).functor.map
            ((V.symmetric.braiding.bApp A (V.monoidal.tensorObj A' C)).functor.map
                (V.assocPure x y z).hom ≫
              (V.braidPure x (V.box.pure y z)).hom) ≫
          (V.assocPure y z x).hom) :
    t = (V.symmetric.hexagonators.hexR A A' C).hom := by
  refine (V.box.isLinearDense_prod (V.box.isLinearDense_prod .id .id) .id).ext fun i => ?_
  exact (cancel_mono ((V.monoidal.tensorHom (𝟙 A') (V.symmetric.braiding.bApp A C)).functor.mapIso
      ((V.monoidal.assocApp A' A C).functor.mapIso (V.box.mapPure _ (𝟙 C) _ i.2 ≪≫
        V.box.pureIso (V.braidPure i.1.1 i.1.2) (.refl i.2)) ≪≫ V.assocPure i.1.2 i.1.1 i.2) ≪≫
      V.box.mapPure (𝟙 A') _ i.1.2 _ ≪≫ V.box.pureIso (.refl i.1.2) (V.braidPure i.1.1 i.2)).hom).1
    ((h i.1.1 i.1.2 i.2).trans (V.hexR_pure i.1.1 i.1.2 i.2).symm)

/-- The hexagonator `S` is the only 2-cell whose components at the objects `x ⊠ (y ⊠ z)` are
composites of the identifications of pure tensors. -/
theorem DeligneSymMonBicat.hexS_unique (A A' C : FinSemisimpleLinCat.{w, v, u} k)
    (t : V.monoidal.assocInvApp A A' C ≫ V.symmetric.braiding.bApp (V.monoidal.tensorObj A A') C ≫
        V.monoidal.assocInvApp C A A' ⟶
      V.monoidal.tensorHom (𝟙 A) (V.symmetric.braiding.bApp A' C) ≫
        V.monoidal.assocInvApp A C A' ≫ V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 A'))
    (h : ∀ (x : A) (y : A') (z : C),
      NatTrans.app t (V.box.pure x (V.box.pure y z)) ≫
          (V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 A')).functor.map
            ((V.monoidal.assocInvApp A C A').functor.map
                ((V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp A' C) x (V.box.pure y z)).hom ≫
                  V.box.pureHom (𝟙 x) (V.braidPure y z).hom) ≫
              (V.box.assocInvPure (V.assocPure x z y)).hom) ≫
          (V.box.mapPure (V.symmetric.braiding.bApp A C) (𝟙 A') (V.box.pure x z) y).hom ≫
          V.box.pureHom (V.braidPure x z).hom (𝟙 y) =
        (V.monoidal.assocInvApp C A A').functor.map
            ((V.symmetric.braiding.bApp (V.monoidal.tensorObj A A') C).functor.map
                (V.box.assocInvPure (V.assocPure x y z)).hom ≫
              (V.braidPure (V.box.pure x y) z).hom) ≫
          (V.box.assocInvPure (V.assocPure z x y)).hom) :
    t = (V.symmetric.hexagonators.hexS A A' C).hom := by
  refine (V.box.isLinearDense_prod .id (V.box.isLinearDense_prod .id .id)).ext fun i => ?_
  exact (cancel_mono ((V.monoidal.tensorHom (V.symmetric.braiding.bApp A C) (𝟙 A')).functor.mapIso
      ((V.monoidal.assocInvApp A C A').functor.mapIso (V.box.mapPure (𝟙 A) _ i.1 _ ≪≫
        V.box.pureIso (.refl i.1) (V.braidPure i.2.1 i.2.2)) ≪≫
          V.box.assocInvPure (V.assocPure i.1 i.2.2 i.2.1)) ≪≫
      V.box.mapPure _ (𝟙 A') _ i.2.1 ≪≫ V.box.pureIso (V.braidPure i.1 i.2.2) (.refl i.2.1)).hom).1
    ((h i.1 i.2.1 i.2.2).trans (V.hexS_pure i.1 i.2.1 i.2.2).symm)

/-- In the symmetric monoidal bicategory of `V` exchanging the factors twice is isomorphic to
the identity. -/
theorem DeligneSymMonBicat.toSymMonBicat_braiding_twice (C D : V.toSymMonBicat.carrier) :
    Nonempty (V.toSymMonBicat.symmetric.braiding.bApp C D ≫
        V.toSymMonBicat.symmetric.braiding.bApp D C ≅
      𝟙 (V.toSymMonBicat.monoidal.tensorObj C D)) :=
  ⟨V.toSymMonBicat.symmetric.syllepsis.fullTwistIso C D⟩

/-- The braiding of the symmetric monoidal bicategory of `V` is the exchange of factors: it is
the only 1-cell, up to isomorphism, with `T (x ⊠ y) ≅ y ⊠ x` naturally. -/
theorem DeligneSymMonBicat.toSymMonBicat_braiding_unique
    (T : V.monoidal.tensorObj C D ⟶ V.monoidal.tensorObj D C)
    (i : V.box.box C D ⋙ T.functor ≅ Prod.swap C D ⋙ V.box.box D C) :
    Nonempty (T ≅ (id (V.toSymMonBicat.symmetric.braiding.bApp C D) :
      V.monoidal.tensorObj C D ⟶ V.monoidal.tensorObj D C)) := by
  obtain ⟨e⟩ := V.box.nonempty_iso_of_box_iso (i ≪≫ (NatIso.ofComponents
    (fun p : C × D => V.braidPure p.1 p.2) (fun f => V.braidPure_natural f.1 f.2) :
      V.box.box C D ⋙ (V.symmetric.braiding.bApp C D).functor ≅
        Prod.swap C D ⋙ V.box.box D C).symm)
  exact ⟨e⟩

/-- The unit object of the symmetric monoidal bicategory of `V` is `vect_k`: it has an object
whose endomorphisms form a line and of which every object is a finite direct sum. -/
theorem DeligneSymMonBicat.toSymMonBicat_unit_vect :
    ∃ u : (id V.toSymMonBicat.monoidal.tensorUnit.unit : FinSemisimpleLinCat.{w, v, u} k),
      Module.finrank k (u ⟶ u) = 1 ∧
        ∀ z, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => u),
          Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ z) :=
  ⟨V.unitObj, V.finrank_unitObj_end, V.unitObj_generates⟩

/-- The unit satisfies the four equations of a monoidal bicategory, one for each place of the unit
among four objects.  Those for the first and for the last place are no fields of the structure:
they follow from the other two and the equation of the associahedron. -/
theorem DeligneSymMonBicat.unitPrisms :
    V.monoidal.twoUnitors.UnitPrism₁ V.monoidal.pentagonator ∧
      V.monoidal.twoUnitors.UnitPrism₂ V.monoidal.pentagonator ∧
      V.monoidal.twoUnitors.UnitPrism₃ V.monoidal.pentagonator ∧
      V.monoidal.twoUnitors.UnitPrism₄ V.monoidal.pentagonator :=
  ⟨(Checks.MonoidalBicategory.monoidalUnit V.monoidal).unitPrism₁, V.monoidal.unitPrism₂,
    V.monoidal.unitPrism₃, (Checks.MonoidalBicategory.monoidalUnit V.monoidal).unitPrism₄⟩

/-- The braiding does not fix `x ⊠ y` when there are no morphisms from `x` to `y`, and `x`, `y`
are not zero. -/
theorem DeligneSymMonBicat.bApp_not_iso {x y : C} (hx : ¬ IsZero x) (hy : ¬ IsZero y)
    (hxy : ∀ f : x ⟶ y, f = 0) :
    IsEmpty ((V.symmetric.braiding.bApp C C).functor.obj (V.box.pure x y) ≅ V.box.pure x y) := by
  refine ⟨fun e => ?_⟩
  let g : V.box.pure x y ≅ V.box.pure y x := e.symm ≪≫ V.braidPure x y
  have h := DeligneBox.homEquiv V.box x y y x
  obtain ⟨t, ht⟩ := h.surjective g.hom
  have h0 : ∀ t, h t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [hxy a, TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  have hz : IsZero (V.box.pure x y) := by
    rw [IsZero.iff_id_eq_zero, ← g.hom_inv_id, ← ht, h0, zero_comp]
  exact ((V.box.isZero_pure_iff x y).1 hz).elim hx hy

section
/-- Projection to the first factor as a tensor homomorphism. -/
def fstTensor (M : Type u) [Bicategory.{w, v} M] : M × M ⥤ᵖ M :=
  (Bicategory.Prod.fst M M).toPseudofunctor

/-- Both bracketings of the projection are the projection. -/
theorem fst_leftAssoc_eq_rightAssoc (M : Type u) [Bicategory.{w, v} M] :
    tensorLeftAssoc (fstTensor M) = tensorRightAssoc (fstTensor M) := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; funext; ext; simp [tensorLeftAssoc, tensorRightAssoc, fstTensor,
      Pseudofunctor.prod, Prod.reassoc, Pseudofunctor.comp, Pseudofunctor.id,
      StrictPseudofunctor.mk', Bicategory.Prod.fst, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.prod, Iso.trans, Iso.refl]
     exact congrArg (_ ≫ ·) (Category.id_comp _).symm)

/-- The projection with the identity as associator. -/
noncomputable def fstAssociator (M : Type u) [Bicategory.{w, v} M] : TensorAssociator M where
  tensor := fstTensor M
  associator := fst_leftAssoc_eq_rightAssoc M ▸ Bicategory.Equivalence.id _

end

/-- Non-example: the projection to the first factor is no Deligne product, as the product of a
category with the zero category would have to be zero. -/
theorem isEmpty_deligneBox_fstAssociator (k : Type w) [Field k] :
    IsEmpty (DeligneBox (fstAssociator (FinSemisimpleLinCat.{w, w, u} k))) := by
  refine ⟨fun B => ?_⟩
  obtain ⟨n, X, Y, into, back, hsum⟩ :=
    (B.isDeligneProduct (Deligne.unitCat.{w, u} k) (zeroCategory.{w, w, u} k)).exists_retract
      (Deligne.one.{w, u} k)
  have hz : ∀ i, IsZero (B.pure (X i) (Y i)) := fun i =>
    (B.isZero_pure_iff _ _).2 (Or.inr (TensorCat.ZeroCat.isZero _))
  have key : ∀ {E : FinSemisimpleLinCat.{w, w, u} k} {Z : E.carrier} {W : Fin n → E.carrier}
      (p : ∀ i, Z ⟶ W i) (q : ∀ i, W i ⟶ Z), (∀ i, IsZero (W i)) → ∑ i, p i ≫ q i = 𝟙 Z →
      (0 : k) • 𝟙 Z = (1 : k) • 𝟙 Z := fun p q hW h => by
    rw [zero_smul, one_smul, ← h]
    exact (Finset.sum_eq_zero fun i _ => by rw [(hW i).eq_of_tgt (p i) 0, zero_comp]).symm
  have h0 := key into back hz hsum
  exact zero_ne_one ((Deligne.smul_id_one_bijective k).1 h0)

section Algebras

open Morita Morita.FinAlg

variable {K : Type u} [Field K] {S : TensorAssociator (FinSemisimpleLinCat.{u, u, u + 1} K)}

/-- The symmetric monoidal bicategory of `V` is that of semisimple algebras: every object is the
category of finite-dimensional right modules over a finite-dimensional semisimple algebra; every
1-cell between two of these is the tensor product `N ↦ N ⊗_A M` with a finite-dimensional bimodule;
and the 2-cells between two tensor products are the maps of bimodules, each of them once. -/
theorem DeligneSymMonBicat.toSymMonBicat_algebras (V : DeligneSymMonBicat.{u, u, u + 1} K) :
    (∀ C : V.toSymMonBicat.carrier, ∃ (A : FinAlg K) (_ : IsSemisimpleRing A.toAlg2.carrier)
      (F : (id C : FinSemisimpleLinCat.{u, u, u + 1} K) ⟶ modules A), F.functor.IsEquivalence) ∧
    ∀ (A B : FinAlg K) [IsSemisimpleRing A.toAlg2.carrier] [IsSemisimpleRing B.toAlg2.carrier],
      (∀ F : modules A ⟶ modules B, ∃ M : A ⟶ B, Nonempty (tensorBimodule M ≅ F)) ∧
      ∀ M M' : A ⟶ B, Function.Bijective fun f : M ⟶ M' =>
        ((postcomposing (unit K) A B).map f : tensorBimodule M ⟶ tensorBimodule M') := by
  refine ⟨exists_equivalence_modules, fun A B _ _ => ⟨exists_iso_tensorBimodule, fun M M' => ?_⟩⟩
  have h := MoritaAlg.RepSanity.bijective_map₂ M M'
  refine ⟨fun f g hfg => h.1 (TensorCat.LinCat.Hom₂.ext hfg), fun η => ?_⟩
  obtain ⟨f, hf⟩ := h.2 ⟨η⟩
  exact ⟨f, congrArg TensorCat.LinCat.Hom₂.natTrans hf⟩

/-- `rep(A) ⊠ rep(A') = rep(A ⊗ A')` over a perfect field: the algebra `A ⊗ A'` is semisimple, and
its modules are equivalent to `rep(A) ⊗ rep(A')`, the pure tensor `x ⊠ y` becoming the tensor
product over the field of the modules `x` and `y`. -/
theorem DeligneBox.exists_equivalence_modules_tensorAlgebra [PerfectField K] (B : DeligneBox S)
    (A A' : FinAlg K) [IsSemisimpleRing A.toAlg2.carrier] [IsSemisimpleRing A'.toAlg2.carrier] :
    ∃ (_ : IsSemisimpleRing (tensorAlgebra A A').toAlg2.carrier)
      (F : S.tensorObj (modules A) (modules A') ⟶ modules (tensorAlgebra A A')),
      F.functor.IsEquivalence ∧
        Nonempty (B.box (modules A) (modules A') ⋙ F.functor ≅ outerTensor A A') := by
  have h := IsSemisimpleRing.tensorProduct_of_perfectField K A.toAlg2.carrier A'.toAlg2.carrier
  have hA : IsSemisimpleRing (tensorAlgebra A A').toAlg2.carrier := h
  let P : (modules A).carrier × (modules A').carrier ⥤ (modules (tensorAlgebra A A')).carrier :=
    outerTensor A A'
  have hP : TensorCat.IsKaroubiDeligneProduct K P := isKaroubiDeligneProduct_outerTensor A A'
  obtain ⟨F, _, _, i⟩ := (B.isDeligneProduct (modules A) (modules A')).exists_equivalence hP
    (complete_carrier _) (complete_carrier _)
  exact ⟨hA, { functor := F.functor }, F.isEquivalence_functor, i⟩

/-- The product of two 1-cells given by bimodules is given by the tensor product of the bimodules
over the field, along any identifications of `rep(A) ⊗ rep(A')` with `rep(A ⊗ A')` that take pure
tensors to tensor products of modules. -/
theorem DeligneBox.nonempty_iso_tensorHom_tensorBimodule (B : DeligneBox S) {A A' C C' : FinAlg K}
    [IsSemisimpleRing A.toAlg2.carrier] [IsSemisimpleRing A'.toAlg2.carrier]
    [IsSemisimpleRing C.toAlg2.carrier] [IsSemisimpleRing C'.toAlg2.carrier]
    [IsSemisimpleRing (tensorAlgebra A A').toAlg2.carrier]
    [IsSemisimpleRing (tensorAlgebra C C').toAlg2.carrier] (M : A ⟶ C) (M' : A' ⟶ C')
    {F : S.tensorObj (modules A) (modules A') ⟶ modules (tensorAlgebra A A')}
    (i : B.box (modules A) (modules A') ⋙ F.functor ≅ outerTensor A A')
    {G : S.tensorObj (modules C) (modules C') ⟶ modules (tensorAlgebra C C')}
    (j : B.box (modules C) (modules C') ⋙ G.functor ≅ outerTensor C C') :
    Nonempty (S.tensorHom (tensorBimodule M) (tensorBimodule M') ≫ G ≅
      F ≫ tensorBimodule (outerTensorBimodule M M')) :=
  B.nonempty_iso_of_box_iso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (B.boxMap (tensorBimodule M) (tensorBimodule M')) G.functor ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ j ≪≫ outerTensorIso M M' ≪≫
      Functor.isoWhiskerRight i.symm (postcomp (outerTensorBimodule M M')) ≪≫
      Functor.associator _ _ _)

end Algebras

section Example

open Deligne TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- The functors of pure tensors, with the identities `(F ⊗ G)(x ⊠ y) = F x ⊠ G y`. -/
noncomputable def exampleBox : DeligneBox (Deligne.assocData.{w, v, u} k) where
  box C D := DeligneSum.box k C.carrier D.carrier
  isDeligneProduct C D := DeligneSum.isKaroubiDeligneProduct_box k C.carrier D.carrier
  boxMap {C C' D D'} F G := NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f =>
    ((Category.comp_id _).trans (tensorHom_map_box F G f.1 f.2)).trans (Category.id_comp _).symm
  boxMap_map₂ η θ x y := (Category.comp_id _).trans
    ((tensorHom₂_app η θ x y).trans (Category.id_comp _).symm)
  boxMap_id C D x y := tensorId_hom_app x y
  boxMap_comp {C C' C'' D D' D''} F F' G G' x y := by
    refine (congrArg (· ≫ _) (tensorComp_inv_app F F' G G' x y)).trans
      ((Category.id_comp _).trans ?_)
    let p := (DeligneSum.box k C'.carrier D'.carrier).obj (F.functor.obj x, G.functor.obj y)
    change 𝟙 ((tensorHom F' G').functor.obj p) =
      (tensorHom F' G').functor.map (𝟙 p) ≫ 𝟙 ((tensorHom F' G').functor.obj p)
    exact ((Category.comp_id _).trans ((tensorHom F' G').functor.map_id p)).symm

theorem exampleBox_assocInvPure {C D E : FinSemisimpleLinCat.{w, v, u} k} {x : C} {y : D} {z : E}
    {e : ((assocData k).assocApp C D E).functor.obj
        ((exampleBox k).pure ((exampleBox k).pure x y) z) ≅
      (exampleBox k).pure x ((exampleBox k).pure y z)}
    (he : IsEqToHom e.hom) : IsEqToHom ((exampleBox k).assocInvPure e).hom :=
  (he.symm_hom.map _).comp
    ((eqAlong_assocUnit ((Functor.const C.carrier).obj x) ((Functor.const C.carrier).obj y)
      ((Functor.const C.carrier).obj z)).inv x)

theorem exampleBox_braidInvPure {C D : FinSemisimpleLinCat.{w, v, u} k} {x : C} {y : D}
    {e : ((braiding k).bApp D C).functor.obj ((exampleBox k).pure y x) ≅ (exampleBox k).pure x y}
    (he : IsEqToHom e.hom) : IsEqToHom ((exampleBox k).braidInvPure (braiding k) e).hom :=
  (he.symm_hom.map _).comp
    ((eqAlong_braidUnit ((Functor.const C.carrier).obj y)
      ((Functor.const C.carrier).obj x)).inv x)

set_option backward.isDefEq.respectTransparency false in
/-- Example: over an algebraically closed field the formal sums of pairs form such a structure, in
which every identification at pairs is an identity. -/
noncomputable def exampleStructure : DeligneSymMonBicat.{w, w, u} k where
  monoidal := monoidalBicategory k
  symmetric := symmetricStructure k (tensorUnit k) (twoUnitors k)
  box := exampleBox k
  unitObj := one k
  unitObj_scalar := smul_id_one_bijective k
  unitObj_generates := exists_biproduct_one k
  assocPure _ _ _ := Iso.refl _
  assocPure_natural f g h :=
    ((Category.comp_id _).trans (assocHom_map_box f g h)).trans (Category.id_comp _).symm
  assocPure_map {C C' D D' E E'} F G K x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_assocNatIso F G K ((Functor.const C.carrier).obj x)
          ((Functor.const C.carrier).obj y) ((Functor.const C.carrier).obj z) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  leftPure _ := Iso.refl _
  leftPure_natural f :=
    ((Category.comp_id _).trans (leftHom_map_box f)).trans (Category.id_comp _).symm
  leftPure_map {C C'} F x := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_leftNatIso ((Functor.const C.carrier).obj x) F x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  rightPure _ := Iso.refl _
  rightPure_natural f :=
    ((Category.comp_id _).trans (rightHom_map_box f)).trans (Category.id_comp _).symm
  rightPure_map {C C'} F x := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_rightNatIso ((Functor.const C.carrier).obj x) F x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  braidPure _ _ := Iso.refl _
  braidPure_natural f g :=
    ((Category.comp_id _).trans (braidHom_map_box f g)).trans (Category.id_comp _).symm
  braidPure_map {C C' D D'} F G x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_braidNatIso F G ((Functor.const C.carrier).obj x)
          ((Functor.const C.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  pentagonator_pure {A A' C D} x y z t := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_pentagonCell ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) ((Functor.const A.carrier).obj z)
          ((Functor.const A.carrier).obj t) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  leftUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_leftTriangle ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  middleUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_middleTriangle ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  rightUnitor_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_rightTriangle ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  hexR_pure {A A' C} x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_hexagonR ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) ((Functor.const A.carrier).obj z) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
  hexS_pure {A A' C} x y z := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_hexagonS ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) ((Functor.const A.carrier).obj z) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | with_reducible apply exampleBox_assocInvPure
  syllepsis_pure {A A'} x y := by
    apply IsEqToHom.unique
    all_goals repeat' first
      | exact eqAlong_syllepsisCell ((Functor.const A.carrier).obj x)
          ((Functor.const A.carrier).obj y) x
      | exact isEqToHom_id _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.map
      | apply exampleBox_braidInvPure


/-- Example: over `ℂ` the formal sums of pairs are a Deligne product of the categories. -/
theorem exampleBox_complex :
    Nonempty (DeligneBox.{0, 0, 0} (Deligne.assocData.{0, 0, 0} ℂ)) :=
  ⟨exampleBox ℂ⟩

/-- Example: the product exists also among the complex linear categories whose objects form a
large type, such as the categories of graded vector spaces. -/
theorem exampleBox_complex_large :
    Nonempty (DeligneBox.{0, 0, 1} (Deligne.assocData.{0, 0, 1} ℂ)) :=
  ⟨exampleBox ℂ⟩

/-- Example: the finite semisimple complex linear categories have such a structure. -/
theorem exampleStructure_complex : Nonempty (DeligneSymMonBicat.{0, 0, 0} ℂ) :=
  ⟨exampleStructure ℂ⟩

/-- Example: over `ℂ`, with the formal sums of pairs as `C ⊗ D` and with `(x, y) ↦ x ⊠ y`, all the
isomorphisms `(F ⊗ G)(x ⊠ y) ≅ F x ⊠ G y` can be taken to be identities. -/
theorem exampleBox_strict_complex :
    ∃ B : DeligneBox.{0, 0, 0} (Deligne.assocData.{0, 0, 0} ℂ),
      (B.box = fun C D : FinSemisimpleLinCat.{0, 0, 0} ℂ => DeligneSum.box ℂ C.carrier D.carrier) ∧
        ∀ (C C' D D' : FinSemisimpleLinCat.{0, 0, 0} ℂ) (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D),
          IsEqToHom ((B.boxMap F G).hom.app (x, y)) :=
  ⟨exampleBox ℂ, rfl, fun _ _ _ _ _ _ _ _ => isEqToHom_id _⟩

/-- Example: over `ℂ`, on the standard tensor product, associator, unitors and braiding, all the
identifications of pure tensors can be taken to be identities. -/
theorem exampleStructure_strict_complex :
    ∃ V : DeligneSymMonBicat.{0, 0, 0} ℂ, V.monoidal = monoidalBicategory ℂ ∧
      HEq V.symmetric (symmetricStructure ℂ (tensorUnit ℂ) (twoUnitors ℂ)) ∧
      HEq V.box.box (fun C D : FinSemisimpleLinCat.{0, 0, 0} ℂ =>
        DeligneSum.box ℂ C.carrier D.carrier) ∧
      (∀ (C C' D D' : FinSemisimpleLinCat.{0, 0, 0} ℂ) (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D),
        IsEqToHom ((V.box.boxMap F G).hom.app (x, y))) ∧
      (∀ (C D E : FinSemisimpleLinCat.{0, 0, 0} ℂ) (x : C) (y : D) (z : E),
        IsEqToHom (V.assocPure x y z).hom) ∧
      (∀ (C : FinSemisimpleLinCat.{0, 0, 0} ℂ) (x : C),
        IsEqToHom (V.leftPure x).hom ∧ IsEqToHom (V.rightPure x).hom) ∧
      ∀ (C D : FinSemisimpleLinCat.{0, 0, 0} ℂ) (x : C) (y : D),
        IsEqToHom (V.braidPure x y).hom :=
  ⟨exampleStructure ℂ, rfl, HEq.rfl, HEq.rfl, fun _ _ _ _ _ _ _ _ => isEqToHom_id _,
    fun _ _ _ _ _ _ => isEqToHom_id _, fun _ _ => ⟨isEqToHom_id _, isEqToHom_id _⟩,
    fun _ _ _ _ => isEqToHom_id _⟩

end Example

end CategoryTheory.FinSemisimpleLinCat
