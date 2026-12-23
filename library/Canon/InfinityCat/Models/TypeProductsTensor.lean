import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# The tensor functors of sets with the cartesian product

For the nerve of finite families of types with the morphisms of the cartesian product, the
`n`-fold tensor product is the cartesian product of `n` types, and the functor given by the
`n`-fold tensor product in one variable, the other variables being fixed at types `W j`, is
the product with the product of the `W j`: every such functor is the nerve of a functor from
types to types that is naturally isomorphic to `X ↦ (∀ j, W j) × X`.

## Main definitions and results

* `InfinityCat.TypeProd.piFunctor n`: the product of `n` types, as a functor.
* `InfinityCat.TypeProd.isAssociatedFunctor_fold`: the product is a functor associated to the
  edge of the pointed map that sends every point other than the base point to `1`.
* `InfinityCat.TypeProd.prodLeft W`: the functor `X ↦ W × X`.
* `InfinityCat.TypeProd.exists_iso_prodLeft_of_isTensorFunctor`: every tensor functor is the
  nerve of a functor naturally isomorphic to `prodLeft (∀ j, W j)`.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeProd

/-- The product of an `n`-tuple of types, as a functor from `n`-tuples of types to types. -/
def piFunctor (n : ℕ) : (Fin n → Type) ⥤ Type where
  obj X := ∀ i, X i
  map φ := ↾fun x i => φ i (x i)

/-- The morphisms from the families of `n` types to their products form a natural
transformation. -/
def foldTransformation (n : ℕ) : fam n ⟶ piFunctor n ⋙ single where
  app X := foldHom X
  naturality X Y f := by
    refine hom_ext (funext fun j => ?_) fun j x => ?_
    · change (some j).bind (FinPtd.fold.{1} n) = (FinPtd.fold.{1} n j).bind some
      exact (Option.bind_fun_some _).symm
    · rfl

/-- The natural transformation to the products lies over the pointed map that sends every
point other than the base point to `1`. -/
theorem transformationFunctor_foldTransformation_comp_index (n : ℕ) :
    transformationFunctor (foldTransformation n) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → Type) ⋙
        ComposableArrows.mk₁ (FinPtd.fold.{1} n) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.fold.{1} n a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The product of `n` types is an `n`-fold tensor product of the nerve of finite families of
types with the morphisms of the cartesian product: it is a functor associated to the edge of
the pointed map that sends every point other than the base point to `1`, under the
identifications of the fibre over `⟨n⟩` with the nerve of `n`-tuples of types and of the
underlying ∞-category with the nerve of types. -/
theorem isAssociatedFunctor_fold (n : ℕ) :
    IsAssociatedFunctor proj (NFin.fold n)
      ((fibreIso n).inv ≫ nerveMap (piFunctor n) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.fold.{1} n) (piFunctor n)
    (foldTransformation n) (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_foldTransformation_comp_index n)
    (fun X => isCoCartesianEdge_foldHom X)

/-- Every `n`-fold tensor product of the nerve of finite families of types with the morphisms
of the cartesian product, that is, every functor associated to the edge of the pointed map
that sends every point other than the base point to `1`, is the nerve of a functor naturally
isomorphic to the product. -/
theorem exists_iso_piFunctor_of_isAssociatedFunctor (n : ℕ)
    {T : (fibre proj (NFin.pt n) : SSet.{1}) ⟶ underlying proj}
    (hT : IsAssociatedFunctor proj (NFin.fold n) T) :
    ∃ Φ : (Fin n → Type) ⥤ Type, Nonempty (Φ ≅ piFunctor n) ∧
      T = (fibreIso n).inv ≫ nerveMap Φ ≫ underlyingIso.hom :=
  exists_iso_of_isAssociatedFunctor index (FinPtd.fold.{1} n) (piFunctor n)
    (foldTransformation n) (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_foldTransformation_comp_index n)
    (fun X => isCoCartesianEdge_foldHom X) hT

/-- Every functor associated to the edge `ρ^i` is the nerve of a functor naturally isomorphic
to the functor taking the member of index `i`. -/
theorem exists_iso_eval_of_isAssociatedFunctor (n : ℕ) (i : Fin n)
    {F : (fibre proj (NFin.pt n) : SSet.{1}) ⟶ underlying proj}
    (hF : IsAssociatedFunctor proj (NFin.rho n i) F) :
    ∃ Φ : (Fin n → Type) ⥤ Type, Nonempty (Φ ≅ Pi.eval (fun _ : Fin n => Type) i) ∧
      F = (fibreIso n).inv ≫ nerveMap Φ ≫ underlyingIso.hom :=
  exists_iso_of_isAssociatedFunctor index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => Type) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun X => isCoCartesianEdge_evalHom i X) hF

/-- The functor of product with a fixed type `W`: it sends a type `X` to `W × X`. -/
def prodLeft (W : Type) : Type ⥤ Type where
  obj X := W × X
  map φ := ↾(Prod.map id φ)

section Split

variable {n : ℕ} (i : Fin n) (W : {j : Fin n // j ≠ i} → Type) (Λ : Type ⥤ (Fin n → Type))
  (a : Λ ⋙ Pi.eval (fun _ : Fin n => Type) i ≅ 𝟭 Type)
  (b : ∀ j : {j : Fin n // j ≠ i},
    Λ ⋙ Pi.eval (fun _ : Fin n => Type) j.1 ≅ (Functor.const Type).obj (W j))

/-- The map from the product of the members of `Λ X` to `(∀ j, W j) × X`, for a functor `Λ` to
`n`-tuples of types whose member of index `i` is isomorphic to the identity and whose other
members are isomorphic to constant functors. -/
def splitProd (X : Type) (x : ∀ k, (Λ.obj X) k) : (∀ j, W j) × X :=
  (fun j => (b j).hom.app X (x j.1), a.hom.app X (x i))

/-- The map from `(∀ j, W j) × X` to the product of the members of `Λ X`. -/
def joinProd (X : Type) (z : (∀ j, W j) × X) : ∀ k, (Λ.obj X) k := fun k =>
  if h : k = i then h ▸ a.inv.app X z.2 else (b ⟨k, h⟩).inv.app X (z.1 ⟨k, h⟩)

/-- The map from `(∀ j, W j) × X` at the index `i`. -/
theorem joinProd_self (X : Type) (z : (∀ j, W j) × X) :
    joinProd i W Λ a b X z i = a.inv.app X z.2 :=
  dif_pos rfl

/-- The map from `(∀ j, W j) × X` at an index `j ≠ i`. -/
theorem joinProd_of_ne (X : Type) (z : (∀ j, W j) × X) (j : {j : Fin n // j ≠ i}) :
    joinProd i W Λ a b X z j.1 = (b j).inv.app X (z.1 j) :=
  dif_neg j.2

/-- The two maps are inverse to each other: one composite. -/
theorem splitProd_joinProd (X : Type) (z : (∀ j, W j) × X) :
    splitProd i W Λ a b X (joinProd i W Λ a b X z) = z := by
  refine Prod.ext (funext fun j => ?_) ?_
  · change (b j).hom.app X (joinProd i W Λ a b X z j.1) = z.1 j
    rw [joinProd_of_ne]
    exact ConcreteCategory.congr_hom ((b j).inv_hom_id_app X) (z.1 j)
  · change a.hom.app X (joinProd i W Λ a b X z i) = z.2
    rw [joinProd_self]
    exact ConcreteCategory.congr_hom (a.inv_hom_id_app X) z.2

/-- The two maps are inverse to each other: the other composite. -/
theorem joinProd_splitProd (X : Type) (x : ∀ k, (Λ.obj X) k) :
    joinProd i W Λ a b X (splitProd i W Λ a b X x) = x := by
  funext k
  by_cases h : k = i
  · subst h
    rw [joinProd_self]
    exact ConcreteCategory.congr_hom (a.hom_inv_id_app X) (x k)
  · rw [joinProd_of_ne i W Λ a b X _ ⟨k, h⟩]
    exact ConcreteCategory.congr_hom ((b ⟨k, h⟩).hom_inv_id_app X) (x k)

/-- The map to `(∀ j, W j) × X` is natural in `X`. -/
theorem splitProd_naturality {X X' : Type} (φ : X ⟶ X') (x : ∀ k, (Λ.obj X) k) :
    splitProd i W Λ a b X' (fun k => (Λ.map φ) k (x k)) =
      Prod.map id φ (splitProd i W Λ a b X x) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · exact ConcreteCategory.congr_hom ((b j).hom.naturality φ) (x j.1)
  · exact ConcreteCategory.congr_hom (a.hom.naturality φ) (x i)

/-- For a functor `Λ` from types to `n`-tuples of types whose member of index `i` is
isomorphic to the identity and whose member of index `j ≠ i` is isomorphic to the constant
functor at `W j`, the product of the members of `Λ X` is isomorphic to `(∀ j, W j) × X`,
naturally in `X`. -/
def compPiIso : Λ ⋙ piFunctor n ≅ prodLeft (∀ j, W j) :=
  NatIso.ofComponents
    (fun X =>
      { hom := ↾splitProd i W Λ a b X
        inv := ↾joinProd i W Λ a b X
        hom_inv_id := ConcreteCategory.hom_ext _ _ (joinProd_splitProd i W Λ a b X)
        inv_hom_id := ConcreteCategory.hom_ext _ _ (splitProd_joinProd i W Λ a b X) })
    (fun φ => ConcreteCategory.hom_ext _ _ (splitProd_naturality i W Λ a b φ))

end Split

/-- Every tensor functor of the nerve of finite families of types with the morphisms of the
cartesian product, the `n`-fold tensor product in the variable `i` with the other variables
fixed at types `W j`, is the nerve of a functor naturally isomorphic to the product with the
product of the `W j`. -/
theorem exists_iso_prodLeft_of_isTensorFunctor (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying proj : SSet.{1}) _⦋0⦌)
    (G : (underlying proj : SSet.{1}) ⟶ underlying proj)
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor proj (NFin.rho n) (NFin.fold n) i V G) :
    ∃ Γ : Type ⥤ Type,
      Nonempty (Γ ≅ prodLeft
        (∀ j : {j : Fin n // j ≠ i}, nerveEquiv (underlyingIso.inv.app _ (V j)))) ∧
      G = underlyingIso.inv ≫ nerveMap Γ ≫ underlyingIso.hom := by
  obtain ⟨F, T, L, hF, hT, rfl, hi, hj⟩ := hG
  obtain ⟨ΦT, ⟨eT⟩, rfl⟩ := exists_iso_piFunctor_of_isAssociatedFunctor n hT
  have hΦ := fun j => exists_iso_eval_of_isAssociatedFunctor n j (hF j)
  choose Φ eΦ hΦ using hΦ
  have hΛ := nerveMap_functorOfNerveMap (underlyingIso.hom ≫ L ≫ (fibreIso n).inv)
  generalize functorOfNerveMap (underlyingIso.hom ≫ L ≫ (fibreIso n).inv) = Λ at hΛ
  have key : ∀ j, nerveMap (Λ ⋙ Φ j) =
      (underlyingIso.hom ≫ L ≫ F j) ≫ underlyingIso.inv := by
    intro j
    rw [nerveMap_comp', hΛ, hΦ j]
    simp
  obtain ⟨a⟩ : Nonempty (Λ ⋙ Φ i ≅ 𝟭 Type) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key i]
    have h1 := (hi.comp_left underlyingIso.hom).comp_right underlyingIso.inv
    have h2 : (underlyingIso.hom ≫ 𝟙 (underlying proj : SSet.{1})) ≫ underlyingIso.inv =
        nerveMap (𝟭 Type) := by
      rw [Category.comp_id, Iso.hom_inv_id]
      rfl
    rwa [h2] at h1
  have hb : ∀ j : {j : Fin n // j ≠ i}, Nonempty (Λ ⋙ Φ j.1 ≅
      (Functor.const Type).obj (nerveEquiv (underlyingIso.inv.app _ (V j)))) := by
    intro j
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key j.1]
    have h1 := ((hj j).comp_left underlyingIso.hom).comp_right underlyingIso.inv
    have h2 : (underlyingIso.hom ≫ const (V j)) ≫ underlyingIso.inv = nerveMap
        ((Functor.const Type).obj (nerveEquiv (underlyingIso.inv.app _ (V j)))) := by
      rw [comp_const, const_comp]
      exact ((nerveMap_const _).trans
        (congrArg const (Equiv.symm_apply_apply nerveEquiv _))).symm
    rwa [h2] at h1
  refine ⟨Λ ⋙ ΦT, ⟨Functor.isoWhiskerLeft Λ eT ≪≫ compPiIso i _ Λ
    ((Functor.isoWhiskerLeft Λ (eΦ i).some).symm ≪≫ a)
    (fun j => (Functor.isoWhiskerLeft Λ (eΦ j.1).some).symm ≪≫ (hb j).some)⟩, ?_⟩
  rw [nerveMap_comp', hΛ]
  simp

end TypeProd

end InfinityCat
