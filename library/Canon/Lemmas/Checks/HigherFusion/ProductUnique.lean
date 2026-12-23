/-
The product of two tensor categories in the Morita 3-category of finitely cocomplete categories
is determined up to a monoidal equivalence.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.ProductUnique

/-!
# Uniqueness of the product of tensor categories in `Alg₁(Cat_k)`

A product `E` of two tensor categories `A` and `B` is presented by a monoidal functor
`(a, b) ↦ a ⊠ b` with the universal property of the Deligne–Kelly product. The universal property
speaks of categories and right exact functors alone. It determines the tensor product of `E` as
well: a right exact functor that carries `a ⊠ b` to `a ⊠ b` is monoidal.

* `Checks.TensorCatC.natTrans_ext`, `Checks.TensorCatC.exists_natTrans`: transformations of right
  exact functors out of a product are given on the objects `a ⊠ b`; with the index 2 for functors
  of two variables.
* `Checks.TensorCatC.exists_equivalence_of_pairs`: two Deligne–Kelly products of the same
  categories are equivalent by a functor that carries `a ⊠ b` to `a ⊠ b`.
* `Checks.TensorCatC.exists_monoidal_isMonoidal`: a right exact functor between two products that
  carries `a ⊠ b` to `a ⊠ b` is monoidal.
* `Checks.TensorCatC.exists_monoidal_equivalence`: two products of the same tensor categories are
  equivalent by a monoidal equivalence over `A × B`.
-/

namespace Checks.TensorCatC

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Transformations

variable {k : Type w} [CommRing k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]

/-- Two natural transformations between right exact functors out of a Deligne–Kelly product that
agree on the pure tensors are equal. -/
theorem natTrans_ext {T : M × N ⥤ P} (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    {G G' : P ⥤ L} (hG : rexFunctors k P L G) (hG' : rexFunctors k P L G') {α β : G ⟶ G'}
    (h : ∀ p : M × N, α.app (T.obj p) = β.app (T.obj p)) : α = β := by
  have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
  have := hasBinaryBiproducts_of_finite_biproducts L
  exact natTrans_ext_of_isDeligneKellyProduct hT hG hG' fun c d => h (c, d)

/-- A family of morphisms between the values on the pure tensors of two right exact functors out
of a Deligne–Kelly product, natural in the pair, extends to a natural transformation. -/
theorem exists_natTrans {T : M × N ⥤ P} (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    {G G' : P ⥤ L} (hG : rexFunctors k P L G) (hG' : rexFunctors k P L G')
    (θ : ∀ p : M × N, G.obj (T.obj p) ⟶ G'.obj (T.obj p))
    (hθ : ∀ {p q : M × N} (f : p ⟶ q), G.map (T.map f) ≫ θ q = θ p ≫ G'.map (T.map f)) :
    ∃ α : G ⟶ G', ∀ p : M × N, α.app (T.obj p) = θ p := by
  have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
  have := hasBinaryBiproducts_of_finite_biproducts L
  obtain ⟨α, hα⟩ := exists_natTrans_of_isDeligneKellyProduct hT hG hG'
    { app := fun m =>
        { app := fun n => θ (m, n)
          naturality := fun n n' g => hθ (Prod.mkHom (𝟙 m) g) }
      naturality := fun m m' f => by
        ext n
        exact hθ (Prod.mkHom f (𝟙 n)) }
  exact ⟨α, fun p => hα p.1 p.2⟩

/-- Two natural families of morphisms between the values of two right exact functors out of a
Deligne–Kelly product that agree on the pure tensors are equal. -/
theorem eq_of_eq_on_pureTensors {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {G G' : P ⥤ L}
    (hG : rexFunctors k P L G) (hG' : rexFunctors k P L G') (a b : ∀ x : P, G.obj x ⟶ G'.obj x)
    (ha : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ a y = a x ≫ G'.map f)
    (hb : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ b y = b x ≫ G'.map f)
    (h : ∀ p : M × N, a (T.obj p) = b (T.obj p)) (x : P) : a x = b x :=
  congrArg (fun σ => NatTrans.app σ x)
    (natTrans_ext hT hG hG' (α := ⟨a, fun _ _ f => ha f⟩) (β := ⟨b, fun _ _ f => hb f⟩) h)

/-- Two natural transformations between functors of two variables, each in a Deligne–Kelly product,
that are right exact in each variable are equal once they agree on the pairs of pure tensors. -/
theorem natTrans_ext₂ {T : M × N ⥤ P} (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    {T' : M' × N' ⥤ P'} (hT' : IsDeligneKellyProduct k (Functor.curry.obj T'))
    {F₁ F₂ : P ⥤ P' ⥤ L} (h₁ : rexBifunctors k P P' L F₁) (h₂ : rexBifunctors k P P' L F₂)
    {α β : F₁ ⟶ F₂} (h : ∀ (p : M × N) (q : M' × N'),
      (α.app (T.obj p)).app (T'.obj q) = (β.app (T.obj p)).app (T'.obj q)) : α = β := by
  have hA : ∀ p : M × N, α.app (T.obj p) = β.app (T.obj p) := fun p =>
    natTrans_ext hT' (h₁.1 _) (h₂.1 _) (h p)
  ext x y
  have hB : ((flipFunctor P P' L).map α).app y = ((flipFunctor P P' L).map β).app y :=
    natTrans_ext hT (h₁.2 y) (h₂.2 y) fun p => congrArg (fun σ => NatTrans.app σ y) (hA p)
  exact congrArg (fun σ => NatTrans.app σ x) hB

/-- A family of morphisms between the values on the pairs of pure tensors of two functors of two
variables that are right exact in each, natural in each pair, extends to a natural
transformation. -/
theorem exists_natTrans₂ {T : M × N ⥤ P} (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    {T' : M' × N' ⥤ P'} (hT' : IsDeligneKellyProduct k (Functor.curry.obj T'))
    {F₁ F₂ : P ⥤ P' ⥤ L} (h₁ : rexBifunctors k P P' L F₁) (h₂ : rexBifunctors k P P' L F₂)
    (θ : ∀ (p : M × N) (q : M' × N'),
      (F₁.obj (T.obj p)).obj (T'.obj q) ⟶ (F₂.obj (T.obj p)).obj (T'.obj q))
    (hθ₁ : ∀ {p p' : M × N} (f : p ⟶ p') (q : M' × N'),
      (F₁.map (T.map f)).app (T'.obj q) ≫ θ p' q = θ p q ≫ (F₂.map (T.map f)).app (T'.obj q))
    (hθ₂ : ∀ (p : M × N) {q q' : M' × N'} (g : q ⟶ q'),
      (F₁.obj (T.obj p)).map (T'.map g) ≫ θ p q' = θ p q ≫ (F₂.obj (T.obj p)).map (T'.map g)) :
    ∃ α : F₁ ⟶ F₂, ∀ (p : M × N) (q : M' × N'), (α.app (T.obj p)).app (T'.obj q) = θ p q := by
  have h1 : ∀ p : M × N, ∃ a : F₁.obj (T.obj p) ⟶ F₂.obj (T.obj p),
      ∀ q : M' × N', a.app (T'.obj q) = θ p q := fun p =>
    exists_natTrans hT' (h₁.1 _) (h₂.1 _) (θ p) (hθ₂ p)
  choose a ha using h1
  have h1b : ∀ {p p' : M × N} (f : p ⟶ p'),
      F₁.map (T.map f) ≫ a p' = a p ≫ F₂.map (T.map f) := fun {p p'} f =>
    natTrans_ext hT' (h₁.1 _) (h₂.1 _) fun q => by
      rw [NatTrans.comp_app, NatTrans.comp_app, ha, ha]
      exact hθ₁ f q
  have h2 : ∀ y : P', ∃ b : F₁.flip.obj y ⟶ F₂.flip.obj y,
      ∀ p : M × N, b.app (T.obj p) = (a p).app y := fun y =>
    exists_natTrans hT (h₁.2 y) (h₂.2 y) (fun p => (a p).app y)
      fun f => congrArg (fun σ => NatTrans.app σ y) (h1b f)
  choose b hb using h2
  have h2b : ∀ {y y' : P'} (g : y ⟶ y'), F₁.flip.map g ≫ b y' = b y ≫ F₂.flip.map g :=
    fun {y y'} g => natTrans_ext hT (h₁.2 y) (h₂.2 y') fun p => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hb, hb]
      exact (a p).naturality g
  refine ⟨{ app := fun x =>
              { app := fun y => (b y).app x
                naturality := fun y y' g => congrArg (fun σ => NatTrans.app σ x) (h2b g) }
            naturality := fun x x' f => by
              ext y
              exact (b y).naturality f }, fun p q => ?_⟩
  exact (hb (T'.obj q) p).trans (ha p q)

/-- A family of isomorphisms between the values on the pairs of pure tensors of two functors of two
variables that are right exact in each, natural in each pair, extends to a natural isomorphism. -/
theorem exists_natIso₂ {T : M × N ⥤ P} (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    {T' : M' × N' ⥤ P'} (hT' : IsDeligneKellyProduct k (Functor.curry.obj T'))
    {F₁ F₂ : P ⥤ P' ⥤ L} (h₁ : rexBifunctors k P P' L F₁) (h₂ : rexBifunctors k P P' L F₂)
    (θ : ∀ (p : M × N) (q : M' × N'),
      (F₁.obj (T.obj p)).obj (T'.obj q) ≅ (F₂.obj (T.obj p)).obj (T'.obj q))
    (hθ₁ : ∀ {p p' : M × N} (f : p ⟶ p') (q : M' × N'), (F₁.map (T.map f)).app (T'.obj q) ≫
      (θ p' q).hom = (θ p q).hom ≫ (F₂.map (T.map f)).app (T'.obj q))
    (hθ₂ : ∀ (p : M × N) {q q' : M' × N'} (g : q ⟶ q'), (F₁.obj (T.obj p)).map (T'.map g) ≫
      (θ p q').hom = (θ p q).hom ≫ (F₂.obj (T.obj p)).map (T'.map g)) :
    ∃ φ : F₁ ≅ F₂, ∀ (p : M × N) (q : M' × N'),
      (φ.hom.app (T.obj p)).app (T'.obj q) = (θ p q).hom := by
  obtain ⟨α, hα⟩ := exists_natTrans₂ hT hT' h₁ h₂ (fun p q => (θ p q).hom) hθ₁ hθ₂
  obtain ⟨β, hβ⟩ := exists_natTrans₂ hT hT' h₂ h₁ (fun p q => (θ p q).inv)
    (fun f q => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun p _ _ g => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
  refine ⟨⟨α, β, natTrans_ext₂ hT hT' h₁ h₁ fun p q => ?_,
    natTrans_ext₂ hT hT' h₂ h₂ fun p q => ?_⟩, hα⟩
  · rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.hom_inv_id]
    rfl
  · rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.inv_hom_id]
    rfl

omit [HasFiniteColimits L] in
/-- Two Deligne–Kelly products of the same categories are equivalent by a right exact equivalence
that carries `m ⊠ n` to `m ⊠ n`. -/
theorem exists_equivalence_of_pairs {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {T' : M × N ⥤ L}
    (hT' : IsDeligneKellyProduct k (Functor.curry.obj T')) :
    ∃ e : P ≌ L, rexFunctors k P L e.functor ∧ Nonempty (T ⋙ e.functor ≅ T') := by
  have := hT.hasFiniteColimits
  have := hT'.hasFiniteColimits
  obtain ⟨G, hG, ⟨g⟩⟩ := exists_factorization_of_isDeligneKellyProduct hT _ hT'.rexBifunctor
  obtain ⟨G', hG', ⟨g'⟩⟩ := exists_factorization_of_isDeligneKellyProduct hT' _ hT.rexBifunctor
  obtain ⟨θ, -, -⟩ := exists_natIso_of_isDeligneKellyProduct hT (rexFunctors_comp k P hG hG')
    (G := 𝟭 P) ⟨inferInstance, inferInstance, inferInstance⟩
    (Functor.isoWhiskerRight g ((Functor.whiskeringRight _ _ _).obj G') ≪≫ g')
  obtain ⟨θ', -, -⟩ := exists_natIso_of_isDeligneKellyProduct hT' (rexFunctors_comp k L hG' hG)
    (G := 𝟭 L) ⟨inferInstance, inferInstance, inferInstance⟩
    (Functor.isoWhiskerRight g' ((Functor.whiskeringRight _ _ _).obj G) ≪≫ g)
  exact ⟨CategoryTheory.Equivalence.mk G G' θ.symm θ', hG,
    ⟨Functor.currying.inverse.preimageIso g⟩⟩

end Transformations

section Monoidal

variable {k : Type w} [Field k] {A B E E' : TensorCatC k}

/-- The functor `(x, y) ↦ e (x ⊗ y)` is right exact in each variable. -/
theorem rexBifunctors_tensorThen {e : E.carrier ⥤ E'.carrier}
    (he : rexFunctors k E.carrier E'.carrier e) :
    rexBifunctors k E.carrier E.carrier E'.carrier (PrTensorLemmas.tensorThen e) :=
  ⟨fun x => rexFunctors_comp k _ (E.tensor_bilinear.1 x) he,
    fun y => rexFunctors_comp k _ (E.tensor_bilinear.2 y) he⟩

/-- The functor `(x, y) ↦ e x ⊗ e y` is right exact in each variable. -/
theorem rexBifunctors_thenTensor {e : E.carrier ⥤ E'.carrier}
    (he : rexFunctors k E.carrier E'.carrier e) :
    rexBifunctors k E.carrier E.carrier E'.carrier (PrTensorLemmas.thenTensor e) :=
  ⟨fun x => rexFunctors_comp k _ he (E'.tensor_bilinear.1 (e.obj x)),
    fun y => rexFunctors_comp k _ he (E'.tensor_bilinear.2 (e.obj y))⟩

variable (T : A.carrier × B.carrier ⥤ E.carrier) [T.Monoidal]
  (T' : A.carrier × B.carrier ⥤ E'.carrier) [T'.Monoidal]
  (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {e : E.carrier ⥤ E'.carrier}
  (he : rexFunctors k E.carrier E'.carrier e) (i : T ⋙ e ≅ T')

include hT he in
/-- The tensor product of a product of tensor categories is determined by the pure tensors: a right
exact functor `e` with `T ⋙ e ≅ T'`, for monoidal functors of two variables of which `T` exhibits a
Deligne–Kelly product, has isomorphisms `e x ⊗ e y ≅ e (x ⊗ y)`, natural in `x` and `y`, that are
the comparison of the tensor products of `T` and `T'` on pure tensors. -/
theorem exists_tensorator :
    ∃ φ : PrTensorLemmas.thenTensor e ≅ PrTensorLemmas.tensorThen e,
      ∀ p q : A.carrier × B.carrier,
        (φ.hom.app (T.obj p)).app (T.obj q) = (PrTensorLemmas.pureTensorIso T T' i p q).hom :=
  exists_natIso₂ hT hT (rexBifunctors_thenTensor he) (rexBifunctors_tensorThen he)
    (PrTensorLemmas.pureTensorIso T T' i)
    (fun f q => PrTensorLemmas.pureTensorIso_natural_left T T' i f q)
    fun p _ _ g => PrTensorLemmas.pureTensorIso_natural_right T T' i p g

section Coherence

variable (φ : PrTensorLemmas.thenTensor e ≅ PrTensorLemmas.tensorThen e)
  (hφ : ∀ p q : A.carrier × B.carrier,
    (φ.hom.app (T.obj p)).app (T.obj q) = (PrTensorLemmas.pureTensorIso T T' i p q).hom)

include hT he hφ in
/-- The comparison `e x ⊗ e y ≅ e (x ⊗ y)` is associative. -/
theorem tensorator_associativity (x y z : E.carrier) :
    (φ.hom.app x).app y ▷ e.obj z ≫ (φ.hom.app (x ⊗ y)).app z ≫ e.map (α_ x y z).hom =
      (α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ (φ.hom.app y).app z ≫
        (φ.hom.app x).app (y ⊗ z) := by
  have hl : ∀ {x x' : E.carrier} (f : x ⟶ x') (y : E.carrier),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr : ∀ (x : E.carrier) {y y' : E.carrier} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  have hL : ∀ a : E.carrier, rexFunctors k _ _ (tensorLeft a) := E.tensor_bilinear.1
  have hR : ∀ a : E.carrier, rexFunctors k _ _ (tensorRight a) := E.tensor_bilinear.2
  have hL' : ∀ a : E'.carrier, rexFunctors k _ _ (tensorLeft a) := E'.tensor_bilinear.1
  have hR' : ∀ a : E'.carrier, rexFunctors k _ _ (tensorRight a) := E'.tensor_bilinear.2
  have h₃ : ∀ (p q : A.carrier × B.carrier) (z : E.carrier),
      (φ.hom.app (T.obj p)).app (T.obj q) ▷ e.obj z ≫ (φ.hom.app (T.obj p ⊗ T.obj q)).app z ≫
          e.map (α_ (T.obj p) (T.obj q) z).hom =
        (α_ (e.obj (T.obj p)) (e.obj (T.obj q)) (e.obj z)).hom ≫
          e.obj (T.obj p) ◁ (φ.hom.app (T.obj q)).app z ≫
            (φ.hom.app (T.obj p)).app (T.obj q ⊗ z) := fun p q =>
    eq_of_eq_on_pureTensors hT
      (G := e ⋙ tensorLeft (e.obj (T.obj p) ⊗ e.obj (T.obj q)))
      (G' := tensorLeft (T.obj q) ⋙ tensorLeft (T.obj p) ⋙ e)
      (rexFunctors_comp k _ he (hL' _))
      (rexFunctors_comp k _ (hL _) (rexFunctors_comp k _ (hL _) he)) _ _
      (fun h => PrTensorLemmas.assoc_left_natural₃ hr _ _ h)
      (fun h => PrTensorLemmas.assoc_right_natural₃ hr _ _ h)
      (fun r => PrTensorLemmas.associativity_of_pureTensorIso T T' i
        (fun x y => (φ.hom.app x).app y) hφ hl hr p q r)
  have h₂ : ∀ (p : A.carrier × B.carrier) (y z : E.carrier),
      (φ.hom.app (T.obj p)).app y ▷ e.obj z ≫ (φ.hom.app (T.obj p ⊗ y)).app z ≫
          e.map (α_ (T.obj p) y z).hom =
        (α_ (e.obj (T.obj p)) (e.obj y) (e.obj z)).hom ≫
          e.obj (T.obj p) ◁ (φ.hom.app y).app z ≫ (φ.hom.app (T.obj p)).app (y ⊗ z) :=
    fun p y z => eq_of_eq_on_pureTensors hT
      (G := e ⋙ tensorLeft (e.obj (T.obj p)) ⋙ tensorRight (e.obj z))
      (G' := tensorRight z ⋙ tensorLeft (T.obj p) ⋙ e)
      (rexFunctors_comp k _ he (rexFunctors_comp k _ (hL' _) (hR' _)))
      (rexFunctors_comp k _ (hR _) (rexFunctors_comp k _ (hL _) he))
      (fun y => (φ.hom.app (T.obj p)).app y ▷ e.obj z ≫ (φ.hom.app (T.obj p ⊗ y)).app z ≫
        e.map (α_ (T.obj p) y z).hom)
      (fun y => (α_ (e.obj (T.obj p)) (e.obj y) (e.obj z)).hom ≫
        e.obj (T.obj p) ◁ (φ.hom.app y).app z ≫ (φ.hom.app (T.obj p)).app (y ⊗ z))
      (fun g => PrTensorLemmas.assoc_left_natural₂ hl hr _ g _)
      (fun g => PrTensorLemmas.assoc_right_natural₂ hl hr _ g _)
      (fun q => h₃ p q z) y
  exact eq_of_eq_on_pureTensors hT
    (G := e ⋙ tensorRight (e.obj y) ⋙ tensorRight (e.obj z)) (G' := tensorRight (y ⊗ z) ⋙ e)
    (rexFunctors_comp k _ he (rexFunctors_comp k _ (hR' _) (hR' _)))
    (rexFunctors_comp k _ (hR _) he)
    (fun x => (φ.hom.app x).app y ▷ e.obj z ≫ (φ.hom.app (x ⊗ y)).app z ≫
      e.map (α_ x y z).hom)
    (fun x => (α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ (φ.hom.app y).app z ≫
      (φ.hom.app x).app (y ⊗ z))
    (fun f => PrTensorLemmas.assoc_left_natural₁ hl f _ _)
    (fun f => PrTensorLemmas.assoc_right_natural₁ hl f _ _) (fun p => h₂ p y z) x

include hT he hφ in
/-- The comparison `e x ⊗ e y ≅ e (x ⊗ y)` is left unital. -/
theorem tensorator_left_unitality (x : E.carrier) :
    (λ_ (e.obj x)).hom =
      (PrTensorLemmas.pureUnitIso T T' i).hom ▷ e.obj x ≫ (φ.hom.app (𝟙_ E.carrier)).app x ≫
        e.map (λ_ x).hom := by
  have hl : ∀ {x x' : E.carrier} (f : x ⟶ x') (y : E.carrier),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr : ∀ (x : E.carrier) {y y' : E.carrier} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  exact eq_of_eq_on_pureTensors hT (G := e ⋙ tensorLeft (𝟙_ E'.carrier)) (G' := e)
    (rexFunctors_comp k _ he (E'.tensor_bilinear.1 _)) he (fun x => (λ_ (e.obj x)).hom)
    (fun x => (PrTensorLemmas.pureUnitIso T T' i).hom ▷ e.obj x ≫
      (φ.hom.app (𝟙_ E.carrier)).app x ≫ e.map (λ_ x).hom)
    (fun f => leftUnitor_naturality (e.map f))
    (fun {x y} f => by
      change 𝟙_ E'.carrier ◁ e.map f ≫ (PrTensorLemmas.pureUnitIso T T' i).hom ▷ e.obj y ≫
        (φ.hom.app (𝟙_ E.carrier)).app y ≫ e.map (λ_ y).hom =
          ((PrTensorLemmas.pureUnitIso T T' i).hom ▷ e.obj x ≫ (φ.hom.app (𝟙_ E.carrier)).app x ≫
            e.map (λ_ x).hom) ≫ e.map f
      rw [whisker_exchange_assoc, reassoc_of% (hr (𝟙_ E.carrier) f), ← e.map_comp,
        leftUnitor_naturality, e.map_comp]
      simp only [Category.assoc])
    (fun p => PrTensorLemmas.left_unitality_of_pureTensorIso T T' i
      (fun x y => (φ.hom.app x).app y) hφ hl p) x

include hT he hφ in
/-- The comparison `e x ⊗ e y ≅ e (x ⊗ y)` is right unital. -/
theorem tensorator_right_unitality (x : E.carrier) :
    (ρ_ (e.obj x)).hom =
      e.obj x ◁ (PrTensorLemmas.pureUnitIso T T' i).hom ≫ (φ.hom.app x).app (𝟙_ E.carrier) ≫
        e.map (ρ_ x).hom := by
  have hl : ∀ {x x' : E.carrier} (f : x ⟶ x') (y : E.carrier),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr : ∀ (x : E.carrier) {y y' : E.carrier} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  exact eq_of_eq_on_pureTensors hT (G := e ⋙ tensorRight (𝟙_ E'.carrier)) (G' := e)
    (rexFunctors_comp k _ he (E'.tensor_bilinear.2 _)) he (fun x => (ρ_ (e.obj x)).hom)
    (fun x => e.obj x ◁ (PrTensorLemmas.pureUnitIso T T' i).hom ≫
      (φ.hom.app x).app (𝟙_ E.carrier) ≫ e.map (ρ_ x).hom)
    (fun f => rightUnitor_naturality (e.map f))
    (fun {x y} f => by
      change e.map f ▷ 𝟙_ E'.carrier ≫ e.obj y ◁ (PrTensorLemmas.pureUnitIso T T' i).hom ≫
        (φ.hom.app y).app (𝟙_ E.carrier) ≫ e.map (ρ_ y).hom =
          (e.obj x ◁ (PrTensorLemmas.pureUnitIso T T' i).hom ≫
            (φ.hom.app x).app (𝟙_ E.carrier) ≫ e.map (ρ_ x).hom) ≫ e.map f
      rw [← whisker_exchange_assoc, reassoc_of% (hl f (𝟙_ E.carrier)), ← e.map_comp,
        rightUnitor_naturality, e.map_comp]
      simp only [Category.assoc])
    (fun p => PrTensorLemmas.right_unitality_of_pureTensorIso T T' i
      (fun x y => (φ.hom.app x).app y) hφ hr p) x

end Coherence

include hT he in
/-- The tensor structure of a product of tensor categories is unique: for monoidal functors of two
variables `T` and `T'` of which `T` exhibits a Deligne–Kelly product, a right exact functor `e` with
an isomorphism `i : T ⋙ e ≅ T'` has a monoidal structure for which `i` is monoidal. -/
theorem exists_monoidal_isMonoidal : ∃ _ : e.Monoidal, NatTrans.IsMonoidal i.hom := by
  obtain ⟨φ, hφ⟩ := exists_tensorator T T' hT he i
  let m : e.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := PrTensorLemmas.pureUnitIso T T' i
      μIso := fun x y => (φ.app x).app y
      μIso_hom_natural_left := fun f y =>
        congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
      μIso_hom_natural_right := fun x g => (φ.hom.app x).naturality g
      associativity := tensorator_associativity T T' hT he i φ hφ
      left_unitality := tensorator_left_unitality T T' hT he i φ hφ
      right_unitality := tensorator_right_unitality T T' hT he i φ hφ }
  refine ⟨m, ?_, fun p q => ?_⟩
  · change ((PrTensorLemmas.pureUnitIso T T' i).hom ≫ e.map (ε T)) ≫
      i.hom.app (𝟙_ (A.carrier × B.carrier)) = ε T'
    rw [PrTensorLemmas.pureUnitIso_hom]
    simp only [Category.assoc, Functor.Monoidal.map_η_ε_assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  · change ((φ.hom.app (T.obj p)).app (T.obj q) ≫ e.map (μ T p q)) ≫ i.hom.app (p ⊗ q) =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ μ T' p q
    rw [PrTensorLemmas.comp_map_μ_of_pureTensorIso T T' i (fun x y => (φ.hom.app x).app y) hφ p q]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Monoidal

/-- **The product of two tensor categories is unique**: two presentations of products of the same
tensor categories `A` and `B` are related by an equivalence whose functor is right exact and
monoidal and carries `a ⊠ b` to `a ⊠ b`, by a monoidal isomorphism. -/
theorem exists_monoidal_equivalence {k : Type w} [Field k] {A B E E' : TensorCatC k}
    (T : TensorCatC.Product A B E) (T' : TensorCatC.Product A B E') :
    ∃ (e : E.carrier ≌ E'.carrier) (_ : e.functor.Monoidal)
      (i : T.functor ⋙ e.functor ≅ T'.functor),
      IsRightExactLinear k e.functor ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨e, he, ⟨i⟩⟩ :=
    exists_equivalence_of_pairs T.isDeligneKellyProduct T'.isDeligneKellyProduct
  obtain ⟨m, hm⟩ :=
    exists_monoidal_isMonoidal T.functor T'.functor T.isDeligneKellyProduct he i
  exact ⟨e, m, i, he, hm⟩

end Checks.TensorCatC
