import Canon.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic

universe w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory.Limits.Sanity

variable {C : Type u} [Category.{v} C]

/-- The copower of an object by the empty set is initial. -/
noncomputable def copowerEmptyIsInitial (A : C) [HasCoproduct fun _ : PEmpty.{w + 1} => A] :
    IsInitial (copower PEmpty.{w + 1} A) :=
  IsInitial.ofUniqueHom (fun _ => Sigma.desc fun e => e.elim)
    (fun _ _ => Sigma.hom_ext _ _ fun e => e.elim)

/-- Degenerate case: the copower of `A` by the empty set is an initial object. -/
theorem copower_empty_isInitial (A : C) [HasCoproduct fun _ : PEmpty.{w + 1} => A] :
    Nonempty (IsInitial (copower PEmpty.{w + 1} A)) :=
  ⟨copowerEmptyIsInitial A⟩

/-- The copower of `A` by a one-point set is isomorphic to `A`. -/
theorem copower_punit_iso (A : C) [HasCoproduct fun _ : PUnit.{w + 1} => A] :
    Nonempty (copower PUnit.{w + 1} A ≅ A) :=
  ⟨{ hom := Sigma.desc fun _ => 𝟙 A
     inv := Sigma.ι (fun _ : PUnit.{w + 1} => A) PUnit.unit
     hom_inv_id := Sigma.hom_ext _ _ fun ⟨⟩ => by simp }⟩

/-- In the category of types, the copower `S · A` is the product set `S × A`. -/
theorem copower_types_iso (S A : Type u) : Nonempty (copower S A ≅ (S × A)) :=
  ⟨Types.coproductIso (fun _ : S => A) ≪≫ (Equiv.sigmaEquivProd S A).toIso⟩

/-- Agreement with Mathlib: the copower is the value of the bifunctor `sigmaConst`. -/
theorem sigmaConst_obj_obj [HasCoproducts.{w} C] (S : Type w) (A : C) :
    (sigmaConst.obj A).obj S = copower S A :=
  rfl

/-- The power of an object by the empty set is terminal. -/
noncomputable def powerEmptyIsTerminal (A : C) [HasProduct fun _ : PEmpty.{w + 1} => A] :
    IsTerminal (power PEmpty.{w + 1} A) :=
  IsTerminal.ofUniqueHom (fun _ => Pi.lift fun e => e.elim)
    (fun _ _ => Pi.hom_ext _ _ fun e => e.elim)

/-- Degenerate case: the power of `A` by the empty set is a terminal object. -/
theorem power_empty_isTerminal (A : C) [HasProduct fun _ : PEmpty.{w + 1} => A] :
    Nonempty (IsTerminal (power PEmpty.{w + 1} A)) :=
  ⟨powerEmptyIsTerminal A⟩

/-- The power of `A` by a one-point set is isomorphic to `A`. -/
theorem power_punit_iso (A : C) [HasProduct fun _ : PUnit.{w + 1} => A] :
    Nonempty (power PUnit.{w + 1} A ≅ A) :=
  ⟨{ hom := Pi.π (fun _ : PUnit.{w + 1} => A) PUnit.unit
     inv := Pi.lift fun _ => 𝟙 A
     hom_inv_id := Pi.hom_ext _ _ fun ⟨⟩ => by simp }⟩

/-- In the category of types, the power `A ^ S` is the function set `S → A`. -/
theorem power_types_iso (S A : Type u) : Nonempty (power S A ≅ (S → A)) :=
  ⟨Types.productIso (fun _ : S => A)⟩

/-- Agreement with Mathlib: the power is the value of the bifunctor `piConst`. -/
theorem piConst_obj_obj [HasProducts.{w} C] (S : Type w) (A : C) :
    (piConst.obj A).obj (op S) = power S A :=
  rfl

/-- The copower `S · A` represents `B ↦ (S → (A ⟶ B))`: a bijection natural in `B`, under the one
coproduct that `copower` asks for.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Ramero, ∞-Categories and Homotopical Algebra, 1.2.14.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copow_repr (S : Type w) (A : C) [HasCoproduct fun _ : S => A] :
    ∃ e : ∀ B : C, (copower S A ⟶ B) ≃ (S → (A ⟶ B)),
      ∀ (B B' : C) (g : copower S A ⟶ B) (f : B ⟶ B'),
        e B' (g ≫ f) = fun s => e B g s ≫ f :=
  ⟨fun B =>
    { toFun := fun g s => Sigma.ι (fun _ : S => A) s ≫ g
      invFun := fun h => Sigma.desc h
      left_inv := fun g => Sigma.hom_ext _ _ fun s => by simp
      right_inv := fun h => funext fun s => by simp },
   fun B B' g f => funext fun s => by simp⟩

/-- Agreement with Mathlib: with all `v`-small coproducts, the copower bifunctor is a left
adjoint to `coyoneda.obj (op A)` (Mathlib's `sigmaConstAdj`).
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copower_sigmaConstAdj [HasCoproducts.{v} C] (A : C) :
    Nonempty (sigmaConst.obj A ⊣ coyoneda.obj (op A)) :=
  ⟨sigmaConstAdj A⟩

/-- The product bifunctor `(S, A) ↦ S × A` on types. -/
def typesProdBifunctor : Type u ⥤ Type u ⥤ Type u where
  obj S :=
    { obj A := S × A
      map g := ↾(Prod.map id g) }
  map f := { app A := ↾(Prod.map f id) }

/-- In the category of types the copower bifunctor `sigmaConst.flip` is the product bifunctor,
naturally in both the set and the object. -/
noncomputable def copowerTypesNatIso : (sigmaConst.{u}).flip ≅ typesProdBifunctor.{u} :=
  NatIso.ofComponents
    (fun S => NatIso.ofComponents
      (fun A => Types.coproductIso.{u, u} (fun _ : S => A) ≪≫ (Equiv.sigmaEquivProd S A).toIso)
      (fun g => Sigma.hom_ext _ _ fun s => by
        ext x
        simp [sigmaConst, typesProdBifunctor]))
    (fun f => by
      ext A : 2
      refine Sigma.hom_ext _ _ fun s => ?_
      ext x
      simp [sigmaConst, typesProdBifunctor])

/-- In the category of types, `copower S A ≅ S × A`, naturally in `S` and `A`: the copower
bifunctor is naturally isomorphic to the product bifunctor, and the component at `(S, A)` is an
isomorphism `copower S A ≅ S × A`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copow_nat :
    Nonempty ((sigmaConst.{u}).flip ≅ typesProdBifunctor.{u}) ∧
      ∀ S A : Type u, (sigmaConst.flip.obj S).obj A = copower S A :=
  ⟨⟨copowerTypesNatIso⟩, fun _ _ => rfl⟩

/-- The binary cofan `copower S A → copower (S ⊕ T) A ← copower T A` of the summand inclusions. -/
noncomputable def copowerSumCofan (S T : Type w) (A : C) [HasCoproduct fun _ : S ⊕ T => A]
    [HasCoproduct fun _ : S => A] [HasCoproduct fun _ : T => A] :
    BinaryCofan (copower S A) (copower T A) :=
  BinaryCofan.mk (P := copower (S ⊕ T) A)
    (Sigma.desc (f := fun _ : S => A) fun s => Sigma.ι (fun _ : S ⊕ T => A) (Sum.inl s))
    (Sigma.desc (f := fun _ : T => A) fun t => Sigma.ι (fun _ : S ⊕ T => A) (Sum.inr t))

/-- The copower by a disjoint union is a coproduct of the copowers. -/
noncomputable def copowerSumCofanIsColimit (S T : Type w) (A : C)
    [HasCoproduct fun _ : S ⊕ T => A] [HasCoproduct fun _ : S => A]
    [HasCoproduct fun _ : T => A] : IsColimit (copowerSumCofan S T A) :=
  BinaryCofan.isColimitMk (W := copower (S ⊕ T) A)
    (inl := Sigma.desc (f := fun _ : S => A) fun s => Sigma.ι (fun _ : S ⊕ T => A) (Sum.inl s))
    (inr := Sigma.desc (f := fun _ : T => A) fun t => Sigma.ι (fun _ : S ⊕ T => A) (Sum.inr t))
    (fun c => Sigma.desc (f := fun _ : S ⊕ T => A)
      (Sum.elim (fun s => Sigma.ι (fun _ : S => A) s ≫ c.inl)
        (fun t => Sigma.ι (fun _ : T => A) t ≫ c.inr)))
    (fun c => Sigma.hom_ext _ _ fun s => by simp)
    (fun c => Sigma.hom_ext _ _ fun t => by simp)
    (fun c m h1 h2 => Sigma.hom_ext (f := fun _ : S ⊕ T => A) _ _ fun x => by
      cases x with
      | inl s => simp [← h1]
      | inr t => simp [← h2])

/-- The copower by a disjoint union is the binary coproduct of the copowers. -/
noncomputable def copowerSumIso (S T : Type w) (A : C) [HasCoproduct fun _ : S ⊕ T => A]
    [HasCoproduct fun _ : S => A] [HasCoproduct fun _ : T => A]
    [HasBinaryCoproduct (copower S A) (copower T A)] :
    copower (S ⊕ T) A ≅ copower S A ⨿ copower T A :=
  (colimit.isoColimitCocone ⟨_, copowerSumCofanIsColimit S T A⟩).symm

/-- The copower bifunctor `Set × C → C` is `sigmaConst.flip : Type w ⥤ C ⥤ C` (covariant in
both variables, by its type), its value at `(S, A)` is `copower S A`, and `copower (S ⊕ T) A`
is a coproduct `copower S A ⨿ copower T A` (a colimit binary cofan of the two copowers; with a
chosen binary coproduct this is the isomorphism `copowerSumIso`).
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Loregian, Coend calculus, arXiv:1501.02503.
See more: Dugger, A primer on homotopy colimits, §13.1, unnumbered.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copow_sum [HasCoproducts.{w} C] (S T : Type w) (A : C) :
    (sigmaConst.flip.obj S).obj A = copower S A ∧
      Nonempty (IsColimit (copowerSumCofan S T A)) :=
  ⟨rfl, ⟨copowerSumCofanIsColimit S T A⟩⟩

/-- The power `A ^ S` represents `B ↦ (S → (B ⟶ A))`: a bijection natural in `B`, under the one
product that `power` asks for.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Ramero, ∞-Categories and Homotopical Algebra, 1.2.14.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem pow_repr (S : Type w) (A : C) [HasProduct fun _ : S => A] :
    ∃ e : ∀ B : C, (B ⟶ power S A) ≃ (S → (B ⟶ A)),
      ∀ (B B' : C) (f : B' ⟶ B) (g : B ⟶ power S A),
        e B' (f ≫ g) = fun s => f ≫ e B g s :=
  ⟨fun B =>
    { toFun := fun g s => g ≫ Pi.π (fun _ : S => A) s
      invFun := fun h => Pi.lift h
      left_inv := fun g => Pi.hom_ext _ _ fun s => by simp
      right_inv := fun h => funext fun s => by simp },
   fun B B' f g => funext fun s => by simp⟩

/-- Agreement with Mathlib: with all `v`-small products, `(piConst.obj A).rightOp` is a left
adjoint to `yoneda.obj A` (Mathlib's `piConstAdj`).
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem power_piConstAdj [HasProducts.{v} C] (A : C) :
    Nonempty ((piConst.obj A).rightOp ⊣ yoneda.obj A) :=
  ⟨piConstAdj A⟩

/-- The function-type bifunctor `(S, A) ↦ (S → A)` on types, contravariant in `S`. -/
def typesHomBifunctor : (Type u)ᵒᵖ ⥤ Type u ⥤ Type u where
  obj S :=
    { obj A := unop S → A
      map g := ↾fun φ => g ∘ φ }
  map f := { app A := ↾fun φ => φ ∘ f.unop }

/-- In the category of types the power bifunctor `piConst.flip` is the function-type bifunctor,
naturally in both the set and the object. -/
noncomputable def powerTypesNatIso : (piConst.{u}).flip ≅ typesHomBifunctor.{u} :=
  NatIso.ofComponents
    (fun S => NatIso.ofComponents (fun A => Types.productIso.{u, u} (fun _ : unop S => A))
      (fun g => by
        ext x
        funext s
        have h := ConcreteCategory.congr_hom (Pi.map_π (fun _ : unop S => g) s) x
        simp only [types_comp_apply] at h
        simp [piConst, typesHomBifunctor, h]))
    (fun {S T} f => by
      ext A : 2
      have key : Pi.map' (f := fun _ : unop S => A) (g := fun _ : unop T => A) f.unop
            (fun _ => 𝟙 A) ≫ (Types.productIso.{u, u} fun _ : unop T => A).hom =
          (Types.productIso.{u, u} fun _ : unop S => A).hom ≫ ↾fun φ => φ ∘ f.unop := by
        ext x t
        have h := ConcreteCategory.congr_hom
          (Pi.map'_comp_π (f := fun _ : unop S => A) (g := fun _ : unop T => A) f.unop
            (fun _ => 𝟙 A) t) x
        simp only [types_comp_apply, types_id_apply] at h
        simp [h]
      exact key)

/-- In the category of types, `power S A ≅ (S → A)`, naturally in `S` (contravariantly) and `A`:
the power bifunctor is naturally isomorphic to the function-type bifunctor, and its value at
`(S, A)` is `power S A`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem pow_nat :
    Nonempty ((piConst.{u}).flip ≅ typesHomBifunctor.{u}) ∧
      ∀ S A : Type u, (piConst.flip.obj (op S)).obj A = power S A :=
  ⟨⟨powerTypesNatIso⟩, fun _ _ => rfl⟩

/-- Maps into a power are maps out of the copower: `(B ⟶ A ^ S) ≃ (S · B ⟶ A)`. -/
noncomputable def powerHomEquivCopowerHom (S : Type w) (A B : C) [HasProduct fun _ : S => A]
    [HasCoproduct fun _ : S => B] : (B ⟶ power S A) ≃ (copower S B ⟶ A) where
  toFun g := Sigma.desc fun s => g ≫ Pi.π (fun _ : S => A) s
  invFun h := Pi.lift fun s => Sigma.ι (fun _ : S => B) s ≫ h
  left_inv g := Pi.hom_ext _ _ fun s => by simp
  right_inv h := Sigma.hom_ext _ _ fun s => by simp

/-- `(B ⟶ power S A) ≃ (copower S B ⟶ A)` whenever both the power and the copower exist.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Ramero, ∞-Categories and Homotopical Algebra, 1.2.14.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem pow_copow_hom (S : Type w) (A B : C) [HasProduct fun _ : S => A]
    [HasCoproduct fun _ : S => B] : Nonempty ((B ⟶ power S A) ≃ (copower S B ⟶ A)) :=
  ⟨powerHomEquivCopowerHom S A B⟩

/-- The free `BG`-diagram on `X`: the group `G` acts on the copower `G · X` by left translation
of the summands; `g` sends the summand `h` to the summand `g * h`.
See more: Dugger, A primer on homotopy colimits, §14.12, p. 62.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
noncomputable def freeBGAct (G : Type w) [Group G] (X : C) [HasCoproduct fun _ : G => X] (g : G) :
    copower G X ⟶ copower G X :=
  Sigma.desc fun h => Sigma.ι (fun _ : G => X) (g * h)

/-- The unit of `G` acts trivially on the free `BG`-diagram. -/
theorem freeBGAct_one (G : Type w) [Group G] (X : C) [HasCoproduct fun _ : G => X] :
    freeBGAct G X 1 = 𝟙 (copower G X) :=
  Sigma.hom_ext _ _ fun h => by simp [freeBGAct]

/-- The action on the free `BG`-diagram is multiplicative. -/
theorem freeBGAct_mul (G : Type w) [Group G] (X : C) [HasCoproduct fun _ : G => X] (g h : G) :
    freeBGAct G X (g * h) = freeBGAct G X h ≫ freeBGAct G X g :=
  Sigma.hom_ext _ _ fun k => by simp [freeBGAct, mul_assoc]

/-- Dugger's free `BG`-diagram `G ⊗ X`, as a functor `BG ⥤ C`. -/
noncomputable def freeBGDiagram (G : Type w) [Group G] (X : C) [HasCoproduct fun _ : G => X] :
    SingleObj G ⥤ C where
  obj _ := copower G X
  map g := freeBGAct G X g
  map_id _ := freeBGAct_one G X
  map_comp f g := freeBGAct_mul G X g f

/-- The value of the free `BG`-diagram `G ⊗ X` is the copower of `X` by the underlying set of `G`.
See more: Dugger, A primer on homotopy colimits, §14.12, p. 62.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem freeBGDiagram_obj (G : Type w) [Group G] (X : C) [HasCoproduct fun _ : G => X] :
    (freeBGDiagram G X).obj (SingleObj.star G) = copower G X :=
  rfl

/-- Dugger's co-free diagram `CF_i(A) : I ⥤ C`, `j ↦ A ^ I(j, i)`. -/
noncomputable def coFreeDiagram {I : Type w} [SmallCategory I] [HasProducts.{w} C] (i : I)
    (A : C) : I ⥤ C :=
  (yoneda.obj i).rightOp ⋙ piConst.obj A

/-- The value at `j` of Dugger's co-free diagram `CF_i(A)` is the power of `A` by `I(j, i)`.
See more: Dugger, A primer on homotopy colimits, §13.1, p. 54.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem coFreeDiagram_obj {I : Type w} [SmallCategory I] [HasProducts.{w} C] (i j : I) (A : C) :
    (coFreeDiagram i A).obj j = power (j ⟶ i) A :=
  rfl

/-- The power `m ^ A` of an object of a locally small category by a set is its cotensor over
`Set`: `(B ⟶ m ^ A) ≃ (A → (B ⟶ m))`.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.6.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Ramero, ∞-Categories and Homotopical Algebra, 1.2.14.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
noncomputable def powerCotensorEquiv [HasProducts.{v} C] (A : Type v) (m B : C) :
    (B ⟶ power A m) ≃ (A → (B ⟶ m)) where
  toFun g a := g ≫ Pi.π (fun _ : A => m) a
  invFun h := Pi.lift h
  left_inv g := Pi.hom_ext _ _ fun a => by simp
  right_inv h := funext fun a => by simp

/-- The homeomorphism `Σ (_ : X), Y ≃ₜ X × Y`, `X` discrete. -/
def sigmaConstHomeoProd (X : Type) (Y : TopCat.{0}) :
    (Σ _ : X, Y) ≃ₜ (TopCat.discrete.obj X) × Y where
  toFun p := (p.1, p.2)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id
  continuous_invFun := continuous_prod_of_discrete_left.mpr fun a =>
    continuous_sigmaMk (σ := fun _ : X => (Y : Type)) (i := a)

/-- The copower `X · ∆n` in `Top` of a set by the topological `n`-simplex is the product
`X × ∆n`, the set `X` given the discrete topology.
Original citation: Riehl, Categorical Homotopy Theory, §1.5.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 2.3, Example
2.4.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
noncomputable def copowerSimplexIso (X : Type) (n : ℕ) :
    copower X (SimplexCategory.toTop.obj (SimplexCategory.mk n)) ≅
      (TopCat.discrete.obj X ⨯ SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
  TopCat.sigmaIsoSigma.{0, 0} (fun _ : X => SimplexCategory.toTop.obj (SimplexCategory.mk n)) ≪≫
    TopCat.isoOfHomeo
      (X := TopCat.of (Σ _ : X, SimplexCategory.toTop.obj (SimplexCategory.mk n)))
      (Y := TopCat.of (TopCat.discrete.obj X × SimplexCategory.toTop.obj (SimplexCategory.mk n)))
      (sigmaConstHomeoProd X _) ≪≫
    (TopCat.prodIsoProd _ _).symm

/-- Model: the copower `X · ∆n` in `Top` at the set `X = Fin 2` and `n = 1` (two points, the
interval): it is the product `X × ∆1`, the set `X` discrete.
Original citation: Riehl, Categorical Homotopy Theory, §1.5.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 2.3, Example
2.4.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem simplex_model :
    Nonempty (copower (Fin 2) (SimplexCategory.toTop.obj (SimplexCategory.mk 1)) ≅
      (TopCat.discrete.obj (Fin 2) ⨯ SimplexCategory.toTop.obj (SimplexCategory.mk 1))) :=
  ⟨copowerSimplexIso (Fin 2) 1⟩

/-- Model: the free `BG`-diagram `G ⊗ X` in `Type`, at the group `G = ℤ/2` (written
multiplicatively) and `X = Bool`: its value is the copower `G · Bool`, and the generator of `G`
does not act as the identity on it (the action is free, not trivial).
See more: Dugger, A primer on homotopy colimits, §14.12, p. 62.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem freeBG_model :
    (freeBGDiagram (Multiplicative (ZMod 2)) Bool).obj (SingleObj.star _) =
        copower (Multiplicative (ZMod 2)) Bool ∧
      freeBGAct (Multiplicative (ZMod 2)) Bool (Multiplicative.ofAdd 1) ≠
        𝟙 (copower (Multiplicative (ZMod 2)) Bool) := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 := congrArg (fun φ => Sigma.ι (fun _ : Multiplicative (ZMod 2) => Bool) 1 ≫ φ ≫
    (Types.coproductIso (fun _ : Multiplicative (ZMod 2) => Bool)).hom) h
  simp only [freeBGAct, Sigma.ι_desc_assoc, Category.id_comp, mul_one,
    Types.coproductIso_ι_comp_hom] at h1
  have h2 := ConcreteCategory.congr_hom h1 true
  have h3 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Sigma.fst h2
  rw [ofAdd_eq_one] at h3
  exact absurd h3 (by decide)

/-- Model: Dugger's co-free diagram `CF_⋆(Fin 3)` in `Type` on the one-object category of `ℤ/2`
(written multiplicatively): its value at `⋆` is the power of `Fin 3` by the hom-set `I(⋆, ⋆)`, a
set of two elements, and that power has `3 ^ 2 = 9` elements.
See more: Dugger, A primer on homotopy colimits, §13.1, p. 54.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem coFree_model :
    (coFreeDiagram (SingleObj.star (Multiplicative (ZMod 2))) (Fin 3)).obj
        (SingleObj.star (Multiplicative (ZMod 2))) =
      power (SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star (Multiplicative (ZMod 2)))
        (Fin 3) ∧
    Nat.card (power (SingleObj.star (Multiplicative (ZMod 2)) ⟶
      SingleObj.star (Multiplicative (ZMod 2))) (Fin 3)) = 9 := by
  refine ⟨rfl, ?_⟩
  obtain ⟨e⟩ := power_types_iso
    (SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star (Multiplicative (ZMod 2))) (Fin 3)
  rw [Nat.card_congr e.toEquiv]
  show Nat.card (Multiplicative (ZMod 2) → Fin 3) = 9
  rw [Nat.card_congr (Equiv.arrowCongr Multiplicative.toAdd (Equiv.refl (Fin 3)))]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- Model: the power `m ^ A` in the locally small category `Type` (which has products), at the
set `A = Fin 2` and the object `m = Fin 3`, is its cotensor over `Set`:
`(B ⟶ m ^ A) ≃ (A → (B ⟶ m))` for every `B`; and it has `3 ^ 2 = 9` elements.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.7.6.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Example 1.6;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem cotensor_model :
    (∀ B : Type, Nonempty ((B ⟶ power (Fin 2) (Fin 3)) ≃ (Fin 2 → (B ⟶ Fin 3)))) ∧
      Nat.card (power (Fin 2) (Fin 3)) = 9 := by
  refine ⟨fun B => ⟨powerCotensorEquiv (Fin 2) (Fin 3) B⟩, ?_⟩
  obtain ⟨e⟩ := power_types_iso (Fin 2) (Fin 3)
  rw [Nat.card_congr e.toEquiv]
  simp

/-- Worked value: `X · ∆n ≅ X × ∆n` in `Top`, the set `X` discrete.
Original citation: Riehl, Categorical Homotopy Theory, §1.5.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 2.3, Example
2.4.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copow_simplex : ∀ (X : Type) (n : ℕ),
    Nonempty (copower X (SimplexCategory.toTop.obj (SimplexCategory.mk n)) ≅
      (TopCat.discrete.obj X ⨯ SimplexCategory.toTop.obj (SimplexCategory.mk n))) :=
  fun X n => ⟨copowerSimplexIso X n⟩

/-- The copower of a module `X` by the two-element set `ZMod 2` is `X ⊞ X`. -/
noncomputable def copowerZModTwoIso (k : Type u) [Field k] (X : ModuleCat.{u} k) :
    copower (ZMod 2) X ≅ X ⊞ X where
  hom := Sigma.desc fun i => if i = 0 then biprod.inl else biprod.inr
  inv := biprod.desc (Sigma.ι (fun _ : ZMod 2 => X) 0) (Sigma.ι (fun _ : ZMod 2 => X) 1)
  hom_inv_id := Sigma.hom_ext _ _ fun i => by
    by_cases h : i = 0
    · subst h
      simp
    · have h1 : i = 1 := by
        revert i
        decide
      subst h1
      simp [h]
  inv_hom_id := by
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    apply biprod.hom_ext' <;> simp [h1]

/-- Worked value: the free `BZ/2`-diagram on a `k`-vector space `X` is `X ⊕ X`.
See more: Dugger, A primer on homotopy colimits, p. 80.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copow_zmod_two (k : Type u) [Field k] :
    ∀ (X : ModuleCat.{u} k), Nonempty (copower (ZMod 2) X ≅ X ⊞ X) :=
  fun X => ⟨copowerZModTwoIso k X⟩

/-- Worked value: in `Set`, the power of `A` by `S` is the set of functions `S → A`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, §3.1, 'Sets of functions'.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem power_types_worked : ∀ (S A : Type), Nonempty (power S A ≅ (S → A)) :=
  fun S A => power_types_iso S A

/-- Worked value: in `Vect_k`, the power of `V` by a finite set is the direct sum of copies of `V`.
Original citation: Riehl, Categorical Homotopy Theory, §1.2.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 2.3, Example
2.4.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem pow_fintype (k : Type u) [Field k] :
    ∀ (S : Type) [Fintype S] (V : ModuleCat.{u} k), Nonempty (power S V ≅ ⨁ (fun _ : S => V)) :=
  fun _ _ _ => ⟨(biproduct.isoProduct _).symm⟩

/-- In `Type`, the copower of `Bool` by a three-element set has six elements. -/
theorem copower_fin_three_bool_card : Nat.card (copower (Fin 3) Bool) = 6 := by
  obtain ⟨e⟩ := copower_types_iso (Fin 3) Bool
  rw [Nat.card_congr e.toEquiv]
  simp

/-- In `Type`, the power of `Bool` by a three-element set has eight elements. -/
theorem power_fin_three_bool_card : Nat.card (power (Fin 3) Bool) = 8 := by
  obtain ⟨e⟩ := power_types_iso (Fin 3) Bool
  rw [Nat.card_congr e.toEquiv]
  simp

/-- The copower differs from the power: in `Type`, `3 · Bool` (six elements) is not isomorphic to
`Bool ^ 3` (eight elements).
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copow_ne_pow : ¬ Nonempty (copower (Fin 3) Bool ≅ power (Fin 3) Bool) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [copower_fin_three_bool_card, power_fin_three_bool_card] at h
  omega

/-- The power differs from the copower: in `Type`, `Bool ^ 3` is not isomorphic to `3 · Bool`.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem pow_ne_copow : ¬ Nonempty (power (Fin 3) Bool ≅ copower (Fin 3) Bool) :=
  fun ⟨e⟩ => copow_ne_pow ⟨e.symm⟩

/-- In `Type`, the copower of `Fin 3` by the two-element set `Fin 2` has `2 * 3 = 6`
elements: not the `3` of the object itself, nor the `3 ^ 2 = 9` of the power.
Catalogue: ht-not-copower-s-a-of-a-set-by-an-object. -/
theorem copower_test : Nat.card (copower (Fin 2) (Fin 3)) = 6 := by
  obtain ⟨e⟩ := copower_types_iso (Fin 2) (Fin 3)
  rw [Nat.card_congr e.toEquiv]
  simp

/-- In `Type`, the power of `Fin 3` by the two-element set `Fin 2` has `3 ^ 2 = 9`
elements: not the `3` of the object itself, nor the `2 * 3 = 6` of the copower, nor the
`2 ^ 3 = 8` of base and exponent swapped.
Catalogue: ht-not-power-a-s-of-an-object-by-a-set. -/
theorem power_test : Nat.card (power (Fin 2) (Fin 3)) = 9 := by
  obtain ⟨e⟩ := power_types_iso (Fin 2) (Fin 3)
  rw [Nat.card_congr e.toEquiv]
  simp

end CategoryTheory.Limits.Sanity
