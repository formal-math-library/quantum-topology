import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.CommAlgebra.PolynomialTheory

/-!
# Commutative algebras as product-preserving presheaves of sets on polynomial algebras

A presheaf of sets on the category of polynomial algebras in finitely many variables that takes
the algebra in no variables to a point and coproducts to products is the presheaf of algebra maps
into one commutative algebra, functorially.

## Main results

* `DerivedGeometry.AlgebraPresheaf.points`: the presheaf of algebra maps.
* `DerivedGeometry.AlgebraPresheaf.toPresheaves_isEquivalence`: the equivalence.
-/

universe u

open CategoryTheory Opposite MvPolynomial CommAlgCat.PolynomialTheory

noncomputable section

namespace DerivedGeometry

namespace AlgebraPresheaf

variable (k : Type u) [CommRing k]

/-- The commutative algebras that are isomorphic to polynomial algebras in finitely many
variables. -/
def polyClass : ObjectProperty (CommAlgCat.{u} k) :=
  fun B => ∃ n : ℕ, Nonempty (poly k n ≅ B)

/-- The class contains the polynomial algebras and nothing else up to isomorphism. -/
theorem isPolynomialClass : IsPolynomialClass (polyClass k) :=
  ⟨fun n => ⟨n, ⟨Iso.refl _⟩⟩, fun h => h⟩

/-- Polynomial algebras given by their number of variables, as commutative algebras. -/
def toPolyClass : PolynomialAlgebraCat k ⥤ (polyClass k).FullSubcategory where
  obj R := ⟨poly k R.arity, R.arity, ⟨Iso.refl _⟩⟩
  map f := ObjectProperty.homMk (CommAlgCat.ofHom f)

instance : (toPolyClass k).Faithful where
  map_injective {R S} _ _ h :=
    congrArg (fun φ : (toPolyClass k).obj R ⟶ (toPolyClass k).obj S => φ.hom.hom) h

instance : (toPolyClass k).Full where
  map_surjective φ := ⟨φ.hom.hom, rfl⟩

instance : (toPolyClass k).EssSurj where
  mem_essImage B :=
    let ⟨n, ⟨e⟩⟩ := B.property
    ⟨⟨n⟩, ⟨(polyClass k).isoMk e⟩⟩

instance : (toPolyClass k).IsEquivalence where

/-- The presheaf of algebra maps from polynomial algebras into a commutative algebra. -/
def points : CommAlgCat.{u} k ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u where
  obj A :=
    { obj := fun R => R.unop.Ring →ₐ[k] A
      map := fun f => ↾fun φ => φ.comp f.unop }
  map g := { app := fun R => ↾fun φ => g.hom.comp φ }

/-- Restriction of presheaves along the polynomial algebras given by their numbers of variables. -/
abbrev restriction :
    ((polyClass k).FullSubcategoryᵒᵖ ⥤ Type u) ⥤
      (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u :=
  (Functor.whiskeringLeft _ _ _).obj (toPolyClass k).op

/-- The presheaf of algebra maps is the restricted Yoneda presheaf. -/
def restrictedYonedaIso : restrictedYoneda (polyClass k) ⋙ restriction k ≅ points k :=
  NatIso.ofComponents (fun A => NatIso.ofComponents
    (fun R => Equiv.toIso
      { toFun := fun φ : poly k R.unop.arity ⟶ A => φ.hom
        invFun := fun φ => CommAlgCat.ofHom φ
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun _ => rfl) fun _ => rfl

instance : (points k).Faithful :=
  have := restrictedYoneda_faithful (isPolynomialClass k)
  Functor.Faithful.of_iso (restrictedYonedaIso k)

instance : (points k).Full :=
  have := restrictedYoneda_full (isPolynomialClass k)
  Functor.Full.of_iso (restrictedYonedaIso k)

/-- A presheaf of sets on polynomial algebras preserves finite products: it takes the algebra in
no variables to a point and coproducts to products. -/
def IsProductPreserving : ObjectProperty ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) := fun F =>
  Nonempty (Unique (F.obj (op ⟨0⟩))) ∧ ∀ R S : PolynomialAlgebraCat k,
    Function.Bijective fun x : F.obj (op (R.sum S)) =>
      (F.map (R.inl S).op x, F.map (R.inr S).op x)

variable {k}

/-- The presheaf of algebra maps preserves finite products. -/
theorem isProductPreserving_points (A : CommAlgCat.{u} k) :
    IsProductPreserving k ((points k).obj A) :=
  ⟨⟨{ default := MvPolynomial.aeval fun i : Fin 0 => i.elim0
      uniq := fun _ => MvPolynomial.algHom_ext fun i => i.elim0 }⟩,
    fun R S => bijective_restrict A R S⟩

/-- The map that picks a variable. -/
def pick {n : ℕ} (i : Fin n) : (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨n⟩ :=
  MvPolynomial.aeval fun _ => X i

/-- The variables of the first summand of a coproduct. -/
theorem pick_comp_inl {R S : PolynomialAlgebraCat k} (i : Fin R.arity) :
    pick i ≫ R.inl S = pick (Fin.castAdd S.arity i) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  change rename (Fin.castAdd S.arity) (aeval (fun _ => X i) (X j)) = aeval (fun _ => X _) (X j)
  rw [aeval_X, aeval_X]
  exact rename_X _ _

/-- The variables of the second summand of a coproduct. -/
theorem pick_comp_inr {R S : PolynomialAlgebraCat k} (i : Fin S.arity) :
    pick i ≫ R.inr S = pick (Fin.natAdd R.arity i) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  change rename (Fin.natAdd R.arity) (aeval (fun _ => X i) (X j)) = aeval (fun _ => X _) (X j)
  rw [aeval_X, aeval_X]
  exact rename_X _ _

/-- A product-preserving presheaf takes the algebra in `n` variables to the `n`-th power of its
value on one variable. -/
theorem IsProductPreserving.bijective_pick {F : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u}
    (hF : IsProductPreserving k F) (n : ℕ) :
    Function.Bijective fun (x : F.obj (op ⟨n⟩)) (i : Fin n) => F.map (pick i).op x := by
  induction n with
  | zero =>
    obtain ⟨u⟩ := hF.1
    exact ⟨fun x y _ => (u.uniq x).trans (u.uniq y).symm,
      fun a => ⟨u.default, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    have hb := hF.2 ⟨n⟩ ⟨1⟩
    have h0 : pick (k := k) (0 : Fin 1) = 𝟙 _ := MvPolynomial.algHom_ext fun j => by
      rw [Subsingleton.elim j 0]
      exact aeval_X _ _
    have hl : ∀ (x : F.obj (op ⟨n + 1⟩)) (i : Fin n), F.map (pick (Fin.castAdd 1 i)).op x =
        F.map (pick i).op
          (F.map ((⟨n⟩ : PolynomialAlgebraCat k).inl ⟨1⟩).op x) := fun x i => by
      rw [← pick_comp_inl (S := (⟨1⟩ : PolynomialAlgebraCat k)), op_comp, Functor.map_comp]
      rfl
    have hr : ∀ (x : F.obj (op ⟨n + 1⟩)), F.map (pick (Fin.natAdd n (0 : Fin 1))).op x =
        F.map ((⟨n⟩ : PolynomialAlgebraCat k).inr ⟨1⟩).op x := fun x => by
      rw [← pick_comp_inr (R := (⟨n⟩ : PolynomialAlgebraCat k)), h0, Category.id_comp]
    refine ⟨fun x y h => hb.1 (Prod.ext (ih.1 (funext fun i => ?_)) ?_), fun a => ?_⟩
    · exact (hl x i).symm.trans ((congrFun h _).trans (hl y i))
    · exact (hr x).symm.trans ((congrFun h _).trans (hr y))
    · obtain ⟨y, hy⟩ := ih.2 fun i => a (Fin.castAdd 1 i)
      obtain ⟨x, hx⟩ := hb.2 (y, a (Fin.natAdd n 0))
      refine ⟨x, funext fun i => i.addCases (fun j => ?_) fun j => ?_⟩
      · exact (hl x j).trans ((congrArg (fun z => F.map (pick j).op z.1) hx).trans (congrFun hy j))
      · rw [Subsingleton.elim j 0]
        exact (hr x).trans (congrArg Prod.snd hx)

/-- Every product-preserving presheaf is the presheaf of maps into a commutative algebra. -/
theorem exists_points_iso {F : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u}
    (hF : IsProductPreserving k F) :
    ∃ A : CommAlgCat.{u} k, Nonempty ((points k).obj A ≅ F) := by
  let F' := (restriction k).objPreimage F
  let e : (restriction k).obj F' ≅ F := (restriction k).objObjPreimageIso F
  have hP := isPolynomialClass k
  have hF' : IsProductive hP F' := by
    intro n
    have hpick : ∀ i : Fin n, (toPolyClass k).map (pick i) =
        pointHom hP (B := polyObj hP n) (X i) := fun i => rfl
    have h : (fun (x : F'.obj (op (polyObj hP n))) (i : Fin n) => coord hP F' x (X i)) =
        (fun a i => (e.app (op ⟨1⟩)).inv (a i)) ∘
          (fun (y : F.obj (op ⟨n⟩)) (i : Fin n) => F.map (pick i).op y) ∘
            fun x => (e.app (op ⟨n⟩)).hom x := by
      funext x i
      have hn := ConcreteCategory.congr_hom (e.hom.naturality (pick (k := k) i).op) x
      refine ((e.app (op ⟨1⟩)).toEquiv.symm_apply_apply _).symm.trans ?_
      exact congrArg (e.app (op ⟨1⟩)).inv hn
    rw [h]
    exact ((Equiv.piCongrRight fun _ => (e.app (op ⟨1⟩)).toEquiv.symm).bijective.comp
      (hF.bijective_pick n)).comp (e.app (op ⟨n⟩)).toEquiv.bijective
  exact ⟨algebraOf hP hF', ⟨((restrictedYonedaIso k).app _).symm ≪≫
    (restriction k).mapIso (isoRestrictedYoneda hP hF').symm ≪≫ e⟩⟩

variable (k)

/-- Commutative algebras, as product-preserving presheaves of sets. -/
def toPresheaves : CommAlgCat.{u} k ⥤ (IsProductPreserving k).FullSubcategory :=
  (IsProductPreserving k).lift (points k) isProductPreserving_points

/-- Commutative algebras are equivalent to the product-preserving presheaves of sets on
polynomial algebras. -/
theorem toPresheaves_isEquivalence : (toPresheaves k).IsEquivalence where
  faithful := inferInstanceAs ((IsProductPreserving k).lift (points k) _).Faithful
  full := inferInstanceAs ((IsProductPreserving k).lift (points k) _).Full
  essSurj := ⟨fun F =>
    let ⟨A, ⟨i⟩⟩ := exists_points_iso F.property
    ⟨A, ⟨(IsProductPreserving k).isoMk i⟩⟩⟩

end AlgebraPresheaf

end DerivedGeometry

end
