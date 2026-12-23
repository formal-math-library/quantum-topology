import Canon.DerivedGeometry.PolynomialTheory
import Canon.Lemmas.CommAlgebra.PolynomialTheory
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Product-preserving presheaves of sets on polynomial algebras

A presheaf of sets on polynomial algebras in finitely many variables that takes the algebra in
no variables to a point and the coproduct of two algebras to a product is the presheaf of
points of a commutative algebra.  This transports `CommAlgCat.PolynomialTheory` to the category
`DerivedGeometry.PolynomialAlgebraCat`.

## Main definitions and results

* `DerivedGeometry.PolynomialAlgebraCat.IsProductive`: the condition on a presheaf.
* `DerivedGeometry.PolynomialAlgebraCat.exists_iso_points`: such a presheaf is one of points.
* `DerivedGeometry.PolynomialAlgebraCat.exists_map_points`: natural maps of presheaves of points
  come from maps of algebras.
-/

universe u

open CategoryTheory Opposite MvPolynomial

namespace DerivedGeometry.PolynomialAlgebraCat

variable {k : Type u} [CommRing k]

/-- A map of presheaves of points, on a point. -/
noncomputable def appPoint {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (α : points (k := k) A ⟶ points B) (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] A) :
    R.Ring →ₐ[k] B :=
  α.app (op R) φ

/-- The morphism from the algebra in one variable that picks an element. -/
noncomputable def pick {R : PolynomialAlgebraCat k} (p : R.Ring) :
    (⟨1⟩ : PolynomialAlgebraCat k) ⟶ R :=
  aeval fun _ : Fin 1 => p

/-- A presheaf of sets on polynomial algebras is productive when it takes the algebra in no
variables to a point and coproducts of two algebras to products. -/
structure IsProductive (G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : Prop where
  /-- The value at the algebra in no variables is a point. -/
  point : Nonempty (Unique (G.obj (op ⟨0⟩)))
  /-- The value at a coproduct is the product of the values. -/
  sum (R S : PolynomialAlgebraCat k) :
    Function.Bijective fun x : G.obj (op (R.sum S)) =>
      (G.map (R.inl S).op x, G.map (R.inr S).op x)

/-- A productive presheaf identifies its value at the algebra in `n` variables with the `n`-th
power of its value at one variable. -/
theorem IsProductive.bijective_pick {G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u}
    (hG : IsProductive G) (n : ℕ) :
    Function.Bijective fun (x : G.obj (op ⟨n⟩)) (i : Fin n) =>
      G.map (pick (R := ⟨n⟩) (X i : MvPolynomial (Fin n) k)).op x := by
  induction n with
  | zero =>
    obtain ⟨h⟩ := hG.point
    exact ⟨fun x y _ => (h.uniq x).trans (h.uniq y).symm,
      fun v => ⟨h.default, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    let R : PolynomialAlgebraCat k := ⟨n⟩
    let S : PolynomialAlgebraCat k := ⟨1⟩
    have hl (i : Fin n) : pick (R := R) (X i) ≫ R.inl S =
        pick (R := R.sum S) (X i.castSucc) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp [pick, inl, CategoryStruct.comp, R, S]
      rfl
    have hr : R.inr S = pick (R := R.sum S) (X (Fin.last n)) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      simp [pick, inr, R, S]
      rfl
    have e : (fun (x : G.obj (op (R.sum S))) (i : Fin (n + 1)) =>
        G.map (pick (R := R.sum S) (X i)).op x) =
        (fun p => Fin.snoc (α := fun _ => G.obj (op S)) p.1 p.2) ∘
          Prod.map (fun (x : G.obj (op R)) (i : Fin n) => G.map (pick (R := R) (X i)).op x) id ∘
            fun x => (G.map (R.inl S).op x, G.map (R.inr S).op x) := by
      funext x i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Prod.map, id, Fin.snoc_last]
        rw [hr]
      · simp only [Function.comp_apply, Prod.map, id, Fin.snoc_castSucc]
        rw [← Functor.map_comp_apply, ← op_comp, hl]
    have hsnoc : Function.Bijective fun p : (Fin n → G.obj (op S)) × G.obj (op S) =>
        Fin.snoc (α := fun _ => G.obj (op S)) p.1 p.2 :=
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => G.obj (op S))).bijective
    have h := hsnoc.comp ((ih.prodMap Function.bijective_id).comp (hG.sum R S))
    rw [← e] at h
    exact h

section transport

variable (k)

/-- The class of algebras isomorphic to polynomial algebras in finitely many variables. -/
abbrev polynomialClass : ObjectProperty (CommAlgCat.{u} k) :=
  fun B => ∃ n : ℕ, Nonempty (CommAlgCat.PolynomialTheory.poly k n ≅ B)

theorem isPolynomialClass : CommAlgCat.PolynomialTheory.IsPolynomialClass (polynomialClass k) :=
  ⟨fun n => ⟨n, ⟨Iso.refl _⟩⟩, id⟩

/-- Polynomial algebras, as algebras isomorphic to polynomial algebras. -/
noncomputable def toPolynomialClass :
    PolynomialAlgebraCat k ⥤ (polynomialClass k).FullSubcategory where
  obj R := CommAlgCat.PolynomialTheory.polyObj (isPolynomialClass k) R.arity
  map f := ObjectProperty.homMk (CommAlgCat.ofHom f)

instance : (toPolynomialClass k).Faithful where
  map_injective h := congrArg (fun t => t.hom.hom) h

instance : (toPolynomialClass k).Full where
  map_surjective f := ⟨f.hom.hom, rfl⟩

instance : (toPolynomialClass k).EssSurj where
  mem_essImage B := by
    obtain ⟨n, ⟨e⟩⟩ := B.property
    exact ⟨⟨n⟩, ⟨(polynomialClass k).isoMk e⟩⟩

instance : (toPolynomialClass k).IsEquivalence where

end transport

/-- A productive presheaf of sets on polynomial algebras is the presheaf of points of a
commutative algebra. -/
theorem exists_iso_points {G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u} (hG : IsProductive G) :
    ∃ A : CommAlgCat.{u} k, Nonempty (G ≅ points A) := by
  let J := toPolynomialClass k
  let E := J.asEquivalence
  let F := E.inverse.op ⋙ G
  let θ : J.op ⋙ F ≅ G := Functor.isoWhiskerRight (NatIso.op E.unitIso) G
  have hF : CommAlgCat.PolynomialTheory.IsProductive (isPolynomialClass k) F := by
    intro n
    have h₁ := (hG.bijective_pick n).comp (θ.app (op ⟨n⟩)).toEquiv.bijective
    have h₂ := ((Equiv.piCongrRight fun _ : Fin n =>
      (θ.app (op (⟨1⟩ : PolynomialAlgebraCat k))).toEquiv.symm).bijective).comp h₁
    refine Eq.mp (congrArg Function.Bijective (funext fun x => funext fun i => ?_)) h₂
    have hn := ConcreteCategory.congr_hom
      (θ.hom.naturality (pick (R := (⟨n⟩ : PolynomialAlgebraCat k)) (X i)).op) x
    exact ((θ.app (op (⟨1⟩ : PolynomialAlgebraCat k))).toEquiv.symm_apply_eq).2 hn.symm
  exact ⟨CommAlgCat.PolynomialTheory.algebraOf (isPolynomialClass k) hF,
    ⟨θ.symm ≪≫ Functor.isoWhiskerLeft J.op
      (CommAlgCat.PolynomialTheory.isoRestrictedYoneda (isPolynomialClass k) hF) ≪≫
      NatIso.ofComponents (fun R => Equiv.toIso
        ⟨fun φ => φ.hom, fun φ => CommAlgCat.ofHom φ, fun _ => rfl, fun _ => rfl⟩)
        fun _ => rfl⟩⟩

/-- A natural map between the presheaves of points of two algebras comes from a map of
algebras. -/
theorem exists_map_points {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (α : points (k := k) A ⟶ points B) :
    ∃ f : A →ₐ[k] B, ∀ (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] A),
      α.app (op R) φ = f.comp φ := by
  let f₁ (a : A) : B := appPoint α ⟨1⟩ (aeval fun _ : Fin 1 => a) (X 0)
  have h (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] A) (p : R.Ring) :
      appPoint α R φ p = f₁ (φ p) := by
    have hn : appPoint α ⟨1⟩ (φ.comp (aeval fun _ : Fin 1 => p)) =
        (appPoint α R φ).comp (aeval fun _ : Fin 1 => p) :=
      ConcreteCategory.congr_hom (α.naturality (pick p).op) φ
    rw [MvPolynomial.comp_aeval, MvPolynomial.comp_aeval] at hn
    have h0 := (DFunLike.congr_fun hn (X 0)).symm
    rw [aeval_X] at h0
    exact h0
  have ev (a b : A) : ∃ φ : (⟨2⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] A,
      φ (X 0) = a ∧ φ (X 1) = b :=
    ⟨aeval ![a, b], by simp, by simp⟩
  let f : A →ₐ[k] B :=
    { toFun := f₁
      map_one' := by
        have e := h ⟨0⟩ (aeval fun i => i.elim0) 1
        rw [map_one, map_one] at e
        exact e.symm
      map_mul' := fun a b => by
        obtain ⟨φ, rfl, rfl⟩ := ev a b
        rw [← map_mul, ← h, ← h, ← h, map_mul]
      map_zero' := by
        have e := h ⟨0⟩ (aeval fun i => i.elim0) 0
        rw [map_zero, map_zero] at e
        exact e.symm
      map_add' := fun a b => by
        obtain ⟨φ, rfl, rfl⟩ := ev a b
        rw [← map_add, ← h, ← h, ← h, map_add]
      commutes' := fun c => by
        have e := h ⟨0⟩ (aeval fun i => i.elim0) (algebraMap k _ c)
        rw [AlgHom.commutes, AlgHom.commutes] at e
        exact e.symm }
  exact ⟨f, fun R φ => AlgHom.ext fun p => h R φ p⟩

end DerivedGeometry.PolynomialAlgebraCat
