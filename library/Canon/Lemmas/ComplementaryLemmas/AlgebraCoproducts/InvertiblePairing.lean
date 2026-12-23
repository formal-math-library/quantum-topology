import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.PowerCoproducts

/-!
# Tensor products of commutative algebras in the homotopy category

Two maps `e 0` and `e 1` of commutative algebras from `A` to `B` give an operation of two variables
from the object of `A` to that of `B`: the product of `e 0` and `e 1` in `B`. Suppose that it is
universal, that is, exhibits the object of `B` as the tensor product of that of `A` with itself.
Then the product of `e 0` and `e 1` is invertible as a map of monoids in the homotopy category of
commutative algebras, so `B` is the coproduct of two copies of `A` there.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.IsProductEdge`: the product of two maps of commutative algebras.
* `ComplementaryLemmas.AlgebraCoproducts.IsProductEdge.isIso_pairing`: a universal product is invertible.
-/

universe w v v' u u'

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

open InfinityCat.Operators

section

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {E' : Type u'} [Category.{v'} E']
  {P' : E' ⥤ FinPtd.{w}}

/-- A map of categories of operators keeps tuples. -/
theorem isOperatorTuple_operatorMap (R : OperatorMap P P') {n : ℕ} {a : E} {x : Fin n → E}
    {π : ∀ i, a ⟶ x i} (h : IsOperatorTuple P π) :
    IsOperatorTuple P' fun i => R.functor.map (π i) := by
  intro i
  have := (h i).toIsHomLift
  have hl : P'.IsHomLift (FinPtd.rho.{w} n i) (R.functor.map (π i)) :=
    IsHomLift.of_fac' P' _ _ ((R.obj_eq _).trans (IsHomLift.domain_eq P (FinPtd.rho.{w} n i) (π i)))
      ((R.obj_eq _).trans (IsHomLift.codomain_eq P (FinPtd.rho.{w} n i) (π i))) (by
        rw [R.map_eq, IsHomLift.fac' P (FinPtd.rho.{w} n i) (π i)]
        simp)
  exact (R.preservesUniversal _ (h.isUniversalArrow i)).isStronglyCocartesian hl

/-- A universal operation followed by a morphism is universal only if the morphism is invertible. -/
theorem isIso_of_isUniversalArrow_comp {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : x ⟶ y}
    (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P (f ≫ g.1)) : IsIso g := by
  have h : selection f = selection (f ≫ g.1) := (selection_comp_colourHom f g).symm
  have : g = (descIso hf hg h).hom := colourHom_ext hf fac_descIso.symm
  exact this ▸ inferInstance

end

namespace MonoidFamily

variable {B : Type*} [Category* B] {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}} (m : MonoidFamily B P)
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (R : OperatorMap P P') {Z W : B}

/-- The product of two maps of monoids is invertible, after a map of categories of operators, if
the operation of two variables that it gives is universal there. -/
theorem isIso_map_pairing (i : Fin 2 → (Z ⟶ W))
    (s : R.functor.obj ((m.functor.obj Z).obj (FinPtd.of 2)) ⟶
      R.functor.obj ((m.functor.obj W).obj (FinPtd.of 2)))
    (hs : ∀ k, s ≫ R.functor.map (m.op W (FinPtd.rho.{w} 2 k)) =
      R.functor.map (m.op Z (FinPtd.rho.{w} 2 k)) ≫ R.functor.map (m.map (i k)).1)
    (h : IsUniversalArrow P' (s ≫ R.functor.map (m.op W (FinPtd.fold.{w} 2)))) :
    IsIso ((colourFunctor hP hP' R).map ((m.naturalMonoids hP).pairing (i 0) (i 1))) := by
  obtain ⟨q, hq⟩ := exists_into_tuple hP (x := fun _ => m.obj W) (m.isOperatorTuple W 2)
    (m.obj_obj W _) (fun k => m.op Z (FinPtd.rho.{w} 2 k) ≫ (m.map (i k)).1) (by
      intro k l hkl
      rw [selection_comp_colourHom, selection_comp_colourHom, selection_op, selection_op]
      exact (disjoint_rho hkl).comp _)
  obtain rfl : R.functor.map q = s := by
    refine (isOperatorTuple_operatorMap R (m.isOperatorTuple W 2)).hom_ext hP'
      ((R.obj_eq _).trans (m.obj_obj W _)) fun k => ?_
    rw [hs, ← R.functor.map_comp, hq, R.functor.map_comp]
  have hu := m.isUniversalArrow_combine_op hP Z
  have key : combine hP (m.op Z (FinPtd.rho.{w} 2 0)) (m.op Z (FinPtd.rho.{w} 2 1))
      (m.disjoint_op Z) ≫ ((m.naturalMonoids hP).pairing (i 0) (i 1)).1 =
        q ≫ m.op W (FinPtd.fold.{w} 2) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (combine_tensorMap hP _ _ (m.disjoint_op Z) (m.map (i 0))
      (m.map (i 1)))).trans ?_
    exact m.combine_mul hP W q (hq 0) (hq 1) _
  refine isIso_of_isUniversalArrow_comp (R.preservesUniversal _ hu) ?_
  refine Eq.mp (congrArg (IsUniversalArrow P') ?_) h
  rw [← R.functor.map_comp, ← key]
  exact R.functor.map_comp _ _

end MonoidFamily

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The objects of the monoids of commutative algebras are the values of these algebras. -/
theorem algebraFamily_evalOne :
    algebraFamily C ≫ evalOne C = lift (snd _ _) (fst _ _) ≫ value C := by
  have h : lift (SSet.const (NFin.pt.{u} 1)) (𝟙 _) ≫ NFin.{u} ◁ (algebraFamily C ≫
      (markedPowers C.proj smash inertEdges).ι) ≫ powers.eval C.proj smash =
        lift (SSet.const (NFin.pt.{u} 1)) (𝟙 _) ≫
          lift (NFin.{u} ◁ snd _ _ ≫ smash) (snd _ _ ≫ fst _ _) ≫ value C :=
    congrArg (_ ≫ ·) (exists_algebraFamily C).choose_spec.2
  have e : lift (SSet.const (NFin.pt.{u} 1)) (𝟙 _) ≫
      lift (NFin.{u} ◁ snd _ _ ≫ smash) (snd _ _ ≫ fst _ _) =
        lift (snd (commutativeAlgebras C.proj : SSet.{u}) NFin.{u}) (fst _ _) := by
    rw [comp_lift, lift_whiskerLeft_assoc, Category.id_comp, lift_one_smash, lift_snd_assoc,
      Category.id_comp]
  rw [← Category.assoc _ _ (value C), e] at h
  refine Eq.trans ?_ h
  rw [lift_whiskerLeft_assoc, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ powers.eval C.proj smash)
    ((comp_lift (algebraFamily C) (SSet.const (NFin.pt.{u} 1))
      (markedPowers C.proj smash inertEdges).ι).trans (congrArg (lift · _) (comp_const _ _))))

variable {C}

/-- The edge `j` is the product of the maps `e 0` and `e 1` from `A` to `B` of commutative algebras:
the edge `s` from the value of `A` at `⟨2⟩` to that of `B` with these components, followed by the
multiplication of `B`. -/
structure IsProductEdge {A B : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌}
    (e : Fin 2 → Edge A B) (s j : C.total _⦋1⦌) : Prop where
  exists_mul : ∃ σ : C.total _⦋2⦌, C.total.δ 2 σ = s ∧ C.total.δ 1 σ = j ∧
    C.total.δ 0 σ = (value C).app _
      ((NFin.fold.{u} 2).edge, (commutativeAlgebras C.proj : SSet.{u}).σ 0 B)
  exists_component (k : Fin 2) : ∃ τ τ' : C.total _⦋2⦌, C.total.δ 2 τ = s ∧
    C.total.δ 0 τ = (value C).app _
      ((NFin.rho.{u} 2 k).edge, (commutativeAlgebras C.proj : SSet.{u}).σ 0 B) ∧
    C.total.δ 2 τ' = (value C).app _
      ((NFin.rho.{u} 2 k).edge, (commutativeAlgebras C.proj : SSet.{u}).σ 0 A) ∧
    C.total.δ 0 τ' = (value C).app _ (NFin.{u}.σ 0 (NFin.pt 1), (e k).edge) ∧
    C.total.δ 1 τ = C.total.δ 1 τ'

/-- A two-simplex gives a composite in the homotopy category. -/
theorem homMk_comp_homMk_of_simplex {X : SSet.{u}} {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (σ : X _⦋2⦌) (h₂ : X.δ 2 σ = f.edge) (h₀ : X.δ 0 σ = g.edge)
    (h₁ : X.δ 1 σ = h.edge) :
    HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk h.toTruncated :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ h₂ h₀ h₁).toTruncated

/-- **If the product of two maps of commutative algebras is coCartesian, it is invertible** as a map
of monoids in the homotopy category of commutative algebras. -/
theorem IsProductEdge.isIso_pairing {A B : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌}
    {e : Fin 2 → Edge A B} {s j : C.total _⦋1⦌} (h : IsProductEdge e s j)
    (hj : IsCoCartesianEdge C.proj j) :
    IsIso (((algebraMonoids C).naturalMonoids
      (Operators.isOperatorCategory_homotopyIndex (algebraCategory C))).pairing
        (HomotopyCategory.homMk (e 0).toTruncated) (HomotopyCategory.homMk (e 1).toTruncated)) := by
  have := reflectsIsomorphisms_evalOne C
  let R := ofSymMon (isSymmetricMonoidalFunctor_evalOne C)
  let D : SSet.{u} := commutativeAlgebras C.proj
  let G : D ⊗ NFin.{u} ⟶ C.total := algebraFamily C ≫ evalOne C
  have hG : G = lift (snd _ _) (fst _ _) ≫ value C := algebraFamily_evalOne C
  have hGA {d : SimplexCategoryᵒᵖ} (x : D.obj d) (y : NFin.{u}.obj d) :
      (value C).app d (y, x) = G.app d (x, y) := by
    rw [hG]
    rfl
  obtain ⟨σ, hσ₂, hσ₁, hσ₀⟩ := h.exists_mul
  choose τ τ' h₂ h₀ h₂' h₀' h₁ using h.exists_component
  have src (x : D _⦋0⦌) {p q : NFin.{u} _⦋0⦌} (f : Edge p q) :
      C.total.δ 1 ((value C).app _ (f.edge, D.σ 0 x)) = G.app _ (x, p) :=
    (congrArg _ (hGA _ _)).trans ((δ_naturality_apply G 1
      ((D.σ 0 x, f.edge) : (D ⊗ NFin.{u}) _⦋1⦌)).symm.trans
        (congrArg (G.app _) (Prod.ext (Edge.id x).src_eq f.src_eq)))
  have tgt (x : D _⦋0⦌) {p q : NFin.{u} _⦋0⦌} (f : Edge p q) :
      C.total.δ 0 ((value C).app _ (f.edge, D.σ 0 x)) = G.app _ (x, q) :=
    (congrArg _ (hGA _ _)).trans ((δ_naturality_apply G 0
      ((D.σ 0 x, f.edge) : (D ⊗ NFin.{u}) _⦋1⦌)).symm.trans
        (congrArg (G.app _) (Prod.ext (Edge.id x).tgt_eq f.tgt_eq)))
  have hsrc : C.total.δ 1 s = G.app _ (A, NFin.pt.{u} 2) := by
    rw [← h₂ 0, ← src A (NFin.rho.{u} 2 0), ← h₂' 0]
    exact (SSet.δ_comp_δ_self_apply (i := 1) (τ 0)).symm.trans
      ((congrArg _ (h₁ 0)).trans (SSet.δ_comp_δ_self_apply (i := 1) (τ' 0)))
  have htgt : C.total.δ 0 s = G.app _ (B, NFin.pt.{u} 2) := by
    rw [← hσ₂, ← src B (NFin.fold.{u} 2), ← hσ₀]
    exact SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ
  let S : Edge (G.app _ (A, NFin.pt.{u} 2)) (G.app _ (B, NFin.pt.{u} 2)) := Edge.mk s hsrc htgt
  have hd₁ (k : Fin 2) : C.total.δ 1 (C.total.δ 1 (τ k)) = G.app _ (A, NFin.pt.{u} 2) :=
    (SSet.δ_comp_δ_self_apply (i := 1) (τ k)).trans ((congrArg _ (h₂ k)).trans hsrc)
  have hd₀ (k : Fin 2) : C.total.δ 0 (C.total.δ 1 (τ k)) = G.app _ (B, NFin.pt.{u} 1) :=
    (SSet.δ_comp_δ_self_apply (i := 0) (τ k)).symm.trans
      ((congrArg _ (h₀ k)).trans (tgt B (NFin.rho.{u} 2 k)))
  have hj₁ : C.total.δ 1 j = G.app _ (A, NFin.pt.{u} 2) := by
    rw [← hσ₁]
    exact (SSet.δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg _ hσ₂).trans hsrc)
  have hj₀ : C.total.δ 0 j = G.app _ (B, NFin.pt.{u} 1) := by
    rw [← hσ₁]
    exact (SSet.δ_comp_δ_self_apply (i := 0) σ).symm.trans
      ((congrArg _ hσ₀).trans (tgt B (NFin.fold.{u} 2)))
  let J : Edge (G.app _ (A, NFin.pt.{u} 2)) (G.app _ (B, NFin.pt.{u} 1)) := Edge.mk j hj₁ hj₀
  let d (k : Fin 2) : Edge (G.app _ (A, NFin.pt.{u} 2)) (G.app _ (B, NFin.pt.{u} 1)) :=
    Edge.mk (C.total.δ 1 (τ k)) (hd₁ k) (hd₀ k)
  have := (algebraMonoids C).isIso_map_pairing
    (Operators.isOperatorCategory_homotopyIndex (algebraCategory C))
    (Operators.isOperatorCategory_homotopyIndex C) R
    (fun k => HomotopyCategory.homMk (e k).toTruncated) (edgeClass C S) (fun k =>
      (homMk_comp_homMk_of_simplex (f := S) (h := d k) (τ k) (h₂ k) ((h₀ k).trans (hGA _ _))
        rfl).trans (homMk_comp_homMk_of_simplex (h := d k) (τ' k) ((h₂' k).trans (hGA _ _))
          ((h₀' k).trans (hGA _ _)) (h₁ k).symm).symm) (by
      refine Eq.mp (congrArg (Operators.IsUniversalArrow _) ?_)
        (isUniversalArrow_edgeClass C (e := J) hj)
      exact (homMk_comp_homMk_of_simplex (f := S) (h := J) σ hσ₂ (hσ₀.trans (hGA _ _)) hσ₁).symm)
  exact isIso_of_reflects_iso _ (Operators.colourMap (isSymmetricMonoidalFunctor_evalOne C))

end ComplementaryLemmas.AlgebraCoproducts
