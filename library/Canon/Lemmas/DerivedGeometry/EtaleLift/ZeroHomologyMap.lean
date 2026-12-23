import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.EtaleLift.CycleBounding
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Homology in degree zero as a functor on semifree algebras

A map of commutative dg algebras induces a map on homology in degree zero, and the two ends of an
edge of a mapping space of semifree algebras over a `ℚ`-algebra induce the same one: the functor
`H₀` is constant on edges.

* `DerivedGeometry.semifreeZeroHomology`: `H₀` on semifree algebras.
* `DerivedGeometry.isConstantOnEdges_semifreeZeroHomology`: it is constant on edges.
-/

universe u v

open CategoryTheory Simplicial Opposite SimplicialCategory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{v} k}

/-- A map of commutative dg algebras takes boundaries to boundaries. -/
theorem zeroCyclesMap_mem_zeroBoundaries (f : A ⟶ B) {a : zeroCycles A}
    (ha : a ∈ zeroBoundaries A) : zeroCyclesMap f a ∈ zeroBoundaries B := by
  obtain ⟨y, hy, e⟩ := ha
  exact ⟨f.hom.toAlgHom y, f.hom.map_mem hy, by rw [← f.hom.map_d, e]; rfl⟩

/-- Two classes are equal when the difference of the cycles is a boundary. -/
theorem toZeroHomology_eq_iff {a b : zeroCycles A} :
    toZeroHomology A a = toZeroHomology A b ↔ a - b ∈ zeroBoundaries A :=
  Ideal.Quotient.eq

/-- Maps out of homology in degree zero are known on classes of cycles. -/
theorem zeroHomology_hom_ext {R : Type*} [Semiring R] [Algebra k R]
    {f g : A.zeroHomology →ₐ[k] R}
    (h : ∀ a, f (toZeroHomology A a) = g (toZeroHomology A a)) : f = g :=
  Ideal.Quotient.algHom_ext k (AlgHom.ext h)

theorem zeroHomologyMap_id : zeroHomologyMap (𝟙 A) = AlgHom.id k A.zeroHomology :=
  zeroHomology_hom_ext fun _ => rfl

theorem zeroHomologyMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    zeroHomologyMap (f ≫ g) = (zeroHomologyMap g).comp (zeroHomologyMap f) :=
  zeroHomology_hom_ext fun _ => rfl

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- Homology in degree zero as a functor on semifree algebras: the value at `R` is computed in
`R ⊗ Ω(Δ⁰)`, which is a copy of `R`. -/
noncomputable def semifreeZeroHomology : (semifreeAlgebras k).Obj ⥤ CommAlgCat.{u} k where
  obj R := CommAlgCat.of k ((tensorForms R.1).obj (op ⦋0⦌)).zeroHomology
  map f := CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap (f.1.app (op ⦋0⦌)))
  map_id R := congrArg CommAlgCat.ofHom
    (CommDGAlgCat.zeroHomologyMap_id (A := (tensorForms R.1).obj (op ⦋0⦌)))
  map_comp {R S T} f g := congrArg CommAlgCat.ofHom
    (CommDGAlgCat.zeroHomologyMap_comp (A := (tensorForms R.1).obj (op ⦋0⦌))
      (B := (tensorForms S.1).obj (op ⦋0⦌)) (C := (tensorForms T.1).obj (op ⦋0⦌))
      (f.1.app (op ⦋0⦌)) (g.1.app (op ⦋0⦌)))

/-- The value of `H₀` on the morphism of a vertex of a mapping space. -/
theorem semifreeZeroHomology_map_vertex {R S : (semifreeAlgebras k).Obj}
    (φ : (sHom R S) _⦋0⦌) :
    (semifreeZeroHomology k).map ((homEquiv' R S).symm φ) =
      CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap (φ.1.app (op ⦋0⦌) (𝟙 _))) := by
  refine congrArg (fun g : (tensorForms R.1).obj (op ⦋0⦌) ⟶ (tensorForms S.1).obj (op ⦋0⦌) =>
    CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap g)) ?_
  refine congrArg (φ.1.app (op ⦋0⦌)) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Over a `ℚ`-algebra the functor `H₀` is constant on edges. -/
theorem isConstantOnEdges_semifreeZeroHomology [Algebra ℚ k] :
    CoherentNerve.IsConstantOnEdges (semifreeZeroHomology k) := by
  intro R S e
  rw [semifreeZeroHomology_map_vertex, semifreeZeroHomology_map_vertex]
  refine congrArg CommAlgCat.ofHom (CommDGAlgCat.zeroHomology_hom_ext fun a => ?_)
  rw [CommDGAlgCat.zeroHomologyMap_toZeroHomology, CommDGAlgCat.zeroHomologyMap_toZeroHomology,
    CommDGAlgCat.toZeroHomology_eq_iff]
  let x : (cycleAlgebra S.1) _⦋1⦌ := CommDGAlgCat.zeroCyclesMap (e.1.app (op ⦋1⦌) (𝟙 _))
    (CommDGAlgCat.zeroCyclesMap ((tensorForms R.1).map (SimplexCategory.σ 0).op) a)
  have hx : ∀ i : Fin 2, (cycleAlgebra S.1).δ i x =
      CommDGAlgCat.zeroCyclesMap (e.1.app (op ⦋0⦌) (SimplexCategory.δ i).op) a := by
    intro i
    refine Subtype.ext ?_
    have h₁ := e.1.naturality (SimplexCategory.δ i).op (𝟙 _)
    have h₂ : (tensorForms R.1).map (SimplexCategory.σ 0).op ≫
        (tensorForms R.1).map (SimplexCategory.δ i).op = 𝟙 _ :=
      ((tensorForms R.1).map_comp _ _).symm.trans ((congrArg (tensorForms R.1).map
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _) :
          (SimplexCategory.σ 0).op ≫ (SimplexCategory.δ i).op = 𝟙 (op ⦋0⦌))).trans
        ((tensorForms R.1).map_id _))
    have h₃ : (tensorForms R.1).map (SimplexCategory.σ 0).op ≫ e.1.app (op ⦋1⦌) (𝟙 _) ≫
        (tensorForms S.1).map (SimplexCategory.δ i).op =
          e.1.app (op ⦋0⦌) (SimplexCategory.δ i).op :=
      (congrArg (fun g => (tensorForms R.1).map (SimplexCategory.σ 0).op ≫ g) h₁.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
          ((Category.id_comp _).trans (congrArg (e.1.app (op ⦋0⦌)) (Category.id_comp (SimplexCategory.δ i).op)))))
    exact congrArg (fun f : (tensorForms R.1).obj (op ⦋0⦌) ⟶
      (tensorForms S.1).obj (op ⦋0⦌) => f.hom.toAlgHom a.1) h₃
  have key : (cycleAlgebra S.1).δ 0 x - (cycleAlgebra S.1).δ 1 x ∈
      (cycleBounding S.1).bounded (op ⦋0⦌) := by
    let u : (cycleAlgebra S.1) _⦋1⦌ := x - (cycleAlgebra S.1).σ 0 ((cycleAlgebra S.1).δ 1 x)
    have h₁ : (cycleAlgebra S.1).δ 1 ((cycleAlgebra S.1).σ 0 ((cycleAlgebra S.1).δ 1 x)) =
        (cycleAlgebra S.1).δ 1 x := by
      rw [← Fin.succ_zero_eq_one]
      exact δ_σ_succ (A := additiveGroups (cycleAlgebra S.1)) (0 : Fin 1) _
    have h₀ : (cycleAlgebra S.1).δ 0 ((cycleAlgebra S.1).σ 0 ((cycleAlgebra S.1).δ 1 x)) =
        (cycleAlgebra S.1).δ 1 x :=
      δ_σ_castSucc (A := additiveGroups (cycleAlgebra S.1)) (0 : Fin 1) _
    have hu : u ∈ (cycleBounding S.1).bounded (op ⦋1⦌) :=
      (cycleBounding S.1).mem_bounded_of_face 1 (by
        rw [map_sub, h₁, sub_self]
        exact zero_mem _)
    have := (cycleBounding S.1).map_mem_bounded (SimplexCategory.δ (0 : Fin 2)).op hu
    change (cycleAlgebra S.1).δ 0 u ∈ _ at this
    rwa [map_sub, h₀] at this
  obtain ⟨y, hy⟩ := neg_mem key
  rw [hx, hx] at hy
  exact ⟨y.1, y.2, congrArg Subtype.val (hy.trans (neg_sub _ _))⟩

end DerivedGeometry
