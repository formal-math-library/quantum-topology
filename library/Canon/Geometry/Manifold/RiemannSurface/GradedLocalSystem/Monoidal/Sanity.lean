import Canon.Geometry.Manifold.RiemannSurface.GradedLocalSystem.Monoidal
import Canon.Geometry.Manifold.RiemannSurface.OpenClosed.Sanity

/-!
# Tests for the product of spaces with graded local systems

The product of the first example, the circle with `ℚ²` in every degree, with concentrated systems
has the ranks of the graded tensor product, the unit is the point with a line in degree zero, and
the interchange is the swap with a minus sign on two classes of odd degree. On the circle this is
not the bare swap, and the double cover `z ↦ z²` passes through it.
-/

noncomputable section

universe u

namespace GradedSpaceWithLocalSystem.MonoidalSanity

open CategoryTheory MonoidalCategory TopologicalSpace
open SheavesLocalSystemRouteModels (circle)
open scoped TensorProduct

variable {K : Type u} [Field K]

/-- The underlying space of a product is the product of the spaces. -/
theorem tensor_space (A B : GradedSpaceWithLocalSystem K) :
    (A ⊗ B).space = TopCat.of (A.space × B.space) :=
  rfl

/-- The stalk of a product at `(x, y)` in degree `d` is `⊕_{i + j = d} E^i_x ⊗ F^j_y`. -/
theorem nonempty_stalk_tensor_equiv (A B : GradedSpaceWithLocalSystem K) (d : ℤ)
    (x : A.space) (y : B.space) :
    Nonempty (((A ⊗ B).system d).sheaf.presheaf.stalk (x, y) ≃ₗ[K]
      tensorFiber A B d (x, y)) :=
  ⟨tensorEquiv A B d (x, y)⟩

/-- The degree `d` decompositions `i + j = d` are parametrised by `i`. -/
def degEquiv (d : ℤ) : Deg d ≃ ℤ where
  toFun ij := ij.1.1
  invFun i := ⟨(i, d - i), by omega⟩
  left_inv ij := by
    obtain ⟨⟨i, j⟩, h⟩ := ij
    exact Subtype.ext (Prod.ext rfl (by dsimp only at h ⊢; omega))
  right_inv _ := rfl

/-- If the first factor lives in degree `p` alone, the degree `d` stalk of the product is
`E^p ⊗ F^(d - p)`. -/
theorem finrank_tensor_concentrated (A B : GradedSpaceWithLocalSystem K) (p d : ℤ)
    (x : A.space) (y : B.space) (hA : ∀ i, i ≠ p → Subsingleton (A.degreeStalk i x))
    [FiniteDimensional K (A.degreeStalk p x)] [FiniteDimensional K (B.degreeStalk (d - p) y)] :
    Module.finrank K (((A ⊗ B).system d).sheaf.presheaf.stalk (x, y)) =
      Module.finrank K (A.degreeStalk p x) * Module.finrank K (B.degreeStalk (d - p) y) := by
  let ij₀ : Deg d := ⟨(p, d - p), by omega⟩
  let e₁ : tensorFiber A B d (x, y) ≃ₗ[K]
      A.degreeStalk p x ⊗[K] B.degreeStalk (d - p) y :=
    LinearEquiv.ofLinearMap
      (DirectSum.component K (Deg d)
        (fun ij => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) ij₀)
      (DirectSum.lof K (Deg d)
        (fun ij => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) ij₀)
      (LinearMap.ext fun z => DirectSum.component.lof_self K
        (M := fun ij : Deg d => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) ij₀ z)
      (DirectSum.linearMap_ext K fun ij => TensorProduct.ext' fun a b => by
        by_cases h : ij.1.1 = p
        · obtain ⟨⟨i, j⟩, hij⟩ := ij
          dsimp only at h
          subst h
          obtain rfl : j = d - i := by dsimp only at hij; omega
          exact congrArg (DirectSum.lof K (Deg d)
            (fun ij => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) ij₀)
            (DirectSum.component.lof_self K
              (M := fun ij : Deg d => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y)
              ij₀ (a ⊗ₜ[K] b))
        · have := hA _ h
          rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero])
  exact ((tensorEquiv A B d (x, y)).trans e₁).finrank_eq.trans Module.finrank_tensorProduct

/-- The stalks of a constant graded system vanish where its value does. -/
theorem subsingleton_stalk_ofRank (X : TopCat.{0}) (r : ℤ → ℕ) (i : ℤ) (x : X) (h : r i = 0) :
    Subsingleton (((Sanity.ofRank X r).system i).sheaf.presheaf.stalk x) := by
  have e := Sanity.constStalkEquiv X (fun d => ModuleCat.of ℚ (Fin (r d) → ℚ)) i x
  have : IsEmpty (Fin (r i)) := by rw [h]; exact Fin.isEmpty
  exact e.toEquiv.subsingleton

/-- The point with `ℚ²` in degree one times the circle with `ℚ²` in every degree has rank four in
every degree. -/
theorem finrank_tensor_circle (d : ℤ) (z : circle) :
    Module.finrank ℚ (((Sanity.ofRank (TopCat.of PUnit.{1}) (fun i => if i = 1 then 2 else 0) ⊗
      Sanity.circleRankTwo).system d).sheaf.presheaf.stalk (PUnit.unit, z)) = 4 := by
  let A := Sanity.ofRank (TopCat.of PUnit.{1}) (fun i => if i = 1 then 2 else 0)
  have h1 : Module.finrank ℚ (A.degreeStalk 1 PUnit.unit) = 2 := by
    simpa using Sanity.finrank_stalk_ofRank (TopCat.of PUnit.{1})
      (fun i => if i = 1 then 2 else 0) 1 PUnit.unit
  have h2 : Module.finrank ℚ (Sanity.circleRankTwo.degreeStalk (d - 1) z) = 2 :=
    Sanity.finrank_stalk_circleRankTwo _ z
  have : FiniteDimensional ℚ (A.degreeStalk 1 PUnit.unit) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional ℚ (Sanity.circleRankTwo.degreeStalk (d - 1) z) :=
    FiniteDimensional.of_finrank_pos (by omega)
  rw [finrank_tensor_concentrated A Sanity.circleRankTwo 1 d PUnit.unit z
    (fun i hi => subsingleton_stalk_ofRank _ _ i _ (if_neg hi)), h1, h2]

/-- The product is graded: two points with a line in degree one have product zero in degree
one. -/
theorem finrank_tensor_odd_lines :
    Module.finrank ℚ (((Sanity.ofRank (TopCat.of PUnit.{1}) (fun i => if i = 1 then 1 else 0) ⊗
      Sanity.ofRank (TopCat.of PUnit.{1}) (fun i => if i = 1 then 1 else 0)).system
        1).sheaf.presheaf.stalk (PUnit.unit, PUnit.unit)) = 0 := by
  let A := Sanity.ofRank (TopCat.of PUnit.{1}) (fun i => if i = 1 then 1 else 0)
  have h : ∀ i, i ≠ 1 → Subsingleton (A.degreeStalk i PUnit.unit) := fun i hi =>
    subsingleton_stalk_ofRank _ _ i _ (if_neg hi)
  have h1 : Module.finrank ℚ (A.degreeStalk 1 PUnit.unit) = 1 := by
    simpa using Sanity.finrank_stalk_ofRank (TopCat.of PUnit.{1})
      (fun i => if i = 1 then 1 else 0) 1 PUnit.unit
  have : FiniteDimensional ℚ (A.degreeStalk 1 PUnit.unit) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have : Subsingleton (A.degreeStalk (1 - 1) PUnit.unit) := h _ (by omega)
  rw [finrank_tensor_concentrated A A 1 1 PUnit.unit PUnit.unit h,
    Module.finrank_zero_of_subsingleton (M := A.degreeStalk (1 - 1) PUnit.unit), mul_zero]

/-- Degrees add: if both factors live in degree one alone, the product vanishes in degree one. -/
theorem subsingleton_tensor_of_odd (A B : GradedSpaceWithLocalSystem K) (x : A.space)
    (y : B.space) (hA : ∀ i, i ≠ 1 → Subsingleton (A.degreeStalk i x))
    (hB : ∀ j, j ≠ 1 → Subsingleton (B.degreeStalk j y)) :
    Subsingleton (((tensor A B).system 1).sheaf.presheaf.stalk (x, y)) := by
  have : ∀ ij : Deg 1, Subsingleton (A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) := by
    intro ij
    refine subsingleton_of_forall_eq 0 fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      by_cases h : ij.1.1 = 1
      · have := hB ij.1.2 (by have := ij.2; omega)
        rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
      · have := hA _ h
        rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  have : Subsingleton (tensorFiber A B 1 (x, y)) :=
    ⟨fun a b => DFinsupp.ext fun ij => Subsingleton.elim (a ij) (b ij)⟩
  exact (tensorEquiv A B 1 (x, y)).toEquiv.subsingleton

/-- The unit lives on a point. -/
theorem unit_space_subsingleton :
    Subsingleton (𝟙_ (GradedSpaceWithLocalSystem K)).space :=
  inferInstanceAs (Subsingleton PUnit)

/-- The unit is a line in degree zero and vanishes in every other degree. -/
theorem finrank_unit (d : ℤ) (x : (𝟙_ (GradedSpaceWithLocalSystem K)).space) :
    Module.finrank K (((𝟙_ (GradedSpaceWithLocalSystem K)).system d).sheaf.presheaf.stalk x) =
      if d = 0 then 1 else 0 := by
  refine (unitStalkEquiv d x).finrank_eq.trans ?_
  by_cases h : d = 0
  · rw [if_pos h, show unitLine K d = ⊤ from if_pos h, finrank_top, Module.finrank_self]
  · rw [if_neg h, show unitLine K d = ⊥ from if_neg h, finrank_bot]

/-- The product of morphisms acts factor by factor on tensor products of germs. -/
theorem tensorHom_tensorGerm {A A' B B' : GradedSpaceWithLocalSystem K} (f : A ⟶ A')
    (g : B ⟶ B') {d : ℤ} (ij : Deg d) (x : A.space) (y : B.space)
    (a : A.degreeStalk ij.1.1 x) (b : B.degreeStalk ij.1.2 y) :
    Hom.stalkMap (f ⊗ₘ g) d (x, y) (tensorGerm A B ij (x, y) a b) =
      tensorGerm A' B' ij (Hom.base f x, Hom.base g y) (Hom.stalkMap f ij.1.1 x a)
        (Hom.stalkMap g ij.1.2 y b) :=
  tensorMap_tensorGerm f g ij (x, y) a b

/-- The associator carries `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`, with no sign. -/
theorem associator_tensorGerm {A B C : GradedSpaceWithLocalSystem K} {d : ℤ} (mk : Deg d)
    (ij : Deg mk.1.1) (x : A.space) (y : B.space) (z : C.space) (a : A.degreeStalk ij.1.1 x)
    (b : B.degreeStalk ij.1.2 y) (c : C.degreeStalk mk.1.2 z) :
    Hom.stalkMap (α_ A B C).hom d ((x, y), z)
        (tensorGerm (tensor A B) C mk ((x, y), z) (tensorGerm A B ij (x, y) a b) c) =
      tensorGerm A (tensor B C) (Deg.assoc mk ij) (x, (y, z)) a
        (tensorGerm B C ⟨(ij.1.2, mk.1.2), rfl⟩ (y, z) b c) :=
  assocHom_tensorGerm A B C mk ij ((x, y), z) a b c

/-- The interchange lies over the swap of the factors. -/
theorem braiding_base (A B : GradedSpaceWithLocalSystem K) (x : A.space) (y : B.space) :
    Hom.base (β_ A B).hom (x, y) = (y, x) :=
  rfl

/-- Two classes of degree one anticommute. -/
theorem braiding_odd_odd (A : GradedSpaceWithLocalSystem K) (x : A.space)
    (a b : A.degreeStalk 1 x) :
    Hom.stalkMap (β_ A A).hom 2 (x, x) (tensorGerm A A ⟨(1, 1), rfl⟩ (x, x) a b) =
      -tensorGerm A A ⟨(1, 1), rfl⟩ (x, x) b a := by
  refine (braidHom_tensorGerm (A := A) (B := A) ⟨(1, 1), rfl⟩ (x, x) a b).trans ?_
  rw [show ((koszulSign 1 1 : ℤ) : K) = -1 by simp [koszulSign], neg_one_smul]

/-- A class of degree zero commutes with every class. -/
theorem braiding_even (A B : GradedSpaceWithLocalSystem K) (j : ℤ) (x : A.space) (y : B.space)
    (a : A.degreeStalk 0 x) (b : B.degreeStalk j y) :
    Hom.stalkMap (β_ A B).hom j (x, y) (tensorGerm A B ⟨(0, j), zero_add j⟩ (x, y) a b) =
      tensorGerm B A ⟨(j, 0), add_zero j⟩ (y, x) b a := by
  refine (braidHom_tensorGerm (A := A) (B := B) ⟨(0, j), zero_add j⟩ (x, y) a b).trans ?_
  rw [show ((koszulSign 0 j : ℤ) : K) = 1 by simp [koszulSign], one_smul]

/-- The tensor product of two nonzero germs is nonzero. -/
theorem tensorGerm_ne_zero {A B : GradedSpaceWithLocalSystem K} {d : ℤ} (ij : Deg d)
    (x : A.space) (y : B.space) {a : A.degreeStalk ij.1.1 x} {b : B.degreeStalk ij.1.2 y}
    (ha : a ≠ 0) (hb : b ≠ 0) : tensorGerm A B ij (x, y) a b ≠ 0 := by
  intro h
  have h' : DirectSum.lof K (Deg d)
      (fun ij => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) ij (a ⊗ₜ b) = 0 :=
    (tensorEquiv A B d (x, y)).symm.map_eq_zero_iff.1 h
  have h0 : a ⊗ₜ[K] b = 0 := by
    have := congrArg (DirectSum.component K (Deg d)
      (fun ij => A.degreeStalk ij.1.1 x ⊗[K] B.degreeStalk ij.1.2 y) ij) h'
    rwa [DirectSum.component.lof_self, map_zero] at this
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K a).1 ha)
  obtain ⟨g, hg⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K b).1 hb)
  refine mul_ne_zero hf hg ?_
  simpa using congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map f g) h0

/-- A morphism on one factor passes through the interchange to the other factor, and two classes of
degree one change their sign. -/
theorem braiding_naturality_odd {A A' B : GradedSpaceWithLocalSystem K} (f : A ⟶ A') (x : A.space)
    (y : B.space) (a : A.degreeStalk 1 x) (b : B.degreeStalk 1 y) :
    Hom.stalkMap ((f ⊗ₘ 𝟙 B) ≫ (β_ A' B).hom) 2 (x, y) (tensorGerm A B ⟨(1, 1), rfl⟩ (x, y) a b) =
      -tensorGerm B A' ⟨(1, 1), rfl⟩ (y, Hom.base f x) b (Hom.stalkMap f 1 x a) := by
  refine (congrArg (Hom.stalkMap (β_ A' B).hom 2 (Hom.base f x, y))
    (tensorHom_tensorGerm f (𝟙 B) ⟨(1, 1), rfl⟩ x y a b)).trans ?_
  refine (braidHom_tensorGerm (A := A') (B := B) ⟨(1, 1), rfl⟩ (Hom.base f x, y) _ _).trans ?_
  rw [show ((koszulSign 1 1 : ℤ) : K) = -1 by simp [koszulSign], neg_one_smul]
  rfl

/-- On the circle with `ℚ²` in every degree the interchange is not the bare swap: it reverses the
sign of the product of two nonzero classes of degree one, which does not vanish. -/
theorem braiding_circleRankTwo_ne (x y : Sanity.circleRankTwo.space)
    {a : Sanity.circleRankTwo.degreeStalk 1 x} {b : Sanity.circleRankTwo.degreeStalk 1 y}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Hom.stalkMap (β_ Sanity.circleRankTwo Sanity.circleRankTwo).hom 2 (x, y)
        (tensorGerm Sanity.circleRankTwo Sanity.circleRankTwo ⟨(1, 1), rfl⟩ (x, y) a b) ≠
      tensorGerm Sanity.circleRankTwo Sanity.circleRankTwo ⟨(1, 1), rfl⟩ (y, x) b a := by
  intro h
  let t := tensorGerm Sanity.circleRankTwo Sanity.circleRankTwo (⟨(1, 1), rfl⟩ : Deg 2) (y, x) b a
  have h1 : ((koszulSign 1 1 : ℤ) : ℚ) • t = t :=
    (braidHom_tensorGerm (A := Sanity.circleRankTwo) (B := Sanity.circleRankTwo) ⟨(1, 1), rfl⟩
      (x, y) a b).symm.trans h
  have : IsAddTorsionFree ((tensor Sanity.circleRankTwo Sanity.circleRankTwo).degreeStalk 2
    (y, x)) := .of_module_rat _
  rw [show ((koszulSign 1 1 : ℤ) : ℚ) = -1 by simp [koszulSign], neg_one_smul] at h1
  exact tensorGerm_ne_zero (⟨(1, 1), rfl⟩ : Deg 2) y x hb ha (self_eq_neg.1 h1.symm)

/-- The double cover `z ↦ z²` of the circle with the canonical map of the system `ℚ²`. -/
def circleDoubleCover : Sanity.circleRankTwo ⟶ Sanity.circleRankTwo := Sanity.doubleCover

/-- The double cover of the first factor passes through the interchange: the composite lies over
`(x, y) ↦ (y, x²)`. -/
theorem braiding_doubleCover_base (x y : circle) :
    Hom.base ((circleDoubleCover ⊗ₘ 𝟙 Sanity.circleRankTwo) ≫
      (β_ Sanity.circleRankTwo Sanity.circleRankTwo).hom) (x, y) = (y, x ^ 2) :=
  rfl

/-- On two classes of degree one of the circle the double cover of the first factor and the
interchange give the negative product of their images. -/
theorem braiding_doubleCover_odd (x y : Sanity.circleRankTwo.space)
    (a : Sanity.circleRankTwo.degreeStalk 1 x) (b : Sanity.circleRankTwo.degreeStalk 1 y) :
    Hom.stalkMap ((circleDoubleCover ⊗ₘ 𝟙 Sanity.circleRankTwo) ≫
        (β_ Sanity.circleRankTwo Sanity.circleRankTwo).hom) 2 (x, y)
        (tensorGerm Sanity.circleRankTwo Sanity.circleRankTwo ⟨(1, 1), rfl⟩ (x, y) a b) =
      -tensorGerm Sanity.circleRankTwo Sanity.circleRankTwo ⟨(1, 1), rfl⟩
        (y, Hom.base circleDoubleCover x) b (Hom.stalkMap circleDoubleCover 1 x a) :=
  braiding_naturality_odd circleDoubleCover x y a b

end GradedSpaceWithLocalSystem.MonoidalSanity

end
