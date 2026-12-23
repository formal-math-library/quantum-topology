import Canon.CategoryTheory.Monoidal.Fusion.SixJSymbol
import Canon.CategoryTheory.Abelian.FusionCoefficient.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FibonacciSixJ
import Canon.Lemmas.TensorCat.RepAlternatingFour
import Canon.Lemmas.TensorCat.SimpleClassDecomposition
import Canon.GroupCohomology.DijkgraafWittenSymbol
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

namespace CategoryTheory.SixJSymbolSanity

open MonoidalCategory FusionRule

/-- The objects of `Tw k G`. -/
structure Tw (k : Type) [Field k] (G : Type) [Group G] : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The fusion rule of a group with the colour of the product first, as the multiplicities
`N c a b` are written: `DijkgraafWitten.fusionMultiplicity` with its arguments in that order. -/
abbrev groupRule (G : Type) [Group G] [DecidableEq G] (c a b : G) : ℕ :=
  DijkgraafWitten.fusionMultiplicity a b c

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure. -/
instance : Category (Tw k G) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Tw k G} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Tw k G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Tw k G} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Tw k G} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Tw k G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Tw k G) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Tw k G} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Tw k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Tw k G} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl
@[simp] lemma v_eqToHom {X Y : Tw k G} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance twMonoidalStruct : MonoidalCategoryStruct (Tw k G) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Tw k G) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma v_whiskerLeft (X : Tw k G) {Y Z : Tw k G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Tw k G} (f : X ⟶ Y) (Z : Tw k G) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Tw k G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Tw k G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Tw k G) : v (α_ X Y Z).inv = 1 := by
  simp only [v, tensor_as]; rfl
@[simp] lemma v_leftUnitor_hom (X : Tw k G) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Tw k G) : v (λ_ X).inv = 1 := by simp only [v, tensor_as]; rfl
@[simp] lemma v_rightUnitor_hom (X : Tw k G) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Tw k G) : v (ρ_ X).inv = 1 := by simp only [v, tensor_as]; rfl

/-- The monoidal category `Tw k G`. -/
instance : MonoidalCategory (Tw k G) where
  tensorHom_def _ _ := hom_ext (by simp only [v_tensorHom, v_comp, v_whiskerRight, v_whiskerLeft])
  id_tensorHom_id _ _ := hom_ext (by simp only [v_tensorHom, v_id, mul_one])
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp only [v_comp, v_tensorHom]; ring)
  whiskerLeft_id _ _ := hom_ext (by simp only [v_whiskerLeft, v_id])
  id_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_id])
  associator_naturality _ _ _ := hom_ext (by
    simp only [v_comp, v_tensorHom, v_associator_hom, mul_one, one_mul]; ring)
  leftUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_leftUnitor_hom, mul_one, one_mul])
  rightUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerRight, v_rightUnitor_hom, mul_one, one_mul])
  pentagon _ _ _ _ := hom_ext (by
    simp only [v_comp, v_whiskerRight, v_associator_hom, v_whiskerLeft, mul_one])
  triangle _ _ := hom_ext (by
    simp only [v_comp, v_associator_hom, v_whiskerLeft, v_leftUnitor_hom, mul_one, v_whiskerRight,
      v_rightUnitor_hom])

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Tw k G) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `R`-linear structure for any `k`-algebra `R`. -/
instance (R : Type) [CommSemiring R] [Algebra R k] : Linear R (Tw k G) where
  homModule X Y := inferInstanceAs (Module R ↥(diag k X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive (Tw k G) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance (R : Type) [CommSemiring R] [Algebra R k] : MonoidalLinear R (Tw k G) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- The object of degree `g`. -/
abbrev obj (k : Type) [Field k] {G : Type} [Group G] (g : G) : Tw k G := ⟨g⟩

omit [Group G] in
lemma diag_eq_top {g h : G} (e : g = h) : diag k g h = ⊤ :=
  Submodule.eq_top_iff'.2 fun _ hne => (hne e).elim

omit [Group G] in
lemma diag_eq_bot {g h : G} (e : g ≠ h) : diag k g h = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => hx e

/-- Agreement: in `Vec_G` the fusion multiplicity `N^l_{g,h}` is `1` if `l = g h` and `0`
otherwise (the order of the factors matters for non-abelian `G`). -/
theorem fusionCoeff_tw [DecidableEq G] (g h l : G) :
    fusionCoeff k (obj k g) (obj k h) (obj k l) = groupRule G l g h := by
  show Module.finrank k ↥(diag k l (g * h)) = _
  unfold groupRule DijkgraafWitten.fusionMultiplicity
  split_ifs with e
  · rw [diag_eq_top e, finrank_top, Module.finrank_self]
  · rw [diag_eq_bot e, finrank_bot]

open Limits in
/-- A member of an irreducible family has a non-zero identity. -/
theorem id_ne_zero_of_family {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k]
    [Linear k C] [MonoidalCategory C] {I : Type*} {V : I → C}
    (h : IsIrreducibleClosedFamily k V) (i : I) : 𝟙 (V i) ≠ 0 :=
  fun e => h.not_isZero i ((IsZero.iff_id_eq_zero _).2 e)

section FusionAlgebra

open Limits

variable {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalCategory C] {I : Type*} {V : I → C}

/-- The product of two multiples of basis vectors: `r a · s b = r s ∑_c N^c_{a,b} c`, the sum
over the finitely many `c` with `N^c_{a,b} ≠ 0`. -/
theorem mul_single_single (hV : IsIrreducibleClosedFamily k V) (R : Type*) [CommSemiring R]
    (a b : I) (r s : R) :
    FusionRule.mul hV R (Finsupp.single a r) (Finsupp.single b s) =
      (r * s) • ∑ c ∈ (hV.finite_fusionCoeff a b).toFinset,
        Finsupp.single c (fusionCoeff k (V a) (V b) (V c) : R) := by
  simp only [FusionRule.mul, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_smul]

/-- The structure constants of the fusion rule algebra: the coefficient of the basis vector `c`
in the product `a · b` of two basis vectors is `N^c_{a,b} = dim Hom(V c, V a ⊗ V b)`. -/
theorem mul_single_single_apply (hV : IsIrreducibleClosedFamily k V) (R : Type*) [CommSemiring R]
    (a b c : I) :
    FusionRule.mul hV R (Finsupp.single a 1) (Finsupp.single b 1) c =
      (fusionCoeff k (V a) (V b) (V c) : R) := by
  classical
  rw [mul_single_single, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, mul_one,
    one_mul]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h0 : fusionCoeff k (V a) (V b) (V c) = 0 := by
      by_contra h0
      exact h ((hV.finite_fusionCoeff a b).mem_toFinset.2 h0)
    rw [h0, Nat.cast_zero]

/-- The coordinates of a product: `(x · y)_c = ∑_{a,b} x_a y_b N^c_{a,b}`, the sum over the
supports of `x` and `y`. -/
theorem mul_apply (hV : IsIrreducibleClosedFamily k V) (R : Type*) [CommSemiring R]
    (x y : I →₀ R) (c : I) :
    FusionRule.mul hV R x y c =
      x.sum fun a r => y.sum fun b s => r * s * (fusionCoeff k (V a) (V b) (V c) : R) := by
  classical
  have key : ∀ (a b : I) (r s : R),
      FusionRule.mul hV R (Finsupp.single a r) (Finsupp.single b s) c =
        r * s * (fusionCoeff k (V a) (V b) (V c) : R) := fun a b r s => by
    have h := mul_single_single_apply hV R a b c
    rw [mul_single_single] at h ⊢
    rw [Finsupp.smul_apply, smul_eq_mul] at h ⊢
    rw [one_mul, one_mul] at h
    rw [h]
  conv_lhs => rw [← Finsupp.sum_single x, ← Finsupp.sum_single y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply, key]
  exact Finset.sum_comm

/-- On a finite index set the product is the sum over all pairs of indices:
`(x · y)_c = ∑_a ∑_b N^c_{a,b} x_a y_b`. -/
theorem mul_apply_of_fintype [Fintype I] (hV : IsIrreducibleClosedFamily k V) (R : Type*)
    [CommSemiring R] (x y : I →₀ R) (c : I) :
    FusionRule.mul hV R x y c =
      ∑ a, ∑ b, (fusionCoeff k (V a) (V b) (V c) : R) * x a * y b := by
  rw [mul_apply, Finsupp.sum_fintype _ _ fun a => by simp only [Finsupp.sum, zero_mul,
    Finset.sum_const_zero]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_fintype _ _ fun b => by simp only [mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun b _ => by ring

open scoped Classical in
/-- The source's multiplicities: in every decomposition `V a ⊗ V b ≅ ⊕_x V (f x)` the member
`V c` occurs `dim Hom(V c, V a ⊗ V b)` times, so the number does not depend on the chosen
decomposition. -/
theorem fusionCoeff_eq_card_of_decomposition (hV : IsIrreducibleClosedFamily k V) (a b c : I)
    {n : ℕ} (f : Fin n → I) (B : Bicone fun x => V (f x)) (hB : B.IsBilimit)
    (e : B.pt ≅ V a ⊗ V b) :
    fusionCoeff k (V a) (V b) (V c) = (Finset.univ.filter fun x => f x = c).card := by
  let L : (V c ⟶ V a ⊗ V b) ≃ₗ[k] ∀ x, (V c ⟶ V (f x)) :=
    { toFun := fun g x => g ≫ e.inv ≫ B.π x
      map_add' := fun g g' => funext fun x => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r g => funext fun x => Linear.smul_comp _ _ _ _ _ _
      invFun := fun u => (∑ x, u x ≫ B.ι x) ≫ e.hom
      left_inv := fun g => by
        have h : ∑ x, (g ≫ e.inv ≫ B.π x) ≫ B.ι x = g ≫ e.inv := by
          simp only [Category.assoc, ← Preadditive.comp_sum, IsBilimit.total hB, Category.comp_id]
        simp only [h]
        rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      right_inv := fun u => funext fun y => by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.sum_comp]
        rw [Finset.sum_eq_single y (fun x _ hx => by rw [bicone_ι_π_ne B hx, comp_zero])
          fun h => absurd (Finset.mem_univ y) h, bicone_ι_π_self, Category.comp_id] }
  have hd : ∀ i, Module.Finite k (V c ⟶ V i) ∧
      Module.finrank k (V c ⟶ V i) = if i = c then 1 else 0 := fun i => by
    by_cases hi : i = c
    · subst hi
      have hs : ∀ g : V i ⟶ V i, ∃ r : k, r • 𝟙 (V i) = g := fun g =>
        (hV.exists_eq_smul_id i g).imp fun _ h => h.symm
      refine ⟨Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ (𝟙 (V i))) hs, ?_⟩
      rw [if_pos rfl]
      exact finrank_eq_one (𝟙 (V i)) (id_ne_zero_of_family hV i) hs
    · have : Subsingleton (V c ⟶ V i) :=
        subsingleton_of_forall_eq 0 (hV.hom_eq_zero c i (Ne.symm hi))
      exact ⟨inferInstance, by rw [if_neg hi]; exact Module.finrank_zero_of_subsingleton⟩
  have := fun x => (hd (f x)).1
  rw [fusionCoeff, L.finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun x _ => (hd (f x)).2, Finset.sum_boole]
  rfl

/-- Agreement, giving the source's notion back: the product of two basis vectors is read off any
decomposition `V a ⊗ V b ≅ ⊕_x V (f x)`, as the sum of the labels `f x` with their repetitions. -/
theorem mul_single_single_of_decomposition (hV : IsIrreducibleClosedFamily k V) (R : Type*)
    [CommSemiring R] (a b : I) {n : ℕ} (f : Fin n → I) (B : Bicone fun x => V (f x))
    (hB : B.IsBilimit) (e : B.pt ≅ V a ⊗ V b) :
    FusionRule.mul hV R (Finsupp.single a 1) (Finsupp.single b 1) =
      ∑ x, Finsupp.single (f x) 1 := by
  classical
  ext c
  rw [mul_single_single_apply, fusionCoeff_eq_card_of_decomposition hV a b c f B hB e]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

end FusionAlgebra

open Limits in
/-- A real example: in `Vec_G` the simple objects `V_g` form an irreducible family closed under
tensor product, for any group, finite or not. -/
theorem isIrreducibleClosedFamily_tw :
    IsIrreducibleClosedFamily k (fun g : G => obj k g) where
  not_isZero g hz := one_ne_zero (α := k) (congrArg v ((IsZero.iff_id_eq_zero (obj k g)).1 hz))
  exists_eq_smul_id g f := ⟨v f, hom_ext (mul_one _).symm⟩
  hom_eq_zero g h hgh f := hom_ext (f.2 hgh)
  exists_decomposition g h := by
    let B : Bicone fun _ : Fin 1 => obj k (g * h) :=
      { pt := obj k (g * h)
        π := fun _ => 𝟙 _
        ι := fun _ => 𝟙 _
        ι_π := fun x y => by
          obtain rfl := Subsingleton.elim x y
          simp }
    exact ⟨1, fun _ => g * h, B, ⟨isBilimitOfTotal B (by simp [B])⟩, ⟨Iso.refl _⟩⟩

/-- Agreement: the fusion rule algebra of the simple objects of `Vec_G` has the products
`g · h = g h` on basis vectors. The group may be infinite. -/
theorem fusionRuleAlgebra_tw (R : Type) [CommSemiring R] (g h : G) :
    FusionRule.mul (isIrreducibleClosedFamily_tw (k := k) (G := G)) R (Finsupp.single g 1)
      (Finsupp.single h 1) = Finsupp.single (g * h) 1 := by
  classical
  ext c
  rw [mul_single_single_apply, fusionCoeff_tw, groupRule, DijkgraafWitten.fusionMultiplicity, Finsupp.single_apply]
  split_ifs with h₁ h₂ h₂
  · rw [Nat.cast_one]
  · exact (h₂ h₁.symm).elim
  · exact (h₁ h₂.symm).elim
  · rw [Nat.cast_zero]

/-- Agreement: the fusion rule algebra of the simple objects of `Vec_G` is Mathlib's group
algebra `MonoidAlgebra R G`, whose elements are the finitely supported functions on `G`. -/
theorem fusionRuleAlgebra_tw_eq_monoidAlgebra (R : Type) [CommSemiring R]
    (x y : MonoidAlgebra R G) :
    FusionRule.mul (isIrreducibleClosedFamily_tw (k := k) (G := G)) R x.coeff y.coeff =
      (x * y).coeff := by
  classical
  ext c
  rw [mul_apply, MonoidAlgebra.coeff_mul]
  refine Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => ?_
  rw [fusionCoeff_tw, groupRule, DijkgraafWitten.fusionMultiplicity]
  split_ifs with h₁ h₂ h₂
  · rw [Nat.cast_one, mul_one]
  · exact (h₂ h₁.symm).elim
  · exact (h₁ h₂.symm).elim
  · rw [Nat.cast_zero, mul_zero]

/-- The source's main kind of example: the classes of simple objects of a fusion category over
an algebraically closed field, with their chosen representatives, form an irreducible family
closed under tensor product. -/
theorem isIrreducibleClosedFamily_simpleClass (k : Type*) [Field k] [IsAlgClosed k] {C : Type*}
    [Category C] [Preadditive C] [Linear k C] [MonoidalCategory C] [TensorCat.IsMultifusion k C] :
    IsIrreducibleClosedFamily k fun i : TensorCat.SimpleClass C => i.out where
  not_isZero i := Simple.not_isZero i.out
  exists_eq_smul_id i f := TensorCat.exists_eq_smul_id_out k i f
  hom_eq_zero _ _ h f := TensorCat.hom_eq_zero_of_ne k h f
  exists_decomposition _ _ := TensorCat.exists_bilimit_simpleClass_out _

/-- A multiplicity greater than one: in the fusion rule algebra of the complex representations
of `A₄` the three-dimensional simple `V` occurs with coefficient `2` in its square. -/
theorem mul_repA4_self :
    ∀ [TensorCat.IsMultifusion ℂ (FDRep ℂ (alternatingGroup (Fin 4)))]
      [Simple (FDRep.of TensorCat.alternatingFourRep)],
      FusionRule.mul
          (isIrreducibleClosedFamily_simpleClass ℂ (C := FDRep ℂ (alternatingGroup (Fin 4)))) ℕ
          (Finsupp.single (TensorCat.SimpleClass.mk (FDRep.of TensorCat.alternatingFourRep)) 1)
          (Finsupp.single (TensorCat.SimpleClass.mk (FDRep.of TensorCat.alternatingFourRep)) 1)
          (TensorCat.SimpleClass.mk (FDRep.of TensorCat.alternatingFourRep)) = 2 := by
  intro _ _
  rw [mul_single_single_apply, Nat.cast_id]
  let e : (TensorCat.SimpleClass.mk (FDRep.of TensorCat.alternatingFourRep)).out ≅
      FDRep.of TensorCat.alternatingFourRep :=
    (Quotient.exact (Quotient.out_eq
      (TensorCat.SimpleClass.mk (FDRep.of TensorCat.alternatingFourRep)))).some
  exact (Linear.homCongr ℂ e (MonoidalCategory.tensorIso e e)).finrank_eq.trans
    TensorCat.alternatingFourRep_finrank_hom_tensor

/-- The standing data of `mul_repA4_self`: the complex representations of `A₄` form a fusion
category and the three-dimensional representation is simple. -/
theorem isFusion_repA4 : TensorCat.IsFusion ℂ (FDRep ℂ (alternatingGroup (Fin 4))) ∧
    Simple (FDRep.of TensorCat.alternatingFourRep) :=
  ⟨TensorCat.fdRep_isFusion ℂ _, TensorCat.alternatingFourRep_simple⟩

open Limits in
/-- Non-example: a single degree `t ≠ 1` of `Vec_{ℤ/2}` is irreducible, but `V_t ⊗ V_t = V_1`
is no sum of copies of `V_t`, so the family is not closed under tensor product. -/
theorem not_isIrreducibleClosedFamily_degree :
    ¬ IsIrreducibleClosedFamily ℚ
      (fun _ : Unit => obj ℚ (Multiplicative.ofAdd (1 : ZMod 2))) := by
  intro h
  obtain ⟨n, f, B, ⟨hB⟩, ⟨e⟩⟩ := h.exists_decomposition () ()
  have h0 : e.inv = 0 := by
    have hπ : ∀ x, e.inv ≫ B.π x = 0 := fun x =>
      hom_ext ((e.inv ≫ B.π x).2 (by simp only [tensor_as]; decide))
    calc e.inv = e.inv ≫ ∑ x, B.π x ≫ B.ι x := by rw [IsBilimit.total hB, Category.comp_id]
      _ = 0 := by simp [Preadditive.comp_sum, reassoc_of% hπ]
  have h1 := congrArg v e.inv_hom_id
  rw [h0, zero_comp] at h1
  exact zero_ne_one h1

/-- Non-example: the same object listed twice has a non-zero morphism between two different
indices. -/
theorem not_isIrreducibleClosedFamily_twice :
    ¬ IsIrreducibleClosedFamily ℚ (fun _ : Bool => obj ℚ (1 : Multiplicative (ZMod 2))) :=
  fun h => one_ne_zero (congrArg v
    (h.hom_eq_zero false true Bool.false_ne_true (𝟙 (obj ℚ (1 : Multiplicative (ZMod 2))))))

/-- Non-example: `V_1` in complex `Vec_G`, seen as a category over `ℝ`, is not irreducible: its
endomorphism `i` is no real multiple of the identity. -/
theorem not_isIrreducibleClosedFamily_real :
    ¬ IsIrreducibleClosedFamily ℝ (fun _ : Unit => obj ℂ (1 : Multiplicative (ZMod 2))) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_eq_smul_id () (ofEq rfl Complex.I)
  have h1 : Complex.I = r • (1 : ℂ) := congrArg v hr
  simpa using congrArg Complex.im h1

/-- Non-example: a zero object is not irreducible. -/
theorem not_isIrreducibleClosedFamily_zero :
    ¬ IsIrreducibleClosedFamily ℚ (fun _ : Unit => ModuleCat.of ℚ PUnit) :=
  fun h => h.not_isZero () (ModuleCat.isZero_of_subsingleton _)

/-- Guard on the index order of `fusionCoeff` (output last), on `ℤ/3`: `N^2_{1,1} = 1`. -/
theorem fusionCoeff_zmod3_one_one_two :
    fusionCoeff ℚ (obj ℚ (Multiplicative.ofAdd (1 : ZMod 3))) (obj ℚ (Multiplicative.ofAdd 1))
      (obj ℚ (Multiplicative.ofAdd 2)) = 1 := by
  rw [fusionCoeff_tw]; decide

/-- Guard on the index order of `fusionCoeff` (output last), on `ℤ/3`: `N^1_{2,1} = 0`. -/
theorem fusionCoeff_zmod3_two_one_one :
    fusionCoeff ℚ (obj ℚ (Multiplicative.ofAdd (2 : ZMod 3))) (obj ℚ (Multiplicative.ofAdd 1))
      (obj ℚ (Multiplicative.ofAdd 1)) = 0 := by
  rw [fusionCoeff_tw]; decide

/-- Guard on the order of the two inputs of `fusionCoeff`, on `S₃` with `σ = (0 1)`,
`τ = (1 2)`: `N^{στ}_{σ,τ} = 1`. -/
theorem fusionCoeff_perm3_mul :
    fusionCoeff ℚ (obj ℚ (Equiv.swap (0 : Fin 3) 1)) (obj ℚ (Equiv.swap (1 : Fin 3) 2))
      (obj ℚ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) = 1 := by
  rw [fusionCoeff_tw]; decide

/-- Guard on the order of the two inputs of `fusionCoeff`, on `S₃` with `σ = (0 1)`,
`τ = (1 2)`: `N^{τσ}_{σ,τ} = 0`, since `τσ ≠ στ`. -/
theorem fusionCoeff_perm3_mul_swap :
    fusionCoeff ℚ (obj ℚ (Equiv.swap (0 : Fin 3) 1)) (obj ℚ (Equiv.swap (1 : Fin 3) 2))
      (obj ℚ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)) = 0 := by
  rw [fusionCoeff_tw]; decide

/-- The fusion rule algebra of `Vec_{S₃}` is not commutative: `σ · τ ≠ τ · σ` for `σ = (0 1)`,
`τ = (1 2)`. -/
theorem fusionRuleAlgebra_perm3_not_comm :
    FusionRule.mul (isIrreducibleClosedFamily_tw (k := ℚ) (G := Equiv.Perm (Fin 3))) ℚ
        (Finsupp.single (Equiv.swap (0 : Fin 3) 1) 1)
        (Finsupp.single (Equiv.swap (1 : Fin 3) 2) 1) ≠
      FusionRule.mul (isIrreducibleClosedFamily_tw (k := ℚ) (G := Equiv.Perm (Fin 3))) ℚ
        (Finsupp.single (Equiv.swap (1 : Fin 3) 2) 1)
        (Finsupp.single (Equiv.swap (0 : Fin 3) 1) 1) := by
  rw [fusionRuleAlgebra_tw, fusionRuleAlgebra_tw]
  intro h
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  exact hne ((Finsupp.single_left_injective (one_ne_zero : (1 : ℚ) ≠ 0)) h)

section Reuse

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]
  [MonoidalCategory C]

/-- Reuse (`qt-def-fusion-coefficients-fusion-basis`): the library's fusion rule
`MonoidalCategory.fusionCoeff` on simple classes is `CategoryTheory.fusionCoeff` on their chosen
representatives; the latter is its object-level generalisation. -/
theorem monoidalCategory_fusionCoeff_eq (i j l : SimpleClass C) :
    MonoidalCategory.fusionCoeff k i j l =
      CategoryTheory.fusionCoeff k i.1.out j.1.out l.1.out :=
  rfl

/-- Link with the tensor-category library: its fusion multiplicity `TensorCat.fusionCoeff`
(`N_{XY}^Z`, the dimension of `Hom(Z, X ⊗ Y)`) is `CategoryTheory.fusionCoeff`, with the arguments
in the same order: the two factors, then the summand. -/
theorem tensorCat_fusionCoeff_eq (a b c : C) :
    TensorCat.fusionCoeff k a b c = CategoryTheory.fusionCoeff k a b c :=
  rfl

end Reuse

section AbelianLink

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [TensorCat.IsMultifusion k C] {I : Type*} (X : I → C)

/-- Link with the fusion coefficients of a family of objects of an abelian monoidal category,
`CategoryTheory.Abelian.fusionCoeff`: the multiplicity `[X_j ⊗ X_l : X_i]` of `X_i` in a
Jordan–Hölder series of `X_j ⊗ X_l`. In a multifusion category over an algebraically closed
field, for a family `X` with `X_i` simple, that multiplicity is `CategoryTheory.fusionCoeff` of
`X_j`, `X_l` and `X_i`, the dimension of `Hom(X_i, X_j ⊗ X_l)`. The upper index is the first
argument there and the last argument here. -/
theorem abelian_fusionCoeff_eq (i j l : I) [Simple (X i)] :
    Abelian.fusionCoeff X i j l = CategoryTheory.fusionCoeff k (X j) (X l) (X i) :=
  (Abelian.tensorCat_fusionCoeff_eq k X i j l).symm

end AbelianLink

open scoped Classical in
/-- Characterisation (easiest instance): in `Vec_G` the left basis vector `(gh, 1, 1)` of
`Hom(ghl, (g ⊗ h) ⊗ l)` is the canonical (scalar `1`) morphism. -/
theorem recouplingLeft_tw (g h l : G) :
    recouplingLeft k (obj k) g h l (g * h * l)
        (DirectSum.lof k G _ (g * h)
          ((ofEq (A := obj k (g * h * l)) (B := obj k (g * h) ⊗ obj k l) rfl 1) ⊗ₜ[k]
            (ofEq (A := obj k (g * h)) (B := obj k g ⊗ obj k h) rfl 1))) =
      ofEq (A := obj k (g * h * l)) (B := (obj k g ⊗ obj k h) ⊗ obj k l) rfl 1 := by
  apply hom_ext
  simp only [recouplingLeft, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      v_comp, v_ofEq, v_whiskerRight, mul_one]

open scoped Classical in
/-- Characterisation (easiest instance): in `Vec_G` (trivial associator) the two recoupling bases
coincide, `(gh, 1, 1) = (hl, 1, 1)`, i.e. the 6j-symbol is `1`. -/
theorem recouplingLeft_eq_recouplingRight_tw (g h l : G) :
    recouplingLeft k (obj k) g h l (g * h * l)
        (DirectSum.lof k G _ (g * h)
          ((ofEq (A := obj k (g * h * l)) (B := obj k (g * h) ⊗ obj k l) rfl 1) ⊗ₜ[k]
            (ofEq (A := obj k (g * h)) (B := obj k g ⊗ obj k h) rfl 1))) =
      recouplingRight k (obj k) g h l (g * h * l)
        (DirectSum.lof k G _ (h * l)
          ((ofEq (A := obj k (g * h * l)) (B := obj k g ⊗ obj k (h * l)) (mul_assoc g h l) 1)
            ⊗ₜ[k] (ofEq (A := obj k (h * l)) (B := obj k h ⊗ obj k l) rfl 1))) := by
  apply hom_ext
  simp only [recouplingLeft, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      v_comp, v_ofEq, v_whiskerRight, mul_one, recouplingRight, v_whiskerLeft, v_associator_inv]

@[simp] lemma v_smul {X Y : Tw k G} (r : k) (f : X ⟶ Y) : v (r • f) = r * v f := rfl

lemma eq_smul_ofEq {X Y : Tw k G} (e : X.as = Y.as) (f : X ⟶ Y) : f = v f • ofEq e 1 :=
  hom_ext (by simp only [v_smul, v_ofEq, mul_one])

open scoped Classical in
/-- Characterisation (easiest instance): in `Vec_G` the right basis vector `(hl, x, y)` of
`Hom(ghl, (g ⊗ h) ⊗ l)`, for arbitrary scalars `x, y`, is the morphism with scalar `x y`. -/
theorem recouplingRight_tw_smul (g h l : G) (x y : k) :
    recouplingRight k (obj k) g h l (g * h * l)
        (DirectSum.lof k G _ (h * l)
          ((ofEq (A := obj k (g * h * l)) (B := obj k g ⊗ obj k (h * l)) (mul_assoc g h l) x)
            ⊗ₜ[k] (ofEq (A := obj k (h * l)) (B := obj k h ⊗ obj k l) rfl y))) =
      ofEq (A := obj k (g * h * l)) (B := (obj k g ⊗ obj k h) ⊗ obj k l) rfl (x * y) := by
  apply hom_ext
  simp only [recouplingRight, DirectSum.toModule_lof, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, v_comp, v_ofEq, v_whiskerLeft, v_associator_inv, mul_one]

open scoped Classical in
/-- Characterisation (easiest instance): in `Vec_G` the second recoupling map
`⊕_m H^d_{g,m} ⊗ H^m_{h,l} → Hom(d, (g ⊗ h) ⊗ l)` is bijective for all `g, h, l, d` (including the
zero summands `m ≠ h l` and the case `d ≠ g h l`), so the vectors `(m, C, D)` form a basis. -/
theorem bijective_recouplingRight_tw (g h l d : G) :
    Function.Bijective (recouplingRight k (obj k) g h l d) := by
  let ψ : (obj k d ⟶ (obj k g ⊗ obj k h) ⊗ obj k l) →ₗ[k]
      DirectSum G (fun m => TensorProduct k (obj k d ⟶ obj k g ⊗ obj k m)
        (obj k m ⟶ obj k h ⊗ obj k l)) :=
    DirectSum.lof k G _ (h * l) ∘ₗ
      (TensorProduct.mk k _ _).flip (ofEq (A := obj k (h * l)) (B := obj k h ⊗ obj k l) rfl 1) ∘ₗ
        Linear.rightComp k (obj k d) (α_ (obj k g) (obj k h) (obj k l)).hom
  have h1 : recouplingRight k (obj k) g h l d ∘ₗ ψ = LinearMap.id := by
    refine LinearMap.ext fun z => hom_ext ?_
    simp only [ψ, recouplingRight, LinearMap.comp_apply, Linear.rightComp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply, v_comp, v_ofEq, v_whiskerLeft,
      v_associator_hom, v_associator_inv, mul_one, LinearMap.id_apply]
  have h2 : ψ ∘ₗ recouplingRight k (obj k) g h l d = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun m => TensorProduct.ext' fun x y => ?_
    by_cases hm : m = h * l
    · subst hm
      simp only [ψ, recouplingRight, LinearMap.comp_apply, Linear.rightComp_apply,
        LinearMap.flip_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.id_apply]
      congr 1
      conv_rhs => rw [eq_smul_ofEq rfl y, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      exact hom_ext (by
        simp only [v_comp, v_whiskerLeft, v_associator_hom, v_associator_inv, v_smul]; ring)
    · have hy : y = 0 := hom_ext (y.2 hm)
      simp only [hy, TensorProduct.tmul_zero, map_zero]
  exact ⟨fun a b hab => by
      simpa only [← LinearMap.comp_apply, h2, LinearMap.id_apply] using congrArg ψ hab,
    fun z => ⟨ψ z, by rw [← LinearMap.comp_apply, h1, LinearMap.id_apply]⟩⟩

open scoped Classical in
/-- Characterisation (easiest instance): in `Vec_G` the first recoupling map
`⊕_n H^d_{n,l} ⊗ H^n_{g,h} → Hom(d, (g ⊗ h) ⊗ l)` is bijective for all `g, h, l, d` (including the
zero summands `n ≠ g h` and the case `d ≠ g h l`), so the vectors `(n, A, B)` form a basis. -/
theorem bijective_recouplingLeft_tw (g h l d : G) :
    Function.Bijective (recouplingLeft k (obj k) g h l d) := by
  let ψ : (obj k d ⟶ (obj k g ⊗ obj k h) ⊗ obj k l) →ₗ[k]
      DirectSum G (fun n => TensorProduct k (obj k d ⟶ obj k n ⊗ obj k l)
        (obj k n ⟶ obj k g ⊗ obj k h)) :=
    DirectSum.lof k G _ (g * h) ∘ₗ
      (TensorProduct.mk k _ _).flip (ofEq (A := obj k (g * h)) (B := obj k g ⊗ obj k h) rfl 1) ∘ₗ
        Linear.rightComp k (obj k d) (𝟙 ((obj k g ⊗ obj k h) ⊗ obj k l))
  have h1 : recouplingLeft k (obj k) g h l d ∘ₗ ψ = LinearMap.id := by
    refine LinearMap.ext fun z => hom_ext ?_
    simp only [ψ, recouplingLeft, LinearMap.comp_apply, Linear.rightComp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply, v_comp, v_ofEq, v_whiskerRight, v_id,
      mul_one, LinearMap.id_apply]
  have h2 : ψ ∘ₗ recouplingLeft k (obj k) g h l d = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun n => TensorProduct.ext' fun x y => ?_
    by_cases hn : n = g * h
    · subst hn
      simp only [ψ, recouplingLeft, LinearMap.comp_apply, Linear.rightComp_apply,
        LinearMap.flip_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.id_apply]
      congr 1
      conv_rhs => rw [eq_smul_ofEq rfl y, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      exact hom_ext (by simp only [v_comp, v_whiskerRight, v_id, v_smul]; ring)
    · have hy : y = 0 := hom_ext (y.2 hn)
      simp only [hy, TensorProduct.tmul_zero, map_zero]
  exact ⟨fun a b hab => by
      simpa only [← LinearMap.comp_apply, h2, LinearMap.id_apply] using congrArg ψ hab,
    fun z => ⟨ψ z, by rw [← LinearMap.comp_apply, h1, LinearMap.id_apply]⟩⟩

/-- On the trivial fusion rule (`I` a point, `1 ⊗ 1 = 1`) the constant symbol `c` is a set
of 6j-symbols exactly when `c = 1`: unitarity gives `c² = 1`, the pentagon `c² = c³`. -/
theorem isUnitaryAssociativity_unit_iff (c : ℤ) :
    IsUnitaryAssociativity (fun _ _ _ : Unit => 1) (fun _ _ _ _ => Matrix.of fun _ _ => c) ↔ c = 1 := by
  constructor
  · intro h
    have hp : c * c = c * c * c := by
      simpa only [mul_eq_mul_right_iff, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          Matrix.of_apply, Finset.sum_const, Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one,
          one_mul, PUnit.default_eq_unit] using h.2.2 () () () () () () () () () 0 0 0 0 0 0
    have hu : c * c = 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fin.isValue, Matrix.mul_apply,
          Matrix.of_apply, Matrix.transpose_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_sigma, Finset.univ_unique, PUnit.default_eq_unit, Fintype.card_prod,
          Fintype.card_unique, mul_one, Finset.card_singleton, smul_eq_mul, Int.nsmul_eq_mul,
          Nat.cast_one, one_mul, Matrix.one_apply_eq] using
        congrFun (congrFun (h.1 () () () ()) ⟨(), 0, 0⟩) ⟨(), 0, 0⟩
    linear_combination (-c) * hu - hp + hu
  · rintro rfl
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    · ext ⟨⟨⟩, i1, i2⟩ ⟨⟨⟩, j1, j2⟩
      obtain rfl : i1 = j1 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : i2 = j2 := Subsingleton.elim (α := Fin 1) _ _
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.of_apply,
          Matrix.transpose_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_sigma,
          Finset.univ_unique, PUnit.default_eq_unit, Fintype.card_prod, Fintype.card_unique,
          Finset.card_singleton, smul_eq_mul, Int.nsmul_eq_mul, Nat.cast_one, Matrix.one_apply_eq]
    · ext ⟨⟨⟩, i1, i2⟩ ⟨⟨⟩, j1, j2⟩
      obtain rfl : i1 = j1 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : i2 = j2 := Subsingleton.elim (α := Fin 1) _ _
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_sigma, Finset.univ_unique, PUnit.default_eq_unit, Fintype.card_prod,
          Fintype.card_unique, Finset.card_singleton, smul_eq_mul, Int.nsmul_eq_mul, Nat.cast_one,
          Matrix.one_apply_eq]
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.of_apply, mul_one,
        Finset.sum_const, Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one,
        PUnit.default_eq_unit]

section DW

variable [DecidableEq G]

lemma eq_of_fin {c a b : G} (x : Fin (groupRule G c a b)) : c = a * b := by
  by_contra e
  have := x.2
  simp only [groupRule, DijkgraafWitten.fusionMultiplicity, e, ↓reduceIte, not_lt_zero] at this

lemma fin_eq {c a b : G} (x y : Fin (groupRule G c a b)) : x = y := Fin.ext (by
  have := x.2; have := y.2; simp only [groupRule, DijkgraafWitten.fusionMultiplicity] at *; split_ifs at * <;> omega)

instance (c a b : G) : Subsingleton (Fin (groupRule G c a b)) := ⟨fin_eq⟩

instance (a b c d : G) : Subsingleton (LeftLabel (groupRule G) a b c d) := ⟨by
  rintro ⟨n, A, B⟩ ⟨n', A', B'⟩
  obtain rfl := eq_of_fin B; obtain rfl := eq_of_fin B'
  rw [fin_eq A A', fin_eq B B']⟩

instance (a b c d : G) : Subsingleton (RightLabel (groupRule G) a b c d) := ⟨by
  rintro ⟨m, C, D⟩ ⟨m', C', D'⟩
  obtain rfl := eq_of_fin D; obtain rfl := eq_of_fin D'
  rw [fin_eq C C', fin_eq D D']⟩

/-- The Dijkgraaf–Witten matrices of a function `α` of three group elements, over the
fusion rule of the group. A left and a right label exist only on a flat colouring and are then
unique, so the matrix of `(a, b, c, d)` has at most one entry, which is `α(a, b, c)`. -/
def groupSixj {K : Type} (α : G → G → G → K) (a b c d : G) :
    Matrix (LeftLabel (groupRule G) a b c d) (RightLabel (groupRule G) a b c d) K :=
  Matrix.of fun _ _ => α a b c

/-- Characterisation: the Dijkgraaf–Witten symbols of a unitary 3-cocycle
(`δα = 1`, `|α| = 1`) are unitary and satisfy the pentagon, which is the cocycle condition. -/
theorem isUnitaryAssociativity_groupSixj [Fintype G] {K : Type} [CommRing K] [StarRing K]
    (α : G → G → G → K)
    (hα : ∀ a b c d, α b c d * α a (b * c) d * α a b c = α (a * b) c d * α a b (c * d))
    (hu : ∀ a b c, star (α a b c) * α a b c = 1) :
    IsUnitaryAssociativity (groupRule G) (groupSixj α) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, ?_⟩
  · ext x y
    obtain rfl := Subsingleton.elim x y
    obtain ⟨n, A, B⟩ := x
    obtain rfl := eq_of_fin B
    obtain rfl := eq_of_fin A
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_subsingleton _
      (⟨b * c, ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩,
          ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩⟩ :
        RightLabel (groupRule G) a b c (a * b * c))]
    simp only [groupSixj, Matrix.of_apply, Matrix.conjTranspose_apply, mul_comm _ (star _), hu]
  · ext x y
    obtain rfl := Subsingleton.elim x y
    obtain ⟨m, C, D⟩ := x
    obtain rfl := eq_of_fin D
    obtain rfl := eq_of_fin C
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_subsingleton _
      (⟨a * b, ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩,
          ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩⟩ :
        LeftLabel (groupRule G) a b c (a * (b * c)))]
    simp only [groupSixj, Matrix.conjTranspose_apply, Matrix.of_apply, hu]
  · intro a b c d p e f g h X Y Z C' D' D
    obtain rfl := eq_of_fin Z
    obtain rfl := eq_of_fin Y
    obtain rfl := eq_of_fin X
    obtain rfl := eq_of_fin D
    obtain rfl := eq_of_fin D'
    rw [Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (a * b * c * d) (a * b) (c * d))),
      Fintype.sum_eq_single (b * c),
      Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (a * b * c) a (b * c))),
      Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (b * c) b c)),
      Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (b * (c * d)) (b * c) d))]
    · simp only [groupSixj, mul_assoc, Matrix.of_apply]
      linear_combination (hα a b c d).symm
    · intro q hq
      have : IsEmpty (Fin (groupRule G (a * b * c) a q)) :=
        ⟨fun x => hq (mul_left_cancel ((eq_of_fin x).symm.trans (mul_assoc a b c)))⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]

/-- The generator of `ℤ/2`, written multiplicatively. -/
abbrev t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Non-instance: `α(x, y, z) = (-1)^{xy}` on `ℤ/2` is not a 3-cocycle (`δα(t,t,t,t) = -1`), and
its Dijkgraaf–Witten symbols violate the pentagon relation. -/
theorem not_isUnitaryAssociativity_groupSixj_noncocycle :
    ¬ IsUnitaryAssociativity (groupRule (Multiplicative (ZMod 2)))
      (groupSixj fun x y _ => if x = t ∧ y = t then (-1 : ℤ) else 1) := by
  intro hW
  have := hW.2.2 t t t t (t * t * t * t) (t * t * t) (t * t) (t * t) (t * (t * t))
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  revert this
  decide

/-- The cocycle `α = 1` on `ℤ/2` with values in `ℤ`; its Dijkgraaf–Witten symbols are the
6j-symbols of `Vec_{ℤ/2}` (two simple objects `1, t`, `t ⊗ t = 1`). -/
def oneCocycle (_ _ _ : Multiplicative (ZMod 2)) : ℤ := 1

/-- Inhabitant: the Dijkgraaf–Witten 6j-symbols of `α = 1` on the group `ℤ/2`. These are the
6j-symbols for `Vec_{ℤ/2}`, whose labels are `1` and `t`, with `t` its own inverse under fusion
(see Ohtsuki §9.1, the case of trivial `α`). -/
theorem isUnitaryAssociativity_vecZmod2 :
    IsUnitaryAssociativity (groupRule (Multiplicative (ZMod 2))) (groupSixj oneCocycle) :=
  isUnitaryAssociativity_groupSixj oneCocycle (fun _ _ _ _ => by simp only [oneCocycle, mul_one])
    (fun _ _ _ => by simp only [oneCocycle, star_one, mul_one])

/-- The label set of `Vec_{ℤ/2}` has two elements (the model is not the one-label rule). -/
theorem card_labels_zmod2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Fintype.card_multiplicative, ZMod.card]

/-- Kitaev's semion `3`-cocycle on `ℤ/2`: `α(t, t, t) = -1` and `α = 1` elsewhere,
`α(x, y, z) = (-1)^{xyz}` in additive notation. -/
def semionCocycle (x y z : Multiplicative (ZMod 2)) : ℤ :=
  if x = t ∧ y = t ∧ z = t then -1 else 1

/-- The semion cochain is a `3`-cocycle (`δα = 1`), by the sixteen-case check. -/
theorem semionCocycle_cocycle : ∀ a b c d : Multiplicative (ZMod 2),
    semionCocycle b c d * semionCocycle a (b * c) d * semionCocycle a b c =
      semionCocycle (a * b) c d * semionCocycle a b (c * d) := by decide

/-- The semion cochain squares to `1` (its values are `±1`). -/
theorem semionCocycle_mul_self : ∀ a b c : Multiplicative (ZMod 2),
    semionCocycle a b c * semionCocycle a b c = 1 := by decide

/-- The semion cochain is unitary for the trivial star of `ℤ`: `star α · α = 1`. -/
theorem semionCocycle_unitary (a b c : Multiplicative (ZMod 2)) :
    star (semionCocycle a b c) * semionCocycle a b c = 1 := by
  rw [star_trivial]; exact semionCocycle_mul_self a b c

/-- Inhabitant: the Dijkgraaf–Witten 6j-symbols of the semion cocycle on `ℤ/2` — the 6j-symbols of
the semion fusion category `Vec_{ℤ/2}^ω` (two labels, `W(t,t,t) = -1`, non-trivial associator). -/
theorem isUnitaryAssociativity_semion :
    IsUnitaryAssociativity (groupRule (Multiplicative (ZMod 2))) (groupSixj semionCocycle) :=
  isUnitaryAssociativity_groupSixj semionCocycle semionCocycle_cocycle semionCocycle_unitary

/-- The semion symbols are not the all-ones symbols — on the flat tetrahedron with every
edge coloured `t` the single entry is `-1`. -/
theorem groupSixj_semion_ttt :
    groupSixj semionCocycle t t t (t * t * t)
      ⟨t * t, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨t * t, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = -1 := by
  rw [groupSixj, Matrix.of_apply]; decide

/-- The two sets of symbols differ, so the semion model is not the `Vec_{ℤ/2}` model. -/
theorem groupSixj_semion_ne_vecZmod2 :
    groupSixj semionCocycle t t t (t * t * t) ≠ groupSixj oneCocycle t t t (t * t * t) := by
  intro h
  have := congrFun (congrFun h ⟨t * t, ⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    ⟨t * t, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  rw [groupSixj_semion_ttt, groupSixj, Matrix.of_apply] at this
  exact absurd this (by decide)

/-- The generator of `H³(ℤ/3, μ₃)` with values in `𝔽₇ˣ ⊇ μ₃ = {1, 2, 4}`:
`α(a, b, c) = 2^(a · ⌊(b + c) / 3⌋)`, with `a`, `b`, `c` read in `{0, 1, 2}`. -/
def zmod3Cocycle (a b c : Multiplicative (ZMod 3)) : ZMod 7 :=
  2 ^ ((Multiplicative.toAdd a).val * (((Multiplicative.toAdd b).val +
    (Multiplicative.toAdd c).val) / 3))

/-- The function `zmod3Cocycle` is a 3-cocycle of `ℤ/3`. -/
theorem zmod3Cocycle_cocycle : ∀ a b c d : Multiplicative (ZMod 3),
    zmod3Cocycle b c d * zmod3Cocycle a (b * c) d * zmod3Cocycle a b c =
      zmod3Cocycle (a * b) c d * zmod3Cocycle a b (c * d) := by decide

/-- Value: for the 3-cocycle `zmod3Cocycle` of `ℤ/3`, which is not symmetric under reversal of its
arguments, the symbol of the flat tetrahedron with `g₁ = g₂ = 1`, `g₃ = 2` is
`α(1, 1, 2) = 2`, while `α(2, 1, 1) = 1`. -/
theorem groupSixj_zmod3_one_one_two :
    groupSixj zmod3Cocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1)
      ⟨Multiplicative.ofAdd 2, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
      ⟨Multiplicative.ofAdd 0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = 2 ∧
    zmod3Cocycle (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 := by
  refine ⟨?_, by decide⟩
  rw [groupSixj, Matrix.of_apply]; decide

/-- Guard on the argument order of `LeftLabel`, over any group (abelian or not): a left label
`(n, A, B)` for `(a, b, c, d)` exists exactly when `d = (a b) c`. -/
theorem nonempty_leftLabel_ofGroup_iff (a b c d : G) :
    Nonempty (LeftLabel (groupRule G) a b c d) ↔ d = a * b * c := by
  constructor
  · rintro ⟨⟨n, A, B⟩⟩
    obtain rfl := eq_of_fin B
    exact eq_of_fin A
  · rintro rfl
    exact ⟨⟨a * b, ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩,
      ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩⟩⟩

/-- Guard on the argument order of `RightLabel`, over any group (abelian or not): a right label
`(m, C, D)` for `(a, b, c, d)` exists exactly when `d = a (b c)`. -/
theorem nonempty_rightLabel_ofGroup_iff (a b c d : G) :
    Nonempty (RightLabel (groupRule G) a b c d) ↔ d = a * (b * c) := by
  constructor
  · rintro ⟨⟨m, C, D⟩⟩
    obtain rfl := eq_of_fin D
    exact eq_of_fin C
  · rintro rfl
    exact ⟨⟨b * c, ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩,
      ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩⟩⟩

/-- The intermediate label of a left label of a group fusion rule is forced: `n = a b`. -/
theorem leftLabel_ofGroup_fst {a b c d : G} (x : LeftLabel (groupRule G) a b c d) :
    x.1 = a * b :=
  eq_of_fin x.2.2

/-- The intermediate label of a right label of a group fusion rule is forced: `m = b c`. -/
theorem rightLabel_ofGroup_fst {a b c d : G} (y : RightLabel (groupRule G) a b c d) :
    y.1 = b * c :=
  eq_of_fin y.2.2

/-- Count: a group fusion rule has one left label for `(a, b, c, d)` if `d = a b c` and none
otherwise. -/
theorem card_leftLabel_ofGroup [Fintype G] (a b c d : G) :
    Fintype.card (LeftLabel (groupRule G) a b c d) = if d = a * b * c then 1 else 0 := by
  split_ifs with h
  · have := (nonempty_leftLabel_ofGroup_iff a b c d).2 h
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.2 inferInstance) Fintype.card_pos
  · exact Fintype.card_eq_zero_iff.2
      ⟨fun x => h ((nonempty_leftLabel_ofGroup_iff a b c d).1 ⟨x⟩)⟩

/-- Count: a group fusion rule has one right label for `(a, b, c, d)` if `d = a b c` and none
otherwise. -/
theorem card_rightLabel_ofGroup [Fintype G] (a b c d : G) :
    Fintype.card (RightLabel (groupRule G) a b c d) = if d = a * b * c then 1 else 0 := by
  split_ifs with h
  · have := (nonempty_rightLabel_ofGroup_iff a b c d).2 (h.trans (mul_assoc a b c))
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.2 inferInstance) Fintype.card_pos
  · exact Fintype.card_eq_zero_iff.2 ⟨fun y =>
      h (((nonempty_rightLabel_ofGroup_iff a b c d).1 ⟨y⟩).trans (mul_assoc a b c).symm)⟩

/-- Guard on a non-abelian group: on `S₃` with `σ = (0 1)` and `τ = (1 2)` the left labels for
`(σ, τ, σ)` sit over `d = σ τ σ`, and there is none over `d = τ`, which is the value `τ σ σ = σ σ τ`
that reading either fusion coefficient in the opposite order would ask for. -/
theorem leftLabel_perm3 :
    Nonempty (LeftLabel (groupRule (Equiv.Perm (Fin 3))) (Equiv.swap 0 1) (Equiv.swap 1 2)
        (Equiv.swap 0 1) (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1)) ∧
      IsEmpty (LeftLabel (groupRule (Equiv.Perm (Fin 3))) (Equiv.swap 0 1) (Equiv.swap 1 2)
        (Equiv.swap 0 1) (Equiv.swap 1 2)) := by
  refine ⟨(nonempty_leftLabel_ofGroup_iff _ _ _ _).2 rfl, not_nonempty_iff.1 fun h => ?_⟩
  exact absurd ((nonempty_leftLabel_ofGroup_iff _ _ _ _).1 h) (by decide)

/-- Guard on a non-abelian group: on `S₃` with `σ = (0 1)` and `τ = (1 2)` the right labels for
`(σ, τ, σ)` sit over `d = σ (τ σ)`, and there is none over `d = τ`, which is the value
`(τ σ) σ = σ (σ τ)` that reading either fusion coefficient in the opposite order would ask for. -/
theorem rightLabel_perm3 :
    Nonempty (RightLabel (groupRule (Equiv.Perm (Fin 3))) (Equiv.swap 0 1) (Equiv.swap 1 2)
        (Equiv.swap 0 1) (Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1))) ∧
      IsEmpty (RightLabel (groupRule (Equiv.Perm (Fin 3))) (Equiv.swap 0 1) (Equiv.swap 1 2)
        (Equiv.swap 0 1) (Equiv.swap 1 2)) := by
  refine ⟨(nonempty_rightLabel_ofGroup_iff _ _ _ _).2 rfl, not_nonempty_iff.1 fun h => ?_⟩
  exact absurd ((nonempty_rightLabel_ofGroup_iff _ _ _ _).1 h) (by decide)

/-- Link with the recoupling bases, in `Vec_G`: the number of left labels for `(g, h, l, d)` is
the dimension of `Hom(d, (g ⊗ h) ⊗ l)`, the space of which the left recoupling vectors form a
basis (`bijective_recouplingLeft_tw`). -/
theorem card_leftLabel_tw [Fintype G] (g h l d : G) :
    Fintype.card (LeftLabel (groupRule G) g h l d) =
      Module.finrank k (obj k d ⟶ (obj k g ⊗ obj k h) ⊗ obj k l) := by
  rw [card_leftLabel_ofGroup]
  show _ = Module.finrank k ↥(diag k d (g * h * l))
  split_ifs with e
  · rw [diag_eq_top e, finrank_top, Module.finrank_self]
  · rw [diag_eq_bot e, finrank_bot]

/-- Link with the recoupling bases, in `Vec_G`: the number of right labels for `(g, h, l, d)` is
the dimension of `Hom(d, (g ⊗ h) ⊗ l)`, the space of which the right recoupling vectors form a
basis (`bijective_recouplingRight_tw`). -/
theorem card_rightLabel_tw [Fintype G] (g h l d : G) :
    Fintype.card (RightLabel (groupRule G) g h l d) =
      Module.finrank k (obj k d ⟶ (obj k g ⊗ obj k h) ⊗ obj k l) := by
  rw [card_rightLabel_ofGroup]
  show _ = Module.finrank k ↥(diag k d (g * h * l))
  split_ifs with e
  · rw [diag_eq_top e, finrank_top, Module.finrank_self]
  · rw [diag_eq_bot e, finrank_bot]

end DW

section LabelCount

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]
  [MonoidalCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)] {I : Type*} [Fintype I] (V : I → C)

/-- Link with the recoupling bases, in any linear monoidal category with finite-dimensional
morphism spaces: for the fusion rule `N^c_{a,b} = dim Hom(V c, V a ⊗ V b)` of a finite family
`V`, the number of left labels `(n, A, B)` for `(a, b, c, d)` is the dimension of
`⊕_n H^d_{n,c} ⊗ H^n_{a,b}`, the domain of `recouplingLeft`. -/
theorem card_leftLabel_eq_finrank (a b c d : I) :
    Fintype.card (LeftLabel (fun c a b => fusionCoeff k (V a) (V b) (V c)) a b c d) =
      Module.finrank k
        (DirectSum I fun n => TensorProduct k (V d ⟶ V n ⊗ V c) (V n ⟶ V a ⊗ V b)) := by
  rw [Module.finrank_directSum]
  refine Fintype.card_sigma.trans (Finset.sum_congr rfl fun n _ => ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_tensorProduct]
  rfl

/-- Link with the recoupling bases, in any linear monoidal category with finite-dimensional
morphism spaces: for the fusion rule `N^c_{a,b} = dim Hom(V c, V a ⊗ V b)` of a finite family
`V`, the number of right labels `(m, C, D)` for `(a, b, c, d)` is the dimension of
`⊕_m H^d_{a,m} ⊗ H^m_{b,c}`, the domain of `recouplingRight`. -/
theorem card_rightLabel_eq_finrank (a b c d : I) :
    Fintype.card (RightLabel (fun c a b => fusionCoeff k (V a) (V b) (V c)) a b c d) =
      Module.finrank k
        (DirectSum I fun m => TensorProduct k (V d ⟶ V a ⊗ V m) (V m ⟶ V b ⊗ V c)) := by
  rw [Module.finrank_directSum]
  refine Fintype.card_sigma.trans (Finset.sum_congr rfl fun n _ => ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_tensorProduct]
  rfl

end LabelCount

/-- If a fusion rule `N` carries unitary matrices with the pentagon (`FusionRule.IsUnitaryAssociativity N W`, over a nontrivial ring), then the recoupling label sets `FusionRule.LeftLabel N a b c d` and `FusionRule.RightLabel N a b c d` have the same number of elements (a unitary matrix is square), so the two bracketings have the same multiplicities: `∑ₙ N^d_{n,c} N^n_{a,b} = ∑ₘ N^d_{a,m} N^m_{b,c}`. -/
theorem card_labels_eq_of_isUnitaryAssociativity {I : Type} [Fintype I] [DecidableEq I]
    (N : I → I → I → ℕ) {K : Type} [CommRing K] [StarRing K] [Nontrivial K]
    {W : ∀ a b c d : I, Matrix (FusionRule.LeftLabel N a b c d) (FusionRule.RightLabel N a b c d) K}
    (hW : FusionRule.IsUnitaryAssociativity N W) :
    (∀ a b c d : I, Fintype.card (FusionRule.LeftLabel N a b c d) =
        Fintype.card (FusionRule.RightLabel N a b c d)) ∧
      ∀ a b c d : I, ∑ n, N d n c * N n a b = ∑ m, N d a m * N m b c := by
  have hcard : ∀ a b c d : I, Fintype.card (FusionRule.LeftLabel N a b c d) =
      Fintype.card (FusionRule.RightLabel N a b c d) := fun a b c d =>
    Matrix.square_of_invertible (W a b c d) (W a b c d).conjTranspose
      (hW.1 a b c d) (hW.2.1 a b c d)
  refine ⟨hcard, fun a b c d => ?_⟩
  simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] using hcard a b c d

/-- If the multiplicities of an irreducible family closed under tensor product carry unitary
matrices with the pentagon, its fusion rule algebra is associative. -/
theorem mul_assoc_of_isUnitaryAssociativity {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k]
    [Linear k C] [MonoidalCategory C] {I : Type} [Fintype I] [DecidableEq I] {V : I → C}
    (hV : IsIrreducibleClosedFamily k V) {K : Type} [CommRing K] [StarRing K] [Nontrivial K]
    {W : ∀ a b c d : I, Matrix
      (FusionRule.LeftLabel (fun c a b => fusionCoeff k (V a) (V b) (V c)) a b c d)
      (FusionRule.RightLabel (fun c a b => fusionCoeff k (V a) (V b) (V c)) a b c d) K}
    (hW : FusionRule.IsUnitaryAssociativity (fun c a b => fusionCoeff k (V a) (V b) (V c)) W)
    (R : Type) [CommSemiring R] (x y z : I →₀ R) :
    FusionRule.mul hV R (FusionRule.mul hV R x y) z =
      FusionRule.mul hV R x (FusionRule.mul hV R y z) := by
  have hsum := (card_labels_eq_of_isUnitaryAssociativity _ hW).2
  have hbasis : ∀ (a b c : I) (r s t : R),
      FusionRule.mul hV R (FusionRule.mul hV R (Finsupp.single a r) (Finsupp.single b s))
          (Finsupp.single c t) =
        FusionRule.mul hV R (Finsupp.single a r)
          (FusionRule.mul hV R (Finsupp.single b s) (Finsupp.single c t)) :=
    fun a b c r s t => by
      ext d
      have h := congrArg (Nat.cast : ℕ → R) (hsum a b c d)
      simp only [mul_apply_of_fintype, Finsupp.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp only [Nat.cast_sum, Nat.cast_mul] at h
      calc ∑ n, (fusionCoeff k (V n) (V c) (V d) : R) * ((fusionCoeff k (V a) (V b) (V n) : R) * r * s) * t
          = (∑ n, (fusionCoeff k (V n) (V c) (V d) : R) * (fusionCoeff k (V a) (V b) (V n) : R)) * (r * s * t) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun n _ => by ring
        _ = (∑ m, (fusionCoeff k (V a) (V m) (V d) : R) * (fusionCoeff k (V b) (V c) (V m) : R)) * (r * s * t) := by rw [h]
        _ = ∑ m, (fusionCoeff k (V a) (V m) (V d) : R) * r * ((fusionCoeff k (V b) (V c) (V m) : R) * s * t) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ => by ring
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single c t => exact hbasis a b c r s t

section Fibonacci

/-- The Fibonacci fusion rule on the labels `0` (the unit `1`) and `1` (the object `τ`), `τ ⊗ τ = 1 ⊕ τ`: `N^c_{a,b} = 1` unless exactly one of `a, b, c` is `τ`. -/
def fibRule (c a b : Fin 2) : ℕ := if a.val + b.val + c.val = 1 then 0 else 1

/-- `𝔽₁₉ = ZMod 19` with the trivial star, so that a unitary matrix is an orthogonal one. -/
local instance : StarRing (ZMod 19) := starRingOfComm

/-- The symbols on the Fibonacci rule whose `2 × 2` block at `(τ, τ, τ, τ)` is `[[u, v], [v, w]]` (rows: the left channel `n`, columns: the right channel `m`), all other blocks (`1 × 1` or empty) being `1`. -/
def fibSixj (u v w : ZMod 19) (a b c d : Fin 2) :
    Matrix (FusionRule.LeftLabel fibRule a b c d) (FusionRule.RightLabel fibRule a b c d)
      (ZMod 19) :=
  Matrix.of fun x y =>
    if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 then
      (if x.1 = 0 ∧ y.1 = 0 then u else if x.1 = 1 ∧ y.1 = 1 then w else v)
    else 1

/-- Over `𝔽₁₉` with the trivial star (a witness of the typed width only; unitarity and the pentagon only): the golden symbols `F = [[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` on the Fibonacci fusion rule `τ ⊗ τ = 1 ⊕ τ` satisfy `FusionRule.IsUnitaryAssociativity` (over `𝔽₁₉`, where `φ = 5`, `φ⁻¹ = 4` and `φ^{-1/2} = 2`), while the family with `F = [[0, 1], [1, 0]]` is unitary but is not one (it violates the pentagon relation), and the all-ones family (the symbols of the one-label rule) is not one either (it is not unitary). -/
theorem isUnitaryAssociativity_fibonacci :
    FusionRule.IsUnitaryAssociativity fibRule (fibSixj 4 2 (-4)) ∧
      ((∀ a b c d, fibSixj 0 1 0 a b c d * (fibSixj 0 1 0 a b c d).conjTranspose = 1) ∧
        (∀ a b c d, (fibSixj 0 1 0 a b c d).conjTranspose * fibSixj 0 1 0 a b c d = 1) ∧
        ¬ FusionRule.IsUnitaryAssociativity fibRule (fibSixj 0 1 0)) ∧
      ¬ FusionRule.IsUnitaryAssociativity fibRule (fibSixj 1 1 1) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, fun h => ?_⟩, fun h => ?_⟩
  ·
    have := h.2.2
    revert this
    decide
  ·
    have := h.1 1 1 1 1
    revert this
    decide

end Fibonacci

section Kauffman

open Kauffman

/-- Test (conventions): the theta net `θ(1, 1, 0)` is the unknot, `-q - q⁻¹`. -/
theorem theta_one_one_zero {K : Type} [Field K] (q : Kˣ) :
    theta q 1 1 0 = -(((q : Kˣ) : K) + ((q⁻¹ : Kˣ) : K)) := by
  norm_num [theta, Kauffman.qFactorial, Kauffman.qInt, balancedFactorial, balancedInt,
    Int.sign_eq_one_of_pos, Finset.sum_range_succ, Finset.prod_range_succ]

/-- Reuse (`qt-not-balanced-q-integer`): `Kauffman.qInt q` is the library's balanced integer
`balancedInt` at `v = q`. -/
theorem qInt_eq_balancedInt {K : Type} [Field K] (q : Kˣ) (n : ℕ) :
    Kauffman.qInt q n = balancedInt q (n : ℤ) := rfl

/-- Reuse (`qt-not-balanced-q-integer`): `Kauffman.qFactorial q` is `balancedFactorial q`. -/
theorem qFactorial_eq_balancedFactorial {K : Type} [Field K] (q : Kˣ) (n : ℕ) :
    Kauffman.qFactorial q n = balancedFactorial q n := rfl

/-- Reuse (`qt-def-trihedral-coefficient`): on an admissible triple, over `ℂ`, the theta net
`Kauffman.theta q` is the library's trihedral coefficient at `q`. -/
theorem theta_eq_trihedralCoefficient (q : ℂˣ) (a b c : ℕ) (h : Admissible a b c) :
    theta q a b c = QuantumGroup.trihedralCoefficient q a b c := by
  obtain ⟨⟨s, hs⟩, h1, h2, h3⟩ := h
  simp only [theta, QuantumGroup.trihedralCoefficient, Kauffman.qFactorial]
  have e1 : (a + b - c) / 2 + (b + c - a) / 2 + (a + c - b) / 2 = (a + b + c) / 2 := by omega
  have e2 : (a + b - c) / 2 + (b + c - a) / 2 = b := by omega
  have e3 : (b + c - a) / 2 + (a + c - b) / 2 = c := by omega
  have e4 : (a + b - c) / 2 + (a + c - b) / 2 = a := by omega
  have e5 : (c + a - b) / 2 = (a + c - b) / 2 := by rw [Nat.add_comm c a]
  rw [e1, e2, e3, e4, e5]
  ring

/-- Reuse (`qt-def-tetrahedral-coefficient`): over `ℂ`, the tetrahedral net
`Kauffman.tet q a b e c d f` is the library's `tetrahedralCoefficient q a d e c b f`. -/
theorem tet_eq_tetrahedralCoefficient (q : ℂˣ) (a b e c d f : ℕ) :
    tet q a b e c d f = QuantumGroup.tetrahedralCoefficient q a d e c b f := by
  simp only [tet, QuantumGroup.tetrahedralCoefficient, QuantumGroup.sixJSymbol,
    QuantumGroup.racahSum, QuantumGroup.racahFaceSum, QuantumGroup.racahQuadSum,
    Kauffman.qFactorial, Fin.prod_univ_four, Fin.prod_univ_three, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.foldr_cons, List.foldr_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, mul_one]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hlo : max ((a + d + e) / 2) (max ((b + c + e) / 2) (max ((a + b + f) / 2)
      (max ((c + d + f) / 2) 0))) = max (max ((a + d + e) / 2) ((a + b + f) / 2))
      (max ((d + c + f) / 2) ((e + c + b) / 2)) := by omega
  have hhi : min ((b + d + e + f) / 2) (min ((a + c + e + f) / 2) (min ((a + b + c + d) / 2)
      (a + b + c + d + e + f))) = min ((a + d + c + b) / 2) (min ((a + e + c + f) / 2)
      ((d + e + b + f) / 2)) := by omega
  rw [hlo, hhi]
  have h1 : (d + c + f) / 2 = (c + d + f) / 2 := by rw [Nat.add_comm d c]
  have h2 : (e + c + b) / 2 = (b + c + e) / 2 := by omega
  have h3 : (a + d + c + b) / 2 = (a + b + c + d) / 2 := by omega
  have h4 : (a + e + c + f) / 2 = (a + c + e + f) / 2 := by omega
  have h5 : (d + e + b + f) / 2 = (b + d + e + f) / 2 := by omega
  simp only [h1, h2, h3, h4, h5]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun t _ => by ring

/-- Reuse (`qt-def-quantum-dimension-of-a-colour-up-to-sign`): over `ℂ`, the weight
`Δ_i = (-1)^i [i+1]` in `quantumSixj` is the library's `colorWeight` at `q`. -/
theorem colorWeight_eq (q : ℂˣ) (i : ℕ) :
    (-1) ^ i * Kauffman.qInt q (i + 1) = QuantumGroup.colorWeight q i := by
  simp only [Kauffman.qInt, QuantumGroup.colorWeight, Nat.cast_add, Nat.cast_one]

/-- Reuse (`qt-def-admissible-triple-quantum-angular-momenta`): a triple of colours is
`Kauffman.Admissible` exactly when the spins `a / 2, b / 2, c / 2` form a
`QuantumGroup.IsAdmissibleSpinTriple` (colours are twice the spin). -/
theorem admissible_iff_isAdmissibleSpinTriple (a b c : ℕ) :
    Admissible a b c ↔
      QuantumGroup.IsAdmissibleSpinTriple ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) := by
  unfold Admissible QuantumGroup.IsAdmissibleSpinTriple
  constructor
  · rintro ⟨⟨s, hs⟩, h1, h2, h3⟩
    refine ⟨⟨a, b, c, by ring, by ring, by ring⟩, ?_, ?_, ?_, ⟨s, ?_⟩⟩
    · have : (c : ℚ) ≤ a + b := by exact_mod_cast h3
      linarith
    · have : (b : ℚ) ≤ a + c := by exact_mod_cast h2
      linarith
    · have : (a : ℚ) ≤ b + c := by exact_mod_cast h1
      linarith
    · have : ((a + b + c : ℕ) : ℚ) = ((s + s : ℕ) : ℚ) := by rw [hs]
      push_cast at this
      linarith
  · rintro ⟨-, h1, h2, h3, ⟨n, hn⟩⟩
    refine ⟨⟨n, ?_⟩, ?_, ?_, ?_⟩
    · have : ((a + b + c : ℕ) : ℚ) = ((n + n : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast (by linarith : (a : ℚ) ≤ b + c)
    · exact_mod_cast (by linarith : (b : ℚ) ≤ a + c)
    · exact_mod_cast (by linarith : (c : ℚ) ≤ a + b)

/-- `q = 4` in `ℚ`. -/
abbrev four : ℚˣ := Units.mk0 4 four_ne_zero

/-- Characterisation (Jones–Wenzl): `1_{1,1} = p₂ + U / Δ₁`, so `{1 1 0; 1 1 0} = 1/Δ₁`, which at
`q = 4` is `-1/(4 + 1/4) = -4/17`. -/
theorem quantumSixj_one_one_zero : quantumSixj four 1 1 0 1 1 0 = -4 / 17 := by
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

/-- Characterisation (Jones–Wenzl): the `p₂` coefficient of `1_{1,1}` is `{1 1 2; 1 1 0} = 1`
(at `q = 4`). -/
theorem quantumSixj_one_one_two : quantumSixj four 1 1 2 1 1 0 = 1 := by
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

/-- Degenerate: a label set with an odd (non-admissible) triple `(1, 1, 1)` has symbol `0`. -/
theorem quantumSixj_of_odd {K : Type} [Field K] (q : Kˣ) : quantumSixj q 1 1 1 1 1 0 = 0 := by
  simp only [quantumSixj, Admissible, Nat.reduceAdd, add_zero, even_two, Std.le_refl, zero_le,
      and_self, Nat.even_iff, Nat.reduceMod, one_ne_zero, Nat.one_le_ofNat, and_true, and_false,
      ↓reduceIte]

/-- Helper, a fact about the library's balanced integers: `[n+1] = v^n + v⁻¹ [n]`. -/
lemma balancedInt_succ {K : Type} [Field K] (v : Kˣ) (n : ℕ) :
    balancedInt v ((n : ℤ) + 1) = (v : K) ^ n + (v : K)⁻¹ * balancedInt v (n : ℤ) := by
  have hv : (v : K) ≠ 0 := v.ne_zero
  have key : ∀ m : ℕ, balancedInt v (m : ℤ) =
      ∑ k ∈ Finset.range m, (v : K) ^ ((m : ℤ) - 1 - 2 * k) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [balancedInt, CharP.cast_eq_zero, Int.sign_zero, Int.cast_zero, Int.natAbs_zero,
        Finset.range_zero, Finset.sum_empty, mul_zero]
    · have hs : ((m : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hm)
      simp only [balancedInt, hs, Int.cast_one, Int.natAbs_natCast, Units.val_zpow_eq_zpow_val,
        one_mul]
  have e1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, key, key, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · have e : ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
    rw [e, zpow_natCast]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← zpow_neg_one, ← zpow_add₀ hv]
    congr 1
    push_cast
    ring

/-- For `Δ i = (-1)^i [i+1]` built from `Kauffman.qInt` (the statement's own `let`): `Δ 0 = 1`, `Δ 1 = -q - q⁻¹` and `Δ (n+2) = Δ 1 * Δ (n+1) - Δ n` (the Chebyshev recursion). -/
theorem qInt_colorWeight_chebyshev {K : Type} [Field K] (q : Kˣ) :
    let Δ : ℕ → K := fun i => (-1) ^ i * Kauffman.qInt q (i + 1)
    Δ 0 = 1 ∧ Δ 1 = -((q : K) + (q : K)⁻¹) ∧
      ∀ n : ℕ, Δ (n + 2) = Δ 1 * Δ (n + 1) - Δ n := by
  have hq : ∀ n : ℕ, Kauffman.qInt q (n + 1) =
      (q : K) ^ n + (q : K)⁻¹ * Kauffman.qInt q n := by
    intro n
    simpa only [Kauffman.qInt, Nat.cast_add, Nat.cast_one] using balancedInt_succ q n
  have h0 : Kauffman.qInt q 0 = 0 := by
    simp only [Kauffman.qInt, balancedInt, CharP.cast_eq_zero, Int.sign_zero, Int.cast_zero,
      Int.natAbs_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  have h1 : Kauffman.qInt q (0 + 1) = 1 := by
    rw [hq, h0]; simp only [mul_zero, pow_zero, add_zero]
  have h2 : Kauffman.qInt q (1 + 1) = (q : K) + (q : K)⁻¹ := by
    rw [hq, h1]; simp only [pow_one, mul_one]
  have hinv : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
  refine ⟨?_, ?_, fun n => ?_⟩
  · show (-1 : K) ^ 0 * Kauffman.qInt q (0 + 1) = 1
    rw [h1]; simp only [pow_zero, mul_one]
  · show (-1 : K) ^ 1 * Kauffman.qInt q (1 + 1) = _
    rw [h2]; simp only [pow_one, neg_mul, one_mul]
  · show (-1 : K) ^ (n + 2) * Kauffman.qInt q (n + 2 + 1) =
      (-1 : K) ^ 1 * Kauffman.qInt q (1 + 1) * ((-1 : K) ^ (n + 1) * Kauffman.qInt q (n + 1 + 1)) -
        (-1 : K) ^ n * Kauffman.qInt q (n + 1)
    rw [h2, hq (n + 2), hq (n + 1)]
    linear_combination (-(-1 : K) ^ n * Kauffman.qInt q (n + 1)) * hinv

/-- Closed values at `q = 4` over `ℚ`, at admissible colours where no `θ` and no quantum factorial vanishes and no subtraction truncates: `{a a i; c c 0} = Δ_i / θ(a, c, i)` at `(a, c) = (1, 2)` for the four odd colours `i = 1, 3`, where the weight `Δ_i = (-1)^i [i+1]` (built from `Kauffman.qInt`) enters with its sign; the four symbols are `-[2]/[3] = -68/273` and `1`. -/
theorem quantumSixj_fusion_odd_colours :
    Kauffman.quantumSixj four 1 1 1 2 2 0 =
        (-1) ^ 1 * Kauffman.qInt four (1 + 1) / Kauffman.theta four 1 2 1 ∧
      Kauffman.quantumSixj four 1 1 3 2 2 0 =
        (-1) ^ 3 * Kauffman.qInt four (3 + 1) / Kauffman.theta four 1 2 3 ∧
      Kauffman.quantumSixj four 1 1 1 2 2 0 = -68 / 273 ∧
      Kauffman.quantumSixj four 1 1 3 2 2 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  norm_num [Kauffman.quantumSixj, Kauffman.Admissible, Kauffman.tet, Kauffman.theta,
    Kauffman.qFactorial, Kauffman.qInt, balancedFactorial, balancedInt, Int.sign_eq_one_of_pos,
    Finset.sum_range_succ, Finset.prod_range_succ, Nat.even_iff]

/-- Characterisation (trivial colours): when four neighbouring outer colours are `0`, each side has
one channel and both networks are the same arc of colour `a`, so the recoupling coefficient is
`{a 0 0; 0 a a} = Tet / (θ(a, a, 0) θ(0, 0, 0)) = Δ_a / Δ_a = 1`.  At `a = 1` the loop value
`θ(1, 1, 0) = Δ₁ = -[2]` enters with its sign, at `a = 2` the sign is `+` (at `q = 4`). -/
theorem quantumSixj_trivial_colours :
    Kauffman.quantumSixj four 1 0 0 0 1 1 = 1 ∧ Kauffman.quantumSixj four 2 0 0 0 2 2 = 1 := by
  refine ⟨?_, ?_⟩ <;>
  norm_num [Kauffman.quantumSixj, Kauffman.Admissible, Kauffman.tet, Kauffman.theta,
    Kauffman.qFactorial, Kauffman.qInt, balancedFactorial, balancedInt, Int.sign_eq_one_of_pos,
    Finset.sum_range_succ, Finset.prod_range_succ, Nat.even_iff]

/-- The quotient formula `[n]! = ∏_{k=1}^{n} (q^k - q^{-k}) / (q - q⁻¹)` for `Kauffman.qFactorial`, in division-free form. At `q² = 1` the statement reads `0 = 0` for `n ≥ 1` and says nothing of `[n]!` there. -/
theorem qFactorial_mul_pow {K : Type} [Field K] (q : Kˣ) (n : ℕ) :
    Kauffman.qFactorial q n * ((q : K) - (q : K)⁻¹) ^ n =
      ∏ k ∈ Finset.range n, ((q : K) ^ (k + 1) - (q : K)⁻¹ ^ (k + 1)) := by
  have key : ∀ m : ℕ, balancedInt q (m : ℤ) * ((q : K) - (q : K)⁻¹) =
      (q : K) ^ m - (q : K)⁻¹ ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [balancedInt, CharP.cast_eq_zero, Int.sign_zero, Int.cast_zero, Int.natAbs_zero,
        Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, pow_zero, sub_self]
    | succ m ih =>
      rw [Nat.cast_succ, balancedInt_succ, add_mul, mul_assoc, ih]
      ring
  induction n with
  | zero =>
    simp only [Kauffman.qFactorial, balancedFactorial, Finset.range_zero, Finset.prod_empty,
      pow_zero, mul_one]
  | succ n ih =>
    have hs : Kauffman.qFactorial q (n + 1) =
        Kauffman.qFactorial q n * balancedInt q ((n + 1 : ℕ) : ℤ) := by
      simp only [Kauffman.qFactorial, balancedFactorial, Finset.prod_range_succ, Nat.cast_add,
        Nat.cast_one]
    rw [hs, Finset.prod_range_succ, ← ih, ← key (n + 1)]
    ring

/-- Values at `q = 4` of symbols that enter the orthogonality and pentagon tests below,
with colours up to `3` (first part). -/
theorem quantumSixj_two_table_1 :
    quantumSixj four 0 1 2 1 2 1 = 1 ∧ quantumSixj four 1 0 1 1 2 1 = 1 ∧
      quantumSixj four 1 1 0 1 1 0 = -4 / 17 ∧ quantumSixj four 1 1 0 1 1 2 = 273 / 289 ∧
      quantumSixj four 1 1 1 0 2 2 = 1 ∧ quantumSixj four 1 1 1 2 2 0 = -68 / 273 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

/-- Values at `q = 4` of symbols that enter the orthogonality and pentagon tests below,
with colours up to `3` (second part). -/
theorem quantumSixj_two_table_2 :
    quantumSixj four 1 1 1 2 2 2 = 257 / 273 ∧ quantumSixj four 1 1 2 1 1 0 = 1 ∧
      quantumSixj four 1 1 2 1 1 2 = 4 / 17 ∧ quantumSixj four 1 1 2 1 3 2 = 1 ∧
      quantumSixj four 1 1 3 2 2 0 = 1 ∧ quantumSixj four 1 1 3 2 2 2 = 4 / 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

/-- Values at `q = 4` of symbols that enter the orthogonality and pentagon tests below,
with colours up to `3` (third part). -/
theorem quantumSixj_two_table_3 :
    quantumSixj four 1 2 0 2 1 1 = -4 / 17 ∧ quantumSixj four 1 2 0 2 1 3 = 257 / 273 ∧
      quantumSixj four 1 2 1 1 2 1 = -16 / 273 ∧ quantumSixj four 1 2 1 1 2 3 = 74273 / 74529 ∧
      quantumSixj four 1 2 2 2 1 1 = 1 ∧ quantumSixj four 1 2 2 2 1 3 = 68 / 273 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

/-- Values at `q = 4` of symbols that enter the orthogonality and pentagon tests below,
with colours up to `3` (fourth part). -/
theorem quantumSixj_two_table_4 :
    quantumSixj four 1 2 3 1 2 1 = 1 ∧ quantumSixj four 1 2 3 1 2 3 = 16 / 273 ∧
      quantumSixj four 2 1 0 1 2 1 = -4 / 17 ∧ quantumSixj four 2 1 0 1 2 3 = 257 / 273 ∧
      quantumSixj four 2 1 2 1 2 1 = 1 ∧ quantumSixj four 2 1 2 1 2 3 = 68 / 273 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
    balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.even_iff]

/-- The symbols are invertible change-of-basis matrices (orthogonality): for four strands of
colour `1` the recoupling matrix `i, j ↦ {1 1 i; 1 1 j}` is its own inverse,
`∑_i {1 1 i; 1 1 j} {1 1 k; 1 1 i} = δ_(j k)` for the channels `j, k ∈ {0, 2}` (at `q = 4`). -/
theorem quantumSixj_orthogonality_ones :
    ∀ j ∈ ({0, 2} : Finset ℕ), ∀ k ∈ ({0, 2} : Finset ℕ),
      ∑ i ∈ ({0, 2} : Finset ℕ), quantumSixj four 1 1 i 1 1 j * quantumSixj four 1 1 k 1 1 i =
        if j = k then 1 else 0 := by
  obtain ⟨-, -, h1, h2, -, -⟩ := quantumSixj_two_table_1
  obtain ⟨-, h3, h4, -, -, -⟩ := quantumSixj_two_table_2
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro j (rfl | rfl) k (rfl | rfl) <;>
  simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton,
    h1, h2, h3, h4] <;>
  norm_num [quantumSixj, Admissible, Nat.even_iff]

/-- Orthogonality for unequal colours: the inverse of the recoupling matrix
`i, j ↦ {a b i; c d j}` is `k, i ↦ {d a k; b c i}`, the recoupling matrix of the four colours
turned by one step: `∑_i {1 2 i; 2 1 j} {1 1 k; 2 2 i} = δ_(j k)` for the channels
`j, k ∈ {1, 3}` (at `q = 4`). -/
theorem quantumSixj_orthogonality_mixed :
    ∀ j ∈ ({1, 3} : Finset ℕ), ∀ k ∈ ({1, 3} : Finset ℕ),
      ∑ i ∈ ({0, 2} : Finset ℕ), quantumSixj four 1 2 i 2 1 j * quantumSixj four 1 1 k 2 2 i =
        if j = k then 1 else 0 := by
  obtain ⟨-, -, -, -, -, h1⟩ := quantumSixj_two_table_1
  obtain ⟨h2, -, -, -, h3, h4⟩ := quantumSixj_two_table_2
  obtain ⟨h5, h6, -, -, h7, h8⟩ := quantumSixj_two_table_3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro j (rfl | rfl) k (rfl | rfl) <;>
  simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton,
    h1, h2, h3, h4, h5, h6, h7, h8] <;>
  norm_num [quantumSixj, Admissible, Nat.even_iff]

/-- The symbols are the coefficients of an associator (the pentagon relation of Biedenharn and
Elliott): for four factors of colour `1` fusing to the colour `2`, passing from the basis
`((1 ⊗ 1)_p ⊗ 1)_q ⊗ 1` to the basis `1 ⊗ (1 ⊗ (1 ⊗ 1)_r)_s` through `(1 ⊗ 1)_p ⊗ (1 ⊗ 1)_r`
gives the same coefficient as passing through `(1 ⊗ (1 ⊗ 1)_t)_q ⊗ 1` and
`1 ⊗ ((1 ⊗ 1)_t ⊗ 1)_s`, summed over the channel `t`:
`{p 1 r; 1 2 q} {1 1 s; r 2 p} = ∑_t {1 1 t; 1 q p} {1 t s; 1 2 q} {1 1 r; 1 s t}`
for all channels `p, r ∈ {0, 2}` and `q, s ∈ {1, 3}` (at `q = 4`). -/
theorem quantumSixj_pentagon_ones :
    ∀ p ∈ ({0, 2} : Finset ℕ), ∀ q ∈ ({1, 3} : Finset ℕ), ∀ r ∈ ({0, 2} : Finset ℕ),
      ∀ s ∈ ({1, 3} : Finset ℕ),
        quantumSixj four p 1 r 1 2 q * quantumSixj four 1 1 s r 2 p =
          ∑ t ∈ ({0, 2} : Finset ℕ), quantumSixj four 1 1 t 1 q p * quantumSixj four 1 t s 1 2 q *
            quantumSixj four 1 1 r 1 s t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := quantumSixj_two_table_1
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ := quantumSixj_two_table_2
  obtain ⟨-, -, h13, h14, -, -⟩ := quantumSixj_two_table_3
  obtain ⟨h15, h16, h17, h18, h19, h20⟩ := quantumSixj_two_table_4
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl) q (rfl | rfl) r (rfl | rfl) s (rfl | rfl) <;>
  simp only [Finset.sum_insert (show (0 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;>
  norm_num [quantumSixj, Admissible, Nat.even_iff]

/-- Four strands of colour `2`: the middle symbol `{2 2 2; 2 2 2}` has a Racah sum of two
terms of opposite signs, and the recoupling matrix `i, j ↦ {2 2 i; 2 2 j}` is again its own
inverse, read off here on the diagonal channel `2` (at `q = 4`). -/
theorem quantumSixj_twos :
    quantumSixj four 2 2 2 2 2 2 = 241 / 257 ∧
      ∑ i ∈ ({0, 2, 4} : Finset ℕ),
        quantumSixj four 2 2 i 2 2 2 * quantumSixj four 2 2 2 2 2 i = 1 := by
  have h : quantumSixj four 2 2 0 2 2 2 = -1028 / 4641 ∧ quantumSixj four 2 2 2 2 2 0 = -68 / 257 ∧
      quantumSixj four 2 2 2 2 2 2 = 241 / 257 ∧ quantumSixj four 2 2 4 2 2 2 = 4 / 17 ∧
      quantumSixj four 2 2 2 2 2 4 = 4753540 / 18031377 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [quantumSixj, Admissible, tet, theta, Kauffman.qFactorial, Kauffman.qInt,
      balancedFactorial, balancedInt, Int.sign_eq_one_of_pos, Finset.sum_range_succ,
      Finset.prod_range_succ, Nat.even_iff]
  obtain ⟨h02, h20, h22, h42, h24⟩ := h
  refine ⟨h22, ?_⟩
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h02, h20, h22, h42, h24]
  norm_num

end Kauffman

section Agreement

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type*) [Field k] [Linear k C]

/-- Being simple (`End(X) = k`) is invariant under isomorphism. -/
theorem isScalarSimple_of_iso {X Y : C} (e : X ≅ Y) (hY : IsScalarSimple k Y) :
    IsScalarSimple k X := by
  refine ⟨fun c d h => hY.1 ?_, fun f => ?_⟩
  · have := congrArg (fun g => e.inv ≫ g ≫ e.hom) h
    simpa [Linear.comp_smul, Linear.smul_comp] using this
  · obtain ⟨c, hc⟩ := hY.2 (e.inv ≫ f ≫ e.hom)
    refine ⟨c, ?_⟩
    have := congrArg (fun g => e.hom ≫ g ≫ e.inv) hc
    simpa [Linear.comp_smul, Linear.smul_comp] using this

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Agreement (`qt-def-fusion-category-3`): `PivotalCategory.IsSphericalFusion` is
Ohtsuki's ⸢monoidal category⸣ presented by its simple objects: a semisimple spherical category
with a finite family `{V_i}_{i ∈ I}` of simple objects, pairwise non-isomorphic (indexed by
isomorphism classes, so `V` is injective), such that every simple object is isomorphic to some
`V_i`. The multiplicities `N^k_{i,j}` are then `fusionCoeff k (V i) (V j) (V k)`.
Catalogue: qt-def-fusion-category-3. -/
theorem isSphericalFusion_iff_exists_simple_family :
    PivotalCategory.IsSphericalFusion C k ↔ PivotalCategory.IsSemisimpleSpherical C k ∧
      ∃ (I : Type u) (_ : Finite I) (V : I → C), (∀ i, IsScalarSimple k (V i)) ∧
        (∀ i j, Nonempty (V i ≅ V j) → i = j) ∧
        ∀ X : C, IsScalarSimple k X → ∃ i, Nonempty (X ≅ V i) := by
  constructor
  · intro h
    obtain ⟨S, hS, hmeet⟩ := h.finite_simples
    let T := {a : C // a ∈ S ∧ IsScalarSimple k a}
    have : Finite T := (hS.subset fun a ha => ha.1).to_subtype
    let r : Setoid T :=
      { r := fun x y => Nonempty (x.1 ≅ y.1)
        iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩ }
    refine ⟨h.toIsSemisimpleSpherical, _root_.Quotient r, inferInstance,
      fun q => (_root_.Quotient.out q).1, fun q => (_root_.Quotient.out q).2.2, ?_, ?_⟩
    · intro i j hij
      rw [← _root_.Quotient.out_eq i, ← _root_.Quotient.out_eq j]
      exact _root_.Quotient.sound hij
    · intro X hX
      obtain ⟨a, ha, ⟨e⟩⟩ := hmeet X hX
      let t : T := ⟨a, ha, isScalarSimple_of_iso k e.symm hX⟩
      obtain ⟨f⟩ := (_root_.Quotient.mk_out (s := r) t)
      exact ⟨_root_.Quotient.mk r t, ⟨e ≪≫ f.symm⟩⟩
  · rintro ⟨h, I, _, V, -, -, hV⟩
    exact { toIsSemisimpleSpherical := h
            finite_simples := ⟨Set.range V, Set.finite_range V, fun X hX => by
              obtain ⟨i, hi⟩ := hV X hX
              exact ⟨V i, ⟨i, rfl⟩, hi⟩⟩ }

end Agreement

section RecouplingBases

open MonoidalCategory FusionRule

section General

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

open scoped Classical in
/-- The first recoupling map sends the generator `(n, A ⊗ B)` to the composite
`A ≫ (B ▷ c) : d → n ⊗ c → (a ⊗ b) ⊗ c`. -/
theorem recouplingLeft_lof_tmul {I : Type*} (V : I → C) (a b c d n : I)
    (A : V d ⟶ V n ⊗ V c) (B : V n ⟶ V a ⊗ V b) :
    recouplingLeft k V a b c d
        (DirectSum.lof k I (fun n => TensorProduct k (V d ⟶ V n ⊗ V c) (V n ⟶ V a ⊗ V b)) n
          (A ⊗ₜ[k] B)) = A ≫ B ▷ V c := by
  simp only [recouplingLeft, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

open scoped Classical in
/-- The second recoupling map sends the generator `(m, C ⊗ D)` to the composite
`C ≫ (a ◁ D) ≫ α⁻¹ : d → a ⊗ m → a ⊗ (b ⊗ c) → (a ⊗ b) ⊗ c`. -/
theorem recouplingRight_lof_tmul {I : Type*} (V : I → C) (a b c d m : I)
    (Cm : V d ⟶ V a ⊗ V m) (D : V m ⟶ V b ⊗ V c) :
    recouplingRight k V a b c d
        (DirectSum.lof k I (fun m => TensorProduct k (V d ⟶ V a ⊗ V m) (V m ⟶ V b ⊗ V c)) m
          (Cm ⊗ₜ[k] D)) = Cm ≫ V a ◁ D ≫ (α_ _ _ _).inv := by
  simp only [recouplingRight, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open scoped Classical in
/-- Given bases `bH z x y` of the multiplicity spaces `H^z_{x,y} = Hom(V_z, V_x ⊗ V_y)` indexed by
`Fin (N z x y)`, the left recoupling labels `LeftLabel N a b c d` index a basis of the source
`⊕_n H^d_{n,c} ⊗ H^n_{a,b}` of `recouplingLeft`: the label `⟨n, A, B⟩` is the generator `n` with
the `A`-th basis vector of `H^d_{n,c}` tensor the `B`-th basis vector of `H^n_{a,b}`. -/
theorem exists_basis_leftLabel {I : Type*} (V : I → C) (N : I → I → I → ℕ)
    (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y)) (a b c d : I) :
    ∃ β : Module.Basis (LeftLabel N a b c d) k
        (DirectSum I fun n => TensorProduct k (V d ⟶ V n ⊗ V c) (V n ⟶ V a ⊗ V b)),
      ∀ x, β x = DirectSum.lof k I
        (fun n => TensorProduct k (V d ⟶ V n ⊗ V c) (V n ⟶ V a ⊗ V b)) x.1
        (bH d x.1 c x.2.1 ⊗ₜ[k] bH x.1 a b x.2.2) := by
  refine ⟨DFinsupp.basis fun n => (bH d n c).tensorProduct (bH n a b), fun x => ?_⟩
  obtain ⟨n, i, j⟩ := x
  refine DFinsupp.ext fun n' => ?_
  by_cases h : n = n'
  · subst h
    simp only [DFinsupp.basis, DirectSum.lof_eq_of, DirectSum.of]
    simp
    rw [DFinsupp.singleAddHom_apply, DFinsupp.single_eq_same]
  · simp only [DFinsupp.basis, DirectSum.lof_eq_of, DirectSum.of]
    simp [h]
    rw [DFinsupp.singleAddHom_apply, DFinsupp.single_apply, dif_neg h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open scoped Classical in
/-- Given bases `bH z x y` of the multiplicity spaces `H^z_{x,y} = Hom(V_z, V_x ⊗ V_y)` indexed by
`Fin (N z x y)`, the right recoupling labels `RightLabel N a b c d` index a basis of the source
`⊕_m H^d_{a,m} ⊗ H^m_{b,c}` of `recouplingRight`: the label `⟨m, C, D⟩` is the generator `m` with
the `C`-th basis vector of `H^d_{a,m}` tensor the `D`-th basis vector of `H^m_{b,c}`. -/
theorem exists_basis_rightLabel {I : Type*} (V : I → C) (N : I → I → I → ℕ)
    (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y)) (a b c d : I) :
    ∃ β : Module.Basis (RightLabel N a b c d) k
        (DirectSum I fun m => TensorProduct k (V d ⟶ V a ⊗ V m) (V m ⟶ V b ⊗ V c)),
      ∀ x, β x = DirectSum.lof k I
        (fun m => TensorProduct k (V d ⟶ V a ⊗ V m) (V m ⟶ V b ⊗ V c)) x.1
        (bH d a x.1 x.2.1 ⊗ₜ[k] bH x.1 b c x.2.2) := by
  refine ⟨DFinsupp.basis fun m => (bH d a m).tensorProduct (bH m b c), fun x => ?_⟩
  obtain ⟨n, i, j⟩ := x
  refine DFinsupp.ext fun n' => ?_
  by_cases h : n = n'
  · subst h
    simp only [DFinsupp.basis, DirectSum.lof_eq_of, DirectSum.of]
    simp
    rw [DFinsupp.singleAddHom_apply, DFinsupp.single_eq_same]
  · simp only [DFinsupp.basis, DirectSum.lof_eq_of, DirectSum.of]
    simp [h]
    rw [DFinsupp.singleAddHom_apply, DFinsupp.single_apply, dif_neg h]

open scoped Classical in
/-- Where `recouplingLeft` is bijective, the printed left recoupling basis exists: given bases
`bH z x y` of `H^z_{x,y}` indexed by `Fin (N z x y)`, the composites `A ≫ (B ▷ c)` of basis
vectors `A` of `H^d_{n,c}` and `B` of `H^n_{a,b}`, indexed by `LeftLabel N a b c d`, form a
basis of `Hom(d, (a ⊗ b) ⊗ c)`. -/
theorem exists_basis_recouplingLeft_of_bijective {I : Type*} (V : I → C) (N : I → I → I → ℕ)
    (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y)) (a b c d : I)
    (h : Function.Bijective (recouplingLeft k V a b c d)) :
    ∃ β : Module.Basis (LeftLabel N a b c d) k (V d ⟶ (V a ⊗ V b) ⊗ V c),
      ∀ x, β x = bH d x.1 c x.2.1 ≫ bH x.1 a b x.2.2 ▷ V c := by
  obtain ⟨β, hβ⟩ := exists_basis_leftLabel k V N bH a b c d
  refine ⟨β.map (LinearEquiv.ofBijective _ h), fun x => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply, hβ, recouplingLeft_lof_tmul]

open scoped Classical in
/-- Where `recouplingRight` is bijective, the printed right recoupling basis exists: given bases
`bH z x y` of `H^z_{x,y}` indexed by `Fin (N z x y)`, the composites `C ≫ (a ◁ D) ≫ α⁻¹` of
basis vectors `C` of `H^d_{a,m}` and `D` of `H^m_{b,c}`, indexed by `RightLabel N a b c d`, form
a basis of `Hom(d, (a ⊗ b) ⊗ c)`. -/
theorem exists_basis_recouplingRight_of_bijective {I : Type*} (V : I → C) (N : I → I → I → ℕ)
    (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y)) (a b c d : I)
    (h : Function.Bijective (recouplingRight k V a b c d)) :
    ∃ β : Module.Basis (RightLabel N a b c d) k (V d ⟶ (V a ⊗ V b) ⊗ V c),
      ∀ x, β x = bH d a x.1 x.2.1 ≫ V a ◁ bH x.1 b c x.2.2 ≫ (α_ _ _ _).inv := by
  obtain ⟨β, hβ⟩ := exists_basis_rightLabel k V N bH a b c d
  refine ⟨β.map (LinearEquiv.ofBijective _ h), fun x => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply, hβ, recouplingRight_lof_tmul]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
open scoped Classical in
/-- Let `V` list, once each, a set of representatives in the sense of `IsSimpleRepresentatives`
(non-zero, pairwise non-isomorphic, and `⊕_a Hom(X, a) ⊗ Hom(a, Y) → Hom(X, Y)` bijective for all
`X`, `Y`). A linear map `L` out of `⊕_n P_n ⊗ Hom(V_n, Y)` is bijective as soon as, read through
linear isomorphisms `P_n ≅ Hom(X, V_n)` and `T ≅ Hom(X, Y)`, it sends `p ⊗ B` in the `n`-th
summand to the composite of `p` with `B`. -/
theorem bijective_of_compSum {I : Type*} (V : I → C) (hV : Function.Injective V)
    (hJ : IsSimpleRepresentatives k (Set.range V)) {X Y : C} {P : I → Type*}
    [∀ n, AddCommGroup (P n)] [∀ n, Module k (P n)] {T : Type*} [AddCommGroup T] [Module k T]
    (e : ∀ n, P n ≃ₗ[k] (X ⟶ V n)) (E : T ≃ₗ[k] (X ⟶ Y))
    (L : DirectSum I (fun n => TensorProduct k (P n) (V n ⟶ Y)) →ₗ[k] T)
    (hL : ∀ n p B, E (L (DirectSum.lof k I (fun n => TensorProduct k (P n) (V n ⟶ Y)) n
      (p ⊗ₜ[k] B))) = e n p ≫ B) :
    Function.Bijective L := by
  let h : Set.range V ≃ I := (Equiv.ofInjective V hV).symm
  let M : Set.range V → Type _ := fun a => TensorProduct k (X ⟶ a.1) (a.1 ⟶ Y)
  let Φ₁ : DirectSum I (fun n => TensorProduct k (P n) (V n ⟶ Y)) ≃ₗ[k]
      DirectSum I (fun i => M (h.symm i)) :=
    DFinsupp.mapRange.linearEquiv fun n =>
      TensorProduct.congr (e n) (LinearEquiv.refl k (V n ⟶ Y))
  let Φ := Φ₁.trans (DirectSum.lequivCongrLeft k (M := M) h).symm
  have key : (E.toLinearMap ∘ₗ L) = compSum k (Set.range V) X Y ∘ₗ Φ.toLinearMap := by
    refine DirectSum.linearMap_ext k fun n => TensorProduct.ext' fun p B => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hL]
    have h1 : Φ (DirectSum.lof k I (fun n => TensorProduct k (P n) (V n ⟶ Y)) n (p ⊗ₜ[k] B)) =
        DirectSum.lof k (Set.range V) M (h.symm n) (e n p ⊗ₜ[k] B) := by
      have h2 : Φ₁ (DirectSum.lof k I (fun n => TensorProduct k (P n) (V n ⟶ Y)) n
          (p ⊗ₜ[k] B)) = DirectSum.lof k I (fun i => M (h.symm i)) n (e n p ⊗ₜ[k] B) := by
        exact (DFinsupp.mapRange_single (hf := fun n => map_zero
          (TensorProduct.congr (e n) (LinearEquiv.refl k (V n ⟶ Y))))).trans rfl
      show (DirectSum.lequivCongrLeft k (M := M) h).symm (Φ₁ _) = _
      rw [h2, DirectSum.lequivCongrLeft_symm_lof]
    rw [h1]
    erw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
    rfl
  have hb : Function.Bijective (E ∘ L) := by
    have := congrArg DFunLike.coe key
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe] at this
    rw [this]
    exact hJ.2.2 X Y |>.comp Φ.bijective
  exact (Function.Bijective.of_comp_iff' E.bijective L).mp hb

open scoped Classical in
/-- The first recoupling map is bijective when `V` lists the simple objects once each, in the
library's sense of a semisimple category (`IsSimpleRepresentatives` for the set of values of `V`,
with `V` injective), and `V c` has a left dual: every morphism `d → (a ⊗ b) ⊗ c` is uniquely a
sum of composites `A ≫ (B ▷ c)` with `A ∈ H^d_{n,c}` and `B ∈ H^n_{a,b}`. The index set need not
be finite. -/
theorem bijective_recouplingLeft_of_isSimpleRepresentatives {I : Type*} (V : I → C)
    (hV : Function.Injective V) (hJ : IsSimpleRepresentatives k (Set.range V)) (a b c d : I)
    [HasLeftDual (V c)] : Function.Bijective (recouplingLeft k V a b c d) := by
  let R : ∀ Z : C, (V d ⊗ HasLeftDual.leftDual (V c) ⟶ Z) ≃ₗ[k] (V d ⟶ Z ⊗ V c) := fun Z =>
    { tensorRightHomEquiv (V d) (HasLeftDual.leftDual (V c)) (V c) Z with
      map_add' := fun f g => by
        simp [tensorRightHomEquiv, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
      map_smul' := fun r f => by
        simp [tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight, Linear.comp_smul] }
  refine bijective_of_compSum k V hV hJ (fun n => (R (V n)).symm) (R (V a ⊗ V b)).symm _ ?_
  intro n A B
  rw [recouplingLeft_lof_tmul, LinearEquiv.symm_apply_eq]
  change _ = tensorRightHomEquiv (V d) (HasLeftDual.leftDual (V c)) (V c) _ (_ ≫ B)
  rw [tensorRightHomEquiv_naturality]
  congr 1
  exact ((R (V n)).apply_symm_apply A).symm

open scoped Classical in
/-- The second recoupling map is bijective when `V` lists the simple objects once each, in the
library's sense of a semisimple category (`IsSimpleRepresentatives` for the set of values of `V`,
with `V` injective), and `V a` has a right dual: every morphism `d → (a ⊗ b) ⊗ c` is uniquely a
sum of composites `C ≫ (a ◁ D) ≫ α⁻¹` with `C ∈ H^d_{a,m}` and `D ∈ H^m_{b,c}`. The index set
need not be finite. -/
theorem bijective_recouplingRight_of_isSimpleRepresentatives {I : Type*} (V : I → C)
    (hV : Function.Injective V) (hJ : IsSimpleRepresentatives k (Set.range V)) (a b c d : I)
    [HasRightDual (V a)] : Function.Bijective (recouplingRight k V a b c d) := by
  let R : ∀ Z : C, (HasRightDual.rightDual (V a) ⊗ V d ⟶ Z) ≃ₗ[k] (V d ⟶ V a ⊗ Z) := fun Z =>
    { tensorLeftHomEquiv (V d) (V a) (HasRightDual.rightDual (V a)) Z with
      map_add' := fun f g => by
        simp [tensorLeftHomEquiv, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
      map_smul' := fun r f => by
        simp [tensorLeftHomEquiv, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] }
  let Aα : (V d ⟶ (V a ⊗ V b) ⊗ V c) ≃ₗ[k] (V d ⟶ V a ⊗ (V b ⊗ V c)) :=
    Linear.homCongr k (Iso.refl _) (α_ _ _ _)
  refine bijective_of_compSum k V hV hJ (fun m => (R (V m)).symm) (Aα.trans (R _).symm) _ ?_
  intro m Cm D
  rw [recouplingRight_lof_tmul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  change _ = tensorLeftHomEquiv (V d) (V a) (HasRightDual.rightDual (V a)) _ (_ ≫ D)
  rw [tensorLeftHomEquiv_naturality]
  simp only [Aα, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  congr 1
  exact ((R (V m)).apply_symm_apply Cm).symm

open scoped Classical in
/-- When `V` lists the simple objects once each (`IsSimpleRepresentatives` for its set of values,
`V` injective) and `V c` has a left dual, the printed left recoupling basis exists: for bases
`bH z x y` of `H^z_{x,y}` indexed by `Fin (N z x y)`, the composites `A ≫ (B ▷ c)` of basis
vectors `A` of `H^d_{n,c}` and `B` of `H^n_{a,b}`, indexed by `LeftLabel N a b c d`, form a basis
of `Hom(d, (a ⊗ b) ⊗ c)`. -/
theorem exists_basis_recouplingLeft_of_isSimpleRepresentatives {I : Type*} (V : I → C)
    (hV : Function.Injective V) (hJ : IsSimpleRepresentatives k (Set.range V))
    (N : I → I → I → ℕ) (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y))
    (a b c d : I) [HasLeftDual (V c)] :
    ∃ β : Module.Basis (LeftLabel N a b c d) k (V d ⟶ (V a ⊗ V b) ⊗ V c),
      ∀ x, β x = bH d x.1 c x.2.1 ≫ bH x.1 a b x.2.2 ▷ V c :=
  exists_basis_recouplingLeft_of_bijective k V N bH a b c d
    (bijective_recouplingLeft_of_isSimpleRepresentatives k V hV hJ a b c d)

open scoped Classical in
/-- When `V` lists the simple objects once each (`IsSimpleRepresentatives` for its set of values,
`V` injective) and `V a` has a right dual, the printed right recoupling basis exists: for bases
`bH z x y` of `H^z_{x,y}` indexed by `Fin (N z x y)`, the composites `C ≫ (a ◁ D) ≫ α⁻¹` of
basis vectors `C` of `H^d_{a,m}` and `D` of `H^m_{b,c}`, indexed by `RightLabel N a b c d`, form
a basis of `Hom(d, (a ⊗ b) ⊗ c)`. -/
theorem exists_basis_recouplingRight_of_isSimpleRepresentatives {I : Type*} (V : I → C)
    (hV : Function.Injective V) (hJ : IsSimpleRepresentatives k (Set.range V))
    (N : I → I → I → ℕ) (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y))
    (a b c d : I) [HasRightDual (V a)] :
    ∃ β : Module.Basis (RightLabel N a b c d) k (V d ⟶ (V a ⊗ V b) ⊗ V c),
      ∀ x, β x = bH d a x.1 x.2.1 ≫ V a ◁ bH x.1 b c x.2.2 ≫ (α_ _ _ _).inv :=
  exists_basis_recouplingRight_of_bijective k V N bH a b c d
    (bijective_recouplingRight_of_isSimpleRepresentatives k V hV hJ a b c d)

end General

universe u

open scoped Classical in
/-- In finite-dimensional vector spaces `{k}` is a set of simple representatives: composition
`Hom(X, k) ⊗ Hom(k, Y) → Hom(X, Y)` is the isomorphism `X^* ⊗ Y ≅ Hom(X, Y)`. -/
theorem isSimpleRepresentatives_fgModuleCat (k : Type u) [Field k] :
    IsSimpleRepresentatives k (Set.range fun _ : Unit => FGModuleCat.of k k) := by
  let K1 : FGModuleCat k := FGModuleCat.of k k
  let H : ∀ X Y : FGModuleCat k, (X ⟶ Y) ≃ₗ[k] (X.obj →ₗ[k] Y.obj) := fun X Y =>
    InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
  have Hcomp : ∀ {X Y Z : FGModuleCat k} (f : X ⟶ Y) (g : Y ⟶ Z),
      H X Z (f ≫ g) = H Y Z g ∘ₗ H X Y f := fun _ _ => rfl
  refine ⟨?_, ?_, fun X Y => ?_⟩
  · rintro _ ⟨_, rfl⟩ h
    have h1 := congrArg (fun f => H K1 K1 f (1 : k)) (h.eq_of_src (𝟙 K1) 0)
    simp only [map_zero, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
    exact absurd rfl hne
  · let J := Set.range fun _ : Unit => FGModuleCat.of k k
    let M : J → Type u := fun a => TensorProduct k (X ⟶ a.1) (a.1 ⟶ Y)
    let j0 : J := ⟨K1, (), rfl⟩
    have hJ0 : ∀ j : J, j = j0 := by
      rintro ⟨_, ⟨⟩, rfl⟩
      rfl
    let c0 : TensorProduct k (X ⟶ K1) (K1 ⟶ Y) →ₗ[k] (X ⟶ Y) :=
      TensorProduct.lift (Linear.comp X K1 Y)
    let E1 : (X ⟶ K1) ≃ₗ[k] Module.Dual k X.obj := H X K1
    let E2 : (K1 ⟶ Y) ≃ₗ[k] Y.obj := (H K1 Y).trans (LinearMap.ringLmapEquivSelf k k Y.obj)
    have key : (H X Y).toLinearMap ∘ₗ c0 =
        (dualTensorHomEquiv k X.obj Y.obj).toLinearMap ∘ₗ (TensorProduct.congr E1 E2).toLinearMap :=
      TensorProduct.ext' fun f g => by
        refine LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, c0, TensorProduct.lift.tmul,
          Linear.comp_apply, Linear.leftComp_apply, TensorProduct.congr_tmul,
          dualTensorHomEquiv, Hcomp]
        change H K1 Y g (H X K1 f x) = H X K1 f x • H K1 Y g (1 : k)
        rw [← map_smul, smul_eq_mul, mul_one]
    have hc0 : Function.Bijective c0 := by
      have hb : Function.Bijective ((H X Y).toLinearMap ∘ₗ c0) := by
        rw [key, LinearMap.coe_comp]
        exact (dualTensorHomEquiv k X.obj Y.obj).bijective.comp
          (TensorProduct.congr E1 E2).bijective
      rw [LinearMap.coe_comp] at hb
      exact (Function.Bijective.of_comp_iff' (H X Y).bijective c0).mp hb
    have hlof : ∀ t, compSum k J X Y (DirectSum.lof k J M j0 t) = c0 t := fun t => by
      unfold compSum
      erw [DirectSum.toModule_lof]
    have hsurj : ∀ x : DirectSum J M, DirectSum.lof k J M j0 (x j0) = x := fun x => by
      refine DFinsupp.ext fun j => ?_
      obtain rfl := hJ0 j
      exact DirectSum.lof_apply k _ _
    refine ⟨fun x y hxy => ?_, fun f => ?_⟩
    · rw [← hsurj x, ← hsurj y, hlof, hlof] at hxy
      rw [← hsurj x, ← hsurj y, hc0.1 hxy]
    · obtain ⟨t, rfl⟩ := hc0.2 f
      exact ⟨DirectSum.lof k J M j0 t, hlof t⟩

open scoped Classical in
/-- The source's claim: when `V` lists the simple objects once each and has duals, both families
of composites, over bases of the multiplicity spaces, are bases of `Hom(d, (a ⊗ b) ⊗ c)`. -/
theorem exists_basis_recoupling {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {I : Type*} (V : I → C) (hV : Function.Injective V)
    (hJ : IsSimpleRepresentatives k (Set.range V)) (N : I → I → I → ℕ)
    (bH : ∀ z x y, Module.Basis (Fin (N z x y)) k (V z ⟶ V x ⊗ V y))
    (a b c d : I) [HasLeftDual (V c)] [HasRightDual (V a)] :
    (∃ β : Module.Basis (LeftLabel N a b c d) k (V d ⟶ (V a ⊗ V b) ⊗ V c),
      ∀ x, β x = bH d x.1 c x.2.1 ≫ bH x.1 a b x.2.2 ▷ V c) ∧
    ∃ β : Module.Basis (RightLabel N a b c d) k (V d ⟶ (V a ⊗ V b) ⊗ V c),
      ∀ x, β x = bH d a x.1 x.2.1 ≫ V a ◁ bH x.1 b c x.2.2 ≫ (α_ _ _ _).inv :=
  ⟨exists_basis_recouplingLeft_of_isSimpleRepresentatives k V hV hJ N bH a b c d,
    exists_basis_recouplingRight_of_isSimpleRepresentatives k V hV hJ N bH a b c d⟩

open scoped Classical in
/-- Both recoupling maps are bijective for finite-dimensional vector spaces with `V = k`. -/
theorem bijective_recoupling_fgModuleCat (k : Type) [Field k] :
    Function.Bijective (recouplingLeft k (fun _ : Unit => FGModuleCat.of k k) () () () ()) ∧
      Function.Bijective (recouplingRight k (fun _ : Unit => FGModuleCat.of k k) () () () ()) :=
  have : HasLeftDual (FGModuleCat.of k k) := inferInstanceAs (HasLeftDual (𝟙_ (FGModuleCat k)))
  have : HasRightDual (FGModuleCat.of k k) := inferInstanceAs (HasRightDual (𝟙_ (FGModuleCat k)))
  ⟨bijective_recouplingLeft_of_isSimpleRepresentatives k _ (fun _ _ _ => rfl)
      (isSimpleRepresentatives_fgModuleCat k) () () () (),
    bijective_recouplingRight_of_isSimpleRepresentatives k _ (fun _ _ _ => rfl)
      (isSimpleRepresentatives_fgModuleCat k) () () () ()⟩

end RecouplingBases

section Semion

open MonoidalCategory

/-- The objects of the semion category, lines graded by `ZMod 2`. -/
structure Sem : Type where
  /-- The degree. -/
  as : ZMod 2

instance : Category Sem where
  Hom X Y := ↥(diag ℚ X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism of the semion category. -/
def sv {X Y : Sem} (f : X ⟶ Y) : ℚ := f.1

lemma sem_ext {X Y : Sem} {f g : X ⟶ Y} (h : sv f = sv g) : f = g := Subtype.ext h

/-- The morphism with scalar `x` between objects of equal degree. -/
def semOfEq {A B : Sem} (h : A.as = B.as) (x : ℚ) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The sign `ω(a, b, c) = (-1)^{abc}`, the non-trivial cocycle of `ZMod 2`. -/
def semSign (a b c : ZMod 2) : ℚ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

lemma semSign_mul_self (a b c : ZMod 2) : semSign a b c * semSign a b c = 1 := by
  unfold semSign; split <;> norm_num

lemma semSign_cocycle : ∀ a b c d : ZMod 2,
    semSign a b c * (semSign a (b + c) d * semSign b c d) =
      semSign (a + b) c d * semSign a b (c + d) := by
  unfold semSign; decide +kernel

lemma semSign_zero : ∀ a b : ZMod 2, semSign a 0 b = 1 := by
  unfold semSign; decide +kernel

/-- An isomorphism with scalar `± 1`. -/
def semIso {A B : Sem} (h : A.as = B.as) (x : ℚ) (hx : x * x = 1) : A ≅ B where
  hom := semOfEq h x
  inv := semOfEq h.symm x
  hom_inv_id := Subtype.ext hx
  inv_hom_id := Subtype.ext hx

instance semMonoidalStruct : MonoidalCategoryStruct Sem where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as + ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· + Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· + ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := semIso (add_assoc X.as Y.as Z.as) _ (semSign_mul_self X.as Y.as Z.as)
  leftUnitor X := semIso (zero_add X.as) 1 (one_mul 1)
  rightUnitor X := semIso (add_zero X.as) 1 (one_mul 1)

/-- Graded lines with the associator `ω` form a monoidal category. -/
instance : MonoidalCategory Sem where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Subtype.ext (one_mul (1 : ℚ))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (mul_mul_mul_comm f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := Subtype.ext <| by
    show f₁.1 * f₂.1 * f₃.1 * semSign Y₁.as Y₂.as Y₃.as =
      semSign X₁.as X₂.as X₃.as * (f₁.1 * (f₂.1 * f₃.1))
    by_cases h₁ : X₁.as = Y₁.as
    · by_cases h₂ : X₂.as = Y₂.as
      · by_cases h₃ : X₃.as = Y₃.as
        · rw [show semSign Y₁.as Y₂.as Y₃.as = semSign X₁.as X₂.as X₃.as by rw [h₁, h₂, h₃]]
          ring
        · rw [f₃.2 h₃]; simp
      · rw [f₂.2 h₂]; simp
    · rw [f₁.2 h₁]; simp
  leftUnitor_naturality f := Subtype.ext (mul_comm f.1 1)
  rightUnitor_naturality f := Subtype.ext (mul_comm f.1 1)
  pentagon W X Y Z := Subtype.ext <| by
    show semSign W.as X.as Y.as * (semSign W.as (X.as + Y.as) Z.as * semSign X.as Y.as Z.as) =
      semSign (W.as + X.as) Y.as Z.as * semSign W.as X.as (Y.as + Z.as)
    exact semSign_cocycle W.as X.as Y.as Z.as
  triangle X Y := Subtype.ext <| by
    show semSign X.as 0 Y.as * 1 = 1
    rw [semSign_zero, one_mul]

instance : Preadditive Sem where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag ℚ X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

instance : Linear ℚ Sem where
  homModule X Y := inferInstanceAs (Module ℚ ↥(diag ℚ X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive Sem where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance : MonoidalLinear ℚ Sem where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

open scoped Classical in
/-- With a non-trivial associator the two bases differ: for three semions the left vector is
`-1` times the right vector, the 6j-symbol `ω(1, 1, 1) = -1`. -/
theorem recouplingLeft_eq_neg_recouplingRight_semion :
    recouplingLeft ℚ (id : Sem → Sem) ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩
        (DirectSum.lof ℚ Sem _ ⟨0⟩
          ((semOfEq (A := ⟨1⟩) (B := ⟨0⟩ ⊗ ⟨1⟩) (zero_add 1).symm 1) ⊗ₜ[ℚ]
            (semOfEq (A := ⟨0⟩) (B := ⟨1⟩ ⊗ ⟨1⟩) (show (0 : ZMod 2) = 1 + 1 from rfl) 1))) =
      -recouplingRight ℚ (id : Sem → Sem) ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩
        (DirectSum.lof ℚ Sem _ ⟨0⟩
          ((semOfEq (A := ⟨1⟩) (B := ⟨1⟩ ⊗ ⟨0⟩) (add_zero 1).symm 1) ⊗ₜ[ℚ]
            (semOfEq (A := ⟨0⟩) (B := ⟨1⟩ ⊗ ⟨1⟩) (show (0 : ZMod 2) = 1 + 1 from rfl) 1))) := by
  refine ((recouplingLeft_lof_tmul ℚ id _ _ _ _ _ _ _).trans ?_).trans
    (congrArg Neg.neg (recouplingRight_lof_tmul ℚ id _ _ _ _ _ _ _)).symm
  apply sem_ext
  show (1 : ℚ) * 1 = -(1 * (1 * semSign 1 1 1))
  norm_num [semSign]

end Semion

section TetrahedralSymmetry

open FusionRule.Fibonacci Matrix
open scoped ComplexConjugate

/-- A matrix with a single entry, of modulus one, is unitary. -/
lemma const_mul_conjTranspose {m n : Type} [Fintype n] [DecidableEq m] [Subsingleton m]
    [Subsingleton n] (h : m → n) {u : ℂ} (hu : u * conj u = 1) :
    (Matrix.of fun (_ : m) (_ : n) => u) * (Matrix.of fun (_ : m) (_ : n) => u)ᴴ = 1 := by
  ext x y
  obtain rfl := Subsingleton.elim x y
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_subsingleton _ (h x)]
  simpa using hu

/-- The adjoint form of `const_mul_conjTranspose`. -/
lemma const_conjTranspose_mul {m n : Type} [Fintype m] [DecidableEq n] [Subsingleton m]
    [Subsingleton n] (h : n → m) {u : ℂ} (hu : u * conj u = 1) :
    (Matrix.of fun (_ : m) (_ : n) => u)ᴴ * (Matrix.of fun (_ : m) (_ : n) => u) = 1 := by
  ext x y
  obtain rfl := Subsingleton.elim x y
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_subsingleton _ (h x)]
  simpa [mul_comm] using hu

section Pointed

variable {G : Type} [Group G] [DecidableEq G] {α : G → G → G → ℂ}

/-- In the group fusion rule, a colour that is the product has a multiplicity space. -/
def faceOf {c a b : G} (h : c = a * b) : Fin (groupRule G c a b) :=
  ⟨0, by simp [groupRule, DijkgraafWitten.fusionMultiplicity, h]⟩

/-- The phase that compares the face `(a, b)` with the face `(a⁻¹, a * b)`. -/
def bendLeft (α : G → G → G → ℂ) (a b : G) : ℂ := α a⁻¹ a b * α 1 1 b

/-- The phase that compares the face `(a, b)` with the face `(a * b, b⁻¹)`, inverted. -/
def bendRight (α : G → G → G → ℂ) (a b : G) : ℂ :=
  α b 1 1 * α b b⁻¹ b * α 1 1 b * α a 1 1 * α a b b⁻¹

variable (hα : ∀ a b c d, α b c d * α a (b * c) d * α a b c = α (a * b) c d * α a b (c * d))
  (h0 : ∀ a b c, α a b c ≠ 0)

include hα h0 in
/-- A cocycle with a neutral middle argument. -/
lemma cocycle_mid_one (x y : G) : α x 1 y = α 1 1 y * α x 1 1 := by
  have := hα x 1 1 y
  simp only [mul_one, one_mul] at this
  have h := h0 x 1 y
  exact mul_right_cancel₀ h (by linear_combination -this)

include hα h0 in
/-- A cocycle with a neutral first argument. -/
lemma cocycle_first_one (b c : G) : α 1 b c * α 1 1 b = α 1 1 (b * c) := by
  have := hα 1 1 b c
  simp only [one_mul] at this
  exact mul_left_cancel₀ (h0 1 b c) (by linear_combination this)

include hα h0 in
/-- The tetrahedron with its first two vertices exchanged. -/
lemma cocycle_swap₀₁ (a b c : G) :
    α a⁻¹ (a * b) c * α a b c * bendLeft α a b = bendLeft α a (b * c) := by
  have h := hα a⁻¹ a b c
  simp only [inv_mul_cancel] at h
  have h' := cocycle_first_one hα h0 b c
  simp only [bendLeft]
  linear_combination α 1 1 b * h + α a⁻¹ a (b * c) * h'

include hα h0 in
/-- The tetrahedron with its middle two vertices exchanged. -/
lemma cocycle_swap₁₂ (a b c : G) :
    α (a * b) b⁻¹ (b * c) * α a b c = bendLeft α b c * bendRight α a b := by
  have h1 := hα a b b⁻¹ (b * c)
  simp only [mul_inv_cancel, inv_mul_cancel_left] at h1
  have h2 := hα b b⁻¹ b c
  simp only [mul_inv_cancel, inv_mul_cancel] at h2
  have h3 := cocycle_first_one hα h0 b c
  have h4 := cocycle_mid_one hα h0 b c
  have h5 := cocycle_mid_one hα h0 a (b * c)
  apply mul_left_cancel₀ (h0 1 b c)
  simp only [bendLeft, bendRight]
  linear_combination (-α 1 b c) * h1 - (α a 1 (b * c) * α a b b⁻¹) * h2 +
    (α b 1 c * α b⁻¹ b c * α b b⁻¹ b * α a b b⁻¹) * h5 -
    (α b⁻¹ b c * α b b⁻¹ b * α a b b⁻¹ * α b 1 c * α a 1 1) * h3 +
    (α b⁻¹ b c * α b b⁻¹ b * α a b b⁻¹ * α 1 b c * α 1 1 b * α a 1 1) * h4

include hα h0 in
/-- The tetrahedron with its last two vertices exchanged. -/
lemma cocycle_swap₂₃ (a b c : G) :
    α a (b * c) c⁻¹ * α a b c * bendRight α b c = bendRight α (a * b) c := by
  have h1 := hα a b c c⁻¹
  simp only [mul_inv_cancel] at h1
  have h2 := hα a b 1 1
  simp only [mul_one] at h2
  have h3 : α b 1 1 * α a b 1 = α (a * b) 1 1 :=
    mul_right_cancel₀ (h0 a b 1) (by linear_combination h2)
  simp only [bendRight]
  linear_combination (α c 1 1 * α c c⁻¹ c * α 1 1 c * α b 1 1) * h1 +
    (α c 1 1 * α c c⁻¹ c * α 1 1 c * α (a * b) c c⁻¹) * h3

/-- The Dijkgraaf–Witten symbols of a 3-cocycle of modulus one of a finite group are a set of
6j-symbols, for the inverse as duality and all quantum dimensions one. -/
theorem isSixjSymbols_groupSixj [Fintype G] (α : G → G → G → ℂ)
    (hα : ∀ a b c d, α b c d * α a (b * c) d * α a b c = α (a * b) c d * α a b (c * d))
    (hu : ∀ a b c, conj (α a b c) * α a b c = 1) :
    IsSixjSymbols (groupRule G) (·⁻¹) (fun _ => 1) (groupSixj α) where
  unitaryAssociativity := isUnitaryAssociativity_groupSixj α hα hu
  dim_pos _ := one_pos
  dim_mul a b := by simp [groupRule, DijkgraafWitten.fusionMultiplicity]
  tetrahedral := by
    have h0 : ∀ a b c, α a b c ≠ 0 := fun a b c h => by simpa [h] using hu a b c
    have hl : ∀ a b, bendLeft α a b * conj (bendLeft α a b) = 1 := fun a b => by
      simp only [bendLeft, map_mul]
      linear_combination (α 1 1 b * conj (α 1 1 b)) * hu a⁻¹ a b + hu 1 1 b
    have hr : ∀ a b, bendRight α a b * conj (bendRight α a b) = 1 := fun a b => by
      have e : ∀ x y z, α x y z * conj (α x y z) = 1 := fun x y z => by rw [mul_comm, hu]
      calc bendRight α a b * conj (bendRight α a b)
          = (α b 1 1 * conj (α b 1 1)) * (α b b⁻¹ b * conj (α b b⁻¹ b)) *
              (α 1 1 b * conj (α 1 1 b)) * (α a 1 1 * conj (α a 1 1)) *
              (α a b b⁻¹ * conj (α a b b⁻¹)) := by simp only [bendRight, map_mul]; ring
        _ = 1 := by simp [e]
    have hr' : ∀ a b, conj (bendRight α a b) * conj (conj (bendRight α a b)) = 1 := fun a b => by
      rw [Complex.conj_conj, mul_comm, hr]
    refine ⟨inv_inv, fun _ a b => Matrix.of fun _ _ => bendLeft α a b,
      fun _ a b => Matrix.of fun _ _ => conj (bendRight α a b), fun c a b => ⟨?_, ?_⟩,
      fun c a b => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact const_mul_conjTranspose (fun x => faceOf (by rw [eq_of_fin x]; group)) (hl a b)
    · exact const_conjTranspose_mul (fun x => faceOf (by rw [eq_of_fin x]; group)) (hl a b)
    · exact const_mul_conjTranspose (fun x => faceOf (by rw [eq_of_fin x]; group)) (hr' a b)
    · exact const_conjTranspose_mul (fun x => faceOf (by rw [eq_of_fin x]; group)) (hr' a b)
    · intro a b c d n m X D Y' C'
      obtain rfl : n = a * b := by rw [eq_of_fin Y']; group
      obtain rfl := eq_of_fin D
      obtain rfl := eq_of_fin X
      rw [Fintype.sum_subsingleton _ (faceOf (a := a) (b := b) rfl),
        Fintype.sum_subsingleton _ (faceOf (a := a) (b := b * c) (mul_assoc a b c))]
      simp only [groupSixj, Matrix.of_apply, mul_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
      linear_combination conj (α a b c) * conj (bendLeft α a b) * cocycle_swap₀₁ hα h0 a b c -
        α a⁻¹ (a * b) c * bendLeft α a b * conj (bendLeft α a b) * hu a b c -
        α a⁻¹ (a * b) c * hl a b
    · intro a b c d n m X C Y' D'
      obtain rfl : n = a * b := by rw [eq_of_fin Y']; group
      obtain rfl : m = b * c := by rw [eq_of_fin D']; group
      obtain rfl := eq_of_fin X
      rw [Fintype.sum_subsingleton _ (faceOf (a := a) (b := b) rfl),
        Fintype.sum_subsingleton _ (faceOf (a := b) (b := c) rfl)]
      simp only [groupSixj, Matrix.of_apply, mul_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
        Complex.conj_conj]
      linear_combination conj (α a b c) * cocycle_swap₁₂ hα h0 a b c -
        α (a * b) b⁻¹ (b * c) * hu a b c
    · intro a b c d n m Y C X' D'
      obtain rfl := eq_of_fin Y
      obtain rfl : m = b * c := by rw [eq_of_fin D']; group
      obtain rfl := eq_of_fin C
      rw [Fintype.sum_subsingleton _ (faceOf (a := a * b) (b := c) (mul_assoc a b c).symm),
        Fintype.sum_subsingleton _ (faceOf (a := b) (b := c) rfl)]
      simp only [groupSixj, Matrix.of_apply, mul_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
        Complex.conj_conj]
      linear_combination conj (α a b c) * conj (bendRight α b c) * cocycle_swap₂₃ hα h0 a b c -
        α a (b * c) c⁻¹ * bendRight α b c * conj (bendRight α b c) * hu a b c -
        α a (b * c) c⁻¹ * hr b c

/-- Link with the notion of the Dijkgraaf–Witten symbol: the entries of the matrices of a cocycle
are the symbols of the coloured tetrahedra. -/
theorem groupSixj_eq_sixJSymbol (α : groupCohomology.mulCocycles₃ G ℂˣ) (a b c d : G)
    (x : LeftLabel (groupRule G) a b c d) (y : RightLabel (groupRule G) a b c d) :
    groupSixj (fun g h l => ((α.1 g h l : ℂˣ) : ℂ)) a b c d x y =
      DijkgraafWitten.sixJSymbol α a b c x.1 y.1 d := by
  obtain ⟨n, A, B⟩ := x
  obtain ⟨m, C, D⟩ := y
  obtain rfl := eq_of_fin B
  obtain rfl := eq_of_fin D
  obtain rfl := eq_of_fin A
  simp [groupSixj, DijkgraafWitten.sixJSymbol, DijkgraafWitten.fusionMultiplicity]

end Pointed

/-- Inhabitants: the trivial and the semion symbols of the group with two elements are sets of
6j-symbols, and they differ. -/
theorem isSixjSymbols_zmod2 :
    IsSixjSymbols (groupRule (Multiplicative (ZMod 2))) (·⁻¹) (fun _ => 1)
        (groupSixj fun _ _ _ => (1 : ℂ)) ∧
      IsSixjSymbols (groupRule (Multiplicative (ZMod 2))) (·⁻¹) (fun _ => 1)
        (groupSixj fun x y z => (semionCocycle x y z : ℂ)) ∧
      (semionCocycle t t t : ℂ) ≠ 1 :=
  ⟨isSixjSymbols_groupSixj _ (fun _ _ _ _ => by simp) (fun _ _ _ => by simp),
    isSixjSymbols_groupSixj _ (fun a b c d => by exact_mod_cast semionCocycle_cocycle a b c d)
      (fun a b c => by
        rw [map_intCast]; exact_mod_cast semionCocycle_mul_self a b c),
    by norm_num [semionCocycle]⟩

/-- The duality matters: on the group of order three no symbols have the tetrahedral symmetry when
every label is declared self-dual, since the multiplicity spaces of a face and of the face with
two vertices exchanged then have different dimensions. -/
theorem not_hasTetrahedralSymmetry_self_dual (W) :
    ¬ HasTetrahedralSymmetry (groupRule (Multiplicative (ZMod 3))) id (fun _ => 1) W := by
  rintro ⟨-, L, -, hL, -, -⟩
  have := Matrix.square_of_invertible _ _
    (hL (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).1
    (hL (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).2
  revert this
  decide

/-- A set of 6j-symbols has the reciprocity of multiplicities under duality. -/
theorem IsSixjSymbols.reciprocity {I : Type} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ}
    {dual : I → I} {μ : I → ℝ}
    {W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) ℂ}
    (h : IsSixjSymbols N dual μ W) (c a b : I) :
    N c a b = N b (dual a) c ∧ N c a b = N a c (dual b) := by
  obtain ⟨-, L, R, hL, hR, -⟩ := h.tetrahedral
  exact ⟨by simpa using Matrix.square_of_invertible _ _ (hL c a b).1 (hL c a b).2,
    by simpa using Matrix.square_of_invertible _ _ (hR c a b).1 (hR c a b).2⟩

/-- `φ⁻¹` as a complex number. -/
def fibU : ℂ := ((Real.goldenRatio⁻¹ : ℝ) : ℂ)

/-- `φ^{-1/2}` as a complex number. -/
def fibV : ℂ := ((Real.sqrt Real.goldenRatio⁻¹ : ℝ) : ℂ)

/-- The quantum dimensions of the Fibonacci labels. -/
def fibDim (b : Bool) : ℝ := if b then Real.goldenRatio else 1

/-- Inhabitant with a quantum dimension other than one and more than one intermediate colour: the
Fibonacci symbols with dimensions `1, φ` are a set of 6j-symbols. -/
theorem isSixjSymbols_fib : IsSixjSymbols fibN id fibDim (FusionRule.Fibonacci.fibSixj fibU fibV) where
  unitaryAssociativity := fibSixj_isUnitaryAssociativity _ _
    (by unfold fibU; exact_mod_cast inv_goldenRatio_mul_add)
    (by unfold fibU fibV; exact_mod_cast Real.mul_self_sqrt (inv_nonneg.2 Real.goldenRatio_pos.le))
    (Complex.conj_ofReal _) (Complex.conj_ofReal _)
  dim_pos b := by cases b; exacts [one_pos, Real.goldenRatio_pos]
  dim_mul a b := by
    cases a <;> cases b <;> simp [fibN, fibDim, ← sq, Real.goldenRatio_sq, add_comm]
  tetrahedral := by
    have hp := Real.goldenRatio_pos
    have hs : Real.sqrt Real.goldenRatio * Real.sqrt Real.goldenRatio⁻¹ = 1 := by
      rw [← Real.sqrt_mul hp.le, mul_inv_cancel₀ hp.ne', Real.sqrt_one]
    have e1 : (Real.sqrt Real.goldenRatio : ℂ) * fibV = 1 := by
      unfold fibV; exact_mod_cast hs
    have e2 : (Real.goldenRatio : ℂ) * fibU = 1 := by
      unfold fibU; exact_mod_cast mul_inv_cancel₀ hp.ne'
    have e3 : (Real.goldenRatio : ℂ) * fibV = Real.sqrt Real.goldenRatio := by
      have h : Real.goldenRatio * Real.sqrt Real.goldenRatio⁻¹ = Real.sqrt Real.goldenRatio := by
        calc Real.goldenRatio * Real.sqrt Real.goldenRatio⁻¹
            = Real.sqrt Real.goldenRatio *
                (Real.sqrt Real.goldenRatio * Real.sqrt Real.goldenRatio⁻¹) := by
              rw [← mul_assoc, Real.mul_self_sqrt hp.le]
          _ = _ := by rw [hs, mul_one]
      unfold fibV; exact_mod_cast h
    have hu : conj fibU = fibU := Complex.conj_ofReal _
    have hv : conj fibV = fibV := Complex.conj_ofReal _
    have hsym : ∀ c a b, fibN c a b = fibN b a c ∧ fibN c a b = fibN a c b := by decide
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.goldenRatio := ⟨_, rfl⟩
    have hd : ∀ b, fibDim b = if b then φ else 1 := fun b => by rw [hφ]; rfl
    rw [← hφ] at hp e1 e2 e3
    clear hs hφ
    refine ⟨fun _ => rfl, fun _ _ _ => Matrix.of fun _ _ => 1, fun _ _ _ => Matrix.of fun _ _ => 1,
      fun c a b => ⟨?_, ?_⟩, fun c a b => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact const_mul_conjTranspose (Fin.cast (hsym c a b).1) (by simp)
    · exact const_conjTranspose_mul (Fin.cast (hsym c a b).1.symm) (by simp)
    · exact const_mul_conjTranspose (Fin.cast (hsym c a b).2) (by simp)
    · exact const_conjTranspose_mul (Fin.cast (hsym c a b).2.symm) (by simp)
    all_goals
      intro a b c d n m X Y Z T
      simp only [Matrix.of_apply, map_one, one_mul, FusionRule.Fibonacci.fibSixj, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h1 := X.pos; have h2 := Y.pos; have h3 := Z.pos; have h4 := T.pos
      clear X Y Z T
      revert h1 h2 h3 h4
      cases a <;> cases b <;> cases c <;> cases d <;> cases n <;> cases m <;>
        simp [fibN, fibEntry, hd, hu, hv, Real.sqrt_mul_self hp.le] <;>
        first
        | linear_combination e1
        | linear_combination -e1
        | linear_combination e2
        | linear_combination -e2
        | linear_combination e3
        | linear_combination -e3

/-- The normalisation by quantum dimensions matters: with all dimensions declared one the
Fibonacci symbols do not have the tetrahedral symmetry. -/
theorem not_hasTetrahedralSymmetry_fib_one :
    ¬ HasTetrahedralSymmetry fibN id (fun _ => 1) (FusionRule.Fibonacci.fibSixj fibU fibV) := by
  rintro ⟨-, L, R, hL, hR, h, -, -⟩
  have key := h true true true true false false ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    ⟨0, by decide⟩
  have hone : ∀ c a b : Bool, fibN c a b = 1 → ∀ (x : Fin (fibN c a b)) (y : Fin (fibN b (id a) c)),
      L c a b x y * conj (L c a b x y) = 1 := by
    intro c a b hc x y
    have : Subsingleton (Fin (fibN b (id a) c)) := fibN.subsingleton _ _ _
    have h1 := congrFun (congrFun (hL c a b).1 x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_subsingleton _ y] at h1
    simpa using h1
  rw [Fintype.sum_subsingleton _ (⟨0, by decide⟩ : Fin (fibN false true true)),
    Fintype.sum_subsingleton _ (⟨0, by decide⟩ : Fin (fibN true true false))] at key
  simp only [FusionRule.Fibonacci.fibSixj, Matrix.of_apply, mul_one, Real.sqrt_one, Complex.ofReal_one, one_mul] at key
  have hu : conj fibU = fibU := Complex.conj_ofReal _
  simp only [id_eq, Bool.and_true, Bool.and_false, Bool.and_self, fibEntry, hu] at key
  have h2 := congrArg (fun z => z * conj z) key
  simp only [map_mul, map_one, Complex.conj_conj, hu, one_mul] at h2
  have e1 := hone false true true (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
  have e2 := hone true true false (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
  have h3 : fibU * fibU = 1 := by
    linear_combination -h2 -
      (fibU * fibU * (L true true false ⟨0, by decide⟩ ⟨0, by decide⟩ *
        conj (L true true false ⟨0, by decide⟩ ⟨0, by decide⟩))) * e1 - fibU * fibU * e2
  have h4 : Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ = 1 := by
    unfold fibU at h3; exact_mod_cast h3
  nlinarith [inv_goldenRatio_mul_add, inv_pos.2 Real.goldenRatio_pos]

/-- The exponent `a · ⌊(b + c) / 3⌋` of the standard 3-cocycle of the group of order
three, with `a`, `b`, `c` read in `{0, 1, 2}`. -/
def carryExponent (a b c : Multiplicative (ZMod 3)) : ℕ :=
  (Multiplicative.toAdd a).val *
    (((Multiplicative.toAdd b).val + (Multiplicative.toAdd c).val) / 3)

/-- A primitive third root of unity. -/
def cubeRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  rw [cubeRoot, ← Complex.exp_nat_mul]
  push_cast
  rw [show (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I]

lemma conj_cubeRoot_mul : conj cubeRoot * cubeRoot = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    cubeRoot, Complex.norm_exp]
  simp

/-- Inhabitant with values that are not real: the symbols of the 3-cocycle
`ω ^ (a ⌊(b + c) / 3⌋)` of the group of order three. The complex conjugation in the symmetry
matters for it, since it exchanges this cocycle with its inverse. -/
theorem isSixjSymbols_zmod3 :
    IsSixjSymbols (groupRule (Multiplicative (ZMod 3))) (·⁻¹) (fun _ => 1)
      (groupSixj fun a b c => cubeRoot ^ carryExponent a b c) :=
  isSixjSymbols_groupSixj _
    (fun a b c d => by
      simp only [← pow_add]
      refine pow_eq_pow_of_modEq ?_ cubeRoot_pow_three
      revert a b c d
      decide)
    (fun a b c => by rw [map_pow, ← mul_pow, conj_cubeRoot_mul, one_pow])

/-- Declaring the labels of the group of order three self-dual gives no set of 6j-symbols, though
unitarity, the pentagon relation and the equations of the dimensions all hold. -/
theorem not_isSixjSymbols_self_dual :
    ¬ IsSixjSymbols (groupRule (Multiplicative (ZMod 3))) id (fun _ => 1)
      (groupSixj fun _ _ _ => (1 : ℂ)) :=
  fun h => not_hasTetrahedralSymmetry_self_dual _ h.tetrahedral

/-- The dimensions are multiplicative: on the group of order two they cannot all be two. -/
theorem not_isSixjSymbols_dim_two (W) :
    ¬ IsSixjSymbols (groupRule (Multiplicative (ZMod 2))) (·⁻¹) (fun _ => 2) W := by
  intro h
  have := h.dim_mul 1 1
  simp [groupRule, DijkgraafWitten.fusionMultiplicity] at this

/-- Dimensions are positive: vanishing ones satisfy the multiplicativity and make the symmetry
relations empty, and are not allowed. -/
theorem not_isSixjSymbols_dim_zero (W) :
    ¬ IsSixjSymbols (groupRule (Multiplicative (ZMod 2))) (·⁻¹) (fun _ => 0) W :=
  fun h => lt_irrefl 0 (h.dim_pos 1)

/-- The matrices are unitary: vanishing symbols satisfy the relations of tetrahedral symmetry and
are no set of 6j-symbols. -/
theorem not_isSixjSymbols_zero :
    ¬ IsSixjSymbols (groupRule (Multiplicative (ZMod 2))) (·⁻¹) (fun _ => 1) (fun _ _ _ _ => 0) := by
  intro h
  have := congrFun (congrFun (h.unitaryAssociativity.1 1 1 1 1)
    ⟨1, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) ⟨1, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  simp at this

/-- A function that is no cocycle gives no set of 6j-symbols. -/
theorem not_isSixjSymbols_noncocycle :
    ¬ IsSixjSymbols (groupRule (Multiplicative (ZMod 2))) (·⁻¹) (fun _ => 1)
      (groupSixj fun x y _ => if x = t ∧ y = t then (-1 : ℂ) else 1) := by
  intro h
  have := h.unitaryAssociativity.2.2 t t t t (t * t * t * t) (t * t * t) (t * t) (t * t) (t * (t * t))
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  have e1 : (1 : Multiplicative (ZMod 2)) ≠ t := by decide
  have e2 : t * t * t = t := by decide
  have e3 : t * (t * t) = t := by decide
  have e4 : t * t = 1 := by decide
  rw [Fintype.sum_eq_single (t * t)] at this
  · norm_num [groupSixj, Matrix.of_apply, groupRule, DijkgraafWitten.fusionMultiplicity, e1, e2,
      e3, e4] at this
  · intro q hq
    refine Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun V _ => ?_
    exact absurd (eq_of_fin V) hq

/-- A reversal of an edge twice is no change: a map of labels that is no involution is no duality,
even where every multiplicity is one and every symbol is zero. -/
theorem not_hasTetrahedralSymmetry_not_involutive :
    ¬ HasTetrahedralSymmetry (fun _ _ _ : Bool => 1) (fun _ => false) (fun _ => 1)
      (fun _ _ _ _ => 0) :=
  fun h => absurd (h.1 true) (by decide)

/-- A rule on two labels with a left label and no right label for one colouring. -/
def oneSided (c a b : Bool) : ℕ := if c = false ∧ a = false ∧ b = true then 1 else 0

/-- Unitarity is two-sided: where a left label exists and no right label, the empty matrices
preserve inner products and are not unitary. -/
theorem not_isUnitaryAssociativity_oneSided :
    ¬ IsUnitaryAssociativity oneSided (K := ℤ) (fun _ _ _ _ => 0) := by
  intro h
  have := congrFun (congrFun (h.1 false true true false)
    ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  simp at this

end TetrahedralSymmetry

end CategoryTheory.SixJSymbolSanity
