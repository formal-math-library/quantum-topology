/-
The infinitesimal symmetries of the trivial torsor of an affine group scheme.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ComplementaryLemmas.TrivialTorsor
import Mathlib.Algebra.Lie.Derivation.BaseChange
import Mathlib.Algebra.Lie.SemiDirect

/-!
# The Atiyah algebroid of the trivial torsor

Let `G = Spec H` be an affine group scheme over `k` with Lie algebra `𝔤`, and `Spec A` an affine
scheme over `k`.  An infinitesimal symmetry of the trivial torsor over `Spec A` is the sum of a
vector field on `Spec A` and an element of `A ⊗ 𝔤`, and the bracket is that of the semidirect sum.
The symmetries that preserve the reduction to a closed subgroup are those whose second part has
values in the Lie algebra of the subgroup.

## Main definitions

* `ComplementaryLemmas.TrivialTorsor.field`: the vector field of an element of `A ⊗ 𝔤` and a vector field
  on `Spec A`.
* `ComplementaryLemmas.TrivialTorsor.symmetry`: the map from the semidirect sum of `A ⊗ 𝔤` and the vector
  fields on `Spec A` to the Atiyah algebroid.

## Main results

* `ComplementaryLemmas.TrivialTorsor.bijective_symmetry`: it is an isomorphism.
* `ComplementaryLemmas.TrivialTorsor.symmetry_mem_borelSymmetries_iff`: the symmetries of a reduction.
-/

noncomputable section

open TensorProduct Coalgebra WithConv HopfAlgebra

namespace ComplementaryLemmas.TrivialTorsor

variable {k A H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H]

/-- The translation of the functions on the trivial torsor by a form on `H` with values in `A`. -/
def translate (l : H →ₗ[k] A) : A ⊗[k] H →ₗ[A] A ⊗[k] H :=
  (l.rTensor H ∘ₗ comul).liftBaseChange A

theorem translate_tmul (l : H →ₗ[k] A) (a : A) (h : H) :
    translate l (a ⊗ₜ h) = a • l.rTensor H (comul h) := rfl

theorem translate_add (l m : H →ₗ[k] A) (z : A ⊗[k] H) :
    translate (l + m) z = translate l z + translate m z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a h => simp only [translate_tmul, LinearMap.rTensor_add, LinearMap.add_apply, smul_add]

theorem translate_smul (a : A) (l : H →ₗ[k] A) (z : A ⊗[k] H) :
    translate (a • l) z = a • translate l z := by
  have key (w : H ⊗[k] H) : (a • l).rTensor H w = a • l.rTensor H w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul x y => rfl
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul b h => rw [translate_tmul, translate_tmul, key, smul_comm]

theorem translate_translate (l m : H →ₗ[k] A) (z : A ⊗[k] H) :
    translate l (translate m z) = translate (toConv m * toConv l).ofConv z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [translate_tmul, translate_tmul, map_smul]
    congr 1
    let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] A ⊗[k] H :=
      (LinearMap.mul' k A ∘ₗ TensorProduct.map m l).rTensor H ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap
    have h₁ (w : H ⊗[k] H) : translate l (m.rTensor H w) = G (comul.lTensor H w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, translate_tmul, LinearMap.lTensor_tmul]
        generalize comul (R := k) y = u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, smul_add, tmul_add, hu, hv]
        | tmul u v => simp [G, smul_tmul']
    rw [h₁, ← Coalgebra.coassoc_apply]
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    rfl

/-- The translations commute with the action of the group. -/
theorem coaction_translate (l : H →ₗ[k] A) (z : A ⊗[k] H) : coaction k A H (translate l z) =
    ((translate l).restrictScalars k).rTensor H (coaction k A H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] (A ⊗[k] H) ⊗[k] H :=
      (l.rTensor H).rTensor H ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap
    have h₁ (w : H ⊗[k] H) : coaction k A H (l.rTensor H w) = G (comul.lTensor H w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, coaction_tmul, LinearMap.lTensor_tmul]
        generalize comul (R := k) y = u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
        | tmul u v => simp [G]
    have h₂ (w : H ⊗[k] H) : ((translate l).restrictScalars k).rTensor H
        ((TensorProduct.mk k A H a).rTensor H w) =
          a • G (TensorProduct.assoc k H H H (comul.rTensor H w)) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul x y =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.mk_apply, LinearMap.coe_restrictScalars,
          translate_tmul, G, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
        rfl
    rw [translate_tmul, coaction_tmul, map_smul, h₁, h₂, Coalgebra.coassoc_apply]

/-- The form on `H` with values in `A` of an element of `A ⊗ Lie G`. -/
def form : A ⊗[k] PointDerivation k H →ₗ[A] H →ₗ[k] A :=
  (LinearMap.compRight k (Algebra.linearMap k A) ∘ₗ PointDerivation.toForm k H).liftBaseChange A

theorem form_tmul (a : A) (ξ : PointDerivation k H) (h : H) :
    form (a ⊗ₜ ξ) h = a * algebraMap k A (PointDerivation.toForm k H ξ h) := rfl

theorem form_mul (x : A ⊗[k] PointDerivation k H) (g h : H) :
    form x (g * h) = counit (R := k) g • form x h + counit (R := k) h • form x g := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]; abel
  | tmul a ξ =>
    simp only [form_tmul, PointDerivation.toForm_mul, map_add, map_mul, Algebra.smul_def]
    ring

theorem form_one (x : A ⊗[k] PointDerivation k H) : form x 1 = 0 := by
  simpa using form_mul x 1 1

theorem form_lie (x y : A ⊗[k] PointDerivation k H) :
    toConv (form ⁅x, y⁆) =
      toConv (form x) * toConv (form y) - toConv (form y) * toConv (form x) := by
  have key (a b : A) (ξ η : PointDerivation k H) (h : H) :
      (toConv (form (a ⊗ₜ[k] ξ)) * toConv (form (b ⊗ₜ[k] η))).ofConv h = a * b * algebraMap k A
        ((toConv (PointDerivation.toForm k H ξ) * toConv (PointDerivation.toForm k H η)) h) := by
    rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
    generalize comul (R := k) h = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
    | tmul u v =>
      simp only [map_tmul, LinearMap.mul'_apply, form_tmul, map_mul]
      ring
  induction x using TensorProduct.induction_on with
  | zero => rw [show ⁅(0 : A ⊗[k] PointDerivation k H), y⁆ = 0 from zero_lie y]; simp
  | add x x' hx hx' =>
    rw [show ⁅x + x', y⁆ = ⁅x, y⁆ + ⁅x', y⁆ from add_lie x x' y]
    simp only [map_add, toConv_add, hx, hx', add_mul, mul_add]
    abel
  | tmul a ξ =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [show ⁅a ⊗ₜ[k] ξ, (0 : A ⊗[k] PointDerivation k H)⁆ = 0 from lie_zero (a ⊗ₜ[k] ξ)]
      simp
    | add y y' hy hy' =>
      rw [show ⁅a ⊗ₜ[k] ξ, y + y'⁆ = ⁅a ⊗ₜ[k] ξ, y⁆ + ⁅a ⊗ₜ[k] ξ, y'⁆ from lie_add (a ⊗ₜ[k] ξ) y y']
      simp only [map_add, toConv_add, hy, hy', add_mul, mul_add]
      abel
    | tmul b η =>
      refine WithConv.ofConv_injective (LinearMap.ext fun h ↦ ?_)
      rw [WithConv.ofConv_sub, LinearMap.sub_apply, key, key, LieAlgebra.ExtendScalars.bracket_tmul,
        mul_comm b a, ← mul_sub, ← map_sub, ← PointDerivation.toForm_lie]
      rfl

section Free

variable [Module.Free k A]

theorem form_injective : Function.Injective (form (k := k) (A := A) (H := H)) := by
  classical
  let b := Module.Free.chooseBasis k A
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective ?_
  rw [map_zero]
  ext i h
  have key (y : A ⊗[k] PointDerivation k H) : PointDerivation.toForm k H
      (TensorProduct.equivFinsuppOfBasisLeft b y i) h = b.coord i (form y h) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, hy, hz]
    | tmul a ξ =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, form_tmul, mul_comm,
        ← Algebra.smul_def, map_smul, map_smul, LinearMap.smul_apply]
      simp [mul_comm]
  rw [key, hx]
  simp

/-- Every form on `H` with values in `A` that satisfies the product rule at the unit comes from
`A ⊗ Lie G`. -/
theorem exists_form_eq [Algebra.FiniteType k H] {l : H →ₗ[k] A} (hl : ∀ g h : H, l (g * h) =
    counit (R := k) g • l h + counit (R := k) h • l g) : ∃ x, form x = l := by
  classical
  let b := Module.Free.chooseBasis k A
  let ξ (i) : PointDerivation k H := PointDerivation.mk (b.coord i ∘ₗ l) fun g h ↦ by
    rw [LinearMap.comp_apply, hl, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (counit h)]
    rfl
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  let T := s.biUnion fun h ↦ (b.repr (l h)).support
  have hT (i) (hi : i ∉ T) (h : H) : b.coord i (l h) = 0 := by
    have hh : h ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
    have h1 := PointDerivation.toForm_one (ξ i)
    induction hh using Algebra.adjoin_induction with
    | mem x hx =>
      by_contra h0
      exact hi (Finset.mem_biUnion.2 ⟨x, hx, Finsupp.mem_support_iff.2 h0⟩)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul]
      exact (congrArg (r • ·) h1).trans (smul_zero r)
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy =>
      rw [hl, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero]
  refine ⟨∑ i ∈ T, b i ⊗ₜ ξ i, LinearMap.ext fun h ↦ b.repr.injective (Finsupp.ext fun j ↦ ?_)⟩
  rw [map_sum, LinearMap.sum_apply]
  have e (i) : form (b i ⊗ₜ[k] ξ i) h = b.coord i (l h) • b i := by
    rw [form_tmul, mul_comm, ← Algebra.smul_def]
    rfl
  simp only [e, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply]
  by_cases hj : j ∈ T
  · rw [Finset.sum_eq_single_of_mem j hj fun i _ hi ↦ by rw [if_neg hi, smul_zero], if_pos rfl]
    simp
  · rw [Finset.sum_eq_zero fun i hi ↦ by rw [if_neg (ne_of_mem_of_not_mem hi hj), smul_zero]]
    exact (hT j hj h).symm

end Free

/-- The vertical vector field on the trivial torsor of an element of `A ⊗ Lie G`: the translations
by the elements of `Lie G` on the other side of the action. -/
def vertical : A ⊗[k] PointDerivation k H →ₗ[A] Derivation k (A ⊗[k] H) (A ⊗[k] H) where
  toFun x := Derivation.mk' ((translate (form x)).restrictScalars k) fun z w ↦ by
    simp only [LinearMap.coe_restrictScalars, smul_eq_mul]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [add_mul, map_add, hz, hz', mul_add]; abel
    | tmul a g =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [add_mul, map_add, hw, hw', mul_add]; abel
      | tmul b h =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, translate_tmul, Bialgebra.comul_mul]
        have key (u v : H ⊗[k] H) : (form x).rTensor H (u * v) =
            (1 : A) ⊗ₜ[k] (TensorProduct.lid k H ((counit (R := k)).rTensor H u)) *
              (form x).rTensor H v +
            (1 : A) ⊗ₜ[k] (TensorProduct.lid k H ((counit (R := k)).rTensor H v)) *
              (form x).rTensor H u := by
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add u u' hu hu' => simp only [add_mul, map_add, hu, hu', mul_add, tmul_add]; abel
          | tmul u u' =>
            induction v using TensorProduct.induction_on with
            | zero => simp
            | add v v' hv hv' => simp only [add_mul, map_add, hv, hv', mul_add, tmul_add]; abel
            | tmul v v' =>
              simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, form_mul,
                lid_tmul, add_tmul, smul_tmul', tmul_smul, smul_mul_assoc, one_mul, mul_comm v' u']
        have hs (c : A) (y : H) : c ⊗ₜ[k] y = algebraMap A (A ⊗[k] H) c * 1 ⊗ₜ[k] y := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [key, rTensor_counit_comul, rTensor_counit_comul, lid_tmul, lid_tmul, one_smul, one_smul,
          hs a g, hs b h, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
        ring
  map_add' x y := Derivation.ext fun z ↦ by
    change translate (form (x + y)) z = translate (form x) z + translate (form y) z
    rw [map_add, translate_add]
  map_smul' a x := Derivation.ext fun z ↦ by
    change translate (form (a • x)) z = a • translate (form x) z
    rw [map_smul, translate_smul]

variable (H) in
/-- The horizontal vector field on the trivial torsor of a vector field on the base. -/
def horizontal : Derivation k A A →ₗ[A] Derivation k (A ⊗[k] H) (A ⊗[k] H) where
  toFun d := Derivation.mk' (d.toLinearMap.rTensor H) fun z w ↦ by
    simp only [smul_eq_mul]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [add_mul, map_add, hz, hz', mul_add]; abel
    | tmul a g =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [add_mul, map_add, hw, hw', mul_add]; abel
      | tmul b h =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, add_tmul, mul_comm h g]
  map_add' d e := Derivation.ext fun z ↦ by
    change (d + e).toLinearMap.rTensor H z = d.toLinearMap.rTensor H z + e.toLinearMap.rTensor H z
    exact DFunLike.congr_fun (LinearMap.rTensor_add H d.toLinearMap e.toLinearMap) z
  map_smul' a d := Derivation.ext fun z ↦ by
    change (a • d).toLinearMap.rTensor H z = a • d.toLinearMap.rTensor H z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul b h => rfl

theorem horizontal_tmul (d : Derivation k A A) (a : A) (h : H) :
    horizontal H d (a ⊗ₜ h) = d a ⊗ₜ h := rfl

theorem horizontal_algebraMap (d : Derivation k A A) (a : A) :
    horizontal H d (algebraMap A (A ⊗[k] H) a) = algebraMap A (A ⊗[k] H) (d a) := rfl

theorem horizontal_smul (d : Derivation k A A) (a : A) (z : A ⊗[k] H) :
    horizontal H d (a • z) = a • horizontal H d z + d a • z := by
  rw [Algebra.smul_def, Derivation.leibniz, horizontal_algebraMap, smul_eq_mul, smul_eq_mul,
    ← Algebra.smul_def, mul_comm z, ← Algebra.smul_def]

/-- The horizontal vector fields commute with the action of the group. -/
theorem coaction_horizontal (d : Derivation k A A) (z : A ⊗[k] H) :
    coaction k A H (horizontal H d z) =
      (horizontal H d : A ⊗[k] H →ₗ[k] A ⊗[k] H).rTensor H (coaction k A H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [horizontal_tmul, coaction_tmul, coaction_tmul, ← LinearMap.rTensor_comp_apply]
    rfl

theorem horizontal_lie (d e : Derivation k A A) :
    horizontal H ⁅d, e⁆ = ⁅horizontal H d, horizontal H e⁆ := Derivation.ext fun z ↦ by
  rw [Derivation.commutator_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_zero]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a h => simp only [horizontal_tmul, Derivation.commutator_apply, sub_tmul]

theorem vertical_apply (x : A ⊗[k] PointDerivation k H) (z : A ⊗[k] H) :
    vertical x z = translate (form x) z := rfl

theorem vertical_algebraMap (x : A ⊗[k] PointDerivation k H) (a : A) :
    vertical x (algebraMap A (A ⊗[k] H) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, vertical_apply, map_smul, Algebra.TensorProduct.one_def,
    translate_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
    form_one, zero_tmul, smul_zero, smul_zero]

theorem vertical_lie (x y : A ⊗[k] PointDerivation k H) :
    vertical ⁅x, y⁆ = -⁅vertical x, vertical y⁆ := Derivation.ext fun z ↦ by
  have h : form ⁅x, y⁆ + (toConv (form y) * toConv (form x)).ofConv =
      (toConv (form x) * toConv (form y)).ofConv :=
    congrArg WithConv.ofConv (eq_sub_iff_add_eq.1 (form_lie x y))
  rw [Derivation.neg_apply, Derivation.commutator_apply, neg_sub, eq_sub_iff_add_eq]
  simp only [vertical_apply]
  rw [translate_translate, translate_translate, ← translate_add, h]

theorem vertical_ofDerivation (d : Derivation k A A) (x : A ⊗[k] PointDerivation k H) :
    vertical (Lie.Derivation.ofDerivation _ d x) = ⁅horizontal H d, vertical x⁆ :=
  Derivation.ext fun z ↦ by
    have hf : form (Lie.Derivation.ofDerivation _ d x) = d.toLinearMap ∘ₗ form x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.comp_add]
      | tmul a ξ =>
        ext h
        change d a * algebraMap k A _ = d (a * algebraMap k A _)
        rw [Derivation.leibniz, Derivation.map_algebraMap]
        simp [mul_comm]
    rw [Derivation.commutator_apply, vertical_apply, vertical_apply, vertical_apply, hf]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, sub_zero]
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul a h =>
      rw [horizontal_tmul, translate_tmul, translate_tmul, translate_tmul, horizontal_smul,
        add_sub_cancel_right, LinearMap.rTensor_comp_apply]
      rfl

variable (k A H) in
/-- The restriction of functions to the unit section of the trivial torsor. -/
def augment : A ⊗[k] H →ₐ[A] A :=
  (Algebra.TensorProduct.rid k A A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id A A) (Bialgebra.counitAlgHom k H))

theorem augment_tmul (a : A) (h : H) : augment k A H (a ⊗ₜ h) = counit (R := k) h • a := rfl

/-- A function is the restriction of its translates to the unit section. -/
theorem augment_coaction (z : A ⊗[k] H) :
    ((augment k A H).toLinearMap.restrictScalars k).rTensor H (coaction k A H z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    have key (w : H ⊗[k] H) : ((augment k A H).toLinearMap.restrictScalars k).rTensor H
        ((TensorProduct.mk k A H a).rTensor H w) =
          a ⊗ₜ[k] TensorProduct.lid k H ((counit (R := k)).rTensor H w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
      | tmul x y =>
        change (counit (R := k) x • a) ⊗ₜ[k] y = a ⊗ₜ[k] (counit (R := k) x • y)
        rw [smul_tmul]
    rw [coaction_tmul, key, rTensor_counit_comul, lid_tmul, one_smul]

theorem augment_translate (l : H →ₗ[k] A) (h : H) :
    augment k A H (translate l (1 ⊗ₜ h)) = l h := by
  have key (w : H ⊗[k] H) : augment k A H (l.rTensor H w) =
      l (TensorProduct.rid k H ((counit (R := k)).lTensor H w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [augment_tmul]
  rw [translate_tmul, one_smul, key, lTensor_counit_comul, rid_tmul, one_smul]

section Subgroup

variable {HB : Type*} [CommRing HB] [HopfAlgebra k HB] {π : H →ₐc[k] HB}

theorem form_lTensor_map (x : A ⊗[k] PointDerivation k HB) (h : H) :
    form ((PointDerivation.map π).toLinearMap.lTensor A x) h = form x (π h) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a ξ => rfl

/-- The restriction of functions to a closed subgroup is compatible with the vertical fields. -/
theorem map_vertical (x : A ⊗[k] PointDerivation k HB) (z : A ⊗[k] H) :
    Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB)
      (vertical ((PointDerivation.map π).toLinearMap.lTensor A x) z) =
        vertical x (Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    have key (w : H ⊗[k] H) : Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB)
        ((form ((PointDerivation.map π).toLinearMap.lTensor A x)).rTensor H w) =
          (form x).rTensor HB (TensorProduct.map (π : H →ₗ[k] HB) (π : H →ₗ[k] HB) w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u v =>
        rw [LinearMap.rTensor_tmul, form_lTensor_map]
        rfl
    rw [vertical_apply, vertical_apply, translate_tmul, map_smul, key,
      CoalgHomClass.map_comp_comul_apply]
    rfl

end Subgroup

/-- The vector field below a symmetry. -/
theorem algebraMap_atiyahAnchor {P : Type*} [CommRing P] [Algebra k P] [Algebra A P]
    [IsScalarTower k A P] (F : AlgebraicGeometry.AffineTorsor k A P H)
    (D : Derivation.atiyahAlgebroid F) (a : A) :
    algebraMap A P (Derivation.atiyahAnchor F D a) = (D : Derivation k P P) (algebraMap A P a) :=
  (D.2.1 a).choose_spec

/-- The vector field on the trivial torsor of an element of `A ⊗ Lie G` and a vector field on the
base. -/
def field : (A ⊗[k] PointDerivation k H) × Derivation k A A →ₗ[A]
    Derivation k (A ⊗[k] H) (A ⊗[k] H) :=
  (-vertical).coprod (horizontal H)

theorem field_apply (x : A ⊗[k] PointDerivation k H) (d : Derivation k A A) :
    field (x, d) = horizontal H d - vertical x := by
  rw [field, LinearMap.coprod_apply, LinearMap.neg_apply, neg_add_eq_sub]

theorem field_algebraMap (x : A ⊗[k] PointDerivation k H) (d : Derivation k A A) (a : A) :
    field (x, d) (algebraMap A (A ⊗[k] H) a) = algebraMap A (A ⊗[k] H) (d a) := by
  rw [field_apply, Derivation.sub_apply, vertical_algebraMap, sub_zero, horizontal_algebraMap]

theorem coaction_field (x : A ⊗[k] PointDerivation k H) (d : Derivation k A A) (z : A ⊗[k] H) :
    coaction k A H (field (x, d) z) =
      (field (x, d) : A ⊗[k] H →ₗ[k] A ⊗[k] H).rTensor H (coaction k A H z) := by
  rw [field_apply, Derivation.sub_apply, map_sub, coaction_horizontal, vertical_apply,
    coaction_translate, Derivation.coe_sub_linearMap, LinearMap.rTensor_sub]
  rfl

theorem lie_field (x y : A ⊗[k] PointDerivation k H) (d e : Derivation k A A) :
    ⁅field (x, d), field (y, e)⁆ = field (⁅x, y⁆ + Lie.Derivation.ofDerivation _ d y -
      Lie.Derivation.ofDerivation _ e x, ⁅d, e⁆) := by
  simp only [field_apply]
  rw [map_sub, map_add, vertical_lie, vertical_ofDerivation, vertical_ofDerivation, horizontal_lie]
  ext z
  simp only [Derivation.sub_apply, Derivation.add_apply, Derivation.neg_apply,
    Derivation.commutator_apply, map_sub]
  abel

variable [Module.FaithfullyFlat k H]

/-- The infinitesimal symmetries of the trivial torsor: a vector field on the base and an element of
`A ⊗ Lie G`. -/
def symmetry : (A ⊗[k] PointDerivation k H) ⋊⁅Lie.Derivation.ofDerivation _⁆ Derivation k A A →ₗ⁅k⁆
    Derivation.atiyahAlgebroid (torsor k A H) where
  toFun v := ⟨field (v.left, v.right), fun a ↦ ⟨v.right a, (field_algebraMap _ _ a).symm⟩,
    coaction_field _ _⟩
  map_add' v w := Subtype.ext (map_add field (v.left, v.right) (w.left, w.right))
  map_smul' c v := Subtype.ext (LinearMap.map_smul_of_tower field c (v.left, v.right))
  map_lie' {v w} := Subtype.ext (lie_field v.left w.left v.right w.right).symm

theorem coe_symmetry
    (v : (A ⊗[k] PointDerivation k H) ⋊⁅Lie.Derivation.ofDerivation _⁆ Derivation k A A) :
    (symmetry v : Derivation k (A ⊗[k] H) (A ⊗[k] H)) = horizontal H v.right - vertical v.left :=
  field_apply v.left v.right

variable [Module.Free k A] [Algebra.FiniteType k H]

theorem bijective_symmetry : Function.Bijective (symmetry (k := k) (A := A) (H := H)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun D ↦ ?_⟩
  · have h (z : A ⊗[k] H) : horizontal H v.right z - vertical v.left z = 0 :=
      DFunLike.congr_fun ((coe_symmetry v).symm.trans (congrArg Subtype.val hv)) z
    have h1 : v.right = 0 := Derivation.ext fun a ↦ by
      have h2 := congrArg (augment k A H) (h (algebraMap A (A ⊗[k] H) a))
      rw [vertical_algebraMap, sub_zero, horizontal_algebraMap, AlgHom.commutes, map_zero] at h2
      exact h2
    have h3 : v.left = 0 := form_injective (LinearMap.ext fun x ↦ by
      have h2 := congrArg (augment k A H) (h (1 ⊗ₜ x))
      rw [horizontal_tmul, h1, Derivation.zero_apply, zero_tmul, zero_sub, map_neg, map_zero,
        neg_eq_zero, vertical_apply, augment_translate] at h2
      rw [h2, map_zero, LinearMap.zero_apply])
    exact LieAlgebra.SemiDirectSum.ext h3 h1
  · let d := Derivation.atiyahAnchor _ D
    let V : Derivation k (A ⊗[k] H) (A ⊗[k] H) := D.1 - horizontal H d
    have hV (a : A) : V (algebraMap A (A ⊗[k] H) a) = 0 := by
      rw [Derivation.sub_apply, horizontal_algebraMap, algebraMap_atiyahAnchor, sub_self]
    have hVs (a : A) (z : A ⊗[k] H) : V (a • z) = a • V z := by
      rw [Algebra.smul_def, Derivation.leibniz, hV, smul_zero, add_zero, smul_eq_mul,
        ← Algebra.smul_def]
    have hVc (z : A ⊗[k] H) : coaction k A H (V z) =
        (V : A ⊗[k] H →ₗ[k] A ⊗[k] H).rTensor H (coaction k A H z) := by
      rw [Derivation.sub_apply, map_sub, coaction_horizontal, Derivation.coe_sub_linearMap,
        LinearMap.rTensor_sub, LinearMap.sub_apply]
      exact congrArg (· - _) (D.2.2 z)
    let l : H →ₗ[k] A := (augment k A H).toLinearMap.restrictScalars k ∘ₗ V.toLinearMap ∘ₗ
      TensorProduct.mk k A H 1
    obtain ⟨x, hx⟩ := exists_form_eq (l := l) fun g h ↦ by
      change augment k A H (V (1 ⊗ₜ (g * h))) = _
      rw [← one_mul (1 : A), ← Algebra.TensorProduct.tmul_mul_tmul, Derivation.leibniz, map_add,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, augment_tmul, augment_tmul, smul_mul_assoc,
        smul_mul_assoc, one_mul, one_mul]
      rfl
    have hVx : V = vertical x := Derivation.ext fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a h =>
        rw [vertical_apply, hx, translate_tmul, ← augment_coaction (V (a ⊗ₜ h)), hVc, coaction_tmul]
        generalize comul (R := k) h = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv, smul_add]
        | tmul u v =>
          have e : a ⊗ₜ[k] u = a • (1 : A) ⊗ₜ[k] u := by rw [smul_tmul', smul_eq_mul, mul_one]
          change augment k A H (V (a ⊗ₜ u)) ⊗ₜ[k] v = (a * augment k A H (V (1 ⊗ₜ u))) ⊗ₜ[k] v
          rw [e, hVs, map_smul, smul_eq_mul]
    refine ⟨⟨-x, d⟩, Subtype.ext ((coe_symmetry _).trans ?_)⟩
    rw [map_neg, sub_neg_eq_add, ← hVx, add_sub_cancel]

variable {HB : Type*} [CommRing HB] [HopfAlgebra k HB] [Module.FaithfullyFlat k HB]
  {π : H →ₐc[k] HB}

/-- The symmetries of the trivial torsor that preserve the reduction to a closed subgroup are those
whose vertical part lies in the Lie algebra of the subgroup. -/
theorem symmetry_mem_borelSymmetries_iff (hπ : Function.Surjective π)
    {v : (A ⊗[k] PointDerivation k H) ⋊⁅Lie.Derivation.ofDerivation _⁆ Derivation k A A} :
    symmetry v ∈ Derivation.borelSymmetries (torsor k A H) (reduction A π hπ) ↔
      v.left ∈ LinearMap.range ((PointDerivation.map π).toLinearMap.lTensor A) := by
  constructor
  · intro hv
    have : Algebra.FiniteType k HB := Algebra.FiniteType.of_surjective (π : H →ₐ[k] HB) hπ
    have h0 (h : H) (hh : π h = 0) : form v.left h = 0 := by
      have h1 : Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB)
          (horizontal H v.right (1 ⊗ₜ h) - vertical v.left (1 ⊗ₜ h)) = 0 := by
        rw [← Derivation.sub_apply, ← coe_symmetry]
        refine hv (1 ⊗ₜ h) ?_
        change (1 : A) ⊗ₜ[k] π h = 0
        rw [hh, tmul_zero]
      have h2 (z : A ⊗[k] H) : augment k A HB (Algebra.TensorProduct.map (AlgHom.id A A)
          (π : H →ₐ[k] HB) z) = augment k A H z := by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a h => exact congrArg (· • a) (CoalgHomClass.counit_comp_apply π h)
      rw [← augment_translate (form v.left), ← vertical_apply, ← h2, ← neg_eq_zero, ← map_neg,
        ← map_neg, ← map_zero (augment k A HB), ← h1, horizontal_tmul]
      simp
    let p : H →ₗ[k] HB := π
    have hk : LinearMap.ker p ≤ LinearMap.ker (form v.left) := fun h hh ↦ h0 h hh
    let l : HB →ₗ[k] A := (LinearMap.ker p).liftQ (form v.left) hk ∘ₗ
      (p.quotKerEquivOfSurjective hπ).symm.toLinearMap
    have hl (h : H) : l (π h) = form v.left h := by
      change (LinearMap.ker p).liftQ (form v.left) hk
        ((p.quotKerEquivOfSurjective hπ).symm (p h)) = form v.left h
      rw [← LinearMap.quotKerEquivOfSurjective_apply_mk p hπ, LinearEquiv.symm_apply_apply]
      rfl
    obtain ⟨x, hx⟩ := exists_form_eq (l := l) fun g h ↦ by
      obtain ⟨g, rfl⟩ := hπ g
      obtain ⟨h, rfl⟩ := hπ h
      rw [← map_mul, hl, hl, hl, form_mul, CoalgHomClass.counit_comp_apply,
        CoalgHomClass.counit_comp_apply]
    refine ⟨x, form_injective (LinearMap.ext fun h ↦ ?_)⟩
    rw [form_lTensor_map, hx, hl]
  · rintro ⟨x, hx⟩ p hp
    have hp : Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB) p = 0 := hp
    have hd (z : A ⊗[k] H) : Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB)
        (horizontal H v.right z) = horizontal HB v.right
          (Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB) z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a h => rfl
    change Algebra.TensorProduct.map (AlgHom.id A A) (π : H →ₐ[k] HB)
      ((symmetry v : Derivation k (A ⊗[k] H) (A ⊗[k] H)) p) = 0
    rw [coe_symmetry, Derivation.sub_apply, map_sub, hd, ← hx, map_vertical, hp, map_zero, map_zero,
      sub_zero]

end ComplementaryLemmas.TrivialTorsor
