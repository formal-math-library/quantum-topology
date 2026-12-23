/-
The module of morphisms out of a type D structure.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Modules

/-!
# The free module of a type D structure

A type D structure `U` has a differential module with one basis vector for each generator followed
by a path that starts at its idempotent.  The glued complex of this module with a type D structure
`X` is the complex of morphisms from `U` to `X`.

## Main definitions

* `BorderedFloer.CurvePairing.Path`: the basis of the torus algebra.
* `BorderedFloer.CurvePairing.freeModule`: the module.

## Main statements

* `BorderedFloer.CurvePairing.finrank_glueHomology_freeModule`: its glued complex.
-/

namespace BorderedFloer.CurvePairing

open Matrix TorusAlgebra CurveClassification CurveTwist

/-- A basis element of the torus algebra: two sides, the first the lower one, or one of the first
two sides twice, for the idempotent. -/
abbrev Path : Type :=
  {p : Fin 4 × Fin 4 // p.1 < p.2 ∨ p.1 = p.2 ∧ p.1 < 2}

namespace Path

/-- The idempotent at the start. -/
abbrev start (p : Path) : ZMod 2 :=
  sideIdem p.1.1

/-- The idempotent at the end. -/
abbrev stop (p : Path) : ZMod 2 :=
  sideIdem p.1.2

/-- The coefficient of a path in an element. -/
abbrev coeff (p : Path) (a : TorusAlgebra) : ZMod 2 :=
  a.1 p.1.1 p.1.2

/-- The element of a path. -/
def elem (p : Path) : TorusAlgebra :=
  ofCoeffs (if p.1 = (0, 0) then 1 else 0) (if p.1 = (1, 1) then 1 else 0)
    (if p.1 = (0, 1) then 1 else 0) (if p.1 = (1, 2) then 1 else 0)
    (if p.1 = (2, 3) then 1 else 0) (if p.1 = (0, 2) then 1 else 0)
    (if p.1 = (1, 3) then 1 else 0) (if p.1 = (0, 3) then 1 else 0)

/-- The coefficients of the basis. -/
theorem coeff_elem : ∀ p q : Path, q.coeff p.elem = if p = q then 1 else 0 := by decide

/-- The paths are a basis. -/
theorem sum_elem (a : TorusAlgebra) : ∑ p : Path, p.coeff a • p.elem = a := by
  have key : ∀ q : Path, q.coeff (∑ p : Path, p.coeff a • p.elem) = q.coeff a := fun q => by
    calc q.coeff (∑ p : Path, p.coeff a • p.elem) = ∑ p : Path, p.coeff a * q.coeff p.elem := by
          simp [coeff, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
      _ = q.coeff a := by simp [coeff_elem]
  exact TorusAlgebra.ext (key ⟨(0, 0), by decide⟩) (key ⟨(1, 1), by decide⟩)
    (key ⟨(0, 1), by decide⟩) (key ⟨(1, 2), by decide⟩) (key ⟨(2, 3), by decide⟩)
    (key ⟨(0, 2), by decide⟩) (key ⟨(1, 3), by decide⟩) (key ⟨(0, 3), by decide⟩)

/-- A product is linear in the basis. -/
theorem sum_coeff_mul (a c : TorusAlgebra) (q : Path) :
    ∑ p : Path, p.coeff a * q.coeff (p.elem * c) = q.coeff (a * c) := by
  conv_rhs => rw [← sum_elem a]
  simp [Finset.sum_mul, coeff, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]

/-- A product is linear in the basis on the right. -/
theorem sum_coeff_mul_left (a c : TorusAlgebra) (q : Path) :
    ∑ p : Path, p.coeff a * q.coeff (c * p.elem) = q.coeff (c * a) := by
  conv_rhs => rw [← sum_elem a]
  simp [Finset.mul_sum, coeff, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]

/-- A sum over the eight paths. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (F : Path → M) :
    ∑ p, F p = F ⟨(0, 0), by decide⟩ + F ⟨(1, 1), by decide⟩ + F ⟨(0, 1), by decide⟩ +
      F ⟨(1, 2), by decide⟩ + F ⟨(2, 3), by decide⟩ + F ⟨(0, 2), by decide⟩ +
      F ⟨(1, 3), by decide⟩ + F ⟨(0, 3), by decide⟩ := by
  rw [show (Finset.univ : Finset Path) = {⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩,
    ⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 2), by decide⟩,
    ⟨(1, 3), by decide⟩, ⟨(0, 3), by decide⟩} by decide]
  simp [Finset.sum_insert, add_assoc]

/-- A path starts at its idempotent. -/
theorem ι_mul_elem : ∀ (p : Path), ι p.start * p.elem = p.elem := by decide

end Path

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] (U : TypeD G)

/-- A basis vector: a generator and a path from its idempotent. -/
abbrev FreeGen : Type _ :=
  {z : G × Path // U.idem z.1 = z.2.start}

/-- An element from the idempotent of a generator only has paths from there. -/
theorem coeff_eq_zero {x : G} {a : TorusAlgebra} (ha : ι (U.idem x) * a = a) {p : Path}
    (h : U.idem x ≠ p.start) : p.coeff a = 0 := by
  rw [Path.coeff, ← ha, coe_mul_apply]
  exact Finset.sum_eq_zero fun m _ => by
    rw [coe_ι_apply, if_neg (fun hm => h (hm.2.symm)), zero_mul]

/-- A sum over the basis is a sum over generators and paths. -/
theorem sum_freeGen (a : G → TorusAlgebra) (ha : ∀ x, ι (U.idem x) * a x = a x)
    (F : G → Path → ZMod 2) :
    ∑ z : FreeGen U, z.1.2.coeff (a z.1.1) * F z.1.1 z.1.2 =
      ∑ x, ∑ p : Path, p.coeff (a x) * F x p := by
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_subtype (Finset.univ.filter fun z : G × Path => U.idem z.1 = z.2.start)
    (by simp) (fun z => z.2.coeff (a z.1) * F z.1 z.2)).symm.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero U (ha z.1) h, zero_mul]

/-- Multiplication on the right. -/
def freeRight (c : TorusAlgebra) : Matrix (FreeGen U) (FreeGen U) (ZMod 2) :=
  Matrix.of fun z z' => if z.1.1 = z'.1.1 then z'.1.2.coeff (z.1.2.elem * c) else 0

/-- The differential. -/
def freeLeft : Matrix (FreeGen U) (FreeGen U) (ZMod 2) :=
  Matrix.of fun z z' => z'.1.2.coeff (U.δ z'.1.1 z.1.1 * z.1.2.elem)

/-- The entries of the differential start at their idempotents. -/
theorem ι_mul_δ_mul (x y : G) (a : TorusAlgebra) :
    ι (U.idem x) * (U.δ x y * a) = U.δ x y * a := by
  rw [← mul_assoc]
  congr 1
  rw [← U.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, CurveExistence.ι_mul_self]

/-- A basis vector times an element starts at the idempotent of the generator. -/
theorem ι_mul_elem_mul (z : FreeGen U) (c : TorusAlgebra) :
    ι (U.idem z.1.1) * (z.1.2.elem * c) = z.1.2.elem * c := by
  rw [← mul_assoc, z.2, Path.ι_mul_elem]

/-- Products act by composites. -/
theorem freeRight_mul (c c' : TorusAlgebra) :
    freeRight U c * freeRight U c' = freeRight U (c * c') := by
  ext z z'
  simp only [freeRight, Matrix.mul_apply, Matrix.of_apply]
  have e := sum_freeGen U (fun x => if z.1.1 = x then z.1.2.elem * c else 0)
    (fun x => by
      split_ifs with h
      · exact h ▸ ι_mul_elem_mul U z c
      · rw [mul_zero])
    (fun x p => if x = z'.1.1 then z'.1.2.coeff (p.elem * c') else 0)
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (e.trans ?_)
  · show _ = _
    by_cases h : z.1.1 = y.1.1
    · simp [h]
    · simp [h, Path.coeff]
  · rw [Finset.sum_eq_single z.1.1 (fun x _ hx => by simp [Ne.symm hx, Path.coeff]) (by simp)]
    by_cases h : z.1.1 = z'.1.1
    · simp only [if_pos h, if_true, ← mul_assoc, Path.sum_coeff_mul]
    · simp [h]

/-- The differential squares to zero. -/
theorem freeLeft_mul_freeLeft : freeLeft U * freeLeft U = 0 := by
  ext z z'
  simp only [freeLeft, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine (sum_freeGen U (fun x => U.δ x z.1.1 * z.1.2.elem) (fun x => ι_mul_δ_mul U x _ _)
    (fun x p => z'.1.2.coeff (U.δ z'.1.1 x * p.elem))).trans ?_
  simp only [Path.sum_coeff_mul_left]
  calc _ = z'.1.2.coeff ((U.δ * U.δ) z'.1.1 z.1.1 * z.1.2.elem) := by
        simp [Matrix.mul_apply, Finset.sum_mul, Path.coeff, AddSubmonoidClass.coe_finsetSum,
          Matrix.sum_apply, mul_assoc]
    _ = 0 := by rw [U.δ_mul_δ, Matrix.zero_apply, zero_mul]; rfl

/-- The differential commutes with the action. -/
theorem freeLeft_mul_freeRight (c : TorusAlgebra) :
    freeLeft U * freeRight U c = freeRight U c * freeLeft U := by
  ext z z'
  simp only [freeLeft, freeRight, Matrix.mul_apply, Matrix.of_apply]
  have e₁ := sum_freeGen U (fun x => U.δ x z.1.1 * z.1.2.elem) (fun x => ι_mul_δ_mul U x _ _)
    (fun x p => if x = z'.1.1 then z'.1.2.coeff (p.elem * c) else 0)
  have e₂ := sum_freeGen U (fun x => if z.1.1 = x then z.1.2.elem * c else 0)
    (fun x => by
      split_ifs with h
      · exact h ▸ ι_mul_elem_mul U z c
      · rw [mul_zero])
    (fun x p => z'.1.2.coeff (U.δ z'.1.1 x * p.elem))
  refine e₁.trans (Eq.trans ?_ ((Finset.sum_congr rfl fun y _ => ?_).trans e₂).symm)
  · rw [Finset.sum_eq_single z'.1.1 (fun x _ hx => by simp [hx]) (by simp),
      Finset.sum_eq_single z.1.1 (fun x _ hx => by simp [Ne.symm hx, Path.coeff]) (by simp)]
    simp only [if_true, Path.sum_coeff_mul, Path.sum_coeff_mul_left, mul_assoc]
  · by_cases h : z.1.1 = y.1.1
    · simp [h]
    · simp [h, Path.coeff]

/-- The supports of the actions of the three short paths. -/
theorem stop_eq_of_coeff_ne_zero : ∀ (p q : Path),
    (q.coeff (p.elem * Path.elem ⟨(0, 1), by decide⟩) ≠ 0 → p.stop = 0 ∧ q.stop = 1) ∧
    (q.coeff (p.elem * Path.elem ⟨(1, 2), by decide⟩) ≠ 0 → p.stop = 1 ∧ q.stop = 0) ∧
    (q.coeff (p.elem * Path.elem ⟨(2, 3), by decide⟩) ≠ 0 → p.stop = 0 ∧ q.stop = 1) := by
  decide

/-- Multiplication by an element keeps the idempotent at the end of a path. -/
theorem stop_eq_of_coeff_mul_elem_ne_zero {a : TorusAlgebra} {p q : Path}
    (h : q.coeff (a * p.elem) ≠ 0) : p.stop = q.stop := by
  have key : ∀ (p : Path) (m l : Fin 4), p.elem.1 m l ≠ (0 : ZMod 2) → p.stop = sideIdem l := by
    rintro ⟨⟨b, c⟩, hbc⟩ m l
    fin_cases b <;> fin_cases c <;> fin_cases m <;> fin_cases l <;>
      simp_all [Path.elem, ofCoeffs, sideIdem] <;> decide
  rw [Path.coeff, coe_mul_apply] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact key p m q.1.2 (right_ne_zero_of_mul hm)

/-- **The free module.** -/
def freeModule : TorusModule (FreeGen U) where
  idem z := z.1.2.stop
  d := freeLeft U
  act₁ := freeRight U (Path.elem ⟨(0, 1), by decide⟩)
  act₂ := freeRight U (Path.elem ⟨(1, 2), by decide⟩)
  act₃ := freeRight U (Path.elem ⟨(2, 3), by decide⟩)
  idem_d _ _ h := stop_eq_of_coeff_mul_elem_ne_zero h
  isSupported₁ z z' h := by
    simp only [freeRight, Matrix.of_apply] at h
    split_ifs at h with hz
    exacts [(stop_eq_of_coeff_ne_zero _ _).1 h, absurd rfl h]
  isSupported₂ z z' h := by
    simp only [freeRight, Matrix.of_apply] at h
    split_ifs at h with hz
    exacts [(stop_eq_of_coeff_ne_zero _ _).2.1 h, absurd rfl h]
  isSupported₃ z z' h := by
    simp only [freeRight, Matrix.of_apply] at h
    split_ifs at h with hz
    exacts [(stop_eq_of_coeff_ne_zero _ _).2.2 h, absurd rfl h]
  d_mul_d := freeLeft_mul_freeLeft U
  d_mul_act₁ := freeLeft_mul_freeRight U _
  d_mul_act₂ := freeLeft_mul_freeRight U _
  d_mul_act₃ := freeLeft_mul_freeRight U _
  act₂_mul_act₁ := by
    rw [freeRight_mul, show Path.elem ⟨(1, 2), by decide⟩ * Path.elem ⟨(0, 1), by decide⟩ = 0 by
      decide]
    ext z z'
    simp [freeRight, Path.coeff]
  act₃_mul_act₂ := by
    rw [freeRight_mul, show Path.elem ⟨(2, 3), by decide⟩ * Path.elem ⟨(1, 2), by decide⟩ = 0 by
      decide]
    ext z z'
    simp [freeRight, Path.coeff]

variable {U}

/-- The morphism with given values on the basis. -/
def ofValues (X : TypeD G') (f : Matrix (FreeGen U) G' (ZMod 2)) : Matrix G G' TorusAlgebra :=
  fun y η => ∑ p : Path, (if h : U.idem y = p.start then f ⟨(y, p), h⟩ η else 0) •
    (ι (U.idem y) * p.elem * ι (X.idem η))

/-- A morphism of pairs has the values on the basis as coefficients. -/
theorem coeff_ofValues {X : TypeD G'} {f : Matrix (FreeGen U) G' (ZMod 2)}
    (hf : f ∈ idemPairs (freeModule U).idem X.idem) (z : FreeGen U) (η : G') :
    z.1.2.coeff (ofValues X f z.1.1 η) = f z η := by
  have key : ∀ (p q : Path) (j : ZMod 2),
      q.coeff (ι p.start * p.elem * ι j) = if p = q ∧ p.stop = j then 1 else 0 := by decide
  rw [ofValues]
  simp only [Path.coeff, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  rw [Finset.sum_eq_single z.1.2 (fun p _ hp => ?_) (by simp)]
  · rw [dif_pos z.2, show ι (U.idem z.1.1) = ι z.1.2.start by rw [z.2]]
    show (f z η • (ι z.1.2.start * z.1.2.elem * ι (X.idem η))).1 _ _ = _
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    rw [show ((ι z.1.2.start * z.1.2.elem * ι (X.idem η))).1 z.1.2.1.1 z.1.2.1.2 = _ from
      key z.1.2 z.1.2 (X.idem η)]
    by_cases h : z.1.2.stop = X.idem η
    · simp [h]
    · rw [hf z η h, zero_mul]
  · split_ifs with h
    · rw [show ι (U.idem z.1.1) = ι p.start by rw [h]]
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      rw [show ((ι p.start * p.elem * ι (X.idem η))).1 z.1.2.1.1 z.1.2.1.2 = _ from
        key p z.1.2 (X.idem η), if_neg (fun e => hp e.1), mul_zero]
    · simp

/-- The morphism with given values is compatible. -/
theorem isCompatible_ofValues (X : TypeD G') (f : Matrix (FreeGen U) G' (ZMod 2)) :
    U.IsCompatible X (ofValues X f) := fun y η => by
  have hi : ∀ i : ZMod 2, ι i * ι i = ι i := fun i => CurveExistence.ι_mul_self i
  rw [ofValues, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hi, mul_assoc _ (ι (X.idem η)), hi]

/-- A compatible morphism is given by its values. -/
theorem ofValues_values {X : TypeD G'} {F : Matrix G G' TorusAlgebra} (hF : U.IsCompatible X F) :
    ofValues X (fun z η => z.1.2.coeff (F z.1.1 η) : Matrix (FreeGen U) G' (ZMod 2)) = F := by
  refine Matrix.ext fun y η => ?_
  conv_rhs => rw [← hF y η, ← Path.sum_elem (F y η)]
  unfold ofValues
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  split_ifs with h
  · rfl
  · rw [show p.coeff (F y η) = 0 from coe_apply_eq_zero_of_isCompatible hF fun e => h e.1]

/-- The values of a morphism. -/
def morphismValues (X : TypeD G') :
    morphisms U X ≃ₗ[ZMod 2] idemPairs (freeModule U).idem X.idem where
  toFun F := ⟨fun z η => z.1.2.coeff (F.1 z.1.1 η), fun _ _ h =>
    coe_apply_eq_zero_of_isCompatible F.2 fun e => h e.2.symm⟩
  invFun f := ⟨ofValues X f.1, isCompatible_ofValues X f.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv F := Subtype.ext (ofValues_values F.2)
  right_inv f := Subtype.ext <| Matrix.ext (coeff_ofValues f.2)

/-- The values of a composite with a structure matrix in front. -/
theorem values_δ_mul {X : TypeD G'} (F : morphisms U X) (z : FreeGen U) (η : G') :
    z.1.2.coeff ((U.δ * F.1) z.1.1 η) =
      ((freeLeft U)ᵀ * (morphismValues X F).1) z η := by
  have hF : ∀ y, ι (U.idem y) * F.1 y η = F.1 y η := fun y => by
    rw [← F.2 y η, ← mul_assoc, ← mul_assoc, CurveExistence.ι_mul_self]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun y _ => mul_comm _ _).trans (sum_freeGen U
    (fun y => F.1 y η) hF (fun y p => z.1.2.coeff (U.δ z.1.1 y * p.elem)))).symm
  simp only [Path.sum_coeff_mul_left]
  simp [Path.coeff, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]

/-- The values of a composite with a path behind. -/
theorem values_mul_elem {X : TypeD G'} (F : morphisms U X) (c : TorusAlgebra) (z : FreeGen U)
    (ξ : G') :
    ((freeRight U c)ᵀ * (morphismValues X F).1) z ξ = z.1.2.coeff (F.1 z.1.1 ξ * c) := by
  have hF : ∀ y, ι (U.idem y) * F.1 y ξ = F.1 y ξ := fun y => by
    rw [← F.2 y ξ, ← mul_assoc, ← mul_assoc, CurveExistence.ι_mul_self]
  rw [Matrix.mul_apply]
  refine ((Finset.sum_congr rfl fun y _ => mul_comm _ _).trans (sum_freeGen U
    (fun y => F.1 y ξ) hF
    (fun y p => if y = z.1.1 then z.1.2.coeff (p.elem * c) else 0))).trans ?_
  rw [Finset.sum_eq_single z.1.1 (fun y _ hy => by simp [hy]) (by simp)]
  simp only [if_true, Path.sum_coeff_mul]

/-- **The glued complex of a free module is the complex of morphisms.** -/
theorem finrank_glueHomology_freeModule (U : TypeD G) (X : TypeD G') :
    Module.finrank (ZMod 2) (homology (glueDiff (freeModule U).typeD X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff U X)) := by
  refine (finrank_homology_congr (morphismValues (U := U) X) (morphismDiff U X) _ fun F => ?_).symm
  refine Subtype.ext ?_
  show _ = glueTotal (freeModule U).typeD X (morphismValues X F).1
  refine Matrix.ext fun z η => ?_
  show z.1.2.coeff ((U.δ * F.1 + F.1 * X.δ) z.1.1 η) = _
  set q := z.1.2
  set x := z.1.1
  set v := (morphismValues X F).1
  have term : ∀ (c : TorusAlgebra) (R : Matrix G' G' (ZMod 2)),
      ((freeRight U c)ᵀ * (v * R)) z η = ∑ ξ, q.coeff (F.1 x ξ * c) * R ξ η := fun c R => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ξ _ => by rw [values_mul_elem]
  have unit : ∀ R : Matrix G' G' (ZMod 2), (v * R) z η = ∑ ξ, q.coeff (F.1 x ξ) * R ξ η :=
    fun R => Matrix.mul_apply
  have hX : ∀ ξ, q.coeff (F.1 x ξ * X.δ ξ η) =
      q.coeff (F.1 x ξ) * (block X.δ 0 0 + block X.δ 1 1) ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(0, 1), by decide⟩) * block X.δ 0 1 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(1, 2), by decide⟩) * block X.δ 1 2 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(2, 3), by decide⟩) * block X.δ 2 3 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(0, 2), by decide⟩) * block X.δ 0 2 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(1, 3), by decide⟩) * block X.δ 1 3 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(0, 3), by decide⟩) * block X.δ 0 3 ξ η := fun ξ => by
    have e₀ : Path.elem ⟨(0, 0), by decide⟩ = ι 0 := by decide
    have e₁ : Path.elem ⟨(1, 1), by decide⟩ = ι 1 := by decide
    have hright : F.1 x ξ * ι (X.idem ξ) = F.1 x ξ := by
      rw [← F.2 x ξ, mul_assoc, CurveExistence.ι_mul_self]
    have hzero : ∀ k, X.idem ξ ≠ sideIdem k → block X.δ k k ξ η = 0 := fun k hk => by
      by_contra h
      exact hk (idem_of_block_ne_zero isCompatible_δ h).1
    rw [← Path.sum_coeff_mul_left (X.δ ξ η) (F.1 x ξ) q, Path.sum_univ, e₀, e₁]
    have hunit : Path.coeff ⟨(0, 0), by decide⟩ (X.δ ξ η) * q.coeff (F.1 x ξ * ι 0) +
        Path.coeff ⟨(1, 1), by decide⟩ (X.δ ξ η) * q.coeff (F.1 x ξ * ι 1) =
        q.coeff (F.1 x ξ) * (block X.δ 0 0 + block X.δ 1 1) ξ η := by
      change block X.δ 0 0 ξ η * _ + block X.δ 1 1 ξ η * _ =
        _ * (block X.δ 0 0 ξ η + block X.δ 1 1 ξ η)
      by_cases h : X.idem ξ = 0
      · rw [hzero 1 (by rw [h]; decide), show ι 0 = ι (X.idem ξ) by rw [h], hright]
        ring
      · have h1 : X.idem ξ = 1 := by
          revert h
          generalize X.idem ξ = i
          revert i
          decide
        rw [hzero 0 (by rw [h1]; decide), show ι 1 = ι (X.idem ξ) by rw [h1], hright]
        ring
    rw [hunit]
    simp only [mul_comm (Path.coeff _ (X.δ ξ η))]
    rfl
  calc z.1.2.coeff ((U.δ * F.1 + F.1 * X.δ) z.1.1 η) =
      ((freeLeft U)ᵀ * v) z η + ∑ ξ, q.coeff (F.1 x ξ * X.δ ξ η) := by
        rw [← values_δ_mul]
        simp [Path.coeff, Matrix.add_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
          Matrix.sum_apply, x, q]
    _ = _ := by
        simp only [hX, Finset.sum_add_distrib, ← term, ← unit]
        rw [TorusModule.glueTotal_typeD]
        have comp : ∀ c c' (Z : Matrix (FreeGen U) G' (ZMod 2)),
            (freeRight U c')ᵀ * ((freeRight U c)ᵀ * Z) = (freeRight U (c * c'))ᵀ * Z :=
          fun c c' Z => by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, freeRight_mul]
        simp only [freeModule, comp, Matrix.add_apply,
          show Path.elem ⟨(0, 1), by decide⟩ * Path.elem ⟨(1, 2), by decide⟩ =
            Path.elem ⟨(0, 2), by decide⟩ by decide,
          show Path.elem ⟨(1, 2), by decide⟩ * Path.elem ⟨(2, 3), by decide⟩ =
            Path.elem ⟨(1, 3), by decide⟩ by decide,
          show Path.elem ⟨(0, 2), by decide⟩ * Path.elem ⟨(2, 3), by decide⟩ =
            Path.elem ⟨(0, 3), by decide⟩ by decide]

end BorderedFloer.CurvePairing
