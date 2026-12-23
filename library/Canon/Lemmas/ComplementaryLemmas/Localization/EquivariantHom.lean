import Canon.Lemmas.ComplementaryLemmas.Localization.IdentityIntertwining
import Canon.Lemmas.ComplementaryLemmas.Localization.LineBundle

/-!
# Maps of equivariant modules, and the values of a direct image

Let `G` be an affine group, given by its regular functions, and `B` a subgroup. An additive map
between modules over the equivariant operators is linear if it commutes with the differential
operators on `G` and with `B`. The intertwining functor of `w` uses the coextension of scalars along
the first projection of the orbit of `(B, w B)`. A member of this coextension is determined by its
values at the elements of `B`.

## Main definitions and results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `rightRegular`, `isAlgebraic_rightRegular`: the representation of `G` on the regular functions.
* `homOfEquivariant`: maps of modules over the equivariant operators.
* `toLineBundle`: the sections of the line bundle of a character.
* `isTwisted_lineBundle_one`: the structure sheaf.
* `coextension_ext`: a member of the coextension is determined by its values.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra TensorProduct
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] (S : RegularFunctions k G)

/-- The representation of `G` on its regular functions by right translations. -/
def rightRegular : Representation k G S.Ring :=
  (AlgEquiv.toLinearMapHom k S.Ring).comp S.rightTranslation

/-- The values of a right translate. -/
theorem eval_rightRegular (x y : G) (f : S.Ring) :
    S.eval y (S.rightRegular x f) = S.eval (y * x) f := rfl

/-- The representation on the regular functions is algebraic, and its derivatives are the
left-invariant vector fields. -/
theorem isAlgebraic_rightRegular : S.IsAlgebraic S.rightRegular fun ξ ↦
    (Published3.invariantDerivation k S.Ring ξ).toLinearMap := by
  refine isAlgebraic_iff_forall_exists_sum.2 fun f ↦ ?_
  obtain ⟨n, a, c, h⟩ := exists_eq_sum_tmul (Coalgebra.comul (R := k) f)
  refine ⟨n, c, a, fun x ↦ Ring.ext fun y ↦ ?_, fun ξ ↦ ?_⟩
  · rw [eval_rightRegular, ← eval₂_comul, h, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [eval₂_tmul, map_smul, smul_eq_mul, mul_comm]
  · change TensorProduct.rid k S.Ring ((PointDerivation.toForm k S.Ring ξ).lTensor S.Ring
      (Coalgebra.comul f)) = _
    rw [h, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

variable {S} {B : Subgroup G} {w : G} {ν : B →* kˣ}

/-- A member of the ring of equivariant operators is a sum of products of a differential operator
and an element of `B`. -/
theorem equivariantOperators_induction {p : S.EquivariantOperators B → Prop} (h0 : p 0)
    (h : ∀ P b, p (S.ofOperator B P * S.ofGroup B b)) (hadd : ∀ r r', p r → p r' → p (r + r'))
    (r : S.EquivariantOperators B) : p r := by
  refine SkewMonoidAlgebra.induction_on r h0 (fun b P ↦ ?_) fun r r' ↦ hadd r r'
  have e : (SkewMonoidAlgebra.single b P : SkewMonoidAlgebra S.Operators B) =
      SkewMonoidAlgebra.single 1 P * SkewMonoidAlgebra.single b 1 := by
    simp [SkewMonoidAlgebra.single_mul_single]
  exact e ▸ h P b

/-- An additive map that commutes with the differential operators and with `B` is a map of
modules. -/
def homOfEquivariant {M N : ModuleCat.{u} (S.EquivariantOperators B)} (g : M →+ N)
    (hP : ∀ P x, g (operator M P x) = operator N P (g x))
    (hB : ∀ b x, g (translation M b x) = translation N b (g x)) : M ⟶ N :=
  ModuleCat.ofHom
    { g with
      map_smul' r := by
        refine equivariantOperators_induction (p := fun r ↦ ∀ x, g (r • x) = r • g x)
          (fun x ↦ ?_) (fun P b x ↦ ?_) (fun r r' h h' x ↦ ?_) r
        · rw [zero_smul]
          exact (map_zero g).trans (zero_smul _ _).symm
        · rw [mul_smul]
          refine (hP P _).trans ((congrArg _ (hB b x)).trans ?_)
          exact (mul_smul (S.ofOperator B P) (S.ofGroup B b) (g x)).symm
        · rw [add_smul]
          exact (map_add g _ _).trans
            ((congrArg₂ _ (h x) (h' x)).trans (add_smul r r' (g x)).symm) }

variable (S ν) in
/-- A regular function as a section of the line bundle of a character. -/
def toLineBundle : S.Ring ≃ₗ[k] lineBundle S ν :=
  toOfActions _ _ _

/-- The action of `B` on the sections of the line bundle of a character. -/
theorem translation_lineBundle (b : B) (f : S.Ring) :
    translation (lineBundle S ν) b (toLineBundle S ν f) =
      toLineBundle S ν ((ν b : k) • S.rightRegular b f) :=
  translation_ofActions _ _ _ b f

/-- The action of the differential operators on the sections of the line bundle of a character. -/
theorem operator_lineBundle (P : S.Operators) (f : S.Ring) :
    operator (lineBundle S ν) P (toLineBundle S ν f) = toLineBundle S ν (P.1 f) :=
  operator_ofActions _ _ _ P f

variable (S B) in
/-- The structure sheaf of `G/B` is a module over the differential operators. -/
theorem isTwisted_lineBundle_one : S.isTwisted B 0 (lineBundle S 1) := by
  have h := isTwisted_lineBundle S (1 : B →* kˣ) (one_mem (S.restrict B).toSubalgebra)
  rwa [show characterDerivative S (1 : B →* kˣ) _ = 0 from
    LinearMap.ext fun η ↦ PointDerivation.toForm_one η] at h

variable (S B w) in
/-- The first projection on differential operators. -/
theorem firstProjection_ofOperator (P : S.Operators) :
    S.firstProjection B w (S.ofOperator (pairStabilizer B w) P) = S.ofOperator B P :=
  S.firstProjection_single B w 1 P

variable (S B w) in
/-- The first projection on the elements of the stabilizer. -/
theorem firstProjection_ofGroup (h : pairStabilizer B w) :
    S.firstProjection B w (S.ofGroup (pairStabilizer B w) h) =
      S.ofGroup B (Subgroup.inclusion inf_le_left h) :=
  S.firstProjection_single B w h 1

variable (S B w) in
/-- The second projection on differential operators. -/
theorem secondProjection_ofOperator (P : S.Operators) :
    S.secondProjection B w (S.ofOperator (pairStabilizer B w) P) = S.ofOperator B (w⁻¹ • P) := by
  refine (S.secondProjection_single B w 1 P).trans ?_
  rw [map_one]
  rfl

variable (S B w) in
/-- The second projection on the elements of the stabilizer. -/
theorem secondProjection_ofGroup (h : pairStabilizer B w) :
    S.secondProjection B w (S.ofGroup (pairStabilizer B w) h) =
      S.ofGroup B (conjugation B w h) := by
  refine (S.secondProjection_single B w h 1).trans ?_
  rw [smul_one]
  rfl

/-- The values of a member of the coextension along the first projection are determined by those at
the elements of `B`. -/
theorem coextension_apply {M : ModuleCat.{u} (S.EquivariantOperators (pairStabilizer B w))}
    (x : (ModuleCat.coextendScalars (S.firstProjection B w)).obj M) (P : S.Operators) (b : B) :
    x (S.ofOperator B P * S.ofGroup B b) = operator M P (x (S.ofGroup B b)) := by
  have h := (ModuleCat.CoextendScalars.equiv _ _ x).map_smul (S.ofOperator (pairStabilizer B w) P)
    (S.ofGroup B b)
  refine Eq.trans (congrArg (fun r ↦ x (r * S.ofGroup B b)) ?_) h
  exact (S.firstProjection_ofOperator B w P).symm

/-- The values of a member of the coextension along the first projection are equivariant under the
stabilizer. -/
theorem coextension_apply_mul {M : ModuleCat.{u} (S.EquivariantOperators (pairStabilizer B w))}
    (x : (ModuleCat.coextendScalars (S.firstProjection B w)).obj M) (h : pairStabilizer B w)
    (b : B) : x (S.ofGroup B (Subgroup.inclusion inf_le_left h * b)) =
      translation M h (x (S.ofGroup B b)) := by
  have e := (ModuleCat.CoextendScalars.equiv _ _ x).map_smul (S.ofGroup (pairStabilizer B w) h)
    (S.ofGroup B b)
  refine Eq.trans (congrArg x ?_) e
  rw [map_mul, ← firstProjection_ofGroup]
  rfl

/-- A member of the coextension along the first projection is determined by its values at the
elements of `B`. -/
theorem coextension_ext {M : ModuleCat.{u} (S.EquivariantOperators (pairStabilizer B w))}
    {x y : (ModuleCat.coextendScalars (S.firstProjection B w)).obj M}
    (h : ∀ b, x (S.ofGroup B b) = y (S.ofGroup B b)) : x = y := by
  refine ModuleCat.CoextendScalars.ext (LinearMap.ext fun r ↦ ?_)
  refine equivariantOperators_induction (p := fun r ↦ x r = y r) ?_ (fun P b ↦ ?_)
    (fun r r' hr hr' ↦ ?_) r
  · exact (map_zero (ModuleCat.CoextendScalars.equiv _ _ x)).trans
      (map_zero (ModuleCat.CoextendScalars.equiv _ _ y)).symm
  · rw [coextension_apply, coextension_apply, h]
  · exact (map_add (ModuleCat.CoextendScalars.equiv _ _ x) _ _).trans
      ((congrArg₂ (· + ·) hr hr').trans (map_add (ModuleCat.CoextendScalars.equiv _ _ y) _ _).symm)

/-- The elements of the stabilizer act on the restriction of a line bundle along the second
projection through the conjugation. -/
theorem translation_restrictScalars (h : pairStabilizer B w) (m : lineBundle S ν) :
    (toLineBundle S ν).symm (translation
      ((ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν)) h m) =
      (ν (conjugation B w h) : k) • S.rightRegular (conjugation B w h)
        ((toLineBundle S ν).symm m) := by
  obtain ⟨f, rfl⟩ := (toLineBundle S ν).surjective m
  refine (congrArg (fun r ↦ (toLineBundle S ν).symm (r • toLineBundle S ν f))
    (S.secondProjection_ofGroup B w h)).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact translation_lineBundle _ f

/-- The differential operators act on the restriction of a line bundle along the second projection
through the right translation by `w`. -/
theorem operator_restrictScalars (P : S.Operators) (m : lineBundle S ν) :
    (toLineBundle S ν).symm (operator
      ((ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν)) P m) =
      (w⁻¹ • P : S.Operators).1 ((toLineBundle S ν).symm m) := by
  obtain ⟨f, rfl⟩ := (toLineBundle S ν).surjective m
  refine (congrArg (fun r ↦ (toLineBundle S ν).symm (r • toLineBundle S ν f))
    (S.secondProjection_ofOperator B w P)).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact operator_lineBundle _ f

/-- The value at the unit is linear over the field. -/
theorem coextension_smul_apply_one (c : k)
    (y : (ModuleCat.coextendScalars (S.firstProjection B w)).obj
      ((ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν))) :
    (toLineBundle S ν).symm ((c • y) (1 : S.EquivariantOperators B)) =
      c • (toLineBundle S ν).symm (y (1 : S.EquivariantOperators B)) := by
  have e : (1 : S.EquivariantOperators B) * algebraMap k _ c =
      S.ofOperator B (algebraMap k _ c) * S.ofGroup B 1 := by
    rw [map_one, mul_one, one_mul]
    rfl
  refine (congrArg (fun r ↦ (toLineBundle S ν).symm (y r)) e).trans ?_
  refine (congrArg (toLineBundle S ν).symm (coextension_apply y _ 1)).trans ?_
  refine (operator_restrictScalars _ _).trans ?_
  rw [smul_algebraMap, map_one]
  rfl

end ComplementaryLemmas.RegularFunctions
