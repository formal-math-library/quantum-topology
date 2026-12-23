import Canon.ClassicalLanglands.DModule.BidifferentialBimodule
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.BidifferentialCoordinates

/-!
# The stalks of the bimodule of bidifferential operators

At a point of an affine open `U` with coordinates the stalk of the bimodule is generated from the
right by multiplication, whose annihilator consists of the combinations from the left of the germs
of `f ⊗ 1 - 1 ⊗ f`, `f` running over the functions on `U`. Functions and coordinate derivations act
on it from the left as `f ⊗ 1` and `∂ ⊗ 1 + 1 ⊗ ∂` from the right.

## Main results

* `ClassicalLanglands.exists_eq_smul_mulGerm`: multiplication generates.
* `ClassicalLanglands.op_smul_mulGerm_mulOn_sub`, `ClassicalLanglands.mem_of_smul_mulGerm_eq_zero`:
  the annihilator.
* `ClassicalLanglands.rightGerm_mulOn_smul`, `ClassicalLanglands.rightGerm_op_smul`: the left
  action.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace RingHom

/-- Two maps of a commutative ring with commuting images differ at a quotient by a combination of
their differences at numerator and denominator. -/
theorem sub_eq_of_mul_eq {A B : Type*} [CommRing A] [Ring B] (φ ψ : A →+* B)
    (hc : ∀ a b, Commute (φ a) (ψ b)) {h f s v : A} (hf : f = h * s) (hv : s * v = 1) :
    φ h - ψ h = (φ f - ψ f) * (φ v * ψ v * ψ s) - (φ s - ψ s) * (φ v * ψ v * ψ f) := by
  let L := Algebra.TensorProduct.lift φ.toIntAlgHom ψ.toIntAlgHom fun a b => hc a b
  let P : A →+* A ⊗[ℤ] A := Algebra.TensorProduct.includeLeftRingHom
  let Q : A →+* A ⊗[ℤ] A :=
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := A)).toRingHom
  have hP (a : A) : L (P a) = φ a :=
    (Algebra.TensorProduct.lift_tmul _ _ _ a 1).trans (by rw [map_one, mul_one]; rfl)
  have hQ (a : A) : L (Q a) = ψ a :=
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 a).trans (by rw [map_one, one_mul]; rfl)
  have e : P h - Q h = (P f - Q f) * (P v * Q v * Q s) - (P s - Q s) * (P v * Q v * Q f) := by
    have h₁ : P s * P v = 1 := by rw [← map_mul, hv, map_one]
    have h₂ : Q s * Q v = 1 := by rw [← map_mul, hv, map_one]
    rw [hf, map_mul, map_mul]
    linear_combination (Q h - P h) * (P s * P v) * h₂ + (Q h - P h) * h₁
  simpa only [map_sub, map_mul, hP, hQ] using congrArg L e

/-- Differences at quotients are combinations from the left of the differences at generators. -/
theorem sub_mul_mem_iSup {A B ι : Type*} [CommRing A] [Ring B] (φ ψ : A →+* B)
    (hc : ∀ a b, Commute (φ a) (ψ b)) (r : ι → A) (e : ι → B)
    (he : ∀ i, φ (r i) - ψ (r i) = e i) {a v : A} {i j : ι} (hf : r i = a * r j)
    (hv : r j * v = 1) (z : B) :
    (φ a - ψ a) * z ∈ ⨆ l, (AddMonoidHom.mulLeft (e l)).range := by
  rw [sub_eq_of_mul_eq φ ψ hc hf hv, sub_mul, he, he]
  exact sub_mem (AddSubgroup.mem_iSup_of_mem i ⟨_, (mul_assoc _ _ _).symm⟩)
    (AddSubgroup.mem_iSup_of_mem j ⟨_, (mul_assoc _ _ _).symm⟩)

end RingHom

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing OneMemClass.one

open DerivedTensor (ringStalk ringGerm ringGerm_res exists_ringGerm_eq)

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U V : X.left.Opens}
  {x : X.left}

/-- A bidifferential operator as a section of the bimodule. -/
abbrev bimoduleSection (Φ : Bidifferential X U) : (bidifferentialBimodule X).carrier.obj (op U) :=
  (toBidifferentialSheaf X).app (op U) Φ

variable (X) in
/-- The stalk of the sheaf of pairs of operators, acting on the stalk of the bimodule. -/
abbrev biStalk (x : X.left) : RingCat.{u} :=
  ringStalk (biOperatorSheaf X).obj ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)

variable (X) in
/-- Pairs of operators as sections of the sheaf of rings. -/
@[reducible]
def biOperatorSection (V : X.left.Opens) :
    BiOperators X V →+* (biOperatorSheaf X).obj.obj (op V) :=
  ((toBiOperatorSheaf X).app (op V)).hom

/-- The germ of a pair of operators in the stalk of the sheaf of rings. -/
abbrev biGerm (x : X.left) (V : X.left.Opens) (hx : x ∈ V) :
    BiOperators X V →+* biStalk X x :=
  (ringGerm (biOperatorSheaf X).obj x V hx).comp (biOperatorSection X V)

/-- The germ of multiplication in the stalk of the bimodule. -/
abbrev mulGerm (x : X.left) (U : X.left.Opens) (hx : x ∈ U) :
    (bidifferentialBimodule X).RightStalk x :=
  (bidifferentialBimodule X).rightGerm U x hx (bimoduleSection (bidifferentialMul X U))

/-- Germs of pairs commute with restriction. -/
theorem biGerm_res (h : V ≤ U) (hx : x ∈ V) (E : BiOperators X U) :
    biGerm x V hx (restrictBiOperators X h E) = biGerm x U (h hx) E :=
  (congrArg (ringGerm (biOperatorSheaf X).obj x V hx)
    (ConcreteCategory.congr_hom ((toBiOperatorSheaf X).naturality (homOfLE h).op) E)).trans
      (ringGerm_res h hx _)

/-- Germs of operators commute with restriction. -/
theorem rightGerm_bimoduleSection_res (h : V ≤ U) (hx : x ∈ V) (Φ : Bidifferential X U) :
    (bidifferentialBimodule X).rightGerm V x hx (bimoduleSection (restrictBidifferential h Φ)) =
      (bidifferentialBimodule X).rightGerm U x (h hx) (bimoduleSection Φ) :=
  (congrArg ((bidifferentialBimodule X).rightGerm V x hx)
    (ConcreteCategory.congr_hom ((toBidifferentialSheaf X).naturality (homOfLE h).op) Φ)).trans
      ((bidifferentialBimodule X).rightGerm_res (homOfLE h) hx _)

/-- Pairs act on germs of operators by composition before. -/
theorem op_biGerm_smul (hx : x ∈ V) (E : BiOperators X V) (Φ : Bidifferential X V) :
    MulOpposite.op (biGerm x V hx E) •
        (bidifferentialBimodule X).rightGerm V x hx (bimoduleSection Φ) =
      (bidifferentialBimodule X).rightGerm V x hx
        (bimoduleSection (bidifferentialPrecomp V E Φ)) := by
  refine ((bidifferentialBimodule X).op_ringGerm_smul (x := x) hx _ (le_refl V) hx _).trans
    (congrArg _ ?_)
  refine Eq.trans ?_ (((PresheafOfModules.toSheafify (R := biOperatorOppositeSheaf X)
    (toBiOperatorOppositeSheaf X) (M₀ := bidifferentialRightObj X)
      (toBidifferentialSheafRight X)).app (op V)).hom.map_smul
        (show (biOperatorPresheaf X ⋙ RingCat.oppositeRing).obj (op V) from
          MulOpposite.op E) Φ).symm
  refine congrArg (fun e : (biOperatorOppositeSheaf X).obj.obj (op V) =>
    e • (show (bidifferentialRightModule X).val.obj (op V) from bimoduleSection Φ))
      (MulOpposite.unop_injective ?_)
  exact ConcreteCategory.congr_hom ((biOperatorSheaf X).obj.map_id (op V)) _

/-- A pair on a smaller open acting on multiplication. -/
theorem op_biGerm_smul_mulGerm (h : V ≤ U) (hx : x ∈ V) (E : BiOperators X V) :
    MulOpposite.op (biGerm x V hx E) • mulGerm x U (h hx) =
      (bidifferentialBimodule X).rightGerm V x hx (bimoduleSection (mulPrecomp V E)) := by
  change _ • (bidifferentialBimodule X).rightGerm U x (h hx) _ = _
  rw [← rightGerm_bimoduleSection_res h hx (bidifferentialMul X U)]
  exact op_biGerm_smul hx E _

/-- **`f ⊗ 1 - 1 ⊗ f` annihilates multiplication.** -/
theorem op_smul_mulGerm_mulOn_sub (hx : x ∈ U) (f : Γ(X.left, U)) :
    MulOpposite.op (biGerm x U hx (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f)) •
      mulGerm x U hx = 0 := by
  rw [op_biGerm_smul_mulGerm le_rfl hx, mulPrecomp_mulOn_sub]
  exact (congrArg _ (map_zero ((toBidifferentialSheaf X).app (op U)).hom)).trans (map_zero _)

/-- Operators act on sections of the bimodule by composition after. -/
theorem smul_bimoduleSection (P : differentialOperatorsOn X U) (Φ : Bidifferential X U) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from P) • bimoduleSection Φ =
      bimoduleSection (bidifferentialPostcomp P Φ) :=
  (((PresheafOfModules.toSheafify (R₀ := (differentialOperatorSheaf X).obj)
    (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj)
    (M₀ := bidifferentialLeftObj X) (toBidifferentialSheafLeft X)).app (op U)).hom.map_smul
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) Φ).symm

/-- An operator acts on multiplication as any pair with the same values. -/
theorem rightGerm_smul_eq (hx : x ∈ U) {P : differentialOperatorsOn X U} {E : BiOperators X U}
    (h : bidifferentialPostcomp P (bidifferentialMul X U) = mulPrecomp U E) :
    (bidifferentialBimodule X).rightGerm U x hx
        ((show (differentialOperatorSheaf X).obj.obj (op U) from P) •
          bimoduleSection (bidifferentialMul X U)) =
      MulOpposite.op (biGerm x U hx E) • mulGerm x U hx := by
  rw [op_biGerm_smul_mulGerm le_rfl hx, ← h, smul_bimoduleSection]

/-- **A function acts from the left as `f ⊗ 1` from the right.** -/
theorem rightGerm_mulOn_smul (hx : x ∈ U) (f : Γ(X.left, U)) :
    (bidifferentialBimodule X).rightGerm U x hx
        ((show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U f) •
          bimoduleSection (bidifferentialMul X U)) =
      MulOpposite.op (biGerm x U hx (mulOn X U f ⊗ₜ[k] 1)) • mulGerm x U hx := by
  refine rightGerm_smul_eq hx (Bidifferential.ext fun W a b => ?_)
  rw [mulPrecomp_tmul_apply]
  exact (mul_assoc (restrictSections X W.2 f) a b).symm

/-- `f ⊗ 1 - 1 ⊗ f` restricts to the same pair of the restriction of `f`. -/
theorem restrictBiOperators_mulOn_sub (h : V ≤ U) (f : Γ(X.left, U)) :
    restrictBiOperators X h (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f) =
      mulOn X V (restrictSections X h f) ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X V (restrictSections X h f) := by
  have h₁ : restrictOperators X h 1 = 1 := rfl
  exact (map_sub (restrictBiOperators X h) _ _).trans (congrArg₂ (· - ·)
    ((restrictBiOperators_tmul X h _ 1).trans
      (congrArg₂ (· ⊗ₜ[k] ·) (restrictOperators_mulOn h f) h₁))
    ((restrictBiOperators_tmul X h 1 _).trans
      (congrArg₂ (· ⊗ₜ[k] ·) h₁ (restrictOperators_mulOn h f))))

/-- On a smaller open the `f ⊗ 1 - 1 ⊗ f` of a quotient of restrictions are combinations of the
restricted ones. -/
theorem mulOn_sub_mul_mem (h : V ≤ U) {f d : Γ(X.left, U)} {a v : Γ(X.left, V)}
    (hf : restrictSections X h f = a * restrictSections X h d)
    (hv : restrictSections X h d * v = 1) (z : BiOperators X V) :
    (mulOn X V a ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X V a) * z ∈ ⨆ f : Γ(X.left, U),
      (AddMonoidHom.mulLeft
        (restrictBiOperators X h (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f))).range :=
  RingHom.sub_mul_mem_iSup
    ((Algebra.TensorProduct.includeLeftRingHom (R := k)).comp (mulOn X V))
    ((Algebra.TensorProduct.includeRight (R := k) (A := differentialOperatorsOn X V)
      (B := differentialOperatorsOn X V)).toRingHom.comp (mulOn X V))
    (fun b b' => tmul_one_mul_one_tmul X (mulOn X V b) (mulOn X V b')) (restrictSections X h)
    _ (fun b => (restrictBiOperators_mulOn_sub h b).symm) hf hv z

/-- The subgroup of the stalk given by the combinations from the left of the `f ⊗ 1 - 1 ⊗ f`, `f`
running over the functions on `U`. -/
abbrev diagonalGerms (x : X.left) (U : X.left.Opens) (hx : x ∈ U) : AddSubgroup (biStalk X x) :=
  ⨆ f : Γ(X.left, U), (AddMonoidHom.mulLeft
    (biGerm x U hx (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f))).range

/-- Near `x` every germ comes from a pair of operators on a smaller open. -/
theorem exists_biGerm_eq (hx : x ∈ U) (r : biStalk X x) :
    ∃ (V : X.left.Opens) (_ : V ≤ U) (hxV : x ∈ V) (E : BiOperators X V),
      biGerm x V hxV E = r := by
  obtain ⟨U', hx', s, rfl⟩ := exists_ringGerm_eq (R := (biOperatorSheaf X).obj) (y := x) r
  obtain ⟨W, i, ⟨E, hE⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left)
    (toBiOperatorSheaf X) s x hx'
  exact ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, restrictBiOperators X inf_le_left E,
    (biGerm_res inf_le_left ⟨hxW, hx⟩ E).trans ((congrArg
      (ringGerm (biOperatorSheaf X).obj x W hxW) hE).trans (ringGerm_res i.le hxW s))⟩

/-- An operator with zero germ vanishes near the point. -/
theorem exists_restrict_eq_zero (hx : x ∈ V) (Φ : Bidifferential X V)
    (h : (bidifferentialBimodule X).rightGerm V x hx (bimoduleSection Φ) = 0) :
    ∃ (W : X.left.Opens) (hW : W ≤ V), x ∈ W ∧ restrictBidifferential hW Φ = 0 := by
  obtain ⟨W₁, hxW₁, i₁, j₁, e₁⟩ := TopCat.Presheaf.germ_eq
    (bidifferentialBimodule X).carrier.presheaf x hx hx (bimoduleSection Φ) 0
    (h.trans (map_zero ((bidifferentialBimodule X).rightGerm V x hx)).symm)
  have e₂ : (toBidifferentialSheaf X).app (op W₁) (restrictBidifferential i₁.le Φ) =
      (toBidifferentialSheaf X).app (op W₁) 0 :=
    (ConcreteCategory.congr_hom ((toBidifferentialSheaf X).naturality i₁.op) Φ).trans
      (e₁.trans ((map_zero _).trans (map_zero _).symm))
  obtain ⟨W₂, i₂, hW₂, hxW₂⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left) (bidifferentialPresheaf X))
    (X := op W₁) (show (bidifferentialPresheaf X).obj (op W₁) from
      restrictBidifferential i₁.le Φ) 0 e₂ x hxW₁
  exact ⟨W₂, i₂.le.trans i₁.le, hxW₂, hW₂.trans (map_zero _)⟩

end Ring

section Field

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  {x : X.left} (hx : x ∈ U)

/-- **A coordinate derivation acts from the left as `∂ ⊗ 1 + 1 ⊗ ∂` from the right.** -/
theorem rightGerm_op_smul (i : Fin n) :
    (bidifferentialBimodule X).rightGerm U x hx
        ((show (differentialOperatorSheaf X).obj.obj (op U) from
            (differentialFrameOn X hU c).op i) • bimoduleSection (bidifferentialMul X U)) =
      MulOpposite.op (biGerm x U hx ((differentialFrameOn X hU c).op i ⊗ₜ[k] 1 +
        1 ⊗ₜ[k] (differentialFrameOn X hU c).op i)) • mulGerm x U hx := by
  refine rightGerm_smul_eq hx (bidifferential_ext hU fun a b => ?_)
  rw [map_add]
  change ((differentialFrameOn X hU c).op i).1 ⟨U, le_rfl⟩ (a * b) =
    (mulPrecomp U ((differentialFrameOn X hU c).op i ⊗ₜ[k] 1)).1 ⟨U, le_rfl⟩ a b +
      (mulPrecomp U (1 ⊗ₜ[k] (differentialFrameOn X hU c).op i)).1 ⟨U, le_rfl⟩ a b
  rw [mulPrecomp_tmul_apply, mulPrecomp_tmul_apply, differentialFrameOn_op_apply,
    differentialFrameOn_op_apply, differentialFrameOn_op_apply]
  change c.deriv i (a * b) = c.deriv i a * b + a * c.deriv i b
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

include hU c in
/-- **Multiplication generates the stalk from the right.** -/
theorem exists_eq_smul_mulGerm (t : (bidifferentialBimodule X).RightStalk x) :
    ∃ r : biStalk X x, t = MulOpposite.op r • mulGerm x U hx := by
  obtain ⟨U', hx', s, rfl⟩ := (bidifferentialBimodule X).exists_rightGerm_eq t
  obtain ⟨W, i, ⟨Φ, hΦ⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left)
    (toBidifferentialSheafLeft X) s x hx'
  obtain ⟨g, hgW, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := W ⊓ U) ⟨x, ⟨hxW, hx⟩⟩ hx
  obtain ⟨E, hE⟩ := mulPrecomp_surjective (hU.basicOpen g) (basicOpenCoordinates X hU g c)
    (restrictBidifferential (hgW.trans inf_le_left) Φ)
  refine ⟨biGerm x _ hxg E, ?_⟩
  rw [op_biGerm_smul_mulGerm (X.left.basicOpen_le g) hxg, hE]
  refine Eq.trans ?_ (rightGerm_bimoduleSection_res (hgW.trans inf_le_left) hxg Φ).symm
  refine Eq.trans ?_ (congrArg ((bidifferentialBimodule X).rightGerm W x hxW) hΦ).symm
  exact ((bidifferentialBimodule X).rightGerm_res i hxW s).symm

omit [CharZero k] in
include hU in
/-- On a basic open the combinations of the `f ⊗ 1 - 1 ⊗ f` are those of the functions on `U`. -/
theorem diagonalIdeal_basicOpen_le (g : Γ(X.left, U)) :
    diagonalIdeal X (X.left.basicOpen g) ≤ ⨆ f : Γ(X.left, U),
      (AddMonoidHom.mulLeft (restrictBiOperators X (X.left.basicOpen_le g)
        (mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f))).range := by
  refine iSup_le fun a => ?_
  rintro _ ⟨z, rfl⟩
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  obtain ⟨⟨f, d⟩, hf⟩ := IsLocalization.surj (Submonoid.powers g) a
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1
    (IsLocalization.map_units Γ(X.left, X.left.basicOpen g) d)
  exact mulOn_sub_mul_mem (X.left.basicOpen_le g) (f := f) (d := d.1) (v := v) hf.symm hv z

omit [CharZero k] in
include hU in
/-- The germs of these combinations are combinations of the germs from `U`. -/
theorem biGerm_mem_diagonalGerms (g : Γ(X.left, U)) (hxg : x ∈ X.left.basicOpen g)
    {E : BiOperators X (X.left.basicOpen g)} (hE : E ∈ diagonalIdeal X (X.left.basicOpen g)) :
    biGerm x _ hxg E ∈ diagonalGerms x U hx := by
  have h := diagonalIdeal_basicOpen_le hU g hE
  clear hE
  induction h using AddSubgroup.iSup_induction' with
  | hp f E hE =>
    obtain ⟨z, rfl⟩ := hE
    refine AddSubgroup.mem_iSup_of_mem f ⟨biGerm x _ hxg z, ?_⟩
    exact (congrArg (· * biGerm x _ hxg z) (biGerm_res (X.left.basicOpen_le g) hxg _).symm).trans
      (map_mul (biGerm x _ hxg) _ z).symm
  | h1 => exact (biGerm x _ hxg).map_zero.symm ▸ zero_mem _
  | hadd E E' _ _ h h' => exact ((biGerm x _ hxg).map_add E E').symm ▸ add_mem h h'

include hU c in
/-- **What annihilates multiplication is a combination of the `f ⊗ 1 - 1 ⊗ f`.** -/
theorem mem_of_smul_mulGerm_eq_zero (r : biStalk X x)
    (h : MulOpposite.op r • mulGerm x U hx = 0) : r ∈ diagonalGerms x U hx := by
  obtain ⟨V, hVU, hxV, E, rfl⟩ := exists_biGerm_eq hx r
  rw [op_biGerm_smul_mulGerm hVU hxV] at h
  obtain ⟨W, hWV, hxW, hzero⟩ := exists_restrict_eq_zero hxV _ h
  obtain ⟨g, hgW, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
  rw [← biGerm_res (hgW.trans hWV) hxg E]
  refine biGerm_mem_diagonalGerms hU hx g hxg
    ((mulPrecomp_eq_zero_iff (hU.basicOpen g) (basicOpenCoordinates X hU g c)).1 ?_)
  rw [← restrictBidifferential_mulPrecomp]
  exact (congrArg (restrictBidifferential hgW) hzero).trans (map_zero _)

end Field

end ClassicalLanglands

end
