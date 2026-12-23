/-
Tests for the circle pseudomonoid of a bicategory of bordisms.
-/
import Canon.Bordism.CircleCells
import Canon.Bordism.CircleCells.PlanarModels.Sanity
import Canon.Lemmas.Bicategory.BalancedReverse
import Canon.Lemmas.Bordism.CircleBalance
import Canon.Lemmas.BordismPresentation.Model.CircleCellsUnique
import Canon.Lemmas.FurtherTheory.CircleCellsInput
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.BordismCells

/-!
# Tests for the circle pseudomonoid of a bicategory of bordisms

* A strict homomorphism carries a balanced pseudomonoid to exactly one
  (`existsUnique_carriesPseudomonoid`), and this decides whether it is the circle
  (`isCirclePseudomonoid_iff_of_carries`); along the identity of the oriented bordism bicategory
  the notion is that of the circle pseudomonoid (`isCirclePseudomonoid_identity_iff`).
* The object of the circle lies over the circle, its multiplication over the pair of pants and its
  unit over the disc; its braiding exchanges the legs and its twist is not the identity
  (`obj_carrier_eq`, `hom_mul_equiv_pants`, `braid_spec`, `twist_spec`).
* The circle exists (`exists_circlePseudomonoid`), over all pairs of pants and discs
  (`exists_circlePseudomonoid_of_equiv`), and is unique up to conjugation
  (`circlePseudomonoid_conjugate`).
* The mirror image of the circle and the empty manifold are no circles (`not_circle_reverse`,
  `not_circle_of_unit`).
-/

noncomputable section

namespace BordismB

namespace CircleCellsSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open Set
open Surface.AnnulusTwist (profile profile_of_le profile_of_ge contDiff_profile)

/-! ### The circle pseudomonoid -/

section Pseudomonoid

open CategoryTheory Bicategory

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (cells : MonoidalCells 1 M obj @hom @hom₂) {P : BalancedPseudomonoid M}

/-- A balanced pseudomonoid is given by its object, its two 1-cells and its five 2-cells. -/
theorem ext_of_heq {N : SymMonBicat.{1, 1, 1}} {P Q : BalancedPseudomonoid N}
    (hA : P.carrier = Q.carrier) (hm : HEq P.mul Q.mul) (hu : HEq P.one Q.one)
    (hα : HEq P.assoc.hom Q.assoc.hom)
    (hl : HEq (P.leftUnit : _ ≅ N.monoidal.tensorUnit.lApp P.carrier).hom
      (Q.leftUnit : _ ≅ N.monoidal.tensorUnit.lApp Q.carrier).hom)
    (hr : HEq P.rightUnit.hom Q.rightUnit.hom) (hβ : HEq P.braid.hom Q.braid.hom)
    (hθ : HEq P.twist.hom Q.twist.hom) : P = Q := by
  obtain ⟨⟨A, m, u, α, l, r, _, _⟩, β, θ, _, _, _, _⟩ := P
  obtain ⟨⟨A', m', u', α', l', r', _, _⟩, β', θ', _, _, _, _⟩ := Q
  obtain rfl : A = A' := hA
  obtain rfl : m = m' := eq_of_heq hm
  obtain rfl : u = u' := eq_of_heq hu
  obtain rfl : α = α' := Iso.ext (eq_of_heq hα)
  obtain rfl : l = l' := Iso.ext (eq_of_heq hl)
  obtain rfl : r = r' := Iso.ext (eq_of_heq hr)
  obtain rfl : β = β' := Iso.ext (eq_of_heq hβ)
  obtain rfl : θ = θ' := Iso.ext (eq_of_heq hθ)
  rfl

/-- A strict homomorphism carries a balanced pseudomonoid to at most one. -/
theorem carriesPseudomonoid_unique {C C' : BalancedPseudomonoid (BordismBicat 1)}
    (h : cells.CarriesPseudomonoid P C) (h' : cells.CarriesPseudomonoid P C') : C = C' :=
  let ⟨hA, hm, hu, hα, hl, hr, hβ, hθ⟩ := h
  let ⟨kA, km, ku, kα, kl, kr, kβ, kθ⟩ := h'
  ext_of_heq (hA.symm.trans kA) (hm.symm.trans km) (hu.symm.trans ku) (hα.symm.trans kα)
    (hl.symm.trans kl) (hr.symm.trans kr) (hβ.symm.trans kβ) (hθ.symm.trans kθ)

/-- **A strict homomorphism carries each balanced pseudomonoid to exactly one.** -/
theorem existsUnique_carriesPseudomonoid (P : BalancedPseudomonoid M) :
    ∃! C, cells.CarriesPseudomonoid P C :=
  let ⟨C, h⟩ := cells.exists_carriesPseudomonoid P
  ⟨C, h, fun _ h' => carriesPseudomonoid_unique cells h' h⟩

/-- **The image decides**: a balanced pseudomonoid which is carried to `C` is the circle exactly if
`C` is the circle pseudomonoid of the oriented bordism bicategory. -/
theorem isCirclePseudomonoid_iff_of_carries {C : BalancedPseudomonoid (BordismBicat 1)}
    (h : cells.CarriesPseudomonoid P C) :
    cells.IsCirclePseudomonoid P ↔ FurtherNotions.IsCirclePseudomonoid C :=
  ⟨fun ⟨_, hC, h'⟩ => carriesPseudomonoid_unique cells h' h ▸ hC, fun hC => ⟨C, hC, h⟩⟩

/-- The twist of the circle pseudomonoid is not the identity 2-cell. -/
theorem twist_ne_id (h : cells.IsCirclePseudomonoid P) : P.twist.hom ≠ 𝟙 (𝟙 P.carrier) := by
  intro heq
  obtain ⟨-, ι, κ, -, -, σ, δ, -, -, -, -, -, -, ht⟩ :=
    cells.isCirclePseudomonoid_iff_isCircleCells.1 h
  rw [heq, cells.hom₂_id] at ht
  exact not_isDehnTwist_id _ ht

/-- The object of the circle pseudomonoid lies over the circle. -/
theorem obj_carrier_eq (h : cells.IsCirclePseudomonoid P) : obj P.carrier = circle :=
  (cells.isCirclePseudomonoid_iff_isCircleCells.1 h).1

/-- The multiplication of the circle pseudomonoid is a bordism from two circles. -/
theorem obj_tensorObj_eq (h : cells.IsCirclePseudomonoid P) :
    obj (M.monoidal.tensorObj P.carrier P.carrier) = circle.sum circle := by
  rw [cells.obj_tensor, obj_carrier_eq cells h]

/-- The surfaces of the multiplication and of the unit of the circle pseudomonoid are a bordism
equivalent to the pair of pants and a bordism equivalent to the disc. -/
theorem hom_mul_equiv_pants (h : cells.IsCirclePseudomonoid P) :
    (∃ W : BordismB (circle.sum circle) circle, HEq (hom P.mul) W ∧ W.Equiv pants) ∧
      ∃ D : BordismB (ClosedOrientedManifold.empty 1) circle,
        HEq (hom P.one) D ∧ D.Equiv disc := by
  obtain ⟨-, ι, κ, ⟨-, -, W, ι₀, hW, hW', -⟩, ⟨-, -, D, κ₀, hD, hD', -⟩, -⟩ :=
    cells.isCirclePseudomonoid_iff_isCircleCells.1 h
  exact ⟨⟨W, hW', IsStandardPants.equiv_pants hW⟩, D, hD', IsStandardDisc.equiv_disc hD⟩

/-- The 2-cell `β` is the class of the mapping cylinder of a map which is the inclusion near the
waist of the model `ι` and exchanges by translations by `1 / 2` the circles of radius `1 / 8`
about `-1 / 4` and `1 / 4`, where the collars of the legs end. -/
def ExchangesLegs {A : M.carrier} {m : M.monoidal.tensorObj A A ⟶ A} (ι : (hom m).carrier → ℂ)
    (β : m ⟶ M.symmetric.braiding.bApp A A ≫ m) : Prop :=
  ∃ ψ, (hom₂ β).IsMappingCylinder ψ ∧
    (∀ p, 1 / 2 ≤ ‖ι p‖ → ψ p = cells.inr _ m p) ∧
    (∀ p q, ‖ι p + 1 / 4‖ = 1 / 8 → ι q = ι p + 1 / 2 → ψ p = cells.inr _ m q) ∧
    ∀ p q, ‖ι p - 1 / 4‖ = 1 / 8 → ι q = ι p - 1 / 2 → ψ p = cells.inr _ m q

/-- The braiding of the circle pseudomonoid exchanges the two legs of a standard model of the
pair of pants by translations and fixes the waist. -/
theorem braid_spec (h : cells.IsCirclePseudomonoid P) :
    ∃ ι, IsPantsModel (hom P.mul) ι ∧ ExchangesLegs cells ι P.braid.hom := by
  obtain ⟨-, ι, κ, hι, -, σ, δ, -, -, -, -, -, ⟨f, c, ψ, -, hψ, b, hb, hoff, -⟩, -⟩ :=
    cells.isCirclePseudomonoid_iff_isCircleCells.1 h
  have hε : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  refine ⟨ι, hι, ψ, hψ, fun p hp => hoff p p ?_ ?_ (halfTwist_apply_of_le hb hp).symm,
    fun p q hp hq => hoff p q hp.ge ?_ ?_, fun p q hp hq => hoff p q ?_ hp.ge ?_⟩
  · have := norm_sub_norm_le (ι p) (-(1 / 4 : ℂ))
    rw [norm_neg, h4, sub_neg_eq_add] at this
    linarith
  · have := norm_sub_norm_le (ι p) (1 / 4 : ℂ)
    rw [h4] at this
    linarith
  · have := norm_sub_norm_le (1 / 2 : ℂ) (ι p + 1 / 4)
    rw [h2, hp, ← norm_neg] at this
    have e : -((1 / 2 : ℂ) - (ι p + 1 / 4)) = ι p - 1 / 4 := by ring
    rw [e] at this
    linarith
  · have h1 := halfTwist_apply_left hε hb (z := ι p + 1 / 4) hp.le
    have e : (-1 / 4 : ℂ) + (ι p + 1 / 4) = ι p := by ring
    rw [e] at h1
    rw [h1, hq]
    ring
  · have := norm_sub_norm_le (1 / 2 : ℂ) (-(ι p - 1 / 4))
    rw [h2, norm_neg, hp] at this
    have e : (1 / 2 : ℂ) - -(ι p - 1 / 4) = ι p + 1 / 4 := by ring
    rw [e] at this
    linarith
  · have h1 := halfTwist_apply_right hε hb (z := ι p - 1 / 4) hp.le
    have e : (1 / 4 : ℂ) + (ι p - 1 / 4) = ι p := by ring
    rw [e] at h1
    rw [h1, hq]
    ring

/-- **The mirror image of the circle is not the circle**: the reverse of the circle pseudomonoid,
with the same object, product, unit, associator and unitors, the reverse braiding and the inverse
twist, is a balanced pseudomonoid and not the circle. -/
theorem not_circle_reverse (h : cells.IsCirclePseudomonoid P) :
    ¬ cells.IsCirclePseudomonoid P.reverse := by
  intro h'
  obtain ⟨-, ι, κ, -, -, σ, δ, -, -, -, -, -, -, ht⟩ :=
    cells.isCirclePseudomonoid_iff_isCircleCells.1 h
  obtain ⟨-, ι', κ', -, -, σ', δ', -, -, -, -, -, -, ht'⟩ :=
    cells.isCirclePseudomonoid_iff_isCircleCells.1 h'
  have e : hom₂ P.twist.hom = hom₂ P.twist.inv := ht.unique ht'
  refine IsDehnTwist.vcomp_self_ne_id ht ?_
  nth_rewrite 2 [e]
  rw [← cells.hom₂_comp, P.twist.hom_inv_id, cells.hom₂_id]

/-- The twist of the circle pseudomonoid is the class of the mapping cylinder of a
diffeomorphism of the cylinder over the circle which is not the identity. -/
theorem twist_spec (h : cells.IsCirclePseudomonoid P) :
    ∃ ψ : (hom (𝟙 P.carrier)).carrier → (hom (𝟙 P.carrier)).carrier,
      (hom₂ P.twist.hom).IsMappingCylinder ψ ∧ ψ ≠ id := by
  obtain ⟨-, ι, κ, -, -, σ, δ, -, -, -, -, -, -, ψ, hψ, ht⟩ :=
    cells.isCirclePseudomonoid_iff_isCircleCells.1 h
  exact ⟨ψ, hψ, IsDehnTwist.ne_id ht⟩

end Pseudomonoid

/-! ### The cells of the circle exist -/

section Existence

open CategoryTheory Bicategory

/-- Every product over the circle, read through the identity, has a Dehn twist class. -/
theorem exists_isDehnTwist_of_isProduct {A : ClosedOrientedManifold 1} (hA : A = circle)
    {C : BordismB A A} (hC : ∃ c, IsProduct C id c) :
    ∃ a : TwoBordism.Class C C, a.IsDehnTwist := by
  subst hA
  obtain ⟨c, hC⟩ := hC
  let e : (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ C.carrier :=
    (cylinderDiffeomorph circle).trans c
  have he : (cylinder circle).orientation.Preserves C.orientation e :=
    (preserves_cylinderDiffeomorph circle).diffeomorph_trans hC.1
  have hi : ∀ p, C.inCollar p = e ((cylinder circle).inCollar p) := fun p =>
    hC.2.1 p.1 p.2 (cylinderInCollar circle.carrier p).1 (cylinderInCollar_fst p)
  have ho : ∀ p, C.outCollar p = e ((cylinder circle).outCollar p) := fun p =>
    hC.2.2 p.1 p.2 (cylinderOutCollar circle.carrier p).1 (cylinderOutCollar_fst p)
  let ψ : C.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ C.carrier := e.symm.trans (dehnTwist.trans e)
  have hψ : C.orientation.Preserves C.orientation ψ :=
    (Manifold.Orientation.Preserves.diffeomorph_symm he).diffeomorph_trans
      (preserves_dehnTwist.diffeomorph_trans he)
  have hval : ∀ x, ψ (e x) = e (dehnTwist x) := fun x =>
    congrArg (fun z => e (dehnTwist z)) (e.symm_apply_apply x)
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      ψ (C.inCollar p) = C.inCollar p := by
    refine ⟨1, one_pos, fun p hp => ?_⟩
    rw [hi, hval, dehnTwist_of_le]
    change ((cylinderInCollar circle.carrier p).1 : ℝ) ≤ 1 / 3
    rw [cylinderInCollar_fst]
    exact collarProfile_le (Manifold.halfLineCoord_nonneg p.1) hp
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      ψ (C.outCollar p) = C.outCollar p := by
    refine ⟨1, one_pos, fun p hp => ?_⟩
    rw [ho, hval, dehnTwist_of_ge]
    change 2 / 3 ≤ ((cylinderOutCollar circle.carrier p).1 : ℝ)
    rw [cylinderOutCollar_fst]
    have := collarProfile_le (Manifold.halfLineCoord_nonneg p.1) hp
    linarith
  refine ⟨_, ψ, ⟨ψ, hψ, hin, hout, fun _ => rfl, rfl⟩,
    fun a (w : Circle) => Circle.exp a * w, id, c, profile, ⟨rfl, HEq.rfl⟩, hC, contDiff_profile,
    ?_, ?_, fun u x => ?_⟩
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    exact profile_of_le (le_of_lt ht)
  · filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    exact profile_of_ge (le_of_lt ht)
  · have h := hval ((cylinderDiffeomorph circle).symm (u, x))
    simp only [e, dehnTwist, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.apply_symm_apply] at h
    exact h

/-- **The Dehn twist is one class**: whatever profiles two positive Dehn twists of a cylinder
have, the classes of their mapping cylinders are equal. -/
theorem isDehnTwist_unique {M : ClosedOrientedManifold 1} {S : BordismB M M}
    {a b : TwoBordism.Class S S} (ha : a.IsDehnTwist) (hb : b.IsDehnTwist) : a = b :=
  ha.unique hb

/-- The 1-cells from `A ⊗ A` to `A`. -/
abbrev MulCell (A : (BordismBicat 1).carrier) : Type 1 :=
  (BordismBicat 1).monoidal.tensorObj A A ⟶ A

/-- The 1-cells from the unit object to `A`. -/
abbrev UnitCell (A : (BordismBicat 1).carrier) : Type 1 :=
  (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A

/-- The 2-cells from `(m ⊗ 1) ≫ m` to `a ≫ (1 ⊗ m) ≫ m`, where `a` is the associator of `A`. -/
abbrev AssocCell {A : (BordismBicat 1).carrier} (m : MulCell A) : Type 1 :=
  (BordismBicat 1).monoidal.tensorHom m (𝟙 A) ≫ m ⟶
    (BordismBicat 1).monoidal.assocApp A A A ≫ (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m

/-- The 2-cells from `(u ⊗ 1) ≫ m` to the left unit equivalence of `A`. -/
abbrev LeftUnitCell {A : (BordismBicat 1).carrier} (m : MulCell A) (u : UnitCell A) : Type 1 :=
  (BordismBicat 1).monoidal.tensorHom u (𝟙 A) ≫ m ⟶ (BordismBicat 1).monoidal.tensorUnit.lApp A

/-- The 2-cells from `(1 ⊗ u) ≫ m` to the right unit equivalence of `A`. -/
abbrev RightUnitCell {A : (BordismBicat 1).carrier} (m : MulCell A) (u : UnitCell A) : Type 1 :=
  (BordismBicat 1).monoidal.tensorHom (𝟙 A) u ≫ m ⟶ (BordismBicat 1).monoidal.tensorUnit.rApp A

/-- The five 2-cells of a balanced pseudomonoid with multiplication `m` and unit `u`, not asked to
be invertible and without the equations. -/
structure TwoCells {A : (BordismBicat 1).carrier} (m : MulCell A) (u : UnitCell A) where
  assoc : AssocCell m
  leftUnit : LeftUnitCell m u
  rightUnit : RightUnitCell m u
  braid : m ⟶ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m
  twist : 𝟙 A ⟶ 𝟙 A

/-- The 2-cells `D` are cells of the circle for the models `ι` and `κ`
(`BordismB.MonoidalCells.IsCircleCells`). -/
def TwoCells.AreCircle {A : (BordismBicat 1).carrier} {m : MulCell A} {u : UnitCell A}
    (D : TwoCells m u) (ι : m.carrier → ℂ) (κ : u.carrier → ℂ) : Prop :=
  (BordismBicat.monoidalCells 1).IsCircleCells m ι κ D.assoc D.leftUnit D.rightUnit D.braid D.twist

/-- **The twist is fixed by the condition**: in the bordism bicategory any two families of cells
of the circle, for any models and any other cells, have the same twist. -/
theorem circleCells_twist_unique {A : (BordismBicat 1).carrier} {m m' : MulCell A}
    {u u' : UnitCell A} {ι : m.carrier → ℂ} {ι' : m'.carrier → ℂ} {κ : u.carrier → ℂ}
    {κ' : u'.carrier → ℂ} {D : TwoCells m u} {D' : TwoCells m' u'} (h : D.AreCircle ι κ)
    (h' : D'.AreCircle ι' κ') : D.twist = D'.twist := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hθ⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hθ'⟩ := h'
  exact hθ.unique hθ'

open BordismPresentation.Model in
/-- **The associator and the unitors are fixed by the condition**: for given models of the pair of
pants and of the disc of the circle, only one class commutes with the reflections in each of the
three cases. -/
theorem circleCells_assoc_unitors_unique {m : MulCell circleObj} {u : UnitCell circleObj}
    {ι : m.carrier → ℂ} {κ : u.carrier → ℂ} {D D' : TwoCells m u} (h : D.AreCircle ι κ)
    (h' : D'.AreCircle ι κ) :
    D.assoc = D'.assoc ∧ D.leftUnit = D'.leftUnit ∧ D.rightUnit = D'.rightUnit := by
  obtain ⟨⟨-, -, W, ι₀, hW, hWW, hιι⟩, ⟨-, -, E, κ₀, hD, hDD, hκκ⟩, σ, δ, hσ, hδ, hα, hl, hr, -⟩ :=
    h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  obtain ⟨-, -, σ', δ', hσ', hδ', hα', hl', hr', -⟩ := h'
  obtain rfl : σ' = σ := funext fun p => hW.1.1 ((hσ' p).trans (hσ p).symm)
  obtain rfl : δ' = δ := funext fun p => hD.1.1 ((hδ' p).trans (hδ p).symm)
  obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels hW
  obtain ⟨P, F, -, hF, hP⟩ := exists_regroupDiffeo hM
  exact ⟨(assocClass_eq_regroup hW hσ' hM hF hP hα).trans
      (assocClass_eq_regroup hW hσ' hM hF hP hα').symm,
    leftUnitorClass_unique hW hD hσ' hδ' hl hl', rightUnitorClass_unique hW hD hσ' hδ' hr hr'⟩

open BordismPresentation.Model in
/-- **The braiding is fixed by the condition**: for a given model of the pair of pants any two
families of cells of the circle have the same braiding, so a clockwise exchange of the legs
leaves no twist free in the collars of the legs. -/
theorem circleCells_braid_unique {m : MulCell circleObj} {u u' : UnitCell circleObj}
    {ι : m.carrier → ℂ} {κ : u.carrier → ℂ} {κ' : u'.carrier → ℂ} {D : TwoCells m u}
    {D' : TwoCells m u'} (h : D.AreCircle ι κ) (h' : D'.AreCircle ι κ') : D.braid = D'.braid := by
  obtain ⟨⟨-, -, W, ι₀, hW, hWW, hιι⟩, -, σ, δ, -, -, -, -, -, hβ, -⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨-, -, σ', δ', -, -, -, -, -, hβ', -⟩ := h'
  exact isCircleBraiding_unique hW hβ hβ'

open BordismPresentation BordismPresentation.Model BordismPresentation.Motion in
open Oriented Oriented.CobBicat in
/-- The 2-cell `α` is *induced by the isotopy of regrouping*: in models of the two trees of pairs
of pants its class is the mapping cylinder of the end of an isotopy of the plane which moves the
three legs along the real axis and fixes the points outside the disc of radius `1 / 2`. -/
def IsRegrouping {m : MulCell circleObj} (ι : m.carrier → ℂ) (α : AssocCell m) : Prop :=
  ∃ (ιC : _) (ιL : _) (ιR : _) (P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
      (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))))
    (F : ℂ → ℂ), IsTreeModels m ι ιC ιL ιR ∧ IsMotion (1 / 96) (1 / 2) regroupPath F ∧
      (∀ x, ιR (P x) = F (ιL x)) ∧
      α = (mapCyl (Y := CobBicat.of circle) P).hom ≫ (inUnit (Tight.sumAssoc (CobBicat.of circle)
        (CobBicat.of circle) (CobBicat.of circle)) (rightTree m)).inv

open BordismPresentation.Model in
/-- **The associator is induced by the isotopy of regrouping**, for every model of the pair of
pants. -/
theorem circleCells_assoc_isotopy {m : MulCell circleObj} {u : UnitCell circleObj}
    {ι : m.carrier → ℂ} {κ : u.carrier → ℂ} {D : TwoCells m u} (h : D.AreCircle ι κ) :
    IsRegrouping ι D.assoc := by
  obtain ⟨⟨-, -, W, ι₀, hW, hWW, hιι⟩, -, σ, δ, hσ, -, hα, -⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels hW
  obtain ⟨P, F, hmot, hF, hP⟩ := exists_regroupDiffeo hM
  exact ⟨ιC, ιL, ιR, P, F, hM, hmot, hP, assocClass_eq_regroup hW hσ hM hF hP hα⟩

/-- The choice of the models does not matter for existence: in the bordism bicategory every
pair of pants and disc with standard models on the circle have an associator, two unitors, a
braiding and a twist which make them cells of the circle. -/
theorem exists_circleCells_of_models {A : (BordismBicat 1).carrier}
    (hA : Oriented.CobBicat.as A = circle) {m : MulCell A} {ι : m.carrier → ℂ}
    (hm : IsPantsModel m ι) {u : UnitCell A} {κ : u.carrier → ℂ} (hu : IsDiscModel u κ) :
    ∃ D : TwoCells m u, D.AreCircle ι κ := by
  obtain ⟨a, ha⟩ := exists_isDehnTwist_of_isProduct hA ((BordismBicat.monoidalCells 1).hom_id A)
  obtain ⟨α, l, r, β, h⟩ := BordismBicat.exists_isCircleCells hm hu (θ := a) ha
  exact ⟨⟨α, l, r, β, _⟩, h⟩

/-- **The circle is a real example**: in the bordism bicategory the circle, with the bordism
`planarPants` as multiplication and the bordism `planarDisc` as unit, has cells of the circle. -/
theorem exists_circleCells :
    ∃ (A : (BordismBicat 1).carrier) (m : MulCell A) (u : UnitCell A) (ι : m.carrier → ℂ)
      (κ : u.carrier → ℂ),
      Oriented.CobBicat.as A = circle ∧ HEq m planarPants ∧ HEq u planarDisc ∧
        ∃ D : TwoCells m u, D.AreCircle ι κ := by
  obtain ⟨ι, hι⟩ : ∃ ι, IsPantsModel planarPants ι := ⟨_, isPantsModel_planarPants⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, IsDiscModel planarDisc κ := ⟨_, isDiscModel_planarDisc⟩
  exact ⟨circle, planarPants, planarDisc, ι, κ, rfl, HEq.rfl, HEq.rfl,
    exists_circleCells_of_models (A := circle) rfl hι hκ⟩

/-- **Twisted cells are not cells of the circle**: in the bordism bicategory there are cells `D` of
the circle and further 2-cells `T` between the same surfaces whose associator, left unitor and right
unitor belong to no cells of the circle for the same models, whatever the other cells. -/
theorem exists_twisted_circleCells :
    ∃ (A : (BordismBicat 1).carrier) (m : MulCell A) (u : UnitCell A) (ι : m.carrier → ℂ)
      (κ : u.carrier → ℂ) (D T : TwoCells m u), D.AreCircle ι κ ∧
        ∀ E : TwoCells m u, E.AreCircle ι κ → E.assoc ≠ T.assoc ∧ E.leftUnit ≠ T.leftUnit ∧
          E.rightUnit ≠ T.rightUnit := by
  obtain ⟨A, m, u, ι, κ, -, -, -, D, h⟩ := exists_circleCells
  obtain ⟨t, tl, tr, -, -, -, ht⟩ := BordismBicat.exists_twist_isCircleCells h.1 h.2.1
  have key := ht D.assoc D.leftUnit D.rightUnit D.braid D.twist h
  refine ⟨A, m, u, ι, κ, D, ⟨D.assoc ≫ t, D.leftUnit ≫ tl, D.rightUnit ≫ tr, D.braid, D.twist⟩, h,
    fun ⟨α, l, r, β, θ⟩ hE => ⟨?_, ?_, ?_⟩⟩
  · rintro (rfl : α = _)
    exact (key D.assoc l r β θ).1 hE
  · rintro (rfl : l = _)
    exact (key α D.leftUnit r β θ).2.1 hE
  · rintro (rfl : r = _)
    exact (key α l D.rightUnit β θ).2.2 hE

/-- **Two models of one pair of pants differ by exactly one map**: it is the map of an
isomorphism of the bordism which fixes the collars of the legs, and it carries the reflection of
the first model to that of the second. -/
theorem existsUnique_change_of_models {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {ι ι' : W.carrier → ℂ} (h : IsPantsModel W ι) (h' : IsPantsModel W ι') :
    ∃! g : W.carrier → W.carrier, (∀ p, ι' (g p) = ι p) ∧
      (∃ φ : CollarDiffeo W W, ∀ p, φ p = g p) ∧ (∀ q, g (W.inCollar q) = W.inCollar q) ∧
      ∀ σ σ' : W.carrier → W.carrier, (∀ p, ι (σ p) = conj (ι p)) →
        (∀ p, ι' (σ' p) = conj (ι' p)) → ∀ p, g (σ p) = σ' (g p) := by
  obtain ⟨φ, hφ, hc⟩ := h.exists_change h'
  have hinj : Function.Injective ι' := by
    obtain ⟨rfl, rfl, W₀, ι₀, hst, hWW, hιι⟩ := h'
    obtain rfl := eq_of_heq hWW
    obtain rfl := eq_of_heq hιι
    exact hst.1.1
  refine ⟨φ, ⟨hφ, ⟨φ, fun _ => rfl⟩, hc, fun σ σ' hσ hσ' p => hinj ?_⟩,
    fun g hg => funext fun p => hinj ((hg.1 p).trans (hφ p).symm)⟩
  rw [hφ, hσ, hσ', hφ]

/-- **The choice of the models is harmless**: cells of the circle for one pair of models give cells
of the circle for any other pair of models of the same pair of pants and disc, whose braiding is
conjugate by an invertible 2-cell of the multiplication and whose twist is the same. -/
theorem exists_circleCells_conj {A : (BordismBicat 1).carrier} {m : MulCell A} {u : UnitCell A}
    {ι ι' : m.carrier → ℂ} {κ κ' : u.carrier → ℂ} {D : TwoCells m u} (h : D.AreCircle ι κ)
    (hι' : IsPantsModel m ι') (hκ' : IsDiscModel u κ') :
    ∃ (e : m ≅ m) (D' : TwoCells m u), D'.AreCircle ι' κ' ∧
      D'.braid = e.inv ≫ D.braid ≫ ((BordismBicat 1).symmetric.braiding.bApp A A ◁ e.hom) ∧
      D'.twist = D.twist := by
  obtain ⟨e, d, he⟩ := BordismBicat.exists_isCircleCells_conj h hι' hκ'
  exact ⟨e, ⟨_, _, _, _, _⟩, he, rfl, rfl⟩

/-! ### Circle pseudomonoids in the bordism bicategory -/

/-- The object, the two 1-cells and the five invertible 2-cells of a balanced pseudomonoid,
without its equations. -/
structure Generators (M : SymMonBicat.{1, 1, 1}) where
  carrier : M.carrier
  mul : M.monoidal.tensorObj carrier carrier ⟶ carrier
  one : M.monoidal.tensorUnit.unit ⟶ carrier
  assoc : M.monoidal.tensorHom mul (𝟙 carrier) ≫ mul ≅
    M.monoidal.assocApp carrier carrier carrier ≫ M.monoidal.tensorHom (𝟙 carrier) mul ≫ mul
  leftUnit : M.monoidal.tensorHom one (𝟙 carrier) ≫ mul ≅ M.monoidal.tensorUnit.lApp carrier
  rightUnit : M.monoidal.tensorHom (𝟙 carrier) one ≫ mul ≅ M.monoidal.tensorUnit.rApp carrier
  braid : mul ≅ M.symmetric.braiding.bApp carrier carrier ≫ mul
  twist : 𝟙 carrier ≅ 𝟙 carrier

/-- The generators of a balanced pseudomonoid. -/
def generators {M : SymMonBicat.{1, 1, 1}} (P : BalancedPseudomonoid M) : Generators M :=
  ⟨P.carrier, P.mul, P.one, P.assoc, P.leftUnit, P.rightUnit, P.braid, P.twist⟩

/-- The generators `D` are cells of the circle: their object is the circle and, for models of the
multiplication and of the unit, their five 2-cells are the classes of the circle. -/
def AreCircleGenerators (D : Generators (BordismBicat 1)) : Prop :=
  Oriented.CobBicat.as D.carrier = circle ∧ ∃ ι κ,
    (BordismBicat.monoidalCells 1).IsCircleCells D.mul ι κ D.assoc.hom D.leftUnit.hom
      D.rightUnit.hom D.braid.hom D.twist.hom

/-- **The oriented bordism bicategory**: along its identity the circle pseudomonoids are those of
`FurtherNotions.IsCirclePseudomonoid`. -/
theorem isCirclePseudomonoid_identity_iff {P : BalancedPseudomonoid (BordismBicat 1)} :
    (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ↔ FurtherNotions.IsCirclePseudomonoid P :=
  FurtherNotions.isCirclePseudomonoid_iff.symm

/-- **The circle pseudomonoids through reflections**: they are the balanced pseudomonoids on the
circle whose associator and unitors commute with the reflections of the surfaces. -/
theorem isCirclePseudomonoid_iff_areCircleGenerators {P : BalancedPseudomonoid (BordismBicat 1)} :
    (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ↔ AreCircleGenerators (generators P) :=
  BordismBicat.isCirclePseudomonoid_iff_isCircleCells

/-- In a bordism bicategory a 2-cell whose class is that of a mapping cylinder is invertible. -/
theorem exists_iso_of_isMappingCylinder {a b : (BordismBicat 1).carrier}
    {f g : a ⟶ b} {η : f ⟶ g} (h : ∃ ψ, (η).IsMappingCylinder ψ) :
    ∃ e : f ≅ g, e.hom = η := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨P, -, hP⟩ := hψ.exists_eq_ofDiffeo
  exact ⟨Oriented.CobBicat.mapCyl P, hP.symm⟩

/-- The twist of a circle pseudomonoid does not depend on the multiplication, on the unit or on
the models: two circle pseudomonoids on one object have the same twist. -/
theorem circle_twist_unique {P P' : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (h' : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P')
    (e : P.carrier = P'.carrier) : HEq P.twist.hom P'.twist.hom := by
  obtain ⟨-, ι, κ, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 h
  obtain ⟨-, ι', κ', hc'⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 h'
  clear h h'
  obtain ⟨⟨A, m, u, α, l, r, pe, tr⟩, β, θ, hx, hx', hb, ht⟩ := P
  obtain ⟨⟨A', m', u', α', l', r', pe', tr'⟩, β', θ', gx, gx', gb, gt⟩ := P'
  obtain rfl : A = A' := e
  exact heq_of_eq (circleCells_twist_unique (D := ⟨α.hom, l.hom, r.hom, β.hom, θ.hom⟩)
    (D' := ⟨α'.hom, l'.hom, r'.hom, β'.hom, θ'.hom⟩) hc hc')

/-- **The sense of the twist matters**: a balanced pseudomonoid whose twist is the inverse of
the twist of a circle pseudomonoid is not a circle. -/
theorem not_circle_twist_inv {P P' : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) (e : P.carrier = P'.carrier)
    (ht : HEq P'.twist.hom P.twist.inv) :
    ¬ (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P' := by
  intro h'
  have h₁ : P.twist.hom = P.twist.inv :=
    eq_of_heq ((circle_twist_unique h h' e).trans ht)
  obtain ⟨-, ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ :=
    isCirclePseudomonoid_iff_areCircleGenerators.1 h
  refine IsDehnTwist.vcomp_self_ne_id hθ ?_
  have h₂ : P.twist.hom ≫ P.twist.hom = 𝟙 (𝟙 P.carrier) := by
    nth_rewrite 2 [h₁]
    exact P.twist.hom_inv_id
  exact h₂

/-- The object of a circle pseudomonoid is not the unit object: the empty manifold carries no
circle pseudomonoid. -/
theorem not_circle_of_unit {P : BalancedPseudomonoid (BordismBicat 1)}
    (e : P.carrier = (BordismBicat 1).monoidal.tensorUnit.unit) :
    ¬ (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P := by
  intro h
  have h' : ClosedOrientedManifold.empty 1 = circle :=
    (BordismBicat.monoidalCells 1).obj_unit.symm.trans
      ((congrArg Oriented.CobBicat.as e.symm).trans (obj_carrier_eq _ h))
  have : IsEmpty circle.carrier := h' ▸ (inferInstance : IsEmpty
    (ClosedOrientedManifold.empty 1).carrier)
  exact this.false (1 : Circle)

/-- The 2-cell `α` is the associator of cells of the circle for the models `ι` and `κ`, with
some unitors, braiding and twist. -/
def IsAssociatorFor {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A} (ι : m.carrier → ℂ)
    (κ : u.carrier → ℂ)
    (α : (BordismBicat 1).monoidal.tensorHom m (𝟙 A) ≫ m ⟶
      (BordismBicat 1).monoidal.assocApp A A A ≫
        (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m) : Prop :=
  ∃ l r β θ, (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β θ

/-- The 2-cell `l` is the left unitor of cells of the circle for the models `ι` and `κ`. -/
def IsLeftUnitorFor {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A} (ι : m.carrier → ℂ)
    (κ : u.carrier → ℂ)
    (l : (BordismBicat 1).monoidal.tensorHom u (𝟙 A) ≫ m ⟶
      (BordismBicat 1).monoidal.tensorUnit.lApp A) : Prop :=
  ∃ α r β θ, (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β θ

/-- The 2-cell `r` is the right unitor of cells of the circle for the models `ι` and `κ`. -/
def IsRightUnitorFor {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A} (ι : m.carrier → ℂ)
    (κ : u.carrier → ℂ)
    (r : (BordismBicat 1).monoidal.tensorHom (𝟙 A) u ≫ m ⟶
      (BordismBicat 1).monoidal.tensorUnit.rApp A) : Prop :=
  ∃ α l β θ, (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β θ

/-- The 2-cell `η` has the property `R` and after some invertible 2-cell it has not. -/
def ExcludesATwist {C : Type*} [Category C] {X Y : C} (R : (X ⟶ Y) → Prop) (η : X ⟶ Y) : Prop :=
  R η ∧ ∃ t : Y ⟶ Y, IsIso t ∧ ¬ R (η ≫ t)

/-- A 2-cell of a bordism bicategory whose class is that of a mapping cylinder is invertible. -/
theorem isIso_of_isMappingCylinder {a b : (BordismBicat 1).carrier}
    {f g : a ⟶ b} {η : f ⟶ g} (h : ∃ ψ, (η).IsMappingCylinder ψ) : IsIso η := by
  obtain ⟨e, rfl⟩ := exists_iso_of_isMappingCylinder h
  infer_instance

/-- **The associator of a circle pseudomonoid is not arbitrary**: for its models it stops being
one after some invertible 2-cell, whatever the other cells. -/
theorem circle_assoc_excludes_twist
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) :
    ∃ ι κ, ExcludesATwist (IsAssociatorFor (u := P.one) ι κ) P.assoc.hom := by
  obtain ⟨-, ι, κ, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 h
  obtain ⟨t, tl, tr, ht, -, -, hno⟩ := BordismBicat.exists_twist_isCircleCells hc.1 hc.2.1
  refine ⟨ι, κ, ⟨_, _, _, _, hc⟩, t, isIso_of_isMappingCylinder ht, ?_⟩
  rintro ⟨l, r, β, θ, h'⟩
  exact (hno _ _ _ _ _ hc P.assoc.hom l r β θ).1 h'

/-- **The left unitor of a circle pseudomonoid is not arbitrary**: for its models it stops being
one after some invertible 2-cell, whatever the other cells. -/
theorem circle_leftUnit_excludes_twist
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) :
    ∃ ι κ, ExcludesATwist (IsLeftUnitorFor (m := P.mul) ι κ) P.leftUnit.hom := by
  obtain ⟨-, ι, κ, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 h
  obtain ⟨t, tl, tr, -, htl, -, hno⟩ := BordismBicat.exists_twist_isCircleCells hc.1 hc.2.1
  refine ⟨ι, κ, ⟨_, _, _, _, hc⟩, tl, isIso_of_isMappingCylinder htl, ?_⟩
  rintro ⟨α, r, β, θ, h'⟩
  exact (hno _ _ _ _ _ hc α P.leftUnit.hom r β θ).2.1 h'

/-- **The right unitor of a circle pseudomonoid is not arbitrary**: for its models it stops being
one after some invertible 2-cell, whatever the other cells. -/
theorem circle_rightUnit_excludes_twist
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) :
    ∃ ι κ, ExcludesATwist (IsRightUnitorFor (m := P.mul) ι κ) P.rightUnit.hom := by
  obtain ⟨-, ι, κ, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 h
  obtain ⟨t, tl, tr, -, -, htr, hno⟩ := BordismBicat.exists_twist_isCircleCells hc.1 hc.2.1
  refine ⟨ι, κ, ⟨_, _, _, _, hc⟩, tr, isIso_of_isMappingCylinder htr, ?_⟩
  rintro ⟨α, l, β, θ, h'⟩
  exact (hno _ _ _ _ _ hc α l P.rightUnit.hom β θ).2.2 h'

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans in
/-- The conjugates of the five 2-cells of `P` by the automorphism `e` of its multiplication and
`d` of its unit are cells of the circle for the models `ι'` and `κ'`. -/
def ConjugateCells (P : BalancedPseudomonoid (BordismBicat 1))
    (ι' : P.mul.carrier → ℂ) (κ' : P.one.carrier → ℂ) (e : P.mul ≅ P.mul)
    (d : P.one ≅ P.one) : Prop :=
  (BordismBicat.monoidalCells 1).IsCircleCells P.mul ι' κ'
    ((((BordismBicat 1).monoidal.tensor.map₂
          (e.inv ×ₘ 𝟙 (𝟙 P.carrier) : (P.mul ×ₘ 𝟙 P.carrier) ⟶ (P.mul ×ₘ 𝟙 P.carrier)) ▷ P.mul) ≫
        ((BordismBicat 1).monoidal.tensorHom P.mul (𝟙 P.carrier) ◁ e.inv)) ≫ P.assoc.hom ≫
      (BordismBicat 1).monoidal.assocApp P.carrier P.carrier P.carrier ◁
        (((BordismBicat 1).monoidal.tensor.map₂
            (𝟙 (𝟙 P.carrier) ×ₘ e.hom : (𝟙 P.carrier ×ₘ P.mul) ⟶ (𝟙 P.carrier ×ₘ P.mul)) ▷
              P.mul) ≫
          ((BordismBicat 1).monoidal.tensorHom (𝟙 P.carrier) P.mul ◁ e.hom)))
    ((((BordismBicat 1).monoidal.tensor.map₂
          (d.inv ×ₘ 𝟙 (𝟙 P.carrier) : (P.one ×ₘ 𝟙 P.carrier) ⟶ (P.one ×ₘ 𝟙 P.carrier)) ▷ P.mul) ≫
        ((BordismBicat 1).monoidal.tensorHom P.one (𝟙 P.carrier) ◁ e.inv)) ≫ P.leftUnit.hom)
    ((((BordismBicat 1).monoidal.tensor.map₂
          (𝟙 (𝟙 P.carrier) ×ₘ d.inv : (𝟙 P.carrier ×ₘ P.one) ⟶ (𝟙 P.carrier ×ₘ P.one)) ▷ P.mul) ≫
        ((BordismBicat 1).monoidal.tensorHom (𝟙 P.carrier) P.one ◁ e.inv)) ≫ P.rightUnit.hom)
    (e.inv ≫ P.braid.hom ≫
      ((BordismBicat 1).symmetric.braiding.bApp P.carrier P.carrier ◁ e.hom))
    P.twist.hom

/-- **The choice of the models is harmless**: read through any other models of its pair of pants
and disc, a circle pseudomonoid is conjugate to cells of the circle by invertible 2-cells of
these two 1-cells. -/
theorem circle_change_of_models {P : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) {ι' : P.mul.carrier → ℂ}
    {κ' : P.one.carrier → ℂ} (hι' : IsPantsModel P.mul ι')
    (hκ' : IsDiscModel P.one κ') : ∃ e d, ConjugateCells P ι' κ' e d :=
  let ⟨_, _, _, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 h
  BordismBicat.exists_isCircleCells_conj hc hι' hκ'

/-- A standard model takes every value in the region of the standard pair of pants. -/
theorem exists_eq_of_model {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}
    (h : IsPantsModel W ι) {w : ℂ}
    (hw : ‖w‖ ≤ 1 ∧ 1 / 12 ≤ ‖w + 1 / 4‖ ∧ 1 / 12 ≤ ‖w - 1 / 4‖) : ∃ p, ι p = w := by
  obtain ⟨rfl, rfl, W₀, ι₀, hst, hWW, hιι⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  exact hst.2.1.ge hw

/-- The 2-cell `β` is the class of the mapping cylinder of a map which is, outside the legs of
the model `ι`, a half twist of sense `-1` and no half twist of sense `1`. -/
def IsClockwise {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A} (ι : m.carrier → ℂ)
    (β : m ⟶ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m) : Prop :=
  ∃ ψ, (β).IsMappingCylinder ψ ∧
    (∃ b, IsPlanarHalfTwist (-1) b ∧
      IsPlanarMapOffLegs ι b ψ ((BordismBicat.monoidalCells 1).inr _ m)) ∧
    ∀ b, IsPlanarHalfTwist 1 b → ¬ IsPlanarMapOffLegs ι b ψ ((BordismBicat.monoidalCells 1).inr _ m)

/-- **The sense of the braiding**: in a model of the multiplication of a circle pseudomonoid the
braiding is clockwise outside the legs, and not counterclockwise. -/
theorem circle_braid_sense {P : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) :
    ∃ ι, IsPantsModel P.mul ι ∧ IsClockwise ι P.braid.hom := by
  obtain ⟨-, ι, κ, hι, -, σ, δ, -, -, -, -, -, ⟨f, c, ψ, -, hψ, b, hb, hoff, -⟩, -⟩ :=
    isCirclePseudomonoid_iff_areCircleGenerators.1 h
  refine ⟨ι, hι, ψ, hψ, ⟨b, hb, hoff⟩, fun b' hb' hoff' => ?_⟩
  suffices (1 : ℝ) = -1 by norm_num at this
  refine halfTwist_sense_unique (Or.inl rfl) (Or.inr rfl) hb' hb fun z h1 h2 => ?_
  by_cases hz : 1 / 2 ≤ ‖z‖
  · rw [halfTwist_apply_of_le hb' hz, halfTwist_apply_of_le hb hz]
  -- a point of the open disc of radius `1 / 2` off the two legs and its images are in the model
  have mem : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) → ∀ {h : ℂ → ℂ}, IsPlanarHalfTwist ε h →
      ‖h z‖ ≤ 1 ∧ 1 / 12 ≤ ‖h z + 1 / 4‖ ∧ 1 / 12 ≤ ‖h z - 1 / 4‖ := by
    intro ε hε h hh
    have inj := (halfTwist_bijective hh).injective
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have := inj (halfTwist_apply_of_le hh (z := h z) (by linarith))
      rw [this] at hlt
      linarith
    · by_contra hlt
      push Not at hlt
      have hv : ‖h z + 1 / 4‖ ≤ 1 / 8 := by linarith
      have e : h (1 / 4 + (h z + 1 / 4)) = h z := by
        rw [halfTwist_apply_right hε hh hv]
        ring
      have := congrArg (fun w => ‖w - 1 / 4‖) (inj e)
      simp only [add_sub_cancel_left] at this
      linarith
    · by_contra hlt
      push Not at hlt
      have hv : ‖h z - 1 / 4‖ ≤ 1 / 8 := by linarith
      have e : h (-1 / 4 + (h z - 1 / 4)) = h z := by
        rw [halfTwist_apply_left hε hh hv]
        ring
      have := congrArg (fun w => ‖w + 1 / 4‖) (inj e)
      rw [show -1 / 4 + (h z - 1 / 4) + 1 / 4 = h z - 1 / 4 by ring] at this
      linarith
  have surj : ∀ w : ℂ, (‖w‖ ≤ 1 ∧ 1 / 12 ≤ ‖w + 1 / 4‖ ∧ 1 / 12 ≤ ‖w - 1 / 4‖) →
      ∃ p, ι p = w := fun w hw => exists_eq_of_model hι hw
  obtain ⟨p, rfl⟩ := surj z ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨q, hq⟩ := surj _ (mem (Or.inl rfl) hb')
  obtain ⟨q', hq'⟩ := surj _ (mem (Or.inr rfl) hb)
  have := (((BordismBicat.monoidalCells 1).isGluing _ P.mul).injective_right
    ((hoff' p q h1 h2 hq).symm.trans (hoff p q' h1 h2 hq')))
  rw [← hq, ← hq', this]

/-! ### The balance of the braiding and the twist -/

/-- The balance equation for the generators `D`. -/
def AreBalanced (D : Generators (BordismBicat 1)) : Prop :=
  BalancedPseudomonoid.BalanceLaw (BordismBicat 1).symmetric.syllepsis D.mul D.braid D.twist

/-- **The circle is a real example, and its senses fit**: in the bordism bicategory there are
generators over `planarPants` and `planarDisc` which are cells of the circle, whose braiding and
twist satisfy the balance equation with no hypothesis, and with which every balanced
pseudomonoid is a circle. -/
theorem exists_circle_generators :
    ∃ D : Generators (BordismBicat 1), AreCircleGenerators D ∧ HEq D.mul planarPants ∧
      HEq D.one planarDisc ∧ AreBalanced D ∧
      ∀ P : BalancedPseudomonoid (BordismBicat 1), generators P = D →
        (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P := by
  obtain ⟨κ, hκ⟩ : ∃ κ, IsDiscModel planarDisc κ := ⟨_, isDiscModel_planarDisc⟩
  have hs : IsStandardPants planarPants planarPantsVal :=
    (isPantsModel_iff _ _).1 isPantsModel_planarPants
  obtain ⟨β, θ, hβ, hθ, hbal⟩ := hs.exists_balanced
  obtain ⟨α, l, r, β₀, hc⟩ := BordismBicat.exists_isCircleCells (A := circle)
    (m := planarPants) isPantsModel_planarPants (u := planarDisc) hκ (θ := θ.hom) hθ
  obtain ⟨-, -, σ, δ, hσ, hδ, hα, hl, hr, -, -⟩ := hc
  obtain ⟨α', rfl⟩ := exists_iso_of_isMappingCylinder
    (let ⟨_, _, ⟨ψ, hψ, _⟩, _⟩ := hα; ⟨ψ, hψ⟩)
  obtain ⟨l', rfl⟩ := exists_iso_of_isMappingCylinder
    (let ⟨_, _, ⟨ψ, hψ, _⟩, _⟩ := hl; ⟨ψ, hψ⟩)
  obtain ⟨r', rfl⟩ := exists_iso_of_isMappingCylinder
    (let ⟨_, _, ⟨ψ, hψ, _⟩, _⟩ := hr; ⟨ψ, hψ⟩)
  let D : Generators (BordismBicat 1) := ⟨circle, planarPants, planarDisc, α', l', r', β, θ⟩
  have hD : AreCircleGenerators D :=
    ⟨rfl, planarPantsVal, κ, isPantsModel_planarPants, hκ, σ, δ, hσ, hδ, hα, hl, hr, hβ, hθ⟩
  have key : ∀ D' : Generators (BordismBicat 1), AreCircleGenerators D' →
      ∀ P : BalancedPseudomonoid (BordismBicat 1), generators P = D' →
        (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P := by
    rintro D' h P rfl
    exact isCirclePseudomonoid_iff_areCircleGenerators.2 h
  exact ⟨D, hD, HEq.rfl, HEq.rfl, hbal, key D hD⟩

/-! ### Which surfaces are circles -/

open BordismPresentation.Model (circleObj)
open FurtherTheory.CircleCellsInput

/-- **The circle pseudomonoid exists**, with all its equations: the predicate is not empty. -/
theorem exists_circlePseudomonoid :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ HEq P.mul planarPants ∧
        HEq P.one planarDisc := by
  obtain ⟨P, hP, -, hm, hu⟩ := exists_isCirclePseudomonoid_of_models (m := planarPants)
    (u := planarDisc) isPantsModel_planarPants isDiscModel_planarDisc
  exact ⟨P, hP, hm, hu⟩

/-- **No modelled pair of pants or disc is left out**: whatever bordisms with standard models are
chosen, they are the multiplication and the unit of a circle pseudomonoid. -/
theorem exists_circlePseudomonoid_of_models
    {m : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj} {ι : m.carrier → ℂ}
    {κ : u.carrier → ℂ} (hm : IsPantsModel m ι) (hu : IsDiscModel u κ) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ HEq P.mul m ∧ HEq P.one u :=
  let ⟨P, hP, _, hmul, hone⟩ := exists_isCirclePseudomonoid_of_models hm hu
  ⟨P, hP, hmul, hone⟩

/-- The 1-cell `W` is taken to `n` by an invertible 2-cell whose class is that of the mapping
cylinder of a diffeomorphism fixing the identifications of the ends. -/
def IsDiffeoIsomorphic {a b : (BordismBicat 1).carrier} (W n : a ⟶ b) : Prop :=
  ∃ e : W ≅ n, ∃ ψ, e.hom.IsMappingCylinder ψ

/-- **The models fix no surface**: every bordism equivalent to the pair of pants, with any collars,
and every bordism equivalent to the disc are diffeomorphically isomorphic to the multiplication
and to the unit of a circle pseudomonoid. -/
theorem exists_circlePseudomonoid_of_equiv
    {W : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {D : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj}
    (hW : BordismB.Equiv (M := circle.sum circle) (N := circle) W pants)
    (hD : BordismB.Equiv (M := ClosedOrientedManifold.empty 1) (N := circle) D disc) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = circleObj ∧
        ∃ m u, HEq P.mul m ∧ HEq P.one u ∧ IsDiffeoIsomorphic W m ∧ IsDiffeoIsomorphic D u := by
  obtain ⟨P, hP, hc, m, u, e, d, hm, hu, he, hd⟩ := exists_isCirclePseudomonoid_of_equiv
    (hW.trans (IsStandardPants.equiv_pants
      ((isPantsModel_iff _ _).1 isPantsModel_planarPants)).symm)
    (hD.trans (IsStandardDisc.equiv_disc (let ⟨_, _, _, _, h, hDD, hκ⟩ := isDiscModel_planarDisc;
      by cases eq_of_heq hDD; cases eq_of_heq hκ; exact h)).symm)
  exact ⟨P, hP, hc, m, u, hm, hu, ⟨e, he⟩, ⟨d, hd⟩⟩

/-- The five 2-cells of the first generators go to those of the second under invertible 2-cells
of the multiplications and of the units; the twists are equal. -/
def AreConjugate
    {m m' : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {u u' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj}
    (α : (BordismBicat 1).monoidal.tensorHom m (𝟙 circleObj) ≫ m ≅
      (BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj ≫
        (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) m ≫ m)
    (l : (BordismBicat 1).monoidal.tensorHom u (𝟙 circleObj) ≫ m ≅
      (BordismBicat 1).monoidal.tensorUnit.lApp circleObj)
    (r : (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) u ≫ m ≅
      (BordismBicat 1).monoidal.tensorUnit.rApp circleObj)
    (β : m ≅ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ≫ m)
    (θ : 𝟙 circleObj ≅ 𝟙 circleObj)
    (α' : (BordismBicat 1).monoidal.tensorHom m' (𝟙 circleObj) ≫ m' ≅
      (BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj ≫
        (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) m' ≫ m')
    (l' : (BordismBicat 1).monoidal.tensorHom u' (𝟙 circleObj) ≫ m' ≅
      (BordismBicat 1).monoidal.tensorUnit.lApp circleObj)
    (r' : (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) u' ≫ m' ≅
      (BordismBicat 1).monoidal.tensorUnit.rApp circleObj)
    (β' : m' ≅ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ≫ m')
    (θ' : 𝟙 circleObj ≅ 𝟙 circleObj) : Prop :=
  let T := (BordismBicat 1).monoidal
  ∃ (e : m ≅ m') (d : u ≅ u'),
    (whiskerRightIso (T.tensorHomIso e (Iso.refl (𝟙 circleObj))) m ≪≫
          whiskerLeftIso (T.tensorHom m' (𝟙 circleObj)) e).hom ≫ α'.hom =
        α.hom ≫ T.assocApp circleObj circleObj circleObj ◁
          (whiskerRightIso (T.tensorHomIso (Iso.refl (𝟙 circleObj)) e) m ≪≫
            whiskerLeftIso (T.tensorHom (𝟙 circleObj) m') e).hom ∧
    (whiskerRightIso (T.tensorHomIso d (Iso.refl (𝟙 circleObj))) m ≪≫
          whiskerLeftIso (T.tensorHom u' (𝟙 circleObj)) e).hom ≫ l'.hom = l.hom ∧
    (whiskerRightIso (T.tensorHomIso (Iso.refl (𝟙 circleObj)) d) m ≪≫
          whiskerLeftIso (T.tensorHom (𝟙 circleObj) u') e).hom ≫ r'.hom = r.hom ∧
    e.hom ≫ β'.hom =
        β.hom ≫ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ◁ e.hom ∧
    θ.hom = θ'.hom

/-- The object of both generators is the circle, and their cells are conjugate. -/
def AreConjugateOnCircle (D D' : Generators (BordismBicat 1)) : Prop :=
  ∃ (m m' : _) (u u' : _) (α : _) (l : _) (r : _) (β : _) (θ : _) (α' : _) (l' : _) (r' : _)
    (β' : _) (θ' : _), D = ⟨circleObj, m, u, α, l, r, β, θ⟩ ∧
      D' = ⟨circleObj, m', u', α', l', r', β', θ'⟩ ∧ AreConjugate α l r β θ α' l' r' β' θ'

/-- **The circle is one object up to isomorphism**: cells of the circle on any two pairs of pants
and discs, with any models, are conjugate.  So the coordinates of the models, their radii and
their collars included, do not reach the class that the predicate names. -/
theorem circleGenerators_conjugate {D D' : Generators (BordismBicat 1)}
    (h : AreCircleGenerators D) (h' : AreCircleGenerators D') : AreConjugateOnCircle D D' := by
  obtain ⟨A, m, u, α, l, r, β, θ⟩ := D
  obtain ⟨A', m', u', α', l', r', β', θ'⟩ := D'
  obtain rfl : A = circleObj := h.1
  obtain rfl : A' = circleObj := h'.1
  obtain ⟨η, ε, ν, μ, hI⟩ := exists_isCircleInput_of_circleCells h.2
  obtain ⟨η', ε', ν', μ', hI'⟩ := exists_isCircleInput_of_circleCells h'.2
  exact ⟨m, m', u, u', α, l, r, β, θ, α', l', r', β', θ', rfl, rfl, hI.exists_conj hI'⟩

/-- The cells of two circle pseudomonoids on the circle are conjugate. -/
theorem circlePseudomonoid_conjugate {P P' : BalancedPseudomonoid (BordismBicat 1)}
    (h : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (h' : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P') :
    AreConjugateOnCircle (generators P) (generators P') :=
  circleGenerators_conjugate (isCirclePseudomonoid_iff_areCircleGenerators.1 h)
    (isCirclePseudomonoid_iff_areCircleGenerators.1 h')

/-! ### The clauses in coordinates -/

/-- **The twist in coordinates**: the twist of a circle pseudomonoid is the class of a Dehn twist,
and the Dehn twists of the cylinder `[0, 1] × S¹` are the maps `(t, w) ↦ (t, e^{2πi g(t)} w)` whose
angle goes from no turn to one full positive turn. -/
theorem circle_twist_coordinates :
    (∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P → P.twist.hom.IsDehnTwist) ∧
    ∀ ψ : (cylinder circle).carrier → (cylinder circle).carrier,
      IsDehnTwist ψ ↔ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ t in 𝓝 0, g t = 0) ∧
        (∀ᶠ t in 𝓝 1, g t = 1) ∧
        ∀ p, cylinderDiffeomorph circle (ψ p) = twistMap g (cylinderDiffeomorph circle p) :=
  ⟨fun _ h => let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
      isCirclePseudomonoid_iff_areCircleGenerators.1 h
    h, isDehnTwist_cylinder_iff⟩

/-- **The braiding turns clockwise**: the braiding of a circle pseudomonoid exchanges the legs of a
model of its pair of pants; in the plane, with the centres of the two discs for legs, the end of the
clockwise isotopy is such an exchange and the end of the counterclockwise one is none. -/
theorem circle_braid_clockwise :
    (∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P → ∃ ι, IsPantsModel P.mul ι ∧
        (BordismBicat.monoidalCells 1).IsCircleBraiding P.mul ι P.braid.hom) ∧
    IsLegExchange id centres not (fun _ => (5 : ℂ)) id
      (fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z)) ∧
    ¬ IsLegExchange id centres not (fun _ => (5 : ℂ)) id
      (fun z => Surface.PlanarHalfTwist.isotopy 1 (1, z)) :=
  ⟨fun _ h => let ⟨_, ι, _, hι, _, _, _, _, _, _, _, _, h, _⟩ :=
      isCirclePseudomonoid_iff_areCircleGenerators.1 h
    ⟨ι, hι, h⟩, isLegExchange_clockwise, not_isLegExchange_counterclockwise _ _ _⟩

/-- Outside the legs of a model of `m` the 2-cell `β` from `m` to `b ≫ m` is a clockwise half twist
of the plane. -/
def IsPlanarBraid {A : (BordismBicat 1).carrier} {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
    (β : m ⟶ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m) : Prop :=
  ∃ ι b ψ, IsPantsModel m ι ∧ β.IsMappingCylinder ψ ∧ IsPlanarHalfTwist (-1) b ∧
    IsPlanarMapOffLegs ι b ψ ((BordismBicat.monoidalCells 1).inr _ m)

/-- **The braiding is a bijection of the plane**: outside the legs of a model the braiding of a
circle pseudomonoid is a half twist, and every half twist is a bijection. -/
theorem circle_braid_bijective :
    (∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P → IsPlanarBraid P.braid.hom) ∧
    ∀ ε b, IsPlanarHalfTwist ε b → Function.Bijective b :=
  ⟨fun _ h => let ⟨_, ι, _, hι, _, _, _, _, _, _, _, _, ⟨_, _, ψ, _, hψ, b, hb, hoff, _⟩, _⟩ :=
      isCirclePseudomonoid_iff_areCircleGenerators.1 h
    ⟨ι, b, ψ, hι, hψ, hb, hoff⟩, fun _ _ => halfTwist_bijective⟩

/-- Mapping cylinders compose. -/
theorem exists_isMappingCylinder_comp {a b : (BordismBicat 1).carrier} {f g h : a ⟶ b} {η : f ⟶ g}
    {ζ : g ⟶ h} (hη : ∃ ψ, η.IsMappingCylinder ψ) (hζ : ∃ ψ, ζ.IsMappingCylinder ψ) :
    ∃ ψ, (η ≫ ζ).IsMappingCylinder ψ := by
  obtain ⟨ψ, hψ⟩ := hη
  obtain ⟨ψ', hψ'⟩ := hζ
  obtain ⟨p, -, rfl⟩ := hψ.exists_eq_ofDiffeo
  obtain ⟨q, -, rfl⟩ := hψ'.exists_eq_ofDiffeo
  exact ⟨_, TwoBordism.Class.vcomp_ofDiffeo p q ▸ TwoBordism.Class.isMappingCylinder_ofDiffeo _⟩

/-- The class of the mapping cylinder of some diffeomorphism has not the property `R`. -/
def ExcludesACylinder {a b : (BordismBicat 1).carrier} {f g : a ⟶ b} (R : (f ⟶ g) → Prop) : Prop :=
  ∃ (α : f ⟶ g) (ψ : f.carrier → g.carrier), α.IsMappingCylinder ψ ∧ ¬ R α

/-- **Not every diffeomorphism gives an associator or a unitor**: there is a circle pseudomonoid
with models for which the mapping cylinders of some diffeomorphisms between the surfaces of its
associator and of its two unitors are no such cells of the circle, whatever the other cells. -/
theorem exists_circle_and_twisted_cells :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ ∃ (ι : P.mul.carrier → ℂ)
        (κ : P.one.carrier → ℂ), IsAssociatorFor ι κ P.assoc.hom ∧
        ExcludesACylinder (IsAssociatorFor ι κ) ∧ ExcludesACylinder (IsLeftUnitorFor ι κ) ∧
        ExcludesACylinder (IsRightUnitorFor ι κ) := by
  obtain ⟨P, hP, -, -⟩ := exists_circlePseudomonoid
  obtain ⟨hA, ι, κ, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 hP
  obtain ⟨-, -, -, -, -, -, ⟨_, _, ⟨ψα, hα, -⟩, -⟩, ⟨_, _, ⟨ψl, hl, -⟩, -⟩,
    ⟨_, _, ⟨ψr, hr, -⟩, -⟩, -, -⟩ := id hc
  obtain ⟨t, tl, tr, ht, htl, htr, hno⟩ := BordismBicat.exists_twist_isCircleCells hc.1 hc.2.1
  obtain ⟨φ, hφ⟩ := exists_isMappingCylinder_comp ⟨ψα, hα⟩ ht
  obtain ⟨φl, hφl⟩ := exists_isMappingCylinder_comp ⟨ψl, hl⟩ htl
  obtain ⟨φr, hφr⟩ := exists_isMappingCylinder_comp ⟨ψr, hr⟩ htr
  refine ⟨P, hP, ι, κ, ⟨_, _, _, _, hc⟩, ⟨_, φ, hφ, ?_⟩, ⟨_, φl, hφl, ?_⟩,
    _, φr, hφr, ?_⟩
  · rintro ⟨l, r, β, θ, h⟩
    exact (hno _ _ _ _ _ hc P.assoc.hom l r β θ).1 h
  · rintro ⟨α, r, β, θ, h⟩
    exact (hno _ _ _ _ _ hc α P.leftUnit.hom r β θ).2.1 h
  · rintro ⟨α, l, β, θ, h⟩
    exact (hno _ _ _ _ _ hc α l P.rightUnit.hom β θ).2.2 h

/-- Exactly one map of the surface of `(m ⊗ 1) ≫ m` is `σ` on both copies of the surface of `m` and
a reflection of the product on the cylinder. -/
def HasOneReflection {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A} (σ : m.carrier → m.carrier) : Prop :=
  ∃! τ, IsPiecewiseMap ((BordismBicat.monoidalCells 1).inl _ m)
    ((BordismBicat.monoidalCells 1).inr _ m)
    (IsPiecewiseMap ((BordismBicat.monoidalCells 1).sumInl m (𝟙 A))
      ((BordismBicat.monoidalCells 1).sumInr m (𝟙 A)) (· = σ) IsFibrewise) (· = σ) τ

/-- **The reflections leave no choice**: there is a circle pseudomonoid whose surface `(m ⊗ 1) ≫ m`,
two pairs of pants and a cylinder, has exactly one reflection which is complex conjugation in a
model of both pairs of pants. -/
theorem exists_circle_existsUnique_reflection :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ ∃ (ι : P.mul.carrier → ℂ)
        (σ : P.mul.carrier → P.mul.carrier), IsPantsModel P.mul ι ∧ (∀ p, ι (σ p) = conj (ι p)) ∧
        HasOneReflection σ := by
  obtain ⟨P, hP, -, -⟩ := exists_circlePseudomonoid
  obtain ⟨hA, ι, κ, hc⟩ := isCirclePseudomonoid_iff_areCircleGenerators.1 hP
  obtain ⟨hι, -, σ, δ, hσ, -, ⟨τ, -, -, hτ, -⟩, -, -, -, -⟩ := hc
  refine ⟨P, hP, ι, σ, hι, hσ, τ, hτ, fun υ hυ => ?_⟩
  obtain ⟨⟨A, m, u, α, l, r, pe, tr⟩, β, θ, hx, hy, hb, ht⟩ := P
  obtain rfl : A = BordismPresentation.Model.circleObj := hA
  exact hυ.eq_associator_source ((BordismBicat.monoidalCells 1).isGluing _ m) hτ

end Existence

end CircleCellsSanity

end BordismB

end