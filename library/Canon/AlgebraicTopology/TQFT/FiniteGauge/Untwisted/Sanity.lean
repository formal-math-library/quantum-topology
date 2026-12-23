import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle
import Canon.Lemmas.Topology.FiberBundle.CircleDoubleBundle
import Mathlib.Topology.Instances.ZMod

open CategoryTheory MeasureTheory PrincipalBundle MulOpposite
open scoped ENNReal InnerProductSpace

noncomputable section

namespace DijkgraafWitten.UntwistedSanity

section L2

variable {C : Type*} [Category C]

/-- The mass of a class is finite (`Aut x` is non-empty). -/
theorem isoClassMass_ne_top (c : Quotient (isIsomorphicSetoid C)) : isoClassMass c ≠ ∞ := by
  have h : ENat.card (Aut c.out) ≠ 0 := (ENat.card_ne_zero_iff_nonempty _).2 ⟨1⟩
  rw [isoClassMass, autMass, ENNReal.inv_ne_top, Ne, ENat.toENNReal_eq_zero]
  exact h

/-- The measure of a single class is its mass `1/#Aut x`. -/
theorem isoClassMeasure_singleton (c : Quotient (isIsomorphicSetoid C)) :
    isoClassMeasure C {c} = isoClassMass c := by
  let : MeasurableSpace (Quotient (isIsomorphicSetoid C)) := ⊤
  have : MeasurableSingletonClass (Quotient (isIsomorphicSetoid C)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact Measure.sum_smul_dirac_singleton

variable (C) in
/-- The indicator `1_{[x]}` of one class, a vector of `L²(C)`. -/
def classIndicator (c : Quotient (isIsomorphicSetoid C)) : IsoClassL2 C :=
  letI : MeasurableSpace (Quotient (isIsomorphicSetoid C)) := ⊤
  indicatorConstLp 2 MeasurableSpace.measurableSet_top
    ((isoClassMeasure_singleton c).trans_ne (isoClassMass_ne_top c)) (1 : ℂ)

/-- Characterisation (FQ (2.7), the measure of `L²(C_Y)`): the indicator of a class `[x]` has
squared norm `µ_[x] = 1/#Aut x`. Catches the counting measure on classes and an `L^p` norm
with `p ≠ 2`.
Catalogue: qt-def-quantum-hilbert-space-of-the-untwisted-finite-gauge-theory. -/
theorem norm_sq_classIndicator (c : Quotient (isIsomorphicSetoid C)) :
    ‖classIndicator C c‖ ^ 2 = (isoClassMass c).toReal := by
  let : MeasurableSpace (Quotient (isIsomorphicSetoid C)) := ⊤
  show ‖(indicatorConstLp 2 _ _ (1 : ℂ) : Lp ℂ 2 (isoClassMeasure C))‖ ^ 2 = _
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, measureReal_def,
    isoClassMeasure_singleton, ENNReal.toReal_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- The mass of a class is the mass of any representative. -/
theorem isoClassMass_mk (x : C) :
    isoClassMass (Quotient.mk (isIsomorphicSetoid C) x) = autMass x := by
  obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid C) x
  simp only [isoClassMass, autMass, ENat.card_congr (Iso.conjAut e).toEquiv]

end L2

section Bundles

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The trivial principal `Γ`-bundle `pt × Γ → pt` over a point. -/
abbrev trivialOverPoint : PrincipalBundle.{0} Γ PUnit :=
  letI : MulAction Γᵐᵒᵖ (PUnit × Γ) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Γᵐᵒᵖ (PUnit × Γ) := ⟨continuous_of_discreteTopology⟩
  { E := PUnit × Γ
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (PUnit × Γ)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- Left translation by `g` on the trivial bundle over a point. -/
def leftMul (g : Γ) : trivialOverPoint Γ ⟶ trivialOverPoint Γ :=
  Hom.mk ⟨fun x : PUnit × Γ => (x.1, g * x.2), continuous_of_discreteTopology⟩ (fun _ => rfl)
    (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)

/-- `Γ ≃ Aut(pt × Γ)` in `BunΓ(pt)`, `g ↦` left translation by `g`. -/
def autEquiv : Γ ≃ ((⟨trivialOverPoint Γ⟩ : Bun Γ PUnit) ⟶ ⟨trivialOverPoint Γ⟩) where
  toFun g := ⟨{ hom := leftMul Γ g, inv := leftMul Γ g⁻¹
                hom_inv_id := Hom.ext (ContinuousMap.ext fun x =>
                  Prod.ext rfl (inv_mul_cancel_left g x.2))
                inv_hom_id := Hom.ext (ContinuousMap.ext fun x =>
                  Prod.ext rfl (mul_inv_cancel_left g x.2)) }⟩
  invFun α := (Hom.toFun α.iso.hom ((PUnit.unit, (1 : Γ)) : PUnit × Γ)).2
  left_inv g := mul_one g
  right_inv α := Core.hom_ext (Hom.ext (ContinuousMap.ext fun x => by
    have h := Hom.map_smul α.iso.hom (op x.2) ((PUnit.unit, (1 : Γ)) : PUnit × Γ)
    have hx : (op x.2 • ((PUnit.unit, (1 : Γ)) : PUnit × Γ) : (trivialOverPoint Γ).E) = x :=
      Prod.ext rfl (one_mul x.2)
    rw [hx] at h
    exact Prod.ext rfl (congrArg Prod.snd h).symm))

variable {Γ}

/-- An equivariant homeomorphism of total spaces over the base is an isomorphism. -/
def isoOfHomeomorph {X : Type} [TopologicalSpace X] {P Q : PrincipalBundle.{0} Γ X}
    (φ : P.E ≃ₜ Q.E) (hproj : ∀ p, Q.proj (φ p) = P.proj p)
    (hsmul : ∀ (g : Γᵐᵒᵖ) p, φ (g • p) = g • φ p) : P ≅ Q where
  hom := Hom.mk ⟨φ, φ.continuous⟩ hproj hsmul
  inv := Hom.mk ⟨φ.symm, φ.symm.continuous⟩
    (fun q => (hproj (φ.symm q)).symm.trans (congrArg Q.proj (φ.apply_symm_apply q)))
    (fun g q => φ.injective (by
      change φ (φ.symm (g • q)) = φ (g • φ.symm q)
      rw [hsmul, φ.apply_symm_apply, φ.apply_symm_apply]))
  hom_inv_id := Hom.ext (ContinuousMap.ext fun p => φ.symm_apply_apply p)
  inv_hom_id := Hom.ext (ContinuousMap.ext fun q => φ.apply_symm_apply q)

/-- Principal bundles over an empty base are all isomorphic. -/
def isoOfIsEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] (P Q : PrincipalBundle.{0} Γ X) :
    P ≅ Q :=
  haveI : IsEmpty P.E := ⟨fun p => isEmptyElim (P.proj p)⟩
  haveI : IsEmpty Q.E := ⟨fun q => isEmptyElim (Q.proj q)⟩
  isoOfHomeomorph (Homeomorph.empty) (fun p => isEmptyElim p) (fun _ p => isEmptyElim p)

/-- Over an empty base there is at most one map between two bundles. -/
instance subsingleton_hom_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] (P Q : Bun Γ X) :
    Subsingleton (P ⟶ Q) :=
  ⟨fun _ _ => Core.hom_ext (Hom.ext (ContinuousMap.ext fun p => isEmptyElim (P.of.proj p)))⟩

variable (Γ) in
/-- The principal bundle over an empty base with total space the base. -/
def ofIsEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] : PrincipalBundle.{0} Γ X :=
  letI : MulAction Γᵐᵒᵖ X :=
    { smul _ p := p
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  haveI : ContinuousSMul Γᵐᵒᵖ X := ⟨continuous_snd⟩
  { E := X
    proj := id
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b => isEmptyElim b }

/-- Over an empty base, `BunΓ` has exactly one isomorphism class. -/
instance uniqueIsoClassesOfIsEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] :
    Unique (Quotient (isIsomorphicSetoid (Bun Γ X))) where
  default := Quotient.mk _ ⟨ofIsEmpty Γ X⟩
  uniq c := Quotient.inductionOn c fun P =>
    Quotient.sound ⟨asIso (⟨isoOfIsEmpty P.of (ofIsEmpty Γ X)⟩ : P ⟶ ⟨ofIsEmpty Γ X⟩)⟩

variable (Γ) in
/-- Every principal `Γ`-bundle over a point is isomorphic to the trivial one. -/
def isoTrivialOverPoint (P : PrincipalBundle.{0} Γ PUnit) : P ≅ trivialOverPoint Γ :=
  let h := P.exists_trivialization PUnit.unit
  have hb : h.choose.baseSet = Set.univ := Set.eq_univ_of_forall fun _ => h.choose_spec.1
  have hs : h.choose.source = Set.univ := by rw [h.choose.source_eq, hb, Set.preimage_univ]
  have ht : h.choose.target = Set.univ := by rw [h.choose.target_eq, hb, Set.univ_prod_univ]
  isoOfHomeomorph (h.choose.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht)
    (fun _ => rfl) (fun g p => Prod.ext rfl (h.choose_spec.2 p (hs ▸ Set.mem_univ p) g.unop))

variable (Γ) in
/-- `Γ ≃ Aut P` for every bundle `P` over a point. -/
def autEquivPoint (P : Bun Γ PUnit.{1}) : Γ ≃ (P ⟶ P) :=
  let e := asIso (⟨isoTrivialOverPoint Γ P.of⟩ : P ⟶ ⟨trivialOverPoint Γ⟩)
  (autEquiv Γ).trans (e.homCongr e).symm

/-- `BunΓ(pt)` has one isomorphism class. -/
instance uniqueIsoClassesPoint : Unique (Quotient (isIsomorphicSetoid (Bun Γ PUnit.{1}))) where
  default := Quotient.mk _ ⟨trivialOverPoint Γ⟩
  uniq c := Quotient.inductionOn c fun P => Quotient.sound
    ⟨asIso (⟨isoTrivialOverPoint Γ P.of⟩ : P ⟶ ⟨trivialOverPoint Γ⟩)⟩

/-- Every class of `BunΓ(pt)` has mass `1/|Γ|`. -/
theorem isoClassMass_point [Fintype Γ] (c : Quotient (isIsomorphicSetoid (Bun Γ PUnit.{1}))) :
    isoClassMass c = (Fintype.card Γ : ℝ≥0∞)⁻¹ := by
  have e : Aut c.out ≃ Γ := (Groupoid.isoEquivHom c.out c.out).trans (autEquivPoint Γ c.out).symm
  rw [isoClassMass, autMass, ENat.card_congr e, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]

/-- `C_pt(Q)` with empty boundary has one class. -/
instance uniqueBunRelPointEmpty (Q : Bun Γ (∅ : Set PUnit.{1})) :
    Unique (Quotient (isIsomorphicSetoid (BunRel Γ (∅ : Set PUnit.{1}) Q))) :=
  let a : BunRel Γ (∅ : Set PUnit.{1}) Q := CostructuredArrow.mk
    (⟨isoOfIsEmpty _ _⟩ : (restrictFunctor (F := Γ) (∅ : Set PUnit.{1})).core.obj
      ⟨trivialOverPoint Γ⟩ ⟶ Q)
  { default := Quotient.mk _ a
    uniq := fun c => Quotient.inductionOn c fun b => Quotient.sound
      ⟨CostructuredArrow.isoMk (asIso (⟨(isoTrivialOverPoint Γ b.left.of).trans
        (isoTrivialOverPoint Γ (trivialOverPoint Γ)).symm⟩ : b.left ⟶ a.left))
        (Subsingleton.elim _ _)⟩ }

/-- `Aut⟨P, θ⟩ ≃ Γ` in `C_pt(Q)` with empty boundary. -/
def autBunRelPointEmptyEquiv (Q : Bun Γ (∅ : Set PUnit.{1}))
    (b : BunRel Γ (∅ : Set PUnit.{1}) Q) : Aut b ≃ Γ :=
  ({ toFun := fun γ => γ.hom.left
     invFun := fun α => CostructuredArrow.isoMk ((Groupoid.isoEquivHom _ _).symm α)
       (Subsingleton.elim _ _)
     left_inv := fun _ => Iso.ext (CostructuredArrow.hom_ext _ _ rfl)
     right_inv := fun _ => rfl } : Aut b ≃ (b.left ⟶ b.left)).trans (autEquivPoint Γ b.left).symm

/-- With boundary all of `X`, `⟨P, θ⟩` has no non-trivial automorphism. -/
theorem subsingleton_aut_bunRel_univ {X : Type} [TopologicalSpace X]
    (Q : Bun Γ (Set.univ : Set X)) (x : BunRel Γ Set.univ Q) : Subsingleton (Aut x) := by
  suffices h : ∀ γ : Aut x, γ = 1 from ⟨fun α β => (h α).trans (h β).symm⟩
  intro γ
  have h : (restrictFunctor (F := Γ) (Set.univ : Set X)).core.map γ.hom.left = 𝟙 _ :=
    (cancel_mono x.hom).1 (by simp)
  refine Iso.ext (CostructuredArrow.hom_ext _ _ (Core.hom_ext (Hom.ext
    (ContinuousMap.ext fun p => ?_))))
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg (fun φ => Hom.toFun φ.iso.hom) h)
    ⟨p, Set.mem_univ _⟩)

end Bundles

/-- The trivial metrized line `ℂ`. -/
def trivialLine : MetrizedLine.{0} where
  carrier := ℂ
  finrank_eq_one := Module.finrank_self ℂ

/-- The constant functor at the trivial line (the line bundle of the untwisted theory). -/
abbrev trivialLineFunctor (C : Type*) [Category C] : C ⥤ MetrizedLine.{0} :=
  (Functor.const C).obj trivialLine

/-- Conjugation fixes `ρ` exactly when it centralizes the image of `ρ`. -/
theorem conj_smul_eq_self_iff {G π : Type*} [Group G] [Monoid π] (m : ConjAct G) (ρ : π →* G) :
    m • ρ = ρ ↔ ConjAct.ofConjAct m ∈ Subgroup.centralizer (Set.range ρ) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨a, rfl⟩
    have h' : ConjAct.ofConjAct m * ρ a * (ConjAct.ofConjAct m)⁻¹ = ρ a := DFunLike.congr_fun h a
    rw [mul_inv_eq_iff_eq_mul] at h'
    exact h'.symm
  · intro h
    ext a
    show ConjAct.ofConjAct m * ρ a * (ConjAct.ofConjAct m)⁻¹ = ρ a
    rw [← h (ρ a) ⟨a, rfl⟩, mul_inv_cancel_right]

/-- In `Hom(ℤ, G)//G`, two representations are isomorphic iff their values at the
generator are conjugate. -/
theorem isIsomorphic_int_iff {G : Type*} [Group G]
    (x y : ActionCategory (ConjAct G) (Multiplicative ℤ →* G)) :
    IsIsomorphic x y ↔
      IsConj (x.back (Multiplicative.ofAdd 1)) (y.back (Multiplicative.ofAdd 1)) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨i⟩
    let m : {m : ConjAct G // m • x.back = y.back} := i.hom
    exact ⟨ConjAct.ofConjAct m.1, DFunLike.congr_fun m.2 (Multiplicative.ofAdd 1)⟩
  · rintro ⟨c, hc⟩
    have h : ConjAct.toConjAct c • x.back = y.back := MonoidHom.ext_mint (by
      show ConjAct.ofConjAct (ConjAct.toConjAct c) * _ *
        (ConjAct.ofConjAct (ConjAct.toConjAct c))⁻¹ = _
      simpa using hc)
    let f : {m : ConjAct G // m • x.back = y.back} := ⟨ConjAct.toConjAct c, h⟩
    exact ⟨(Groupoid.isoEquivHom x y).symm f⟩

/-- In `Hom(π, G)//G`, two representations are isomorphic iff one is a conjugate of the
other. -/
theorem isIsomorphic_iff_exists_smul {G π : Type*} [Group G] [Monoid π]
    (x y : ActionCategory (ConjAct G) (π →* G)) :
    IsIsomorphic x y ↔ ∃ m : ConjAct G, m • x.back = y.back :=
  ⟨fun ⟨i⟩ => ⟨i.hom.1, i.hom.2⟩, fun ⟨m, h⟩ =>
    ⟨(Groupoid.isoEquivHom x y).symm (⟨m, h⟩ : {m : ConjAct G // m • x.back = y.back})⟩⟩

/-- An isomorphism `ψ : π ≃* π'` identifies the classes of `Hom(π, G)//G` with those of
`Hom(π', G)//G`, `[ρ] ↦ [ρ ∘ ψ⁻¹]`. -/
def isoClassesCongrLeft {G π π' : Type*} [Group G] [Monoid π] [Monoid π'] (ψ : π ≃* π') :
    Quotient (isIsomorphicSetoid (ActionCategory (ConjAct G) (π →* G))) ≃
      Quotient (isIsomorphicSetoid (ActionCategory (ConjAct G) (π' →* G))) :=
  Quotient.congr ((ActionCategory.objEquiv _ _).symm.trans
      (ψ.monoidHomCongrLeftEquiv.trans (ActionCategory.objEquiv _ _))) fun x y => by
    change IsIsomorphic x y ↔ IsIsomorphic _ _
    rw [isIsomorphic_iff_exists_smul, isIsomorphic_iff_exists_smul]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · change (m • x.back).comp ψ.symm.toMonoidHom = y.back.comp ψ.symm.toMonoidHom
      rw [h]
    · change (m • x.back).comp ψ.symm.toMonoidHom = y.back.comp ψ.symm.toMonoidHom at h
      ext p
      simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
        Function.comp_apply, MulEquiv.symm_apply_apply] using DFunLike.congr_fun h (ψ p)

/-- `2π` generates the deck group `zmultiples (2π)` of `Circle.exp`. -/
theorem zmultiples_two_pi_eq_top :
    AddSubgroup.zmultiples
      (⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩ : AddSubgroup.zmultiples (2 * Real.pi)) =
        ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 a.2
  exact ⟨k, Subtype.ext hk⟩

/-- `π₁(S¹, 1) ≅ ℤ` in the field convention, sending the generator `ι` to `1`. It is the
library's `Circle.fundamentalGroupEquivZMultiples` (Mathlib's
`IsAddQuotientCoveringMap.fundamentalGroupEquiv` for `Circle.isAddQuotientCoveringMap_exp`),
taken to opposites, followed by `zmultiples (2π) ≅ ℤ`, `2π ↦ 1`. -/
def circleConcatEquivInt : FundamentalGroup.Concat Circle 1 ≃* Multiplicative ℤ :=
  haveI : Infinite (AddSubgroup.zmultiples (2 * Real.pi)) :=
    Infinite.of_injective
      (fun k : ℤ => ⟨k • (2 * Real.pi), AddSubgroup.mem_zmultiples_iff.2 ⟨k, rfl⟩⟩)
      fun _ _ h => smul_left_injective ℤ Real.two_pi_pos.ne' (congrArg Subtype.val h)
  (MulEquiv.op Circle.fundamentalGroupEquivZMultiples).trans <|
    (MulEquiv.opOp _).symm.trans <|
      AddEquiv.toMultiplicative (intEquivOfZMultiplesEqTop _ zmultiples_two_pi_eq_top).symm

/-- `circleConcatEquivInt` sends the generator `ι` of `π₁(S¹, 1)` to `1`. -/
theorem circleConcatEquivInt_generator :
    circleConcatEquivInt Circle.fundamentalGroupGenerator = Multiplicative.ofAdd 1 := by
  simp only [circleConcatEquivInt, Circle.fundamentalGroupGenerator, MulEquiv.trans_apply,
    MulEquiv.op_apply_apply, Function.comp_apply, MulOpposite.unop_op, MulEquiv.apply_symm_apply,
    MulEquiv.opOp_symm_apply, AddEquiv.toMultiplicative_apply_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    AddMonoidHom.coe_coe, intEquivOfZMultiplesEqTop_symm_self]

end DijkgraafWitten.UntwistedSanity

namespace DijkgraafWitten

open UntwistedSanity

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Test (`E(pt) = L²(BΓ)`): in the untwisted `E(pt)` the indicator of the unique class of
bundles has squared norm `1/|Γ|` (one class, `|Γ|` automorphisms). Catches the `L²` of the set of
classes with the counting measure (norm `1`) and weighting by `#Aut` instead of `1/#Aut`.
Catalogue: qt-def-quantum-hilbert-space-of-the-untwisted-finite-gauge-theory. -/
theorem norm_sq_indicator_isoClassL2_bun_point [Fintype Γ] :
    ‖(classIndicator _ default : IsoClassL2 (Bun Γ PUnit.{1}))‖ ^ 2 =
      (Fintype.card Γ : ℝ)⁻¹ := by
  rw [norm_sq_classIndicator, isoClassMass_point, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Degenerate case (`Y = ∅`): `E(∅) = ℂ` with its standard norm: the indicator of the unique
(empty) bundle class has norm `1`. Catches a carrier without the empty bundle (`E(∅) = 0`).
Catalogue: qt-def-quantum-hilbert-space-of-the-untwisted-finite-gauge-theory. -/
theorem norm_sq_indicator_isoClassL2_bun_empty :
    ‖(classIndicator _ default : IsoClassL2 (Bun Γ PEmpty.{1}))‖ ^ 2 = 1 := by
  have : Subsingleton (Aut (default : Quotient (isIsomorphicSetoid (Bun Γ PEmpty.{1}))).out) :=
    ⟨fun a b => Iso.ext (Subsingleton.elim _ _)⟩
  rw [norm_sq_classIndicator, isoClassMass, autMass,
    ENat.card_eq_one_iff_unique.2 ⟨uniqueOfSubsingleton 1⟩]
  simp

/-- Test (FQ §5, `Y = S¹`): for `π = π₁(S¹) = ℤ`, the classes of `Hom(π, Γ)//Γ` are the
conjugacy classes of `Γ`, through `[ρ] ↦ [ρ(1)]`. Catches forgetting the quotient by `Γ`
(trivial action: classes `= Γ`).
Catalogue: qt-con-state-space-of-the-untwisted-finite-gauge-theory. -/
theorem exists_equiv_conjClasses_int (G : Type) [Group G] :
    ∃ e : Quotient (isIsomorphicSetoid (ActionCategory (ConjAct G) (Multiplicative ℤ →* G))) ≃
        ConjClasses G, ∀ ρ : Multiplicative ℤ →* G,
      e (Quotient.mk _ (ActionCategory.objEquiv _ _ ρ)) =
        ConjClasses.mk (ρ (Multiplicative.ofAdd 1)) := by
  refine ⟨Equiv.ofBijective
      (Quotient.lift (fun x => ConjClasses.mk (x.back (Multiplicative.ofAdd 1)))
        fun x y h => ConjClasses.mk_eq_mk_iff_isConj.2 ((isIsomorphic_int_iff x y).1 h)) ⟨?_, ?_⟩,
    fun ρ => rfl⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y h => ?_
    exact Quotient.sound ((isIsomorphic_int_iff x y).2 (ConjClasses.mk_eq_mk_iff_isConj.1 h))
  · intro k
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective k
    refine ⟨Quotient.mk _ (ActionCategory.objEquiv _ _ (zpowersHom G g)), ?_⟩
    show ConjClasses.mk ((zpowersHom G g) (Multiplicative.ofAdd 1)) = _
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- Test (FQ §5, `Y = S¹` itself): the classes of `Hom(π₁(S¹, 1), Γ)//Γ`, on the carrier of
`RepresentationStateSpace Γ Circle 1`, are the conjugacy classes of `Γ`, through `[ρ] ↦ [ρ(ι)]`
with `ι` the generator of `π₁(S¹, 1)`. The `ℤ` case transported along `π₁(S¹, 1) ≅ ℤ`
(Mathlib's `IsAddQuotientCoveringMap.fundamentalGroupEquiv` for `Circle.exp`). Catches forgetting
the quotient by `Γ` (trivial action: classes `= Γ`).
Catalogue: qt-con-state-space-of-the-untwisted-finite-gauge-theory. -/
theorem exists_equiv_conjClasses_circle (G : Type) [Group G] :
    ∃ e : Quotient (isIsomorphicSetoid
        (ActionCategory (ConjAct G) (FundamentalGroup.Concat Circle 1 →* G))) ≃ ConjClasses G,
      ∀ ρ : FundamentalGroup.Concat Circle 1 →* G,
        e (Quotient.mk _ (ActionCategory.objEquiv _ _ ρ)) =
          ConjClasses.mk (ρ Circle.fundamentalGroupGenerator) := by
  obtain ⟨e, he⟩ := exists_equiv_conjClasses_int G
  refine ⟨(isoClassesCongrLeft circleConcatEquivInt).trans e, fun ρ => ?_⟩
  rw [Equiv.trans_apply]
  refine (he _).trans ?_
  rw [← circleConcatEquivInt_generator]
  simp only [Equiv.symm_apply_apply, MulEquiv.monoidHomCongrLeftEquiv_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe, Function.comp_apply,
    MulEquiv.symm_apply_apply]

/-- Characterisation (FQ (5.13), `µ[γ] = 1/#C_γ`): in `L²(Hom(π₁(Y, y), Γ)/Γ)` the indicator of the
class of `ρ` has squared norm `1/#C_ρ`, `C_ρ` the centralizer of the image of `ρ`. Catches the
trivial action (mass `1/|Γ|`) and the unquotiented `L²(Hom(π₁, Γ))` (mass `1`).
Catalogue: qt-con-state-space-of-the-untwisted-finite-gauge-theory. -/
theorem norm_sq_indicator_representationStateSpace (G : Type) [Group G] [Finite G]
    (Y : Type) [TopologicalSpace Y] (y : Y) (ρ : FundamentalGroup.Concat Y y →* G) :
    ‖(classIndicator _ (Quotient.mk _ (ActionCategory.objEquiv _ _ ρ)) :
        RepresentationStateSpace G Y y)‖ ^ 2 =
      (Nat.card (Subgroup.centralizer (Set.range ρ)) : ℝ)⁻¹ := by
  have e : Aut (ActionCategory.objEquiv (ConjAct G) (FundamentalGroup.Concat Y y →* G) ρ) ≃
      Subgroup.centralizer (Set.range ρ) :=
    (Groupoid.isoEquivHom _ _).trans ((Equiv.refl _ : (_ ⟶ _) ≃ {m : ConjAct G // m • ρ = ρ}).trans
      (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv fun m => conj_smul_eq_self_iff m ρ))
  rw [norm_sq_classIndicator, isoClassMass_mk, autMass, ENat.card_congr e,
    ENat.card_eq_coe_natCard, ENat.toENNReal_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Test (the point with empty boundary, `Z_pt = vol BΓ`): `Z_pt(Q) = 1/|Γ|`. Catches counting
classes (`1`) and weighting by `#Aut` (`|Γ|`).
Catalogue: qt-def-partition-function-of-the-untwisted-theory-for-a-manifold-wi. -/
theorem relPartitionFunction_point_empty [Fintype Γ] (Q : Bun Γ (∅ : Set PUnit.{1})) :
    relPartitionFunction Γ (∅ : Set PUnit.{1}) Q = (Fintype.card Γ : ℝ≥0∞)⁻¹ := by
  rw [relPartitionFunction, tsum_fintype, Fintype.sum_unique, isoClassMass, autMass,
    ENat.card_congr (autBunRelPointEmptyEquiv Q _), ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]

/-- Degenerate case (boundary all of `X`: `θ` pins every automorphism): `Z_X(Q)` is the number of
classes of `C_X(Q)`, each of mass `1`. Catches masses `1/#Aut P` that forget `θ`.
Catalogue: qt-def-partition-function-of-the-untwisted-theory-for-a-manifold-wi. -/
theorem relPartitionFunction_univ {X : Type} [TopologicalSpace X] (Q : Bun Γ (Set.univ : Set X)) :
    relPartitionFunction Γ Set.univ Q =
      ((ENat.card (Quotient (isIsomorphicSetoid (BunRel Γ Set.univ Q))) : ℕ∞) : ℝ≥0∞) := by
  have h (c : Quotient (isIsomorphicSetoid (BunRel Γ Set.univ Q))) : isoClassMass c = 1 := by
    have := subsingleton_aut_bunRel_univ Q c.out
    rw [isoClassMass, autMass, ENat.card_eq_one_iff_unique.2 ⟨uniqueOfSubsingleton 1⟩]
    simp
  rw [relPartitionFunction, tsum_congr h, ENNReal.tsum_const, mul_one]

/-- Agreement (`α̂ = 0`): with the trivial line functor and action `e^{2πiS} = 1`, the twisted
`Z_X(Q)` is the untwisted `Z_X(Q) = vol C_X(Q)`. Catches dropping the measure.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem twistedRelPartitionFunction_trivial {X : Type} [TopologicalSpace X] (S : Set X)
    (Q : Bun Γ S) :
    twistedRelPartitionFunction (trivialLineFunctor (Bun Γ S)) (fun _ => (1 : ℂ)) Q =
      (((relPartitionFunction Γ S Q).toReal : ℝ) : ℂ) := by
  rw [relPartitionFunction, ENNReal.tsum_toReal_eq fun c => isoClassMass_ne_top c,
    Complex.ofReal_tsum]
  show ∑' c : Quotient (isIsomorphicSetoid (BunRel Γ S Q)), ((isoClassMass c).toReal : ℂ) * 1 = _
  simp only [mul_one]

/-- The point with empty boundary: for an action of unit norm, `‖Z_pt(Q)‖ = 1/|Γ|` (one
class, `|Γ|` automorphisms, `L(θ)` unitary). A definition dropping the measure fails here (norm `1`).
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem norm_twistedRelPartitionFunction_point_empty [Fintype Γ]
    (L : Bun Γ (∅ : Set PUnit.{1}) ⥤ MetrizedLine.{0})
    (e : ∀ P : Bun Γ PUnit.{1}, L.obj ((restrictFunctor (F := Γ) (∅ : Set PUnit.{1})).core.obj P))
    (he : ∀ P, ‖e P‖ = 1) (Q : Bun Γ (∅ : Set PUnit.{1})) :
    ‖twistedRelPartitionFunction L e Q‖ = (Fintype.card Γ : ℝ)⁻¹ := by
  rw [twistedRelPartitionFunction, tsum_fintype, Fintype.sum_unique, norm_smul,
    LinearIsometryEquiv.norm_map, he, mul_one, isoClassMass, autMass,
    ENat.card_congr (autBunRelPointEmptyEquiv Q _), ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  simp

end DijkgraafWitten

namespace DijkgraafWitten

open UntwistedSanity

/-- Test (FQ (2.7), `µ_[x] = 1/#Aut x`, on `B(ℤ/2)`): the one class of the one-object groupoid
of `ℤ/2` has measure `1/2`. Catches the counting measure on classes (measure `1`).
Catalogue: qt-def-quantum-hilbert-space-of-the-untwisted-finite-gauge-theory. -/
theorem isoClassMeasure_singleObj_zmod_two_univ :
    isoClassMeasure (SingleObj (Multiplicative (ZMod 2))) Set.univ = 2⁻¹ := by
  let : MeasurableSpace (Quotient (isIsomorphicSetoid (SingleObj (Multiplicative (ZMod 2))))) := ⊤
  have : Unique (Quotient (isIsomorphicSetoid (SingleObj (Multiplicative (ZMod 2))))) :=
    { default := Quotient.mk _ (SingleObj.star _)
      uniq := fun c => Quotient.inductionOn c fun _ => rfl }
  have e : Aut (default : Quotient (isIsomorphicSetoid
      (SingleObj (Multiplicative (ZMod 2))))).out ≃ Multiplicative (ZMod 2) :=
    Groupoid.isoEquivHom _ _
  rw [isoClassMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, Fintype.sum_unique,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    isoClassMass, autMass]
  erw [ENat.card_congr e, ENat.card_eq_coe_fintype_card]
  rfl

/-- Test (`E(pt) = L²(BΓ)` for `Γ = ℤ/2`, indicator written out): some class indicator of the
untwisted `E(pt)` has squared norm `1/2`. Catches the `L²` of the set of classes with the counting
measure (every class indicator has norm `1`).
Catalogue: qt-def-quantum-hilbert-space-of-the-untwisted-finite-gauge-theory. -/
theorem exists_norm_sq_indicatorConstLp_isoClassL2_bun_point_zmod_two :
    ∃ c h, ‖(indicatorConstLp 2 (s := {c}) MeasurableSpace.measurableSet_top h (1 : ℂ) :
      IsoClassL2 (Bun (Multiplicative (ZMod 2)) PUnit.{1}))‖ ^ 2 = 2⁻¹ := by
  refine ⟨default, (isoClassMeasure_singleton _).trans_ne (isoClassMass_ne_top _), ?_⟩
  have := norm_sq_indicator_isoClassL2_bun_point (Γ := Multiplicative (ZMod 2))
  exact this.trans (by simp)

/-- Test (FQ (5.13) at `Y = pt`, `Γ = ℤ/2`, indicator written out): every class indicator of
`L²(Hom(π₁(pt), ℤ/2)/ℤ/2)` has squared norm `1/#C_ρ = 1/2`. Catches the unquotiented
`L²(Hom(π₁, Γ))` (norm `1`).
Catalogue: qt-con-state-space-of-the-untwisted-finite-gauge-theory. -/
theorem norm_sq_indicatorConstLp_representationStateSpace_point_zmod_two :
    ∀ c h, ‖(indicatorConstLp 2 (s := {c}) MeasurableSpace.measurableSet_top h (1 : ℂ) :
      RepresentationStateSpace (Multiplicative (ZMod 2)) PUnit.{1} PUnit.unit)‖ ^ 2 = 2⁻¹ := by
  intro c h
  induction c using Quotient.inductionOn with | h x => ?_
  have := norm_sq_indicator_representationStateSpace (Multiplicative (ZMod 2)) PUnit.{1}
    PUnit.unit x.back
  have hc : Subgroup.centralizer (Set.range x.back) = ⊤ :=
    Subgroup.eq_top_iff' _ |>.2 fun g => Subgroup.mem_centralizer_iff.2 fun h _ => mul_comm h g
  rw [hc, Subgroup.card_top, Nat.card_eq_fintype_card] at this
  exact this.trans (by simp)

/-- Degenerate case (boundary all of `X = pt`, `Γ = ℤ`): some `Z_pt(Q)` is non-zero, since `θ`
pins every automorphism and each class of `C_pt(Q)` has mass `1`. Catches masses `1/#Aut P` that
forget `θ` (there `Aut P ⊇ ℤ` is infinite, every mass is `0`).
Catalogue: qt-def-partition-function-of-the-untwisted-theory-for-a-manifold-wi. -/
theorem exists_relPartitionFunction_univ_point_int_ne_zero :
    ∃ Q : Bun (Multiplicative ℤ) (Set.univ : Set PUnit.{1}),
      relPartitionFunction (Multiplicative ℤ) Set.univ Q ≠ 0 := by
  refine ⟨(restrictFunctor (F := Multiplicative ℤ) (Set.univ : Set PUnit.{1})).core.obj
    ⟨trivialOverPoint (Multiplicative ℤ)⟩, ?_⟩
  rw [relPartitionFunction_univ, Ne, ENat.toENNReal_eq_zero, ENat.card_eq_zero_iff_empty,
    not_isEmpty_iff]
  exact ⟨Quotient.mk _ (CostructuredArrow.mk (𝟙 _))⟩

/-- Test (the point with empty boundary, `Γ = ℤ/2`, trivial line and unit action written out):
`Z_pt(Q) = 1/2`. Catches dropping the measure (a count of classes is never `1/2`).
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem twistedRelPartitionFunction_const_line_point_empty_zmod_two
    (Q : Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})) :
    twistedRelPartitionFunction
      ((Functor.const (Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1}))).obj
        ({ carrier := ℂ, finrank_eq_one := Module.finrank_self ℂ } : MetrizedLine.{0}))
      (fun _ => (1 : ℂ)) Q = (2⁻¹ : ℂ) := by
  have h := twistedRelPartitionFunction_trivial (Γ := Multiplicative (ZMod 2))
    (∅ : Set PUnit.{1}) Q
  rw [relPartitionFunction_point_empty] at h
  have h2 : ((((Fintype.card (Multiplicative (ZMod 2)) : ℝ≥0∞)⁻¹).toReal : ℝ) : ℂ) = 2⁻¹ := by
    simp
  exact h.trans h2

end DijkgraafWitten

namespace DijkgraafWitten.UntwistedSanity

variable (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The bundle `pt × Γ → pt` with `Γ` acting by `(u, x) · g = (u, g⁻¹ x)`. -/
abbrev leftInvOverPoint : PrincipalBundle.{0} Γ PUnit.{1} :=
  let act : MulAction Γᵐᵒᵖ (PUnit.{1} × Γ) :=
    { smul a x := (x.1, a.unop⁻¹ * x.2)
      one_smul x := Prod.ext rfl ((congrArg (· * x.2) inv_one).trans (one_mul x.2))
      mul_smul a b x := Prod.ext rfl
        ((congrArg (· * x.2) (mul_inv_rev b.unop a.unop)).trans (mul_assoc _ _ _)) }
  { E := PUnit.{1} × Γ
    mulAction := act
    continuousSMul := @ContinuousSMul.mk _ _ act.toSMul _ _ continuous_of_discreteTopology
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph :=
          ({ toEquiv := (Equiv.refl PUnit.{1}).prodCongr (Equiv.inv Γ)
             continuous_toFun := continuous_of_discreteTopology
             continuous_invFun := continuous_of_discreteTopology } :
            PUnit.{1} × Γ ≃ₜ PUnit.{1} × Γ).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }, trivial, fun p _ g => by
          change (g⁻¹ * p.2)⁻¹ = p.2⁻¹ * g
          rw [mul_inv_rev, inv_inv]⟩ }

variable {Γ}

/-- The two bundles over a point differ when some `g` has `g⁻¹ ≠ g`. -/
theorem trivialOverPoint_ne_leftInvOverPoint (g : Γ) (hg : g⁻¹ ≠ g) :
    (⟨trivialOverPoint Γ⟩ : Bun Γ PUnit) ≠ ⟨leftInvOverPoint Γ⟩ := by
  intro h
  have h1 : trivialOverPoint Γ = leftInvOverPoint Γ := congrArg Core.of h
  unfold trivialOverPoint leftInvOverPoint at h1
  injection h1 with _ _ hact
  have h2 := congrArg (fun m : MulAction Γᵐᵒᵖ (PUnit.{1} × Γ) =>
    (m.toSMul.smul (op g) ((PUnit.unit, (1 : Γ)) : PUnit.{1} × Γ)).2) hact
  change (1 : Γ) * g = g⁻¹ * 1 at h2
  have h3 : g = g⁻¹ := by simpa using h2
  exact hg h3.symm

/-- Along `f : Q ⟶ Q'`, the objects `⟨P, θ⟩` of `C_X(Q)` correspond to the objects
`⟨P, θ ≫ f⟩` of `C_X(Q')`. -/
def bunRelEquivOfHom {X : Type} [TopologicalSpace X] {S : Set X} {Q Q' : Bun Γ S}
    (f : Q ⟶ Q') : BunRel Γ S Q ≃ BunRel Γ S Q' where
  toFun x := (CostructuredArrow.map f).obj x
  invFun y := (CostructuredArrow.map (inv f)).obj y
  left_inv x := by
    cases x; simp [CostructuredArrow.map, Comma.mapRight]
  right_inv y := by
    cases y; simp [CostructuredArrow.map, Comma.mapRight]

/-- The induced bijection of the classes of `C_X(Q)` and `C_X(Q')`. -/
def bunRelClassEquivOfHom {X : Type} [TopologicalSpace X] {S : Set X} {Q Q' : Bun Γ S}
    (f : Q ⟶ Q') :
    Quotient (isIsomorphicSetoid (BunRel Γ S Q)) ≃ Quotient (isIsomorphicSetoid (BunRel Γ S Q')) :=
  Quotient.congr (DijkgraafWitten.UntwistedSanity.bunRelEquivOfHom f) fun _ _ =>
    ⟨fun ⟨i⟩ => ⟨(CostructuredArrow.map f).mapIso i⟩,
     fun ⟨i⟩ => ⟨(CostructuredArrow.mapIso (asIso f)).fullyFaithfulFunctor.preimageIso i⟩⟩

/-- Isomorphic objects have the same mass `1/#Aut`. -/
theorem autMass_eq_of_iso {C : Type*} [Category C] {x y : C} (i : x ≅ y) :
    autMass x = autMass y := by
  rw [autMass, autMass, ENat.card_congr (i.conjAut).toEquiv]

/-- The bijection of classes along `f` keeps the masses. -/
theorem isoClassMass_bunRelClassEquivOfHom {X : Type} [TopologicalSpace X] {S : Set X}
    {Q Q' : Bun Γ S} (f : Q ⟶ Q') (c : Quotient (isIsomorphicSetoid (BunRel Γ S Q))) :
    isoClassMass (DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f c) = isoClassMass c := by
  have h1 : DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f c =
      Quotient.mk _ (DijkgraafWitten.UntwistedSanity.bunRelEquivOfHom f c.out) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  obtain ⟨i⟩ : IsIsomorphic (DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f c).out
      (DijkgraafWitten.UntwistedSanity.bunRelEquivOfHom f c.out) :=
    Quotient.exact ((Quotient.out_eq _).trans h1)
  rw [isoClassMass, isoClassMass, DijkgraafWitten.UntwistedSanity.autMass_eq_of_iso i, autMass,
    autMass, show ENat.card (Aut (DijkgraafWitten.UntwistedSanity.bunRelEquivOfHom f c.out)) =
      ENat.card (Aut c.out) from
      (ENat.card_congr ((CostructuredArrow.mapIso (asIso f)).fullyFaithfulFunctor.isoEquiv
        (X := c.out) (Y := c.out))).symm]

section Circle

/-- Over a connected base, every class of bundles for a commutative finite group `A` has
mass `1/|A|`: the automorphisms of a bundle are the actions of the group elements. -/
theorem isoClassMass_of_comm {A : Type} [CommGroup A] [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    (c : Quotient (isIsomorphicSetoid (Bun A Y))) :
    isoClassMass c = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  have e : Aut c.out ≃ A := (Groupoid.isoEquivHom c.out c.out).trans (autEquivOfComm c.out).symm
  rw [isoClassMass, autMass, ENat.card_congr e, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]

/-- The indicators of two different classes are orthogonal in `L²(C)`. -/
theorem inner_classIndicator_of_ne {C : Type*} [Category C]
    {c c' : Quotient (isIsomorphicSetoid C)} (h : c ≠ c') :
    ⟪classIndicator C c, classIndicator C c'⟫_ℂ = 0 := by
  let : MeasurableSpace (Quotient (isIsomorphicSetoid C)) := ⊤
  have key := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
    (μ := isoClassMeasure C) (s := {c}) (t := {c'}) MeasurableSpace.measurableSet_top
    MeasurableSpace.measurableSet_top
    ((isoClassMeasure_singleton c).trans_ne (isoClassMass_ne_top c))
    ((isoClassMeasure_singleton c').trans_ne (isoClassMass_ne_top c'))
  rw [Set.singleton_inter_eq_empty.2 fun h' => h (Set.mem_singleton_iff.1 h'),
    measureReal_empty] at key
  exact key.trans RCLike.ofReal_zero

/-- Over the circle `ℝ / ℤ`, the trivial bundle for the group of order two and the double
covering `t ↦ 2t` are not isomorphic: the double covering has no continuous section. -/
theorem mk_trivial_ne_mk_circleDouble :
    Quotient.mk (isIsomorphicSetoid (Bun (Multiplicative (ZMod 2)) UnitAddCircle))
        ⟨PrincipalBundle.trivial UnitAddCircle (Multiplicative (ZMod 2))⟩ ≠
      Quotient.mk _ ⟨circleDouble⟩ := by
  intro h
  obtain ⟨i⟩ := Quotient.exact h
  exact isEmpty_hom_trivial_circleDouble.false i.hom.iso.hom

/-- The homomorphism `π₁(S¹, 1) → S₃` that sends the generator `ι` to the transposition
`(0 1)`. -/
def circleToSwap : FundamentalGroup.Concat Circle 1 →* Equiv.Perm (Fin 3) :=
  (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)).comp circleConcatEquivInt.toMonoidHom

/-- The centralizer of the image of `circleToSwap` has the two elements `1` and
`(0 1)`. -/
theorem card_centralizer_range_circleToSwap :
    Nat.card (Subgroup.centralizer (Set.range circleToSwap)) = 2 := by
  have hgen : circleToSwap Circle.fundamentalGroupGenerator = Equiv.swap 0 1 := by
    change zpowersHom _ _ (circleConcatEquivInt Circle.fundamentalGroupGenerator) = _
    rw [circleConcatEquivInt_generator, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have hset : (Subgroup.centralizer (Set.range circleToSwap) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1} := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have key : ∀ g : Equiv.Perm (Fin 3),
          Equiv.swap 0 1 * g = g * Equiv.swap 0 1 → g = 1 ∨ g = Equiv.swap 0 1 := by decide
      exact key g (h _ ⟨Circle.fundamentalGroupGenerator, hgen⟩)
    · rintro (rfl | rfl)
      · intro h _
        rw [mul_one, one_mul]
      · rintro _ ⟨a, rfl⟩
        exact (Commute.refl (Equiv.swap (0 : Fin 3) 1)).zpow_left
          (Multiplicative.toAdd (circleConcatEquivInt a))
  change Nat.card ((Subgroup.centralizer (Set.range circleToSwap) : Set (Equiv.Perm (Fin 3)))) = 2
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

end Circle

end DijkgraafWitten.UntwistedSanity

namespace DijkgraafWitten

open UntwistedSanity

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Characterisation (FQ p. 11): for a natural action the summand of a class does
not depend on its representative, so `Z_X(Q)` is the same sum over any choice `r` of
representatives of the classes of `C_X(Q)`.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem naturalTwistedRelPartitionFunction_eq_tsum_of_rep {X : Type} [TopologicalSpace X]
    {S : Set X} (L : Bun Γ S ⥤ MetrizedLine.{0})
    (e : ∀ P : Bun Γ X, L.obj ((restrictFunctor (F := Γ) S).core.obj P))
    (hnat : ∀ (P P' : Bun Γ X) (φ : P ⟶ P'),
      (show L.obj _ ≃ₗᵢ[ℂ] L.obj _ from L.map ((restrictFunctor (F := Γ) S).core.map φ)) (e P) =
        e P')
    (hnorm : ∀ P, ‖e P‖ = 1) (Q : Bun Γ S)
    (r : Quotient (isIsomorphicSetoid (BunRel Γ S Q)) → BunRel Γ S Q)
    (hr : ∀ c, Quotient.mk _ (r c) = c) :
    naturalTwistedRelPartitionFunction L e hnat hnorm Q =
      ∑' c : Quotient (isIsomorphicSetoid (BunRel Γ S Q)), ((isoClassMass c).toReal : ℂ) •
        (show L.obj _ ≃ₗᵢ[ℂ] L.obj Q from L.map (r c).hom) (e (r c).left) := by
  refine tsum_congr fun c => congrArg _ ?_
  obtain ⟨φ⟩ : IsIsomorphic c.out (r c) :=
    Quotient.exact ((Quotient.out_eq c).trans (hr c).symm)
  rw [← hnat _ _ φ.hom.left]
  conv_lhs => rw [← CostructuredArrow.w φ.hom, Functor.map_comp]
  rfl

/-- Characterisation (FQ p. 11): for a natural action of unit norm, `L(f)(Z_X(Q)) = Z_X(Q')`
for every isomorphism `f : Q ≅ Q'` of bundles over `S`.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem map_naturalTwistedRelPartitionFunction {X : Type} [TopologicalSpace X] {S : Set X}
    (L : Bun Γ S ⥤ MetrizedLine.{0})
    (e : ∀ P : Bun Γ X, L.obj ((restrictFunctor (F := Γ) S).core.obj P))
    (hnat : ∀ (P P' : Bun Γ X) (φ : P ⟶ P'),
      (show L.obj _ ≃ₗᵢ[ℂ] L.obj _ from L.map ((restrictFunctor (F := Γ) S).core.map φ)) (e P) =
        e P')
    (hnorm : ∀ P, ‖e P‖ = 1) {Q Q' : Bun Γ S} (f : Q ⟶ Q') :
    (show L.obj Q ≃ₗᵢ[ℂ] L.obj Q' from L.map f)
        (naturalTwistedRelPartitionFunction L e hnat hnorm Q) =
      naturalTwistedRelPartitionFunction L e hnat hnorm Q' := by
  have hr : ∀ c', Quotient.mk _ (DijkgraafWitten.UntwistedSanity.bunRelEquivOfHom f
      ((DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f).symm c').out) = c' := fun c' => by
    have : Quotient.mk _ (DijkgraafWitten.UntwistedSanity.bunRelEquivOfHom f
        ((DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f).symm c').out) =
        DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f
          (Quotient.mk _ ((DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f).symm c').out) :=
      rfl
    rw [this, Quotient.out_eq, Equiv.apply_symm_apply]
  rw [naturalTwistedRelPartitionFunction_eq_tsum_of_rep L e hnat hnorm Q' _ hr,
    ← (DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f).tsum_eq]
  simp only [DijkgraafWitten.UntwistedSanity.isoClassMass_bunRelClassEquivOfHom]
  rw [naturalTwistedRelPartitionFunction, twistedRelPartitionFunction]
  erw [(show L.obj Q ≃ₗᵢ[ℂ] L.obj Q' from L.map f).toContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun c => ?_
  generalize hy : (DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f).symm
    ((DijkgraafWitten.UntwistedSanity.bunRelClassEquivOfHom f) c) = y
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  erw [map_smul]
  congr 1
  exact (congrArg (fun g : L.obj _ ⟶ L.obj Q' =>
    (show L.obj _ ≃ₗᵢ[ℂ] L.obj Q' from g) (e c.out.left)) (L.map_comp c.out.hom f)).symm

/-- Test (the point with empty boundary, `Γ = ℤ/2`, trivial line written out): every natural
action of unit norm gives `‖Z_pt(Q)‖ = 1/2`. The unit norm excludes the natural actions `e ≡ 2`
(norm `1`) and `e ≡ 0` (norm `0`) that the sum over an arbitrary section admits.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem norm_naturalTwistedRelPartitionFunction_const_line_point_empty_zmod_two :
    ∀ (e : ∀ P : Bun (Multiplicative (ZMod 2)) PUnit.{1},
        ((Functor.const (Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1}))).obj
          ({ carrier := ℂ, finrank_eq_one := Module.finrank_self ℂ } : MetrizedLine.{0})).obj
          ((restrictFunctor (F := Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})).core.obj P))
      hnat hnorm (Q : Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})),
      ‖naturalTwistedRelPartitionFunction
        ((Functor.const (Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1}))).obj
          ({ carrier := ℂ, finrank_eq_one := Module.finrank_self ℂ } : MetrizedLine.{0}))
        e hnat hnorm Q‖ = (2⁻¹ : ℝ) := by
  intro e hnat hnorm Q
  rw [naturalTwistedRelPartitionFunction, norm_twistedRelPartitionFunction_point_empty _ e hnorm]
  simp

/-- Test (the point with empty boundary, `Γ = ℤ/3`, trivial line written out): for a natural
action of unit norm, `Z_pt(Q) = e P / 3` at every bundle `P` over the point. An action that is not
natural takes different values at the isomorphic bundles `pt × Γ` with `Γ` acting on the right
and by inverses on the left, and one of them differs from the value at the chosen representative.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem naturalTwistedRelPartitionFunction_const_line_point_empty_zmod_three :
    ∀ (e : ∀ P : Bun (Multiplicative (ZMod 3)) PUnit.{1},
        ((Functor.const (Bun (Multiplicative (ZMod 3)) (∅ : Set PUnit.{1}))).obj
          ({ carrier := ℂ, finrank_eq_one := Module.finrank_self ℂ } : MetrizedLine.{0})).obj
          ((restrictFunctor (F := Multiplicative (ZMod 3)) (∅ : Set PUnit.{1})).core.obj P))
      hnat hnorm (Q : Bun (Multiplicative (ZMod 3)) (∅ : Set PUnit.{1}))
      (P : Bun (Multiplicative (ZMod 3)) PUnit.{1}),
      (show ℂ from naturalTwistedRelPartitionFunction
        ((Functor.const (Bun (Multiplicative (ZMod 3)) (∅ : Set PUnit.{1}))).obj
          ({ carrier := ℂ, finrank_eq_one := Module.finrank_self ℂ } : MetrizedLine.{0}))
        e hnat hnorm Q) = 3⁻¹ * (show ℂ from e P) := by
  intro e hnat hnorm Q P
  have he : ∀ A, (show ℂ from e A) = (show ℂ from e P) := fun A =>
    hnat A P ⟨(isoTrivialOverPoint _ A.of).trans (isoTrivialOverPoint _ P.of).symm⟩
  rw [naturalTwistedRelPartitionFunction, twistedRelPartitionFunction, tsum_fintype,
    Fintype.sum_unique, isoClassMass, autMass,
    ENat.card_congr (autBunRelPointEmptyEquiv Q _), ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  have hm : (((Fintype.card (Multiplicative (ZMod 3)) : ℝ≥0∞)⁻¹).toReal : ℂ) = 3⁻¹ := by simp
  change _ * (show ℂ from e _) = _
  rw [hm, he]

/-- Inhabitant of the regime (the point with empty boundary, `Γ = ℤ/2`, trivial line and action
`1` written out): the constant action `1` is natural and of unit norm, and `Z_pt(Q) = 1/2`.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem naturalTwistedRelPartitionFunction_one_const_line_point_empty_zmod_two
    (Q : Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})) :
    naturalTwistedRelPartitionFunction
      ((Functor.const (Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1}))).obj
        ({ carrier := ℂ, finrank_eq_one := Module.finrank_self ℂ } : MetrizedLine.{0}))
      (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1)) Q = (2⁻¹ : ℂ) :=
  twistedRelPartitionFunction_const_line_point_empty_zmod_two Q

/-- Near miss (unit norm, `ℤ/2`): over the point with empty boundary, the constant action `2` is
natural but not of unit norm, and the sum over it gives `‖Z_pt(Q)‖ = 1`.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem natural_not_unit_const_two_point_zmod_two
    (Q : Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})) :
    (∀ (P P' : Bun (Multiplicative (ZMod 2)) PUnit.{1}) (φ : P ⟶ P'),
      (show trivialLine ≃ₗᵢ[ℂ] trivialLine from (trivialLineFunctor _).map
        ((restrictFunctor (F := Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})).core.map φ))
        (show trivialLine from (2 : ℂ)) = (show trivialLine from (2 : ℂ))) ∧
    ‖(show trivialLine from (2 : ℂ))‖ ≠ 1 ∧
    ‖twistedRelPartitionFunction
      (trivialLineFunctor (Bun (Multiplicative (ZMod 2)) (∅ : Set PUnit.{1})))
      (fun _ => (show trivialLine from (2 : ℂ))) Q‖ = 1 := by
  refine ⟨fun _ _ _ => rfl, by change ‖(2 : ℂ)‖ ≠ 1; norm_num, ?_⟩
  have h := twistedRelPartitionFunction_const_line_point_empty_zmod_two Q
  change ∑' c : Quotient (isIsomorphicSetoid (BunRel (Multiplicative (ZMod 2))
    (∅ : Set PUnit.{1}) Q)), ((isoClassMass c).toReal : ℂ) • (1 : ℂ) = 2⁻¹ at h
  change ‖∑' c : Quotient (isIsomorphicSetoid (BunRel (Multiplicative (ZMod 2))
    (∅ : Set PUnit.{1}) Q)), ((isoClassMass c).toReal : ℂ) • (2 : ℂ)‖ = 1
  simp only [smul_eq_mul, mul_one] at h
  simp only [smul_eq_mul]
  rw [tsum_mul_right, h]
  norm_num

/-- Near miss (naturality, `ℤ/3`): the action `1` at `pt × Γ` with `Γ` acting on the right and
`-1` elsewhere has unit norm but is not natural: it differs at two isomorphic bundles.
Catalogue: qt-def-twisted-partition-function-with-boundary. -/
theorem unit_not_natural_point_zmod_three :
    let e : Bun (Multiplicative (ZMod 3)) PUnit.{1} → ℂ := fun P =>
      @ite _ (P = ⟨trivialOverPoint _⟩) (Classical.propDecidable _) 1 (-1)
    (∀ P, ‖e P‖ = 1) ∧ ∃ (P P' : Bun (Multiplicative (ZMod 3)) PUnit.{1}) (_ : P ⟶ P'),
      e P ≠ e P' := by
  intro e
  have hne := DijkgraafWitten.UntwistedSanity.trivialOverPoint_ne_leftInvOverPoint
    (Γ := Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1) (by decide)
  refine ⟨fun P => ?_, ⟨trivialOverPoint _⟩, ⟨DijkgraafWitten.UntwistedSanity.leftInvOverPoint _⟩,
    ⟨(isoTrivialOverPoint _ _).symm⟩, ?_⟩
  · simp only [e]; split_ifs <;> simp
  · simp only [e, if_pos rfl, if_neg hne.symm]; norm_num

end DijkgraafWitten

namespace DijkgraafWitten

open UntwistedSanity

section Named

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Value (`Y = pt`): in `IsoClassL2 (Bun Γ pt)`, with its own norm, the indicator of the one
class of bundles has squared norm `1/|Γ|`, the weight `1/#Aut P` of the trivial bundle. -/
theorem isoClassL2_bun_norm_sq_indicator_point [Fintype Γ] :
    @norm (IsoClassL2 (Bun Γ PUnit.{1})) _ (classIndicator _ default) ^ 2 =
      (Fintype.card Γ : ℝ)⁻¹ :=
  norm_sq_indicator_isoClassL2_bun_point

/-- Value (`Y = ∅`): in `IsoClassL2 (Bun Γ ∅)` the indicator of the class of the empty bundle
has norm `1`. -/
theorem isoClassL2_bun_norm_sq_indicator_empty :
    @norm (IsoClassL2 (Bun Γ PEmpty.{1})) _ (classIndicator _ default) ^ 2 = 1 :=
  norm_sq_indicator_isoClassL2_bun_empty

/-- Property (Hilbert space): the norm of `IsoClassL2 (Bun Γ Y)` satisfies the parallelogram
law, so it comes from an inner product, and the space is complete in it. -/
theorem isoClassL2_bun_parallelogram_law_and_complete {Y : Type} [TopologicalSpace Y]
    (f g : IsoClassL2 (Bun Γ Y)) :
    ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 = 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) ∧
      CompleteSpace (IsoClassL2 (Bun Γ Y)) :=
  ⟨parallelogram_law_with_norm ℂ f g, inferInstance⟩

/-- Value (`Γ = ℤ/2`, `Y = pt`): some indicator of a single class, written out as an element of
`L²`, has squared norm `1/2` in `IsoClassL2 (Bun (ℤ/2) pt)`. With the counting measure on
classes the value would be `1`. -/
theorem isoClassL2_bun_exists_norm_sq_indicator_point_zmod_two :
    ∃ c h, @norm (IsoClassL2 (Bun (Multiplicative (ZMod 2)) PUnit.{1})) _
      (indicatorConstLp 2 (s := {c}) MeasurableSpace.measurableSet_top h (1 : ℂ)) ^ 2 = 2⁻¹ :=
  exists_norm_sq_indicatorConstLp_isoClassL2_bun_point_zmod_two

/-- Value (`Y` connected, `Γ` commutative): over a connected space every bundle for a commutative
finite group `A` has `A` as its group of automorphisms, so in `IsoClassL2 (Bun A Y)` the
indicator of each class of bundles has squared norm `1/|A|`. -/
theorem isoClassL2_bun_norm_sq_indicator_of_comm {A : Type} [CommGroup A] [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    (c : Quotient (isIsomorphicSetoid (Bun A Y))) :
    @norm (IsoClassL2 (Bun A Y)) _ (classIndicator _ c) ^ 2 = (Fintype.card A : ℝ)⁻¹ := by
  refine (norm_sq_classIndicator c).trans ?_
  rw [isoClassMass_of_comm, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Value (`Γ = ℤ/2`, `Y` the circle `ℝ / ℤ`): the trivial bundle and the double covering
`t ↦ 2t`, on which the generator acts by the translation by `1/2`, are two bundles that are not
isomorphic, and in `IsoClassL2 (Bun (ℤ/2) S)¹` the indicators of their classes are two
orthogonal vectors, each of squared norm `1/2`. With the counting measure on classes the squared
norms would be `1`. -/
theorem isoClassL2_bun_circle_zmod_two :
    Quotient.mk (isIsomorphicSetoid (Bun (Multiplicative (ZMod 2)) UnitAddCircle))
        ⟨PrincipalBundle.trivial UnitAddCircle (Multiplicative (ZMod 2))⟩ ≠
      Quotient.mk _ ⟨circleDouble⟩ ∧
    @norm (IsoClassL2 (Bun (Multiplicative (ZMod 2)) UnitAddCircle)) _
      (classIndicator _ (Quotient.mk _
        ⟨PrincipalBundle.trivial UnitAddCircle (Multiplicative (ZMod 2))⟩)) ^ 2 = 2⁻¹ ∧
    @norm (IsoClassL2 (Bun (Multiplicative (ZMod 2)) UnitAddCircle)) _
      (classIndicator _ (Quotient.mk _ ⟨circleDouble⟩)) ^ 2 = 2⁻¹ ∧
    @inner ℂ (IsoClassL2 (Bun (Multiplicative (ZMod 2)) UnitAddCircle)) _
      (classIndicator _ (Quotient.mk _
        ⟨PrincipalBundle.trivial UnitAddCircle (Multiplicative (ZMod 2))⟩))
      (classIndicator _ (Quotient.mk _ ⟨circleDouble⟩)) = 0 := by
  have hcard : ((Fintype.card (Multiplicative (ZMod 2)) : ℝ))⁻¹ = 2⁻¹ := by simp
  exact ⟨mk_trivial_ne_mk_circleDouble,
    (isoClassL2_bun_norm_sq_indicator_of_comm _).trans hcard,
    (isoClassL2_bun_norm_sq_indicator_of_comm _).trans hcard,
    inner_classIndicator_of_ne mk_trivial_ne_mk_circleDouble⟩

/-- Value: in `RepresentationStateSpace G Y y`, with its own norm, the indicator of the class of
a homomorphism `ρ` has squared norm `1/#C_ρ`, where `C_ρ` is the centralizer of the image of
`ρ`. -/
theorem representationStateSpace_norm_sq_indicator (G : Type) [Group G] [Finite G]
    (Y : Type) [TopologicalSpace Y] (y : Y) (ρ : FundamentalGroup.Concat Y y →* G) :
    @norm (RepresentationStateSpace G Y y) _
        (classIndicator _ (Quotient.mk _ (ActionCategory.objEquiv _ _ ρ))) ^ 2 =
      (Nat.card (Subgroup.centralizer (Set.range ρ)) : ℝ)⁻¹ :=
  norm_sq_indicator_representationStateSpace G Y y ρ

/-- Value (`Γ = ℤ/2`, `Y = pt`): every indicator of a single class, written out as an element
of `L²`, has squared norm `1/2` in `RepresentationStateSpace (ℤ/2) pt`. -/
theorem representationStateSpace_norm_sq_indicator_point_zmod_two :
    ∀ c h, @norm (RepresentationStateSpace (Multiplicative (ZMod 2)) PUnit.{1} PUnit.unit) _
      (indicatorConstLp 2 (s := {c}) MeasurableSpace.measurableSet_top h (1 : ℂ)) ^ 2 = 2⁻¹ :=
  norm_sq_indicatorConstLp_representationStateSpace_point_zmod_two

/-- Value (`Γ = S₃`, `Y = S¹`): some indicator of a single class, written out as an element of
`L²`, has squared norm `1/2` in `RepresentationStateSpace S₃ S¹`: the class of the homomorphism
that sends the generator of `π₁(S¹, 1)` to a transposition, whose centralizer has order `2`. If
`Γ` did not act by conjugation, the stabilizer would be all of `S₃` and every such squared norm
would be `1/6`. -/
theorem representationStateSpace_exists_norm_sq_indicator_circle_perm_three :
    ∃ c h, @norm (RepresentationStateSpace (Equiv.Perm (Fin 3)) Circle 1) _
      (indicatorConstLp 2 (s := {c}) MeasurableSpace.measurableSet_top h (1 : ℂ)) ^ 2 = 2⁻¹ := by
  refine ⟨Quotient.mk _ (ActionCategory.objEquiv _ _ circleToSwap),
    (isoClassMeasure_singleton _).trans_ne (isoClassMass_ne_top _), ?_⟩
  have := norm_sq_indicator_representationStateSpace (Equiv.Perm (Fin 3)) Circle 1 circleToSwap
  rw [card_centralizer_range_circleToSwap] at this
  exact this.trans (by norm_num)

end Named

end DijkgraafWitten
