import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.Lemmas.Topology.FiberBundle.CircleDoubleBundle
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Instances.ZMod
import Mathlib.CategoryTheory.Conj
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory MulOpposite
open scoped ENNReal lp

noncomputable section

namespace PrincipalBundle

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- The trivial bundle `M × Γ → M`, `Γ` acting by right translation. -/
abbrev trivialBundle (M : Type) [TopologicalSpace M] : PrincipalBundle.{0} Γ M :=
  letI : MulAction Γᵐᵒᵖ (M × Γ) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Γᵐᵒᵖ (M × Γ) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
  { E := M × Γ
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (M × Γ)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

variable {M : Type} [TopologicalSpace M]

/-- Characterisation (FQ p. 4): the projection of a finite principal bundle is a covering
map. Catches a non-discrete topology on `Γ`.
Catalogue: qt-def-principal-g-bundle-g-finite. -/
theorem isCoveringMap_proj [Finite Γ] (P : PrincipalBundle Γ M) : IsCoveringMap P.proj :=
  IsCoveringMap.mk _ (fun _ => Γ) (fun b => (P.exists_trivialization b).choose)
    (fun b => (P.exists_trivialization b).choose_spec.1)

/-- Characterisation (FQ p. 4: the right action is free): `p · g = p` only for `g = 1`.
Catalogue: qt-def-principal-g-bundle-g-finite. -/
theorem smul_eq_self_iff [Finite Γ] (P : PrincipalBundle Γ M) (p : P.E) (g : Γ) :
    op g • p = p ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact one_smul _ p⟩
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have := he p (e.mem_source.2 hb) g
  rw [h] at this
  exact mul_eq_left.1 this.symm

/-- Characterisation (FQ p. 4: a free right `Γ`-action with `P/Γ = M`, a regular covering): the
projection of a finite principal bundle is Mathlib's quotient covering map for the right action,
`IsQuotientCoveringMap P.proj Γᵐᵒᵖ`.
Catalogue: qt-def-principal-g-bundle-g-finite. -/
theorem isQuotientCoveringMap_proj [Finite Γ] (P : PrincipalBundle Γ M) :
    IsQuotientCoveringMap P.proj Γᵐᵒᵖ := by
  have hsurj : Function.Surjective P.proj := fun b => by
    obtain ⟨e, hb, -⟩ := P.exists_trivialization b
    exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨isCoveringMap_proj P, hsurj, inferInstance, ⟨fun g g' p h => ?_⟩, fun {p q} => ?_⟩
  · have h' : (g'⁻¹ * g) • p = p := by rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
    have h1 := (smul_eq_self_iff P p (g'⁻¹ * g).unop).1 (by rwa [op_unop])
    exact (inv_mul_eq_one.1 (unop_injective (h1.trans unop_one.symm))).symm
  · constructor
    · intro hpq
      obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj q)
      have hq : q ∈ e.source := e.mem_source.2 hb
      have hp : p ∈ e.source := e.mem_source.2 (by rw [hpq]; exact hb)
      have hgq : op ((e q).2⁻¹ * (e p).2) • q ∈ e.source :=
        e.mem_source.2 (by rw [P.proj_smul]; exact hb)
      refine ⟨op ((e q).2⁻¹ * (e p).2), e.toOpenPartialHomeomorph.injOn hgq hp (Prod.ext ?_ ?_)⟩
      · change (e (op ((e q).2⁻¹ * (e p).2) • q)).1 = (e p).1
        rw [e.coe_fst hgq, e.coe_fst hp, P.proj_smul, hpq]
      · change (e (op ((e q).2⁻¹ * (e p).2) • q)).2 = (e p).2
        rw [he q hq]
        exact mul_inv_cancel_left _ _
    · rintro ⟨g, rfl⟩
      exact P.proj_smul g q

omit [DiscreteTopology Γ] in
/-- Characterisation (FQ p. 4: a bundle map ⸢induces⸣ `ϕ̄`): the base map of a bundle map is
determined by the map of total spaces. Catches a base map not tied to `ϕ`.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem BundleMap.baseMap_eq {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {P : PrincipalBundle.{0} Γ B} {Q : PrincipalBundle.{0} Γ B'} (f g : BundleMap P Q)
    (h : f.toFun = g.toFun) : f.baseMap = g.baseMap := by
  ext b
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  obtain ⟨p, rfl⟩ : ∃ p, P.proj p = b :=
    ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩
  rw [← f.proj_comp, ← g.proj_comp, h]

/-- A bundle map commutes with the action, so on the fibre over a point it is injective. Catches a
bundle map that forgets the action. -/
theorem BundleMap.injective_trivialBundle
    (f : BundleMap (trivialBundle (Γ := Γ) Unit) (trivialBundle (Γ := Γ) Unit)) :
    Function.Injective f.toFun := by
  have key : ∀ g : Γ, (f.toFun ((), g)).2 = (f.toFun ((), 1)).2 * g := fun g => by
    have h := congrArg Prod.snd (f.map_smul (op g) (((), 1) : Unit × Γ))
    simpa using h
  rintro ⟨⟨⟩, g⟩ ⟨⟨⟩, g'⟩ h
  exact Prod.ext rfl (mul_left_cancel ((key g).symm.trans ((congrArg Prod.snd h).trans (key g'))))

omit [DiscreteTopology Γ] in
/-- Test (FQ p. 4): the identity is a morphism, so every bundle is equivalent to itself.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem equivalent_refl (P : PrincipalBundle.{0} Γ M) : Equivalent P P := ⟨𝟙 P⟩

/-- Characterisation: `P` is equivalent to (receives a morphism from) the trivial bundle iff it has
a global section. Catches equivalence by bundle maps over arbitrary base maps.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem equivalent_trivialBundle_iff (P : PrincipalBundle.{0} Γ M) :
    Equivalent (trivialBundle M) P ↔ ∃ s : C(M, P.E), ∀ m, P.proj (s m) = m := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(Hom.toFun f).comp ⟨fun m => (m, (1 : Γ)), by fun_prop⟩,
      fun m => Hom.proj_comp f (m, 1)⟩
  · rintro ⟨s, hs⟩
    refine ⟨Hom.mk ⟨fun x : M × Γ => op x.2 • s x.1,
      (continuous_op.comp continuous_snd).smul (s.continuous.comp continuous_fst)⟩
      (fun x => (P.proj_smul _ _).trans (hs x.1)) (fun g x => ?_)⟩
    change op (x.2 * g.unop) • s x.1 = g • op x.2 • s x.1
    rw [← mul_smul, op_mul, op_unop]

/-- Non-instance: the double covering of the circle `ℝ / ℤ` by itself, `t ↦ 2t`, is a principal
`ℤ/2`-bundle that is not equivalent to the trivial bundle `S¹ × ℤ/2`, since a morphism from the
trivial bundle would give a continuous section of the doubling map. It does receive maps of
bundles from the trivial bundle over the constant maps of the circle, so equivalence by bundle
maps over arbitrary base maps is excluded.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem not_equivalent_trivialBundle_circleDouble :
    ¬ Equivalent (trivialBundle UnitAddCircle) circleDouble := fun h => by
  obtain ⟨s, hs⟩ := (equivalent_trivialBundle_iff circleDouble).1 h
  exact not_exists_continuous_section_two_nsmul ⟨s, s.continuous, hs⟩

/-- Property (FQ p. 4): every morphism of bundles is invertible, its inverse being again a
morphism.  The map of total spaces is a bijection on every fibre and a local homeomorphism over
the base.  It fails for maps of total spaces over the base that ignore the action.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem exists_inverse_hom [Finite Γ] {P Q : PrincipalBundle.{0} Γ M} (f : P ⟶ Q) :
    ∃ g : Q ⟶ P, f ≫ g = 𝟙 P ∧ g ≫ f = 𝟙 Q := by
  have hinj : Function.Injective (Hom.toFun f) := fun p q h => by
    obtain ⟨g, rfl⟩ := P.exists_smul_eq
      ((Hom.proj_comp f p).symm.trans ((congrArg Q.proj h).trans (Hom.proj_comp f q)))
    rw [Hom.map_smul] at h
    rw [Q.eq_one_of_smul_eq h.symm, op_one, one_smul]
  have hsurj : Function.Surjective (Hom.toFun f) := fun y => by
    obtain ⟨p, hp⟩ := P.surjective_proj (Q.proj y)
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (p := Hom.toFun f p) (q := y)
      ((Hom.proj_comp f p).trans hp)
    exact ⟨op g • p, (Hom.map_smul f _ _).trans hg⟩
  have hcomp : IsLocalHomeomorph (Q.proj ∘ Hom.toFun f) := by
    rw [show Q.proj ∘ Hom.toFun f = P.proj from funext (Hom.proj_comp f)]
    exact (isCoveringMap_proj P).isLocalHomeomorph
  have hloc : IsLocalHomeomorph (Hom.toFun f) :=
    IsLocalHomeomorph.of_comp hcomp (isCoveringMap_proj Q).isLocalHomeomorph
      (Hom.toFun f).continuous
  let e := hloc.toHomeomorphOfBijective ⟨hinj, hsurj⟩
  have he : ∀ q, Hom.toFun f (e.symm q) = q := e.apply_symm_apply
  let g : Q ⟶ P := Hom.mk ⟨e.symm, e.symm.continuous⟩
    (fun q => (Hom.proj_comp f (e.symm q)).symm.trans (congrArg Q.proj (he q)))
    (fun a q => hinj ((he _).trans
      ((congrArg (a • ·) (he q).symm).trans (Hom.map_smul f a _).symm)))
  refine ⟨g, Hom.ext (ContinuousMap.ext fun p => ?_), Hom.ext (ContinuousMap.ext fun q => he q)⟩
  exact hinj (he _)

/-- Property (FQ p. 4): equivalence of bundles is symmetric, and two bundles are equivalent iff
they are isomorphic.  It fails for equivalence by non-equivariant maps over the base.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem equivalent_symm [Finite Γ] {P Q : PrincipalBundle.{0} Γ M} (h : Equivalent P Q) :
    Equivalent Q P :=
  h.elim fun f => (exists_inverse_hom f).elim fun g _ => ⟨g⟩

/-- Property: two bundles are equivalent iff they are isomorphic in the category of bundles.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem equivalent_iff_isIsomorphic [Finite Γ] (P Q : PrincipalBundle.{0} Γ M) :
    Equivalent P Q ↔ IsIsomorphic P Q :=
  ⟨fun ⟨f⟩ => (exists_inverse_hom f).elim fun g hg => ⟨⟨f, g, hg.1, hg.2⟩⟩,
    fun ⟨e⟩ => ⟨e.hom⟩⟩

/-- Example (FQ p. 4): on `S¹ × ℤ/2`, with `S¹ = ℝ / ℤ`, the map `(z, g) ↦ (z², g)`, here
`(t, g) ↦ (t + t, g)`, is a map of bundles over the squaring of the circle and is not a morphism.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem exists_bundleMap_square :
    ∃ φ : BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) UnitAddCircle)
        (trivialBundle UnitAddCircle),
      (∀ x : UnitAddCircle × Multiplicative (ZMod 2), φ.toFun x = (x.1 + x.1, x.2)) ∧
      (∀ t, φ.baseMap t = t + t) ∧
      ¬ ∃ f : trivialBundle (Γ := Multiplicative (ZMod 2)) UnitAddCircle ⟶
          trivialBundle UnitAddCircle, Hom.toFun f = φ.toFun := by
  refine ⟨{ toFun := ⟨fun x : UnitAddCircle × Multiplicative (ZMod 2) => (x.1 + x.1, x.2), by
              fun_prop⟩
            baseMap := ⟨fun t => t + t, by fun_prop⟩
            proj_comp := fun _ => rfl
            map_smul := fun _ _ => rfl }, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨f, hf⟩
  have h := Hom.proj_comp f (circleHalf, (1 : Multiplicative (ZMod 2)))
  rw [hf] at h
  change circleHalf + circleHalf = circleHalf at h
  exact circleHalf_ne_zero (add_eq_left.1 h)

/-- `C(M, Γ) ≃ Aut(M × Γ)`, `f ↦ ((m, h) ↦ (m, f m * h))`. -/
def gaugeEquiv : C(M, Γ) ≃ Aut (trivialBundle (Γ := Γ) M) where
  toFun f :=
    { hom := Hom.mk ⟨fun x : M × Γ => (x.1, f x.1 * x.2), by fun_prop⟩ (fun _ => rfl)
        (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)
      inv := Hom.mk ⟨fun x : M × Γ => (x.1, (f x.1)⁻¹ * x.2), by fun_prop⟩ (fun _ => rfl)
        (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)
      hom_inv_id := Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (inv_mul_cancel_left _ _))
      inv_hom_id := Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (mul_inv_cancel_left _ _)) }
  invFun α := ⟨fun m => (Hom.toFun α.hom ((m, 1) : M × Γ)).2,
    continuous_snd.comp ((Hom.toFun α.hom).continuous.comp (continuous_id.prodMk continuous_const))⟩
  left_inv f := ContinuousMap.ext fun m => mul_one (f m)
  right_inv α := Iso.ext <| Hom.ext <| ContinuousMap.ext fun x => by
    have h := (congrArg (Hom.toFun α.hom)
      (Prod.ext rfl (one_mul x.2).symm : x = ((x.1, 1 * x.2) : M × Γ))).trans
      (Hom.map_smul α.hom (op x.2) ((x.1, 1) : M × Γ))
    exact Prod.ext (Hom.proj_comp α.hom x).symm (congrArg Prod.snd h).symm

/-- The trivial bundle `pt × Γ` over a point has `|Γ|` automorphisms. -/
theorem natCard_aut_trivialBundle_punit :
    Nat.card (Aut (trivialBundle (Γ := Γ) PUnit)) = Nat.card Γ := by
  rw [← Nat.card_congr gaugeEquiv, Nat.card_congr ContinuousMap.equivFnOfDiscrete, Nat.card_fun]
  simp

/-- The trivial bundle `Bool × Γ` over two points has `|Γ|²` automorphisms, one
element of `Γ` for each component of the base. -/
theorem natCard_aut_trivialBundle_bool :
    Nat.card (Aut (trivialBundle (Γ := Γ) Bool)) = Nat.card Γ ^ 2 := by
  rw [← Nat.card_congr gaugeEquiv, Nat.card_congr ContinuousMap.equivFnOfDiscrete, Nat.card_fun]
  simp

/-- Test (FQ (2.1)): an object without non-trivial automorphisms has mass `1`.
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem autMass_eq_one_of_subsingleton {C : Type*} [Category C] (x : C) [Subsingleton (Aut x)] :
    autMass x = 1 := by
  rw [autMass, ENat.card_eq_one_iff_unique.2 ⟨uniqueOfSubsingleton 1⟩]
  simp

/-- The trivial bundle over a point has mass `1/|Γ|`. Catches the unweighted `#Aut`
and the counting measure (`1`).
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem autMass_trivialBundle_punit [Finite Γ] :
    autMass (trivialBundle (Γ := Γ) PUnit) = (Nat.card Γ : ℝ≥0∞)⁻¹ := by
  have : Finite (Aut (trivialBundle (Γ := Γ) PUnit)) :=
    Finite.of_equiv _ (ContinuousMap.equivFnOfDiscrete.symm.trans gaugeEquiv)
  rw [autMass, ENat.card_eq_coe_natCard, natCard_aut_trivialBundle_punit,
    ENat.toENNReal_coe]

/-- Characterisation (FQ (2.1): `µ` descends to classes): the mass of a class is the mass of any
representative. Catches the counting measure on classes.
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem isoClassMass_mk {C : Type*} [Category C] (x : C) :
    isoClassMass (Quotient.mk (isIsomorphicSetoid C) x) = autMass x := by
  obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid C) x
  simp only [isoClassMass, autMass, ENat.card_congr (Iso.conjAut e).toEquiv]

/-- The automorphisms of the one object of the one-object groupoid of a group `G` are the
elements of `G`. -/
def autSingleObjEquiv (G : Type) [Group G] : Aut (SingleObj.star G) ≃ G where
  toFun a := a.hom
  invFun g :=
    { hom := g
      inv := (g⁻¹ : G)
      hom_inv_id := inv_mul_cancel g
      inv_hom_id := mul_inv_cancel g }
  left_inv _ := Iso.ext rfl
  right_inv _ := rfl

/-- Value (the mass formula for `BG`): the one isomorphism class of the one-object groupoid of a
finite group `G` has mass `1/|G|`. The counting measure on classes (value `1`) and the
unweighted number of automorphisms (value `|G|`) are excluded.
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem isoClassMass_singleObj (G : Type) [Group G] [Finite G] :
    isoClassMass (Quotient.mk (isIsomorphicSetoid (SingleObj G)) (SingleObj.star G)) =
      (Nat.card G : ℝ≥0∞)⁻¹ := by
  have : Finite (Aut (SingleObj.star G)) := Finite.of_equiv _ (autSingleObjEquiv G).symm
  rw [isoClassMass_mk, autMass, ENat.card_eq_coe_natCard, Nat.card_congr (autSingleObjEquiv G),
    ENat.toENNReal_coe]

/-- Degenerate case (FQ p. 9: automorphisms of `⟨P, θ⟩` are trivial over components with boundary):
when the boundary is all of `M`, `⟨P, θ⟩` has no non-trivial automorphisms (mass `1`). Catches
morphisms not required to satisfy `θ' = θ ∘ ϕ|_S`.
Catalogue: qt-def-category-of-bundles-over-m-with-a-specified-boundary-isomorp. -/
theorem subsingleton_aut_bunRel_univ (Q : Bun Γ (Set.univ : Set M))
    (x : BunRel Γ Set.univ Q) : Subsingleton (Aut x) := by
  suffices h : ∀ γ : Aut x, γ = 1 from ⟨fun α β => (h α).trans (h β).symm⟩
  intro γ
  have h : (restrictFunctor (F := Γ) (Set.univ : Set M)).core.map γ.hom.left = 𝟙 _ :=
    (cancel_mono x.hom).1 (by simp)
  refine Iso.ext (CostructuredArrow.hom_ext _ _ (Core.hom_ext (Hom.ext
    (ContinuousMap.ext fun p => ?_))))
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg (fun φ => Hom.toFun φ.iso.hom) h)
    ⟨p, Set.mem_univ _⟩)

/-- Degenerate case (FQ p. 9, `∂M = ∅`: the boundary condition is vacuous): over `pt` with
`S = ∅`, the object `⟨pt × Γ, θ⟩` has `|Γ|` automorphisms, those of `pt × Γ` in `BunΓ(pt)`.
Catches a `C_M(Q)` with only identity morphisms, or one ignoring automorphisms away from `S`.
Catalogue: qt-def-category-of-bundles-over-m-with-a-specified-boundary-isomorp. -/
theorem natCard_aut_bunRel_empty_punit :
    Nat.card (Aut (CostructuredArrow.mk (𝟙 ((restrictFunctor (F := Γ) (∅ : Set PUnit)).core.obj
      ⟨trivialBundle PUnit⟩)) : BunRel Γ (∅ : Set PUnit) _)) = Nat.card Γ := by
  rw [← natCard_aut_trivialBundle_punit (Γ := Γ)]
  refine Nat.card_congr
    { toFun := fun γ => γ.hom.left.iso
      invFun := fun α => CostructuredArrow.isoMk (Core.isoMk α)
        (Core.hom_ext (Hom.ext (ContinuousMap.ext fun p => (p.2 : False).elim)))
      left_inv := fun γ => Iso.ext (CostructuredArrow.hom_ext _ _ (Core.hom_ext rfl))
      right_inv := fun α => Iso.ext rfl }

/-- The bundle map out of the empty bundle over `Empty`. -/
def BundleMap.ofEmpty {B : Type} [TopologicalSpace B] (P : PrincipalBundle.{0} Γ B) :
    BundleMap (trivialBundle (Γ := Γ) Empty) P :=
  ⟨⟨fun q => q.1.elim, continuous_of_discreteTopology⟩, ⟨fun e => e.elim,
    continuous_of_discreteTopology⟩, fun q => q.1.elim, fun _ q => q.1.elim⟩

/-- Degenerate case: cutting along nothing (`N = ∅`) and gluing back by the identity of `M`
returns the same bundle, `g_Q[⟨P, θ⟩] = [P]`. Catches a graph demanding every witness.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem gluingRel_id_ofEmpty {S : Set M} {Q₂ : Bun Γ S} (x : BunRel Γ S Q₂) :
    GluingRel (ContinuousMap.id M) (BundleMap.ofEmpty Q₂.of) (BundleMap.ofEmpty Q₂.of)
      (Quotient.mk _ x) (Quotient.mk _ x.left) := by
  refine ⟨x, x.left, ⟨ContinuousMap.id _, ContinuousMap.id M, fun _ => rfl, fun _ _ => rfl⟩,
    rfl, rfl, ?_⟩
  refine ⟨rfl, Topology.IsQuotientMap.id, fun p p' => ?_⟩
  simp

/-- Non-instance: with nothing to identify (`N = ∅`), `Bool × Γ` does not glue onto a point: any
bundle map to `pt × Γ` identifies points of the two sheets. Catches a gluing that only asks the
identified points to agree, not that nothing else is identified.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem not_isGluing_bool_punit
    (Φ : BundleMap (trivialBundle (Γ := Γ) Bool) (trivialBundle (Γ := Γ) PUnit)) :
    ¬ IsGluing (ContinuousMap.const Bool PUnit.unit)
      (BundleMap.ofEmpty ((restrictFunctor (F := Γ) (∅ : Set Bool)).core.obj
        ⟨trivialBundle Bool⟩).of) (BundleMap.ofEmpty _)
      (CostructuredArrow.mk (𝟙 _)) ⟨trivialBundle PUnit⟩ Φ := by
  rintro ⟨-, -, h⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (Φ.toFun (false, 1)).2⁻¹ * (Φ.toFun (true, 1)).2 := ⟨_, rfl⟩
  have key : Φ.toFun (false, c) = Φ.toFun (true, 1) := by
    refine ((congrArg Φ.toFun
      (Prod.ext rfl (one_mul c).symm : ((false, c) : Bool × Γ) = (false, 1 * c))).trans
      (Φ.map_smul (op c) (false, 1))).trans (Prod.ext (Subsingleton.elim _ _) ?_)
    change (Φ.toFun (false, 1)).2 * c = _
    rw [hc]
    exact mul_inv_cancel_left _ _
  rcases (h _ _).1 key with h' | ⟨q, -⟩
  · exact Bool.false_ne_true (congrArg Prod.fst h')
  · exact q.1.elim

namespace CutPlumbing

/-- Every point of the base of a principal bundle has a point of the total space over it. -/
theorem exists_proj_eq {G B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle.{0} G B) (b : B) : ∃ p, P.proj p = b := by
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact ⟨e.toOpenPartialHomeomorph.symm (b, 1), e.proj_symm_apply' hb⟩

/-- For the trivial group, the projection of a principal bundle is injective. -/
theorem proj_injective_unit {B : Type} [TopologicalSpace B] (P : PrincipalBundle.{0} Unit B) :
    Function.Injective P.proj := by
  intro p p' h
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have hp' : p' ∈ e.source := e.mem_source.2 (h ▸ hb)
  exact e.toOpenPartialHomeomorph.injOn hp hp'
    (Prod.ext ((e.coe_fst hp).trans (h.trans (e.coe_fst hp').symm)) (Subsingleton.elim _ _))

/-- Two pairs of distinct booleans are the same pair, in one order or the other. -/
theorem bool_pair {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  revert a b c d; decide

/-- Two points of one fibre differ by the action. -/
theorem exists_op_smul_eq {G B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle.{0} G B) {p q : P.E} (h : P.proj p = P.proj q) :
    ∃ g : G, op g • p = q := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have hq : q ∈ e.source := e.mem_source.2 (h ▸ hb)
  have hs : op ((e p).2⁻¹ * (e q).2) • p ∈ e.source :=
    e.mem_source.2 (by rw [P.proj_smul]; exact hb)
  have : e (op ((e p).2⁻¹ * (e q).2) • p) = e q :=
    Prod.ext (by rw [e.coe_fst hs, e.coe_fst hq, P.proj_smul, h])
      (by rw [he p hp, mul_inv_cancel_left])
  exact ⟨_, e.injOn hs hq this⟩

/-- The action is free, `op g • p = op g' • p` only for `g = g'`. -/
theorem eq_of_op_smul_eq {G B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle.{0} G B) {g g' : G} {p : P.E} (h : op g • p = op g' • p) : g = g' := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have h1 := he p (e.mem_source.2 hb) g
  have h2 := he p (e.mem_source.2 hb) g'
  rw [h, h2] at h1
  exact (mul_left_cancel h1).symm

/-- Over a discrete base with a discrete group, the total space is discrete. -/
theorem discreteTopology_E {G B : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace B] [DiscreteTopology B] (P : PrincipalBundle.{0} G B) :
    DiscreteTopology P.E := by
  refine discreteTopology_iff_isOpen_singleton.2 fun p => ?_
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.2 hb
  have ho := e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_discrete {e p})
  convert ho using 1
  ext p'
  refine ⟨fun h => ?_, fun ⟨hp', h⟩ => e.injOn hp' hp h⟩
  rw [Set.mem_singleton_iff.1 h]
  exact ⟨hp, rfl⟩

/-- A bundle over a point with a discrete group is isomorphic to the trivial one. -/
theorem nonempty_iso_trivialBundle_unit {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (P : PrincipalBundle.{0} G Unit) :
    Nonempty (P ≅ trivialBundle Unit) := by
  have := discreteTopology_E P
  obtain ⟨p₀, -⟩ := exists_proj_eq P ()
  choose τ hτ using fun p : P.E => exists_op_smul_eq P (p := p₀) (q := p) (Subsingleton.elim _ _)
  have hτs (g : G) : τ (op g • p₀) = g := eq_of_op_smul_eq P (hτ _)
  refine ⟨⟨⟨⟨fun p => ((), τ p), continuous_of_discreteTopology⟩, fun _ => rfl, fun h p => ?_⟩,
    ⟨⟨fun x => op x.2 • p₀, continuous_of_discreteTopology⟩, fun _ => rfl, fun h x => ?_⟩,
    ?_, ?_⟩⟩
  · refine Prod.ext rfl (eq_of_op_smul_eq P ((hτ _).trans ?_))
    change h • p = op (τ p * h.unop) • p₀
    rw [op_mul, mul_smul, hτ]
    rfl
  · change op (x.2 * h.unop) • p₀ = h • op x.2 • p₀
    rw [op_mul, mul_smul]
    rfl
  · exact Hom.ext (ContinuousMap.ext fun p => hτ p)
  · exact Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (hτs x.2))

/-- Any two bundles over a point with a discrete group have the same class. -/
theorem bun_unit_class_eq {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (b b' : Quotient (isIsomorphicSetoid (Bun G Unit))) : b = b' := by
  induction b using Quotient.inductionOn with | h P => ?_
  induction b' using Quotient.inductionOn with | h P' => ?_
  obtain ⟨α⟩ := nonempty_iso_trivialBundle_unit P.of
  obtain ⟨β⟩ := nonempty_iso_trivialBundle_unit P'.of
  exact Quotient.sound ⟨Core.isoMk (α ≪≫ β.symm)⟩

end CutPlumbing

/-- Degenerate case (FQ (2.3), ⸢on equivalence classes⸣, `Γ` trivial): cutting a point into two
(`X = Bool = S`, `N = M = pt`), every cut datum `ι₁, ι₂` glues every class: each
`[⟨P^cut, θ⟩]` has a glued `[P]`. With `Γ` trivial it sees base maps only; the case `Γ = ℤ/2`
is `gluingRelOnCut_existsUnique_bool_zmod2`.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem gluingRelOnCut_total_bool_punit (Q : PrincipalBundle.{0} Unit Unit)
    (Q₂ : Bun Unit (Set.univ : Set Bool)) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (hcut : IsCutGluing (ContinuousMap.const Bool ()) ι₁ ι₂)
    (a : Quotient (isIsomorphicSetoid (BunRel Unit Set.univ Q₂))) :
    ∃ b, GluingRelOnCut hcut a b := by
  induction a using Quotient.inductionOn with | h x => ?_
  obtain ⟨-, -, -, -, hdisj, -⟩ := hcut
  let P : Bun Unit Unit := ⟨trivialBundle Unit⟩
  let Φ : BundleMap x.left.of P.of :=
    ⟨⟨fun _ => ((), 1), continuous_const⟩, ContinuousMap.const Bool (), fun _ => rfl,
      fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨Quotient.mk _ P, x, P, Φ, rfl, rfl, rfl, ?_, fun p p' => ?_⟩
  · obtain ⟨p, -⟩ := CutPlumbing.exists_proj_eq x.left.of false
    exact IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) Φ.toFun.continuous
      (fun _ => ⟨p, Subsingleton.elim _ _⟩)
  refine iff_of_true (Subsingleton.elim _ _) ?_
  by_cases hpp : x.left.of.proj p = x.left.of.proj p'
  · exact Or.inl (CutPlumbing.proj_injective_unit _ hpp)
  obtain ⟨q, -⟩ := CutPlumbing.exists_proj_eq Q ()
  have hproj (ι : BundleMap Q Q₂.of) :
      x.left.of.proj (Hom.toFun x.hom.iso.inv (ι.toFun q)).1 = (ι.baseMap (Q.proj q)).1 :=
    congrArg Subtype.val ((Hom.proj_comp x.hom.iso.inv (ι.toFun q)).trans (ι.proj_comp q))
  have hne : (ι₁.baseMap (Q.proj q)).1 ≠ (ι₂.baseMap (Q.proj q)).1 := fun h =>
    Set.disjoint_left.1 hdisj ⟨_, rfl⟩ ⟨Q.proj q, (Subtype.ext h).symm⟩
  refine Or.inr ⟨q, ?_⟩
  rcases CutPlumbing.bool_pair hpp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨CutPlumbing.proj_injective_unit _ (h1.trans (hproj ι₁).symm),
      CutPlumbing.proj_injective_unit _ (h2.trans (hproj ι₂).symm)⟩
  · exact Or.inr ⟨CutPlumbing.proj_injective_unit _ (h1.trans (hproj ι₂).symm),
      CutPlumbing.proj_injective_unit _ (h2.trans (hproj ι₁).symm)⟩

/-- Instance (FQ p. 9, a point cut into two): `X = Bool = S`, `N = M = pt`, `Γ` trivial, `ι₁, ι₂`
over the two points, `c` the map to the point, is cut data. Catches a predicate never satisfied.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem isCutGluing_bool_punit :
    IsCutGluing (ContinuousMap.const Bool ())
      (⟨⟨fun q => ⟨(false, q.2), True.intro⟩, by fun_prop⟩,
        ContinuousMap.const Unit ⟨false, True.intro⟩, fun _ => rfl, fun _ _ => rfl⟩ :
          BundleMap (trivialBundle (Γ := Unit) Unit)
          ((restrictFunctor (F := Unit) (Set.univ : Set Bool)).core.obj ⟨trivialBundle Bool⟩).of)
      ⟨⟨fun q => ⟨(true, q.2), True.intro⟩, by fun_prop⟩,
        ContinuousMap.const Unit ⟨true, True.intro⟩, fun _ => rfl, fun _ _ => rfl⟩ := by
  refine ⟨inferInstance, isClosed_univ,
    .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun _ _ _ => rfl)
      (fun _ _ => isOpen_discrete _),
    .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun _ _ _ => rfl)
      (fun _ _ => isOpen_discrete _), ?_, ?_,
    IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) (ContinuousMap.continuous _)
      (fun _ => ⟨false, rfl⟩), ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact Bool.noConfusion (congrArg Subtype.val h)
  · ext ⟨x, hx⟩
    cases x
    · exact iff_of_true (Or.inl ⟨(), rfl⟩) True.intro
    · exact iff_of_true (Or.inr ⟨(), rfl⟩) True.intro
  · intro x x'
    refine iff_of_true rfl ?_
    cases x <;> cases x'
    · exact Or.inl rfl
    · exact Or.inr ⟨(), Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨(), Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl

/-- Non-instance (FQ p. 9: the two copies of `N` are disjoint): over `X = Bool = S`, `N = Bool`
with `ι₁` over the identity and `ι₂` over negation, all else holds but the images meet. Catches a
predicate without disjoint images.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem not_isCutGluing_bool_bool_id_not (Q : PrincipalBundle.{0} Unit Bool)
    (Q₂ : Bun Unit (Set.univ : Set Bool)) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (h₁ : ∀ n, (ι₁.baseMap n).1 = n) (h₂ : ∀ n, (ι₂.baseMap n).1 = !n) :
    ¬ IsCutGluing (ContinuousMap.const Bool ()) ι₁ ι₂ := by
  rintro ⟨-, -, -, -, hdisj, -⟩
  exact Set.disjoint_left.1 hdisj ⟨false, rfl⟩ ⟨true, Subtype.ext ((h₂ true).trans (h₁ false).symm)⟩

/-- Non-instance (FQ (2.3): `M` is `M^cut` with the two copies of `N` identified): the identity of
`Bool` does not identify the two copies of `pt`, though all else holds. Catches a predicate
without the identification by `c`.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem not_isCutGluing_bool_id (Q : PrincipalBundle.{0} Unit Unit)
    (Q₂ : Bun Unit (Set.univ : Set Bool)) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (h₁ : ∀ n, (ι₁.baseMap n).1 = false) (h₂ : ∀ n, (ι₂.baseMap n).1 = true) :
    ¬ IsCutGluing (ContinuousMap.id Bool) ι₁ ι₂ := by
  rintro ⟨-, -, -, -, -, -, -, hc⟩
  exact Bool.false_ne_true ((hc false true).2 (Or.inr ⟨(), Or.inl ⟨(h₁ ()).symm, (h₂ ()).symm⟩⟩))

/-- Non-instance (FQ p. 9: `∂M^cut = ∂M ⊔ N ⊔ -N`, and `C̄_M` has no boundary condition): in
`X = S = Fin 3` with the copies of `pt` at `0` and `1`, glued by `c = (· = 2)`, all holds but the
point `2` of `S` lies on neither copy. Catches a predicate without the covering of `S`.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem not_isCutGluing_fin_three (Q : PrincipalBundle.{0} Unit Unit)
    (Q₂ : Bun Unit (Set.univ : Set (Fin 3))) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (h₁ : ∀ n, (ι₁.baseMap n).1 = 0) (h₂ : ∀ n, (ι₂.baseMap n).1 = 1) :
    ¬ IsCutGluing
      (⟨fun x : Fin 3 => decide (x = 2), continuous_of_discreteTopology⟩ : C(Fin 3, Bool))
      ι₁ ι₂ := by
  rintro ⟨-, -, -, -, -, hcover, -⟩
  have h2 : (⟨2, True.intro⟩ : (Set.univ : Set (Fin 3))) ∈
      Set.range ι₁.baseMap ∪ Set.range ι₂.baseMap :=
    hcover ▸ True.intro
  rcases h2 with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact absurd ((h₁ n).symm.trans (congrArg Subtype.val hn)) (by decide)
  · exact absurd ((h₂ n).symm.trans (congrArg Subtype.val hn)) (by decide)

/-- Non-instance (FQ (2.3): `c` is the gluing map onto `M`): the constant map `Bool → Bool` at
`false` identifies exactly the two copies of `pt` but misses `true`, so it is not a quotient map,
whatever `ι₁, ι₂`. Catches a predicate without the quotient-map clause.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem not_isCutGluing_bool_const_false (Q : PrincipalBundle.{0} Unit Unit)
    (Q₂ : Bun Unit (Set.univ : Set Bool)) (ι₁ ι₂ : BundleMap Q Q₂.of) :
    ¬ IsCutGluing (ContinuousMap.const Bool false) ι₁ ι₂ := by
  rintro ⟨-, -, -, -, -, -, hc, -⟩
  obtain ⟨x, hx⟩ := hc.surjective true
  exact Bool.false_ne_true hx

/-- Characterisation (FQ (2.3), `g_Q` a map ⸢on equivalence classes⸣): cutting a point into two
(`X = Bool = S`, `N = M = pt`) with `Γ = ℤ/2`, for every cut datum `ι₁, ι₂` each class
`[⟨P^cut, θ⟩]` glues to exactly one class `[P]`: the graph is total and functional there.
Functional is automatic here: C̄_pt has one class (`CutPlumbing.bun_unit_class_eq`); only
totality tests the cut data. Uniqueness is automatic here: `C̄_pt` has one class.
Catches cut data left free: with `ι₁ = ι₂` nothing glues.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem gluingRelOnCut_existsUnique_bool_zmod2
    (Q : PrincipalBundle.{0} (Multiplicative (ZMod 2)) Unit)
    (Q₂ : Bun (Multiplicative (ZMod 2)) (Set.univ : Set Bool)) (ι₁ ι₂ : BundleMap Q Q₂.of)
    (hcut : IsCutGluing (ContinuousMap.const Bool ()) ι₁ ι₂)
    (a : Quotient (isIsomorphicSetoid (BunRel (Multiplicative (ZMod 2)) Set.univ Q₂))) :
    ∃! b, GluingRelOnCut hcut a b := by
  induction a using Quotient.inductionOn with | h x => ?_
  obtain ⟨b, hb⟩ : ∃ b, GluingRelOnCut hcut (Quotient.mk _ x) b := by
    obtain ⟨-, -, -, -, hdisj, -⟩ := hcut
    have := CutPlumbing.discreteTopology_E x.left.of
    obtain ⟨q₀, -⟩ := CutPlumbing.exists_proj_eq Q ()
    let a : Q.E → x.left.of.E := fun q => (Hom.toFun x.hom.iso.inv (ι₁.toFun q)).1
    let b : Q.E → x.left.of.E := fun q => (Hom.toFun x.hom.iso.inv (ι₂.toFun q)).1
    have ha (g : Multiplicative (ZMod 2)) (q : Q.E) : a (op g • q) = op g • a q := by
      simp only [a]
      rw [ι₁.map_smul, Hom.map_smul]
      rfl
    have hb (g : Multiplicative (ZMod 2)) (q : Q.E) : b (op g • q) = op g • b q := by
      simp only [b]
      rw [ι₂.map_smul, Hom.map_smul]
      rfl
    have hproj (ι : BundleMap Q Q₂.of) (q : Q.E) :
        x.left.of.proj (Hom.toFun x.hom.iso.inv (ι.toFun q)).1 = (ι.baseMap (Q.proj q)).1 :=
      congrArg Subtype.val ((Hom.proj_comp x.hom.iso.inv (ι.toFun q)).trans (ι.proj_comp q))
    have hne : x.left.of.proj (a q₀) ≠ x.left.of.proj (b q₀) := by
      simp only [a, b]
      rw [hproj, hproj]
      exact fun h => Set.disjoint_left.1 hdisj ⟨_, rfl⟩ ⟨Q.proj q₀, (Subtype.ext h).symm⟩
    have hsheet (p : x.left.of.E) : x.left.of.proj p = x.left.of.proj (a q₀) ∨
        x.left.of.proj p = x.left.of.proj (b q₀) := by
      revert hne
      generalize x.left.of.proj (a q₀) = u
      generalize x.left.of.proj (b q₀) = v
      generalize x.left.of.proj p = w
      revert u v w
      decide
    have hcoord (p : x.left.of.E) :
        ∃ g : Multiplicative (ZMod 2), op g • a q₀ = p ∨ op g • b q₀ = p := by
      rcases hsheet p with h | h
      · exact (CutPlumbing.exists_op_smul_eq _ h.symm).imp fun _ => Or.inl
      · exact (CutPlumbing.exists_op_smul_eq _ h.symm).imp fun _ => Or.inr
    choose τ hτ using hcoord
    have huniq {p : x.left.of.E} {g : Multiplicative (ZMod 2)}
        (h : op g • a q₀ = p ∨ op g • b q₀ = p) : τ p = g := by
      rcases hτ p with h' | h' <;> rcases h with h | h
      · exact CutPlumbing.eq_of_op_smul_eq _ (h'.trans h.symm)
      · exact absurd (((x.left.of.proj_smul _ _).symm.trans (congrArg _ (h'.trans h.symm))).trans
          (x.left.of.proj_smul _ _)) hne
      · exact absurd (((x.left.of.proj_smul _ _).symm.trans (congrArg _ (h.trans h'.symm))).trans
          (x.left.of.proj_smul _ _)) hne
      · exact CutPlumbing.eq_of_op_smul_eq _ (h'.trans h.symm)
    have hτsmul (h : (Multiplicative (ZMod 2))ᵐᵒᵖ) (p : x.left.of.E) :
        τ (h • p) = τ p * h.unop := by
      refine huniq ?_
      simp only [op_mul, mul_smul, op_unop]
      exact (hτ p).imp (congrArg (h • ·)) (congrArg (h • ·))
    let P : Bun (Multiplicative (ZMod 2)) Unit := ⟨trivialBundle Unit⟩
    let Φ : BundleMap x.left.of P.of :=
      ⟨⟨fun p => ((), τ p), continuous_of_discreteTopology⟩, ContinuousMap.const Bool (),
        fun _ => rfl, fun h p => Prod.ext rfl (hτsmul h p)⟩
    refine ⟨Quotient.mk _ P, x, P, Φ, rfl, rfl, rfl, ?_, fun p p' => ⟨fun h => ?_, ?_⟩⟩
    · exact IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) Φ.toFun.continuous
        (fun y => ⟨op y.2 • a q₀, Prod.ext rfl (huniq (Or.inl rfl))⟩)
    · have h : τ p = τ p' := congrArg Prod.snd h
      rcases hτ p with hp | hp <;> rcases hτ p' with hp' | hp'
      · exact Or.inl (hp.symm.trans (h ▸ hp'))
      · refine Or.inr ⟨op (τ p) • q₀, Or.inl ⟨?_, ?_⟩⟩
        · exact hp.symm.trans (ha _ _).symm
        · show p' = b (op (τ p) • q₀)
          rw [hb, h]
          exact hp'.symm
      · refine Or.inr ⟨op (τ p) • q₀, Or.inr ⟨?_, ?_⟩⟩
        · exact hp.symm.trans (hb _ _).symm
        · show p' = a (op (τ p) • q₀)
          rw [ha, h]
          exact hp'.symm
      · exact Or.inl (hp.symm.trans (h ▸ hp'))
    · rintro (rfl | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · rfl
      all_goals
        obtain ⟨g, rfl⟩ :=
          CutPlumbing.exists_op_smul_eq Q (p := q₀) (q := q) (Subsingleton.elim _ _)
        have e := (huniq (p := a (op g • q₀)) (g := g) (Or.inl (ha g q₀).symm)).trans
          (huniq (p := b (op g • q₀)) (g := g) (Or.inr (hb g q₀).symm)).symm
        first | exact Prod.ext rfl e | exact Prod.ext rfl e.symm
  exact ⟨b, hb, fun b' _ => CutPlumbing.bun_unit_class_eq b' b⟩
/-- Characterisation (FQ (2.3), the gluing `θ1 = θ2`): the point cut with `Γ = ℤ/2` and `ι₂` the
inclusion over `true` twisted by the non-trivial automorphism `q ↦ g q` of `Q = pt × Γ`, `g ≠ 1`,
is cut data; `⟨Bool × Γ, id⟩` glues along it, and every gluing identifies `(false, 1)` with
`(true, g)` and not with `(true, 1)`: the gluing map sees `ι₂`, not only its base map; the glued
class cannot (one class over a point).
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem isGluing_twisted_bool_zmod2 :
    IsCutGluing (ContinuousMap.const Bool ())
      (⟨⟨fun q => ⟨(false, q.2), True.intro⟩, by fun_prop⟩,
        ContinuousMap.const Unit ⟨false, True.intro⟩, fun _ => rfl, fun _ _ => rfl⟩ :
          BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Unit)
          ((restrictFunctor (F := Multiplicative (ZMod 2)) (Set.univ : Set Bool)).core.obj
            ⟨trivialBundle Bool⟩).of)
      ⟨⟨fun q => ⟨(true, Multiplicative.ofAdd 1 * q.2), True.intro⟩, by fun_prop⟩,
        ContinuousMap.const Unit ⟨true, True.intro⟩, fun _ => rfl,
        fun _ _ => Subtype.ext (Prod.ext rfl (mul_assoc _ _ _).symm)⟩ ∧
    (∃ (P : Bun (Multiplicative (ZMod 2)) Unit)
      (Φ : BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Bool) P.of),
      IsGluing (ContinuousMap.const Bool ())
        (⟨⟨fun q => ⟨(false, q.2), True.intro⟩, by fun_prop⟩,
          ContinuousMap.const Unit ⟨false, True.intro⟩, fun _ => rfl, fun _ _ => rfl⟩ :
          BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Unit)
            ((restrictFunctor (F := Multiplicative (ZMod 2)) (Set.univ : Set Bool)).core.obj
              ⟨trivialBundle Bool⟩).of)
        ⟨⟨fun q => ⟨(true, Multiplicative.ofAdd 1 * q.2), True.intro⟩, by fun_prop⟩,
          ContinuousMap.const Unit ⟨true, True.intro⟩, fun _ => rfl,
          fun _ _ => Subtype.ext (Prod.ext rfl (mul_assoc _ _ _).symm)⟩
        (CostructuredArrow.mk (𝟙 _)) P Φ) ∧
    ∀ (P : Bun (Multiplicative (ZMod 2)) Unit)
      (Φ : BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Bool) P.of),
      IsGluing (ContinuousMap.const Bool ())
        (⟨⟨fun q => ⟨(false, q.2), True.intro⟩, by fun_prop⟩,
          ContinuousMap.const Unit ⟨false, True.intro⟩, fun _ => rfl, fun _ _ => rfl⟩ :
          BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Unit)
            ((restrictFunctor (F := Multiplicative (ZMod 2)) (Set.univ : Set Bool)).core.obj
              ⟨trivialBundle Bool⟩).of)
        ⟨⟨fun q => ⟨(true, Multiplicative.ofAdd 1 * q.2), True.intro⟩, by fun_prop⟩,
          ContinuousMap.const Unit ⟨true, True.intro⟩, fun _ => rfl,
          fun _ _ => Subtype.ext (Prod.ext rfl (mul_assoc _ _ _).symm)⟩
        (CostructuredArrow.mk (𝟙 _)) P Φ →
      Φ.toFun (false, 1) = Φ.toFun (true, Multiplicative.ofAdd 1) ∧
        Φ.toFun (false, 1) ≠ Φ.toFun (true, 1) := by
  refine ⟨⟨inferInstance, isClosed_univ,
    .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun _ _ _ => rfl)
      (fun _ _ => isOpen_discrete _),
    .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun _ _ _ => rfl)
      (fun _ _ => isOpen_discrete _), ?_, ?_,
    IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) (ContinuousMap.continuous _)
      (fun _ => ⟨false, rfl⟩), ?_⟩, ?_, fun P Φ hg => ⟨hg.2.2 _ _ |>.2 ?_, fun he => ?_⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact Bool.noConfusion (congrArg Subtype.val h)
  · ext ⟨x, hx⟩
    cases x
    · exact iff_of_true (Or.inl ⟨(), rfl⟩) True.intro
    · exact iff_of_true (Or.inr ⟨(), rfl⟩) True.intro
  · intro x x'
    refine iff_of_true rfl ?_
    cases x <;> cases x'
    · exact Or.inl rfl
    · exact Or.inr ⟨(), Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨(), Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
  · refine ⟨⟨trivialBundle Unit⟩, ⟨⟨fun p => ((), cond p.1 (Multiplicative.ofAdd 1 * p.2) p.2),
      continuous_of_discreteTopology⟩, ContinuousMap.const Bool (), fun _ => rfl,
      fun g p => Prod.ext rfl ?_⟩, rfl, ?_, ?_⟩
    · obtain ⟨_ | _, k⟩ := p
      · rfl
      · exact (mul_assoc _ _ _).symm
    · exact IsOpenMap.isQuotientMap (fun _ _ => isOpen_discrete _) (ContinuousMap.continuous _)
        (fun y => ⟨(false, y.2), rfl⟩)
    · change ∀ p p' : Bool × Multiplicative (ZMod 2),
        ((), cond p.1 (Multiplicative.ofAdd 1 * p.2) p.2) =
          ((), cond p'.1 (Multiplicative.ofAdd 1 * p'.2) p'.2) ↔ p = p' ∨
          ∃ q : Unit × Multiplicative (ZMod 2),
            p = (false, q.2) ∧ p' = (true, Multiplicative.ofAdd 1 * q.2) ∨
              p = (true, Multiplicative.ofAdd 1 * q.2) ∧ p' = (false, q.2)
      decide
  · exact Or.inr ⟨((), 1), Or.inl ⟨rfl, rfl⟩⟩
  · rcases (hg.2.2 _ _).1 he with h' | ⟨q, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
    · exact Bool.false_ne_true (congrArg Prod.fst h')
    · have h1 : (1 : Multiplicative (ZMod 2)) = q.2 := congrArg Prod.snd h1
      have h2 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * q.2 :=
        congrArg Prod.snd h2
      rw [← h1] at h2
      exact absurd h2 (by decide)
    · exact Bool.false_ne_true (congrArg Prod.fst h1)

/-- Agreement (FQ p. 9, `∂M^cut = ∂M ⊔ N ⊔ -N`): on cut data the two copies of `N` are
complementary clopen parts of `S`, as components of a boundary are; Mathlib's
`Topology.IsOpenEmbedding`, `Disjoint`, `Set.range` and `Set.univ` say this as the source does.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem isClopen_range_baseMap_of_isCutGluing {X M N : Type} [TopologicalSpace X]
    [TopologicalSpace M] [TopologicalSpace N] {S : Set X} {Q₂ : Bun Γ S}
    {Q : PrincipalBundle.{0} Γ N} {c : C(X, M)} {ι₁ ι₂ : BundleMap Q Q₂.of}
    (hcut : IsCutGluing c ι₁ ι₂) :
    IsClopen (Set.range ι₁.baseMap) ∧ IsClopen (Set.range ι₂.baseMap) ∧
      Set.range ι₂.baseMap = (Set.range ι₁.baseMap)ᶜ := by
  obtain ⟨-, -, h₁, h₂, hdisj, hcov, -⟩ := hcut
  have hc : Set.range ι₂.baseMap = (Set.range ι₁.baseMap)ᶜ :=
    (IsCompl.compl_eq ⟨hdisj, codisjoint_iff.2 hcov⟩).symm
  refine ⟨⟨?_, h₁.isOpen_range⟩, ⟨?_, h₂.isOpen_range⟩, hc⟩
  · exact isOpen_compl_iff.1 (hc ▸ h₂.isOpen_range)
  · exact hc ▸ isClosed_compl_iff.2 h₁.isOpen_range

/-- Agreement (FQ p. 9: `M^cut` is a manifold, so Hausdorff, and `N ⊔ -N` is a union of
components of its closed boundary): on cut data each copy of `N` is a closed subset of `X`, and
two distinct points of `X` have disjoint open neighbourhoods; Mathlib's `IsClosed` and
`T2Space` say this as the source does.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem isClosed_image_range_baseMap_of_isCutGluing {X M N : Type} [TopologicalSpace X]
    [TopologicalSpace M] [TopologicalSpace N] {S : Set X} {Q₂ : Bun Γ S}
    {Q : PrincipalBundle.{0} Γ N} {c : C(X, M)} {ι₁ ι₂ : BundleMap Q Q₂.of}
    (hcut : IsCutGluing c ι₁ ι₂) :
    IsClosed (Subtype.val '' Set.range ι₁.baseMap) ∧
      IsClosed (Subtype.val '' Set.range ι₂.baseMap) ∧
      ∀ x x' : X, x ≠ x' → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ x' ∈ V ∧ Disjoint U V := by
  obtain ⟨h₁, h₂, -⟩ := isClopen_range_baseMap_of_isCutGluing hcut
  obtain ⟨hT, hS, -⟩ := hcut
  exact ⟨hS.isClosedMap_subtype_val _ h₁.isClosed, hS.isClosedMap_subtype_val _ h₂.isClosed,
    fun x x' h => t2_separation h⟩

/-- Agreement (FQ (2.3): `M` is `M^cut` glued): on cut data `c` is onto and a subset of `M` is
open exactly when its preimage in `X` is; Mathlib's `Topology.IsQuotientMap` says this as the
source does.
Catalogue: qt-con-gluing-map-for-bundles. -/
theorem surjective_and_isOpen_iff_of_isCutGluing {X M N : Type} [TopologicalSpace X]
    [TopologicalSpace M] [TopologicalSpace N] {S : Set X} {Q₂ : Bun Γ S}
    {Q : PrincipalBundle.{0} Γ N} {c : C(X, M)} {ι₁ ι₂ : BundleMap Q Q₂.of}
    (hcut : IsCutGluing c ι₁ ι₂) :
    Function.Surjective c ∧ ∀ U : Set M, IsOpen U ↔ IsOpen (c ⁻¹' U) := by
  obtain ⟨-, -, -, -, -, -, hq, -⟩ := hcut
  exact ⟨hq.surjective, fun U => hq.isOpen_preimage.symm⟩

end PrincipalBundle

namespace CategoryTheory

variable {G : Type} [Group G]

/-- Characterisation: in `G//G` there is a morphism `g ⟶ h` iff `g` and `h` are conjugate, so the
isomorphism classes are the conjugacy classes. Catches the left-multiplication groupoid.
Catalogue: qt-con-action-groupoid-inertia-groupoid-of-g-acting-on-itself-by-co. -/
theorem nonempty_hom_conjGroupoid_iff (g h : G) :
    Nonempty ((ActionCategory.objEquiv _ G g : ConjGroupoid G) ⟶ ActionCategory.objEquiv _ G h) ↔
      IsConj g h := by
  rw [ActionCategory.hom_as_subtype, isConj_iff]
  change Nonempty {m : ConjAct G // m • g = h} ↔ _
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨ConjAct.ofConjAct c, by simpa [ConjAct.smul_def] using hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨ConjAct.toConjAct c, by simpa [ConjAct.smul_def] using hc⟩⟩

/-- Characterisation: the automorphisms of `g` in `G//G` are its centraliser (`Aut` of the bundle
over `S¹` with holonomy `g`). Catches the trivial action (`End g = G`).
Catalogue: qt-con-action-groupoid-inertia-groupoid-of-g-acting-on-itself-by-co. -/
theorem natCard_end_conjGroupoid (g : G) :
    Nat.card ((ActionCategory.objEquiv _ G g : ConjGroupoid G) ⟶ ActionCategory.objEquiv _ G g) =
      Nat.card (Subgroup.centralizer {g}) := by
  rw [ActionCategory.hom_as_subtype]
  change Nat.card {m : ConjAct G // m • g = g} = _
  exact Nat.card_congr (ConjAct.ofConjAct.toEquiv.subtypeEquiv fun c => by
    simp [ConjAct.smul_def, Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul])

end CategoryTheory

/-- Characterisation: `EΓ` is non-empty for every finite `Γ` (`ℓ²` has orthonormal `|Γ|`-tuples).
Catches a finite-dimensional `H`.
Catalogue: qt-con-milnor-construction-of-a-universal-bundle-e-b. -/
theorem nonempty_stiefelEG (Γ : Type) [Group Γ] [Finite Γ] : Nonempty (StiefelEG Γ) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Γ
  exact ⟨⟨_, (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.comp f hf⟩⟩

/-- Characterisation (FQ p. 4): the right action of `Γ` on `EΓ` is free.
Catalogue: qt-con-milnor-construction-of-a-universal-bundle-e-b. -/
theorem smul_eq_self_iff_stiefelEG {Γ : Type} [Group Γ] (v : StiefelEG Γ) (g : Γ) :
    op g • v = v ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact one_smul _ v⟩
  have h1 : v.1 (1 * g⁻¹) = v.1 1 := congrFun (congrArg Subtype.val h) 1
  simpa using v.2.linearIndependent.injective h1

/-- The identity of any space is a covering map (one-point fibres). -/
theorem isCoveringMap_id_plumbing (X : Type*) [TopologicalSpace X] :
    IsCoveringMap (id : X → X) :=
  IsCoveringMap.mk _ (fun _ => Unit) (fun _ =>
    { toOpenPartialHomeomorph :=
        ((Homeomorph.prodPUnit X).symm : X ≃ₜ X × Unit).toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }) (fun _ => Set.mem_univ _)

namespace PrincipalBundle.BundlePlumbing

/-- The vertex `[g]` of Hatcher's `EG`, the `0`-simplex labelled `g` (the basepoint label
`v_g` of Freed–Quinn). -/
def vertex (G : Type*) [Group G] (g : G) : EG G :=
  EG.simplex G (n := 0) (fun _ => g) (stdSimplex.vertex 0)

/-- `g • [h] = [g h]`. -/
theorem smul_vertex (G : Type*) [Group G] (g h : G) : g • vertex G h = vertex G (g * h) := rfl

open Classical in
/-- The total barycentric weight of the vertices labelled `g` at a point of a simplex of
`EG`. -/
def cellWeight (G : Type*) [Group G] (g : G) (a : EG.Cells G) : ℝ :=
  (stdSimplex.map (fun i => if a.1.2 i = g then true else false) a.2 : Bool → ℝ) true

/-- `cellWeight` is continuous on the disjoint union of simplices. -/
theorem continuous_cellWeight (G : Type*) [Group G] (g : G) : Continuous (cellWeight G g) := by
  refine continuous_sigma fun p => ?_
  have h1 := stdSimplex.continuous_map (S := ℝ)
    (open Classical in fun i => if p.2 i = g then true else false)
  have h2 : Continuous fun x : stdSimplex ℝ Bool => (x : Bool → ℝ) true :=
    (continuous_apply true).comp continuous_subtype_val
  exact h2.comp h1

/-- `cellWeight` respects the face identifications of `EG`. -/
theorem cellWeight_face (G : Type*) [Group G] (g : G) (n : ℕ) (σ : Fin (n + 2) → G)
    (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) :
    cellWeight G g ⟨⟨n, σ ∘ i.succAbove⟩, x⟩ =
      cellWeight G g ⟨⟨n + 1, σ⟩, stdSimplex.map i.succAbove x⟩ := by
  simp only [cellWeight]
  rw [stdSimplex.map_comp_apply]
  rfl

/-- The weight of the label `g`, continuous on `EG`, `1` at `[g]`, `0` at other vertices. -/
def weight (G : Type*) [Group G] (g : G) : C(EG G, ℝ) where
  toFun := Quot.lift (cellWeight G g) fun _ _ h => by
    cases h with | face n σ i x => exact cellWeight_face G g n σ i x
  continuous_toFun := continuous_quot_lift _ (continuous_cellWeight G g)

/-- The weight of `g` at `[g]` is `1`. -/
theorem weight_vertex_self (G : Type*) [Group G] (g : G) : weight G g (vertex G g) = 1 := by
  show cellWeight G g ⟨⟨0, fun _ => g⟩, stdSimplex.vertex 0⟩ = 1
  simp [cellWeight]

/-- The weight of `g` at `[h]` is `0` for `h ≠ g`. -/
theorem weight_vertex_of_ne (G : Type*) [Group G] {g h : G} (hne : h ≠ g) :
    weight G g (vertex G h) = 0 := by
  show cellWeight G g ⟨⟨0, fun _ => h⟩, stdSimplex.vertex 0⟩ = 0
  simp [cellWeight, hne]

/-- Distinct elements of `G` label distinct vertices of `EG`. -/
theorem vertex_injective (G : Type*) [Group G] : Function.Injective (vertex G) := by
  intro g h hgh
  by_contra hne
  have := weight_vertex_self G h
  rw [← hgh, weight_vertex_of_ne G hne] at this
  exact zero_ne_one this

end PrincipalBundle.BundlePlumbing

namespace PrincipalBundle

/-- The gauge parameter `c : Bool → ℤ/2`, the generator on the `true` sheet. -/
def foldTwist_prep (b : Bool) : Multiplicative (ZMod 2) :=
  if b then Multiplicative.ofAdd 1 else 1

/-- A map of `ℤ/2`-bundles (FQ p. 4) from `Bool × ℤ/2` to `pt × ℤ/2` over the fold map
`Bool → pt`: `(b, g) ↦ (pt, c(b) g)`, a left translation on each sheet, hence equivariant for the
right action. The group is non-trivial, the base map is not the identity and the map is not
injective (`foldBundleMap_prepWitness_not_injective`): a map of bundles that is not a morphism.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
def foldBundleMap_prepWitness :
    BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Bool)
      (trivialBundle (Γ := Multiplicative (ZMod 2)) PUnit) where
  toFun := ⟨fun x : Bool × Multiplicative (ZMod 2) => (PUnit.unit, foldTwist_prep x.1 * x.2),
    continuous_of_discreteTopology⟩
  baseMap := ContinuousMap.const Bool PUnit.unit
  proj_comp _ := rfl
  map_smul _ _ := Prod.ext rfl (mul_assoc _ _ _).symm

/-- The witness is not injective on total spaces: both sheets over `pt` are hit.
Catalogue: qt-def-map-morphism-and-equivalence-of-bundles. -/
theorem foldBundleMap_prepWitness_not_injective :
    ¬ Function.Injective foldBundleMap_prepWitness.toFun := by
  intro h
  have := @h (false, Multiplicative.ofAdd 1) (true, 1)
    (by simp [foldBundleMap_prepWitness, foldTwist_prep])
  simp at this

end PrincipalBundle

/-- Agreement (FQ p. 4: `BΓ` is connected with `π₁ ≅ Γ` and `π_j = 0` for `j ≥ 2`; for
`Γ` trivial, `BΓ` is contractible): a contractible space — connected, all of whose homotopy groups
vanish — is a `K(Γ,1)` in the sense of `IsEilenbergMacLaneOne` exactly when `Γ` is trivial.
Catalogue: qt-def-classifying-space-eilenberg-maclane-space-k-1. -/
theorem isEilenbergMacLaneOne_iff_subsingleton_of_contractibleSpace (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    IsEilenbergMacLaneOne G X ↔ Subsingleton G := by
  constructor
  · rintro ⟨-, h, -⟩
    obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
    obtain ⟨e⟩ := h x
    exact e.symm.injective.subsingleton
  · intro hG
    refine ⟨inferInstance, fun x => ?_,
      ⟨X, inferInstance, id, isCoveringMap_id_plumbing X, inferInstance⟩⟩
    have := uniqueOfSubsingleton (1 : FundamentalGroup X x)
    have := uniqueOfSubsingleton (1 : G)
    exact ⟨MulEquiv.ofUnique⟩

/-- Test object: for `Γ = ℤ/2 = {1, g}`, the orthonormal pair of standard basis vectors of
`ℓ²(ℕ, ℂ)` labelled `v_1 = e_k`, `v_g = e_{k+1}`: a point of `EΓ`. -/
def stiefelPair (k : ℕ) : StiefelEG (Multiplicative (ZMod 2)) :=
  ⟨fun g => (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) ((Multiplicative.toAdd g).val + k),
    (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.comp _ fun _ _ h =>
      Multiplicative.toAdd.injective (ZMod.val_injective 2 (Nat.add_right_cancel (m := k) h))⟩

/-- `(e_0, e_1)` is not in the `Γ`-orbit of `(e_2, e_3)`: relabelling `(e_2, e_3)` never
puts `e_0` at the label `1`. -/
theorem stiefelPair_zero_not_mem_orbit :
    stiefelPair 0 ∉ MulAction.orbit (Multiplicative (ZMod 2))ᵐᵒᵖ (stiefelPair 2) := by
  rintro ⟨g, hg⟩
  have h : (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ))
        ((Multiplicative.toAdd (1 * g.unop⁻¹)).val + 2) =
      (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ))
        ((Multiplicative.toAdd (1 : Multiplicative (ZMod 2))).val + 0) :=
    congrArg (fun u : StiefelEG (Multiplicative (ZMod 2)) => u.1 1) hg
  have := (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)).orthonormal.linearIndependent.injective h
  simp at this

/-- Test (FQ p. 4, `BΓ = EΓ/Γ`): for `Γ = ℤ/2` the classes in `BΓ` of the orthonormal pairs
`(e_0, e_1)` and `(e_2, e_3)` are distinct, so `BΓ` has two distinct explicit points; this rules
out the empty and the one-point type as the value of `StiefelBG`.
Catalogue: qt-con-milnor-construction-of-a-universal-bundle-e-b. -/
theorem stiefelBG_mk_stiefelPair_ne :
    (Quotient.mk _ (stiefelPair 0) : StiefelBG (Multiplicative (ZMod 2))) ≠
      Quotient.mk _ (stiefelPair 2) :=
  fun h => stiefelPair_zero_not_mem_orbit (Quotient.exact h)

/-- Test (FQ p. 4): for `Γ = ℤ/2` with generator `g`, the projection `EΓ → BΓ` sends
`(e_0, e_1) · g`, a different point of `EΓ` (the action is free), to the image of `(e_0, e_1)`,
and separates `(e_0, e_1)` from `(e_2, e_3)`; the second clause rules out a constant map (the
`default` junk value), the first an injective map that identifies nothing.
Catalogue: qt-con-milnor-construction-of-a-universal-bundle-e-b. -/
theorem stiefelEG_proj_stiefelPair :
    StiefelEG.proj _ (op (Multiplicative.ofAdd (1 : ZMod 2)) • stiefelPair 0) =
        StiefelEG.proj _ (stiefelPair 0) ∧
      op (Multiplicative.ofAdd (1 : ZMod 2)) • stiefelPair 0 ≠ stiefelPair 0 ∧
      StiefelEG.proj _ (stiefelPair 0) ≠ StiefelEG.proj _ (stiefelPair 2) :=
  ⟨Quotient.sound (MulAction.mem_orbit _ _),
    fun h => absurd ((smul_eq_self_iff_stiefelEG _ _).1 h) (by decide),
    fun h => stiefelBG_mk_stiefelPair_ne h⟩

namespace PrincipalBundle

/-- Value: for `Γ = ℤ/2` the trivial bundle `Bool × Γ → Bool` over two points has gauge group
`Γ²` of order `4`, so its mass is `1/4`. Over a base with two components the gauge group is
larger than `Γ`: the value `1/#Γ = 1/2` is excluded, and so are the unweighted `#Aut P = 4` and
the counting measure `1`.
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem autMass_trivialBundle_bool_zmodTwo :
    autMass (PrincipalBundle.trivialBundle (Γ := Multiplicative (ZMod 2)) Bool) = 4⁻¹ := by
  have : Finite (Aut (trivialBundle (Γ := Multiplicative (ZMod 2)) Bool)) :=
    Finite.of_equiv _ (ContinuousMap.equivFnOfDiscrete.symm.trans gaugeEquiv)
  rw [autMass, ENat.card_eq_coe_natCard, natCard_aut_trivialBundle_bool,
    ENat.toENNReal_coe, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- Value on classes: for `Γ = ℤ/2` the isomorphism class of the trivial bundle over a point has
mass `1/2`. The counting measure on classes (value `1`) and the unweighted `#Aut` (value `2`) are
excluded.
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem isoClassMass_trivialBundle_punit_zmodTwo :
    isoClassMass (Quotient.mk (isIsomorphicSetoid _)
      (PrincipalBundle.trivialBundle (Γ := Multiplicative (ZMod 2)) PUnit)) = 2⁻¹ := by
  rw [isoClassMass_mk, autMass_trivialBundle_punit, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- Value for an infinite gauge group: for `Γ = ℤ` (discrete) the trivial bundle over a point has
infinitely many automorphisms and mass `0`, as `autMass` is defined (`ENat.card` is `⊤` there).
A mass read through `Nat.card` (which is `0` on an infinite type, so the mass would be `⊤`) is
excluded.
Catalogue: qt-def-groupoid-cardinality-mass-formula. -/
theorem autMass_trivialBundle_punit_int :
    autMass (PrincipalBundle.trivialBundle (Γ := Multiplicative ℤ) PUnit) = 0 := by
  have : Infinite (Aut (trivialBundle (Γ := Multiplicative ℤ) PUnit)) :=
    Infinite.of_injective _ (ContinuousMap.equivFnOfDiscrete.symm.trans gaugeEquiv).injective
  rw [autMass, ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ENNReal.inv_top]

end PrincipalBundle

namespace CategoryTheory.ConjGroupoidSanity

variable {G : Type} [Group G]

/-- The element of `G` that an arrow of `G//G` is. -/
def arrow {x y : ConjGroupoid G} (f : x ⟶ y) : G := ConjAct.ofConjAct f.val

/-- An arrow `h : g ⟶ g'` of `G//G` conjugates its source to its target: `h g h⁻¹ = g'`. -/
theorem arrow_mul_back_mul_inv {x y : ConjGroupoid G} (f : x ⟶ y) :
    arrow f * x.back * (arrow f)⁻¹ = y.back := by
  have h : (show ConjAct G from f.val) • x.back = y.back := f.property
  rwa [ConjAct.smul_def] at h

/-- The arrows `g ⟶ g'` of `G//G` are the elements `h` with `h g h⁻¹ = g'`. -/
def homEquiv (x y : ConjGroupoid G) : (x ⟶ y) ≃ {h : G // h * x.back * h⁻¹ = y.back} where
  toFun f := ⟨arrow f, arrow_mul_back_mul_inv f⟩
  invFun h := ⟨ConjAct.toConjAct h.1, by
    change ConjAct.toConjAct h.1 • x.back = y.back
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    exact h.2⟩
  left_inv f := Subtype.ext (by simp [arrow])
  right_inv h := Subtype.ext (by simp [arrow])

/-- Composition in `G//G` is the group product: `h : g ⟶ g'` followed by `k : g' ⟶ g''` is
`k h`. -/
theorem arrow_comp {x y z : ConjGroupoid G} (f : x ⟶ y) (g : y ⟶ z) :
    arrow (f ≫ g) = arrow g * arrow f := by
  simp [arrow, ActionCategory.comp_val]

/-- The identity arrow of `G//G` at `g` is the neutral element. -/
theorem arrow_id (x : ConjGroupoid G) : arrow (𝟙 x) = 1 := by
  simp [arrow, ActionCategory.id_val]

/-- Every element `h` of `G` is an arrow leaving `g`, with target `h g h⁻¹`. -/
theorem exists_arrow_eq (x : ConjGroupoid G) (h : G) :
    ∃ (y : ConjGroupoid G) (f : x ⟶ y), arrow f = h ∧ y.back = h * x.back * h⁻¹ := by
  refine ⟨ActionCategory.objEquiv _ G (h * x.back * h⁻¹),
    (homEquiv x _).symm ⟨h, rfl⟩, ?_, rfl⟩
  exact congrArg Subtype.val ((homEquiv x _).apply_symm_apply ⟨h, rfl⟩)

/-- Two arrows of `G//G` with the same source and target that are the same element of `G` are
equal: an arrow is determined by its source and its element. -/
theorem arrow_injective (x y : ConjGroupoid G) :
    Function.Injective (arrow : (x ⟶ y) → G) := fun _ _ h =>
  (homEquiv x y).injective (Subtype.ext h)

/-- The objects of `G//G` are the elements of `G`. -/
def objEquivGroup : ConjGroupoid G ≃ G := (ActionCategory.objEquiv (ConjAct G) G).symm

theorem objEquivGroup_apply (x : ConjGroupoid G) : objEquivGroup x = x.back := rfl

/-- There is an arrow `g ⟶ g'` in `G//G` exactly when `g` and `g'` are conjugate. -/
theorem nonempty_hom_iff_isConj (x y : ConjGroupoid G) :
    Nonempty (x ⟶ y) ↔ IsConj x.back y.back := by
  rw [isConj_iff]
  constructor
  · rintro ⟨f⟩
    exact ⟨arrow f, arrow_mul_back_mul_inv f⟩
  · rintro ⟨c, hc⟩
    exact ⟨(homEquiv x y).symm ⟨c, hc⟩⟩

/-- The automorphisms of `g` in `G//G` are the elements of the centraliser of `g`. -/
theorem arrow_mem_centralizer (x : ConjGroupoid G) (f : x ⟶ x) :
    arrow f ∈ Subgroup.centralizer {x.back} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have h := arrow_mul_back_mul_inv f
  rw [mul_inv_eq_iff_eq_mul] at h
  exact h

/-- In a commutative group there is no arrow of `G//G` between distinct elements. -/
theorem isEmpty_hom_of_commutative {A : Type} [CommGroup A] (x y : ConjGroupoid A)
    (h : x.back ≠ y.back) : IsEmpty (x ⟶ y) := by
  refine ⟨fun f => h ?_⟩
  have hf := arrow_mul_back_mul_inv f
  rwa [mul_comm, inv_mul_cancel_left] at hf

/-- In `(ℤ/2)//(ℤ/2)` there is no arrow between distinct elements. -/
theorem isEmpty_hom_zmodTwo (x y : ConjGroupoid (Multiplicative (ZMod 2))) (h : x.back ≠ y.back) :
    IsEmpty (x ⟶ y) :=
  isEmpty_hom_of_commutative x y h

/-- In `S₃//S₃` the transposition `(0 1)` is an arrow from `(0 2)` to `(1 2)`, and there is no
arrow from a transposition to the neutral element. -/
theorem hom_perm_three (x y e : ConjGroupoid (Equiv.Perm (Fin 3)))
    (hx : x.back = Equiv.swap 0 2) (hy : y.back = Equiv.swap 1 2) (he : e.back = 1) :
    (∃ f : x ⟶ y, arrow f = Equiv.swap 0 1) ∧ IsEmpty (x ⟶ e) := by
  constructor
  · refine ⟨(homEquiv x y).symm ⟨Equiv.swap 0 1, ?_⟩, ?_⟩
    · rw [hx, hy]; decide
    · exact congrArg Subtype.val ((homEquiv x y).apply_symm_apply ⟨Equiv.swap 0 1, _⟩)
  · refine ⟨fun f => ?_⟩
    have hf := arrow_mul_back_mul_inv f
    rw [hx, he, mul_inv_eq_one] at hf
    have h2 : (Equiv.swap (0 : Fin 3) 2) = 1 := mul_left_cancel (hf.trans (mul_one _).symm)
    exact absurd h2 (by decide)

/-- Some element of the monoid moves the first object of an action category to the second. -/
abbrev Moves {M X : Type} [Monoid M] [MulAction M X] (x y : ActionCategory M X) : Prop :=
  ∃ m : M, m • x.back = y.back

/-- An action category has an arrow between two objects exactly when some element of the monoid
moves the first to the second. -/
theorem moves_iff_nonempty_hom {M X : Type} [Monoid M] [MulAction M X] (x y : ActionCategory M X) :
    Moves x y ↔ Nonempty (x ⟶ y) :=
  ⟨fun ⟨m, h⟩ => ⟨⟨m, h⟩⟩, fun ⟨f⟩ => ⟨f.val, f.property⟩⟩

/-- In `(ℤ/2)//(ℤ/2)` no arrow leads from the neutral element to the other element: conjugation
fixes the neutral element, whereas left translation would move it. -/
theorem not_moves_zmodTwo_one_generator :
    ¬ Moves (ActionCategory.objEquiv _ _ (1 : Multiplicative (ZMod 2)) :
        ConjGroupoid (Multiplicative (ZMod 2)))
      (ActionCategory.objEquiv _ _ (Multiplicative.ofAdd (1 : ZMod 2))) := by
  decide

/-- In `(ℤ/2)//(ℤ/2)` the neutral element has an arrow to itself. -/
theorem moves_zmodTwo_one_one :
    Moves (ActionCategory.objEquiv _ _ (1 : Multiplicative (ZMod 2)) :
        ConjGroupoid (Multiplicative (ZMod 2)))
      (ActionCategory.objEquiv _ _ (1 : Multiplicative (ZMod 2))) := by
  decide

end CategoryTheory.ConjGroupoidSanity
