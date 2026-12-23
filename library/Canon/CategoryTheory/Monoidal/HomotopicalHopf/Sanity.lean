import Canon.CategoryTheory.Monoidal.HomotopicalHopf
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Tests for `CategoryTheory.HomotopicalHopfObj`

A commutative bimonoid is a homotopical Hopf monoid, and with equality as homotopy these are all
of them.  The laws become equalities in the homotopy category, and the counit splits the unit.
In the opposite of the category of spaces every space is a commutative monoid by its diagonal, so
a homotopical Hopf structure is a multiplication that is associative and unital up to homotopy:
loop spaces carry one that is not strict, the empty space carries none, and neither do the
projection and a non-associative operation on finite sets.
-/

namespace CategoryTheory.HomotopicalHopfObj

open CategoryTheory MonoidalCategory MonObj Opposite

section General

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {r : HomRel C} [Congruence r] {H : C} [MonObj H] [IsCommMonObj H]

/-- The counit of a homotopical Hopf monoid splits its unit. -/
theorem one_counit (s : HomotopicalHopfObj r H) : η[H] ≫ s.counit = 𝟙 (𝟙_ C) :=
  s.counit_isMonHom.one_hom

/-- The counit is multiplicative. -/
theorem mul_counit (s : HomotopicalHopfObj r H) :
    μ[H] ≫ s.counit = (s.counit ⊗ₘ s.counit) ≫ μ[𝟙_ C] :=
  s.counit_isMonHom.mul_hom

/-- The coproduct preserves the unit. -/
theorem one_comul (s : HomotopicalHopfObj r H) : η[H] ≫ s.comul = η[H ⊗ H] :=
  s.comul_isMonHom.one_hom

/-- The coproduct is multiplicative. -/
theorem mul_comul (s : HomotopicalHopfObj r H) :
    μ[H] ≫ s.comul = (s.comul ⊗ₘ s.comul) ≫ μ[H ⊗ H] :=
  s.comul_isMonHom.mul_hom

/-- A monoid with no morphism of monoids to the unit has no homotopical Hopf structure. -/
theorem isEmpty_of_no_augmentation (h : ∀ ε : H ⟶ 𝟙_ C, ¬ IsMonHom ε) :
    IsEmpty (HomotopicalHopfObj r H) :=
  ⟨fun s => h _ s.counit_isMonHom⟩

/-- In the homotopy category the coproduct is coassociative. -/
theorem quotient_coassoc (s : HomotopicalHopfObj r H) :
    (Quotient.functor r).map (s.comul ≫ s.comul ▷ H ≫ (α_ H H H).hom) =
      (Quotient.functor r).map (s.comul ≫ H ◁ s.comul) :=
  Quotient.sound r s.coassoc

/-- In the homotopy category the counit is a left counit. -/
theorem quotient_counit_left (s : HomotopicalHopfObj r H) :
    (Quotient.functor r).map (s.comul ≫ s.counit ▷ H ≫ (λ_ H).hom) =
      𝟙 ((Quotient.functor r).obj H) := by
  rw [← (Quotient.functor r).map_id]
  exact Quotient.sound r s.counit_left

/-- In the homotopy category the counit is a right counit. -/
theorem quotient_counit_right (s : HomotopicalHopfObj r H) :
    (Quotient.functor r).map (s.comul ≫ H ◁ s.counit ≫ (ρ_ H).hom) =
      𝟙 ((Quotient.functor r).obj H) := by
  rw [← (Quotient.functor r).map_id]
  exact Quotient.sound r s.counit_right

/-- Equality of morphisms, as a homotopy relation. -/
def eqRel (C : Type u) [Category.{v} C] : HomRel C := fun _ _ f g => f = g

instance (C : Type u) [Category.{v} C] : Congruence (eqRel C) where
  equivalence := eq_equivalence
  comp_left f _ _ h := congrArg (f ≫ ·) h
  comp_right g h := congrArg (· ≫ g) h

/-- A commutative bimonoid is a homotopical Hopf monoid for every homotopy relation. -/
def ofBimonObj (r : HomRel C) [Congruence r] (H : C) [BimonObj H] [IsCommMonObj H] :
    HomotopicalHopfObj r H where
  comul := ComonObj.comul
  counit := ComonObj.counit
  comul_isMonHom :=
    ⟨BimonObj.one_comul H, by rw [BimonObj.mul_comul, MonObj.tensorObj.mul_def]⟩
  counit_isMonHom :=
    ⟨BimonObj.one_counit H, by rw [BimonObj.mul_counit]; simp⟩
  coassoc := by
    have h := ComonObj.comul_assoc H
    have e : (ComonObj.comul (X := H)) ≫ ComonObj.comul ▷ H ≫ (α_ H H H).hom =
        ComonObj.comul ≫ H ◁ ComonObj.comul := by simp [h]
    rw [e]
    exact Congruence.equivalence.refl _
  counit_left := by
    have e : (ComonObj.comul (X := H)) ≫ ComonObj.counit ▷ H ≫ (λ_ H).hom = 𝟙 H := by simp
    rw [e]
    exact Congruence.equivalence.refl _
  counit_right := by
    have e : (ComonObj.comul (X := H)) ≫ H ◁ ComonObj.counit ≫ (ρ_ H).hom = 𝟙 H := by simp
    rw [e]
    exact Congruence.equivalence.refl _

/-- With equality as homotopy, a homotopical Hopf structure is a comonoid structure whose two
morphisms are morphisms of monoids, that is, a commutative bimonoid. -/
theorem exists_iff_eq (Δ' : H ⟶ H ⊗ H) :
    (∃ s : HomotopicalHopfObj (eqRel C) H, s.comul = Δ') ↔
      IsMonHom Δ' ∧ ∃ c : ComonObj H, c.comul = Δ' ∧ IsMonHom c.counit := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s.comul_isMonHom,
      { counit := s.counit
        comul := s.comul
        counit_comul := ?_
        comul_counit := ?_
        comul_assoc := ?_ }, rfl, s.counit_isMonHom⟩
    · rw [← cancel_mono (λ_ H).hom]
      simpa [eqRel] using s.counit_left
    · rw [← cancel_mono (ρ_ H).hom]
      simpa [eqRel] using s.counit_right
    · exact (show _ = _ from s.coassoc).symm
  · rintro ⟨hΔ, c, rfl, hε⟩
    refine ⟨⟨c.comul, c.counit, hΔ, hε, ?_, ?_, ?_⟩, rfl⟩
    · exact (c.comul_assoc).symm
    · show _ = _
      rw [← Category.assoc, c.counit_comul, Iso.inv_hom_id]
    · show _ = _
      rw [← Category.assoc, c.comul_counit, Iso.inv_hom_id]

end General

section Spaces

/-- The opposite of the category of spaces, with the product as tensor product. -/
abbrev Spaces : Type 1 := TopCatᵒᵖ

local instance spacesSymmetric : SymmetricCategory Spaces where
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)

/-- A space as a monoid in the opposite category: the diagonal and the map to the point. -/
local instance diagMonObj (X : TopCat.{0}) : MonObj (op X) where
  one := (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ : X ⟶ 𝟙_ TopCat).op
  mul := (TopCat.ofHom ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩ : X ⟶ X ⊗ X).op
  one_mul := by apply Quiver.Hom.unop_inj; ext x; rfl
  mul_one := by apply Quiver.Hom.unop_inj; ext x; rfl
  mul_assoc := by apply Quiver.Hom.unop_inj; ext x; rfl

local instance diagIsCommMonObj (X : TopCat.{0}) : IsCommMonObj (op X) where
  mul_comm := by apply Quiver.Hom.unop_inj; ext x; rfl

/-- Every morphism between spaces is a morphism of monoids in the opposite category. -/
theorem isMonHom_op {X Y : TopCat.{0}} (f : X ⟶ Y) : IsMonHom (f.op : op Y ⟶ op X) where
  one_hom := by apply Quiver.Hom.unop_inj; ext x; rfl
  mul_hom := by apply Quiver.Hom.unop_inj; ext x; rfl

/-- Homotopy of maps of spaces, in the opposite category. -/
def homotopy : HomRel Spaces := fun _ _ f g =>
  ContinuousMap.Homotopic f.unop.hom g.unop.hom

instance : Congruence homotopy where
  equivalence :=
    ⟨fun _ => ContinuousMap.Homotopic.refl _,
      fun h => ContinuousMap.Homotopic.symm h,
      fun h h' => ContinuousMap.Homotopic.trans h h'⟩
  comp_left f _ _ h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl f.unop.hom) h
  comp_right g h := ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl g.unop.hom)

/-- In spaces a homotopical Hopf structure is a multiplication with a point that is associative
and unital up to homotopy. -/
def ofMul (X : TopCat.{0}) (m : C(X × X, X)) (e : X)
    (ha : ContinuousMap.Homotopic
      ⟨fun p : X × X × X => m (m (p.1, p.2.1), p.2.2), by fun_prop⟩
      ⟨fun p : X × X × X => m (p.1, m (p.2.1, p.2.2)), by fun_prop⟩)
    (hl : ContinuousMap.Homotopic ⟨fun x => m (e, x), by fun_prop⟩ (ContinuousMap.id X))
    (hr : ContinuousMap.Homotopic ⟨fun x => m (x, e), by fun_prop⟩ (ContinuousMap.id X)) :
    HomotopicalHopfObj homotopy (op X) where
  comul := (TopCat.ofHom m : X ⊗ X ⟶ X).op
  counit := (TopCat.ofHom (ContinuousMap.const PUnit.{1} e) : 𝟙_ TopCat ⟶ X).op
  comul_isMonHom := by
    constructor <;> (apply Quiver.Hom.unop_inj; ext x; rfl)
  counit_isMonHom := by
    constructor <;> (apply Quiver.Hom.unop_inj; ext x; rfl)
  coassoc := by
    have h := ha.comp (ContinuousMap.Homotopic.refl (ContinuousMap.id (X × X × X)))
    exact h
  counit_left := hl
  counit_right := hr

/-- The space of loops at a point. -/
abbrev loops (X : Type) [TopologicalSpace X] (x : X) : TopCat.{0} := TopCat.of (Path x x)

/-- Concatenation of loops, as a continuous map of two loops. -/
noncomputable def concat (X : Type) [TopologicalSpace X] (x : X) : C(Path x x × Path x x, Path x x) :=
  ⟨fun ρ => ρ.1.trans ρ.2, Path.continuous_trans⟩

/-- Concatenation of loops is associative up to a homotopy continuous in the three loops. -/
theorem concat_assoc (X : Type) [TopologicalSpace X] (x : X) :
    ContinuousMap.Homotopic
      ⟨fun p : Path x x × Path x x × Path x x =>
        concat X x (concat X x (p.1, p.2.1), p.2.2), by fun_prop⟩
      ⟨fun p : Path x x × Path x x × Path x x =>
        concat X x (p.1, concat X x (p.2.1, p.2.2)), by fun_prop⟩ := by
  let f : unitInterval → unitInterval := fun t =>
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hf : Continuous f :=
    Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _
  have h0 : f 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  have h1 : f 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
  let g : unitInterval × unitInterval → unitInterval := fun st =>
    ⟨(1 - (st.1 : ℝ)) * f st.2 + st.1 * st.2, by
      constructor
      · nlinarith [st.1.2.1, st.1.2.2, (f st.2).2.1, st.2.2.1]
      · nlinarith [st.1.2.1, st.1.2.2, (f st.2).2.2, st.2.2.2]⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  let w : Path x x × Path x x × Path x x → Path x x := fun p => p.1.trans (p.2.1.trans p.2.2)
  have hw : Continuous w :=
    Path.continuous_trans.comp
      (continuous_fst.prodMk (Path.continuous_trans.comp continuous_snd))
  let h : unitInterval × (Path x x × Path x x × Path x x) → Path x x := fun sp =>
    { toFun := fun t => w sp.2 (g (sp.1, t))
      continuous_toFun := (w sp.2).continuous.comp (hg.comp (Continuous.prodMk_right _))
      source' := by
        have e : g (sp.1, 0) = 0 := Subtype.ext (by simp [g, h0])
        simp [e]
      target' := by
        have e : g (sp.1, 1) = 1 := Subtype.ext (by simp [g, h1])
        simp [e] }
  have hh : Continuous h :=
    Path.continuous_uncurry_iff.mp
      ((hw.comp (continuous_snd.comp continuous_fst)).eval
        (hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  refine ⟨⟨⟨h, hh⟩, fun p => ?_, fun p => ?_⟩⟩
  · refine Path.ext (funext fun t => ?_)
    have e : g (0, t) = f t := Subtype.ext (by simp [g])
    show w p (g (0, t)) = _
    rw [e]
    exact (DFunLike.congr_fun (Path.Homotopy.trans_assoc_reparam p.1 p.2.1 p.2.2) t).symm
  · refine Path.ext (funext fun t => ?_)
    have e : g (1, t) = t := Subtype.ext (by simp [g])
    show w p (g (1, t)) = _
    rw [e]
    rfl

/-- The loop space at every point of every space is a homotopical Hopf monoid with
concatenation as coproduct and the constant loop as counit. -/
theorem exists_loops (X : Type) [TopologicalSpace X] (x : X) :
    ∃ s : HomotopicalHopfObj homotopy (op (loops X x)),
      s.comul = (TopCat.ofHom (concat X x) : loops X x ⊗ loops X x ⟶ loops X x).op ∧
        s.counit.unop.hom PUnit.unit = Path.refl x :=
  ⟨ofMul (loops X x) (concat X x) (Path.refl x) (concat_assoc X x)
      ⟨(HSpace.eHmul (X := Path x x)).toHomotopy⟩
      ⟨(HSpace.hmulE (X := Path x x)).toHomotopy⟩, rfl, rfl⟩

/-- A loop on the real line that moves. -/
noncomputable def bump : Path (0 : ℝ) 0 where
  toFun t := (t : ℝ) * (1 - t)
  source' := by simp
  target' := by simp

/-- The laws of a loop space do not hold strictly: with equality as homotopy, concatenation of
the loops on the real line is the coproduct of no homotopical Hopf structure with the constant
loop as counit. -/
theorem loops_not_strict :
    ¬ ∃ s : HomotopicalHopfObj (eqRel Spaces) (op (loops ℝ 0)),
      s.comul = (TopCat.ofHom (concat ℝ 0) : loops ℝ 0 ⊗ loops ℝ 0 ⟶ loops ℝ 0).op ∧
        s.counit.unop.hom PUnit.unit = Path.refl (0 : ℝ) := by
  rintro ⟨s, hm, he⟩
  have h : s.comul.unop.hom (s.counit.unop.hom PUnit.unit, bump) = bump :=
    congrArg (fun f : op (loops ℝ 0) ⟶ op (loops ℝ 0) => f.unop.hom bump) s.counit_left
  rw [hm, he] at h
  have := DFunLike.congr_fun (show (Path.refl (0 : ℝ)).trans bump = bump from h)
    ⟨1 / 4, by norm_num, by norm_num⟩
  norm_num [Path.trans_apply, bump] at this

/-- Maps into a discrete space that are homotopic out of a discrete point are equal there. -/
theorem homotopic_apply_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) (x : X) :
    f x = g x := by
  obtain ⟨F⟩ := h
  have := PreconnectedSpace.constant (α := unitInterval) inferInstance
    (f := fun t => F (t, x)) (by fun_prop) (x := 0) (y := 1)
  simpa using this

/-- The empty space is a commutative monoid with no homotopical Hopf structure. -/
theorem isEmpty_empty : IsEmpty (HomotopicalHopfObj homotopy (op (TopCat.of Empty))) :=
  ⟨fun s => (s.counit.unop.hom PUnit.unit).elim⟩

/-- The two-point space with the second projection has left units and is associative, but it
is no homotopical Hopf monoid: there is no right unit. -/
theorem not_snd :
    ¬ ∃ s : HomotopicalHopfObj homotopy (op (TopCat.of Bool)),
      s.comul = (TopCat.ofHom ⟨_root_.Prod.snd, continuous_snd⟩ :
        TopCat.of Bool ⊗ TopCat.of Bool ⟶ TopCat.of Bool).op := by
  rintro ⟨s, hm⟩
  have h : ∀ x : Bool, s.comul.unop.hom (x, s.counit.unop.hom PUnit.unit) = x :=
    homotopic_apply_eq (Y := Bool) s.counit_right
  rw [hm] at h
  have h₁ : s.counit.unop.hom PUnit.unit = true := h true
  have h₂ : s.counit.unop.hom PUnit.unit = false := h false
  exact absurd (h₁.symm.trans h₂) Bool.noConfusion

/-- The two-point space with the first projection has right units and is associative, but it
is no homotopical Hopf monoid: there is no left unit. -/
theorem not_fst :
    ¬ ∃ s : HomotopicalHopfObj homotopy (op (TopCat.of Bool)),
      s.comul = (TopCat.ofHom ⟨_root_.Prod.fst, continuous_fst⟩ :
        TopCat.of Bool ⊗ TopCat.of Bool ⟶ TopCat.of Bool).op := by
  rintro ⟨s, hm⟩
  have h : ∀ x : Bool, s.comul.unop.hom (s.counit.unop.hom PUnit.unit, x) = x :=
    homotopic_apply_eq (Y := Bool) s.counit_left
  rw [hm] at h
  have h₁ : s.counit.unop.hom PUnit.unit = true := h true
  have h₂ : s.counit.unop.hom PUnit.unit = false := h false
  exact absurd (h₁.symm.trans h₂) Bool.noConfusion

/-- A commutative operation on three points with unit `0` and `1 ⋆ 1 = 2`, `1 ⋆ 2 = 0`,
`2 ⋆ 2 = 0`: it is not associative. -/
def nonAssoc (p : Fin 3 × Fin 3) : Fin 3 :=
  if p.1 = 0 then p.2 else if p.2 = 0 then p.1 else if p = (1, 1) then 2 else 0

/-- A unital operation on three points that is not associative is no homotopical Hopf monoid. -/
theorem not_nonAssoc :
    ¬ ∃ s : HomotopicalHopfObj homotopy (op (TopCat.of (Fin 3))),
      s.comul = (TopCat.ofHom ⟨nonAssoc, continuous_of_discreteTopology⟩ :
        TopCat.of (Fin 3) ⊗ TopCat.of (Fin 3) ⟶ TopCat.of (Fin 3)).op := by
  rintro ⟨s, hm⟩
  have h : ∀ p : Fin 3 × Fin 3 × Fin 3,
      s.comul.unop.hom (s.comul.unop.hom (p.1, p.2.1), p.2.2) =
        s.comul.unop.hom (p.1, s.comul.unop.hom (p.2.1, p.2.2)) :=
    homotopic_apply_eq (Y := Fin 3) s.coassoc
  rw [hm] at h
  exact absurd (show nonAssoc (nonAssoc (1, 1), 2) = nonAssoc (1, nonAssoc (1, 2)) from
    h (1, 1, 2)) (by decide)

end Spaces

section Sets

/-- The integers under multiplication, as a monoid in sets. -/
abbrev intMul : Type := (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X

/-- The constant map at `(0, 1)` does not preserve the unit, so for no homotopy relation is it
the coproduct of a homotopical Hopf structure. -/
theorem not_const :
    ¬ ∃ (r : HomRel Type) (h : Congruence r) (s : @HomotopicalHopfObj _ _ _ _ r h intMul _ _),
      s.comul = (↾fun _ : ℤ => ((0 : ℤ), (1 : ℤ)) : intMul ⟶ intMul ⊗ intMul) := by
  rintro ⟨r, _, s, hm⟩
  have h := congrArg (fun f : 𝟙_ Type ⟶ intMul ⊗ intMul => (f PUnit.unit).1) (one_comul s)
  simp only [hm] at h
  exact zero_ne_one (show (0 : ℤ) = 1 from h)

end Sets

section Modules

/-- In abelian groups the zero map is the counit of no homotopical Hopf structure on the
integers, for any homotopy relation: a counit preserves the unit. -/
theorem not_zero_counit :
    ¬ ∃ (r : HomRel (ModuleCat.{0} ℤ)) (h : Congruence r)
        (s : @HomotopicalHopfObj _ _ _ _ r h (𝟙_ (ModuleCat.{0} ℤ)) _ _), s.counit = 0 := by
  rintro ⟨r, _, s, hs⟩
  have h := one_counit s
  rw [hs, Limits.comp_zero] at h
  have h₁ : (0 : ℤ) = 1 := congrArg (fun f => (ModuleCat.Hom.hom f) (1 : ℤ)) h
  exact zero_ne_one h₁

end Modules

end CategoryTheory.HomotopicalHopfObj
