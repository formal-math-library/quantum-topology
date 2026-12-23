import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Semiadditive
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space.Sanity
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.LocalSystemPoints
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.SpaceInvariance
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.SpaceSum
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.Grp.Biproducts

universe u v

open CategoryTheory Limits Simplicial Bicategory

namespace SSet

open ExactFunctorSanity SpaceSanity

/-- The hom-categories of the homotopy 2-category `QCat`. -/
local instance homCategoryQCatSemiadditiveSanity (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

namespace SemiadditiveSanity

section Bicat

variable {B : Type*} [Bicategory B] {a y z : B} (pl : y ⟶ z) (ps : z ⟶ y) (μ : 𝟙 y ⟶ pl ≫ ps)
  (φ : pl ≫ ps ⟶ 𝟙 y)

/-- The composite of Notation 4.1.6, in any bicategory, is natural in the source. -/
theorem bicat_integral_whiskerRight_comp {c' c d : a ⟶ y} (g : c' ⟶ c) (w : c ≫ pl ⟶ d ≫ pl) :
    (ρ_ c').inv ≫ c' ◁ μ ≫ (α_ c' pl ps).inv ≫ (g ▷ pl ≫ w) ▷ ps ≫ (α_ d pl ps).hom ≫
        d ◁ φ ≫ (ρ_ d).hom =
      g ≫ (ρ_ c).inv ≫ c ◁ μ ≫ (α_ c pl ps).inv ≫ w ▷ ps ≫ (α_ d pl ps).hom ≫ d ◁ φ ≫
        (ρ_ d).hom := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- The composite of Notation 4.1.6, in any bicategory, is natural in the target. -/
theorem bicat_integral_comp_whiskerRight {c d e : a ⟶ y} (w : c ≫ pl ⟶ d ≫ pl) (g : d ⟶ e) :
    (ρ_ c).inv ≫ c ◁ μ ≫ (α_ c pl ps).inv ≫ (w ≫ g ▷ pl) ▷ ps ≫ (α_ e pl ps).hom ≫
        e ◁ φ ≫ (ρ_ e).hom =
      ((ρ_ c).inv ≫ c ◁ μ ≫ (α_ c pl ps).inv ≫ w ▷ ps ≫ (α_ d pl ps).hom ≫ d ◁ φ ≫
        (ρ_ d).hom) ≫ g := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The composite of Notation 4.1.6 for `u = id` commutes with precomposition by `k`. -/
theorem bicat_integral_id_whiskerLeft {b : B} (k : b ⟶ a) (c : a ⟶ y) :
    (ρ_ (k ≫ c)).inv ≫ (k ≫ c) ◁ μ ≫ (α_ (k ≫ c) pl ps).inv ≫ 𝟙 ((k ≫ c) ≫ pl) ▷ ps ≫
        (α_ (k ≫ c) pl ps).hom ≫ (k ≫ c) ◁ φ ≫ (ρ_ (k ≫ c)).hom =
      k ◁ ((ρ_ c).inv ≫ c ◁ μ ≫ (α_ c pl ps).inv ≫ 𝟙 (c ≫ pl) ▷ ps ≫ (α_ c pl ps).hom ≫
        c ◁ φ ≫ (ρ_ c).hom) := by
  bicategory

/-- Integrating the identity against `μ` with `μ ≫ φ = 𝟙` gives the identity. -/
theorem bicat_integral_id_of_comp {c : a ⟶ y} (h : μ ≫ φ = 𝟙 _) :
    (ρ_ c).inv ≫ c ◁ μ ≫ (α_ c pl ps).inv ≫ 𝟙 (c ≫ pl) ▷ ps ≫ (α_ c pl ps).hom ≫ c ◁ φ ≫
      (ρ_ c).hom = 𝟙 c := by
  simp [← whiskerLeft_comp_assoc, h]

/-- For adjunctions `l ⊣ r` (unit `μ`, counit `ν`) and `r ⊣ l` (unit `η`, counit `φ`)
with `φ` invertible and `ν ≫ η = 𝟙`, the unit `μ` is a section of `φ`, `μ ≫ φ = 𝟙`. -/
theorem bicat_unit_comp_counit {b : B} {l : a ⟶ b} {r : b ⟶ a} (A : Bicategory.Adjunction l r)
    (E : Bicategory.Adjunction r l) [IsIso E.counit] (h : A.counit ≫ E.unit = 𝟙 _) :
    A.unit ≫ E.counit = 𝟙 _ := by
  have hA := A.right_triangle
  have hE := E.left_triangle
  simp only [rightZigzag, leftZigzag, bicategoricalComp] at hA hE
  have hr : r ◁ (A.unit ≫ E.counit) = 𝟙 _ := by
    have hA' : r ◁ A.unit ≫ (α_ r l r).inv = (ρ_ r).hom ≫ (λ_ r).inv ≫ E.unit ▷ r := by
      have := congrArg (· ≫ E.unit ▷ r) hA
      simp only [Category.assoc, ← comp_whiskerRight, h, id_whiskerRight,
        Category.comp_id] at this
      simpa [bicategoricalIsoComp] using this
    have hE' : E.unit ▷ r ≫ (α_ r l r).hom ≫ r ◁ E.counit = (λ_ r).hom ≫ (ρ_ r).inv := by
      simpa [bicategoricalIsoComp] using hE
    calc r ◁ (A.unit ≫ E.counit)
        = (r ◁ A.unit ≫ (α_ r l r).inv) ≫ (α_ r l r).hom ≫ r ◁ E.counit := by simp
      _ = 𝟙 _ := by rw [hA']; simp [hE']
  have hlr : (l ≫ r) ◁ (A.unit ≫ E.counit) = 𝟙 _ := by
    rw [comp_whiskerLeft, hr]
    simp
  have hx := whisker_exchange E.counit (A.unit ≫ E.counit)
  rw [hlr, Category.id_comp] at hx
  have h1 : 𝟙 a ◁ (A.unit ≫ E.counit) = 𝟙 _ := by
    rw [← cancel_epi (E.counit ▷ 𝟙 a), Category.comp_id]
    exact hx.symm
  rw [id_whiskerLeft] at h1
  simpa using congrArg (fun x => (λ_ (𝟙 a)).inv ≫ x ≫ (λ_ (𝟙 a)).hom) h1

end Bicat

section Nerve

/-- The discrete simplicial set on a type with one element is terminal. -/
def isTerminalConst (T : Type u) [Unique T] :
    IsTerminal ((Functor.const SimplexCategoryᵒᵖ).obj T) :=
  IsTerminal.ofUniqueHom (fun _ => { app := fun _ => ↾fun _ => (default : T) })
    (fun _ _ => by ext; exact Subsingleton.elim (α := T) _ _)

/-- The simplex of `S` with prescribed vertices, all terminal Kan complexes (every
hom-object between them is terminal). -/
noncomputable def simplexOfTerminal {n : ℕ} (c : ULift.{u} (Fin (n + 1)) → KanComplexCat.{u})
    (hc : ∀ i, Nonempty (IsTerminal (c i).obj)) : kanComplexNerve.{u} _⦋n⦌ where
  obj i := c i.as
  map _ j := (isTerminalIhom (hc j.as).some _).from _
  map_id i := (isTerminalIhom (hc i.as).some _).hom_ext _ _
  map_comp _ _ k := (isTerminalIhom (hc k.as).some _).hom_ext _ _

/-- Simplices of `S` with the same terminal vertices are equal. -/
theorem eq_of_isTerminal {n : ℕ} (σ τ : kanComplexNerve.{u} _⦋n⦌) (h : ∀ i, σ.obj i = τ.obj i)
    (ht : ∀ i, Nonempty (IsTerminal (σ.obj i).obj)) : σ = τ :=
  EnrichedFunctor.ext _ h fun _ j =>
    (isTerminalIhom ((ht j).some.ofIso (eqToIso (congrArg (·.obj) (h j)))) _).hom_ext _ _

/-- An edge of `S` between terminal Kan complexes is an equivalence. -/
theorem nonempty_invStruct_of_isTerminal {s t : kanComplexNerve.{u} _⦋0⦌}
    (hs : IsTerminal (kanComplexNerveObj s)) (ht : IsTerminal (kanComplexNerveObj t))
    (f : Edge s t) : Nonempty (Edge.InvStruct f) := by
  have h0 : f.edge.obj ⟨⟨0⟩⟩ = s.obj ⟨⟨0⟩⟩ := congrArg (fun σ => σ.obj ⟨⟨0⟩⟩) f.src_eq
  have h1 : f.edge.obj ⟨⟨1⟩⟩ = t.obj ⟨⟨0⟩⟩ := congrArg (fun σ => σ.obj ⟨⟨0⟩⟩) f.tgt_eq
  let S := s.obj ⟨⟨0⟩⟩
  let T := t.obj ⟨⟨0⟩⟩
  have hS : Nonempty (IsTerminal S.obj) := ⟨hs⟩
  have hT : Nonempty (IsTerminal T.obj) := ⟨ht⟩
  let e : Edge t s := Edge.mk (simplexOfTerminal (n := 1) (fun i => ![T, S] i.down)
      (fun ⟨i⟩ => by fin_cases i <;> assumption))
    (eq_of_isTerminal _ _ (fun ⟨⟨i⟩⟩ => by fin_cases i; rfl)
      (fun ⟨⟨i⟩⟩ => by fin_cases i; exact hT))
    (eq_of_isTerminal _ _ (fun ⟨⟨i⟩⟩ => by fin_cases i; rfl)
      (fun ⟨⟨i⟩⟩ => by fin_cases i; exact hS))
  refine ⟨⟨e, ⟨simplexOfTerminal (n := 2) (fun i => ![S, T, S] i.down)
      (fun ⟨i⟩ => by fin_cases i <;> assumption), ?_, ?_, ?_⟩,
    ⟨simplexOfTerminal (n := 2) (fun i => ![T, S, T] i.down)
      (fun ⟨i⟩ => by fin_cases i <;> assumption), ?_, ?_, ?_⟩⟩⟩ <;>
  refine eq_of_isTerminal _ _ (fun ⟨⟨i⟩⟩ => ?_) (fun ⟨⟨i⟩⟩ => ?_) <;>
  fin_cases i <;>
  first
    | rfl
    | exact h0.symm
    | exact h1.symm
    | exact hS
    | exact hT

end Nerve

section Integral

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌} {f : Edge x y}
  (A : FiberAdjunction q f) (μ : 𝟙 _ ⟶ A.pull ≫ A.push) {T : QCat.{u}}

/-- Notation 4.1.6 is natural in the source, `∫ (g ≫ u) dμ = g ≫ ∫ u dμ`. -/
theorem fiberIntegral_whiskerRight_comp {c' c d : T ⟶ fiberQCat q y} (g : c' ⟶ c)
    (w : c ≫ A.pull ⟶ d ≫ A.pull) : A.integral μ (g ▷ A.pull ≫ w) = g ≫ A.integral μ w :=
  bicat_integral_whiskerRight_comp A.pull A.push μ A.adj.counit g w

/-- Notation 4.1.6 is natural in the target, `∫ (u ≫ g) dμ = ∫ u dμ ≫ g`. -/
theorem fiberIntegral_comp_whiskerRight {c d e : T ⟶ fiberQCat q y}
    (w : c ≫ A.pull ⟶ d ≫ A.pull) (g : d ⟶ e) :
    A.integral μ (w ≫ g ▷ A.pull) = A.integral μ w ≫ g :=
  bicat_integral_comp_whiskerRight A.pull A.push μ A.adj.counit w g

end Integral

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q] {D : BaseChange q}

/-- Degenerate case: no ∞-category is `(-3)`-semiadditive; the source's range `n ≥ -2` is part
of the definition, not a vacuous truth. -/
theorem not_isNSemiadditive_neg_three : ¬ IsNSemiadditive D (-3) :=
  fun h => absurd h.1 (by decide)

/-- Characterisation (Example 4.4.7, easy direction): if `C` is `(-1)`-semiadditive, the empty
Kan complex, a finite `(-1)`-type, is `C`-ambidextrous, not merely weakly. -/
theorem IsNSemiadditive.isAmbidextrousSpace_empty (hC : IsNSemiadditive D (-1)) :
    IsAmbidextrousSpace D emptySSet.{u} :=
  hC.2 _ isFiniteNType_neg_one_empty_and_not_neg_two.1

/-- Characterisation (Example 4.4.5, easiest instance): if `C` is `(-2)`-semiadditive, the point
`Δ[0]`, a finite `(-2)`-type, is `C`-ambidextrous. -/
theorem IsNSemiadditive.isAmbidextrousSpace_point (hC : IsNSemiadditive D (-2)) :
    IsAmbidextrousSpace D (Δ[0] : SSet.{u}) :=
  hC.2 _ (isFiniteNType_stdSimplex_zero _ le_rfl)

section Choices

variable {D' : BaseChange q} {n : ℤ} {s t : kanComplexNerve.{u} _⦋0⦌}

/-- Independence of choices: whether an ∞-category is `n`-semiadditive depends on `q` alone, not on
the adjunctions `f_! ⊣ f^*` and the kernel pairs. -/
theorem isNSemiadditive_iff : IsNSemiadditive D n ↔ IsNSemiadditive D' n :=
  ⟨ComplementaryLemmas.isNSemiadditive_of_choice D D', ComplementaryLemmas.isNSemiadditive_of_choice D' D⟩

/-- Independence of choices: two choices of `p_! ⊣ p^*` for the projection `p : X ⟶ *` are
isomorphic, the isomorphisms carry `μ_X` to `μ_X`, and every family has the same integral. -/
theorem IsNSemiadditive.exists_iso_unit (hC : IsNSemiadditive D n) (hC' : IsNSemiadditive D' n)
    {X : SSet.{u}} (hX : IsFiniteNType n X) (hs : Nonempty (kanComplexNerveObj s ≅ X))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) :
    ∃ (φ : (D.adj f).pull ≅ (D'.adj f).pull) (ψ : (D.adj f).push ≅ (D'.adj f).push),
      φ.hom ▷ (D.adj f).push ≫ (D'.adj f).pull ◁ ψ.hom ≫ (D'.adj f).adj.counit =
        (D.adj f).adj.counit ∧
      hC.unit hX hs ht f ≫ φ.hom ▷ (D.adj f).push ≫ (D'.adj f).pull ◁ ψ.hom =
        hC'.unit hX hs ht f ∧
      ∀ {T : QCat.{u + 1}} {c d : T ⟶ fiberQCat q t} (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull)
        (w' : c ≫ (D'.adj f).pull ⟶ d ≫ (D'.adj f).pull), w ≫ d ◁ φ.hom = c ◁ φ.hom ≫ w' →
          hC.integral hX hs ht f w = hC'.integral hX hs ht f w' :=
  have := D.quasicategory
  ⟨_, _, ComplementaryLemmas.choice_counit D.toBaseChangeData D'.toBaseChangeData f,
    ComplementaryLemmas.choice_spaceUnit hC hC' ht f hX hs,
    fun _ _ => ComplementaryLemmas.choice_spaceIntegral hC hC' ht f hX hs⟩

/-- Independence of choices: the `n`-fold sum map `[n]` depends on `q` alone, so neither a sign nor
a scalar is free. -/
theorem IsNSemiadditive.nFoldSum_eq_nFoldSum (hC : IsNSemiadditive D 0) (hC' : IsNSemiadditive D' 0)
    (n : ℕ) (hs : Nonempty (kanComplexNerveObj s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}
    (c : T ⟶ fiberQCat q t) :
    hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f c =
      hC'.nFoldSum n (isFiniteNType_zero_const _) hs ht f c :=
  ComplementaryLemmas.choice_nFoldSum ht f hC hC' n _ hs c

end Choices

section Integral

variable {n : ℤ} (hC : IsNSemiadditive D n) {X : SSet.{u}} (hX : IsFiniteNType n X)
  {s t : kanComplexNerve.{u} _⦋0⦌} (hs : Nonempty (kanComplexNerveObj s ≅ X))
  (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t)

/-- Characterisation: `μ_X` is the unit of an adjunction `p^* ⊣ p_!` whose counit is the
transformation `ν_p` of the weakly ambidextrous projection `p`. -/
theorem IsNSemiadditive.exists_adjunction_unit_counit :
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push,
      A.unit = hC.unit hX hs ht f ∧ A.counit = D.nu f ((hC.2 X hX).choose.2 hs ht f) :=
  ⟨_, rfl, ((hC.2 X hX).choose_spec hs ht f).choose_spec⟩

/-- Characterisation: integration is natural in the source, `∫_X (g ≫ u) dμ = g ≫ ∫_X u dμ`. -/
theorem IsNSemiadditive.integral_whiskerRight_comp {T : QCat.{u + 1}}
    {c' c d : T ⟶ fiberQCat q t} (g : c' ⟶ c) (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    hC.integral hX hs ht f (g ▷ (D.adj f).pull ≫ w) = g ≫ hC.integral hX hs ht f w :=
  fiberIntegral_whiskerRight_comp _ _ g w

/-- Characterisation: integration is natural in the target, `∫_X (u ≫ g) dμ = ∫_X u dμ ≫ g`. -/
theorem IsNSemiadditive.integral_comp_whiskerRight {T : QCat.{u + 1}}
    {c d e : T ⟶ fiberQCat q t} (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) (g : d ⟶ e) :
    hC.integral hX hs ht f (w ≫ g ▷ (D.adj f).pull) = hC.integral hX hs ht f w ≫ g :=
  fiberIntegral_comp_whiskerRight _ _ w g

/-- Characterisation: `μ_X` and `ν_p` satisfy the left triangle identity of `p^* ⊣ p_!`,
`(ν_p p^*) ∘ (p^* μ_X) = id_{p^*}`, for any proof that `p` is weakly ambidextrous. -/
theorem IsNSemiadditive.unit_leftZigzag_nu (hw : D.IsWeaklyAmbidextrous f) :
    leftZigzag (hC.unit hX hs ht f) (D.nu f hw) =
      (λ_ (D.adj f).pull).hom ≫ (ρ_ (D.adj f).pull).inv := by
  have h := ((hC.2 X hX).choose_spec hs ht f).choose.left_triangle
  rwa [((hC.2 X hX).choose_spec hs ht f).choose_spec] at h

/-- When the source `s` of the projection is terminal (`X` is a point), `μ_X` is a
section of the counit `φ_p` of `p_! ⊣ p^*`. -/
theorem IsNSemiadditive.unit_comp_counit_of_isTerminal (hs' : IsTerminal (kanComplexNerveObj s)) :
    hC.unit hX hs ht f ≫ (D.adj f).adj.counit = 𝟙 _ := by
  have hI := nonempty_invStruct_of_isTerminal hs' ht.some f
  have := D.isIso_counit f hI
  have hw := (hC.2 X hX).choose.2 hs ht f
  have hA := ((hC.2 X hX).choose_spec hs ht f).choose_spec
  refine bicat_unit_comp_counit _ (D.adj f).adj ?_
  rw [hA]
  exact (D.nu_comp_unit_of_invStruct f hI.some hw).1

end Integral

section Sum

variable (hC : IsNSemiadditive D 0) {S : Type u} [Finite S] {s t : kanComplexNerve.{u} _⦋0⦌}
  (hs : Nonempty (kanComplexNerveObj s ≅ (Functor.const SimplexCategoryᵒᵖ).obj S))
  (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}

/-- Characterisation (Remark 4.4.11): for a finite set `S`, the sum `Σ_{s∈S}` is integration
against the unit of the adjunction `p^* ⊣ p_!` with counit `ν_p`, `p : S ⟶ *`. -/
theorem IsNSemiadditive.sum_eq_integral {c d : T ⟶ fiberQCat q t}
    (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push,
      A.counit = D.nu f ((hC.2 _ (isFiniteNType_zero_const S)).choose.2 hs ht f) ∧
      hC.sum (isFiniteNType_zero_const S) hs ht f w = (D.adj f).integral A.unit w :=
  ⟨_, ((hC.2 _ (isFiniteNType_zero_const S)).choose_spec hs ht f).choose_spec, rfl⟩

/-- Characterisation (composition is bilinear): `Σ_s (φ_s ∘ g) = (Σ_s φ_s) ∘ g`. -/
theorem IsNSemiadditive.sum_whiskerRight_comp {c' c d : T ⟶ fiberQCat q t} (g : c' ⟶ c)
    (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    hC.sum (isFiniteNType_zero_const S) hs ht f (g ▷ (D.adj f).pull ≫ w) =
      g ≫ hC.sum (isFiniteNType_zero_const S) hs ht f w :=
  fiberIntegral_whiskerRight_comp _ _ g w

/-- Characterisation (composition is bilinear): `Σ_s (g ∘ φ_s) = g ∘ (Σ_s φ_s)`. -/
theorem IsNSemiadditive.sum_comp_whiskerRight {c d e : T ⟶ fiberQCat q t}
    (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) (g : d ⟶ e) :
    hC.sum (isFiniteNType_zero_const S) hs ht f (w ≫ g ▷ (D.adj f).pull) =
      hC.sum (isFiniteNType_zero_const S) hs ht f w ≫ g :=
  fiberIntegral_comp_whiskerRight _ _ w g

end Sum

/-- Degenerate case (singleton sum): for `S = {*}`, the sum of the pulled-back family `p^* g` is
`g`, `Σ_{s∈{*}} g = g`. -/
theorem IsNSemiadditive.sum_punit (hC : IsNSemiadditive D 0) {s t : kanComplexNerve.{u} _⦋0⦌}
    (hs : Nonempty (kanComplexNerveObj s ≅ (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u + 1}))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}
    {c d : T ⟶ fiberQCat q t} (g : c ⟶ d) :
    hC.sum (isFiniteNType_zero_const _) hs ht f (g ▷ (D.adj f).pull) = g := by
  have hμ := IsNSemiadditive.unit_comp_counit_of_isTerminal hC (isFiniteNType_zero_const _) hs ht
    f ((isTerminalConst _).ofIso hs.some.symm)
  have h1 : hC.sum (isFiniteNType_zero_const _) hs ht f (𝟙 (d ≫ (D.adj f).pull)) = 𝟙 d :=
    bicat_integral_id_of_comp _ _ _ _ hμ
  rw [← Category.comp_id (g ▷ (D.adj f).pull),
    IsNSemiadditive.sum_whiskerRight_comp hC hs ht f g (𝟙 _), h1, Category.comp_id]

section NFoldSum

variable (hC : IsNSemiadditive D 0) (n : ℕ) {s t : kanComplexNerve.{u} _⦋0⦌}
  (hs : Nonempty (kanComplexNerveObj s ≅ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))))
  (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}

/-- Characterisation (Notation 4.4.15): `[n]` is `∫_{Fin n} id dμ` against the unit of the
adjunction `p^* ⊣ p_!` with counit `ν_p`, `p : Fin n ⟶ *`. -/
theorem IsNSemiadditive.nFoldSum_eq_integral (c : T ⟶ fiberQCat q t) :
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push,
      A.counit = D.nu f ((hC.2 _ (isFiniteNType_zero_const _)).choose.2 hs ht f) ∧
      hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f c = (D.adj f).integral A.unit (𝟙 _) :=
  ⟨_, ((hC.2 _ (isFiniteNType_zero_const _)).choose_spec hs ht f).choose_spec, rfl⟩

/-- Characterisation: `[n]` is natural, `[n] ≫ g = g ≫ [n]` for every `g : c ⟶ d`. -/
theorem IsNSemiadditive.nFoldSum_comp {c d : T ⟶ fiberQCat q t} (g : c ⟶ d) :
    hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f c ≫ g =
      g ≫ hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f d :=
  let μ := hC.unit (isFiniteNType_zero_const _) hs ht f
  (fiberIntegral_comp_whiskerRight (D.adj f) μ (𝟙 _) g).symm.trans
    ((congrArg ((D.adj f).integral μ) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (fiberIntegral_whiskerRight_comp (D.adj f) μ g (𝟙 _)))

/-- Characterisation: `[n]` commutes with precomposition by `k : T' ⟶ T`,
`[n]_{k ≫ c} = k ◁ [n]_c`. -/
theorem IsNSemiadditive.nFoldSum_whiskerLeft {T' : QCat.{u + 1}} (k : T' ⟶ T)
    (c : T ⟶ fiberQCat q t) :
    hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f (k ≫ c) =
      k ◁ hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f c :=
  bicat_integral_id_whiskerLeft _ _ _ _ k c

end NFoldSum

/-- Degenerate case: the `1`-fold sum map is the identity, `[1] = id_c`. -/
theorem IsNSemiadditive.nFoldSum_one (hC : IsNSemiadditive D 0) {s t : kanComplexNerve.{u} _⦋0⦌}
    (hs : Nonempty (kanComplexNerveObj s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 1))))
    (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}
    (c : T ⟶ fiberQCat q t) :
    hC.nFoldSum 1 (isFiniteNType_zero_const _) hs ht f c = 𝟙 c :=
  bicat_integral_id_of_comp _ _ _ _ (IsNSemiadditive.unit_comp_counit_of_isTerminal hC _ hs ht
    f ((isTerminalConst _).ofIso hs.some.symm))

section Values

variable (hC : IsNSemiadditive D 0) {s t : kanComplexNerve.{u} _⦋0⦌}
  (ht : Nonempty (IsTerminal (kanComplexNerveObj t))) (f : Edge s t) {T : QCat.{u + 1}}
  [Preadditive (T ⟶ fiberQCat q t)]
  (hq : ∀ (c d : T ⟶ fiberQCat q s) (α β : c ⟶ d),
    (∀ i : Edge t s, α ▷ (D.adj i).pull = β ▷ (D.adj i).pull) → α = β)
  (hq₀ : ∀ o : kanComplexNerve.{u} _⦋0⦌, IsEmpty ((kanComplexNerveObj o) _⦋0⦌) →
    ∀ c d : T ⟶ fiberQCat q o, Subsingleton (c ⟶ d))

include hq hq₀

/-- The sum of a family over a finite set `S` adds its values at the elements of `S`, in any
preadditive structure on the maps. -/
theorem IsNSemiadditive.sum_eq_sum_valueAt {S : Type u} [Fintype S]
    (hs : Nonempty (kanComplexNerveObj s ≅ (Functor.const SimplexCategoryᵒᵖ).obj S))
    (i : S ≃ Edge t s) (σ : ∀ x, Edge.CompStruct (i x) f (.id t)) {c d : T ⟶ fiberQCat q t}
    (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    hC.sum (isFiniteNType_zero_const S) hs ht f w =
      ∑ x, ComplementaryLemmas.valueAt D.toBaseChangeData (σ x) w :=
  have ⟨_, hA, h⟩ := IsNSemiadditive.sum_eq_integral hC hs ht f w
  h.trans (ComplementaryLemmas.spaceIntegral_eq_sum D hs.some ht.some hq hq₀ hA i σ w)

/-- The map `[n]` is multiplication by `n`, in any preadditive structure on the maps. -/
theorem IsNSemiadditive.nFoldSum_eq_nsmul (n : ℕ)
    (hs : Nonempty (kanComplexNerveObj s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n)))) (c : T ⟶ fiberQCat q t) :
    hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f c = n • 𝟙 c := by
  obtain ⟨_, hA, h⟩ := IsNSemiadditive.nFoldSum_eq_integral hC n hs ht f c
  rw [h, ComplementaryLemmas.spaceIntegral_id D hs.some ht.some hq hq₀ hA c, Fintype.card_ulift,
    Fintype.card_fin]

end Values

section LocalSystems

open ComplementaryLemmas.LocalSystemFibre

variable {C : QCat.{u + 1}} [InnerFibration (LocalSystemCat.proj C)]
  {D : BaseChange (LocalSystemCat.proj C)} (hC : IsNSemiadditive D 0)
  {s t : kanComplexNerve.{u} _⦋0⦌} (ht : Nonempty (IsTerminal (kanComplexNerveObj t)))
  (f : Edge s t) {T : QCat.{u + 1}} [Preadditive (T ⟶ fiberQCat (LocalSystemCat.proj C) t)]

/-- **For local systems in `C`, the sum over a finite set is the sum of the values** at its points,
in any preadditive structure on the maps. -/
theorem IsNSemiadditive.sum_localSystem {S : Type u} [Fintype S]
    (hs : Nonempty (kanComplexNerveObj s ≅ (Functor.const SimplexCategoryᵒᵖ).obj S))
    (i : S ≃ Edge t s) (σ : ∀ x, Edge.CompStruct (i x) f (.id t))
    {c d : T ⟶ fiberQCat (LocalSystemCat.proj C) t}
    (w : c ≫ (D.adj f).pull ⟶ d ≫ (D.adj f).pull) :
    hC.sum (isFiniteNType_zero_const S) hs ht f w =
      ∑ x, ComplementaryLemmas.valueAt D.toBaseChangeData (σ x) w :=
  IsNSemiadditive.sum_eq_sum_valueAt hC ht f
    (fun _ _ _ _ => eq_of_whiskerRight_points ht.some hs.some _)
    (fun _ => subsingleton_hom_of_isEmpty) hs i σ w

/-- **For local systems in `C`, the `n`-fold sum map is `n` times the identity**, in any preadditive
structure on the maps. -/
theorem IsNSemiadditive.nFoldSum_localSystem (n : ℕ)
    (hs : Nonempty (kanComplexNerveObj s ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin n))))
    (c : T ⟶ fiberQCat (LocalSystemCat.proj C) t) :
    hC.nFoldSum n (isFiniteNType_zero_const _) hs ht f c = n • 𝟙 c :=
  IsNSemiadditive.nFoldSum_eq_nsmul hC ht f
    (fun _ _ _ _ => eq_of_whiskerRight_points ht.some hs.some _)
    (fun _ => subsingleton_hom_of_isEmpty) n hs c

end LocalSystems

end SemiadditiveSanity

end SSet

namespace CategoryTheory.AdditiveSanity

/-- For a ring `R`, the category of `R`-modules is additive. -/
theorem isAdditiveCategory_moduleCat (R : Type u) [Ring R] :
    IsAdditiveCategory (ModuleCat.{v} R) :=
  ⟨inferInstance, inferInstance⟩

/-- The category of abelian groups is additive. -/
theorem isAdditiveCategory_addCommGrpCat : IsAdditiveCategory AddCommGrpCat.{u} :=
  ⟨inferInstance, inferInstance⟩

/-- Test (non-instance): the category of sets is not additive; a preadditive structure would
give a zero morphism `PUnit ⟶ PEmpty`. -/
theorem not_isAdditiveCategory_type : ¬ IsAdditiveCategory (Type u) := by
  rintro ⟨_, -⟩
  exact isEmptyElim ((0 : (PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) PUnit.unit)

/-- Degenerate case (non-instance): the empty category is preadditive but not additive, since the
empty biproduct would be an object. -/
theorem not_isAdditiveCategory_empty : ¬ IsAdditiveCategory (Discrete PEmpty.{u + 1}) := by
  rintro ⟨_, h⟩
  obtain ⟨⟨⟨⟨⟨⟩⟩⟩, -⟩⟩ :=
    ((h.out 0).has_biproduct (Fin.elim0 : Fin 0 → Discrete PEmpty.{u + 1})).exists_biproduct

end CategoryTheory.AdditiveSanity
