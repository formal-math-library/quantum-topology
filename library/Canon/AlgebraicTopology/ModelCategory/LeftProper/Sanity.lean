import Canon.AlgebraicTopology.ModelCategory.LeftProper
import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Topology.CWComplex.Classical.Finite

universe v u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Set Topology

namespace HomotopicalAlgebra.Sanity

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- Agreement: left properness is May–Ponto's condition on pushout squares `f, i, j, g` with `i` a
cofibration and `f` a weak equivalence (conclusion on `g : X ⟶ Y`, not on `j`). -/
theorem isLeftProper_iff : IsLeftProper C ↔ ∀ ⦃A B X Y : C⦄ (i : A ⟶ X) (f : A ⟶ B) (j : B ⟶ Y)
    (g : X ⟶ Y), IsPushout f i j g → Cofibration i → WeakEquivalence f → WeakEquivalence g where
  mp h _ _ _ _ i _ _ _ sq hi hf := by
    rw [cofibration_iff] at hi
    rw [weakEquivalence_iff] at hf ⊢
    exact (h.isStableUnderCobaseChangeAlong i hi).of_isPushout sq.flip hf
  mpr h := ⟨fun _ _ i hi => ⟨fun {_ _ _ _ _} sq hg => (weakEquivalence_iff _).1
    (h i _ _ _ sq.flip ((cofibration_iff _).2 hi) ((weakEquivalence_iff _).2 hg))⟩⟩

/-- Canon's right properness `IsRightProper` (reused by this module) is the stability of
the weak equivalences under base change along fibrations, the dual of `IsLeftProper`. -/
theorem isRightProper_iff_isStableUnderBaseChangeAgainst (D : Type u) [Category.{v} D]
    [CategoryWithWeakEquivalences D] [CategoryWithFibrations D] :
    IsRightProper D ↔ (weakEquivalences D).IsStableUnderBaseChangeAgainst (fibrations D) where
  mp h := ⟨fun _ _ _ hp => ⟨fun {_ _ _ _ _} sq hg => h.weakEquivalence_of_isPullback sq.flip hp hg⟩⟩
  mpr h := ⟨fun sq hp hw => (h.isStableUnderBaseChangeAlong _ hp).of_isPullback sq.flip hw⟩

/-- Agreement: right properness is May–Ponto's condition on pullback squares `g, q, p, f` with `p`
a fibration and `f` a weak equivalence (conclusion on `g : D ⟶ E`). -/
theorem isRightProper_iff : IsRightProper C ↔ ∀ ⦃A B D E : C⦄ (p : E ⟶ B) (f : A ⟶ B)
    (g : D ⟶ E) (q : D ⟶ A), IsPullback g q p f → Fibration p → WeakEquivalence f →
      WeakEquivalence g where
  mp h _ _ _ _ p _ _ _ sq hp hf := by
    rw [fibration_iff] at hp
    rw [weakEquivalence_iff] at hf ⊢
    exact h.weakEquivalence_of_isPullback sq hp hf
  mpr h := ⟨fun {_ _ _ _ _ _ p _} sq hp hw => (weakEquivalence_iff _).1
    (h p _ _ _ sq ((fibration_iff _).2 hp) ((weakEquivalence_iff _).2 hw))⟩

/-- Characterisation (duality): `C` is right proper iff the opposite model category is left
proper. -/
theorem isLeftProper_op_iff : IsLeftProper Cᵒᵖ ↔ IsRightProper C :=
  (Iff.trans ⟨fun h => ⟨fun _ _ p hp => ⟨fun {_ _ _ _ _} sq hg =>
    (h.isStableUnderCobaseChangeAlong p.op hp).of_isPushout sq.op hg⟩⟩,
    fun h => ⟨fun _ _ p hp => ⟨fun {_ _ _ _ _} sq hg =>
    (h.isStableUnderBaseChangeAlong p.unop hp).of_isPullback sq.unop hg⟩⟩⟩
    (isRightProper_iff_isStableUnderBaseChangeAgainst C).symm)

/-- Characterisation (duality): `C` is left proper iff the opposite model category is right
proper. -/
theorem isRightProper_op_iff : IsRightProper Cᵒᵖ ↔ IsLeftProper C :=
  (isRightProper_iff_isStableUnderBaseChangeAgainst Cᵒᵖ).trans
    ⟨fun h => ⟨fun _ _ i hi => ⟨fun {_ _ _ _ _} sq hg =>
      (h.isStableUnderBaseChangeAlong i.op hi).of_isPullback sq.op hg⟩⟩,
    fun h => ⟨fun _ _ p hp => ⟨fun {_ _ _ _ _} sq hg =>
      (h.isStableUnderCobaseChangeAlong p.unop hp).of_isPushout sq.unop hg⟩⟩⟩

/-- Characterisation (self-duality): properness is invariant under passing to the opposite. -/
theorem isProper_op_iff : IsProper Cᵒᵖ ↔ IsProper C :=
  ⟨fun h => ⟨(isRightProper_op_iff C).1 h.2, (isLeftProper_op_iff C).1 h.1⟩,
    fun h => ⟨(isLeftProper_op_iff C).2 h.2, (isRightProper_op_iff C).2 h.1⟩⟩

/-- Degenerate case: if the weak equivalences are exactly the isomorphisms, the category is
proper (for any cofibrations and fibrations): isomorphisms are stable under every pushout and
every pullback. -/
theorem isProper_of_weakEquivalences_eq_isomorphisms (D : Type u) [Category.{v} D]
    [CategoryWithWeakEquivalences D] [CategoryWithCofibrations D] [CategoryWithFibrations D]
    (h : weakEquivalences D = isomorphisms D) : IsProper D := by
  refine ⟨?_, ⟨fun {_ _ _ _ _ _ _ _} sq _ hw => ?_⟩⟩
  · rw [IsLeftProper, h]
    infer_instance
  · rw [h] at hw ⊢
    exact (isomorphisms D).of_isPullback sq.flip hw

/-- Non-instance: in `Type` with every map a cofibration and the weak equivalences the maps
between subsingleton types, left properness fails: `PEmpty ⟶ PUnit` is a weak equivalence, but
its pushout `Bool ⟶ Bool ⊕ PUnit` along the cofibration `PEmpty ⟶ Bool` is not. -/
theorem not_isLeftProper_subsingleton :
    letI : CategoryWithWeakEquivalences Type := ⟨fun X Y _ => Subsingleton X ∧ Subsingleton Y⟩
    letI : CategoryWithCofibrations Type := ⟨⊤⟩
    ¬ IsLeftProper Type := by
  intro h
  have sq := IsPushout.of_is_coproduct (Types.binaryCoproductColimit Bool PUnit)
    Types.isInitialPEmpty
  obtain ⟨hB, -⟩ := (h.isStableUnderCobaseChangeAlong _ trivial).of_isPushout sq
    ⟨inferInstanceAs (Subsingleton PEmpty), inferInstanceAs (Subsingleton PUnit)⟩
  exact Bool.false_ne_true (hB.elim false true)

/-- Characterisation (duality): the left gluing lemma in `Cᵒᵖ` is the right gluing lemma in
`C`. -/
theorem leftGluingLemma_op_iff : LeftGluingLemma Cᵒᵖ ↔ RightGluingLemma C := by
  constructor
  · intro hL _ _ _ _ _ _ _ _ i k j l f g h fst snd fst' snd' φ sq sq' e₁ e₂ e₃ e₄ hi hj hf hg hh
    exact hL j.op l.op i.op k.op f.op g.op h.op fst'.op snd'.op fst.op snd.op φ.op sq'.op.flip
      sq.op.flip (congrArg Quiver.Hom.op e₁.symm) (congrArg Quiver.Hom.op e₂.symm)
      (congrArg Quiver.Hom.op e₃) (congrArg Quiver.Hom.op e₄) hj hi hf hg hh
  · intro hR _ _ _ _ _ _ _ _ i k j l f g h inl inr inl' inr' φ sq sq' e₁ e₂ e₃ e₄ hi hj hf hg hh
    exact hR j.unop l.unop i.unop k.unop f.unop g.unop h.unop inl'.unop inr'.unop inl.unop
      inr.unop φ.unop sq'.unop.flip sq.unop.flip (congrArg Quiver.Hom.unop e₁.symm)
      (congrArg Quiver.Hom.unop e₂.symm) (congrArg Quiver.Hom.unop e₃)
      (congrArg Quiver.Hom.unop e₄) hj hi hf hg hh

/-- Characterisation (easy half of May–Ponto's Lemma 15.4.4): the left gluing lemma implies left
properness, by gluing the map of spans `(𝟙, 𝟙, f) : (X ← A → A) ⟶ (X ← A → B)`. -/
theorem isLeftProper_of_leftGluingLemma (hL : LeftGluingLemma C) : IsLeftProper C :=
  ⟨fun _ _ i hi => ⟨fun {_ _ f' g' g} sq hg => hL i (𝟙 _) i g (𝟙 _) (𝟙 _) g (𝟙 _) i g' f' g'
    (IsPushout.id_vert i) sq (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Category.id_comp]) (by simp only [Category.id_comp]) sq.w hi hi
    ((weakEquivalences C).id_mem _) ((weakEquivalences C).id_mem _) hg⟩⟩

/-- Characterisation (dual easy half): the right gluing lemma implies right properness. -/
theorem isRightProper_of_rightGluingLemma (hR : RightGluingLemma C) :
    IsRightProper C :=
  (isLeftProper_op_iff C).1
    (isLeftProper_of_leftGluingLemma Cᵒᵖ ((leftGluingLemma_op_iff C).2 hR))

/-- Degenerate case: if the weak equivalences are exactly the isomorphisms, both gluing lemmas
hold: a map of pushouts (pullbacks) induced by an isomorphism of spans (cospans) is an
isomorphism, with inverse induced by `(f⁻¹ ≫ inl, h⁻¹ ≫ inr)` (resp. `(fst' ≫ f⁻¹, snd' ≫ h⁻¹)`). -/
theorem leftGluingLemma_of_weakEquivalences_eq_isomorphisms
    (hW : weakEquivalences C = isomorphisms C) : LeftGluingLemma C ∧ RightGluingLemma C := by
  constructor
  · intro _ _ _ _ _ _ _ _ i k j l f g h inl inr inl' inr' φ sq sq' e₁ e₂ e₃ e₄ _ _ hf hg hh
    rw [hW] at hf hg hh ⊢
    have : IsIso f := hf
    have : IsIso g := hg
    have : IsIso h := hh
    have hj : j ≫ inv f = inv g ≫ i := by
      rw [IsIso.comp_inv_eq, Category.assoc, e₁, IsIso.inv_hom_id_assoc]
    have hl : l ≫ inv h = inv g ≫ k := by
      rw [IsIso.comp_inv_eq, Category.assoc, e₂, IsIso.inv_hom_id_assoc]
    have w : j ≫ inv f ≫ inl = l ≫ inv h ≫ inr := by
      simp only [← Category.assoc, hj, hl]
      simp only [Category.assoc, sq.w]
    refine ⟨⟨sq'.desc (inv f ≫ inl) (inv h ≫ inr) w, sq.hom_ext ?_ ?_, sq'.hom_ext ?_ ?_⟩⟩
    · rw [reassoc_of% e₃, sq'.inl_desc, IsIso.hom_inv_id_assoc, Category.comp_id]
    · rw [reassoc_of% e₄, sq'.inr_desc, IsIso.hom_inv_id_assoc, Category.comp_id]
    · rw [sq'.inl_desc_assoc, Category.assoc, e₃, IsIso.inv_hom_id_assoc, Category.comp_id]
    · rw [sq'.inr_desc_assoc, Category.assoc, e₄, IsIso.inv_hom_id_assoc, Category.comp_id]
  · intro _ _ _ _ _ _ _ _ i k j l f g h fst snd fst' snd' φ sq sq' e₁ e₂ e₃ e₄ _ _ hf hg hh
    rw [hW] at hf hg hh ⊢
    have : IsIso f := hf
    have : IsIso g := hg
    have : IsIso h := hh
    have hi : inv f ≫ i = j ≫ inv g := by
      rw [IsIso.eq_comp_inv, Category.assoc, e₁, IsIso.inv_hom_id_assoc]
    have hk : inv h ≫ k = l ≫ inv g := by
      rw [IsIso.eq_comp_inv, Category.assoc, e₂, IsIso.inv_hom_id_assoc]
    have w : (fst' ≫ inv f) ≫ i = (snd' ≫ inv h) ≫ k := by
      simp only [Category.assoc, hi, hk]
      simp only [← Category.assoc, sq'.w]
    refine ⟨⟨sq.lift (fst' ≫ inv f) (snd' ≫ inv h) w, sq.hom_ext ?_ ?_, sq'.hom_ext ?_ ?_⟩⟩
    · rw [Category.assoc, sq.lift_fst, reassoc_of% e₃, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, sq.lift_snd, reassoc_of% e₄, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, e₃, sq.lift_fst_assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, e₄, sq.lift_snd_assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]

end HomotopicalAlgebra.Sanity

namespace SSet.Sanity

end SSet.Sanity

namespace TopCat.Sanity

open TopCat.modelCategoryQuillen unitInterval

/-- `i₀` (Canon's `TopCat.diskCylinderInclusion`, reused for `J`) lands exactly in the
`0`-end `Dⁿ × {0}` of the cylinder. -/
theorem range_diskCylinderInclusion (n : ℕ) :
    Set.range (diskCylinderInclusion.{0} n) = {p | p.2 = 0} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg Prod.snd hy).symm
  · rintro (rfl : t = 0)
    exact ⟨x, rfl⟩

/-- `i₀` is injective: it is an inclusion, not a collapse. -/
theorem injective_diskCylinderInclusion (n : ℕ) :
    Function.Injective (diskCylinderInclusion.{0} n) :=
  fun _ _ h => congrArg Prod.fst h

/-- Attaching the single cell `g i` along `a` (a pushout square) is a one-step relative cell
complex. -/
noncomputable def oneCellComplex {D : Type*} [Category D] {α : Type*} {A B : α → D}
    (g : (i : α) → A i ⟶ B i) {X Y : D} {f : X ⟶ Y} (i : α) {a : A i ⟶ X} {b : B i ⟶ Y}
    (sq : IsPushout a (g i) f b) : RelativeCellComplex.{0} (fun (_ : Fin 2) => g) f :=
  have hf : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms g)).pushouts f :=
    ⟨_, _, _, _, _, MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk i), sq⟩
  let t := MorphismProperty.TransfiniteCompositionOfShape.ofMem _ hf
  { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
    attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }

/-- Characterisation (easiest instance): attaching one `n`-cell along any map is a
q-cofibration; for `n = 0` and `X = ∅` this is `∅ ⟶ D⁰`. -/
theorem cofibration_of_isPushout {X Y : TopCat.{0}} {f : X ⟶ Y} (n : ℕ)
    {a : ∂𝔻 n ⟶ X} {b : 𝔻 n ⟶ Y} (sq : IsPushout a (diskBoundaryInclusion n) f b) :
    cofibrations TopCat.{0} f :=
  MorphismProperty.le_retracts _ _ ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨oneCellComplex (fun n : ℕ => diskBoundaryInclusion.{0} n) n sq⟩⟩

/-- The map from the indiscrete space on `Z` to the point. -/
def indiscreteToPt (Z : Type) : TopCat.trivial.obj Z ⟶ TopCat.of PUnit :=
  TopCat.ofHom (X := TopCat.trivial.obj Z) (Y := PUnit) ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The map from the indiscrete space on a nonempty `Z` to the point lifts against every
boundary inclusion `∂Dⁿ ⟶ Dⁿ`. -/
lemma rlp_indiscreteToPt (Z : Type) [Nonempty Z] :
    (MorphismProperty.ofHoms fun n : ℕ => diskBoundaryInclusion.{0} n).rlp (indiscreteToPt Z) := by
  rintro _ _ _ ⟨n⟩
  have hi : Function.Injective (diskBoundaryInclusion.{0} n) :=
    (TopCat.mono_iff_injective _).1 inferInstance
  exact ⟨fun {top _} _ => ⟨⟨{
    l := TopCat.ofHom (Y := TopCat.trivial.obj Z) ⟨Function.extend
      (diskBoundaryInclusion.{0} n) top (fun _ => Classical.arbitrary Z), continuous_top⟩
    fac_left := TopCat.ext fun x =>
      hi.extend_apply (ConcreteCategory.hom top) (fun _ => Classical.arbitrary Z) x
    fac_right := TopCat.ext fun _ => rfl }⟩⟩⟩

/-- Non-instance: every q-cofibration is injective, so e.g. the fold map `∗ ⊔ ∗ ⟶ ∗` is not
one. -/
theorem injective_of_cofibration {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : cofibrations TopCat.{0} f) : Function.Injective f := by
  have key : HomotopicalAlgebra.cellRetracts.{0, 0} (fun n : ℕ => diskBoundaryInclusion.{0} n) ≤
      (MorphismProperty.ofHoms fun n : ℕ => diskBoundaryInclusion.{0} n).rlp.llp := by
    refine MorphismProperty.retracts_le_iff.2 ?_
    rintro _ _ f ⟨J, _, _, _, _, ⟨c⟩⟩
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ J _
      (MorphismProperty.TransfiniteCompositionOfShape.mem _
        ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE
          (MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_llp_rlp _))))
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun x => isEmptyElim x
  · let u : X ⟶ TopCat.trivial.obj X :=
      TopCat.ofHom (Y := TopCat.trivial.obj X) ⟨id, continuous_top⟩
    have := key _ hf (indiscreteToPt X) (rlp_indiscreteToPt X)
    have sq : CommSq u f (indiscreteToPt X)
        (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) := ⟨TopCat.ext fun _ => rfl⟩
    intro x y h
    have h1 : sq.lift (f x) = sq.lift (f y) := by rw [h]
    exact (ConcreteCategory.congr_hom sq.fac_left x).symm.trans
      (h1.trans (ConcreteCategory.congr_hom sq.fac_left y))

/-- Degenerate case: every map out of the empty space is a q-fibration (there is no map `Iⁿ ⟶ ∅`
to lift), although it is not surjective. -/
theorem fibration_of_isEmpty {X Y : TopCat.{0}} (p : X ⟶ Y) [IsEmpty X] :
    fibrations TopCat.{0} p :=
  fun _ g _ _ => isEmptyElim (g fun _ => 0)

/-- Instance: every identity map is a q-weak equivalence (bijective on `π₀` and on every `πₙ`). -/
theorem weakEquivalence_id (X : TopCat.{0}) : weakEquivalences TopCat.{0} (𝟙 X) := by
  show DeltaGenerated.weakHomotopyEquivalences ((𝟭 TopCat ⋙ TopCat.toDeltaGenerated).map (𝟙 X))
  rw [CategoryTheory.Functor.map_id]
  refine ⟨?_, fun n x => ?_⟩
  · convert Function.bijective_id
    ext y
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y
    rfl
  · constructor
    · intro a b hab
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      exact hab
    · intro b
      induction b using Quotient.inductionOn' with | h a => exact ⟨Quotient.mk'' a, rfl⟩

/-- The inclusion `∗ ⟶ I` of the point `0` into the unit interval. -/
def zeroToInterval : TopCat.of PUnit ⟶ TopCat.of I :=
  TopCat.ofHom (ContinuousMap.const _ 0)

/-- Non-instance: `∗ ⟶ I` at `0` is not a q-fibration: the path `t ↦ t` in `I` starting at the
image `0` of the point has no lift to the point. -/
theorem not_fibration_zeroToInterval : ¬ fibrations TopCat.{0} zeroToInterval := by
  intro h
  obtain ⟨G, -, hG⟩ := h 0 (ContinuousMap.const _ PUnit.unit)
    ⟨fun p => p.2, continuous_snd⟩ (fun c => rfl)
  have := congrArg (fun F : C((Fin 0 → I) × I, I) => F (Fin.elim0, 1)) hG
  exact zero_ne_one (this : (0 : I) = 1)

/-- Non-instance: `∅ ⟶ ∗` is not a q-weak equivalence (it is not surjective on `π₀`), although
it is bijective on every `πₙ` at every basepoint. -/
theorem not_weakEquivalence_empty_to_point :
    ¬ weakEquivalences TopCat.{0} (TopCat.isInitialPEmpty.to (TopCat.of PUnit)) := by
  rintro ⟨⟨-, hs⟩, -⟩
  obtain ⟨x, -⟩ := hs (ZerothHomotopy.mk PUnit.unit)
  exact PEmpty.elim (Quotient.out x)

end TopCat.Sanity

namespace Topology.Sanity

open Metric Real

instance : CWSpace (Fin 3) where
  toT2Space := inferInstance
  toCWComplex := CWComplex.ofDiscreteTopology

/-- The cells of the discrete CW complex `Fin 3`: three `0`-cells and nothing else. -/
def cellsFin3Equiv : (Σ n, _root_.Topology.CWComplex.cell (univ : Set (Fin 3)) n) ≃ Fin 3 where
  toFun p := match p with
    | ⟨0, c⟩ => (c : (univ : Set (Fin 3))).1
    | ⟨_ + 1, c⟩ => (c : PEmpty).elim
  invFun x := ⟨0, (⟨x, trivial⟩ : (univ : Set (Fin 3)))⟩
  left_inv p := match p with
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, c⟩ => (c : PEmpty).elim
  right_inv _ := rfl

/-- The discrete space on three points has `κ(X) = 3` cells (all of dimension `0`). -/
theorem numCells_fin3 : CWSpace.numCells (Fin 3) = 3 :=
  (Cardinal.mk_congr cellsFin3Equiv).trans
    (by simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat])

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa only [Circle.coe_one, neg_inj] using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
noncomputable def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    exact mul_div_cancel_left₀ _ pi_ne_zero
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa only [Circle.coe_neg] using exp_arg_mul_I_circle (-y)

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, neg_neg, inv_one]

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (Mathlib's class, without Hausdorff). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by
        simp only [circleMap, PartialEquiv.single_source, ball, Matrix.empty_eq, dist_self,
          zero_lt_one, ofPred_true, eq_univ_iff_forall, mem_singleton_iff, implies_true]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by
        simp only [Matrix.zero_empty, sphere_eq_empty_of_subsingleton one_ne_zero, not_lt_zero,
          iUnion_of_empty, iUnion_empty, mapsTo_empty_iff]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The circle `S¹ = e⁰ ∪ e¹` is a CW complex: one 0-cell `1`, one 1-cell attached along the
constant map `S⁰ → {1}`. Milnor–Stasheff, Characteristic Classes, §6 (the sphere `Sⁿ` with one
0-cell and one `n`-cell, `n = 1`). -/
noncomputable instance circleCWSpace : _root_.Topology.CWSpace Circle where
  toT2Space := inferInstance
  toCWComplex := circleCWComplex

/-- The cells of `S¹ = e⁰ ∪ e¹`, one in each of the dimensions `0` and `1`. -/
def circleCellsEquiv : (Σ n, circleCell n) ≃ Fin 2 where
  toFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨_ + 2, c⟩ => PEmpty.elim c
  invFun
    | 0 => ⟨0, ()⟩
    | 1 => ⟨1, ()⟩
  left_inv
    | ⟨0, ()⟩ => rfl
    | ⟨1, ()⟩ => rfl
    | ⟨_ + 2, c⟩ => PEmpty.elim c
  right_inv
    | 0 => rfl
    | 1 => rfl

/-- The circle `S¹ = e⁰ ∪ e¹` has `κ(S¹) = 2` cells: cells of all dimensions are counted,
and cells, not points. -/
theorem numCells_circle : CWSpace.numCells Circle = 2 :=
  (Cardinal.mk_congr circleCellsEquiv).trans
    (by simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat])

/-- The empty subcomplex of `Fin 3`. -/
def emptySubcomplex : RelCWComplex.Subcomplex (univ : Set (Fin 3)) where
  carrier := ∅
  I _ := ∅
  closed' := isClosed_empty
  union' := by simp only [iUnion_of_empty, iUnion_empty, union_self]

end Topology.Sanity

namespace TopPair.Sanity

open Topology.Sanity

/-- The constant homology pretheory with value `G` in every degree, relative and absolute, and
zero boundary maps. It satisfies none of the axioms beyond functoriality; only its coefficient
groups `E_n(∗) = G` and relative groups matter here. -/
def constTheory (G : AddCommGrpCat.{0}) :
    HomologyPretheory.{0} AddCommGrpCat.{0} (ComplexShape.down ℤ) where
  Hₚ _ := (Functor.const TopPair.{0}).obj G
  H _ := (Functor.const TopCat.{0}).obj G
  iso _ := Iso.refl _
  δ _ _ := 0
  shape_δ _ _ _ := rfl

/-- With `E_n(∗) = ℤ/2` for all `n ∈ ℤ`, `⊕_n E_n(∗)` is countably infinite (the direct
sum, not the product, which would have cardinality `2^ℵ₀`). -/
theorem coefficientCardinal_constZModTwo :
    (constTheory (AddCommGrpCat.of (ZMod 2))).coefficientCardinal = Cardinal.aleph0 := by
  show Cardinal.mk (Π₀ _ : ℤ, ZMod 2) = Cardinal.aleph0
  have : Infinite (Π₀ _ : ℤ, ZMod 2) := Infinite.of_injective _
    (DFinsupp.single_left_injective (b := fun _ : ℤ => (1 : ZMod 2)) fun _ => by decide)
  exact Cardinal.mk_eq_aleph0 _

/-- `ℵ₀` is an admissible `κ` for the theory with `E_n(∗) = ℤ/2`. -/
theorem isCoefficientBound_aleph0 :
    (constTheory (AddCommGrpCat.of (ZMod 2))).IsCoefficientBound Cardinal.aleph0 :=
  ⟨Cardinal.isRegular_aleph0, coefficientCardinal_constZModTwo.le⟩

/-- Non-instance: `κ = 1` bounds the coefficients of the zero theory but is not regular, so it is
not admissible. -/
theorem not_isCoefficientBound_one :
    ¬ (constTheory (AddCommGrpCat.of PUnit)).IsCoefficientBound 1 :=
  fun h => absurd h.1.aleph0_le (not_le.2 Cardinal.one_lt_aleph0)

/-- Degenerate case: for the zero theory, `∅ ⊆ Fin 3` (with `κ(Fin 3) = 3`) is in the class `K`
for `κ = 3` (the bound is `≤`, not `<`). -/
theorem acyclicCWPairs_emptyInclusion :
    (constTheory (AddCommGrpCat.of PUnit)).acyclicCWPairs 3
      (TopCat.ofHom ⟨((↑) : emptySubcomplex → Fin 3), continuous_subtype_val⟩) :=
  ⟨Fin 3, inferInstance, inferInstance, emptySubcomplex, numCells_fin3.le,
    fun _ => AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit), ⟨Iso.refl _⟩⟩

/-- Non-instance: for a theory with `E_*(B, A) = ℤ/2 ≠ 0` on every pair, the class `K` is empty. -/
theorem not_acyclicCWPairs_constZModTwo (κ : Cardinal.{0}) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ¬ (constTheory (AddCommGrpCat.of (ZMod 2))).acyclicCWPairs κ f := by
  rintro ⟨_, _, _, _, -, h, -⟩
  have : Subsingleton (ZMod 2) := AddCommGrpCat.subsingleton_of_isZero (h 0)
  exact absurd (Subsingleton.elim (0 : ZMod 2) 1) (by decide)

/-- Every set `K` of representatives for the zero theory and `κ = 3` is nonempty: it must
represent `∅ ⊆ Fin 3`. -/
theorem nonempty_ι (G : (constTheory (AddCommGrpCat.of PUnit)).AcyclicCWPairGenerators 3) :
    Nonempty G.ι :=
  (G.exists_iso _ acyclicCWPairs_emptyInclusion).elim fun a _ => ⟨a⟩

noncomputable section Generators

variable (E : TopPair.HomologyPretheory.{u} AddCommGrpCat.{u} (ComplexShape.down ℤ))
  (κ : Cardinal.{u})

/-- The carrier of the representatives: a set of size `κ · 2^ℵ₀`. -/
abbrev Carrier : Type u := κ.out × ULift.{u} (ℕ → ℝ)

/-- A point of a CW complex is the image of a point of `ℝ^ℕ` (restricted to `ℝ^n`) under
the characteristic map of a cell, so a CW complex injects into `cells × ℝ^ℕ`. -/
theorem exists_injective_cells (B : Type u) [TopologicalSpace B] [CWSpace B] :
    ∃ g : B → (Σ n, _root_.Topology.CWComplex.cell (univ : Set B) n) × (ℕ → ℝ),
      Function.Injective g := by
  have hb : ∀ b : B, ∃ c : Σ n, _root_.Topology.CWComplex.cell (univ : Set B) n,
      ∃ x ∈ Metric.closedBall (0 : Fin c.1 → ℝ) 1,
        _root_.Topology.CWComplex.map c.1 c.2 x = b := by
    intro b
    have hmem := (CWComplex.union (C := (univ : Set B))).ge (mem_univ b)
    simp only [mem_iUnion] at hmem
    obtain ⟨n, j, x, hx, rfl⟩ := hmem
    exact ⟨⟨n, j⟩, x, hx, rfl⟩
  choose c x hx hcx using hb
  let F : (Σ n, _root_.Topology.CWComplex.cell (univ : Set B) n) × (ℕ → ℝ) → B :=
    fun p => _root_.Topology.CWComplex.map p.1.1 p.1.2 fun k => p.2 k
  refine ⟨fun b => (c b, fun k => if h : k < (c b).1 then x b ⟨k, h⟩ else 0), ?_⟩
  refine Function.LeftInverse.injective (g := F) fun b => ?_
  simp only [F, Fin.is_lt, dif_pos, Fin.eta]
  exact hcx b

/-- A CW complex with at most `κ` cells injects into the carrier. -/
theorem exists_injective_carrier (B : Type u) [TopologicalSpace B] [CWSpace B]
    (hB : CWSpace.numCells B ≤ κ) : ∃ g : B → Carrier κ, Function.Injective g := by
  obtain ⟨g, hg⟩ := exists_injective_cells B
  obtain ⟨e⟩ : Nonempty ((Σ n, _root_.Topology.CWComplex.cell (univ : Set B) n) ↪ κ.out) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]; exact hB
  exact ⟨fun b => (e (g b).1, ULift.up (g b).2), fun b b' h => hg <| Prod.ext
    (e.injective (congrArg Prod.fst h)) (ULift.up_injective (congrArg Prod.snd h))⟩

/-- A space that injects into `T` is homeomorphic to a subset of `T` (with the topology
transported along the injection). -/
def transportIso {T : Type u} (Z : TopCat.{u}) (e : Z → T) (he : Function.Injective e) :
    Z ≅ @TopCat.of (range e) (TopologicalSpace.coinduced (Equiv.ofInjective e he) inferInstance) :=
  letI : TopologicalSpace (range e) :=
    TopologicalSpace.coinduced (Equiv.ofInjective e he) inferInstance
  TopCat.isoOfHomeo
    { toEquiv := Equiv.ofInjective e he
      continuous_toFun := continuous_coinduced_rng
      continuous_invFun := (continuous_coinduced_dom (f := Equiv.ofInjective e he)
        (g := (Equiv.ofInjective e he).symm)).2 <| by
          simpa only [Equiv.symm_comp_self] using continuous_id }

/-- The class `K` is closed under isomorphism of arrows. -/
theorem acyclicCWPairs_of_arrowIso {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk f') (hf : E.acyclicCWPairs κ f) :
    E.acyclicCWPairs κ f' := by
  obtain ⟨B, τ, hB, A, hκ, hE, ⟨φ⟩⟩ := hf
  exact ⟨B, τ, hB, A, hκ, hE, ⟨e.symm ≪≫ φ⟩⟩

/-- The source and target of a map of the class `K` inject into the carrier. -/
theorem exists_injective_of_acyclicCWPairs {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : E.acyclicCWPairs κ f) :
    (∃ e : X → Carrier κ, Function.Injective e) ∧ ∃ e : Y → Carrier κ, Function.Injective e := by
  obtain ⟨B, τ, hB, A, hκ, -, ⟨φ⟩⟩ := hf
  obtain ⟨g, hg⟩ := exists_injective_carrier κ B hκ
  have hl : Function.Injective (CategoryTheory.Arrow.leftFunc.map φ.hom) :=
    ((TopCat.homeoOfIso (CategoryTheory.Arrow.leftFunc.mapIso φ)).injective)
  have hr : Function.Injective (CategoryTheory.Arrow.rightFunc.map φ.hom) :=
    ((TopCat.homeoOfIso (CategoryTheory.Arrow.rightFunc.mapIso φ)).injective)
  exact ⟨⟨fun x => g (CategoryTheory.Arrow.leftFunc.map φ.hom x).1,
      fun x x' h => hl (Subtype.ext (hg h))⟩,
    ⟨fun y => g (CategoryTheory.Arrow.rightFunc.map φ.hom y), fun y y' h => hr (hg h)⟩⟩

/-- An index of the set `K`: a map between two spaces carried by subsets of the carrier. -/
structure SmallMap where
  /-- the carrier of the source -/
  src : Set (Carrier κ)
  /-- the carrier of the target -/
  tgt : Set (Carrier κ)
  /-- the topology of the source -/
  τsrc : TopologicalSpace src
  /-- the topology of the target -/
  τtgt : TopologicalSpace tgt
  /-- the map -/
  map : C(src, tgt)

/-- The map of `TopCat` an index names. -/
def SmallMap.hom {κ : Cardinal.{u}} (m : SmallMap κ) :
    @TopCat.of m.src m.τsrc ⟶ @TopCat.of m.tgt m.τtgt :=
  @TopCat.ofHom _ _ m.τsrc m.τtgt m.map

/-- A set `K` of representatives of the class `K` of `E`-acyclic CW pairs with at most `κ` cells,
for every `E` and `κ`: all maps of the class between spaces carried by subsets of
`κ.out × ℝ^ℕ`. -/
def acyclicCWPairGenerators : E.AcyclicCWPairGenerators κ where
  ι := {m : SmallMap κ // E.acyclicCWPairs κ m.hom}
  src a := @TopCat.of a.1.src a.1.τsrc
  tgt a := @TopCat.of a.1.tgt a.1.τtgt
  map a := a.1.hom
  mem a := a.2
  exists_iso X Y f hf := by
    obtain ⟨⟨eX, heX⟩, ⟨eY, heY⟩⟩ := exists_injective_of_acyclicCWPairs E κ hf
    let iX := transportIso X eX heX
    let iY := transportIso Y eY heY
    let m : SmallMap κ := ⟨range eX, range eY, _, _, (iX.inv ≫ f ≫ iY.hom).hom⟩
    have hiso : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk m.hom :=
      CategoryTheory.Arrow.isoMk iX iY (by
        simp only [CategoryTheory.Arrow.mk_left, TopCat.hom_comp, ContinuousMap.comp_assoc,
          SmallMap.hom, TopCat.ofHom_comp, TopCat.ofHom_hom, Arrow.mk_right,
          CategoryTheory.Arrow.mk_hom, Category.assoc, Iso.hom_inv_id_assoc, m])
    exact ⟨⟨m, acyclicCWPairs_of_arrowIso E κ hiso hf⟩, ⟨hiso⟩⟩

/-- Characterisation: for every `E` and every `κ` a set `K` of representatives exists (May–Ponto,
Notation 19.3.3: "one can choose a subset"). -/
theorem nonempty_acyclicCWPairGenerators : Nonempty (E.AcyclicCWPairGenerators κ) :=
  ⟨acyclicCWPairGenerators E κ⟩

/-- A set `K` of representatives of the class `K` for the zero theory and `κ = ℵ₀`: every
subcomplex inclusion of a CW complex with countably many cells is isomorphic to one of the
family (May–Ponto, *More concise algebraic topology*, Notation 19.3.3, pdf p. 434). -/
def acyclicCWPairGeneratorsAleph0 :
    (constTheory (AddCommGrpCat.of PUnit)).AcyclicCWPairGenerators Cardinal.aleph0 :=
  acyclicCWPairGenerators _ _

end Generators

end TopPair.Sanity
