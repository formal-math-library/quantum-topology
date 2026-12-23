import Canon.CategoryTheory.SmallObject.RelativeCellComplex
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

namespace CategoryTheory

open Limits MorphismProperty HomotopicalAlgebra

universe w w' t v u

variable {C : Type u} [Category.{v} C]

/-- The class of all isomorphisms is closed under
retracts. -/
theorem isomorphisms_isStableUnderRetracts_oracle :
    (isomorphisms C).IsStableUnderRetracts :=
  inferInstance

/-- Test case for `ht-def-lifting-property`: an isomorphism `i` has both the left and the right
lifting property with respect to any map `p`, so it lies in `T.llp` and in `T.rlp` for every
class `T`. -/
theorem isIso_hasLiftingProperty_oracle {A B X Y : C} (i : A ⟶ B) [IsIso i] (p : X ⟶ Y)
    (T : MorphismProperty C) :
    HasLiftingProperty i p ∧ HasLiftingProperty p i ∧ T.llp i ∧ T.rlp i :=
  ⟨inferInstance, inferInstance, T.llp_of_isIso i, T.rlp_of_isIso i⟩

/-- Characterisation (May–Ponto, Lemma 14.1.8): for every class `T`, the class `T.llp` of maps
with the left lifting property against `T` is left saturated. -/
theorem llp_isLeftSaturated (T : MorphismProperty C) : T.llp.IsLeftSaturated.{w} :=
  { toIsMultiplicative := inferInstance
    toIsStableUnderRetracts := inferInstance
    toIsStableUnderCoproducts := inferInstance
    toIsStableUnderCobaseChange := inferInstance
    toIsStableUnderTransfiniteComposition := inferInstance
    isomorphisms_le := fun _ _ f (_ : IsIso f) ↦ T.llp_of_isIso f }

/-- Degenerate case: the class of isomorphisms (the least left saturated class) is left
saturated. -/
theorem isomorphisms_isLeftSaturated : (isomorphisms C).IsLeftSaturated.{w} :=
  { toIsMultiplicative := inferInstance
    toIsStableUnderRetracts := inferInstance
    toIsStableUnderCoproducts := {}
    toIsStableUnderCobaseChange := inferInstance
    toIsStableUnderTransfiniteComposition := inferInstance
    isomorphisms_le := le_rfl }

/-- Non-instance: in a nonempty category the empty class of maps is not left saturated (it
misses the identities). -/
theorem not_bot_isLeftSaturated [Nonempty C] :
    ¬ (⊥ : MorphismProperty C).IsLeftSaturated.{w} := fun h ↦ by
  obtain ⟨X⟩ := ‹Nonempty C›
  exact h.isomorphisms_le (𝟙 X) (isomorphisms.infer_property _)

/-- The opposite of a right lifting class is the left lifting class of the opposite. -/
theorem rlp_op_eq_op_llp (T : MorphismProperty C) : T.rlp.op = T.op.llp :=
  MorphismProperty.ext _ _ fun _ _ _ ↦
    ⟨fun h _ _ g hg ↦ (h g.unop hg).op, fun h _ _ g hg ↦ (h g.op hg).unop⟩

/-- Characterisation (May–Ponto, Lemma 14.1.8, dual): for every class `T`, the class `T.rlp` of
maps with the right lifting property against every map of `T` is right saturated. -/
theorem rlp_isRightSaturated (T : MorphismProperty C) : T.rlp.IsRightSaturated.{w} := by
  show T.rlp.op.IsLeftSaturated.{w}
  rw [rlp_op_eq_op_llp]
  exact llp_isLeftSaturated _

/-- Degenerate case: the class of isomorphisms is right saturated. -/
theorem isomorphisms_isRightSaturated : (isomorphisms C).IsRightSaturated.{w} := by
  show (isomorphisms C).op.IsLeftSaturated.{w}
  rw [op_isomorphisms]
  exact isomorphisms_isLeftSaturated

section CellComplex

variable {α : Type t} {A B : α → C} (g : ∀ a, A a ⟶ B a)

/-- Degenerate case: if `I` is empty, every relative `I`-cell complex is an isomorphism (each
stage is a pushout of an empty coproduct). -/
theorem isIso_of_isRelativeCellComplex_of_isEmpty [IsEmpty α] {X Y : C} {f : X ⟶ Y}
    (h : IsRelativeCellComplex.{w, w'} g f) : IsIso f := by
  obtain ⟨J, _, _, _, _, ⟨c⟩⟩ := h
  have hle : (coproducts.{w} (ofHoms g)).pushouts ≤ isomorphisms C := by
    have : IsStableUnderCoproducts.{w} (isomorphisms C) := {}
    rw [pushouts_le_iff, coproducts_le_iff]
    rintro _ _ _ ⟨a⟩
    exact isEmptyElim a
  exact ((RelativeCellComplex.transfiniteCompositionOfShape g c).ofLE hle).isIso

/-- Characterisation: every relative `I`-cell complex has the left lifting property against
every map with the right lifting property against `I` (it is an `I`-cofibration). -/
theorem llp_rlp_of_isRelativeCellComplex {X Y : C} {f : X ⟶ Y}
    (h : IsRelativeCellComplex.{w, w'} g f) : (ofHoms g).rlp.llp f := by
  obtain ⟨J, _, _, _, _, ⟨c⟩⟩ := h
  exact (ofHoms g).transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp J _
    (RelativeCellComplex.transfiniteCompositionOfShape g c).mem

/-- Degenerate case: if `I` is empty, the only `I`-cell complexes are the initial objects. -/
theorem isInitial_of_isCellComplex_of_isEmpty [IsEmpty α] [HasInitial C] {X : C}
    (h : IsCellComplex.{w, w'} g X) : Nonempty (IsInitial X) := by
  have := isIso_of_isRelativeCellComplex_of_isEmpty g h
  exact ⟨IsInitial.ofIso initialIsInitial (asIso (initial.to X))⟩

/-- Agreement: a sequential relative `I`-cell complex is a relative `I`-cell complex (the case
`λ = ω`). -/
theorem isRelativeCellComplex_of_isSequential {X Y : C} {f : X ⟶ Y}
    (h : IsSequentialRelativeCellComplex.{w} g f) : IsRelativeCellComplex.{w, 0} g f := by
  obtain ⟨c⟩ := h
  exact ⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨c⟩⟩

/-- Degenerate case: if `I` is empty, every sequential relative `I`-cell complex is an
isomorphism. -/
theorem isIso_of_isSequential_of_isEmpty [IsEmpty α] {X Y : C} {f : X ⟶ Y}
    (h : IsSequentialRelativeCellComplex.{w} g f) : IsIso f :=
  isIso_of_isRelativeCellComplex_of_isEmpty g (isRelativeCellComplex_of_isSequential g h)

variable {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {X Y : C} {f : X ⟶ Y}

/-- Characterisation: in a simple relative `I`-cell complex the cells correspond bijectively to
the successor stages (the non-maximal elements of `J`). -/
theorem nonempty_cells_equiv_of_isSimple {c : RelativeCellComplex.{w} (fun (_ : J) ↦ g) f}
    (hc : c.IsSimple) : Nonempty (c.Cells ≃ {j : J // ¬ IsMax j}) := by
  refine ⟨{ toFun := fun s ↦ ⟨s.j, s.hj⟩
            invFun := fun j ↦ ⟨j.1, j.2, (hc j.1 j.2).some.default⟩
            left_inv := fun s ↦ ?_
            right_inv := fun _ ↦ rfl }⟩
  obtain ⟨j, hj, k⟩ := s
  have hk : k = (hc j hj).some.default := @Unique.uniq _ (hc j hj).some k
  subst hk
  rfl

/-- Degenerate case: if `I` is empty, a simple relative `I`-cell complex has no successor stage:
every element of `J` is maximal. -/
theorem isMax_of_isSimple_of_isEmpty [IsEmpty α]
    {c : RelativeCellComplex.{w} (fun (_ : J) ↦ g) f} (hc : c.IsSimple) (j : J) : IsMax j := by
  by_contra hj
  obtain ⟨_⟩ := hc j hj
  exact isEmptyElim ((c.attachCells j hj).π default)

/-- An `ω`-indexed relative `I`-cell complex attaching finitely many cells at each stage is
regular, with `κ = ℵ₀`. -/
theorem isRegular_of_finite (c : RelativeCellComplex.{w} (fun (_ : ℕ) ↦ g) f)
    (h : ∀ (j : ℕ) (hj : ¬ IsMax j), Finite (c.attachCells j hj).ι) : c.IsRegular :=
  ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0,
    by rw [Ordinal.type_nat_lt, Cardinal.ord_aleph0], fun j hj ↦ by
      have := h j hj
      rw [Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0]
      exact Cardinal.lt_aleph0_of_finite _⟩

/-- Non-instance: an `ω`-indexed relative `I`-cell complex attaching infinitely many cells at
some stage is not regular (the only candidate is `κ = ℵ₀`, and the bound is strict). -/
theorem not_isRegular_of_infinite (c : RelativeCellComplex.{w} (fun (_ : ℕ) ↦ g) f) (j : ℕ)
    (hj : ¬ IsMax j) [Infinite (c.attachCells j hj).ι] : ¬ c.IsRegular := by
  rintro ⟨κ, -, hJ, hcells⟩
  rw [Ordinal.type_nat_lt, ← Cardinal.ord_aleph0] at hJ
  have hκ : Cardinal.aleph0 = κ := Cardinal.ord_injective hJ
  have hlt := hcells j hj
  rw [← hκ, Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0] at hlt
  exact (not_lt.2 (Cardinal.aleph0_le_mk _)) hlt

/-- Degenerate case: a relative `I`-cell complex indexed by a finite `J` is never regular (a
regular cardinal is infinite, while the order type of `J` is finite). -/
theorem not_isRegular_of_finite_shape [Finite J]
    (c : RelativeCellComplex.{w} (fun (_ : J) ↦ g) f) : ¬ c.IsRegular := by
  rintro ⟨κ, hκ, hJ, -⟩
  have h := congrArg Ordinal.card hJ
  rw [Ordinal.card_type, Cardinal.card_ord] at h
  exact (not_lt.2 hκ.aleph0_le) (h ▸ Cardinal.lt_aleph0_of_finite J)

end CellComplex

section Topology

open TopCat

/-- Test (true direction) for `ht-def-sequential-classical-relative-i-cell-complex`: every
relative CW complex (Mathlib's `TopCat.RelativeCWComplex`) is a sequential relative `I`-cell
complex for `I` the sphere–disc inclusions `∂𝔻 n ⟶ 𝔻 n`. -/
theorem isSequentialRelativeCellComplex_of_relativeCWComplex {X Y : TopCat.{u}} {f : X ⟶ Y}
    (h : Nonempty (RelativeCWComplex f)) :
    IsSequentialRelativeCellComplex.{u} (fun n : ℕ ↦ diskBoundaryInclusion.{u} n) f := by
  obtain ⟨c⟩ := h
  exact ⟨{ c.toTransfiniteCompositionOfShape with
    attachCells j hj := (c.attachCells j hj).reindexCellTypes _ (fun _ ↦ j)
      (fun _ ↦ Iso.refl _) }⟩

/-- Test (true direction) for `ht-def-relative-cell-complex-2`: for `I` the sphere–disc
inclusions, every CW complex (Mathlib's `TopCat.CWComplex`) is an `I`-cell complex. -/
theorem isCellComplex_of_cwComplex {X : TopCat.{u}} (h : Nonempty (CWComplex X)) :
    IsCellComplex.{u, 0} (fun n : ℕ ↦ diskBoundaryInclusion.{u} n) X :=
  isRelativeCellComplex_of_isSequential _
    (isSequentialRelativeCellComplex_of_relativeCWComplex h)

/-- A colimit in `TopCat` of discrete spaces is discrete. -/
theorem discreteTopology_of_isColimit {K : Type*} [Category K] {F : K ⥤ TopCat.{u}}
    {s : Cocone F} (hs : IsColimit s) (hF : ∀ k, DiscreteTopology (F.obj k)) :
    DiscreteTopology s.pt := by
  refine ⟨?_⟩
  rw [TopCat.coinduced_of_isColimit s hs]
  simp only [fun k ↦ (hF k).eq_bot, coinduced_bot, iSup_bot]

namespace DiscreteCellComplex

/-- The stages `∅, X, X, …` of the point-attaching cell complex of a discrete space. -/
noncomputable def stage (X : TopCat.{u}) : ℕ → TopCat.{u}
  | 0 => ⊥_ TopCat
  | _ + 1 => X

/-- The maps `∅ ⟶ X`, `𝟙 X`, `𝟙 X`, … between the stages. -/
noncomputable def stageMap (X : TopCat.{u}) : ∀ n, stage X n ⟶ stage X (n + 1)
  | 0 => initial.to X
  | _ + 1 => 𝟙 X

/-- The maps from the stages to `X`. -/
noncomputable def stageIncl (X : TopCat.{u}) : ∀ n, stage X n ⟶ X
  | 0 => initial.to X
  | _ + 1 => 𝟙 X

/-- Past the first stage every map of the sequence is an identity. -/
theorem map_eq_id (X : TopCat.{u}) (a b : ℕ) (h : a + 1 ≤ b + 1) :
    (Functor.ofSequence (stageMap X)).map (homOfLE h) = 𝟙 X := by
  induction b, Nat.le_of_succ_le_succ h using Nat.le_induction with
  | base => exact (Functor.ofSequence (stageMap X)).map_id _
  | succ b hab ih =>
    rw [show homOfLE h = homOfLE (Nat.succ_le_succ hab) ≫ homOfLE (Nat.le_add_right (b + 1) 1)
      from rfl, Functor.map_comp, ih, Functor.ofSequence_map_homOfLE_succ]
    exact Category.id_comp _

/-- The cocone of the stages with point `X`. -/
noncomputable def incl (X : TopCat.{u}) :
    Functor.ofSequence (stageMap X) ⟶ (Functor.const ℕ).obj X where
  app := stageIncl X
  naturality i j φ := by
    obtain _ | a := i
    · exact initial.hom_ext _ _
    · obtain _ | b := j
      · exact absurd (leOfHom φ) (Nat.not_succ_le_zero a)
      · rw [show φ = homOfLE (leOfHom φ) from rfl, map_eq_id]
        rfl

/-- `X` is the colimit of the stages. -/
noncomputable def isColimit (X : TopCat.{u}) : IsColimit (Cocone.mk X (incl X)) where
  desc s := s.ι.app 1
  fac s j := by
    obtain _ | a := j
    · exact initial.hom_ext _ _
    · have h := s.w (homOfLE (Nat.succ_le_succ (Nat.zero_le a)))
      rw [map_eq_id] at h
      exact (Category.id_comp _).trans ((Category.id_comp _).symm.trans h).symm
  uniq s m hm := (Category.id_comp _).symm.trans (hm 1)

/-- The point of `⊤_ TopCat`. -/
noncomputable def pt : ⊤_ TopCat.{u} := terminalIsoPUnit.inv PUnit.unit

instance : Subsingleton (⊤_ TopCat.{u}) := (homeoOfIso terminalIsoPUnit).injective.subsingleton

/-- Attaching one point for each element of a discrete space `X` to `∅` gives `X`. -/
noncomputable def attachPoints (X : TopCat.{u}) [DiscreteTopology X] :
    AttachCells.{u} (fun _ : Unit ↦ initial.to (⊤_ TopCat.{u})) (initial.to X) where
  ι := X
  π _ := ()
  cofan₁ := Cofan.mk (⊥_ TopCat) fun _ ↦ 𝟙 _
  cofan₂ := Cofan.mk X fun x ↦ TopCat.ofHom (ContinuousMap.const _ x)
  isColimit₁ := Cofan.IsColimit.mk _ (fun _ ↦ initial.to _) (fun _ _ ↦ initial.hom_ext _ _)
    (fun _ _ _ ↦ initial.hom_ext _ _)
  isColimit₂ := Cofan.IsColimit.mk _
    (fun t ↦ TopCat.ofHom ⟨fun x ↦ t.inj x pt, continuous_of_discreteTopology⟩)
    (fun t x ↦ by ext y; exact congrArg (t.inj x) (Subsingleton.elim pt y))
    (fun t m hm ↦ by ext x; exact ConcreteCategory.congr_hom (hm x) pt)
  m := initial.to X
  hm _ := initial.hom_ext _ _
  g₁ := 𝟙 _
  g₂ := 𝟙 X
  isPushout := IsPushout.of_id_fst

/-- The identity of `X` attaches no cells. -/
noncomputable def attachNone (X : TopCat.{u}) :
    AttachCells.{u} (fun _ : Unit ↦ initial.to (⊤_ TopCat.{u})) (𝟙 X) where
  ι := PEmpty
  π := PEmpty.elim
  cofan₁ := Cofan.mk (⊥_ TopCat) PEmpty.elim
  cofan₂ := Cofan.mk (⊥_ TopCat) PEmpty.elim
  isColimit₁ := Cofan.IsColimit.mk _ (fun _ ↦ initial.to _) (fun _ i ↦ i.elim)
    (fun _ _ _ ↦ initial.hom_ext _ _)
  isColimit₂ := Cofan.IsColimit.mk _ (fun _ ↦ initial.to _) (fun _ i ↦ i.elim)
    (fun _ _ _ ↦ initial.hom_ext _ _)
  m := 𝟙 _
  hm i := i.elim
  g₁ := initial.to X
  g₂ := initial.to X
  isPushout := IsPushout.of_id_snd

/-- The cells attached at stage `n` (all the points of `X` at stage `0`, none later). -/
noncomputable def attach (X : TopCat.{u}) [DiscreteTopology X] :
    ∀ n, AttachCells.{u} (fun _ : Unit ↦ initial.to (⊤_ TopCat.{u})) (stageMap X n)
  | 0 => attachPoints X
  | _ + 1 => attachNone X

end DiscreteCellComplex

open DiscreteCellComplex in
/-- Test (1) for `ht-def-sequential-classical-relative-i-cell-complex`: for `I = {∅ → ∗}` in
`TopCat`, the sequential relative `I`-cell complexes out of `∅` are exactly the discrete spaces. -/
theorem isSequentialRelativeCellComplex_initial_iff_discreteTopology (X : TopCat.{u}) :
    IsSequentialRelativeCellComplex.{u} (fun _ : Unit ↦ initial.to (⊤_ TopCat.{u}))
      (initial.to X) ↔ DiscreteTopology X := by
  have hbot : DiscreteTopology (⊥_ TopCat.{u}) :=
    discreteTopology_of_isColimit (colimit.isColimit _) fun k ↦ k.as.elim
  have htop : DiscreteTopology (⊤_ TopCat.{u}) := inferInstance
  constructor
  · rintro ⟨c⟩
    have hZ (n : ℕ) : DiscreteTopology (c.F.obj n) := by
      induction n with
      | zero => exact (homeoOfIso c.isoBot.symm).discreteTopology
      | succ n ih =>
        let a := c.attachCells n (not_isMax n)
        have h₁ : DiscreteTopology a.cofan₁.pt :=
          discreteTopology_of_isColimit a.isColimit₁ fun _ ↦ hbot
        have h₂ : DiscreteTopology a.cofan₂.pt :=
          discreteTopology_of_isColimit a.isColimit₂ fun _ ↦ htop
        exact discreteTopology_of_isColimit a.isPushout.isColimit
          (by rintro (_ | _ | _) <;> assumption)
    exact discreteTopology_of_isColimit c.isColimit hZ
  · intro
    exact ⟨{ F := Functor.ofSequence (stageMap X)
             isoBot := Iso.refl _
             incl := incl X
             isColimit := isColimit X
             fac := initial.hom_ext _ _
             attachCells n _ := by
               rw [show (Functor.ofSequence (stageMap X)).map (homOfLE (Order.le_succ n)) =
                 stageMap X n from Functor.ofSequence_map_homOfLE_succ _ n]
               exact attach X n }⟩

end Topology

section Agreement

/-- Agreement for `ht-def-closed-under-retracts`: Mathlib's `IsStableUnderRetracts` is the
source's condition: whenever `f` is a retract of `g ∈ P` via squares `(i, j)` and `(r, s)` with
`i ≫ r = 𝟙` and `j ≫ s = 𝟙`, then `f ∈ P`.
Catalogue: ht-def-closed-under-retracts. -/
theorem isStableUnderRetracts_agreement (P : MorphismProperty C) :
    P.IsStableUnderRetracts ↔ ∀ ⦃A B X Y : C⦄ (f : A ⟶ B) (g : X ⟶ Y) (i : A ⟶ X)
      (r : X ⟶ A) (j : B ⟶ Y) (s : Y ⟶ B), i ≫ r = 𝟙 A → j ≫ s = 𝟙 B →
      i ≫ g = f ≫ j → r ≫ f = g ≫ s → P g → P f := by
  constructor
  · intro _ A B X Y f g i r j s hi hj w₁ w₂ hg
    let e : RetractArrow f g :=
      { i := Arrow.homMk i j w₁
        r := Arrow.homMk r s w₂
        retract := by ext <;> simp [hi, hj] }
    exact P.of_retract e hg
  · intro h
    exact ⟨fun {_ _ _ _ f g} e hg ↦ h f g e.i.left e.r.left e.i.right e.r.right
      e.retract_left e.retract_right e.i_w e.r_w hg⟩

/-- Agreement for `ht-def-lifting-property`: Mathlib's `HasLiftingProperty i p` says that every
commutative square `u ≫ p = i ≫ v` has a lift `l` with `i ≫ l = u` and `l ≫ p = v`.
Catalogue: ht-def-lifting-property. -/
theorem hasLiftingProperty_agreement {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty i p ↔ ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = i ≫ v →
      ∃ l : B ⟶ X, i ≫ l = u ∧ l ≫ p = v := by
  constructor
  · intro _ u v w
    have sq : CommSq u i p v := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro h
    refine ⟨fun {u v} sq ↦ ?_⟩
    obtain ⟨l, hl₁, hl₂⟩ := h u v sq.w
    exact ⟨⟨{ l := l, fac_left := hl₁, fac_right := hl₂ }⟩⟩

/-- Agreement for `ht-def-lifting-property`: `T.rlp` (the source's `T□`) consists of the maps
with the right lifting property against every map of `T`, and `T.llp` (`□T`) of the maps with
the left lifting property against every map of `T`.
Catalogue: ht-def-lifting-property. -/
theorem rlp_llp_agreement (T : MorphismProperty C) {X Y : C} (p : X ⟶ Y) :
    (T.rlp p ↔ ∀ ⦃A B : C⦄ (i : A ⟶ B), T i → HasLiftingProperty i p) ∧
      (T.llp p ↔ ∀ ⦃A B : C⦄ (q : A ⟶ B), T q → HasLiftingProperty p q) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Agreement for `ht-con-single-step-factorization-diagram`: `SmallObject.FunctorObjIndex f πX`
is the source's set `S` of commutative squares `t ≫ πX = f i ≫ b` from a map `f i` of `I` to
`πX`.
Catalogue: ht-con-single-step-factorization-diagram. -/
theorem functorObjIndex_agreement {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i) {S X : C}
    (πX : X ⟶ S) :
    Nonempty (SmallObject.FunctorObjIndex f πX ≃
      Σ i : I, {tb : (A i ⟶ X) × (B i ⟶ S) // tb.1 ≫ πX = f i ≫ tb.2}) :=
  ⟨{ toFun := fun x ↦ ⟨x.i, (x.t, x.b), x.w⟩
     invFun := fun y ↦ ⟨y.1, y.2.1.1, y.2.1.2, y.2.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl }⟩

/-- Agreement for `ht-con-single-step-factorization-diagram`: `SmallObject.functorObj f πX` is
the pushout of `k = (t_q)_q` along `∐ f q`, `ιFunctorObj` is the induced `ī : X ⟶ Z`, and
`ī ≫ p = πX`.
Catalogue: ht-con-single-step-factorization-diagram. -/
theorem ιFunctorObj_agreement {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i) {S X : C}
    (πX : X ⟶ S) [HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f πX)) C]
    [HasPushout (SmallObject.functorObjTop f πX) (SmallObject.functorObjLeft f πX)] :
    IsPushout (Sigma.desc fun x : SmallObject.FunctorObjIndex f πX ↦ x.t)
        (Limits.Sigma.map fun x : SmallObject.FunctorObjIndex f πX ↦ f x.i)
        (SmallObject.ιFunctorObj f πX) (SmallObject.ρFunctorObj f πX) ∧
      SmallObject.ιFunctorObj f πX ≫ SmallObject.πFunctorObj f πX = πX :=
  ⟨SmallObject.functorObj_isPushout f πX, SmallObject.ιFunctorObj_πFunctorObj f πX⟩

end Agreement

section Witness

open SSet Simplicial

/-- Inhabitant of `IsLeftSaturated`: the anodyne extensions of simplicial sets, `ᴸ(Jᴿ)` for `J`
the horn inclusions, form a left saturated class (coproducts and transfinite composites indexed
in `Type`).
Catalogue: ht-def-saturated-class-of-morphisms. -/
theorem anodyne_isLeftSaturated_prepWitness : anodyneExtensions.{0}.IsLeftSaturated.{0} :=
  llp_isLeftSaturated _

/-- Non-degeneracy of `anodyne_isLeftSaturated_prepWitness`: the horn inclusion
`Λ[1, 0] ⟶ Δ[1]` (not an isomorphism) is an anodyne extension.
Catalogue: ht-def-saturated-class-of-morphisms. -/
theorem anodyne_horn_one_zero_prepWitness : anodyneExtensions.{0} Λ[1, 0].ι :=
  anodyneExtensions.horn_ι 0

end Witness

end CategoryTheory

