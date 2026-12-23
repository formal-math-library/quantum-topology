import Canon.Bridge.Proofs.CraneYetter.Moves.Frame
import Canon.Other.Proofs.Lemmas.Category.PartialTrace

/-!
# Completeness of two maps composed through a simple object

A morphism from `P ⊗ F` to `Q ⊗ G` is the sum, over a complete family `J j` and frames of the maps
`P ⟶ Q ⊗ J j` and `J j ⊗ F ⟶ G`, of the composites of the vectors, weighted by the dimension of
`J j` and the traces against the composites of the dual vectors; and the composites are
orthogonal. The canonical element of the maps into the pairs of members of the family sums to
the dimension of the category on every object.

## Main results

* `CraneYetter.Bridge.sum_trace_through_smul`: completeness.
* `CraneYetter.Bridge.traceScalar_through_comp`: orthogonality.
* `CraneYetter.Bridge.sum_bubble`: the bubble on an arbitrary object.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {P Q F G j j' : C}

/-- The composite of two maps through `j`. -/
def through (f : P ⟶ Q ⊗ j) (g : j ⊗ F ⟶ G) : P ⊗ F ⟶ Q ⊗ G :=
  f ▷ F ≫ (α_ Q j F).hom ≫ Q ◁ g

/-- The composite of two maps through `j`, the other way. -/
def backThrough (g : G ⟶ j ⊗ F) (f : Q ⊗ j ⟶ P) : Q ⊗ G ⟶ P ⊗ F :=
  Q ◁ g ≫ (α_ Q j F).inv ≫ f ▷ F

/-- A map out of `j ⊗ F` with `F` bent to the target. -/
def bend (g : j ⊗ F ⟶ G) : j ⟶ G ⊗ Fᘁ :=
  𝟙 _ ⊗≫ j ◁ η_ F Fᘁ ⊗≫ g ▷ Fᘁ ⊗≫ 𝟙 _

/-- A map into `j ⊗ F` with `F` bent to the source. -/
def bendBack (h : G ⟶ j ⊗ F) : G ⊗ Fᘁ ⟶ j :=
  𝟙 _ ⊗≫ h ▷ Fᘁ ⊗≫ j ◁ pivotalEvaluation F ⊗≫ 𝟙 _

/-- The inverse of `bend`. -/
def unbend (g : j ⟶ G ⊗ Fᘁ) : j ⊗ F ⟶ G :=
  𝟙 _ ⊗≫ g ▷ F ⊗≫ G ◁ ε_ F Fᘁ ⊗≫ 𝟙 _

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] [PivotalCategory C] in
/-- Unbending undoes bending. -/
theorem unbend_bend (g : j ⊗ F ⟶ G) : unbend (bend g) = g := by
  calc unbend (bend g)
      = 𝟙 _ ⊗≫ j ◁ η_ F Fᘁ ▷ F ⊗≫ (g ▷ (Fᘁ ⊗ F) ≫ G ◁ ε_ F Fᘁ) ⊗≫ 𝟙 _ := by
        rw [unbend, bend]; monoidal
    _ = 𝟙 _ ⊗≫ j ◁ (η_ F Fᘁ ▷ F ⊗≫ F ◁ ε_ F Fᘁ) ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = g := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] [PivotalCategory C] in
/-- Bending undoes unbending. -/
theorem bend_unbend (g : j ⟶ G ⊗ Fᘁ) : bend (unbend g) = g := by
  calc bend (unbend g)
      = 𝟙 _ ⊗≫ (j ◁ η_ F Fᘁ ≫ g ▷ (F ⊗ Fᘁ)) ⊗≫ G ◁ ε_ F Fᘁ ▷ Fᘁ ⊗≫ 𝟙 _ := by
        rw [unbend, bend]; monoidal
    _ = g ⊗≫ G ◁ (Fᘁ ◁ η_ F Fᘁ ⊗≫ ε_ F Fᘁ ▷ Fᘁ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = g := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [IsFiniteSemisimpleSpherical k C] [Linear k C] [MonoidalLinear k C] [PivotalCategory C] in
/-- Bending is additive. -/
theorem bend_add (g g' : j ⊗ F ⟶ G) : bend (g + g') = bend g + bend g' := by
  simp [bend, monoidalComp, MonoidalPreadditive.add_whiskerRight]

omit [IsFiniteSemisimpleSpherical k C] [Linear k C] [MonoidalLinear k C] in
/-- Bending back is additive. -/
theorem bendBack_add (g g' : G ⟶ j ⊗ F) : bendBack (g + g') = bendBack g + bendBack g' := by
  simp [bendBack, monoidalComp, MonoidalPreadditive.add_whiskerRight]

variable (k) in
/-- Bending as a linear equivalence. -/
def bendEquiv (j F G : C) : (j ⊗ F ⟶ G) ≃ₗ[k] (j ⟶ G ⊗ Fᘁ) where
  toFun := bend
  invFun := unbend
  map_add' := bend_add
  map_smul' c g := by simp [bend, monoidalComp]
  left_inv := unbend_bend
  right_inv := bend_unbend

variable (k) in
/-- Bending the other way as a linear map. -/
def bendBackLinear (j F G : C) : (G ⟶ j ⊗ F) →ₗ[k] (G ⊗ Fᘁ ⟶ j) where
  toFun := bendBack
  map_add' := bendBack_add
  map_smul' c g := by simp [bendBack, monoidalComp]

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] in
/-- A bent map followed by a bent back one is the partial trace of the composite. -/
theorem bend_comp_bendBack (g : j ⊗ F ⟶ G) (h : G ⟶ j' ⊗ F) :
    bend g ≫ bendBack h = rightPartialTrace F (g ≫ h) := by
  rw [bend, bendBack, rightPartialTrace_eq]; monoidal

/-- The trace of a right partial trace is the trace. -/
theorem traceScalar_rightPartialTrace (X F : C) (f : X ⊗ F ⟶ X ⊗ F) :
    traceScalar k X (rightPartialTrace F f) = traceScalar k (X ⊗ F) f := by
  rw [traceScalar_apply, traceScalar_apply, catTrace_tensor_eq]

/-- Bending respects the trace pairing. -/
theorem traceScalar_bend (g : j ⊗ F ⟶ G) (h : G ⟶ j ⊗ F) :
    traceScalar k j (bend g ≫ bendBack h) = traceScalar k (j ⊗ F) (g ≫ h) := by
  rw [bend_comp_bendBack, traceScalar_rightPartialTrace]

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] in
/-- A map into `Q ⊗ G` with its right source factor bent, followed by bent maps. -/
theorem rightPartialTrace_backThrough (M : P ⊗ F ⟶ Q ⊗ G) (h : G ⟶ j ⊗ F) :
    rightPartialTrace F (M ≫ Q ◁ h ≫ (α_ Q j F).inv) =
      (𝟙 _ ⊗≫ P ◁ η_ F Fᘁ ⊗≫ M ▷ Fᘁ ⊗≫ 𝟙 (Q ⊗ G ⊗ Fᘁ)) ≫ Q ◁ bendBack h := by
  rw [rightPartialTrace_eq, bendBack]; monoidal

omit [Preadditive C] [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [Linear k C]
  [MonoidalLinear k C] [PivotalCategory C] in
/-- A composite through a map which starts with a bent factor, written with the bent map. -/
theorem through_comp_whiskerLeft (m : P ⟶ Q ⊗ G ⊗ Fᘁ) (e : G ⊗ Fᘁ ⟶ j) (g : j ⊗ F ⟶ G) :
    through (m ≫ Q ◁ e) g =
      m ▷ F ⊗≫ Q ◁ (e ≫ bend g) ▷ F ⊗≫ Q ◁ G ◁ ε_ F Fᘁ ⊗≫ 𝟙 _ := by
  conv_lhs => rw [through, ← unbend_bend g, unbend]
  monoidal

/-- The trace against a composite of dual maps is the trace of a partial trace. -/
theorem traceScalar_backThrough (M : P ⊗ F ⟶ Q ⊗ G) (g : G ⟶ j ⊗ F) (f : Q ⊗ j ⟶ P) :
    traceScalar k (P ⊗ F) (M ≫ backThrough g f) =
      traceScalar k P (rightPartialTrace F (M ≫ Q ◁ g ≫ (α_ Q j F).inv) ≫ f) := by
  rw [← traceScalar_rightPartialTrace P F (M ≫ backThrough g f), backThrough]
  congr 1
  have h := rightPartialTrace_naturality (W := F) (𝟙 P) (M ≫ Q ◁ g ≫ (α_ Q j F).inv) f
  simpa [Category.assoc] using h

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} {κ : ι → Type*} {κ' : ι → Type*}
  [∀ a, Fintype (κ a)] [∀ a, Fintype (κ' a)]

/-- The identity is the sum of the composites of dual vectors and vectors of frames through a
complete family, weighted by the dimensions. -/
theorem sum_qdim_smul_dual_comp_vec (hJ : IsCompleteSimpleFamily k J) (X : C)
    (E : ∀ a, Frame k (J a) X (κ a)) :
    ∑ a, qdim k (J a) • ∑ i, (E a).dual i ≫ (E a).vec i = 𝟙 X := by
  classical
  refine (Finset.sum_congr rfl fun a _ => congrArg _ ?_).trans
    (hJ.sum_qdim_smul_dual_comp X fun a => finBasis k (J a ⟶ X))
  refine hom_ext_traceScalar (k := k) fun u => ?_
  have e := (E a).contract_eq (Frame.ofBasis (finBasis k (J a ⟶ X)))
    (LinearMap.mk₂ k (fun a b => traceScalar k X ((b ≫ a) ≫ u))
      (fun a b c => by simp) (fun r a b => by simp) (fun a b c => by simp)
      (fun r a b => by simp))
  simpa [Preadditive.sum_comp, map_sum, Frame.ofBasis] using e

/-- A morphism is the sum of the composites through a complete family of the vectors of frames,
weighted by dimensions and by the traces against the composites of the dual vectors. -/
theorem sum_trace_through_smul (hJ : IsCompleteSimpleFamily k J)
    (E : ∀ a, Frame k P (Q ⊗ J a) (κ a)) (E' : ∀ a, Frame k (J a ⊗ F) G (κ' a))
    (M : P ⊗ F ⟶ Q ⊗ G) :
    ∑ a, qdim k (J a) • ∑ i, ∑ l,
      traceScalar k (P ⊗ F) (M ≫ backThrough ((E' a).dual l) ((E a).dual i)) •
        through ((E a).vec i) ((E' a).vec l) = M := by
  set m : P ⟶ Q ⊗ G ⊗ Fᘁ := 𝟙 _ ⊗≫ P ◁ η_ F Fᘁ ⊗≫ M ▷ Fᘁ ⊗≫ 𝟙 (Q ⊗ G ⊗ Fᘁ) with hm
  let Φ : (G ⊗ Fᘁ ⟶ G ⊗ Fᘁ) →ₗ[k] (P ⊗ F ⟶ Q ⊗ G) :=
    { toFun := fun e => m ▷ F ⊗≫ Q ◁ e ▷ F ⊗≫ Q ◁ G ◁ ε_ F Fᘁ ⊗≫ 𝟙 _
      map_add' := fun a b => by
        simp [monoidalComp, MonoidalPreadditive.whiskerLeft_add,
          MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun c a => by simp [monoidalComp] }
  have h1 : ∀ a l, ∑ i, traceScalar k (P ⊗ F)
        (M ≫ backThrough ((E' a).dual l) ((E a).dual i)) • through ((E a).vec i) ((E' a).vec l) =
      Φ (bendBack ((E' a).dual l) ≫ bend ((E' a).vec l)) := by
    intro a l
    simp only [traceScalar_backThrough, rightPartialTrace_backThrough, ← hm]
    calc _ = through (∑ i, traceScalar k P ((m ≫ Q ◁ bendBack ((E' a).dual l)) ≫ (E a).dual i) •
          (E a).vec i) ((E' a).vec l) := by
          simp [through, Preadditive.sum_comp, sum_whiskerRight]
      _ = _ := by rw [(E a).expand, through_comp_whiskerLeft]; rfl
  have h2 : ∀ a, ∑ i, ∑ l, traceScalar k (P ⊗ F)
        (M ≫ backThrough ((E' a).dual l) ((E a).dual i)) • through ((E a).vec i) ((E' a).vec l) =
      Φ (∑ l, bendBack ((E' a).dual l) ≫ bend ((E' a).vec l)) := fun a => by
    rw [Finset.sum_comm, map_sum]
    exact Finset.sum_congr rfl fun l _ => h1 a l
  simp only [h2, ← map_smul, ← map_sum]
  have h3 := sum_qdim_smul_dual_comp_vec hJ (G ⊗ Fᘁ) fun a =>
    (E' a).map (bendEquiv k (J a) F G) (bendBackLinear k (J a) F G) traceScalar_bend
  simp only [Frame.map, bendEquiv, bendBackLinear] at h3
  refine (congrArg Φ h3).trans ?_
  change m ▷ F ⊗≫ Q ◁ 𝟙 (G ⊗ Fᘁ) ▷ F ⊗≫ Q ◁ G ◁ ε_ F Fᘁ ⊗≫ 𝟙 _ = M
  calc m ▷ F ⊗≫ Q ◁ 𝟙 (G ⊗ Fᘁ) ▷ F ⊗≫ Q ◁ G ◁ ε_ F Fᘁ ⊗≫ 𝟙 _
      = 𝟙 _ ⊗≫ P ◁ η_ F Fᘁ ▷ F ⊗≫ (M ▷ (Fᘁ ⊗ F) ≫ (Q ⊗ G) ◁ ε_ F Fᘁ) ⊗≫ 𝟙 _ := by
        rw [hm]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (η_ F Fᘁ ▷ F ⊗≫ F ◁ ε_ F Fᘁ) ⊗≫ M ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = M := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Composites through members of a complete family are orthogonal. -/
theorem traceScalar_through_comp (hJ : IsCompleteSimpleFamily k J) {a b : ι}
    (f : P ⟶ Q ⊗ J a) (g : J a ⊗ F ⟶ G) (h : G ⟶ J b ⊗ F) (e : Q ⊗ J b ⟶ P) :
    traceScalar k (P ⊗ F) (through f g ≫ backThrough h e) =
      if hab : a = b then
        traceScalar k P (f ≫ eqToHom (congrArg (fun x => Q ⊗ J x) hab) ≫ e) *
          traceScalar k (J a ⊗ F) (g ≫ h ≫ eqToHom (congrArg (fun x => J x ⊗ F) hab.symm)) /
            qdim k (J a)
      else 0 := by
  have hp : rightPartialTrace F (through f g ≫ Q ◁ h ≫ (α_ Q (J b) F).inv) =
      f ≫ Q ◁ rightPartialTrace F (g ≫ h) := by
    calc _ = rightPartialTrace F (f ▷ F ≫
          ((α_ Q (J a) F).hom ≫ Q ◁ (g ≫ h) ≫ (α_ Q (J b) F).inv) ≫ (𝟙 (Q ⊗ J b)) ▷ F) := by
          simp [through]
      _ = _ := by rw [rightPartialTrace_naturality, Category.comp_id,
          rightPartialTrace_whiskerLeft]
  rw [traceScalar_backThrough, hp]
  split_ifs with hab
  · subst hab
    have := hJ.hasScalarEnd a
    conv_lhs => rw [← endScalar_smul_id (k := k) (rightPartialTrace F (g ≫ h))]
    simp [endScalar_eq_traceScalar_div, traceScalar_rightPartialTrace, div_eq_mul_inv]
    ring
  · simp [hJ.hom_eq_zero hab]

/-- The bubble on an arbitrary object: the composites of dual vectors and vectors of frames of
the maps from the pairs of members of the family, weighted by the dimensions, sum to the
dimension of the category. -/
theorem sum_bubble (hJ : IsCompleteSimpleFamily k J) (Z : C) {μ : Type*} [Fintype μ]
    (E : ∀ q p, Frame k (J q ⊗ J p) Z μ) :
    ∑ q, ∑ p, (qdim k (J q) * qdim k (J p)) • ∑ i, (E q p).dual i ≫ (E q p).vec i =
      familyDimension k J • 𝟙 Z := by
  classical
  refine hJ.eq_zero_of_forall_comp_left (f := _ - familyDimension k J • 𝟙 Z)
    (fun a f => ?_) |> sub_eq_zero.1
  rw [Preadditive.comp_sub, sub_eq_zero, Linear.comp_smul, Category.comp_id]
  simp only [Preadditive.comp_sum, Linear.comp_smul]
  have := hJ.hasScalarEnd a
  have hb := sum_qdim_smul_comp_dual hJ (J a)
  have key : ∀ q p, ∑ i, f ≫ (E q p).dual i ≫ (E q p).vec i =
      (∑ i, finBasis k (J a ⟶ J q ⊗ J p) i ≫ traceDual (finBasis k (J a ⟶ J q ⊗ J p)) i) ≫
        f := by
    intro q p
    let G := Frame.ofBasis (finBasis k (J a ⟶ J q ⊗ J p))
    refine hom_ext_traceScalar (k := k) fun u => ?_
    simp only [Preadditive.sum_comp, map_sum, Category.assoc]
    calc ∑ i, traceScalar k (J a) (f ≫ (E q p).dual i ≫ (E q p).vec i ≫ u)
        = ∑ i, ∑ l, traceScalar k (J a) ((f ≫ (E q p).dual i) ≫ G.dual l) *
            traceScalar k (J a) (G.vec l ≫ (E q p).vec i ≫ u) :=
          Finset.sum_congr rfl fun i _ => ((G.sum_trace_mul (traceScalar k (J a) ∘ₗ
            Linear.rightComp k (J a) ((E q p).vec i ≫ u)) (f ≫ (E q p).dual i)).trans
              (by simp)).symm
      _ = ∑ l, ∑ i, traceScalar k Z ((E q p).dual i ≫ G.dual l ≫ f) *
            traceScalar k (J a) (G.vec l ≫ (E q p).vec i ≫ u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Category.assoc, traceScalar_comp_comm f, Category.assoc]
      _ = ∑ l, traceScalar k (J a) (G.vec l ≫ G.dual l ≫ f ≫ u) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [show G.vec l ≫ G.dual l ≫ f ≫ u = G.vec l ≫ (G.dual l ≫ f) ≫ u by simp]
          refine Eq.trans ?_ (((E q p).sum_trace_mul (traceScalar k (J a) ∘ₗ
            Linear.leftComp k (J a) (G.vec l) ∘ₗ Linear.rightComp k (J q ⊗ J p) u)
              (G.dual l ≫ f)).trans (by simp))
          exact Finset.sum_congr rfl fun i _ => by
            rw [traceScalar_comp_comm ((E q p).dual i)]; simp
  simp only [key]
  have e := congrArg (fun g => g ≫ f) hb
  simpa [Preadditive.sum_comp, categoryDimension] using e

end CraneYetter.Bridge
