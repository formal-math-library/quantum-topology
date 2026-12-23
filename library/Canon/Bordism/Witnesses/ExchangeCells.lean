/-
A bicategory with one arrow, and two copies of a closed manifold with their exchange over it.
-/
import Canon.Bordism.TwoGluing.Sanity
import Canon.Bordism.TwoMappingCylinder.Sanity
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Two copies of a closed manifold and their exchange

A small piece of a bordism bicategory in which a 2-cell is not an identity, for tests and
counter-proofs of the laws of composition of 2-cells.

The bicategory `BordismB.ArrowDeloop A φ`, for an abelian group `A` and an endomorphism `φ`, has
two objects, one 1-cell between any two objects except from the second to the first, and the
elements of `A` as 2-cells between any two parallel 1-cells, composed by addition.  Whiskering by
an identity 1-cell does nothing and whiskering by the arrow applies `φ`.

Over it, for a closed manifold `S`, that is, a bordism between manifolds without points: both
objects go to the empty manifold `M₀ ⊔ M₀`, the identities to the cylinder over it, which has no
points, and the arrow to the two copies `S ⊔ S` (`BordismB.exchangeHom`).  A function
`c : A → Bool` says which 2-cells are exchanges: a 2-cell of the arrow goes to the class of the
mapping cylinder of the exchange of the two copies when `c` is `true`, and to the class of the
cylinder otherwise (`BordismB.exchangeHom₂`).

## Main results

* `BordismB.isGluing_exchange`: the bordism of a composite is a gluing of the two bordisms.
* `BordismB.isVComp_exchange`: when `c` is additive, vertical composites are glued: the exchange
  composed with itself is the identity.
* `BordismB.isHComp_exchange`: when `φ = 0`, horizontal composites are glued.
* `BordismB.exchangeClass_true_ne`: when `S` has a point, the class of the exchange is not the
  class of the cylinder.

The statements are about the maps alone and do not depend on `BordismB.BicategoryCells`.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The objects of the bicategory `ArrowDeloop A φ`: two points. -/
structure ArrowDeloop (A : Type 1) [AddCommGroup A] (φ : A →+ A) : Type 1 where
  /-- `false` for the source of the arrow, `true` for its target. -/
  pt : Bool

namespace ArrowDeloop

variable {A : Type 1} [AddCommGroup A] {φ : A →+ A}

/-- The 1-cells from `a` to `b`: a single one, and none from the target of the arrow to its
source. -/
structure Cell (a b : ArrowDeloop A φ) : Type 1 where
  /-- If `a` is the target of the arrow, so is `b`. -/
  le : a.pt = true → b.pt = true

/-- The 2-cells between two parallel 1-cells are the elements of `A`, composed by addition. -/
instance (a b : ArrowDeloop A φ) : Category.{1} (Cell a b) where
  Hom _ _ := A
  id _ := (0 : A)
  comp x y := (x + y : A)
  id_comp x := zero_add (x : A)
  comp_id x := add_zero (x : A)
  assoc x y z := add_assoc (x : A) y z

/-- Whiskering a 2-cell by the 1-cell from the point `i` to the point `j`: nothing happens when
`i = j`, and the endomorphism `φ` is applied otherwise. -/
def whisker (φ : A →+ A) (i j : Bool) (x : A) : A :=
  if i = j then x else φ x

theorem whisker_self (i : Bool) (x : A) : whisker φ i i x = x := if_pos rfl

theorem whisker_zero (i j : Bool) : whisker φ i j 0 = 0 := by
  unfold whisker; split <;> simp

theorem whisker_add (i j : Bool) (x y : A) :
    whisker φ i j (x + y) = whisker φ i j x + whisker φ i j y := by
  unfold whisker; split <;> simp

theorem whisker_whisker (i j k l : Bool) (x : A) :
    whisker φ i j (whisker φ k l x) = whisker φ k l (whisker φ i j x) := by
  unfold whisker; split <;> split <;> rfl

theorem whisker_trans {i j k : Bool} (h : i = true → j = true) (h' : j = true → k = true)
    (x : A) : whisker φ i k x = whisker φ i j (whisker φ j k x) := by
  cases i <;> cases j <;> cases k <;> simp_all [whisker]

theorem whisker_trans' {i j k : Bool} (h : i = true → j = true) (h' : j = true → k = true)
    (x : A) : whisker φ i k x = whisker φ j k (whisker φ i j x) := by
  cases i <;> cases j <;> cases k <;> simp_all [whisker]

/-- The bicategory `ArrowDeloop A φ`: whiskering by an identity 1-cell does not change a
2-cell, whiskering by the arrow applies `φ`, and the associator and the unitors are `0`. -/
instance : Bicategory.{1, 1} (ArrowDeloop A φ) where
  Hom a b := Cell a b
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.le (f.le h)⟩
  whiskerLeft {a b _} _ _ _ η := whisker φ a.pt b.pt η
  whiskerRight {_ b c} _ _ η _ := whisker φ b.pt c.pt η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; exact whisker_zero _ _
  whiskerLeft_comp := by intros; exact whisker_add _ _ _ _
  id_whiskerLeft := by
    intro _ _ _ _ η
    exact (whisker_self _ _).trans ((zero_add _).trans (add_zero (η : A))).symm
  comp_whiskerLeft := by
    intro _ _ _ _ f g _ _ η
    exact (whisker_trans f.le g.le _).trans ((zero_add _).trans (add_zero _)).symm
  id_whiskerRight := by intros; exact whisker_zero _ _
  comp_whiskerRight := by intros; exact whisker_add _ _ _ _
  whiskerRight_id := by
    intro _ _ _ _ η
    exact (whisker_self _ _).trans ((zero_add _).trans (add_zero (η : A))).symm
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η g h
    exact (whisker_trans' g.le h.le _).trans ((zero_add _).trans (add_zero _)).symm
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _
    exact (whisker_whisker _ _ _ _ _).trans ((zero_add _).trans (add_zero _)).symm
  whisker_exchange := by intro _ _ _ _ _ _ _ η θ; exact add_comm _ _
  pentagon := by
    intros
    show whisker φ _ _ 0 + (0 + whisker φ _ _ 0) = (0 : A) + 0
    simp [whisker_zero]
  triangle := by
    intros
    show (0 : A) + whisker φ _ _ 0 = whisker φ _ _ 0
    simp [whisker_zero]

end ArrowDeloop



variable {m : ℕ} {M₀ : ClosedOrientedManifold m} [IsEmpty M₀.carrier]

/-- Two copies of a manifold without points have no points. -/
instance isEmpty_sum_carrier : IsEmpty (M₀.sum M₀).carrier :=
  inferInstanceAs (IsEmpty (M₀.carrier ⊕ M₀.carrier))

/-- The cylinder over a manifold without points has no points. -/
instance isEmptyCylinderCarrier {M : ClosedOrientedManifold m} [IsEmpty M.carrier] :
    IsEmpty (cylinder M).carrier :=
  (cylinderDiffeomorph M).toEquiv.isEmpty

/-- The two bordisms of the exchange model: the cylinder over the empty manifold `M₀ ⊔ M₀`, which
has no points, for `false`, and two copies of the closed manifold `S` for `true`. -/
def exchangeBord (S : BordismB M₀ M₀) : Bool → BordismB (M₀.sum M₀) (M₀.sum M₀)
  | false => cylinder (M₀.sum M₀)
  | true => S.sum S

/-- The bordism for `false` has no points. -/
instance (S : BordismB M₀ M₀) : IsEmpty (exchangeBord S false).carrier :=
  inferInstanceAs (IsEmpty (cylinder (M₀.sum M₀)).carrier)

/-- The inclusion of one bordism of the exchange model in another: the identity of the two
copies of `S`, and the empty map from the empty cylinder. -/
def exchangeIncl (S : BordismB M₀ M₀) :
    ∀ i j : Bool, (i = true → j = true) → (exchangeBord S i).carrier → (exchangeBord S j).carrier
  | false, _, _ => fun p => isEmptyElim p
  | true, true, _ => fun p => p
  | true, false, h => fun _ => absurd (h rfl) Bool.false_ne_true

theorem exchangeIncl_self (S : BordismB M₀ M₀) (i : Bool) (h : i = true → i = true)
    (p : (exchangeBord S i).carrier) : exchangeIncl S i i h p = p := by
  cases i
  · exact isEmptyElim p
  · rfl

theorem exchangeIncl_trans (S : BordismB M₀ M₀) {i j k : Bool} (h : i = true → j = true)
    (h' : j = true → k = true) (h'' : i = true → k = true) (p : (exchangeBord S i).carrier) :
    exchangeIncl S j k h' (exchangeIncl S i j h p) = exchangeIncl S i k h'' p := by
  cases i
  · exact isEmptyElim p
  · obtain rfl := h rfl
    obtain rfl := h' rfl
    rfl

/-- Gluing along a manifold without points: a bordism `X` is a gluing of `W₁` and `W₂` by two
maps which are open embeddings preserving orientation, with disjoint images covering `X`. -/
theorem isGluing_of_isEmpty {W₁ W₂ X : BordismB (M₀.sum M₀) (M₀.sum M₀)}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (hc₁ : Continuous j₁)
    (hc₂ : Continuous j₂) (hi₁ : Function.Injective j₁) (hi₂ : Function.Injective j₂)
    (hr : Set.range j₁ ∪ Set.range j₂ = Set.univ) (hd : ∀ w₁ w₂, j₁ w₁ ≠ j₂ w₂)
    (hl₁ : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w ∧
      W₁.orientation.PreservesAt X.orientation j₁ w)
    (hl₂ : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w ∧
      W₂.orientation.PreservesAt X.orientation j₂ w) :
    IsGluing W₁ W₂ X j₁ j₂ :=
  IsGluing.mk hc₁ hc₂ hi₁ hi₂ hr
    (fun w₁ w₂ => ⟨fun h => absurd h (hd w₁ w₂), fun ⟨y, _⟩ => isEmptyElim y⟩)
    (fun w _ => (hl₁ w).1) (fun w _ => (hl₁ w).2) (fun w _ => (hl₂ w).1) (fun w _ => (hl₂ w).2)
    (fun y => isEmptyElim y) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩

/-- In the exchange model a bordism is a gluing of two others, by the inclusions, when exactly one
of the two is the two copies of `S`, or none of the three is. -/
theorem isGluing_exchangeIncl (S : BordismB M₀ M₀) {i j k : Bool} (h₁ : i = true → k = true)
    (h₂ : j = true → k = true) (hk : k = true → i = true ∨ j = true)
    (hij : i = true → j = true → False) :
    IsGluing (exchangeBord S i) (exchangeBord S j) (exchangeBord S k) (exchangeIncl S i k h₁)
      (exchangeIncl S j k h₂) := by
  have hid : ∀ w : (exchangeBord S true).carrier,
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (fun p : (exchangeBord S true).carrier => p) w ∧
        (exchangeBord S true).orientation.PreservesAt (exchangeBord S true).orientation
          (fun p : (exchangeBord S true).carrier => p) w :=
    fun w => ⟨(Diffeomorph.refl (𝓡∂ (m + 1)) _ ∞).isLocalDiffeomorph w,
      Manifold.Orientation.preservesAt_id _ w⟩
  have hc : ∀ {X : Type} [TopologicalSpace X] (j : (exchangeBord S false).carrier → X),
      Continuous j := fun j => continuous_iff_continuousAt.2 fun x => isEmptyElim x
  rcases i with _ | _ <;> rcases j with _ | _ <;> rcases k with _ | _
  · exact isGluing_of_isEmpty (hc _) (hc _) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
      (Set.eq_univ_of_forall fun x => isEmptyElim x) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w)
  · exact (hk rfl).elim Bool.noConfusion Bool.noConfusion
  · exact Bool.noConfusion (h₂ rfl)
  · exact isGluing_of_isEmpty (hc _) continuous_id (fun x => isEmptyElim x)
      Function.injective_id (Set.eq_univ_of_forall fun x => Or.inr ⟨x, rfl⟩)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) hid
  · exact Bool.noConfusion (h₁ rfl)
  · exact isGluing_of_isEmpty continuous_id (hc _) Function.injective_id
      (fun x => isEmptyElim x) (Set.eq_univ_of_forall fun x => Or.inl ⟨x, rfl⟩)
      (fun _ w => isEmptyElim w) hid (fun w => isEmptyElim w)
  · exact (hij rfl rfl).elim
  · exact (hij rfl rfl).elim

/-- The classes of the exchange model: over the two copies of `S`, the class of the cylinder
for `false` and the class of the mapping cylinder of the exchange for `true`; over the empty
cylinder, the class of the cylinder. -/
def exchangeClass (S : BordismB M₀ M₀) :
    ∀ i : Bool, Bool → TwoBordism.Class (exchangeBord S i) (exchangeBord S i)
  | false, _ => TwoBordism.Class.id _
  | true, false => TwoBordism.Class.id _
  | true, true => TwoBordism.Class.mk (TwoBordism.swapCylinder S)

theorem exchangeClass_false (S : BordismB M₀ M₀) (i : Bool) :
    exchangeClass S i false = TwoBordism.Class.id (exchangeBord S i) := by
  cases i <;> rfl

/-- When `S` has a point, the class of the exchange is not the class of the cylinder. -/
theorem exchangeClass_true_ne (S : BordismB M₀ M₀) [Nonempty S.carrier] :
    exchangeClass S true true ≠ TwoBordism.Class.id (exchangeBord S true) := fun h =>
  TwoBordism.not_equiv_cylinder_swapCylinder S (TwoBordism.Class.mk_eq_mk_iff.1 h.symm)

/-- The class of a cylinder is the class of the mapping cylinder of the identity. -/
theorem exists_id_eq_mk_mappingCylinder {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    ∃ (Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier)
      (hΨ : W.orientation.Preserves W.orientation Ψ)
      (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        Ψ (W.inCollar p) = W.inCollar p)
      (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        Ψ (W.outCollar p) = W.outCollar p),
      (∀ p, Ψ p = p) ∧
        TwoBordism.Class.id W = TwoBordism.Class.mk (TwoBordism.mappingCylinder Ψ hΨ hin hout) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, fun _ => rfl,
    TwoBordism.Class.mk_eq_mk_iff.2 (TwoMappingCylinderSanity.cylinder_equiv_mappingCylinder_refl W)⟩

/-- Vertical composites in the exchange model: the exchange composed with itself is the
identity. -/
theorem isVComp_exchangeClass (S : BordismB M₀ M₀) (i u v : Bool) :
    TwoBordism.Class.IsVComp (exchangeClass S i u) (exchangeClass S i v)
      (exchangeClass S i (xor u v)) := by
  rcases i with _ | _
  · exact TwoGluingSanity.isVComp_mk_cylinder _
  · rcases u with _ | _ <;> rcases v with _ | _
    · exact TwoGluingSanity.isVComp_mk_cylinder _
    · exact TwoGluingSanity.isVComp_id_mk_mappingCylinder _ _ _ _
    · exact TwoGluingSanity.isVComp_mk_mappingCylinder_id _ _ _ _
    · exact TwoGluingSanity.isVComp_mk_swapCylinder S

/-- Horizontal composites in the exchange model, over the gluings by the inclusions: gluing the
empty cylinder to the two copies of `S` does not change a class. -/
theorem isHComp_exchangeClass (S : BordismB M₀ M₀) {i j k : Bool} (h₁ : i = true → k = true)
    (h₂ : j = true → k = true) (hk : k = true → i = true ∨ j = true)
    (hij : i = true → j = true → False) (u v w : Bool)
    (hw : k = true → w = bif i then u else v) :
    TwoBordism.Class.IsHComp (exchangeIncl S i k h₁) (exchangeIncl S j k h₂)
      (exchangeIncl S i k h₁) (exchangeIncl S j k h₂) (exchangeClass S i u) (exchangeClass S j v)
      (exchangeClass S k w) := by
  have hg := isGluing_exchangeIncl S h₁ h₂ hk hij
  rcases i with _ | _ <;> rcases j with _ | _ <;> rcases k with _ | _
  · exact TwoGluingSanity.isHComp_mk_cylinder hg
  · exact (hk rfl).elim Bool.noConfusion Bool.noConfusion
  · exact Bool.noConfusion (h₂ rfl)
  · rcases v with _ | _
    · obtain rfl : w = false := hw rfl
      exact TwoGluingSanity.isHComp_mk_cylinder hg
    · obtain rfl : w = true := hw rfl
      obtain ⟨W, W', X, j, j', e₁, e₂, e₃, hX⟩ := TwoGluingSanity.isHComp_mk_mappingCylinder hg hg
          (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
          ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (Manifold.Orientation.preserves_sumSwap _ _) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
          ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (Manifold.Orientation.preserves_sumSwap _ _) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
          ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ (fun p => isEmptyElim p) (fun _ => rfl)
      exact ⟨W, W', X, j, j', e₁.trans (TwoBordism.Class.mk_eq_mk_iff.2
        (TwoMappingCylinderSanity.cylinder_equiv_mappingCylinder_refl _)).symm, e₂, e₃, hX⟩
  · exact Bool.noConfusion (h₁ rfl)
  · rcases u with _ | _
    · obtain rfl : w = false := hw rfl
      exact TwoGluingSanity.isHComp_mk_cylinder hg
    · obtain rfl : w = true := hw rfl
      obtain ⟨W, W', X, j, j', e₁, e₂, e₃, hX⟩ := TwoGluingSanity.isHComp_mk_mappingCylinder hg hg
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (Manifold.Orientation.preserves_sumSwap _ _) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
          ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
          (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
          ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (Manifold.Orientation.preserves_sumSwap _ _) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
          ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ (fun _ => rfl) (fun p => isEmptyElim p)
      exact ⟨W, W', X, j, j', e₁, e₂.trans (TwoBordism.Class.mk_eq_mk_iff.2
        (TwoMappingCylinderSanity.cylinder_equiv_mappingCylinder_refl _)).symm, e₃, hX⟩
  · exact (hij rfl rfl).elim
  · exact (hij rfl rfl).elim


/-! ### The exchange over the arrow -/

namespace ArrowDeloop

variable {A : Type 1} [AddCommGroup A] {φ : A →+ A}

/-- Whether the 1-cells from `a` to `b` are the arrow: `a` is its source and `b` its target. -/
def isArrow (a b : ArrowDeloop A φ) : Bool :=
  !a.pt && b.pt

theorem isArrow_comp_left {a b c : ArrowDeloop A φ} (_ : a ⟶ b) (g : b ⟶ c)
    (h : isArrow a b = true) : isArrow a c = true := by
  simp only [isArrow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨h.1, Cell.le g h.2⟩

theorem isArrow_comp_right {a b c : ArrowDeloop A φ} (f : a ⟶ b) (_ : b ⟶ c)
    (h : isArrow b c = true) : isArrow a c = true := by
  simp only [isArrow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨?_, h.2⟩
  by_contra ha
  have := Cell.le f (by simpa using ha)
  simp_all

theorem isArrow_comp_or {a c : ArrowDeloop A φ} (b : ArrowDeloop A φ)
    (h : isArrow a c = true) : isArrow a b = true ∨ isArrow b c = true := by
  simp only [isArrow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  rcases hb : b.pt with _ | _
  · exact Or.inr ⟨rfl, h.2⟩
  · exact Or.inl ⟨h.1, rfl⟩

theorem isArrow_comp_not {a b c : ArrowDeloop A φ} (_ : a ⟶ b) (_ : b ⟶ c)
    (h : isArrow a b = true) (h' : isArrow b c = true) : False := by
  simp only [isArrow, Bool.and_eq_true, Bool.not_eq_true'] at h h'
  simp_all

end ArrowDeloop

variable {A : Type 1} [AddCommGroup A] {φ : A →+ A} (S : BordismB M₀ M₀)

/-- The bordism of a 1-cell of `ArrowDeloop A φ` in the exchange model: two copies of `S` for
the arrow, the empty cylinder for the identities. -/
def exchangeHom {a b : ArrowDeloop A φ} (_ : a ⟶ b) : BordismB (M₀.sum M₀) (M₀.sum M₀) :=
  exchangeBord S (ArrowDeloop.isArrow a b)

/-- The class of a 2-cell of `ArrowDeloop A φ` in the exchange model, for a function `c` which
says which elements of `A` are exchanges. -/
def exchangeHom₂ (c : A → Bool) {a b : ArrowDeloop A φ} {f g : a ⟶ b} (x : f ⟶ g) :
    TwoBordism.Class (exchangeHom S f) (exchangeHom S g) :=
  exchangeClass S (ArrowDeloop.isArrow a b) (c x)

/-- The inclusion of the bordism of `f` in the bordism of `f ≫ g`. -/
def exchangeInl {a b c : ArrowDeloop A φ} (f : a ⟶ b) (g : b ⟶ c) :
    (exchangeHom S f).carrier → (exchangeHom S (f ≫ g)).carrier :=
  exchangeIncl S _ _ (ArrowDeloop.isArrow_comp_left f g)

/-- The inclusion of the bordism of `g` in the bordism of `f ≫ g`. -/
def exchangeInr {a b c : ArrowDeloop A φ} (f : a ⟶ b) (g : b ⟶ c) :
    (exchangeHom S g).carrier → (exchangeHom S (f ≫ g)).carrier :=
  exchangeIncl S _ _ (ArrowDeloop.isArrow_comp_right f g)

theorem isGluing_exchange {a b c : ArrowDeloop A φ} (f : a ⟶ b) (g : b ⟶ c) :
    IsGluing (exchangeHom S f) (exchangeHom S g) (exchangeHom S (f ≫ g)) (exchangeInl S f g)
      (exchangeInr S f g) :=
  isGluing_exchangeIncl S _ _ (ArrowDeloop.isArrow_comp_or b) (ArrowDeloop.isArrow_comp_not f g)

omit [IsEmpty M₀.carrier] in
/-- The bordism of an identity 1-cell has a chart on `[0, 1] × (M₀ ⊔ M₀)`. -/
theorem nonempty_chart_exchangeHom_id (a : ArrowDeloop A φ) :
    Nonempty ((Set.Icc (0 : ℝ) 1 × (M₀.sum M₀).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯
      (exchangeHom S (𝟙 a)).carrier) := by
  obtain ⟨_ | _⟩ := a
  · exact ⟨(cylinderDiffeomorph (M₀.sum M₀)).symm⟩
  · exact ⟨(cylinderDiffeomorph (M₀.sum M₀)).symm⟩

theorem exchangeHom₂_zero (c : A → Bool) (hc : c 0 = false) {a b : ArrowDeloop A φ}
    (f g : a ⟶ b) :
    exchangeHom₂ S c (show f ⟶ g from (0 : A)) = TwoBordism.Class.id (exchangeHom S f) := by
  show exchangeClass S _ (c 0) = _
  rw [hc]
  exact exchangeClass_false S _

theorem exchangeHom₂_id (c : A → Bool) (hc : c 0 = false) {a b : ArrowDeloop A φ} (f : a ⟶ b) :
    exchangeHom₂ S c (𝟙 f) = TwoBordism.Class.id (exchangeHom S f) :=
  exchangeHom₂_zero S c hc f f

/-- The class of `0` is the class of the mapping cylinder of the identity. -/
theorem exists_exchangeHom₂_zero_eq_mk (c : A → Bool) (hc : c 0 = false) {a b : ArrowDeloop A φ}
    (f g : a ⟶ b) :
    ∃ (Ψ : (exchangeHom S f).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (exchangeHom S g).carrier)
      (hΨ : (exchangeHom S f).orientation.Preserves (exchangeHom S g).orientation Ψ)
      (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M₀.sum M₀).carrier, p.1.1 0 < ε →
        Ψ ((exchangeHom S f).inCollar p) = (exchangeHom S g).inCollar p)
      (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M₀.sum M₀).carrier, p.1.1 0 < ε →
        Ψ ((exchangeHom S f).outCollar p) = (exchangeHom S g).outCollar p),
      (∀ p, Ψ p = p) ∧ exchangeHom₂ S c (show f ⟶ g from (0 : A)) =
        TwoBordism.Class.mk (TwoBordism.mappingCylinder Ψ hΨ hin hout) := by
  rw [exchangeHom₂_zero S c hc]
  exact exists_id_eq_mk_mappingCylinder _

theorem isVComp_exchange (c : A → Bool) (hc : ∀ x y, c (x + y) = xor (c x) (c y))
    {a b : ArrowDeloop A φ} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    TwoBordism.Class.IsVComp (exchangeHom₂ S c η) (exchangeHom₂ S c θ)
      (exchangeHom₂ S c (η ≫ θ)) := by
  show TwoBordism.Class.IsVComp (exchangeClass S _ (c η)) (exchangeClass S _ (c θ))
    (exchangeClass S _ (c ((η : A) + θ)))
  rw [hc]
  exact isVComp_exchangeClass S _ _ _

theorem isHComp_exchange (c : A → Bool) {a b d : ArrowDeloop A (0 : A →+ A)} {f f' : a ⟶ b}
    {g g' : b ⟶ d} (η : f ⟶ f') (θ : g ⟶ g') :
    TwoBordism.Class.IsHComp (exchangeInl S f g) (exchangeInr S f g) (exchangeInl S f' g')
      (exchangeInr S f' g') (exchangeHom₂ S c η) (exchangeHom₂ S c θ)
      (exchangeHom₂ S c ((η ▷ g) ≫ (f' ◁ θ))) := by
  refine isHComp_exchangeClass S _ _ (ArrowDeloop.isArrow_comp_or b)
    (ArrowDeloop.isArrow_comp_not f g) (c η) (c θ) _ fun h => ?_
  show c (ArrowDeloop.whisker (0 : A →+ A) b.pt d.pt η + ArrowDeloop.whisker 0 a.pt b.pt θ) = _
  simp only [ArrowDeloop.isArrow, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases hb : b.pt with _ | _
  · simp [ArrowDeloop.whisker, ArrowDeloop.isArrow, h.1, h.2, hb]
  · simp [ArrowDeloop.whisker, ArrowDeloop.isArrow, h.1, h.2, hb]

theorem exchangeInl_exchangeInl {a b c d : ArrowDeloop A φ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (p : (exchangeHom S f).carrier) :
    exchangeInl S (f ≫ g) h (exchangeInl S f g p) = exchangeInl S f (g ≫ h) p :=
  exchangeIncl_trans S _ _ _ p

theorem exchangeInl_exchangeInr {a b c d : ArrowDeloop A φ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (q : (exchangeHom S g).carrier) :
    exchangeInl S (f ≫ g) h (exchangeInr S f g q) = exchangeInr S f (g ≫ h) (exchangeInl S g h q) :=
  (exchangeIncl_trans S _ _ (fun hbc => ArrowDeloop.isArrow_comp_left (f ≫ g) h
    (ArrowDeloop.isArrow_comp_right f g hbc)) q).trans (exchangeIncl_trans S _ _ _ q).symm

theorem exchangeInr_exchangeInr {a b c d : ArrowDeloop A φ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (r : (exchangeHom S h).carrier) :
    exchangeInr S (f ≫ g) h r = exchangeInr S f (g ≫ h) (exchangeInr S g h r) :=
  (exchangeIncl_trans S _ _ _ r).symm

theorem exchangeInr_id {a b : ArrowDeloop A φ} (f : a ⟶ b) (p : (exchangeHom S f).carrier) :
    exchangeInr S (𝟙 a) f p = p :=
  exchangeIncl_self S _ _ p

theorem exchangeInl_id {a b : ArrowDeloop A φ} (f : a ⟶ b) (p : (exchangeHom S f).carrier) :
    exchangeInl S f (𝟙 b) p = p :=
  exchangeIncl_self S _ _ p

end BordismB
