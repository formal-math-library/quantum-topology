/-
The dimension count for the Drinfeld centre without a pivotal structure.
-/
import Canon.Lemmas.Center.InductionDual
import Canon.Lemmas.SquaredNorm.Rescale

/-!
# The dimension of the Drinfeld centre from the induction

Let `X` be a finite split semisimple family of a rigid linear monoidal category `C` with
two-sided duals, and `Y` a finite split semisimple family of the Drinfeld centre of `C` with
two-sided duals in the centre. No pivotal structure is assumed, so every object has a left and
a right dimension, the scalars of the two traces of its identity, and they depend on the
pairings. This file proves

`∑ₐ DL a * DR a = (∑ᵢ dL i * dR i) ^ 2`

(`sum_leftTrace_mul_rightTrace_drinfeldCenter`), where `dL`, `dR` are the dimensions of the
`X i` and `DL`, `DR` those of the `Y a`.

* `forgetPairing`: the exact pairing of the underlying objects of an exact pairing of the
  centre; the forgetful functor commutes with mates, double mates and traces
  (`map_rightMate_forget`, `map_twist_forget`, `map_rightTrace_forget`, `map_leftTrace_forget`).
* `inductionCenterUnit`, `inductionCenter_hom_ext`, `exists_inductionCenter_hom`: the adjunction
  between the induction and the forgetful functor, for `TensorCat.DrinfeldCenter C`.
* `inductionCenterUnit_comp_map_twist_forget`: the adjunction intertwines the double mates.
* `sum_theta_eq_sum_theta'`: the multiplicity of `Y a` in the induction of `X i` and the
  multiplicity of `X i` in the underlying object of `Y a`, both counted as traces of the double
  mate, agree.

The count: the left dimension of `Y a` is `∑ᵢ N a i * dL i` by a decomposition of its
underlying object, the right dimension `dR i * ∑ⱼ dL j * dR j` of the induction of `X i`
(`rightTrace_id_indObj`) is `∑ₐ N a i * DR a` by a decomposition in the centre, with the same
multiplicities `N a i`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Forget

/-- The exact pairing of the underlying objects of an exact pairing of the Drinfeld centre: its
coevaluation and evaluation are the underlying morphisms. -/
@[instance_reducible]
noncomputable def forgetPairing (A B : DrinfeldCenter C) [ExactPairing A B] :
    ExactPairing ((DrinfeldCenter.forget C).obj A) ((DrinfeldCenter.forget C).obj B) where
  coevaluation' := (DrinfeldCenter.forget C).map (η_ A B)
  evaluation' := (DrinfeldCenter.forget C).map (ε_ A B)
  coevaluation_evaluation' := by
    have := congrArg (fun f => (DrinfeldCenter.forget C).map f)
      (ExactPairing.coevaluation_evaluation A B)
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_inv,
      DrinfeldCenter.forget_map_rightUnitor_hom, DrinfeldCenter.forget_map_leftUnitor_inv]
      at this
    exact this
  evaluation_coevaluation' := by
    have := congrArg (fun f => (DrinfeldCenter.forget C).map f)
      (ExactPairing.evaluation_coevaluation A B)
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_hom,
      DrinfeldCenter.forget_map_leftUnitor_hom, DrinfeldCenter.forget_map_rightUnitor_inv]
      at this
    exact this

attribute [local instance] forgetPairing

/-- The underlying morphism of a mate in the Drinfeld centre is the mate of the underlying
morphism, for the underlying pairings. -/
theorem map_rightMate_forget (A A' B B' : DrinfeldCenter C) [ExactPairing A A']
    [ExactPairing B B'] (g : A ⟶ B) :
    (DrinfeldCenter.forget C).map (rightMate A A' B B' g) =
      rightMate ((DrinfeldCenter.forget C).obj A) ((DrinfeldCenter.forget C).obj A')
        ((DrinfeldCenter.forget C).obj B) ((DrinfeldCenter.forget C).obj B')
        ((DrinfeldCenter.forget C).map g) := by
  simp only [rightMate, Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
    DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_inv,
    DrinfeldCenter.forget_map_rightUnitor_inv, DrinfeldCenter.forget_map_leftUnitor_hom]
  rfl

/-- The underlying morphism of a double mate in the Drinfeld centre is the double mate of the
underlying morphism, for the underlying pairings. -/
theorem map_twist_forget (A A' B B' : DrinfeldCenter C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing B B'] [ExactPairing B' B] (g : A ⟶ B) :
    (DrinfeldCenter.forget C).map (SquaredNorm.twist A A' B B' g) =
      SquaredNorm.twist ((DrinfeldCenter.forget C).obj A) ((DrinfeldCenter.forget C).obj A')
        ((DrinfeldCenter.forget C).obj B) ((DrinfeldCenter.forget C).obj B')
        ((DrinfeldCenter.forget C).map g) := by
  dsimp only [SquaredNorm.twist]
  rw [map_rightMate_forget, map_rightMate_forget]

/-- The underlying morphism of a right trace in the Drinfeld centre is the right trace of the
underlying morphism, for the underlying pairings. -/
theorem map_rightTrace_forget (A A' : DrinfeldCenter C) [ExactPairing A A'] [ExactPairing A' A]
    (g : A ⟶ A) :
    (DrinfeldCenter.forget C).map (rightTrace A A' g) =
      rightTrace ((DrinfeldCenter.forget C).obj A) ((DrinfeldCenter.forget C).obj A')
        ((DrinfeldCenter.forget C).map g) := by
  simp only [rightTrace, Functor.map_comp, DrinfeldCenter.forget_map_whiskerRight]
  rfl

/-- The underlying morphism of a left trace in the Drinfeld centre is the left trace of the
underlying morphism, for the underlying pairings. -/
theorem map_leftTrace_forget (A A' : DrinfeldCenter C) [ExactPairing A A'] [ExactPairing A' A]
    (g : A ⟶ A) :
    (DrinfeldCenter.forget C).map (leftTrace A A' g) =
      leftTrace ((DrinfeldCenter.forget C).obj A) ((DrinfeldCenter.forget C).obj A')
        ((DrinfeldCenter.forget C).map g) := by
  simp only [leftTrace, Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft]
  rfl

end Forget

section Adjunction

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The unit of the induction, as a morphism into the underlying object of the induction in the
Drinfeld centre. -/
noncomputable def inductionCenterUnit :
    V ⟶ (DrinfeldCenter.forget C).obj (inductionCenter X' V h) :=
  inductionUnit X' V h

/-- A morphism of the Drinfeld centre out of the induction of `V` is determined by its
restriction along the unit. -/
theorem inductionCenter_hom_ext {T : DrinfeldCenter C} {Ψ₁ Ψ₂ : inductionCenter X' V h ⟶ T}
    (hΨ : inductionCenterUnit X' V h ≫ (DrinfeldCenter.forget C).map Ψ₁ =
      inductionCenterUnit X' V h ≫ (DrinfeldCenter.forget C).map Ψ₂) : Ψ₁ = Ψ₂ :=
  (inductionHomEquiv X' h T).injective hΨ

/-- Every morphism of `C` from `V` to the underlying object of an object `T` of the Drinfeld
centre is the restriction along the unit of a morphism of the centre out of the induction of
`V`. -/
theorem exists_inductionCenter_hom {T : DrinfeldCenter C}
    (φ : V ⟶ (DrinfeldCenter.forget C).obj T) :
    ∃ Ψ : inductionCenter X' V h ⟶ T,
      inductionCenterUnit X' V h ≫ (DrinfeldCenter.forget C).map Ψ = φ :=
  ⟨(inductionHomEquiv X' h T).symm φ, (inductionHomEquiv X' h T).apply_symm_apply φ⟩

end Adjunction

section Intertwine

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [ExactPairing V' V] [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' V')]
variable (h : IsSplitSemisimple k X) [RigidCategory C] (w : ι → k)

attribute [local instance] summandPairing forgetPairing

variable [ExactPairing (inductionCenter X' V h) (inductionCenter X' V' h)]
  [ExactPairing (inductionCenter X' V' h) (inductionCenter X' V h)]
  (hε : (DrinfeldCenter.forget C).map (ε_ (inductionCenter X' V h) (inductionCenter X' V' h)) =
    biprodEv (summand X X' V) (summand X X' V') w)
  (hε' : (DrinfeldCenter.forget C).map (ε_ (inductionCenter X' V' h) (inductionCenter X' V h)) =
    biprodEv (summand X X' V') (summand X X' V) w)
  (hw : ∀ l, w l ≠ 0)

include hε hε' hw in
/-- **The adjunction intertwines the double mates.** For two-sided pairings of the inductions
of `V` and `V'` in the centre whose evaluations are the weighted ones, restriction along the
unit takes the double mate of a morphism of the centre out of the induction of `V` to the
double mate of its restriction. -/
theorem inductionCenterUnit_comp_map_twist_forget (T T' : DrinfeldCenter C) [ExactPairing T T']
    [ExactPairing T' T] (Ψ : inductionCenter X' V h ⟶ T) :
    inductionCenterUnit X' V h ≫ (DrinfeldCenter.forget C).map
        (SquaredNorm.twist (inductionCenter X' V h) (inductionCenter X' V' h) T T' Ψ) =
      SquaredNorm.twist V V' ((DrinfeldCenter.forget C).obj T) ((DrinfeldCenter.forget C).obj T')
        (inductionCenterUnit X' V h ≫ (DrinfeldCenter.forget C).map Ψ) := by
  let P₁ : ExactPairing (indObj X X' V) (indObj X X' V') :=
    forgetPairing (inductionCenter X' V h) (inductionCenter X' V' h)
  let P₂ : ExactPairing (indObj X X' V') (indObj X X' V) :=
    forgetPairing (inductionCenter X' V' h) (inductionCenter X' V h)
  have key := twist_inductionUnit X' V V' h w hε hε' hw
  have hc := SquaredNorm.twist_comp V V' (indObj X X' V) (indObj X X' V')
    ((DrinfeldCenter.forget C).obj T) ((DrinfeldCenter.forget C).obj T')
    (inductionUnit X' V h) ((DrinfeldCenter.forget C).map Ψ)
  rw [key] at hc
  rw [map_twist_forget]
  exact hc.symm

end Intertwine

section Multiplicity

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]

/-- The left trace of the identity of `V` in terms of the left traces of the members of a frame:
the coefficients are the traces of the matrices `SquaredNorm.theta'` of the double mate on the
inclusions of a decomposition. -/
theorem leftTrace_id_eq_sum_theta' {V : C} (V' : C) [ExactPairing V V'] [ExactPairing V' V]
    (D : SquaredNorm.Decomp X V) (hX : SquaredNorm.IsFrame k X) :
    leftTrace V V' (𝟙 V) =
      ∑ i, (∑ c, SquaredNorm.theta' (k := k) X' V' D i c c) • leftTrace (X i) (X' i) (𝟙 (X i)) := by
  conv_lhs => rw [← D.total]
  rw [leftTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftTrace_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => SquaredNorm.leftTrace_π_ι X' V' D hX i c c

variable (h : IsSplitSemisimple k X) [RigidCategory C]
variable {A : Type*} [Fintype A] {Y : A → DrinfeldCenter C} (Y' : A → DrinfeldCenter C)
  [∀ a, ExactPairing (Y a) (Y' a)] [∀ a, ExactPairing (Y' a) (Y a)]

attribute [local instance] summandPairing forgetPairing

/-- **The two multiplicities agree.** Let `Y` be a frame of the Drinfeld centre and `X` a frame
of `C`, both with two-sided duals. The trace of the double mate on the projections of the
induction of `X i` to its summands `Y a` equals the trace of the double mate on the inclusions
of the summands `X i` of the underlying object of `Y a`: the adjunction between the induction
and the forgetful functor intertwines the two double mates. -/
theorem sum_theta_eq_sum_theta' (i : ι) [HasBiproduct (summand X X' (X i))]
    [HasBiproduct (summand X X' (X' i))] (w : ι → k)
    [ExactPairing (inductionCenter X' (X i) h) (inductionCenter X' (X' i) h)]
    [ExactPairing (inductionCenter X' (X' i) h) (inductionCenter X' (X i) h)]
    (hε : (DrinfeldCenter.forget C).map
        (ε_ (inductionCenter X' (X i) h) (inductionCenter X' (X' i) h)) =
      biprodEv (summand X X' (X i)) (summand X X' (X' i)) w)
    (hε' : (DrinfeldCenter.forget C).map
        (ε_ (inductionCenter X' (X' i) h) (inductionCenter X' (X i) h)) =
      biprodEv (summand X X' (X' i)) (summand X X' (X i)) w)
    (hw : ∀ l, w l ≠ 0) (hX : SquaredNorm.IsFrame k X) (hY : SquaredNorm.IsFrame k Y) (a : A)
    (D : SquaredNorm.Decomp X ((DrinfeldCenter.forget C).obj (Y a)))
    (E : SquaredNorm.Decomp Y (inductionCenter X' (X i) h)) :
    ∑ s, SquaredNorm.theta (k := k) Y' (inductionCenter X' (X' i) h) E a s s =
      ∑ c, SquaredNorm.theta' (k := k) X' ((DrinfeldCenter.forget C).obj (Y' a)) D i c c := by
  classical
  have hΨ : ∀ c, ∃ Ψ : inductionCenter X' (X i) h ⟶ Y a,
      inductionCenterUnit X' (X i) h ≫ (DrinfeldCenter.forget C).map Ψ = D.ι i c :=
    fun c => exists_inductionCenter_hom X' (X i) h (D.ι i c)
  choose Ψ hΨ using hΨ
  let φ : Fin (E.m a) → (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) := fun s =>
    inductionCenterUnit X' (X i) h ≫ (DrinfeldCenter.forget C).map (E.π a s)
  let P : Fin (E.m a) → Fin (D.m i) → k := fun s c => SquaredNorm.coeff k (φ s ≫ D.π i c)
  let Q : Fin (D.m i) → Fin (E.m a) → k := fun c s => SquaredNorm.coeff k (E.ι a s ≫
    SquaredNorm.twist (inductionCenter X' (X i) h) (inductionCenter X' (X' i) h) (Y a) (Y' a)
      (Ψ c))
  have h1 : ∀ s, E.π a s = ∑ c, P s c • Ψ c := by
    intro s
    apply inductionCenter_hom_ext X' (X i) h
    rw [Functor.map_sum, Preadditive.comp_sum]
    have e : ∀ c, inductionCenterUnit X' (X i) h ≫
        (DrinfeldCenter.forget C).map (P s c • Ψ c) =
        P s c • D.ι i c := by
      intro c
      rw [DrinfeldCenter.forget_map_smul, Linear.comp_smul, hΨ c]
    rw [Finset.sum_congr rfl fun c _ => e c]
    exact D.hom_eq_sum hX (φ s)
  have hl : ∀ s, SquaredNorm.theta (k := k) Y' (inductionCenter X' (X' i) h) E a s s =
      ∑ c, P s c * Q c s := by
    intro s
    have e : SquaredNorm.twist (inductionCenter X' (X i) h) (inductionCenter X' (X' i) h)
        (Y a) (Y' a) (E.π a s) = ∑ c, P s c • SquaredNorm.twist (inductionCenter X' (X i) h)
          (inductionCenter X' (X' i) h) (Y a) (Y' a) (Ψ c) := by
      conv_lhs => rw [h1 s]
      rw [SquaredNorm.twist_sum]
      exact Finset.sum_congr rfl fun c _ => SquaredNorm.twist_smul _ _ _ _ _ _
    unfold SquaredNorm.theta
    rw [e, Preadditive.comp_sum, (hY.split a).coeff_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Linear.comp_smul, (hY.split a).coeff_smul]
  have hr : ∀ c, SquaredNorm.theta' (k := k) X' ((DrinfeldCenter.forget C).obj (Y' a)) D i c c =
      ∑ s, Q c s * P s c := by
    intro c
    have e : SquaredNorm.twist (X i) (X' i) ((DrinfeldCenter.forget C).obj (Y a))
        ((DrinfeldCenter.forget C).obj (Y' a)) (D.ι i c) = ∑ s, Q c s • φ s := by
      rw [← hΨ c, ← inductionCenterUnit_comp_map_twist_forget X' (X i) (X' i) h w hε hε' hw
        (Y a) (Y' a) (Ψ c)]
      conv_lhs => rw [E.hom_eq_sum' hY (SquaredNorm.twist (inductionCenter X' (X i) h)
        (inductionCenter X' (X' i) h) (Y a) (Y' a) (Ψ c))]
      rw [Functor.map_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [DrinfeldCenter.forget_map_smul, Linear.comp_smul]
    unfold SquaredNorm.theta'
    rw [e, Preadditive.sum_comp, (hX.split i).coeff_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Linear.smul_comp, (hX.split i).coeff_smul]
  rw [Finset.sum_congr rfl fun s _ => hl s, Finset.sum_congr rfl fun c _ => hr c,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => mul_comm _ _

end Multiplicity

section Count

attribute [local instance] summandPairing forgetPairing

/-- **Dimension count for the Drinfeld centre, without a pivotal structure.** Let `X` be a
finite split semisimple family of nonzero objects of a rigid linear monoidal category `C` with
finite direct sums and nonzero unit, with two-sided duals `X' i`, left dimensions `dL i` and
nonzero right dimensions `dR i`. Let `Y` be a finite split semisimple family of nonzero objects
of the Drinfeld centre with two-sided duals `Y' a` in the centre, left dimensions `DL a` and
right dimensions `DR a`. Then `∑ₐ DL a * DR a = (∑ᵢ dL i * dR i) ^ 2`. -/
theorem sum_leftTrace_mul_rightTrace_drinfeldCenter
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C] [RigidCategory C]
    [HasFiniteBiproducts C]
    {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
    [∀ i, ExactPairing (X' i) (X i)]
    (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (dL dR : ι → k)
    (hL : ∀ i, leftTrace (X i) (X' i) (𝟙 (X i)) = dL i • 𝟙 (𝟙_ C))
    (hR : ∀ i, rightTrace (X i) (X' i) (𝟙 (X i)) = dR i • 𝟙 (𝟙_ C))
    (hdR : ∀ i, dR i ≠ 0)
    {A : Type*} [Fintype A] (Y Y' : A → DrinfeldCenter C) [∀ a, ExactPairing (Y a) (Y' a)]
    [∀ a, ExactPairing (Y' a) (Y a)]
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (DL DR : A → k)
    (hDL : ∀ a, leftTrace (Y a) (Y' a) (𝟙 (Y a)) = DL a • 𝟙 (𝟙_ (DrinfeldCenter C)))
    (hDR : ∀ a, rightTrace (Y a) (Y' a) (𝟙 (Y a)) = DR a • 𝟙 (𝟙_ (DrinfeldCenter C))) :
    ∑ a, DL a * DR a = (∑ i, dL i * dR i) ^ 2 := by
  classical
  have hXf : SquaredNorm.IsFrame k X :=
    ⟨fun i => ⟨h0 i, h.scalar i⟩, fun i j hij f => h.orth.eq_zero hij f⟩
  have hYf : SquaredNorm.IsFrame k Y :=
    ⟨fun a => ⟨hY0 a, hY.scalar a⟩, fun a b hab f => hY.orth.eq_zero hab f⟩
  have hD : ∀ a, Nonempty (SquaredNorm.Decomp X ((DrinfeldCenter.forget C).obj (Y a))) :=
    fun a => (h.decomp _).elim fun D => SquaredNorm.Decomp.nonempty_of_decomposition D
  have hE : ∀ i, Nonempty (SquaredNorm.Decomp Y (inductionCenter X' (X i) h)) :=
    fun i => (hY.decomp _).elim fun E => SquaredNorm.Decomp.nonempty_of_decomposition E
  have D : ∀ a, SquaredNorm.Decomp X ((DrinfeldCenter.forget C).obj (Y a)) :=
    fun a => (hD a).some
  have E : ∀ i, SquaredNorm.Decomp Y (inductionCenter X' (X i) h) := fun i => (hE i).some
  have hinj : ∀ {a b : k}, a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) → a = b := by
    intro a b hab
    by_contra hne
    have hz : (a - b) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, hab, sub_self]
    apply h1
    rw [← one_smul k (𝟙 (𝟙_ C)), ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_smul, hz,
      smul_zero]
  let P₁ : ∀ i, ExactPairing (inductionCenter X' (X i) h) (inductionCenter X' (X' i) h) :=
    fun i => inductionPairing X' (X i) (X' i) h dR hR hdR
  let P₂ : ∀ i, ExactPairing (inductionCenter X' (X' i) h) (inductionCenter X' (X i) h) :=
    fun i => inductionPairing X' (X' i) (X i) h dR hR hdR
  let N : A → ι → k := fun a i =>
    ∑ c, SquaredNorm.theta' (k := k) X' ((DrinfeldCenter.forget C).obj (Y' a)) (D a) i c c
  have hA : ∀ a, DL a = ∑ i, N a i * dL i := by
    intro a
    apply hinj
    have e1 := leftTrace_id_eq_sum_theta' X' ((DrinfeldCenter.forget C).obj (Y' a)) (D a) hXf
    have e2 := congrArg (fun f => (DrinfeldCenter.forget C).map f) (hDL a)
    simp only [map_leftTrace_forget, DrinfeldCenter.forget_map_smul,
      CategoryTheory.Functor.map_id] at e2
    rw [e1] at e2
    rw [Finset.sum_smul]
    refine e2.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hL i, smul_smul]
  have hB : ∀ i, dR i * ∑ l, dL l * dR l = ∑ a, N a i * DR a := by
    intro i
    apply hinj
    have e1 := SquaredNorm.rightTrace_id_eq_sum Y' (inductionCenter X' (X' i) h) (E i) hYf
    have e2 := congrArg (fun f => (DrinfeldCenter.forget C).map f) e1
    have e3 : (DrinfeldCenter.forget C).map (rightTrace (inductionCenter X' (X i) h)
        (inductionCenter X' (X' i) h) (𝟙 _)) = (dR i * ∑ l, dL l * dR l) • 𝟙 (𝟙_ C) := by
      rw [map_rightTrace_forget, CategoryTheory.Functor.map_id]
      let Q₁ : ExactPairing (indObj X X' (X i)) (indObj X X' (X' i)) :=
        forgetPairing (inductionCenter X' (X i) h) (inductionCenter X' (X' i) h)
      let Q₂ : ExactPairing (indObj X X' (X' i)) (indObj X X' (X i)) :=
        forgetPairing (inductionCenter X' (X' i) h) (inductionCenter X' (X i) h)
      exact rightTrace_id_indObj X' (X i) (X' i) (fun l => (dR l)⁻¹) rfl rfl
        (fun l => inv_ne_zero (hdR l)) dL dR (dR i) hL hR (hR i)
    rw [e3] at e2
    refine e2.trans ?_
    rw [Functor.map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e4 : SquaredNorm.tau (k := k) Y' (inductionCenter X' (X' i) h) (E i) a = N a i :=
      sum_theta_eq_sum_theta' X' h Y' i (fun l => (dR l)⁻¹) rfl rfl
        (fun l => inv_ne_zero (hdR l)) hXf hYf a (D a) (E i)
    rw [e4, hDR a, DrinfeldCenter.forget_map_smul, DrinfeldCenter.forget_map_smul, smul_smul]
    rfl
  calc ∑ a, DL a * DR a = ∑ a, ∑ i, dL i * (N a i * DR a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hA a, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, dL i * ∑ a, N a i * DR a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, (dL i * dR i) * ∑ l, dL l * dR l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hB i, mul_assoc]
    _ = (∑ i, dL i * dR i) ^ 2 := by
        rw [← Finset.sum_mul, sq]

end Count

end CenterInduction
