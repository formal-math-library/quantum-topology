import Canon.DefectTQFT.RTDefect.Multimodule
import Canon.Lemmas.FurtherTheory.RTDefect.GradedRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule

/-!
# Tests for cyclic multimodules

* Tensor product: a cyclic multimodule over `(A₁, ε₁), …, (Aₙ, εₙ)` is a module over
  `A₁^ε₁ ⊗ ⋯ ⊗ Aₙ^εₙ`, and if no rotation leaves the list as it is, every such module is a cyclic
  multimodule in exactly one way.
* Small lists: over the empty list the objects with trivial twist, over `(A, +)` the algebra `A`
  itself among others, over `(A, +), (D, -)` the `A`-`D`-bimodules.
* Rotated lists: a cyclic multimodule over a list is one over the list that starts one place later.
* Symmetric lists: two copies of `A` act on `A ⊗ A`, and exchanging the factors is an equivariance;
  on the unit object they do not act by two different characters; three copies act on
  `A ⊗ (A ⊗ A)`, and bringing the last factor to the front is an equivariance;
  an object is a cyclic multimodule over `n` copies of the unit algebra exactly when its twist has
  an `n`-th root, and there are as many equivariances as roots.
-/

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect.CyclicMultimodule

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect

section Cube

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The action on the second factor of a tensor product, past the first one by the braiding. -/
def behind {Z M : C} (P : C) (b : Z ⊗ M ⟶ M) : Z ⊗ (P ⊗ M) ⟶ P ⊗ M :=
  (α_ Z P M).inv ≫ (β_ Z P).hom ▷ M ≫ (α_ P Z M).hom ≫ P ◁ b

/-- The second factor comes to the front and is turned by `θ`. -/
private def toFront (θ : ∀ X : C, X ⟶ X) (P Q : C) : P ⊗ Q ⟶ Q ⊗ P :=
  (β_ P Q).hom ≫ θ Q ▷ P

private theorem behind_toFront {Z M : C} (θ : ∀ X : C, X ⟶ X) (Q : C) (c : Z ⊗ M ⟶ M) :
    ((α_ Z M Q).inv ≫ c ▷ Q) ≫ toFront θ M Q = Z ◁ toFront θ M Q ≫ behind Q c := by
  simp only [toFront, behind]
  calc _ = 𝟙 _ ⊗≫ (c ▷ Q ≫ (β_ M Q).hom) ≫ θ Q ▷ M := by monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (β_ M Q).hom ⊗≫ (β_ Z Q).hom ▷ M ⊗≫ (Q ◁ c ≫ θ Q ▷ M) := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (β_ M Q).hom ⊗≫ ((β_ Z Q).hom ≫ θ Q ▷ Z) ▷ M ⊗≫ Q ◁ c := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_naturality_right]
      monoidal

/-- Actions on the two factors commute up to the braiding. -/
private theorem braidCommute_behind {X Z P Q : C} (c : X ⊗ P ⟶ P) (d : Z ⊗ Q ⟶ Q) :
    BraidCommute ((α_ X P Q).inv ≫ c ▷ Q) (behind P d) := by
  simp only [BraidCommute, behind]
  calc _ = 𝟙 _ ⊗≫ (Z ◁ c ≫ (β_ Z P).hom) ▷ Q ⊗≫ P ◁ d := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ Z X).hom ▷ P ▷ Q ⊗≫ X ◁ (β_ Z P).hom ▷ Q ⊗≫ (c ▷ (Z ⊗ Q) ≫ P ◁ d) := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An isomorphism carries commuting actions to commuting ones. -/
private theorem braidCommute_of_comp {X Z M N : C} {a : X ⊗ M ⟶ M} {b : Z ⊗ M ⟶ M}
    {a' : X ⊗ N ⟶ N} {b' : Z ⊗ N ⟶ N} (f : M ≅ N) (ha : a ≫ f.hom = X ◁ f.hom ≫ a')
    (hb : b ≫ f.hom = Z ◁ f.hom ≫ b') (h : BraidCommute a b) : BraidCommute a' b' := by
  rw [BraidCommute] at h ⊢
  rw [← cancel_epi (Z ◁ X ◁ f.hom), ← MonoidalCategory.whiskerLeft_comp_assoc, ← ha,
    MonoidalCategory.whiskerLeft_comp_assoc, ← hb, reassoc_of% h, ha,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hb, MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

omit [BraidedCategory C] in
/-- An isomorphism carries actions to actions. -/
private theorem isAction_of_comp {A : Mon C} {M N : C} {a : A.X ⊗ M ⟶ M} {a' : A.X ⊗ N ⟶ N}
    (f : M ≅ N) (ha : a ≫ f.hom = A.X ◁ f.hom ≫ a') (h : IsAction A a) : IsAction A a' := by
  constructor
  · rw [← cancel_epi (_ ◁ f.hom), whisker_exchange_assoc, ← ha, reassoc_of% h.1,
      leftUnitor_naturality]
  · rw [← cancel_epi (_ ◁ f.hom), whisker_exchange_assoc, ← ha, reassoc_of% h.2, ha,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ha, MonoidalCategory.whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc]

variable {θ : ∀ X : C, X ⟶ X}
  (hθ : ∀ X Y, θ (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y))

include hθ

private theorem toFront_toFront (P Q : C) : toFront θ P Q ≫ toFront θ Q P = θ (P ⊗ Q) := by
  rw [toFront, toFront, hθ, MonoidalCategory.tensorHom_def', Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc]

/-- Bringing two factors to the front one after the other is bringing their product there. -/
private theorem toFront_tensor (P Q S : C) :
    (α_ P Q S).inv ≫ toFront θ (P ⊗ Q) S ≫ (α_ S P Q).inv ≫ toFront θ (S ⊗ P) Q =
      toFront θ P (Q ⊗ S) ≫ (α_ Q S P).hom := by
  have hr : toFront θ P (Q ⊗ S) = P ◁ (β_ Q S).hom ≫ (β_ P (S ⊗ Q)).hom ≫
      (θ S ▷ Q ≫ (β_ S Q).hom ≫ θ Q ▷ S) ▷ P := by
    rw [toFront, hθ, MonoidalCategory.tensorHom_def', comp_whiskerRight,
      ← BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc]
  rw [hr]
  simp only [toFront]
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ (β_ P S).hom ▷ Q ⊗≫
        (θ S ▷ (P ⊗ Q) ≫ S ◁ (β_ P Q).hom) ⊗≫ (β_ S Q).hom ▷ P ⊗≫ θ Q ▷ (S ⊗ P) := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- Three copies return after three turns, turned once as a whole. -/
private theorem toFront_cube (Y : C) {r : Y ⊗ (Y ⊗ Y) ⟶ Y ⊗ (Y ⊗ Y)}
    (hr : r = (α_ Y Y Y).inv ≫ toFront θ (Y ⊗ Y) Y) : r ≫ r ≫ r = θ (Y ⊗ (Y ⊗ Y)) := by
  have h := toFront_tensor hθ Y Y Y
  subst hr
  simp only [Category.assoc]
  rw [reassoc_of% h, Iso.hom_inv_id_assoc, toFront_toFront hθ]

end Cube

section Rotation

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k}

/-- The last of three copies comes to the front and is turned once. -/
private def rotate (Y : B.Obj) : Y ⊗ (Y ⊗ Y) ≅ Y ⊗ (Y ⊗ Y) :=
  (α_ Y Y Y).symm ≪≫ β_ (Y ⊗ Y) Y ≪≫ whiskerRightIso (B.twist.app Y) (Y ⊗ Y)

private theorem rotate_hom (Y : B.Obj) :
    (rotate Y).hom = (α_ Y Y Y).inv ≫ toFront (fun X => B.twist.hom.app X) (Y ⊗ Y) Y :=
  rfl

private theorem rotate_cube (Y : B.Obj) :
    (rotate Y).hom ≫ (rotate Y).hom ≫ (rotate Y).hom = B.twist.hom.app (Y ⊗ (Y ⊗ Y)) :=
  toFront_cube B.isRibbon.1 Y (rotate_hom Y)

variable (Y : B.Obj) [MonObj Y]

private theorem regularFst_rotate : regularFst Y (Y ⊗ Y) ≫ (rotate Y).hom =
    Y ◁ (rotate Y).hom ≫ behind Y (regularFst Y Y) := by
  have h : regularFst Y (Y ⊗ Y) ≫ (α_ Y Y Y).inv =
      Y ◁ (α_ Y Y Y).inv ≫ (α_ Y (Y ⊗ Y) Y).inv ≫ regularFst Y Y ▷ Y := by
    simp only [regularFst]
    monoidal
  rw [rotate_hom, reassoc_of% h, ← Category.assoc (α_ Y (Y ⊗ Y) Y).inv, behind_toFront,
    MonoidalCategory.whiskerLeft_comp_assoc]

private theorem behind_regularFst_rotate : behind Y (regularFst Y Y) ≫ (rotate Y).hom =
    Y ◁ (rotate Y).hom ≫ behind Y (regularSnd Y Y) := by
  have h : behind Y (regularFst Y Y) ≫ (α_ Y Y Y).inv =
      Y ◁ (α_ Y Y Y).inv ≫ (α_ Y (Y ⊗ Y) Y).inv ≫ regularSnd Y Y ▷ Y := by
    simp only [regularFst, regularSnd, behind]
    monoidal
  rw [rotate_hom, reassoc_of% h, ← Category.assoc (α_ Y (Y ⊗ Y) Y).inv, behind_toFront,
    MonoidalCategory.whiskerLeft_comp_assoc]

private theorem behind_regularSnd_rotate : behind Y (regularSnd Y Y) ≫ (rotate Y).hom =
    Y ◁ (rotate Y).hom ≫ turnedAction B (regularFst Y (Y ⊗ Y)) := by
  rw [← cancel_epi (Y ◁ (rotate Y).hom), ← reassoc_of% (behind_regularFst_rotate Y),
    ← cancel_epi (Y ◁ (rotate Y).hom), ← reassoc_of% (regularFst_rotate Y), rotate_cube,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, rotate_cube]
  exact comp_twist _

end Rotation

section General

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t}
  {alg : L → Mon B.Obj}

/-- A cyclic multimodule is a module over the tensor product of the signed algebras, in the order of
the list. -/
theorem existsUnique_tensor_module {n : ℕ} {list : Fin n → L × ℤˣ}
    (M : CyclicMultimodule B alg list) :
    ∃! m : ModObj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X M.obj,
      ∀ i, (factorHom (fun i => signedAlgebra B alg (list i)) i).hom ▷ M.obj ≫ m.smul =
        (M.act i rfl).smul := by
  refine ⟨M.toMod.mod, factorHom_jointAction _ M.isAction M.act_comm, fun m hm => ?_⟩
  refine ModObj.ext _ _ ?_
  exact (IsAction.eq_jointAction _ ⟨m.one_smul, m.mul_smul⟩).trans
    (congrArg (jointAction fun i => signedAlgebra B alg (list i)) (funext hm))

/-- If only the full turn leaves the list as it is, a module over the tensor product is a cyclic
multimodule in exactly one way. -/
theorem existsUnique_of_tensor_module {n : ℕ} (hn : n ≠ 0) {list : Fin n → L × ℤˣ}
    (hl : ∀ p, 0 < p → p < n → ∃ i, list ((finRotate n ^ p) i) ≠ list i) (X : B.Obj)
    (m : ModObj (tensorAlgebra fun i => signedAlgebra B alg (list i)).X X) :
    ∃! M : CyclicMultimodule B alg list, M.obj = X ∧ ∀ i, HEq (M.act i rfl).smul
      ((factorHom (fun i => signedAlgebra B alg (list i)) i).hom ▷ X ≫ m.smul) := by
  obtain ⟨M, hM⟩ := (bijective_toMod hn hl).2 (@CategoryTheory.Mod.mk _ _ _ _ _ _ _ _ X m)
  have key : ∀ N : CyclicMultimodule B alg list,
      N.toMod = @CategoryTheory.Mod.mk _ _ _ _ _ _ _ _ X m → N.obj = X ∧
      ∀ i, HEq (N.act i rfl).smul
        ((factorHom (fun i => signedAlgebra B alg (list i)) i).hom ▷ X ≫ m.smul) := by
    rintro N h
    obtain ⟨ho, hm⟩ := CategoryTheory.Mod.mk.inj h
    refine ⟨ho, fun i => ?_⟩
    subst ho
    rw [← eq_of_heq hm]
    exact heq_of_eq (factorHom_jointAction _ N.isAction N.act_comm i).symm
  refine ⟨M, key M hM, fun N hN => eq_of_smul hn hl (hN.1.trans (key M hM).1.symm) fun i =>
    (hN.2 i).trans ((key M hM).2 i).symm⟩

/-- Over the empty list an object is a cyclic multimodule exactly when its twist is trivial, and then
in one way. -/
theorem existsUnique_empty_iff (list : Fin 0 → L × ℤˣ) (X : B.Obj) :
    (∃! M : CyclicMultimodule B alg list, M.obj = X) ↔ B.twist.hom.app X = 𝟙 X := by
  refine ⟨?_, fun h => ⟨
    { obj := X
      act := fun i => i.elim0
      act_comm := fun i => i.elim0
      rotation := fun _ _ _ => Iso.refl X
      rotation_zero := fun _ _ => rfl
      rotation_add := fun _ _ _ _ _ _ _ _ => (Iso.refl_trans _).symm
      rotation_full := fun _ _ => Iso.ext h.symm
      rotation_act := fun _ _ _ i => i.elim0 }, rfl, ?_⟩⟩
  · rintro ⟨M, rfl, -⟩
    have h := (M.rotation_full le_rfl fun i => i.elim0).symm.trans (M.rotation_zero _ _)
    exact congrArg Iso.hom h
  · rintro M rfl
    refine ext' rfl (heq_of_eq (funext fun i => i.elim0)) (heq_of_eq ?_)
    funext p hp h
    obtain rfl := Nat.le_zero.1 hp
    exact M.rotation_zero _ _

/-- Over `A` and the opposite of `D` the cyclic multimodules are the `A`-`D`-bimodules. -/
theorem exists_equiv_bimod (a d : L) :
    ∃ e : CyclicMultimodule B alg ![(a, 1), (d, -1)] ≃ Bimod (alg a) (alg d),
      ∀ M, (e M).X = M.obj ∧ HEq (e M).actLeft (M.act 0 rfl).smul ∧
        HEq ((β_ _ _).hom ≫ (e M).actRight) (M.act 1 rfl).smul :=
  ⟨Equiv.ofBijective toBimod bijective_toBimod, fun M =>
    ⟨rfl, HEq.rfl, heq_of_eq (braiding_secondAction M)⟩⟩

/-- The list may be numbered from its second place: the object stays, and the action of the first
place is taken around it. -/
theorem exists_shift {n : ℕ} {list : Fin n → L × ℤˣ} (M : CyclicMultimodule B alg list) :
    ∃ N : CyclicMultimodule B alg fun i => list (finRotate n i), N.obj = M.obj ∧ ∀ i,
      HEq (N.act i rfl).smul ((turnedAction B)^[(i + 1) / n] (M.act (finRotate n i) rfl).smul) :=
  ⟨M.shift, rfl, fun _ => HEq.rfl⟩

/-- Every algebra is a cyclic multimodule over itself, with its product as the action. -/
theorem exists_regular (a : L) : ∃ M : CyclicMultimodule B alg ![(a, 1)], M.obj = (alg a).X ∧
    HEq (M.act 0 rfl).smul μ[(alg a).X] :=
  ⟨regular a, rfl, HEq.rfl⟩

/-- Two copies of an algebra `A` act on `A ⊗ A`, the second past the first factor, and the exchange
of the factors, the first one turned once, carries each action to the other. -/
theorem exists_square (a : L) :
    ∃ M : CyclicMultimodule B alg fun _ : Fin 2 => (a, 1), M.obj = (alg a).X ⊗ (alg a).X ∧
      HEq (M.act 0 rfl).smul (regularFst (alg a).X (alg a).X) ∧
      HEq (M.act 1 rfl).smul (regularSnd (alg a).X (alg a).X) ∧
      HEq (M.rotation 1 one_le_two fun _ => rfl).hom
        ((β_ (alg a).X (alg a).X).hom ≫ B.twist.hom.app (alg a).X ▷ (alg a).X) :=
  ⟨square a, rfl, HEq.rfl, HEq.rfl, heq_of_eq (Category.id_comp _)⟩

/-- Three copies of an algebra `A` act on `A ⊗ (A ⊗ A)`, each past the factors before its own, and
the rotation by one place brings the last factor to the front and turns it once. -/
theorem exists_cube (a : L) :
    ∃ M : CyclicMultimodule B alg fun _ : Fin 3 => (a, 1),
      M.obj = (alg a).X ⊗ ((alg a).X ⊗ (alg a).X) ∧
      HEq (M.act 0 rfl).smul (regularFst (alg a).X ((alg a).X ⊗ (alg a).X)) ∧
      HEq (M.act 1 rfl).smul (behind (alg a).X (regularFst (alg a).X (alg a).X)) ∧
      HEq (M.act 2 rfl).smul (behind (alg a).X (regularSnd (alg a).X (alg a).X)) ∧
      HEq (M.rotation 1 (by decide) fun _ => rfl).hom ((α_ (alg a).X (alg a).X (alg a).X).inv ≫
        (β_ ((alg a).X ⊗ (alg a).X) (alg a).X).hom ≫
          B.twist.hom.app (alg a).X ▷ ((alg a).X ⊗ (alg a).X)) := by
  let Y := (alg a).X
  have h₀ : IsAction (alg a) (regularFst Y (Y ⊗ Y)) := ⟨regularFst_one _ _, regularFst_mul _ _⟩
  have h₁ := isAction_of_comp (rotate Y) (regularFst_rotate Y) h₀
  have h₂ := isAction_of_comp (rotate Y) (behind_regularFst_rotate Y) h₁
  let act : Fin 3 → ModObj (signedAlgebra B alg (a, 1)).X (Y ⊗ (Y ⊗ Y)) := fun i => match i with
    | 0 => ⟨regularFst Y (Y ⊗ Y), h₀.1, h₀.2⟩
    | 1 => ⟨behind Y (regularFst Y Y), h₁.1, h₁.2⟩
    | 2 => ⟨behind Y (regularSnd Y Y), h₂.1, h₂.2⟩
  have c₀₁ : BraidCommute (regularFst Y (Y ⊗ Y)) (behind Y (regularFst Y Y)) :=
    braidCommute_behind _ _
  have c₀₂ : BraidCommute (regularFst Y (Y ⊗ Y)) (behind Y (regularSnd Y Y)) :=
    braidCommute_behind _ _
  have c₁₂ := braidCommute_of_comp (rotate Y) (regularFst_rotate Y) (behind_regularFst_rotate Y) c₀₁
  refine ⟨ofRepeated (a, 1) act (rotate Y) (fun i j hij => match i, j, hij with
      | 0, 1, _ => c₀₁
      | 0, 2, _ => c₀₂
      | 1, 2, _ => c₁₂
      | 0, 0, h => absurd h (lt_irrefl _)
      | 1, 0, h => absurd h (by decide)
      | 1, 1, h => absurd h (lt_irrefl _)
      | 2, 0, h => absurd h (by decide)
      | 2, 1, h => absurd h (by decide)
      | 2, 2, h => absurd h (lt_irrefl _)) (fun i => match i with
      | 0 => regularFst_rotate Y
      | 1 => behind_regularFst_rotate Y
      | 2 => behind_regularSnd_rotate Y) ?_, rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_⟩
  · refine Iso.ext ?_
    change ((𝟙 _ ≫ (rotate Y).hom) ≫ (rotate Y).hom) ≫ (rotate Y).hom = _
    rw [Category.id_comp, Category.assoc]
    exact rotate_cube Y
  · exact heq_of_eq (Category.id_comp _)

/-- Failing example: two copies of an algebra do not act on the unit object by two different
characters, since a rotation carries the action of the first place to that of the second. -/
theorem character_eq {a : L} {χ ψ : (alg a).X ⟶ 𝟙_ B.Obj}
    (M : CyclicMultimodule B alg fun _ : Fin 2 => (a, 1)) (hM : M.obj = 𝟙_ B.Obj)
    (h₀ : HEq (M.act 0 rfl).smul (χ ▷ 𝟙_ B.Obj ≫ (λ_ (𝟙_ B.Obj)).hom))
    (h₁ : HEq (M.act 1 rfl).smul (ψ ▷ 𝟙_ B.Obj ≫ (λ_ (𝟙_ B.Obj)).hom)) : χ = ψ := by
  have key : ∀ {A : B.Obj} (χ ψ : A ⟶ 𝟙_ B.Obj) (e : 𝟙_ B.Obj ≅ 𝟙_ B.Obj),
      (χ ▷ 𝟙_ B.Obj ≫ (λ_ (𝟙_ B.Obj)).hom) ≫ e.hom =
        A ◁ e.hom ≫ ψ ▷ 𝟙_ B.Obj ≫ (λ_ (𝟙_ B.Obj)).hom → χ = ψ := fun χ ψ e h => by
    refine (whiskerRight_iff χ ψ).1 ((cancel_mono (λ_ (𝟙_ B.Obj)).hom).1 ((cancel_mono e.hom).1
      (h.trans ?_)))
    rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]
  obtain ⟨X, act, _, r, _, _, _, hr⟩ := M
  subst hM
  have h : (act 0 rfl).smul ≫ (r 1 one_le_two fun _ => rfl).hom =
      _ ◁ (r 1 one_le_two fun _ => rfl).hom ≫ (act 1 rfl).smul := hr 1 one_le_two (fun _ => rfl) 0
  rw [eq_of_heq h₀, eq_of_heq h₁] at h
  exact key χ ψ _ h

/-- An object is a cyclic multimodule over `n` copies of the unit algebra exactly when its twist is
an `n`-th power. -/
theorem exists_unit_iff (n : ℕ) (X : B.Obj) :
    (∃ M : CyclicMultimodule B (fun _ : Unit => 𝟙_ (Mon B.Obj)) fun _ : Fin n => ((), 1),
      M.obj = X) ↔ ∃ r : Aut X, r ^ n = B.twist.app X := by
  have hp : ∀ (X : B.Obj) (r : Aut X) (p : ℕ), r ^ p = isoPow r p := fun X r p => by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ', ih]; rfl
  constructor
  · rintro ⟨M, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, (M.rotation_zero _ fun _ => rfl).symm.trans (M.rotation_full le_rfl _)⟩
    · exact ⟨M.rotation 1 hn fun _ => rfl, (hp _ _ n).trans
        ((M.rotation_pow hn n le_rfl).symm.trans (M.rotation_full le_rfl _))⟩
  · rintro ⟨r, hr⟩
    exact ⟨ofRoot r ((hp X r n).symm.trans hr), rfl⟩

end General

/-- In the lines graded by `ℤ/3` over the field with seven elements the line of degree one has the
twist `2 = 3 ^ 2`, so it is a cyclic multimodule over two copies of the unit algebra. -/
theorem exists_line_two :
    ∃ M : CyclicMultimodule lineRibbon (fun _ : Unit => 𝟙_ (Mon lineRibbon.Obj))
      fun _ : Fin 2 => ((), 1), M.obj = ⟨1⟩ := by
  refine (exists_unit_iff 2 _).2 ⟨(Pointed.autOfUnits (b := Pointed.bicharThree) fun _ =>
    Units.mkOfMulEqOne 3 5 (by decide)).app ⟨1⟩, Iso.ext (Pointed.hom_ext ?_)⟩
  decide

/-- As `2` is no cube in this field, it is none over three copies. -/
theorem not_exists_line_three :
    ¬ ∃ M : CyclicMultimodule lineRibbon (fun _ : Unit => 𝟙_ (Mon lineRibbon.Obj))
      fun _ : Fin 3 => ((), 1), M.obj = ⟨1⟩ := by
  rw [exists_unit_iff]
  rintro ⟨r, hr⟩
  have h : Pointed.scalar (r.hom ≫ r.hom ≫ r.hom) = 2 := by
    refine (congrArg Pointed.scalar ?_).trans (show Pointed.scalar
      (lineRibbon.twist.hom.app (⟨1⟩ : Pointed Pointed.bicharThree)) = 2 by decide)
    exact (congrArg (r.hom ≫ r.hom ≫ ·) (Category.comp_id r.hom)).symm.trans (congrArg Iso.hom hr)
  simp only [Pointed.scalar_comp] at h
  generalize Pointed.scalar r.hom = x at h
  revert x
  decide

end FurtherTheory.RTDefect.CyclicMultimodule

end
