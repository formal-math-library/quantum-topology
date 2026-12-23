import Canon.Bridge.Proofs.SpinModular.LineTensor

/-!
# Closed words with one colour shifted by an invertible object

Tensoring the colours of some labels of a closed word with an object `J`, whose self-braiding and
whose double braidings with all the colours are scalars, multiplies the trace of the word by
these scalars over the crossings and by a power of the dimension of `J`.

## Main definitions

* `Canon.SpinModular.markColour`: `J` at the marked labels and the unit at the others.
* `Canon.SpinModular.markCount`, `Canon.SpinModular.markExponent`: the marked places of a line
  and the exponent sum of the crossings of two marked strands of a word.

## Main results

* `Canon.SpinModular.act_markIso`
* `Canon.SpinModular.closedTrace_mark_tensor`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

open SlicedTangle (swapAt)
open BraidLine (cross act top closedTrace)
open StateSum

universe w v u w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w'} (p : α → Bool)

/-- The object `J` or the unit. -/
def markObj (J : C) : Bool → C
  | true => J
  | false => 𝟙_ C

/-- The colour `J` at the marked labels and the unit at the others. -/
def markColour (J : C) (a : α) : C := markObj J (p a)

/-- The powers of an object, bracketed to the right. -/
def markPow (J : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => J ⊗ markPow J n

/-- The number of a mark. -/
def markSucc (n : ℕ) : Bool → ℕ
  | true => n + 1
  | false => n

/-- The number of marked places of a line. -/
def markCount : List α → ℕ
  | [] => 0
  | a :: L => markSucc (markCount L) (p a)

/-- A mark joins the power. -/
def markStep (J : C) (n : ℕ) : ∀ b : Bool, markObj J b ⊗ markPow J n ≅ markPow J (markSucc n b)
  | true => Iso.refl _
  | false => λ_ _

/-- A marked line is a power. -/
def markIso (J : C) : ∀ L : List α, tensorList (markColour p J) L ≅ markPow J (markCount p L)
  | [] => Iso.refl _
  | a :: L => whiskerLeftIso (markColour p J a) (markIso J L) ≪≫ markStep J (markCount p L) (p a)

/-- The sign of a crossing when both of its strands are marked. -/
def markSign (x y o : Bool) : ℤ :=
  if x && y then (if o then 1 else -1) else 0

/-- The sign of the crossing at a place of a line when both strands are marked. -/
def markLetter : List α → ℕ → Bool → ℤ
  | _ :: L, i + 1, o => markLetter L i o
  | a :: b :: _, 0, o => markSign (p a) (p b) o
  | [], _, _ => 0
  | [_], 0, _ => 0

/-- The exponent sum of the crossings of two marked strands. -/
def markExponent : List α → List (ℕ × Bool) → ℤ
  | _, [] => 0
  | L, x :: v => markLetter p L x.1 x.2 + markExponent (swapAt L x.1) v

theorem markCount_swapAt : ∀ (L : List α) (i : ℕ), markCount p (swapAt L i) = markCount p L
  | [], i => by cases i <;> rfl
  | [_], 0 => rfl
  | a :: b :: L, 0 => by
    show markSucc (markSucc (markCount p L) (p a)) (p b) =
      markSucc (markSucc (markCount p L) (p b)) (p a)
    cases p a <;> cases p b <;> rfl
  | a :: L, i + 1 => congrArg (markSucc · (p a)) (markCount_swapAt L i)

theorem markCount_top : ∀ (L : List α) (v : List (ℕ × Bool)),
    markCount p (top L v) = markCount p L
  | _, [] => rfl
  | L, x :: v => (markCount_top (swapAt L x.1) v).trans (markCount_swapAt p L x.1)

/-- Equal lines are read as equal powers. -/
theorem eqToHom_markIso (J : C) {L L' : List α} (e : L = L') :
    eqToHom (congrArg (tensorList (markColour p J)) e) ≫ (markIso p J L').hom ≫
      eqToHom (congrArg (fun l => markPow J (markCount p l)) e.symm) = (markIso p J L).hom := by
  subst e; simp

variable [BraidedCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {J : C} {c : k} (hc0 : c ≠ 0)
  (hc : (β_ J J).hom = c • 𝟙 (J ⊗ J))

include hc0 hc

/-- The crossing of two marks. -/
theorem markStep_crossing (R : C) (n : ℕ) (φ : R ⟶ markPow J n) (x y o : Bool)
    (h : markSucc (markSucc n x) y = markSucc (markSucc n y) x) :
    ((α_ (markObj J x) (markObj J y) R).inv ≫
        overUnder (markObj J x) (markObj J y) o ▷ R ≫
        (α_ (markObj J y) (markObj J x) R).hom) ≫
      (markObj J y ◁ (markObj J x ◁ φ ≫ (markStep J n x).hom) ≫
        (markStep J (markSucc n x) y).hom) ≫ eqToHom (congrArg (markPow J) h) =
    c ^ markSign x y o •
      (markObj J x ◁ (markObj J y ◁ φ ≫ (markStep J n y).hom) ≫
        (markStep J (markSucc n y) x).hom) := by
  have hinv : (β_ J J).inv = c⁻¹ • 𝟙 (J ⊗ J) := by
    rw [← cancel_mono (β_ J J).hom, Iso.inv_hom_id, hc, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  cases x <;> cases y <;> cases o <;>
    simp [markObj, markStep, markSign, markSucc, markPow, overUnder, hc, hinv,
      braiding_tensorUnit_left, braiding_tensorUnit_right,
      braiding_inv_tensorUnit_left, braiding_inv_tensorUnit_right,
      MonoidalLinear.smul_whiskerRight] <;> (try erw [one_smul]) <;> monoidal

/-- A crossing on a marked line. -/
theorem cross_markIso : ∀ (L : List α) (i : ℕ) (o : Bool),
    cross (markColour p J) L i o ≫ (markIso p J (swapAt L i)).hom ≫
        eqToHom (congrArg (markPow J) (markCount_swapAt p L i)) =
      c ^ markLetter p L i o • (markIso p J L).hom
  | [], i, o => by
    cases i <;>
    · rw [markLetter, zpow_zero, one_smul]
      exact (Category.id_comp _).trans (Category.comp_id _)
  | [a], 0, o => by
    rw [markLetter, zpow_zero, one_smul]
    exact (Category.id_comp _).trans (Category.comp_id _)
  | a :: b :: L, 0, o =>
    markStep_crossing hc0 hc (tensorList (markColour p J) L) (markCount p L) (markIso p J L).hom
      (p a) (p b) o (markCount_swapAt p (a :: b :: L) 0)
  | a :: L, i + 1, o => by
    have key : ∀ {X : C} {n n' : ℕ} (b : Bool) (e : n = n') (φ : X ⟶ markPow J n)
        (e' : markPow J (markSucc n b) = markPow J (markSucc n' b)),
        (markObj J b ◁ φ ≫ (markStep J n b).hom) ≫ eqToHom e' =
          markObj J b ◁ (φ ≫ eqToHom (congrArg (markPow J) e)) ≫ (markStep J n' b).hom := by
      intro X n n' b e φ e'
      subst e; simp
    show markObj J (p a) ◁ cross (markColour p J) L i o ≫
        ((markObj J (p a) ◁ (markIso p J (swapAt L i)).hom ≫
          (markStep J (markCount p (swapAt L i)) (p a)).hom) ≫ eqToHom _) =
      c ^ markLetter p L i o •
        (markObj J (p a) ◁ (markIso p J L).hom ≫ (markStep J (markCount p L) (p a)).hom)
    refine (congrArg (_ ≫ ·) (key (p a) (markCount_swapAt p L i) _ _)).trans ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      cross_markIso L i o, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- **A word on a marked line is a scalar.** -/
theorem act_markIso : ∀ (L : List α) (v : List (ℕ × Bool)),
    act (markColour p J) L v ≫ (markIso p J (top L v)).hom ≫
        eqToHom (congrArg (markPow J) (markCount_top p L v)) =
      c ^ markExponent p L v • (markIso p J L).hom
  | L, [] => by
    rw [markExponent, zpow_zero, one_smul]
    exact (Category.id_comp _).trans (Category.comp_id _)
  | L, x :: v => by
    have key : ∀ {X Y Z : C} {n n' n'' : ℕ} (A : X ⟶ Y) (B : Y ⟶ Z) (M : Z ⟶ markPow J n)
        (e₁ : n = n') (e₂ : n' = n'') (P : Y ⟶ markPow J n') (Q : X ⟶ markPow J n'') (s t : k),
        B ≫ M ≫ eqToHom (congrArg (markPow J) e₁) = s • P →
        A ≫ P ≫ eqToHom (congrArg (markPow J) e₂) = t • Q →
        (A ≫ B) ≫ M ≫ eqToHom (congrArg (markPow J) (e₁.trans e₂)) = (t * s) • Q := by
      intro X Y Z n n' n'' A B M e₁ e₂ P Q s t h₁ h₂
      subst e₁ e₂
      simp only [eqToHom_refl, Category.comp_id] at h₁ h₂ ⊢
      rw [Category.assoc, h₁, Linear.comp_smul, h₂, smul_smul, mul_comm]
    refine (key _ _ _ (markCount_top p (swapAt L x.1) v) (markCount_swapAt p L x.1) _ _ _ _
      (act_markIso (swapAt L x.1) v) (cross_markIso p hc0 hc L x.1 x.2)).trans ?_
    rw [markExponent, zpow_add₀ hc0]

end Canon.SpinModular

namespace Canon.SpinModular

open SlicedTangle (swapAt)
open BraidLine (cross act top closedTrace)
open StateSum

universe w v u w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {α : Type w'}

/-- The scalar trace of a product with an identity. -/
theorem traceScalar_id_tensorHom (X : C) {Y : C} (g : Y ⟶ Y) :
    traceScalar k _ (𝟙 X ⊗ₘ g) = qdim k X * traceScalar k Y g := by
  have hc : X ◁ catTrace g = (ρ_ X).hom ≫ (λ_ X).inv ≫ catTrace g ▷ X ≫
      (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← endScalar_smul_id (k := k) (catTrace g), MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight]
    simp
  rw [traceScalar_apply, catTrace_tensor _ _ hc, endScalar_comp, catTrace_id, mul_comm]
  rfl

/-- The dimension of a power. -/
theorem qdim_markPow (J : C) : ∀ n : ℕ, qdim k (markPow J n) = qdim k J ^ n
  | 0 => by rw [pow_zero]; exact qdim_tensorUnit
  | n + 1 => by
    rw [markPow, ← traceScalar_id, ← id_tensorHom_id, traceScalar_id_tensorHom, traceScalar_id,
      qdim_markPow J n, pow_succ']

variable (p : α → Bool) {J : C} {c : k} {f g : α → C} {m : α → α → k}

/-- **Marked colours shift the trace of a closed word by a scalar.** -/
theorem closedTrace_mark_tensor (hc0 : c ≠ 0) (hc : (β_ J J).hom = c • 𝟙 (J ⊗ J))
    (hm0 : ∀ a b, m a b ≠ 0)
    (hm : ∀ a b, (β_ (markColour p J a) (f b)).hom ≫ (β_ (f b) (markColour p J a)).hom =
      m a b • 𝟙 (markColour p J a ⊗ f b))
    {L : List α} {v : List (ℕ × Bool)} (h : top L v = L) :
    closedTrace k (fun a => markColour p J a ⊗ f a) h =
      crossFactor m L v * c ^ markExponent p L v * qdim k J ^ markCount p L *
        closedTrace k f h := by
  set A := act (markColour p J) L v ≫ eqToHom (congrArg (tensorList (markColour p J)) h) with hA
  set B := act f L v ≫ eqToHom (congrArg (tensorList f) h) with hB
  set Φ := lineTensorIso (markColour p J) f L
  have h1 : (act (fun a => markColour p J a ⊗ f a) L v ≫
      eqToHom (congrArg (tensorList fun a => markColour p J a ⊗ f a) h)) ≫ Φ.hom =
      crossFactor m L v • (Φ.hom ≫ (A ⊗ₘ B)) := by
    rw [Category.assoc, eqToHom_lineTensorIso _ _ h, ← Category.assoc,
      act_lineTensorIso hm0 hm, Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom]
  have h2 : A = c ^ markExponent p L v • 𝟙 _ := by
    rw [← cancel_mono (markIso p J L).hom, Linear.smul_comp, Category.id_comp,
      ← act_markIso p hc0 hc L v, hA, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    conv_rhs => rw [← eqToHom_markIso p J h]
    simp
  rw [closedTrace]
  calc traceScalar k _ _ = traceScalar k _ (crossFactor m L v • (A ⊗ₘ B)) := by
        rw [← Category.comp_id (act _ L v ≫ eqToHom _), ← Φ.hom_inv_id, ← Category.assoc, h1,
          traceScalar_comp_comm, Linear.comp_smul, Iso.inv_hom_id_assoc]
    _ = _ := by
        have h3 : A ⊗ₘ B = c ^ markExponent p L v • (𝟙 _ ⊗ₘ B) := by
          rw [h2, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
            MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
        rw [h3, map_smul, map_smul, traceScalar_id_tensorHom, qdim_congr (markIso p J L),
          qdim_markPow, hB, closedTrace]
        simp only [smul_eq_mul]
        ring

end Canon.SpinModular

end
