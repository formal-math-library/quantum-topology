/-
Strands between two objects of a row on a sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Ends
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Exponents
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Rows
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.States

/-!
# Strands between two objects of a row

A strand starts at one object of a row on a sphere, goes along a way around the objects and ends at
another object.  If the objects are turned and then moved by a braid, the strand follows them.  On
the sphere its way only matters up to loops that can be contracted there, and such a loop turns the
strand.

## Main definitions

* `DefectTQFT.RTDefect.turnAround θ k A X`: a strand goes `k` times around an object while it is
  turned.
* `DefectTQFT.RTDefect.alongWay θ t γ γ' l p p' x τ`: a strand between two objects of a row.

## Main results

* `DefectTQFT.RTDefect.alongWay_rowHom`: the objects are turned.
* `DefectTQFT.RTDefect.alongWay_braidMor`: the objects are moved by a braid.
* `DefectTQFT.RTDefect.comp_alongWay_rowHom_braidMor`: both on a sphere.
-/

open CategoryTheory MonoidalCategory TensorCat Anyon Published3.closedBraidLongitude
open Braid (BraidGroup artinRepresentation)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} {n : ℕ} {θ : 𝟭 C ≅ 𝟭 C}

/-- A strand goes `k` times around an object and is turned `k` times itself. -/
def turnAround (θ : 𝟭 C ≅ 𝟭 C) (k : ℤ) (A X : C) : A ⊗ X ⟶ A ⊗ X :=
  A ◁ (fullTurns θ (-k) X).hom ≫ (fullTurns θ k (A ⊗ X)).hom

/-- One end of a short strand goes around an object as the other one does, but back. -/
theorem emit_turnAround (t : 𝟙_ C ⟶ A ⊗ A) (γ : ∀ X : C, A ⊗ X ⟶ X) (k : ℤ) (X : C) :
    emit t (fun X => turnAround θ k A X ≫ γ X) X = emit t γ X ≫ turnAround θ (-k) A X := by
  have h : (fullTurns θ (-k) (𝟙_ C ⊗ X)).hom = 𝟙_ C ◁ (fullTurns θ (-k) X).hom := by
    rw [← cancel_mono (λ_ X).hom, ← comp_fullTurns, leftUnitor_naturality]
  have h' := comp_fullTurns θ (emit t γ X ≫ A ◁ (fullTurns θ k X).hom) (-k)
  rw [Category.assoc, h] at h'
  rw [turnAround, neg_neg, h', emit, emit, turnAround, Category.assoc, ← comp_fullTurns,
    Category.assoc, Category.assoc, whisker_exchange_assoc]
  simp

variable [BraidedCategory C]

/-- A strand comes from the left to the object at the place `p` of a row, goes `k` times around it
and is turned `k` times. -/
theorem visit_turnAround (hθ : IsTwist θ) (k : ℤ) (l : List C) (p : Fin n) :
    visit (turnAround θ k A) l p =
      (goAlong A l (FreeGroup.of p ^ k)).hom ≫ (fullTurns θ k A).hom ▷ chargeTensor l := by
  have key {P : C} (F R : ℤ → (P ⟶ P)) (hF : ∀ a b, F (a + b) = F a ≫ F b)
      (hR : ∀ a b, R (a + b) = R a ≫ R b) (hR₀ : R 0 = 𝟙 P) (h₀ : F 0 = 𝟙 P) (h₁ : F 1 = R 1) :
      F k = R k := by
    induction k using Int.induction_on with
    | zero => rw [h₀, hR₀]
    | succ k hk => rw [hF, hR, hk, h₁]
    | pred k hk =>
      rw [← Category.comp_id (F _), ← hR₀, ← add_neg_cancel 1, hR, ← h₁, ← Category.assoc, ← hF,
        sub_add_cancel, hk, ← hR, sub_eq_add_neg]
  refine key (fun k => visit (turnAround θ k A) l p) (fun k =>
    (goAlong A l (FreeGroup.of p ^ k)).hom ≫ (fullTurns θ k A).hom ▷ chargeTensor l)
    (fun a b => ?_) (fun a b => ?_) ?_ ?_ ?_
  · have h (X : C) : turnAround θ (a + b) A X = turnAround θ a A X ≫ turnAround θ b A X := by
      simp only [turnAround, neg_add, fullTurns_add, Iso.trans_hom,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← reassoc_of% comp_fullTurns θ (A ◁ (fullTurns θ (-b) X).hom) a]
    rw [← visit_comp]
    exact congrArg (visit · l p) (funext h)
  · rw [zpow_add, goAlong_mul, fullTurns_add]
    simp only [Iso.trans_hom, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% whiskerRight_goAlong (fullTurns θ a A).hom l]
  · simp [goAlong_one]
  · have h (X : C) : turnAround θ 0 A X = 𝟙 _ := by simp [turnAround]
    rw [funext h, visit_id]
  · have h (X : C) : turnAround θ 1 A X = (roundOne A X).hom ≫ θ.hom.app A ▷ X := by
      rw [turnAround, fullTurns_neg, fullTurns_one, fullTurns_one]
      show A ◁ θ.inv.app X ≫ θ.hom.app (A ⊗ X) = _
      rw [hθ]
      simp [roundOne, MonoidalCategory.tensorHom_def']
    rw [funext h, visit_comp, visit_whiskerRight, zpow_one, goAlong_of, fullTurns_one]
    rfl

private theorem goAlong_tensorUnit (l : List C) (x : FreeGroup (Fin n)) :
    goAlong (𝟙_ C) l x = Iso.refl _ := by
  induction x using FreeGroup.induction_on with
  | C1 => exact goAlong_one
  | of p =>
    have h (X : C) : (roundOne (𝟙_ C) X).hom = 𝟙 _ := by
      simp [roundOne, braiding_tensorUnit_left, braiding_tensorUnit_right]
    refine (goAlong_of p).trans (Iso.ext ?_)
    show visit _ l p = _
    rw [funext h, visit_id]
    rfl
  | inv_of p hp => rw [goAlong_inv, hp]; rfl
  | mul x y hx hy => rw [goAlong_mul, hx, hy, Iso.refl_trans]

/-- A strand starts at the object at the place `p` of a row, is turned `τ` times, goes along the way
`x` and ends at the object at the place `p'`. -/
def alongWay (θ : 𝟭 C ≅ 𝟭 C) (t : 𝟙_ C ⟶ A ⊗ A) (γ γ' : ∀ X : C, A ⊗ X ⟶ X) (l : List C)
    (p p' : ℕ) (x : FreeGroup (Fin n)) (τ : ℤ) : chargeTensor l ⟶ chargeTensor l :=
  (λ_ _).inv ≫ visit (emit t γ) l p ≫ (fullTurns θ τ A).hom ▷ _ ≫ (goAlong A l x).hom ≫
    visit (absorb γ') l p' ≫ (λ_ _).hom

/-- **Braids carry strands** between two objects of a row. -/
theorem alongWay_braidMor (t : 𝟙_ C ⟶ A ⊗ A) (γ γ' : ∀ X : C, A ⊗ X ⟶ X) (β : BraidGroup n)
    (V W : Fin n → C) (h : ∀ i, W (BraidGroup.toPerm n β i) = V i) (p p' : Fin n)
    (x : FreeGroup (Fin n)) (τ : ℤ) :
    alongWay θ t γ γ' (List.ofFn V) p p' x τ ≫ braidMor β V W h =
      braidMor β V W h ≫ alongWay θ t γ γ' (List.ofFn W) (BraidGroup.toPerm n β p)
        (BraidGroup.toPerm n β p')
        ((strand β p)⁻¹ * artinRepresentation n β x * strand β p') τ := by
  have h₁ := visit_braidMor β V W h (emit t γ) p
  have h₂ := goAlong_braidMor β V W h A x
  have h₃ := visit_braidMor β V W h (absorb γ') p'
  rw [goAlong_tensorUnit] at h₁ h₃
  simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id] at h₁ h₃
  have h₄ := whiskerRight_goAlong (fullTurns θ τ A).hom (List.ofFn W) (strand β p)⁻¹
  rw [goAlong_inv, Iso.symm_hom] at h₄
  simp only [alongWay, Category.assoc, goAlong_mul, goAlong_inv, Iso.trans_hom, Iso.symm_hom]
  rw [← leftUnitor_naturality, reassoc_of% h₃, reassoc_of% h₂, ← whisker_exchange_assoc,
    reassoc_of% h₁, ← leftUnitor_inv_naturality_assoc, reassoc_of% h₄]

/-- **Turns carry strands**: the objects are turned, and each end of the strand goes around its
object. -/
theorem alongWay_rowHom (hθ : IsTwist θ) (t : 𝟙_ C ⟶ A ⊗ A) {γ γ' δ δ' : ∀ X : C, A ⊗ X ⟶ X}
    {V W : Fin n → C} (T : ∀ i, V i ⟶ W i) {p p' : Fin n} {k k' : ℤ}
    (h : γ (V p) ≫ T p = A ◁ T p ≫ turnAround θ k A (W p) ≫ δ (W p))
    (h' : γ' (V p') ≫ T p' = A ◁ T p' ≫ turnAround θ k' A (W p') ≫ δ' (W p'))
    (x : FreeGroup (Fin n)) (τ : ℤ) :
    alongWay θ t γ γ' (List.ofFn V) p p' x τ ≫ rowHom T =
      rowHom T ≫ alongWay θ t δ δ' (List.ofFn W) p p'
        (FreeGroup.of p ^ (-k) * x * FreeGroup.of p' ^ k') (τ - k + k') := by
  have h₁ : visit (emit t γ) (List.ofFn V) p ≫ A ◁ rowHom T = 𝟙_ C ◁ rowHom T ≫
      visit (emit t δ) (List.ofFn W) p ≫ (goAlong A (List.ofFn W) (FreeGroup.of p ^ (-k))).hom ≫
        (fullTurns θ (-k) A).hom ▷ _ := by
    rw [← visit_turnAround hθ, ← visit_comp, ← funext (emit_turnAround t δ k)]
    refine visit_rowHom T p ?_
    rw [emit, emit, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      whisker_exchange_assoc]
    simp
  have h₂ := goAlong_rowHom (A := A) T x
  have h₃ : visit (absorb γ') (List.ofFn V) p' ≫ 𝟙_ C ◁ rowHom T = A ◁ rowHom T ≫
      (goAlong A (List.ofFn W) (FreeGroup.of p' ^ k')).hom ≫ (fullTurns θ k' A).hom ▷ _ ≫
        visit (absorb δ') (List.ofFn W) p' := by
    rw [← reassoc_of% visit_turnAround hθ, ← visit_comp]
    refine visit_rowHom T p' ?_
    rw [absorb, Category.assoc, ← leftUnitor_inv_naturality, reassoc_of% h', absorb]
  have h₄ {a : ℤ} (y : FreeGroup (Fin n)) :=
    whiskerRight_goAlong (fullTurns θ a A).hom (List.ofFn W) y
  rw [show τ - k + k' = -k + τ + k' by ring]
  simp only [alongWay, Category.assoc, goAlong_mul, fullTurns_add, Iso.trans_hom, comp_whiskerRight]
  rw [← leftUnitor_naturality, reassoc_of% h₃, reassoc_of% h₂, ← whisker_exchange_assoc,
    reassoc_of% h₁, ← leftUnitor_inv_naturality_assoc]
  simp only [reassoc_of% h₄ (a := _)]

/-- On a sphere the way only matters up to loops that can be contracted, and these turn the
strand. -/
private theorem exists_comp_alongWay [RightRigidCategory C] (hθ : IsRibbon θ) (t : 𝟙_ C ⟶ A ⊗ A)
    (γ γ' : ∀ X : C, A ⊗ X ⟶ X) {l : List C} (hl : l.length = n) (p p' : ℕ)
    {x y : FreeGroup (Fin n)}
    (h : x * y⁻¹ ∈ Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    ∃ s : ℤ, (∀ j, exponent j x = exponent j y * Multiplicative.ofAdd s) ∧
      ∀ (u : 𝟙_ C ⟶ chargeTensor l) (τ : ℤ), u ≫ alongWay θ t γ γ' l p p' x τ =
        u ≫ alongWay θ t γ γ' l p p' y (τ - 2 * s) := by
  obtain ⟨s, hs, h⟩ := comp_goAlong_of_mem_normalClosure (A := A) hθ hl h
  refine ⟨s, fun j => ?_, fun u τ => ?_⟩
  · rw [← hs j, map_mul, map_inv, mul_inv_cancel_comm_assoc]
  · have h₁ := h (u ≫ (λ_ _).inv ≫ visit (emit t γ) l p ≫ (fullTurns θ τ A).hom ▷ _)
    have h₂ : goAlong A l x = goAlong A l (x * y⁻¹) ≪≫ goAlong A l y := by
      rw [← goAlong_mul, inv_mul_cancel_right]
    simp only [Category.assoc] at h₁
    simp only [alongWay, h₂, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, sub_eq_add_neg, ← neg_mul, fullTurns_add]
    simp

/-- The exponent sums of a way that turns and a braid carry. -/
private theorem exponent_carried (β : BraidGroup n) (p p' : Fin n) (k k' : ℤ)
    (x : FreeGroup (Fin n)) :
    let y := (strand β p)⁻¹ * artinRepresentation n β
      (FreeGroup.of p ^ (-k) * x * FreeGroup.of p' ^ k') * strand β p'
    (exponent (BraidGroup.toPerm n β p) y).toAdd + (exponent (BraidGroup.toPerm n β p') y).toAdd +
        (if p < p' then 1 else 0) =
      (exponent p x).toAdd + (exponent p' x).toAdd + k' - k + (if p = p' then k' - k else 0) +
        if BraidGroup.toPerm n β p < BraidGroup.toPerm n β p' then 1 else 0 := by
  have hs (i : Fin n) : exponent (BraidGroup.toPerm n β i) (strand β i) = 1 :=
    (existsUnique_isStrandLongitude β i).choose_spec.1.2
  have hof (i j : Fin n) (a : ℤ) :
      (exponent i (FreeGroup.of j ^ a)).toAdd = if i = j then a else 0 := by
    rw [map_zpow, exponent, FreeGroup.lift_apply_of, Pi.mulSingle_apply]
    split_ifs <;> simp_all
  have hβ (i : Fin n) (g : FreeGroup (Fin n)) :=
    exponent_artinRepresentation (exists_isStrandLongitude β) i g
  intro y
  have h₁ : (exponent (BraidGroup.toPerm n β p) y).toAdd = -k + (exponent p x).toAdd +
      (if p = p' then k' else 0) + (exponent (BraidGroup.toPerm n β p) (strand β p')).toAdd := by
    simp only [y, map_mul (exponent _), map_inv (exponent _), hβ, hs, toAdd_mul, toAdd_inv, hof]
    simp
  have h₂ : (exponent (BraidGroup.toPerm n β p') y).toAdd = (if p' = p then -k else 0) +
      (exponent p' x).toAdd + k' - (exponent (BraidGroup.toPerm n β p') (strand β p)).toAdd := by
    simp only [y, map_mul (exponent _), map_inv (exponent _), hβ, hs, toAdd_mul, toAdd_inv, hof]
    simp
    ring
  rw [h₁, h₂]
  rcases eq_or_ne p p' with rfl | hp
  · simp [hs]
    ring
  · have h := exponent_strand_sub β hp
    simp only [if_neg hp, if_neg hp.symm]
    linarith

/-- **Turns and braids carry strands on a sphere**: if the way of the strand afterwards agrees with
the given one on the sphere, up to full turns at its ends, then so do the turns of the strand, which
the exponent sums of the ways count. -/
theorem comp_alongWay_rowHom_braidMor [RightRigidCategory C] (hθ : IsRibbon θ) (t : 𝟙_ C ⟶ A ⊗ A)
    {γ γ' δ δ' : ∀ X : C, A ⊗ X ⟶ X} {V : Fin n → C} (T : ∀ i, V i ⟶ V i) (β : BraidGroup n)
    (hβ : ∀ i, V (BraidGroup.toPerm n β i) = V i) {p p' : Fin n} {k k' : ℤ}
    (h : γ (V p) ≫ T p = A ◁ T p ≫ turnAround θ k A (V p) ≫ δ (V p))
    (h' : γ' (V p') ≫ T p' = A ◁ T p' ≫ turnAround θ k' A (V p') ≫ δ' (V p'))
    {x y : FreeGroup (Fin n)}
    (hxy : (artinRepresentation n β x)⁻¹ * (strand β p * (FreeGroup.of (BraidGroup.toPerm n β p) ^ k
      * y * FreeGroup.of (BraidGroup.toPerm n β p') ^ (-k')) * (strand β p')⁻¹) ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod})
    {ε ε' : ℤ} (hε : ε + (if p < p' then 1 else 0) =
      ε' + (if BraidGroup.toPerm n β p < BraidGroup.toPerm n β p' then 1 else 0) +
        if p = p' then k' - k else 0) (u : 𝟙_ C ⟶ chargeObj V) :
    (u ≫ alongWay θ t γ γ' (List.ofFn V) p p' x
        ((exponent p x).toAdd + (exponent p' x).toAdd + ε)) ≫ rowHom T ≫ braidMor β V V hβ =
      (u ≫ rowHom T ≫ braidMor β V V hβ) ≫ alongWay θ t δ δ' (List.ofFn V)
        (BraidGroup.toPerm n β p) (BraidGroup.toPerm n β p') y
          ((exponent (BraidGroup.toPerm n β p) y).toAdd +
            (exponent (BraidGroup.toPerm n β p') y).toAdd + ε') := by
  have hmem : ((strand β p)⁻¹ * artinRepresentation n β
      (FreeGroup.of p ^ (-k) * x * FreeGroup.of p' ^ k') * strand β p') * y⁻¹ ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} := by
    convert Subgroup.normalClosure_normal.conj_mem _ (inv_mem hxy)
      (FreeGroup.of (BraidGroup.toPerm n β p) ^ (-k) * (strand β p)⁻¹ *
        artinRepresentation n β x) using 1
    simp only [map_mul (artinRepresentation n β), map_zpow (artinRepresentation n β),
      artinRepresentation_of_strand, conj_zpow]
    group
  obtain ⟨s, hs, hu⟩ := exists_comp_alongWay hθ t δ δ' (l := List.ofFn V) (by simp)
    (BraidGroup.toPerm n β p) (BraidGroup.toPerm n β p') hmem
  have he := exponent_carried β p p' k k' x
  simp only [hs, toAdd_mul, toAdd_ofAdd] at he
  rw [Category.assoc, reassoc_of% alongWay_rowHom hθ.1 t T h h', alongWay_braidMor]
  simp only [← Category.assoc]
  refine (hu _ _).trans (congrArg (_ ≫ alongWay θ t δ δ' _ _ _ y ·) ?_)
  linarith

end DefectTQFT.RTDefect
