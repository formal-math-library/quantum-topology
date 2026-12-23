import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.Other.Proofs.Lemmas.Category.Pattern.Algebra

/-!
# Increasing products bracketed to the left

For maps `e i : X ⟶ a` into an algebra the increasing product `X^{⊗n} ⟶ a` is formed on the
powers bracketed to the left and compared with `Canon.orderedProd`, which brackets to the right.
When the `e i` are multiplicative and exchange by crossings `c i j`, the product of two increasing
products is the increasing product after `GluingPattern.tensorPowMul`.

## Main results

* `FactorizationHomology.Bridge.leftProd`, `FactorizationHomology.Bridge.isIso_leftProd`.
* `FactorizationHomology.Bridge.tensorPowMul_leftProd`,
  `FactorizationHomology.Bridge.tensorPowUnit_leftProd`.
* `FactorizationHomology.Bridge.exists_monObj_of_leftProd`: when the increasing product is
  invertible, `X^{⊗n}` with that product is an algebra isomorphic to `a`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Canon.OrderedProduct

namespace FactorizationHomology.Bridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} {a : Mon C}

/-- The product, in increasing order and bracketed to the left, of copies of an object mapped into
an algebra. -/
def leftProd (a : Mon C) : ∀ {n : ℕ}, (Fin n → (X ⟶ a.X)) → (GluingPattern.tensorPow X n ⟶ a.X)
  | 0, _ => η[a.X]
  | _ + 1, e => (leftProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last _)) ≫ μ[a.X]

/-- The rebracketing of a tensor power. -/
def rebracket (X : C) : ∀ n : ℕ, GluingPattern.tensorPow X n ≅ Canon.tensorPow X n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (rebracket X n) X ≪≫ Canon.tensorPowSuccIso X n

/-- The increasing product with a further last factor. -/
theorem tensorPowSuccIso_orderedProd : ∀ {n : ℕ} (e : Fin (n + 1) → (X ⟶ a.X)),
    (Canon.tensorPowSuccIso X n).hom ≫ Canon.orderedProd a e =
      (Canon.orderedProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last n)) ≫ μ[a.X]
  | 0, e => by
    show ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (e 0 ⊗ₘ η[a.X]) ≫ μ[a.X] = (η[a.X] ⊗ₘ e 0) ≫ μ[a.X]
    rw [mul_unit, unit_mul, Category.assoc, Iso.inv_hom_id_assoc]
  | n + 1, e => by
    show ((α_ X (Canon.tensorPow X n) X).hom ≫ X ◁ (Canon.tensorPowSuccIso X n).hom) ≫
        (e 0 ⊗ₘ Canon.orderedProd a (fun i => e i.succ)) ≫ μ[a.X] =
      (((e 0 ⊗ₘ Canon.orderedProd a fun i => e i.succ.castSucc) ≫ μ[a.X]) ⊗ₘ
        e (Fin.last (n + 1))) ≫ μ[a.X]
    rw [assoc_mul, Category.assoc, whiskerLeft_comp_tensorHom_assoc,
      tensorPowSuccIso_orderedProd fun i => e i.succ]
    rfl

/-- Rebracketing carries the one increasing product to the other. -/
theorem rebracket_orderedProd : ∀ {n : ℕ} (e : Fin n → (X ⟶ a.X)),
    (rebracket X n).hom ≫ Canon.orderedProd a e = leftProd a e
  | 0, _ => Category.id_comp _
  | n + 1, e => by
    show ((rebracket X n).hom ▷ X ≫ (Canon.tensorPowSuccIso X n).hom) ≫ Canon.orderedProd a e = _
    rw [Category.assoc, tensorPowSuccIso_orderedProd, whiskerRight_comp_tensorHom_assoc,
      rebracket_orderedProd]
    rfl

/-- The one increasing product is invertible when the other is. -/
theorem isIso_leftProd {n : ℕ} {e : Fin n → (X ⟶ a.X)} (h : IsIso (Canon.orderedProd a e)) :
    IsIso (leftProd a e) := by
  rw [← rebracket_orderedProd]
  infer_instance

/-- A map that exchanges with each of the copies passes their increasing product by
`GluingPattern.passAcross`. -/
theorem passAcross_leftProd (c : ℕ → ℕ → (X ⊗ X ⟶ X ⊗ X)) (j : ℕ) (g : X ⟶ a.X) :
    ∀ {k : ℕ} (e : Fin k → (X ⟶ a.X)),
      (∀ i : Fin k, (g ⊗ₘ e i) ≫ μ[a.X] = c i j ≫ (e i ⊗ₘ g) ≫ μ[a.X]) →
      (g ⊗ₘ leftProd a e) ≫ μ[a.X] =
        GluingPattern.passAcross c j k ≫ (leftProd a e ⊗ₘ g) ≫ μ[a.X]
  | 0, e, _ => by
    show (g ⊗ₘ η[a.X]) ≫ μ[a.X] = ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (η[a.X] ⊗ₘ g) ≫ μ[a.X]
    rw [mul_unit, unit_mul, Category.assoc, Iso.inv_hom_id_assoc]
  | k + 1, e, h => by
    show (g ⊗ₘ (leftProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last k)) ≫ μ[a.X]) ≫ μ[a.X] =
      ((α_ X (GluingPattern.tensorPow X k) X).inv ≫ (GluingPattern.passAcross c j k ▷ X) ≫
        (α_ _ X X).hom ≫ (GluingPattern.tensorPow X k ◁ c k j) ≫ (α_ _ X X).inv) ≫
        (((leftProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last k)) ≫ μ[a.X]) ⊗ₘ g) ≫ μ[a.X]
    have hlast := h (Fin.last k)
    simp only [Fin.val_last] at hlast
    simp only [Category.assoc]
    rw [← assoc_mul', assoc_mul', passAcross_leftProd c j g _ (fun i => h i.castSucc),
      ← whiskerRight_comp_tensorHom_assoc, assoc_mul, hlast,
      ← whiskerLeft_comp_tensorHom_assoc]

/-- Two increasing products of multiplicative copies that exchange by the crossings `c` multiply by
`GluingPattern.tensorPowMul`. -/
theorem tensorPowMul_leftProd (m : X ⊗ X ⟶ X) (c : ℕ → ℕ → (X ⊗ X ⟶ X ⊗ X)) :
    ∀ {k : ℕ} (e : Fin k → (X ⟶ a.X)), (∀ i, (e i ⊗ₘ e i) ≫ μ[a.X] = m ≫ e i) →
      (∀ i j : Fin k, i < j → (e j ⊗ₘ e i) ≫ μ[a.X] = c i j ≫ (e i ⊗ₘ e j) ≫ μ[a.X]) →
      GluingPattern.tensorPowMul (fun _ => m) c k ≫ leftProd a e =
        (leftProd a e ⊗ₘ leftProd a e) ≫ μ[a.X]
  | 0, e, _, _ => by
    show (λ_ (𝟙_ C)).hom ≫ η[a.X] = (η[a.X] ⊗ₘ η[a.X]) ≫ μ[a.X]
    rw [unit_mul]
  | k + 1, e, hm, hc => by
    set L := leftProd a fun i : Fin k => e i.castSucc with hL
    set l := e (Fin.last k) with hl
    have hP := passAcross_leftProd c k l (fun i : Fin k => e i.castSucc) fun i => by
      simpa [hl] using hc i.castSucc (Fin.last k) i.castSucc_lt_last
    have hrec := tensorPowMul_leftProd m c (fun i : Fin k => e i.castSucc) (fun i => hm _)
      fun i j h => by simpa using hc i.castSucc j.castSucc h
    rw [← hL] at hP hrec
    show ((α_ (GluingPattern.tensorPow X k) X _).hom ≫
      (GluingPattern.tensorPow X k ◁ ((α_ X (GluingPattern.tensorPow X k) X).inv ≫
        (GluingPattern.passAcross c k k ▷ X) ≫ (α_ _ X X).hom)) ≫ (α_ _ _ _).inv ≫
        (GluingPattern.tensorPowMul (fun _ => m) c k ⊗ₘ m)) ≫ (L ⊗ₘ l) ≫ μ[a.X] =
      (((L ⊗ₘ l) ≫ μ[a.X]) ⊗ₘ (L ⊗ₘ l) ≫ μ[a.X]) ≫ μ[a.X]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, hrec, ← hm, ← assoc_mul' L L,
      assoc_mul L l ((L ⊗ₘ l) ≫ μ[a.X]), assoc_mul' l L l, hP,
      ← whiskerRight_comp_tensorHom_assoc, assoc_mul L l l, whiskerLeft_comp_tensorHom_assoc]
    simp only [Category.assoc]
    rfl

/-- The increasing product of the units is the unit. -/
theorem tensorPowUnit_leftProd (u : 𝟙_ C ⟶ X) : ∀ {k : ℕ} (e : Fin k → (X ⟶ a.X)),
    (∀ i, u ≫ e i = η[a.X]) → GluingPattern.tensorPowUnit u k ≫ leftProd a e = η[a.X]
  | 0, _, _ => Category.id_comp _
  | k + 1, e, h => by
    show ((λ_ (𝟙_ C)).inv ≫ (GluingPattern.tensorPowUnit u k ⊗ₘ u)) ≫
      (leftProd a (fun i => e i.castSucc) ⊗ₘ e (Fin.last k)) ≫ μ[a.X] = η[a.X]
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc,
      tensorPowUnit_leftProd u _ (fun i => h _), h, unit_mul, Iso.inv_hom_id_assoc]

/-- An invertible increasing product of multiplicative unital copies that exchange by the
crossings `c` makes `X^{⊗k}`, with `GluingPattern.tensorPowMul`, an algebra isomorphic to `a`. -/
theorem exists_monObj_of_leftProd {k : ℕ} (e : Fin k → (X ⟶ a.X)) [IsIso (leftProd a e)]
    (m : X ⊗ X ⟶ X) (u : 𝟙_ C ⟶ X) (c : ℕ → ℕ → (X ⊗ X ⟶ X ⊗ X))
    (hm : ∀ i, (e i ⊗ₘ e i) ≫ μ[a.X] = m ≫ e i) (hu : ∀ i, u ≫ e i = η[a.X])
    (hc : ∀ i j : Fin k, i < j → (e j ⊗ₘ e i) ≫ μ[a.X] = c i j ≫ (e i ⊗ₘ e j) ≫ μ[a.X]) :
    ∃ h : MonObj (GluingPattern.tensorPow X k),
      h.mul = GluingPattern.tensorPowMul (fun _ => m) c k ∧
        Nonempty (@Mon.mk C _ _ (GluingPattern.tensorPow X k) h ≅ a) := by
  have hmul := tensorPowMul_leftProd m c e hm hc
  have hone := tensorPowUnit_leftProd u e hu
  set L := leftProd a e
  let M : MonObj (GluingPattern.tensorPow X k) :=
    { one := GluingPattern.tensorPowUnit u k
      mul := GluingPattern.tensorPowMul (fun _ => m) c k
      one_mul := by
        rw [← cancel_mono L, Category.assoc, hmul, whiskerRight_comp_tensorHom_assoc, hone,
          unit_mul]
      mul_one := by
        rw [← cancel_mono L, Category.assoc, hmul, whiskerLeft_comp_tensorHom_assoc, hone,
          mul_unit]
      mul_assoc := by
        rw [← cancel_mono L]
        simp only [Category.assoc, hmul]
        rw [whiskerRight_comp_tensorHom_assoc, hmul, whiskerLeft_comp_tensorHom_assoc, hmul,
          assoc_mul] }
  let := M
  have : IsMonHom (asIso L).hom := ⟨hone, hmul⟩
  exact ⟨M, rfl, ⟨Mon.mkIso' (asIso L)⟩⟩

end FactorizationHomology.Bridge
