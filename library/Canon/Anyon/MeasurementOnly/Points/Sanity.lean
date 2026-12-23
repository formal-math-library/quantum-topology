import Canon.Anyon.MeasurementOnly.Points
import Canon.BraidRep.Basic
import Canon.Lemmas.Anyon.DualDimension
import Canon.Lemmas.Anyon.FibonacciVacuum
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection
import Canon.Lemmas.Anyon.MeasurementOnly.CurveStabiliser
import Canon.Lemmas.Anyon.MeasurementOnly.HalfTwist
import Canon.Lemmas.Anyon.PointedModel
import Canon.Lemmas.Anyon.TeleportValues
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.FusionMat.FibonacciConjugate
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDecomposition

/-!
# Tests for anyons on a line and pairwise measurements

The first generator exchanges two anyons by the braiding and the second one acts on the last two
of three. The standard projections are idempotent, orthogonal for different outcomes and sum to
the identity, and so are those along every curve. Two pairs `(g, j)` of the same curve give the
same projection: pairs of one half twist do, whatever braid relates them. The states with all
total charges have the sum of the squared norms of their sectors.
-/

namespace Anyon.PointsSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)

section Braid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The generator of the braids on two strands is the braiding, not its inverse. -/
theorem braidMor_σ_two (a b : C)
    (h : ∀ i, ![b, a] (BraidGroup.toPerm 2 (BraidGroup.σ 0) i) = ![a, b] i) :
    braidMor (BraidGroup.σ 0) ![a, b] ![b, a] h =
      ((α_ a b (𝟙_ C)).inv ≫ (β_ a b).hom ▷ 𝟙_ C ≫ (α_ b a (𝟙_ C)).hom :
        chargeObj ![a, b] ⟶ chargeObj ![b, a]) := by
  have e : lineAction (chargeObj ![a, b]) 2 (BraidGroup.σ 0)
      ⟨⟨List.ofFn ![a, b], List.length_ofFn⟩, 𝟙 _⟩ = crossPerm (chargeObj ![a, b]) 2 0
      ⟨⟨List.ofFn ![a, b], List.length_ofFn⟩, 𝟙 _⟩ := by
    unfold lineAction
    rw [BraidGroup.lift_σ]
    rfl
  rw [lineAction_mk _ _ ![b, a] h, Category.id_comp] at e
  refine (eq_of_heq (Sigma.mk.inj_iff.1 e).2).trans ?_
  exact Category.id_comp _

/-- The second generator on three strands braids the last two anyons. -/
theorem braidMor_σ_three (a b c : C)
    (h : ∀ i, ![a, c, b] (BraidGroup.toPerm 3 (BraidGroup.σ 1) i) = ![a, b, c] i) :
    braidMor (BraidGroup.σ 1) ![a, b, c] ![a, c, b] h =
      (a ◁ ((α_ b c (𝟙_ C)).inv ≫ (β_ b c).hom ▷ 𝟙_ C ≫ (α_ c b (𝟙_ C)).hom) :
        chargeObj ![a, b, c] ⟶ chargeObj ![a, c, b]) := by
  have e : lineAction (chargeObj ![a, b, c]) 3 (BraidGroup.σ 1)
      ⟨⟨List.ofFn ![a, b, c], List.length_ofFn⟩, 𝟙 _⟩ = crossPerm (chargeObj ![a, b, c]) 3 1
      ⟨⟨List.ofFn ![a, b, c], List.length_ofFn⟩, 𝟙 _⟩ := by
    unfold lineAction
    rw [BraidGroup.lift_σ]
    rfl
  rw [lineAction_mk _ _ ![a, c, b] h, Category.id_comp] at e
  refine (eq_of_heq (Sigma.mk.inj_iff.1 e).2).trans ?_
  exact Category.id_comp _

/-- Equal charges give the tensor power, on lists. -/
theorem chargeTensor_replicate (X : C) :
    ∀ n, chargeTensor (List.replicate n X) = BraidRep.tensorPow X n
  | 0 => rfl
  | n + 1 => congrArg (X ⊗ ·) (chargeTensor_replicate X n)

/-- Exchanging two equal charges leaves the list. -/
theorem swapAt_replicate (X : C) : ∀ i n, swapAt i (List.replicate n X) = List.replicate n X
  | 0, 0 | 0, 1 => rfl
  | 0, n + 2 => rfl
  | i + 1, 0 => rfl
  | i + 1, n + 1 => congrArg (List.cons X) (swapAt_replicate X i n)

/-- On equal charges the exchange of two neighbours is the generator of the action on the tensor
power. -/
theorem crossAt_replicate (X : C) : ∀ (n : ℕ) (i : Fin n),
    (crossAt i.val (List.replicate (n + 1) X)).hom ≫
        eqToHom ((congrArg chargeTensor (swapAt_replicate X i.val (n + 1))).trans
          (chargeTensor_replicate X (n + 1))) =
      eqToHom (chargeTensor_replicate X (n + 1)) ≫ (BraidRep.gen X n i).hom
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      have key : ∀ (R S : C) (h : R = S),
          ((α_ X X R).inv ≫ (β_ X X).hom ▷ R ≫ (α_ X X R).hom) ≫
              eqToHom (congrArg (fun T => X ⊗ (X ⊗ T)) h) =
            eqToHom (congrArg (fun T => X ⊗ (X ⊗ T)) h) ≫ (BraidRep.braidFirst X S).hom := by
        rintro R S rfl
        simp [BraidRep.braidFirst_hom]
      exact key _ _ (chargeTensor_replicate X n)
    | succ j =>
      have key : ∀ (A A' B B' : C) (f : A ⟶ A') (g : B ⟶ B') (h : A = B) (h' : A' = B'),
          f ≫ eqToHom h' = eqToHom h ≫ g →
          (X ◁ f) ≫ eqToHom (congrArg (X ⊗ ·) h') = eqToHom (congrArg (X ⊗ ·) h) ≫ X ◁ g := by
        rintro A A' B B' f g rfl rfl e
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e ⊢
        rw [e]
      exact key _ _ _ _ _ _ _ _ (crossAt_replicate X n j)

/-- For equal charges the action of braids is the representation on the tensor power. -/
theorem braidMor_eq_rep (X : C) (N : ℕ) (g : BraidGroup N) :
    ∃ e : chargeObj (fun _ : Fin N => X) = BraidRep.tensorPow X N,
      braidMor g (fun _ => X) (fun _ => X) (fun _ => rfl) =
        eqToHom e ≫ (BraidRep.rep X N g).hom ≫ eqToHom e.symm := by
  have hl : List.ofFn (fun _ : Fin N => X) = List.replicate N X := List.ofFn_const N X
  refine ⟨(congrArg chargeTensor hl).trans (chargeTensor_replicate X N), ?_⟩
  induction g using BraidGroup.induction_σ with
  | one =>
    rw [braidMor_one, map_one]
    change _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    simp
  | gen i =>
    obtain ⟨e, he⟩ := braidMor_σ i (fun _ => X) (fun _ => X) (fun _ => rfl)
    rw [he]
    cases N with
    | zero => exact i.elim0
    | succ n =>
      have hc : (BraidRep.rep X (n + 1) (BraidGroup.σ i)).hom = (BraidRep.gen X n i).hom := by
        rw [BraidRep.rep, BraidGroup.lift_σ]
      have key : ∀ (L : List C) (hL : L = List.replicate (n + 1) X)
          (e' : swapAt i.val L = L),
          (crossAt i.val L).hom ≫ eqToHom (congrArg chargeTensor e') =
            eqToHom ((congrArg chargeTensor hL).trans (chargeTensor_replicate X (n + 1))) ≫
              (BraidRep.gen X n i).hom ≫
                eqToHom ((congrArg chargeTensor hL).trans
                  (chargeTensor_replicate X (n + 1))).symm := by
        rintro _ rfl e'
        rw [← Category.assoc, ← crossAt_replicate, Category.assoc, eqToHom_trans]
      rw [hc]
      exact key _ hl e
  | mul a b ha hb =>
    rw [braidMor_mul a b _ (fun _ => X) _ (fun _ => rfl) (fun _ => rfl), ha, hb, map_mul]
    change _ = eqToHom _ ≫ ((BraidRep.rep X N b).hom ≫ (BraidRep.rep X N a).hom) ≫ eqToHom _
    simp
  | inv a ha =>
    have h := braidMor_inv_comp a (fun _ : Fin N => X) (fun _ => X) (fun _ => rfl) (fun _ => rfl)
    rw [ha] at h
    rw [map_inv]
    change _ = eqToHom _ ≫ (BraidRep.rep X N a).inv ≫ eqToHom _
    have key : ∀ {A B : C} (e₀ : A = B) (r : Aut B) (f : A ⟶ A),
        f ≫ eqToHom e₀ ≫ r.hom ≫ eqToHom e₀.symm = 𝟙 A →
          f = eqToHom e₀ ≫ r.inv ≫ eqToHom e₀.symm := by
      rintro A B rfl r f hf
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf ⊢
      exact (Iso.comp_hom_eq_id r).1 hf
    exact key _ _ _ h

end Braid

section Projection

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Charge projections are natural. -/
theorem comp_chargeProj_natural (c : SimpleClass C) {X Y : C} (f : X ⟶ Y) :
    f ≫ chargeProj c Y = chargeProj c X ≫ f := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun i => ?_
  by_cases h : d.cls i = c
  · subst h
    rw [← Category.assoc, comp_chargeProj, ← Category.assoc, comp_chargeProj]
  · rw [← Category.assoc, comp_chargeProj_of_ne h, ← Category.assoc, comp_chargeProj_of_ne h,
      Limits.zero_comp]

/-- On two points the standard projection is the charge projection of the pair. -/
theorem adjacentProj_two (c : SimpleClass C) (a b : C) :
    adjacentProj c 0 [a, b] =
      (α_ a b (𝟙_ C)).inv ≫ chargeProj c (a ⊗ b) ▷ 𝟙_ C ≫ (α_ a b (𝟙_ C)).hom := rfl

/-- Further along the line the points before the pair are untouched. -/
theorem adjacentProj_three (c : SimpleClass C) (a b e : C) :
    adjacentProj c 1 [a, b, e] = a ◁ adjacentProj c 0 [b, e] := rfl

/-- The projection onto the charge `c` keeps a pair state `|a, b; c⟩`, a morphism from the simple
object of class `c` to `a ⊗ b`, and the projections onto other charges remove it: the outcome of
such a state is `c` itself and not, say, its dual. -/
theorem pairState_comp_adjacentProj (c : SimpleClass C) (a b : C) (f : c.out ⟶ a ⊗ b) :
    (f ▷ 𝟙_ C ≫ (α_ a b (𝟙_ C)).hom) ≫ adjacentProj c 0 [a, b] =
        f ▷ 𝟙_ C ≫ (α_ a b (𝟙_ C)).hom ∧
      ∀ e, c ≠ e → (f ▷ 𝟙_ C ≫ (α_ a b (𝟙_ C)).hom) ≫ adjacentProj e 0 [a, b] = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  refine ⟨?_, fun e he => ?_⟩
  · simp [adjacentProj_two, chargeTensor, reassoc_of% comp_chargeProj c f]
  · simp [adjacentProj_two, chargeTensor, reassoc_of% comp_chargeProj_of_ne he f]
    rfl

/-- A line that ends before the second point of the pair has no such measurement: every outcome
has the projection `0`, so none can be obtained. -/
theorem adjacentProj_out_of_range (c : SimpleClass C) : ∀ (i : ℕ) (l : List C),
    l.length ≤ i + 1 → adjacentProj c i l = 0
  | 0, [], _ | 0, [_], _ | _ + 1, [], _ => rfl
  | 0, _ :: _ :: _, h => absurd h (by simp)
  | i + 1, a :: l, h => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    change a ◁ adjacentProj c i l = 0
    rw [adjacentProj_out_of_range c i l (by simpa using h)]
    exact MonoidalPreadditive.whiskerLeft_zero

/-- Two vacua are in the vacuum whatever else stands on the line, before or after them: the
measurement sees the two charges at its places alone. -/
theorem adjacentProj_two_vacua : ∀ (l₁ l₂ : List C),
    adjacentProj (SimpleClass.unit ℂ C) l₁.length (l₁ ++ 𝟙_ C :: 𝟙_ C :: l₂) = 𝟙 _
  | [], l₂ => by
    change (α_ (𝟙_ C) (𝟙_ C) _).inv ≫ chargeProj _ (𝟙_ C ⊗ 𝟙_ C) ▷ chargeTensor l₂ ≫
      (α_ (𝟙_ C) (𝟙_ C) _).hom = 𝟙 (𝟙_ C ⊗ (𝟙_ C ⊗ chargeTensor l₂))
    rw [chargeProj_unit_of_iso (λ_ (𝟙_ C)), id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  | x :: l₁, l₂ => by
    change x ◁ adjacentProj _ l₁.length (l₁ ++ 𝟙_ C :: 𝟙_ C :: l₂) =
      𝟙 (x ⊗ chargeTensor (l₁ ++ 𝟙_ C :: 𝟙_ C :: l₂))
    rw [adjacentProj_two_vacua l₁ l₂, MonoidalCategory.whiskerLeft_id]

/-- The standard projection is idempotent. -/
theorem adjacentProj_comp_self (c : SimpleClass C) : ∀ (i : ℕ) (l : List C), i + 1 < l.length →
    adjacentProj c i l ≫ adjacentProj c i l = adjacentProj c i l :=
  Anyon.adjacentProj_comp_self c

/-- The standard projections of all outcomes sum to the identity. -/
theorem sum_adjacentProj [Fintype (SimpleClass C)] : ∀ (i : ℕ) (l : List C), i + 1 < l.length →
    ∑ c, adjacentProj c i l = 𝟙 (chargeTensor l)
  | 0, a :: b :: l, _ => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    obtain ⟨d⟩ := nonempty_isometricDecomposition (a ⊗ b)
    have hs : ∑ c, chargeProj c (a ⊗ b) = 𝟙 (a ⊗ b) := d.hom_ext fun j => by
      rw [Preadditive.comp_sum, Category.comp_id,
        Finset.sum_eq_single (d.cls j) (fun c _ hc => comp_chargeProj_of_ne (Ne.symm hc) _)
          (fun h => absurd (Finset.mem_univ _) h), comp_chargeProj]
    change (∑ c, ((α_ a b (chargeTensor l)).inv ≫ chargeProj c (a ⊗ b) ▷ chargeTensor l ≫
        (α_ a b (chargeTensor l)).hom : a ⊗ (b ⊗ chargeTensor l) ⟶ a ⊗ (b ⊗ chargeTensor l))) =
      𝟙 (a ⊗ (b ⊗ chargeTensor l))
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, hs, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  | 0, [_], h | 0, [], h | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: l, h => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    dsimp only [adjacentProj, chargeTensor]
    refine Eq.trans (whiskerLeft_sum a _ (fun c => adjacentProj c i l)).symm ?_
    rw [sum_adjacentProj i l (by simp at h; omega)]
    exact MonoidalCategory.whiskerLeft_id a _

/-- Standard projections of different outcomes are orthogonal. -/
theorem adjacentProj_comp_of_ne {c e : SimpleClass C} (hce : e ≠ c) :
    ∀ (i : ℕ) (l : List C), adjacentProj e i l ≫ adjacentProj c i l = 0
  | 0, a :: b :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have h0 : chargeProj e (a ⊗ b) ≫ chargeProj c (a ⊗ b) = 0 := by
      obtain ⟨d⟩ := nonempty_isometricDecomposition (a ⊗ b)
      refine d.hom_ext fun j => ?_
      by_cases h : d.cls j = e
      · subst h
        rw [← Category.assoc, comp_chargeProj, comp_chargeProj_of_ne hce, Limits.comp_zero]
      · rw [← Category.assoc, comp_chargeProj_of_ne h, Limits.zero_comp, Limits.comp_zero]
    dsimp only [adjacentProj, chargeTensor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h0,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
    rfl
  | 0, [_] | 0, [] | _ + 1, [] => Limits.comp_zero
  | i + 1, a :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    dsimp only [adjacentProj, chargeTensor]
    simp only [← MonoidalCategory.whiskerLeft_comp,
      adjacentProj_comp_of_ne hce i l, MonoidalPreadditive.whiskerLeft_zero]
    rfl

variable [BraidedCategory C]

/-- The projection along the curve of the trivial braid is the standard one, and the projection
along every curve is idempotent. -/
theorem curveProj_idempotent {N : ℕ} (c : SimpleClass C) (γ : PairCurve N) (x : Fin N → C) :
    curveProj c γ x ≫ curveProj c γ x = curveProj c γ x ∧
      curveProj c ((1, γ.2) : PairCurve N) x = adjacentProj c γ.2.val (List.ofFn x) := by
  refine ⟨?_, ?_⟩
  · exact Anyon.curveProj_comp_self c γ x
  · have key : ∀ (k : BraidGroup N) (y : Fin N → C)
        (h₁ : ∀ i, y (BraidGroup.toPerm N k i) = x i)
        (h₂ : ∀ i, x (BraidGroup.toPerm N (k⁻¹) i) = y i), k = 1 → y = x →
        braidMor k x y h₁ ≫ adjacentProj c γ.2.val (List.ofFn y) ≫ braidMor k⁻¹ y x h₂ =
          adjacentProj c γ.2.val (List.ofFn x) := by
      intro k y h₁ h₂ hk hy
      subst hk hy
      have h3 : ∀ (k' : BraidGroup N) (h' : ∀ i, y (BraidGroup.toPerm N k' i) = y i),
          k' = 1 → braidMor k' y y h' = 𝟙 (chargeObj y) := fun k' h' e => by
        subst e
        exact braidMor_one y h'
      rw [h3 _ h₁ rfl, h3 _ h₂ inv_one, Category.id_comp]
      exact Category.comp_id _
    have e := key (1 : BraidGroup N)⁻¹ (fun i => x (BraidGroup.toPerm N 1 i))
      (fun i => by simp) (fun i => by simp) inv_one (funext fun i => by simp)
    refine Eq.trans ?_ e
    simp only [curveProj]
    congr 2

/-- The projections along a curve of all outcomes sum to the identity. -/
theorem sum_curveProj [Fintype (SimpleClass C)] {N : ℕ} (γ : PairCurve N) (x : Fin N → C) :
    ∑ c, curveProj c γ x = 𝟙 (chargeObj x) := by
  simp only [curveProj]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
    sum_adjacentProj _ _ (by have := γ.2.isLt; simp; omega)]
  rw [Category.id_comp]
  have h₂ : ∀ (g : BraidGroup N) (y z : Fin N → C) (p₁ : ∀ i, y (BraidGroup.toPerm N g i) = z i)
      (p₂ : ∀ i, z (BraidGroup.toPerm N g⁻¹ i) = y i),
      braidMor g⁻¹ y z p₂ ≫ braidMor g z y p₁ = 𝟙 (chargeObj y) := by
    intro g y z p₁ p₂
    have e : ∀ (k : BraidGroup N) (q : ∀ i, y (BraidGroup.toPerm N k i) = z i), k = g →
        braidMor k z y q = braidMor g z y p₁ := fun k q hk => by subst hk; rfl
    rw [← e g⁻¹⁻¹ (fun i => by rw [inv_inv]; exact p₁ i) (inv_inv g)]
    exact braidMor_comp_inv g⁻¹ y z p₂ _
  exact h₂ γ.1 x _ _ _

/-- The projection commutes with the exchange of its own pair. -/
theorem crossAt_comp_adjacentProj_self (c : SimpleClass C) : ∀ (i : ℕ) (l : List C),
    (crossAt i l).hom ≫ adjacentProj c i (swapAt i l) = adjacentProj c i l ≫ (crossAt i l).hom
  | 0, a :: b :: l => by
    dsimp only [crossAt, swapAt, adjacentProj, chargeTensor]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, comp_chargeProj_natural, comp_whiskerRight_assoc]
  | 0, [_] | 0, [] | _ + 1, [] => Limits.comp_zero.trans Limits.zero_comp.symm
  | i + 1, a :: l => by
    dsimp only [crossAt, swapAt, adjacentProj, chargeTensor]
    simp only [whiskerLeftIso_hom]
    rw [← MonoidalCategory.whiskerLeft_comp, crossAt_comp_adjacentProj_self c i l,
      MonoidalCategory.whiskerLeft_comp]

/-- The projection commutes with the exchange of a disjoint pair to its right. -/
theorem crossAt_comp_adjacentProj_far (c : SimpleClass C) : ∀ (i j : ℕ) (_ : i + 2 ≤ j)
    (l : List C),
    (crossAt j l).hom ≫ adjacentProj c i (swapAt j l) = adjacentProj c i l ≫ (crossAt j l).hom
  | 0, j + 2, _, a :: b :: l => by
    dsimp only [crossAt, swapAt, adjacentProj, chargeTensor]
    simp only [whiskerLeftIso_hom, Category.assoc]
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      associator_inv_naturality_right_assoc]
  | 0, j + 2, _, [] => Limits.comp_zero.trans Limits.zero_comp.symm
  | 0, j + 2, _, [a] => by
    exact Limits.comp_zero.trans Limits.zero_comp.symm
  | i + 1, j + 1, h, a :: l => by
    dsimp only [crossAt, swapAt, adjacentProj, chargeTensor]
    simp only [whiskerLeftIso_hom]
    rw [← MonoidalCategory.whiskerLeft_comp,
      crossAt_comp_adjacentProj_far c i j (by omega) l, MonoidalCategory.whiskerLeft_comp]
  | i + 1, j + 1, _, [] => Limits.comp_zero.trans Limits.zero_comp.symm

/-- When the anyon on the right of a pair crosses it, the projection is carried one place to the
right. -/
theorem crossAt_comp_adjacentProj_move (c : SimpleClass C) (a b e W : C) :
    (a ◁ ((α_ b e W).inv ≫ (β_ b e).hom ▷ W ≫ (α_ e b W).hom) ≫
        (α_ a e (b ⊗ W)).inv ≫ (β_ a e).hom ▷ (b ⊗ W) ≫ (α_ e a (b ⊗ W)).hom) ≫
      e ◁ ((α_ a b W).inv ≫ chargeProj c (a ⊗ b) ▷ W ≫ (α_ a b W).hom) =
    ((α_ a b (e ⊗ W)).inv ≫ chargeProj c (a ⊗ b) ▷ (e ⊗ W) ≫ (α_ a b (e ⊗ W)).hom) ≫
      (a ◁ ((α_ b e W).inv ≫ (β_ b e).hom ▷ W ≫ (α_ e b W).hom) ≫
        (α_ a e (b ⊗ W)).inv ≫ (β_ a e).hom ▷ (b ⊗ W) ≫ (α_ e a (b ⊗ W)).hom) := by
  calc _ = 𝟙 _ ⊗≫ ((β_ (a ⊗ b) e).hom ≫ e ◁ chargeProj c (a ⊗ b)) ▷ W ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (chargeProj c (a ⊗ b) ▷ e ≫ (β_ (a ⊗ b) e).hom) ▷ W ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left]
    _ = _ := by
        rw [BraidedCategory.braiding_tensor_left_hom]
        monoidal

/-- The braids that fix the small curve around the points `j`, `j + 1`, the exchange of the two,
an exchange of two others and a neighbour going round the two, do not change the projection, and
the braid that moves that curve one place along the line takes the index `j` to `j + 1`. -/
theorem curveProj_representatives {N : ℕ} (z : SimpleClass C) (g : BraidGroup N) (x : Fin N → C)
    (i j j' : Fin (N - 1)) (hi : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    (hj : j'.val = j.val + 1) :
    curveProj z ((g * BraidGroup.σ j, j) : PairCurve N) x = curveProj z (g, j) x ∧
      curveProj z ((g * BraidGroup.σ i, j) : PairCurve N) x = curveProj z (g, j) x ∧
      curveProj z ((g * (BraidGroup.σ j' * BraidGroup.σ j *
        (BraidGroup.σ j * BraidGroup.σ j')), j) : PairCurve N) x = curveProj z (g, j) x ∧
      curveProj z ((g * (BraidGroup.σ j * BraidGroup.σ j' *
        (BraidGroup.σ j' * BraidGroup.σ j)), j') : PairCurve N) x = curveProj z (g, j') x ∧
      curveProj z ((g * (BraidGroup.σ j * BraidGroup.σ j'), j) : PairCurve N) x =
        curveProj z (g, j') x :=
  ⟨curveProj_mul_σ_self z g x j, curveProj_mul_σ_far z g x i j hi,
    curveProj_mul_doubleCrossRight z g x j j' hj, curveProj_mul_doubleCrossLeft z g x j j' hj,
    curveProj_mul_moveRight z g x j j' hj⟩

/-- No braid generated by the exchange of the two points of the pair, the exchanges of two others
and the neighbours going round the two changes the projection. -/
theorem curveProj_mul_of_mem_closure {N : ℕ} (z : SimpleClass C) (j : Fin (N - 1))
    {h : BraidGroup N} (hh : h ∈ Subgroup.closure ({BraidGroup.σ j} ∪
      BraidGroup.σ '' {i : Fin (N - 1) | i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val} ∪
      (fun i => BraidGroup.σ i * BraidGroup.σ j * (BraidGroup.σ j * BraidGroup.σ i)) ''
        {i : Fin (N - 1) | i.val = j.val + 1 ∨ j.val = i.val + 1}))
    (g : BraidGroup N) (x : Fin N → C) :
    curveProj z ((g * h, j) : PairCurve N) x = curveProj z (g, j) x := by
  induction hh using Subgroup.closure_induction generalizing g with
  | mem y hy =>
    rcases hy with (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact curveProj_mul_σ_self z g x j
    · exact curveProj_mul_σ_far z g x i j hi
    · rcases hi with hi | hi
      · exact curveProj_mul_doubleCrossRight z g x j i hi
      · exact curveProj_mul_doubleCrossLeft z g x i j hi
  | one => rw [mul_one]
  | mul a b _ _ iha ihb => rw [← mul_assoc, ihb, iha]
  | inv a _ iha =>
    have h := iha (g * a⁻¹)
    rw [inv_mul_cancel_right] at h
    exact h.symm

/-- Pairs of one curve give the same projection: two pairs of one curve have the same half twist,
that of the disk which it bounds, and any two such pairs give the same projection. -/
theorem curveProj_of_halfTwist_eq {N : ℕ} (z : SimpleClass C) (γ γ' : PairCurve N)
    (h : γ.1 * BraidGroup.σ γ.2 * γ.1⁻¹ = γ'.1 * BraidGroup.σ γ'.2 * γ'.1⁻¹) (x : Fin N → C) :
    curveProj z γ x = curveProj z γ' x :=
  curveProj_eq_of_halfTwist_eq h z x

/-- Every braid that fixes the small curve, so commutes with its half twist, keeps the
projection. -/
theorem curveProj_mul_of_commute {N : ℕ} (z : SimpleClass C) (g h : BraidGroup N)
    (j : Fin (N - 1)) (hh : Commute h (BraidGroup.σ j)) (x : Fin N → C) :
    curveProj z ((g * h, j) : PairCurve N) x = curveProj z (g, j) x := by
  refine curveProj_eq_of_halfTwist_eq ?_ z x
  rw [mul_assoc g h, hh.eq, mul_inv_rev]
  group

/-- The two outer neighbours of a pair pass around it and change places without moving its
curve: this braid too keeps the projection. -/
theorem curveProj_mul_outerExchange {N : ℕ} (z : SimpleClass C) (g : BraidGroup N)
    (i j k : Fin (N - 1)) (hij : i.val + 1 = j.val) (hjk : j.val + 1 = k.val) (x : Fin N → C) :
    BraidGroup.toPerm N (BraidGroup.σ i * BraidGroup.σ j * BraidGroup.σ k *
        (BraidGroup.σ i * BraidGroup.σ j)⁻¹) ⟨i.val, by omega⟩ = ⟨k.val + 1, by omega⟩ ∧
    curveProj z ((g * (BraidGroup.σ i * BraidGroup.σ j * BraidGroup.σ k *
        (BraidGroup.σ i * BraidGroup.σ j)⁻¹), j) : PairCurve N) x = curveProj z (g, j) x := by
  refine ⟨?_, curveProj_mul_of_commute z g _ j ?_ x⟩
  · simp only [map_mul, map_inv, mul_inv_rev, BraidGroup.toPerm_σ_eq_swap, Equiv.swap_inv,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
  · have h1 := BraidGroup.σ_braid hij
    have h2 : Commute (BraidGroup.σ i) (BraidGroup.σ k) := BraidGroup.σ_comm (by omega)
    set a := BraidGroup.σ i
    set b := BraidGroup.σ j
    set c := BraidGroup.σ k
    have h3 : b * (a * b) = a * b * a := by rw [← mul_assoc, ← h1]
    have h4 : (a * b)⁻¹ * b = a * (a * b)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h3]
    calc a * b * c * (a * b)⁻¹ * b = a * b * c * ((a * b)⁻¹ * b) := by group
      _ = a * b * (c * a) * (a * b)⁻¹ := by rw [h4]; group
      _ = a * b * (a * c) * (a * b)⁻¹ := by rw [h2.eq]
      _ = a * b * a * (c * (a * b)⁻¹) := by group
      _ = b * (a * b) * (c * (a * b)⁻¹) := by rw [h3]
      _ = b * (a * b * c * (a * b)⁻¹) := by group

/-- Every pair is carried to one of the first two places, with the same projections, so braids
alone give all curves and the index is no further choice. -/
theorem exists_curveProj_first {N : ℕ} (γ : PairCurve N) :
    ∃ g : BraidGroup N, ∀ (z : SimpleClass C) (x : Fin N → C),
      curveProj z γ x = curveProj z ((g, ⟨0, by have := γ.2.isLt; omega⟩) : PairCurve N) x := by
  obtain ⟨g, ⟨j, hj⟩⟩ := γ
  induction j generalizing g with
  | zero => exact ⟨g, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨g', hg'⟩ := ih (g * (BraidGroup.σ ⟨k, by omega⟩ * BraidGroup.σ ⟨k + 1, hj⟩)) (by omega)
    exact ⟨g', fun z x => (curveProj_mul_moveRight z g x ⟨k, by omega⟩ ⟨k + 1, hj⟩ rfl).symm.trans
      (hg' z x)⟩

end Projection

section States

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {X : C}

open Classical in
/-- A state in a single sector has the squared norm of that sector. -/
theorem totalNormSq_single (c : SimpleClass C) (f : c.out ⟶ X) :
    totalNormSq (Pi.single c f : TotalState X) = stateNormSq f := by
  rw [totalNormSq, finsum_eq_single _ c]
  · rw [Pi.single_eq_same]
  · intro d hd
    rw [Pi.single_eq_of_ne hd]
    simp [stateNormSq, stateInner, daggerInner, endScalar_zero]

/-- The squared norm is the sum over all sectors. -/
theorem totalNormSq_eq_sum [Fintype (SimpleClass C)] (Φ : TotalState X) :
    totalNormSq Φ = ∑ c, stateNormSq (Φ c) :=
  finsum_eq_sum_of_fintype _

/-- A morphism acts in every sector. -/
theorem applyTotal_apply {Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (Φ : TotalState X)
    (c : SimpleClass C) : applyTotal g (applyTotal f Φ) c = Φ c ≫ f ≫ g :=
  Category.assoc _ _ _

/-- States in two different sectors add their squared norms. -/
theorem totalNormSq_two {c d : SimpleClass C} (hcd : c ≠ d) (f : c.out ⟶ X) (g : d.out ⟶ X)
    (Φ : TotalState X) (hc : Φ c = f) (hd : Φ d = g)
    (h0 : ∀ e, e ≠ c → e ≠ d → Φ e = 0) :
    totalNormSq Φ = stateNormSq f + stateNormSq g := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  rw [totalNormSq_eq_sum, Fintype.sum_eq_add c d hcd fun e he => ?_, hc, hd]
  rw [h0 e he.1 he.2]
  simp [stateNormSq, stateInner, daggerInner, endScalar_zero]

/-- The squared norm is not negative, vanishes on the zero state alone and scales by `|z|²`. -/
theorem totalNormSq_laws (z : ℂ) (Φ : TotalState X) :
    0 ≤ totalNormSq Φ ∧ (totalNormSq Φ = 0 ↔ Φ = 0) ∧
      totalNormSq (z • Φ) = Complex.normSq z * totalNormSq Φ := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h0 : ∀ c, 0 ≤ stateNormSq (Φ c) := fun c =>
    (Complex.nonneg_iff.mp (daggerInner_self_nonneg (Φ c))).1
  have hz : ∀ c, stateNormSq (Φ c) = 0 ↔ Φ c = 0 := fun c => by
    rw [← daggerInner_self_eq_zero_iff, stateNormSq, stateInner]
    exact ⟨fun h => Complex.ext h
      (Complex.nonneg_iff.mp (daggerInner_self_nonneg (Φ c))).2.symm,
      fun h => by rw [h, Complex.zero_re]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [totalNormSq_eq_sum]
    exact Finset.sum_nonneg fun c _ => h0 c
  · rw [totalNormSq_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun c _ => h0 c]
    exact ⟨fun h => funext fun c => (hz c).1 (h c (Finset.mem_univ c)),
      fun h c _ => (hz c).2 (by rw [h]; rfl)⟩
  · rw [totalNormSq_eq_sum, totalNormSq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.smul_apply, stateNormSq, stateNormSq, stateInner, stateInner, daggerInner_smul_left,
      daggerInner_smul_right, ← mul_assoc, Complex.mul_conj]
    simp

/-- Non-zero states of two different total charges superpose to a unit state. -/
theorem exists_unit_superposition {c d : SimpleClass C} (hcd : c ≠ d) {f : c.out ⟶ X}
    (hf : f ≠ 0) {g : d.out ⟶ X} (hg : g ≠ 0) :
    ∃ Φ : TotalState X, Φ c ≠ 0 ∧ Φ d ≠ 0 ∧ totalNormSq Φ = 1 := by
  classical
  obtain ⟨u, hu, hfu⟩ := exists_smul_isometry_of_ne_zero hf
  obtain ⟨v, hv, hgv⟩ := exists_smul_isometry_of_ne_zero hg
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs : s ≠ 0 := by simp [s]
  let Ψ : TotalState X := Pi.single c (u • f) + Pi.single d (v • g)
  have hΨc : Ψ c = u • f := by simp [Ψ, Pi.single_eq_of_ne hcd]
  have hΨd : Ψ d = v • g := by simp [Ψ, Pi.single_eq_of_ne hcd.symm]
  have hΨ : totalNormSq Ψ = 2 := by
    rw [totalNormSq_two hcd _ _ Ψ hΨc hΨd fun e hec hed => by
        simp [Ψ, Pi.single_eq_of_ne hec, Pi.single_eq_of_ne hed],
      stateNormSq, stateNormSq, stateInner, stateInner, daggerInner, daggerInner, hfu, hgv,
      endScalar_id (k := ℂ) (id_nonzero _), endScalar_id (k := ℂ) (id_nonzero _), Complex.one_re]
    norm_num
  refine ⟨s • Ψ, ?_, ?_, ?_⟩
  · simp [hΨc, hs, hu, hf]
  · simp [hΨd, hs, hv, hg]
  · rw [(totalNormSq_laws s Ψ).2.2, hΨ, Complex.normSq_ofReal, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num

end States

section SelfAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [BraidedCategory C] [IsUnitaryBraidedFusion C]
  [IsCStarFusion C]

omit [BraidedCategory C] [IsUnitaryBraidedFusion C] in
/-- The standard projection is self-adjoint. -/
theorem dagger_adjacentProj (c : SimpleClass C) : ∀ (i : ℕ) (l : List C),
    dagger (adjacentProj c i l) = adjacentProj c i l :=
  Anyon.dagger_adjacentProj c

/-- In a unitary braided category the projections along all curves are self-adjoint. -/
theorem dagger_curveProj {N : ℕ} (c : SimpleClass C) (γ : PairCurve N) (x : Fin N → C) :
    dagger (curveProj c γ x) = curveProj c γ x :=
  Anyon.dagger_curveProj c γ x

omit [IsCStarFusion C] in
/-- The trivial braid acts as the identity, a product by its right factor first, and in a unitary
braided category the inverse braid acts by the inverse, which is the adjoint. -/
theorem braidMor_laws {N : ℕ} (g g' : BraidGroup N) (x y z : Fin N → C)
    (h' : ∀ i, y (BraidGroup.toPerm N g' i) = x i) (h : ∀ i, z (BraidGroup.toPerm N g i) = y i)
    (hp : ∀ i, z (BraidGroup.toPerm N (g * g') i) = x i)
    (h1 : ∀ i, x (BraidGroup.toPerm N 1 i) = x i)
    (hi : ∀ i, x (BraidGroup.toPerm N g'⁻¹ i) = y i) :
    braidMor 1 x x h1 = 𝟙 _ ∧
      braidMor (g * g') x z hp = braidMor g' x y h' ≫ braidMor g y z h ∧
      braidMor g' x y h' ≫ braidMor g'⁻¹ y x hi = 𝟙 _ ∧
      dagger (braidMor g' x y h') = braidMor g'⁻¹ y x hi :=
  ⟨braidMor_one x h1, braidMor_mul g g' x y z h' h hp, braidMor_comp_inv g' x y h' hi,
    dagger_braidMor g' x y h' hi⟩


/-- Born's rule along a curve: the squared norms of the projections of a state on the outcomes
add up to that of the state, each the overlap of the state with its projection. -/
theorem totalNormSq_curveProj {N : ℕ} [Fintype (SimpleClass C)] (γ : PairCurve N)
    (x : Fin N → C) (Φ : TotalState (chargeObj x)) :
    (∀ z, totalNormSq (applyTotal (curveProj z γ x) Φ) =
        ∑ d, (daggerInner (Φ d ≫ curveProj z γ x) (Φ d)).re) ∧
      ∑ z, totalNormSq (applyTotal (curveProj z γ x) Φ) = totalNormSq Φ := by
  have h1 : ∀ z, totalNormSq (applyTotal (curveProj z γ x) Φ) =
      ∑ d, (daggerInner (Φ d ≫ curveProj z γ x) (Φ d)).re := fun z => by
    rw [totalNormSq_eq_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [applyTotal, stateNormSq, stateInner]
    conv_lhs => rw [daggerInner_comp_left, dagger_curveProj, Category.assoc,
      (curveProj_idempotent z γ x).1]
    rw [daggerInner_comp_left, dagger_curveProj]
  refine ⟨h1, ?_⟩
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm, totalNormSq_eq_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Complex.re_sum, ← daggerInner_sum_left, ← Preadditive.comp_sum, sum_curveProj,
    Category.comp_id]
  rfl

end SelfAdjoint

section Model

open PointedModel

attribute [local instance] uniqueLine uniqueUnit uniqueTensor

/-- In the pointed model two charges of the generator are exchanged counterclockwise by `i`, so
that their double exchange is `-1` and their clockwise exchange `-i`. -/
theorem pointedModel_exchange (h : ∀ i, ![δ g₁, δ g₁] (BraidGroup.toPerm 2 (BraidGroup.σ 0) i) =
      ![δ g₁, δ g₁] i) :
    braidMor (BraidGroup.σ 0) ![δ g₁, δ g₁] ![δ g₁, δ g₁] h = Complex.I • 𝟙 _ := by
  rw [braidMor_σ_two]
  change (α_ (δ g₁) (δ g₁) (𝟙_ A4)).inv ≫ (β_ (δ g₁) (δ g₁)).hom ▷ 𝟙_ A4 ≫
      (α_ (δ g₁) (δ g₁) (𝟙_ A4)).hom = Complex.I • 𝟙 (δ g₁ ⊗ (δ g₁ ⊗ 𝟙_ A4))
  refine val_ext ?_
  rw [val_comp, val_comp, val_whiskerRight, val_braiding, val_smul, val_id,
    val_associator.1, val_associator.2]
  exact (one_mul _).trans ((mul_one _).trans (exch_g₁.trans (mul_one _).symm))

/-- In the pointed model a pair is certain to be found in the vacuum when its charges are inverse
to each other and certain not to be otherwise, also along a curve that another anyon crosses:
with charges `2, 1, 3` the braid `σ₀σ₁` makes the curve of the first two points one of the last
two, and its inverse one of the first and the last. -/
theorem pointedModel_curveProj :
    curveProj (SimpleClass.mk (δ 1)) (1, (0 : Fin (2 - 1))) (lines ![g₁, g₁⁻¹]) = 𝟙 _ ∧
      curveProj (SimpleClass.mk (δ 1)) (1, (0 : Fin (2 - 1))) (lines ![g₁, g₁]) = 0 ∧
      curveProj (SimpleClass.mk (δ 1)) (BraidGroup.σ 0 * BraidGroup.σ 1, (0 : Fin (3 - 1)))
        (lines ![g₁ ^ 2, g₁, g₁⁻¹]) = 𝟙 _ ∧
      curveProj (SimpleClass.mk (δ 1)) ((BraidGroup.σ 0 * BraidGroup.σ 1)⁻¹, (0 : Fin (3 - 1)))
        (lines ![g₁ ^ 2, g₁, g₁⁻¹]) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [curveProj_lines] <;>
    simp only [map_mul, map_inv, map_one, BraidGroup.toPerm, BraidGroup.lift_σ]
  · exact if_pos (by decide)
  · exact if_neg (by decide)
  · exact if_pos (by decide)
  · exact if_neg (by decide)

/-- On a line of lines the standard projection asks the charge of the two points at its places
alone: with charges `2, 2, 1, 3` the last pair is in the vacuum and the middle one is not, and a
vacuum pair stays one whatever stands beside it, also when the total charge is not the vacuum. -/
theorem pointedModel_adjacentProj :
    adjacentProj (SimpleClass.mk (δ 1)) 2 [δ (g₁ ^ 2), δ (g₁ ^ 2), δ g₁, δ g₁⁻¹] = 𝟙 _ ∧
      adjacentProj (SimpleClass.mk (δ 1)) 1 [δ (g₁ ^ 2), δ (g₁ ^ 2), δ g₁, δ g₁⁻¹] = 0 ∧
      adjacentProj (SimpleClass.mk (δ 1)) 0 [δ g₁, δ g₁⁻¹, δ (g₁ ^ 2)] = 𝟙 _ ∧
      adjacentProj (SimpleClass.mk (δ (g₁ ^ 2))) 0 [δ g₁, δ g₁] = 𝟙 _ := by
  refine ⟨(adjacentProj_lines 1 2 [g₁ ^ 2, g₁ ^ 2, g₁, g₁⁻¹] (by decide)).trans ?_,
    (adjacentProj_lines 1 1 [g₁ ^ 2, g₁ ^ 2, g₁, g₁⁻¹] (by decide)).trans ?_,
    (adjacentProj_lines 1 0 [g₁, g₁⁻¹, g₁ ^ 2] (by decide)).trans ?_,
    (adjacentProj_lines (g₁ ^ 2) 0 [g₁, g₁] (by decide)).trans ?_⟩
  · exact if_pos (by decide)
  · exact if_neg (by decide)
  · exact if_pos (by decide)
  · exact if_pos (by decide)

/-- There is a curve around every two of three points, also around the outer two: braids that
permute the points are needed. -/
theorem pairCurve_outer :
    ∃ γ : PairCurve 3, ({BraidGroup.toPerm 3 γ.1 ⟨γ.2.val, by omega⟩,
      BraidGroup.toPerm 3 γ.1 ⟨γ.2.val + 1, by omega⟩} : Finset (Fin 3)) = {0, 2} := by
  refine ⟨((BraidGroup.σ (1 : Fin (3 - 1)), (0 : Fin (3 - 1)))), ?_⟩
  simp only [BraidGroup.toPerm, BraidGroup.lift_σ]
  decide

/-- Two points have exactly one adjacent pair. -/
theorem pairCurve_two : Nonempty (PairCurve 2) :=
  ⟨((1, 0) : BraidGroup 2 × Fin (2 - 1))⟩

/-- One point has no pairwise measurement. -/
theorem pairCurve_one : IsEmpty (PairCurve 1) :=
  ⟨fun γ => γ.2.elim0⟩

end Model

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- A state of several anyons has any total charge that they can fuse to, not just a charge of
the whole: the sum of two Fibonacci anyons has a non-zero state. -/
theorem fibonacci_totalState_biprod : ∀ X : Fib complexDatum,
    (∃ f : Fib.obj complexDatum 1 ⟶ X, f ≠ 0) → Nontrivial (TotalState X) := by
  classical
  rintro X ⟨f, hf⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (Fib.obj complexDatum 1)
  refine ⟨⟨0, Pi.single (SimpleClass.mk (Fib.obj complexDatum 1)) (e.hom ≫ f), fun h => hf ?_⟩⟩
  have h' := congrFun h (SimpleClass.mk (Fib.obj complexDatum 1))
  rw [Pi.single_eq_same, Pi.zero_apply] at h'
  rw [← Category.id_comp f, ← e.inv_hom_id, Category.assoc, ← h', Limits.comp_zero]

/-- The sum of the vacuum and a Fibonacci anyon has a unit state with a non-zero component in
both sectors. -/
theorem fibonacci_totalState_superposition :
    ∃ (X : Fib complexDatum) (Φ : TotalState X),
      Φ (SimpleClass.unit ℂ (Fib complexDatum)) ≠ 0 ∧
        Φ (SimpleClass.mk (Fib.obj complexDatum 1)) ≠ 0 ∧ totalNormSq Φ = 1 := by
  have := Limits.hasBinaryBiproducts_of_finite_biproducts (Fib complexDatum)
  let u := (SimpleClass.unit ℂ (Fib complexDatum)).out
  let t := (SimpleClass.mk (Fib.obj complexDatum 1)).out
  have hu : (Limits.biprod.inl : u ⟶ u ⊞ t) ≠ 0 := fun h0 => id_nonzero u <| by
    rw [← Limits.biprod.inl_fst (X := u) (Y := t), h0, Limits.zero_comp]
  have ht : (Limits.biprod.inr : t ⟶ u ⊞ t) ≠ 0 := fun h0 => id_nonzero t <| by
    rw [← Limits.biprod.inr_snd (X := u) (Y := t), h0, Limits.zero_comp]
  exact ⟨_, exists_unit_superposition Fib.tau_ne_unit hu ht⟩

end Fibonacci

section TotalStateSum

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {X : C}

omit [DaggerCategory C] [IsCStarFusion C] in
open Classical in
/-- The states with all total charges are a finite direct sum: a fusion category has finitely
many charges, and every family of states is the sum of its sectors. -/
theorem totalState_finite_sum (Φ : TotalState X) :
    Finite (SimpleClass C) ∧ ∀ [Fintype (SimpleClass C)],
      ∑ c, (Pi.single c (Φ c) : TotalState X) = Φ :=
  ⟨SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C), Finset.univ_sum_single Φ⟩

omit [IsCStarFusion C] in
/-- A basis of the states with all total charges is given by the summands of an orthogonal
decomposition of the anyons into simple charges: one for each summand, none for the others. -/
theorem finrank_totalState (d : IsometricDecomposition X) :
    Module.finrank ℂ (TotalState X) = Nat.card d.J := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have := d.fintype
  have hfin : ∀ c : SimpleClass C, Module.Finite ℂ (c.out ⟶ X) := fun c =>
    IsLocallyFinite.finite_hom c.out X
  rw [Module.finrank_pi_fintype]
  simp_rw [← IsometricDecomposition.card_cls d]
  simp only [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv d.cls)]

/-- Anyons that make up a non-zero object have a state of some total charge, and no others do. -/
theorem subsingleton_totalState_iff : Subsingleton (TotalState X) ↔ 𝟙 X = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨fun Φ Ψ => funext fun c => ?_⟩⟩
  · classical
    obtain ⟨d⟩ := nonempty_isometricDecomposition X
    refine d.hom_ext fun i => ?_
    have h0 := congrFun (Subsingleton.elim (Pi.single (d.cls i) (d.v i) : TotalState X) 0) (d.cls i)
    rw [Pi.single_eq_same] at h0
    rw [h0, Pi.zero_apply, Limits.zero_comp, Limits.zero_comp]
  · rw [← Category.comp_id (Φ c), ← Category.comp_id (Ψ c), h, Limits.comp_zero, Limits.comp_zero]

/-- Anyons that make up a non-zero object have a unit state. -/
theorem exists_totalNormSq_eq_one (hX : 𝟙 X ≠ 0) : ∃ Φ : TotalState X, totalNormSq Φ = 1 := by
  classical
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  obtain ⟨i⟩ : Nonempty d.J := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hX (d.sum_dagger_comp.symm.trans (Finset.sum_of_isEmpty _))
  refine ⟨Pi.single (d.cls i) (d.v i), (totalNormSq_single _ _).trans ?_⟩
  rw [stateNormSq, stateInner, daggerInner, d.comp_dagger_self,
    endScalar_id (k := ℂ) (id_nonzero _), Complex.one_re]

/-- A single anyon has one unit state up to a phase: any two of them differ by an endomorphism of
the anyon. -/
theorem exists_applyTotal_eq_of_simple [Simple X] (Φ Ψ : TotalState X) (hΦ : totalNormSq Φ = 1) :
    ∃ f : X ⟶ X, applyTotal f Φ = Ψ := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have h0 : ∀ (Θ : TotalState X) (d : SimpleClass C), d ≠ SimpleClass.mk X → Θ d = 0 :=
    fun Θ d hd => by
      rw [← Category.comp_id (Θ d), ← e.inv_hom_id, ← Category.assoc,
        hom_eq_zero_of_ne ℂ hd (Θ d ≫ e.inv), Limits.zero_comp]
  have hne : Φ (SimpleClass.mk X) ≠ 0 := fun h => by
    have hz : Φ = 0 := funext fun d => by
      by_cases hd : d = SimpleClass.mk X
      · rw [hd, h]; rfl
      · exact h0 Φ d hd
    rw [(totalNormSq_laws 1 Φ).2.1.2 hz] at hΦ
    exact zero_ne_one hΦ
  obtain ⟨z, -, hz⟩ := exists_smul_isometry_of_ne_zero hne
  refine ⟨z • dagger (z • Φ (SimpleClass.mk X)) ≫ Ψ (SimpleClass.mk X), funext fun d => ?_⟩
  by_cases hd : d = SimpleClass.mk X
  · subst hd
    rw [applyTotal, Linear.comp_smul, ← Linear.smul_comp, ← Category.assoc, hz, Category.id_comp]
  · rw [applyTotal, h0 Φ d hd, h0 Ψ d hd, Limits.zero_comp]

/-- The choice of the representative of a class does not matter: for any simple object `t` of the
class `c` the states of total charge `t` correspond linearly to the `c`-sector, with equal inner
products and norms. -/
theorem totalState_representative (c : SimpleClass C) {t : C} [Simple t] (e : t ≅ c.out) :
    ∃ L : (t ⟶ X) ≃ₗ[ℂ] (c.out ⟶ X), ∀ f g : t ⟶ X,
      stateInner (L f) (L g) = stateInner f g ∧ stateNormSq (L f) = stateNormSq f := by
  have he : e.hom ≠ 0 := fun h => id_nonzero t (by rw [← e.hom_inv_id, h, Limits.zero_comp])
  obtain ⟨z, hz, hu⟩ := exists_smul_isometry_of_ne_zero he
  have hinv : dagger (z • e.hom) ≫ (z • e.hom) = 𝟙 c.out := by
    have h1 : (z⁻¹ • e.inv) ≫ (z • e.hom) = 𝟙 c.out := by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hz, one_smul,
        e.inv_hom_id]
    have h2 : z⁻¹ • e.inv = dagger (z • e.hom) := by
      rw [← Category.comp_id (z⁻¹ • e.inv), ← hu, ← Category.assoc, h1, Category.id_comp]
    rwa [← h2]
  let L : (t ⟶ X) ≃ₗ[ℂ] (c.out ⟶ X) :=
    { toFun := fun g => dagger (z • e.hom) ≫ g
      map_add' := fun g h => Preadditive.comp_add _ _ _ _ g h
      map_smul' := fun r g => Linear.comp_smul _ _ _ _ r g
      invFun := fun g => (z • e.hom) ≫ g
      left_inv := fun g => by
        change (z • e.hom) ≫ dagger (z • e.hom) ≫ g = g
        rw [← Category.assoc, hu, Category.id_comp]
      right_inv := fun g => by
        change dagger (z • e.hom) ≫ (z • e.hom) ≫ g = g
        rw [← Category.assoc, hinv, Category.id_comp] }
  have key : ∀ f g : t ⟶ X, stateInner (L f) (L g) = stateInner f g := fun f g => by
    apply smul_id_injective ℂ (id_nonzero c.out)
    change daggerInner (L g) (L f) • 𝟙 c.out = daggerInner g f • 𝟙 c.out
    rw [← comp_dagger_eq_daggerInner_smul]
    change (dagger (z • e.hom) ≫ g) ≫ dagger (dagger (z • e.hom) ≫ f) = _
    rw [dagger_comp, dagger_dagger, Category.assoc, ← Category.assoc g,
      comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hinv]
  exact ⟨L, fun f g => ⟨key f g, congrArg Complex.re (key f f)⟩⟩

end TotalStateSum

section Born

open TensorCat.Measurement (atFirst pairFirst)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- With an anyon `a` in front of a vacuum pair `a*`, `a`, the first two are found in the vacuum
with probability `1/d²`. -/
theorem stateNormSq_adjacentProj_pair (p : UnitaryDual a) {t : C} [Simple t] {ψ : t ⟶ a}
    (hψ : IsUnitState ψ) :
    stateNormSq ((ψ ≫ ((ρ_ a).inv ≫ a ◁ p.unitPair') ≫ a ◁ p.dual ◁ (ρ_ a).inv) ≫
      adjacentProj (SimpleClass.unit ℂ C) 0 [a, p.dual, a]) = 1 / p.dim ^ 2 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hadj : a ◁ p.dual ◁ (ρ_ a).inv ≫
      atFirst (chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual)) (a ⊗ 𝟙_ C) =
      atFirst (chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual)) a ≫ a ◁ p.dual ◁ (ρ_ a).inv :=
    TensorCat.Measurement.atFirst_naturality _ _
  have h := congrArg dagger ((pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans
    p.unitPair_snake)
  rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_ofReal] at h
  have h1 : ((ψ ≫ ((ρ_ a).inv ≫ a ◁ p.unitPair') ≫ a ◁ p.dual ◁ (ρ_ a).inv) ≫
      adjacentProj (SimpleClass.unit ℂ C) 0 [a, p.dual, a]) =
      ((p.dim⁻¹ : ℝ) : ℂ) • ((ψ ≫ pairFirst p.unitPair a) ≫ a ◁ p.dual ◁ (ρ_ a).inv) := by
    change (ψ ≫ _ ≫ _) ≫ atFirst _ (a ⊗ 𝟙_ C) = _
    rw [Category.assoc, Category.assoc, hadj, atFirst_chargeProj_unit p]
    simp only [← Category.assoc]
    rw [Category.assoc ψ, Category.assoc ψ, h, Linear.comp_smul, Category.comp_id]
    simp only [Linear.smul_comp, Category.assoc]
  refine (congrArg stateNormSq h1).trans ((Anyon.stateNormSq_smul _ _).trans ?_)
  refine (congrArg (‖((p.dim⁻¹ : ℝ) : ℂ)‖ ^ 2 * ·) ((stateNormSq_comp_isometry _
    (whiskerLeft_isometry (whiskerLeft_isometry (by
      rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.inv_hom_id]) _) _)).trans
    ((stateNormSq_comp_isometry _ (pairFirst_isometry p.unitPair_isometry a)).trans hψ))).trans ?_
  rw [mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, one_div]

end Born

section FibonacciBorn

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- For three Fibonacci anyons with the last two in the vacuum the first two are found in the
vacuum with probability `|F₀₀|²`: the F-symbol is `1/d` for `d = φ = 2 cos (π/5)`. -/
theorem fibonacci_adjacentProj_born : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    stateNormSq ((𝟙 (Fib.obj complexDatum 1) ≫ ((ρ_ (Fib.obj complexDatum 1)).inv ≫
          Fib.obj complexDatum 1 ◁ p.unitPair') ≫
        Fib.obj complexDatum 1 ◁ p.dual ◁ (ρ_ (Fib.obj complexDatum 1)).inv) ≫
      adjacentProj (SimpleClass.unit ℂ _) 0 [Fib.obj complexDatum 1, p.dual, Fib.obj complexDatum 1]) =
        ‖complexDatum.a‖ ^ 2 ∧
      p.dim = Real.goldenRatio ∧ p.dim = 2 * Real.cos (Real.pi / 5) := fun p => by
  have hd : p.dim = Real.goldenRatio := by
    rw [p.dim_eq_fpDim]
    exact GrothendieckRing.perronEigenvalue_mk_fib_one complexDatum
  refine ⟨?_, hd, ?_⟩
  · have hψ : IsUnitState (𝟙 (Fib.obj complexDatum 1)) := by
      rw [IsUnitState, stateNormSq, stateInner, daggerInner, DaggerCategory.dagger_id,
        Category.id_comp, endScalar_id (k := ℂ) (id_nonzero _), Complex.one_re]
    rw [stateNormSq_adjacentProj_pair p hψ, hd, complexDatum_a, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have h : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
      rw [div_eq_iff Real.goldenRatio_ne_zero]
      linear_combination -Real.goldenRatio_sq
    rw [← h, one_div_pow]
  · rw [hd, Real.cos_pi_div_five, Real.goldenRatio]
    ring

end FibonacciBorn

end Anyon.PointsSanity
