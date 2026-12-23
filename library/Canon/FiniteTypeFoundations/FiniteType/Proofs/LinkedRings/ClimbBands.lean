/-
The clasp of the first band with the last one, as a pure braid.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandTransport
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BraidMaps
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LinkedStrands

/-!
# A band climbing past others

The climb of a band past the bands before it is a positive crossing.  The clasp of the first band
with the last one, carried past those between, is a conjugate of a square of a generator by a
climb, and a braid which avoids the last band is a braid beside it.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_claspEnds`: the clasp of the ends.
* `FiniteTypeFoundations.LinkedRings.braidMap_climb`: the climb of the last band.
-/

open CategoryTheory MonoidalCategory Braid
open FiniteTypeFoundations.PureBraid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossings `i + r - 1, …, i`, all positive. -/
def climbWord (i : ℕ) : ℕ → List (ℕ × Bool)
  | 0 => []
  | r + 1 => (i + r, true) :: climbWord i r

/-- The last crossing of a climb. -/
theorem climbWord_succ (i : ℕ) : ∀ r, climbWord i (r + 1) = climbWord (i + 1) r ++ [(i, true)]
  | 0 => rfl
  | r + 1 => by
    rw [climbWord, climbWord_succ i r, climbWord, List.cons_append,
      show i + (r + 1) = i + 1 + r by omega]

/-- A climb further right. -/
theorem climbWord_shift (i : ℕ) : ∀ r, climbWord i r = shiftBy i (climbWord 0 r)
  | 0 => rfl
  | r + 1 => by
    rw [climbWord, climbWord, climbWord_shift i r]
    simp [shiftBy, Nat.add_comm]

/-- The climb is the word of the braid `climb`. -/
theorem exists_climb (n i : ℕ) : ∀ r, i + r < n → ∃ v : List (Fin (n - 1) × Bool),
    positions v = climbWord i r ∧ BraidGroup.mk n (FreeGroup.mk v) = climb n i r
  | 0, _ => ⟨[], rfl, map_one _⟩
  | r + 1, h => by
    obtain ⟨v, hv, hmk⟩ := exists_climb n i r (by omega)
    refine ⟨v ++ [(⟨i + r, by omega⟩, true)], ?_, ?_⟩
    · rw [climbWord, ← hv]
      simp [positions]
    · rw [← FreeGroup.mul_mk, map_mul, hmk, climb, Combing.gen_of_lt (show i + r < n - 1 by omega)]
      congr 1

private theorem climb_aux {b m Q R A T : C} (i : Q ⊗ (m ⊗ R) ≅ A) (j : Q ⊗ R ≅ T) :
    ((b ◁ (λ_ A).inv ≫ (α_ b (𝟙_ C) A).inv) ≫
      (b ⊗ 𝟙_ C) ◁ (i.inv ≫ (α_ Q m R).inv ≫ (β_ Q m).hom ▷ R ≫ (α_ m Q R).hom ≫ m ◁ j.hom) ≫
        ((α_ b (𝟙_ C) (m ⊗ T)).hom ≫ b ◁ (λ_ (m ⊗ T)).hom)) ≫
      ((α_ b m T).inv ≫ (β_ b m).hom ▷ T ≫ (α_ m b T).hom) ≫ 𝟙 (m ⊗ (b ⊗ T)) =
    (b ◁ i.inv ≫ (α_ b Q (m ⊗ R)).inv) ≫ (α_ (b ⊗ Q) m R).inv ≫ (β_ (b ⊗ Q) m).hom ▷ R ≫
      (α_ m (b ⊗ Q) R).hom ≫ m ◁ ((α_ b Q R).hom ≫ b ◁ j.hom) := by
  simp only [BraidedCategory.braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ b ◁ i.inv ⊗≫ b ◁ (β_ Q m).hom ▷ R ⊗≫
        ((b ⊗ m) ◁ j.hom ≫ (β_ b m).hom ▷ T) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The climb of a band past a block before it. -/
theorem crossTo_climbWord : ∀ (O : List C) (m : C) (S : List C),
    crossTo (climbWord 0 O.length) (O ++ m :: S) = ⟨m :: (O ++ S),
      (appendIso O (m :: S)).inv ≫ (skipIso false O S m).hom⟩
  | [], m, S => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show 𝟙 (m ⊗ prodList S) = (λ_ (m ⊗ prodList S)).inv ≫
      (skipIso false ([] : List C) S m).hom
    rw [skipIso_hom]
    show _ = (λ_ (m ⊗ prodList S)).inv ≫ (α_ (𝟙_ C) m (prodList S)).inv ≫
      (β_ (𝟙_ C) m).hom ▷ prodList S ≫ (α_ m (𝟙_ C) (prodList S)).hom ≫
        m ◁ (λ_ (prodList S)).hom
    rw [braiding_tensorUnit_left]
    monoidal
  | b :: O, m, S => by
    rw [List.length_cons, climbWord_succ, climbWord_shift, crossTo_append]
    have h := (crossTo_shiftBy [b] (climbWord 0 O.length) (O ++ m :: S)).trans
      (congrArg (preTo [b]) (crossTo_climbWord O m S))
    have k := congrArg (fun y : Σ M : List C, prodList (b :: (O ++ m :: S)) ⟶ prodList M =>
      afterTo y.2 (crossTo [(0, true)] y.1)) h
    refine k.trans (Sigma.ext rfl (heq_of_eq ?_))
    show ((b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫
        (b ⊗ 𝟙_ C) ◁ ((appendIso O (m :: S)).inv ≫ (skipIso false O S m).hom) ≫
          ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) ≫
        ((α_ b m (prodList (O ++ S))).inv ≫ (β_ b m).hom ▷ prodList (O ++ S) ≫
          (α_ m b (prodList (O ++ S))).hom) ≫ 𝟙 (m ⊗ (b ⊗ prodList (O ++ S))) =
      (b ◁ (appendIso O (m :: S)).inv ≫ (α_ b (prodList O) (m ⊗ prodList S)).inv) ≫
        (skipIso false (b :: O) S m).hom
    rw [skipIso_hom, skipIso_hom]
    show ((b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫
        (b ⊗ 𝟙_ C) ◁ ((appendIso O (m :: S)).inv ≫ (α_ (prodList O) m (prodList S)).inv ≫
          (β_ (prodList O) m).hom ▷ prodList S ≫ (α_ m (prodList O) (prodList S)).hom ≫
            m ◁ (appendIso O S).hom) ≫
          ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) ≫
        ((α_ b m (prodList (O ++ S))).inv ≫ (β_ b m).hom ▷ prodList (O ++ S) ≫
          (α_ m b (prodList (O ++ S))).hom) ≫ 𝟙 (m ⊗ (b ⊗ prodList (O ++ S))) =
      (b ◁ (appendIso O (m :: S)).inv ≫ (α_ b (prodList O) (m ⊗ prodList S)).inv) ≫
        (α_ (b ⊗ prodList O) m (prodList S)).inv ≫
          (β_ (b ⊗ prodList O) m).hom ▷ prodList S ≫
            (α_ m (b ⊗ prodList O) (prodList S)).hom ≫
              m ◁ ((α_ b (prodList O) (prodList S)).hom ≫ b ◁ (appendIso O S).hom)
    exact climb_aux (appendIso O (m :: S)) (appendIso O S)

/-- The climb of the last band. -/
theorem crossTo_climbWord_last : ∀ (R : List C) (m : C),
    crossTo (climbWord 0 R.length) (R ++ [m]) =
      ⟨m :: R, (lastIso R m).hom ≫ (β_ (prodList R) m).hom⟩
  | [], m => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show 𝟙 (m ⊗ 𝟙_ C) = ((ρ_ m).hom ≫ (λ_ m).inv) ≫ (β_ (𝟙_ C) m).hom
    rw [braiding_tensorUnit_left]
    simp
  | b :: R, m => by
    rw [List.length_cons, climbWord_succ, climbWord_shift, crossTo_append]
    have h := (crossTo_shiftBy [b] (climbWord 0 R.length) (R ++ [m])).trans
      (congrArg (preTo [b]) (crossTo_climbWord_last R m))
    have k := congrArg (fun y : Σ M : List C, prodList (b :: (R ++ [m])) ⟶ prodList M =>
      afterTo y.2 (crossTo [(0, true)] y.1)) h
    refine k.trans (Sigma.ext rfl (heq_of_eq ?_))
    show ((b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫
        (b ⊗ 𝟙_ C) ◁ ((lastIso R m).hom ≫ (β_ (prodList R) m).hom) ≫
          ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) ≫
        ((α_ b m (prodList R)).inv ≫ (β_ b m).hom ▷ prodList R ≫
          (α_ m b (prodList R)).hom) ≫ 𝟙 (m ⊗ (b ⊗ prodList R)) =
      (b ◁ (lastIso R m).hom ≫ (α_ b (prodList R) m).inv) ≫ (β_ (b ⊗ prodList R) m).hom
    simp only [BraidedCategory.braiding_tensor_left_hom]
    monoidal

/-- **The climb carries the bands with the marked one last to those with it third.** -/
theorem braidMap_climb (a b m : C) (R : List C) {n : ℕ}
    (hL : (a :: b :: (R ++ [m])).length = n) (hM : (a :: b :: m :: R).length = n)
    (w z : ↥(PureBraidGroup n)) (h : climb n 2 R.length * w.1 = z.1 * climb n 2 R.length) :
    a ◁ b ◁ ((lastIso R m).hom ≫ (β_ (prodList R) m).hom) ≫
        braidMap (a :: b :: m :: R) hM z =
      braidMap (a :: b :: (R ++ [m])) hL w ≫
        a ◁ b ◁ ((lastIso R m).hom ≫ (β_ (prodList R) m).hom) := by
  obtain ⟨v, hv, hmk⟩ := exists_climb n 2 R.length (by simp at hM; omega)
  refine bandsHom_conj hL hM (vg := v) ?_ (hmk ▸ h)
  rw [hv, climbWord_shift]
  refine (crossTo_shiftBy [a, b] (climbWord 0 R.length) (R ++ [m])).trans
    ((congrArg (preTo [a, b]) (crossTo_climbWord_last R m)).trans (Sigma.ext rfl (heq_of_eq ?_)))
  show (a ◁ (b ◁ (λ_ _).inv ≫ (α_ b (𝟙_ C) _).inv) ≫ (α_ a (b ⊗ 𝟙_ C) _).inv) ≫
      (a ⊗ (b ⊗ 𝟙_ C)) ◁ ((lastIso R m).hom ≫ (β_ (prodList R) m).hom) ≫
        ((α_ a (b ⊗ 𝟙_ C) _).hom ≫ a ◁ ((α_ b (𝟙_ C) _).hom ≫ b ◁ (λ_ _).hom)) = _
  monoidal

/-- **The clasp of the first band with the last one.** -/
theorem exists_claspEnds (O : List C) {n : ℕ} (hn : O.length + 2 = n) (τ : Bool) :
    ∃ x : ↥(PureBraidGroup n),
      x.1 = climb n 0 O.length * (bif τ then Combing.gen n O.length ^ 2
          else (Combing.gen n O.length ^ 2)⁻¹) * (climb n 0 O.length)⁻¹ ∧
      ∀ l m : C, braidMap (l :: (O ++ [m])) (by simp; omega) x =
        (skipIso false O [m] l).inv ≫ prodList O ◁ (l ◁ (ρ_ m).hom ≫ clasp τ l m ≫
          l ◁ (ρ_ m).inv) ≫ (skipIso false O [m] l).hom := by
  subst hn
  set r := O.length
  have hr : r < r + 2 - 1 := by omega
  let c : Fin (r + 2 - 1) × Bool := (⟨r, hr⟩, τ)
  obtain ⟨vh, hvh, hmkh⟩ := exists_climb (r + 2) 0 r (by omega)
  have hc : BraidGroup.mk (r + 2) (FreeGroup.mk [c, c]) =
      bif τ then Combing.gen (r + 2) r ^ 2 else (Combing.gen (r + 2) r ^ 2)⁻¹ := by
    rw [BraidGroup.mk_mk_eq_prod, Combing.gen_of_lt hr]
    cases τ <;> simp [c, pow_two]
  have hcp : BraidGroup.mk (r + 2) (FreeGroup.mk [c, c]) ∈ PureBraidGroup (r + 2) := by
    rw [hc, Combing.gen_of_lt hr]
    cases τ
    · exact inv_mem (PureBraidGroup.σ_sq_mem _)
    · exact PureBraidGroup.σ_sq_mem _
  have hxp : climb (r + 2) 0 r * BraidGroup.mk (r + 2) (FreeGroup.mk [c, c]) *
      (climb (r + 2) 0 r)⁻¹ ∈ PureBraidGroup (r + 2) := by
    rw [PureBraidGroup.mem_iff, map_mul, map_mul, map_inv, PureBraidGroup.mem_iff.1 hcp, mul_one,
      mul_inv_cancel]
  refine ⟨⟨_, hxp⟩, by rw [← hc], fun l m => ?_⟩
  have hlen : (O ++ [l, m]).length = r + 2 := by simp [r]
  have hκ : crossTo (positions vh) (O ++ [l, m]) =
      ⟨l :: (O ++ [m]), (appendIso O [l, m]).inv ≫ (skipIso false O [m] l).hom⟩ := by
    rw [hvh]; exact crossTo_climbWord O l [m]
  have h := bandsHom_conj hlen (by simp [r]) hκ (w := ⟨_, hcp⟩) (z := ⟨_, hxp⟩) (by
    rw [hmkh]
    show climb (r + 2) 0 r * BraidGroup.mk (r + 2) (FreeGroup.mk [c, c]) =
      climb (r + 2) 0 r * BraidGroup.mk (r + 2) (FreeGroup.mk [c, c]) *
        (climb (r + 2) 0 r)⁻¹ * climb (r + 2) 0 r
    rw [inv_mul_cancel_right])
  rw [bandsHom_mk] at h
  have hw : wordMap (positions [c, c]) (O ++ [l, m]) = (appendIso O [l, m]).inv ≫
      prodList O ◁ (l ◁ (ρ_ m).hom ≫ clasp τ l m ≫ l ◁ (ρ_ m).inv) ≫
        (appendIso O [l, m]).hom := by
    have e : positions [c, c] = shiftBy O.length [(0, τ), (0, τ)] := by
      simp [positions, shiftBy, c, r]
    refine wordMap_eq ?_
    rw [e]
    refine (crossTo_shiftBy O [(0, τ), (0, τ)] [l, m]).trans (Sigma.ext rfl (heq_of_eq ?_))
    show (appendIso O [l, m]).inv ≫ prodList O ◁
      (((α_ l m (𝟙_ C)).inv ≫ crossPair τ l m ▷ 𝟙_ C ≫ (α_ m l (𝟙_ C)).hom) ≫
        ((α_ m l (𝟙_ C)).inv ≫ crossPair τ m l ▷ 𝟙_ C ≫ (α_ l m (𝟙_ C)).hom) ≫
          𝟙 (l ⊗ (m ⊗ 𝟙_ C))) ≫ (appendIso O [l, m]).hom = _
    congr 2
    congr 1
    cases τ <;> simp only [crossPair, clasp, Pivotal.monodromy, Bool.false_eq_true, if_false,
      if_true] <;> monoidal
  rw [hw] at h
  have go : ∀ {P M : C} (i : P ⟶ M) (j : M ⟶ P) (K : M ≅ prodList (l :: (O ++ [m])))
      (Z : M ⟶ M) (B : prodList (l :: (O ++ [m])) ⟶ prodList (l :: (O ++ [m]))),
      j ≫ i = 𝟙 M → (i ≫ K.hom) ≫ B = (i ≫ Z ≫ j) ≫ i ≫ K.hom → B = K.inv ≫ Z ≫ K.hom := by
    intro P M i j K Z B h₁ h₂
    have h₃ := congrArg (fun y => j ≫ y) h₂
    simp only [Category.assoc, reassoc_of% h₁] at h₃
    rw [← h₃, Iso.inv_hom_id_assoc]
  exact go _ (appendIso O [l, m]).hom (skipIso false O [m] l) _ _ (Iso.hom_inv_id _) h

/-- A braid which avoids the last band. -/
theorem braidMap_inclSucc {n : ℕ} (L : List C) (hL : L.length = n) (m : C)
    (e : ↥(PureBraidGroup n)) :
    braidMap (L ++ [m]) (by simp [hL]) (PureBraidGroup.inclSucc n e) =
      (appendIso L [m]).inv ≫ braidMap L hL e ▷ prodList [m] ≫ (appendIso L [m]).hom := by
  obtain ⟨e, he⟩ := e
  obtain ⟨ve, rfl⟩ : ∃ v, BraidGroup.mk n (FreeGroup.mk v) = e := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n e
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  let v' : List (Fin (n + 1 - 1) × Bool) := ve.map fun c => (⟨c.1.val, by omega⟩, c.2)
  have hmk : BraidGroup.mk (n + 1) (FreeGroup.mk v') =
      BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk ve)) := by
    rw [BraidGroup.mk_mk_eq_prod, BraidGroup.mk_mk_eq_prod, map_list_prod, List.map_map,
      List.map_map]
    congr 1
    refine List.map_congr_left ?_
    rintro ⟨i, b⟩ -
    cases b <;> simp [BraidGroup.inclSucc]
  have hv' : BraidGroup.mk (n + 1) (FreeGroup.mk v') ∈ PureBraidGroup (n + 1) :=
    hmk ▸ (PureBraidGroup.inclSucc n ⟨_, he⟩).2
  rw [show PureBraidGroup.inclSucc n ⟨_, he⟩ = ⟨_, hv'⟩ from Subtype.ext hmk.symm]
  simp only [braidMap, bandsHom_mk]
  refine wordMap_eq ?_
  rw [show positions v' = positions ve by
      simp [positions, v', List.map_reverse, Function.comp_def],
    crossTo_appendTo [m] _ L fun c hc => ?_,
    crossTo_eq_wordMap (permuteBy_positions_of_mem he hL)]
  · rfl
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
    have := a.1.isLt
    show a.1.val + 1 < L.length
    omega

end FiniteTypeFoundations.LinkedRings

end
