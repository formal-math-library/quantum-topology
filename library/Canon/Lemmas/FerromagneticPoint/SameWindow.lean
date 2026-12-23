/-
The same window in another network.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess
import Canon.Lemmas.FerromagneticPoint.Rectangles

/-!
# The same window in another network

What the bonds in a window tell does not depend on the network outside the window.  So a rectangle
tells the same on all tori into which it fits.

## Main definitions

* `ComparisonTheorems.RandomBond.exchange`: two functions are exchanged along an injection.

## Main results

* `ComparisonTheorems.RandomBond.noiseMean_comp_of_injOn`: the law of the wrong bonds in a window.
* `ComparisonTheorems.RandomBond.Tells.transfer`: the same window in another network.
* `ComparisonTheorems.RandomBond.RectTells.transfer`: the same rectangle on another torus.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Exchange

variable {X Y α : Type*} {ψ : Y → X} {S : Set Y}

/-- Two functions on `X` and `Y` are exchanged along a map of a part `S` of `Y` into `X`. -/
noncomputable def exchange (ψ : Y → X) (S : Set Y) (z : (X → α) × (Y → α)) : (X → α) × (Y → α) :=
  (Function.extend (S.domRestrict ψ) (S.domRestrict z.2) z.1, S.piecewise (z.1 ∘ ψ) z.2)

/-- The new value at the image of a point. -/
theorem exchange_fst_apply (hψ : Set.InjOn ψ S) (z : (X → α) × (Y → α)) {y : Y} (hy : y ∈ S) :
    (exchange ψ S z).1 (ψ y) = z.2 y :=
  hψ.injective.extend_apply _ _ ⟨y, hy⟩

/-- Values that are not exchanged. -/
theorem exchange_fst_apply_of_notMem (z : (X → α) × (Y → α)) {x : X} (hx : x ∉ ψ '' S) :
    (exchange ψ S z).1 x = z.1 x :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx ⟨y, y.2, hy⟩

/-- The new value at a point that is mapped. -/
theorem exchange_snd_apply (z : (X → α) × (Y → α)) {y : Y} (hy : y ∈ S) :
    (exchange ψ S z).2 y = z.1 (ψ y) :=
  Set.piecewise_eq_of_mem S _ _ hy

/-- Values that are not exchanged. -/
theorem exchange_snd_apply_of_notMem (z : (X → α) × (Y → α)) {y : Y} (hy : y ∉ S) :
    (exchange ψ S z).2 y = z.2 y :=
  Set.piecewise_eq_of_notMem S _ _ hy

/-- Exchanging twice. -/
theorem exchange_involutive (hψ : Set.InjOn ψ S) :
    Function.Involutive (exchange ψ S (α := α)) := fun z => by
  refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
  · by_cases h : x ∈ ψ '' S
    · obtain ⟨y, hy, rfl⟩ := h
      rw [exchange_fst_apply hψ _ hy, exchange_snd_apply _ hy]
    · rw [exchange_fst_apply_of_notMem _ h, exchange_fst_apply_of_notMem _ h]
  · by_cases hy : y ∈ S
    · rw [exchange_snd_apply _ hy, exchange_fst_apply hψ _ hy]
    · rw [exchange_snd_apply_of_notMem _ hy, exchange_snd_apply_of_notMem _ hy]

/-- Products of weights that agree along the map do not change. -/
theorem prod_exchange [Fintype X] [Fintype Y] {w : X → α → ℝ} {w' : Y → α → ℝ}
    (hψ : Set.InjOn ψ S) (hw : ∀ y ∈ S, w (ψ y) = w' y) (z : (X → α) × (Y → α)) :
    (∏ x, w x ((exchange ψ S z).1 x)) * ∏ y, w' y ((exchange ψ S z).2 y) =
      (∏ x, w x (z.1 x)) * ∏ y, w' y (z.2 y) := by
  have hψ' : Set.InjOn ψ (S.toFinset : Set Y) := by rwa [Set.coe_toFinset]
  have h1 : ∀ f : X → α, ∏ x, w x (f x) =
      (∏ y ∈ S.toFinset, w' y (f (ψ y))) * ∏ x ∈ (S.toFinset.image ψ)ᶜ, w x (f x) := fun f => by
    rw [← prod_mul_prod_compl (S.toFinset.image ψ), prod_image hψ']
    exact congrArg (· * _) (prod_congr rfl fun y hy => by rw [hw y (Set.mem_toFinset.1 hy)])
  have h2 : ∀ f : Y → α, ∏ y, w' y (f y) =
      (∏ y ∈ S.toFinset, w' y (f y)) * ∏ y ∈ S.toFinsetᶜ, w' y (f y) := fun f =>
    (prod_mul_prod_compl _ _).symm
  have h3 : ∏ y ∈ S.toFinset, w' y ((exchange ψ S z).1 (ψ y)) = ∏ y ∈ S.toFinset, w' y (z.2 y) :=
    prod_congr rfl fun y hy => by rw [exchange_fst_apply hψ z (Set.mem_toFinset.1 hy)]
  have h4 : ∏ x ∈ (S.toFinset.image ψ)ᶜ, w x ((exchange ψ S z).1 x) =
      ∏ x ∈ (S.toFinset.image ψ)ᶜ, w x (z.1 x) := prod_congr rfl fun x hx => by
    rw [exchange_fst_apply_of_notMem]
    rintro ⟨y, hy, rfl⟩
    exact mem_compl.1 hx (mem_image_of_mem ψ (Set.mem_toFinset.2 hy))
  have h5 : ∏ y ∈ S.toFinset, w' y ((exchange ψ S z).2 y) = ∏ y ∈ S.toFinset, w' y (z.1 (ψ y)) :=
    prod_congr rfl fun y hy => by rw [exchange_snd_apply z (Set.mem_toFinset.1 hy)]
  have h6 : ∏ y ∈ S.toFinsetᶜ, w' y ((exchange ψ S z).2 y) = ∏ y ∈ S.toFinsetᶜ, w' y (z.2 y) :=
    prod_congr rfl fun y hy => by
      rw [exchange_snd_apply_of_notMem z fun h => mem_compl.1 hy (Set.mem_toFinset.2 h)]
  rw [h1, h1, h2, h2, h3, h4, h5, h6]
  ring

end Exchange

section Network

variable {V E V' E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  {ends : E → V × V} {ends' : E' → V' × V'} {p : E → ℝ} {p' : E' → ℝ} {ψ : E' → E} {φ : V' → V}
  {S : Set E'}

/-- **The law of the wrong bonds in a window** does not depend on the network. -/
theorem noiseMean_comp_of_injOn (hψ : Set.InjOn ψ S) (hp : ∀ e ∈ S, p (ψ e) = p' e)
    {F : (E' → ZMod 2) → ℝ} (hF : DependsOn F S) :
    noiseMean p (fun c => F (c ∘ ψ)) = noiseMean p' F := by
  have h1 : ∀ z : (E → ZMod 2) × (E' → ZMod 2), noise p (exchange ψ S z).1 *
      noise p' (exchange ψ S z).2 = noise p z.1 * noise p' z.2 := fun z =>
    prod_exchange (w := fun e a => if a = 0 then 1 - p e else p e)
      (w' := fun e a => if a = 0 then 1 - p' e else p' e) hψ (fun e he => by simp only [hp e he]) z
  have h2 : ∀ z : (E → ZMod 2) × (E' → ZMod 2), F ((exchange ψ S z).1 ∘ ψ) = F z.2 := fun z =>
    hF fun e he => exchange_fst_apply hψ z he
  have h3 : ∑ z : (E → ZMod 2) × (E' → ZMod 2), noise p z.1 * noise p' z.2 * F (z.1 ∘ ψ) =
      ∑ z : (E → ZMod 2) × (E' → ZMod 2), noise p z.1 * noise p' z.2 * F z.2 :=
    (Fintype.sum_equiv ((exchange_involutive hψ).toPerm _) _ _ fun z => by
      rw [Function.Involutive.coe_toPerm, h1, h2]).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right] at h3
  dsimp only at h3
  calc noiseMean p (fun c => F (c ∘ ψ)) =
      ∑ c, ∑ n, noise p c * noise p' n * F (c ∘ ψ) := sum_congr rfl fun c _ => by
        rw [← sum_mul, ← mul_sum, sum_noise, mul_one]
    _ = _ := h3
    _ = noiseMean p' F := sum_congr rfl fun n _ => by
        rw [← sum_mul, ← sum_mul, sum_noise, one_mul]

/-- **The same window in another network.** -/
theorem Tells.transfer {W A B : Set V} {W' A' B' : Set V'} {ε : ℝ} (h : Tells ends' p' W' A' B' ε)
    (hψ : Set.InjOn ψ (inside ends' W')) (hp : ∀ e ∈ inside ends' W', p (ψ e) = p' e)
    (hends : ∀ e ∈ inside ends' W', ends (ψ e) = Prod.map φ φ (ends' e) ∨
      ends (ψ e) = (Prod.map φ φ (ends' e)).swap)
    (hW : Set.MapsTo φ W' W) (hA : Set.MapsTo φ A' A) (hB : Set.MapsTo φ B' B) :
    Tells ends p W A B ε := by
  obtain ⟨F, h0, h1, h2, h3⟩ := h
  refine ⟨fun c => F (c ∘ ψ), fun c => h0 _, fun c c' hc => h1 fun e he => hc _ ?_,
    fun c σ a b hab ha hb => ?_, (noiseMean_comp_of_injOn hψ hp h1).trans_le h3⟩
  · rcases hends e he with h | h <;> simp only [inside, Set.mem_ofPred_eq, h]
    exacts [⟨hW he.1, hW he.2⟩, ⟨hW he.2, hW he.1⟩]
  · have h4 := h2 (c ∘ ψ) (σ ∘ φ) a b hab (fun v hv => ha _ (hA hv)) fun v hv => hb _ (hB hv)
    refine h4.trans_eq (congrArg (F (c ∘ ψ) + ·) (h1 fun e he => ?_))
    rcases hends e he with h | h <;>
      simp only [Function.comp_apply, Pi.add_apply, cut_apply, h, Prod.map_fst, Prod.map_snd,
        Prod.fst_swap, Prod.snd_swap, add_comm]

end Network

section Torus

/-- The first face of a bond. -/
theorem edgeFaces_fst {L : ℕ} (e : ZMod L × ZMod L × Fin 2) :
    (edgeFaces L e).1 = (e.1, e.2.1) := by
  obtain ⟨x, y, i⟩ := e
  fin_cases i <;> rfl

variable {L L' : ℕ} [NeZero L] [NeZero L'] {q ε : ℝ} {a b : ℕ}

/-- The face with the same coordinates on another torus. -/
def sameFace (L' : ℕ) (v : ZMod L × ZMod L) : ZMod L' × ZMod L' :=
  (v.1.val, v.2.val)

omit [NeZero L] [NeZero L'] in
/-- The coordinates do not change if the torus is large enough. -/
theorem val_sameFace {v : ZMod L × ZMod L} (ha : v.1.val < L') (hb : v.2.val < L') :
    (sameFace L' v).1.val = v.1.val ∧ (sameFace L' v).2.val = v.2.val :=
  ⟨ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb⟩

/-- **The same window on another torus.** -/
theorem Tells.sameFace {W A B : Set (ZMod L × ZMod L)} {W' A' B' : Set (ZMod L' × ZMod L')}
    (h : Tells (edgeFaces L) (fun _ => q) W A B ε) (hW : W ⊆ box L 0 a 0 b) (ha : a + 2 ≤ L)
    (hb : b + 2 ≤ L) (ha' : a + 2 ≤ L') (hb' : b + 2 ≤ L')
    (hW' : Set.MapsTo (RandomBond.sameFace L') W W')
    (hA : Set.MapsTo (RandomBond.sameFace L') A A')
    (hB : Set.MapsTo (RandomBond.sameFace L') B B') :
    Tells (edgeFaces L') (fun _ => q) W' A' B' ε := by
  have h1 : ∀ x : ZMod L, (x - 1).val + 2 ≤ L → (((x - 1).val : ℕ) : ZMod L') = x.val - 1 :=
    fun x hx => by rw [← val_sub_one_add_one hx, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  refine h.transfer (φ := RandomBond.sameFace L')
    (ψ := fun e => ((e.1.val : ZMod L'), (e.2.1.val : ZMod L'), e.2.2)) (fun e he e' he' hee' => ?_)
    (fun _ _ => rfl) (fun e he => .inl ?_) hW' hA hB
  · have h2 := hW he.1
    have h3 := hW he'.1
    rw [edgeFaces_fst, mem_box] at h2 h3
    dsimp only at h2 h3
    simp only [Prod.mk.injEq] at hee'
    have h4 := congrArg ZMod.val hee'.1
    have h5 := congrArg ZMod.val hee'.2.1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h4 h5
    exact Prod.ext (ZMod.val_injective L h4) (Prod.ext (ZMod.val_injective L h5) hee'.2.2)
  · obtain ⟨x, y, i⟩ := e
    obtain ⟨⟨-, hx⟩, -, hy⟩ := hW he.2
    fin_cases i
    · have : (y - 1).val ≤ b := hy
      exact Prod.ext rfl (Prod.ext rfl (h1 y (by omega)).symm)
    · have : (x - 1).val ≤ a := hx
      exact Prod.ext rfl (Prod.ext (h1 x (by omega)).symm rfl)

/-- **The same rectangle on another torus.** -/
theorem RectTells.transfer (h : RectTells L q a b ε) (ha : a + 2 ≤ L) (hb : b + 2 ≤ L)
    (ha' : a + 2 ≤ L') (hb' : b + 2 ≤ L') : RectTells L' q a b ε := by
  refine Tells.sameFace h subset_rfl ha hb ha' hb' ?_ ?_ ?_ <;> intro v hv <;> rw [mem_box] at * <;>
    rwa [(val_sameFace (by omega) (by omega)).1, (val_sameFace (by omega) (by omega)).2]

end Torus

end ComparisonTheorems.RandomBond
