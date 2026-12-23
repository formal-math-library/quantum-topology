/-
Two clasped leaves of a frame leave its plat through one morphism to the unit.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Slides

/-!
# A clasped pair of leaves factors out

When the second and the third leaf of a frame are clasped with each other, the other clasps of the
frame avoid their four legs, and so pass the caps of the two.  The plat of the frame is then one
morphism of the two leaves to the unit, beside the others, followed by a morphism without them.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.pairsCap`: two neighbouring pairs closed by one morphism.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_braidMap_pairsCap`: twists beside the pairs pass it.
* `FiniteTypeFoundations.CylinderLie.frameBraid_pair`: the braid of such a frame.
* `FiniteTypeFoundations.CylinderLie.exists_frameLegs_pair`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open FiniteTypeFoundations.LinkedRings

universe v u

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (a b : C)

/-- Two neighbouring pairs of bands closed by one morphism. -/
def pairsCap (A B : List C) (k : (a ⊗ b) ⊗ (a ⊗ b) ⟶ 𝟙_ C) :
    prodList (A ++ ([a, b] ++ ([a, b] ++ B))) ⟶ prodList (A ++ B) :=
  (appendIso A _).inv ≫
    prodList A ◁ (show a ⊗ (b ⊗ (a ⊗ (b ⊗ prodList B))) ⟶ prodList B from
      (α_ a b _).inv ≫ (a ⊗ b) ◁ (α_ a b (prodList B)).inv ≫ (α_ (a ⊗ b) (a ⊗ b) _).inv ≫
        k ▷ prodList B ≫ (λ_ (prodList B)).hom) ≫
    (appendIso A B).hom

/-- Morphisms of the bands behind `X`, composed. -/
private theorem behind_comp {X L M P S O T : C} (i : S ⟶ X ⊗ L) (j : X ⊗ M ≅ P) (o : X ⊗ O ⟶ T)
    (f : L ⟶ M) (g : M ⟶ O) :
    (i ≫ X ◁ f ≫ j.hom) ≫ j.inv ≫ X ◁ g ≫ o = i ≫ X ◁ (f ≫ g) ≫ o := by
  simp

/-- A pair closed and forgotten, behind the bands in front. -/
private theorem capPair_eq (A B : List C) (ψ : prodList [a, b] ⟶ 𝟙_ C) :
    outOfBlock A [a, b] B ψ ≫ intoBlock A [] B (𝟙 (𝟙_ C)) =
      (appendIso A ([a, b] ++ B)).inv ≫ prodList A ◁
        (((appendIso [a, b] B).inv ≫ ψ ▷ prodList B) ≫
          (𝟙 (𝟙_ C) ▷ prodList B ≫ (appendIso [] B).hom)) ≫ (appendIso A ([] ++ B)).hom :=
  behind_comp _ _ _ _ _

variable [BraidedCategory C]

/-- The twists of the other strands pass a capped pair. -/
theorem braidMap_pureA_capPair {A B : List C} {N : ℕ} (ψ : prodList [a, b] ⟶ 𝟙_ C)
    (hP : (A ++ ([a, b] ++ B)).length = N + 1 + 1) (hP' : (A ++ ([] ++ B)).length = N)
    {f : Fin N → Fin (N + 1 + 1)}
    (hf : ∀ x, (f x).val = if x.val < A.length then x.val else x.val + 2) (x y : Fin N) :
    braidMap (A ++ ([a, b] ++ B)) hP (pureA (f x) (f y)) ≫
        outOfBlock A [a, b] B ψ ≫ intoBlock A [] B (𝟙 (𝟙_ C)) =
      (outOfBlock A [a, b] B ψ ≫ intoBlock A [] B (𝟙 (𝟙_ C))) ≫
        braidMap (A ++ ([] ++ B)) hP' (pureA x y) := by
  have hn₁ : (A ++ 𝟙_ C :: B).length = N + 1 := by simp at hP ⊢; omega
  let M : Fin (N + 1) := ⟨A.length, by simp at hP; omega⟩
  have hfx : ∀ z : Fin N, M.castSucc.succAbove (M.succAbove z) = f z := fun z => Fin.ext (by
    have h₁ : (M.succAbove z : ℕ) = if z.val < A.length then z.val else z.val + 1 := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, M]
      split_ifs <;> simp
    rw [hf]
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at h₁ ⊢
    split_ifs at h₁ ⊢ <;> simp_all [M]
    all_goals omega)
  have e : doubleAt M (pureA (M.succAbove x) (M.succAbove y)) = pureA (f x) (f y) := by
    rw [← hfx, ← hfx]
    exact Subtype.ext (doubled_A_of_ne M (M.succAbove_ne x) (M.succAbove_ne y))
  rw [← e, ← Category.assoc, ← braidMap_outOfPair ψ hn₁ hP (M := M) rfl, Category.assoc,
    braidMap_pureA_succAbove hn₁ hP' (M := M) rfl, Category.assoc]

omit [BraidedCategory C] in
/-- Two capped pairs are the pairs closed by both caps. -/
theorem capPair_capPair (A B : List C) (κ₁ κ₂ : a ⊗ b ⟶ 𝟙_ C) :
    (outOfBlock A [a, b] ([a, b] ++ B) (a ◁ (ρ_ b).hom ≫ κ₁) ≫
        intoBlock A [] ([a, b] ++ B) (𝟙 (𝟙_ C))) ≫
      outOfBlock A [a, b] B (a ◁ (ρ_ b).hom ≫ κ₂) ≫ intoBlock A [] B (𝟙 (𝟙_ C)) =
      pairsCap a b A B ((κ₁ ⊗ₘ κ₂) ≫ (λ_ (𝟙_ C)).hom) := by
  rw [capPair_eq, capPair_eq, pairsCap]
  refine (behind_comp _ _ _ _ _).trans ?_
  refine congrArg (fun m => (appendIso A _).inv ≫ prodList A ◁ m ≫ (appendIso A B).hom) ?_
  show ((((a ◁ ((b ◁ (λ_ _).inv) ≫ (α_ b (𝟙_ C) _).inv)) ≫ (α_ a _ _).inv) ≫
      (a ◁ (ρ_ b).hom ≫ κ₁) ▷ (a ⊗ (b ⊗ prodList B))) ≫
    (𝟙 (𝟙_ C) ▷ _ ≫ (λ_ _).hom)) ≫
    (((a ◁ ((b ◁ (λ_ _).inv) ≫ (α_ b (𝟙_ C) _).inv)) ≫ (α_ a _ _).inv) ≫
      (a ◁ (ρ_ b).hom ≫ κ₂) ▷ prodList B) ≫ (𝟙 (𝟙_ C) ▷ _ ≫ (λ_ _).hom) = _
  simp only [MonoidalCategory.tensorHom_def, id_whiskerRight]
  monoidal

/-- **The twists beside two neighbouring pairs pass their caps.** -/
theorem exists_braidMap_pairsCap {A B : List C} {N : ℕ}
    (hP : (A ++ ([a, b] ++ ([a, b] ++ B))).length = N) (κ₁ κ₂ : a ⊗ b ⟶ 𝟙_ C)
    {x : ↥(PureBraidGroup N)} (hx : x ∈ Subgroup.closure {z | ∃ p q : Fin N,
      (p.val < A.length ∨ A.length + 4 ≤ p.val) ∧ (q.val < A.length ∨ A.length + 4 ≤ q.val) ∧
        z = pureA p q}) :
    ∃ z : prodList (A ++ B) ⟶ prodList (A ++ B),
      braidMap _ hP x ≫ pairsCap a b A B ((κ₁ ⊗ₘ κ₂) ≫ (λ_ (𝟙_ C)).hom) =
        pairsCap a b A B ((κ₁ ⊗ₘ κ₂) ≫ (λ_ (𝟙_ C)).hom) ≫ z := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 + 1 + 1 :=
    ⟨N - 4, by simp at hP; omega⟩
  have hn : (A ++ B).length = n := by simp at hP ⊢; omega
  have hn₂ : (A ++ ([a, b] ++ B)).length = n + 1 + 1 := by simp at hP ⊢; omega
  set K := pairsCap a b A B ((κ₁ ⊗ₘ κ₂) ≫ (λ_ (𝟙_ C)).hom)
  let P : ↥(PureBraidGroup (n + 1 + 1 + 1 + 1)) → Prop := fun x =>
    (∃ z, braidMap _ hP x ≫ K = K ≫ z) ∧ ∃ z, braidMap _ hP x⁻¹ ≫ K = K ≫ z
  suffices h : P x from h.1
  have hgen : ∀ p q : Fin (n + 1 + 1 + 1 + 1), (p.val < A.length ∨ A.length + 4 ≤ p.val) →
      (q.val < A.length ∨ A.length + 4 ≤ q.val) → P (pureA p q) := by
    intro p q hp hq
    let f₂ : Fin n → Fin (n + 1 + 1) := fun x =>
      ⟨if x.val < A.length then x.val else x.val + 2, by split_ifs <;> omega⟩
    let f₁ : Fin (n + 1 + 1) → Fin (n + 1 + 1 + 1 + 1) := fun x =>
      ⟨if x.val < A.length then x.val else x.val + 2, by split_ifs <;> omega⟩
    have hA : A.length ≤ n := by simp at hn; omega
    have hlift : ∀ p : Fin (n + 1 + 1 + 1 + 1), p.val < A.length ∨ A.length + 4 ≤ p.val →
        ∃ p₀ : Fin n, f₁ (f₂ p₀) = p := fun p h =>
      ⟨⟨if p.val < A.length then p.val else p.val - 4, by split_ifs <;> omega⟩, Fin.ext (by
        simp only [f₁, f₂]
        split_ifs <;> omega)⟩
    obtain ⟨p₀, rfl⟩ := hlift p hp
    obtain ⟨q₀, rfl⟩ := hlift q hq
    have key : braidMap _ hP (pureA (f₁ (f₂ p₀)) (f₁ (f₂ q₀))) ≫ K =
        K ≫ braidMap (A ++ B) hn (pureA p₀ q₀) := by
      simp only [K, ← capPair_capPair]
      rw [← Category.assoc, braidMap_pureA_capPair a b _ hP hn₂ (f := f₁) (fun x => rfl),
        Category.assoc]
      erw [braidMap_pureA_capPair a b _ hn₂ hn (f := f₂) fun x => rfl]
      simp only [Category.assoc]
      rfl
    exact ⟨⟨_, key⟩, ⟨_, braidMap_comm_inv hP hn key⟩⟩
  refine Subgroup.closure_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    exact hgen p q hp hq
  · exact ⟨⟨𝟙 _, by simp [braidMap_one]⟩, ⟨𝟙 _, by simp [braidMap_one]⟩⟩
  · rintro x y - - ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
    refine ⟨⟨w ≫ z, ?_⟩, ⟨z' ≫ w', ?_⟩⟩
    · rw [braidMap_mul, Category.assoc, hz, reassoc_of% hw]
    · rw [mul_inv_rev, braidMap_mul, Category.assoc, hw', reassoc_of% hz']
  · rintro x - ⟨h, h'⟩
    exact ⟨h', by rwa [inv_inv]⟩

/-- The clasp of the inner legs of two neighbouring pairs is taken into their cap. -/
theorem braidMap_clasp_pairsCap {A B : List C} {N : ℕ}
    (hP : (A ++ ([a, b] ++ ([a, b] ++ B))).length = N) {p q : Fin N}
    (hp : p.val = A.length + 1) (hq : q.val = A.length + 2) (k : (a ⊗ b) ⊗ (a ⊗ b) ⟶ 𝟙_ C) :
    braidMap _ hP (pureA p q)⁻¹ ≫ pairsCap a b A B k =
      pairsCap a b A B ((α_ a b (a ⊗ b)).hom ≫ a ◁ ((α_ b a b).inv ≫
        (crossPair false b a ≫ crossPair false a b) ▷ b ≫ (α_ b a b).hom) ≫
          (α_ a b (a ⊗ b)).inv ≫ k) := by
  rw [braidMap_inv_pureA _ hP (Fin.lt_def.2 (by omega))]
  let M : List C := A ++ ([a, b] ++ ([a, b] ++ B))
  have e : wordMap (claspAt p q) M = (appendIso A _).inv ≫ prodList A ◁
      (show prodList ([a, b] ++ ([a, b] ++ B)) ⟶ prodList ([a, b] ++ ([a, b] ++ B)) from
        a ◁ (((α_ b a _).inv ≫ crossPair false b a ▷ _ ≫ (α_ a b _).hom) ≫
          ((α_ a b _).inv ≫ crossPair false a b ▷ _ ≫ (α_ b a _).hom) ≫
            𝟙 (b ⊗ (a ⊗ (b ⊗ prodList B))))) ≫
      (appendIso A ([a, b] ++ ([a, b] ++ B))).hom := by
    refine wordMap_eq ?_
    rw [show claspAt p q = shiftBy A.length (shiftBy [a].length [(0, false), (0, false)]) by
      simp [claspAt, hp, hq, shiftBy, undoCrossings, Nat.add_comm]]
    refine (crossTo_shiftBy A _ _).trans ?_
    refine Eq.trans (congrArg (preTo A)
      ((crossTo_shiftBy [a] [(0, false), (0, false)] ([b] ++ ([a, b] ++ B))))) ?_
    refine Sigma.ext rfl (heq_of_eq (congrArg (fun m => (appendIso A _).inv ≫ prodList A ◁ m ≫
      (appendIso A ([a, b] ++ ([a, b] ++ B))).hom) ?_))
    show (a ◁ (λ_ _).inv ≫ (α_ a (𝟙_ C) _).inv) ≫ (a ⊗ 𝟙_ C) ◁
      (((α_ b a _).inv ≫ crossPair false b a ▷ _ ≫ (α_ a b _).hom) ≫
        ((α_ a b _).inv ≫ crossPair false a b ▷ _ ≫ (α_ b a _).hom) ≫
          𝟙 (b ⊗ (a ⊗ (b ⊗ prodList B)))) ≫ ((α_ a (𝟙_ C) _).hom ≫ a ◁ (λ_ _).hom) = _
    monoidal
  rw [e, pairsCap, pairsCap]
  refine (behind_comp _ _ _ _ _).trans ?_
  refine congrArg (fun m => (appendIso A _).inv ≫ prodList A ◁ m ≫ (appendIso A B).hom) ?_
  simp only [comp_whiskerRight]
  monoidal

end LinkedRings

namespace CylinderLie

variable {g r : ℕ}

/-- The braid of a frame whose second and third leaf are clasped is their clasp and clasps which
avoid their legs. -/
theorem frameBraid_pair {col : Fin (r + 3) → LeafSite g (r + 3)} (hcol : IsFramePlaces col)
    (h : col 1 = .pair 2 true) {p q : Fin (2 * (g + (r + 3) + g))} (hp : p.val = 2 * g + 3)
    (hq : q.val = 2 * g + 4) :
    ∃ y ∈ Subgroup.closure {z : ↥(PureBraidGroup (2 * (g + (r + 3) + g))) | ∃ p q,
        (p.val < 2 * g + 2 ∨ 2 * g + 2 + 4 ≤ p.val) ∧
          (q.val < 2 * g + 2 ∨ 2 * g + 2 + 4 ≤ q.val) ∧ z = pureA p q},
      frameBraid col = y * (pureA p q)⁻¹ := by
  obtain ⟨-, σ₂, h₂⟩ : (2 : Fin (r + 3)) ≠ 1 ∧ ∃ σ, col 2 = .pair 1 σ :=
    ⟨(hcol _ _ _ h).1, true, (hcol _ _ _ h).2⟩
  have hv₁ : ((1 : Fin (r + 3)) : ℕ) = 1 := by simp
  have hv₂ : ((2 : Fin (r + 3)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < r + 3 by omega)
  set S := Subgroup.closure {z : ↥(PureBraidGroup (2 * (g + (r + 3) + g))) | ∃ p q,
    (p.val < 2 * g + 2 ∨ 2 * g + 2 + 4 ≤ p.val) ∧
      (q.val < 2 * g + 2 ∨ 2 * g + 2 + 4 ≤ q.val) ∧ z = pureA p q}
  -- a site of another leaf is not one of the two
  have hne : ∀ (a : Fin (r + 3)) b σ, col a = .pair b σ → a.val ≠ 1 → a.val ≠ 2 →
      b.val ≠ 1 ∧ b.val ≠ 2 := by
    intro a b σ hab ha₁ ha₂
    have hb := (hcol _ _ _ hab).2
    constructor <;> intro hv
    · rw [show b = 1 from Fin.ext (hv.trans hv₁.symm), h] at hb
      exact ha₂ (by injection hb with e; rw [← e, hv₂])
    · rw [show b = 2 from Fin.ext (hv.trans hv₂.symm), h₂] at hb
      exact ha₁ (by injection hb with e; rw [← e, hv₁])
  let avoid : ℕ → Prop := fun x => x < 2 * g + 2 ∨ 2 * g + 2 + 4 ≤ x
  have hleg : ∀ (a : Fin (r + 3)) σ, a.val ≠ 1 → a.val ≠ 2 → avoid (leafLeg g a σ) :=
    fun a σ h₁ h₂ => by
      have := σ.toNat_le
      simp only [avoid, leafLeg]
      omega
  have hmem : ∀ l : List (ℕ × ℕ), (∀ pq ∈ l, avoid pq.1 ∧ avoid pq.2) →
      (l.reverse.map (claspBraid (2 * (g + (r + 3) + g)))).prod ∈ S := fun l hl => by
    refine Subgroup.list_prod_mem _ fun z hz => ?_
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h₁, h₂⟩ := hl pq (List.mem_reverse.1 hpq)
    by_cases hr : pq.1 < 2 * (g + (r + 3) + g) ∧ pq.2 < 2 * (g + (r + 3) + g)
    · rw [claspBraid, dif_pos hr]
      exact inv_mem (show pureA (⟨pq.1, hr.1⟩ : Fin _) ⟨pq.2, hr.2⟩ ∈ S from
        Subgroup.subset_closure ⟨⟨_, hr.1⟩, ⟨_, hr.2⟩, h₁, h₂, rfl⟩)
    · rw [claspBraid, dif_neg hr]
      exact one_mem _
  -- the clasps in their order
  let rest := ((List.finRange r).map fun a => a.succ.succ.succ).flatMap
    (fun a : Fin (r + 3) => pairStrands (g := g) a (col a))
  let arcs := (List.finRange g).reverse.flatMap fun i : Fin g =>
    ((List.finRange (r + 3)).flatMap fun a => bottomStrands i a (col a)) ++
      ([(2 * i.val + 1, 2 * (g + (r + 3) + i.val))] ++
        (List.finRange (r + 3)).flatMap fun a => topStrands i a (col a))
  have hl : framePairs col = pairStrands (0 : Fin (r + 3)) (col 0) ++
      ([(p.val, q.val)] ++ (rest ++ arcs)) := by
    have e₁ : pairStrands (1 : Fin (r + 3)) (col 1) = [(p.val, q.val)] := by
      simp [h, pairStrands, leafLeg, hp, hq, Fin.lt_def, Nat.mul_add,
        Nat.mod_eq_of_lt (show 2 < r + 3 by omega)]
    have e₂ : pairStrands (2 : Fin (r + 3)) (col 2) = [] := by
      simp [h₂, pairStrands, Fin.lt_def,
        Nat.mod_eq_of_lt (show 2 < r + 3 by omega)]
    have e₃ : framePairs col =
        ((List.finRange (r + 3)).flatMap fun a => pairStrands a (col a)) ++ arcs := rfl
    clear_value arcs
    rw [e₃, List.finRange_succ, List.finRange_succ, List.finRange_succ]
    simp only [List.map_cons, List.flatMap_cons, List.map_map, rest,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e₁, e₂, List.nil_append, List.append_assoc,
      Function.comp_def]
  have hzero : ∀ pq ∈ pairStrands (0 : Fin (r + 3)) (col 0),
      pq.1 < p.val ∧ q.val < pq.2 ∧ avoid pq.1 ∧ avoid pq.2 := by
    intro pq hpq
    cases hx : col 0 <;> simp only [hx, pairStrands, List.not_mem_nil] at hpq
    rename_i b σ
    split_ifs at hpq with hb
    · obtain rfl := List.mem_singleton.1 hpq
      obtain ⟨hb₁, hb₂⟩ := hne 0 b σ hx (by simp) (by simp)
      have hb' : 0 < b.val := Fin.lt_def.1 hb
      have := σ.toNat_le
      simp only [avoid, leafLeg, Fin.val_zero]
      omega
    · simp at hpq
  have hrest : ∀ pq ∈ rest ++ arcs, avoid pq.1 ∧ avoid pq.2 := by
    intro pq hpq
    simp only [rest, arcs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and, List.mem_singleton, List.mem_reverse] at hpq
    rcases hpq with ⟨a, ⟨a', rfl⟩, hpq⟩ | ⟨i, ⟨a, hpq⟩ | rfl | ⟨a, hpq⟩⟩
    · cases hx : col a'.succ.succ.succ <;> simp only [hx, pairStrands, List.not_mem_nil] at hpq
      rename_i b σ
      split_ifs at hpq with hb
      · obtain rfl := List.mem_singleton.1 hpq
        refine ⟨hleg _ _ (by simp) (by simp), ?_⟩
        simp only [Fin.lt_def, Fin.val_succ] at hb
        exact Or.inr (by simp only; omega)
      · simp at hpq
    · cases hx : col a <;> simp only [hx, bottomStrands, List.not_mem_nil] at hpq
      split_ifs at hpq
      · obtain rfl := List.mem_singleton.1 hpq
        refine ⟨Or.inl (by simp only; omega), hleg a _ ?_ ?_⟩ <;> intro hv
        · rw [show a = 1 from Fin.ext (hv.trans hv₁.symm), h] at hx; cases hx
        · rw [show a = 2 from Fin.ext (hv.trans hv₂.symm), h₂] at hx; cases hx
      · simp at hpq
    · exact ⟨Or.inl (by simp only; omega), Or.inr (by simp only; omega)⟩
    · cases hx : col a <;> simp only [hx, topStrands, List.not_mem_nil] at hpq
      split_ifs at hpq
      · obtain rfl := List.mem_singleton.1 hpq
        refine ⟨hleg a _ ?_ ?_, Or.inr (by simp only; omega)⟩ <;> intro hv
        · rw [show a = 1 from Fin.ext (hv.trans hv₁.symm), h] at hx; cases hx
        · rw [show a = 2 from Fin.ext (hv.trans hv₂.symm), h₂] at hx; cases hx
      · simp at hpq
  -- a clasp round the two inner legs commutes with theirs
  let c := claspBraid (2 * (g + (r + 3) + g)) (p.val, q.val)
  have hc : c = (pureA p q)⁻¹ := by
    simp only [c, claspBraid, dif_pos (And.intro p.isLt q.isLt)]
    rfl
  have hcomm : Commute (pureA p q)
      ((pairStrands (0 : Fin (r + 3)) (col 0)).reverse.map (claspBraid _)).prod := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h₁, h₂, -, -⟩ := hzero pq (List.mem_reverse.1 hpq)
    by_cases hr : pq.1 < 2 * (g + (r + 3) + g) ∧ pq.2 < 2 * (g + (r + 3) + g)
    · rw [claspBraid, dif_pos hr]
      show Commute (pureA p q) (pureA (⟨pq.1, hr.1⟩ : Fin _) ⟨pq.2, hr.2⟩)⁻¹
      refine Commute.inv_right ?_
      show _ = _
      refine Subtype.ext ?_
      change PureBraidGroup.A p q * _ = _ * PureBraidGroup.A p q
      have hl : p.val < 2 * (g + (r + 3) + g) - 1 := by omega
      have hA : PureBraidGroup.A p q =
          Combing.gen _ p.val * Combing.gen _ p.val := by
        rw [PureBraid.gen_mul_gen p.val (by omega)]
        exact congrArg₂ _ rfl (Fin.ext (by simp only; omega))
      have hg : Commute (Combing.gen (2 * (g + (r + 3) + g)) p.val)
          (PureBraidGroup.A (⟨pq.1, hr.1⟩ : Fin _) ⟨pq.2, hr.2⟩) := by
        have e := PureBraid.gen_conj_A_of_ne p.val hl (s := ⟨pq.1, hr.1⟩) (t := ⟨pq.2, hr.2⟩)
          (by simp only; omega) (by simp only; omega)
        rw [Combing.toPerm_gen hl, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega), Equiv.swap_apply_of_ne_of_ne
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)] at e
        exact mul_inv_eq_iff_eq_mul.1 e
      rw [hA]
      exact (hg.mul_left hg).eq
    · rw [claspBraid, dif_neg hr]
      exact Commute.one_right _
  refine ⟨((rest ++ arcs).reverse.map (claspBraid _)).prod *
    ((pairStrands (0 : Fin (r + 3)) (col 0)).reverse.map (claspBraid _)).prod,
    mul_mem (hmem _ hrest) (hmem _ fun pq hpq => (hzero pq hpq).2.2), ?_⟩
  rw [mul_assoc, ← hcomm.inv_left.eq, ← hc]
  simp only [frameBraid, hl, List.reverse_append, List.map_append, List.prod_append, c,
    List.reverse_singleton, List.map_singleton, List.prod_singleton, mul_assoc]

/-- The cups of a frame carried over its leaves, on arcs. -/
def arcsCarry (g n : ℕ) :
    prodList (frameBands g) ⊗ arcsObj (pt true) (pt false) n ≅
      prodList ((pairSigns (g + n + g)).map pt) :=
  eqToIso (by
      simp only [frameBands, ← prodList_append, prodList_legsList, arcsObj_eq_ofList,
        associator_eq]) ≪≫
    whiskerLeftIso (ofList (pairSigns g))
      (β_ (ofList (pairSigns g)) (arcsObj (pt true) (pt false) n)) ≪≫
    eqToIso (by rw [prodList_frameOrder, arcsObj_eq_ofList])

/-- The carried cups pass a morphism of the leaves. -/
theorem arcsCarry_natural {n n' : ℕ}
    (K : arcsObj (pt true) (pt false) n ⟶ arcsObj (pt true) (pt false) n') :
    prodList (frameBands g) ◁ K ≫ (arcsCarry g n').hom =
      (arcsCarry g n).hom ≫
        eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫
        ofList (pairSigns g) ◁ (K ▷ ofList (pairSigns g)) ≫
        eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) := by
  have e : prodList (frameBands g) = ofList (pairSigns g) ⊗ ofList (pairSigns g) := by
    simp only [frameBands, ← prodList_append, prodList_legsList, arcsObj_eq_ofList]
  have move : ∀ {X X' Y Y' : RibbonCat} (hX : X = X') (f : Y ⟶ Y'),
      X ◁ f = eqToHom (by rw [hX]) ≫ X' ◁ f ≫ eqToHom (by rw [hX]) := by
    rintro X X' Y Y' rfl f
    simp
  rw [move e]
  simp [arcsCarry, tensor_whiskerLeft, associator_hom_eq, associator_inv_eq]
  rw [← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
    whiskerLeft_comp_assoc]

/-- **Two clasped leaves leave the plat of their frame through one morphism to the unit.** -/
theorem exists_frameLegs_pair {col : Fin (r + 3) → LeafSite g (r + 3)} (hcol : IsFramePlaces col)
    (h : col 1 = .pair 2 true) :
    ∃ (κ : (pt true ⊗ pt false) ⊗ (pt true ⊗ pt false) ⟶ 𝟙_ RibbonCat)
      (W₀ : ofList (pairSigns g) ⊗ ((pt true ⊗ pt false) ⊗ arcsObj (pt true) (pt false) r) ⟶
        ofList (pairSigns g)),
      leafPlat (length_frameBands g (r + 3)) (frameEnds g) (frameLegsBraid col) (frameTops g)
          (frameCap col) =
        ofList (pairSigns g) ◁ ((pt true ⊗ pt false) ◁
          ((α_ (pt true ⊗ pt false) (pt true ⊗ pt false) (arcsObj (pt true) (pt false) r)).inv ≫
            κ ▷ arcsObj (pt true) (pt false) r ≫ (λ_ _).hom)) ≫ W₀ := by
  let s : RibbonCat := pt true
  let s' : RibbonCat := pt false
  let R : RibbonCat := arcsObj s s' r
  let b : RibbonCat := ofList (pairSigns g)
  -- two pairs closed, among the leaves and in the middle
  let K : ((s ⊗ s') ⊗ (s ⊗ s') ⟶ 𝟙_ RibbonCat) →
      (arcsObj s s' (r + 3) ⟶ arcsObj s s' (r + 1)) := fun k =>
    (s ⊗ s') ◁ ((α_ (s ⊗ s') (s ⊗ s') R).inv ≫ k ▷ R ≫ (λ_ R).hom)
  let A : List RibbonCat := (pairSigns (g + 1)).map pt
  let B : List RibbonCat := (pairSigns (r + g)).map pt
  have hlist : ((pairSigns (g + (r + 3) + g)).map pt : List RibbonCat) =
      A ++ ([s, s'] ++ ([s, s'] ++ B)) := by
    simp only [A, B, s, s', show g + (r + 3) + g = g + 1 + (1 + (1 + (r + g))) by omega,
      pairSigns_add, List.map_append]
    rfl
  have hlist' : ((pairSigns (g + (r + 1) + g)).map pt : List RibbonCat) = A ++ B := by
    simp only [A, B, ← List.map_append, ← pairSigns_add,
      show g + (r + 1) + g = g + 1 + (r + g) by omega]
  have hmid : ∀ k : (s ⊗ s') ⊗ (s ⊗ s') ⟶ 𝟙_ RibbonCat,
      eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫ b ◁ (K k ▷ b) ≫
          eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) =
        eqToHom (congrArg prodList hlist) ≫ pairsCap s s' A B k ≫
          eqToHom (congrArg prodList hlist'.symm) := fun k => by
    have eA : prodList A = b ⊗ (s ⊗ s') := by
      simp only [A, prodList_map_pt, pairSigns_add]
      rfl
    have eB : prodList B = R ⊗ b := by
      simp only [B, R, s, s', prodList_map_pt, pairSigns_add, arcsObj_eq_ofList]
      rfl
    have hmv : ∀ {t t' c S X Y : RibbonCat} (k : (t ⊗ t') ⊗ (t ⊗ t') ⟶ 𝟙_ RibbonCat)
        (hX : X = c ⊗ (t ⊗ t')) (hY : Y = S ⊗ c),
        X ◁ ((α_ t t' _).inv ≫ (t ⊗ t') ◁ (α_ t t' Y).inv ≫ (α_ (t ⊗ t') (t ⊗ t') Y).inv ≫
            k ▷ Y ≫ (λ_ Y).hom) =
          eqToHom (by subst hX hY; simp only [associator_eq]) ≫
            c ◁ (((t ⊗ t') ◁ ((α_ (t ⊗ t') (t ⊗ t') S).inv ≫ k ▷ S ≫ (λ_ S).hom)) ▷ c) ≫
            eqToHom (by subst hX hY; simp only [associator_eq]) := by
      intro t t' c S X Y k hX hY
      subst hX hY
      simp [associator_hom_eq, associator_inv_eq, tensor_whiskerLeft, whiskerRight_tensor,
        whisker_assoc]
    have hend : ∀ {a₀ a₁ a₂ P Q c₂ c₁ c₀ : RibbonCat} (M : P ⟶ Q) (e₀ : a₀ = P) (f₀ : Q = c₀)
        (e : a₀ = a₁) (e' : a₁ = a₂) (e'' : a₂ = P) (f'' : Q = c₂) (f' : c₂ = c₁) (f : c₁ = c₀),
        eqToHom e₀ ≫ M ≫ eqToHom f₀ = eqToHom e ≫ eqToHom e' ≫
          ((eqToHom e'' ≫ M ≫ eqToHom f'') ≫ eqToHom f') ≫ eqToHom f := by
      intros
      subst_vars
      simp
    rw [pairsCap]
    erw [hmv k eA eB]
    simp only [appendIso_hom, appendIso_inv, Category.assoc]
    exact hend _ _ _ _ _ _ _ _ _
  have hlen : (A ++ ([s, s'] ++ ([s, s'] ++ B))).length = 2 * (g + (r + 3) + g) := by
    rw [← hlist, List.length_map, length_pairSigns]
  have hAlen : A.length = 2 * g + 2 := by
    simp [A, length_pairSigns]; omega
  let p : Fin (2 * (g + (r + 3) + g)) := ⟨2 * g + 3, by omega⟩
  let q : Fin (2 * (g + (r + 3) + g)) := ⟨2 * g + 4, by omega⟩
  obtain ⟨y, hy, hfb⟩ := frameBraid_pair hcol h (p := p) (q := q) rfl rfl
  let κ₀ := frameCap col 1
  let κ₁ := frameCap col 2
  rw [← hAlen] at hy
  obtain ⟨z, hz⟩ := exists_braidMap_pairsCap s s' hlen κ₀ κ₁ hy
  obtain ⟨k, hk⟩ : ∃ k, braidMap _ hlen (pureA p q)⁻¹ ≫
      pairsCap s s' A B ((κ₀ ⊗ₘ κ₁) ≫ (λ_ (𝟙_ RibbonCat)).hom) = pairsCap s s' A B k :=
    ⟨_, braidMap_clasp_pairsCap s s' hlen (by simp [hAlen, p]) (by simp [hAlen, q]) _⟩
  let k₀ := (κ₀ ⊗ₘ κ₁) ≫ (λ_ (𝟙_ RibbonCat)).hom
  let z' : prodList ((pairSigns (g + (r + 1) + g)).map pt) ⟶
      prodList ((pairSigns (g + (r + 1) + g)).map pt) :=
    eqToHom (congrArg prodList hlist') ≫ z ≫ eqToHom (congrArg prodList hlist'.symm)
  -- the braid of the frame passes the caps of the two
  have hcast : ∀ w : ↥(PureBraidGroup (2 * (g + (r + 3) + g))),
      braidMap ((pairSigns (g + (r + 3) + g)).map pt) (by simp [length_pairSigns]) w =
        eqToHom (congrArg prodList hlist) ≫ braidMap _ hlen w ≫
          eqToHom (congrArg prodList hlist.symm) := fun w => by
    have : ∀ {L L' : List RibbonCat} (e : L = L') (hL : L.length = 2 * (g + (r + 3) + g))
        (hL' : L'.length = 2 * (g + (r + 3) + g)), braidMap L hL w =
          eqToHom (congrArg prodList e) ≫ braidMap L' hL' w ≫
            eqToHom (congrArg prodList e.symm) := by
      rintro L L' rfl hL hL'
      simp
    exact this hlist _ _
  have hBM : braidMap ((pairSigns (g + (r + 3) + g)).map pt) (by simp [length_pairSigns])
        (frameBraid col) ≫ eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫
          b ◁ (K k₀ ▷ b) ≫ eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) =
      (eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫ b ◁ (K k ▷ b) ≫
          eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList])) ≫ z' := by
    rw [hmid, hmid, hcast, hfb, braidMap_mul]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, z', k₀]
    rw [reassoc_of% hz, reassoc_of% hk]
  -- the leaves and the carried cups
  let κ' : Fin (r + 1) → (s ⊗ s' ⟶ 𝟙_ RibbonCat) :=
    Fin.cons (frameCap col 0) fun i => frameCap col i.succ.succ.succ
  have hcaps : capsList (frameCap col) = K k₀ ≫ capsList κ' := by
    show (frameCap col 0 ⊗ₘ ((frameCap col 1 ⊗ₘ ((frameCap col 2 ⊗ₘ
        capsList fun i => frameCap col i.succ.succ.succ) ≫ (λ_ _).hom)) ≫ (λ_ _).hom)) ≫
        (λ_ _).hom =
      (s ⊗ s') ◁ ((α_ (s ⊗ s') (s ⊗ s') R).inv ≫ k₀ ▷ R ≫ (λ_ R).hom) ≫
        (frameCap col 0 ⊗ₘ capsList fun i => frameCap col i.succ.succ.succ) ≫ (λ_ _).hom
    have hmv : ∀ {P X : RibbonCat} (f₀ f₁ f₂ : P ⟶ 𝟙_ RibbonCat) (w : X ⟶ 𝟙_ RibbonCat),
        (f₀ ⊗ₘ ((f₁ ⊗ₘ ((f₂ ⊗ₘ w) ≫ (λ_ _).hom)) ≫ (λ_ _).hom)) ≫ (λ_ _).hom =
          P ◁ ((α_ P P X).inv ≫ ((f₁ ⊗ₘ f₂) ≫ (λ_ _).hom) ▷ X ≫ (λ_ X).hom) ≫
            (f₀ ⊗ₘ w) ≫ (λ_ _).hom := fun {P X} f₀ f₁ f₂ w => by
      have e : ∀ k : P ⊗ P ⟶ 𝟙_ RibbonCat, k ▷ X ≫ (λ_ X).hom ≫ w =
          (P ⊗ P) ◁ w ≫ (ρ_ _).hom ≫ k := fun k => by
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
        monoidal
      rw [MonoidalCategory.tensorHom_def' f₀ w, Category.assoc, ← whiskerLeft_comp_assoc]
      simp only [Category.assoc, e]
      simp only [MonoidalCategory.tensorHom_def']
      monoidal
    exact hmv _ _ _ _
  have hcarry : (appendIso (frameBands g) (legsList s s' (r + 3))).inv ≫
      prodList (frameBands g) ◁ (legsIso s s' (r + 3)).hom ≫ (arcsCarry g (r + 3)).hom =
      (cupsCarryIso g (r + 3)).hom := by
    simp only [arcsCarry, cupsCarryIso, Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom]
    rw [braiding_eqToHom (rfl : ofList (pairSigns g) = _) (arcsObj_eq_ofList (r + 3))]
    simp [appendIso_inv, legsIso_hom, s, s']
  refine ⟨k, frameEnds g ▷ arcsObj s s' (r + 1) ≫ (arcsCarry g (r + 1)).hom ≫ z' ≫
    (arcsCarry g (r + 1)).inv ≫ (frameTops g ⊗ₘ capsList κ') ≫ (ρ_ _).hom, ?_⟩
  have hx : braidMap (frameBands g ++ legsList (pt true) (pt false) (r + 3))
      (length_frameBands g (r + 3)) (frameLegsBraid col) =
      (cupsCarryIso g (r + 3)).hom ≫ braidMap ((pairSigns (g + (r + 3) + g)).map pt)
        (by simp [length_pairSigns]) (frameBraid col) ≫ (cupsCarryIso g (r + 3)).inv := by
    rw [reassoc_of% (braidMap_legsLastBraid (frameBraid col)), Iso.hom_inv_id, Category.comp_id]
  have hback : (arcsCarry g (r + 3)).inv ≫ prodList (frameBands g) ◁ K k₀ =
      (eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList]) ≫ b ◁ (K k₀ ▷ b) ≫
        eqToHom (by rw [prodList_frameOrder, arcsObj_eq_ofList])) ≫
          (arcsCarry g (r + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← arcsCarry_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hpl : leafPlat (length_frameBands g (r + 3)) (frameEnds g) (frameLegsBraid col)
        (frameTops g) (frameCap col) =
      frameEnds g ▷ arcsObj s s' (r + 3) ≫ (arcsCarry g (r + 3)).hom ≫
        braidMap ((pairSigns (g + (r + 3) + g)).map pt) (by simp [length_pairSigns])
          (frameBraid col) ≫
        (arcsCarry g (r + 3)).inv ≫ (frameTops g ⊗ₘ capsList (frameCap col)) ≫ (ρ_ _).hom := by
    have hinv : (cupsCarryIso g (r + 3)).inv = (arcsCarry g (r + 3)).inv ≫
        prodList (frameBands g) ◁ (legsIso s s' (r + 3)).inv ≫
          (appendIso (frameBands g) (legsList s s' (r + 3))).hom := by
      rw [← cancel_epi (cupsCarryIso g (r + 3)).hom, Iso.hom_inv_id, ← hcarry]
      simp
    rw [leafPlat, hx, hinv, ← hcarry]
    simp [MonoidalCategory.tensorHom_def, s, s']
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  rw [hpl, hcaps]
  have hsplit : (frameTops g ⊗ₘ K k₀ ≫ capsList κ') =
      prodList (frameBands g) ◁ K k₀ ≫ (frameTops g ⊗ₘ capsList κ') := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hsplit]
  simp only [Category.assoc]
  rw [reassoc_of% hback]
  simp only [Category.assoc] at hBM ⊢
  rw [reassoc_of% hBM, ← reassoc_of% (arcsCarry_natural (g := g) (K k)),
    ← reassoc_of% (whisker_exchange (frameEnds g) (K k))]
  rfl

end CylinderLie

end FiniteTypeFoundations

end
