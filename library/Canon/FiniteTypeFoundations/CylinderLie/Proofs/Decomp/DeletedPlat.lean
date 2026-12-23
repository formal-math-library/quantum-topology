/-
The leaves of a plat deleted.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Deletion
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.EndsPlat

/-!
# A plat without its leaves

Moves which split no leaf keep what a braid is after the legs are forgotten.  The plug of no
braid under a plat deletes the leaves, and their empty legs see only this forgotten braid.  The
twists at the ends and the legs are all forgotten.

## Main results

* `FiniteTypeFoundations.PureBraid.LeafMoves.forget_eq`: moves keep the forgotten braid.
* `FiniteTypeFoundations.LinkedRings.slotEq_plug_one_framedPlat`: the leaves deleted.
* `FiniteTypeFoundations.forget_conj_ends`: twists at the ends are forgotten.
-/

open CategoryTheory MonoidalCategory Braid
open Braid.BraidGroup (σNat)
open FiniteTypeFoundations.LinkedRings

universe v u

noncomputable section

namespace FiniteTypeFoundations

namespace PureBraid

/-- Moves do not lower the number of leaves, and without a split keep the forgotten braid. -/
private theorem LeafMoves.forget_eq_of_eq {ℓ : ℕ} {pairs : Set (ℕ × ℕ)} {n n' : ℕ}
    {x : ↥(PureBraidGroup (ℓ + 2 * n))} {t : Fin n → ℤ} {y : ↥(PureBraidGroup (ℓ + 2 * n'))}
    {t' : Fin n' → ℤ} {ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')} {π : Fin n' → Fin n}
    (h : LeafMoves ℓ pairs x t y t' ψ π) :
    n ≤ n' ∧ ∀ (e : n' = n) (r : ↥(PureBraidGroup (ℓ + 2 * n)) →* ↥(PureBraidGroup (ℓ + 2 * n))),
      (∀ a b : Fin (ℓ + 2 * n), ∀ z : ↥(PureBraidGroup (ℓ + 2 * n)),
        (z : BraidGroup (ℓ + 2 * n)) = PureBraidGroup.A a b →
          r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) → r x = r (e ▸ y) := by
  induction h with
  | same h => exact ⟨le_rfl, fun _ r hr => h.2 r hr⟩
  | slide u v w e h hu hv hleg =>
    refine ⟨le_rfl, fun _ r hr => ?_⟩
    have h₁ : ∀ q, (q = u ∨ q = v) → r (pureA q w) = 1 := fun q hq => by
      rw [hr q w _ rfl, if_pos (by rcases hq with rfl | rfl <;> omega)]
    rw [map_mul, map_zpow, map_mul, h₁ u (Or.inl rfl), h₁ v (Or.inr rfl), one_mul, one_zpow,
      mul_one]
  | split l i => exact ⟨Nat.le_succ _, fun e => absurd e (Nat.succ_ne_self _)⟩
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun e r hr => ?_⟩
    subst e
    obtain rfl := le_antisymm ih'.1 ih.1
    exact (ih.2 rfl r hr).trans (ih'.2 rfl r hr)

/-- **Moves keep what a braid is after the legs are forgotten.** -/
theorem LeafMoves.forget_eq {ℓ : ℕ} {pairs : Set (ℕ × ℕ)} {n : ℕ}
    {x y : ↥(PureBraidGroup (ℓ + 2 * n))} {t t' : Fin n → ℤ}
    {ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n)} {π : Fin n → Fin n}
    (h : LeafMoves ℓ pairs x t y t' ψ π)
    (r : ↥(PureBraidGroup (ℓ + 2 * n)) →* ↥(PureBraidGroup (ℓ + 2 * n)))
    (hr : ∀ a b : Fin (ℓ + 2 * n), ∀ z : ↥(PureBraidGroup (ℓ + 2 * n)),
      (z : BraidGroup (ℓ + 2 * n)) = PureBraidGroup.A a b →
        r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) : r x = r y :=
  h.forget_eq_of_eq.2 rfl r hr

end PureBraid

namespace LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **A braid on bands followed by empty ones** sees only what it is when these are forgotten. -/
theorem braidMap_units_forget {ℓ m : ℕ} {L : List C} (hL : L.length = ℓ)
    {N : ℕ} (hN : (L ++ List.replicate m (𝟙_ C)).length = N)
    {r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N)}
    (hr : ∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = PureBraidGroup.A a b →
      r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z)
    (x : ↥(PureBraidGroup N)) :
    braidMap (L ++ List.replicate m (𝟙_ C)) hN x =
      braidMap (L ++ List.replicate m (𝟙_ C)) hN (r x) := by
  suffices h : bandsHom (L ++ List.replicate m (𝟙_ C)) hN =
      (bandsHom (L ++ List.replicate m (𝟙_ C)) hN).comp r by
    exact (congrArg (fun u : (End (prodList (L ++ List.replicate m (𝟙_ C))))ˣ =>
      (u : End (prodList (L ++ List.replicate m (𝟙_ C))))) (DFunLike.congr_fun h x) :)
  refine MonoidHom.eq_of_eqOn_dense (Braid.closure_pureA N) ?_
  rintro _ ⟨a, b, -, rfl⟩
  have hunit : ∀ p q : Fin N, ℓ ≤ q.val →
      braidMap (L ++ List.replicate m (𝟙_ C)) hN (pureA p q) = 𝟙 _ := fun p q hq => by
    have hlen : ℓ + m = N := by simpa [hL] using hN
    obtain ⟨j, hj⟩ : ∃ j, q.val = ℓ + j := ⟨q.val - ℓ, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = j + (k + 1) := ⟨m - j - 1, by omega⟩
    have e : L ++ List.replicate (j + (k + 1)) (𝟙_ C) =
        (L ++ List.replicate j (𝟙_ C)) ++ 𝟙_ C :: List.replicate k (𝟙_ C) := by
      rw [← List.replicate_append_replicate, List.replicate_succ, List.append_assoc]
    have key : ∀ {L' : List C} (he : L' =
        (L ++ List.replicate j (𝟙_ C)) ++ 𝟙_ C :: List.replicate k (𝟙_ C)) (h' : L'.length = N),
        braidMap L' h' (pureA p q) = 𝟙 _ := by
      rintro _ rfl h'
      exact braidMap_pureA_unit h' (by simp [hL, hj]) p
    exact key e hN
  refine Units.ext ?_
  show braidMap _ hN (pureA a b) = braidMap _ hN (r (pureA a b))
  rw [hr a b _ rfl]
  split_ifs with hab
  · rw [braidMap_one]
    rcases hab with h | h
    · rw [show pureA a b = pureA b a from Subtype.ext (PureBraidGroup.A_symm a b)]
      exact hunit b a h
    · exact hunit a b h
  · rfl

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))
variable {Z T : C} (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ) (ι : Z ⟶ prodList L)
variable (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)

include hpair in
/-- **The plug of no braid under a plat** is the plat of the bands alone. -/
theorem slotEq_plug_one_framedPlat (hθfam : ∀ e X, IsEventFamily Ψ fun a => X ◁ θ e a)
    (hθ₁ : ∀ e, θ e (𝟙_ C) = 𝟙 _) {n : ℕ} (x : ↥(PureBraidGroup (ℓ + 2 * n))) (t : Fin n → ℤ)
    (x₀ : ↥(PureBraidGroup ℓ))
    (hx : ∀ r : ↥(PureBraidGroup (ℓ + 2 * n)) →* ↥(PureBraidGroup (ℓ + 2 * n)),
      (∀ a b : Fin (ℓ + 2 * n), ∀ z : ↥(PureBraidGroup (ℓ + 2 * n)),
        (z : BraidGroup (ℓ + 2 * n)) = PureBraidGroup.A a b →
          r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
      r x = r (PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀)) :
    SlotEq Ψ (plug η ev 1 (framedPlat ev L hℓ ι τ θ x t)) (ι ≫ braidMap L hℓ x₀ ≫ τ) := by
  refine (plug_one_leafPlat η ev hpair _ ι x τ (fun i => θ (t i)) (fun i X => hθfam (t i) X)
    fun i => hθ₁ (t i)).trans (.of_eq ?_)
  obtain ⟨r, hr⟩ := PureBraid.exists_forget
    (Finset.univ.filter fun a : Fin (ℓ + 2 * n) => ℓ ≤ a.val)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hU : (L ++ legsList (𝟙_ C) (𝟙_ C) n).length = ℓ + 2 * n := by
    simp [length_legsList, hℓ]
  have e : braidMap (L ++ legsList (𝟙_ C) (𝟙_ C) n) hU x =
      braidMap (L ++ legsList (𝟙_ C) (𝟙_ C) n) hU
        (PureBraidGroup.inclLE (Nat.le_add_right _ _) x₀) := by
    have key : ∀ {U : List C}, U = List.replicate (2 * n) (𝟙_ C) →
        ∀ (hU : (L ++ U).length = ℓ + 2 * n) (z : ↥(PureBraidGroup (ℓ + 2 * n))),
          braidMap (L ++ U) hU z = braidMap (L ++ U) hU (r z) := by
      rintro _ rfl hU z
      exact braidMap_units_forget hℓ hU hr z
    rw [key (legsList_unit n) hU x, hx r hr, ← key (legsList_unit n) hU]
  rw [e, braidMap_inclLE (Nat.le_add_right _ _) L _ hℓ hU]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, emptyArcs_capsMany, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

end LinkedRings

/-- **Twists of the ends and legs are forgotten**, read in the order of the ends and legs. -/
theorem forget_conj_ends {g a n : ℕ} {w : List (ℕ × Bool)}
    (hw : ∀ c ∈ w, c.1 + 1 < 2 * (g + a)) (x : ↥(PureBraidGroup (2 * g + 2 * n)))
    (hx : x ∈ Subgroup.closure {z | ∃ c b : Fin (2 * g + 2 * n), 2 * g ≤ b.val ∧ z = pureA c b})
    (r : ↥(PureBraidGroup (2 * (g + a) + 2 * n)) →* ↥(PureBraidGroup (2 * (g + a) + 2 * n)))
    (hr : ∀ c b : Fin (2 * (g + a) + 2 * n), ∀ z : ↥(PureBraidGroup (2 * (g + a) + 2 * n)),
      (z : BraidGroup (2 * (g + a) + 2 * n)) = PureBraidGroup.A c b →
        r z = if 2 * (g + a) ≤ c.val ∨ 2 * (g + a) ≤ b.val then 1 else z) :
    r (MulAut.conjNormal (wordProd (σNat _) (w ++ pairsLast g a n))⁻¹
      (PureBraidGroup.inclLE (endsLegs_le g a n) x)) = 1 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = wordProd (σNat (2 * (g + a) + 2 * n)) (w ++ pairsLast g a n) :=
    ⟨_, rfl⟩
  rw [← hβ]
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨c, b, hb, rfl⟩ := hz
    obtain ⟨c', hc'⟩ := (BraidGroup.toPerm _ β).surjective (Fin.castLE (endsLegs_le g a n) c)
    let b' : Fin (2 * (g + a) + 2 * n) := ⟨b.val + 2 * a, by omega⟩
    have hb' : BraidGroup.toPerm _ β b' = Fin.castLE (endsLegs_le g a n) b := by
      rw [hβ]
      refine toPerm_wordProd_eq ?_
      rw [getElem?_platWord g a n _ hw (by simp; omega), if_neg (by simp; omega),
        if_pos (by simp)]
      simp [b']
    have hleg : 2 * (g + a) ≤ b'.val := by
      show 2 * (g + a) ≤ b.val + 2 * a
      omega
    have e : PureBraidGroup.inclLE (endsLegs_le g a n) (pureA c b) =
        pureA (BraidGroup.toPerm _ β c') (BraidGroup.toPerm _ β b') := by
      rw [hc', hb']
      exact PureBraidGroup.inclLE_mk_A _ _ _
    rw [e, (PureBraid.sameLinking_conjNormal_pureA β (Or.inr hleg)).2 r hr, hr c' b' _ rfl,
      if_pos (Or.inr hleg)]
  | one => simp only [map_one (PureBraidGroup.inclLE _), map_one (MulAut.conjNormal β⁻¹), map_one r]
  | mul y z _ _ hy hz =>
    rw [map_mul (PureBraidGroup.inclLE _), map_mul (MulAut.conjNormal β⁻¹), map_mul r, hy, hz,
      one_mul]
  | inv y _ hy =>
    rw [map_inv (PureBraidGroup.inclLE _), map_inv (MulAut.conjNormal β⁻¹), map_inv r, hy, inv_one]

end FiniteTypeFoundations

end
