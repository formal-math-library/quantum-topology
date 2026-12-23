/-
Double braidings inside pairs of parallel bands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.Unpair

/-!
# Double braidings inside pairs

Powers of the double braiding on some pairs of parallel bands are a pure braid of the members
which dies when one member of each pair is forgotten.

## Main definitions

* `FiniteTypeFoundations.pairMonodromy`: the double braiding of two parallels.

## Main results

* `FiniteTypeFoundations.exists_pairTwists`: the braid.
-/

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup
open Braid.Combing TangleB TangleB.RibbonCat
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The double braiding of two parallels of a band. -/
def pairMonodromy (a : RibbonCat) : Aut (a ⊗ a) := β_ a a ≪≫ β_ a a

/-- A morphism beside equal objects. -/
theorem whiskerLeft_cast {X X' Y Y' : RibbonCat} (h : X = X') (f : Y ⟶ Y') :
    X ◁ f = eqToHom (congrArg (· ⊗ Y) h) ≫ X' ◁ f ≫ eqToHom (congrArg (· ⊗ Y') h.symm) := by
  subst h
  simp

/-- A morphism followed by equal objects. -/
theorem whiskerRight_cast {X X' Y Y' : RibbonCat} (h : X = X') (f : Y ⟶ Y') :
    f ▷ X = eqToHom (congrArg (Y ⊗ ·) h) ≫ f ▷ X' ≫ eqToHom (congrArg (Y' ⊗ ·) h.symm) := by
  subst h
  simp

/-- The product of the parallels of bands, in blocks. -/
theorem prodList_pairBlock (A R : List RibbonCat) (a : RibbonCat) :
    prodList (A ++ ([a, a] ++ R)) = prodList A ⊗ ((a ⊗ a) ⊗ prodList R) :=
  (prodList_append A _).symm.trans
    (congrArg (prodList A ⊗ ·) (associator_eq a a (prodList R)).symm)

/-- **The powers of a double braiding inside a pair** are the powers of the twist of its two
strands. -/
theorem braidMap_pairMonodromy (A R : List RibbonCat) (a : RibbonCat) {n : ℕ}
    (hn : (A ++ ([a, a] ++ R)).length = n) (p q : Fin n) (hp : p.val = A.length)
    (hq : q.val = A.length + 1) (t : ℤ) :
    braidMap (A ++ ([a, a] ++ R)) hn (pureA p q ^ t) =
      eqToHom (prodList_pairBlock A R a) ≫
        prodList A ◁ ((pairMonodromy a ^ t).hom ▷ prodList R) ≫
          eqToHom (prodList_pairBlock A R a).symm := by
  have one : braidMap (A ++ ([a, a] ++ R)) hn (pureA p q) =
      eqToHom (prodList_pairBlock A R a) ≫
        prodList A ◁ ((pairMonodromy a).hom ▷ prodList R) ≫
          eqToHom (prodList_pairBlock A R a).symm := by
    have hi : A.length < n - 1 := by simp at hn; omega
    let i : Fin (n - 1) := ⟨A.length, hi⟩
    have hmk : BraidGroup.mk n (FreeGroup.mk [(i, true), (i, true)]) = (pureA p q).1 := by
      show _ = PureBraidGroup.A p q
      rw [show FreeGroup.mk [(i, true), (i, true)] = FreeGroup.of i * FreeGroup.of i from rfl,
        map_mul, BraidGroup.mk_of]
      have h := PureBraid.gen_mul_gen (n := n) A.length (by omega)
      rw [gen_of_lt hi] at h
      exact h.trans (congrArg₂ PureBraidGroup.A (Fin.ext hp.symm) (Fin.ext hq.symm))
    rw [show pureA p q = ⟨_, hmk ▸ (pureA p q).2⟩ from Subtype.ext hmk.symm]
    simp only [braidMap, bandsHom_mk]
    refine wordMap_eq ?_
    rw [show positions [(i, true), (i, true)] = shiftBy A.length [(0, true), (0, true)] by
      simp [positions, shiftBy, i]]
    refine (crossTo_shiftBy A _ _).trans (Sigma.ext rfl (heq_of_eq ?_))
    show (appendIso A ([a, a] ++ R)).inv ≫
      prodList A ◁ (((α_ a a (prodList R)).inv ≫ (β_ a a).hom ▷ prodList R ≫
          (α_ a a (prodList R)).hom) ≫
        ((α_ a a (prodList R)).inv ≫ (β_ a a).hom ▷ prodList R ≫ (α_ a a (prodList R)).hom) ≫
          𝟙 (a ⊗ (a ⊗ prodList R))) ≫ (appendIso A ([a, a] ++ R)).hom = _
    have e : ((α_ a a (prodList R)).inv ≫ (β_ a a).hom ▷ prodList R ≫
          (α_ a a (prodList R)).hom) ≫
        ((α_ a a (prodList R)).inv ≫ (β_ a a).hom ▷ prodList R ≫ (α_ a a (prodList R)).hom) ≫
          𝟙 (a ⊗ (a ⊗ prodList R)) =
        eqToHom (associator_eq a a (prodList R)).symm ≫
          ((β_ a a).hom ≫ (β_ a a).hom) ▷ prodList R ≫
            eqToHom (associator_eq a a (prodList R)) := by
      simp [associator_hom_eq, associator_inv_eq]
    erw [e]
    show _ = eqToHom _ ≫ prodList A ◁ (((β_ a a).hom ≫ (β_ a a).hom) ▷ prodList R) ≫ eqToHom _
    generalize ((β_ a a).hom ≫ (β_ a a).hom) ▷ prodList R = f
    rw [appendIso_hom, appendIso_inv]
    have key : ∀ {P X L M : RibbonCat} (h : L = M) (p : P = X ⊗ L) (q : P = X ⊗ M) (f : M ⟶ M),
        eqToHom p ≫ X ◁ (eqToHom h ≫ f ≫ eqToHom h.symm) ≫ eqToHom p.symm =
          eqToHom q ≫ X ◁ f ≫ eqToHom q.symm := by
      intro P X L M h p q f
      subst h
      simp
    exact key _ _ _ f
  induction t using Int.induction_on with
  | zero => simp [braidMap_one, show ((1 : Aut (a ⊗ a))).hom = 𝟙 _ from rfl]
  | succ k ih =>
    rw [zpow_add_one, braidMap_mul, ih, one,
      show (pairMonodromy a ^ ((k : ℤ) + 1)).hom =
        (pairMonodromy a).hom ≫ (pairMonodromy a ^ (k : ℤ)).hom by rw [zpow_add_one]; rfl]
    simp
  | pred k ih =>
    have hinv : braidMap (A ++ ([a, a] ++ R)) hn (pureA p q)⁻¹ =
        eqToHom (prodList_pairBlock A R a) ≫
          prodList A ◁ ((pairMonodromy a).inv ▷ prodList R) ≫
            eqToHom (prodList_pairBlock A R a).symm := by
      have h : braidMap (A ++ ([a, a] ++ R)) hn (pureA p q)⁻¹ ≫
          braidMap (A ++ ([a, a] ++ R)) hn (pureA p q) = 𝟙 _ := by
        rw [← braidMap_mul, mul_inv_cancel, braidMap_one]
      calc _ = braidMap (A ++ ([a, a] ++ R)) hn (pureA p q)⁻¹ ≫
            braidMap (A ++ ([a, a] ++ R)) hn (pureA p q) ≫ (eqToHom (prodList_pairBlock A R a) ≫
              prodList A ◁ ((pairMonodromy a).inv ▷ prodList R) ≫
                eqToHom (prodList_pairBlock A R a).symm) := by
            rw [one]
            simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
            erw [Iso.hom_inv_id]
            simp
        _ = _ := by rw [reassoc_of% h]
    rw [zpow_sub_one, braidMap_mul, ih, hinv,
      show (pairMonodromy a ^ (-(k : ℤ) - 1)).hom =
        (pairMonodromy a).inv ≫ (pairMonodromy a ^ (-(k : ℤ))).hom by rw [zpow_sub_one]; rfl]
    simp

variable {s s' : RibbonCat}

/-- The pairs of the legs are the legs of pairs of parallel arcs. -/
theorem legsList_pairEach : ∀ m, legsList (s ⊗ s) (s' ⊗ s') m = pairEach (legsList s s' m)
  | 0 => rfl
  | m + 1 => congrArg (fun L => (s ⊗ s) :: (s' ⊗ s') :: L) (legsList_pairEach m)

/-- The product of parallel legs among further bands. -/
theorem prodList_twiceLegs (A R : List RibbonCat) (m : ℕ) :
    prodList (A ++ (twiceEach (legsList s s' m) ++ R)) =
      prodList A ⊗ (arcsObj (s ⊗ s) (s' ⊗ s') m ⊗ prodList R) := by
  simp only [← prodList_append, ← prodList_pairEach, ← legsList_pairEach, prodList_legsList]

/-- **Double braidings inside the pairs of first legs** are a braid of the members which dies
when one member of each pair is forgotten. -/
theorem exists_pairTwists : ∀ {m : ℕ} (ts : Fin m → ℤ) (A R : List RibbonCat) {n : ℕ}
    (hn : (A ++ (twiceEach (legsList s s' m) ++ R)).length = n),
    ∃ z : ↥(PureBraidGroup n),
      braidMap (A ++ (twiceEach (legsList s s' m) ++ R)) hn z =
        eqToHom (prodList_twiceLegs A R m) ≫
          prodList A ◁ (arcTwists (fun i => (pairMonodromy s ^ ts i).hom) ▷ prodList R) ≫
            eqToHom (prodList_twiceLegs A R m).symm ∧
      ∀ (W : Finset (Fin n)) (r : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n)),
        (∀ (a b : Fin n) (x : ↥(PureBraidGroup n)), (x : BraidGroup n) = PureBraidGroup.A a b →
          r x = if a ∈ W ∨ b ∈ W then 1 else x) →
        (∀ p q : Fin n, A.length ≤ p.val → p.val < A.length + 4 * m →
          (p.val - A.length) % 2 = 0 → q.val = p.val + 1 → p ∈ W ∨ q ∈ W) → r z = 1
  | 0, ts, A, R, n, hn => ⟨1, by simp [braidMap_one, arcTwists], fun _ r _ _ => map_one r⟩
  | m + 1, ts, A, R, n, hn => by
    have hl := length_twiceEach (legsList s s' m)
    rw [length_legsList] at hl
    have hlen : A.length + (4 * (m + 1) + R.length) = n := by
      simp [legsList, twiceEach] at hn hl ⊢; omega
    have hL : A ++ (twiceEach (legsList s s' (m + 1)) ++ R) =
        A ++ ([s, s] ++ ([s', s'] ++ (twiceEach (legsList s s' m) ++ R))) := by
      simp [legsList, twiceEach]
    have hM : A ++ (twiceEach (legsList s s' (m + 1)) ++ R) =
        (A ++ [s, s, s', s']) ++ (twiceEach (legsList s s' m) ++ R) := by
      simp [legsList, twiceEach]
    obtain ⟨z, hz, hzr⟩ := exists_pairTwists (fun i => ts i.succ) (A ++ [s, s, s', s']) R
      (hM ▸ hn)
    refine ⟨z * pureA ⟨A.length, by omega⟩ ⟨A.length + 1, by omega⟩ ^ ts 0, ?_,
      fun W r hr hW => ?_⟩
    · have h₁ := braidMap_pairMonodromy A ([s', s'] ++ (twiceEach (legsList s s' m) ++ R)) s
        (hL ▸ hn) ⟨A.length, by omega⟩ ⟨A.length + 1, by omega⟩ rfl rfl (ts 0)
      have eA : prodList (A ++ [s, s, s', s']) = prodList A ⊗ ((s ⊗ s) ⊗ (s' ⊗ s')) := by
        simp only [← prodList_append]
        refine congrArg (prodList A ⊗ ·) ?_
        show s ⊗ (s ⊗ (s' ⊗ (s' ⊗ 𝟙_ RibbonCat))) = _
        rw [tensorUnit_eq]
        exact (associator_eq s s (s' ⊗ s')).symm
      have eR : prodList ([s', s'] ++ (twiceEach (legsList s s' m) ++ R)) =
          (s' ⊗ s') ⊗ (arcsObj (s ⊗ s) (s' ⊗ s') m ⊗ prodList R) := by
        simp only [← prodList_append, ← prodList_pairEach, ← legsList_pairEach, prodList_legsList]
        show (s' ⊗ (s' ⊗ 𝟙_ RibbonCat)) ⊗ _ = _
        rw [tensorUnit_eq]
      rw [braidMap_mul, braidMap_congr hL, h₁, braidMap_congr hM, hz,
        whiskerLeft_cast eA, whiskerRight_cast eR]
      show _ = _ ≫ prodList A ◁ (((pairMonodromy s ^ ts 0).hom ▷ (s' ⊗ s') ⊗ₘ
        arcTwists fun i => (pairMonodromy s ^ ts i.succ).hom) ▷ prodList R) ≫ _
      rw [MonoidalCategory.tensorHom_def]
      simp [associator_hom_eq, associator_inv_eq, MonoidalCategory.whiskerLeft_comp,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
      erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans]
    · rw [map_mul, map_zpow, hzr W r hr fun p q h₁ h₂ h₃ h₄ => hW p q
        (by simp at h₁; omega) (by simp at h₂; omega) (by simp at h₁ h₃; omega) h₄,
        hr _ _ _ rfl, if_pos (hW _ _ le_rfl (by simp) (by simp) rfl)]
      simp

end FiniteTypeFoundations

end
