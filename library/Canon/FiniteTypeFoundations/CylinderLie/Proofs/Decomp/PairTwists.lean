/-
Twists of the right legs of capped leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PairPlaces
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistAt

/-!
# Twists of right legs

The two legs of a leaf, taken as one band, end at a cap, so its twists next to the caps are
trivial: a twist of the right leg is undone there by twists of left legs, also under braids
which do not see the leaves, as these go over to the product.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_braidMap_appendIso`: braids of the first bands alone.
* `FiniteTypeFoundations.LinkedRings.exists_leafPlat_pairTwist`: twists of a right leg.
-/

open CategoryTheory MonoidalCategory Braid
open FiniteTypeFoundations.CylinderLie (mk_claspAt)

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C}

/-- Endomorphisms of the first bands as endomorphisms of all. -/
private def leftBands (L R : List C) : End (prodList L) →* End (prodList (L ++ R)) where
  toFun f := (appendIso L R).inv ≫ f ▷ prodList R ≫ (appendIso L R).hom
  map_one' := by simp [End.one_def]
  map_mul' f g := by simp [End.mul_def, comp_whiskerRight]

/-- **A braid which is trivial when the last bands are forgotten is one of the first bands.** -/
theorem exists_braidMap_appendIso (L R : List C) {N : ℕ} (hN : (L ++ R).length = N)
    {r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N)}
    (hr : ∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = PureBraidGroup.A a b →
      r z = if L.length ≤ a.val ∨ L.length ≤ b.val then 1 else z)
    {h : ↥(PureBraidGroup N)} (hh : r h = h) :
    ∃ f : prodList L ⟶ prodList L,
      braidMap (L ++ R) hN h ≫ (appendIso L R).inv = (appendIso L R).inv ≫ f ▷ prodList R := by
  let S := ((Units.map (leftBands L R)).range).comap (bandsHom (L ++ R) hN)
  have hgen : ∀ a b : Fin N, a < b → b.val < L.length → pureA a b ∈ S := fun a b hab hb => by
    refine inv_mem_iff.1 ?_
    have ha : a.val < L.length := lt_trans (Fin.lt_def.1 hab) hb
    obtain ⟨ws, hws, hmk⟩ := mk_claspAt (N := L.length) ⟨a, ha⟩ ⟨b, hb⟩ hab
    refine ⟨bandsHom L rfl (pureA (⟨a, ha⟩ : Fin L.length) ⟨b, hb⟩)⁻¹, Units.ext ?_⟩
    show (appendIso L R).inv ≫
        braidMap L rfl (pureA (⟨a, ha⟩ : Fin L.length) ⟨b, hb⟩)⁻¹ ▷ prodList R ≫
          (appendIso L R).hom = braidMap (L ++ R) hN (pureA a b)⁻¹
    rw [braidMap_inv_pureA L rfl (show (⟨a, ha⟩ : Fin L.length) < ⟨b, hb⟩ from hab),
      braidMap_inv_pureA (L ++ R) hN hab]
    have hp : permuteBy (claspAt a b) L = L := by
      rw [← hws]
      exact permuteBy_positions_of_mem (hmk ▸ inv_mem (PureBraidGroup.A_mem _ _)) rfl
    refine (wordMap_eq ?_).symm
    rw [crossTo_appendTo R _ L fun c hc => lt_of_mem_positions (v := ws) (hws ▸ hc),
      crossTo_eq_wordMap hp]
    rfl
  have hle : (⊤ : Subgroup ↥(PureBraidGroup N)) ≤ S.comap r := by
    rw [← closure_pureA, Subgroup.closure_le]
    rintro _ ⟨a, b, -, rfl⟩
    show r (pureA a b) ∈ S
    rw [hr a b _ rfl]
    split_ifs with hc
    · exact one_mem S
    · obtain ⟨ha, hb⟩ := not_or.1 hc
      rcases lt_trichotomy a b with h' | rfl | h'
      · exact hgen a b h' (not_le.1 hb)
      · rw [show pureA a a = 1 from Subtype.ext (PureBraidGroup.A_self a)]
        exact one_mem S
      · rw [show pureA a b = pureA b a from Subtype.ext (PureBraidGroup.A_symm a b)]
        exact hgen b a h' (not_le.1 ha)
  obtain ⟨f, hf⟩ := show h ∈ S from hh ▸ hle (Subgroup.mem_top h)
  refine ⟨f.1, ?_⟩
  rw [← show (appendIso L R).inv ≫ f.1 ▷ prodList R ≫ (appendIso L R).hom =
    braidMap (L ++ R) hN h from congrArg Units.val hf]
  simp

/-- **A twist of a right leg next to the caps is one of left legs.** -/
theorem exists_leafPlat_pairTwist {Z T : C} {L : List C} {n N : ℕ}
    (hN : (L ++ legsList s s' n).length = N) (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T)
    (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) {r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N)}
    (hr : ∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = PureBraidGroup.A a b →
      r z = if L.length ≤ a.val ∨ L.length ≤ b.val then 1 else z)
    (i : Fin n) (p q : Fin N) (hp : (p : ℕ) = L.length + 2 * i + 1) :
    ∃ ρ ∈ Subgroup.closure {x : ↥(PureBraidGroup N) |
        ∃ (j : Fin n) (a b : Fin N), (a : ℕ) = L.length + 2 * j ∧ x = pureA a b},
      ∀ h, r h = h → ∀ w,
        leafPlat hN ι (h * (pureA p q * ρ) * h⁻¹ * w) τ κ = leafPlat hN ι w τ κ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := p.isLt; omega⟩
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : Fin M, p = p₀.succ :=
    ⟨⟨L.length + 2 * i, by have := p.isLt; omega⟩, Fin.ext (by simp [hp])⟩
  have hp₀ : p₀.val = L.length + 2 * i := by simpa using hp
  obtain ⟨t, ρ, hρ, hd⟩ := exists_doubleAt_pureA p₀ q
  refine ⟨ρ, Subgroup.closure_mono ?_ hρ, fun h hh w => ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨i, p₀.castSucc, b, by simpa using hp₀, rfl⟩
  -- the twist of the pair band ends at the cap
  have hcap : ∀ τ' : prodList L ⟶ T,
      braidMap (L ++ legsList s s' n) hN (pureA p₀.succ q * ρ) ≫
          (appendIso L (legsList s s' n)).inv ≫
            (τ' ⊗ₘ ((legsIso s s' n).hom ≫ capsList κ)) ≫ (ρ_ T).hom =
        (appendIso L (legsList s s' n)).inv ≫
          (τ' ⊗ₘ ((legsIso s s' n).hom ≫ capsList κ)) ≫ (ρ_ T).hom := fun τ' => by
    obtain ⟨A, B, a, b, ψ, k, e, hA, hK⟩ :=
      ((hasCapAt_capsList κ i).append L).comp (τ' ▷ 𝟙_ C ≫ (ρ_ T).hom)
    have hlen : (A ++ 𝟙_ C :: B).length = M := by
      have := congrArg List.length e
      simp only [List.length_append, List.length_cons, List.length_nil] at this hN ⊢
      omega
    have hd' : doubleAt p₀ (pureA p₀ t) = doubleAt p₀ (pureA t p₀) :=
      congrArg (doubleAt p₀) (Subtype.ext (PureBraidGroup.A_symm p₀ t))
    have key : ∀ (P : List C) (hP : P.length = M + 1) (e : P = A ++ ([a, b] ++ B)),
        braidMap P hP (pureA p₀.succ q * ρ) ≫
            eqToHom (congrArg prodList e) ≫ outOfBlock A [a, b] B ψ ≫ k =
          eqToHom (congrArg prodList e) ≫ outOfBlock A [a, b] B ψ ≫ k := by
      intro P hP e'
      subst e'
      rw [hd, hd', eqToHom_refl, Category.id_comp, ← Category.assoc,
        doubleAt_pureA_outOfPair ψ hlen hP (by rw [hA, hp₀]) t]
    simp only [MonoidalCategory.tensorHom_def' τ', Category.assoc] at hK ⊢
    rw [hK]
    exact key _ hN e
  obtain ⟨f, hf⟩ := exists_braidMap_appendIso L (legsList s s' n) hN hr hh
  have hout : braidMap (L ++ legsList s s' n) hN h ≫ (appendIso L (legsList s s' n)).inv ≫
      (τ ⊗ₘ ((legsIso s s' n).hom ≫ capsList κ)) ≫ (ρ_ T).hom =
        (appendIso L (legsList s s' n)).inv ≫
          ((f ≫ τ) ⊗ₘ ((legsIso s s' n).hom ≫ capsList κ)) ≫ (ρ_ T).hom := by
    rw [reassoc_of% hf, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  generalize pureA p₀.succ q * ρ = D at hcap ⊢
  simp only [leafPlat, braidMap_mul, Category.assoc]
  rw [hout, hcap, ← hout, ← Category.assoc (braidMap _ hN h⁻¹), ← braidMap_mul, mul_inv_cancel,
    braidMap_one, Category.id_comp]

end FiniteTypeFoundations.LinkedRings

end
