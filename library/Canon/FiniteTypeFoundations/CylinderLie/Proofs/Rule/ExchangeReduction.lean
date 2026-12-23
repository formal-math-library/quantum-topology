/-
Exchanges across a pair reduced to one ring.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafMaps
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledLeaves
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ExchangeLetters

/-!
# Exchanges across a pair reduced to one ring

The linear maps of forms vanish on all exchanges across the leaves of a pair if they vanish on
the exchanges of one letter: the strands are renamed so that this letter is the first and the
pair the next two, and three strands leave only the four-term relation.

## Main results

* `CylinderLie.exchange_of_ring`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot Braid

/-- A bracketing of one letter is that letter. -/
private theorem eq_of_bracketing_singleton {X : Type*} [DecidableEq X] {S : Finset X}
    {J : FreeLieAlgebra ℚ X} (hJ : Bracketing S J) {a : X} (h : S = {a}) :
    J = FreeLieAlgebra.of ℚ a := by
  have hne : ∀ {S : Finset X} {J : FreeLieAlgebra ℚ X}, Bracketing S J → S.Nonempty :=
    fun h => by
      induction h with
      | of p => exact Finset.singleton_nonempty p
      | lie _ _ _ ih _ => exact ih.mono Finset.subset_union_left
  cases hJ with
  | of p => rw [Finset.singleton_inj.mp h]
  | lie hST hS hT =>
    obtain ⟨x, hx⟩ := hne hS
    obtain ⟨y, hy⟩ := hne hT
    have e₁ := Finset.mem_singleton.mp (h ▸ Finset.mem_union_left _ hx)
    have e₂ := Finset.mem_singleton.mp (h ▸ Finset.mem_union_right _ hy)
    exact absurd hy (Finset.disjoint_left.mp hST (e₂.trans e₁.symm ▸ hx))

/-- A permutation with three given values at the first three strands. -/
private theorem exists_perm_three {n : ℕ} (i j l s a b : Fin n) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b) :
    ∃ f : Equiv.Perm (Fin n), f i = s ∧ f j = a ∧ f l = b := by
  let f₁ := Equiv.swap i s
  let f₂ := f₁.trans (Equiv.swap (f₁ j) a)
  have h₁ : f₁ j ≠ s := fun e => hij.symm (f₁.injective (e.trans (Equiv.swap_apply_left i s).symm))
  have h₂i : f₂ i = s := by
    simp only [f₂, f₁, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h₁.symm hsa
  have h₂j : f₂ j = a := by simp [f₂, Equiv.swap_apply_left]
  have hli : f₂ l ≠ s := fun e => hil.symm (f₂.injective (e.trans h₂i.symm))
  have hlj : f₂ l ≠ a := fun e => hjl.symm (f₂.injective (e.trans h₂j.symm))
  refine ⟨f₂.trans (Equiv.swap (f₂ l) b), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, h₂i]
    exact Equiv.swap_apply_of_ne_of_ne hli.symm hsb
  · rw [Equiv.trans_apply, h₂j]
    exact Equiv.swap_apply_of_ne_of_ne hlj.symm hab
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)}

/-- **Exchanges across a pair vanish if those of one ring do.** -/
theorem exchange_of_ring (k : ℕ+)
    (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ]
        RationalAssociatedGraded T)
    (hφ : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
      ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
        φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu)
    (hex : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
      ∃ u : Cylinder g, T.rel k u 1 ∧ IsFrameForm col ↑c u)
    (hrename : ∀ {m} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin ((k : ℕ) + 2) → Fin m), Function.Injective f →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m,
        (∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) →
        HasLeafMap T k θ (fun a => (col (f a)).restrict f) col)
    (hring : ∀ (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)), IsFramePlaces col →
      1 < (k : ℕ) → col 1 = .pair 2 true → ∀ Y : FreeLieAlgebra ℚ (Fin ((k : ℕ) + 2)),
      Bracketing ({0, 2} : Finset (Fin ((k : ℕ) + 2)))ᶜ Y →
      φ col ⁅genFamily ℚ (0 : Fin ((k : ℕ) + 2)) 1 + genFamily ℚ (0 : Fin ((k : ℕ) + 2)) 2,
        fromRoot (genFamily ℚ) (2 : Fin ((k : ℕ) + 2)) Y⁆ = 0)
    (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) (hcol : IsFramePlaces col)
    (a b : Fin ((k : ℕ) + 2)) (hab : col a = .pair b true)
    (S : Finset (Fin ((k : ℕ) + 2))) (X Y : FreeLieAlgebra ℚ (Fin ((k : ℕ) + 2)))
    (ha : a ∉ S) (hb : b ∉ S) (hX : Bracketing S X) (hY : Bracketing (insert b S)ᶜ Y) :
    φ col ⁅fromRoot (genFamily ℚ) a X + fromRoot (genFamily ℚ) b X,
      fromRoot (genFamily ℚ) b Y⁆ = 0 := by
  have hne : a ≠ b := (hcol a b true hab).1.symm
  refine apply_exchange_eq_zero isInfinitesimalBraid_genFamily (φ col) hne
    (fun s Y has hbs hY => ?_) ha hb hX hY
  rcases eq_or_lt_of_le (show 1 ≤ (k : ℕ) from k.pos) with hk | hk
  · -- three strands
    have hset : ({s, b} : Finset (Fin ((k : ℕ) + 2)))ᶜ = {a} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ?_) ?_).symm
      · simp [has, hne]
      · rw [Finset.card_compl, Finset.card_pair hbs.symm, Fintype.card_fin,
          Finset.card_singleton]
        omega
    rw [eq_of_bracketing_singleton hY hset, FreeLieAlgebra.lift_of_apply, genFamily_comm ℚ b a,
      ← lie_skew, lie_genFamily_add ℚ a b s hne has hbs, neg_zero, map_zero]
  · have h2lt : 2 % ((k : ℕ) + 2) = 2 := Nat.mod_eq_of_lt (by omega)
    have h01 : (0 : Fin ((k : ℕ) + 2)) ≠ 1 := by simp
    have h02 : (0 : Fin ((k : ℕ) + 2)) ≠ 2 := by simp [Fin.ext_iff, h2lt]
    have h12 : (1 : Fin ((k : ℕ) + 2)) ≠ 2 := by simp [Fin.ext_iff, h2lt]
    obtain ⟨f, hfs, hfa, hfb⟩ := exists_perm_three (0 : Fin ((k : ℕ) + 2)) 1 2 s a b h01 h02 h12
      has.symm hbs.symm hne
    obtain ⟨θ, hgen, hroot⟩ := exists_rename (R := ℚ) f.injective
    have hY' := bracketing_map (R := ℚ) f.symm.injective hY
    set Y' := FreeLieAlgebra.lift ℚ (fun p => FreeLieAlgebra.of ℚ (f.symm p)) Y with hY'def
    have hback : FreeLieAlgebra.lift ℚ (fun p => FreeLieAlgebra.of ℚ (f p)) Y' = Y := by
      refine LieHom.congr_fun (FreeLieAlgebra.hom_ext (F₂ := LieHom.id) fun p => ?_ :
        (FreeLieAlgebra.lift ℚ fun p => FreeLieAlgebra.of ℚ (f p)).comp
          (FreeLieAlgebra.lift ℚ fun p => FreeLieAlgebra.of ℚ (f.symm p)) = _) Y
      simp
    have hset : (({s, b} : Finset (Fin ((k : ℕ) + 2)))ᶜ).image f.symm = {0, 2}ᶜ := by
      ext x
      simp [Finset.mem_image, ← Equiv.eq_symm_apply, ← hfs, ← hfb]
    rw [hset] at hY'
    have h2 : (2 : Fin ((k : ℕ) + 2)) ∉ ({0, 2} : Finset (Fin ((k : ℕ) + 2)))ᶜ := by simp
    have hmem : ⁅genFamily ℚ (0 : Fin ((k : ℕ) + 2)) 1 + genFamily ℚ (0 : Fin ((k : ℕ) + 2)) 2,
        fromRoot (genFamily ℚ) (2 : Fin ((k : ℕ) + 2)) Y'⁆ ∈
          gradedPart ℚ ((k : ℕ) + 2) ((k : ℕ) + 1) := by
      have hone : ∀ q : Fin ((k : ℕ) + 2), q ≠ 0 →
          genFamily ℚ (0 : Fin ((k : ℕ) + 2)) q ∈ gradedPart ℚ ((k : ℕ) + 2) 1 := fun q hq => by
        simpa using fromRoot_mem_gradedPart (R := ℚ) (v := (0 : Fin ((k : ℕ) + 2)))
          (Bracketing.of q) (by simpa using hq.symm)
      obtain ⟨x, hx, ex⟩ := Submodule.add_mem _ (hone 1 h01.symm)
        (hone 2 h02.symm)
      obtain ⟨y, hy, ey⟩ := fromRoot_mem_gradedPart (R := ℚ) hY' h2
      refine ⟨⁅x, y⁆, ?_, ?_⟩
      · have := FreeLieAlgebra.lie_mem_gradedPart hx hy
        rwa [Finset.card_compl, Finset.card_pair h02,
          Fintype.card_fin, show 1 + ((k : ℕ) + 2 - 2) = (k : ℕ) + 1 by omega] at this
      · rw [← ex, ← ey]
        exact LieHom.map_lie _ x y
    have h1 : (col (f 1)).restrict f = .pair 2 true := by
      rw [hfa, hab, ← hfb, restrict_pair_apply f.injective]
    have h := (hrename col hcol f f.injective θ hgen).apply_eq k φ hφ hex
      (hcol.restrict f.injective) hcol hmem
    rw [hring _ (hcol.restrict f.injective) hk h1 Y' hY', LieHom.map_lie, map_add, hgen, hgen,
      hroot, hback, hfs, hfa, hfb, genFamily_comm ℚ s a, genFamily_comm ℚ s b] at h
    exact h.symm

end FiniteTypeFoundations.CylinderLie

end
