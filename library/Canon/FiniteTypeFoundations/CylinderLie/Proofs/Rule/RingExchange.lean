/-
Exchanges of one ring across a pair of leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormFiltration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Mul
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.ExchangeReduction
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.PairFactor
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.PairSweep
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.FrameSplit
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafBraids
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistAt

/-!
# A ring slides over the two leaves of a pair

Under a frame whose second and third leaves are the two leaves of a pair, the cap of a braid of
the strands after the first does not change when it is conjugated by the twist of the first
strand with these two together.  So the commutator of this twist with such a braid has the trivial
form modulo the next degree, and the maps of forms vanish on all exchanges across a pair.

## Main results

* `CylinderLie.isFrameForm_conj_pair`: the conjugation does nothing to forms.
* `CylinderLie.exchange_of_rename`: exchanges across a pair vanish.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Braid Braid.BraidGroup ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations.LinkedRings FiniteTypeFoundations.PureBraid
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open ChordRoot

variable {g r : ℕ}

/-- **A conjugation by the twist of the first strand with a pair does nothing to forms.** -/
theorem isFrameForm_conj_pair (k : ℕ) {col : Fin (r + 3) → LeafSite g (r + 3)}
    (h : col 1 = .pair 2 true) (q : ↥(PureBraidGroup (r + 2))) {u w : Cylinder g}
    (hu : IsFrameForm col ↑(doubleAt (1 : Fin (r + 2)) (pureA (0 : Fin (r + 2)) 1) *
      shiftHomPure (r + 2) q * (doubleAt (1 : Fin (r + 2)) (pureA (0 : Fin (r + 2)) 1))⁻¹) u)
    (hw : IsFrameForm col ↑(shiftHomPure (r + 2) q) w) :
    YEquivalent k u w := by
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  obtain ⟨R', X', hR', hX', hw⟩ := hw
  show YkEquivalent _ u.1 w.1
  rw [hu, hw]
  refine withCap_plug_congr hR.2 hR'.2 hX hX' fun hW hW' E => ?_
  obtain ⟨κ, W₀, hW₀⟩ := exists_frameLegs_pair hR.1 h
  rw [capBody_frame, hW₀]
  let Z := ofList (pairSigns g)
  let s := pt true
  let s' := pt false
  let x := doubleAt (1 : Fin (r + 2)) (pureA (0 : Fin (r + 2)) 1)
  have hplug : ∀ c : ↥(PureBraidGroup (r + 3)),
      plug (cup true) (cap' true) c (Z ◁ ((s ⊗ s') ◁ dropTwo r κ) ≫ W₀) =
        (ρ_ Z).inv ≫ Z ◁ (clasped (cup true) (cap' true) (r + 3)
          (braidMap (List.replicate (r + 3) s) List.length_replicate c) ≫
            (s ⊗ s') ◁ dropTwo r κ) ≫ W₀ := fun c => by
    rw [plug]
    refine congrArg (fun φ => (ρ_ Z).inv ≫ φ) ?_
    exact (MonoidalCategory.whiskerLeft_comp_assoc Z _ _ W₀).symm
  have hq : braidMap (List.replicate (r + 3) s) List.length_replicate (shiftHomPure (r + 2) q) =
      s ◁ braidMap (List.replicate (r + 2) s) List.length_replicate q :=
    braidMap_shift s List.length_replicate (coe_shiftHomPure q)
  have hxx : braidMap (List.replicate (r + 3) s) List.length_replicate x ≫
      braidMap (List.replicate (r + 3) s) List.length_replicate x⁻¹ = 𝟙 _ := by
    rw [← braidMap_mul, inv_mul_cancel, braidMap_one]
  refine congrArg (fun φ => presentedUpTo g g k (E ≫ φ)) ?_
  refine (hplug _).trans (Eq.trans ?_ (hplug _).symm)
  rw [braidMap_mul, braidMap_mul, hq]
  refine congrArg (fun φ => (ρ_ Z).inv ≫ Z ◁ φ ≫ W₀) ?_
  exact clasped_conj_dropPair (cup true) (cap' true) r κ
    (braidMap_doubleAt_pureA_zero_one s r) hxx _

/-- A straight strand before carries a twist of two strands to that of the next two. -/
private theorem shiftHomPure_pureA {n : ℕ} {s t : Fin n} (h : s < t) :
    shiftHomPure n (pureA s t) = pureA s.succ t.succ := by
  refine Subtype.ext ?_
  show shiftHom 1 (N := n + 1) (by omega : 1 + n ≤ n + 1) (PureBraidGroup.A s t) =
    PureBraidGroup.A s.succ t.succ
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  obtain ⟨d, rfl⟩ : ∃ d, t = s + 1 + d := ⟨t - (s + 1), by
    simp only [Fin.lt_def] at h; omega⟩
  clear h
  induction d with
  | zero =>
    have e := PureBraidGroup.A_adjacent (n := n + 1) ⟨s + 1, by omega⟩
    rw [show PureBraidGroup.A (⟨s, hs⟩ : Fin n) ⟨s + 1 + 0, ht⟩ = σ ⟨s, by omega⟩ ^ 2 from
      PureBraidGroup.A_adjacent (n := n) ⟨s, by omega⟩, map_pow, shiftHom_σ]
    refine Eq.trans ?_ e.symm
    simp [Nat.add_comm 1 s]
  | succ d ih =>
    have hlt : (⟨s, hs⟩ : Fin n) < ⟨s + 1 + d, by omega⟩ := by simp [Fin.lt_def]; omega
    have e₁ := PureBraidGroup.A_succ_right hlt (t := ⟨s + 1 + d, by omega⟩) ht
    have e₂ := PureBraidGroup.A_succ_right (Fin.succ_lt_succ_iff.2 hlt)
      (by simp; omega : (⟨s + 1 + d, _⟩ : Fin n).succ.val + 1 < n + 1)
    refine Eq.trans ?_ e₂.symm
    rw [show (⟨s + 1 + (d + 1), ht⟩ : Fin n) = ⟨s + 1 + d + 1, ht⟩ from rfl, e₁, map_mul,
      map_mul, map_inv, ih (by omega), shiftHom_σ]
    simp [Fin.succ, Nat.add_comm 1]

/-- A bracketing away from the first and the third strand comes from the strands after the
first. -/
private theorem exists_shift_preimage {θ : DrinfeldKohnoLieAlgebra ℚ (r + 2) →ₗ⁅ℚ⁆
      DrinfeldKohnoLieAlgebra ℚ (r + 3)}
    (hθ : ∀ p q, θ (genFamily ℚ p q) = genFamily ℚ p.succ q.succ) {S : Finset (Fin (r + 3))}
    {Y : FreeLieAlgebra ℚ (Fin (r + 3))} (hY : Bracketing S Y) (h0 : (0 : Fin (r + 3)) ∉ S)
    (h2 : (2 : Fin (r + 3)) ∉ S) :
    ∃ z ∈ gradedPart ℚ (r + 2) S.card, θ z = fromRoot (genFamily ℚ) 2 Y := by
  induction hY with
  | of p =>
    obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 fun e : p = 0 => h0 (by simp [e])
    have hne : (1 : Fin (r + 2)) ∉ ({p} : Finset (Fin (r + 2))) := fun e =>
      h2 (by simp [← Finset.mem_singleton.1 e])
    refine ⟨fromRoot (genFamily ℚ) 1 (FreeLieAlgebra.of ℚ p), ?_, ?_⟩
    · simpa using fromRoot_mem_gradedPart (R := ℚ) (Bracketing.of p) hne
    · rw [FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply, hθ]
      exact congrArg (genFamily ℚ · p.succ) (Fin.ext (by simp))
  | @lie S T J K hST _ _ ihJ ihK =>
    simp only [Finset.mem_union, not_or] at h0 h2
    obtain ⟨_, ⟨a, ha, rfl⟩, eJ⟩ := ihJ h0.1 h2.1
    obtain ⟨_, ⟨b, hb, rfl⟩, eK⟩ := ihK h0.2 h2.2
    refine ⟨_, ⟨⁅a, b⁆, ?_, rfl⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hST]
      exact FreeLieAlgebra.lie_mem_gradedPart ha hb
    · rw [LieHom.map_lie, ← eJ, ← eK, ← LieHom.map_lie]
      exact congrArg θ (LieHom.map_lie _ a b)

variable {T : CongruenceFiltration (Cylinder g)}

/-- The commutator with the twist has the trivial class. -/
private theorem ring_class_eq_zero (hT : IsYFiltration T) (hr : 1 ≤ r)
    (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) →
      DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] RationalAssociatedGraded T)
    (hφ : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col →
      ∀ c ∈ pureLCS n (⟨r + 1, r.succ_pos⟩ : ℕ+), ∀ (u : Cylinder g)
        (hu : T.rel (⟨r + 1, r.succ_pos⟩ : ℕ+) u 1), IsFrameForm col ↑c u →
          φ col (infinitesimalClass ℚ (r + 1) c) =
            rationalPieceClass T (⟨r + 1, r.succ_pos⟩ : ℕ+) u hu)
    {col : Fin (r + 3) → LeafSite g (r + 3)} (hcol : IsFramePlaces col)
    (h : col 1 = .pair 2 true) {Y : FreeLieAlgebra ℚ (Fin (r + 3))}
    (hY : Bracketing ({0, 2} : Finset (Fin (r + 3)))ᶜ Y) :
    φ col ⁅genFamily ℚ (0 : Fin (r + 3)) 1 + genFamily ℚ (0 : Fin (r + 3)) 2,
      fromRoot (genFamily ℚ) (2 : Fin (r + 3)) Y⁆ = 0 := by
  let x := doubleAt (1 : Fin (r + 2)) (pureA (0 : Fin (r + 2)) 1)
  have v2 : ((2 : Fin (r + 3)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < r + 3 by omega)
  have hx : infinitesimalClass ℚ 0 x =
      genFamily ℚ (0 : Fin (r + 3)) 1 + genFamily ℚ (0 : Fin (r + 3)) 2 := by
    have hfib : ∀ (a : Fin (r + 2)) (y : Fin (r + 3)),
        y ∈ strandsOver (Fin.predAbove (1 : Fin (r + 2))) a ↔
          (if 1 < (y : ℕ) then (y : ℕ) - 1 else y) = a := fun a y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.predAbove]
      split_ifs with e₁ e₂ e₂ <;>
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_one] at e₁ <;>
        simp only [Fin.ext_iff, Fin.val_pred, Fin.coe_castPred] <;> omega
    have h0 : strandsOver (Fin.predAbove (1 : Fin (r + 2))) 0 = {(0 : Fin (r + 3))} := by
      ext y
      rw [hfib]
      simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    have h1 : strandsOver (Fin.predAbove (1 : Fin (r + 2))) 1 = {(1 : Fin (r + 3)), 2} := by
      ext y
      rw [hfib]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_one, v2]
      split_ifs <;> omega
    rw [infinitesimalClass_doubleAt (1 : Fin (r + 2)) (by simp), h0, h1, Finset.sum_singleton,
      Finset.sum_pair (fun e => absurd (congrArg Fin.val e)
        (by simp [Nat.mod_eq_of_lt (show 2 < r + 3 by omega)]))]
  obtain ⟨θ, hθ, -⟩ := exists_rename (R := ℚ) (Fin.succ_injective (r + 2))
  obtain ⟨z, hz, hzY⟩ := exists_shift_preimage hθ hY (by simp) (by simp)
  have hcard : ({0, 2} : Finset (Fin (r + 3)))ᶜ.card = r + 1 := by
    rw [Finset.card_compl, Finset.card_pair (fun e => absurd (congrArg Fin.val e)
      (by simp [Nat.mod_eq_of_lt (show 2 < r + 3 by omega)])),
      Fintype.card_fin]
    omega
  rw [hcard, ← span_infinitesimalClass_eq ℚ (r + 2) r] at hz
  rw [← hzY, ← hx]
  clear hzY
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, lie_add, map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, lie_smul, map_smul, ha, smul_zero]
  | mem z hz =>
    obtain ⟨q, hq, rfl⟩ := hz
    let q' := shiftHomPure (r + 2) q
    have hq' : q' ∈ pureLCS (r + 3) r := Subgroup.map_mem_lowerCentralSeries _ le_top hq
    have hclass : infinitesimalClass ℚ r q' = θ (infinitesimalClass ℚ r q) :=
      DeepBraid.infinitesimalClass_map (shiftHomPure (r + 2)) θ (fun s t hst => by
        rw [shiftHomPure_pureA hst, infinitesimalClass_pureA (Fin.succ_lt_succ_iff.2 hst).ne,
          infinitesimalClass_pureA hst.ne, ← genFamily_of_ne ℚ, ← genFamily_of_ne ℚ, hθ]) r q hq
    let c := ⁅x, q'⁆
    have hc : c ∈ pureLCS (r + 3) (r + 1) := by
      show ⁅x, q'⁆ ∈ _
      rw [← commutatorElement_inv]
      exact inv_mem (Subgroup.commutator_mem_commutator hq' (Subgroup.mem_top _))
    have hcls : infinitesimalClass ℚ (r + 1) c =
        ⁅infinitesimalClass ℚ 0 x, infinitesimalClass ℚ r q'⁆ := by
      have hc' : c ∈ (⊤ : Subgroup ↥(PureBraidGroup (r + 3))).lowerCentralSeries (0 + r + 1) := by
        rwa [Nat.zero_add]
      have e := infinitesimalClass_commutator (F := ℚ) (a := 0) (Subgroup.mem_top x) hq' hc'
      rwa [Nat.zero_add] at e
    let K : ℕ+ := ⟨r + 1, r.succ_pos⟩
    obtain ⟨uc, huc⟩ := exists_frameForm (g := g) K col hcol c hc
    obtain ⟨uq, huq⟩ := exists_frameForm (g := g) ⟨r, hr⟩ col hcol q' hq'
    obtain ⟨a, ha⟩ := exists_frameForm (g := g) ⟨r, hr⟩ col hcol (c * q')
      (mul_mem (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ r) hc) hq')
    have hrel : ∀ {l : ℕ} {v w : Cylinder g}, 1 ≤ l → YEquivalent l v w → T.rel l v w :=
      fun {l v w} hl e => (hT.2 ⟨l, hl⟩ v w).2 e
    obtain ⟨w, hw, hprod⟩ := exists_frameForm_mul K ⟨r, hr⟩ hc hq' huc huq
    have h₁ : T.rel (r + 2) (uc * uq) w :=
      T.rel_antitone (show r + 2 ≤ (K : ℕ) + r by simp [K]; omega)
        (hrel (by simp [K]; omega) hprod)
    have h₂ : T.rel (r + 2) a w :=
      hrel (by omega) (frameForm_split K hc
        (Subgroup.lowerCentralSeries_antitone _ hr hq') ha hw)
    have h₃ : T.rel (r + 2) a uq := hrel (by omega) (isFrameForm_conj_pair (r + 2) h q
      (by
        rw [show c * q' = x * q' * x⁻¹ by
          simp only [c, commutatorElement_def]; group] at ha
        exact ha) huq)
    have h₄ : T.rel (r + 2) uc 1 := by
      have e := (T.rel _).trans h₁ ((T.rel _).trans ((T.rel _).symm h₂) h₃)
      refine (Con.eq _).1 (((T.isUnit (r + 1)) ((T.rel (r + 2)).mk' uq)).mul_right_cancel ?_)
      show (T.rel (r + 2)).mk' uc * (T.rel (r + 2)).mk' uq =
        (T.rel (r + 2)).mk' 1 * (T.rel (r + 2)).mk' uq
      rw [← map_mul, map_one, one_mul]
      exact (Con.eq _).2 e
    rw [← hclass, ← hcls, hφ col hcol c hc uc (huc.rel_one hT K hc) huc]
    exact rationalClass_eq_zero T K _ h₄

/-- **Exchanges across a pair vanish.** -/
theorem exchange_of_rename (hT : IsYFiltration T) (k : ℕ+)
    (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) →
      DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] RationalAssociatedGraded T)
    (hφ : ∀ {n} (col : Fin n → LeafSite g n), IsFramePlaces col → ∀ c ∈ pureLCS n k,
      ∀ (u : Cylinder g) (hu : T.rel k u 1), IsFrameForm col ↑c u →
        φ col (infinitesimalClass ℚ k c) = rationalPieceClass T k u hu)
    (hrename : ∀ {m} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin ((k : ℕ) + 2) → Fin m), Function.Injective f →
      ∀ θ : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m,
        (∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) →
        HasLeafMap T k θ (fun a => (col (f a)).restrict f) col)
    (col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)) (hcol : IsFramePlaces col)
    (a b : Fin ((k : ℕ) + 2)) (hab : col a = .pair b true)
    (S : Finset (Fin ((k : ℕ) + 2))) (X Y : FreeLieAlgebra ℚ (Fin ((k : ℕ) + 2)))
    (ha : a ∉ S) (hb : b ∉ S) (hX : Bracketing S X) (hY : Bracketing (insert b S)ᶜ Y) :
    φ col ⁅fromRoot (genFamily ℚ) a X + fromRoot (genFamily ℚ) b X,
      fromRoot (genFamily ℚ) b Y⁆ = 0 := by
  refine exchange_of_ring k φ hφ (fun col hcol c hc => ?_) hrename (fun col hcol hk h Y hY => ?_)
    col hcol a b hab S X Y ha hb hX hY
  · obtain ⟨u, hu⟩ := exists_frameForm k col hcol c hc
    exact ⟨u, hu.rel_one hT k hc, hu⟩
  · obtain ⟨k, hk₀⟩ := k
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    exact ring_class_eq_zero hT (by simp at hk; omega) φ hφ hcol h hY

end FiniteTypeFoundations.CylinderLie

end
