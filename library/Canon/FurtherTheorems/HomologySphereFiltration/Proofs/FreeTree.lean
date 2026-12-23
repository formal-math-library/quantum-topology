/-
A free leaf kills trees.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameLinking
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.Rename
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.RingExchange
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs.FreeLeaf
import Canon.FurtherTheorems.HomologySphereFiltration.Proofs.TrivialForms

/-!
# A free leaf kills trees with two vertices or more

Under a frame whose second leaf is free, with any framing, the cap of a braid of the strands after
the first does not change when it is conjugated by the twist of the first strand with this leaf.
So the commutator of this twist with such a braid has a trivial form modulo the next degree, if the
braid has a form, that is if its depth is positive.  All trees with two vertices or more are
integral combinations of the classes of such commutators.  In the sphere a tree with an odd number
of vertices has a free leaf, as the others are clasped in pairs.

## Main results

* `FurtherTheorems.HomologySphereFiltration.isFrameForm_conj_free`: the conjugation does nothing.
* `FurtherTheorems.HomologySphereFiltration.tree_mem_trivialClasses`: a free leaf kills trees.
* `FurtherTheorems.HomologySphereFiltration.tree_mem_trivialClasses_of_odd`: so in the sphere all trees
  with an odd number of vertices, three or more, are trivial.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Braid Braid.BraidGroup ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations FiniteTypeFoundations.LinkedRings FiniteTypeFoundations.PureBraid
open FiniteTypeFoundations.CylinderLie FiniteTypeFoundations.ChordRoot
open scoped commutatorElement

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

variable {g r : ℕ}

/-- **A conjugation by the twist of the first strand with a free leaf does nothing to forms.** -/
theorem isFrameForm_conj_free (k : ℕ) {col : Fin (r + 2) → LeafSite g (r + 2)}
    (hcol : IsFramePlaces col) {t : ℤ} (h : col 1 = .free t) (q : ↥(PureBraidGroup (r + 1)))
    {u w : Cylinder g}
    (hu : IsFrameForm col ↑(pureA (0 : Fin (r + 2)) 1 * shiftHomPure (r + 1) q *
      (pureA (0 : Fin (r + 2)) 1)⁻¹) u)
    (hw : IsFrameForm col ↑(shiftHomPure (r + 1) q) w) :
    YEquivalent k u w := by
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  obtain ⟨R', X', hR', hX', hw⟩ := hw
  show YkEquivalent _ u.1 w.1
  rw [hu, hw]
  refine withCap_plug_congr hR.2 hR'.2 hX hX' fun hW hW' E => ?_
  obtain ⟨κ, W₀, hW₀⟩ := exists_frameLegs_free hcol h
  rw [capBody_frame, hW₀]
  let Z := ofList (pairSigns g)
  let s := pt true
  let s' := pt false
  let x := pureA (0 : Fin (r + 2)) 1
  have hplug : ∀ c : ↥(PureBraidGroup (r + 2)),
      plug (cup true) (cap' true) c (Z ◁ ((s ⊗ s') ◁ dropOne r κ) ≫ W₀) =
        (ρ_ Z).inv ≫ Z ◁ (clasped (cup true) (cap' true) (r + 2)
          (braidMap (List.replicate (r + 2) s) List.length_replicate c) ≫
            (s ⊗ s') ◁ dropOne r κ) ≫ W₀ := fun c => by
    rw [plug]
    refine congrArg (fun φ => (ρ_ Z).inv ≫ φ) ?_
    exact (MonoidalCategory.whiskerLeft_comp_assoc Z _ _ W₀).symm
  have hq : braidMap (List.replicate (r + 2) s) List.length_replicate (shiftHomPure (r + 1) q) =
      s ◁ braidMap (List.replicate (r + 1) s) List.length_replicate q :=
    braidMap_shift s List.length_replicate (coe_shiftHomPure q)
  have hx : braidMap (List.replicate (r + 2) s) List.length_replicate x =
      firstTwist s s (prodList (List.replicate r s)) := by
    have hp : x = ⟨σ (⟨0, by omega⟩ : Fin (r + 2 - 1)) ^ 2, PureBraidGroup.σ_sq_mem _⟩ :=
      Subtype.ext (PureBraidGroup.A_adjacent (n := r + 2) ⟨0, by omega⟩)
    rw [hp]
    exact braidMap_σ_sq s s (List.replicate r s)
      (List.length_replicate (n := r + 2) (a := s)) _ rfl
  have hxx : braidMap (List.replicate (r + 2) s) List.length_replicate x ≫
      braidMap (List.replicate (r + 2) s) List.length_replicate x⁻¹ = 𝟙 _ := by
    rw [← braidMap_mul, inv_mul_cancel, braidMap_one]
  refine congrArg (fun φ => presentedUpTo g g k (E ≫ φ)) ?_
  refine (hplug _).trans (Eq.trans ?_ (hplug _).symm)
  rw [braidMap_mul, braidMap_mul, hq, hx]
  refine congrArg (fun φ => (ρ_ Z).inv ≫ Z ◁ φ ≫ W₀) ?_
  exact clasped_conj_dropOne (cup true) (cap' true) r κ (hx ▸ hxx) _

/-- **The commutator of a deep braid with the twist of a strand and a free leaf** has a trivial
form, modulo the next degree. -/
theorem commutator_mem_trivialClasses (k : ℕ+) {col : Fin (r + 2) → LeafSite g (r + 2)}
    (hcol : IsFramePlaces col) {t : ℤ} (h : col 1 = .free t) {q : ↥(PureBraidGroup (r + 1))}
    (hq : q ∈ pureLCS (r + 1) k) :
    ⁅genFamily ℚ (0 : Fin (r + 2)) 1, infinitesimalClass ℚ k (shiftHomPure (r + 1) q)⁆ ∈
      trivialClasses (g := g) (k + 1) hcol := by
  let x := pureA (0 : Fin (r + 2)) 1
  let q' := shiftHomPure (r + 1) q
  have hq' : q' ∈ pureLCS (r + 2) k := Subgroup.map_mem_lowerCentralSeries _ le_top hq
  have hc : ⁅x, q'⁆ ∈ pureLCS (r + 2) ((k : ℕ) + 1) := by
    have := Subgroup.top_commutator_lowerCentralSeries_le _ 0 k
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hq')
    rwa [Nat.zero_add] at this
  refine ⟨⁅x, q'⁆, hc, ?_, fun u hu => ?_⟩
  · have e := infinitesimalClass_commutator (F := ℚ) (a := 0) (b := k) (Subgroup.mem_top x) hq'
      (by rwa [Nat.zero_add])
    rw [infinitesimalClass_pureA (by simp), ← genFamily_of_ne ℚ (by simp), Nat.zero_add] at e
    exact e
  · obtain ⟨v, hv⟩ := exists_frameForm (g := g) k col hcol q' hq'
    obtain ⟨w, hw⟩ := exists_frameForm (g := g) k col hcol (⁅x, q'⁆ * q')
      (mul_mem (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _) hc) hq')
    have h₁ := yEquivalent_frameForm_mul (k + 1) k hc hq' hu hv hw
    have h₂ : YEquivalent ((k + 1 : ℕ+) + 1) w v := isFrameForm_conj_free _ hcol h q
      (by rw [show ⁅x, q'⁆ * q' = x * q' * x⁻¹ by rw [commutatorElement_def]; group] at hw
          exact hw) hv
    exact yEquivalent_one_of_mul_right (k + 1 + 1)
      (yEquivalent_trans (yEquivalent_symm h₁) h₂)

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
    rw [show PureBraidGroup.A (⟨s, hs⟩ : Fin n) ⟨s + 1 + 0, ht⟩ = σ ⟨s, by omega⟩ ^ 2 from
      PureBraidGroup.A_adjacent (n := n) ⟨s, by omega⟩, map_pow, shiftHom_σ]
    refine Eq.trans ?_ (PureBraidGroup.A_adjacent (n := n + 1) ⟨s + 1, by omega⟩).symm
    simp [Nat.add_comm 1 s]
  | succ d ih =>
    have hlt : (⟨s, hs⟩ : Fin n) < ⟨s + 1 + d, by omega⟩ := by simp [Fin.lt_def]; omega
    refine (congrArg _ (PureBraidGroup.A_succ_right hlt (t := ⟨s + 1 + d, by omega⟩) ht)).trans
      (Eq.trans ?_ (PureBraidGroup.A_succ_right (Fin.succ_lt_succ_iff.2 hlt)
        (by simp; omega : (⟨s + 1 + d, _⟩ : Fin n).succ.val + 1 < n + 1)).symm)
    rw [map_mul, map_mul, map_inv, ih (by omega), shiftHom_σ]
    simp [Fin.succ, Nat.add_comm 1]

/-- **The word of a tree read from the second strand** is the class of a braid of the strands
after the first, when the first strand carries no leg. -/
theorem exists_shift_class {S : Finset (Fin (r + 2))} {Y : FreeLieAlgebra ℚ (Fin (r + 2))}
    (hY : Bracketing S Y) (h0 : (0 : Fin (r + 2)) ∉ S) (h1 : (1 : Fin (r + 2)) ∉ S) :
    ∃ a, S.card = a + 1 ∧ ∃ q ∈ pureLCS (r + 1) a,
      infinitesimalClass ℚ a (shiftHomPure (r + 1) q) =
        fromRoot (genFamily ℚ) (1 : Fin (r + 2)) Y := by
  induction hY with
  | of p =>
    obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 fun e : p = 0 => h0 (by simp [e])
    have hp : (0 : Fin (r + 1)) < p := Fin.pos_iff_ne_zero.2 fun e => h1 (by simp [e])
    refine ⟨0, by simp, pureA 0 p, Subgroup.mem_top _, ?_⟩
    rw [shiftHomPure_pureA hp, infinitesimalClass_pureA (Fin.succ_lt_succ_iff.2 hp).ne,
      FreeLieAlgebra.lift_of_apply, ← genFamily_of_ne ℚ]
    rfl
  | @lie S T J K hST _ _ ihJ ihK =>
    simp only [Finset.mem_union, not_or] at h0 h1
    obtain ⟨a, ha, q, hq, eJ⟩ := ihJ h0.1 h1.1
    obtain ⟨b, hb, q', hq', eK⟩ := ihK h0.2 h1.2
    have hc := Subgroup.top_commutator_lowerCentralSeries_le _ a b
      (Subgroup.commutator_mem_commutator hq hq')
    refine ⟨a + b + 1, by rw [Finset.card_union_of_disjoint hST]; omega, ⁅q, q'⁆, hc, ?_⟩
    have hs : ∀ {d : ℕ} {z : ↥(PureBraidGroup (r + 1))}, z ∈ pureLCS (r + 1) d →
        shiftHomPure (r + 1) z ∈ pureLCS (r + 2) d := fun hz =>
      Subgroup.map_mem_lowerCentralSeries _ le_top hz
    rw [map_commutatorElement, infinitesimalClass_commutator (hs hq) (hs hq')
      (by rw [← map_commutatorElement]; exact hs hc), eJ, eK]
    exact (LieHom.map_lie _ J K).symm

/-- **A bracketing of two letters or more** is an integral combination of brackets of one letter
with a bracketing of the others. -/
theorem bracketing_mem_closure {X : Type*} [DecidableEq X] {S : Finset X}
    {K : FreeLieAlgebra ℚ X} (hK : Bracketing S K) (hS : 2 ≤ S.card) :
    K ∈ AddSubgroup.closure {L | ∃ j ∈ S, ∃ K', Bracketing (S.erase j) K' ∧
      L = ⁅FreeLieAlgebra.of ℚ j, K'⁆} := by
  have key : ∀ {S₁ : Finset X} {J : FreeLieAlgebra ℚ X}, Bracketing S₁ J →
      ∀ {S₂ : Finset X} {L : FreeLieAlgebra ℚ X}, Disjoint S₁ S₂ → Bracketing S₂ L →
        ⁅J, L⁆ ∈ AddSubgroup.closure {L | ∃ j ∈ S₁ ∪ S₂, ∃ K', Bracketing ((S₁ ∪ S₂).erase j) K' ∧
          L = ⁅FreeLieAlgebra.of ℚ j, K'⁆} := by
    intro S₁ J hJ
    induction hJ with
    | of p =>
      intro S₂ L hd hL
      refine AddSubgroup.subset_closure ⟨p, by simp, L, ?_, rfl⟩
      rwa [Finset.singleton_union, Finset.erase_insert (Finset.disjoint_singleton_left.1 hd)]
    | @lie A B J J' hAB hJ hJ' ih ih' =>
      intro S₂ L hd hL
      obtain ⟨hA, hB⟩ := Finset.disjoint_union_left.1 hd
      have h₁ := ih (Finset.disjoint_union_right.2 ⟨hAB, hA⟩) (.lie hB hJ' hL)
      have h₂ := ih' (Finset.disjoint_union_right.2 ⟨hAB.symm, hB⟩) (.lie hA hJ hL)
      rw [← Finset.union_assoc] at h₁ h₂
      rw [Finset.union_comm B A] at h₂
      rw [lie_lie]
      exact sub_mem h₁ h₂
  cases hK with
  | of p => simp at hS
  | lie hd hJ hL => exact key hJ hd hL

/-- A permutation with given values at the first two strands. -/
private theorem exists_perm_two {i j : Fin (r + 2)} (h : j ≠ i) :
    ∃ f : Equiv.Perm (Fin (r + 2)), f 0 = j ∧ f 1 = i := by
  let f₁ := Equiv.swap 0 j
  have h₀ : f₁ 0 = j := Equiv.swap_apply_left 0 j
  refine ⟨f₁.trans (Equiv.swap (f₁ 1) i), ?_, by simp⟩
  rw [Equiv.trans_apply, h₀]
  exact Equiv.swap_apply_of_ne_of_ne (fun e => by simpa using f₁.injective (h₀.trans e)) h

/-- **Renamed leaves** come from a map of braids. -/
theorem hasLeafMap_restrict {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T)
    (k : ℕ+) {n m : ℕ} {col : Fin m → LeafSite g m} (hcol : IsFramePlaces col) {f : Fin n → Fin m}
    (hf : Function.Injective f)
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m}
    (hθ : ∀ p q, θ (genFamily ℚ p q) = genFamily ℚ (f p) (f q)) :
    HasLeafMap T k θ (fun a => (col (f a)).restrict f) col :=
  hasLeafMap_rename k frameBands_length (fun _ _ _ _ t hc hxy =>
    slotEq_plug_framedPlat_linking _ _ _ hc t hxy) hT col hcol f hf θ hθ

/-- **A free leaf kills trees with two vertices or more**, whatever its framing. -/
theorem tree_mem_trivialClasses (k : ℕ+) (hk : 1 < k)
    {col : Fin ((k : ℕ) + 2) → LeafSite g ((k : ℕ) + 2)} (hcol : IsFramePlaces col)
    {i : Fin ((k : ℕ) + 2)} {t : ℤ} (h : col i = .free t)
    {y : DrinfeldKohnoLieAlgebra ℚ ((k : ℕ) + 2)} (hy : y ∈ treeElements ℚ ((k : ℕ) + 2) k) :
    y ∈ trivialClasses k hcol := by
  obtain ⟨D, s, i₀, hc, hD, hs, rfl⟩ := hy
  obtain ⟨K, hK, e⟩ := exists_bracketing_of_tree (R := ℚ) hc hD hs i₀ i
  rw [e]
  obtain ⟨T, hT, -⟩ := FurtherNotions.HomologyCylinderFiltration.existsUnique_isYFiltration g
  refine (AddSubgroup.closure_le ((trivialClasses k hcol).comap
    (fromRoot (genFamily ℚ) i : FreeLieAlgebra ℚ _ →ₗ⁅ℚ⁆ _).toLinearMap.toAddMonoidHom)).2 ?_
    (bracketing_mem_closure hK (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have := k.pos
      omega))
  rintro _ ⟨j, hj, K', hK', rfl⟩
  show fromRoot (genFamily ℚ) i ⁅FreeLieAlgebra.of ℚ j, K'⁆ ∈ trivialClasses k hcol
  obtain ⟨f, hf₀, hf₁⟩ := exists_perm_two (Finset.ne_of_mem_erase hj)
  obtain ⟨θ, hgen, hroot⟩ := exists_rename (R := ℚ) f.injective
  have hY := bracketing_map (R := ℚ) f.symm.injective hK'
  set Y := FreeLieAlgebra.lift ℚ (fun p => FreeLieAlgebra.of ℚ (f.symm p)) K' with hYdef
  have hback : FreeLieAlgebra.lift ℚ (fun p => FreeLieAlgebra.of ℚ (f p)) Y = K' := by
    refine LieHom.congr_fun (FreeLieAlgebra.hom_ext (F₂ := LieHom.id) fun p => ?_ :
      (FreeLieAlgebra.lift ℚ fun p => FreeLieAlgebra.of ℚ (f p)).comp
        (FreeLieAlgebra.lift ℚ fun p => FreeLieAlgebra.of ℚ (f.symm p)) = _) K'
    simp
  obtain ⟨a, ha, q, hq, eq⟩ := exists_shift_class hY
    (by simp [Equiv.symm_apply_eq, hf₀]) (by simp [Equiv.symm_apply_eq, hf₁])
  rw [Finset.card_image_of_injective _ f.symm.injective, Finset.card_erase_of_mem hj,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at ha
  obtain ⟨l, rfl⟩ := PNat.exists_eq_succ_of_ne_one hk.ne'
  obtain rfl : a = l := by rw [PNat.add_coe, PNat.one_coe] at ha; omega
  have h₁ : (col (f 1)).restrict f = .free t := by rw [hf₁, h]; rfl
  have := map_mem_trivialClasses hT (l + 1) _ hcol
    (hasLeafMap_restrict hT (l + 1) hcol f.injective hgen)
    (commutator_mem_trivialClasses l (hcol.restrict f.injective) h₁ hq)
  rw [eq, LieHom.map_lie, hgen, hroot, hback, hf₀, hf₁, genFamily_comm] at this
  rwa [LieHom.map_lie, FreeLieAlgebra.lift_of_apply]

/-- An odd number of leaves in the sphere cannot all be clasped in pairs. -/
theorem exists_free_of_odd {m : ℕ} (hm : Odd m) {col : Fin m → LeafSite 0 m}
    (hcol : IsFramePlaces col) : ∃ i t, col i = .free t := by
  by_contra h
  push Not at h
  have hpair : ∀ a, ∃ b σ, col a = .pair b σ := fun a => by
    cases ha : col a with
    | bottom i => exact i.elim0
    | top i => exact i.elim0
    | pair b σ => exact ⟨b, σ, rfl⟩
    | free t => exact absurd ha (h a t)
  choose f σ hf using hpair
  have hff : Function.Involutive f := fun a => by
    have := (hcol a (f a) _ (hf a)).2
    rw [hf] at this
    injection this
  have hsupp : hff.toPerm.support = Finset.univ := by
    ext a
    simpa using (hcol a (f a) _ (hf a)).1
  have h2 := Equiv.Perm.two_dvd_card_support (σ := hff.toPerm) (by
    ext a
    simp [pow_two, hff a])
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at h2
  exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h2)

/-- **In the sphere all trees with an odd number of vertices, three or more, have trivial forms**
modulo the next degree: one of their legs sits on a free leaf. -/
theorem tree_mem_trivialClasses_of_odd (k : ℕ+) (hk : 1 < k) (hodd : Odd (k : ℕ)) {n : ℕ}
    {col : Fin n → LeafSite 0 n} (hcol : IsFramePlaces col) {y : DrinfeldKohnoLieAlgebra ℚ n}
    (hy : y ∈ treeElements ℚ n k) : y ∈ trivialClasses k hcol := by
  obtain ⟨D, s, i, hc, hD, hs, rfl⟩ := hy
  obtain ⟨T, hT, -⟩ := FurtherNotions.HomologyCylinderFiltration.existsUnique_isYFiltration 0
  obtain ⟨θ, hgen, hroot⟩ := exists_rename (R := ℚ) hs
  obtain ⟨j, t, h⟩ := exists_free_of_odd (hodd.add_even even_two) (hcol.restrict hs)
  have := map_mem_trivialClasses hT k (hcol.restrict hs) hcol
    (hasLeafMap_restrict hT k hcol hs hgen) (tree_mem_trivialClasses k hk (hcol.restrict hs) h
      ⟨D, id, i, hc, hD, Function.injective_id, rfl⟩)
  rwa [hroot, ← word_comp_eq_lift] at this

end FurtherTheorems.HomologySphereFiltration

end
