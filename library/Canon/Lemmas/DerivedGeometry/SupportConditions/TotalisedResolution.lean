import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisedDual

/-!
# Koszul duals of resolutions

A graded module with a further differential and a map to a graded module that is surjective and
exact on it has a Koszul dual quasi-isomorphic to that of the target.  A finite power of a graded
module with shifted degrees is graded, and a finitely generated graded module lives in degrees
bounded above.

## Main results

* `DerivedGeometry.SupportConditions.PolyGrading.exists_quasiIso_koszulDual_of_resolution`;
* `DerivedGeometry.SupportConditions.PolyGrading.shiftedPower`;
* `DerivedGeometry.SupportConditions.PolyGrading.exists_piece_eq_bot`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions.PolyGrading

variable {C : Type u} [CommRing C] {n : ℕ} {N : Type u} [AddCommGroup N] [Module C N]
  [Module (MvPolynomial (Fin n) C) N] [IsScalarTower C (MvPolynomial (Fin n) C) N]
  (G : PolyGrading C n N)

section Resolution

variable {N' : Type u} [AddCommGroup N'] [Module C N'] [Module (MvPolynomial (Fin n) C) N']
  [IsScalarTower C (MvPolynomial (Fin n) C) N'] {G' : PolyGrading C n N'}
  (δ : N →ₗ[MvPolynomial (Fin n) C] N) (φ : N →ₗ[MvPolynomial (Fin n) C] N')
  (hδ : ∀ m, ∀ v ∈ G.piece m, δ v ∈ G.piece (m - 1)) (hδδ : ∀ v, δ (δ v) = 0)
  (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) (hφδ : ∀ v, φ (δ v) = 0)

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
/-- A sign keeps a piece. -/
theorem neg_one_pow_smul_mem (c : ℕ) {m : ℤ} {v : N} (hv : v ∈ G.piece m) :
    (-1 : MvPolynomial (Fin n) C) ^ c • v ∈ G.piece m := by
  rcases neg_one_pow_eq_or (MvPolynomial (Fin n) C) c with h | h
  · rwa [h, one_smul]
  · rw [h, neg_smul, one_smul]
    exact neg_mem hv

include hφδ in
theorem map_totalisedD (η : Finset (Fin n) → N) :
    φ.compLeft (Finset (Fin n)) (totalisedD δ η) =
      differential C n N' (φ.compLeft (Finset (Fin n)) η) := by
  rw [totalisedD_apply, map_add, (compLeft_differential_vectorAction φ η 0).1, add_eq_left]
  funext s
  simp only [LinearMap.compLeft_apply, Function.comp_apply, parityMap_apply, map_smul, hφδ,
    smul_zero, Pi.zero_apply]

include hδ hδδ hφ hφδ in
/-- Where the further differential is exact on the kernel, the kernel of the Koszul duals is
acyclic. -/
theorem exists_totalisedD_eq
    (hex : ∀ v, δ v = 0 → φ v = 0 → ∃ w, φ w = 0 ∧ δ w = v) {d : ℤ}
    (x : Finset (Fin n) → N) (hx : x ∈ G.familyPiece d) (hφx : ∀ s, φ (x s) = 0)
    (hdx : totalisedD δ x = 0) :
    ∃ y ∈ G.familyPiece (d + 1), (∀ s, φ (y s) = 0) ∧ totalisedD δ y = x := by
  suffices key : ∀ (j : ℕ) (x : Finset (Fin n) → N), x ∈ G.familyPiece d → (∀ s, φ (x s) = 0) →
      totalisedD δ x = 0 → (∀ s, j ≤ s.card → x s = 0) →
        ∃ y ∈ G.familyPiece (d + 1), (∀ s, φ (y s) = 0) ∧ totalisedD δ y = x from
    key (n + 1) x hx hφx hdx fun s hs => absurd (s.card_le_univ.trans (Fintype.card_fin n).le)
      (by omega)
  intro j
  induction j with
  | zero =>
    intro x _ _ _ h
    obtain rfl : x = 0 := funext fun s => h s (Nat.zero_le _)
    exact ⟨0, zero_mem _, fun _ => map_zero φ, map_zero _⟩
  | succ j ih =>
    intro x hx hφx hdx h
    have hd : ∀ (z : Finset (Fin n) → N), (∀ s, j + 1 ≤ s.card → z s = 0) → ∀ s, j ≤ s.card →
        differential C n N z s = 0 := fun z hz s hs => by
      rw [differential_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.smul_apply, familyContract_apply]
      split_ifs with hi
      · rw [smul_zero]
      · rw [hz _ (by rw [Finset.card_insert_of_notMem hi]; omega), smul_zero, smul_zero]
    have hw : ∀ s : Finset (Fin n), ∃ w, w ∈ G.piece (d + 1 + s.card) ∧ φ w = 0 ∧
        (s.card = j → δ w = x s) := fun s => by
      by_cases hs : s.card = j
      · have hδs : δ (x s) = 0 := by
          have e := congrFun hdx s
          rw [totalisedD_apply, Pi.add_apply, hd x h s hs.ge, zero_add, parityMap_apply,
            Pi.zero_apply] at e
          rcases neg_one_pow_eq_or (MvPolynomial (Fin n) C) s.card with e' | e'
          · rwa [e', one_smul] at e
          · rwa [e', neg_smul, one_smul, neg_eq_zero] at e
        obtain ⟨u, hu, huv⟩ := hex (x s) hδs (hφx s)
        refine ⟨G.component (d + 1 + s.card) u, G.component_mem _ u, ?_, fun _ => ?_⟩
        · have e := component_map (G := G) (G' := G') (d := 0) φ
            (fun m v hv => by rw [add_zero]; exact hφ m v hv) (d + 1 + s.card) u
          rw [hu, map_zero] at e
          exact e.symm
        · have e := component_map (G := G) (G' := G) (d := -1) δ (fun m v hv => hδ m v hv)
            (d + 1 + s.card) u
          rw [huv, G.component_of_mem (hx s), if_pos (by ring)] at e
          exact e.symm
      · exact ⟨0, zero_mem _, map_zero φ, fun e => absurd e hs⟩
    choose w hwm hwφ hwδ using hw
    let y : Finset (Fin n) → N := fun s =>
      if s.card = j then (-1 : MvPolynomial (Fin n) C) ^ s.card • w s else 0
    have hy : y ∈ G.familyPiece (d + 1) := fun s => by
      simp only [y]
      split_ifs
      · exact G.neg_one_pow_smul_mem _ (hwm s)
      · exact zero_mem _
    have hφy : ∀ s, φ (y s) = 0 := fun s => by
      simp only [y]
      split_ifs
      · rw [map_smul, hwφ, smul_zero]
      · exact map_zero φ
    have hy0 : ∀ s, j + 1 ≤ s.card → y s = 0 := fun s hs => if_neg (by omega)
    have hDy : totalisedD δ y ∈ G.familyPiece d := by
      have e := (G.totalisedAction δ hδ hδδ).d_mem (show y ∈ (G.totalisedAction δ hδ hδδ).deg
        (d + 1) from hy)
      rwa [add_sub_cancel_right] at e
    have hφDy : ∀ s, φ (totalisedD δ y s) = 0 := fun s => by
      have e := congrFun (map_totalisedD δ φ hφδ y) s
      simp only [LinearMap.compLeft_apply, Function.comp_apply] at e
      rw [e, show φ.compLeft (Finset (Fin n)) y = 0 from funext hφy, map_zero, Pi.zero_apply]
    obtain ⟨y', hy', hφy', hyx⟩ := ih (x - totalisedD δ y) (sub_mem hx hDy)
      (fun s => by rw [Pi.sub_apply, map_sub, hφx, hφDy, sub_zero])
      (by
        rw [map_sub, hdx, show totalisedD δ (totalisedD δ y) = 0 from
          (G.totalisedAction δ hδ hδδ).d_d y, sub_zero])
      (fun s hs => by
        rw [Pi.sub_apply, totalisedD_apply, Pi.add_apply, hd y hy0 s hs, zero_add,
          parityMap_apply]
        rcases eq_or_lt_of_le hs with e | e
        · simp only [y, if_pos e.symm, map_smul, hwδ s e.symm, smul_smul, ← pow_add]
          rw [Even.neg_one_pow ⟨s.card, rfl⟩, one_smul, sub_self]
        · rw [h s (by omega), hy0 s (by omega), map_zero, smul_zero, sub_zero])
    exact ⟨y + y', add_mem hy hy', fun s => by rw [Pi.add_apply, map_add, hφy, hφy', add_zero],
      by rw [map_add, hyx, add_sub_cancel]⟩

include hφ hφδ in
/-- **A resolution by a graded module with a further differential gives a quasi-isomorphism of
Koszul duals.** -/
theorem exists_quasiIso_koszulDual_of_resolution (k : Type u) [CommRing k] [Algebra k C]
    (hsurj : Function.Surjective φ)
    (hex : ∀ v, δ v = 0 → φ v = 0 → ∃ w, φ w = 0 ∧ δ w = v) :
    ∃ f : G.totalisedDual δ hδ hδδ k ⟶ G'.koszulDual k,
      DGModule.quasiIsomorphisms _ f ∧
        ∀ η : Finset (Fin n) → N, f.toLinearMap η = fun s => φ (η s) := by
  let f : G.totalisedDual δ hδ hδδ k ⟶ G'.koszulDual k :=
    ExteriorAction.homOfLinearMap k ((φ.compLeft (Finset (Fin n))).restrictScalars C)
      (fun hx => compLeft_mem G φ hφ hx) (fun η => map_totalisedD δ φ hφδ η)
      (fun v η => (compLeft_differential_vectorAction φ η v).2)
  refine ⟨f, fun m => ⟨fun z hz => ?_, fun (x : Finset (Fin n) → N) hx hbx => ?_⟩, fun η => rfl⟩
  · obtain ⟨hzd, hz0⟩ := hz
    choose u hu huz using fun s =>
      exists_piece_map_eq (G := G) (G' := G') φ hφ (hzd s) (hsurj _)
    have hdu : totalisedD δ u ∈ G.familyPiece (m - 1) :=
      (G.totalisedAction δ hδ hδδ).d_mem (show u ∈ (G.totalisedAction δ hδ hδδ).deg m from hu)
    obtain ⟨y, hy, hφy, hyu⟩ := G.exists_totalisedD_eq δ φ hδ hδδ hφ hφδ hex (totalisedD δ u) hdu
      (fun s => by
        have e := congrFun ((map_totalisedD δ φ hφδ u).trans
          ((congrArg (differential C n N') (funext huz)).trans hz0)) s
        simpa using e.trans (rfl : _ = (0 : N')))
      ((G.totalisedAction δ hδ hδδ).d_d u)
    rw [sub_add_cancel] at hy
    refine ⟨(show (G.totalisedDual δ hδ hδδ k).carrier from u - y),
      ⟨show u - y ∈ G.familyPiece m from sub_mem hu hy, ?_⟩, ?_⟩
    · change totalisedD δ (u - y) = 0
      rw [map_sub, hyu, sub_self]
    · rw [show f.toLinearMap (u - y : Finset (Fin n) → N) = z from funext fun s => by
        show φ ((u - y) s) = z s
        rw [Pi.sub_apply, map_sub, hφy, sub_zero, huz]]
      exact sub_self z ▸ zero_mem _
  · obtain ⟨w, hw, hwx⟩ := hbx
    choose u hu huw using fun s => exists_piece_map_eq (G := G) (G' := G') φ hφ (hw s) (hsurj _)
    have hdu : totalisedD δ u ∈ G.familyPiece m := by
      have e := (G.totalisedAction δ hδ hδδ).d_mem (show u ∈ (G.totalisedAction δ hδ hδδ).deg
        (m + 1) from hu)
      rwa [add_sub_cancel_right] at e
    obtain ⟨y, hy, -, hyx⟩ := G.exists_totalisedD_eq δ φ hδ hδδ hφ hφδ hex (x - totalisedD δ u)
      (sub_mem hx.1 hdu)
      (fun s => by
        have e := congrFun ((map_totalisedD δ φ hφδ u).trans
          ((congrArg (differential C n N') (funext huw)).trans hwx)) s
        simp only [LinearMap.compLeft_apply, Function.comp_apply] at e
        rw [Pi.sub_apply, map_sub, e]
        exact sub_self _)
      (by
        rw [map_sub, show totalisedD δ (totalisedD δ u) = 0 from
          (G.totalisedAction δ hδ hδδ).d_d u, sub_zero]
        exact hx.2)
    exact ⟨(show (G.totalisedDual δ hδ hδδ k).carrier from u + y), add_mem hu hy,
      show totalisedD δ (u + y) = x by rw [map_add, hyx, add_sub_cancel]⟩

end Resolution

/-- A finite power with the degrees of each factor raised. -/
noncomputable def shiftedPower {r : ℕ} (a : Fin r → ℤ) : PolyGrading C n (Fin r → N) where
  piece m :=
    { carrier := {η | ∀ j, η j ∈ G.piece (m - a j)}
      add_mem' := fun hη hη' j => add_mem (hη j) (hη' j)
      zero_mem' := fun _ => zero_mem _
      smul_mem' := fun c _ hη j => Submodule.smul_mem _ c (hη j) }
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun η hd hne => funext fun j => ?_) ?_
    · have h := iSupIndep_def.1 G.isInternal.submodule_iSupIndep (d - a j)
      refine Submodule.disjoint_def.1 h _ (hd j) ?_
      refine Submodule.iSup_induction _ (motive := fun η : Fin r → N =>
        η j ∈ ⨆ m ≠ d - a j, G.piece m) hne (fun e η he => ?_) (zero_mem _)
        fun b c hb hc => add_mem hb hc
      rcases eq_or_ne e d with rfl | hed
      · simp only [ne_eq, not_true_eq_false, iSup_false] at he
        simp only [(Submodule.mem_bot C).1 he, Pi.zero_apply, zero_mem]
      · rw [iSup_pos hed] at he
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (by omega) (he j))
    · refine eq_top_iff.2 fun η _ => ?_
      rw [show η = ∑ j, Pi.single j (η j) from (Finset.univ_sum_single η).symm]
      refine sum_mem fun j _ => ?_
      have hj : η j ∈ ⨆ m, G.piece m := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun v => (Pi.single j v : Fin r → N) ∈ ⨆ d,
        ({ carrier := {η | ∀ j, η j ∈ G.piece (d - a j)}
           add_mem' := fun hη hη' j => add_mem (hη j) (hη' j)
           zero_mem' := fun _ => zero_mem _
           smul_mem' := fun c _ hη j => Submodule.smul_mem _ c (hη j) } :
          Submodule C (Fin r → N))) hj (fun m v hv => ?_)
        (by simp) fun b c hb hc => by rw [Pi.single_add]; exact add_mem hb hc
      refine Submodule.mem_iSup_of_mem (m + a j) fun i => ?_
      rcases eq_or_ne i j with rfl | hij
      · simpa using hv
      · simp [Pi.single_eq_of_ne hij]
  X_smul_mem i {m η} hη j := by
    rw [Pi.smul_apply, sub_right_comm]
    exact G.X_smul_mem i (hη j)

omit [IsScalarTower C (MvPolynomial (Fin n) C) N] in
theorem mem_shiftedPower {r : ℕ} {a : Fin r → ℤ} {m : ℤ} {η : Fin r → N} :
    η ∈ (G.shiftedPower a).piece m ↔ ∀ j, η j ∈ G.piece (m - a j) :=
  Iff.rfl

/-- A finitely generated graded module lives in degrees bounded above. -/
theorem exists_piece_eq_bot [Module.Finite (MvPolynomial (Fin n) C) N] :
    ∃ b : ℤ, ∀ m, b < m → ∀ v ∈ G.piece m, v = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) C) (M := N)
  choose t ht using G.exists_sum_component
  obtain ⟨b, hb⟩ := ((s.biUnion t).finite_toSet).bddAbove
  refine ⟨b, fun m hm v hv => ?_⟩
  let L : Submodule C N := ⨆ e ≤ b, G.piece e
  have hL : ∀ (p : MvPolynomial (Fin n) C), ∀ x ∈ L, p • x ∈ L := fun p x hx => by
    refine Submodule.iSup_induction _ (motive := fun x => p • x ∈ L) hx (fun e x he => ?_)
      (by simp) fun x y hx hy => by rw [smul_add]; exact add_mem hx hy
    by_cases he' : e ≤ b
    · rw [iSup_pos he'] at he
      rw [p.as_sum, Finset.sum_smul]
      exact sum_mem fun μ _ => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (by omega)
        (G.monomial_smul_mem_piece μ _ he))
    · rw [iSup_neg he'] at he
      simp [(Submodule.mem_bot C).1 he]
  have hvL : v ∈ L := by
    have h : v ∈ Submodule.span (MvPolynomial (Fin n) C) (s : Set N) := hs ▸ Submodule.mem_top
    clear hv
    induction h using Submodule.span_induction with
    | mem x hx =>
      rw [← ht x]
      exact sum_mem fun e he => Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem
        (hb (Finset.mem_biUnion.2 ⟨x, hx, he⟩)) (G.component_mem e x))
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul p x _ hx => exact hL p x hx
  have hle : L ≤ ⨆ e ≠ m, G.piece e := iSup₂_le fun e he => le_iSup₂_of_le e (by omega) le_rfl
  exact Submodule.disjoint_def.1 (iSupIndep_def.1 G.isInternal.submodule_iSupIndep m) v hv (hle hvL)

end DerivedGeometry.SupportConditions.PolyGrading
