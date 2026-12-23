/-
A kink on a closed braid with a set of the first page at rest.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Divert
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.KinkIsotopy
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.KinkLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.KinkWord

/-!
# A kink with a set at rest

For a set `S` of the first page of a book, between the slots, the closed braid of a word, moved
away from the axis by one slot, is carried by an isotopy that fixes the moved copy of `S` to the
closed braid of a word with one more strand in which one component has a kink: its entry on the
diagonal of the linking matrix changes by `±1` and the others stay.

## Main results

* `FieldTheoryResults.Orbifold.RestHomotopic.comp_radius`: a change of the radii.
* `FieldTheoryResults.Orbifold.exists_kink`: the kink.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension ReshetikhinTuraev
open scoped ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {A : Type*} {n m N : ℕ}

/-- A homotopy out of a set is a homotopy of loops of configurations. -/
theorem RestHomotopic.confHomotopic {S : Set (ℝ × ℝ)} {π : Equiv.Perm A}
    {r z r' z' : A → ℝ → ℝ} (h : RestHomotopic S π r z r' z') : ConfHomotopic π r z r' z' := by
  obtain ⟨R, Z, hR, hZ, h1, e⟩ := h
  exact ⟨R, Z, hR, hZ, fun u hu => (h1 u hu).1, e⟩

/-- An increasing change of the radii carries a homotopy out of `S` to one out of its image. -/
theorem RestHomotopic.comp_radius {S : Set (ℝ × ℝ)} {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (hh : RestHomotopic S π r z r' z') {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hm : StrictMono h)
    (hp : ∀ x, 0 < x → 0 < h x) :
    RestHomotopic ((fun p => (h p.1, p.2)) '' S) π (fun a θ => h (r a θ)) z
      (fun a θ => h (r' a θ)) z' := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := hh
  refine ⟨fun u a θ => h (R u a θ), Z, fun a => hs.comp (hR a), hZ, fun u hu => ?_, rfl, rfl, rfl,
    rfl⟩
  obtain ⟨hc, h0⟩ := h1 u hu
  refine ⟨⟨fun a => hs.comp (hc.contDiff_r a), hc.contDiff_z, fun a θ => hp _ (hc.pos a θ),
    fun θ a b e₁ e₂ => hc.inj θ a b (hm.injective e₁) e₂,
    fun a θ => congrArg h (hc.shift_r a θ), hc.shift_z⟩, fun a => ?_⟩
  rintro ⟨p, hp', e⟩
  simp only [Prod.mk.injEq] at e
  exact h0 a (by rwa [← hm.injective e.1, ← e.2])

/-- An increasing change of the radii does not change the word that is read. -/
theorem readsOn_comp_radius {r z r' : A → ℝ → ℝ} {h : ℝ → ℝ} (hm : StrictMono h)
    (hr : ∀ a θ, r' a θ = h (r a θ)) :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ},
      ReadsOn r z w e α β → ReadsOn r' z w e α β
  | [], _, _, _, h' => ⟨h'.1, fun θ hθ a b hab => by rw [hr, hr]; exact hm (h'.2 θ hθ a b hab)⟩
  | _ :: _, _, _, _, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨t, s, h1, h2, h3, fun θ hθ a b hab => by rw [hr, hr]; exact hm (h4 θ hθ a b hab),
      fun θ hθ => ⟨fun a b hab hn => by rw [hr, hr]; exact hm ((h5 θ hθ).1 a b hab hn),
        (h5 θ hθ).2⟩, readsOn_comp_radius hm hr h6⟩

/-- **A kink with a set at rest.**  The component of the closed braid of `w` through the slot `k`
gets a kink of the sign `b`; each slot stays on its component. -/
theorem exists_kink {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hSp : ∀ p ∈ S, 0 < p.1)
    (w : List (Fin (n - 1) × Bool)) {f : Fin m → Fin n}
    (hf : ∀ x, ∃! c, (strandPerm w).SameCycle (f c) x) (k : Fin n) (b : Bool)
    (hoff : ∀ j : Fin n, ((n : ℝ) - j.val, (0 : ℝ)) ∉ S) :
    ∃ (w' : List (Fin (n + 1 - 1) × Bool))
      (hf' : ∀ x, ∃! c, (strandPerm w').SameCycle (f c).castSucc x),
      (∀ x c, (strandPerm w).SameCycle (f c) x →
        (strandPerm w').SameCycle (f c).castSucc x.castSucc) ∧
      (∀ c, linkingMatrix w' (Component.mk _ (f c).castSucc) (Component.mk _ (f c).castSucc) =
        linkingMatrix w (Component.mk _ (f c)) (Component.mk _ (f c)) +
          if (strandPerm w).SameCycle (f c) k then if b then 1 else -1 else 0) ∧
      ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : Fin m → ℝ → ℝ),
        (∀ i, ContDiff ℝ ∞ (φ i) ∧ (∀ t, 0 < deriv (φ i) t) ∧
          ∀ t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
        IsAmbientIsotopyRel (pageSet ((fun p => (p.1 + 1, p.2)) '' S)) ψ ∧
        ∀ c t, ψ 1 (cyl ((strandPos w (f c) (minimalPeriod (strandPerm w) (f c) * t)).1 + 1,
            (strandPos w (f c) (minimalPeriod (strandPerm w) (f c) * t)).2)
            (minimalPeriod (strandPerm w) (f c) * t)) =
          closedBraid w' (fun c => (f c).castSucc) hf' c (φ c t) := by
  classical
  have hπ6 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨u, v, r, z, hom, hA, hB, hlast, hwin, hstart, hhalf⟩ :=
    exists_restHomotopic_window (S := S) w k hoff
  set π := strandPerm w with hπ
  set e₁ := slotsAfter u (Equiv.refl (Fin n)) with he₁
  have hk1 : ∀ j : Fin n, (j.val : ℝ) + 1 ≤ n := fun j => by exact_mod_cast j.isLt
  -- the word of the loop without the kink
  have hidle : ∀ θ ∈ Icc (1 : ℝ) 3, ∀ a c, e₁ a < e₁ c → r c θ < r a θ := fun θ hθ a c h => by
    have := hA.idle_end a c h
    rw [(hwin _ ⟨le_rfl, by norm_num⟩ a).1, (hwin _ ⟨le_rfl, by norm_num⟩ c).1] at this
    rw [(hwin θ hθ a).1, (hwin θ hθ c).1]
    exact this
  have hread₀ : ReadsOn r z (u ++ v) (Equiv.refl (Fin n)) 0 (2 * Real.pi) :=
    hA.append (hB.extend_left (by norm_num) hidle)
  have hperm : strandPerm (u ++ v) = π := strandPerm_eq_of_readsOn hom.right.1 hread₀
  have hrest₀ := restHomotopic_strandPos_of_readsOn (S := S) hom.right.1 hread₀ fun j t _ => by
    rw [(hstart j).1, (hstart j).2]
    convert hoff j using 2
    ext <;> simp; ring
  have hdiag₀ : ∀ c, linkingMatrix (u ++ v) (Component.mk _ (f c)) (Component.mk _ (f c)) =
      linkingMatrix w (Component.mk _ (f c)) (Component.mk _ (f c)) := fun c =>
    linkingMatrix_eq_of_confHomotopic (hom.trans hrest₀).confHomotopic hperm hf c
  -- one slot away from the axis
  set S₁ := (fun p : ℝ × ℝ => (p.1 + 1, p.2)) '' S with hS₁
  have hm1 : StrictMono fun x : ℝ => x + 1 := strictMono_id.add_const 1
  have hom₁ := hom.comp_radius (h := fun x => x + 1) (contDiff_id.add contDiff_const) hm1
    fun x hx => by linarith
  have hS₁c : IsCompact S₁ := hS.image (by fun_prop)
  have hS₁1 : ∀ p ∈ S₁, 1 < p.1 := by
    rintro _ ⟨p, hp, rfl⟩
    linarith [hSp p hp]
  -- the loops with the arc and with the kink
  obtain ⟨π', r₁, z₁, r', z', hπk, hrem, hom₂, hc', hkink, hflat, hwA, hwB, hwC⟩ :=
    exists_kinkLoop hom₁.right.1 k b hom₁.right.2 (fun j θ => by linarith [hhalf j θ])
      fun θ hθ => by
        refine ⟨?_, by simp [(hwin θ hθ k).2], fun j hj => ?_⟩
        · simp [(hwin θ hθ k).1]; norm_num
        · simp [(hwin θ hθ j).1, hj]; linarith [hk1 j]
  -- the loop with the kink on the slots
  let e : Option (Fin n) ≃ Fin (n + 1) := finSuccEquivLast.symm
  have hes : ∀ j, e (some j) = j.castSucc := fun j => finSuccEquivLast_symm_some j
  have hen : e none = Fin.last n := finSuccEquivLast_symm_none
  set π'' : Equiv.Perm (Fin (n + 1)) := (e.symm.trans π').trans e with hπ''
  have hc'' : IsConfLoop π'' (fun x => r' (e.symm x)) (fun x => z' (e.symm x)) :=
    ⟨fun x => hc'.contDiff_r _, fun x => hc'.contDiff_z _, fun x θ => hc'.pos _ θ,
      fun θ x y h₁ h₂ => e.symm.injective (hc'.inj θ _ _ h₁ h₂),
      fun x θ => by simp [hπ'', hc'.shift_r], fun x θ => by simp [hπ'', hc'.shift_z]⟩
  -- the word that it reads
  have hrA : ReadsOn r' z' (u.map liftLetter) e 0 1 := by
    refine readsOn_map_liftLetter some none (e := Equiv.refl (Fin n))
      (fun j => by simp [hes]) (by simp [hen]) ?_ fun θ hθ j => ?_
    · exact (readsOn_comp_radius hm1 (fun _ _ => rfl) hA).congr
        (fun θ hθ j => ((hwA θ hθ).2 j).1) fun θ hθ j => ((hwA θ hθ).2 j).2
    · rw [(hwA θ hθ).1, ((hwA θ hθ).2 j).1]
      linarith [hhalf j θ]
  have hsl := slotsAfter_map_liftLetter u (e' := e) (e := Equiv.refl (Fin n))
    (fun j => by simp [hes]) (by simp [hen])
  set e'₁ := slotsAfter (u.map liftLetter) e with he'₁
  let l : Fin (n + 1 - 1) × Bool := (⟨(e₁ k).val, by omega⟩, b)
  have hrC : ReadsOn r' z' [l] e'₁ 1 3 := by
    refine readsOn_singleton_of_pass l (some k) none (hsl.1 k) (by rw [hsl.2]; exact hlast.symm)
      (t := 7 / 5) (s := 13 / 5) (by norm_num) (by norm_num) (by norm_num)
      (fun θ hθ x y hxy hn => ?_) (fun θ hθ => (hwC θ ⟨hθ.1, by linarith [hθ.2]⟩).2.2.2.1 hθ.2)
      (fun θ hθ => (hwC θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).2.2.2.2.2 hθ)
      (fun θ hθ => (hwC θ ⟨by linarith [hθ.1], hθ.2⟩).2.2.2.2.1 hθ.1)
    obtain ⟨hj, hbk, hbn, -⟩ := hwC θ hθ
    rw [Fin.lt_def] at hxy
    cases x with
    | none =>
      have h1 := hsl.2
      have h2 := (e'₁ y).isLt
      omega
    | some i =>
      have hi : i ≠ k := fun h => by
        subst h
        cases y with
        | none => exact hn ⟨rfl, rfl⟩
        | some j =>
          rw [hsl.1, hsl.1] at hxy
          have := (e₁ j).isLt
          rw [he₁] at this hlast
          omega
      have h2i : 2 ≤ r i θ + 1 := by
        rw [(hwin θ hθ i).1, if_neg hi]
        linarith [hk1 i]
      rw [hj i hi]
      cases y with
      | none => linarith
      | some j =>
        by_cases hjk : j = k
        · subst hjk; linarith
        · rw [hj j hjk]
          rw [hsl.1, hsl.1] at hxy
          linarith [hidle θ hθ i j hxy]
  have hrB : ReadsOn r' z' (v.map liftLetter) (e'₁.trans (slotSwap l.1)) 3 (2 * Real.pi) := by
    let ι : Fin n → Option (Fin n) := fun j => if j = k then none else some j
    refine readsOn_map_liftLetter ι (some k) (e := e₁) (fun j => ?_) ?_ ?_ fun θ hθ j => ?_
    · simp only [ι]
      rw [slotSwap_trans_val]
      by_cases hj : j = k
      · subst hj
        rw [if_pos rfl, hsl.2, if_neg (by simp only [l]; omega), if_pos (by simp only [l]; omega)]
      · rw [if_neg hj, hsl.1]
        have h1 : (e₁ j).val ≠ (e₁ k).val := fun h => hj (e₁.injective (Fin.ext h))
        have h2 := (e₁ j).isLt
        rw [he₁] at h1 h2 hlast
        rw [if_neg (by simp only [l]; omega), if_neg (by simp only [l]; omega)]
    · rw [slotSwap_trans_val, hsl.1, if_pos rfl]
      exact hlast
    · refine (readsOn_comp_radius hm1 (fun _ _ => rfl) hB).congr (fun θ hθ j => ?_)
        fun θ hθ j => ?_
      · simp only [ι]
        split_ifs with hj
        · subst hj; exact (hwB θ hθ).2.1
        · exact ((hwB θ hθ).2.2.2 j hj).1
      · simp only [ι]
        split_ifs with hj
        · subst hj; exact (hwB θ hθ).2.2.1
        · exact ((hwB θ hθ).2.2.2 j hj).2
    · simp only [ι]
      rw [(hwB θ hθ).1]
      split_ifs with hj
      · rw [(hwB θ hθ).2.1]; linarith [hhalf k θ]
      · rw [((hwB θ hθ).2.2.2 j hj).1]; linarith [hhalf j θ]
  have hrw : ReadsOn r' z' (u.map liftLetter ++ ([l] ++ v.map liftLetter)) e 0 (2 * Real.pi) :=
    hrA.append (hrC.append hrB)
  set w' := kinkWord u v ⟨(e₁ k).val, by omega⟩ b with hw'
  have hread : ReadsOn (fun x => r' (e.symm x)) (fun x => z' (e.symm x)) w'
      (Equiv.refl (Fin (n + 1))) 0 (2 * Real.pi) := by
    have h := hrw.relabel e
    rwa [Equiv.symm_trans_self] at h
  have hperm' : strandPerm w' = π'' := strandPerm_eq_of_readsOn hc'' hread
  have hcyc : ∀ x, ∃! c, π''.SameCycle (f c).castSucc x := fun x => by
    simp only [← hes, hπ'', sameCycle_conj_iff]
    exact Equiv.Perm.existsUnique_sameCycle_some hπk (by rw [hrem]; exact hf) _
  have hf' : ∀ x, ∃! c, (strandPerm w').SameCycle (f c).castSucc x := by rwa [hperm']
  refine ⟨w', hf', fun x c hxc => ?_, fun c => ?_, ?_⟩
  · rw [hperm', ← hes, ← hes, hπ'', sameCycle_conj_iff, Equiv.symm_apply_apply,
      Equiv.Perm.sameCycle_some_some_iff hπk, hrem]
    exact hxc
  · have h := linkingMatrix_kinkWord (A := u) (B := v) (f := f) (by rw [hperm]; exact hf) (e₁ k)
      hlast b hf' c
    rw [hw', h, hdiag₀ c, hperm]
    congr 2
    rw [he₁, GridPosition.slotsAfter_eq_trans_strandPerm]
    simp
  -- the three isotopies
  have hrest' := restHomotopic_strandPos_of_readsOn (S := S₁) hc'' hread fun x t ht => by
    intro hmem
    have h1 := hS₁1 _ hmem
    induction x using Fin.lastCases with
    | last =>
      simp only [show e.symm (Fin.last n) = none from e.symm_apply_eq.2 hen.symm,
        (hwA 0 ⟨le_rfl, zero_le_one⟩).1, Fin.val_last] at h1
      push_cast at h1
      linarith [ht.2]
    | cast j =>
      simp only [show e.symm j.castSucc = some j from e.symm_apply_eq.2 (hes j).symm,
        ((hwA 0 ⟨le_rfl, zero_le_one⟩).2 j).1, ((hwA 0 ⟨le_rfl, zero_le_one⟩).2 j).2,
        (hstart j).1, (hstart j).2, Fin.val_castSucc] at hmem
      obtain ⟨p, hp, e'⟩ := hmem
      refine hoff j ?_
      simp only [Prod.mk.injEq] at e'
      push_cast at e'
      convert hp using 1
      ext <;> simp only <;> linarith [e'.1, e'.2]
  have hf'' : ∀ x, ∃! c, π''.SameCycle (f c).castSucc x := hcyc
  obtain ⟨ψ₁, hψ₁, hψ₁1⟩ := (hom₁.trans hom₂).exists_isotopyRel hS₁c
    (fun p hp => by linarith [hS₁1 p hp]) hf
  obtain ⟨ψ₃, hψ₃, hψ₃1⟩ := hrest'.exists_isotopyRel hS₁c (fun p hp => by linarith [hS₁1 p hp])
    (f := fun c => (f c).castSucc) hf''
  have hc₁ := hom₂.right.1
  let L := strandLink π (fun j θ => (r₁ j θ, z₁ j θ)) f hf
    (fun j => (hc₁.contDiff_r j).prodMk (hc₁.contDiff_z j))
    (fun j θ => by simp [hc₁.shift_r, hc₁.shift_z])
    (fun θ i j h => hc₁.inj θ i j (congrArg Prod.fst h) (congrArg Prod.snd h)) hc₁.pos
  let L' := strandLink π'' (fun x θ => (r' (e.symm x) θ, z' (e.symm x) θ))
    (fun c => (f c).castSucc) hf''
    (fun x => (hc''.contDiff_r x).prodMk (hc''.contDiff_z x))
    (fun x θ => by simp [hc''.shift_r, hc''.shift_z])
    (fun θ i j h => hc''.inj θ i j (congrArg Prod.fst h) (congrArg Prod.snd h)) hc''.pos
  have hL : ∀ c t, L c t = cyl (r₁ (f c) (minimalPeriod π (f c) * t),
      z₁ (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t) := fun c t => rfl
  have hL' : ∀ c t, L' c t = cyl (r' (e.symm (f c).castSucc) (minimalPeriod π'' (f c).castSucc * t),
      z' (e.symm (f c).castSucc) (minimalPeriod π'' (f c).castSucc * t))
      (minimalPeriod π'' (f c).castSucc * t) := fun c t => rfl
  have hLL' : KinkRelated (if b then 1 else -1) L L' := by
    refine hkink L L' f hf hL fun c t => ?_
    have hper : minimalPeriod π'' (f c).castSucc = minimalPeriod π' (some (f c)) := by
      rw [← hes, hπ'', minimalPeriod_conj]
    rw [hL', hper, ← hes, Equiv.symm_apply_apply]
  have hB : IsClosed (pageSet S₁) := isClosed_pageSet hS₁c
  have hflat' : ∃ i t, L i t 0 ^ 2 + L i t 1 ^ 2 ≤ (1 : ℝ) ^ 2 ∧ deriv (L i) t 2 = 0 := by
    obtain ⟨c, hc⟩ := (hf k).exists
    obtain ⟨j, hj⟩ := hc
    set d := minimalPeriod π (f c) with hd
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (minimalPeriod_pos π (f c))
    set Θ : ℝ := 6 / 5 + j * (2 * Real.pi) with hΘ
    refine ⟨c, Θ / d, ?_, ?_⟩
    · have hmul : (d : ℝ) * (Θ / d) = Θ := by field_simp
      rw [hL, ← hd, hmul, cyl_sq_add_sq]
      rw [hΘ, hc₁.shift_r_int, hj, (hflat (6 / 5) ⟨by norm_num, by norm_num⟩).1]
    · have hder : HasDerivAt (fun t => L c t 2) (deriv (L c) (Θ / d) 2) (Θ / d) :=
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
          ).comp_hasDerivAt _ (((L.contDiff c).differentiable (by simp)) _).hasDerivAt
      rw [← hder.deriv]
      have he : (fun t => L c t 2) =ᶠ[nhds (Θ / d)] fun _ => (1 : ℝ) := by
        have hnh : ∀ᶠ t in nhds (Θ / d), (d : ℝ) * t - j * (2 * Real.pi) ∈
            Ioo (23 / 20 : ℝ) (13 / 10) := by
          refine ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
            (Ioo_mem_nhds ?_ ?_) <;>
          · simp only [Pi.mul_apply, Pi.sub_apply, id]
            rw [mul_div_cancel₀ _ hd0.ne', hΘ]
            norm_num
        filter_upwards [hnh] with t ht
        rw [hL, cyl_apply_two, ← hd]
        rw [show (d : ℝ) * t = ((d : ℝ) * t - j * (2 * Real.pi)) + j * (2 * Real.pi) by ring,
          hc₁.shift_z_int, hj, (hflat _ ht).2]
      rw [he.deriv_eq, deriv_const]
  obtain ⟨ψ₂, φ, hφ, hψ₂, hψ₂1⟩ := exists_isotopyRel_of_kinkRelated hLL' hB
    (R₀ := 1) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      rw [cyl_sq_add_sq]
      nlinarith [hS₁1 p hp]) (fun c t ⟨p, hp, hpe⟩ => by
      obtain ⟨e₀, i, hi⟩ := cyl_eq_cyl (p' := (r₁ (f c) (minimalPeriod π (f c) * t),
        z₁ (f c) (minimalPeriod π (f c) * t))) (by linarith [hS₁1 p hp]) (hc₁.pos _ _) hpe
      have hθ : (minimalPeriod π (f c) : ℝ) * t = 0 + (-i : ℤ) * (2 * Real.pi) := by
        push_cast; linarith
      rw [hθ, hc₁.shift_r_int, hc₁.shift_z_int] at e₀
      exact hom₂.right.2 _ (e₀ ▸ hp)) hflat'
  refine ⟨fun s x => ψ₃ s (ψ₂ s (ψ₁ s x)), φ, hφ, (hψ₁.comp hψ₂).comp hψ₃, fun c t => ?_⟩
  have h1 := hψ₁1 c t
  simp only at h1 ⊢
  rw [h1, ← hL, hψ₂1 c t, closedBraid_apply]
  rw [hL', hψ₃1 c (φ c t), hperm']

end FieldTheoryResults.Orbifold

end
