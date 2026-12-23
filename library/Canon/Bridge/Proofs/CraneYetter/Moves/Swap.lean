import Canon.Bridge.Proofs.CraneYetter.Moves.Transport
import Canon.Other.Proofs.Lemmas.StateSum.FifteenJSymmetry
import Canon.Other.Proofs.Lemmas.StateSum.DualLabel
import Canon.Other.Proofs.Lemmas.StateSum.TetrahedronMoves

/-!
# Exchanging two neighbouring vertices

When two vertices that are neighbours among those of a family change places, the labels of the
triangles through both are dualised and the frames of the tetrahedra through both are turned. The
networks are unchanged, so the sum is.

## Main results

* `CraneYetter.Bridge.facetSum_image_swap`: invariance under a transposition of neighbours.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Canon.TraceDualPair Module

namespace CraneYetter.Bridge

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {M : ℕ} {dual : ι → ι} (D : ∀ a, TraceDualPair (J (dual a)) (J a))

section Turn

/-- The frames of a tetrahedron whose first two vertices change places. -/
noncomputable def turn01 (F : FrameFamily k J M) : FrameFamily k J M := fun x y z w =>
  (F z (dual y) x (dual w)).symm.map (crossRightLinearEquiv k (D w) (D y))
    (crossRightLinearEquiv k (D w).symm (D y).symm).symm.toLinearMap fun a b => by
      simp only [LinearEquiv.coe_coe, traceScalar_apply]
      refine congrArg _ ?_
      rw [catTrace_comp_comm]
      exact (catTrace_crossRight_comp _ _ _ _).symm.trans
        ((congrArg (fun m => catTrace (m ≫ a)) (crossRight_crossRight' (D y) (D w) b)).trans
          (catTrace_comp_comm _ _))

/-- The frames of a tetrahedron whose middle vertices change places. -/
noncomputable def turn12 (F : FrameFamily k J M) : FrameFamily k J M := fun x y z w =>
  (F w (dual y) (dual z) x).symm.map (rotateLinearEquiv k (D y).symm (D z).symm).symm
    (rotateLinearEquiv k (D y) (D z)).toLinearMap fun a b => by
      simp only [LinearEquiv.coe_coe, traceScalar_apply]
      refine congrArg _ ?_
      exact (catTrace_rotate_symm_comp _ _ (unrotate (D y).symm (D z).symm a) b).symm.trans
        (congrArg (fun m => catTrace (m ≫ b)) (rotate_unrotate _ _ a))

/-- The frames of a tetrahedron whose last two vertices change places. -/
noncomputable def turn23 (F : FrameFamily k J M) : FrameFamily k J M := fun x y z w =>
  (F (dual x) w (dual z) y).symm.map (crossLeftLinearEquiv k (D x).symm (D z).symm).symm
    (crossLeftLinearEquiv k (D x) (D z)).toLinearMap fun a b => by
      simp only [LinearEquiv.coe_coe, traceScalar_apply]
      refine congrArg _ ?_
      exact (catTrace_crossLeft_comp _ _ _ _).symm.trans
        (congrArg (fun m => catTrace (m ≫ b)) (crossLeft_crossLeft' (D z) (D x) a))

variable {V : Type t} [DecidableEq V]

/-- The frames after `x` and `y` change places. -/
noncomputable def swapFrames (x y : V) (E : (Fin 4 → V) → FrameFamily k J M) (q : Fin 4 → V) :
    FrameFamily k J M :=
  if q 0 = x ∧ q 1 = y then turn01 D (E q)
  else if q 1 = x ∧ q 2 = y then turn12 D (E q)
  else if q 2 = x ∧ q 3 = y then turn23 D (E q)
  else E (Equiv.swap x y ∘ q)

end Turn

section Swap

variable {V : Type t} [LinearOrder V] {P : Finset (Fin 5 → V)} {x y : V}

/-- The face matching a face of the family in which `x` and `y` have changed places. -/
def swapFace (x y : V) {m : ℕ} (q : Fin m → V) : Fin m → V :=
  if (∃ a, q a = x) ∧ ∃ b, q b = y then q else Equiv.swap x y ∘ q

/-- A face is matched with itself twice. -/
theorem swapFace_swapFace {m : ℕ} (q : Fin m → V) : swapFace x y (swapFace x y q) = q := by
  by_cases h : (∃ a, q a = x) ∧ ∃ b, q b = y
  · simp [swapFace, h]
  · have h' : ¬ ((∃ a, (Equiv.swap x y ∘ q) a = x) ∧ ∃ b, (Equiv.swap x y ∘ q) b = y) := by
      simp only [Function.comp_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact fun h' => h ⟨h'.2, h'.1⟩
    rw [swapFace, swapFace, if_neg h, if_neg h']
    funext a
    simp

variable (hxy : x < y) (hbetween : ∀ z ∈ Facets.verts P, ¬ (x < z ∧ z < y))

include hxy hbetween in
/-- The matching keeps faces. -/
theorem swapFace_mem {m : ℕ} {q : Fin m → V}
    (hq : q ∈ Facets.faces (P.image (Equiv.swap x y ∘ ·)) m) :
    swapFace x y q ∈ Facets.faces P m := by
  obtain ⟨hqm, s, hs, u, rfl⟩ := Facets.mem_faces.1 hq
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
  rw [Facets.mem_faces]
  unfold swapFace
  split_ifs with h
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := h
    refine ⟨hqm, t, ht, u ∘ Equiv.swap a b, funext fun c => ?_⟩
    simp only [Function.comp_apply] at ha hb ⊢
    have ha' := congrArg (Equiv.swap x y) ha
    have hb' := congrArg (Equiv.swap x y) hb
    simp only [Equiv.swap_apply_self, Equiv.swap_apply_left, Equiv.swap_apply_right] at ha' hb'
    rcases eq_or_ne c a with rfl | hca
    · rw [Equiv.swap_apply_left, hb', ha]
    rcases eq_or_ne c b with rfl | hcb
    · rw [Equiv.swap_apply_right, ha', hb]
    rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hcb (hqm.injective (by
        simp only [Function.comp_apply]; rw [hb, h, Equiv.swap_apply_left]))
    · exact fun h => hca (hqm.injective (by
        simp only [Function.comp_apply]; rw [ha, h, Equiv.swap_apply_right]))
  · refine ⟨?_, t, ht, u, funext fun c => by simp⟩
    have hv : ∀ c, t (u c) ∈ Facets.verts P := fun c =>
      Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    intro a b hab
    have hlt := hqm hab
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hlt ⊢
    rcases lt_trichotomy (t (u a)) (t (u b)) with h' | h' | h'
    · exact h'
    · exact absurd (congrArg (Equiv.swap x y) h') hlt.ne
    refine absurd ?_ h
    suffices hAB : t (u a) = y ∧ t (u b) = x by
      exact ⟨⟨a, by simp [hAB.1]⟩, b, by simp [hAB.2]⟩
    rcases eq_or_ne (t (u a)) x with hA | hA
    · rw [hA] at h'
      rw [hA, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h'.ne (h'.trans hxy).ne] at hlt
      exact absurd hlt (h'.trans hxy).asymm
    rcases eq_or_ne (t (u a)) y with hA' | hA'
    · refine ⟨hA', by_contra fun hB => hbetween _ (hv b) ?_⟩
      rw [hA'] at h'
      rw [hA', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hB h'.ne] at hlt
      exact ⟨hlt, h'⟩
    rw [Equiv.swap_apply_of_ne_of_ne hA hA'] at hlt
    rcases eq_or_ne (t (u b)) x with hB | hB
    · rw [hB] at h'
      rw [hB, Equiv.swap_apply_left] at hlt
      exact absurd ⟨h', hlt⟩ (hbetween _ (hv a))
    rcases eq_or_ne (t (u b)) y with hB' | hB'
    · rw [hB'] at h'
      rw [hB', Equiv.swap_apply_right] at hlt
      exact absurd (hlt.trans hxy) h'.asymm
    rw [Equiv.swap_apply_of_ne_of_ne hB hB'] at hlt
    exact absurd hlt h'.asymm

end Swap

section Main

variable {V : Type t} [LinearOrder V] [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {P : Finset (Fin 5 → V)}

/-- Two neighbours among the vertices of a closed family may change places. -/
theorem facetSum_image_swap (hJ : IsCompleteSimpleFamily k J) (hP : Facets.IsClosed P) {x y : V}
    (hxy : x < y)
    (hbetween : ∀ z ∈ Facets.verts P, ¬ (x < z ∧ z < y)) :
    facetSum k J (P.image (Equiv.swap x y ∘ ·)) = facetSum k J P := by
  obtain ⟨dual, hdual, hiso, hdim⟩ := hJ.exists_dual_involution
  let D : ∀ a, TraceDualPair (J (dual a)) (J a) := fun a =>
    ((TraceDualPair.rightDual (J a)).ofIso (hiso a).some.symm).symm
  set σ := Equiv.swap x y with hσ
  set Q := P.image (σ ∘ ·) with hQ
  have hQc : Facets.IsClosed Q := isClosed_image hP σ.injective.injOn
  have hmemQ : ∀ t, t ∈ Q ↔ σ ∘ t ∈ P := fun t => by
    constructor
    · intro h
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 h
      convert ht' using 1
      funext a; simp [hσ]
    · exact fun h => Finset.mem_image.2 ⟨_, h, funext fun a => by simp [hσ]⟩
  have hPQ : Q.image (σ ∘ ·) = P := by
    ext t
    rw [Finset.mem_image]
    refine ⟨fun ⟨t', ht', h⟩ => h ▸ (hmemQ t').1 ht', fun h => ⟨σ ∘ t, (hmemQ _).2 ?_, ?_⟩⟩
    · convert h using 1; funext a; simp [hσ]
    · funext a; simp [hσ]
  have hbetween' : ∀ z ∈ Facets.verts Q, ¬ (x < z ∧ z < y) := fun z hz h => by
    simp only [Facets.verts, hQ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, a, rfl⟩ := hz
    have hmem : t a ∈ Facets.verts P :=
      Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    rcases eq_or_ne (t a) x with ha | ha
    · exact absurd h.2 (by simp [hσ, ha])
    rcases eq_or_ne (t a) y with hb | hb
    · exact absurd h.1 (by simp [hσ, hb])
    simp [hσ, Equiv.swap_apply_of_ne_of_ne ha hb] at h
    exact hbetween _ hmem h
  have hψ : ∀ m, Set.BijOn (swapFace x y) (Facets.faces Q m : Set (Fin m → V))
      (Facets.faces P m) := fun m => ⟨fun q hq => swapFace_mem hxy hbetween hq,
    fun q _ q' _ h => by simpa [swapFace_swapFace] using congrArg (swapFace x y) h,
    fun p hp => ⟨swapFace x y p, swapFace_mem hxy hbetween' (by rwa [hPQ]),
      swapFace_swapFace p⟩⟩
  symm
  rw [← facetSumWith_eq_facetSum hQc (swapFrames D x y fun _ => canonicalFrames k J)]
  refine facetSumWith_transport (fun _ => swapFace x y)
    (fun q => if (∃ a, q a = x) ∧ ∃ b, q b = y then hdual.toPerm else Equiv.refl ι) hψ
    (fun q a => by split_ifs <;> simp [hdim]) fun f j f' j' hf hj s hs => ?_
  have hsm := Facets.strictMono_of_mem_faces hs
  by_cases hb : (∃ a, s a = x) ∧ ∃ b, s b = y
  swap
  · have hψs : swapFace x y s = σ ∘ s := if_neg hb
    have hsub : ∀ {m} (u : Fin m → Fin 5), ¬ ((∃ a, s (u a) = x) ∧ ∃ b, s (u b) = y) :=
      fun u h => hb ⟨⟨_, h.1.choose_spec⟩, _, h.2.choose_spec⟩
    simp only [hψs, ← hmemQ, term_comp]
    refine term_congr (fun u hu => ?_) fun l => ⟨?_, ?_⟩
    · have h := hf _ (Facets.comp_mem_faces hs hu)
      simpa [swapFace, hsub u, Function.comp_apply] using h
    · have h := hsub l.succAbove
      simp only [swapFrames, Function.comp_apply]
      rw [if_neg fun e => h ⟨⟨_, e.1⟩, _, e.2⟩, if_neg fun e => h ⟨⟨_, e.1⟩, _, e.2⟩,
        if_neg fun e => h ⟨⟨_, e.1⟩, _, e.2⟩]
    · have h := hj _ (Facets.comp_mem_faces hs (Fin.strictMono_succAbove l))
      simpa [swapFace, hsub l.succAbove, Function.comp_apply] using h
  obtain ⟨c, rfl, rfl⟩ : ∃ c : Fin 4, s c.castSucc = x ∧ s c.succ = y := by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hb
    have hab : a < b := hsm.lt_iff_lt.1 (by rwa [ha, hb])
    have hsucc : (b : ℕ) = a + 1 := by
      by_contra hne
      have hlt : (a : ℕ) + 1 < b := lt_of_le_of_ne hab (Ne.symm hne)
      let d : Fin 5 := ⟨a + 1, hlt.trans b.2⟩
      exact hbetween' (s d) (mem_verts_of_mem_faces hs d)
        ⟨ha ▸ hsm (Fin.lt_def.2 (Nat.lt_succ_self _)), hb ▸ hsm (Fin.lt_def.2 hlt)⟩
    refine ⟨⟨a, by omega⟩, ?_, ?_⟩
    · exact (congrArg s (Fin.ext rfl)).trans ha
    · exact (congrArg s (Fin.ext (by simp [hsucc]))).trans hb
  set τ := Equiv.swap c.castSucc c.succ with hτ
  have hst : ∀ a, σ (s a) = s (τ a) := fun a => (hsm.injective.map_swap c.castSucc c.succ a).symm
  have hpos : decide (swapFace (s c.castSucc) (s c.succ) s ∈ P) = !decide (s ∈ Q) := by
    rw [swapFace, if_pos ⟨⟨_, rfl⟩, _, rfl⟩]
    have h1 : s ∈ P ↔ s ∘ τ ∈ Q := by
      rw [hmemQ]
      refine Eq.to_iff (congrArg (· ∈ P) (funext fun a => ?_))
      simp [hst, hτ]
    rw [hQc.comp_mem_iff hs, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne] at h1
    simp only [show (-1 : ℤˣ) ≠ 1 by decide, false_iff] at h1
    simp [h1]
  have hD : ∀ u : Fin 3 → Fin 5, StrictMono u → ((∃ a, u a = c.castSucc) ∧ ∃ b, u b = c.succ) →
      f (s ∘ u) = dual (f' (s ∘ u)) := fun u hu h => by
    have h' : (∃ a, (s ∘ u) a = s c.castSucc) ∧ ∃ b, (s ∘ u) b = s c.succ := by
      simpa [hsm.injective.eq_iff] using h
    have := hf _ (Facets.comp_mem_faces hs hu)
    rwa [swapFace, if_pos h', if_pos h', Function.Involutive.coe_toPerm] at this
  have hS : ∀ u : Fin 3 → Fin 5, StrictMono u → ¬ ((∃ a, u a = c.castSucc) ∧ ∃ b, u b = c.succ) →
      f (s ∘ ⇑τ ∘ u) = f' (s ∘ u) := fun u hu h => by
    have h' : ¬ ((∃ a, (s ∘ u) a = s c.castSucc) ∧ ∃ b, (s ∘ u) b = s c.succ) := by
      simpa [hsm.injective.eq_iff] using h
    have := hf _ (Facets.comp_mem_faces hs hu)
    simp only [swapFace, if_neg h', Equiv.refl_apply] at this
    rw [← this]
    exact congrArg f (funext fun a => (hst _).symm)
  have hjD : ∀ l : Fin 5, l ≠ c.castSucc → l ≠ c.succ →
      j (s ∘ l.succAbove) = j' (s ∘ l.succAbove) := fun l hl hl' => by
    have h' : (∃ a, (s ∘ l.succAbove) a = s c.castSucc) ∧
        ∃ b, (s ∘ l.succAbove) b = s c.succ := by
      simp only [Function.comp_apply, hsm.injective.eq_iff]
      exact ⟨Fin.exists_succAbove_eq hl.symm, Fin.exists_succAbove_eq hl'.symm⟩
    have := hj _ (Facets.comp_mem_faces hs (Fin.strictMono_succAbove l))
    rwa [swapFace, if_pos h'] at this
  have hjS : ∀ l : Fin 5, l = c.castSucc ∨ l = c.succ →
      j (s ∘ (τ l).succAbove) = j' (s ∘ l.succAbove) := fun l hl => by
    have h' : ¬ ((∃ a, (s ∘ l.succAbove) a = s c.castSucc) ∧
        ∃ b, (s ∘ l.succAbove) b = s c.succ) := by
      simp only [Function.comp_apply, hsm.injective.eq_iff]
      rintro ⟨⟨a, ha⟩, b, hb⟩
      rcases hl with rfl | rfl
      · exact Fin.succAbove_ne _ a ha
      · exact Fin.succAbove_ne _ b hb
    have := hj _ (Facets.comp_mem_faces hs (Fin.strictMono_succAbove l))
    simp only [swapFace, if_neg h'] at this
    rw [← this]
    refine congrArg j (funext fun a => ?_)
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hst]
    refine congrArg s ?_
    revert a
    rcases hl with rfl | rfl <;> fin_cases c <;> decide
  have hD' : ∀ a b e : Fin 5, StrictMono ![a, b, e] →
      ((∃ i, ![a, b, e] i = c.castSucc) ∧ ∃ i, ![a, b, e] i = c.succ) →
      f ![s a, s b, s e] = dual (f' ![s a, s b, s e]) := fun a b e hu h => by
    simpa only [comp_vec₃] using hD ![a, b, e] hu h
  have hS' : ∀ a b e : Fin 5, StrictMono ![a, b, e] →
      ¬ ((∃ i, ![a, b, e] i = c.castSucc) ∧ ∃ i, ![a, b, e] i = c.succ) →
      f ![s (τ a), s (τ b), s (τ e)] = f' ![s a, s b, s e] := fun a b e hu h => by
    simpa only [comp_vec₃] using hS ![a, b, e] hu h
  have hframe : ∀ l : Fin 5, l = c.castSucc ∨ l = c.succ →
      swapFrames D (s c.castSucc) (s c.succ) (fun _ => canonicalFrames k J) (s ∘ l.succAbove) =
        canonicalFrames k J := fun l hl => by
    have hn : ∀ a b, ¬ (s (l.succAbove a) = s c.castSucc ∧ s (l.succAbove b) = s c.succ) := by
      rintro a b ⟨ha, hb⟩
      rcases hl with rfl | rfl
      · exact Fin.succAbove_ne _ a (hsm.injective ha)
      · exact Fin.succAbove_ne _ b (hsm.injective hb)
    simp [swapFrames, hn]
  rw [hpos, swapFace, if_pos ⟨⟨_, rfl⟩, _, rfl⟩]
  fin_cases c
  · change term _ _ f j s = term _ (swapFrames D (s 0) (s 1) _) f' j' s
    have l012 : f ![s 0, s 1, s 2] = dual (f' ![s 0, s 1, s 2]) :=
      hD' 0 1 2 (by decide) (by decide)
    have l013 : f ![s 0, s 1, s 3] = dual (f' ![s 0, s 1, s 3]) :=
      hD' 0 1 3 (by decide) (by decide)
    have l014 : f ![s 0, s 1, s 4] = dual (f' ![s 0, s 1, s 4]) :=
      hD' 0 1 4 (by decide) (by decide)
    have l023 : f ![s 0, s 2, s 3] = f' ![s 1, s 2, s 3] :=
      hS' 1 2 3 (by decide) (by decide)
    have l024 : f ![s 0, s 2, s 4] = f' ![s 1, s 2, s 4] :=
      hS' 1 2 4 (by decide) (by decide)
    have l034 : f ![s 0, s 3, s 4] = f' ![s 1, s 3, s 4] :=
      hS' 1 3 4 (by decide) (by decide)
    have l123 : f ![s 1, s 2, s 3] = f' ![s 0, s 2, s 3] :=
      hS' 0 2 3 (by decide) (by decide)
    have l124 : f ![s 1, s 2, s 4] = f' ![s 0, s 2, s 4] :=
      hS' 0 2 4 (by decide) (by decide)
    have l134 : f ![s 1, s 3, s 4] = f' ![s 0, s 3, s 4] :=
      hS' 0 3 4 (by decide) (by decide)
    have l234 : f ![s 2, s 3, s 4] = f' ![s 2, s 3, s 4] :=
      hS' 2 3 4 (by decide) (by decide)
    have j0 : j (s ∘ Fin.succAbove 0) = j' (s ∘ Fin.succAbove 1) :=
      hjS 1 (Or.inr rfl)
    have j1 : j (s ∘ Fin.succAbove 1) = j' (s ∘ Fin.succAbove 0) :=
      hjS 0 (Or.inl rfl)
    have j2 : j (s ∘ Fin.succAbove 2) = j' (s ∘ Fin.succAbove 2) :=
      hjD 2 (by decide) (by decide)
    have j3 : j (s ∘ Fin.succAbove 3) = j' (s ∘ Fin.succAbove 3) :=
      hjD 3 (by decide) (by decide)
    have j4 : j (s ∘ Fin.succAbove 4) = j' (s ∘ Fin.succAbove 4) :=
      hjD 4 (by decide) (by decide)
    have e0 : swapFrames D (s 0) (s 1) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 0) = canonicalFrames k J := hframe 0 (by decide)
    have e1 : swapFrames D (s 0) (s 1) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 1) = canonicalFrames k J := hframe 1 (by decide)
    have e2 : swapFrames D (s 0) (s 1) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 2) = turn01 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e3 : swapFrames D (s 0) (s 1) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 3) = turn01 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e4 : swapFrames D (s 0) (s 1) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 4) = turn01 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    cases decide (s ∈ Q) <;>
      simp only [term, posTerm, negTerm, Bool.not_false, Bool.not_true, cond_true, cond_false] <;>
      rw [l012, l013, l014, l023, l024, l034, l123, l124, l134, l234,
        j0, j1, j2, j3, j4, e0, e1, e2, e3, e4]
    · exact fifteenJPos_swap01 _ _ _ _ _ (D _) (D _) (D _)
    · exact fifteenJNeg_swap01 _ _ _ _ _ (D _) (D _) (D _)
  · change term _ _ f j s = term _ (swapFrames D (s 1) (s 2) _) f' j' s
    have l012 : f ![s 0, s 1, s 2] = dual (f' ![s 0, s 1, s 2]) :=
      hD' 0 1 2 (by decide) (by decide)
    have l013 : f ![s 0, s 1, s 3] = f' ![s 0, s 2, s 3] :=
      hS' 0 2 3 (by decide) (by decide)
    have l014 : f ![s 0, s 1, s 4] = f' ![s 0, s 2, s 4] :=
      hS' 0 2 4 (by decide) (by decide)
    have l023 : f ![s 0, s 2, s 3] = f' ![s 0, s 1, s 3] :=
      hS' 0 1 3 (by decide) (by decide)
    have l024 : f ![s 0, s 2, s 4] = f' ![s 0, s 1, s 4] :=
      hS' 0 1 4 (by decide) (by decide)
    have l034 : f ![s 0, s 3, s 4] = f' ![s 0, s 3, s 4] :=
      hS' 0 3 4 (by decide) (by decide)
    have l123 : f ![s 1, s 2, s 3] = dual (f' ![s 1, s 2, s 3]) :=
      hD' 1 2 3 (by decide) (by decide)
    have l124 : f ![s 1, s 2, s 4] = dual (f' ![s 1, s 2, s 4]) :=
      hD' 1 2 4 (by decide) (by decide)
    have l134 : f ![s 1, s 3, s 4] = f' ![s 2, s 3, s 4] :=
      hS' 2 3 4 (by decide) (by decide)
    have l234 : f ![s 2, s 3, s 4] = f' ![s 1, s 3, s 4] :=
      hS' 1 3 4 (by decide) (by decide)
    have j0 : j (s ∘ Fin.succAbove 0) = j' (s ∘ Fin.succAbove 0) :=
      hjD 0 (by decide) (by decide)
    have j1 : j (s ∘ Fin.succAbove 1) = j' (s ∘ Fin.succAbove 2) :=
      hjS 2 (Or.inr rfl)
    have j2 : j (s ∘ Fin.succAbove 2) = j' (s ∘ Fin.succAbove 1) :=
      hjS 1 (Or.inl rfl)
    have j3 : j (s ∘ Fin.succAbove 3) = j' (s ∘ Fin.succAbove 3) :=
      hjD 3 (by decide) (by decide)
    have j4 : j (s ∘ Fin.succAbove 4) = j' (s ∘ Fin.succAbove 4) :=
      hjD 4 (by decide) (by decide)
    have e0 : swapFrames D (s 1) (s 2) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 0) = turn01 D (canonicalFrames k J) := by
      simp +decide [swapFrames]
    have e1 : swapFrames D (s 1) (s 2) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 1) = canonicalFrames k J := hframe 1 (by decide)
    have e2 : swapFrames D (s 1) (s 2) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 2) = canonicalFrames k J := hframe 2 (by decide)
    have e3 : swapFrames D (s 1) (s 2) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 3) = turn12 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e4 : swapFrames D (s 1) (s 2) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 4) = turn12 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    cases decide (s ∈ Q) <;>
      simp only [term, posTerm, negTerm, Bool.not_false, Bool.not_true, cond_true, cond_false] <;>
      rw [l012, l013, l014, l023, l024, l034, l123, l124, l134, l234,
        j0, j1, j2, j3, j4, e0, e1, e2, e3, e4]
    · exact fifteenJPos_swap12 _ _ _ _ _ (D _) (D _) (D _)
    · exact fifteenJNeg_swap12 _ _ _ _ _ (D _) (D _) (D _)
  · change term _ _ f j s = term _ (swapFrames D (s 2) (s 3) _) f' j' s
    have l012 : f ![s 0, s 1, s 2] = f' ![s 0, s 1, s 3] :=
      hS' 0 1 3 (by decide) (by decide)
    have l013 : f ![s 0, s 1, s 3] = f' ![s 0, s 1, s 2] :=
      hS' 0 1 2 (by decide) (by decide)
    have l014 : f ![s 0, s 1, s 4] = f' ![s 0, s 1, s 4] :=
      hS' 0 1 4 (by decide) (by decide)
    have l023 : f ![s 0, s 2, s 3] = dual (f' ![s 0, s 2, s 3]) :=
      hD' 0 2 3 (by decide) (by decide)
    have l024 : f ![s 0, s 2, s 4] = f' ![s 0, s 3, s 4] :=
      hS' 0 3 4 (by decide) (by decide)
    have l034 : f ![s 0, s 3, s 4] = f' ![s 0, s 2, s 4] :=
      hS' 0 2 4 (by decide) (by decide)
    have l123 : f ![s 1, s 2, s 3] = dual (f' ![s 1, s 2, s 3]) :=
      hD' 1 2 3 (by decide) (by decide)
    have l124 : f ![s 1, s 2, s 4] = f' ![s 1, s 3, s 4] :=
      hS' 1 3 4 (by decide) (by decide)
    have l134 : f ![s 1, s 3, s 4] = f' ![s 1, s 2, s 4] :=
      hS' 1 2 4 (by decide) (by decide)
    have l234 : f ![s 2, s 3, s 4] = dual (f' ![s 2, s 3, s 4]) :=
      hD' 2 3 4 (by decide) (by decide)
    have j0 : j (s ∘ Fin.succAbove 0) = j' (s ∘ Fin.succAbove 0) :=
      hjD 0 (by decide) (by decide)
    have j1 : j (s ∘ Fin.succAbove 1) = j' (s ∘ Fin.succAbove 1) :=
      hjD 1 (by decide) (by decide)
    have j2 : j (s ∘ Fin.succAbove 2) = j' (s ∘ Fin.succAbove 3) :=
      hjS 3 (Or.inr rfl)
    have j3 : j (s ∘ Fin.succAbove 3) = j' (s ∘ Fin.succAbove 2) :=
      hjS 2 (Or.inl rfl)
    have j4 : j (s ∘ Fin.succAbove 4) = j' (s ∘ Fin.succAbove 4) :=
      hjD 4 (by decide) (by decide)
    have e0 : swapFrames D (s 2) (s 3) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 0) = turn12 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e1 : swapFrames D (s 2) (s 3) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 1) = turn12 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e2 : swapFrames D (s 2) (s 3) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 2) = canonicalFrames k J := hframe 2 (by decide)
    have e3 : swapFrames D (s 2) (s 3) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 3) = canonicalFrames k J := hframe 3 (by decide)
    have e4 : swapFrames D (s 2) (s 3) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 4) = turn23 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    cases decide (s ∈ Q) <;>
      simp only [term, posTerm, negTerm, Bool.not_false, Bool.not_true, cond_true, cond_false] <;>
      rw [l012, l013, l014, l023, l024, l034, l123, l124, l134, l234,
        j0, j1, j2, j3, j4, e0, e1, e2, e3, e4]
    · exact fifteenJPos_swap23 _ _ _ _ _ (D _) (D _) (D _)
    · exact fifteenJNeg_swap23 _ _ _ _ _ (D _) (D _) (D _)
  · change term _ _ f j s = term _ (swapFrames D (s 3) (s 4) _) f' j' s
    have l012 : f ![s 0, s 1, s 2] = f' ![s 0, s 1, s 2] :=
      hS' 0 1 2 (by decide) (by decide)
    have l013 : f ![s 0, s 1, s 3] = f' ![s 0, s 1, s 4] :=
      hS' 0 1 4 (by decide) (by decide)
    have l014 : f ![s 0, s 1, s 4] = f' ![s 0, s 1, s 3] :=
      hS' 0 1 3 (by decide) (by decide)
    have l023 : f ![s 0, s 2, s 3] = f' ![s 0, s 2, s 4] :=
      hS' 0 2 4 (by decide) (by decide)
    have l024 : f ![s 0, s 2, s 4] = f' ![s 0, s 2, s 3] :=
      hS' 0 2 3 (by decide) (by decide)
    have l034 : f ![s 0, s 3, s 4] = dual (f' ![s 0, s 3, s 4]) :=
      hD' 0 3 4 (by decide) (by decide)
    have l123 : f ![s 1, s 2, s 3] = f' ![s 1, s 2, s 4] :=
      hS' 1 2 4 (by decide) (by decide)
    have l124 : f ![s 1, s 2, s 4] = f' ![s 1, s 2, s 3] :=
      hS' 1 2 3 (by decide) (by decide)
    have l134 : f ![s 1, s 3, s 4] = dual (f' ![s 1, s 3, s 4]) :=
      hD' 1 3 4 (by decide) (by decide)
    have l234 : f ![s 2, s 3, s 4] = dual (f' ![s 2, s 3, s 4]) :=
      hD' 2 3 4 (by decide) (by decide)
    have j0 : j (s ∘ Fin.succAbove 0) = j' (s ∘ Fin.succAbove 0) :=
      hjD 0 (by decide) (by decide)
    have j1 : j (s ∘ Fin.succAbove 1) = j' (s ∘ Fin.succAbove 1) :=
      hjD 1 (by decide) (by decide)
    have j2 : j (s ∘ Fin.succAbove 2) = j' (s ∘ Fin.succAbove 2) :=
      hjD 2 (by decide) (by decide)
    have j3 : j (s ∘ Fin.succAbove 3) = j' (s ∘ Fin.succAbove 4) :=
      hjS 4 (Or.inr rfl)
    have j4 : j (s ∘ Fin.succAbove 4) = j' (s ∘ Fin.succAbove 3) :=
      hjS 3 (Or.inl rfl)
    have e0 : swapFrames D (s 3) (s 4) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 0) = turn23 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e1 : swapFrames D (s 3) (s 4) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 1) = turn23 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e2 : swapFrames D (s 3) (s 4) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 2) = turn23 D (canonicalFrames k J) := by
      simp +decide [swapFrames, hsm.injective.eq_iff]
    have e3 : swapFrames D (s 3) (s 4) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 3) = canonicalFrames k J := hframe 3 (by decide)
    have e4 : swapFrames D (s 3) (s 4) (fun _ => canonicalFrames k J)
        (s ∘ Fin.succAbove 4) = canonicalFrames k J := hframe 4 (by decide)
    cases decide (s ∈ Q) <;>
      simp only [term, posTerm, negTerm, Bool.not_false, Bool.not_true, cond_true, cond_false] <;>
      rw [l012, l013, l014, l023, l024, l034, l123, l124, l134, l234,
        j0, j1, j2, j3, j4, e0, e1, e2, e3, e4]
    · exact fifteenJPos_swap34 _ _ _ _ _ (D _) (D _) (D _)
    · exact fifteenJNeg_swap34 _ _ _ _ _ (D _) (D _) (D _)

end Main

end CraneYetter.Bridge
