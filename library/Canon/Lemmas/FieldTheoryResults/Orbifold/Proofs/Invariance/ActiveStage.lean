/-
Stages of subdivision in a set of tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Stage

/-!
# Stages in a set of tetrahedra

The stage of `DefectTQFT.TetraSystem.exists_stage` subdivides every tetrahedron, so every face at
a position after `d` must be glued.  Here only the tetrahedra of a set are subdivided, and only
they need such faces, glued within the set: the others, free faces among theirs, stay whole.

## Main results

* `FieldTheoryResults.Orbifold.exists_stage_on`: the stage.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] {B : Set W}

variable {Φ : TetraSystem W B → Prop} {T T' : TetraSystem W B} {d : Fin 4}
  {nb : Fin 4 → Fin T.card → Fin T.card} {S A : Finset (Fin T.card)}
  {ι : Fin T.card → Fin 5 → Fin T'.card}

/-- **One tetrahedron more of the set is subdivided.** -/
theorem exists_step_on (h : IsPartialStage T T' d nb S ι)
    (hnb : ∀ j, d < j → ∀ c ∈ A, T.mate (c, j) = some (nb j c, j))
    (hA : ∀ j, d < j → ∀ c ∈ A, nb j c ∈ A) (hSA : S ⊆ A) (hd : 1 ≤ d)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T')
    (hS : S ≠ A) :
    ∃ c ∈ A, c ∉ S ∧ ∃ T'' ι'', IsPartialStage T T'' d nb (insert c S) ι'' ∧ Φ T'' := by
  classical
  have hinv : ∀ j, d < j → ∀ c ∈ A, nb j (nb j c) = c := fun j hj c hc => by
    have := T.mate_symm _ _ (hnb j hj c hc)
    rw [hnb j hj (nb j c) (hA j hj c hc)] at this
    exact (Prod.ext_iff.1 (Option.some_injective _ this)).1
  have hfix : ∀ j, d < j → ∀ c ∈ A, nb j c ≠ c := fun j hj c hc e =>
    T.mate_ne _ ((hnb j hj c hc).trans (by rw [e]))
  have hone : ∀ {j : Fin 4}, d < j → 1 < j := fun hj => lt_of_le_of_lt hd hj
  obtain ⟨c, hcA, hc, hchoice⟩ : ∃ c ∈ A, c ∉ S ∧ ∀ r : Fin T.card × Fin 4, r.1 ∈ S → d < r.2 →
      nb r.2 r.1 ∉ S → ∃ j, d < j ∧ nb j c ∈ S := by
    by_cases hex : ∃ r : Fin T.card × Fin 4, r.1 ∈ S ∧ d < r.2 ∧ nb r.2 r.1 ∉ S
    · obtain ⟨r, hr, hdr, hr'⟩ := hex
      exact ⟨nb r.2 r.1, hA _ hdr _ (hSA hr), hr',
        fun _ _ _ _ => ⟨r.2, hdr, by rwa [hinv _ hdr _ (hSA hr)]⟩⟩
    · obtain ⟨c, hcA, hc⟩ : ∃ c ∈ A, c ∉ S := by
        by_contra hn
        push Not at hn
        exact hS (hSA.antisymm hn)
      exact ⟨c, hcA, hc, fun r hr hdr hr' => absurd ⟨r, hr, hdr, hr'⟩ hex⟩
  set J : Finset (Fin 4) := Finset.univ.filter fun j => d < j ∧ nb j c ∈ S with hJ
  have memJ : ∀ {j}, j ∈ J ↔ d < j ∧ nb j c ∈ S := fun {j} => by simp [-Fin.reduceLast, hJ]
  set P : Finset (Fin 5) := insert (Fin.last 4) (J.map Fin.castSuccEmb) with hP
  have lastP : Fin.last 4 ∈ P := Finset.mem_insert_self _ _
  have castP : ∀ {j : Fin 4}, j.castSucc ∈ P ↔ j ∈ J := fun {j} => by
    simp [-Fin.reduceLast, hP, Fin.castSucc_ne_last]
  have hsub : P ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun p hp => by
    induction p using Fin.lastCases with
    | last => decide
    | cast j =>
      have key : ∀ j : Fin 4, 1 < j → j.castSucc ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
      exact key j (hone (memJ.1 (castP.1 hp)).1)
  let old : Fin 5 → Fin T'.card :=
    Fin.lastCases (ι c (Fin.last 4)) fun j => ι (nb j c) j.castSucc
  have hold : ∀ j : Fin 4, old j.castSucc = ι (nb j c) j.castSucc := fun j => by simp [old]
  have hold' : old (Fin.last 4) = ι c (Fin.last 4) := by simp [-Fin.reduceLast, old]
  have hfc : (c, Fin.last 4) ∈ facets d nb S := last_mem_facets.2 hc
  have hfJ : ∀ {j}, j ∈ J → (nb j c, j.castSucc) ∈ facets d nb S := fun {j} hj =>
    castSucc_mem_facets.2 ⟨(memJ.1 hj).2, Or.inr (by rwa [hinv _ (memJ.1 hj).1 _ hcA])⟩
  -- the tetrahedra of the pattern among the facets
  have hrem : ∀ {x : Fin T.card × Fin 5}, x ∈ facets d nb S →
      (ι x.1 x.2 ∈ old '' ↑P ↔
        x = (c, Fin.last 4) ∨ ∃ j ∈ J, x = (nb j c, j.castSucc)) := by
    intro x hx
    constructor
    · rintro ⟨p, hp, e⟩
      induction p using Fin.lastCases with
      | last => exact Or.inl (h.bijOn.injOn hx hfc (hold' ▸ e).symm)
      | cast j => exact Or.inr ⟨j, castP.1 hp, h.bijOn.injOn hx (hfJ (castP.1 hp))
          (hold j ▸ e).symm⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨_, lastP, hold'⟩
      · exact ⟨_, castP.2 hj, hold j⟩
  have hpat : T'.IsPattern P old := by
    refine ⟨fun p hp q hq e => ?_, fun p hp q hq hpq => ?_⟩
    · induction p using Fin.lastCases with
      | last =>
        induction q using Fin.lastCases with
        | last => rfl
        | cast j =>
          rw [hold', hold] at e
          exact (Prod.ext_iff.1 (h.bijOn.injOn hfc (hfJ (castP.1 hq)) e)).2
      | cast i =>
        induction q using Fin.lastCases with
        | last =>
          rw [hold', hold] at e
          exact (Prod.ext_iff.1 (h.bijOn.injOn (hfJ (castP.1 hp)) hfc e)).2
        | cast j =>
          rw [hold, hold] at e
          exact (Prod.ext_iff.1 (h.bijOn.injOn (hfJ (castP.1 hp)) (hfJ (castP.1 hq)) e)).2
    have outerJ : ∀ {j}, j ∈ J → T'.mate (old (Fin.last 4), place (Fin.last 4) j.castSucc) =
        some (old j.castSucc, place j.castSucc (Fin.last 4)) := fun {j} hj => by
      obtain ⟨hdj, hjS⟩ := memJ.1 hj
      have := h.mate_outer (c, j) (nb j c, j) (hnb j hdj c hcA) fun H => hc H.1
      simpa [-Fin.reduceLast, outerFace, hc, hjS, hold, hold', place_last, place_castSucc_last]
        using this
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last => exact absurd rfl hpq
      | cast j => exact outerJ (castP.1 hq)
    | cast i =>
      induction q using Fin.lastCases with
      | last => exact T'.mate_symm _ _ (outerJ (castP.1 hp))
      | cast j =>
        obtain ⟨hi, hiS⟩ := memJ.1 (castP.1 hp)
        obtain ⟨hj, hjS⟩ := memJ.1 (castP.1 hq)
        have hij : i ≠ j := fun e => hpq (congrArg _ e)
        rw [hold, hold, place_eq_two (hone hi) (hone hj) hij,
          place_eq_two (hone hj) (hone hi) hij.symm]
        exact h.mate_open (nb i c, i) (nb j c, j) hiS hi (by rwa [hinv _ hi _ hcA]) hjS hj
          (by rwa [hinv _ hj _ hcA]) fun e => hij (Prod.ext_iff.1 e).2
  obtain ⟨T'', new, outside, hex, hΦ'⟩ := hmove P lastP hsub T' old hpat hΦ
  let ι'' : Fin T.card → Fin 5 → Fin T''.card :=
    fun x q => if x = c then new q else outside (ι x q)
  have hι : ∀ {x} q, x ≠ c → ι'' x q = outside (ι x q) := fun {x} q hx => by simp [ι'', hx]
  have hι' : ∀ q, ι'' c q = new q := fun q => by simp [-Fin.reduceLast, ι'']
  refine ⟨c, hcA, hc, T'', ι'', ?_, hΦ'⟩
  -- facets after the step
  have hnew : ∀ {q : Fin 4}, (c, q.castSucc) ∈ facets d nb (insert c S) ↔ q.castSucc ∉ P :=
    fun {q} => by
    rw [castSucc_mem_facets, castP, memJ]
    rcases le_or_gt q d with hq | hq
    · simp [-Fin.reduceLast, hq, not_lt.2 hq]
    · simp [-Fin.reduceLast, hq, not_le.2 hq, hfix q hq c hcA]
  have hsame : ∀ {x : Fin T.card × Fin 5}, x.1 ≠ c → x ∈ facets d nb (insert c S) →
      x ∈ facets d nb S ∧ ι x.1 x.2 ∉ old '' ↑P := by
    rintro ⟨x, p⟩ hx hp
    induction p using Fin.lastCases with
    | last =>
      rw [last_mem_facets, Finset.mem_insert, not_or] at hp
      have hf : (x, Fin.last 4) ∈ facets d nb S := last_mem_facets.2 hp.2
      refine ⟨hf, fun hin => ?_⟩
      rcases (hrem hf).1 hin with e | ⟨j, -, e⟩
      · exact hx (Prod.ext_iff.1 e).1
      · exact Fin.castSucc_ne_last j (Prod.ext_iff.1 e).2.symm
    | cast q =>
      rw [castSucc_mem_facets, Finset.mem_insert, Finset.mem_insert, not_or] at hp
      have hxS := hp.1.resolve_left hx
      have hf : (x, q.castSucc) ∈ facets d nb S :=
        castSucc_mem_facets.2 ⟨hxS, hp.2.imp_right And.right⟩
      refine ⟨hf, fun hin => ?_⟩
      rcases (hrem hf).1 hin with e | ⟨j, hj, e⟩
      · exact Fin.castSucc_ne_last q (Prod.ext_iff.1 e).2
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        obtain rfl : q = j := Fin.castSucc_injective _ e₂
        rcases hp.2 with hq | hq
        · exact (memJ.1 hj).1.not_ge hq
        · refine hq.1 ?_
          obtain rfl : x = nb q c := e₁
          exact hinv q (memJ.1 hj).1 c hcA
  have hback : ∀ {x : Fin T.card × Fin 5}, x ∈ facets d nb S → ι x.1 x.2 ∉ old '' ↑P →
      x.1 ≠ c ∧ x ∈ facets d nb (insert c S) := by
    rintro ⟨x, p⟩ hf hnot
    induction p using Fin.lastCases with
    | last =>
      have hx : x ≠ c := by
        rintro rfl
        exact hnot ((hrem hf).2 (Or.inl rfl))
      exact ⟨hx, last_mem_facets.2 (by simp [-Fin.reduceLast, hx, last_mem_facets.1 hf])⟩
    | cast q =>
      obtain ⟨hxS, hq⟩ := castSucc_mem_facets.1 hf
      have hx : x ≠ c := fun e => hc (e ▸ hxS)
      refine ⟨hx, castSucc_mem_facets.2 ⟨Finset.mem_insert_of_mem hxS, ?_⟩⟩
      by_cases hqd : q ≤ d
      · exact Or.inl hqd
      refine Or.inr (by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun e => hnot ((hrem hf).2 (Or.inr ⟨q, ?_, ?_⟩)), hq.resolve_left hqd⟩
        · exact memJ.2 ⟨not_le.1 hqd, by rwa [← e, hinv q (not_le.1 hqd) _ (hSA hxS)]⟩
        · rw [← e, hinv q (not_le.1 hqd) _ (hSA hxS)])
  have hnew' : ∀ {p : Fin 5}, (c, p) ∈ facets d nb (insert c S) → p ∉ P := fun {p} hp => by
    induction p using Fin.lastCases with
    | last => exact absurd (Finset.mem_insert_self c S) (last_mem_facets.1 hp)
    | cast q => exact hnew.1 hp
  refine ⟨⟨fun _ _ => mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- distinct
    rintro ⟨x, p⟩ hp ⟨y, q⟩ hq e
    dsimp only at e
    by_cases hx : x = c <;> by_cases hy : y = c
    · subst hx hy
      rw [hι', hι'] at e
      exact Prod.ext rfl (hex.injOn_new (by simpa using hnew' hp) (by simpa using hnew' hq) e)
    · subst hx
      rw [hι', hι q hy] at e
      exact absurd ⟨p, by simpa using hnew' hp, e⟩
        (hex.bijOn_outside.mapsTo (hsame (x := (y, q)) hy hq).2)
    · subst hy
      rw [hι', hι p hx] at e
      exact absurd ⟨q, by simpa using hnew' hq, e.symm⟩
        (hex.bijOn_outside.mapsTo (hsame (x := (x, p)) hx hp).2)
    · rw [hι p hx, hι q hy] at e
      exact h.bijOn.injOn (hsame hx hp).1 (hsame hy hq).1
        (hex.bijOn_outside.injOn (hsame (x := (x, p)) hx hp).2 (hsame (x := (y, q)) hy hq).2 e)
  · -- all
    rintro t -
    by_cases ht : t ∈ new '' ↑Pᶜ
    · obtain ⟨p, hp, rfl⟩ := ht
      rw [Finset.mem_coe, Finset.mem_compl] at hp
      refine ⟨(c, p), ?_, hι' p⟩
      induction p using Fin.lastCases with
      | last => exact absurd lastP hp
      | cast q => exact hnew.2 hp
    · obtain ⟨s, hs, rfl⟩ := hex.bijOn_outside.surjOn ht
      obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn (mem_univ s)
      exact ⟨x, (hback hx hs).2, hι x.2 (hback hx hs).1⟩
  · -- faces before
    intro x y hxy hn
    have hT := h.mate_outer x y hxy fun H =>
      hn ⟨Finset.mem_insert_of_mem H.1, Finset.mem_insert_of_mem H.2.1, H.2.2⟩
    -- a face off the pattern stays
    have hstay : ∀ x y : Fin T.card × Fin 4, T.mate x = some y → x.1 ≠ c →
        ¬(x.1 ∈ insert c S ∧ y.1 ∈ insert c S ∧ d < x.2) →
        (outerFace S ι x).1 ∉ old '' ↑P ∧ outerFace (insert c S) ι'' x =
          (outside (outerFace S ι x).1, (outerFace S ι x).2) := by
      intro x y hxy hx hn
      by_cases hxS : x.1 ∈ S
      · have hf : (x.1, x.2.castSucc) ∈ facets d nb (insert c S) := by
          refine castSucc_mem_facets.2 ⟨Finset.mem_insert_of_mem hxS, ?_⟩
          rcases le_or_gt x.2 d with hq | hq
          · exact Or.inl hq
          · refine Or.inr fun hy => hn ⟨Finset.mem_insert_of_mem hxS, ?_, hq⟩
            obtain rfl : y = (nb x.2 x.1, x.2) :=
              Option.some_injective _ (hxy.symm.trans (hnb x.2 hq x.1 (hSA hxS)))
            exact hy
        simpa [-Fin.reduceLast, outerFace, hxS, hι _ hx] using (hsame hx hf).2
      · have hf : (x.1, Fin.last 4) ∈ facets d nb (insert c S) :=
          last_mem_facets.2 (by simp [-Fin.reduceLast, hx, hxS])
        simpa [-Fin.reduceLast, outerFace, hxS, hx, hι _ hx] using (hsame hx hf).2
    -- a face of the tetrahedron passes to its cone
    have hturn : ∀ x y : Fin T.card × Fin 4, T.mate x = some y → x.1 = c →
        ¬(x.1 ∈ insert c S ∧ y.1 ∈ insert c S ∧ d < x.2) → x.2.castSucc ∉ P ∧
        outerFace S ι x = (old (Fin.last 4), place (Fin.last 4) x.2.castSucc) ∧
        outerFace (insert c S) ι'' x =
          (new x.2.castSucc, place x.2.castSucc (Fin.last 4)) := by
      intro x y hxy hx hn
      refine ⟨fun hin => ?_, ?_, ?_⟩
      · obtain ⟨hdj, hjS⟩ := memJ.1 (castP.1 hin)
        obtain rfl : y = (nb x.2 x.1, x.2) :=
          Option.some_injective _ (hxy.symm.trans (hnb x.2 hdj x.1 (hx.symm ▸ hcA)))
        exact hn ⟨hx ▸ Finset.mem_insert_self c S, Finset.mem_insert_of_mem (hx ▸ hjS), hdj⟩
      · simp [-Fin.reduceLast, outerFace, hx, hc, hold', place_last]
      · simp [-Fin.reduceLast, outerFace, hx, hι', place_castSucc_last]
    have hn' : ¬(y.1 ∈ insert c S ∧ x.1 ∈ insert c S ∧ d < y.2) := fun H => by
      refine hn ⟨H.2.1, H.1, ?_⟩
      have := hnb y.2 H.2.2 y.1 (Finset.insert_subset hcA hSA H.1)
      rw [T.mate_symm _ _ hxy] at this
      exact (Prod.ext_iff.1 (Option.some_injective _ this)).2 ▸ H.2.2
    by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
    · obtain ⟨hxP, hx₁, hx₂⟩ := hturn x y hxy hx hn
      obtain ⟨hyP, hy₁, hy₂⟩ := hturn y x (T.mate_symm _ _ hxy) hy hn'
      rw [hx₁, hy₁] at hT
      rw [hx₂, hy₂]
      exact hex.mate_outer_outer _ lastP _ hxP _ lastP _ hyP hT
    · obtain ⟨hxP, hx₁, hx₂⟩ := hturn x y hxy hx hn
      obtain ⟨hys, hy₂⟩ := hstay y x (T.mate_symm _ _ hxy) hy hn'
      rw [hx₁] at hT
      rw [hx₂, hy₂]
      exact hex.mate_outer _ lastP _ hxP _ _ hys hT
    · obtain ⟨hxs, hx₂⟩ := hstay x y hxy hx hn
      obtain ⟨hyP, hy₁, hy₂⟩ := hturn y x (T.mate_symm _ _ hxy) hy hn'
      rw [hy₁] at hT
      rw [hx₂, hy₂]
      exact T''.mate_symm _ _ (hex.mate_outer _ lastP _ hyP _ _ hxs (T'.mate_symm _ _ hT))
    · obtain ⟨hxs, hx₂⟩ := hstay x y hxy hx hn
      obtain ⟨hys, hy₂⟩ := hstay y x (T.mate_symm _ _ hxy) hy hn'
      rw [hx₂, hy₂]
      exact hex.mate_outside _ _ _ _ hxs hys hT
  · -- around a centre
    intro x p q hpq hp hq
    by_cases hx : x = c
    · subst hx
      rw [hι', hι']
      exact hex.mate_new _ (hnew' hp) _ (hnew' hq) fun e => hpq (Fin.castSucc_injective _ e)
    · rw [hι _ hx, hι _ hx]
      exact hex.mate_outside _ _ _ _ (hsame hx hp).2 (hsame hx hq).2
        (h.mate_inner x p q hpq (hsame hx hp).1 (hsame hx hq).1)
  · -- across a position after `d`
    intro x hx j hj hy k hk
    have hlow : ∀ z, z ∈ insert c S → z ≠ c → ι z k.castSucc ∉ old '' ↑P := fun z hz hzc =>
      (hsame (x := (z, k.castSucc)) hzc (castSucc_mem_facets.2 ⟨hz, Or.inl hk⟩)).2
    have hkP : k.castSucc ∉ P := fun hin => (memJ.1 (castP.1 hin)).1.not_ge hk
    have across : nb j c ∈ S → T''.mate (new k.castSucc, place k.castSucc j.castSucc) =
        some (outside (ι (nb j c) k.castSucc), place k.castSucc j.castSucc) := fun hjS => by
      have hjk : j ≠ k := fun e => (e ▸ hj).not_ge hk
      have hjJ : j ∈ J := memJ.2 ⟨hj, hjS⟩
      refine hex.mate_outer _ (castP.2 hjJ) _ hkP _ _
        (hlow _ (Finset.mem_insert_of_mem hjS) (hfix j hj c hcA)) ?_
      rw [hold]
      exact h.mate_inner _ j k hjk (hfJ hjJ) (castSucc_mem_facets.2 ⟨hjS, Or.inl hk⟩)
    by_cases hxc : x = c
    · subst hxc
      rw [hι', hι _ (hfix j hj x hcA)]
      exact across (Finset.mem_of_mem_insert_of_ne hy (hfix j hj x hcA))
    · have hxS : x ∈ S := Finset.mem_of_mem_insert_of_ne hx hxc
      by_cases hyc : nb j x = c
      · have hxe : nb j c = x := hyc ▸ hinv j hj x (hSA hxS)
        rw [hyc, hι', hι _ hxc]
        have := T''.mate_symm _ _ (across (hxe.symm ▸ hxS))
        rwa [hxe] at this
      · rw [hι _ hxc, hι _ hyc]
        exact hex.mate_outside _ _ _ _ (hlow x hx hxc) (hlow _ hy hyc)
          (h.mate_across x hxS j hj (Finset.mem_of_mem_insert_of_ne hy hyc) k hk)
  · -- waiting cones
    intro x x' hx hdx hx₁ hx' hdx' hx₁' hne
    rw [Finset.mem_insert, not_or] at hx₁ hx₁'
    have wait : ∀ {x : Fin T.card × Fin 4}, x.1 ∈ insert c S → d < x.2 →
        nb x.2 x.1 ≠ c → nb x.2 x.1 ∉ S → x.1 ≠ c → x.1 ∈ S ∧
        ι x.1 x.2.castSucc ∉ old '' ↑P := fun {x} hx hdx h₁ h₂ hxc =>
      ⟨Finset.mem_of_mem_insert_of_ne hx hxc, (hsame (x := (x.1, x.2.castSucc)) hxc
        (castSucc_mem_facets.2 ⟨hx, Or.inr (by simp [-Fin.reduceLast, h₁, h₂])⟩)).2⟩
    have mixed : ∀ {x x' : Fin T.card × Fin 4}, x.1 = c → d < x.2 → nb x.2 x.1 ∉ S →
        x'.1 ≠ c → x'.1 ∈ S → d < x'.2 → nb x'.2 x'.1 ∉ S → nb x'.2 x'.1 ≠ c →
        ι x'.1 x'.2.castSucc ∉ old '' ↑P →
        T''.mate (new x.2.castSucc, 2) = some (outside (ι x'.1 x'.2.castSucc), 2) := by
      intro x x' hxc hdx hxS hxc' hxS' hdx' hnS hnc hnot
      obtain ⟨j, hj, hjS⟩ := hchoice x' hxS' hdx' hnS
      have hjJ : j ∈ J := memJ.2 ⟨hj, hjS⟩
      have hxP : x.2.castSucc ∉ P := fun hin => hxS (hxc ▸ (memJ.1 (castP.1 hin)).2)
      have hjx : j ≠ x.2 := fun e => hxS (hxc ▸ e ▸ hjS)
      have hold₂ : T'.mate (old j.castSucc, place j.castSucc x.2.castSucc) =
          some (ι x'.1 x'.2.castSucc, 2) := by
        rw [hold, place_eq_two (hone hj) (hone hdx) hjx]
        refine h.mate_open (nb j c, j) x' hjS hj (by rwa [hinv _ hj _ hcA]) hxS' hdx' hnS ?_
        intro e
        rw [← e] at hnc
        exact hnc (hinv _ hj c hcA)
      have := hex.mate_outer _ (castP.2 hjJ) _ hxP _ _ hnot hold₂
      rwa [place_eq_two (hone hdx) (hone hj) hjx.symm] at this
    by_cases hxc : x.1 = c <;> by_cases hxc' : x'.1 = c
    · have hpq : x.2 ≠ x'.2 := fun e => hne (Prod.ext (hxc.trans hxc'.symm) e)
      have hp : (c, x.2.castSucc) ∈ facets d nb (insert c S) :=
        castSucc_mem_facets.2 ⟨Finset.mem_insert_self c S, Or.inr (by
          rw [Finset.mem_insert, not_or]; rwa [hxc] at hx₁)⟩
      have hp' : (c, x'.2.castSucc) ∈ facets d nb (insert c S) :=
        castSucc_mem_facets.2 ⟨Finset.mem_insert_self c S, Or.inr (by
          rw [Finset.mem_insert, not_or]; rwa [hxc'] at hx₁')⟩
      rw [hxc, hxc', hι', hι']
      have := hex.mate_new _ (hnew' hp) _ (hnew' hp') fun e => hpq (Fin.castSucc_injective _ e)
      rwa [place_eq_two (hone hdx) (hone hdx') hpq,
        place_eq_two (hone hdx') (hone hdx) hpq.symm] at this
    · obtain ⟨hS', hn'⟩ := wait hx' hdx' hx₁'.1 hx₁'.2 hxc'
      rw [hι _ hxc', hxc, hι']
      exact mixed hxc hdx hx₁.2 hxc' hS' hdx' hx₁'.2 hx₁'.1 hn'
    · obtain ⟨hS₀, hn₀⟩ := wait hx hdx hx₁.1 hx₁.2 hxc
      rw [hι _ hxc, hxc', hι']
      exact T''.mate_symm _ _ (mixed hxc' hdx' hx₁'.2 hxc hS₀ hdx hx₁.2 hx₁.1 hn₀)
    · obtain ⟨hS₀, hn₀⟩ := wait hx hdx hx₁.1 hx₁.2 hxc
      obtain ⟨hS', hn'⟩ := wait hx' hdx' hx₁'.1 hx₁'.2 hxc'
      rw [hι _ hxc, hι _ hxc']
      exact hex.mate_outside _ _ _ _ hn₀ hn'
        (h.mate_open x x' hS₀ hdx hx₁.2 hS' hdx' hx₁'.2 hne)

/-- **A stage of the subdivision in a set of tetrahedra.**  The set is kept by the gluings at
the positions after `d`, which keep their position there: its tetrahedra give way to the cones on
their faces at the positions up to `d`, and the others stay. -/
theorem exists_stage_on {Φ : TetraSystem W B → Prop} {T : TetraSystem W B} {d : Fin 4}
    {nb : Fin 4 → Fin T.card → Fin T.card} (A : Finset (Fin T.card))
    (hnb : ∀ j, d < j → ∀ c ∈ A, T.mate (c, j) = some (nb j c, j))
    (hA : ∀ j, d < j → ∀ c ∈ A, nb j c ∈ A) (hd : 1 ≤ d)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ T' ι, IsPartialStage T T' d nb A ι ∧ Φ T' := by
  have grow : ∀ r : ℕ, ∀ (S : Finset (Fin T.card)) (T' : TetraSystem W B)
      (ι : Fin T.card → Fin 5 → Fin T'.card), (A \ S).card = r → S ⊆ A →
        IsPartialStage T T' d nb S ι → Φ T' →
          ∃ T'' ι'', IsPartialStage T T'' d nb A ι'' ∧ Φ T'' := by
    intro r
    induction r with
    | zero =>
      intro S T' ι hr hSA h hΦ'
      obtain rfl : S = A := hSA.antisymm (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.card_eq_zero.1 hr))
      exact ⟨T', ι, h, hΦ'⟩
    | succ r ih =>
      intro S T' ι hr hSA h hΦ'
      obtain ⟨c, hcA, hc, T'', ι'', h'', hΦ''⟩ :=
        exists_step_on h hnb hA hSA hd hmove hΦ' fun e => by simp [e] at hr
      refine ih (insert c S) T'' ι'' ?_ (Finset.insert_subset hcA hSA) h'' hΦ''
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hcA, hc⟩), hr]
      rfl
  exact grow _ ∅ T _ rfl (Finset.empty_subset A) (isPartialStage_empty T d nb) hΦ

end FieldTheoryResults.Orbifold

end
