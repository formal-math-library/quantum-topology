/-
Flat tangles capped by an arc between two neighbouring ends.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRelations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube

/-!
# Tangles capped by an arc

A compact connected set above a strip that touches it in two neighbouring ends, together with
straight segments over the other ends, realises the cap at these ends.  Stacked on tangles of the
strip and moved back into the strip it gives tangles of the composites, with straight tails over
the other ends.

## Main results

* `Canon.Skein.BoxAlgebra.isPlanarTangle_capAt`;
* `Canon.Skein.BoxAlgebra.exists_cappedTangle`.
-/

noncomputable section

open Set Function Sum
open scoped Topology

namespace Canon.Skein.BoxAlgebra

open Canon (PlanarMatching)
open Canon.PlanarMatching (capAt)
open Canon.Skein (IsPlanarTangle stripEnd axisAffine)
open LineKink (Space)
open TailEnds (stripTails)

variable {m n c : ℕ} {x₀ : Fin m → ℝ} {x : Fin (n + 2) → ℝ} {i : Fin (n + 1)}
  {K : Set (ℝ × ℝ)} {Y : ℝ}

/-- The positions of the ends beside the cap. -/
def besideCap (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) (j : Fin n) : ℝ := x (PlanarMatching.skipEquiv i (inr j))

/-- The positions beside a cap are distinct. -/
lemma injective_besideCap (hx : Injective x) : Injective (besideCap x i) :=
  hx.comp ((PlanarMatching.skipEquiv i).injective.comp inr_injective)

/-- **An arc and segments realise the cap.** -/
theorem isPlanarTangle_capAt (hx : Injective x) (hKc : IsCompact K) (hK : IsPreconnected K)
    (h₀ : (x i.castSucc, 1) ∈ K) (h₁ : (x i.succ, 1) ∈ K) (hY : 1 < Y)
    (hlev : ∀ p ∈ K, p.2 ∈ Ico 1 Y ∧ (p.2 = 1 → p.1 = x i.castSucc ∨ p.1 = x i.succ))
    (hav : ∀ j, ∀ p ∈ K, p.1 ≠ besideCap x i j) :
    IsPlanarTangle x (besideCap x i) 1 Y
      (K ∪ ⋃ j, {besideCap x i j} ×ˢ Icc 1 Y) (capAt i) 0 := by
  let seg : Fin n → Set (ℝ × ℝ) := fun j => {besideCap x i j} ×ˢ Icc 1 Y
  let P : Fin (n + 2) ⊕ Fin n → Set (ℝ × ℝ) :=
    Sum.elim (fun b => Sum.elim (fun _ => K) seg ((PlanarMatching.skipEquiv i).symm b)) seg
  have hpre : PlanarMatching.skipEquiv i (inl 0) = i.castSucc ∧ PlanarMatching.skipEquiv i (inl 1) = i.succ :=
    ⟨Fin.ext (by simp), Fin.ext (by simp)⟩
  have hP : ∀ v, P (inl (PlanarMatching.skipEquiv i v)) = Sum.elim (fun _ => K) seg v := fun v => by
    simp [P]
  have hseg : ∀ j, IsCompact (seg j) ∧ IsConnected (seg j) ∧
      ∀ p ∈ seg j, p.2 ∈ Icc 1 Y ∧ (p.2 = 1 ∨ p.2 = Y →
        p = (besideCap x i j, 1) ∨ p = (besideCap x i j, Y)) := fun j => by
    refine ⟨isCompact_singleton.prod isCompact_Icc,
      isConnected_singleton.prod (isConnected_Icc hY.le), ?_⟩
    rintro ⟨p, q⟩ ⟨rfl, hq⟩
    exact ⟨hq, fun h => h.imp (fun e => Prod.ext rfl e) fun e => Prod.ext rfl e⟩
  have hsd : ∀ j j', j ≠ j' → Disjoint (seg j) (seg j') := fun j j' h =>
    Set.disjoint_left.2 fun p hp hp' => h (injective_besideCap hx (hp.1.symm.trans hp'.1))
  have hKd : ∀ j, Disjoint K (seg j) := fun j =>
    Set.disjoint_left.2 fun p hp hp' => hav j p hp hp'.1
  refine ⟨⟨P, fun o => o.elim0, ?_, fun z => ?_, fun o => o.elim0, ?_, fun _ o => o.elim0,
    fun o => o.elim0⟩⟩
  · refine Subset.antisymm (subset_union_of_subset_left (union_subset ?_ ?_) _)
      (union_subset (iUnion_subset ?_) (iUnion_subset fun o => o.elim0))
    · exact subset_iUnion_of_subset (inl (PlanarMatching.skipEquiv i (inl 0))) (hP (inl 0)).ge
    · exact iUnion_subset fun j => subset_iUnion_of_subset (inr j) subset_rfl
    · rintro (b | j)
      · obtain ⟨v, rfl⟩ := (PlanarMatching.skipEquiv i).surjective b
        rw [hP]
        rcases v with s | j
        exacts [subset_union_left, (subset_iUnion seg j).trans subset_union_right]
      · exact (subset_iUnion seg j).trans subset_union_right
  · rcases z with b | j
    · obtain ⟨v, rfl⟩ := (PlanarMatching.skipEquiv i).surjective b
      rw [hP]
      rcases v with s | j
      · have hm : (x (PlanarMatching.skipEquiv i (inl s)), 1) ∈ K := by
          fin_cases s
          exacts [(congrArg x hpre.1).symm ▸ h₀, (congrArg x hpre.2).symm ▸ h₁]
        refine ⟨hKc, ⟨⟨_, h₀⟩, hK⟩, hm, ?_, fun p hp => ⟨Ico_subset_Icc_self (hlev p hp).1, ?_⟩⟩
        · rw [capAt, PlanarMatching.insertCap_partner_inl, hP]
          rfl
        · rintro (h | h)
          · have h2 : p.1 = x (PlanarMatching.skipEquiv i (inl 0)) ∨ p.1 = x (PlanarMatching.skipEquiv i (inl 1)) := by
              rw [hpre.1, hpre.2]
              exact (hlev p hp).2 h
            rw [capAt, PlanarMatching.insertCap_partner_inl]
            simp only [stripEnd, Sum.elim_inl]
            fin_cases s
            · exact h2.imp (fun e => Prod.ext e h) fun e => Prod.ext e h
            · exact h2.symm.imp (fun e => Prod.ext e h) fun e => Prod.ext e h
          · exact absurd h (hlev p hp).1.2.ne
      · obtain ⟨hc, hcon, hs⟩ := hseg j
        refine ⟨hc, hcon, ⟨rfl, left_mem_Icc.2 hY.le⟩, ?_, fun p hp => ?_⟩
        · rw [PlanarMatching.capAt_partner_skip]
          rfl
        · rw [PlanarMatching.capAt_partner_skip]
          exact hs p hp
    · obtain ⟨hc, hcon, hs⟩ := hseg j
      refine ⟨hc, hcon, ⟨rfl, right_mem_Icc.2 hY.le⟩, ?_, fun p hp => ?_⟩
      · rw [PlanarMatching.capAt_partner_inr, hP]
        rfl
      · rw [PlanarMatching.capAt_partner_inr]
        exact ⟨(hs p hp).1, fun h => ((hs p hp).2 h).symm⟩
  · intro z w h1 h2
    have key : ∀ v : Fin 2 ⊕ Fin n, ∀ j : Fin n, v ≠ inr j →
        Disjoint (Sum.elim (fun _ => K) seg v) (seg j) := by
      rintro (s | j') j h
      exacts [hKd j, hsd j' j fun e => h (by rw [e])]
    rcases z with b | j <;> rcases w with b' | j'
    · obtain ⟨v, rfl⟩ := (PlanarMatching.skipEquiv i).surjective b
      obtain ⟨v', rfl⟩ := (PlanarMatching.skipEquiv i).surjective b'
      rw [hP, hP]
      rcases v with s | j <;> rcases v' with s' | j'
      · exfalso
        rw [capAt, PlanarMatching.insertCap_partner_inl] at h2
        have : ∀ s s' : Fin 2, s' = s ∨ s' = s.rev := by decide
        rcases this s s' with rfl | rfl
        exacts [h1 rfl, h2 rfl]
      · exact hKd j'
      · exact (hKd j).symm
      · exact hsd j j' fun e => h1 (by rw [e])
    · obtain ⟨v, rfl⟩ := (PlanarMatching.skipEquiv i).surjective b
      rw [hP]
      refine key v j' fun e => h2 ?_
      rw [e, PlanarMatching.capAt_partner_skip]
    · obtain ⟨v, rfl⟩ := (PlanarMatching.skipEquiv i).surjective b'
      rw [hP]
      refine (key v j fun e => h2 ?_).symm
      rw [e, PlanarMatching.capAt_partner_inr]
    · exact hsd j j' fun e => h1 (by rw [e])

/-- The height in the capped picture of a height in the strip. -/
def unsqueeze (Y y : ℝ) : ℝ := ((Y + 1) * y + (Y - 1)) / 2

/-- The flat points of the capped picture, moved into the strip, are those of the coordinates
after a scaling and a translation. -/
lemma axisAffine_flatPt (Y : ℝ) (w : ℝ × ℝ) :
    axisAffine ![1, (Y + 1) / 2, 1] !₂[0, (Y - 1) / 2, 0] (flatPt w) =
      flatPt (w.1, unsqueeze Y w.2) := by
  ext k
  fin_cases k <;> simp [axisAffine, flatPt, Encircling.graphPt, unsqueeze]
  ring

/-- **Capped tangles.**  An arc over two neighbouring ends of a strip, compact and connected,
gives with a tangle `T` of the strip a tangle of the composite with the cap in the strip, such
that with straight tails it is `T`, the arc and the straight tails beside the arc, read in the
height of the capped picture. -/
theorem exists_cappedTangle (hx : Injective x) (hKc : IsCompact K) (hK : IsPreconnected K)
    (h₀ : (x i.castSucc, 1) ∈ K) (h₁ : (x i.succ, 1) ∈ K) (hY : 1 < Y)
    (hlev : ∀ p ∈ K, p.2 ∈ Ico 1 Y ∧ (p.2 = 1 → p.1 = x i.castSucc ∨ p.1 = x i.succ))
    (hav : ∀ j, ∀ p ∈ K, p.1 ≠ besideCap x i j)
    {T : Set (ℝ × ℝ)} {D : PlanarMatching m (n + 2)}
    (hT : IsPlanarTangle x₀ x (-1) 1 T D c) :
    ∃ T' : Set (ℝ × ℝ),
      IsPlanarTangle x₀ (besideCap x i) (-1) 1 T' (D.comp (capAt i))
        (c + 0 + PlanarMatching.loopCount D (capAt i)) ∧
      (∀ w ∈ T', (∃ z ∈ T, z.1 = w.1) ∨ (∃ z ∈ K, z.1 = w.1) ∨ ∃ j, besideCap x i j = w.1) ∧
      ∀ w : ℝ × ℝ, w ∈ T' ∪ stripTails x₀ (besideCap x i) ↔
        (w.1, unsqueeze Y w.2) ∈ T ∪ K ∪ stripTails x₀ (besideCap x i) := by
  let seg : Set (ℝ × ℝ) := K ∪ ⋃ j, {besideCap x i j} ×ˢ Icc 1 Y
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (2 * p.2 + 1 - Y) / (Y + 1))
  have hY0 : (0 : ℝ) < Y + 1 := by linarith
  have hf₁ : ∀ w : ℝ × ℝ, f (w.1, unsqueeze Y w.2) = w := fun w => by
    refine Prod.ext rfl ?_
    simp only [f, unsqueeze]
    field_simp
    ring
  have hf₂ : ∀ p : ℝ × ℝ, ((f p).1, unsqueeze Y (f p).2) = p := fun p => by
    refine Prod.ext rfl ?_
    simp only [f, unsqueeze]
    field_simp
    ring
  have hst := IsPlanarTangle.stack (by norm_num : (-1 : ℝ) < 1) hY hx hT
    (isPlanarTangle_capAt hx hKc hK h₀ h₁ hY hlev hav)
  have hlevel : f = fun p => (p.1, (2 * p.2 + 1 - Y) / (Y + 1)) := rfl
  have himg := hst.image (f := f) (x' := x₀) (y' := besideCap x i) (a' := -1) (b' := 1)
    (by rw [hlevel]; fun_prop)
    (fun p q h => by rw [← hf₂ p, h, hf₂])
    (fun l => by simp only [f]; congr 1; field_simp; ring)
    (fun j => by simp only [f]; congr 1; field_simp; ring)
    fun p hp => by
      simp only [f]
      refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
      · rw [le_div_iff₀ hY0]; linarith [hp.1]
      · rw [div_le_iff₀ hY0]; linarith [hp.2]
      · rw [div_eq_iff hY0.ne'] at h; linarith
      · rw [div_eq_iff hY0.ne'] at h; linarith
  refine ⟨_, himg, ?_, fun w => ?_⟩
  · rintro _ ⟨p, hp | hp | hp, rfl⟩
    · exact .inl ⟨p, hp, rfl⟩
    · exact .inr (.inl ⟨p, hp, rfl⟩)
    · obtain ⟨j, hj, -⟩ := mem_iUnion.1 hp
      exact .inr (.inr ⟨j, hj.symm⟩)
  · have hmem : ∀ s : Set (ℝ × ℝ), w ∈ f '' s ↔ (w.1, unsqueeze Y w.2) ∈ s := fun s => by
      refine ⟨?_, fun h => ⟨_, h, hf₁ w⟩⟩
      rintro ⟨p, hp, rfl⟩
      rwa [hf₂]
    have hlow : w.2 ≤ -1 ↔ unsqueeze Y w.2 ≤ -1 := by
      simp only [unsqueeze, div_le_iff₀ (two_pos (α := ℝ))]
      constructor <;> intro h <;> nlinarith
    have hhigh : 1 ≤ w.2 ↔ Y ≤ unsqueeze Y w.2 := by
      simp only [unsqueeze, le_div_iff₀ (two_pos (α := ℝ))]
      constructor <;> intro h <;> nlinarith
    rw [mem_union, hmem]
    generalize unsqueeze Y w.2 = u at hlow hhigh ⊢
    simp only [stripTails, mem_union, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff,
      mem_Icc, hlow, hhigh]
    constructor
    · rintro ((h | h | ⟨j, hj, hj', -⟩) | h | ⟨h, hj⟩)
      exacts [.inl (.inl h), .inl (.inr h), .inr (.inr ⟨hj', j, hj⟩), .inr (.inl h),
        .inr (.inr ⟨hY.le.trans h, hj⟩)]
    · rintro ((h | h) | h | ⟨h, j, hj⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inr (.inl h)
      · rcases le_or_gt Y u with hu | hu
        exacts [.inr (.inr ⟨hu, j, hj⟩), .inl (.inr (.inr ⟨j, hj, h, hu.le⟩))]

end Canon.Skein.BoxAlgebra

end
