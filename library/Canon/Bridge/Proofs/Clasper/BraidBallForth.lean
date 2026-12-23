/-
From the insertion of a braid to the replacement of straight strands by a braid in a ball, after
Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Bridge.Proofs.Clasper.BraidBallEnd
import Canon.Bridge.Proofs.Clasper.BraidBallRelink
import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Clasper.PureBraidEquivalence
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Representative
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Clasper.PureBraid
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeEquivalence

/-!
# An insertion is a replacement in a ball

If two links are related by the insertion of a braid of a term of the lower central series, then
the converted links are related by a replacement of straight strands in a ball by that braid.
The inserted strands, continued by straight ones beyond the box, are smooth as the second link
follows the first there; so they can be put into the first link, and a deformation of the strands
leads to the sliding strands of a word.

## Main results

* `Clasper.Link.PEquivalentUpToIsotopy.isPkPrimeEquivalent`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

open Canon.BraidWord (SeesBraidIn IsStrands box componentSet)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

namespace BraidBall

variable {n : ℕ}

omit [TopologicalSpace M] [T2Space M] in
/-- In the coordinates of a chart of the cylinder the points of paths in the plane make up the
lifted strands. -/
theorem image_paths {i e : (EuclideanSpace ℝ (Fin 3)) → M}
    (he : ∀ p ∈ Braid.braidBox n, e !₂[widen n (p 0), p 1, p 2] = i p) {f : Fin n → ℝ → ℂ}
    (hf : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      -1 / 2 < (f k s).re ∧ (f k s).re < n - 1 / 2 ∧ |(f k s).im| < 1) :
    i '' {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(f k s).re, (f k s).im, 1 - s]} =
      e '' ⋃ k, lift (fun k z => f k (1 - z)) k '' Icc 0 1 := by
  have key : ∀ k s, s ∈ Icc (0 : ℝ) 1 →
      i !₂[(f k s).re, (f k s).im, 1 - s] = e (lift (fun k z => f k (1 - z)) k (1 - s)) := by
    intro k s hs
    obtain ⟨h₀, h₁, h₂⟩ := hf k s hs
    rw [abs_lt] at h₂
    have hmem : (!₂[(f k s).re, (f k s).im, 1 - s] : (EuclideanSpace ℝ (Fin 3))) ∈ Braid.braidBox n
        := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [hs.1, hs.2]
    rw [← he _ hmem]
    simp [lift]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨k, s, h0, h1, rfl⟩, rfl⟩
    rw [key k s ⟨h0, h1⟩]
    exact mem_image_of_mem e (mem_iUnion.2 ⟨k, 1 - s, ⟨by linarith, by linarith⟩, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hv
    refine ⟨_, ⟨k, 1 - z, by linarith [hz.2], by linarith [hz.1], rfl⟩, ?_⟩
    rw [key k (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩, sub_sub_cancel]

/-- The weight of a deformation and the height of a point, eased at both ends. -/
def ease (u z : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * z + Real.smoothTransition u * Real.smoothTransition z

/-- The eased height is smooth. -/
theorem contDiff_ease : ContDiff ℝ ∞ fun x : ℝ × ℝ => ease x.1 x.2 :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (Real.smoothTransition.contDiff.comp contDiff_snd))

/-- The eased height leaves the box where the height does and stays in it where that does. -/
theorem ease_mem (u : ℝ) {z : ℝ} :
    (z ∉ Ioo (0 : ℝ) 1 → ease u z ∉ Ioo (0 : ℝ) 1) ∧
      (z ∈ Icc (0 : ℝ) 1 → ease u z ∈ Icc (0 : ℝ) 1) := by
  have h₀ := Real.smoothTransition.nonneg u
  have h₁ := Real.smoothTransition.le_one u
  have k₀ := Real.smoothTransition.nonneg z
  have k₁ := Real.smoothTransition.le_one z
  constructor
  · intro hz
    simp only [mem_Ioo, not_and_or, not_lt] at hz ⊢
    rcases hz with hz | hz
    · left
      simp [ease, Real.smoothTransition.zero_of_nonpos hz]
      nlinarith
    · right
      simp [ease, Real.smoothTransition.one_of_one_le hz]
      nlinarith
  · rintro ⟨z₀, z₁⟩
    constructor <;> simp only [ease] <;> nlinarith

/-- The lifted inserted strands, continued straight, are isotopic in the link to the strands of a
word to which the paths deform. -/
theorem isIsotopic_relinkLink_word {e : (EuclideanSpace ℝ (Fin 3)) → M} {L : Canon.ProperLink J M c
    a}
    (h : SeesBraidIn e ([] : Canon.BraidWord n) L) {w : List (Fin (n - 1) × Bool)}
    (hsp : Braid.strandPerm w = 1) {Γ : ℝ → Fin n → ℝ → ℂ}
    (hΓ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hend : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = (k.val : ℂ))
    (hinj : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective fun k => Γ v k s)
    (hbox : ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ k,
      -1 / 2 < (Γ v k s).re ∧ (Γ v k s).re < n - 1 / 2 ∧ |(Γ v k s).im| < 1)
    (h0 : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Γ 0 k s = Braid.strand w k ((w.length : ℝ) * s))
    {f : Fin n → ℝ → ℂ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hf₁ : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, f k z = Γ 1 k (1 - z))
    (hf₀ : ∀ k, ∀ z ∉ Ioo (0 : ℝ) 1, f k z = (k.val : ℂ))
    (hP : IsStrands (lift f)) (hQ : IsStrands (Canon.BraidWord.strand w)) :
    (h.relinkLink hP).IsIsotopic (h.relinkLink hQ) := by
  have hρ : ∀ z : ℝ, 1 - Real.smoothTransition z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨by linarith [Real.smoothTransition.le_one z], by linarith [Real.smoothTransition.nonneg z]⟩
  have hρend : ∀ z ∉ Ioo (0 : ℝ) 1,
      1 - Real.smoothTransition z = 0 ∨ 1 - Real.smoothTransition z = 1 := fun z hz => by
    simp only [mem_Ioo, not_and_or, not_lt] at hz
    rcases hz with hz | hz
    · exact Or.inr (by simp [Real.smoothTransition.zero_of_nonpos hz])
    · exact Or.inl (by simp [Real.smoothTransition.one_of_one_le hz])
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- the three deformations and the links between them
  set f₁ : Fin n → ℝ → ℂ := fun k z => Γ 1 k (1 - Real.smoothTransition z) with hf₁def
  set f₂ : Fin n → ℝ → ℂ := fun k z =>
    Braid.strand w k ((w.length : ℝ) * (1 - Real.smoothTransition z)) with hf₂def
  have hS₁ : IsStrands (lift f₁) := isStrands_lift
    (fun k => ((hΓ k).comp (contDiff_const.prodMk (contDiff_const.sub hσ))))
    (fun k z hz => by
      rcases hρend z hz with e' | e' <;> simp only [hf₁def, e', hend 1 (by simp) k])
    (fun k z _ => hbox 1 (by simp) _ (hρ z) k) fun z _ => hinj 1 (by simp) _ (hρ z)
  have hS₂ : IsStrands (lift f₂) := isStrands_lift
    (fun k => (Braid.contDiff_strand w k).comp (contDiff_const.mul (contDiff_const.sub hσ)))
    (fun k z hz => by
      show Braid.strand w k _ = _
      rw [← h0 k _ (hρ z)]
      rcases hρend z hz with e' | e' <;> simp only [e', hend 0 (by simp) k])
    (fun k z _ => by
      simp only [← h0 k _ (hρ z), hf₂def]
      exact hbox 0 (by simp) _ (hρ z) k)
    fun z _ => Braid.strand_injective w _
  refine .trans _ _ _ ?_ (.trans _ _ _ (?_ :
    (h.relinkLink hS₁).IsIsotopic (h.relinkLink hS₂)) ?_)
  · refine isIsotopic_relinkLink_of_family h (F := fun u k z => f k (ease u z))
      (fun k => (hf k).comp contDiff_ease) (fun u k z hz => hf₀ k _ ((ease_mem u).1 hz))
      (fun u _ k z hz => ?_) (fun u _ z hz => ?_) hP hS₁ ?_ ?_
    · have hm := (ease_mem u).2 hz
      rw [hf₁ k _ hm]
      exact hbox 1 (by simp) _ ⟨by linarith [hm.2], by linarith [hm.1]⟩ k
    · have hm := (ease_mem u).2 hz
      simp only [hf₁ _ _ hm]
      exact hinj 1 (by simp) _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
    · simp [ease, Real.smoothTransition.zero]
    · refine congrArg lift (funext₂ fun k z => ?_)
      simp only [ease, Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul, hf₁def]
      exact hf₁ k _ ⟨Real.smoothTransition.nonneg z, Real.smoothTransition.le_one z⟩
  · have hmem : ∀ u, 1 - Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := hρ
    refine isIsotopic_relinkLink_of_family h
      (F := fun u k z => Γ (1 - Real.smoothTransition u) k (1 - Real.smoothTransition z))
      (fun k => by exact (hΓ k).comp ((contDiff_const (c := (1 : ℝ))).sub (hσ.comp contDiff_fst)
        |>.prodMk ((contDiff_const (c := (1 : ℝ))).sub (hσ.comp contDiff_snd))))
      (fun u k z hz => ?_) (fun u _ k z _ => hbox _ (hmem u) _ (hρ z) k)
      (fun u _ z _ => hinj _ (hmem u) _ (hρ z)) hS₁ hS₂ ?_ ?_
    · rcases hρend z hz with e' | e' <;> simp only [e', hend _ (hmem u) k]
    · simp [hf₁def, Real.smoothTransition.zero]
    · refine congrArg lift (funext₂ fun k z => ?_)
      simp only [Real.smoothTransition.one, sub_self, hf₂def]
      exact h0 k _ (hρ z)
  · refine isIsotopic_relinkLink_of_family h
      (F := fun u k z => blend w (1 - Real.smoothTransition u) k
        ((w.length : ℝ) * (1 - ease (1 - u) z)))
      (fun q => by
        exact ContDiff.comp (g := fun x : ℝ × ℝ => blend w x.1 q x.2)
          (contDiff_blend w q) (((contDiff_const (c := (1 : ℝ))).sub (hσ.comp contDiff_fst)).prodMk
          ((contDiff_const (c := (w.length : ℝ))).mul ((contDiff_const (c := (1 : ℝ))).sub
            (contDiff_ease.comp
              (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))))))
      (fun u k z hz => ?_) (fun u _ k z _ => blend_mem w (hρ u) k _)
      (fun u _ z _ => blend_injective w (hρ u) _) hS₂ hQ ?_ ?_
    · refine blend_of_outside hsp _ k ?_
      have hn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      have he := (ease_mem (1 - u)).1 hz
      simp only [mem_Ioo, not_and_or, not_lt] at he
      rcases he with he | he
      · exact Or.inr (le_mul_of_one_le_right hn (by linarith))
      · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hn (by linarith))
    · simp [hf₂def, ease, Real.smoothTransition.zero, Real.smoothTransition.one, blend_one]
    · simp [ease, Real.smoothTransition.zero, Real.smoothTransition.one, lift_blend_zero]

end BraidBall

namespace Link

open BraidBall in
/-- The insertion of a pure braid of the `k`-th term of the lower central series relates the
converted links by a replacement of straight strands in a ball by that braid. -/
theorem PEquivalentUpToIsotopy.isPkPrimeEquivalent {o : Manifold.Orientation J M} {k : ℕ}
    {γ γ' : Link J M P c} (h : γ.PEquivalentUpToIsotopy k γ') :
    γ.toProperLink.IsPkPrimeEquivalent o.toOther k γ'.toProperLink := by
  obtain ⟨n, b, hb, hr⟩ := h.exists_isRelatedByBraid o
  rcases eq_or_ne n 0 with rfl | hn
  · have : Nonempty M := by
      obtain ⟨γ₀, γ₀', -, -, β, i, -⟩ := hr
      exact ⟨i 0⟩
    exact Canon.ProperLink.IsIsotopic.isPkPrimeEquivalent _
      hr.equivalent_of_zero.isIsotopic_toProperLink
  obtain ⟨γ₀, γ₀', e₀, e₀', β, i, hβ, hi, ho, hinj, hL, hL', harc, hcirc⟩ := hr
  obtain ⟨e, hpos, hB, he⟩ := exists_chart o hn hi ho hinj
  obtain ⟨w, Γ, hw, hΓ, hends, hΓinj, hbox, hgeo, rfl⟩ := hβ
  set L := γ₀.toProperLink with hLdef
  set L' := γ₀'.toProperLink with hL'def
  rw [← hB, ← image_toProperLink] at hL hL'
  simp only [← hB] at harc hcirc
  -- the word is pure
  have hsp : Braid.strandPerm w = 1 := by
    rw [Braid.strandPerm_eq_toPerm_inv, hw, MonoidHom.mem_ker.1 b.2, inv_one]
  have hperm : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1 := by
    rw [← Braid.groupEquiv_mk, Braid.toPerm_groupEquiv, hw]
    exact MonoidHom.mem_ker.1 b.2
  have h0 : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, Γ 0 k s = Braid.strand w k ((w.length : ℝ) * s) :=
    Braid.strand_of_geometricBraid_eq hΓ hends hgeo
  have hend : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = (k.val : ℂ) :=
    fun v hv k => ⟨(hends v hv k).1, by
      rw [(hends v hv k).2, h0 k 1 (by simp), mul_one, Braid.strand_length, hsp,
        Equiv.Perm.coe_one, id]⟩
  -- the two links in the coordinates of the ball
  set G : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3)) := lift fun k z => Γ 1 k (1 - z) with hG
  have hS : SeesBraidIn e ([] : Canon.BraidWord n) L := by
    refine ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, by simp [Canon.BraidGroup.ofWord], ?_⟩
    rw [hL, Braid.geometricBraid_nil]
    have := image_paths he (f := fun k _ => (k.val : ℂ)) fun k s _ => by
      have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      simp
      exact ⟨by linarith, by linarith⟩
    simp only [Complex.natCast_re, Complex.natCast_im] at this
    rw [this]
    refine congrArg (e '' ·) (iUnion_congr fun k => image_congr fun z _ => lift_eq_straight rfl)
  have hin : L'.image ∩ e '' box n = e '' ⋃ k, G k '' Icc 0 1 := by
    rw [hL']
    exact image_paths he fun k s hs => hbox 1 (by simp) s hs k
  have hGs : ∀ k, ContDiff ℝ ∞ (G k) := fun k => by
    exact (contDiff_lift_family (F := fun _ k z => Γ 1 k (1 - z))
      ((hΓ k).comp (contDiff_const.prodMk (contDiff_const.sub contDiff_snd)))).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have hGin : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1,
      G k z 0 ∈ Ioo (0 : ℝ) (n + 1) ∧ G k z 1 ∈ Ioo (-1 : ℝ) 1 := by
    intro k z hz
    obtain ⟨h₀, h₁, h₂⟩ := hbox 1 (by simp) (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ k
    rw [abs_lt] at h₂
    simp [hG, lift]
    refine ⟨⟨?_, ?_⟩, h₂⟩
    · rw [← (widen_ends hn).1]; exact strictMono_widen n h₀
    · rw [← (widen_ends hn).2]; exact strictMono_widen n h₁
  have hGinj : ∀ p q, ∀ z ∈ Icc (0 : ℝ) 1, G p z = G q z → p = q := by
    intro p q z hz h'
    have h₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h'
    have h₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h'
    simp [hG, lift] at h₀ h₁
    exact hΓinj 1 (by simp) (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      (Complex.ext ((strictMono_widen n).injective h₀) h₁)
  have hGend : ∀ p, ∀ z ∈ ({0, 1} : Set ℝ),
      G p z = Canon.BraidWord.strand ([] : Canon.BraidWord n) p z := by
    rintro p z (rfl | rfl) <;> refine lift_eq_straight ?_
    · rw [sub_zero]; exact (hend 1 (by simp) p).2
    · rw [sub_self]; exact (hend 1 (by simp) p).1
  -- outside the ball the second link follows the first
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfollow : ∀ q : Canon.ComponentParam c a, q.IsValid →
      J.IsInteriorPoint (q.point L'.circle L'.arc) → ∃ g : ℝ → M, ContMDiffAt 𝓘(ℝ) J ∞ g q.2 ∧
        ∀ᶠ s in 𝓝 q.2, g s ∈ L.image ∧ (g s ∉ e '' box n ∨
          q.curve L'.circle L'.arc s ∉ e '' box n → q.curve L'.circle L'.arc s = g s) := by
    rintro ⟨j | j, t⟩ hq hint
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      refine ⟨fun s => γ₀.toFun j (φ (2 * Real.pi * s)),
        ((γ₀.toLink.contMDiff j).comp (φ.contMDiff.comp
          (contDiff_const.mul contDiff_id).contMDiff)).contMDiffAt,
        Eventually.of_forall fun s => ⟨?_, hφ _⟩⟩
      rw [image_toProperLink]
      exact γ₀.circle_mem_carrier j _
    · obtain ⟨φ, -, hφ⟩ := harc j
      have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := by
        rw [J.isInteriorPoint_iff_not_isBoundaryPoint] at hint
        have hne : ¬(t = 0 ∨ t = 1) := fun ht =>
          hint ((L'.isProperLinkFamily.arc_boundary j t hq).2 ht)
        push Not at hne
        exact Icc_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hne.1)) (lt_of_le_of_ne hq.2 hne.2)
      refine ⟨fun s => γ₀.arc j (φ (projIcc 0 1 zero_le_one s)), ?_,
        Eventually.of_forall fun s => ⟨?_, hφ _⟩⟩
      · exact (((γ₀.arc_contMDiff j).comp φ.contMDiff).comp_contMDiffOn
          contMDiffOn_projIcc).contMDiffAt hI
      · rw [image_toProperLink]
        exact γ₀.arc_mem_carrier j _
  -- the inserted strands continued straight
  obtain ⟨η, hηs, -, -, hη⟩ := exists_inverse_widen n
  set f : Fin n → ℝ → ℂ := fun p z =>
    (η ((Icc (0 : ℝ) 1).piecewise (G p) (Canon.BraidWord.strand ([] : Canon.BraidWord n) p) z 0)
      : ℂ) + (((Icc (0 : ℝ) 1).piecewise (G p)
        (Canon.BraidWord.strand ([] : Canon.BraidWord n) p) z 1 : ℝ) : ℂ) * Complex.I with hf
  have hfs : ∀ p, ContDiff ℝ ∞ (f p) := fun p => by
    have hP := contDiff_piecewise hS hGs (fun p z => lift_two _ p z) hGin hGinj hGend hin hfollow p
    exact (Complex.ofRealCLM.contDiff.comp (hηs.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hP))).add
      ((Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hP)).mul contDiff_const)
  have hf₁ : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, f p z = Γ 1 p (1 - z) := fun p z hz => by
    apply Complex.ext <;> simp [hf, piecewise_eq_of_mem _ _ _ hz, hG, lift, hη]
  have hf₀ : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, f p z = (p.val : ℂ) := fun p z hz => by
    by_cases hz' : z ∈ Icc (0 : ℝ) 1
    · rw [hf₁ p z hz']
      simp only [mem_Ioo, not_and_or, not_lt] at hz
      rcases hz with hz | hz
      · rw [le_antisymm hz hz'.1, sub_zero]; exact (hend 1 (by simp) p).2
      · rw [le_antisymm hz'.2 hz, sub_self]; exact (hend 1 (by simp) p).1
    · have hk : η ((p.val : ℝ) + 1) = (p.val : ℝ) := by rw [← widen_natCast p, hη]
      apply Complex.ext <;>
        simp [hf, piecewise_eq_of_notMem _ _ _ hz', Canon.BraidWord.strand_nil, hk]
  have hP : IsStrands (lift f) := isStrands_lift hfs hf₀
    (fun p z hz => by
      rw [hf₁ p z hz]
      exact hbox 1 (by simp) _ ⟨by linarith [hz.2], by linarith [hz.1]⟩ p)
    fun z hz => by
      simp only [hf₁ _ _ hz]
      exact hΓinj 1 (by simp) _ ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hinP : L'.image ∩ e '' box n = e '' ⋃ p, lift f p '' Icc 0 1 := by
    rw [hin]
    refine congrArg (e '' ·) (iUnion_congr fun p => image_congr fun z hz => ?_)
    simp only [hG, lift, hf₁ p z hz]
  -- the components outside the ball
  have hcomp : ∀ i, componentSet L i \ e '' box n = componentSet L' i \ e '' box n := by
    rintro (j | j) <;> ext x <;> constructor <;> rintro ⟨hx, hxb⟩ <;> refine ⟨?_, hxb⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, ht : φ t = 2 * Real.pi * s⟩ := φ.surjective (2 * Real.pi * s)
      exact ⟨t / (2 * Real.pi), by
        show γ₀'.toFun j (2 * Real.pi * (t / (2 * Real.pi))) = _
        rw [mul_div_cancel₀ _ h2π, hφ t (Or.inl (by rw [ht]; exact hxb)), ht]; rfl⟩
    · obtain ⟨φ, -, hφ⟩ := hcirc j
      obtain ⟨s, rfl⟩ := hx
      exact ⟨φ (2 * Real.pi * s) / (2 * Real.pi), by
        show γ₀.toFun j (2 * Real.pi * (φ (2 * Real.pi * s) / (2 * Real.pi))) = _
        rw [mul_div_cancel₀ _ h2π]; exact (hφ _ (Or.inr hxb)).symm⟩
    · obtain ⟨φ, -, hφ⟩ := harc j
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨t, ht : φ t = projIcc 0 1 zero_le_one s⟩ :=
        φ.surjective (projIcc 0 1 zero_le_one s)
      refine ⟨t, t.2, ?_⟩
      show γ₀'.arc j (projIcc 0 1 zero_le_one (t : ℝ)) = _
      rw [projIcc_val, hφ t (Or.inl (by rw [ht]; exact hxb)), ht]
      rfl
    · obtain ⟨φ, -, hφ⟩ := harc j
      obtain ⟨s, hs, rfl⟩ := hx
      refine ⟨φ (projIcc 0 1 zero_le_one s), (φ (projIcc 0 1 zero_le_one s)).2, ?_⟩
      show γ₀.arc j (projIcc 0 1 zero_le_one (φ (projIcc 0 1 zero_le_one s) : ℝ)) = _
      rw [projIcc_val]
      exact (hφ _ (Or.inr hxb)).symm
  have hdir : ∀ j t, L'.circle j t ∉ e '' box n → ∃ s, L.circle j s = L'.circle j t ∧
      SameRay ℝ (Canon.curveVelocity J (L.circle j) s : (EuclideanSpace ℝ (Fin 3)))
        (Canon.curveVelocity J (L'.circle j) t) := by
    intro j t ht
    obtain ⟨φ, hper, hφ⟩ := hcirc j
    have hφd : Differentiable ℝ φ :=
      (contMDiff_iff_contDiff.1 φ.contMDiff).differentiable (by simp)
    set u : ℝ → ℝ := fun s => φ (2 * Real.pi * s) / (2 * Real.pi)
    have hu : HasDerivAt u (deriv φ (2 * Real.pi * t)) t := by
      refine (((hφd _).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (2 * Real.pi))).div_const (2 * Real.pi)).congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    have hev : L'.circle j =ᶠ[𝓝 t] L.circle j ∘ u := by
      filter_upwards [(L'.isProperLinkFamily.circle_smooth j).continuous.continuousAt.eventually_mem
        (hS.isClosed_image_box.isOpen_compl.mem_nhds ht)] with s hs
      show γ₀'.toFun j (2 * Real.pi * s) = γ₀.toFun j (2 * Real.pi * u s)
      rw [mul_div_cancel₀ _ h2π]
      exact hφ _ (Or.inr hs)
    refine ⟨u t, hev.self_of_nhds.symm, ?_⟩
    have hv := Canon.curveVelocity_comp (I := J) (γ := L.circle j) (h := u) (t := t)
      ((L.isProperLinkFamily.circle_smooth j).mdifferentiableAt (by simp)) hu.differentiableAt
    rw [hu.deriv] at hv
    rw [show (Canon.curveVelocity J (L'.circle j) t : (EuclideanSpace ℝ (Fin 3))) =
        Canon.curveVelocity J (L.circle j ∘ u) t by
      simp only [Canon.curveVelocity, hev.mfderiv_eq]; rfl, hv]
    exact SameRay.sameRay_pos_smul_right _ (deriv_pos_of_diffeomorph_of_add_two_pi φ hper _)
  have hiso : (hS.relinkLink hP).IsIsotopic L' :=
    isIsotopic_relinkLink_of_components hS hP hinP hcomp hdir fun i =>
      ⟨by simp [hLdef, hL'def, γ₀.arc_zero, γ₀'.arc_zero],
        by simp [hLdef, hL'def, γ₀.arc_one, γ₀'.arc_one]⟩
  have hQ : IsStrands (Canon.BraidWord.strand w) :=
    Canon.BraidWord.isStrands_strand_of_toPerm hperm
  refine ⟨L, hS.relinkLink hQ, e₀.isIsotopic_toProperLink,
    .trans _ _ _ (.symm _ _ (isIsotopic_relinkLink_word hS hsp hΓ hend hΓinj hbox h0 hfs hf₁ hf₀
      hP hQ)) (.trans _ _ _ hiso (.symm _ _ e₀'.isIsotopic_toProperLink)),
    n, w, MonoidHom.mem_ker.2 hperm,
    (mem_lowerCentralSeries_iff (x := ⟨_, MonoidHom.mem_ker.2 hperm⟩)
      ((congrArg (Bridge.Braid.groupEquiv n) hw.symm).trans (Braid.groupEquiv_mk w))).1 hb,
    e, hpos, image_relinkLink_inter hS hQ, hS.inter_box,
    Canon.BraidWord.agreeOutside_of_eq hS.isClosed_image_box
      (fun j t hor => relink_eq_self hS hQ (Canon.BraidWord.circle_mem_image L j t) hor.symm)
      (fun j t ht hor => relink_eq_self hS hQ (Canon.BraidWord.arc_mem_image L j ht) hor.symm)
      fun j => ⟨?_, ?_⟩⟩
  · exact hS.relink_of_isBoundaryPoint _
      ((L.isProperLinkFamily.arc_boundary j 0 (by simp)).2 (Or.inl rfl))
  · exact hS.relink_of_isBoundaryPoint _
      ((L.isProperLinkFamily.arc_boundary j 1 (by simp)).2 (Or.inr rfl))

end Link

end Clasper
