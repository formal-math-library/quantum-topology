import Canon.CobordismProgram.Strata.Proofs.Excision.Robust
import Canon.CobordismProgram.Wall.Proofs.Planar.Flatten

/-!
# Generic good surfaces with a wall

A good surface with a wall deforms to generic position along the wall, constantly over the
boundary, until every member, trimmed by three quarters, has a function of small values which
makes its wall planar.

## Main results

* `CobordismProgram.Walls.Planar.exists_flattenableDeformation`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismProgram.Excision (IsAdmissible sideSub IsTrimAdmissible)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Tower (Scale Deformation trimGrid halfScale)

/-- Trimming a family by three quarters. -/
def threeQuarters (l : ℕ) : Scale l := Scale.const l (3 / 4) ⟨by norm_num, by norm_num⟩

/-- **Generic position.** A good surface with a wall deforms up to trimming to one whose members
all have flattening functions, keeping good frames and, over the boundary, planarity. -/
theorem exists_flattenableDeformation {d : Local.Index 2} {l : ℕ}
    (x : ((Opens.fieldBord (frameType 2 2)).obj d) _⦋l⦌) (hx : (sideSub goodSide).Mem x)
    (hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → IsAdmissible planarSide
      (atParam (x : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌) s)) :
    ∃ (y : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌)
      (G : Deformation (x : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌) y),
      G.KeepsOver (IsTrimAdmissible goodSide) univ ∧
      G.KeepsOver (IsTrimAdmissible planarSide) {s | ∃ i, s i = 0} ∧
      IsAdmissible goodSide y ∧
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → IsAdmissible planarSide (atParam y s)) ∧
      ∀ s, IsFlattenable (atParam y s) := by
  let x' : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌ := x
  let J := trimGrid (threeQuarters l) x'.family.intervals
  let lo : C(TopologicalSimplex l, Fin 2 → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).lo 0 s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_lo 0⟩
  let hi : C(TopologicalSimplex l, Fin 2 → ℝ) :=
    ⟨fun s j ↦ (trimGrid (halfScale l) J j).hi (Fin.last _) s,
      continuous_pi fun j ↦ (trimGrid (halfScale l) J j).continuous_hi (Fin.last _)⟩
  have hc : (3 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hone : ∀ {S : Excision.Side (frameType 2 2)} {z : ((Opens.fieldBord _).obj d) _⦋0⦌},
      (sideSub S).Mem z → ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), (3 / 4 : ℝ) < c ∧
        (sideSub S).Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) z) := fun {S z} hz ↦
    ⟨1, ⟨one_pos, le_rfl⟩, by norm_num, (congrArg (sideSub S).Mem (Tower.trim_one _)).mpr hz⟩
  have hdown : ∀ {S : Excision.Side (frameType 2 2)}
      {z : ((Opens.fieldBord _).obj d) _⦋0⦌} {c : ℝ} {hc : c ∈ Ioc (0 : ℝ) 1}, 3 / 4 < c →
      (sideSub S).Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) z) →
        IsAdmissible S (Tower.trim (a := ⦋0⦌) (threeQuarters 0) z) := fun {S z c hc} hlt h ↦ by
    refine (congrArg (IsAdmissible S) ((Tower.trim_trim (a := ⦋0⦌) _ _ _).trans ?_)).mp
      (Excision.isTrimClosed_sideSub S (d := d) (L := op ⦋0⦌)
        (Scale.const 0 (3 / 4 / c) ⟨div_pos (by norm_num) hc.1, (div_le_one hc.1).2 hlt.le⟩) h)
    exact congrArg (fun r ↦ Tower.trim (a := ⦋0⦌) r z)
      (Subtype.ext (ContinuousMap.ext fun _ ↦ mul_div_cancel₀ _ hc.1.ne'))
  obtain ⟨G, hnat, hfix, hkept, hgood⟩ := Strata.exists_wallThinning_of_keep x' lo hi
    (fun s j ↦ (Tower.lo_lt_trimGrid_halfScale hc x'.family.intervals j s).1)
    (fun s j ↦ (Tower.lo_lt_trimGrid_halfScale hc x'.family.intervals j s).2)
    (fun z ↦ ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), (3 / 4 : ℝ) < c ∧
      IsAdmissible goodSide (Tower.trim (Scale.const 0 c hc) z))
    (fun z ↦ IsFlattenable (Tower.trim (a := ⦋0⦌) (threeQuarters 0) z))
    (fun {a} y ↦ Tower.isOpen_exists_trim_mem (Excision.hasMargin_sideSub goodSide)
      (by norm_num) (d := d) (l := a.len) y)
    (fun s ↦ hone (Excision.mem_pull_sideSub goodSide _ hx))
    (fun {a} y ↦ by
      have h := isOpen_isFlattenable (Tower.trim (threeQuarters a.len) y)
      convert h using 3 with t
      exact iff_of_eq (congrArg IsFlattenable (Tower.pullField_trim (a := ⦋0⦌)
        (ContinuousMap.const _ t) (threeQuarters a.len) y).symm))
    (fun s y hy ⟨c, hc', hlt, hcy⟩ hthin hwall ↦ isFlattenable_of_thin
      (hdown (S := goodSide) hlt hcy) (lo := lo s) (hi := hi s)
      (fun p hp ↦ by
        have e : ∀ j, (trimGrid (halfScale 0) (trimGrid (threeQuarters 0) y.1.intervals) j).lo 0
              p.1.2 = lo s j ∧ (trimGrid (halfScale 0) (trimGrid (threeQuarters 0) y.1.intervals)
              j).hi (Fin.last _) p.1.2 = hi s j := fun j ↦ by
          rw [hy]
          exact ⟨rfl, rfl⟩
        exact ⟨fun j ↦ (e j).1 ▸ (hp.2 j).1, fun j ↦ (e j).2 ▸ (hp.2 j).2⟩)
      (Tower.isThinOver_trim _ (hthin _)) ((hwall _).trim _))
    fun s hs ↦ by
      obtain ⟨c, hc', hlt, h⟩ := hone (S := planarSide) (hbd s hs)
      exact isFlattenable_of_planarSide (hdown (S := planarSide) hlt h)
  let u₁ : C(TopologicalSimplex l, unitInterval) := ContinuousMap.const _ 1
  let y₁ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌ :=
    G ⦋l⦌ (ContinuousMap.id _) u₁
  let G₁ : Deformation x' y₁ :=
    ⟨G, hnat, fun u r hr ↦ hfix u r fun t ↦ Or.inl (hr t), fun u r hr ↦ by
      rw [hnat]
      exact congrArg (G _ u) (ContinuousMap.ext fun t ↦ hr t)⟩
  obtain ⟨G₂, hG₂⟩ := Excision.exists_trimDeformation y₁ hc
  let y : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌ :=
    Tower.trim (Scale.const l _ hc) y₁
  have hat : ∀ s, atParam y s = Tower.trim (a := ⦋0⦌) (threeQuarters 0) (atParam y₁ s) := fun s ↦
    Tower.pullField_trim (a := ⦋0⦌) (b := ⦋l⦌) _ _ y₁
  -- the members over the boundary do not move in the first deformation
  have hstill : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → ∀ r, G₁.member s r = atParam x' s :=
    fun s hs r ↦ hfix _ _ fun _ ↦ Or.inr hs
  have hbd₁ : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) →
      IsAdmissible planarSide (atParam y₁ s) := fun s hs ↦ by
    rw [← G₁.member_one, hstill s hs]
    exact hbd s hs
  have hkept₁ : ∀ s r, ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), (3 / 4 : ℝ) < c ∧
      IsAdmissible goodSide (Tower.trim (Scale.const 0 c hc) (G₁.member s r)) := fun s r ↦ by
    have h := hkept (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r)
      (stdSimplex.vertex 0)
    rwa [show atParam (G ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r))
      (stdSimplex.vertex 0) = G₁.member s r from G₁.atParam_family _ _ _] at h
  have htrim : ∀ {S : Excision.Side (frameType 2 2)} s (r : unitInterval) {c : ℝ}
      {hc' : c ∈ Ioc (0 : ℝ) 1}, 3 / 4 < c →
      (sideSub S).Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc') (atParam y₁ s)) →
        IsTrimAdmissible S (G₂.member s r) := fun {S} s r {c hc'} hlt h ↦ by
    obtain ⟨t, ht, hle, he⟩ := hG₂ s r
    refine ⟨3 / 4 / t, ⟨div_pos (by norm_num) ht.1, (div_le_one ht.1).2 hle⟩, ?_⟩
    rw [he]
    refine (congrArg (IsAdmissible S) ((Tower.trim_trim (a := ⦋0⦌) _ _ _).trans ?_)).mpr
      (hdown (S := S) hlt h)
    exact congrArg (fun r ↦ Tower.trim (a := ⦋0⦌) r _)
      (Subtype.ext (ContinuousMap.ext fun _ ↦ mul_div_cancel₀ _ ht.1.ne'))
  obtain ⟨K, hK⟩ := Tower.exists_concatenation G₁ G₂
  refine ⟨y, K, hK _ univ (fun s _ r ↦ ?_) (fun s _ r ↦ ?_), hK _ _ (fun s hs r ↦ ?_)
    (fun s hs r ↦ ?_), Strata.isAdmissible_of_atParam _ fun s ↦ ?_, fun s hs ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨c, hc', -, h⟩ := hkept₁ s r
    exact ⟨c, hc', h⟩
  · obtain ⟨c, hc', hlt, h⟩ := G₁.member_one s ▸ hkept₁ s 1
    exact htrim s r hlt h
  · rw [hstill s hs]
    obtain ⟨c, hc', -, h⟩ := hone (S := planarSide) (hbd s hs)
    exact ⟨c, hc', h⟩
  · obtain ⟨c, hc', hlt, h⟩ := hone (S := planarSide) (hbd₁ s hs)
    exact htrim s r hlt h
  · obtain ⟨c, hc', hlt, h⟩ := G₁.member_one s ▸ hkept₁ s 1
    rw [hat]
    exact hdown (S := goodSide) hlt h
  · obtain ⟨c, hc', hlt, h⟩ := hone (S := planarSide) (hbd₁ s hs)
    rw [hat]
    exact hdown (S := planarSide) hlt h
  · rw [hat]
    exact hgood (ContinuousMap.id _) u₁ (fun _ ↦ rfl) s

end CobordismProgram.Walls.Planar
