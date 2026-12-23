/-
The diagonals of a layering on the two faces of a lens.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.LowerClasses
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.System

/-!
# The diagonals at the faces of a lens

Upstairs a face stays at the height of its stage wherever that stage is off the binding.  A lower
diagonal is below the height one and an upper one above the height zero, so of a class of edges
at the seam the edge that is removed lifts just after the seam and the one that is created just
before it.

## Main results

* `FieldTheoryResults.Orbifold.IsLensLift.face_eq_of_mem`: faces upstairs, with their edges.
* `FieldTheoryResults.Orbifold.IsLensLift.exists_diagonals_seam`: the two diagonals of a class at the seam.
* `FieldTheoryResults.Orbifold.exists_seam_of_collapse_eq`: points that come apart.
-/

open Set Function Filter Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.TetraSystem (edgeMiddle edgeMiddle_comm edgeMiddle_apply)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  {L : Layering Y U μ} {f : C(Y × Icc (0 : ℝ) 1, M)}
  {ρ : Y → ℝ} {χ : ℝ → ℝ} {h : ℝ} {H : IsLensProfile ρ χ h} {hμ : Continuous μ}

/-- A middle of an edge of a tetrahedron has a zero coordinate. -/
theorem exists_edgeMiddle_eq_zero {a b : Fin 4} (hab : a ≠ b) : ∃ j, edgeMiddle a b j = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ a ∧ j ≠ b := by
    revert hab
    revert a b
    decide
  exact ⟨j, by rw [edgeMiddle_apply hab, if_neg (not_or.2 hj)]⟩

/-- **Every class off the binding has its middle on a lower diagonal.** -/
theorem exists_lowerDiagCentre_eq [T2Space M] (hf : IsBookMap U μ f)
    (hgl : (L.system hf).IsGlued) {t : Fin L.flips} {a b : Fin 4} (hab : a < b)
    (hm : (L.system hf).edgeCentre t a b ∉ f '' (Uᶜ ×ˢ univ)) :
    ∃ j, L.lowerDiagCentre hf j = (L.system hf).edgeCentre t a b := by
  have hlc : ∀ j : Fin L.flips, (L.system hf).edgeCentre j (min (L.order j 1) (L.order j 3))
      (max (L.order j 1) (L.order j 3)) = L.lowerDiagCentre hf j := fun j => by
    rcases le_total (L.order j 1) (L.order j 3) with h | h
    · rw [min_eq_left h, max_eq_right h]; rfl
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (L.cellMap hf j) (edgeMiddle_comm _ _)
  choose σ hσ using fun j => L.exists_diagCentre_eq hf hgl
    (min_lt_max.2 ((L.order j).injective.ne (by decide)) :
      min (L.order j 1) (L.order j 3) < max (L.order j 1) (L.order j 3))
    ((hlc j).symm ▸ L.lowerDiagCentre_notMem hf j)
  have hσi : Injective σ := fun j j' e => L.lowerDiagCentre_injective hf <| by
    rw [← hlc j, ← hlc j', ← hσ j, ← hσ j', e]
  obtain ⟨k, hk⟩ := L.exists_diagCentre_eq hf hgl hab hm
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_bijective.1 hσi).2 k
  exact ⟨j, ((hσ j).trans (hlc j)).symm.trans hk⟩

variable (hf : IsBookMap U μ f)

include hf in
/-- **Two points upstairs over one point are on the two faces of the lens**, where the height
is not zero. -/
theorem exists_seam_of_collapse_eq {c : C(range (lensMap H f hμ), M)}
    (hc : ∀ x, c ⟨_, mem_range_self x⟩ = f x) {x x' : range (lensMap H f hμ)}
    (hne : x ≠ x') (hcx : c x = c x') :
    ∃ p p', p' ∈ U ∧ μ p' = p ∧ ρ p ≠ 0 ∧
      ((x = ⟨_, mem_range_self (p, 0)⟩ ∧ x' = ⟨_, mem_range_self (p', 1)⟩) ∨
        (x = ⟨_, mem_range_self (p', 1)⟩ ∧ x' = ⟨_, mem_range_self (p, 0)⟩)) := by
  obtain ⟨-, ⟨p, t⟩, rfl⟩ := x
  obtain ⟨-, ⟨p', t'⟩, rfl⟩ := x'
  rw [hc, hc] at hcx
  by_cases hp : p ∈ U
  · rcases (hf.eq_iff p hp p' t t').1 hcx with ⟨rfl, rfl⟩ | ⟨h₁, h₀, e⟩ | ⟨h₀, h₁, e⟩
    · exact absurd rfl hne
    · obtain rfl : t = 1 := Subtype.ext h₁
      obtain rfl : t' = 0 := Subtype.ext h₀
      refine ⟨p', p, hp, e, fun hz => hne (Subtype.ext ?_), Or.inr ⟨rfl, rfl⟩⟩
      exact (lensMap_eq_iff H hμ hf hp _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, e, hz⟩))
    · obtain rfl : t = 0 := Subtype.ext h₀
      obtain rfl : t' = 1 := Subtype.ext h₁
      refine ⟨p, p', mem_of_book_eq hf hp hcx, e, fun hz => hne (Subtype.ext ?_),
        Or.inl ⟨rfl, rfl⟩⟩
      exact (lensMap_eq_iff H hμ hf hp _ _ _).2 (Or.inr (Or.inr ⟨rfl, rfl, e, hz⟩))
  · have hp' : p' ∉ U := fun h => hp (mem_of_book_eq hf h hcx.symm)
    refine absurd (Subtype.ext ?_) hne
    exact (lensMap_of_notMem H hμ hf hp t).trans
      (hcx.trans (lensMap_of_notMem H hμ hf hp' t').symm)

variable [CompactSpace Y] [T2Space M] {e : M ≃ₜ M}

namespace IsLensLift

variable {ℓ : Fin L.flips → C(stdSimplex ℝ (Fin 4), range (lensMap H f hμ))}
  (hℓ : IsLensLift hf e ℓ) {S : Fin L.flips → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin L.flips × Fin 4 → ℝ × ℝ × ℝ → ℝ} {d : Fin L.flips × Fin 4 → ℝ}
  (hT : L.IsTimed hf S e τ d)
  (hρ : ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → 0 < ρ (L.tri 0 i q)) ∨
    ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) → ρ (L.tri 0 i q) = 0)
include hℓ hT hρ

/-- **A face is its triangle at the height of its stage**, also at the points of its edges off
the binding. -/
theorem face_eq_of_mem (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hU : L.tri (L.stageOf a).1 (L.stageOf a).2 q ∈ U) :
    ℓ a.1 (stdSimplex.map a.2.succAbove q) =
      ⟨_, mem_range_self (L.tri (L.stageOf a).1 (L.stageOf a).2 q,
        L.stageHeight (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q))⟩ := by
  set k := (L.stageOf a).1
  set i := (L.stageOf a).2
  have hk : k ≤ L.flips := L.stageOf_le a
  have hs : ContinuousAt (fun r => L.stageHeight k (L.tri k i r)) q := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have h₁ : ContinuousAt (fun r => L.height k (L.tri k i r)) q :=
      ((L.height_continuousOn k hk).continuousAt (hf.isOpen.mem_nhds hU)).comp
        (L.tri k i).continuous.continuousAt
    exact h₁.congr (Eventually.of_forall fun r => (L.stageHeight_coe hk _).symm)
  have hG : ContinuousAt (fun r => (⟨_, mem_range_self (L.tri k i r,
      L.stageHeight k (L.tri k i r))⟩ : range (lensMap H f hμ))) q :=
    ((lensMap H f hμ).continuous.subtype_mk mem_range_self).continuousAt.comp
      ((L.tri k i).continuous.continuousAt.prodMk hs)
  have hg : Continuous fun r => ℓ a.1 (stdSimplex.map a.2.succAbove r) :=
    (ℓ a.1).continuous.comp (stdSimplex.continuous_map _)
  have : (𝓝[{r : stdSimplex ℝ (Fin 3) | ∀ l, 0 < r l}] q).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (Layering.dense_pos_simplex q)
  refine tendsto_nhds_unique (l := 𝓝[{r : stdSimplex ℝ (Fin 3) | ∀ l, 0 < r l}] q)
    ((hg.tendsto q).mono_left nhdsWithin_le_nhds)
    ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  exact eventually_nhdsWithin_of_forall fun r hr => (hℓ.face_eq hf hT hρ a hr).symm

/-- A lower diagonal is upstairs below the height one. -/
theorem lowerDiag_eq (j : Fin L.flips) : ∃ (p : Y) (t : Icc (0 : ℝ) 1), p ∈ U ∧ (t : ℝ) < 1 ∧
    L.lowerDiagCentre hf j = f (p, t) ∧
    ℓ j (edgeMiddle (L.order j 1) (L.order j 3)) = ⟨_, mem_range_self (p, t)⟩ := by
  obtain ⟨hin, hl⟩ := L.proj_lowerDiag j
  set y := edgeMiddle (L.order j 1) (L.order j 3)
  obtain ⟨b, q, hq⟩ := exists_lowerFace (L.order j) (L.ratios j) y
    ((level_eq_zero_iff _ _ _ hin).1 hl)
  have htri : L.tri j (L.pair j b) q = L.quad j (proj (L.order j) (L.ratios j) y) := by
    rw [L.tri_lower, hq]
  have hU : L.tri j (L.pair j b) q ∈ U := htri.symm ▸ L.quad_mem j _ hin
  refine ⟨_, L.stageHeight j (L.tri j (L.pair j b) q), hU, ?_,
    (congrArg (L.cellMap hf j) hq.symm).trans (L.cellMap_lowerFace hf j b q), ?_⟩
  · rw [L.stageHeight_coe j.isLt.le]
    exact ((L.height_lt_succ_iff j _ hU).2 ⟨_, hin, htri.symm⟩).trans_le
      (L.height_le_one _ j.isLt _)
  · have key := hℓ.face_eq_of_mem hf hT hρ (j, lowerFace (L.order j) b) (q := q)
    rw [Layering.stageOf_lowerFace] at key
    rw [← hq]
    exact key hU

/-- An upper diagonal is upstairs above the height zero. -/
theorem diag_eq (j : Fin L.flips) : ∃ (p : Y) (t : Icc (0 : ℝ) 1), p ∈ U ∧ 0 < (t : ℝ) ∧
    L.diagCentre hf j = f (p, t) ∧
    ℓ j (edgeMiddle (L.order j 0) (L.order j 2)) = ⟨_, mem_range_self (p, t)⟩ := by
  obtain ⟨hin, hl⟩ := L.proj_diag j
  set y := edgeMiddle (L.order j 0) (L.order j 2)
  obtain ⟨b, q, hq⟩ := exists_upperFace (L.order j) (L.ratios j) y
    ((level_eq_one_iff _ _ _ hin).1 hl)
  have htri : L.tri (j + 1) (L.pair j b) q = L.quad j (proj (L.order j) (L.ratios j) y) := by
    rw [L.tri_upper, hq]
  have hU : L.tri (j + 1) (L.pair j b) q ∈ U := htri.symm ▸ L.quad_mem j _ hin
  refine ⟨_, L.stageHeight (j + 1) (L.tri (j + 1) (L.pair j b) q), hU, ?_,
    (congrArg (L.cellMap hf j) hq.symm).trans (L.cellMap_upperFace hf j b q), ?_⟩
  · rw [L.stageHeight_coe j.isLt]
    exact (L.height_mem j.isLt.le _).1.trans_lt
      ((L.height_lt_succ_iff j _ hU).2 ⟨_, hin, htri.symm⟩)
  · have key := hℓ.face_eq_of_mem hf hT hρ (j, upperFace (L.order j) b) (q := q)
    rw [Layering.stageOf_upperFace] at key
    rw [← hq]
    exact key hU

/-- **A class at the seam is removed just after it and created just before it.** -/
theorem exists_diagonals_seam (hgl : (L.system hf).IsGlued) {p p' : Y} (hp' : p' ∈ U)
    (hμ' : μ p' = p) {t : Fin L.flips} {a b : Fin 4} (hab : a < b)
    (hm : e (L.cellMap hf t (edgeMiddle a b)) = f (p, 0)) :
    (∃ j, ℓ j (edgeMiddle (L.order j 1) (L.order j 3)) = ⟨_, mem_range_self (p, 0)⟩) ∧
      ∃ j, ℓ j (edgeMiddle (L.order j 0) (L.order j 2)) = ⟨_, mem_range_self (p', 1)⟩ := by
  have hp : p ∈ U := hμ' ▸ hf.mapsTo hp'
  have hc : (L.system hf).edgeCentre t a b = f (p, 0) :=
    (hT.fixed t _ (exists_edgeMiddle_eq_zero hab.ne)).symm.trans hm
  have hoff : (L.system hf).edgeCentre t a b ∉ f '' (Uᶜ ×ˢ univ) := by
    rintro ⟨⟨r, u⟩, ⟨hr, -⟩, e'⟩
    exact hr (mem_of_book_eq hf hp (hc.symm.trans e'.symm))
  constructor
  · obtain ⟨j, hj⟩ := exists_lowerDiagCentre_eq hf hgl hab hoff
    obtain ⟨r, u, hr, hu, e₁, e₂⟩ := hℓ.lowerDiag_eq hf hT hρ j
    refine ⟨j, e₂.trans ?_⟩
    rcases (hf.eq_iff r hr p u 0).1 (e₁.symm.trans (hj.trans hc)) with
      ⟨rfl, rfl⟩ | ⟨h₁, -, -⟩ | ⟨-, h₁, -⟩
    · rfl
    · exact absurd h₁ hu.ne
    · exact absurd h₁ zero_ne_one
  · obtain ⟨j, hj⟩ := L.exists_diagCentre_eq hf hgl hab hoff
    obtain ⟨r, u, hr, hu, e₁, e₂⟩ := hℓ.diag_eq hf hT hρ j
    refine ⟨j, e₂.trans ?_⟩
    rcases (hf.eq_iff r hr p u 0).1 (e₁.symm.trans (hj.trans hc)) with
      ⟨-, rfl⟩ | ⟨h₁, -, hr'⟩ | ⟨h₀, -, -⟩
    · exact absurd hu (lt_irrefl _)
    · obtain rfl : u = 1 := Subtype.ext h₁
      obtain rfl : r = p' := hf.eq_of_map_eq hr (hμ'.trans hr'.symm)
      rfl
    · exact absurd h₀ hu.ne'

end IsLensLift

end FieldTheoryResults.Orbifold

end
