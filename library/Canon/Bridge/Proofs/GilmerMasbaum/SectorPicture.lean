/-
The plane picture of two lollipops round one hole, in the strip of a chart.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# Two lollipops round one hole

A tangle ends at the legs of petals round a hole, the petals pass through a box over the hole with
petals hanging from above, and a second tangle starts at their legs.  Read in the strip of a
chart, split tangles in the box make flat tangles of the two matchings with the matching of the
petals between them, and the element of the box makes the band of the petals.

## Main definitions

* `Canon.BHMVPlanar.sectorMap`, `Canon.BHMVPlanar.sectorBox`: the strip and the box in it.
* `Canon.BHMVPlanar.sectorSet`: the picture outside the box.
* `Canon.BHMVPlanar.sectorMatching`, `Canon.BHMVPlanar.sectorLoops`: the matching and the loops.

## Main results

* `Canon.BHMVPlanar.isPlanarTangle_sectorSet`
* `Canon.BHMVPlanar.sum_smul_sectorMatching`
-/

noncomputable section

open Set Function Real Sum CategoryTheory
open Canon.PlanarMatching (petalSize petalMatching leftBend rightBend loopCount)
open Canon.Skein (IsPlanarTangle stripEnd IsPositiveEmbedding)
open Canon.Skein.Encircling (SplitTangle)
open scoped ContDiff

namespace Canon.BHMVPlanar

/-- The strip of levels from `-2` to `9` round the hole of centre `3`, from the strip of levels
from `-1` to `1`. -/
def sectorMap (u : ℝ × ℝ) : ℝ × ℝ := (3 + 2 * u.1, 7 / 2 + 11 / 2 * u.2)

/-- The strip of levels from `-1` to `1`, from the strip round the hole. -/
def sectorInv (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 - 3) / 2, (p.2 - 7 / 2) / (11 / 2))

lemma sectorMap_sectorInv (p : ℝ × ℝ) : sectorMap (sectorInv p) = p := by
  ext <;> simp [sectorMap, sectorInv] <;> ring

lemma sectorInv_sectorMap (u : ℝ × ℝ) : sectorInv (sectorMap u) = u := by
  ext <;> simp [sectorMap, sectorInv]

lemma injective_sectorInv : Injective sectorInv := LeftInverse.injective sectorMap_sectorInv

lemma continuous_sectorInv : Continuous sectorInv :=
  ((continuous_fst.sub continuous_const).div_const _).prodMk
    ((continuous_snd.sub continuous_const).div_const _)

/-- The strip round the hole makes a positive chart of the slab. -/
lemma isPositiveEmbedding_slabMap_sectorMap :
    IsPositiveEmbedding (standardOrientation 3) (slabMap sectorMap) := by
  have hd : ∀ p : ℝ × ℝ, ∀ v, fderiv ℝ sectorMap p v = (2 * v.1, 11 / 2 * v.2) := fun p v => by
    have h : HasFDerivAt sectorMap (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((11 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (((hasFDerivAt_fst (p := p)).const_mul (2 : ℝ)).const_add 3).prodMk
        (((hasFDerivAt_snd (p := p)).const_mul (11 / 2 : ℝ)).const_add (7 / 2))
    rw [h.fderiv]
    simp
  refine isPositiveEmbedding_slabMap (by unfold sectorMap; fun_prop)
    (LeftInverse.injective sectorInv_sectorMap) fun p => ?_
  simp [hd]

variable {a b : Fin 1 → ℕ} (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j))

/-- The box over the hole, in the strip. -/
def sectorBox (u : ℝ × ℝ) : ℝ × ℝ := sectorInv ((B 0).chart u)

lemma contDiff_sectorBox : ContDiff ℝ ∞ (sectorBox B) := by
  have h : ContDiff ℝ ∞ sectorInv := by unfold sectorInv; fun_prop
  exact h.comp (B 0).contDiff

lemma injective_sectorBox : Injective (sectorBox B) :=
  injective_sectorInv.comp (B 0).injective

lemma sectorMap_sectorBox (u : ℝ × ℝ) : sectorMap (sectorBox B u) = (B 0).chart u :=
  sectorMap_sectorInv _

/-- The box lies over the interval of the strip. -/
lemma abs_sectorBox_fst_lt {u : ℝ × ℝ} (hu : |u.1| ≤ 1) : |(sectorBox B u).1| < 1 := by
  have h := abs_lt.1 (chart_bounds (B := B) (j := 0) hu).1
  simp only [petalCentre] at h
  norm_num at h
  simp only [sectorBox, sectorInv, abs_lt]
  constructor <;> linarith

/-- The picture outside the box: two tangles and the parts of the petals between them. -/
def sectorSet (T₁ T₂ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  sectorInv '' (T₁ ∪ (⋃ s, ⋃ w, sidePiece B 0 s w) ∪ T₂)

/-- The matchings on the two bundles of the petals made by the matchings in the box. -/
def sectorPair (μ μ' : PlanarMatching 0 (a 0 + b 0)) :
    ∀ j : Fin 1, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)
  | 0 => (leftBend.symm μ', rightBend.symm μ)

/-- The matching of the picture with matchings below and above in the box. -/
def sectorMatching {m n : ℕ} (P : PlanarMatching m (petalSize a))
    (R : PlanarMatching (petalSize b) n) (μ μ' : PlanarMatching 0 (a 0 + b 0)) :
    PlanarMatching m n :=
  (P.comp (petalMatching (sectorPair μ μ'))).comp R

/-- The loops of the picture with matchings below and above in the box. -/
def sectorLoops {m n : ℕ} (P : PlanarMatching m (petalSize a))
    (R : PlanarMatching (petalSize b) n) (μ μ' : PlanarMatching 0 (a 0 + b 0)) : ℕ :=
  loopCount P (petalMatching (sectorPair μ μ')) +
    loopCount (P.comp (petalMatching (sectorPair μ μ'))) R

variable {m n : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} {T₁ T₂ : Set (ℝ × ℝ)}
  {P : PlanarMatching m (petalSize a)} {R : PlanarMatching (petalSize b) n} {k₁ k₂ : ℕ}

omit B in
lemma four_le_netHeight_one : (4 : ℝ) ≤ netHeight 1 := four_le_netHeight 1

/-- The picture stays over the interval of the strip. -/
lemma abs_fst_sectorSet_lt (h₁ : ∀ p ∈ T₁, |p.1 - 3| < 2) (h₂ : ∀ p ∈ T₂, |p.1 - 3| < 2) :
    ∀ z ∈ sectorSet B T₁ T₂, |z.1| < 1 := by
  rintro _ ⟨p, hp, rfl⟩
  have h : |p.1 - 3| < 2 := by
    rcases hp with (hp | hp) | hp
    · exact h₁ p hp
    · obtain ⟨s, w, hp⟩ := by simpa only [mem_iUnion] using hp
      have := (sidePiece_bounds (B := B) four_le_netHeight_one hp).1
      simp only [petalCentre] at this
      norm_num at this
      linarith
    · exact h₂ p hp
  rw [abs_lt] at h ⊢
  simp only [sectorInv]
  constructor <;> linarith

/-- The ends of the row of the box lie in the picture. -/
lemma sectorBox_end_mem (r : Fin (a 0 + b 0)) :
    sectorBox B ((B 0).row r, -1) ∈ sectorSet B T₁ T₂ ∧
      sectorBox B ((B 0).row r, 1) ∈ sectorSet B T₁ T₂ := by
  obtain ⟨w, rfl⟩ := (PlanarMatching.leftPlace (a 0) (b 0)).surjective r
  rw [(B 0).row_leftPlace]
  refine ⟨mem_image_of_mem _ (.inl (.inr (mem_iUnion₂.2 ⟨true, w.map Fin.rev Fin.rev, ?_⟩))),
    mem_image_of_mem _ (.inl (.inr (mem_iUnion₂.2 ⟨false, w, ?_⟩)))⟩
  · have h := (sidePiece_spec (B := B) (j := 0) true (w.map Fin.rev Fin.rev)).2.2.1
    rwa [boxEnd, show (w.map Fin.rev Fin.rev).map Fin.rev Fin.rev = w from by
      rcases w with i | i <;> simp] at h
  · exact (sidePiece_spec (B := B) (j := 0) false w).2.2.1

/-- The open box avoids the picture and the tails of the strip. -/
lemma sectorBox_notMem (h₁ : IsPlanarTangle x (petalRow a) (-2) (-(4 / 5)) T₁ P k₁)
    (h₂ : IsPlanarTangle (petalRow b) x' (netHeight 1 + 4 / 5) 9 T₂ R k₂) {u : ℝ × ℝ}
    (hu₁ : |u.1| < 1) (hu₂ : |u.2| < 1) :
    sectorBox B u ∉ sectorSet B T₁ T₂ ∧ |(sectorBox B u).2| < 1 := by
  obtain ⟨hlo, hhi⟩ := (chart_bounds (B := B) (j := 0) hu₁.le).2
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, e⟩
    obtain rfl : p = (B 0).chart u := injective_sectorInv e
    rcases hp with (hp | hp) | hp
    · linarith [(h₁.level_mem hp).2]
    · obtain ⟨s, w, hp⟩ := by simpa only [mem_iUnion] using hp
      have e2 := congrArg Prod.snd (eq_boxEnd_of_chart_mem (B := B) four_le_netHeight_one hu₁.le
        ⟨(abs_lt.1 hu₂).1.le, (abs_lt.1 hu₂).2.le⟩ hp)
      cases s <;> simp [boxEnd] at e2 <;> simp [e2] at hu₂
    · linarith [(h₂.level_mem hp).1]
  · simp only [sectorBox, sectorInv, abs_lt]
    constructor <;> linarith

/-- **Split tangles make flat tangles of the picture.** -/
theorem isPlanarTangle_sectorSet (h₁ : IsPlanarTangle x (petalRow a) (-2) (-(4 / 5)) T₁ P k₁)
    (h₂ : IsPlanarTangle (petalRow b) x' (netHeight 1 + 4 / 5) 9 T₂ R k₂)
    (T : SplitTangle (B 0).row) :
    IsPlanarTangle (fun i => (x i - 3) / 2) (fun i => (x' i - 3) / 2) (-1) 1
      (sectorSet B T₁ T₂ ∪ sectorBox B '' (T.lower ∪ T.upper))
      (sectorMatching P R T.lowerMatching T.upperMatching)
      (k₁ + k₂ + T.circles + sectorLoops P R T.lowerMatching T.upperMatching) := by
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  let T' : ∀ j : Fin 1, SplitTangle (B j).row := fun j => match j with | 0 => T
  have hm := isPlanarTangle_petalMiddle (B := B) four_le_netHeight_one T'
  have hY0 : (-(4 / 5) : ℝ) < netHeight 1 + 4 / 5 := by rw [hY]; norm_num
  have h := (h₁.stack (by norm_num) hY0 (strictMono_petalRow a).injective hm).stack
    (by rw [hY]; norm_num) (by rw [hY]; norm_num) (strictMono_petalRow b).injective h₂
  have h' := h.image continuous_sectorInv injective_sectorInv (a' := -1) (b' := 1)
    (x' := fun i => (x i - 3) / 2) (y' := fun i => (x' i - 3) / 2)
    (fun i => by simp [sectorInv]; norm_num) (fun i => by simp [sectorInv]; norm_num) fun p hp => by
      simp only [sectorInv, mem_Icc] at hp ⊢
      refine ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, fun e => by linarith, fun e => by linarith⟩
  have hX : (fun j => boxDiagram (T' j)) = sectorPair T.lowerMatching T.upperMatching :=
    funext fun j => by fin_cases j; rfl
  rw [hX] at h'
  convert h' using 1
  · rw [sectorSet, show sectorBox B '' (T.lower ∪ T.upper) =
      sectorInv '' ((B 0).chart '' (T.lower ∪ T.upper)) from image_comp sectorInv (B 0).chart _,
      ← image_union]
    refine congrArg (image sectorInv) ?_
    rw [petalMiddle, show ∀ f : Fin 1 → Set (ℝ × ℝ), (⋃ j, f j) = f 0 from fun f => iSup_unique (f := f)]
    show _ = T₁ ∪ ((⋃ s, ⋃ w, sidePiece B 0 s w) ∪ (B 0).chart '' (T.lower ∪ T.upper)) ∪ T₂
    ac_rfl
  · rfl
  · rw [Fintype.sum_unique]
    show k₁ + k₂ + T.circles + (loopCount P _ + loopCount _ R) = k₁ + T.circles + _ + k₂ + _
    omega

variable {K : Type*} [Field K] {δ : K}

omit B in
open TL in
/-- **The box makes the band.** The element of the box between two diagrams of the picture is the
band of the petals between them. -/
theorem sum_smul_sectorMatching (ε : K) (P : PlanarMatching m (petalSize a))
    (R : PlanarMatching (petalSize b) n) :
    ∑ μ, ∑ μ', (ε * (gramMatrix δ (a 0 + b 0))⁻¹ μ μ' * δ ^ sectorLoops P R μ μ') •
        diagram δ (sectorMatching P R μ μ') =
      ε • (diagram δ P ≫ petalBand δ a b ≫ diagram δ R) := by
  classical
  let f : PlanarMatching 0 (a 0 + b 0) × PlanarMatching 0 (a 0 + b 0) ≃
      ∀ j : Fin 1, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j) :=
    ((Equiv.prodCongr rightBend.symm leftBend.symm).trans (Equiv.prodComm _ _)).trans
      (Equiv.piUnique fun j : Fin 1 => PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)).symm
  rw [← Fintype.sum_prod_type', petalBand, Preadditive.sum_comp, Preadditive.comp_sum,
    Finset.smul_sum, ← f.sum_comp]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hf : f μ = sectorPair μ.1 μ.2 :=
    funext fun j => by fin_cases j; rfl
  rw [hf, Fintype.prod_unique]
  show _ = ε • (diagram δ P ≫ ((gramMatrix δ (a 0 + b 0))⁻¹ (rightBend (rightBend.symm μ.1))
    (leftBend (leftBend.symm μ.2)) • _) ≫ _)
  simp only [Equiv.apply_symm_apply, Linear.smul_comp, Linear.comp_smul]
  rw [← Category.assoc, diagram_comp, Linear.smul_comp, diagram_comp, sectorMatching, sectorLoops]
  simp only [smul_smul, pow_add]
  congr 1
  ring

end Canon.BHMVPlanar

end
