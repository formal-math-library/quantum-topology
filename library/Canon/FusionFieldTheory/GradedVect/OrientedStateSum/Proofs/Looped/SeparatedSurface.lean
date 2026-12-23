/-
A surface on the two sides of an empty slice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.InsertInterval
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductStructure
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A disjoint union of surfaces as a composite

A disjoint union of two surfaces embedded on the two sides of the slice zero of the second
direction, with a structure on its product with an interval, is a bordism of multi-index
`(1, 2, 0)`: leaving out the middle interval gives the product, the middle slice and both ends
are empty, and the two halves are the products over the summands.

## Main results

* `FusionFieldTheory.exists_separatedSurface`: the bordism.
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℕ} {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [CompactSpace S']
  {e : S ⊕ S' → (Fin r → ℝ) × (Fin 2 → ℝ)}
  (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Injective e)
  (hd : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
  (hl : ∀ x, (e (Sum.inl x)).2 = ![0, -1 / 2]) (hr : ∀ x, (e (Sum.inr x)).2 = ![0, 1 / 2])
  {g : (Fin 0 → ℝ) × (S ⊕ S') × ℝ → X} (hg : Continuous g)
  (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q))
  (hA : Continuous fun z : ((Fin 0 → ℝ) × (S ⊕ S') × ℝ) ×
      (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2))
  (hker : ∀ q (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    A q (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e q.2.1 u, c) = 0 → u = 0 ∧ c = 0)

omit [CompactSpace S] [CompactSpace S'] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] in
include he in
/-- The differential on the first summand. -/
theorem mfderiv_comp_sumInl {x : S} (u : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (e ∘ Sum.inl) x u =
      mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (Sum.inl x) u := by
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) ((ContMDiff.inl (n := ∞)).mdifferentiableAt
    (by simp)), mfderiv_sumInl (p := (Sum.inl x : S ⊕ S'))]
  rfl

omit [CompactSpace S] [CompactSpace S'] [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) ∞ S'] in
include he in
/-- The differential on the second summand. -/
theorem mfderiv_comp_sumInr {x : S'} (u : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (e ∘ Sum.inr) x u =
      mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e (Sum.inr x) u := by
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) ((ContMDiff.inr (n := ∞)).mdifferentiableAt
    (by simp)), mfderiv_sumInr]
  rfl

/-- The numbers of steps: one, two and none. -/
abbrev separatedSteps : Fin 3 → ℕ := ![1, 2, 0]

/-- The three pairs of intervals of the separated surface. -/
def separatedIntervals : ∀ i : Fin 3, IntSimplex (separatedSteps i) 0
  | 0 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 =>
    { a j _ := ![-2, -1 / 4, 1] j
      b j _ := ![-1, 1 / 4, 2] j
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt j _ := by fin_cases j <;> first | (simp; norm_num) | simp
      a_mono i j hij _ := by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
      b_mono i j hij _ := by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num }
  | 2 =>
    { a _ _ := -1
      b _ _ := 1
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt _ _ := by norm_num
      a_mono _ _ _ _ := le_rfl
      b_mono _ _ _ _ := le_rfl }

/-- The selection of two of the three intervals of the second direction. -/
def separatedSide (φ : Fin 2 →o Fin 3) : ∀ i : Fin 3, Fin (surfaceSteps i + 1) →o
    Fin (separatedSteps i + 1)
  | 0 => OrderHom.id
  | 1 => φ
  | 2 => OrderHom.id

include he hinj hd hl hr hg hA hker in
/-- **The surface cut at the empty slice.** -/
theorem exists_separatedSurface :
    ∃ t : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 separatedSteps 0,
      t.1.1 = separatedIntervals ∧
      (t.reindex (separatedSide ⟨![0, 2], by decide⟩)).1.2 0 = productGraph (fun _ => e)
        (fun i => (separatedIntervals i).reindex (separatedSide ⟨![0, 2], by decide⟩ i)) g A ∧
      (t.reindex (separatedSide ⟨![0, 1], by decide⟩)).1.2 0 =
        productGraph (fun _ => e ∘ Sum.inl)
          (fun i => (separatedIntervals i).reindex (separatedSide ⟨![0, 1], by decide⟩ i))
          (fun q => g (q.1, Sum.inl q.2.1, q.2.2)) (fun q => A (q.1, Sum.inl q.2.1, q.2.2)) ∧
      (t.reindex (separatedSide ⟨![1, 2], by decide⟩)).1.2 0 =
        productGraph (fun _ => e ∘ Sum.inr)
          (fun i => (separatedIntervals i).reindex (separatedSide ⟨![1, 2], by decide⟩ i))
          (fun q => g (q.1, Sum.inr q.2.1, q.2.2)) (fun q => A (q.1, Sum.inr q.2.1, q.2.2)) ∧
      ∀ (k : Fin 3 → ℕ) (φ : ∀ i, Fin (k i + 1) →o Fin (separatedSteps i + 1)) (i : Fin 3),
        (i : ℕ) < 2 → (∀ a b, φ i a = φ i b) → (t.reindex φ).1.2 0 = ∅ := by
  have hcoord : ∀ x, (e x).2 0 = 0 ∧ ((e x).2 1 = -1 / 2 ∨ (e x).2 1 = 1 / 2) := by
    rintro (x | x)
    · rw [hl]; exact ⟨rfl, Or.inl rfl⟩
    · rw [hr]; exact ⟨rfl, Or.inr rfl⟩
  let δ := separatedSide ⟨![0, 2], by decide⟩
  let I := fun i => (separatedIntervals i).reindex (δ i)
  obtain ⟨σ, hσI, hσG⟩ := exists_productStrSimplex (l := 0) (H := fun _ => e)
    (he.comp contMDiff_snd) (fun _ => hinj) (fun _ x => hd x) I
    ((isCompact_range (continuous_fst.comp (he.continuous.comp continuous_snd))).isBounded)
    (fun t x => by rw [(hcoord x).1]; exact ⟨show (-1 : ℝ) < 0 by norm_num, zero_lt_one⟩)
    (fun t x => by
      refine ⟨show (-1 : ℝ) < _ from ?_, show _ < (1 : ℝ) from ?_⟩ <;>
        rcases (hcoord x).2 with h | h <;> rw [h] <;> norm_num)
    hg A hA hker
  let p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) E 3 3 1 surfaceSteps 0 :=
    ⟨(I, fun _ => productGraph (fun _ => e) I g A), ⟨r, fun _ => ⟨σ, hσI, hσG⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  have hend : ∀ i, δ i 0 = 0 ∧ δ i (Fin.last _) = Fin.last _ := fun i => by fin_cases i <;> decide
  have hbox : boxFamily separatedIntervals = boxFamily I := by
    ext z
    refine forall_congr' fun i => ?_
    show _ ↔ (separatedIntervals i).a (δ i 0) z.2 < _ ∧
      _ < (separatedIntervals i).b (δ i (Fin.last _)) z.2
    rw [(hend i).1, (hend i).2]
  have hpt : ∀ z ∈ productGraph (fun _ : Fin 0 → ℝ => e) I g A, ∃ q ∈ productDomain I,
      z.1.1.2.1 = ![(e q.2.1).2 0, (e q.2.1).2 1, q.2.2] := by
    rintro _ ⟨q, hq, u, c, rfl⟩
    exact ⟨q, hq, withHeight_snd _ _⟩
  obtain ⟨t, ht, htp⟩ := exists_reindex_eq p separatedIntervals δ rfl hbox (by
    rintro β i j x ⟨z, hz, rfl⟩ ha hb
    obtain ⟨q, hq, hz'⟩ := hpt z hz
    rw [hz'] at ha hb
    fin_cases i
    · exact Or.inl ⟨j, hz' ▸ ha, hz' ▸ hb⟩
    · exfalso
      rcases (hcoord q.2.1).2 with h | h <;> fin_cases j <;>
        simp [separatedIntervals, h] at ha hb <;> linarith
    · exact Or.inl ⟨j, hz' ▸ ha, hz' ▸ hb⟩)
  have htG : t.1.2 0 = productGraph (fun _ => e) I g A := congrArg (fun s => s.2 0) ht
  have htI : t.1.1 = separatedIntervals := congrArg Prod.fst ht
  refine ⟨t, htI, congrArg (fun s : StableStrTuple _ _ _ _ _ _ _ => s.1.2 0) htp, ?_, ?_,
    fun k φ i hi hφ => ?_⟩
  · show t.1.2 0 ∩ _ = _
    rw [htG, htI]
    ext z
    constructor
    · rintro ⟨⟨⟨t₀, x | x, s⟩, hq, u, c, rfl⟩, hzb⟩
      · refine ⟨(t₀, x, s), hq, u, c, ?_⟩
        rw [mfderiv_comp_sumInl he]
        rfl
      · have h : (withHeight r (e (Sum.inr x), s)).2 1 < 1 / 4 := (hzb 1).2
        rw [withHeight_snd, hr] at h
        norm_num at h
    · rintro ⟨⟨t₀, x, s⟩, hq, u, c, rfl⟩
      refine ⟨⟨(t₀, Sum.inl x, s), hq, u, c, ?_⟩, fun i => ?_⟩
      · rw [mfderiv_comp_sumInl he]
        rfl
      · show _ < (withHeight r (e (Sum.inl x), s)).2 i ∧ (withHeight r (e (Sum.inl x), s)).2 i < _
        rw [withHeight_snd, hl]
        fin_cases i
        · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
        · exact ⟨show (-2 : ℝ) < -1 / 2 by norm_num, show (-1 / 2 : ℝ) < 1 / 4 by norm_num⟩
        · exact hq
  · show t.1.2 0 ∩ _ = _
    rw [htG, htI]
    ext z
    constructor
    · rintro ⟨⟨⟨t₀, x | x, s⟩, hq, u, c, rfl⟩, hzb⟩
      · have h : -1 / 4 < (withHeight r (e (Sum.inl x), s)).2 1 := (hzb 1).1
        rw [withHeight_snd, hl] at h
        norm_num at h
      · refine ⟨(t₀, x, s), hq, u, c, ?_⟩
        rw [mfderiv_comp_sumInr he]
        rfl
    · rintro ⟨⟨t₀, x, s⟩, hq, u, c, rfl⟩
      refine ⟨⟨(t₀, Sum.inr x, s), hq, u, c, ?_⟩, fun i => ?_⟩
      · rw [mfderiv_comp_sumInr he]
        rfl
      · show _ < (withHeight r (e (Sum.inr x), s)).2 i ∧ (withHeight r (e (Sum.inr x), s)).2 i < _
        rw [withHeight_snd, hr]
        fin_cases i
        · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
        · exact ⟨show (-1 / 4 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 2 by norm_num⟩
        · exact hq
  · show t.1.2 0 ∩ _ = _
    rw [htG, htI]
    refine eq_empty_of_forall_notMem fun z ⟨hz, hzb⟩ => ?_
    obtain ⟨q, -, hz'⟩ := hpt z hz
    have h := hzb i
    rw [hz'] at h
    change (separatedIntervals i).a (φ i 0) _ < _ ∧
      _ < (separatedIntervals i).b (φ i (Fin.last _)) _ at h
    rw [hφ (Fin.last _) 0] at h
    generalize φ i 0 = c at h
    fin_cases i
    · fin_cases c <;> simp [separatedIntervals, (hcoord q.2.1).1] at h <;> linarith
    · rcases (hcoord q.2.1).2 with h' | h' <;> fin_cases c <;>
        simp [separatedIntervals, h'] at h <;> linarith [h.1, h.2]
    · exact absurd hi (by norm_num)

end FusionFieldTheory
