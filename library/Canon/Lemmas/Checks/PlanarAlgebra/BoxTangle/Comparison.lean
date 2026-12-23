import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Carry
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.CutOut
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Homeomorphic
import Canon.Lemmas.Checks.PlanarAlgebra.TangleClasses

/-!
# Labelled tangles and tangles that are cut out of drawings

Let tangles in the standard box be cut out of drawings of two lists of slices. They are isotopic
exactly when the lists give the same labelled tangle, and also exactly when they are homeomorphic.

## Main results

* `Checks.BoxTangle.IsCutOut.ofWord_eq`: homeomorphic tangles are given by the same labelled tangle.
* `Checks.BoxTangle.IsCutOut.isotopic_of_ofWord_eq`: tangles that are given by the same labelled
  tangle are isotopic.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs Slice)
open Checks.LabelledTangle
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' : LabelledBoxTangle L k} {ι κ : Type} {f : ι → Sigma L}
  {f' : κ → Sigma L} {J : ℕ → ℂ ≃ₜ ℂ} {c c' : ι → ℂ ≃ₜ ℂ} {A A' S S' : Set ℂ} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ} {x : List (Slice ι)} {y : List (Slice κ)}

/-- Tangles with isotopic pictures are isotopic. -/
theorem IsCutOut.isotopic_of_isoIn (hT : IsCutOut J T f v ρ S) (hT' : IsCutOut J T' f v' ρ' S')
    {u u' : List (Slice ι)} (hS : IsBoxDrawing (colour f) k u v ρ S)
    (hS' : IsBoxDrawing (colour f) k u' v' ρ' S') (h : IsoIn (colour f) k k u u')
    (hu : ShadedPlanar.Valid (colour f) false k u k) (hd : (discs u).Nodup)
    (hm : ∀ i, i ∈ discs u) : T.Isotopic T' := by
  obtain ⟨φ, hφ, hφk, rfl, hφv⟩ := hS.exists_image_eq h hu hd hm hS'
  obtain ⟨c, hc, hT⟩ := hT
  have h1 : ∀ i, ∀ z ∈ standardBox (f i).1, φ (c i z) = v' i + ρ' i * J (f i).1 z :=
    fun i z hz => by
      obtain ⟨s, hs⟩ := hc.isTurn (f i).1
      rw [hc.apply_eq, hφv i _ (mem_ball_zero_iff.1 (hs.subset (mem_image_of_mem _ hz))).le]
  obtain ⟨T'', hT1, hT2⟩ := hT.exists_isCutOut (S := φ '' S) hc.isTurn hS'.pos hφ hφk h1 fun z => by
    rw [φ.injective.mem_set_image, mem_ofPred_eq, mem_inter_iff, and_assoc]
  exact hT1.trans (hT2.isotopic hT')

/-- A drawing in the standard box is one with renamed boxes. -/
theorem IsBoxDrawing.relabel {v : κ → ℂ} {ρ : κ → ℝ}
    (h : IsBoxDrawing (colour f') k (up (colour f') y) v ρ S) (τ : ι ≃ κ) :
    IsBoxDrawing (colour (f' ∘ τ)) k (up (colour (f' ∘ τ)) (y.map (Slice.map τ.symm)))
      (v ∘ τ) (ρ ∘ τ) S where
  isDrawing := by
    obtain ⟨δ, hδ, hD⟩ := h.isDrawing
    rw [← up_map (X := colour f') (X' := colour (f' ∘ τ)) (τ := τ.symm)
      fun i => congrArg (colour f') (τ.apply_symm_apply i)]
    exact ⟨δ, hδ, isDrawing_map hD τ⟩
  pos i := h.pos (τ i)
  subset i := h.subset (τ i)
  disjoint i j hij := h.disjoint (τ.injective.ne hij)
  mem_iff i := h.mem_iff (τ i)

/-- A tangle is drawn with renamed boxes. -/
theorem IsDrawnBy.relabel {m : κ → ℕ} {c : κ → ℂ ≃ₜ ℂ} {v : κ → ℂ} {ρ : κ → ℝ} {θ : ℂ ≃ₜ ℂ}
    (h : IsDrawnBy k J A m c v ρ S θ) (τ : ι ≃ κ) :
    IsDrawnBy k J A (m ∘ τ) (c ∘ τ) (v ∘ τ) (ρ ∘ τ) S θ where
  fix := h.fix
  image_inner i := h.image_inner (τ i)
  mem_iff z hz hz' := h.mem_iff z hz fun i => τ.apply_symm_apply i ▸ hz' (τ.symm i)
  mark i := h.mark (τ i)
  gap i := h.gap (τ i)

/-- Homeomorphic tangles that are cut out of drawings are given by the same labelled tangle. -/
theorem IsCutOut.ofWord_eq {v' : κ → ℂ} {ρ' : κ → ℝ} (hT : IsCutOut J T f v ρ S)
    (hT' : IsCutOut J T' f' v' ρ' S') (h : IsHomeomorphic T T')
    (hS : IsBoxDrawing (colour f) k (up (colour f) x) v ρ S)
    (hS' : IsBoxDrawing (colour f') k (up (colour f') y) v' ρ' S')
    (hx : PlanarAlgebraB.Valid false k (label f x) k)
    (hy : PlanarAlgebraB.Valid false k (label f' y) k) (hxd : (discs x).Nodup)
    (hxm : ∀ i, i ∈ discs x) (hyd : (discs y).Nodup) (hym : ∀ i, i ∈ discs y) :
    PlanarAlgebraB.TangleB.ofWord _ hx = PlanarAlgebraB.TangleB.ofWord _ hy := by
  have hι : Finite ι := finite_univ_iff.1 ((discs x).finite_toSet.subset fun i _ => hxm i)
  have hκ : Finite κ := finite_univ_iff.1 ((discs y).finite_toSet.subset fun i _ => hym i)
  obtain ⟨T₁, c, A, r, θ, h1, h2, h3, h4, h5⟩ := hT.exists_isDrawnBy hS
  obtain ⟨T₁', c', A', r', θ', h1', h2', h3', h4', h5'⟩ := hT'.exists_isDrawnBy hS'
  obtain ⟨φ, hφ, hφc, h6⟩ := h2.exists_of_isHomeomorphic
    (((IsHomeomorphic.of_isotopic h1.symm).trans h).trans (.of_isotopic h1'))
  obtain ⟨h7, τ, rfl, hτ⟩ := h6.exists_equiv h2'
  choose s hs using hT.choose_spec.1.isTurn
  -- the second drawing with the names of the first one
  have h8 : label (f' ∘ τ) (y.map (Slice.map τ.symm)) = label f' y := label_map τ y
  have h9 : IsBoxDrawing (colour (f' ∘ τ)) k (up (colour (f' ∘ τ)) (y.map (Slice.map τ.symm)))
      (v' ∘ τ) (r' ∘ τ) S' := h4'.relabel τ
  have h10 := h5'.relabel τ
  have hd : discs (y.map (Slice.map τ.symm)) = (discs y).map τ.symm := by
    rw [← shift_zero_comp_map, ShadedPlanar.discs_map_shift]
  have hp : ∀ z : List (Slice ι), PlanarAlgebraB.Valid false k (label (f' ∘ τ) z) k →
      (discs z).Nodup → (∀ i, i ∈ discs z) →
      ∃ P : ShadedPlanar.Picture (colour (f' ∘ τ)) (false, k),
        P.word = draw (colour (f' ∘ τ)) k z := fun z hz hzd hzm => by
    have h11 : discs (draw (colour (f' ∘ τ)) k z) = (discs z).reverse := by
      rw [draw, ShadedPlanar.discs_append, discs_mins, discs_up, List.nil_append]
    exact ⟨⟨_, two_mul k ▸ valid_draw hz, h11 ▸ List.nodup_reverse.2 hzd,
      fun i => h11 ▸ List.mem_reverse.2 (hzm i)⟩, rfl⟩
  obtain ⟨P, hP⟩ := hp x hx hxd hxm
  obtain ⟨P', hP'⟩ := hp _ (h8 ▸ hy) (hd ▸ hyd.map τ.symm.injective) fun i => by
    rw [hd]
    exact List.mem_map.2 ⟨τ i, hym _, τ.symm_apply_apply i⟩
  refine (ofWord_eq_of_isotopic (two_mul k) hx (h8 ▸ hy) hP hP' (isotopic_of_isDrawnBy hs hP hP' h3
    (fun i => h3' (τ i)) h4 h9 h5 h10 hφc hφ ?_
    (fun i => (image_comp _ _ _).symm.trans (hτ i).1) fun i j => (hτ i).2 j j rfl)).trans ?_
  · have h12 : A ⊆ standardBox k := h2.1 ▸ inter_subset_right
    have h13 : A' ⊆ standardBox k := h2'.1 ▸ inter_subset_right
    rw [inter_eq_left.2 h12, inter_eq_left.2 h13, h7]
  · congr 1

/-- A tangle is cut out of a drawing with renamed boxes. -/
theorem IsCutOut.relabel {v : κ → ℂ} {ρ : κ → ℝ} (h : IsCutOut J T f' v ρ S) (τ : ι ≃ κ) :
    IsCutOut J T (f' ∘ τ) (v ∘ τ) (ρ ∘ τ) S := by
  obtain ⟨c, hc, hA, σ, hσ⟩ := h
  refine ⟨c ∘ τ, ⟨hc.isTurn, fun i => hc.isOrientedDiffeo (τ i), fun i => hc.apply_eq (τ i)⟩,
    hA.trans ?_, τ.trans σ, fun i => hσ (τ i)⟩
  ext z
  exact and_congr_right fun _ => τ.surjective.forall

/-- Tangles with drawings that give the same labelled tangle are isotopic. -/
theorem IsCutOut.isotopic_of_ofWord_eq {v' : κ → ℂ} {ρ' : κ → ℝ} {u : List (Slice ι)}
    (hT : IsCutOut J T f v ρ S) (hT' : IsCutOut J T' f' v' ρ' S')
    (hS : IsBoxDrawing (colour f) k u v ρ S) (hu : IsoIn (colour f) k k u (up (colour f) x))
    (hS' : IsBoxDrawing (colour f') k (up (colour f') y) v' ρ' S')
    {hx : PlanarAlgebraB.Valid false k (label f x) k}
    {hy : PlanarAlgebraB.Valid false k (label f' y) k} (hxd : (discs x).Nodup)
    (hxm : ∀ i, i ∈ discs x) (hyd : (discs y).Nodup) (hym : ∀ i, i ∈ discs y)
    (h : PlanarAlgebraB.TangleB.ofWord _ hx = PlanarAlgebraB.TangleB.ofWord _ hy) :
    T.Isotopic T' := by
  obtain ⟨σ, rfl, hσ⟩ := exists_equiv_isoIn_up h hxd hxm hyd hym
  have h1 := (hu.trans hσ).symm
  have h2 : discs (up (colour (f' ∘ σ)) (y.map (Slice.map σ.symm))) =
      ((discs y).map σ.symm).reverse := by
    rw [discs_up, ← shift_zero_comp_map, ShadedPlanar.discs_map_shift]
  refine ((hT'.relabel σ).isotopic_of_isoIn hT (hS'.relabel σ) hS h1
    (valid_up ((label_map σ y).symm ▸ hy) 0) ?_ fun i => ?_).symm
  · rw [h2]
    exact List.nodup_reverse.2 (hyd.map σ.symm.injective)
  · rw [h2]
    exact List.mem_reverse.2 (List.mem_map.2 ⟨σ i, hym _, σ.symm_apply_apply i⟩)

end Checks.BoxTangle

end
