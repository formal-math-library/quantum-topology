/-
Two moves commute up to the sum of their degrees, towards Habiro's Theorem 5.12.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.CableCopies
import Canon.Bridge.Proofs.Clasper.SlabCommutator.DataRealised
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Main
import Canon.Bridge.Proofs.Clasper.SlabCommutator.PlugTilt

/-!
# Two moves commute up to the sum of their degrees

Each of two moves on the straight tangle is, up to higher degrees, a pure braid plugged into the
passes of a zigzag.  The second tangle, made translatable, slides through the box of the first
and becomes there the tangle of its shifted copies, of the degree of the second move.

## Main results

* `Canon.SlabTangle.exists_congr_plug`
* `Canon.SlabTangle.exists_pair_of_slide`
-/

noncomputable section

open scoped commutatorElement ContDiff
open Set

namespace Canon.SlabTangle

open BraidGroup (ofWord toPerm pureBraidGroup)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n m R : ℕ}

/-- A move on the straight tangle is, up to higher degrees, a pure braid plugged into passes. -/
theorem exists_congr_plug {M : ℕ} {d : MoveData n 0 M} {e : V → V} {Γ η : SlabTangle n 0}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ) {q : Fin n → Fin R → Fin m}
    {τ : Fin n → Fin R → ℝ → ℝ} (hp : IsPasses Γ e q τ) (hΓ : Γ.IsIsotopic (straight n 0))
    (hR : 2 * M + 4 ≤ R) (hd : IsDataMove d (straight n 0) η) :
    ∃ (w : BraidWord m) (hw : toPerm (ofWord w) = 1),
      (⟨ofWord w, hw⟩ : pureBraidGroup m) ∈
        (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries M ∧
      IsCongruent (2 * (M + 2)) η (hc.plug (braidTangle w hw)) := by
  obtain ⟨w, hw, hmem, δ, hδ, hiso⟩ := exists_isDataMove_plug hc hp hR hd
  have h := hd.isCongruent hδ (.symm _ _ hΓ)
  rw [d.weight_eq] at h
  exact ⟨w, hw, hmem, .trans _ _ _ h.succ_of_odd (.symm _ _ (hiso.isCongruent _))⟩

/-- Two moves on the straight tangle have, up to higher degrees, representatives that commute up
to the sum of their degrees, if there are passes with a translatable tangle through them and, for
every bound on the shifts, passes through which every translatable tangle slides. -/
theorem exists_pair_of_slide {N M M' m' R' : ℕ} {d : MoveData n 0 M} {d' : MoveData n 0 M'}
    {η η' : SlabTangle n 0} (hd : IsDataMove d (straight n 0) η)
    (hd' : IsDataMove d' (straight n 0) η') (hR' : 2 * M' + 4 ≤ R')
    {g : ℝ → ℝ} (hg : StrictMono g) (hgc : ContDiff ℝ ∞ g) {c r : ℝ} (hr : 0 < r)
    {Γ' : SlabTangle n 0}
    (hc' : Crosses (BraidWord.coordMap g fun z => c + r * z) (∅ : Finset (Fin m')) Γ')
    {q' : Fin n → Fin R' → Fin m'} {τ' : Fin n → Fin R' → ℝ → ℝ}
    (hp' : IsPasses Γ' (BraidWord.coordMap g fun z => c + r * z) q' τ')
    (hΓ' : Γ'.IsIsotopic (straight n 0)) (htilt : Γ'.IsTranslatable) (own : Fin m' → Fin n)
    (hband : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Γ'.toFun i t 2 ∈ Icc (c - r) (c + 2 * r) →
      ∃ p, own p = i ∧ ∃ z ∈ Icc (-1 : ℝ) 2,
        Γ'.toFun i t = BraidWord.coordMap g (fun z => c + r * z) (slotLine p z))
    (hcopies : ∃ θ > (0 : ℝ), ∀ {K : ℕ} {π : Fin K → Fin n} {o : Fin K → ℝ} {F : ℝ → ℝ}
      (hs : IsShift Γ' π o F), (∀ k, o k ∈ Icc 0 θ) → hs.copies.IsIsotopic (straight K 0))
    (hslide : ∀ Y : SlabTangle n 0, Y.IsTranslatable → ∃ θ > (0 : ℝ), ∀ θ' > (0 : ℝ), θ' ≤ θ →
      ∃ (e : V → V) (Γ : SlabTangle n 0) (hc : Crosses e (∅ : Finset (Fin m)) Γ)
        (q : Fin n → Fin R → Fin m) (τ : Fin n → Fin R → ℝ → ℝ) (π : Fin m → Fin n)
        (o : Fin m → ℝ), 2 * M + 4 ≤ R ∧ IsPasses Γ e q τ ∧ Γ.IsIsotopic (straight n 0) ∧
        Function.Surjective π ∧ StrictMono (fun k => (π k : ℝ) + 1 + o k) ∧
        (∀ k, o k ∈ Icc 0 θ') ∧ ∀ {F : ℝ → ℝ} (hs : IsShift Y π o F) (X : SlabTangle m 0),
          ((hc.plug X).stackOn Y).IsIsotopic (hc.plug (X.stackOn hs.copies)) ∧
            (Y.stackOn (hc.plug X)).IsIsotopic (hc.plug (hs.copies.stackOn X))) :
    ∃ σ τ : SlabTangle n 0, IsCongruent (2 * (M + 2)) η σ ∧ IsCongruent (2 * (M' + 2)) η' τ ∧
      ⁅cls N σ, cls N τ⁆ ∈ level n 0 N (2 * (M + M' + 2)) := by
  obtain ⟨w', hw', hmem', hη'⟩ := exists_congr_plug hc' hp' hΓ' hR' hd'
  set Y := hc'.plug (trackTangle w' hw' _ (isDepth_thirdDepth w')) with hYdef
  have hYη : IsCongruent (2 * (M' + 2)) η' Y := .trans _ _ _ hη'
    ((hc'.plug_isIsotopic (isIsotopic_trackTangle hw' (isDepth_midDepth w')
      (isDepth_thirdDepth w'))).isCongruent _)
  have hYt : Y.IsTranslatable := hc'.isTranslatable_plug (c := c) hr.ne'
    (fun x => by simp [BraidWord.coordMap]) (fun x => by simp [BraidWord.coordMap]) htilt
    fun p t _ => by simp [trackTangle_toFun]
  -- how small the shifts have to be
  obtain ⟨θ₁, hθ₁, hY⟩ := hYt.exists_isShift
  obtain ⟨θ₂, hθ₂, hG⟩ := htilt.exists_isShift
  obtain ⟨θ₃, hθ₃, hcable⟩ := exists_copies_plug_isCongruent hg hgc hr hc' own hband hw' hmem'
  obtain ⟨θ₄, hθ₄, hiso⟩ := hcopies
  obtain ⟨θ₅, hθ₅, hsl⟩ := hslide Y hYt
  set θ := min (min (min θ₁ θ₂) (min θ₃ θ₄)) θ₅ with hθ
  obtain ⟨e, Γ, hc, q, τ, π, o, hR, hp, hΓ, hπ, hmono, ho, hslideY⟩ :=
    hsl θ (by simp [θ, hθ₁, hθ₂, hθ₃, hθ₄, hθ₅]) (min_le_right _ _)
  obtain ⟨w, hw, hmem, hη⟩ := exists_congr_plug hc hp hΓ hR hd
  have hle : ∀ {θ'}, θ ≤ θ' → ∀ k, o k ∈ Icc 0 θ' := fun h k => ⟨(ho k).1, (ho k).2.trans h⟩
  obtain ⟨F, hF⟩ := hY m π o (hle (by simp [θ])) hmono
  obtain ⟨F', hF'⟩ := hG m π o (hle (by simp [θ])) hmono
  have hFG : IsShift Γ' π o F := ⟨hF.contDiff, hF.deriv_pos, hF.apply, hF'.injective⟩
  have hD : IsCongruent (2 * (M' + 1)) hF.copies (straight m 0) := .trans _ _ _
    (hcable hFG hF hπ (hle (by simp [θ]))) ((hiso hFG (hle (by simp [θ]))).isCongruent _)
  have hDl : cls N hF.copies ∈ level m 0 N (2 * (M' + 1)) := by
    rw [level, MonoidHom.mem_ker, project_cls, ← cls_straight, cls_eq_iff]
    exact hD.of_le (min_le_left _ _)
  refine ⟨hc.plug (braidTangle w hw), Y, hη, hYη, ?_⟩
  have key := hc.commutator_plug_mem_level hmem (braidHom_ofWord N w hw).symm hDl
    (hslideY hF (braidTangle w hw)).1 (hslideY hF (braidTangle w hw)).2
  rwa [show M + (M' + 1) + 1 = M + M' + 2 by omega] at key

end Canon.SlabTangle

end
