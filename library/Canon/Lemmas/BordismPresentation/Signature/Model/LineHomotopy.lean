/-
Maps of bounding 3-manifolds corrected along lines.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.CollarHomotopy
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing
import Mathlib.Topology.TietzeExtension

/-!
# Maps of bounding 3-manifolds corrected along lines

Two maps into a surface which agree off a closed set, and send each point of that set to two
points of one line, are homotopic along the lines, with a prescribed motion on a closed part of
the source.  So a map of bounding 3-manifolds which is `σ` on the surfaces becomes one which is
`ψ` there, when `σ` and `ψ` differ only along lines and the bounding surfaces of the ends are
moved onto their places compatibly with the lines.

## Main definitions

* `BordismPresentation.Signature.HasEndMove`.

## Main results

* `exists_homotopy_of_lines`, `HasEndMove.of_fixed`, `exists_boundingMap_of_lines`.
-/

open scoped Manifold ContDiff
open Set Function Topology Manifold BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

section Lines

variable {X S L F D : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace S]
  [T2Space S] [TopologicalSpace L] [TopologicalSpace F] [CompactSpace F] [TopologicalSpace D]
  {τ : D → ℝ} {r : ℝ → D} {κ : D × L → S} {ψ₀ ψ₁ : X → S} {C : Set X}

/-- **A homotopy along lines**, with a prescribed motion on the image of `j`: the lines are the
segments `κ (·, z)`, read in the retract `D` of the real line. -/
theorem exists_homotopy_of_lines (hτ : Continuous τ) (hr : Continuous r)
    (hrτ : ∀ d, r (τ d) = d) (hκ : IsEmbedding κ) (h₀ : Continuous ψ₀) (h₁ : Continuous ψ₁)
    (hC : IsClosed C) (hoff : ∀ q ∉ C, ψ₀ q = ψ₁ q)
    (hon : ∀ q ∈ C, ∃ z d d', ψ₀ q = κ (d, z) ∧ ψ₁ q = κ (d', z)) {j : F → X}
    (hj : Continuous j) (hji : Injective j) {c : Icc (0 : ℝ) 1 × F → S} (hc : Continuous c)
    (hc0 : ∀ y, c (0, y) = ψ₀ (j y)) (hc1 : ∀ y, c (1, y) = ψ₁ (j y))
    (hcl : ∀ s y, j y ∈ closure Cᶜ → c (s, y) = ψ₀ (j y))
    (hcon : ∀ s y, j y ∈ C → ∃ z d d', ψ₀ (j y) = κ (d, z) ∧ c (s, y) = κ (d', z)) :
    ∃ H : Icc (0 : ℝ) 1 × X → S, Continuous H ∧ (∀ q, H (0, q) = ψ₀ q) ∧
      (∀ q, H (1, q) = ψ₁ q) ∧ ∀ s y, H (s, j y) = c (s, y) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have hF : IsClosed (j ⁻¹' C) := hC.preimage hj
  have : CompactSpace (j ⁻¹' C) := isCompact_iff_compactSpace.1 hF.isCompact
  have heq : ∀ q ∈ closure Cᶜ, ψ₀ q = ψ₁ q :=
    closure_minimal hoff (isClosed_eq h₀ h₁)
  let e := hκ.toHomeomorph
  have he : ∀ (w : range κ), κ (e.symm w) = w := fun w =>
    congrArg Subtype.val (e.apply_symm_apply w)
  -- the coordinates of the two maps on `C` and of the motion on the part of `F` over `C`
  let χ₀ : C → D × L := fun q => e.symm ⟨ψ₀ q, by
    obtain ⟨z, d, _, h, -⟩ := hon q q.2
    exact ⟨_, h.symm⟩⟩
  let χ₁ : C → D × L := fun q => e.symm ⟨ψ₁ q, by
    obtain ⟨z, _, d, -, h⟩ := hon q q.2
    exact ⟨_, h.symm⟩⟩
  let χc : Icc (0 : ℝ) 1 × (j ⁻¹' C) → D × L := fun p => e.symm ⟨c (p.1, p.2), by
    obtain ⟨z, _, d, -, h⟩ := hcon p.1 p.2 p.2.2
    exact ⟨_, h.symm⟩⟩
  have k₀ : ∀ q : C, κ (χ₀ q) = ψ₀ q := fun q => he _
  have k₁ : ∀ q : C, κ (χ₁ q) = ψ₁ q := fun q => he _
  have kc : ∀ p, κ (χc p) = c (p.1, p.2) := fun p => he _
  have cχ₀ : Continuous χ₀ :=
    e.symm.continuous.comp ((h₀.comp continuous_subtype_val).subtype_mk _)
  have cχ₁ : Continuous χ₁ :=
    e.symm.continuous.comp ((h₁.comp continuous_subtype_val).subtype_mk _)
  have cχc : Continuous χc := e.symm.continuous.comp
    ((hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hline₁ : ∀ q : C, (χ₁ q).2 = (χ₀ q).2 := fun q => by
    obtain ⟨z, d, d', a, b⟩ := hon q q.2
    rw [hκ.injective ((k₁ q).trans b), hκ.injective ((k₀ q).trans a)]
  let j' : j ⁻¹' C → C := fun y => ⟨j y, y.2⟩
  have hlinec : ∀ p, (χc p).2 = (χ₀ (j' p.2)).2 := fun p => by
    obtain ⟨z, d, d', a, b⟩ := hcon p.1 p.2 p.2.2
    rw [hκ.injective ((kc p).trans b), hκ.injective ((k₀ (j' p.2)).trans a)]
  -- the coordinate of the homotopy on the ends, on the frontier of `C` and on the image of `j`
  let Z : Set (Icc (0 : ℝ) 1 × C) := {p | p.1 = 0 ∨ p.1 = 1 ∨ (p.2 : X) ∈ closure Cᶜ}
  have hZ : IsClosed Z := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_closure.preimage (continuous_subtype_val.comp continuous_snd)))
  let h : Icc (0 : ℝ) 1 × C → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * τ (χ₀ p.2).1 + (p.1 : ℝ) * τ (χ₁ p.2).1
  have hh : Continuous h := by
    have a : Continuous fun p : Icc (0 : ℝ) 1 × C => τ (χ₀ p.2).1 :=
      hτ.comp (continuous_fst.comp (cχ₀.comp continuous_snd))
    have b : Continuous fun p : Icc (0 : ℝ) 1 × C => τ (χ₁ p.2).1 :=
      hτ.comp (continuous_fst.comp (cχ₁.comp continuous_snd))
    fun_prop
  let i : Icc (0 : ℝ) 1 × (j ⁻¹' C) → Icc (0 : ℝ) 1 × C := Prod.map id j'
  have hi : IsClosedEmbedding i := IsClosedEmbedding.id.prodMap
    (((hj.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding fun y y' hy =>
      Subtype.ext (hji (congrArg Subtype.val hy)))
  let U : Set (Icc (0 : ℝ) 1 × C) := Z ∪ range i
  have hU : IsClosed U := hZ.union hi.isClosed_range
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_continuous_of_images hZ.isClosedEmbedding_subtypeVal hi
    (b := (Subtype.val : U → _)) continuous_subtype_val
    (fun p => p.2.imp (fun hp => ⟨⟨_, hp⟩, rfl⟩) id) (u := fun p : Z => h p)
    (hh.comp continuous_subtype_val) (v := fun p => τ (χc p).1)
    (hτ.comp (continuous_fst.comp cχc)) fun p p' hpp => by
      obtain ⟨s, y⟩ := p'
      change (p : Icc (0 : ℝ) 1 × C) = (s, j' y) at hpp
      show h p = τ (χc (s, y)).1
      rw [hpp]
      rcases (hpp ▸ p.2 : (s, j' y) ∈ Z) with hs | hs | hy
      · obtain rfl : s = 0 := hs
        rw [hκ.injective ((kc (0, y)).trans ((hc0 y).trans (k₀ (j' y)).symm))]
        simp [h]
      · obtain rfl : s = 1 := hs
        rw [hκ.injective ((kc (1, y)).trans ((hc1 y).trans (k₁ (j' y)).symm))]
        simp [h]
      · show _ = τ (χc (s, y)).1
        have e₁ : χ₁ (j' y) = χ₀ (j' y) :=
          hκ.injective ((k₁ _).trans ((heq _ hy).symm.trans (k₀ _).symm))
        rw [hκ.injective ((kc (s, y)).trans ((hcl s y hy).trans (k₀ (j' y)).symm))]
        simp [h, e₁]
        ring
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) hU ⟨w, hw⟩
  have hgU : ∀ p : U, g p = w p := fun p => DFunLike.congr_fun hg p
  have hgZ : ∀ p ∈ Z, g p = h p := fun p hp =>
    (hgU ⟨p, Or.inl hp⟩).trans (hw₁ _ ⟨p, hp⟩ rfl)
  -- the homotopy
  obtain ⟨H, hH, hH₁, hH₂⟩ := exists_continuous_of_images
    ((IsClosedEmbedding.id (X := Icc (0 : ℝ) 1)).prodMap hC.isClosedEmbedding_subtypeVal)
    ((IsClosedEmbedding.id (X := Icc (0 : ℝ) 1)).prodMap
      (isClosed_closure (s := Cᶜ)).isClosedEmbedding_subtypeVal)
    continuous_id
    (fun x => by
      by_cases hx : x.2 ∈ C
      · exact Or.inl ⟨(x.1, ⟨x.2, hx⟩), rfl⟩
      · exact Or.inr ⟨(x.1, ⟨x.2, subset_closure hx⟩), rfl⟩)
    (u := fun p : Icc (0 : ℝ) 1 × C => κ (r (g p), (χ₀ p.2).2))
    (hκ.continuous.comp
      ((hr.comp g.continuous).prodMk (continuous_snd.comp (cχ₀.comp continuous_snd))))
    (v := fun p => ψ₀ p.2) (h₀.comp (continuous_subtype_val.comp continuous_snd))
    fun p p' hpp => by
      obtain ⟨s, q⟩ := p
      have hq : (q : X) = p'.2 := congrArg Prod.snd hpp
      have hmem : (q : X) ∈ closure Cᶜ := hq ▸ p'.2.2
      have e₁ : χ₁ q = χ₀ q := hκ.injective ((k₁ q).trans ((heq _ hmem).symm.trans (k₀ q).symm))
      show κ (r (g (s, q)), (χ₀ q).2) = ψ₀ p'.2
      rw [hgZ (s, q) (Or.inr (Or.inr hmem)), show h (s, q) = τ (χ₀ q).1 by simp [h, e₁]; ring,
        hrτ, ← hq]
      exact k₀ q
  refine ⟨H, hH, fun q => ?_, fun q => ?_, fun s y => ?_⟩
  · by_cases hq : q ∈ C
    · rw [hH₁ (0, q) (0, ⟨q, hq⟩) rfl, hgZ _ (Or.inl rfl),
        show h ((0 : Icc (0 : ℝ) 1), (⟨q, hq⟩ : C)) = τ (χ₀ ⟨q, hq⟩).1 by simp [h], hrτ]
      exact k₀ ⟨q, hq⟩
    · exact hH₂ (0, q) (0, ⟨q, subset_closure hq⟩) rfl
  · by_cases hq : q ∈ C
    · rw [hH₁ (1, q) (1, ⟨q, hq⟩) rfl, hgZ _ (Or.inr (Or.inl rfl)),
        show h ((1 : Icc (0 : ℝ) 1), (⟨q, hq⟩ : C)) = τ (χ₁ ⟨q, hq⟩).1 by simp [h], hrτ,
        ← hline₁]
      exact k₁ ⟨q, hq⟩
    · exact (hH₂ (1, q) (1, ⟨q, subset_closure hq⟩) rfl).trans (heq q (subset_closure hq))
  · by_cases hy : j y ∈ C
    · rw [hH₁ (s, j y) (s, ⟨j y, hy⟩) rfl,
        hgU ⟨(s, j' ⟨y, hy⟩), Or.inr ⟨(s, ⟨y, hy⟩), rfl⟩⟩, hw₂ _ (s, ⟨y, hy⟩) rfl, hrτ,
        show χ₀ ⟨j y, hy⟩ = χ₀ (j' ⟨y, hy⟩) from rfl, ← hlinec (s, ⟨y, hy⟩)]
      exact kc (s, ⟨y, hy⟩)
    · exact (hH₂ (s, j y) (s, ⟨j y, subset_closure hy⟩) rfl).trans
        (hcl s y (subset_closure hy)).symm

end Lines

variable {A B : Obj} {f g : Hom A B}

/-- The inclusion of the surface in the bounding 3-manifold is a closed embedding. -/
theorem isClosedEmbedding_boundaryIncl_inclBordism (f : Hom A B) :
    IsClosedEmbedding (f.boundaryIncl ∘ f.inclBordism) := by
  obtain ⟨⟨hS, -, -⟩, hb⟩ := f.continuous_incl
  obtain ⟨G, a₁, a₂, c, hG, hC, -, e⟩ := f.isClosedUp
  exact (hb.comp hS).isClosedEmbedding fun p q h => hG.2.1.2 (hC.2.1.1
    ((congrFun e p).symm.trans
      ((congrArg Prod.snd (f.bounding.injective_targetCollar h)).trans (congrFun e q))))

/-- The bounding surface of an end, included by `i` in the closed-up surface of `f` and by `i'` in
that of `g`, can be moved from its image under `π` onto its place, its boundary moving along the
lines; `o` includes the 1-manifold of the end in its bounding surface and `a` in the surface of
`f`. -/
def HasEndMove (π : f.bounding.carrier → g.bounding.carrier)
    (σ : f.bordism.carrier → g.bordism.carrier) (C : Set f.bordism.carrier) {D L : Type}
    (κ : D × L → g.bordism.carrier) {F M : Type} [TopologicalSpace F]
    (i : F → f.closed.carrier) (i' : F → g.closed.carrier) (o : M → F)
    (a : M → f.bordism.carrier) : Prop :=
  ∃ (γ : Icc (0 : ℝ) 1 × F → g.bounding.carrier) (c : Icc (0 : ℝ) 1 × M → g.bordism.carrier),
    Continuous γ ∧ (∀ p, γ (0, p) = π (f.boundaryIncl (i p))) ∧
    (∀ p, γ (1, p) = g.boundaryIncl (i' p)) ∧
    (∀ s x, γ (s, o x) = g.boundaryIncl (g.inclBordism (c (s, x)))) ∧
    (∀ s x, a x ∈ closure Cᶜ → c (s, x) = σ (a x)) ∧
    ∀ s x, a x ∈ C → ∃ z d d', σ (a x) = κ (d, z) ∧ c (s, x) = κ (d', z)

/-- An end which `π` leaves in place needs no move. -/
theorem HasEndMove.of_fixed {π : f.bounding.carrier → g.bounding.carrier}
    {σ ψ : f.bordism.carrier → g.bordism.carrier}
    (hσ : ∀ q, π (f.boundaryIncl (f.inclBordism q)) = g.boundaryIncl (g.inclBordism (σ q)))
    {C : Set f.bordism.carrier} {D L : Type} {κ : D × L → g.bordism.carrier}
    (hon : ∀ q ∈ C, ∃ z d d', σ q = κ (d, z) ∧ ψ q = κ (d', z)) {F M : Type}
    [TopologicalSpace F] {i : F → f.closed.carrier} {i' : F → g.closed.carrier}
    (hi' : Continuous i') {o : M → F} {a : M → f.bordism.carrier}
    (hπ : ∀ p, π (f.boundaryIncl (i p)) = g.boundaryIncl (i' p))
    (ha : ∀ x, i (o x) = f.inclBordism (a x)) :
    HasEndMove π σ C κ i i' o a := by
  refine ⟨fun q => g.boundaryIncl (i' q.2), fun q => σ (a q.2),
    g.continuous_incl.2.comp (hi'.comp continuous_snd), fun p => (hπ p).symm, fun p => rfl,
    fun s x => ?_, fun _ _ _ => rfl, fun s x hx => ?_⟩
  · show g.boundaryIncl (i' (o x)) = _
    rw [← hσ, ← ha, hπ]
  · obtain ⟨z, d, d', h, -⟩ := hon _ hx
    exact ⟨z, d, d, h, h⟩

/-- **A map of bounding 3-manifolds corrected along lines.** -/
theorem exists_boundingMap_of_lines {π : f.bounding.carrier → g.bounding.carrier}
    (hπ : Continuous π) {σ ψ : f.bordism.carrier → g.bordism.carrier}
    (hσ : ∀ q, π (f.boundaryIncl (f.inclBordism q)) = g.boundaryIncl (g.inclBordism (σ q)))
    (hψ : Continuous ψ) (hψin : ∀ x, ψ (f.bordism.inEnd x) = g.bordism.inEnd x)
    (hψout : ∀ y, ψ (f.bordism.outEnd y) = g.bordism.outEnd y) {D L : Type} [TopologicalSpace D]
    [TopologicalSpace L] {τ : D → ℝ} {r : ℝ → D} (hτ : Continuous τ) (hr : Continuous r)
    (hrτ : ∀ d, r (τ d) = d) {κ : D × L → g.bordism.carrier} (hκ : IsEmbedding κ)
    {C : Set f.bordism.carrier} (hC : IsClosed C) (hoff : ∀ q ∉ C, σ q = ψ q)
    (hon : ∀ q ∈ C, ∃ z d d', σ q = κ (d, z) ∧ ψ q = κ (d', z))
    (hI : HasEndMove π σ C κ f.inclIn g.inclIn A.bounding.outEnd f.bordism.inEnd)
    (hO : HasEndMove π σ C κ f.inclOut g.inclOut B.bounding.outEnd f.bordism.outEnd) :
    ∃ Φ : f.bounding.carrier → g.bounding.carrier, Continuous Φ ∧
      (∀ p, Φ (f.boundaryIncl (f.inclIn p)) = g.boundaryIncl (g.inclIn p)) ∧
      (∀ p, Φ (f.boundaryIncl (f.inclBordism p)) = g.boundaryIncl (g.inclBordism (ψ p))) ∧
      ∀ p, Φ (f.boundaryIncl (f.inclOut p)) = g.boundaryIncl (g.inclOut p) := by
  have hb := isClosedEmbedding_boundaryIncl_inclBordism g
  have hσc : Continuous σ := hb.isEmbedding.continuous_iff.2
    ((hπ.comp (isClosedEmbedding_boundaryIncl_inclBordism f).continuous).congr hσ)
  obtain ⟨γI, cI, hγI, γI0, γI1, γIc, cIcl, cIon⟩ := hI
  obtain ⟨γO, cO, hγO, γO0, γO1, γOc, cOcl, cOon⟩ := hO
  have hcI : Continuous cI := hb.isEmbedding.continuous_iff.2
    ((hγI.comp (continuous_fst.prodMk (A.bounding.outEnd.continuous.comp continuous_snd))).congr
      fun q => γIc q.1 q.2)
  have hcO : Continuous cO := hb.isEmbedding.continuous_iff.2
    ((hγO.comp (continuous_fst.prodMk (B.bounding.outEnd.continuous.comp continuous_snd))).congr
      fun q => γOc q.1 q.2)
  obtain ⟨H, hH, H0, H1, Hj⟩ := exists_homotopy_of_lines hτ hr hrτ hκ hσc hψ hC hoff hon
    (j := Sum.elim f.bordism.inEnd f.bordism.outEnd)
    (f.bordism.inEnd.continuous.sumElim f.bordism.outEnd.continuous)
    (Injective.sumElim (fun x y h => congrArg Prod.snd (f.bordism.injective_inCollar h))
      (fun x y h => congrArg Prod.snd (f.bordism.injective_outCollar h))
      fun x y => f.bordism.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (c := fun p => Sum.elim (fun x => cI (p.1, x)) (fun y => cO (p.1, y)) p.2)
    (((hcI.sumElim hcO).comp Homeomorph.prodSumDistrib.continuous).congr fun p => by
      rcases p with ⟨s, x | y⟩ <;> rfl)
    (fun p => by
      rcases p with x | y
      · exact hb.injective (((γIc 0 x).symm.trans (γI0 _)).trans
          ((congrArg (π ∘ f.boundaryIncl) (f.inclIn_outEnd x)).trans (hσ _)))
      · exact hb.injective (((γOc 0 y).symm.trans (γO0 _)).trans
          ((congrArg (π ∘ f.boundaryIncl) (f.inclOut_outEnd y)).trans (hσ _))))
    (fun p => by
      rcases p with x | y
      · exact hb.injective (((γIc 1 x).symm.trans (γI1 _)).trans
          ((congrArg g.boundaryIncl (g.inclIn_outEnd x)).trans
            (congrArg (g.boundaryIncl ∘ g.inclBordism) (hψin x).symm)))
      · exact hb.injective (((γOc 1 y).symm.trans (γO1 _)).trans
          ((congrArg g.boundaryIncl (g.inclOut_outEnd y)).trans
            (congrArg (g.boundaryIncl ∘ g.inclBordism) (hψout y).symm))))
    (fun s p hp => by
      rcases p with x | y
      exacts [cIcl s x hp, cOcl s y hp])
    fun s p hp => by
      rcases p with x | y
      exacts [cIon s x hp, cOon s y hp]
  obtain ⟨G, hG, GI, GS, GO⟩ := f.exists_map_prod hγI (hb.continuous.comp hH) hγO
    (fun s x => (γIc s x).trans
      (congrArg (g.boundaryIncl ∘ g.inclBordism) (Hj s (Sum.inl x)).symm))
    fun s y => (congrArg (g.boundaryIncl ∘ g.inclBordism) (Hj s (Sum.inr y))).trans (γOc s y).symm
  obtain ⟨Φ, hΦ, hΦ₁⟩ := exists_extension_of_homotopy f.isOpenEmbedding_targetCollar hπ hG
    fun z => by
      show G (0, z) = π (f.boundaryIncl z)
      rcases f.eq_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩ | ⟨p, rfl⟩
      · rw [GI, γI0]
      · rw [GS, hσ]
        exact congrArg (g.boundaryIncl ∘ g.inclBordism) (H0 q)
      · exact (GO 0 p).trans (γO0 p)
  exact ⟨Φ, hΦ, fun p => ((hΦ₁ _).trans (GI 1 p)).trans (γI1 p),
    fun q => ((hΦ₁ _).trans (GS 1 q)).trans (congrArg (g.boundaryIncl ∘ g.inclBordism) (H1 q)),
    fun p => ((hΦ₁ _).trans (GO 1 p)).trans (γO1 p)⟩

end BordismPresentation.Signature

end
