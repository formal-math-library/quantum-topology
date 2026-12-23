/-
Complexes that are homeomorphic with complexes modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIsoComp
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalModels

/-!
# Complexes homeomorphic with modelled ones

A homeomorphism of labelled complexes that keeps the labels and the orientations carries open parts
along.  So a complex of shift one is modelled on defect data at its vertices if it is homeomorphic
with one that is, provided that complexes of one dimension less are modelled at the vertices of
their open parts.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.comp_isTopIso`
* `DefectTQFT.StratifiedComplex.IsTopIso.isModelledAt`
-/

open OrientedStratified FurtherTheory.PointDefects
open FieldTheoryResults.RTDefect (support_underlying isTop_of_underlying)

universe u v

namespace DefectTQFT.StratifiedComplex

section OpenPart

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {g : P.Space ≃ₜ Q.Space}

/-- A homeomorphism that keeps labels and orientations does so for the underlying complexes. -/
theorem IsTopIso.underlying (hg : IsTopIso g) :
    IsTopIso (P.underlyingSpace.symm.trans (g.trans Q.underlyingSpace)) where
  labelAt_eq x := by
    have h {R : StratifiedComplex L c} (y : R.underlying.Space) :
        R.underlying.labelAt y = some ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ := by
      obtain ⟨_, hy⟩ := Option.isSome_iff_exists.1 y.2.2.2.1
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact hy
    rw [h, h]
  orientation {k s t} hs ht hsP htQ x hx hgx := by
    rw [support_underlying] at hx hgx
    obtain ⟨hs', hso⟩ := isTop_of_underlying hsP
    obtain ⟨ht', hto⟩ := isTop_of_underlying htQ
    rw [hso, hto]
    obtain ⟨f, hf, hfx⟩ := hg.orientation hs ht hs' ht' (P.underlyingSpace.symm x) hx hgx
    refine ⟨f, hf, ?_⟩
    filter_upwards [P.underlyingSpace.symm.continuous.continuousAt.eventually hfx] with y hy hys
    rw [support_underlying] at hys
    exact hy hys

/-- A homeomorphism that keeps labels and orientations carries open parts along. -/
theorem IsOpenPart.comp_isTopIso (hd : d + c = n) {X : Type v} [TopologicalSpace X]
    {S : Stratification fullSpace d X} {l : X → Σ i, L i} {f : X → P.Space}
    (h : P.IsOpenPart S l f) (hg : IsTopIso g) : Q.IsOpenPart S l (g ∘ f) where
  isOpenEmbedding := g.isOpenEmbedding.comp h.isOpenEmbedding
  labelAt_eq x := (hg.labelAt_eq _).trans (h.labelAt_eq x)
  mem_stratum := h.mem_stratum
  isOriented he := (isOriented_underlying_iff hd).1 (hg.underlying.isOriented
    (hd ▸ isPart_underlying h.isOpenEmbedding) ((isOriented_underlying_iff hd).2 (h.isOriented he)))
  isOriented_stratum {j _} he := hg.isOriented (h.isPart j) (h.isOriented_stratum he)

end OpenPart

/-- A complex of shift one that is homeomorphic with one modelled on `D` is modelled on `D` at its
vertices, if complexes of one dimension less are so at the vertices of the open parts that `F`
allows. -/
theorem IsTopIso.isModelledAt {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (hF : D.IsTriangulationOf F)
    (hn : ∀ {P : StratifiedComplex (tail D).Label 0}
      {T : Decorated fullSpace (tail D).Label (Euc n)}, T ∈ (adjacencyLevel n).models F.1 →
        ∀ {f : Euc n → P.Space}, P.IsOpenPart T.toStratification T.label f →
          ∀ {y : Euc n} {v : ℕ}, (f y).1 = Pi.single v 1 → IsModelledAt (tail D).adjacency P v)
    {X Y : StratifiedComplex D.Label 1} (hY : ∀ v ∈ Y.vertices, IsModelledAt D.adjacency Y v)
    {θ : X.Space ≃ₜ Y.Space} (hθ : IsTopIso θ) {v : ℕ} (hv : v ∈ X.vertices) :
    IsModelledAt D.adjacency X v := by
  obtain ⟨P, rfl⟩ := exists_raise_eq X
  obtain ⟨Q, rfl⟩ := exists_raise_eq Y
  let p : (raise P).Space := ⟨Pi.single v 1, single_mem_points hv⟩
  obtain ⟨w, hw⟩ : ∃ w, 0 < (θ p).1 w := by
    by_contra! h
    linarith [(θ p).2.2.2.2, Finset.sum_nonpos fun i (_ : i ∈ (raise Q).vertexFinset) => h i]
  have hwQ : w ∈ (raise Q).vertices :=
    by_contra fun h => hw.ne' ((θ p).2.2.1 w (mt mem_vertexFinset.1 h))
  obtain ⟨_, ⟨T, hT, rfl⟩, f, ⟨y, hy⟩, -, hf⟩ := isLocally_of_isModelledAt hF.1
    (isModelledAt_tail_iff.2 (hY w hwQ)) (p := (raiseSpace Q).symm (θ p)) hw _ Filter.univ_mem
  have h := hf.raise.comp_isTopIso rfl hθ.symm
  rw [show θ.symm ∘ raiseSpace Q ∘ f = raiseSpace P ∘ (raiseSpace P).symm ∘ θ.symm ∘
    raiseSpace Q ∘ f from funext fun y => ((raiseSpace P).apply_symm_apply _).symm] at h
  refine isModelledAt_tail_iff.1 (hn hT (isOpenPart_raise_iff.1 h) (y := y) ?_)
  change (θ.symm (raiseSpace Q (f y))).1 = _
  rw [hy, Homeomorph.apply_symm_apply, θ.symm_apply_apply]

end DefectTQFT.StratifiedComplex
