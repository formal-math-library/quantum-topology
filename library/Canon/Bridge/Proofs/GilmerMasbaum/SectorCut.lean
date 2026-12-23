/-
The maps through a cut of the cylinder from lollipops in coordinates at the points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CutMaps
import Canon.Bridge.Proofs.GilmerMasbaum.GluedFunctional
import Canon.Bridge.Proofs.GilmerMasbaum.PointAssembly
import Canon.Bridge.Proofs.GilmerMasbaum.SectorValues

/-!
# Cut maps from lollipops at the points

Let the cylinder over a surface with banded points be cut, and let each colouring of the points
with loops come with tangles in the two parts and in the cylinder.  In every closed manifold glued
from a filling, the cylinder and a test let the unions be swept out by bands isotopic to links
which consist, in coordinates at the points, of lollipops with meridians or of flat sticks and
agree elsewhere.  Then the colourings have maps to the space of the cut as
`WRT.PointFilling.exists_cutMaps` gives them.

## Main definitions

* `WRT.IsSwept`: a link isotopic to the link of bands sweeping out a set.

## Main results

* `WRT.PointFilling.exists_sectorCutMaps`
-/

noncomputable section

open Set Function Module Bundle CategoryTheory
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open BordismB
open _root_.Skein.OtherBridge (bandLink)
open scoped Manifold ContDiff

namespace WRT

/-- A link is isotopic to the link of bands which sweep out the set. -/
def IsSwept {E E' : ExtendedSurface} (X : ExtendedBordismB E E')
    (L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier)
    (Y : Set X.toBordismB.carrier) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → X.toBordismB.carrier)
    (hb : Skein.IsBandFamily (𝓡∂ (2 + 1)) b), Skein.bandSet b = Y ∧
      L.IsIsotopic (bandLink (X.toBordismB.isBandFamily_toOther hb).isBandGerm)

section Swept

variable {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E E'}
  {L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier}
  {Y : Set X.toBordismB.carrier}

/-- A swept set is a link with a value. -/
theorem IsSwept.exists_value (h : IsSwept X L Y) :
    ∃ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      (K : Set X.toBordismB.carrier) = Y ∧ IsExtendedValue p A X K z := by
  obtain ⟨n, b, hb, rfl, -⟩ := h
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier := ⟨_, n, b, hb, rfl⟩
  exact ⟨K, (exists_isExtendedValue p A X K).choose, rfl,
    (exists_isExtendedValue p A X K).choose_spec⟩

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
/-- The value of a swept set is the value of the functional on the class of the link. -/
theorem IsSwept.value_eq (h : IsSwept X L Y)
    {ev : Canon.SkeinModule (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A
      →ₗ[ℂ] ℂ}
    (hev : ∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue p A X K z → z = ev (Canon.SkeinModule.mk (I := Canon.collarModel 2)
        X.toBordismB.toOther.orientation ℂ A (X.toBordismB.toOtherLink K)))
    {z : ℂ} (hz : ∃ K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
      (K : Set X.toBordismB.carrier) = Y ∧ IsExtendedValue p A X K z) :
    z = ev (Canon.SkeinModule.mk (I := Canon.collarModel 2)
      X.toBordismB.toOther.orientation ℂ A L) := by
  obtain ⟨n, b, hb, rfl, hL⟩ := h
  obtain ⟨K, hK, hz⟩ := hz
  rw [hev K z hz, mk_toOtherLink_eq hb hK hL]

end Swept

namespace PointFilling

open PointStateSpace BandedPoints

variable {m : ℕ} {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m)
  (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
  {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue (2 * m + 1) A W (θ W))
  {S T : ExtendedSurface} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {Z : ExtendedBordismB S S} {i₁ : D.toBordismB.carrier → Z.toBordismB.carrier}
  {i₂ : C.toBordismB.carrier → Z.toBordismB.carrier}
include hm hord hδ hθ

/-- **Cut maps from lollipops at the points.** -/
theorem exists_sectorCutMaps (hDC : D.IsGluing C Z i₁ i₂) (P : BandedPoints S) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2))
    (B : ∀ (a b : Fin 1 → ℕ) j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j))
    {T₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → Set (ℝ × ℝ)}
    {T₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → Set (ℝ × ℝ)}
    {W : ∀ c, PlanarMatching c c → Set (ℝ × ℝ)}
    {k₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → ℕ}
    {k₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → ℕ} {kW : ∀ c, PlanarMatching c c → ℕ}
    (hT₁ : ∀ e c Q, IsPlanarTangle (cableRow lam c) (petalRow ![e]) (-2) (-(4 / 5)) (T₁ e c Q) Q
      (k₁ e c Q))
    (hT₁' : ∀ e c Q, ∀ w ∈ T₁ e c Q, |w.1 - 3| < 2)
    (hT₂ : ∀ e c R, IsPlanarTangle (petalRow ![e]) (cableRow lam c) (netHeight 1 + 4 / 5) 9
      (T₂ e c R) R (k₂ e c R))
    (hT₂' : ∀ e c R, ∀ w ∈ T₂ e c R, |w.1 - 3| < 2)
    (hW : ∀ c M, IsPlanarTangle (stripRow (cableRow lam c)) (stripRow (cableRow lam c)) (-1) 1
      (W c M) M (kW c M))
    (hW' : ∀ c M, ∀ w ∈ W c M, |w.1| < 1) {τ : ℕ → Finset ℝ}
    (hτ : ∀ i ≤ (sectorPolynomial A m).natDegree, (τ i).card = i ∧ ∀ t ∈ τ i, |t| < 3 / 4)
    (TD : ∀ x : LoopColouring m P.count,
      (∀ i, PlanarMatching (petalSize ![(x.1 i : ℕ)]) (x.2.1 i : ℕ) ×
        Fin ((sectorPolynomial A m).natDegree + 1)) → Set D.toBordismB.carrier)
    (TC : ∀ x : LoopColouring m P.count,
      (∀ i, PlanarMatching (x.2.1 i : ℕ) (petalSize ![(x.1 i : ℕ)])) → Set C.toBordismB.carrier)
    (V : ∀ x : LoopColouring m P.count,
      (∀ i, PlanarMatching (x.2.1 i : ℕ) (x.2.1 i : ℕ)) → Set Z.toBordismB.carrier)
    (hD : ∀ x l (F : PointFilling (P.withColouring x)) (WD : ExtendedBordismB F.1.1 T) (e₁ e₂),
      F.2.1.IsGluing D WD e₁ e₂ → ∃ LD : Skein.FramedLink (𝓡∂ (2 + 1)) WD.toBordismB.carrier,
        (LD : Set WD.toBordismB.carrier) = e₁ '' F.2.2.1 ∪ e₂ '' TD x l)
    (hC : ∀ x l (t : Test (P.withColouring x)) (CN : ExtendedBordismB T t.1.1) (l₁ l₂),
      C.IsGluing t.2.1 CN l₁ l₂ → ∃ LC : Skein.FramedLink (𝓡∂ (2 + 1)) CN.toBordismB.carrier,
        (LC : Set CN.toBordismB.carrier) = l₁ '' TC x l ∪ l₂ '' t.2.2.1)
    (hV : ∀ x v (F : PointFilling (P.withColouring x)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂),
      F.2.1.IsGluing Z WZ j₁ j₂ →
        (P.withColouring x).IsTangle WZ.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' V x v))
    (hkeep : ∀ x (F : PointFilling (P.withColouring x)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂)
      (h : F.2.1.IsGluing Z WZ j₁ j₂),
      ∑ v, (∏ i, stickWeight δ (kW _) (v i)) • mk (2 * m + 1) A
          (⟨F.1, WZ, _, hV x v F WZ j₁ j₂ h⟩ : PointFilling (P.withColouring x)) =
        mk (2 * m + 1) A F)
    (hdiag : ∀ x (F : PointFilling (P.withColouring x)) (t : Test (P.withColouring x))
      (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (g₁ g₂),
      F.2.1.IsGluing Z WZ j₁ j₂ → WZ.IsGluing t.2.1 X g₁ g₂ →
      ∃ (Φ : Fin P.count → Space → X.toBordismB.toOther.carrier)
        (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
        (L : (∀ i, SectorChoice (m := (x.2.1 i : ℕ)) (n := (x.2.1 i : ℕ)) ![(x.1 i : ℕ)]
            ![(x.1 i : ℕ)] (sectorPolynomial A m) ⊕
          PlanarMatching (x.2.1 i : ℕ) (x.2.1 i : ℕ)) →
            Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
        (∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
          (Φ i)) ∧
        (Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j))) ∧
        (∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ i))) ∧
        (∀ σ, (L σ).support = O ∪ ⋃ i, Sum.elim
          (sectorChoiceSet (Canon.collarModel 2)
            (fun i => B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)]) (Φ := Φ)
            (x := fun i => cableRow lam (x.2.1 i : ℕ)) (x' := fun i => cableRow lam (x.2.1 i : ℕ))
            (fun i => T₁ (x.1 i : ℕ) (x.2.1 i : ℕ)) (fun i => T₂ (x.1 i : ℕ) (x.2.1 i : ℕ)) τ i)
          (fun v => flatLinkSet (Canon.collarModel 2) (Φ i) (cableRow lam (x.2.1 i : ℕ))
            (cableRow lam (x.2.1 i : ℕ)) (W (x.2.1 i : ℕ) v)) (σ i)) ∧
        (∀ l l', IsSwept X (L fun i => .inl ((l' i, (l i).1), (l i).2))
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD x l ∪ i₂ '' TC x l')) ∪ g₂ '' t.2.2.1)) ∧
        ∀ v, IsSwept X (L fun i => .inr (v i))
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V x v) ∪ g₂ '' t.2.2.1))
    (hoff : ∀ x y, x ≠ y → ∀ (F : PointFilling (P.withColouring x))
      (t : Test (P.withColouring y)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂)
      (X : ExtendedBordismB F.1.1 t.1.1) (g₁ g₂),
      F.2.1.IsGluing Z WZ j₁ j₂ → WZ.IsGluing t.2.1 X g₁ g₂ →
      ∃ (Φ : Fin P.count → Space → X.toBordismB.toOther.carrier)
        (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
        (L : (∀ i, SectorChoice (m := (y.2.1 i : ℕ)) (n := (x.2.1 i : ℕ)) ![(y.1 i : ℕ)]
            ![(x.1 i : ℕ)] (sectorPolynomial A m)) →
            Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
        (∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
          (Φ i)) ∧
        (Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j))) ∧
        (∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ i))) ∧
        (∀ σ, (L σ).support = O ∪ ⋃ i,
          sectorChoiceSet (Canon.collarModel 2)
            (fun i => B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)]) (Φ := Φ)
            (x := fun i => cableRow lam (y.2.1 i : ℕ)) (x' := fun i => cableRow lam (x.2.1 i : ℕ))
            (fun i => T₁ (y.1 i : ℕ) (y.2.1 i : ℕ)) (fun i => T₂ (x.1 i : ℕ) (x.2.1 i : ℕ)) τ i
            (σ i)) ∧
        ∀ l l', IsSwept X (L fun i => ((l' i, (l i).1), (l i).2))
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD x l ∪ i₂ '' TC y l')) ∪ g₂ '' t.2.2.1)) :
    ∃ (Λ : ∀ x : LoopColouring m P.count,
        (PointFilling (P.withColouring x) →₀ ℂ) →ₗ[ℂ] Canon.bhmvSpace θ T.toOther)
      (act : ∀ x : LoopColouring m P.count, (PointFilling (P.withColouring x) →₀ ℂ) →ₗ[ℂ]
        PointFilling (P.withColouring x) →₀ ℂ),
      (∀ x a, mkLinear (2 * m + 1) A (P.withColouring x) (act x a) =
        mkLinear (2 * m + 1) A (P.withColouring x) a) ∧
      ∀ y (t : Test (P.withColouring y)), ∃ (ev : Canon.bhmvSpace θ T.toOther →ₗ[ℂ] ℂ) (r : ℂ),
        r ≠ 0 ∧ (∀ a, ev (Λ y a) = r * testEval (2 * m + 1) A t (act y a)) ∧
          ∀ x ≠ y, ∀ a, ev (Λ x a) = 0 := by
  obtain ⟨cP, cR, s, hs, h0⟩ := exists_sectorCoefficients hm hord hδ
  have hp : 3 ≤ 2 * m + 1 := by omega
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp [finrank_prod]
  have hec : ∀ (x : LoopColouring m P.count) i,
      (x.1 i : ℕ) < m ∧ Even (x.2.1 i : ℕ) ∧ (x.2.1 i : ℕ) ≤ 2 * (x.1 i : ℕ) := fun x i =>
    ⟨(x.1 i).isLt, (x.2.2 i).1, (x.2.2 i).2⟩
  refine exists_cutMaps hp hord hθ hDC (fun x => P.withColouring x)
    (fun x l => ∏ i, upperWeight δ (sectorPolynomial A m) cR k₂ (x.1 i : ℕ) (x.2.1 i : ℕ) (l i))
    TD (fun x l => ∏ i, lowerWeight δ cP k₁ (x.1 i : ℕ) (x.2.1 i : ℕ) (l i)) TC
    (fun x v => ∏ i, stickWeight δ (kW _) (v i)) V
    (fun x => ∏ i, (sectorPolynomial A m).eval δ * s (x.1 i : ℕ) (x.2.1 i : ℕ))
    (fun x => Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero
      (sectorPolynomial_spec hm hord hδ).2 (hs _ _ (hec x i).1 (hec x i).2).1)
    hD hC hV hkeep (fun x F t WZ j₁ j₂ X g₁ g₂ h h' z hz => ?_)
    fun x y hxy F t WZ j₁ j₂ X g₁ g₂ h h' z hz => ?_
  · have := F.1.2
    have := t.1.2
    obtain ⟨Φ, O, L, hΦ, hd, hO, hL, hlow, hV'⟩ := hdiag x F t WZ j₁ j₂ X g₁ g₂ h h'
    obtain ⟨ev, hev⟩ := exists_skeinFunctional hp hord X
    choose K w hK hw using fun v => (hV' v).exists_value (p := 2 * m + 1) (A := A)
    refine ⟨w, fun v => ⟨K v, hK v, hw v⟩, ?_⟩
    simp only [fun l l' => (hlow l l').value_eq hev (hz l l'),
      fun v => (hV' v).value_eq hev ⟨K v, hK v, hw v⟩]
    exact sum_weights_mul_eq hm hord hδ ev hE hΦ hd hO hlam B cP cR hT₁ hT₁' hT₂ hT₂' hτ
      (fun i => (hec x i).1) hW hW' s (fun i => (hs _ _ (hec x i).1 (hec x i).2).2) hL
  · have := F.1.2
    have := t.1.2
    obtain ⟨Φ, O, L, hΦ, hd, hO, hL, hlow⟩ := hoff x y hxy F t WZ j₁ j₂ X g₁ g₂ h h'
    obtain ⟨ev, hev⟩ := exists_skeinFunctional hp hord X
    obtain ⟨k, hk⟩ : ∃ k, (y.1 k : ℕ) ≠ x.1 k ∨ (y.2.1 k : ℕ) ≠ x.2.1 k := by
      by_contra hne
      simp only [not_exists, not_or, not_not] at hne
      obtain ⟨xe, xc, hxc⟩ := x
      obtain ⟨ye, yc, hyc⟩ := y
      obtain rfl : xe = ye := funext fun k => Fin.ext (hne k).1.symm
      obtain rfl : xc = yc := funext fun k => Fin.ext (hne k).2.symm
      exact hxy rfl
    simp only [fun l l' => (hlow l l').value_eq hev (hz l l')]
    exact sum_weights_mul_eq_zero hm hord hδ ev hE hΦ hd hO hlam B cP cR hT₁ hT₁' hT₂ hT₂' hτ
      (fun i => (hec y i).1) (fun i => (hec x i).1)
      (h0 _ _ _ _ (hec y k).1 (hec x k).1 (hec y k).2 (hec x k).2 hk) hL

end PointFilling

end WRT

end
