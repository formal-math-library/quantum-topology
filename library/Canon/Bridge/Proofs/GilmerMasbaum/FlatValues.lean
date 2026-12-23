/-
Values of links that are flat in a chart, in a closed extended manifold.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.GluedFunctional
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRelations

/-!
# Values of links flat in a chart

A field along the cores of bands which is nowhere in their planes frames the cores as a link
isotopic to that of the bands.  The framed points of that link depend on the cores alone, so bands
with equal cores outside a chart give links equal there, and bands whose cores are flat in the
chart give planar links when the field is vertical there.  So the values `θ_p` of such bands in a
closed extended manifold satisfy every relation of the Temperley-Lieb category.

## Main definitions

* `Canon.Skein.BoxAlgebra.IsTransverseField`: a field along cores, nowhere in the bands.
* `Canon.Skein.BoxAlgebra.coreSet`: the points of the cores.

## Main results

* `Canon.Skein.BoxAlgebra.IsTransverseField.exists_fieldLink`: the framed link of the field.
* `WRT.sum_mul_value_eq_zero`: the relations between values.
-/

noncomputable section

open Set Function Module Bundle CategoryTheory
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling
open _root_.Skein (IsBandGerm)
open _root_.Skein.OtherBridge (bandLink coreVel coreWidth)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {W : M → E}

/-- The points of the cores of bands. -/
def coreSet (b : Fin n → ℝ × ℝ → M) : Set M := {x | ∃ i s, b i (s, 0) = x}

variable [IsManifold I ∞ M]

variable (I) in
/-- A field, given on the points, which is smooth along the cores of bands and nowhere in their
planes. -/
structure IsTransverseField (b : Fin n → ℝ × ℝ → M) (W : M → E) : Prop where
  /-- The field is smooth along the cores. -/
  smooth : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞
    fun t => (⟨b i (t, 0), W (b i (t, 0))⟩ : TangentBundle I M)
  /-- Velocity, width and field are independent. -/
  independent : ∀ i t, LinearIndependent ℝ
    ![coreVel (I := I) b i t, coreWidth (I := I) b i t, W (b i (t, 0))]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **The link framed by the field** runs through the cores and is isotopic to the link of the
bands. -/
theorem IsTransverseField.exists_fieldLink (hW : IsTransverseField I b W) (hb : IsBandGerm I b) :
    ∃ L : FramedLink I M, L.IsIsotopic (bandLink hb) ∧
      L.support = (fun x => (⟨x, W x⟩ : TangentBundle I M)) '' coreSet b := by
  have hlin : ∀ i t (u : ℝ), LinearIndependent ℝ (M := E)
      ![coreVel (I := I) b i t, (1 - u) • coreWidth (I := I) b i t + u • W (b i (t, 0))] :=
    fun i t u => _root_.Skein.OtherBridge.linearIndependent_interpolation (hW.independent i t) u
  have hvel : ∀ i t, coreVel (I := I) b i t = curveVelocity I (fun r => b i (r, 0)) t := fun i t =>
    _root_.Skein.OtherBridge.coreVel_eq_curveVelocity i (hb.1 i) t
  let L : FramedLink I M := ⟨n, fun i t => ⟨b i (t, 0), W (b i (t, 0))⟩, hW.smooth, fun i t => by
      show (⟨b i (t + 1, 0), W (b i (t + 1, 0))⟩ : TangentBundle I M) = _
      rw [hb.2.1],
    fun i k s t h => hb.2.2.2.1 i k s t h, fun i t => by
      have h := hlin i t 1
      simp only [sub_self, zero_smul, zero_add, one_smul, hvel] at h
      exact h⟩
  refine ⟨L, Relation.EqvGen.symm _ _ ?_, ?_⟩
  · refine _root_.Skein.OtherBridge.isIsotopic_of_image_interpolation
      (_root_.Skein.OtherBridge.isGermOf_bandLink hb).isInterior ?_ ?_
    · ext x
      simp only [FramedLink.mem_image]
      rfl
    · intro i s k t h u _
      obtain ⟨rfl, m, rfl⟩ := hb.2.2.2.1 i k s t h
      have e : _root_.Skein.OtherBridge.framingVec (bandLink hb) i (s + m) =
          coreWidth (I := I) b i s := by
        have hp := ((bandLink hb).isFramedLinkBand.periodic i).int_mul m s
        rw [mul_one] at hp
        exact congrArg (fun p : TangentBundle I M => (show E from p.2)) hp
      rw [e]
      show LinearIndependent ℝ (M := E) ![curveVelocity I (fun r => b i (r, 0)) s, _]
      rw [← hvel]
      exact hlin i s u
  · ext z
    simp only [FramedLink.support, mem_iUnion, mem_range, coreSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- A link framed by a field which is vertical over the flat points of coordinates of space is
planar there over the flat cores. -/
theorem isPlanarOver_of_field {φ : Space → M} {L : FramedLink I M}
    (hL : L.support = (fun x => (⟨x, W x⟩ : TangentBundle I M)) '' coreSet b)
    (hvert : ∀ z, W (φ (flatPt z)) = mfderiv (𝓡 3) I φ (flatPt z) vertical)
    {P : Set (ℝ × ℝ)} (hP : coreSet b ∩ range φ = (φ ∘ flatPt) '' P) : IsPlanarOver φ L P := by
  have hfr : ∀ w, framed I φ (flatPt w, vertical) =
      (⟨φ (flatPt w), W (φ (flatPt w))⟩ : TangentBundle I M) :=
    fun w => TotalSpace.ext rfl (heq_of_eq (hvert w).symm)
  have hflat : ∀ q : Space, q 2 = 0 → flatPt (q 0, q 1) = q := fun q hq => by
    ext k
    fin_cases k <;> simp [flatPt, graphPt, hq]
  ext z
  constructor
  · rintro ⟨hz, hr⟩
    obtain ⟨x, hx, rfl⟩ := hL ▸ hz
    obtain ⟨w, hw, rfl⟩ := hP.subset ⟨hx, hr⟩
    exact ⟨(flatPt w, vertical), ⟨by simpa [flatPt, graphPt] using hw,
      by simp [flatPt, graphPt], rfl⟩, hfr w⟩
  · rintro ⟨⟨q, v⟩, ⟨hq, hq2, hv⟩, rfl⟩
    obtain rfl : v = vertical := hv
    rw [← hflat q hq2, hfr]
    have hm := hP.superset (mem_image_of_mem (φ ∘ flatPt) hq)
    exact ⟨hL.symm.subset ⟨_, hm.1, rfl⟩, hm.2⟩

end Canon.Skein.BoxAlgebra

namespace WRT

open Canon.Skein.BoxAlgebra BordismB
open Canon (PlanarMatching)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space)
open Canon.Skein (IsPlanarTangle vertical)

/-- **Relations of the values of flat bands.**  Let links of a closed extended manifold be swept
out by bands with one field nowhere in them, vertical over the flat points of a chart, let their
cores be flat tangles in the chart with the same straight tails and agree outside it.  Then a
linear relation of the matchings in the Temperley-Lieb category holds for the values, each divided
by its loop values. -/
theorem sum_mul_value_eq_zero {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E E'} {δ : ℂ}
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) {ι : Type*} (t : Finset ι)
    (a : ι → ℂ) {z : ι → ℂ} {K : ι → Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hz : ∀ j ∈ t, IsExtendedValue p A X (K j) (z j))
    {N : ι → ℕ} {b : ∀ j, Fin (N j) → ℝ × ℝ → X.toBordismB.carrier}
    (hb : ∀ j ∈ t, Skein.IsBandFamily (𝓡∂ (2 + 1)) (b j))
    (hK : ∀ j ∈ t, (K j : Set X.toBordismB.carrier) = Skein.bandSet (b j))
    {φ : Space → X.toBordismB.toOther.carrier}
    (hφ : Canon.Skein.IsPositiveEmbedding X.toBordismB.toOther.orientation φ)
    {W : X.toBordismB.toOther.carrier → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)}
    (hW : ∀ j ∈ t, IsTransverseField (M := X.toBordismB.toOther.carrier) (Canon.collarModel 2)
      (b j) W)
    (hvert : ∀ w, W (φ (flatPt w)) =
      mfderiv (𝓡 3) (Canon.collarModel 2) φ (flatPt w) vertical)
    {m n : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} (hx : ∀ i, |x i| < 1) (hx' : ∀ i, |x' i| < 1)
    (hxi : Function.Injective x) (hxi' : Function.Injective x') {c : ι → ℕ} {T : ι → Set (ℝ × ℝ)}
    (D : ι → PlanarMatching m n)
    (hT : ∀ j ∈ t, IsPlanarTangle x x' (-1) 1 (T j) (D j) (c j))
    (hT1 : ∀ j ∈ t, ∀ w ∈ T j, |w.1| < 1)
    (hcore : ∀ j ∈ t, coreSet (b j) ∩ range φ = (φ ∘ flatPt) '' (T j ∪ stripTails x x'))
    (hout : ∀ j ∈ t, ∀ k ∈ t, coreSet (b j) \ range φ = coreSet (b k) \ range φ)
    (hrel : ∑ j ∈ t, a j • Canon.TL.diagram δ (D j) = 0) :
    ∑ j ∈ t, a j * (δ ^ c j)⁻¹ * z j = 0 := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_skeinFunctional hp hA X
  choose L hLi hLs using fun (j : ι) (hj : j ∈ t) =>
    (hW j hj).exists_fieldLink (X.toBordismB.isBandFamily_toOther (hb j hj)).isBandGerm
  let L' : ι → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier := fun j =>
    if h : j ∈ t then L j h else Canon.FramedLink.emptyLink _ _
  have hL' : ∀ j (hj : j ∈ t), L' j = L j hj := fun j hj => dif_pos hj
  have hrels := sum_smul_mk_eq_zero (A := A) (o := X.toBordismB.toOther.orientation) hδA hδ
    (by simp [finrank_prod]) hφ hx hx' hxi hxi' t a hT1 (L := L')
    (fun j hj => by
      rw [hL' j hj]
      exact isPlanarOver_of_field (hLs j hj) hvert (hcore j hj))
    (fun j hj k hk => by
      rw [hL' j hj, hL' k hk, hLs j hj, hLs k hk]
      ext v
      constructor <;> rintro ⟨⟨y, hy, rfl⟩, hr⟩
      · exact ⟨⟨y, ((hout j hj k hk).subset ⟨hy, hr⟩).1, rfl⟩, hr⟩
      · exact ⟨⟨y, ((hout k hk j hj).subset ⟨hy, hr⟩).1, rfl⟩, hr⟩)
    D hT hrel
  have h0 := congrArg Φ hrels
  rw [map_sum, map_zero] at h0
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h0
  rw [map_smul, smul_eq_mul, hL' j hj, hΦ (K j) (z j) (hz j hj),
    mk_toOtherLink_eq (hb j hj) (hK j hj) (hLi j hj)]

end WRT

end
