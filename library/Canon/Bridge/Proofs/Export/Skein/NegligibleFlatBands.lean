/-
Negligible combinations of bands that are flat in coordinates of space.
-/
import Canon.Bridge.Proofs.Export.Skein.NegligibleBox
import Canon.Bridge.Proofs.GilmerMasbaum.FlatValues

/-!
# Negligible combinations of flat bands

Bands with one field along their cores that is nowhere in them, vertical over the flat points of
coordinates of space, are isotopic to links planar there along their cores.  So bands whose cores
draw the diagrams of a negligible element in a box, and agree outside the coordinates, give a
combination that is killed by every linear map killing the threadings of `S_{r-1}`.

## Main results

* `Export.sum_smul_map_mk_eq_zero_of_field`
-/

open Set Function Bundle Module CategoryTheory Polynomial
open scoped Manifold ContDiff
open TemperleyLiebB (TLCat TL Diagram)
open Canon.Skein.BoxAlgebra
open Canon.Skein.Encircling (rowLines)

noncomputable section

namespace Export

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [SecondCountableTopology M] [I.Boundaryless]
  (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3) {K : Type u} [Field K] {A : Kˣ} {δ : K}

omit [SecondCountableTopology M] [I.Boundaryless] in
/-- A link isotopic to that of bands has the class of the set they sweep out. -/
theorem linkClass_eq_mk_of_bandLink [BoundarylessManifold I M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) {L : Canon.FramedLink I M}
    (hL : L.IsIsotopic (Skein.OtherBridge.bandLink hb.isBandGerm))
    {U : Skein.FramedLink I M} (hU : (U : Set M) = Skein.bandSet b) :
    Skein.OtherBridge.linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid I M) U := by
  rw [Skein.OtherBridge.linkClass_eq_of_isIsotopic hL,
    Skein.OtherBridge.linkClass_eq_germClass (Skein.OtherBridge.isGermOf_bandLink hb.isBandGerm)]
  have h1 : Skein.thinBand 1 b = b := Skein.thinBand_one b
  exact Skein.OtherBridge.germClass_eq hb.isBandGerm one_pos (h1.symm ▸ hb) U (by rw [h1, hU])

include hE

/-- **Negligible combinations of flat bands.**  Bands with one transverse field, vertical over
the flat points of the chart, with cores along the drawings of the diagrams there and equal
outside it. -/
theorem sum_smul_map_mk_eq_zero_of_field (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)
    (hδ : δ ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module K V] (q : Skein.SkeinModule o K A →ₗ[K] V)
    (hq : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), Skein.IsBandFamily I b →
      ∀ (P : Fin n → K[X]) (i : Fin n), P i = Chebyshev.S K ((r : ℤ) - 1) →
        q (Skein.threadFamily o A P b) = 0)
    {N : ℕ} (z : TLCat.obj K δ N ⟶ TLCat.obj K δ N) (hz : TemperleyLiebB.IsNegligible K δ z)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ)
    {W : M → E} (hvert : ∀ w, W (φ (flatPt w)) =
      mfderiv (𝓡 3) I φ (flatPt w) Canon.Skein.vertical)
    {x : Fin N → ℝ} (hx : ∀ i, |x i| < 1) (hm : StrictMono x)
    {n : Diagram N N → ℕ} {b : ∀ D, Fin (n D) → ℝ × ℝ → M}
    (hb : ∀ D, Skein.IsBandFamily I (b D)) (hW : ∀ D, IsTransverseField I (b D) W)
    {U : Diagram N N → Skein.FramedLink I M} (hU : ∀ D, (U D : Set M) = Skein.bandSet (b D))
    {c : Diagram N N → ℕ} {T : Diagram N N → Set (ℝ × ℝ)}
    (hT : ∀ D, Canon.Skein.IsPlanarTangle x x (-1) 1 (T D) (Diagram.toMatching D) (c D))
    (hT1 : ∀ D, ∀ w ∈ T D, |w.1| < 1)
    (hid : T (Diagram.id N) = {w | |w.2| ≤ 1 ∧ ∃ i, w.1 = x i})
    (hcore : ∀ D, coreSet (b D) ∩ range φ = (φ ∘ flatPt) '' (T D ∪ rowTails x))
    (hout : ∀ D D', coreSet (b D) \ range φ = coreSet (b D') \ range φ) :
    ∑ D, ((TL.basis K δ N).repr z D * (δ ^ c D)⁻¹) • q (Skein.SkeinModule.mk o K A (U D)) = 0 := by
  choose L hLi hLs using fun D => (hW D).exists_fieldLink (hb D).isBandGerm
  have hplan : ∀ D, IsPlanarOver φ (L D) (T D ∪ rowTails x) := fun D =>
    isPlanarOver_of_field (hLs D) hvert (hcore D)
  have hagree : ∀ D, AgreesOff φ (L D) (L (Diagram.id N)) := fun D => by
    rw [AgreesOff, hLs D, hLs (Diagram.id N)]
    ext v
    constructor <;> rintro ⟨⟨y, hy, rfl⟩, hr'⟩
    · exact ⟨⟨y, ((hout D _).subset ⟨hy, hr'⟩).1, rfl⟩, hr'⟩
    · exact ⟨⟨y, ((hout _ D).subset ⟨hy, hr'⟩).1, rfl⟩, hr'⟩
  have h₀ : IsPlanarOver φ (L (Diagram.id N)) (rowLines x) := by
    convert hplan (Diagram.id N) using 1
    rw [hid]
    ext w
    constructor
    · intro hw
      rcases le_total |w.2| 1 with h | h
      exacts [.inl ⟨h, hw⟩, .inr ⟨h, hw⟩]
    · rintro (hw | hw) <;> exact hw.2
  exact sum_smul_map_mk_eq_zero o hE hδA hδ hr hA hrK q hq z hz hφ hx hm h₀
    (fun D => ⟨T D, hT D, hT1 D, hplan D, hagree D⟩)
    fun D => linkClass_eq_mk_of_bandLink (hb D) (hLi D) (hU D)

end Export

end
