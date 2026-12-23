/-
The isotopy classes of framed links of the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.BandLink

/-!
# Isotopy classes of framed links in the two parts of the library

In an oriented three-manifold without boundary, thickening a link along its framing and taking
the cores and widths of bands are inverse bijections between the isotopy classes of links given
by curves with vector fields and those of links swept out by annuli.

## Main definitions and results

* `Skein.OtherBridge.classEquiv`, with `Skein.OtherBridge.classEquiv_mk` (the thickening) and
  `Skein.OtherBridge.classEquiv_symm_mk` (cores and widths).
* `Skein.OtherBridge.isIsotopic_of_linkClass_eq`: links with one class are isotopic.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The class of the cores and widths of bands sweeping out a link. -/
def otherClass (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3) :
    LinkClass I M → Canon.LinkClass I M :=
  Quotient.lift
    (fun K : FramedLink I M => Canon.LinkClass.mk
      (bandLink K.exists_bands.choose_spec.choose_spec.1.isBandGerm))
    fun K K' (h : FramedLink.IsotopicB K K') => by
      induction h with
      | rel x y hxy =>
        obtain ⟨m, F, hF, hband, h0, h1⟩ := hxy
        have hx := x.exists_bands.choose_spec.choose_spec
        have hy := y.exists_bands.choose_spec.choose_spec
        refine Quotient.sound ?_
        exact ((isIsotopic_bandLink_of_bandSet o hE hx.1 (hband 0 (left_mem_Icc.2 zero_le_one))
          (hx.2.symm.trans h0)).trans _ _ _
          (isIsotopic_bandLink_of_family hF fun u hu => (hband u hu).isBandGerm)).trans _ _ _
          (isIsotopic_bandLink_of_bandSet o hE (hband 1 (right_mem_Icc.2 zero_le_one)) hy.1
            (h1.symm.trans hy.2))
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- It may be computed with any bands sweeping out the link. -/
theorem otherClass_mk (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (K : FramedLink I M)
    (hK : (K : Set M) = bandSet b) :
    otherClass o hE (Quotient.mk (FramedLink.isotopySetoid I M) K) =
      Canon.LinkClass.mk (bandLink hb.isBandGerm) :=
  Quotient.sound (isIsotopic_bandLink_of_bandSet o hE K.exists_bands.choose_spec.choose_spec.1 hb
    (K.exists_bands.choose_spec.choose_spec.2.symm.trans hK))

/-- On the class of a germ it gives the link along the germ. -/
theorem otherClass_germClass (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    otherClass o hE (germClass b) = Canon.LinkClass.mk (bandLink hb) := by
  obtain ⟨w, hw, hfam⟩ := exists_pos_forall_isBandFamily hb
  rw [germClass_eq hb hw (hfam w hw le_rfl) ⟨_, n, _, hfam w hw le_rfl, rfl⟩ rfl,
    otherClass_mk o hE (hfam w hw le_rfl) _ rfl]
  exact Quotient.sound (isIsotopic_bandLink_thinBand hb hw _)

variable [BoundarylessManifold I M]

/-- On the class of a thickened link it gives back the link. -/
theorem otherClass_linkClass (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    (L : Canon.FramedLink I M) : otherClass o hE (linkClass L) = Canon.LinkClass.mk L := by
  obtain ⟨b, hb⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  rw [linkClass_eq_germClass hb, otherClass_germClass o hE hb.1]
  exact Quotient.sound (.rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq (Equiv.refl _)
    (fun _ => false) fun i t => (hb.2 i t).symm))

/-- Links with one class are isotopic. -/
theorem isIsotopic_of_linkClass_eq (o : Canon.ManifoldOrientation I M)
    (hE : Module.finrank ℝ E = 3) {L L' : Canon.FramedLink I M}
    (h : linkClass L = linkClass L') : L.IsIsotopic L' :=
  Quotient.exact ((otherClass_linkClass o hE L).symm.trans
    ((congrArg (otherClass o hE) h).trans (otherClass_linkClass o hE L')))

/-- **The bijection of the two sets of isotopy classes.** -/
def classEquiv (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3) :
    Canon.LinkClass I M ≃ LinkClass I M where
  toFun := Quotient.lift linkClass fun _ _ h => linkClass_eq_of_isIsotopic h
  invFun := otherClass o hE
  left_inv c := Quotient.inductionOn c (otherClass_linkClass o hE)
  right_inv c := by
    obtain ⟨L, rfl⟩ := exists_linkClass_eq c
    rw [otherClass_linkClass o hE L]
    rfl

/-- The bijection thickens a link. -/
@[simp]
theorem classEquiv_mk (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    (L : Canon.FramedLink I M) : classEquiv o hE (Canon.LinkClass.mk L) = linkClass L :=
  rfl

/-- Its inverse takes cores and widths. -/
theorem classEquiv_symm_mk (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (K : FramedLink I M)
    (hK : (K : Set M) = bandSet b) :
    (classEquiv o hE).symm (Quotient.mk (FramedLink.isotopySetoid I M) K) =
      Canon.LinkClass.mk (bandLink hb.isBandGerm) :=
  otherClass_mk o hE hb K hK

end Skein.OtherBridge
