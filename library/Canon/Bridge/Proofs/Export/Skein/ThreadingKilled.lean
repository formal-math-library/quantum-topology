/-
Linear maps that kill threadings, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Skein.ModuleThreading
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# Linear maps that kill threadings

Every framed link of an oriented three-manifold without boundary is isotopic to the link of the
cores of thin bands, so a linear map that kills the threadings of one polynomial along a band
kills, carried over, those along a component of a framed link.

## Main results

* `Export.exists_bandFamily_isIsotopic`
* `Export.map_threadEach_eq_zero`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A framed link in the interior is isotopic to the cores of a family of bands. -/
theorem exists_bandFamily_isIsotopic (G : Canon.FramedLink I M) (hG : IsInterior G) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsBandFamily I b),
      G.IsIsotopic (Canon.bandCoreLink hb) := by
  obtain ⟨b, hb⟩ := exists_isGermOf hG
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hb.1
  refine ⟨_, Skein.thinBand ε b, hthin ε hε le_rfl, ?_⟩
  have hw : IsBandGerm I (Skein.thinBand ε b) := (hthin ε hε le_rfl).isBandGerm
  have h₁ : G.IsIsotopic (bandLink hb.1) :=
    .rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq (Equiv.refl _) (fun _ => false)
      fun i t => (hb.2 i t))
  have h₂ : (bandLink hb.1).IsIsotopic (bandLink hw) :=
    (isIsotopic_bandLink_thinBand hb.1 hε hw).symm _ _
  have h₃ : (bandLink hw).IsIsotopic (Canon.bandCoreLink (hthin ε hε le_rfl)) :=
    .rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq (Equiv.refl _) (fun _ => false)
      fun i t => rfl)
  exact (h₁.trans _ _ _ h₂).trans _ _ _ h₃

variable [SecondCountableTopology M] [I.Boundaryless] (o : Manifold.Orientation I M)
  (hE : Module.finrank ℝ E = 3) {R : Type*} [CommRing R] (A : Rˣ)
  {V : Type*} [AddCommGroup V] [Module R V]

/-- **Killed threadings.**  A linear map that kills the threadings of `S` along a band, with any
polynomials along the others, kills, carried to the older skein module, those along a component. -/
theorem map_threadEach_eq_zero (q : Skein.SkeinModule o R A →ₗ[R] V) (S : Polynomial R)
    (hq : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), Skein.IsBandFamily I b →
      ∀ (P : Fin n → Polynomial R) (i : Fin n), P i = S → q (Skein.threadFamily o A P b) = 0)
    (G : Canon.FramedLink I M) (i : Fin G.numComponents)
    (Q : Fin G.numComponents → Polynomial R) (hQ : Q i = S) :
    q (skeinModuleEquiv o hE R A (Canon.SkeinModule.threadEach o.toOther A G Q)) = 0 := by
  obtain ⟨n, b, hb, hiso⟩ :=
    exists_bandFamily_isIsotopic G fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨e, he⟩ := Canon.SkeinModule.exists_equiv_threadEach_of_isIsotopic
    (o := o.toOther) (A := A) hiso
  rw [← he Q]
  exact (congrArg q (skeinModuleEquiv_threadEach o hE A hb _)).trans
    (hq n b hb _ (e i) (by simp [hQ]))

end Export

end
