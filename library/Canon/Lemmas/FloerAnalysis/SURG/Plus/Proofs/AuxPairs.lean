/-
Generic paths of the pairs of the auxiliary quadruple count every lens oddly.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPairs
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.LensCounts

/-!
# Lens paths of the auxiliary quadruple

In each pair of the auxiliary quadruple the lenses are bigons and a domain without the basepoint
vanishes at the other marked point, so for generic paths of nearly symmetric structures every lens
is counted oddly.  Non-negativity holds on every such path, and with finitely many weighted discs
this is all that is used of the discs.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.holdsForGenericPath_isAuxLensPath`: lens paths are generic.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

open Isotopy Isotopy.LensTable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  (Δ : MultiAnalyticData (F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn))

/-- **Lens paths are generic**: for a generic path of a pair, a nilpotent value at the basepoint
with finitely many discs of non-zero weight makes the path a lens path. -/
theorem holdsForGenericPath_isAuxLensPath {a b : Fin 4} (hab : a < b) :
    (Δ.pairData a b hab.ne).HoldsForGenericPath fun J =>
      ∀ {Λ : Type} [CommRing Λ] (U : Λ), IsNilpotent U →
        (∀ x y, (support (discWeight (auxValues t U)
          ((F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn).curve a)
          ((F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn).curve b) (F.auxPoints ε)
          J (x := x) (y := y))).Finite) →
        F.IsAuxLensPath hε hε' (hε20.trans (by norm_num)) hr hS hconn U a b hab.ne J := by
  have hε8 : ε < 1 / 8 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  let D := (F.auxQuadruple hε hε' hε8 hr hS hconn).pair a b hab.ne
  obtain ⟨T, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr hab
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  have hW : range D.w ⊆ F.auxMarked ε a b := by
    rintro _ ⟨m, rfl⟩
    exact mem_insert _ _
  have hflat : ∀ (x y : D.Generator) (φ : WhitneyClass (HeegaardFloer.torus (range ∘ D.lower))
      (HeegaardFloer.torus (range ∘ D.upper)) x.1 y.1) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ p ∈ F.auxMarked ε a b, f p = f F.base := fun x y φ f hf =>
    F.apply_auxMarked_eq hε hε' hε4 hr φ hf
  obtain ⟨G, hG, hdense, hP⟩ := holdsForGenericPath_oddLenses_of_flat (D := D) (T := T)
    Sum.inl_injective hT.quarter hT.quarter_other rfl hW
    (fun x y φ f hf h0 p hp => (hflat x y φ f hf p hp).trans (h0 ⟨0, one_pos⟩))
    (fun x => hT.choice hd x.2) (fun h => Nat.succ_le_succ (Fin.pos h.some))
    (fun n => (hT.region n).symm ▸
      ((F.isBandFamily_auxBand hε hε20 hab).isBand n.1).nonempty_homeomorph_closure_lenses n.2)
    (Δ.pairData a b hab.ne)
  refine ⟨G, hG, hdense, fun J hJ {Λ} _ U hU hfin => ⟨T, hT, ?_⟩⟩
  obtain ⟨hu₀, hu₁⟩ := auxValues_apply t U
  have hoff := F.auxPoints_notMem hε hε' hε8 hr
  obtain ⟨hbase, hbase'⟩ := F.auxPoints_base ε a b
  exact
    { injective := Sum.inl_injective
      quarter := hT.quarter
      quarter_other := hT.quarter_other
      k_eq := rfl
      choice := fun x => hT.choice hd x.2
      flat := fun x y φ f hf p hp => (hflat x y φ f hf p hp).trans (congrArg f hbase.symm)
      base_mem := hbase'
      off := fun k h => h.elim (hoff k a) (hoff k b)
      nilpotent := hu₀.symm ▸ hU
      value_one := hu₁
      finite := hfin
      nonneg := fun x y d f hf p hp => by
        obtain ⟨v, hv, -⟩ := d.2.2
        exact GLUA.isClassMultiplicity_nonneg (Δ.pairData a b hab.ne).toNearlySymmetricData J.2.1
          hv hp ((hf p hp _).2 rfl)
      odd := hP J hJ }

end FloerAnalysis.Surgery.TriangleFrame

end
