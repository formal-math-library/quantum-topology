/-
The maps through a cut of the cylinder from tangles in the parts and in the cylinder.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CutMaps
import Canon.Bridge.Proofs.GilmerMasbaum.CylinderAbsorption
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# The maps through a cut of the cylinder

When the cylinder over a surface with banded points is cut, tangles at the two ends of the parts
make framed links with all fillings and tests, and combinations of tangles in the cylinder which
begin with the straight strands, with the coefficient one, all others giving the vector zero, keep
all vectors.  So only the values in the glued manifolds are left to be compared.

## Main results

* `WRT.PointFilling.exists_cutMaps_of_tangles`
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.PointFilling

open PointStateSpace

/-- **The maps through a cut of the cylinder**, from tangles in the two parts and combinations in
the cylinder whose first term is that of the straight strands and whose other terms vanish. -/
theorem exists_cutMaps_of_tangles {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W))
    {S T : ExtendedSurface} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
    {i₁ : D.toBordismB.carrier → (BordismB.cylinder S.surface).carrier}
    {i₂ : C.toBordismB.carrier → (BordismB.cylinder S.surface).carrier}
    (hDC : D.IsGluing C (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) i₁ i₂)
    {I : Type*} (P : I → BandedPoints S)
    {J J' J'' : I → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (J' i)] [∀ i, Fintype (J'' i)]
    (a : ∀ i, J i → ℂ) (TD : ∀ i, J i → Set D.toBordismB.carrier)
    (b : ∀ i, J' i → ℂ) (TC : ∀ i, J' i → Set C.toBordismB.carrier)
    (c : ∀ i, J'' i → ℂ) (V : ∀ i, J'' i → Set (BordismB.cylinder S.surface).carrier)
    (v₀ : ∀ i, J'' i) (hc : ∀ i, c i (v₀ i) = 1) (hV₀ : ∀ i, V i (v₀ i) = (P i).strands)
    (s : I → ℂ) (hs : ∀ i, s i ≠ 0)
    (hTD : ∀ i l, (P i).IsTangle D.toBordismB.inCollar (TD i l))
    (hTC : ∀ i l, (P i).IsTangle C.toBordismB.outCollar (TC i l))
    (hV : ∀ i v, v ≠ v₀ i → ∀ (F : PointFilling (P i)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          WZ j₁ j₂ →
        ∃ h : (P i).IsTangle WZ.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' V i v),
          mk p A (⟨F.1, WZ, _, h⟩ : PointFilling (P i)) = 0)
    (hdiag : ∀ i (F : PointFilling (P i)) (t : Test (P i)) (WZ : ExtendedBordismB F.1.1 S)
      (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (k₁ k₂),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          WZ j₁ j₂ → WZ.IsGluing t.2.1 X k₁ k₂ →
      ∀ z : J i → J' i → ℂ,
        (∀ l l', ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
          (L : Set X.toBordismB.carrier) =
            k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD i l ∪ i₂ '' TC i l')) ∪ k₂ '' t.2.2.1 ∧
          IsExtendedValue p A X L (z l l')) →
        ∃ w : J'' i → ℂ,
          (∀ v, ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
            (L : Set X.toBordismB.carrier) =
              k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V i v) ∪ k₂ '' t.2.2.1 ∧
            IsExtendedValue p A X L (w v)) ∧
          ∑ l, ∑ l', a i l * b i l' * z l l' = s i * ∑ v, c i v * w v)
    (hoff : ∀ i j, i ≠ j → ∀ (F : PointFilling (P i)) (t : Test (P j))
      (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (k₁ k₂),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          WZ j₁ j₂ → WZ.IsGluing t.2.1 X k₁ k₂ →
      ∀ z : J i → J' j → ℂ,
        (∀ l l', ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
          (L : Set X.toBordismB.carrier) =
            k₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD i l ∪ i₂ '' TC j l')) ∪ k₂ '' t.2.2.1 ∧
          IsExtendedValue p A X L (z l l')) →
        ∑ l, ∑ l', a i l * b j l' * z l l' = 0) :
    ∃ (Λ : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] Canon.bhmvSpace θ T.toOther)
      (act : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] PointFilling (P i) →₀ ℂ),
      (∀ i x, mkLinear p A (P i) (act i x) = mkLinear p A (P i) x) ∧
      ∀ j (t : Test (P j)), ∃ (ev : Canon.bhmvSpace θ T.toOther →ₗ[ℂ] ℂ) (r : ℂ), r ≠ 0 ∧
        (∀ x, ev (Λ j x) = r * testEval p A t (act j x)) ∧ ∀ i ≠ j, ∀ x, ev (Λ i x) = 0 := by
  classical
  refine exists_cutMaps hp hA hθ hDC P a TD b TC c V s hs
    (fun i l F WD e₁ e₂ h => F.2.2.2.exists_framedLink_union h.1 (hTD i l))
    (fun i l t CN l₁ l₂ h => (hTC i l).exists_framedLink_union h.1 t.2.2.2)
    (fun i v F WZ j₁ j₂ h => if e : v = v₀ i then by rw [e, hV₀]; exact F.isTangle_cylinder h
      else (hV i v e F WZ j₁ j₂ h).1)
    (fun i F WZ j₁ j₂ h => ?_) hdiag hoff
  rw [Finset.sum_eq_single (v₀ i) (fun v _ hv => by
    rw [(hV i v hv F WZ j₁ j₂ h).2, smul_zero]) (fun hv => absurd (Finset.mem_univ _) hv),
    hc, one_smul]
  exact mk_cylinder_eq hp hA F h _ (by rw [hV₀]; rfl)

end WRT.PointFilling

end
