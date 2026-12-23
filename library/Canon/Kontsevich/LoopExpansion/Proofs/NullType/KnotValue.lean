import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.Reduction
import Canon.Lemmas.WFoam.UnknotInvariant
import Canon.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.RenameFramed
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# The value of a knot alone

The modified integral of a knot with framing zero is its final framed integral times that of the
hump.  The inverse of the latter has Euler degree at least zero, so alternating sums of modified
integrals that lie deep enough give the same for the final framed integrals.

## Main results

* `SkeinStructure.NullType.modifiedIntegral_knot`: the modified integral of a knot.
* `SkeinStructure.NullType.ofFramed_eq_modifiedIntegral`: the series of a marked link of one
  component.
* `SkeinStructure.NullType.sum_ofChordSpace_finalFramedIntegral_mem`: from modified to final
  framed integrals.
-/

noncomputable section

open scoped Manifold
open Jacobi
open SkeinStructure.LoopExpansion (eulerFiltration)

namespace SkeinStructure.NullType

open Kontsevich

/-- The modified integral of a Morse knot with framing zero. -/
theorem modifiedIntegral_knot
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    LMO.modifiedIntegral ⟨K, 0⟩ = finalFramedIntegral hump 0 * finalFramedIntegral K 0 := by
  rw [RationalHump.finalFramedIntegral_hump_zero,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse (L := ⟨K, 0⟩) hK]
  rfl

/-- Renaming circles along the identity changes nothing. -/
theorem mapCircles_refl_apply {n d : ℕ}
    (x : Canon.FiniteType.FramedChordSpace ℂ (Canon.FiniteType.Skeleton.circles n) d) :
    Canon.FiniteType.FramedChordSpace.mapCircles (Equiv.refl (Fin n)) x = x := by
  induction x using Canon.FiniteType.FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨u, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
    rw [Canon.FiniteType.FramedChordSpace.mapCircles_ofDiagram,
      Canon.FiniteType.ChordDiagram.mapCircles_mk]
    refine congrArg (fun u => Canon.FiniteType.FramedChordSpace.ofDiagram ℂ
      (Canon.FiniteType.ChordDiagram.mk u)) ?_
    ext1
    funext c
    rcases c with c | c
    · rfl
    · exact c.elim0
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- The modified series of a Morse framed link of period one with one component and framing zero is
the modified integral of any Morse knot isotopic to it. -/
theorem ofFramed_eq_modifiedIntegral {G : Canon.SpatialFramedLink} (hG : G.toLink.IsMorse)
    {J : ∀ d, Canon.FiniteType.FramedChordSpace ℂ
      (Canon.FiniteType.Skeleton.circles G.numComponents) d}
    (hJ : G.IsModifiedKontsevichIntegral J) (b : Fin 1 ≃ Fin G.numComponents)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (hiso : (Knot.IntFramedLink.ofPeriodOne G b).toLink.IsotopicB K)
    (hf : G.framingNumber (b 0) = 0) (d : ℕ) :
    ChordDiagram.Space.ofFramed 1 d ℂ (Canon.FiniteType.FramedChordSpace.mapCircles b.symm (J d)) =
      (LMO.modifiedIntegral ⟨K, 0⟩ d : ChordDiagram.Space ℂ 1) := by
  obtain ⟨M, w, hw⟩ := G
  obtain ⟨m, γ, h1, h2, h3, h4⟩ := M
  obtain rfl : 1 = m := Fin.equiv_iff_eq.1 ⟨b⟩
  obtain rfl : b = Equiv.refl _ := Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
  let L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Knot.IntFramedLink.ofPeriodOne ⟨⟨1, γ, h1, h2, h3, h4⟩, w, hw⟩ (Equiv.refl (Fin 1))
  have hp : L.toLink.toPeriodOne = ⟨1, γ, h1, h2, h3, h4⟩ :=
    Knot.Link.toPeriodOne_ofPeriodOne ⟨1, γ, h1, h2, h3, h4⟩
  have hLM : L.toLink.IsMorse :=
    (Knot.Link.isMorse_toPeriodOne_iff L.toLink).1 (Eq.mpr (congrArg Canon.Link.IsMorse hp) hG)
  have hex : ∀ (N : Canon.Link), N = L.toLink.toPeriodOne → ∀ (v : Fin N.numComponents → ℝ → _)
      (hv : ∀ i, Canon.IsFraming (N.curve i) (v i)),
      (∀ (i : Fin 1) (j : Fin N.numComponents), (j : ℕ) = i →
        (⟨N, v, hv⟩ : Canon.SpatialFramedLink).framingNumber j = L.framing i) →
      ∀ J₀, (⟨N, v, hv⟩ : Canon.SpatialFramedLink).IsModifiedKontsevichIntegral J₀ →
      ∀ (a : Fin N.numComponents ≃ Fin 1),
        ChordDiagram.Space.ofFramed 1 d ℂ
            (Canon.FiniteType.FramedChordSpace.mapCircles a (J₀ d)) =
          (LMO.modifiedIntegral L d : ChordDiagram.Space ℂ 1) := by
    rintro _ rfl v hv hfr J₀ hJ₀ a
    obtain ⟨J', hJ', e⟩ := Kontsevich.exists_isModifiedKontsevichIntegral L hLM v hv
      fun i => hfr i i rfl
    obtain rfl := Canon.SpatialFramedLink.isModifiedKontsevichIntegral_unique _ hJ₀ hJ'
    obtain rfl : a = Equiv.refl _ := Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
    exact (congrArg (ChordDiagram.Space.ofFramed 1 d ℂ) (mapCircles_refl_apply _)).trans
      (congrArg Subtype.val (congrFun e d))
  refine (hex _ hp.symm w hw (fun i j h => ?_) J hJ _).trans ?_
  · obtain rfl : j = i := Fin.ext h
    rfl
  have hw0 : L.framing = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact hf
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hLM,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse (L := ⟨K, 0⟩) hK, hw0,
    finalFramedIntegral_eq_of_isotopic_of_isMorse hLM hK hiso 0]

/-- The same for a Morse framed link isotopic to one which represents a knot of the 3-sphere, the
knot being represented by `K` as well. -/
theorem ofFramed_eq_modifiedIntegral_of_isotopicB {B G : Canon.SpatialFramedLink}
    {e : Fin B.numComponents ≃ Fin G.numComponents} (hBG : B.IsIsotopicVia G e)
    (hG : G.toLink.IsMorse)
    {J : ∀ d, Canon.FiniteType.FramedChordSpace ℂ
      (Canon.FiniteType.Skeleton.circles G.numComponents) d}
    (hJ : G.IsModifiedKontsevichIntegral J) (b : Fin 1 ≃ Fin B.numComponents)
    {K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK₀ : K₀.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b).toSphere.toLink)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (hiso : K.toSphere.IsotopicB K₀) (hf : B.framingNumber (b 0) = 0) (d : ℕ) :
    ChordDiagram.Space.ofFramed 1 d ℂ
        (Canon.FiniteType.FramedChordSpace.mapCircles (b.trans e).symm (J d)) =
      (LMO.modifiedIntegral ⟨K, 0⟩ d : ChordDiagram.Space ℂ 1) := by
  refine ofFramed_eq_modifiedIntegral hG hJ (b.trans e) hK ?_ ?_ d
  swap
  · rw [Equiv.trans_apply, hBG.framingNumber_eq, hf]
  have hB : (Knot.IntFramedLink.ofPeriodOne B b).toLink.IsotopicB K :=
    Knot.Link.isotopic_toSphere_iff.1 (hK₀.symm.trans hiso.symm)
  have hh := (Knot.FramedLink.isotopicB_ofPeriodOneFramed (n := 1) hBG b).toLink
  change (Knot.IntFramedLink.ofPeriodOne B b).toLink.IsotopicB
    (Knot.IntFramedLink.ofPeriodOne G (b.trans e)).toLink at hh
  exact hh.symm.trans hB

/-- **From modified to final framed integrals.** -/
theorem sum_ofChordSpace_finalFramedIntegral_mem {ι : Type*}
    {k : Finset ι → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : ∀ J, (k J).IsMorse) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ (U : Finset ι) (d : ℕ), ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • (c • ofChordSpace ℂ
        (LMO.modifiedIntegral ⟨k J, 0⟩ d : ChordDiagram.Space ℂ 1)) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card)
    (U : Finset ι) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card •
      ofChordSpace ℂ (finalFramedIntegral (k J) 0 d : ChordDiagram.Space ℂ 1) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card := by
  have h' : ∀ (V : Finset ι) (e : ℕ), ∑ J ∈ V.powerset, (-1 : ℤ) ^ J.card •
      ofChordSpace ℂ (LMO.modifiedIntegral ⟨k J, 0⟩ e : ChordDiagram.Space ℂ 1) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) V.card := fun V e => by
    have h1 := h V e
    simp only [smul_comm _ c, ← Finset.smul_sum] at h1
    exact (Submodule.smul_mem_iff _ hc).1 h1
  have hG : IsUnit (finalFramedIntegral hump 0) :=
    ChordDiagram.Space.Completed.isUnit_of_apply_zero _ (finalFramedIntegral_apply_zero hump 0)
  have e : ∀ J, finalFramedIntegral (k J) 0 =
      Ring.inverse (finalFramedIntegral hump 0) * LMO.modifiedIntegral ⟨k J, 0⟩ := fun J => by
    rw [modifiedIntegral_knot (hk J), ← mul_assoc, Ring.inverse_mul_cancel _ hG, one_mul]
  simp only [e, ← component_ofCompletedChordSpace, ofCompletedChordSpace_mul,
    GradedCompletion.component_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun x _ => ?_
  simp only [← mul_smul_comm, ← Finset.mul_sum, component_ofCompletedChordSpace]
  have h2 := LoopExpansion.mul_mem_eulerFiltration (p := 0) (q := U.card)
    (LoopExpansion.ofChordSpace_inverse_hump_mem_eulerFiltration x.1) (h' U x.2)
  rwa [Nat.zero_add] at h2

end SkeinStructure.NullType

end
