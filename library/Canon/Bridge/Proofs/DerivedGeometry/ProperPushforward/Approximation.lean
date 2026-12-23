import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPushforward
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ChartIntersections
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.PullbackCover
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.TruncationCoherent
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TruncationApproximation
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Approximation of pullbacks of coherent sheaves by coherent sheaves

Let `p` and `q` be maps out of a scheme almost of finite type to two others, and let pushforward
along `p` have finite cohomological amplitude. For a coherent sheaf `a` the truncations
`τ^{≥ n} q^* a` are coherent, and for `n` negative enough maps out of them, and out of their
pushforwards along `p`, to coherent sheaves are the maps out of `q^* a`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.2.2.

## Main results

* `DerivedGeometry.Prestack.truncGE_pullback_mem_coherentObjects`: the truncations are coherent;
* `DerivedGeometry.Prestack.exists_approximation_of_amplitude`: the approximation.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat Filter

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The connective sheaves on a prestack with affine diagonal and a finite affine cover are the
connective part of a t-structure whose coconnective part is read on the charts. -/
theorem isTStructure_connectiveSheaves_of_hasAffineDiagonal {Z : Prestack k}
    (hdiag : HasAffineDiagonal Z.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    IsTStructure (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      {F | ∀ (y : AffineChart Z) a (n : ℤ), 0 < n →
        ((valueTuple Z F y.1).obj a).toDGModule.HomologyVanishes n} := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨m, c, G, hc, hfield, hG, -, hadj, hfull, hfaith, hzero, hread⟩ :=
    PerfectStacks.exists_affine_charts hT Z hdiag hcov
  have hD := isStableCategory_qcoh Z
  have := hD.quasicategory
  have hM := fun v : (DGAlgebra k) _⦋0⦌ => isStableCategory_underlying_modProj (v := v)
  have := fun v => (hM v).quasicategory
  obtain ⟨_, _, _, _, _, ψ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hD
  choose _ _ _ _ _ φ _ hdist' using fun v => exists_isTriangulated_hoFunctor _ (hM v)
  exact isTStructure_connectiveSheaves_of_overlaps (c := fun i => ⟨c i, hc i⟩)
    (r := fun i => (hoFunctor.map (G i)).toFunctor) hT (exists_basicOpen (Y := Z) hT) hfield hdist φ
    hdist' hD (isCocomplete_qcoh Z) (preservesSmallColimits_underlyingEvaluation Z)
    (fun i => (hadj i).some) hzero
    fun i j => PerfectStacks.exists_overlap (c := c) hc hread i j

section Truncation

variable {W X : Prestack k} [HasShift (hoFunctor.obj (QCoh W : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh W : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh W : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh W : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh W : SSet.{u + 1}))]
  {φ : SuspensionIso (QCoh W : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh W : SSet.{u + 1})) (1 : ℤ))}
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh W : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  {t : TStructure (hoFunctor.obj (QCoh W : SSet.{u + 1}))}

include hdist in
/-- **The truncations `τ^{≥ n}` of the pullback of a coherent sheaf are coherent**, for a map of
schemes almost of finite type. -/
theorem truncGE_pullback_mem_coherentObjects (hW : IsSchemeAlmostFiniteType W)
    (hX : IsSchemeAlmostFiniteType X) (q : W ⟶ X)
    (hle : ∀ F : (QCoh W : SSet.{u + 1}) _⦋0⦌, t.le 0 (hoObj F) ↔ F ∈ connectiveSheaves W)
    (hge : ∀ F : (QCoh W : SSet.{u + 1}) _⦋0⦌, t.ge 0 (hoObj F) →
      ∀ (y : AffineChart W) a (n : ℤ), 0 < n →
        ((valueTuple W F y.1).obj a).toDGModule.HomologyVanishes n)
    (a : (coherentSheaves X) _⦋0⦌) (n : ℤ) :
    ((t.truncGE n).obj (hoObj ((underlyingPullback q).app _ a.1))).as.as ∈ coherentObjects W := by
  have hT := isEquivalence_toAnimated k
  have hWf := hW.isAlmostFiniteType
  obtain ⟨m, Q, hQ, hQc⟩ := hX.1.2
  choose κ _ O hO hOc using fun l =>
    exists_affineCover_of_isZariskiOpen hT hWf hW.1.2 (isZariskiOpen_preimage_map q (hQ l).1)
  obtain ⟨d, hd, hfin⟩ := exists_charts_pullback_finite hT hWf hX.isAlmostFiniteType q
    (O := fun s : Σ l, κ l => O s.1 s.2) (Q := fun s => Q s.1)
    (fun s => ⟨(hO s.1 s.2).1, (hO s.1 s.2).2.1⟩) (fun s => hQ s.1) (fun s => (hO s.1 s.2).2.2)
    fun x hx => by
      obtain ⟨l, hl⟩ := hQc _ (isField_pointRing_map q x hx)
      obtain ⟨i, hi⟩ := hOc l x hl hx
      exact ⟨⟨l, i⟩, hi⟩
  obtain ⟨b, hb⟩ := hfin a.1 ((vertex_mem_fullSubcomplex_iff _).1 a.2)
  exact truncGE_mem_coherentObjects hdist (Set.ext fun F => (hle F).symm) hge hWf hd
    (fun i a => (hb i a).1) (fun i a => (hb i a).2) n

end Truncation

/-- **Coherent approximation of the pullback of a coherent sheaf** along a map `q` out of a scheme
almost of finite type, from the amplitude of pushforward along another map `p`. -/
theorem exists_approximation_of_amplitude {P X Y' : Prestack k} (p : P ⟶ Y') (q : P ⟶ X)
    (hP : IsSchemeAlmostFiniteType P) (hX : IsSchemeAlmostFiniteType X)
    (hY' : IsSchemeAlmostFiniteType Y')
    {hqY' : Quasicategory (QCoh Y' : SSet.{u + 1})} {hqP : Quasicategory (QCoh P : SSet.{u + 1})}
    (pqc : (⟨(QCoh P : SSet.{u + 1}), hqP⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh Y' : SSet.{u + 1}), hqY'⟩)
    (adjp : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback p)) pqc)
    (hamp : ∃ N : ℤ, ∀ F ∈ connectiveSheaves P, ∀ (y : AffineChart Y') a,
      ∀ n < -N, ((valueTuple Y' (pqc.hom.app _ F) y.1).obj a).toDGModule.HomologyVanishes n)
    (a : (coherentSheaves X) _⦋0⦌) (c : (coherentSheaves Y') _⦋0⦌) :
    ∃ (M : ℤ → (coherentSheaves P) _⦋0⦌)
      (s : ∀ n, hoObj ((underlyingPullback q).app _ a.1) ⟶ hoObj (M n).1),
      (∀ᶠ n in atBot, Function.Bijective fun v : hoObj (pqc.hom.app _ (M n).1) ⟶ hoObj c.1 =>
        (hoFunctor.map pqc.hom).toFunctor.map (s n) ≫ v) ∧
      ∀ b : (coherentSheaves P) _⦋0⦌, ∀ᶠ n in atBot,
        Function.Surjective fun m : hoObj (M n).1 ⟶ hoObj b.1 => s n ≫ m := by
  -- the triangulated homotopy categories and the exact pushforward
  have hSP := isStableCategory_qcoh P
  have hSY := isStableCategory_qcoh Y'
  have := hSP.quasicategory
  have := hSY.quasicategory
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hSP
  obtain ⟨_, _, _, _, _, ψ, _, hdist'⟩ := exists_isTriangulated_hoFunctor _ hSY
  obtain ⟨_, hpt⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh Y' : SSet.{u + 1})) (D := (QCoh P : SSet.{u + 1})) (F := underlyingPullback p)
    (preservesSmallColimits_underlyingPullback_field p) hSP.exists_zero ψ φ hSY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y') fun _ => inferInstance) hdist' hdist
  let push : hoFunctor.obj (QCoh P : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y' : SSet.{u + 1}) :=
    (hoFunctor.map pqc.hom).toFunctor
  let adj : (hoFunctor.map (underlyingPullback p)).toFunctor ⊣ push :=
    adjp.homotopyCategoryAdjunction
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : push.IsTriangulated := adj.isTriangulated_rightAdjoint
  -- the t-structures read on charts
  obtain ⟨t, hle, hge⟩ := (isTStructure_connectiveSheaves_of_hasAffineDiagonal
    hP.hasAffineDiagonal hP.1.2).exists_homotopy_tStructure hdist
  obtain ⟨t', hle', hge'⟩ := (isTStructure_connectiveSheaves_of_hasAffineDiagonal
    hY'.hasAffineDiagonal hY'.1.2).exists_homotopy_tStructure hdist'
  let L : hoFunctor.obj (QCoh P : SSet.{u + 1}) := hoObj ((underlyingPullback q).app _ a.1)
  refine ⟨fun n => ⟨((t.truncGE n).obj L).as.as, (vertex_mem_fullSubcomplex_iff _).2
      (truncGE_pullback_mem_coherentObjects hdist hP hX q hle (fun F => (hge F).1) a n)⟩,
    fun n => (t.truncGEπ n).app L, ?_, fun b' => ?_⟩
  · -- the amplitude, on the triangulated category
    obtain ⟨N, hN⟩ := hamp
    obtain ⟨m, y, hy, hy'⟩ := exists_dgPoints_cover (isEquivalence_toAnimated k) hY'.1.2
    refine ProperPushforward.eventually_bijective_map_truncGEπ_comp t t' push N (fun Z n hZ => ?_)
      L (hoObj c.1) (plus_of_mem_coherentObjects ψ (fun F => (hge' F).2)
        ((vertex_mem_fullSubcomplex_iff _).1 c.2))
    have h₀ : t'.IsLE (push.obj (Z⟦n⟧)) N := by
      refine isLE_of_homologyVanishes ψ (fun F => (hle' F).2) (c := fun i => ⟨y i, hy i⟩) hy' _ N
        fun i a l hl => hN _ ((hle _).1 (t.le_shift n n 0 (add_zero n) Z hZ)) ⟨y i, hy i⟩ a l hl
    have : t'.IsLE ((shiftFunctor (hoFunctor.obj (QCoh P : SSet.{u + 1})) n ⋙ push).obj Z) N :=
      h₀
    have : t'.IsLE ((push.obj Z)⟦n⟧) N := t'.isLE_of_iso ((push.commShiftIso n).app Z) N
    exact (t'.isLE_of_shift (push.obj Z) (n + N) n N).le
  · exact (ProperPushforward.eventually_bijective_truncGEπ_comp t L (hoObj b'.1)
      (plus_of_mem_coherentObjects φ (fun F => (hge F).2)
        ((vertex_mem_fullSubcomplex_iff _).1 b'.2))).mono fun _ h => h.2

end DerivedGeometry.Prestack

end
