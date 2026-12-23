/-
Tests for surgery presentations of a knot in an oriented 3-manifold.
-/
import Canon.DehnSurgery.PairPresentation
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.DehnSurgery.FarCircle
import Canon.Lemmas.DehnSurgery.FarTrefoil
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.IsotopyModels

/-!
# Tests for surgery presentations of a pair `(M, K)`

* Without surgery (`l = 0`): the unknot with framing `0` presents the 3-sphere with the unknot,
  the example of the source; a framed knot presents `(M, K)` exactly when its framing is `0`
  and some orientation-preserving smooth homeomorphism of the 3-sphere onto `M` carries it onto
  `K`; so the unknot with framing `1` does not present the 3-sphere with the unknot, and two
  pairs with the same presentation are homeomorphic.
* With one surgery (`l = 1`): a round circle with framing `0` far from the great circle, the
  great circle having the framing `1` or `-1`, presents a knot in an integral homology sphere;
  the manifold of a presentation is always an integral homology sphere; the great circle may not
  have the framing `0`, and the Hopf link presents nothing.  With the trefoil in place of the
  great circle the manifold is a homology sphere which is not simply connected: the surgery is
  not the trivial one.
* In general: the link is algebraically split in the sense of `Knot.Link.IsAlgebraicallySplit`;
  the manifold is a surgery on the 3-sphere along `L₁ ∪ ⋯ ∪ L_l` with their framings, and is
  compact; the knot enters through its image only; the relation is invariant
  under orientation-preserving diffeomorphisms of the manifold.
-/

namespace DehnSurgery.PairPresentationSanity

universe u

open scoped Manifold ContDiff

open Manifold3 Knot.SphereTube

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-! ### Without surgery -/

/-- Example, the one of the source. The pair of the 3-sphere and the unknot is presented by the
unknot alone with the framing `0`, without further components: the unknot is the great circle,
and the surgery on the empty link does nothing. -/
theorem isPairPresentation_unknot :
    IsPairPresentation (l := 0) ⟨greatCircle, fun _ => 0⟩ (Manifold.sphereOrientation 3)
      greatCircle := by
  refine ⟨fun i j hij => absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) hij, fun i => i.elim0, tube 0, id,
    greatCircle, tube 0, fun i => ?_, ?_, fun x => rfl, (tube_isZeroFramed_iff 0).2 rfl, rfl⟩
  · rw [Fin.fin_one_eq_zero i]
    exact sphereLinkingNumber_corePair_tube 0
  · exact (isSurgeryMap_fin_zero_iff _ _ _ _ _ _).2
      ⟨Homeomorph.refl _, fun y => rfl, contMDiff_id,
        fun y => Manifold.Orientation.preservesAt_id _ y⟩

/-- Value. Without surgery the notion is that of a framed knot and a homeomorphism of pairs: a
framed knot `L` of the 3-sphere presents `(M, K)` exactly when its framing is `0` and some smooth
homeomorphism of the 3-sphere onto `M` which preserves the orientations carries `L` onto `K`. -/
theorem isPairPresentation_zero_iff
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (oM : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    IsPairPresentation (l := 0) L oM K ↔
      L.framing 0 = 0 ∧
        ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M,
          ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧ (Manifold.sphereOrientation 3).Preserves oM φ ∧
            φ '' L.toLink.carrier = K.carrier := by
  have := K.t2Space
  constructor
  · rintro ⟨-, -, T, g, K₁, TK, hc, hs, hTK, hz, hcar⟩
    obtain ⟨φ, hφ, hgs, hgo⟩ := (isSurgeryMap_fin_zero_iff _ _ _ _ _ _).1 hs
    obtain rfl : ⇑φ = g := funext hφ
    have hT : T.IsZeroFramed := (T.isZeroFramed_iff_of_homeomorph TK φ fun i x => by
      rw [Fin.fin_one_eq_zero i]
      exact hTK x).1 hz
    refine ⟨(hc 0).symm.trans (T.isZeroFramed_iff_corePair.1 hT 0), φ, hgs, hgo, ?_⟩
    rw [← hcar, Knot.Link.carrier_eq_range, Knot.Link.carrier_eq_range, ← Set.range_comp]
    congr 1
    funext t
    show φ (L.toLink 0 t) = K₁ 0 t
    rw [← T.core, ← hTK, TK.core]
  · rintro ⟨h0, φ, hφs, hφo, hcar⟩
    obtain ⟨T, -, hT⟩ :=
      Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
    have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x =>
      (SurgeryData.bijective_mfderiv_of_preservesAt (hφo x)).injective
    refine ⟨fun i j hij => absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) hij, fun i => i.elim0, T, φ,
      L.toLink.map φ hφs φ.injective hd, T.map φ hφs φ.injective hd, hT, ?_, fun x => rfl, ?_, ?_⟩
    · exact (isSurgeryMap_fin_zero_iff _ _ _ _ _ _).2 ⟨φ, fun y => rfl, hφs, hφo⟩
    · refine (T.isZeroFramed_iff_of_homeomorph _ φ fun i x => rfl).2
        (T.isZeroFramed_iff_corePair.2 fun i => ?_)
      rw [hT, Fin.fin_one_eq_zero i, h0]
    · rw [Knot.Link.carrier_map, hcar]

/-- Non-example. The unknot with the framing `1` does not present the 3-sphere with the unknot:
the manifold and the knot are right, but the framing of the unknot is not carried to the
`0`-framing. -/
theorem not_isPairPresentation_unknot_one :
    ¬ IsPairPresentation (l := 0) ⟨greatCircle, fun _ => 1⟩ (Manifold.sphereOrientation 3)
      greatCircle := fun h =>
  one_ne_zero ((isPairPresentation_zero_iff _ _ _).1 h).1

/-- Property. Without surgery the pair is determined by the presentation: two pairs presented
by the same framed knot are related by a homeomorphism of the manifolds which carries one knot
onto the other. -/
theorem exists_homeomorph_of_isPairPresentation_zero {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    {oM' : Manifold.Orientation (𝓡 3) M'} {K' : Knot.Link (𝓡 3) M' 1}
    (h : IsPairPresentation (l := 0) L oM K) (h' : IsPairPresentation (l := 0) L oM' K') :
    ∃ ψ : M ≃ₜ M', ψ '' K.carrier = K'.carrier := by
  obtain ⟨-, φ, -, -, hφ⟩ := (isPairPresentation_zero_iff _ _ _).1 h
  obtain ⟨-, φ', -, -, hφ'⟩ := (isPairPresentation_zero_iff _ _ _).1 h'
  refine ⟨φ.symm.trans φ', ?_⟩
  rw [← hφ, ← hφ', Set.image_image]
  congr 1
  funext x
  simp

/-! ### With one surgery -/

/-- Example with a surgery. Let `K'` be the round circle with centre `(6, 0, 0)` of the plane
`z = 0` of `ℝ³`, seen in the 3-sphere, with the framing `0`, and let `L₁` be the great circle
with the framing `ε = ±1`.  The framed link `K' ∪ L₁` presents a knot in an oriented integral
homology sphere. -/
theorem exists_isPairPresentation_farLink {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (K : Knot.Link (𝓡 3) N 1),
      IsIntegralHomologySphere (𝓡 3) N ∧
        IsPairPresentation (l := 1) ⟨farLink, ![0, ε]⟩ oN K := by
  obtain ⟨N, _, _, _, oN, φ, K₁, TK, hφ, hTK, hz⟩ :=
    exists_isSurgeryMap_farLinkTube ε (p := 0) (q := 1) isCoprime_one_right
  have hk : ((farLinkTube ε).sublink (Fin.succEmb 1)).HasFraming 0 ε :=
    (Knot.Tube.hasFraming_iff_corePair _ (preservesOrientation_sublink_farLinkTube ε) 0 ε).2
      (sphereLinkingNumber_corePair_farLinkTube_one ε)
  refine ⟨N, inferInstance, inferInstance, inferInstance, oN, K₁,
    (hφ.isOrientedDehnSurgery.isIntegralHomologySphere_iff hk).2 (by simpa using hε),
    isAlgebraicallySplit_farLink, fun i => ?_, farLinkTube ε, φ, K₁, TK, fun i => ?_, hφ, hTK,
    hz, rfl⟩
  · rw [Subsingleton.elim i 0]
    exact hε
  · revert i
    exact Fin.forall_fin_two.2 ⟨sphereLinkingNumber_corePair_farLinkTube_zero ε,
      sphereLinkingNumber_corePair_farLinkTube_one ε⟩

/-- Example with a surgery that changes the manifold. Let `K'` be the round circle with centre
`(6, 0, 0)` of the plane `z = 0` of `ℝ³`, seen in the 3-sphere, with the framing `0`, and let
`L₁` be the trefoil `T(2, 3)` on the Clifford torus with the framing `ε = ±1`.  The framed link
`K' ∪ L₁` presents a knot in an oriented integral homology sphere which is not simply connected,
so that it is not the 3-sphere: the surgery along `L₁` is not the trivial one, which would give
the 3-sphere back. -/
theorem exists_isPairPresentation_farTrefoil {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (K : Knot.Link (𝓡 3) N 1),
      IsIntegralHomologySphere (𝓡 3) N ∧ ¬ SimplyConnectedSpace N ∧
        IsPairPresentation (l := 1) ⟨farTrefoil, ![0, ε]⟩ oN K := by
  obtain ⟨N, _, _, _, oN, φ, K₁, TK, hφ, hTK, hz, hsc⟩ :=
    exists_isSurgeryMap_farTrefoilTube (ε - 6) (p := 0) (q := 1) isCoprime_one_right one_ne_zero
  have h1 : ((farTrefoilTube (ε - 6)).corePair 1).sphereLinkingNumber 0 1 = ε := by
    rw [sphereLinkingNumber_corePair_farTrefoilTube_one]
    ring
  have hk : ((farTrefoilTube (ε - 6)).sublink (Fin.succEmb 1)).HasFraming 0 ε :=
    (Knot.Tube.hasFraming_iff_corePair _ (preservesOrientation_sublink_farTrefoilTube (ε - 6)) 0
      ε).2 h1
  refine ⟨N, inferInstance, inferInstance, inferInstance, oN, K₁,
    (hφ.isOrientedDehnSurgery.isIntegralHomologySphere_iff hk).2 (by simpa using hε), hsc,
    isAlgebraicallySplit_farTrefoil, fun i => ?_, farTrefoilTube (ε - 6), φ, K₁, TK, fun i => ?_,
    hφ, hTK, hz, rfl⟩
  · rw [Subsingleton.elim i 0]
    exact hε
  · revert i
    exact Fin.forall_fin_two.2 ⟨sphereLinkingNumber_corePair_farTrefoilTube_zero (ε - 6), h1⟩

/-- Property. The standing assumption of the source is forced: if a framed link with one
component besides the distinguished one presents `(M, K)`, then `M` is an integral homology
sphere. -/
theorem isIntegralHomologySphere_of_isPairPresentation_one
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    (h : IsPairPresentation (l := 1) L oM K) : IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨-, hf, T, g, K₁, TK, hc, hs, -⟩ := h
  have ho := hs.isOrientedDehnSurgery
  have hk : (T.sublink (Fin.succEmb 1)).HasFraming 0 (L.framing 1) :=
    (Knot.Tube.hasFraming_iff_corePair _ ho.2.1 0 _).2 (hc 1)
  refine (ho.isIntegralHomologySphere_iff hk).2 ?_
  have h1 := hf 0
  simpa using h1

/-- Non-example. The component `L₁` may not have the framing `0`: the far circle and the great
circle, both with the framing `0`, present nothing.  The surgery would give `S¹ × S²`. -/
theorem not_isPairPresentation_farLink_zero (oM : Manifold.Orientation (𝓡 3) M)
    (K : Knot.Link (𝓡 3) M 1) : ¬ IsPairPresentation (l := 1) ⟨farLink, ![0, 0]⟩ oM K := by
  rintro ⟨-, hf, -⟩
  have h1 := hf 0
  revert h1
  decide

/-- Non-example. The Hopf link presents nothing, whatever the framings: its two components have
linking number `1`, so it is not algebraically split. -/
theorem not_isPairPresentation_complexHopf (f : Fin 2 → ℤ) (oM : Manifold.Orientation (𝓡 3) M)
    (K : Knot.Link (𝓡 3) M 1) : ¬ IsPairPresentation (l := 1) ⟨Kirby.complexHopf, f⟩ oM K := by
  rintro ⟨ha, -⟩
  have h1 := ha 0 1 (by decide)
  rw [Kirby.sphereLinkingNumber_complexHopf] at h1
  exact one_ne_zero h1

/-! ### In general -/

variable {l : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1)}
  {oM : Manifold.Orientation (𝓡 3) M}

/-- Property. The link of a surgery presentation is algebraically split in the sense of
`Knot.Link.IsAlgebraicallySplit`. -/
theorem isAlgebraicallySplit_of_isPairPresentation {K : Knot.Link (𝓡 3) M 1}
    (h : IsPairPresentation L oM K) : L.toLink.IsAlgebraicallySplit :=
  h.1

/-- Property. The manifold of a presentation is the surgery on the 3-sphere along the framed
link `L₁ ∪ ⋯ ∪ L_l`: it is obtained by oriented Dehn surgery with the coefficients `0 / 1` along
a tube of that link whose parallels have the framings as their linking numbers with the
components. -/
theorem exists_isOrientedDehnSurgery_of_isPairPresentation {K : Knot.Link (𝓡 3) M 1}
    (h : IsPairPresentation L oM K) :
    ∃ T : Knot.Tube (L.toLink.sublink (Fin.succEmb l)),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i.succ) ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T 0 1 oM := by
  obtain ⟨-, -, T, g, K₁, TK, hc, hs, -⟩ := h
  exact ⟨T.sublink (Fin.succEmb l), fun i => hc i.succ, hs.isOrientedDehnSurgery⟩

/-- Property. The manifold of a presentation is compact. -/
theorem compactSpace_of_isPairPresentation {K : Knot.Link (𝓡 3) M 1}
    (h : IsPairPresentation L oM K) : CompactSpace M := by
  obtain ⟨-, -, T, g, K₁, TK, hc, hs, -⟩ := h
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ :=
    hs.isOrientedDehnSurgery
  exact SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Convention. The knot enters through its image only: knots with the same image, for instance
a knot and the same knot run through backwards, have the same presentations. -/
theorem isPairPresentation_congr {K K' : Knot.Link (𝓡 3) M 1} (h : K.carrier = K'.carrier) :
    IsPairPresentation L oM K ↔ IsPairPresentation L oM K' := by
  simp only [IsPairPresentation, h]

/-- Property. The relation sees the pair up to orientation-preserving diffeomorphism: a
presentation of `(M, K)` presents the image of `K` in every oriented manifold which receives
an orientation-preserving diffeomorphism from `M`. -/
theorem isPairPresentation_mapDiffeo {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {oM' : Manifold.Orientation (𝓡 3) M'} {K : Knot.Link (𝓡 3) M 1}
    (h : IsPairPresentation L oM K) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hΦ : oM.Preserves oM' Φ) :
    IsPairPresentation L oM' (K.mapDiffeo Φ) := by
  obtain ⟨h1, h2, T, g, K₁, TK, hc, hs, hTK, hz, hcar⟩ := h
  exact ⟨h1, h2, T, fun y => Φ (g y), K₁.mapDiffeo Φ, TK.mapDiffeo Φ, hc,
    hs.comp_diffeomorph Φ hΦ, fun x => congrArg Φ (hTK x),
    (TK.isZeroFramed_mapDiffeo_iff Φ).2 hz, by
      rw [Knot.Link.carrier_mapDiffeo, Knot.Link.carrier_mapDiffeo, hcar]⟩

end DehnSurgery.PairPresentationSanity
