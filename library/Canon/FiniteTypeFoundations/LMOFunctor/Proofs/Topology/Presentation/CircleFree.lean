/-
Surgery presentations without circles.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Capped
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straighten
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straightened
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Other.Proofs.KnotPolynomial.KauffmanSkeinModule
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp

/-!
# Presentations without circles

A bottom-top tangle in a cobordism which is the cube, with the parametrisation of its boundary,
has after a change of the margins of its tubes a straight presentation without circles: the capped
manifold is homeomorphic, so diffeomorphic, to the three-sphere, which is surgery on the empty
link.

## Main results

* `FiniteTypeFoundations.exists_sphereDiffeomorph`: homeomorphic to the sphere is diffeomorphic to
  it, with the orientations.
* `FiniteTypeFoundations.BottomTopTangle.exists_straightPresentation_zero`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- An oriented closed manifold homeomorphic to the three-sphere is diffeomorphic to it, by a map
which keeps the orientations. -/
theorem exists_sphereDiffeomorph (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (G : Canon.SphereThree ≃ₜ N.carrier) :
    ∃ Φ : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier,
      Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3) N.orientation Φ := by
  have hpre : IsPreconnected (univ : Set Canon.SphereThree) :=
    G.symm.surjective.denseRange.preconnectedSpace G.symm.continuous |>.isPreconnected_univ
  have : PreconnectedSpace Canon.SphereThree := ⟨hpre⟩
  have : ConnectedSpace Canon.SphereThree := ⟨⟨Canon.SphereThree.northPole⟩⟩
  obtain ⟨Φ⟩ :=
    Canon.nonempty_diffeomorph_of_homeomorph (Canon.ManifoldOrientation.sphere 3) N.orientation G
  have hb : ∀ q, Function.Bijective (Canon.differential (𝓡 3) (𝓡 3) Φ q) := fun q =>
    Canon.bijective_differential (Φ.isLocalDiffeomorph q) (by simp)
  have key : ∀ o' : Canon.ManifoldOrientation (𝓡 3) N.carrier,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o' Φ
        Canon.SphereThree.northPole →
      Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3) o' Φ := fun o' h q =>
    Canon.PreservesOrientationAt.of_isPreconnected hpre
      (fun y _ => Φ.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hb y) (mem_univ _) h
      (mem_univ q)
  rcases Canon.preservesOrientationAt_or_neg (o := Canon.ManifoldOrientation.sphere 3)
    (o' := N.orientation) (hb Canon.SphereThree.northPole) with h | h
  · exact ⟨Φ, key _ h⟩
  · let e := (ℝ ∙ EuclideanSpace.single (0 : Fin (3 + 1)) (1 : ℝ))ᗮ.reflection
    have he : LinearMap.det e.toLinearEquiv.toLinearMap < 0 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (by simp)]
      norm_num
    let r : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree :=
      { toEquiv := (Canon.sphereIsometryMap e).toEquiv
        contMDiff_toFun := Canon.contMDiff_sphereIsometryMap e
        contMDiff_invFun := Canon.contMDiff_sphereIsometryMap e.symm }
    have hr : Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
        (-Canon.ManifoldOrientation.sphere 3) r :=
      Canon.isOrientationReversing_sphereIsometryMap e he
    have hneg : Canon.IsOrientationPreserving (-Canon.ManifoldOrientation.sphere 3)
        N.orientation Φ := fun q => by
      have h' : Canon.PreservesOrientationAt (-Canon.ManifoldOrientation.sphere 3)
          (- -N.orientation) Φ q := Canon.preservesOrientationAt_neg_neg_iff.2 (key _ h q)
      rwa [neg_neg] at h'
    exact ⟨r.trans Φ, hneg.comp hr (Φ.contMDiff.mdifferentiable (by simp))
      (r.contMDiff.mdifferentiable (by simp))⟩

/-- A bottom-top tangle whose capped manifold is homeomorphic to the sphere has a straight
presentation without circles. -/
theorem exists_straightPresentation_zero_of_capped (T : BottomTopTangle g f)
    (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier} {j : C(T.carrier, N.carrier)}
    (hP : IsOpen P) (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hinj : InjOn a P) (hloc : ∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q)
    (hor : ∀ x, Canon.toSphereThree x ∈ P →
      Canon.IsPositiveFrame (N.orientation.orient (a (Canon.toSphereThree x)))
        fun i => Canon.differential 𝓘(ℝ, Space) (𝓡 3) (a ∘ Canon.toSphereThree) x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))
    (hj : IsEmbedding j) (hrange : range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ)
    (hparam : ∀ q : modelSurface 0 0, j (T.param q) = a (Canon.toSphereThree q))
    (htube : ∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
      j (T.tube i p) = a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), (p.2 : ℂ)))))
    (G : Canon.SphereThree ≃ₜ N.carrier) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ S : FramedTangleB (g + f) 0, IsStraightPresentation S T' (fun _ => 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_sphereDiffeomorph N G
  have g₀ := (Canon.Link.isSurgeryGluing_id_of_numComponents_eq_zero
    (L := (Canon.SpatialFramedLink.flatUnlink 0).toLink) rfl (fun i => i.elim0)
      fun i => i.elim0).postcomp_diffeomorph Φ hΦ
  let k : Fin (Canon.SpatialFramedLink.flatUnlink 0).toLink.numComponents ⊕ Unit → ℝ → N.carrier :=
    Sum.elim (fun i => i.elim0) fun _ _ => Φ Canon.SphereThree.northPole
  obtain ⟨L, τ, ψ, σ, D, V, W, e, hn, hL, hτ, hV, hVP, -, hVarc, he, heinj,
      ⟨hW, hWout, hWV, heid⟩, heL, heD⟩ :=
    exists_straightGluing_of_gluing (g := g) (f := f) N hP hout harc hinj hloc hor g₀ (k := k)
      (fun j => by
        rcases j with i | -
        · exact i.elim0
        · exact contMDiff_const)
      (isClosed_iUnion_of_finite fun j => by
        rcases j with i | -
        · exact i.elim0
        · simp [k])
      fun i => i.elim0
  obtain ⟨T', hcob, hpres, τ', σ', S, -, hS, -, -⟩ :=
    exists_presentation_of_straightened T N hinj hloc hj hrange hparam htube hL hτ hV hVP hW hWout
      hWV hVarc he heinj heid heL heD
  have h0 : L.numComponents = 0 := hn
  refine ⟨T', hcob, hpres, ?_⟩
  revert S
  rw [h0]
  exact fun S hS => ⟨S, hS⟩

namespace BottomTopTangle

/-- **A tangle in the cube has a presentation without circles.** -/
theorem exists_straightPresentation_zero (T : BottomTopTangle g f)
    (F : T.carrier ≃ₜ standardCube) (hF : ∀ q, (F (T.param q) : Space) = q) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ S : FramedTangleB (g + f) 0, IsStraightPresentation S T' (fun _ => 1) := by
  classical
  obtain ⟨N, _, P, a, j, hP, hout, harc, hinj, hloc, hor, hj, hrange, hparam, htube, -⟩ :=
    exists_cappedExterior T
  set C : Set Canon.SphereThree := Canon.toSphereThree '' standardCube with hCd
  set O : Set Canon.SphereThree := (Canon.toSphereThree '' openCube)ᶜ
  have hcC : IsClosed C :=
    ((isCompact_iff_compactSpace.2 compactSpace_standardCube).image
      Canon.continuous_toSphereThree).isClosed
  have hopen : IsOpen openCube := by
    rw [openCube, ← interior_standardCube]
    exact isOpen_interior
  have hcO : IsClosed O := (Canon.isOpenEmbedding_toSphereThree.isOpenMap _ hopen).isClosed_compl
  have hsub : openCube ⊆ standardCube := fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hcover : ∀ q, q ∈ C ∨ q ∈ O := fun q => or_iff_not_imp_left.2 fun h h' =>
    h (image_mono hsub h')
  have hi : IsEmbedding Canon.toSphereThree := Canon.isOpenEmbedding_toSphereThree.isEmbedding
  let e : standardCube ≃ₜ C := hi.homeomorphImage standardCube
  let G : Canon.SphereThree → N.carrier := fun q =>
    if h : q ∈ C then j (F.symm (e.symm ⟨q, h⟩)) else a q
  have hG : ∀ (x : Space) (hx : x ∈ standardCube),
      G (Canon.toSphereThree x) = j (F.symm ⟨x, hx⟩) := fun x hx => by
    refine (dif_pos (mem_image_of_mem _ hx)).trans (congrArg (fun z => j (F.symm z)) ?_)
    exact e.symm_apply_eq.2 rfl
  have hGa : ∀ q ∈ O, G q = a q := fun q hq => by
    by_cases h : q ∈ C
    · obtain ⟨x, hx, rfl⟩ := h
      have hm : x ∈ modelSurface 0 0 :=
        mem_modelSurface_zero.2 ⟨hx, fun h => hq ⟨x, h, rfl⟩⟩
      rw [hG x hx, show F.symm ⟨x, hx⟩ = T.param ⟨x, hm⟩ from
        F.symm_apply_eq.2 (Subtype.ext (hF ⟨x, hm⟩).symm), hparam]
    · exact dif_neg h
  have hac : ContinuousOn a O := fun q hq =>
    (hloc q (hout hq)).contMDiffAt.continuousAt.continuousWithinAt
  have hcont : Continuous G := by
    rw [← continuousOn_univ, ← show C ∪ O = univ from eq_univ_of_forall hcover]
    refine ContinuousOn.union_of_isClosed ?_ (hac.congr hGa) hcC hcO
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : C.domRestrict G = fun q => j (F.symm (e.symm q)) := funext fun q => dif_pos q.2
    rw [this]
    exact j.continuous.comp (F.symm.continuous.comp e.symm.continuous)
  have hout' : ∀ q ∉ C, q ∈ O := fun q h => (hcover q).resolve_left h
  have hmiss : ∀ q ∉ C, G q ∉ range j := fun q h hy => by
    rw [hrange] at hy
    exact hy ⟨q, h, (hGa q (hout' q h)).symm⟩
  have hin : ∀ q ∈ C, G q ∈ range j := fun q ⟨x, hx, e⟩ => ⟨_, e ▸ (hG x hx).symm⟩
  have hbij : Function.Bijective G := by
    refine ⟨fun p q hpq => ?_, fun y => ?_⟩
    · by_cases hp : p ∈ C <;> by_cases hq : q ∈ C
      · obtain ⟨x, hx, rfl⟩ := hp
        obtain ⟨y, hy, rfl⟩ := hq
        rw [hG x hx, hG y hy] at hpq
        exact congrArg Canon.toSphereThree
          (congrArg Subtype.val (F.symm.injective (hj.injective hpq)))
      · exact absurd (hpq ▸ hin p hp) (hmiss q hq)
      · exact absurd (hpq ▸ hin q hq) (hmiss p hp)
      · rw [hGa p (hout' p hp), hGa q (hout' q hq)] at hpq
        exact hinj (hout (hout' p hp)) (hout (hout' q hq)) hpq
    · by_cases hy : y ∈ range j
      · obtain ⟨z, rfl⟩ := hy
        exact ⟨Canon.toSphereThree (F z : Space), (hG _ (F z).2).trans (by simp)⟩
      · rw [hrange, notMem_compl_iff] at hy
        obtain ⟨q, hq, rfl⟩ := hy
        exact ⟨q, hGa q (hout' q hq)⟩
  exact exists_straightPresentation_zero_of_capped T N hP hout harc hinj hloc hor hj hrange hparam
    htube (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hcont)

end BottomTopTangle

end FiniteTypeFoundations

end
