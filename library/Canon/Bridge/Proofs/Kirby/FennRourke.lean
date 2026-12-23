import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Bridge.Proofs.Kirby.CylinderTwist
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Kirby.FennRourke
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Links2.Proofs.Kirby.TwistIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.TwistLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnitCircleStep

/-!
# Fenn–Rourke moves in the two settings

A Fenn–Rourke move of integer-framed links of the sphere twists about the great circle `z₂ = 0`;
one of framed links of period one twists in the cylinder over the unit disc. Once the other
components are moved away from the wall of the cylinder the two twists give isotopic links, and
the framings agree because linking matrices change in the same way, so each move is a chain of
isotopies and moves of the other kind.

## Main results

* `Kirby.IsFennRourkeMove.isFennRourkeEquivalent_ofPeriodOne`: a move in the sphere gives a chain
  of moves of framed links of period one.
* `Kirby.eqvGen_of_spatial_isFennRourkeMove`: a move of framed links of period one gives a chain
  of moves in the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Metric Knot.SphereTube

namespace Kirby

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Three-space. -/
private abbrev R3 := EuclideanSpace ℝ (Fin 3)

open Knot.IntFramedLink (ofPeriodOne)

/-- In the stereographic chart, a point of the sphere near enough to the circle `z₁ = 0` is off
the wall of the cylinder. -/
theorem stereoProj_notMem_twistWall {y : S3} (hy : y ≠ Knot.spherePole)
    (hw : 5 / 9 < ‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2) :
    Knot.stereoProj (y : EuclideanSpace ℝ (Fin 4)) ∉ Canon.twistWall := by
  intro ⟨h1, h2⟩
  rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hy, Knot.stereoInv_apply] at hw
  generalize Knot.stereoProj (y : EuclideanSpace ℝ (Fin 4)) = p at h1 h2 hw
  have hu : p 2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h2
  have hn : ‖p‖ ^ 2 = 1 + p 2 ^ 2 := by rw [norm_sq_coords]; linarith
  rw [Complex.sq_norm, Complex.normSq_apply, hn] at hw
  simp only [wCoord, Matrix.cons_val] at hw
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
    lt_div_iff₀ (mul_self_pos.2 (by positivity))] at hw
  nlinarith [sq_nonneg (p 2), hu]

/-- The stereographic projection of the great circle `z₂ = 0` is the horizontal circle. -/
theorem stereoProj_circle (s : ℝ) :
    Knot.stereoProj !₂[cos (2 * π * s), sin (2 * π * s), 0, 0] =
      Canon.HopfPair.horizontalCircle s := by
  simp [Knot.stereoProj, Canon.HopfPair.horizontalCircle]

/-- The horizontal circle is seen in the sphere as the great circle `z₂ = 0`. -/
theorem stereoInv_horizontalCircle (t : ℝ) :
    (Knot.stereoInv (Canon.HopfPair.horizontalCircle ((2 * π)⁻¹ * t)) :
        EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] := by
  rw [Knot.stereoInv_apply, norm_sq_coords, Canon.HopfPair.horizontalCircle,
    mul_inv_cancel_left₀ two_pi_pos.ne', show (!₂[cos t, sin t, (0 : ℝ)] : R3) 2 = 0 from rfl]
  norm_num [cos_sq_add_sin_sq]

variable {m n : ℕ}

/-- A link of period one that misses the wall and its cylinder twist give a link in the sphere
and its twist about the great circle. -/
theorem exists_isotopicB_twist_of_isCircleTwistVia {A B : Canon.SpatialFramedLink}
    {e : Option (Fin B.numComponents) ≃ Fin A.numComponents} {ε : ℤ}
    (h : A.IsCircleTwistVia B e ε) :
    ∃ k : Knot.Link (𝓡 3) R3 B.numComponents,
      (∀ i t, (k.toSphere i t : EuclideanSpace ℝ (Fin 4)) = fullTwist (-ε)
        (Knot.stereoInv (A.curve (e (some i)) ((2 * π)⁻¹ * t)))) ∧
      (Knot.Link.ofPeriodOne B.toLink (Equiv.refl _)).IsotopicB k :=
  exists_isotopicB_fullTwist_of_cylinder (-ε) _
    (fun i t => A.curve (e (some i)) ((2 * π)⁻¹ * t)) (fun i _ => (h.2.2 i _).1)
    fun i _ => (h.2.2 i _).2.1

/-- Surgery on an unknotted component in the sphere is, up to isotopy, surgery on the horizontal
unit circle of a framed link of period one. -/
theorem IsFennRourkeBlowDown.exists_isUnitCircleSurgery
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    (h : IsFennRourkeBlowDown L L') :
    ∃ (A B : Canon.SpatialFramedLink) (a : Fin m ≃ Fin A.numComponents)
      (b : Fin n ≃ Fin B.numComponents), A.IsUnitCircleSurgery B ∧
        L.IsotopicB (ofPeriodOne A a).toSphere ∧ L'.IsotopicB (ofPeriodOne B b).toSphere := by
  classical
  obtain ⟨k, ι, ψ, hrange, hε, hψ, hcirc, hL'⟩ := h
  have hι : ∀ i, ι i ≠ k := fun i => (hrange.le ⟨i, rfl⟩ :)
  obtain ⟨M', hMM', hM'k, hM'p, hM'w, hM'N⟩ :=
    exists_isotopicB_twistPosition (M := L.toLink.mapDiffeo ψ) (k := k) hcirc hι
      (N := L'.toLink) (a := -L.framing k) fun i t => (hL' i).1 t
  have hLM : L.toLink.IsotopicB M' :=
    (Knot.Link.isotopicB_mapDiffeo_sphere L.toLink ψ hψ).symm.trans hMM'
  obtain ⟨k', hk', hproj⟩ := M'.exists_toSphere_eq hM'p
  obtain ⟨A, a, ha⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne
    (⟨k', L.framing⟩ : Knot.IntFramedLink (𝓡 3) R3 m)
  obtain rfl : Knot.Link.ofPeriodOne A.toLink a = k' :=
    congrArg Knot.IntFramedLink.toLink ha
  have hfr : ∀ i, A.framingNumber (a i) = L.framing i :=
    fun i => congrFun (congrArg Knot.IntFramedLink.framing ha) i
  have hA : ∀ i s, A.curve (a i) s =
      Knot.stereoProj (M' i (2 * π * s) : EuclideanSpace ℝ (Fin 4)) := fun i s => by
    rw [← hproj, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ two_pi_pos.ne']
  obtain ⟨E, hE, hE'⟩ := exists_optionEquiv_of_range_eq hrange
  have hw : ∀ i t, A.curve ((E.trans a) (some i)) t ∉ Canon.twistWall := fun i t => by
    rw [Equiv.trans_apply, hE', hA]
    exact stereoProj_notMem_twistWall (hM'p _ _) (hM'w _ (hι i) _)
  have hK : Set.range (A.curve (a k)) = Canon.horizontalUnitCircle := by
    rw [show A.curve (a k) = Canon.HopfPair.horizontalCircle from funext fun s => by
      rw [hA, hM'k, stereoProj_circle]]
    exact Canon.SurgeryExamples.range_horizontalCircle
  obtain ⟨B, b, e, hvia, he, he'⟩ : ∃ (B : Canon.SpatialFramedLink)
      (b : Fin n ≃ Fin B.numComponents) (e : Option (Fin B.numComponents) ≃ Fin A.numComponents),
      A.IsCircleTwistVia B e (L.framing k) ∧ e none = a k ∧ ∀ i, e (some (b i)) = a (ι i) :=
    ⟨A.fullTwisted (-L.framing k) n (E.trans a) hw, Equiv.refl _, E.trans a,
      ⟨(congrArg (fun x => Set.range (A.curve (a x))) hE).trans hK,
        (congrArg (fun x => A.framingNumber (a x)) hE).trans (hfr k),
        fun i t => ⟨hw i t, rfl, rfl⟩⟩, congrArg a hE, fun i => congrArg a (hE' i)⟩
  obtain ⟨k'', hk'', hB⟩ := exists_isotopicB_twist_of_isCircleTwistVia hvia
  refine ⟨A, B, a, b, ⟨e, L.framing k, hε, hvia.1, hvia.2.1, hvia.2.2⟩,
    Knot.IntFramedLink.isotopicB_of_toLink ?_ hfr,
    Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => ?_⟩
  · show L.toLink.IsotopicB (Knot.Link.ofPeriodOne A.toLink a).toSphere
    rwa [hk']
  · refine (hM'N (k''.sublink b.toEmbedding).toSphere fun i t => ?_).trans
      (hB.sublink b.toEmbedding).symm.toSphere
    show (k''.toSphere (b i) t : EuclideanSpace ℝ (Fin 4)) = _
    rw [hk'', he', ← hk']
    rfl
  · have h1 := hvia.linkingMatrix_eq (b i) (b i)
    simp only [Canon.SpatialFramedLink.linkingMatrix, ↓reduceDIte, he, he',
      dif_neg (a.injective.ne (hι i).symm)] at h1
    show B.framingNumber (b i) = L'.framing i
    rw [(hL' i).2, h1, hfr, Knot.Link.sphereLinkingNumber_symm, hLM.sphereLinkingNumber_eq, ← hk',
      Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne A.toLink a (hι i).symm, sq]

/-- A Fenn–Rourke move in the sphere gives Fenn–Rourke equivalent framed links of period one. -/
theorem IsFennRourkeMove.isFennRourkeEquivalent_ofPeriodOne
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    {F G : Canon.SpatialFramedLink} (a : Fin m ≃ Fin F.numComponents)
    (b : Fin n ≃ Fin G.numComponents) (h : IsFennRourkeMove L L')
    (hF : L.IsotopicB (ofPeriodOne F a).toSphere) (hG : L'.IsotopicB (ofPeriodOne G b).toSphere) :
    F.IsFennRourkeEquivalent G := by
  refine .rel _ _ (.inr ?_)
  have key : ∀ {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
      {L' : Knot.IntFramedLink (𝓡 3) S3 n} {F G : Canon.SpatialFramedLink}
      (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents),
      IsFennRourkeBlowDown L L' → L.IsotopicB (ofPeriodOne F a).toSphere →
      L'.IsotopicB (ofPeriodOne G b).toSphere → F.IsUnknotSurgery G := by
    intro m n L L' F G a b h hF hG
    obtain ⟨A, B, a', b', hAB, hA, hB⟩ := h.exists_isUnitCircleSurgery
    exact ⟨A, B,
      (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a a').2 (hF.symm.trans hA),
      hAB,
      (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere b' b).2 (hB.symm.trans hG)⟩
  exact h.imp (key a b · hF hG) (key b a · hG hF)

/-- Surgery on an unknot of a framed link of period one is, in the sphere, surgery on an
unknotted component between isotopic framed links. -/
theorem exists_isFennRourkeBlowDown {F G : Canon.SpatialFramedLink} (h : F.IsUnknotSurgery G)
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    ∃ x y : Σ k, Knot.IntFramedLink (𝓡 3) R3 k, (ofPeriodOne F a).IsotopicB x.2 ∧
      y.2.IsotopicB (ofPeriodOne G b) ∧ IsFennRourkeBlowDown x.2.toSphere y.2.toSphere := by
  classical
  obtain ⟨A, B, hFA, ⟨e, ε, hε, hK, hf, hk⟩, hBG⟩ := h
  obtain ⟨r, g, hg, hother⟩ := Canon.SpatialFramedLink.exists_horizontal_reparam hK
  set A₀ := (A.reverseComponents r).reparameterised g (fun _ => 1) fun _ => one_pos
  have hiso := Canon.SpatialFramedLink.isIsotopicVia_reparameterised (A.reverseComponents r) g
    (fun _ => 1) fun _ => one_pos
  have hcurve : ∀ k t, A₀.curve (e (some k)) t = A.curve (e (some k)) t ∧
      A₀.framing (e (some k)) t = A.framing (e (some k)) t := fun k t => by
    obtain ⟨hr, hg'⟩ := hother _ (e.injective.ne (Option.some_ne_none k))
    refine ⟨?_, ?_⟩
    · show (if r (e (some k)) then A.curve (e (some k)) (-_) else A.curve (e (some k))
        ((g (e (some k))).toFun t)) = _
      simp [hr, hg', Canon.CircleReparam.id]
    · show (1 : ℝ) • (if r (e (some k)) then A.framing (e (some k)) (-_)
        else A.framing (e (some k)) ((g (e (some k))).toFun t)) = _
      simp [hr, hg', Canon.CircleReparam.id]
  let e₀ : Option (Fin B.numComponents) ≃ Fin A₀.numComponents := e
  have hAA : A.IsIsotopicUnoriented A₀ := ⟨r, _, hiso⟩
  have hvia : A₀.IsCircleTwistVia B e₀ ε := by
    refine ⟨?_, ?_, fun k t => ?_⟩
    · exact (congrArg Set.range (funext hg)).trans
        Canon.SurgeryExamples.range_horizontalCircle
    · obtain ⟨φ, q, H, K⟩ := hiso
      exact (Canon.SpatialFramedLink.framingNumber_eq_of_isotopy _ φ q H K (e none)).trans
        ((A.framingNumber_reverseComponents r _).trans hf)
    · show A₀.curve (e (some k)) t ∉ Canon.twistWall ∧
        B.curve k t = Canon.fullTwist (-ε) (A₀.curve (e (some k)) t) ∧
        B.framing k t = fderiv ℝ (Canon.fullTwist (-ε)) (A₀.curve (e (some k)) t)
          (A₀.framing (e (some k)) t)
      rw [(hcurve k t).1, (hcurve k t).2]
      exact hk k t
  obtain ⟨k'', hk'', hB⟩ := exists_isotopicB_twist_of_isCircleTwistVia hvia
  refine ⟨⟨A₀.numComponents, ofPeriodOne A₀ (Equiv.refl _)⟩,
    ⟨B.numComponents, ⟨k'', B.framingNumber⟩⟩,
    (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented hFA a (Equiv.refl _)).trans
      (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented hAA _ _), ?_, ?_⟩
  · refine (Knot.IntFramedLink.isotopicB_of_toLink (L := ⟨k'', B.framingNumber⟩)
      (L' := ofPeriodOne B (Equiv.refl _)) hB.symm fun _ => rfl).trans
      (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented hBG _ _)
  · refine ⟨e₀ none, ⟨fun i => e₀ (some i), fun i j hij => Option.some_injective _
      (e₀.injective hij)⟩, Diffeomorph.refl _ _ _, ?_, ?_, ?_, fun t => ?_, fun i => ⟨?_, ?_⟩⟩
    · refine Set.Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨i, rfl⟩
        exact e₀.injective.ne (Option.some_ne_none i)
      · obtain ⟨_ | i, rfl⟩ := e₀.surjective x
        · exact absurd rfl hx
        · exact ⟨i, rfl⟩
    · show A₀.framingNumber (e₀ none) = 1 ∨ A₀.framingNumber (e₀ none) = -1
      rwa [hvia.2.1]
    · exact fun x => Manifold.Orientation.preservesAt_id _ x
    · exact (congrArg (fun p => ((Knot.stereoInv p : S3) : EuclideanSpace ℝ (Fin 4))) (hg _)).trans
        (stereoInv_horizontalCircle t)
    · intro t
      show (k''.toSphere i t : EuclideanSpace ℝ (Fin 4)) = fullTwist (-A₀.framingNumber (e₀ none))
        (Knot.stereoInv (A₀.curve (e₀ (some i)) ((2 * π)⁻¹ * t)))
      rw [hk'', hvia.2.1]
    · have h1 := hvia.linkingMatrix_eq i i
      have hne : e₀ (some i) ≠ e₀ none := e₀.injective.ne (Option.some_ne_none i)
      simp only [Canon.SpatialFramedLink.linkingMatrix, dif_neg hne.symm, ↓reduceDIte] at h1
      show B.framingNumber i = A₀.framingNumber (e₀ (some i)) - A₀.framingNumber (e₀ none) *
        (Knot.Link.ofPeriodOne A₀.toLink (Equiv.refl _)).toSphere.sphereLinkingNumber
          (e₀ (some i)) (e₀ none) ^ 2
      rw [h1, hvia.2.1, Knot.Link.sphereLinkingNumber_symm,
        Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne A₀.toLink _ hne.symm, sq]
      rfl

/-- A Fenn–Rourke move of framed links of period one gives a chain of isotopies and Fenn–Rourke
moves of their images in the sphere. -/
theorem eqvGen_of_spatial_isFennRourkeMove {F G : Canon.SpatialFramedLink}
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents)
    (h : F.IsFennRourkeMove G) :
    Relation.EqvGen (fun x y : Σ k, Knot.IntFramedLink (𝓡 3) R3 k =>
      x.2.IsotopicB y.2 ∨ IsFennRourkeMove x.2.toSphere y.2.toSphere)
      ⟨m, ofPeriodOne F a⟩ ⟨n, ofPeriodOne G b⟩ := by
  rcases h with h | h
  · obtain ⟨x, y, hx, hy, hxy⟩ := exists_isFennRourkeBlowDown h a b
    exact .trans _ x _ (.rel _ _ (.inl hx)) (.trans _ y _ (.rel _ _ (.inr (.inl hxy)))
      (.rel _ _ (.inl hy)))
  · obtain ⟨x, y, hx, hy, hxy⟩ := exists_isFennRourkeBlowDown h b a
    exact .symm _ _ (.trans _ x _ (.rel _ _ (.inl hx)) (.trans _ y _ (.rel _ _ (.inr (.inl hxy)))
      (.rel _ _ (.inl hy))))

end Kirby
