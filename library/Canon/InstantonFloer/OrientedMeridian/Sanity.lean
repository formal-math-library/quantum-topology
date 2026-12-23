/-
Tests of the orientation of the meridian circle.
-/
import Canon.InstantonFloer.OrientedMeridian
import Canon.Knot.LinkingNumber
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.InstantonFloer.OrientedMeridian
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StereographicOrientation

/-!
# Tests of the orientation of the meridian circle

* In every oriented 3-manifold: the components of `K` and the arc are those of the disk; the
  circle `L` is the boundary circle of the disk in one of its two directions, the one for which
  the disk crosses `K` positively; the result is the same for the disk and its mirror image;
  reversing the orientation of the manifold reverses `L`; the construction commutes with
  embeddings that preserve orientation.
* The unknot of `ℝ³` with its flat meridian disk: for the standard orientation the oriented link
  is the Hopf link with its second circle reversed, and the Gauss linking number of `L` with `K`
  is `1`; without regard to orientation it would be `-1`.
* The Hopf link in a ball of `ℝ³`: the standard disk is crossed positively already.
* The unknot of the 3-sphere: the linking number of `L` with `K` is `1`.
* The examples exist: the flat disk is a meridian disk of the unknot, in `ℝ³` and, through the
  stereographic chart, in the 3-sphere, with the values above.
-/

namespace SingularInstanton

namespace OrientedMeridianSanity

open scoped Manifold ContDiff

noncomputable section

/-! ### In every oriented 3-manifold -/

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {n : ℕ} {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (K i t)}

/-- Every component of `K` keeps its parametrization, hence its orientation, in the oriented
link `K ⊔ L`. -/
theorem orientedArcLink_link_castSucc (o : Manifold.Orientation (𝓡 3) M)
    (D : MeridianDisk K i t v) (j : Fin n) (s : ℝ) :
    (D.orientedArcLink o).link j.castSucc s = K j s := by
  by_cases h : D.IsPositive o
  · rw [MeridianDisk.orientedArcLink_of_isPositive h, MeridianDisk.arcLink_link_castSucc]
  · rw [MeridianDisk.orientedArcLink_of_not_isPositive h, MeridianDisk.arcLink_link_castSucc]

/-- The arc of the oriented link `K ⊔ L` is the radius of the disk: it starts at the basepoint
and ends on `L`. -/
theorem orientedArcLink_arc (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v)
    (s : ℝ) : (D.orientedArcLink o).arc s = D (s : ℂ) := by
  by_cases h : D.IsPositive o
  · rw [MeridianDisk.orientedArcLink_of_isPositive h, MeridianDisk.arcLink_arc]
  · rw [MeridianDisk.orientedArcLink_of_not_isPositive h, MeridianDisk.arcLink_arc,
      MeridianDisk.conj_apply, Complex.conj_ofReal]

/-- When the disk crosses the link positively, the circle `L` is run through as the
parametrization of the disk runs through its boundary: `θ ↦ D (e^{iθ})`. -/
theorem orientedArcLink_link_last_of_isPositive {o : Manifold.Orientation (𝓡 3) M}
    {D : MeridianDisk K i t v} (h : D.IsPositive o) (θ : ℝ) :
    (D.orientedArcLink o).link (Fin.last n) θ = D (Complex.exp (θ * Complex.I)) := by
  rw [MeridianDisk.orientedArcLink_of_isPositive h, MeridianDisk.arcLink_link_last,
    MeridianDisk.circle_apply]

/-- When the disk does not cross the link positively, the circle `L` is run through in the
opposite direction: `θ ↦ D (e^{-iθ})`. -/
theorem orientedArcLink_link_last_of_not_isPositive {o : Manifold.Orientation (𝓡 3) M}
    {D : MeridianDisk K i t v} (h : ¬ D.IsPositive o) (θ : ℝ) :
    (D.orientedArcLink o).link (Fin.last n) θ =
      D (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
  rw [MeridianDisk.orientedArcLink_of_not_isPositive h, MeridianDisk.arcLink_link_last,
    MeridianDisk.conj_circle_apply, MeridianDisk.circle_apply]

/-- Exactly one of a meridian disk and its mirror image crosses the link positively: of the two
directions of the circle `L`, exactly one is distinguished by the orientation. -/
theorem isPositive_conj_iff (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.conj.IsPositive o ↔ ¬ D.IsPositive o :=
  MeridianDisk.isPositive_conj_iff o D

/-- The oriented link `K ⊔ L` is the link of a disk that crosses `K` positively: of the disk
itself or of its mirror image. -/
theorem exists_isPositive_arcLink_eq (o : Manifold.Orientation (𝓡 3) M)
    (D : MeridianDisk K i t v) :
    ∃ D' : MeridianDisk K i t v, D'.IsPositive o ∧ D'.arcLink = D.orientedArcLink o ∧
      (D' = D ∨ D' = D.conj) := by
  by_cases h : D.IsPositive o
  · exact ⟨D, h, (MeridianDisk.orientedArcLink_of_isPositive h).symm, Or.inl rfl⟩
  · exact ⟨D.conj, (MeridianDisk.isPositive_conj_iff o D).2 h,
      (MeridianDisk.orientedArcLink_of_not_isPositive h).symm, Or.inr rfl⟩

/-- The link of a disk that crosses `K` positively is its own oriented link: for such a disk
nothing is changed. -/
theorem orientedArcLink_of_isPositive {o : Manifold.Orientation (𝓡 3) M}
    {D : MeridianDisk K i t v} (h : D.IsPositive o) : D.orientedArcLink o = D.arcLink :=
  MeridianDisk.orientedArcLink_of_isPositive h

/-- The oriented link `K ⊔ L` does not depend on the direction in which the given parametrization
of the disk runs through its boundary: the disk and its mirror image give the same result. -/
theorem orientedArcLink_conj (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.conj.orientedArcLink o = D.orientedArcLink o :=
  MeridianDisk.orientedArcLink_conj o D

/-- Reversing the orientation of the 3-manifold reverses the circle `L`. -/
theorem orientedArcLink_neg_link_last (o : Manifold.Orientation (𝓡 3) M)
    (D : MeridianDisk K i t v) (θ : ℝ) :
    (D.orientedArcLink (-o)).link (Fin.last n) θ =
      (D.orientedArcLink o).link (Fin.last n) (-θ) := by
  by_cases h : D.IsPositive o
  · rw [(MeridianDisk.orientedArcLink_neg o D).2.1 h,
      MeridianDisk.orientedArcLink_of_isPositive h, MeridianDisk.arcLink_link_last,
      MeridianDisk.arcLink_link_last, MeridianDisk.conj_circle_apply]
  · rw [(MeridianDisk.orientedArcLink_neg o D).2.2 h,
      MeridianDisk.orientedArcLink_of_not_isPositive h, MeridianDisk.arcLink_link_last,
      MeridianDisk.arcLink_link_last, MeridianDisk.conj_circle_apply, neg_neg]

/-- The two orientations of the 3-manifold give different oriented links `K ⊔ L`: a quarter of
the way round, the circle `L` is at the point `D i` for one and at `D (-i)` for the other. -/
theorem orientedArcLink_ne_neg (o : Manifold.Orientation (𝓡 3) M) (D : MeridianDisk K i t v) :
    D.orientedArcLink o ≠ D.orientedArcLink (-o) := by
  intro e
  have h1 := congrArg (fun A : ArcLink M (n + 1) => A.link (Fin.last n) (Real.pi / 2)) e
  have h2 : (D.orientedArcLink (-o)).link (Fin.last n) (Real.pi / 2) =
      (D.orientedArcLink o).link (Fin.last n) (-(Real.pi / 2)) :=
    orientedArcLink_neg_link_last o D _
  have h3 : (D.orientedArcLink o).link (Fin.last n) (Real.pi / 2) =
      (D.orientedArcLink o).link (Fin.last n) (-(Real.pi / 2)) := h1.trans h2
  obtain ⟨-, k, hk⟩ := (D.orientedArcLink o).link.injective h3
  have hpi := Real.pi_pos
  have hk' : (k : ℝ) * 2 = 1 := by
    have : Real.pi * ((k : ℝ) * 2) = Real.pi * 1 := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
  omega

/-- The oriented link `K ⊔ L` commutes with embeddings of oriented 3-manifolds that preserve
orientation at the basepoint. -/
theorem orientedArcLink_map {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    [IsManifold (𝓡 3) 1 M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    (D : MeridianDisk K i t v) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (ho : o.PreservesAt o' f (K i t)) :
    (D.map f hf hinj hd).orientedArcLink o' = (D.orientedArcLink o).map f hf hinj hd :=
  MeridianDisk.orientedArcLink_map D f hf hinj hd ho

end General

/-! ### The Hopf link in a ball -/

/-- In a ball of `ℝ³` parametrized by the identity, the standard meridian disk of the circle `U`
is crossed positively, so the oriented construction changes nothing: the link `K ⊔ U ⊔ L` already
carries the direction of `L` with linking number `1`. -/
theorem orientedArcLink_hopfBall {n : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (B : HopfBall K) (hB : ∀ p, B p = p) :
    B.meridianDisk.orientedArcLink (Manifold.Orientation.euclidean 3) = B.arcLink := by
  refine MeridianDisk.orientedArcLink_of_isPositive ?_
  have h1 : fderiv ℝ B.meridianDisk 0 = ballDiskLinear := by
    have e : (B.meridianDisk : ℂ → EuclideanSpace ℝ (Fin 3)) = ballDisk :=
      funext fun w => hB (ballDisk w)
    rw [e, (hasFDerivAt_ballDisk 0).fderiv]
  have h2 : deriv (B.link (Fin.last n)) 0 =
      (!₂[-Real.sin 0 / 4, Real.cos 0 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
    have e : B.link (Fin.last n) = ballCircle := by
      funext θ
      rw [HopfBall.link_last, HopfBall.unknot_apply, hB]
    rw [e, (hasDerivAt_ballCircle 0).deriv]
  rw [MeridianDisk.isPositive_euclidean_iff, MeridianDisk.frame_eq_fderiv, h1, h2,
    det_basisFun_three]
  simp [ballDiskLinear_apply]
  norm_num

/-! ### The unknot of `ℝ³` with its flat meridian disk -/

/-- A meridian disk of the unknot with the points of the flat disk is the flat disk. -/
theorem eq_unknotDisk (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) : D = unknotDisk :=
  MeridianDisk.ext hD

/-- The flat meridian disk `w ↦ (1 + Re w, 0, Im w)` of the unknot `t ↦ (cos t, sin t, 0)` does
not cross the unknot positively for the standard orientation of `ℝ³`: its frame is
`(1, 0, 0), (0, 0, 1), (0, 1, 0)`.  Its mirror image does. -/
theorem not_isPositive_unknot (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) :
    ¬ D.IsPositive (Manifold.Orientation.euclidean 3) ∧
      D.conj.IsPositive (Manifold.Orientation.euclidean 3) := by
  rw [eq_unknotDisk D hD]
  exact ⟨not_isPositive_unknotDisk,
    (MeridianDisk.isPositive_conj_iff _ _).2 not_isPositive_unknotDisk⟩

/-- For the standard orientation of `ℝ³`, the oriented link `K ⊔ L` of the unknot with its flat
meridian disk is the Hopf link with its second circle reversed. -/
theorem orientedArcLink_unknot_link (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) :
    (D.orientedArcLink (Manifold.Orientation.euclidean 3)).link =
      Knot.hopfLink.reorient ![false, true] := by
  rw [eq_unknotDisk D hD]
  exact unknotDisk_orientedArcLink_link

/-- For the standard orientation of `ℝ³`, the meridian circle `L` of the unknot is
`θ ↦ (1 + cos θ, 0, -sin θ)`: it crosses the disc of the unknot upwards. -/
theorem orientedArcLink_unknot_link_last (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) (θ : ℝ) :
    (D.orientedArcLink (Manifold.Orientation.euclidean 3)).link 1 θ =
      !₂[1 + Real.cos θ, 0, -Real.sin θ] := by
  rw [orientedArcLink_unknot_link D hD]
  show Knot.hopfCurve 1 (-θ) = _
  ext k
  fin_cases k <;> simp [Knot.hopfCurve]

/-- The linking number of the meridian circle `L` with the unknot is `1`: the Gauss linking
number of the two components of the oriented link `K ⊔ L`, for the standard orientation of
`ℝ³`. -/
theorem orientedArcLink_unknot_linkingNumber (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) :
    (D.orientedArcLink (Manifold.Orientation.euclidean 3)).link.linkingNumber 1 0 = 1 := by
  rw [orientedArcLink_unknot_link D hD, Knot.Link.linkingNumber_symm]
  exact linkingNumber_reorient_hopfLink_last

/-- The arc of the oriented link `K ⊔ L` of the unknot is the segment from `(1, 0, 0)` on the
unknot to `(2, 0, 0)` on `L`. -/
theorem orientedArcLink_unknot_arc (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) (s : ℝ) :
    (D.orientedArcLink (Manifold.Orientation.euclidean 3)).arc s = !₂[1 + s, 0, 0] := by
  rw [orientedArcLink_arc, hD]
  simp

/-- For the reversed orientation of `ℝ³`, the oriented link `K ⊔ L` of the unknot with its flat
meridian disk is the Hopf link, whose Gauss linking number, taken for the standard orientation,
is `-1`: this is the linking number `1` for the reversed orientation. -/
theorem orientedArcLink_neg_unknot_link (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) :
    (D.orientedArcLink (-Manifold.Orientation.euclidean 3)).link = Knot.hopfLink ∧
      (D.orientedArcLink (-Manifold.Orientation.euclidean 3)).link.linkingNumber 1 0 = -1 := by
  rw [eq_unknotDisk D hD,
    (MeridianDisk.orientedArcLink_neg _ unknotDisk).2.2 not_isPositive_unknotDisk,
    unknotDisk_arcLink_link]
  exact ⟨rfl, Knot.Link.linkingNumber_hopfLink (by decide)⟩

/-- The link `K ⊔ L` of the flat meridian disk of the unknot, formed without regard to the
orientation of `ℝ³`, is not the oriented link: the linking number of its circle `L` with the
unknot is `-1`. -/
theorem arcLink_unknot_ne_orientedArcLink (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) :
    D.arcLink.link.linkingNumber 1 0 = -1 ∧
      D.arcLink ≠ D.orientedArcLink (Manifold.Orientation.euclidean 3) := by
  have h1 : D.arcLink.link.linkingNumber 1 0 = -1 := by
    rw [eq_unknotDisk D hD, unknotDisk_arcLink_link]
    exact Knot.Link.linkingNumber_hopfLink (by decide)
  refine ⟨h1, fun e => ?_⟩
  have h2 := orientedArcLink_unknot_linkingNumber D hD
  rw [← e, h1] at h2
  norm_num at h2

/-! ### The unknot of the 3-sphere -/

/-- The unknot of the 3-sphere with the image of the flat meridian disk, for the standard
orientation of the 3-sphere: the oriented link `K ⊔ L` is the image of the Hopf link with its
second circle reversed, and the linking number of `L` with the unknot is `1`. -/
theorem orientedArcLink_sphere (D : MeridianDisk Knot.unknot 0 0 unknotNormal)
    (hD : ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) :
    ((D.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
        Knot.mfderiv_stereoInv_injective).orientedArcLink (Manifold.sphereOrientation 3)).link =
        (Knot.hopfLink.reorient ![false, true]).toSphere ∧
      ((D.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
        Knot.mfderiv_stereoInv_injective).orientedArcLink
          (Manifold.sphereOrientation 3)).link.sphereLinkingNumber 1 0 = 1 := by
  have h1 : ((D.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective).orientedArcLink (Manifold.sphereOrientation 3)).link =
      (Knot.hopfLink.reorient ![false, true]).toSphere := by
    rw [MeridianDisk.orientedArcLink_map D Knot.stereoInv Knot.contMDiff_stereoInv
      Knot.stereoInv_injective Knot.mfderiv_stereoInv_injective (Knot.preserves_stereoInv _)]
    exact congrArg Knot.Link.toSphere (orientedArcLink_unknot_link D hD)
  refine ⟨h1, ?_⟩
  rw [h1, Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_symm]
  exact linkingNumber_reorient_hopfLink_last

/-! ### The examples exist -/

/-- Example. The flat disk `w ↦ (1 + Re w, 0, Im w)` is a meridian disk of the unknot
`t ↦ (cos t, sin t, 0)` of `ℝ³` at its point `(1, 0, 0)`, with the normal vector `(1, 0, 0)`. -/
theorem exists_unknotDisk :
    ∃ D : MeridianDisk Knot.unknot 0 0 unknotNormal, ∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im] :=
  ⟨unknotDisk, unknotDisk_apply⟩

/-- Example. The unknot of `ℝ³` has the flat disk as a meridian disk, and for the standard
orientation of `ℝ³` its oriented link `K ⊔ L` is the Hopf link with its second circle reversed:
the circle `L` is `θ ↦ (1 + cos θ, 0, -sin θ)`, and its Gauss linking number with the unknot
is `1`. -/
theorem exists_orientedArcLink_unknot :
    ∃ D : MeridianDisk Knot.unknot 0 0 unknotNormal,
      (∀ w : ℂ, D w = !₂[1 + w.re, 0, w.im]) ∧
      (D.orientedArcLink (Manifold.Orientation.euclidean 3)).link =
        Knot.hopfLink.reorient ![false, true] ∧
      (∀ θ : ℝ, (D.orientedArcLink (Manifold.Orientation.euclidean 3)).link 1 θ =
        !₂[1 + Real.cos θ, 0, -Real.sin θ]) ∧
      (D.orientedArcLink (Manifold.Orientation.euclidean 3)).link.linkingNumber 1 0 = 1 :=
  ⟨unknotDisk, unknotDisk_apply, orientedArcLink_unknot_link _ unknotDisk_apply,
    orientedArcLink_unknot_link_last _ unknotDisk_apply,
    orientedArcLink_unknot_linkingNumber _ unknotDisk_apply⟩

/-- Example. The unknot of the 3-sphere has a meridian disk, the image of the flat disk, and for
the standard orientation of the 3-sphere its oriented link `K ⊔ L` is the image of the Hopf link
with its second circle reversed; the linking number of `L` with the unknot is `1`. -/
theorem exists_orientedArcLink_sphere :
    ∃ (v : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0))
      (D : MeridianDisk Knot.unknot.toSphere 0 0 v),
      (D.orientedArcLink (Manifold.sphereOrientation 3)).link =
        (Knot.hopfLink.reorient ![false, true]).toSphere ∧
      (D.orientedArcLink (Manifold.sphereOrientation 3)).link.sphereLinkingNumber 1 0 = 1 :=
  ⟨_, unknotDisk.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective, orientedArcLink_sphere unknotDisk unknotDisk_apply⟩

end

end OrientedMeridianSanity

end SingularInstanton
