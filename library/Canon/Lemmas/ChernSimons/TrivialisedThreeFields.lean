/-
Fields on trivialised bundles over surfaces and three-manifolds, for any Lie group.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.Gauge.TrivialisedProduct
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# Trivialised fields

For a Lie group `G` a smooth map `u` into `G` gives a field on the product bundle over a closed
surface, or over a three-manifold with a given boundary surface. Left multiplication by a smooth
map is an isomorphism between two of them, and two of them lie in a disjoint union.

## Main results

* `ChernSimons.TrivialisedFields.surface`, `ChernSimons.TrivialisedFields.three`: the fields.
* `ChernSimons.TrivialisedFields.threeGauge`: the isomorphisms given by left multiplication.
* `ChernSimons.TrivialisedFields.isUnion_threeSum`: disjoint unions.
* `ChernSimons.TrivialisedFields.exists_iso_torusCylinder`: over `[0, 1] × T²` the connection and
  the direction of an isomorphism both count.
* `ChernSimons.TrivialisedFields.exists_iso_torusCylinder_circle`: the case of `U(1)`.
-/

open Bundle MulOpposite Set Function
open Manifold (FlatTorus contMDiff_pi_apply isLocalDiffeomorph_circleExp_mul)
open scoped Manifold ContDiff Real

noncomputable section

namespace ChernSimons.TrivialisedFields

attribute [local instance] PrincipalBundle.rightMulAction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

section Criterion

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
/-- If `a` gives the product connection, its derivative vanishes where it is one. -/
theorem mfderiv_eq_zero_of_form_eq {a : M → G} (ha : ContMDiff IM I ∞ a)
    (h : form I IM a = form I IM fun _ : M => (1 : G)) {x : M} (hx : a x = 1) :
    mfderiv IM I a x = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  let s : M → (product G M).E := fun y => (y, (1 : G))
  have hs : ContMDiff IM (IM.prod I) ∞ s := contMDiff_id.prodMk contMDiff_const
  have key : ∀ {b : M → G}, ContMDiff IM I ∞ b → b x = 1 →
      mfderiv IM I b x v = form I IM b (s x) (mfderiv IM (IM.prod I) s x v) := by
    intro b hb hbx
    have e := mfderiv_comp_apply_of_eq
      (g := fun p : (product G M).E => (b x * 1)⁻¹ * (b p.1 * p.2)) (f := s) x
      ((contMDiff_const.mul (contMDiff_coord I IM hb)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)) rfl v
    rw [show ((fun p : (product G M).E => (b x * 1)⁻¹ * (b p.1 * p.2)) ∘ s) = b from
      funext fun y => by simp [s, hbx]] at e
    exact e
  rw [key ha hx, h, ← key contMDiff_const rfl, mfderiv_const]
  rfl

end Criterion

/-- The field of `u` on a closed oriented surface. -/
@[reducible] def surface (N : BordismB.ClosedOrientedManifold 2) {u : N.carrier → G}
    (hu : ContMDiff (𝓡 2) I ∞ u) : SurfaceField I G where
  surface := N
  EQ := EuclideanSpace ℝ (Fin 2) × E
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) H
  IQ := (𝓡 2).prod I
  bundle := product G N.carrier
  isSmooth := isSmooth_product I G (𝓡 2)
  connection := form I (𝓡 2) u
  isConnection := isConnection_form I (𝓡 2) hu

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  (o : Manifold.Orientation (𝓡∂ 3) X) (N : BordismB.ClosedOrientedManifold 2) {j : N.carrier → X}
  (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : N.orientation.IsBoundary j o)

/-- The field of `u` on a three-manifold with boundary surface `N`; its boundary field is that of
`u` restricted to `N`. -/
@[reducible] def three {u : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u) : ThreeManifoldField I G where
  carrier := X
  orientation := o
  EP := EuclideanSpace ℝ (Fin 3) × E
  HP := ModelProd (EuclideanHalfSpace 3) H
  IP := (𝓡∂ 3).prod I
  bundle := product G X
  isSmooth := isSmooth_product I G (𝓡∂ 3)
  connection := form I (𝓡∂ 3) u
  isConnection := isConnection_form I (𝓡∂ 3) hu
  boundary := surface I N (hu.comp hj)
  incl := j
  contMDiff_incl := hj
  isBoundary := hbd
  restriction := Prod.map j id
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 3) (𝓡 2) hu (hj.prodMap contMDiff_id)
    (fun _ _ => rfl) fun _ => rfl
  proj_restriction _ := rfl

/-- Left multiplication by `w` is an isomorphism from the field of `v = u * w` to that of `u` on a
surface. -/
@[reducible] def surfaceGauge (M : BordismB.ClosedOrientedManifold 2) {u v w : M.carrier → G}
    (hu : ContMDiff (𝓡 2) I ∞ u) (hv : ContMDiff (𝓡 2) I ∞ v) (hw : ContMDiff (𝓡 2) I ∞ w)
    (huv : ∀ x, u x * w x = v x) :
    SurfaceField.Iso (surface I M hv) (surface I M hu) where
  base := Diffeomorph.refl (𝓡 2) M.carrier ∞
  preserves := Manifold.Orientation.Preserves.id _
  map q := (q.1, w q.1 * q.2)
  mem_connectionMaps := mem_connectionMaps I (𝓡 2) (𝓡 2) hu
    (contMDiff_fst.prodMk ((hw.comp contMDiff_fst).mul contMDiff_snd))
    (fun g q => Prod.ext rfl (mul_assoc (w q.1) q.2 g).symm)
    fun q => (mul_assoc (u q.1) (w q.1) q.2).symm.trans (congrArg (· * q.2) (huv q.1))
  proj_map _ := rfl

/-- Left multiplication by `w` is an isomorphism from the field of `v = u * w` to that of `u` on a
three-manifold, restricting to the one by `w ∘ j` on the boundary. -/
@[reducible] def threeGauge {u v w : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u)
    (hv : ContMDiff (𝓡∂ 3) I ∞ v) (hw : ContMDiff (𝓡∂ 3) I ∞ w)
    (huv : ∀ x, u x * w x = v x) :
    ThreeManifoldField.Iso (three I o N hj hbd hv) (three I o N hj hbd hu) where
  base := Diffeomorph.refl (𝓡∂ 3) X ∞
  preserves := Manifold.Orientation.Preserves.id _
  map q := (q.1, w q.1 * q.2)
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 3) (𝓡∂ 3) hu
    (contMDiff_fst.prodMk ((hw.comp contMDiff_fst).mul contMDiff_snd))
    (fun g q => Prod.ext rfl (mul_assoc (w q.1) q.2 g).symm)
    fun q => (mul_assoc (u q.1) (w q.1) q.2).symm.trans (congrArg (· * q.2) (huv q.1))
  proj_map _ := rfl
  boundary := surfaceGauge I N (hu.comp hj) (hv.comp hj) (hw.comp hj) fun y => huv (j y)
  incl_boundary := rfl
  restriction_boundary := rfl

omit [FiniteDimensional ℝ E] in
/-- An isomorphism of two of the fields by left multiplication by `w` makes the connection of the
source that of `u * w`. -/
theorem form_eq_of_iso_map {u v w : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u)
    (hv : ContMDiff (𝓡∂ 3) I ∞ v) (hw : ContMDiff (𝓡∂ 3) I ∞ w)
    (k : ThreeManifoldField.Iso (three I o N hj hbd hv) (three I o N hj hbd hu))
    (hk : k.map = fun q => (q.1, w q.1 * q.2)) :
    form I (𝓡∂ 3) v = form I (𝓡∂ 3) (u * w) := by
  funext q
  have h1 := k.mem_connectionMaps.2.2 q
  have h2 := (threeGauge I o N hj hbd hu (hu.mul hw) hw fun _ => rfl).mem_connectionMaps.2.2 q
  rw [hk] at h1
  exact h1.symm.trans h2

omit [FiniteDimensional ℝ E] in
/-- The field of a map with non-zero derivative where it is one is not the product field. -/
theorem not_exists_iso_map_id {w : X → G} (hw : ContMDiff (𝓡∂ 3) I ∞ w) {x : X} (hx : w x = 1)
    (hd : mfderiv (𝓡∂ 3) I w x ≠ 0) :
    ¬ ∃ k : ThreeManifoldField.Iso (three I o N hj hbd hw)
      (three I o N hj hbd (contMDiff_const (c := (1 : G)))), k.map = id := by
  rintro ⟨k, hk⟩
  have h := form_eq_of_iso_map I o N hj hbd contMDiff_const hw (w := fun _ => 1) contMDiff_const k
    (hk.trans (funext fun q => Prod.ext rfl (one_mul q.2).symm))
  refine hd (mfderiv_eq_zero_of_form_eq I (𝓡∂ 3) hw (h.trans ?_) hx)
  congr 1
  funext y
  exact one_mul 1

omit [FiniteDimensional ℝ E] in
/-- The map of the isomorphism by `w` to the product field is no isomorphism back from it, when
`w * w` has a non-zero derivative where it is one. -/
theorem not_exists_iso_backwards {w : X → G} (hw : ContMDiff (𝓡∂ 3) I ∞ w) {x : X}
    (hx : w x * w x = 1) (hd : mfderiv (𝓡∂ 3) I (w * w) x ≠ 0) :
    ¬ ∃ k : ThreeManifoldField.Iso (three I o N hj hbd (contMDiff_const (c := (1 : G))))
      (three I o N hj hbd hw), k.map = fun q => (q.1, w q.1 * q.2) := by
  rintro ⟨k, hk⟩
  exact hd (mfderiv_eq_zero_of_form_eq I (𝓡∂ 3) (hw.mul hw)
    (form_eq_of_iso_map I o N hj hbd hw contMDiff_const hw k hk).symm hx)

section Sum

variable {X' : Type} [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
  [ChartedSpace (EuclideanHalfSpace 3) X'] [IsManifold (𝓡∂ 3) ∞ X']
  (o' : Manifold.Orientation (𝓡∂ 3) X') (N' : BordismB.ClosedOrientedManifold 2)
  {j' : N'.carrier → X'} (hj' : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j')
  (hbd' : N'.orientation.IsBoundary j' o')

/-- The field of `u` and `v` on a disjoint union of two three-manifolds. -/
@[reducible] def threeSum {u : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u) {v : X' → G}
    (hv : ContMDiff (𝓡∂ 3) I ∞ v) : ThreeManifoldField I G :=
  three I (o.sum o') (N.sum N') (j := Sum.map j j') (hj.sumMap hj')
    (Manifold.Orientation.IsBoundary.sumMap (m := 3) hbd hbd') (hu.sumElim hv)

/-- The inclusion of the first part. -/
@[reducible] def leftThree {u : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u) {v : X' → G}
    (hv : ContMDiff (𝓡∂ 3) I ∞ v) :
    ThreeManifoldField.Hom (three I o N hj hbd hu) (threeSum I o N hj hbd o' N' hj' hbd' hu hv)
    where
  base := Sum.inl
  contMDiff_base := ContMDiff.inl
  injective_base := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  map := Prod.map Sum.inl id
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 3) (𝓡∂ 3) (hu.sumElim hv)
    (ContMDiff.inl.prodMap contMDiff_id) (fun _ _ => rfl) fun _ => rfl
  proj_map _ := rfl
  boundary :=
    { base := Sum.inl
      contMDiff_base := ContMDiff.inl
      injective_base := Sum.inl_injective
      preserves := Manifold.Orientation.preserves_inl _ _
      map := Prod.map Sum.inl id
      mem_connectionMaps := mem_connectionMaps I (𝓡 2) (𝓡 2)
        ((hu.sumElim hv).comp (hj.sumMap hj')) (ContMDiff.inl.prodMap contMDiff_id)
        (fun _ _ => rfl) fun _ => rfl
      proj_map := fun _ => rfl }
  incl_boundary := rfl
  restriction_boundary := rfl

/-- The inclusion of the second part. -/
@[reducible] def rightThree {u : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u) {v : X' → G}
    (hv : ContMDiff (𝓡∂ 3) I ∞ v) :
    ThreeManifoldField.Hom (three I o' N' hj' hbd' hv)
      (threeSum I o N hj hbd o' N' hj' hbd' hu hv) where
  base := Sum.inr
  contMDiff_base := ContMDiff.inr
  injective_base := Sum.inr_injective
  preserves := Manifold.Orientation.preserves_inr _ _
  map := Prod.map Sum.inr id
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 3) (𝓡∂ 3) (hu.sumElim hv)
    (ContMDiff.inr.prodMap contMDiff_id) (fun _ _ => rfl) fun _ => rfl
  proj_map _ := rfl
  boundary :=
    { base := Sum.inr
      contMDiff_base := ContMDiff.inr
      injective_base := Sum.inr_injective
      preserves := Manifold.Orientation.preserves_inr _ _
      map := Prod.map Sum.inr id
      mem_connectionMaps := mem_connectionMaps I (𝓡 2) (𝓡 2)
        ((hu.sumElim hv).comp (hj.sumMap hj')) (ContMDiff.inr.prodMap contMDiff_id)
        (fun _ _ => rfl) fun _ => rfl
      proj_map := fun _ => rfl }
  incl_boundary := rfl
  restriction_boundary := rfl

omit [FiniteDimensional ℝ E] in
/-- The two inclusions make the disjoint union. -/
theorem isUnion_threeSum {u : X → G} (hu : ContMDiff (𝓡∂ 3) I ∞ u) {v : X' → G}
    (hv : ContMDiff (𝓡∂ 3) I ∞ v) :
    ThreeManifoldField.IsUnion (leftThree I o N hj hbd o' N' hj' hbd' hu hv)
      (rightThree I o N hj hbd o' N' hj' hbd' hu hv) :=
  ⟨isCompl_range_inl_range_inr, isCompl_range_inl_range_inr,
    ThreeManifoldField.bijective_map_of_isCompl isCompl_range_inl_range_inr⟩

end Sum

section TorusCylinder

/-- The flat torus. -/
abbrev flatTorusSurface : BordismB.ClosedOrientedManifold 2 :=
  ⟨FlatTorus 2, FlatTorus.orientation 2⟩

/-- The cylinder `[0, 1] × T²`, with the two copies of the torus as boundary. -/
abbrev slab : BordismB (BordismB.ClosedOrientedManifold.empty 2)
    (flatTorusSurface.sum flatTorusSurface.reverse) :=
  (BordismB.cylinder flatTorusSurface).bendIn

/-- The first angle of the torus, read on the cylinder. -/
def angle (p : slab.carrier) : Circle :=
  FlatTorus.toPiCircle (BordismB.cylinderDiffeomorph flatTorusSurface p).2 0

/-- The angle is smooth. -/
theorem contMDiff_angle : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ angle :=
  (contMDiff_pi_apply (M := fun _ : Fin 2 => Circle) (fun _ : Fin 2 => 𝓡 1) 0).comp
    (FlatTorus.contMDiff_toPiCircle.comp
      (contMDiff_snd.comp (BordismB.cylinderDiffeomorph flatTorusSurface).contMDiff))

/-- The field on the cylinder of a loop in `G`, read along the first angle. -/
abbrev loopField {φ : Circle → G} (hφ : ContMDiff (𝓡 1) I ∞ φ) : ThreeManifoldField I G :=
  three I slab.orientation (flatTorusSurface.sum flatTorusSurface.reverse) slab.contMDiff_outEnd
    slab.isBoundary_outEnd_of_empty (hφ.comp contMDiff_angle)

/-- The product field on the cylinder. -/
abbrev standardField : ThreeManifoldField I G :=
  three I slab.orientation (flatTorusSurface.sum flatTorusSurface.reverse) slab.contMDiff_outEnd
    slab.isBoundary_outEnd_of_empty (contMDiff_const (c := (1 : G)))

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- A loop with non-zero velocity at one gives a function on the cylinder with non-zero
derivative at a point of angle one. -/
theorem exists_mfderiv_angle_ne_zero {ψ : Circle → G} (hψ : ContMDiff (𝓡 1) I ∞ ψ)
    (hd : mfderiv (𝓡 1) I ψ 1 ≠ 0) :
    ∃ p : slab.carrier, angle p = 1 ∧ mfderiv (𝓡∂ 3) I (ψ ∘ angle) p ≠ 0 := by
  let x : ℝ → slab.carrier := fun s =>
    slab.outEnd (Sum.inl (FlatTorus.proj (s • EuclideanSpace.single 0 1)))
  let e : ℝ → Circle := fun s => Circle.exp (2 * π * s)
  have hx : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ x :=
    slab.contMDiff_outEnd.comp (ContMDiff.inl.comp ((FlatTorus.contMDiff_proj ∞).comp
      (contDiff_id.smul contDiff_const).contMDiff))
  have hex : angle ∘ x = e := by
    funext s
    show FlatTorus.toPiCircle (FlatTorus.proj (s • EuclideanSpace.single 0 1)) 0 = _
    rw [FlatTorus.toPiCircle_proj]
    simp [e]
  have h0 : angle (x 0) = 1 := by
    rw [show angle (x 0) = e 0 from congrFun hex 0]
    simp [e]
  have he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ e 0 :=
    isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne' 0
  refine ⟨x 0, h0, fun hz => hd (ContinuousLinearMap.ext fun v => ?_)⟩
  have e0 : e 0 = 1 := (congrFun hex 0).symm.trans h0
  obtain ⟨s, hs⟩ := (he.mfderivToContinuousLinearEquiv (by simp)).surjective v
  have e1 := mfderiv_comp_apply_of_eq (g := ψ ∘ angle) (f := x) (0 : ℝ)
    ((hψ.comp contMDiff_angle).mdifferentiableAt (by simp)) (hx.mdifferentiableAt (by simp)) rfl s
  rw [hz, Function.comp_assoc, hex] at e1
  have e2 := mfderiv_comp_apply_of_eq (g := ψ) (f := e) (0 : ℝ)
    (hψ.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)) e0 s
  rw [e1] at e2
  rw [← hs]
  exact e2.symm

omit [FiniteDimensional ℝ E] in
/-- On `[0, 1] × T²` a loop `φ` at one gives an isomorphism from its field to the product field
that moves the bundle; the identity is none, and the same map is none in the other direction. -/
theorem exists_iso_torusCylinder {φ : Circle → G} (hφ : ContMDiff (𝓡 1) I ∞ φ) (h1 : φ 1 = 1)
    (hd : mfderiv (𝓡 1) I φ 1 ≠ 0) (hd2 : mfderiv (𝓡 1) I (φ * φ) 1 ≠ 0) :
    ∃ h : ThreeManifoldField.Iso (loopField I hφ) (standardField I (G := G)),
      (∃ q, (h.map q).2 ≠ q.2) ∧
      (¬ ∃ k : ThreeManifoldField.Iso (loopField I hφ) (standardField I (G := G)), k.map = id) ∧
      ¬ ∃ k : ThreeManifoldField.Iso (standardField I (G := G)) (loopField I hφ),
        k.map = h.map := by
  obtain ⟨p, hp, hpd⟩ := exists_mfderiv_angle_ne_zero I hφ hd
  obtain ⟨p', hp', hpd'⟩ := exists_mfderiv_angle_ne_zero I (hφ.mul hφ) hd2
  have hw := hφ.comp contMDiff_angle
  refine ⟨threeGauge I slab.orientation (flatTorusSurface.sum flatTorusSurface.reverse) slab.contMDiff_outEnd
    slab.isBoundary_outEnd_of_empty (u := fun _ => (1 : G)) contMDiff_const hw hw
    (fun _ => one_mul _), ?_, not_exists_iso_map_id I slab.orientation (flatTorusSurface.sum flatTorusSurface.reverse)
      slab.contMDiff_outEnd slab.isBoundary_outEnd_of_empty hw (x := p)
      (by simp [hp, h1]) hpd,
    not_exists_iso_backwards I slab.orientation (flatTorusSurface.sum flatTorusSurface.reverse) slab.contMDiff_outEnd
      slab.isBoundary_outEnd_of_empty hw (x := p') (by simp [hp', h1]) hpd'⟩
  obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 1 := by
    by_contra h
    push Not at h
    exact hd (by rw [show φ = fun _ => 1 from funext h, mfderiv_const])
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  refine ⟨(slab.outEnd (Sum.inl (FlatTorus.proj ((t / (2 * π)) • EuclideanSpace.single 0 1))),
    (1 : G)), ?_⟩
  show φ (FlatTorus.toPiCircle (FlatTorus.proj ((t / (2 * π)) • EuclideanSpace.single 0 1)) 0) *
    1 ≠ 1
  rw [mul_one, FlatTorus.toPiCircle_proj]
  show φ (Circle.exp (2 * π * ((t / (2 * π)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) ≠ 1
  rwa [show 2 * π * ((t / (2 * π)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = t by
    simp [mul_div_cancel₀ t Real.two_pi_pos.ne'], ht]

/-- The gauge group `U(1)`, with the loop of the identity. -/
theorem exists_iso_torusCylinder_circle :
    ∃ h : ThreeManifoldField.Iso (loopField (𝓡 1) (φ := (id : Circle → Circle)) contMDiff_id)
        (standardField (𝓡 1) (G := Circle)),
      (∃ q, (h.map q).2 ≠ q.2) ∧
      (¬ ∃ k : ThreeManifoldField.Iso (loopField (𝓡 1) (φ := (id : Circle → Circle)) contMDiff_id)
        (standardField (𝓡 1) (G := Circle)), k.map = id) ∧
      ¬ ∃ k : ThreeManifoldField.Iso (standardField (𝓡 1) (G := Circle))
        (loopField (𝓡 1) (φ := (id : Circle → Circle)) contMDiff_id), k.map = h.map := by
  have key : ∀ {ψ : Circle → Circle}, ContMDiff (𝓡 1) (𝓡 1) ∞ ψ → ∀ c : ℝ, c ≠ 0 →
      ψ ∘ Circle.exp = (fun t => Circle.exp (c * t)) → mfderiv (𝓡 1) (𝓡 1) ψ 1 ≠ 0 := by
    intro ψ hψ c hc hcomp h
    have he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp (c * t)) 0 :=
      isLocalDiffeomorph_circleExp_mul (n := ∞) hc 0
    have e := fun v => mfderiv_comp_apply_of_eq (g := ψ) (f := Circle.exp) (0 : ℝ)
      (hψ.mdifferentiableAt (by simp)) (contMDiff_circleExp.mdifferentiableAt
        (WithTop.top_ne_zero (α := ℕ∞))) Circle.exp_zero v
    rw [hcomp, h] at e
    obtain ⟨v, hv⟩ := (he.mfderivToContinuousLinearEquiv (by simp)).surjective
      (EuclideanSpace.single 0 1)
    have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 := hv.symm.trans (e v)
    simp at h2
  refine exists_iso_torusCylinder (𝓡 1) contMDiff_id rfl
    (key contMDiff_id 1 one_ne_zero (funext fun t => by simp))
    (key (contMDiff_id.mul contMDiff_id) 2 two_ne_zero (funext fun t => ?_))
  show Circle.exp t * Circle.exp t = Circle.exp (2 * t)
  rw [← Circle.exp_add, two_mul]

end TorusCylinder

end ChernSimons.TrivialisedFields

end
