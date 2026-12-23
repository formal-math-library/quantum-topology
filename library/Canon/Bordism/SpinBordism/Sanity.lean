/-
Tests for spin surfaces and spin bordisms.
-/
import Canon.Bordism.SpinBordism
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds
import Canon.Lemmas.Manifold.FlatTorusSpin
import Canon.Lemmas.Manifold.FrameSignFlip
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Lemmas.SpinTQFT.Rigid.CanonicalMaps
import Canon.Lemmas.SpinTQFT.Rigid.MappingCylinderComp
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.SpinTQFT.Rigid.SliceFrames
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.Lemmas.Bordism.ExtendedGluingAssociative
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Surface.SpinStructure.Sanity
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Manifold.RigidSpinStructure.Sanity

/-!
# Tests for spin surfaces and spin bordisms

* Examples: a torus with a spin structure, two isomorphic but different ones and two that are
  not isomorphic; every closed connected spin 3-manifold, such as the 3-sphere, is a spin bordism
  from the empty spin surface to itself that is this spin manifold; the product cylinder over
  every spin surface.
* Along one diffeomorphism a closed spin bordism is one spin manifold only; the empty bordism
  is no connected spin manifold.
* End frames: both ends count; at an end there is at most one frame made of a given one, and
  with the unit vector of the other direction there is none, so the restriction to an end
  determines the spin structure of the end.
* Disjoint unions: exactly one structure is the union of two given ones; the first and the
  second part are both seen.
* Product structures restrict to the surface at both ends and are unique up to an isomorphism
  relative to the ends; the product cylinder is a mapping cylinder of the identity, and there is
  a mapping cylinder of a diffeomorphism exactly when it carries the one spin structure to one
  isomorphic to the other; they compose as the diffeomorphisms do.
* With data there is a mapping cylinder exactly when the diffeomorphism pulls the spin structure
  back on the nose: the exchange of two copies of one spin surface has one, that of two different
  spin structures on one surface none, and an isomorphism of marks does not suffice.
* The torus carries exactly four spin surfaces up to isomorphism; a spin surface may be
  disconnected; the empty one is a unit for the disjoint union, with spin structure and Lagrangian
  subspace carried over, and up to diffeomorphism the only one; sums do not see the Lagrangian
  subspaces, which every surface has.
* Weights: a product cylinder glued on changes no weight; over a spin torus a gluing has the
  weight one from the correction alone; three composable bordisms get one
  weight in both bracketings.
* Gluing: any two composable spin bordisms have a gluing, in which the glued structure is unique
  up to an isomorphism relative to the three ends.
* Walker's data: over a spin bordism lies exactly one of every weight, two Lagrangian subspaces
  of one spin surface are joined by cylinders, gluings lift with exactly one weight and the
  notions with the data go to those without.
-/

noncomputable section

namespace BordismB.SpinBordismSanity

open scoped Manifold ContDiff
open Module AlgebraicTopology

universe u

open Manifold Manifold.OrientedFrameBundle

/-! ### Examples -/

/-- The flat torus carries a spin structure: a spin surface with points. -/
theorem exists_spinTorus : ∃ S : SpinSurface,
    S.surface = flatTorus ∧ Nonempty S.surface.carrier := by
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  exact ⟨⟨flatTorus, σ⟩, rfl, ⟨(0 : FlatTorus 2)⟩⟩

/-- The marks matter: one torus has two different spin surfaces. -/
theorem exists_ne_rigidSpinStructure :
    ∃ σ σ' : RigidSpinStructure (FlatTorus.orientation 2), σ ≠ σ' := by
  classical
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  obtain ⟨p, -⟩ := OrientedFrameBundle.exists_proj_eq (FlatTorus.orientation 2)
    (by simp) (0 : FlatTorus 2)
  let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, by simp⟩
  let j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by simp⟩
  have hij : i ≠ j := by simp [i, j]
  let w : Circle := Circle.exp Real.pi
  let l : C(Circle, OrientedFrameBundle (FlatTorus.orientation 2)) := rotationLoop p i j hij
  have hne : l 1 ≠ l w := fun h => by
    have h1 := congrArg (fun A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) =>
      A.1 i i) (frameOfMatrix_injective p ((frameOfMatrix_rotationLoop p i j hij 1).trans
        (h.trans (frameOfMatrix_rotationLoop p i j hij w).symm)))
    simp [Matrix.rotationLoop, Matrix.planeRotation_apply, w, hij.symm] at h1
    norm_num at h1
  obtain ⟨q, -, hq⟩ := RigidSpinStructure.exists_isomorphic_ne σ hne
    ((PathConnectedSpace.somePath (1 : Circle) w).map l.continuous)
  exact ⟨σ, q, fun h => hq ((RigidSpinStructure.isPullback_id_univ_iff q σ).2 h.symm)⟩

/-- The marks may differ only up to isomorphism: two structures on the torus that are isomorphic
and different. -/
theorem exists_isomorphic_ne_flatTorus :
    ∃ σ σ' : RigidSpinStructure (FlatTorus.orientation 2),
      σ'.IsPullback id σ ∅ ∧ σ ≠ σ' := by
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  obtain ⟨p₁, h₁⟩ := OrientedFrameBundle.exists_proj_eq (FlatTorus.orientation 2)
    (by simp) (0 : FlatTorus 2)
  obtain ⟨p₂, h₂⟩ := OrientedFrameBundle.exists_proj_eq (FlatTorus.orientation 2)
    (by simp) (fun _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : FlatTorus 2)
  have hne : p₁ ≠ p₂ := fun h => by
    have h0 := congrFun ((h₁.symm.trans (congrArg (fun p => p.1.1) h)).trans h₂) 0
    have := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0.symm
    obtain ⟨n, hn⟩ := this
    have h2 : (2 * n : ℝ) = 1 := by simp at hn; linarith
    have : 2 * n = 1 := by exact_mod_cast h2
    omega
  have : ConnectedSpace (FlatTorus 2) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨q, hq, hq'⟩ := RigidSpinStructure.exists_isomorphic_ne σ hne
    (OrientedFrameBundle.joined p₁ p₂).somePath
  exact ⟨σ, q, hq, fun h => hq' ((RigidSpinStructure.isPullback_id_univ_iff q σ).2 h.symm)⟩

/-- A constant positive frame at every point of the torus. -/
def constantFrame : C(FlatTorus 2, OrientedFrameBundle (FlatTorus.orientation 2)) where
  toFun q := ⟨(q, fun i => ⟨q, FlatTorus.frameBasis i⟩),
    FlatTorus.frameBasis, Basis.orientation_reindex _ _, fun _ => rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun i =>
    FlatTorus.continuous_totalSpaceMk_of_const (fun _ => FlatTorus.frameBasis i)
      (FlatTorus.frameBasis i) fun _ => rfl)) _

/-- **The torus has two spin structures that are not isomorphic**: the translation invariant
framing and one that turns once along the first circle differ on a loop. -/
theorem exists_not_isomorphic_flatTorus :
    ∃ σ σ' : RigidSpinStructure (FlatTorus.orientation 2), ¬ σ.IsPullback id σ' ∅ := by
  obtain ⟨τ, hτr, hτl⟩ := Matrix.exists_transport_detPos (n := 3) rfl
  let c : C(FlatTorus 2, Circle) :=
    ⟨fun x => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x 0),
      (Homeomorph.continuous _).comp (continuous_apply 0)⟩
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let R : C(OrientedFrameBundle (FlatTorus.orientation 2), ↥(Matrix.DetPos (Fin 3))) :=
    ((Matrix.rotationLoop (1 : Fin 3) 2 h12).comp c).comp OrientedFrameBundle.proj
  let q : RigidSpinStructure (FlatTorus.orientation 2) :=
    .ofTransport (τ.comap FlatTorus.frameMatrix) fun p i j h =>
      (τ.toFun_congr _ _ fun _ => FlatTorus.frameMatrix_rotationLoop p i j h _).trans
        (hτr (FlatTorus.frameMatrix p) (FlatTorus.blockIndex i).succ (FlatTorus.blockIndex j).succ
          fun e => h (FlatTorus.blockIndex.injective (Fin.succ_injective _ e)))
  let q' : RigidSpinStructure (FlatTorus.orientation 2) :=
    .ofTransport (τ.comap (R * FlatTorus.frameMatrix)) fun p i j h =>
      (τ.toFun_congr _ _ fun t => by
        show R _ * FlatTorus.frameMatrix (OrientedFrameBundle.rotationLoop p i j h _) = _
        rw [FlatTorus.frameMatrix_rotationLoop, ← mul_assoc]
        rfl).trans
        (hτr (R p * FlatTorus.frameMatrix p) (FlatTorus.blockIndex i).succ
          (FlatTorus.blockIndex j).succ
          fun e => h (FlatTorus.blockIndex.injective (Fin.succ_injective _ e)))
  let l : C(Circle, OrientedFrameBundle (FlatTorus.orientation 2)) := constantFrame.comp
    ⟨fun z => Function.update (0 : FlatTorus 2) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z),
      continuous_const.update 0 (Homeomorph.continuous _)⟩
  let A := FlatTorus.frameMatrix (constantFrame 0)
  have hA : ∀ z, FlatTorus.frameMatrix (l z) = A := fun _ => Subtype.ext rfl
  have hR : ∀ z, R (l z) = Matrix.rotationLoop (1 : Fin 3) 2 h12 z := fun z => by
    show Matrix.rotationLoop (1 : Fin 3) 2 h12
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
        (Function.update (0 : FlatTorus 2) 0
          ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) 0)) = _
    exact congrArg _ ((congrArg _ (Function.update_self (β := fun _ : Fin 2 => AddCircle (1 : ℝ))
      _ _ _)).trans (Homeomorph.apply_symm_apply _ _))
  have e₁ : q.toFun (FundamentalGroup.circleLoop l) = 1 :=
    (τ.toFun_congr _ (Path.refl A) fun t => hA _).trans (τ.map_refl A)
  have e₂ : q'.toFun (FundamentalGroup.circleLoop l) = -1 :=
    (τ.toFun_congr _ _ fun t => by
      show R (l _) * FlatTorus.frameMatrix (l _) = _
      rw [hR, hA]
      rfl).trans (hτl A 1 2 h12)
  refine ⟨q, q', fun h => ?_⟩
  obtain ⟨k, -, e⟩ := RigidSpinStructure.isPullback_id_iff.1 h
  have h1 : q.toFun (FundamentalGroup.circleLoop l) =
      q'.toFun (FundamentalGroup.circleLoop l) := by
    rw [← RigidSpinStructure.transport_toFun q, e, RigidSpinStructure.transport_gauge,
      PathTransport.gauge_toFun, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  rw [e₁, e₂] at h1
  exact absurd h1 (by decide)

/-- The empty spin surface has no point, and it is the one spin surface on the empty surface. -/
theorem isEmpty_empty :
    IsEmpty SpinSurface.empty.surface.carrier ∧
      ∀ σ : RigidSpinStructure SpinSurface.empty.surface.orientation,
        σ = SpinSurface.empty.spin := by
  have : IsEmpty SpinSurface.empty.surface.carrier := ExtendedSurface.isEmpty_surface_empty
  exact ⟨this, fun σ => RigidSpinStructure.eq_of_isEmpty σ _⟩

/-- The empty surface carries exactly one spin surface: it has no choice of spin structure, and a
spin surface records nothing else. -/
theorem existsUnique_spinSurface_empty :
    ∃! S : SpinSurface, S.surface = ClosedOrientedManifold.empty 2 := by
  refine ⟨SpinSurface.empty, rfl, ?_⟩
  rintro ⟨M, σ⟩ h
  obtain rfl : M = ClosedOrientedManifold.empty 2 := h
  exact congrArg (SpinSurface.mk _) (isEmpty_empty.2 σ)

/-- The transport of a spin structure around a free loop is its value on every element of the
fundamental group that represents the loop. -/
theorem spinStructure_eq_of_representsLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation I M} (q : RigidSpinStructure o) {p₀ : OrientedFrameBundle o}
    {γ : C(Circle, OrientedFrameBundle o)} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    (q.spinStructure p₀).1 g = q.toFun (FundamentalGroup.circleLoop γ) := by
  obtain ⟨u, hu⟩ := FundamentalGroup.representsLoop_iff_exists_hom.1 hg
  open CategoryTheory in
  have h1 : q.onClasses (Groupoid.inv u ≫ FundamentalGroup.toArrow g ≫ u) =
      q.toFun (FundamentalGroup.circleLoop γ) := congrArg q.onClasses hu
  open CategoryTheory in
  have h2 : q.onClasses (Groupoid.inv u) * q.onClasses u = 1 := by
    rw [← q.onClasses_trans]
    exact (congrArg q.onClasses (Groupoid.inv_comp u)).trans (q.map_refl _)
  open CategoryTheory in
  have h3 : q.onClasses (Groupoid.inv u ≫ FundamentalGroup.toArrow g ≫ u) =
      q.onClasses (Groupoid.inv u) *
        (q.onClasses (FundamentalGroup.toPath g) * q.onClasses u) := by
    rw [← q.onClasses_trans, ← q.onClasses_trans]
    rfl
  rw [h3, mul_left_comm, h2, mul_one] at h1
  exact h1

/-- Carried by a map and pulled back by its inverse, a loop of frames keeps its transport. -/
theorem comap_circleLoop_comp_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E H'} {M M' : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'} {g : M' → M}
    (hf : o.Preserves o' f) (hg : o'.Preserves o g) (hc : ContMDiff I I' 1 f)
    (hd : ContMDiff I' I 1 g) (hgf : ∀ x, g (f x) = x) (q : RigidSpinStructure o)
    (γ : C(Circle, OrientedFrameBundle o)) :
    (RigidSpinStructure.comap hg hd q).toFun (FundamentalGroup.circleLoop ((push hf hc).comp γ)) =
      q.toFun (FundamentalGroup.circleLoop γ) := by
  have hid : g ∘ f = id := funext hgf
  refine q.transport.toFun_congr ((FundamentalGroup.circleLoop ((push hf hc).comp γ)).map
    (push hg hd).continuous) (FundamentalGroup.circleLoop γ) fun t => ?_
  refine (push_push hf hg (hid ▸ Manifold.Orientation.Preserves.id o) hc hd _).trans
    ((isImageFrame_push _ _ _).eq ⟨(hgf _).symm, fun i => ?_⟩)
  rw [hid, tangentMap_id]
  rfl

/-- A structure is the pull-back of its pull-back by the inverse map, as spin structures. -/
theorem isPullback_spinStructure_comap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E H'} {M M' : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [ConnectedSpace M] [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] [ConnectedSpace M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'} {g : M' → M}
    (hf : o.Preserves o' f) (hg : o'.Preserves o g) (hc : ContMDiff I I' 1 f)
    (hd : ContMDiff I' I 1 g) (hgf : ∀ x, g (f x) = x) (q : RigidSpinStructure o)
    (p₀ : OrientedFrameBundle o) :
    GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) (q.spinStructure p₀) f
      ((RigidSpinStructure.comap hg hd q).spinStructure (push hf hc p₀)) := fun γ =>
  ⟨(push hf hc).comp γ, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ hg₁ hg₂ =>
    (spinStructure_eq_of_representsLoop q hg₁).trans
      ((comap_circleLoop_comp_push hf hg hc hd hgf q γ).symm.trans
        (spinStructure_eq_of_representsLoop _ hg₂).symm)⟩

/-- A closed spin bordism whose structure is the pull-back along a diffeomorphism onto a spin
manifold is that spin manifold. -/
theorem isSpinManifold_of_spin_eq_comap (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [ConnectedSpace X.toBordismB.carrier] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
    (hΦ : o.Preserves X.toBordismB.orientation Φ)
    (hΦ' : X.toBordismB.orientation.Preserves o Φ.symm)
    (q : RigidSpinStructure o)
    (hq : X.spin = RigidSpinStructure.comap hΦ' (Φ.symm.contMDiff.of_le (by simp)) q)
    (p₀ : OrientedFrameBundle o) : X.IsSpinManifold (q.spinStructure p₀) :=
  ⟨inferInstance, Φ, push hΦ (Φ.contMDiff.of_le (by simp)) p₀, hΦ, hq ▸
    isPullback_spinStructure_comap hΦ hΦ' _ _ Φ.symm_apply_apply q p₀⟩

/-- **Every closed connected spin 3-manifold is a spin bordism from the empty spin surface to
itself.** -/
theorem exists_isSpinManifold {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (p₀ : OrientedFrameBundle o) (σ : SpinStructureB o p₀) :
    ∃ X : SpinBordism SpinSurface.empty SpinSurface.empty, X.IsSpinManifold σ := by
  have : IsEmpty SpinSurface.empty.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q, hq⟩ := RigidSpinStructure.exists_spinStructure_eq σ
  let Φ := OverHalfSpace.diffeomorph 3 M ∞
  have hΦ : o.Preserves (OverHalfSpace.orientation 3 o) Φ :=
    ModelChange.preserves_equiv (contMDiffOn_expChart 3 1) (contMDiffOn_expChart_symm 3 1) _
  have hΦ' : (OverHalfSpace.orientation 3 o).Preserves o Φ.symm :=
    ModelChange.preserves_equiv_symm (contMDiffOn_expChart 3 1) (contMDiffOn_expChart_symm 3 1) _
  have : T2Space (OverHalfSpace 3 M) := Φ.toHomeomorph.t2Space
  have : CompactSpace (OverHalfSpace 3 M) := Φ.toHomeomorph.compactSpace
  have hc' : ContMDiff (𝓡∂ 3) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  let W : BordismB SpinSurface.empty.surface SpinSurface.empty.surface :=
    BordismB.ofClosed (OverHalfSpace 3 M) (OverHalfSpace.orientation 3 o)
  have : ConnectedSpace W.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  let X : SpinBordism SpinSurface.empty SpinSurface.empty :=
    ⟨W, RigidSpinStructure.comap hΦ' hc' q, fun p _ _ => isEmptyElim p.1.1,
      fun p _ _ => isEmptyElim p.1.1⟩
  have : ConnectedSpace X.toBordismB.carrier := this
  subst hq
  exact ⟨X, isSpinManifold_of_spin_eq_comap X Φ hΦ hΦ' q rfl p₀⟩

/-- The 3-sphere has exactly one spin structure, and it is a spin bordism of the empty spin
surface that is this spin manifold. -/
theorem exists_isSpinManifold_sphereThree (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    have := connectedSpace_sphere 3
    ∃ σ : SpinStructureB (sphereOrientation 3) p₀,
      (∀ σ', σ' = σ) ∧ ∃ X : SpinBordism SpinSurface.empty SpinSurface.empty,
        X.IsSpinManifold σ := by
  intro hS
  obtain ⟨hsub, ⟨σ⟩⟩ :=
    Nat.card_eq_one_iff_unique.1 (SpinStructureB.natCard_sphere_three p₀)
  exact ⟨σ, fun σ' => hsub.elim _ _, exists_isSpinManifold _ p₀ σ⟩

/-- The empty bordism is no connected spin manifold. -/
theorem not_isSpinManifold_of_isEmpty (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [IsEmpty X.toBordismB.carrier]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : OrientedFrameBundle o} (σ : SpinStructureB o p₀) : ¬ X.IsSpinManifold σ := by
  rintro ⟨h, -⟩
  exact isEmptyElim h.toNonempty.some

/-- Along one diffeomorphism a closed spin bordism is one spin manifold only: the spin structure
of the bordism fixes the class. -/
theorem eq_of_isSpinManifoldAlong (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [ConnectedSpace X.toBordismB.carrier] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o}
    {σ σ' : SpinStructureB o p₀}
    {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier}
    (h : X.IsSpinManifoldAlong σ Φ) (h' : X.IsSpinManifoldAlong σ' Φ) : σ = σ' := by
  obtain ⟨p₁, -, h⟩ := h
  obtain ⟨p₁', -, h'⟩ := h'
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self g
  obtain ⟨γ', hi, hv⟩ := h γ
  obtain ⟨γ'', hi', hv'⟩ := h' γ
  obtain rfl : γ'' = γ' := ContinuousMap.ext fun z => OrientedFrameBundle.IsImageFrame.eq (hi' z) (hi z)
  have : PathConnectedSpace (OrientedFrameBundle X.toBordismB.orientation) :=
    ⟨⟨p₁⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g₁, hg₁⟩ := FundamentalGroup.exists_representsLoop p₁ γ''
  obtain ⟨g₂, hg₂⟩ := FundamentalGroup.exists_representsLoop p₁' γ''
  exact ((hv g g₁ hγ hg₁).trans (spinStructure_eq_of_representsLoop X.spin hg₁)).trans
    ((hv' g g₂ hγ hg₂).trans (spinStructure_eq_of_representsLoop X.spin hg₂)).symm

/-- So a closed spin bordism that is a spin manifold is, along some diffeomorphism, that spin
manifold and no other. -/
theorem exists_unique_of_isSpinManifold (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [ConnectedSpace X.toBordismB.carrier] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}
    (h : X.IsSpinManifold σ) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
      X.IsSpinManifoldAlong σ Φ ∧ ∀ σ', X.IsSpinManifoldAlong σ' Φ → σ' = σ := by
  obtain ⟨_, Φ, hΦ⟩ := h
  exact ⟨Φ, hΦ, fun σ' h' => eq_of_isSpinManifoldAlong X h' hΦ⟩

/-- The orientation need not be mentioned: a diffeomorphism that pulls a spin structure back to one
carries positive frames to positive frames. -/
theorem isSpinManifoldAlong_iff (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [ConnectedSpace X.toBordismB.carrier] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}
    {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier} :
    X.IsSpinManifoldAlong σ Φ ↔ ∃ p₁ : OrientedFrameBundle X.toBordismB.orientation,
      GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) σ Φ (X.spin.spinStructure p₁) := by
  refine exists_congr fun p₁ => and_iff_right_of_imp fun h x => ?_
  obtain ⟨p, rfl⟩ := exists_proj_eq o (by simp) x
  obtain ⟨γ', hγ, -⟩ := h (.const Circle p)
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨⟨⟨y, w⟩, c, hc, hw⟩, h1, h2⟩ : ∃ p', IsImageFrame Φ p p' := ⟨_, hγ 1⟩
  obtain rfl : y = Φ p.1.1 := h1
  refine Orientation.preservesAt_of_basis rfl b hb c hc fun i => ?_
  have h3 := (hw i).symm.trans ((h2 i).trans (congrArg _ (hv i)))
  exact (eq_of_heq (Bundle.TotalSpace.mk.inj h3).2).symm

/-! ### End frames and restrictions -/

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- At an end there is at most one frame made of a given frame. -/
theorem eq_of_isEndFrame (W : BordismB M N) {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    {s : ℝ} {p : OrientedFrameBundle P.orientation} {a b : OrientedFrameBundle W.orientation}
    (ha : W.IsEndFrame c s p a) (hb : W.IsEndFrame c s p b) : a = b :=
  ha.eq hb

/-- With the unit vector of the other direction there is no positive frame at the end: inward
first at the outgoing end gives a frame of the opposite orientation. -/
theorem not_isEndFrame_of_neg (W : BordismB M N)
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    {s : ℝ} {p : OrientedFrameBundle P.orientation} {a b : OrientedFrameBundle W.orientation}
    (ha : W.IsEndFrame c s p a) : ¬ W.IsEndFrame c (-s) p b := by
  intro hb
  refine OrientedFrameBundle.ne_of_vec_eq_neg a b
    (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm (0 : Fin (m + 1))) ?_ (fun k hk => ?_)
    (hb.1.trans ha.1.symm)
  · rw [hb.2.1, ha.2.1]
    show mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => c (t, p.1.1)) (halfLineMk 0)
        ((-s) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) =
      -(mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => c (t, p.1.1)) (halfLineMk 0)
        (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
    rw [neg_smul]
    exact map_neg _ _
  · obtain ⟨l, rfl⟩ : ∃ l : Fin (m + 1), k = Fin.cast finrank_euclideanSpace_fin.symm l :=
      ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
    cases l using Fin.cases with
    | zero => exact absurd rfl hk
    | succ i => rw [hb.2.2 i, ha.2.2 i]

/-- The restriction to an end determines the spin structure of the end. -/
theorem isSpinRestriction_unique (W : BordismB M N)
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}
    {q : RigidSpinStructure W.orientation} {σ σ' : RigidSpinStructure P.orientation}
    (h : W.IsSpinRestriction c s q σ) (h' : W.IsSpinRestriction c s q σ') : σ = σ' := by
  refine RigidSpinStructure.ext_toFun fun p₁ p₂ γ => ?_
  obtain ⟨a₁, a₂, γ', hγ', hv⟩ := h p₁ p₂ γ
  obtain ⟨b₁, b₂, γ'', hγ'', hv'⟩ := h' p₁ p₂ γ
  rw [← hv, ← hv']
  exact q.transport.toFun_congr γ' γ'' fun t => (hγ' t).eq (hγ'' t)

/-- A structure on the cylinder over the torus that does not restrict to a given one. -/
theorem exists_not_isSpinRestriction :
    ∃ (σ : RigidSpinStructure flatTorus.orientation)
      (q : RigidSpinStructure (cylinder flatTorus).orientation),
      ¬ (cylinder flatTorus).IsSpinRestriction (cylinder flatTorus).inCollar 1 q σ := by
  obtain ⟨σ, σ', hne⟩ := exists_ne_rigidSpinStructure
  obtain ⟨q, hq⟩ := exists_isProductSpin (M := flatTorus) σ'
  exact ⟨σ, q, fun h => hne
    (isSpinRestriction_unique _ h hq.isSpinRestriction_inCollar)⟩

/-- Every point of the outgoing end is the foot of a frame of the ends: both ends count. -/
theorem exists_mem_endFrames_outCollar {M N : ClosedOrientedManifold 2} (W : BordismB M N)
    (y : N.carrier) : ∃ a ∈ W.endFrames, a.1.1 = W.outCollar (halfLineMk 0, y) := by
  obtain ⟨p, rfl⟩ := OrientedFrameBundle.exists_proj_eq N.orientation (by simp) y
  exact ⟨_, Or.inr ⟨p, W.isEndFrame_outFrame (by simp) p⟩, rfl⟩

/-- An isomorphism relative to the frames of the ends keeps both restrictions. -/
theorem isSpinRestriction_of_isPullback_id {S T : SpinSurface} (W : SpinBordism S T)
    {q : RigidSpinStructure W.toBordismB.orientation}
    (h : q.IsPullback id W.spin W.toBordismB.endFrames) :
    W.toBordismB.IsSpinRestriction
        W.toBordismB.inCollar 1 q S.spin ∧
      W.toBordismB.IsSpinRestriction
        W.toBordismB.outCollar (-1) q T.spin := by
  obtain ⟨k, hk, e⟩ := RigidSpinStructure.isPullback_id_iff.1 h
  constructor <;> intro p₁ p₂ γ
  · obtain ⟨a, b, γ', hγ', hv⟩ := W.restricts_in p₁ p₂ γ
    refine ⟨a, b, γ', hγ', ?_⟩
    rw [← RigidSpinStructure.transport_toFun, e, RigidSpinStructure.transport_gauge,
      PathTransport.gauge_toFun, hk a (Or.inl ⟨p₁, by simpa using hγ' 0⟩),
      hk b (Or.inl ⟨p₂, by simpa using hγ' 1⟩), inv_one, one_mul, mul_one]
    exact hv
  · obtain ⟨a, b, γ', hγ', hv⟩ := W.restricts_out p₁ p₂ γ
    refine ⟨a, b, γ', hγ', ?_⟩
    rw [← RigidSpinStructure.transport_toFun, e, RigidSpinStructure.transport_gauge,
      PathTransport.gauge_toFun, hk a (Or.inr ⟨p₁, by simpa using hγ' 0⟩),
      hk b (Or.inr ⟨p₂, by simpa using hγ' 1⟩), inv_one, one_mul, mul_one]
    exact hv

/-! ### Disjoint unions -/

/-- Exactly one structure is the disjoint union of two. -/
theorem existsUnique_isSum (S S' : ExtendedSpinSurface) : ∃! σ, SpinSurface.IsSum S S' σ := by
  obtain ⟨σ, ⟨h₁, h₂⟩, huniq⟩ := existsUnique_comap_of_disjoint
    (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
      S'.toExtendedSurface.surface.orientation)
    (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
      S'.toExtendedSurface.surface.orientation)
    ContMDiff.inl ContMDiff.inr Topology.IsClosedEmbedding.inl Topology.IsClosedEmbedding.inr
    Set.range_inl_union_range_inr Set.range_inl_inter_range_inr S.spin S'.spin
  refine ⟨σ, ⟨h₁ ▸ RigidSpinStructure.isPullback_comap _ _ _,
    h₂ ▸ RigidSpinStructure.isPullback_comap _ _ _⟩, fun σ' h => huniq σ' ?_⟩
  have key : ∀ {X : ClosedOrientedManifold 2} {f : X.carrier →
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier}
      (hf : X.orientation.Preserves
        (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation f)
      (hc : ContMDiff (𝓡 2) (𝓡 2) 1 f) {q : RigidSpinStructure X.orientation},
      q.IsPullback f σ' Set.univ → RigidSpinStructure.comap hf hc σ' = q := by
    intro X f hf hc q hq
    obtain ⟨k, hk, e⟩ := (RigidSpinStructure.isPullback_iff hf hc).1 hq
    refine RigidSpinStructure.transport_injective ?_
    rw [e, show k = fun _ => 1 from funext fun p => hk p trivial, RigidSpinStructure.transport_comap]
    exact (PathTransport.gauge_one _).symm
  exact ⟨key _ _ h.1, key _ _ h.2⟩

/-- Spin surfaces with several components: every two of them have a disjoint union. -/
theorem exists_spinSurface_sum (S S' : ExtendedSpinSurface) :
    ∃ U : ExtendedSpinSurface, U.toExtendedSurface = S.toExtendedSurface.sum S'.toExtendedSurface :=
  ⟨⟨_, (existsUnique_isSum S S').exists.choose⟩, rfl⟩

/-- The second part is seen: the sum of the empty surface and one spin torus is not the sum with
another. -/
theorem not_isSum_of_ne {S S' S'' : ExtendedSpinSurface} (hS : S'.toExtendedSurface = S''.toExtendedSurface)
    (hne : ¬ HEq S'.spin S''.spin)
    (σ : RigidSpinStructure (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation)
    (σ' : RigidSpinStructure (S.toExtendedSurface.sum S''.toExtendedSurface).surface.orientation)
    (h : SpinSurface.IsSum S S' σ) (h' : SpinSurface.IsSum S S'' σ') : ¬ HEq σ σ' := by
  obtain ⟨E', τ'⟩ := S'
  obtain ⟨E'', τ''⟩ := S''
  cases hS
  intro he
  cases he
  refine hne (heq_of_eq (RigidSpinStructure.ext_toFun fun p₁ p₂ γ => ?_))
  obtain ⟨k, hk, hq⟩ := h.2
  obtain ⟨k', hk', hq'⟩ := h'.2
  obtain ⟨a₁, a₂, α, hα, hv⟩ := hq p₁ p₂ γ
  obtain ⟨b₁, b₂, β, hβ, hv'⟩ := hq' p₁ p₂ γ
  rw [hk _ trivial, hk _ trivial, one_mul, mul_one] at hv
  rw [hk' _ trivial, hk' _ trivial, one_mul, mul_one] at hv'
  rw [hv, hv']
  exact σ.transport.toFun_congr α β fun t => (hα t).eq (hβ t)

/-! ### Product and mapping cylinders -/

/-- Every spin surface has a product cylinder, the real example of a spin bordism with ends. -/
theorem exists_isCylinder (S : SpinSurface) : ∃ W : SpinBordism S S, W.IsCylinder := by
  obtain ⟨q, hq⟩ := exists_isProductSpin S.spin
  exact ⟨_, q, hq.isSpinRestriction_inCollar, hq.isSpinRestriction_outCollar, hq, rfl⟩

/-- A product structure exists and restricts to the surface at both ends. -/
theorem exists_isProductSpin_restricts {M : ClosedOrientedManifold 2}
    (σ : RigidSpinStructure M.orientation) :
    ∃ q, IsProductSpin σ q ∧ (cylinder M).IsSpinRestriction (cylinder M).inCollar 1 q σ ∧
      (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q σ :=
  let ⟨q, hq⟩ := exists_isProductSpin σ
  ⟨q, hq, hq.isSpinRestriction_inCollar, hq.isSpinRestriction_outCollar⟩

/-- On the flat torus, whose spin structures are several, the product of one of them is not the
product of another: a cylinder with a spin structure that is no product. -/
theorem exists_not_isProductSpin_flatTorus :
    ∃ (σ σ' : RigidSpinStructure (M := FlatTorus 2) (FlatTorus.orientation 2))
      (q : RigidSpinStructure (cylinder flatTorus).orientation),
      σ ≠ σ' ∧ IsProductSpin (M := flatTorus) σ' q ∧ ¬ IsProductSpin (M := flatTorus) σ q := by
  obtain ⟨σ, σ', hne⟩ := exists_ne_rigidSpinStructure
  obtain ⟨q, hq⟩ := exists_isProductSpin (M := flatTorus) σ'
  exact ⟨σ, σ', q, hne, hq, fun h => hne (IsProductSpin.eq (M := flatTorus) h hq)⟩

/-- Two product structures are isomorphic relative to the frames of the ends. -/
theorem isPullback_id_of_isProductSpin {M : ClosedOrientedManifold 2}
    {σ : RigidSpinStructure M.orientation} {q q' : RigidSpinStructure (cylinder M).orientation}
    (h : IsProductSpin σ q) (h' : IsProductSpin σ q') :
    q'.IsPullback id q (cylinder M).endFrames := by
  obtain ⟨u, hu, he⟩ := h.exists_gauge two_pos h'
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨u, ?_, RigidSpinStructure.transport_injective he⟩
  rintro p (⟨p₀, hp⟩ | ⟨p₀, hp⟩)
  · rw [hp.eq (isEndFrame_cylinderFrame_zero p₀), hu]
  · rw [hp.eq (isEndFrame_cylinderFrame_one p₀), hu]

/-- **The identity has one representative**: there is a product cylinder, and two of them have
isomorphic spin structures, by an isomorphism that fixes the frames of both ends. -/
theorem existsUnique_isCylinder (S : SpinSurface) :
    (∃ W : SpinBordism S S, W.IsCylinder) ∧
      ∀ (q q' : RigidSpinStructure (cylinder S.surface).orientation) (h₀ h₁ h₀' h₁'),
        (⟨cylinder S.surface, q, h₀, h₁⟩ : SpinBordism S S).IsCylinder →
          (⟨cylinder S.surface, q', h₀', h₁'⟩ : SpinBordism S S).IsCylinder →
            q'.IsPullback id q (cylinder S.surface).endFrames := by
  refine ⟨exists_isCylinder S, fun q q' h₀ h₁ h₀' h₁' h h' => ?_⟩
  obtain ⟨a, _, _, ha, e⟩ := h
  obtain ⟨a', _, _, ha', e'⟩ := h'
  cases e
  cases e'
  exact isPullback_id_of_isProductSpin ha ha'

/-- A product cylinder is a mapping cylinder of the identity. -/
theorem isMappingCylinder_refl_of_isCylinder {S : SpinSurface} {W : SpinBordism S S}
    (hf : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (h : W.IsCylinder) : W.IsMappingCylinder (Diffeomorph.refl _ _ _) hf := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := h
  exact ⟨q, q, h₀, h₁, hq, RigidSpinStructure.isPullback_id _ _, rfl⟩

/-- The frame at the incoming end of the cylinder twisted by `f` made of a frame `p` is that made
of the image of `p` under `f`. -/
theorem isEndFrame_relabelIn_cylinder {M N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (hc : ContMDiff (𝓡 2) (𝓡 2) 1 f) (p) :
    ((cylinder N).relabelIn f hf).IsEndFrame ((cylinder N).relabelIn f hf).inCollar 1 p
      (cylinderFrame N (⟨0, by simp⟩, push hf hc p)) := by
  obtain ⟨h₁, h₂, h₃⟩ := isEndFrame_cylinderFrame_zero (push hf hc p)
  refine ⟨h₁, h₂, fun i => (h₃ i).trans ?_⟩
  show tangentMap (𝓡 2) (𝓡∂ (2 + 1)) _ (tangentMap (𝓡 2) (𝓡 2) f (p.1.2 _)) =
    tangentMap (𝓡 2) (𝓡∂ (2 + 1))
      ((fun x => (cylinder N).inCollar (halfLineMk 0, x)) ∘ f) _
  exact (tangentMap_comp_at _
    (((cylinder N).isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable
      (by simp) _).comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
    (hc.mdifferentiable (by simp) _)).symm

/-- **There is a mapping cylinder of a diffeomorphism exactly when it carries the spin structure
of the source to one isomorphic to that of the target**: the isomorphism is not asked to fix the
marks. -/
theorem exists_isMappingCylinder_iff {S T : SpinSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    (∃ W : SpinBordism S T, W.IsMappingCylinder f hf) ↔ S.spin.IsPullback f T.spin ∅ := by
  classical
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  let fin := fun p => cylinderFrame T.surface (⟨0, by simp⟩, push hf hc p)
  have key : ∀ p, ((cylinder T.surface).relabelIn f hf).IsEndFrame
      ((cylinder T.surface).relabelIn f hf).inCollar 1 p (fin p) :=
    isEndFrame_relabelIn_cylinder f hf hc
  constructor
  · rintro ⟨W, q₀, q, h₀, h₁, hq, hp, rfl⟩
    obtain ⟨k, -, e⟩ := RigidSpinStructure.isPullback_id_iff.1 hp
    refine ⟨fun p => k (fin p), fun _ h => h.elim, fun p₁ p₂ γ =>
      ⟨_, _, γ.map (push hf hc).continuous, fun t => isImageFrame_push hf hc _, ?_⟩⟩
    obtain ⟨a, b, γ', hγ', hv⟩ := h₀ p₁ p₂ γ
    have ha : a = fin p₁ := by
      have := hγ' 0; rw [γ.source, γ'.source] at this; exact this.eq (key _)
    have hb : b = fin p₂ := by
      have := hγ' 1; rw [γ.target, γ'.target] at this; exact this.eq (key _)
    subst ha hb
    have hT : q₀.toFun γ' = T.spin.toFun (γ.map (push hf hc).continuous) := by
      refine (q₀.transport.toFun_congr γ' _ fun t => ?_).trans
        (hq.toFun_cylinderFrame (γ.map (push hf hc).continuous)
          (Path.refl (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)))
      exact IsEndFrame.eq (hγ' t) (key (γ t))
    have alg : ∀ a b z : ℤˣ, z = a * (a⁻¹ * z * b) * b := fun a b z => by
      rw [Int.units_inv_eq_self, mul_assoc a z b, ← mul_assoc a a, Int.units_mul_self, one_mul,
        mul_assoc z b b, Int.units_mul_self, mul_one]
    refine hv.symm.trans ((alg (k (fin p₁)) (k (fin p₂)) (q.toFun γ')).trans ?_)
    have e' : q₀.toFun γ' = (k (fin p₁))⁻¹ * q.toFun γ' * k (fin p₂) :=
      congrArg (fun r : RigidSpinStructure (cylinder T.surface).orientation => r.toFun γ') e
    exact congrArg (fun z => k (fin p₁) * z * k (fin p₂)) (e'.symm.trans hT)
  · intro hS
    obtain ⟨h, -, e⟩ := (RigidSpinStructure.isPullback_iff hf hc).1 hS
    obtain ⟨q₀, hq⟩ := exists_isProductSpin T.spin
    have hinj : Function.Injective fin := fun p p' e' =>
      (isEmbedding_push (he := f.toHomeomorph.isEmbedding) (hf := hf) (hc := hc)).injective
        (congrArg Prod.snd (cylinderFrame_injective T.surface e'))
    let k := Function.extend fin h fun _ => 1
    have hk₁ : ∀ p, k (cylinderFrame T.surface (⟨1, by simp⟩, p)) = 1 := fun p => by
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨p', e'⟩
      have := congrArg (fun z : Set.Icc (0 : ℝ) 1 × _ => (z.1 : ℝ))
        (cylinderFrame_injective T.surface e')
      norm_num at this
    have hout : ((cylinder T.surface).relabelIn f hf).IsSpinRestriction
        ((cylinder T.surface).relabelIn f hf).outCollar (-1) (q₀.gauge k) T.spin := by
      intro p₁ p₂ γ
      refine ⟨_, _, ((Path.refl _).prod γ).map (cylinderFrame T.surface).continuous,
        fun t => isEndFrame_cylinderFrame_one (γ t), ?_⟩
      show (k (cylinderFrame T.surface (⟨1, by simp⟩, p₁)))⁻¹ * q₀.toFun
          (((Path.refl _).prod γ).map (cylinderFrame T.surface).continuous) *
        k (cylinderFrame T.surface (⟨1, by simp⟩, p₂)) = _
      rw [hk₁, hk₁, inv_one, one_mul, mul_one]
      exact hq.toFun_cylinderFrame γ _
    have hin : ((cylinder T.surface).relabelIn f hf).IsSpinRestriction
        ((cylinder T.surface).relabelIn f hf).inCollar 1 (q₀.gauge k) S.spin := by
      intro p₁ p₂ γ
      refine ⟨_, _, ((Path.refl _).prod (γ.map (push hf hc).continuous)).map
        (cylinderFrame T.surface).continuous, fun t => key _, ?_⟩
      show (k (fin p₁))⁻¹ * q₀.toFun
          (((Path.refl _).prod (γ.map (push hf hc).continuous)).map
            (cylinderFrame T.surface).continuous) * k (fin p₂) = _
      rw [hq.toFun_cylinderFrame, show k (fin p₁) = h p₁ from hinj.extend_apply h _ p₁,
        show k (fin p₂) = h p₂ from hinj.extend_apply h _ p₂,
        ← RigidSpinStructure.transport_toFun S.spin, e]
      rfl
    refine ⟨⟨_, _, hin, hout⟩, q₀, q₀.gauge k, hin, hout, hq,
      RigidSpinStructure.isPullback_id_iff.2 ⟨k, fun _ h' => h'.elim, ?_⟩, rfl⟩
    refine RigidSpinStructure.transport_injective ?_
    rw [RigidSpinStructure.transport_gauge, RigidSpinStructure.transport_gauge,
      PathTransport.gauge_gauge]
    simp only [Int.units_mul_self]
    exact (PathTransport.gauge_one _).symm

/-- **A spin diffeomorphism that keeps the spin structure only up to isomorphism has a mapping
cylinder**, and one that does not keep it at all has none: the identity of the torus between two
different isomorphic structures, and between two that are not isomorphic. -/
theorem exists_isMappingCylinder_refl_flatTorus :
    (∃ σ σ' : RigidSpinStructure (FlatTorus.orientation 2), σ ≠ σ' ∧
        ∀ hid, ∃ W : SpinBordism ⟨flatTorus, σ'⟩ ⟨flatTorus, σ⟩,
          W.IsMappingCylinder (Diffeomorph.refl _ _ _) hid) ∧
      ∃ σ σ' : RigidSpinStructure (FlatTorus.orientation 2),
        ∀ hid, ¬ ∃ W : SpinBordism ⟨flatTorus, σ⟩ ⟨flatTorus, σ'⟩,
          W.IsMappingCylinder (Diffeomorph.refl _ _ _) hid := by
  obtain ⟨σ, σ', hiso, hne⟩ := exists_isomorphic_ne_flatTorus
  obtain ⟨τ, τ', hno⟩ := exists_not_isomorphic_flatTorus
  exact ⟨⟨σ, σ', hne, fun hid =>
      (exists_isMappingCylinder_iff (S := ⟨flatTorus, σ'⟩) (T := ⟨flatTorus, σ⟩) _ hid).2 hiso⟩,
    τ, τ', fun hid hW =>
      hno ((exists_isMappingCylinder_iff (S := ⟨flatTorus, τ⟩) (T := ⟨flatTorus, τ'⟩) _ hid).1
        hW)⟩

/-- A mapping cylinder of a diffeomorphism other than the identity: the exchange of two tori
carries `σ ⊔ σ'` to `σ' ⊔ σ`. -/
theorem exists_isMappingCylinder_sumComm (S S' : ExtendedSpinSurface) :
    ∃ (σ₀ : RigidSpinStructure
        (S.toSpinSurface.surface.sum S'.toSpinSurface.surface).orientation)
      (σ₁ : RigidSpinStructure
        (S'.toSpinSurface.surface.sum S.toSpinSurface.surface).orientation),
      SpinSurface.IsSum S S' σ₀ ∧ SpinSurface.IsSum S' S σ₁ ∧
        ∃ W : SpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩, W.IsMappingCylinder
          (ClosedOrientedManifold.sumComm S.toSpinSurface.surface S'.toSpinSurface.surface)
          (ClosedOrientedManifold.preserves_sumComm S.toSpinSurface.surface
            S'.toSpinSurface.surface) := by
  obtain ⟨σ₀, h₀⟩ := SpinSurface.IsSum.exists_isSum S S'
  obtain ⟨σ₁, h₁⟩ := SpinSurface.IsSum.exists_isSum S' S
  exact ⟨σ₀, σ₁, h₀, h₁, (exists_isMappingCylinder_iff (S := ⟨_, σ₀⟩) (T := ⟨_, σ₁⟩) _ _).2
    ((h₀.isPullback_sumComm h₁).mono (Set.empty_subset _))⟩

/-- The mapping cylinders compose: a gluing of those of `f` and `g` is, as a bordism, that of
`g ∘ f`, the diffeomorphism of the incoming end applied first. -/
theorem mk_eq_of_isGluing_mappingCylinder {S T U : SpinSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    {hf : S.surface.orientation.Preserves T.surface.orientation f}
    {hg : T.surface.orientation.Preserves U.surface.orientation g}
    {W₁ : SpinBordism S T} {W₂ : SpinBordism T U} {X : SpinBordism S U} {j₁ j₂}
    (h₁ : W₁.IsMappingCylinder f hf) (h₂ : W₂.IsMappingCylinder g hg)
    (h : W₁.IsGluing W₂ X j₁ j₂)
    (hfg : S.surface.orientation.Preserves U.surface.orientation (f.trans g)) :
    Hom.mk X.toBordismB = Hom.ofDiffeo (f.trans g) hfg := by
  obtain ⟨_, _, _, _, -, -, rfl⟩ := h₁
  obtain ⟨_, _, _, _, -, -, rfl⟩ := h₂
  rw [← Hom.mk_comp_mk_eq_of_isGluing h.1]
  exact (congrArg₂ Hom.comp (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm
    (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder g hg)).symm).trans
    (Hom.ofDiffeo_comp_ofDiffeo f hf g hg)

/-! ### Gluing -/

/-- A frame of an end of a piece is carried to the frame of the end of the gluing. -/
theorem isEndFrame_push {M' N' : ClosedOrientedManifold m} {W : BordismB M N}
    {X : BordismB M' N'} {j : W.carrier → X.carrier}
    {Q : ClosedOrientedManifold m} {c : EuclideanHalfSpace 1 × Q.carrier → W.carrier}
    {c' : EuclideanHalfSpace 1 × Q.carrier → X.carrier}
    (hj : W.orientation.Preserves X.orientation j) (hjd : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 j)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) 1 c)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Q.carrier, p.1.1 0 < ε → j (c p) = c' p)
    {s : ℝ} {p : OrientedFrameBundle Q.orientation} {a : OrientedFrameBundle W.orientation}
    (h : W.IsEndFrame c s p a) : X.IsEndFrame c' s p (push hj hjd a) := by
  obtain ⟨ε, hε, he⟩ := he
  have h0 : (halfLineMk 0).1 0 < ε := by simpa [halfLineMk] using hε
  have hy : ∀ y, j (c (halfLineMk 0, y)) = c' (halfLineMk 0, y) := fun y => he _ h0
  have ht : ∀ y, (fun t => j (c (t, y))) =ᶠ[nhds (halfLineMk 0)] fun t => c' (t, y) := fun y =>
    Filter.eventually_of_mem ((isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp
      continuous_subtype_val) continuous_const).mem_nhds h0) fun t ht => he (t, y) ht
  have hd₁ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => c (t, p.1.1)) (halfLineMk 0) :=
    (hc.mdifferentiable (by simp) _).comp _ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hd₂ : ∀ y, MDifferentiableAt (𝓡 m) (𝓡∂ (m + 1)) (fun x => c (halfLineMk 0, x)) y :=
    fun y =>
    (hc.mdifferentiable (by simp) _).comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  refine ⟨(congrArg j h.1).trans (hy _), ?_, fun i => ?_⟩
  · refine (congrArg (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j) h.2.1).trans ?_
    refine (tangentMap_comp_at _ (hjd.mdifferentiable (by simp) _) hd₁).symm.trans ?_
    exact Bundle.TotalSpace.ext (hy _)
      (heq_of_eq (DFunLike.congr_fun (ht p.1.1).mfderiv_eq _))
  · refine (congrArg (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j) (h.2.2 i)).trans ?_
    refine (tangentMap_comp_at _ (hjd.mdifferentiable (by simp) _) (hd₂ _)).symm.trans ?_
    exact congrArg (fun g => tangentMap (𝓡 m) (𝓡∂ (m + 1)) g _) (funext hy)

/-- **Any two composable spin bordisms have a gluing.** -/
theorem exists_isGluing {S S' S'' : SpinSurface} (W₁ : SpinBordism S S')
    (W₂ : SpinBordism S' S'') :
    ∃ (X : SpinBordism S S'') (j₁ : _) (j₂ : _), W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, hX⟩ := BordismB.exists_isGluing W₁.toBordismB W₂.toBordismB
  obtain ⟨q, hq₁, hq₂⟩ := hX.exists_spin two_pos W₁.spin W₂.spin S'.spin W₁.restricts_out
    W₂.restricts_in
  have hd₁ := hX.contMDiff_left.of_le (m := 1) (by simp)
  have hd₂ := hX.contMDiff_right.of_le (m := 1) (by simp)
  obtain ⟨k₁, hk₁, e₁⟩ := (RigidSpinStructure.isPullback_iff hX.preserves_left hd₁).1 hq₁
  obtain ⟨k₂, hk₂, e₂⟩ := (RigidSpinStructure.isPullback_iff hX.preserves_right hd₂).1 hq₂
  refine ⟨⟨X, q, fun p₁ p₂ γ => ?_, fun p₁ p₂ γ => ?_⟩, j₁, j₂, hX, hq₁, hq₂⟩
  · obtain ⟨a, b, γ', hγ', hv⟩ := W₁.restricts_in p₁ p₂ γ
    refine ⟨_, _, γ'.map (push hX.preserves_left hd₁).continuous, fun t =>
      isEndFrame_push hX.preserves_left hd₁
        (W₁.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
        hX.2.2.2.2.2.2.1 (hγ' t), ?_⟩
    have ha : a ∈ W₁.toBordismB.endFrames :=
      Or.inl ⟨p₁, by simpa using hγ' 0⟩
    have hb : b ∈ W₁.toBordismB.endFrames :=
      Or.inl ⟨p₂, by simpa using hγ' 1⟩
    rw [← hv, ← RigidSpinStructure.transport_toFun W₁.spin, e₁, PathTransport.gauge_toFun,
      hk₁ a ha, hk₁ b hb, inv_one, one_mul, mul_one]
    rfl
  · obtain ⟨a, b, γ', hγ', hv⟩ := W₂.restricts_out p₁ p₂ γ
    refine ⟨_, _, γ'.map (push hX.preserves_right hd₂).continuous, fun t =>
      isEndFrame_push hX.preserves_right hd₂
        (W₂.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
        hX.2.2.2.2.2.2.2 (hγ' t), ?_⟩
    have ha : a ∈ W₂.toBordismB.endFrames :=
      Or.inr ⟨p₁, by simpa using hγ' 0⟩
    have hb : b ∈ W₂.toBordismB.endFrames :=
      Or.inr ⟨p₂, by simpa using hγ' 1⟩
    rw [← hv, ← RigidSpinStructure.transport_toFun W₂.spin, e₂, PathTransport.gauge_toFun,
      hk₂ a ha, hk₂ b hb, inv_one, one_mul, mul_one]
    rfl

/-- **The glued structure is unique up to an isomorphism that fixes the frames of the three
ends.** -/
theorem isPullback_id_of_isGluing {S S' S'' : SpinSurface} {W₁ : SpinBordism S S'}
    {W₂ : SpinBordism S' S''} {X : SpinBordism S S''} {j₁ j₂}
    {q' : RigidSpinStructure X.toBordismB.orientation}
    (h : W₁.IsGluing W₂ X j₁ j₂)
    (h₁ : W₁.spin.IsPullback j₁ q' W₁.toBordismB.endFrames)
    (h₂ : W₂.spin.IsPullback j₂ q' W₂.toBordismB.endFrames) :
    q'.IsPullback id X.spin
      (push h.1.preserves_left (h.1.contMDiff_left.of_le (by simp)) ''
          W₁.toBordismB.endFrames ∪
        push h.1.preserves_right (h.1.contMDiff_right.of_le (by simp)) ''
          W₂.toBordismB.endFrames) := by
  obtain ⟨k, hk₁, hk₂, e⟩ := h.1.exists_gauge_of_spin two_pos h.2.1 h.2.2 h₁ h₂
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨k, ?_, e⟩
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact hk₁ p hp
  · exact hk₂ p hp

/-- The middle surface keeps its spin structure in a gluing exactly, not only up to isomorphism:
the frames of both ends of a piece are fixed. -/
theorem middle_toFun_eq_of_isGluing {S S' S'' : SpinSurface} {W₁ : SpinBordism S S'}
    {W₂ : SpinBordism S' S''} {X : SpinBordism S S''} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂)
    (p₁ p₂ : OrientedFrameBundle S'.surface.orientation) (γ : Path p₁ p₂) :
    ∃ (a b : OrientedFrameBundle W₁.toBordismB.orientation) (γ₁ : Path a b)
      (a' b' : OrientedFrameBundle X.toBordismB.orientation)
      (γ' : Path a' b'),
      (∀ t, W₁.toBordismB.IsEndFrame
          W₁.toBordismB.outCollar (-1) (γ t) (γ₁ t) ∧
        IsImageFrame j₁ (γ₁ t) (γ' t)) ∧ X.spin.toFun γ' = S'.spin.toFun γ := by
  obtain ⟨a, b, γ₁, hγ₁, hv⟩ := W₁.restricts_out p₁ p₂ γ
  obtain ⟨k, hk, hq⟩ := h.2.1
  obtain ⟨a', b', γ', hi, hv'⟩ := hq a b γ₁
  refine ⟨a, b, γ₁, a', b', γ', fun t => ⟨hγ₁ t, hi t⟩, ?_⟩
  rw [hk a (Or.inr ⟨p₁, by simpa using hγ₁ 0⟩), hk b (Or.inr ⟨p₂, by simpa using hγ₁ 1⟩),
    one_mul, mul_one] at hv'
  exact hv'.symm.trans hv

/-- Both pieces are seen: a loop of frames of either piece keeps its transport in a gluing. -/
theorem loop_toFun_eq_of_isGluing {S S' S'' : SpinSurface} {W₁ : SpinBordism S S'}
    {W₂ : SpinBordism S' S''} {X : SpinBordism S S''} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) :
    (∀ (p : OrientedFrameBundle W₁.toBordismB.orientation) (γ : Path p p),
      ∃ (p' : OrientedFrameBundle X.toBordismB.orientation) (γ' : Path p' p'),
        (∀ t, IsImageFrame j₁ (γ t) (γ' t)) ∧ X.spin.toFun γ' = W₁.spin.toFun γ) ∧
    ∀ (p : OrientedFrameBundle W₂.toBordismB.orientation) (γ : Path p p),
      ∃ (p' : OrientedFrameBundle X.toBordismB.orientation) (γ' : Path p' p'),
        (∀ t, IsImageFrame j₂ (γ t) (γ' t)) ∧ X.spin.toFun γ' = W₂.spin.toFun γ := by
  constructor <;> intro p γ
  · obtain ⟨k, -, hk⟩ := h.2.1
    obtain ⟨a, b, γ', hi, hv⟩ := hk p p γ
    have ha := hi 0
    have hb := hi 1
    rw [γ.source, γ'.source] at ha
    rw [γ.target, γ'.target] at hb
    obtain rfl := ha.eq hb
    refine ⟨a, γ', hi, ?_⟩
    rw [hv, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]
  · obtain ⟨k, -, hk⟩ := h.2.2
    obtain ⟨a, b, γ', hi, hv⟩ := hk p p γ
    have ha := hi 0
    have hb := hi 1
    rw [γ.source, γ'.source] at ha
    rw [γ.target, γ'.target] at hb
    obtain rfl := ha.eq hb
    refine ⟨a, γ', hi, ?_⟩
    rw [hv, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]

/-! ### Walker's data -/

/-- Along the empty surface the weights of a gluing add up. -/
theorem weight_eq_add_of_isGluing_empty {S S'' : ExtendedSpinSurface}
    {W₁ : ExtendedSpinBordism S ExtendedSpinSurface.empty}
    {W₂ : ExtendedSpinBordism ExtendedSpinSurface.empty S''}
    {X : ExtendedSpinBordism S S''} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) :
    X.toExtendedBordismB.weight = W₁.toExtendedBordismB.weight + W₂.toExtendedBordismB.weight :=
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  h.1.weight_eq_add_of_isEmpty

/-- The empty spin surface with its data is the empty spin surface. -/
theorem toSpinSurface_empty : ExtendedSpinSurface.empty.toSpinSurface = SpinSurface.empty :=
  rfl

/-- Over a spin bordism between the spin surfaces lies exactly one of each weight. -/
theorem existsUnique_spinBordism_of_plain {S T : ExtendedSpinSurface}
    (W : SpinBordism S.toSpinSurface T.toSpinSurface) (n : ℤ) :
    ∃! X : ExtendedSpinBordism S T,
      X.toSpinBordism = W ∧ X.toExtendedBordismB.weight = n := by
  refine ⟨.ofSpinBordism W n, ⟨rfl, rfl⟩, ?_⟩
  rintro X ⟨hW, hn⟩
  subst hW hn
  rfl

/-- The Lagrangian subspace does not tell spin surfaces apart: over one spin surface any two of
them are joined by the product cylinder with every weight. -/
theorem exists_spinBordism_changeLagrangian (S : SpinSurface)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hL : S.surface.IsLagrangianB L) (hL' : S.surface.IsLagrangianB L') (n : ℤ) :
    ∃ X : ExtendedSpinBordism ⟨⟨S.surface, L, hL⟩, S.spin⟩ ⟨⟨S.surface, L', hL'⟩, S.spin⟩,
      SpinBordism.IsCylinder (S := S) X.toSpinBordism ∧ X.toExtendedBordismB.weight = n := by
  obtain ⟨W, hW⟩ := exists_isCylinder S
  exact ⟨.ofSpinBordism W n, hW, rfl⟩

/-- Gluing with weights is gluing without, the weight being determined by it. -/
theorem existsUnique_isGluing_of_plain {S S' S'' : ExtendedSpinSurface}
    (W₁ : ExtendedSpinBordism S S') (W₂ : ExtendedSpinBordism S' S'')
    (X : SpinBordism S.toSpinSurface S''.toSpinSurface) {j₁ j₂}
    (hX : W₁.toSpinBordism.IsGluing W₂.toSpinBordism X j₁ j₂) :
    ∃! n : ℤ, W₁.IsGluing W₂ (.ofSpinBordism X n) j₁ j₂ := by
  obtain ⟨β, hβ, -⟩ := S'.toExtendedSurface.isLagrangian
  refine ⟨_, ⟨⟨hX.1, β, hβ, rfl⟩, hX.2.1, hX.2.2⟩, fun n h => ?_⟩
  exact ExtendedBordismB.IsGluing.weight_eq (X := ⟨X.toBordismB, n⟩) h.1 hβ

/-- A gluing with weights is one without. -/
theorem isGluing_toSpinBordism {S S' S'' : ExtendedSpinSurface}
    {W₁ : ExtendedSpinBordism S S'} {W₂ : ExtendedSpinBordism S' S''}
    {X : ExtendedSpinBordism S S''} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) :
    W₁.toSpinBordism.IsGluing W₂.toSpinBordism X.toSpinBordism j₁ j₂ :=
  ⟨h.1.1, h.2.1, h.2.2⟩

/-- The product cylinder with data is the product cylinder of weight zero. -/
theorem isCylinder_iff_toSpinBordism {S : ExtendedSpinSurface} (W : ExtendedSpinBordism S S) :
    W.IsCylinder ↔ W.toSpinBordism.IsCylinder ∧ W.toExtendedBordismB.weight = 0 :=
  and_comm

/-- The mapping cylinders with exact marks are mapping cylinders, of weight zero. -/
theorem toSpinBordism_isMappingCylinder {S T : ExtendedSpinSurface}
    {W : ExtendedSpinBordism S T}
    {f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier}
    {hf : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation f}
    (h : W.IsMappingCylinder f hf) :
    W.toSpinBordism.IsMappingCylinder (S := S.toSpinSurface) (T := T.toSpinSurface) f hf ∧
      W.toExtendedBordismB.weight = 0 := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := h
  exact ⟨⟨q, q, h₀, h₁, hq, RigidSpinStructure.isPullback_id _ _, rfl⟩, rfl⟩

/-- **There is a mapping cylinder with data exactly when the diffeomorphism pulls the spin
structure back on the nose**, with no change of marks. -/
theorem exists_isMappingCylinder_extended_iff {S T : ExtendedSpinSurface}
    (f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hf : S.toExtendedSurface.surface.orientation.Preserves
      T.toExtendedSurface.surface.orientation f) :
    (∃ W : ExtendedSpinBordism S T, W.IsMappingCylinder f hf) ↔
      S.spin.IsPullback f T.spin Set.univ := by
  refine ⟨?_, ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback f hf⟩
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  have key : ∀ p, (ExtendedBordismB.mappingCylinder f hf).toBordismB.IsEndFrame
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.inCollar 1 p
      (cylinderFrame _ (⟨0, by simp⟩, push hf hc p)) := isEndFrame_relabelIn_cylinder f hf hc
  rintro ⟨W, q, h₀, h₁, hq, rfl⟩
  refine ⟨fun _ => 1, fun _ _ => rfl, fun p₁ p₂ γ =>
    ⟨_, _, γ.map (push hf hc).continuous, fun t => isImageFrame_push hf hc _, ?_⟩⟩
  obtain ⟨a, b, γ', hγ', hv⟩ := h₀ p₁ p₂ γ
  have ha : a = cylinderFrame _ (⟨0, by simp⟩, push hf hc p₁) := by
    have := hγ' 0; rw [γ.source, γ'.source] at this; exact this.eq (key _)
  have hb : b = cylinderFrame _ (⟨0, by simp⟩, push hf hc p₂) := by
    have := hγ' 1; rw [γ.target, γ'.target] at this; exact this.eq (key _)
  subst ha hb
  rw [one_mul, mul_one, ← hv]
  exact (q.transport.toFun_congr γ' _ fun t => IsEndFrame.eq (hγ' t) (key (γ t))).trans
    (hq.toFun_cylinderFrame (γ.map (push hf hc).continuous)
      (Path.refl (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)))

/-- A mapping cylinder with data of a diffeomorphism other than the identity: the exchange of the
two summands of `S ⊔ S`, which moves every point. -/
theorem exists_isMappingCylinder_sumComm_extended (S : ExtendedSpinSurface) :
    ∃ σ : RigidSpinStructure (S.toExtendedSurface.sum S.toExtendedSurface).surface.orientation,
      SpinSurface.IsSum S S σ ∧
        (∃ W : ExtendedSpinBordism ⟨S.toExtendedSurface.sum S.toExtendedSurface, σ⟩
            ⟨S.toExtendedSurface.sum S.toExtendedSurface, σ⟩,
          W.IsMappingCylinder
            (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface
              S.toExtendedSurface.surface)
            (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
              S.toExtendedSurface.surface)) ∧
        ∀ x, ClosedOrientedManifold.sumComm S.toExtendedSurface.surface
          S.toExtendedSurface.surface x ≠ x := by
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum S S
  exact ⟨σ, h, ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback _ _
    (h.isPullback_sumComm h), fun x => by rcases x with x | x <;> exact fun e => nomatch e⟩

/-- The exchange of two copies of a surface with two different spin structures has no mapping
cylinder from their union to itself: it does not carry the structure over. -/
theorem not_exists_isMappingCylinder_sumComm {A : ExtendedSurface}
    {σ τ : RigidSpinStructure A.surface.orientation} (hne : σ ≠ τ) {ρ}
    (h : SpinSurface.IsSum ⟨A, σ⟩ ⟨A, τ⟩ ρ) :
    ¬ ∃ W : ExtendedSpinBordism ⟨A.sum A, ρ⟩ ⟨A.sum A, ρ⟩,
      W.IsMappingCylinder (ClosedOrientedManifold.sumComm A.surface A.surface)
        (ClosedOrientedManifold.preserves_sumComm A.surface A.surface) := by
  intro hW
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 (ClosedOrientedManifold.sumComm A.surface A.surface) :=
    (ClosedOrientedManifold.sumComm A.surface A.surface).contMDiff.of_le (by simp)
  have l := Manifold.Orientation.preserves_inl A.surface.orientation A.surface.orientation
  have r := Manifold.Orientation.preserves_inr A.surface.orientation A.surface.orientation
  have hlr := h.1.comp_univ l (ClosedOrientedManifold.preserves_sumComm A.surface A.surface)
    ContMDiff.inl hc ((exists_isMappingCylinder_extended_iff _ _).1 hW)
  exact hne ((hlr.comap_eq r ContMDiff.inr).symm.trans (h.2.comap_eq r ContMDiff.inr))

/-- Two different structures that are isomorphic over the identity of a surface are joined by a
mapping cylinder, but by none with data: that picks the lift fixing the marks. -/
theorem exists_isMappingCylinder_only_without_data :
    ∃ S T : ExtendedSpinSurface, ∃ f hf,
      (∃ W : SpinBordism S.toSpinSurface T.toSpinSurface, W.IsMappingCylinder f hf) ∧
        ¬ ∃ W : ExtendedSpinBordism S T, W.IsMappingCylinder f hf := by
  obtain ⟨σ, σ', hiso, hne⟩ := exists_isomorphic_ne_flatTorus
  let A := extendedTorus _ (FlatTorus.windingClassOne_ne_zero ℝ)
  have hid := preserves_refl A.surface
  refine ⟨⟨A, σ'⟩, ⟨A, σ⟩, Diffeomorph.refl _ _ _, hid, ?_, fun hW => hne ?_⟩
  · exact (exists_isMappingCylinder_iff (S := ⟨A.surface, σ'⟩) (T := ⟨A.surface, σ⟩)
      (Diffeomorph.refl _ _ _) hid).2 hiso
  · exact ((RigidSpinStructure.isPullback_refl σ).comap_eq hid contMDiff_id).symm.trans
      (((exists_isMappingCylinder_extended_iff _ _).1 hW).comap_eq hid contMDiff_id)

/-- The mapping cylinder with data of the identity is the product cylinder. -/
theorem isMappingCylinder_refl_iff {S : ExtendedSpinSurface} (W : ExtendedSpinBordism S S)
    (hf : S.toExtendedSurface.surface.orientation.Preserves
      S.toExtendedSurface.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.toExtendedSurface.surface.carrier ∞)) :
    W.IsMappingCylinder (Diffeomorph.refl _ _ _) hf ↔ W.IsCylinder :=
  ExtendedSpinBordism.isCylinder_iff.symm

/-- Isotopic diffeomorphisms have one mapping cylinder up to diffeomorphisms fixing the ends. -/
theorem mk_eq_of_isotopic_mappingCylinder {S T : ExtendedSpinSurface}
    {F G : ClosedOrientedManifold.OrientedDiffeo S.toExtendedSurface.surface
      T.toExtendedSurface.surface}
    {W W' : ExtendedSpinBordism S T} (h : W.IsMappingCylinder F.1 F.2)
    (h' : W'.IsMappingCylinder G.1 G.2) (hi : F.Isotopic G) :
    Hom.mk W.toExtendedBordismB.toBordismB = Hom.mk W'.toExtendedBordismB.toBordismB :=
  h.mk_toBordismB_eq_of_isotopic h' hi

/-- An extended spin surface with points: the flat torus with a spin structure and a Lagrangian
subspace, which is not every subspace. -/
theorem exists_extendedSpinSurface_flatTorus :
    (∃ S : ExtendedSpinSurface, Nonempty S.toExtendedSurface.surface.carrier ∧
      S.toExtendedSurface.lagrangian ≠ ⊥) ∧ ¬ flatTorus.IsLagrangianB ⊥ := by
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  have h0 : ¬ flatTorus.IsLagrangianB ⊥ := not_isLagrangian_flatTorus_bot
  let T := extendedTorus _ (FlatTorus.windingClassOne_ne_zero ℝ)
  exact ⟨⟨⟨T, σ⟩, ⟨(0 : FlatTorus 2)⟩, fun e => h0 (e ▸ T.isLagrangian)⟩, h0⟩

/-- The identity of an extended spin surface has one representative: a mapping cylinder of the
identity exists and is a product cylinder of weight zero, unique up to an isomorphism relative
to the ends. -/
theorem existsUnique_isMappingCylinder_refl (S : ExtendedSpinSurface)
    (hf : S.toExtendedSurface.surface.orientation.Preserves
      S.toExtendedSurface.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.toExtendedSurface.surface.carrier ∞)) :
    (∃ W : ExtendedSpinBordism S S, W.IsMappingCylinder (Diffeomorph.refl _ _ _) hf) ∧
      ∀ (q q' : RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation)
        (h₀ h₁ h₀' h₁'),
        (⟨ExtendedBordismB.mappingCylinder (Diffeomorph.refl _ _ _) hf, q, h₀, h₁⟩ :
          ExtendedSpinBordism S S).IsMappingCylinder (Diffeomorph.refl _ _ _) hf →
        (⟨ExtendedBordismB.mappingCylinder (Diffeomorph.refl _ _ _) hf, q', h₀', h₁'⟩ :
          ExtendedSpinBordism S S).IsMappingCylinder (Diffeomorph.refl _ _ _) hf →
        q'.IsPullback id q (cylinder S.toExtendedSurface.surface).endFrames := by
  obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isCylinder S
  refine ⟨⟨W, (isMappingCylinder_refl_iff W hf).2 hW⟩, fun q q' h₀ h₁ h₀' h₁' h h' => ?_⟩
  obtain ⟨a, _, _, ha, e⟩ := h
  obtain ⟨a', _, _, ha', e'⟩ := h'
  cases e
  cases e'
  exact isPullback_id_of_isProductSpin ha ha'

/-! ### Units, products and the count of spin surfaces -/

/-- **The flat torus carries exactly four spin surfaces up to isomorphisms over the identity**, as
many as there are classes in its first cohomology mod 2: there are four of which no two are
joined by a mapping cylinder of the identity, and every spin surface on the torus is joined to
one of them. -/
theorem exists_four_spinSurface_flatTorus :
    ∃ S : Fin 4 → RigidSpinStructure flatTorus.orientation,
      ∀ hid : flatTorus.orientation.Preserves flatTorus.orientation
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞),
        (∀ i j, (∃ W : SpinBordism ⟨flatTorus, S i⟩ ⟨flatTorus, S j⟩,
            W.IsMappingCylinder (Diffeomorph.refl _ _ _) hid) → i = j) ∧
          ∀ σ : RigidSpinStructure flatTorus.orientation, ∃ i,
            ∃ W : SpinBordism ⟨flatTorus, σ⟩ ⟨flatTorus, S i⟩,
              W.IsMappingCylinder (Diffeomorph.refl _ _ _) hid := by
  have : ConnectedSpace flatTorus.carrier :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq flatTorus.orientation (by simp)
    (0 : FlatTorus 2)
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, by simp⟩
  have hcard : Nat.card (SpinStructureB flatTorus.orientation p₀) = 4 :=
    (Surface.SpinStructureSanity.card_spinStructure_eq_card_manifold_spinStructure i₀ p₀).symm.trans
      (Surface.SpinStructureSanity.card_spinStructure_torus _)
  have : Finite (SpinStructureB flatTorus.orientation p₀) :=
    Nat.finite_of_card_ne_zero (by omega)
  let e := Finite.equivFinOfCardEq hcard
  choose S hS using fun i => RigidSpinStructure.exists_spinStructure_eq (e.symm i)
  refine ⟨S, fun hid => ⟨fun i j hW => e.symm.injective ?_,
    fun σ => ⟨e (σ.spinStructure p₀), ?_⟩⟩⟩
  · rw [← hS i, ← hS j]
    exact (RigidSpinStructure.isPullback_id_empty_iff (p₀ := p₀) _ _).1
      ((exists_isMappingCylinder_iff (S := ⟨flatTorus, S i⟩) (T := ⟨flatTorus, S j⟩) _ hid).1 hW)
  · refine (exists_isMappingCylinder_iff (S := ⟨flatTorus, σ⟩) (T := ⟨flatTorus, _⟩) _ hid).2
      ((RigidSpinStructure.isPullback_id_empty_iff (p₀ := p₀) σ _).2 ?_)
    rw [hS, e.symm_apply_apply]

/-- **The disjoint union is associative**: the canonical diffeomorphism carries the sum bracketed
on the left exactly to the sum bracketed on the right. -/
theorem isPullback_sumAssoc_of_isSum {S S' S'' : ExtendedSpinSurface} {σ σ' ρ ρ'}
    (h : SpinSurface.IsSum S S' σ) (h' : SpinSurface.IsSum S' S'' σ')
    (k : SpinSurface.IsSum ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ S'' ρ)
    (k' : SpinSurface.IsSum S ⟨S'.toExtendedSurface.sum S''.toExtendedSurface, σ'⟩ ρ') :
    RigidSpinStructure.IsPullback ρ
      (M' := (S.toExtendedSurface.sum
        (S'.toExtendedSurface.sum S''.toExtendedSurface)).surface.carrier)
      (ClosedOrientedManifold.sumAssoc S.toExtendedSurface.surface S'.toExtendedSurface.surface
        S''.toExtendedSurface.surface) ρ' Set.univ :=
  SpinSurface.IsSum.isPullback_sumAssoc h h' k k'

/-- A spin surface need not be connected: the disjoint union of two spin tori is one, and so is
one with any Lagrangian subspace of that union. -/
theorem exists_not_preconnected :
    (∃ S : SpinSurface, ¬ PreconnectedSpace S.surface.carrier) ∧
      ∃ S : ExtendedSpinSurface, ¬ PreconnectedSpace S.toExtendedSurface.surface.carrier := by
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  let T : ExtendedSpinSurface :=
    ⟨extendedTorus _ (FlatTorus.windingClassOne_ne_zero ℝ), σ⟩
  obtain ⟨τ, -⟩ := SpinSurface.IsSum.exists_isSum T T
  have h : ¬ PreconnectedSpace (flatTorus.sum flatTorus).carrier := fun h => by
    have hne : (Set.range (Sum.inl : flatTorus.carrier → flatTorus.carrier ⊕ flatTorus.carrier))
        = Set.univ :=
      h.isPreconnected_univ.subset_isClopen isClopen_range_inl
        ⟨Sum.inl (0 : FlatTorus 2), trivial, Set.mem_range_self _⟩ |>.antisymm' (Set.subset_univ _)
    obtain ⟨x, hx⟩ := hne.ge (Set.mem_univ (Sum.inr (0 : FlatTorus 2)))
    cases hx
  exact ⟨⟨⟨flatTorus.sum flatTorus, τ⟩, h⟩,
    ⟨T.toExtendedSurface.sum T.toExtendedSurface, τ⟩, h⟩

/-- The Lagrangian subspace is a datum of its own: one spin torus underlies two different
extended spin surfaces. -/
theorem exists_ne_toSpinSurface_eq :
    ∃ S S' : ExtendedSpinSurface, S ≠ S' ∧ S.toSpinSurface = S'.toSpinSurface := by
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  have key : ∀ (S : SpinSurface) {L L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
      (hL : S.surface.IsLagrangianB L) (hL' : S.surface.IsLagrangianB L'), L ≠ L' →
      ∃ E E' : ExtendedSpinSurface, E ≠ E' ∧ E.toSpinSurface = E'.toSpinSurface := by
    rintro ⟨M, τ⟩ L L' hL hL' hne
    refine ⟨⟨⟨M, L, hL⟩, τ⟩, ⟨⟨M, L', hL'⟩, τ⟩, fun h => hne ?_, rfl⟩
    injection h with h₁
    injection h₁ with h₂ h₃
  exact key ⟨flatTorus, σ⟩
    (isLagrangian_flatTorus_span_singleton (FlatTorus.windingClassOne_ne_zero ℝ))
    (isLagrangian_flatTorus_span_singleton (FlatTorus.windingClassTwo_ne_zero ℝ))
    extendedTorus_lagrangian_ne

/-- Every closed surface has a Lagrangian subspace: one of the largest subspaces on which its
intersection form vanishes. -/
theorem exists_isLagrangianB (M : ClosedOrientedManifold 2) :
    ∃ L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1), M.IsLagrangianB L := by
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing M
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  obtain ⟨L, hL, hmax⟩ := (wellFounded_gt
    (α := Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))).has_min
    {L | ∀ a ∈ L, ∀ b ∈ L, β a b = 0} ⟨⊥, fun a ha b _ => by
      rw [(Submodule.mem_bot ℝ).1 ha, map_zero, LinearMap.zero_apply]⟩
  refine ⟨L, β, hβ, hL, fun L' hle hL' => ?_⟩
  rcases hle.eq_or_lt with e | hlt
  · exact e.ge
  · exact absurd hlt (hmax L' hL')

/-- **Every spin surface is that of an extended spin surface**: a closed surface has a Lagrangian
subspace. -/
theorem exists_toSpinSurface_eq (S : SpinSurface) :
    ∃ E : ExtendedSpinSurface, E.toSpinSurface = S := by
  obtain ⟨L, hL⟩ := exists_isLagrangianB S.surface
  exact ⟨⟨⟨S.surface, L, hL⟩, S.spin⟩, rfl⟩

/-- **The Lagrangian subspaces play no part in a sum**: it is a relation of the two spin
surfaces and a spin structure on their disjoint union, whatever the Lagrangian subspaces. -/
theorem isSum_congr_lagrangian (S S' : SpinSurface)
    {L M : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    {L' M' : Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}
    (hL : S.surface.IsLagrangianB L) (hM : S.surface.IsLagrangianB M)
    (hL' : S'.surface.IsLagrangianB L') (hM' : S'.surface.IsLagrangianB M')
    (σ : RigidSpinStructure (S.surface.sum S'.surface).orientation) :
    SpinSurface.IsSum ⟨⟨S.surface, L, hL⟩, S.spin⟩ ⟨⟨S'.surface, L', hL'⟩, S'.spin⟩ σ ↔
      SpinSurface.IsSum ⟨⟨S.surface, M, hM⟩, S.spin⟩ ⟨⟨S'.surface, M', hM'⟩, S'.spin⟩ σ :=
  Iff.rfl

/-- So the disjoint union is defined on all spin surfaces: two of them have one sum, the same
for all choices of Lagrangian subspaces. -/
theorem existsUnique_isSum_spinSurface (S S' : SpinSurface) :
    ∃! σ : RigidSpinStructure (S.surface.sum S'.surface).orientation,
      ∀ (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
        (L' : Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1))
        (hL : S.surface.IsLagrangianB L) (hL' : S'.surface.IsLagrangianB L'),
        SpinSurface.IsSum ⟨⟨S.surface, L, hL⟩, S.spin⟩ ⟨⟨S'.surface, L', hL'⟩, S'.spin⟩ σ := by
  obtain ⟨L, hL⟩ := exists_isLagrangianB S.surface
  obtain ⟨L', hL'⟩ := exists_isLagrangianB S'.surface
  obtain ⟨σ, h, hu⟩ := existsUnique_isSum ⟨⟨S.surface, L, hL⟩, S.spin⟩
    ⟨⟨S'.surface, L', hL'⟩, S'.spin⟩
  exact ⟨σ, fun M M' hM hM' => (isSum_congr_lagrangian S S' hL hM hL' hM' σ).1 h,
    fun τ hτ => hu τ (hτ L L' hL hL')⟩

/-- **The empty extended spin surface is a unit**: the canonical diffeomorphisms of `S ⊔ ∅` and
`∅ ⊔ S` onto `S` preserve orientations, carry the Lagrangian subspace to that of `S`, and carry
the spin structure of the sum exactly to that of `S`. -/
theorem exists_unit_iso (S : ExtendedSpinSurface) :
    (∃ σ, SpinSurface.IsSum S ExtendedSpinSurface.empty σ ∧
      ∃ f : (S.toExtendedSurface.sum ExtendedSpinSurface.empty.toExtendedSurface).surface.carrier
          ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.toExtendedSurface.surface.carrier,
        (S.toExtendedSurface.sum
            ExtendedSpinSurface.empty.toExtendedSurface).surface.orientation.Preserves
          S.toExtendedSurface.surface.orientation f ∧
        (S.toExtendedSurface.sum ExtendedSpinSurface.empty.toExtendedSurface).lagrangian.comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.toExtendedSurface.lagrangian ∧
        σ.IsPullback f S.spin Set.univ) ∧
    ∃ σ, SpinSurface.IsSum ExtendedSpinSurface.empty S σ ∧
      ∃ f : (ExtendedSpinSurface.empty.toExtendedSurface.sum S.toExtendedSurface).surface.carrier
          ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.toExtendedSurface.surface.carrier,
        (ExtendedSpinSurface.empty.toExtendedSurface.sum
            S.toExtendedSurface).surface.orientation.Preserves
          S.toExtendedSurface.surface.orientation f ∧
        (ExtendedSpinSurface.empty.toExtendedSurface.sum S.toExtendedSurface).lagrangian.comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.toExtendedSurface.lagrangian ∧
        σ.IsPullback f S.spin Set.univ := by
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum S ExtendedSpinSurface.empty
  obtain ⟨τ, h'⟩ := SpinSurface.IsSum.exists_isSum ExtendedSpinSurface.empty S
  exact ⟨⟨σ, h, _, ClosedOrientedManifold.preserves_sumEmpty _,
      sumLagrangian_comap_sumEmpty _, h.isPullback_sumEmpty⟩,
    τ, h', _, ClosedOrientedManifold.preserves_emptySum _,
      sumLagrangian_comap_emptySum _, h'.isPullback_emptySum⟩

/-- **The empty spin surface is a unit for the disjoint union of spin surfaces**: a spin structure
on `S ⊔ ∅` that restricts to that of `S` exists, and a diffeomorphism of `S ⊔ ∅` onto `S` preserves
orientations and carries it exactly to the spin structure of `S`. -/
theorem exists_unit_iso_spinSurface (S : SpinSurface) :
    ∃ (σ : RigidSpinStructure (S.surface.sum SpinSurface.empty.surface).orientation)
      (f : (S.surface.sum SpinSurface.empty.surface).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier),
      S.spin.IsPullback (M' := (S.surface.sum SpinSurface.empty.surface).carrier) Sum.inl σ
          Set.univ ∧
        (S.surface.sum SpinSurface.empty.surface).orientation.Preserves S.surface.orientation f ∧
        σ.IsPullback f S.spin Set.univ := by
  obtain ⟨L, hL⟩ := exists_isLagrangianB S.surface
  obtain ⟨⟨σ, h, f, hf, -, hσ⟩, -⟩ := exists_unit_iso ⟨⟨S.surface, L, hL⟩, S.spin⟩
  exact ⟨σ, f, h.1, hf, hσ⟩

/-- **Only surfaces without points are units**: the disjoint union of a spin surface `U` with every
spin surface is diffeomorphic to that surface exactly when `U` is diffeomorphic to the empty spin
surface. -/
theorem forall_sum_iso_iff (U : SpinSurface) :
    (∀ S : SpinSurface,
        Nonempty ((S.surface.sum U.surface).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)) ↔
      Nonempty (U.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ SpinSurface.empty.surface.carrier) := by
  have hE : IsEmpty SpinSurface.empty.surface.carrier := isEmpty_empty.1
  constructor
  · intro h
    obtain ⟨⟨_, σ⟩, rfl, -⟩ := exists_spinTorus
    obtain ⟨f⟩ := h ⟨flatTorus, σ⟩
    have hU : IsEmpty U.surface.carrier := ⟨fun u => by
      have hc : PreconnectedSpace (flatTorus.sum U.surface).carrier :=
        have : PreconnectedSpace flatTorus.carrier :=
          inferInstanceAs (PreconnectedSpace (UnitAddTorus (Fin 2)))
        f.symm.toHomeomorph.surjective.denseRange.preconnectedSpace f.symm.continuous
      obtain ⟨x, hx⟩ := (hc.isPreconnected_univ.subset_isClopen isClopen_range_inl
        ⟨Sum.inl (0 : FlatTorus 2), trivial, Set.mem_range_self _⟩) (Set.mem_univ (Sum.inr u))
      cases hx⟩
    exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  · rintro ⟨e⟩ S
    obtain ⟨σ, f, -⟩ := exists_unit_iso_spinSurface S
    exact ⟨(Diffeomorph.sumCongr (Diffeomorph.refl _ _ _) e).trans f⟩

/-- The empty extended spin surface has no points, and no other extended spin surface is on the
empty surface. -/
theorem existsUnique_extendedSpinSurface_empty :
    IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier ∧
      ∀ S : ExtendedSpinSurface, S.toExtendedSurface.surface = ClosedOrientedManifold.empty 2 →
        S = ExtendedSpinSurface.empty := by
  refine ⟨ExtendedSurface.isEmpty_surface_empty, ?_⟩
  rintro ⟨⟨M, L, hL⟩, σ⟩ h
  obtain rfl : M = ClosedOrientedManifold.empty 2 := h
  have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := ExtendedSurface.isEmpty_surface_empty
  have := subsingleton_singularCohomology_one_of_isEmpty (ClosedOrientedManifold.empty 2)
  obtain rfl : L = ⊥ := Subsingleton.elim _ _
  exact congrArg (ExtendedSpinSurface.mk _) (RigidSpinStructure.eq_of_isEmpty σ _)

/-! ### The weights of gluings -/

/-- Two extended spin bordisms with a common surface have a gluing. -/
theorem exists_isGluing_extended {S S' S'' : ExtendedSpinSurface} (W₁ : ExtendedSpinBordism S S')
    (W₂ : ExtendedSpinBordism S' S'') :
    ∃ (X : ExtendedSpinBordism S S'') (j₁ : _) (j₂ : _), W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁.toSpinBordism W₂.toSpinBordism
  obtain ⟨n, hn, -⟩ := existsUnique_isGluing_of_plain W₁ W₂ X hX
  exact ⟨.ofSpinBordism X n, j₁, j₂, hn⟩

/-- The bordism of a product cylinder with data is the cylinder. -/
theorem toBordismB_eq_of_isCylinder {S : ExtendedSpinSurface} {W : ExtendedSpinBordism S S}
    (h : W.IsCylinder) :
    W.toExtendedBordismB.toBordismB = cylinder S.toExtendedSurface.surface := by
  obtain ⟨-, q, h₀, h₁, -, e⟩ := h
  exact congrArg (fun V : SpinBordism S.toSpinSurface S.toSpinSurface => V.toBordismB) e

/-- **The identity law for weights**: gluing a product cylinder on at either end changes no
weight. -/
theorem weight_eq_of_isGluing_isCylinder {S T : ExtendedSpinSurface}
    {W X : ExtendedSpinBordism S T} :
    (∀ {C : ExtendedSpinBordism T T} {j₁ j₂}, C.IsCylinder → W.IsGluing C X j₁ j₂ →
      X.toExtendedBordismB.weight = W.toExtendedBordismB.weight) ∧
    ∀ {C : ExtendedSpinBordism S S} {j₁ j₂}, C.IsCylinder → C.IsGluing W X j₁ j₂ →
      X.toExtendedBordismB.weight = W.toExtendedBordismB.weight := by
  constructor <;> intro C j₁ j₂ hC h
  · rw [h.1.weight_eq_add_of_pullLagrangian_eq
      (by rw [toBordismB_eq_of_isCylinder hC, cylinder_pullLagrangian]), hC.1, add_zero]
  · rw [h.1.weight_eq_add_of_pushLagrangian_eq
      (by rw [toBordismB_eq_of_isCylinder hC, cylinder_pushLagrangian]), hC.1, zero_add]

/-- Every extended spin bordism has such a gluing, so the weight `0` is the only one a unit can
have. -/
theorem exists_isGluing_isCylinder {S T : ExtendedSpinSurface} (W : ExtendedSpinBordism S T) :
    ∃ (C : ExtendedSpinBordism T T) (X : ExtendedSpinBordism S T) (j₁ : _) (j₂ : _),
      C.IsCylinder ∧ W.IsGluing C X j₁ j₂ ∧
        X.toExtendedBordismB.weight = W.toExtendedBordismB.weight := by
  obtain ⟨C, hC⟩ := ExtendedSpinBordism.exists_isCylinder T
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing_extended W C
  exact ⟨C, X, j₁, j₂, hC, h, weight_eq_of_isGluing_isCylinder.1 hC h⟩

/-- Over one spin surface there are spin bordisms with the cylinder as bordism, the weight `n`,
and any two Lagrangian subspaces at the ends. -/
theorem exists_toExtendedBordismB_eq (M : ClosedOrientedManifold 2)
    (σ : RigidSpinStructure M.orientation)
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    (hL : M.IsLagrangianB L) (hL' : M.IsLagrangianB L') (n : ℤ) :
    ∃ W : ExtendedSpinBordism ⟨⟨M, L, hL⟩, σ⟩ ⟨⟨M, L', hL'⟩, σ⟩,
      W.toExtendedBordismB = ⟨cylinder M, n⟩ := by
  obtain ⟨q, hq⟩ := exists_isProductSpin σ
  exact ⟨⟨⟨cylinder M, n⟩, q, hq.isSpinRestriction_inCollar, hq.isSpinRestriction_outCollar⟩, rfl⟩

open Manifold.FlatTorus in
/-- **A gluing of spin bordisms with a non-zero correction.**  Over a spin torus with the lines
of the first winding class, of the second and of their sum, the two cylinders of weight `0`
between successive lines glue with the weight `1`: the sign of the Maslov term and the order of
its arguments are fixed. -/
theorem exists_isGluing_weight_one_flatTorus :
    ∃ (σ : RigidSpinStructure flatTorus.orientation)
      (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1))
      (hL₁ : flatTorus.IsLagrangianB L₁) (hL₂ : flatTorus.IsLagrangianB L₂)
      (hL₃ : flatTorus.IsLagrangianB L₃)
      (W₁ : ExtendedSpinBordism ⟨⟨flatTorus, L₁, hL₁⟩, σ⟩ ⟨⟨flatTorus, L₂, hL₂⟩, σ⟩)
      (W₂ : ExtendedSpinBordism ⟨⟨flatTorus, L₂, hL₂⟩, σ⟩ ⟨⟨flatTorus, L₃, hL₃⟩, σ⟩)
      (X : ExtendedSpinBordism ⟨⟨flatTorus, L₁, hL₁⟩, σ⟩ ⟨⟨flatTorus, L₃, hL₃⟩, σ⟩)
      (j₁ : _) (j₂ : _),
      L₁ = Submodule.span ℝ {windingClassOne ℝ} ∧ L₂ = Submodule.span ℝ {windingClassTwo ℝ} ∧
        L₃ = Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} ∧
        W₁.toExtendedBordismB = ⟨cylinder flatTorus, 0⟩ ∧
        W₂.toExtendedBordismB = ⟨cylinder flatTorus, 0⟩ ∧
        W₁.IsGluing W₂ X j₁ j₂ ∧ X.toExtendedBordismB.weight = 1 := by
  obtain ⟨σ⟩ := Manifold.FlatTorus.nonempty_rigidSpinStructure
  obtain ⟨W₁, e₁⟩ := exists_toExtendedBordismB_eq flatTorus σ
    (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
    (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ)) 0
  obtain ⟨W₂, e₂⟩ := exists_toExtendedBordismB_eq flatTorus σ
    (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
    (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero) 0
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing_extended W₁ W₂
  refine ⟨σ, _, _, _, _, _, _, W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, e₁, e₂, h, ?_⟩
  obtain ⟨B₁, q₁, r₁, r₁'⟩ := W₁
  obtain ⟨B₂, q₂, r₂, r₂'⟩ := W₂
  subst e₁ e₂
  exact h.1.weight_eq_one_of_cylinder_flatTorus.1

/-- **Associativity of weights.**  Three composable spin bordisms, of any weights, give one
weight when glued in either bracketing: the correction term satisfies the cocycle law, which a
correction with other Lagrangian subspaces would not. -/
theorem weight_assoc {R S T U : ExtendedSpinSurface} {A : ExtendedSpinBordism R S}
    {B : ExtendedSpinBordism S T} {C : ExtendedSpinBordism T U} {AB : ExtendedSpinBordism R T}
    {BC : ExtendedSpinBordism S U} {X Y : ExtendedSpinBordism R U} {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂}
    (hAB : A.IsGluing B AB a₁ a₂) (hX : AB.IsGluing C X b₁ b₂)
    (hBC : B.IsGluing C BC c₁ c₂) (hY : A.IsGluing BC Y d₁ d₂) :
    X.toExtendedBordismB.weight = Y.toExtendedBordismB.weight :=
  (hAB.1.assoc hBC.1 hX.1).weight_eq_weight hY.1

end BordismB.SpinBordismSanity

end
