/-
The cylinder of the identity of a spin surface and the identity.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderTracks
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ProductCylinder
import Canon.Lemmas.Manifold.FrameVectorHomotopy

/-!
# The cylinder of the identity

The tracks of the cylinder of the identity and the vertical frames lie over one reparametrised
segment and differ in the vector along the segment only, so they are homotopic relative to their
ends.  Hence the cylinder of the identity is the identity of the spin surface.

## Main results

* `Canon.SpinLinkedBordism.idCylinder_isEquivalent_cylinder`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type*} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W : Type*} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  {oR : Orientation I R} {oP : Orientation J P} {o : Orientation L W}

/-- The later vectors of a carried product frame are those of the second frame, carried by the
restriction of the map to the slice. -/
theorem vec_pushMap_prodMap_inr {f : R × P → W} (hf : (oR.prod oP).Preserves o f)
    (hc : ContMDiff (I.prod J) L 1 f) (h : finrank ℝ (E × F) = finrank ℝ D)
    (a : OrientedFrameBundle oR) (p : OrientedFrameBundle oP) (i : Fin (finrank ℝ F)) :
    (pushMap hf hc h (prodMap oR oP (a, p))).1.2
        (Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inr i))) =
      tangentMap J L (fun x => f (a.1.1, x)) (p.1.2 i) := by
  obtain ⟨c, -, hv⟩ := p.2
  show tangentMap (I.prod J) L f ((equivTangentBundleProd I R J P).symm
    (Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _))) = _
  simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply, Sum.elim_inr]
  refine Eq.trans ?_ (tangentMap_comp_at (g := f) (f := fun x => (a.1.1, x)) (p.1.2 i)
    (hc.mdifferentiable one_ne_zero _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).symm
  rw [tangentMap_prod_right, hv i]
  rfl

end Manifold.OrientedFrameBundle

namespace Canon.SpinLinkedBordism

open LinkedBordism (unitCylinder verticalFreeFrame)

variable (S : BordismB.ExtendedSpinSurface)

/-- The identity diffeomorphism of a spin surface. -/
abbrev idMap := Diffeomorph.refl (𝓡 2) S.toExtendedSurface.surface.carrier ∞

/-- It preserves the orientation. -/
theorem preserves_idMap : S.toExtendedSurface.surface.orientation.Preserves
    S.toExtendedSurface.surface.orientation (idMap S) :=
  _root_.Manifold.Orientation.preserves_diffeomorph_refl _

/-- The reparametrisation of the segment in the tracks. -/
abbrev trackTime : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := BordismB.intervalReparam

/-- The tracks and the vertical frames, over the whole cylinder, agree off the first vector and
are homotopic relative to the ends. -/
theorem homotopicRel_track (p : _root_.Manifold.OrientedFrameBundle
      S.toExtendedSurface.surface.orientation) :
    ((track (idMap S) (preserves_idMap S)).comp ⟨fun t => (t, p), continuous_id.prodMk continuous_const⟩).HomotopicRel
      ((verticalFreeFrame S.toExtendedSurface).comp ⟨fun t => (trackTime t, p),
        BordismB.intervalReparam.continuous.prodMk continuous_const⟩)
      ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set (Icc (0 : ℝ) 1)) := by
  let P := S.toExtendedSurface.surface
  let M₀ := unitCylinder S.toExtendedSurface
  let pv := push (M₀.bordism.orientationB.restrictOpens_preserves M₀.linkFree)
    (contMDiff_subtype_val (n := 1) (U := M₀.linkFree))
  -- both families, in the whole cylinder
  let f : Icc (0 : ℝ) 1 × P.carrier → M₀.bordism.carrier := fun z =>
    (freeCopyInv (idMap S) (preserves_idMap S) ((BordismB.cylinderDiffeomorph P).symm z)).1
  have hfc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) 1 f :=
    (contMDiff_subtype_val (n := 1)).comp ((contMDiff_freeCopyInv (idMap S) (preserves_idMap S)).comp
      ((BordismB.cylinderDiffeomorph P).symm.contMDiff.of_le (by simp)))
  have hfP : ((_root_.Manifold.Orientation.icc (0 : ℝ) 1).prod P.orientation).Preserves
      M₀.bordism.orientationB f := fun z =>
    (M₀.bordism.orientationB.restrictOpens_preserves M₀.linkFree _).comp
      ((preserves_freeCopyInv (idMap S) (preserves_idMap S) _).comp (BordismB.preserves_cylinderDiffeomorph_symm P z)
        ((contMDiff_freeCopyInv (idMap S) (preserves_idMap S)).mdifferentiable one_ne_zero _)
        ((BordismB.cylinderDiffeomorph P).symm.mdifferentiable (by simp) _))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((contMDiff_freeCopyInv (idMap S) (preserves_idMap S)).comp
        ((BordismB.cylinderDiffeomorph P).symm.contMDiff.of_le (by simp))).mdifferentiable
          one_ne_zero _)
  have hA : ∀ t, pv (track (idMap S) (preserves_idMap S) (t, p)) =
      pushMap hfP hfc Bordism.finrank_collar_eq
        (prodMap _ P.orientation (_root_.Manifold.unitFrame t, p)) := fun t => by
    refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    show tangentMap _ _ Subtype.val (tangentMap _ _ (freeCopyInv (idMap S) (preserves_idMap S))
      (tangentMap _ _ (BordismB.cylinderDiffeomorph P).symm _)) = _
    rw [← tangentMap_comp_at _ ((contMDiff_freeCopyInv (idMap S) (preserves_idMap S)).mdifferentiable one_ne_zero _)
      ((BordismB.cylinderDiffeomorph P).symm.mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((contMDiff_freeCopyInv (idMap S) (preserves_idMap S)).comp
        ((BordismB.cylinderDiffeomorph P).symm.contMDiff.of_le (by simp))).mdifferentiable
          one_ne_zero _)]
    rfl
  have hf : ∀ t x, f (t, x) = (x, trackTime t) := fun t x =>
    congrArg (fun w : Icc (0 : ℝ) 1 × P.carrier => (w.2, trackTime w.1))
      ((BordismB.cylinderDiffeomorph P).apply_symm_apply (t, x))
  -- the ends of the reparametrisation
  have hend : ∀ (t : Icc (0 : ℝ) 1), track (idMap S) (preserves_idMap S) (t, p) =
      verticalFreeFrame S.toExtendedSurface (t, p) → trackTime t = t := fun t h => by
    have e : f (t, p.1.1) = (p.1.1, t) :=
      (congrArg (fun a => proj a) (hA t)).symm.trans ((congrArg (fun a => proj (pv a)) h).trans
        ((congrArg proj (push_toPart (BordismB.verticalFrame P) _ (t, p))).trans
          (BordismB.proj_verticalFrame P (t, p))))
    exact congrArg Prod.snd ((hf t p.1.1).symm.trans e)
  have hpid : push (preserves_idMap S) (((idMap S)).contMDiff.of_le (by simp)) p = p :=
    push_id _ _ p
  have h0 : track (idMap S) (preserves_idMap S) (⟨0, by simp⟩, p) =
      verticalFreeFrame S.toExtendedSurface (⟨0, by simp⟩, p) := by
    have := track_zero (idMap S) (preserves_idMap S) p
    rw [hpid] at this
    exact this.trans (LinkedBordism.inFreeFrame_unitCylinder S.toExtendedSurface p)
  have h1 : track (idMap S) (preserves_idMap S) (⟨1, by simp⟩, p) =
      verticalFreeFrame S.toExtendedSurface (⟨1, by simp⟩, p) :=
    (track_one (idMap S) (preserves_idMap S) p).trans (LinkedBordism.outFreeFrame_unitCylinder S.toExtendedSurface p)
  let a : C(Icc (0 : ℝ) 1, _root_.Manifold.OrientedFrameBundle M₀.bordism.orientationB) :=
    pv.comp ((track (idMap S) (preserves_idMap S)).comp ⟨fun t => (t, p), continuous_id.prodMk continuous_const⟩)
  let b : C(Icc (0 : ℝ) 1, _root_.Manifold.OrientedFrameBundle M₀.bordism.orientationB) :=
    (BordismB.verticalFrame P).comp ⟨fun t => (trackTime t, p),
      BordismB.intervalReparam.continuous.prodMk continuous_const⟩
  let k₀ := Fin.cast Bordism.finrank_collar_eq (_root_.Orientation.finSumFinrankEquiv ℝ
    (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) (Sum.inl ⟨0, by simp⟩))
  have hab : a.HomotopicRel b ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set (Icc (0 : ℝ) 1)) := by
    refine homotopicRel_of_eq_off a b k₀ (fun t => ?_) (fun t k hk => ?_) ?_
    · exact (congrArg (fun q => proj q) (hA t)).trans (hf t p.1.1)
    · obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 2))).surjective (Fin.cast Bordism.finrank_collar_eq.symm k)
      have hk' : k = Fin.cast Bordism.finrank_collar_eq (_root_.Orientation.finSumFinrankEquiv ℝ
          (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) l) := by
        rw [hl]; simp
      subst hk'
      cases l with
      | inl i =>
        refine (hk ?_).elim
        obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
        rfl
      | inr i =>
        show (pv (track (idMap S) (preserves_idMap S) (t, p))).1.2 _ = (BordismB.verticalFrame P (trackTime t, p)).1.2 _
        rw [hA t]
        refine (vec_pushMap_prodMap_inr hfP hfc _ _ p i).trans (Eq.trans ?_
          (vec_pushMap_prodMap_inr (BordismB.preserves_swap_cylinder P)
            (contMDiff_snd.prodMk contMDiff_fst) _
            (_root_.Manifold.unitFrame (trackTime t)) p i).symm)
        exact congrArg (fun F => tangentMap (𝓡 2) (collarModel 2) F (p.1.2 i))
          (funext (hf t))
    · rintro t (rfl | rfl)
      · refine (congrArg pv h0).trans ((push_toPart (BordismB.verticalFrame P) _ _).trans ?_)
        exact congrArg (fun s => BordismB.verticalFrame P (s, p)) (hend _ h0).symm
      · refine (congrArg pv h1).trans ((push_toPart (BordismB.verticalFrame P) _ _).trans ?_)
        exact congrArg (fun s => BordismB.verticalFrame P (s, p)) (hend _ h1).symm
  -- back on the complement of the empty link
  let back := toPart (U := M₀.linkFree)
    (ContinuousMap.id (_root_.Manifold.OrientedFrameBundle M₀.bordism.orientationB))
    fun _ => LinkedBordism.mem_linkFree_unitCylinder S.toExtendedSurface _
  have hback : ∀ q, back (pv q) = q := fun q =>
    (isEmbedding_push_val _ M₀.linkFree).injective (push_toPart (ContinuousMap.id _) _ (pv q))
  have ea : (track (idMap S) (preserves_idMap S)).comp
      ⟨fun t => (t, p), continuous_id.prodMk continuous_const⟩ = back.comp a :=
    ContinuousMap.ext fun t => (hback _).symm
  have eb : (verticalFreeFrame S.toExtendedSurface).comp ⟨fun t => (trackTime t, p),
      BordismB.intervalReparam.continuous.prodMk continuous_const⟩ = back.comp b :=
    ContinuousMap.ext fun t => (hback _).symm.trans (congrArg back
      (push_toPart (BordismB.verticalFrame P)
        (fun _ => LinkedBordism.mem_linkFree_unitCylinder S.toExtendedSurface _) (trackTime t, p)))
  rw [ea, eb]
  exact hab.comp_continuousMap back

/-- The identity is trivial along the whole tracks of the cylinder of the identity. -/
theorem idCylinder_toFun_track (p : _root_.Manifold.OrientedFrameBundle
      S.toExtendedSurface.surface.orientation) :
    (idCylinder S).spin.transport.toFun (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map
      (track (idMap S) (preserves_idMap S)).continuous) = 1 := by
  have hP : IsProductCylinder (idCylinder S).spin := isProductCylinder_idCylinder S
  obtain ⟨H⟩ := homotopicRel_track S p
  have hk : ∀ t, t ∈ ({⟨0, by simp⟩, ⟨1, by simp⟩} : Set (Icc (0 : ℝ) 1)) →
      track (idMap S) (preserves_idMap S) (t, p) = verticalFreeFrame S.toExtendedSurface (trackTime t, p) :=
    fun t ht => H.fst_eq_snd ht
  let γ₁ : Path (track (idMap S) (preserves_idMap S) (⟨0, by simp⟩, p)) (track (idMap S) (preserves_idMap S) (⟨1, by simp⟩, p)) :=
    ⟨(track (idMap S) (preserves_idMap S)).comp ⟨fun t => (t, p), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let γ₂ : Path (track (idMap S) (preserves_idMap S) (⟨0, by simp⟩, p)) (track (idMap S) (preserves_idMap S) (⟨1, by simp⟩, p)) :=
    ⟨(verticalFreeFrame S.toExtendedSurface).comp ⟨fun t => (trackTime t, p),
      BordismB.intervalReparam.continuous.prodMk continuous_const⟩,
      (hk _ (Or.inl rfl)).symm, (hk _ (Or.inr rfl)).symm⟩
  have hh : γ₁.Homotopic γ₂ := ⟨H⟩
  refine ((idCylinder S).spin.transport.toFun_congr _ γ₁ fun s => congrArg (fun t => track (idMap S) (preserves_idMap S) (t, p))
    (Subtype.ext (by simp [timeToOne]))).trans ?_
  rw [(idCylinder S).spin.transport.map_homotopic hh]
  let θ : Path (trackTime ⟨0, by simp⟩) (trackTime ⟨1, by simp⟩) :=
    ⟨⟨trackTime, BordismB.intervalReparam.continuous⟩, rfl, rfl⟩
  refine ((idCylinder S).spin.transport.toFun_congr γ₂ ((θ.prod (Path.refl p)).map
    (verticalFreeFrame S.toExtendedSurface).continuous) fun s => rfl).trans ?_
  refine (congrArg (fun T : PathTransport _ ℤˣ => T.toFun (θ.prod (Path.refl p))) hP).trans ?_
  exact (S.spin.transport.toFun_congr _ (Path.refl p) fun _ => rfl).trans
    (PathTransport.map_refl _ _)

/-- **The cylinder of the identity is the identity.** -/
theorem idCylinder_isEquivalent_cylinder
    (hσ : S.spin.transport.comap (push (preserves_idMap S) (((idMap S)).contMDiff.of_le (by simp))) = S.spin.transport) :
    (idCylinder S).IsEquivalent (cylinder (idMap S) (preserves_idMap S) hσ) := by
  let q : _root_.Manifold.RigidSpinStructure (plainCylinder (idMap S) (preserves_idMap S)).freeOrientation :=
    (idCylinder S).spin
  refine ⟨rfl, Diffeomorph.refl _ _ _, fun _ hx => hx, _root_.Manifold.Orientation.Preserves.id _,
    fun _ => .rfl, fun _ => .rfl, ?_, ?_⟩
  · show tangentMap (collarModel 2) (collarModel 2) id '' (plainCylinder (idMap S)
      (preserves_idMap S)).link.support =
      (plainCylinder (idMap S) (preserves_idMap S)).link.support
    rw [tangentMap_id, image_id]
  · exact isPullback_id_of_track (q := (cylinder (idMap S) (preserves_idMap S) hσ).spin) (q' := q)
      (idMap S) (preserves_idMap S) (cylinder (idMap S) (preserves_idMap S) hσ).restricts_out
      (idCylinder S).restricts_out (cylinder_toFun_track_refl _ _ hσ) (idCylinder_toFun_track S)

end Canon.SpinLinkedBordism

end
