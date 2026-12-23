/-
The classes of spin structures in rigid form on an embedded closed manifold.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.TransportHom
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Twisted
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Parities
import Canon.Bridge.Proofs.Spin.Frames
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph

/-!
# Classes of spin structures in rigid form

Let a manifold be embedded in another by a local diffeomorphism that keeps orientations.  A spin
structure in rigid form on an open part of the ambient manifold gives, on the frames of the points
that go into the part, the class whose value on a closed curve of frames is the transport around
the curve carried along.  It has the value one on turns, and it is twisted at the points that go to
twisted points.

## Main definitions

* `Canon.SpinModular.IsStructureClass q f s`: the class `s` is that of the structure `q` along `f`.

## Main results

* `Canon.SpinModular.exists_carriedFrames`: the frames carried along.
* `Canon.SpinModular.existsUnique_isStructureClass`
* `Canon.SpinModular.IsStructureClass.hasTurnValue`, `IsStructureClass.isTwistedClass`
-/

noncomputable section

open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue)
open _root_.Manifold.OrientedFrameBundle (toPart push pushMap otherHomeomorph proj)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {X : Set M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o' : _root_.Manifold.Orientation I W} {V : Opens W} {f : M → W}

/-- The frame `p` of the part `V` is the frame `e` carried along `f`. -/
def IsCarriedFrame (f : M → W) (e : PositiveFrames o 3)
    (p : _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)) : Prop :=
  ∀ (i : Fin (finrank ℝ E)) (j : Fin 3), (i : ℕ) = j →
    tangentMap I I (Subtype.val : V → W) (p.1.2 i) = tangentMap (𝓡 3) I f (e.1 j)

/-- The value of the class `s` on a closed curve of frames is, modulo two, the transport of `q`
around the curve carried along `f`. -/
def IsStructureClass (q : _root_.Manifold.RigidSpinStructure (o'.restrictOpens V)) (f : M → W)
    (s : OffClass o X) : Prop :=
  ∀ (γ : C(Circle, ↥(framesOver o Xᶜ)))
    (δ : C(Circle, _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V))),
    (∀ z, IsCarriedFrame f (γ z).1 (δ z)) →
      s (closedCurveClass γ) =
        signEquiv (Additive.ofMul (q.toFun (FundamentalGroup.circleLoop δ)))

/-- One frame is the frame carried along. -/
theorem IsCarriedFrame.eq (h : finrank ℝ E = 3) {e : PositiveFrames o 3}
    {p p' : _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)}
    (hp : IsCarriedFrame f e p) (hp' : IsCarriedFrame f e p') : p = p' := by
  refine (_root_.Manifold.OrientedFrameBundle.isEmbedding_push_val o' V).injective ?_
  have hv : ∀ (a : _root_.Manifold.OrientedFrameBundle o'), a.1.1 =
      (a.1.2 (Fin.cast h.symm 0)).proj := fun a =>
    a.2.elim fun _ hb => (congrArg Bundle.TotalSpace.proj (hb.2 _)).symm
  have hvec : (push (o'.restrictOpens_preserves V)
      (contMDiff_subtype_val (n := 1) (U := V)) p).1.2 =
      (push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V)) p').1.2 :=
    funext fun i => (hp i (Fin.cast h i) rfl).trans (hp' i (Fin.cast h i) rfl).symm
  exact Subtype.ext (Prod.ext ((hv _).trans (hvec ▸ (hv _).symm)) hvec)

/-- The frames of the points that go into the part, carried along. -/
theorem exists_carriedFrames (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hc : ContMDiff (𝓡 3) I 1 f) (h : finrank ℝ E = 3) (hV : ∀ x, x ∉ X → f x ∈ V) :
    ∃ C : C(↥(framesOver o Xᶜ), _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)),
      ∀ e, IsCarriedFrame f e.1 (C e) := by
  let O := _root_.Manifold.Orientation.ofOther o
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let J : _root_.Manifold.OrientedFrameBundle O ≃ₜ PositiveFrames o 3 :=
    otherHomeomorph (o := O) h3
  let g : C(↥(framesOver o Xᶜ), _root_.Manifold.OrientedFrameBundle o') :=
    (pushMap hf hc (h3.trans h.symm)).comp
      ((J.symm : C(_, _)).comp ⟨Subtype.val, continuous_subtype_val⟩)
  have hg : ∀ e, proj (g e) ∈ V := fun e => hV _ e.2
  refine ⟨toPart g hg, fun e i j hij => ?_⟩
  have hv : (push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V))
      (toPart g hg e)).1.2 i = (g e).1.2 i :=
    congrArg (fun p : _root_.Manifold.OrientedFrameBundle o' => p.1.2 i)
      (_root_.Manifold.OrientedFrameBundle.push_toPart g hg e)
  exact hv.trans (congrArg (tangentMap (𝓡 3) I f) (congrArg e.1.1 (Fin.ext hij)))

/-- **The class of a structure**: on a manifold embedded keeping orientations there is exactly
one. -/
theorem existsUnique_isStructureClass (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hc : ContMDiff (𝓡 3) I 1 f) (h : finrank ℝ E = 3) (hV : ∀ x, x ∉ X → f x ∈ V)
    (q : _root_.Manifold.RigidSpinStructure (o'.restrictOpens V)) :
    ∃! s : OffClass o X, IsStructureClass q f s := by
  obtain ⟨C, hC⟩ := exists_carriedFrames hf hc h hV
  obtain ⟨θ, hθ, -⟩ := q.transport.existsUnique_hom_closedCurveClass
  refine ⟨signEquiv.toAddMonoidHom.comp (θ.comp (singularHomologyMap 1 C)), fun γ δ hδ => ?_,
    fun s hs => addMonoidHom_ext_closedCurveClass fun γ => ?_⟩
  · obtain rfl : δ = C.comp γ := ContinuousMap.ext fun z => (hδ z).eq h (hC _)
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hθ]
    rfl
  · rw [hs γ (C.comp γ) fun z => hC _]
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hθ]
    rfl

/-- A class of a structure has the value one on turns. -/
theorem IsStructureClass.hasTurnValue (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hc : ContMDiff (𝓡 3) I 1 f) (h : finrank ℝ E = 3) (hV : ∀ x, x ∉ X → f x ∈ V)
    {q : _root_.Manifold.RigidSpinStructure (o'.restrictOpens V)} {s : OffClass o X}
    (hs : IsStructureClass q f s) : HasTurnValue (1 : ZMod 2) s := by
  intro γ hγ
  obtain ⟨C, hC⟩ := exists_carriedFrames hf hc h hV
  let O := _root_.Manifold.Orientation.ofOther o
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨p, hp⟩ := (_root_.Manifold.SpinStructureB.isPlaneTurn_iff (o := O) h3 le_rfl _).1 hγ
  set i₀ : Fin (finrank ℝ E3) := ⟨0, by omega⟩
  set j₀ : Fin (finrank ℝ E3) := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hpx : proj p ∈ Xᶜ := by
    have h1 := congrArg (fun d : C(Circle, PositiveFrames o 3) => ((d 1).1 0).proj) hp
    obtain ⟨b, -, hb⟩ := (_root_.Manifold.OrientedFrameBundle.rotationLoop p i₀ j₀ hij 1).2
    have h2 : ((γ 1).1.1 0).proj = proj p := h1.trans (congrArg Bundle.TotalSpace.proj (hb _))
    exact h2 ▸ (γ 1).2
  let P₀ := pushMap hf hc (h3.trans h.symm) p
  have hP₀ : P₀ ∈ range (push (o'.restrictOpens_preserves V)
      (contMDiff_subtype_val (n := 1) (U := V))) :=
    _root_.Manifold.OrientedFrameBundle.mem_range_push _ _ _ ⟨⟨_, hV _ hpx⟩, rfl⟩
  obtain ⟨p', hp'⟩ := hP₀
  let i₁ : Fin (finrank ℝ E) := Fin.cast (h3.trans h.symm) i₀
  let j₁ : Fin (finrank ℝ E) := Fin.cast (h3.trans h.symm) j₀
  have hij' : i₁ ≠ j₁ := fun e => hij (Fin.cast_injective _ e)
  let δ := _root_.Manifold.OrientedFrameBundle.rotationLoop p' i₁ j₁ hij'
  have hδ : ∀ z, IsCarriedFrame f (γ z).1 (δ z) := fun z i j hij₂ => by
    have h1 := _root_.Manifold.OrientedFrameBundle.pushMap_comp_rotationLoop
      (hf := o'.restrictOpens_preserves V) (hc := contMDiff_subtype_val (n := 1) (U := V))
      (h := rfl) p' hij'
    have h2 := _root_.Manifold.OrientedFrameBundle.pushMap_comp_rotationLoop
      (hf := hf) (hc := hc) (h := h3.trans h.symm) p hij
    have h3' : (γ z).1 = otherHomeomorph (o := O) h3
        (_root_.Manifold.OrientedFrameBundle.rotationLoop p i₀ j₀ hij z) :=
      congrArg (fun d : C(Circle, PositiveFrames o 3) => d z) hp
    rw [h3']
    have hh : _root_.Manifold.OrientedFrameBundle.rotationLoop
          (push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V)) p')
          (Fin.cast rfl i₁) (Fin.cast rfl j₁) (fun e => hij' (Fin.cast_injective rfl e)) =
        _root_.Manifold.OrientedFrameBundle.rotationLoop P₀ i₁ j₁ hij' := by congr 1
    have e1 := congrArg (fun d : C(Circle, _root_.Manifold.OrientedFrameBundle o') => (d z).1.2 i)
      ((h1.trans hh).trans h2.symm)
    exact e1.trans (congrArg (tangentMap (𝓡 3) I f) (congrArg
      (_root_.Manifold.OrientedFrameBundle.rotationLoop p i₀ j₀ hij z).1.2 (Fin.ext hij₂)))
  rw [hs γ δ hδ, q.map_rotationLoop]
  exact signEquiv_neg_one

/-- A class of a structure is twisted at the points that go to twisted points. -/
theorem IsStructureClass.isTwistedClass
    (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hl : IsLocalDiffeomorph (𝓡 3) I ∞ f) (hi : Injective f) (h : finrank ℝ E = 3)
    (hV : ∀ x, f x ∈ V ↔ x ∉ X)
    {q : _root_.Manifold.RigidSpinStructure (o'.restrictOpens V)} {s : OffClass o X}
    (hs : IsStructureClass q f s) (hq : ∀ x ∈ X, q.IsTwistedAt (f x)) : IsTwistedClass s := by
  intro x hx U hU hxU
  have : Nonempty M := ⟨x⟩
  obtain ⟨p, γ, G, hG, hval⟩ :=
    hq x hx (f '' U) (hl.isLocalHomeomorph.isOpenMap U hU) ⟨x, hxU, rfl⟩
  let O := _root_.Manifold.Orientation.ofOther o
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let R : Opens W := ⟨range f, hl.isOpen_range⟩
  let g : R → M := fun w => (hl.toPartialDiffeomorphOfInjective hi).invFun w.1
  have hfg : ∀ w : R, f (g w) = w.1 := fun w => invFun_eq w.2
  have hgc : ContMDiff I (𝓡 3) 1 g :=
    ((hl.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.comp_contMDiff
      contMDiff_subtype_val fun w => w.2).of_le (by simp)
  have hgo : (o'.restrictOpens R).Preserves O g := by
    refine ((o'.restrictOpens R).preserves_toOther_iff O g).1 fun w => ?_
    refine PreservesOrientationAt.of_comp_left
      ((O.preserves_toOther_iff o' f).2 hf (g w)) ?_ (hl.mdifferentiable (by simp) _)
      (hgc.mdifferentiable one_ne_zero w)
    rw [show f ∘ g = Subtype.val from funext hfg]
    exact ((o'.restrictOpens R).preserves_toOther_iff o' _).2 (o'.restrictOpens_preserves R) w
  let S : Set (_root_.Manifold.OrientedFrameBundle o') := {a | proj a ∈ f '' U}
  let J : _root_.Manifold.OrientedFrameBundle O ≃ₜ PositiveFrames o 3 :=
    otherHomeomorph (o := O) h3
  let ιS : C(↥S, _root_.Manifold.OrientedFrameBundle o') := ⟨Subtype.val, continuous_subtype_val⟩
  let toR : C(↥S, _root_.Manifold.OrientedFrameBundle (o'.restrictOpens R)) :=
    toPart (U := R) ιS fun a => image_subset_range f U a.2
  let c : C(↥S, PositiveFrames o 3) :=
    (J : C(_, _)).comp ((pushMap hgo hgc (h.trans h3.symm)).comp toR)
  have hc : ∀ a, c a ∈ framesOver o U := fun a => by
    obtain ⟨u, hu, hua⟩ := a.2
    obtain ⟨b, -, hb⟩ := (toR a).2
    let k : Fin (finrank ℝ E) := Fin.cast h.symm 0
    show g ((toR a).1.2 k).proj ∈ U
    have e : ((toR a).1.2 k).proj = proj (toR a) := congrArg Bundle.TotalSpace.proj (hb k)
    have e' : ((proj (toR a) : R) : W) = proj (ιS a) :=
      _root_.Manifold.OrientedFrameBundle.coe_proj_toPart ιS
        (fun a => image_subset_range f U a.2) a
    rw [e, show g (proj (toR a)) = u from hi (((hfg _).trans e').trans hua.symm)]
    exact hu
  let toM : C(↥S, ↥(framesOver o U)) := ⟨fun a => ⟨c a, hc a⟩, c.continuous.subtype_mk hc⟩
  have hback : ∀ (a : ↥S) (i : Fin (finrank ℝ E)) (j : Fin 3), (i : ℕ) = j →
      tangentMap (𝓡 3) I f ((toM a).1.1 j) = a.1.1.2 i := fun a i j hij => by
    let v := (toR a).1.2 i
    have e1 : (toM a).1.1 j = tangentMap I (𝓡 3) g v :=
      congrArg (tangentMap I (𝓡 3) g) (congrArg _ (Fin.ext hij.symm))
    rw [e1]
    refine (tangentMap_comp_at v (hl.mdifferentiable (by simp) _)
      (hgc.mdifferentiable one_ne_zero _)).symm.trans ?_
    rw [show f ∘ g = Subtype.val from funext hfg]
    exact congrArg (fun b : _root_.Manifold.OrientedFrameBundle o' => b.1.2 i)
      (_root_.Manifold.OrientedFrameBundle.push_toPart ιS (fun a => image_subset_range f U a.2) a)
  obtain ⟨δ, hδ⟩ := exists_closedCurve_eq γ
  let incl := push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V))
  have hS : ∀ z, incl (δ z) ∈ S := fun z => by
    obtain ⟨t, rfl⟩ : ∃ t, circlePath t = z := by
      obtain ⟨u, rfl⟩ := Circle.exp_surjective z
      refine ⟨⟨Int.fract (u / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      refine Circle.exp_eq_exp.2 ⟨-⌊u / (2 * π)⌋, ?_⟩
      show 2 * π * Int.fract (u / (2 * π)) = _
      push_cast
      rw [Int.fract]
      field_simp
      ring
    have h0 := hG (0, t)
    rw [G.apply_zero] at h0
    rw [hδ]
    exact h0
  let δS : C(Circle, ↥S) := ⟨fun z => ⟨_, hS z⟩, (incl.continuous.comp δ.continuous).subtype_mk _⟩
  have hoff : ∀ z, (toM (δS z)).1 ∈ framesOver o Xᶜ := fun z => by
    refine (hV _).1 ?_
    have e := congrArg Bundle.TotalSpace.proj (hback (δS z) (Fin.cast h.symm 0) 0 rfl)
    refine mem_of_eq_of_mem e ?_
    obtain ⟨b, -, hb⟩ := (δS z).1.2
    exact mem_of_eq_of_mem (congrArg Bundle.TotalSpace.proj (hb _)) (proj (δ z)).2
  let γM : C(Circle, ↥(framesOver o Xᶜ)) := ⟨fun z => ⟨_, hoff z⟩,
    ((continuous_subtype_val.comp toM.continuous).comp δS.continuous).subtype_mk _⟩
  refine ⟨γM, fun z => (toM (δS z)).2, ?_, ?_⟩
  · have e1 : δ 1 = p := by rw [← circlePath.source, hδ, γ.source]
    have hh : (FundamentalGroup.circleLoop δS).Homotopic (Path.refl _) :=
      ⟨{ toFun := fun st => ⟨G st, hG st⟩
         continuous_toFun := G.continuous.subtype_mk _
         map_zero_left := fun t =>
           Subtype.ext ((G.apply_zero t).trans (congrArg incl (hδ t)).symm)
         map_one_left := fun t => Subtype.ext ((G.apply_one t).trans (congrArg incl e1).symm)
         prop' := fun s t ht =>
           Subtype.ext ((G.eq_fst s ht).trans (congrArg incl (hδ t)).symm) }⟩
    obtain ⟨c₀, hc₀⟩ := (FundamentalGroup.circleLoop_homotopic_refl_iff δS).1 hh
    refine (closedCurveClass_eq_of_homotopic (X := ↥(framesOver o U))
      (γ := toM.comp δS) (δ := toM.comp (ContinuousMap.const Circle c₀))
      ((ContinuousMap.Homotopic.refl toM).comp hc₀)).trans ?_
    exact closedCurveClass_const _
  · rw [hs γM δ fun z i j hij => (hback (δS z) i j hij).symm]
    have e : (q.toFun (FundamentalGroup.circleLoop δ) : ℤˣ) = q.toFun γ :=
      q.transport.toFun_congr _ _ fun t => hδ t
    rw [e, hval, signEquiv_neg_one]

end Canon.SpinModular

end
