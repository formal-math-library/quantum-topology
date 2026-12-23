/-
Spin structures in rigid form with given classes on embedded manifolds.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.TransportOfClass
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.CarriedBack
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.MatrixLoops
import Canon.Lemmas.Manifold.FrameBundleTransport

/-!
# Spin structures with given classes

When manifolds are embedded with disjoint ranges that cover an open part, classes with the value
one on turns are the classes of some structure in rigid form on the part, and twisted classes come
from twisted structures.

## Main results

* `Canon.SpinModular.exists_isStructureClass_of_hasTurnValue`
* `Canon.SpinModular.IsStructureClass.isTwistedAt`
-/

noncomputable section

open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Real Topology

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue)
open _root_.Manifold.OrientedFrameBundle (push pushMap otherHomeomorph proj rotationLoop)
open Canon.SpinBall (PosMatrix)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {X : Set M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o' : _root_.Manifold.Orientation I W} {V : Opens W} {f : M → W}

omit [FiniteDimensional ℝ E] in
/-- A carried frame lies over the image of the foot. -/
theorem IsCarriedFrame.coe_proj (h : finrank ℝ E = 3) {e : PositiveFrames o 3}
    {p : _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)} (hp : IsCarriedFrame f e p) :
    ((proj p : V) : W) = f (PositiveFrames.foot o 3 e) := by
  obtain ⟨b, -, hb⟩ := p.2
  refine Eq.trans ?_ (congrArg Bundle.TotalSpace.proj (hp (Fin.cast h.symm 0) 0 rfl))
  show ((proj p : V) : W) = ((p.1.2 (Fin.cast h.symm 0)).proj : W)
  rw [hb]
  rfl

omit [FiniteDimensional ℝ E] in
/-- A carried frame becomes, in the whole manifold, the image of the frame. -/
theorem IsCarriedFrame.push_eq (h : finrank ℝ E = 3)
    (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f) (hc : ContMDiff (𝓡 3) I 1 f)
    {e : PositiveFrames o 3} {p : _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)}
    (hp : IsCarriedFrame f e p) :
    push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V)) p =
      pushMap hf hc (finrank_euclideanSpace_fin.trans h.symm)
        ((otherHomeomorph (o := _root_.Manifold.Orientation.ofOther o)
          finrank_euclideanSpace_fin).symm e) := by
  have hv : ∀ k, (push (o'.restrictOpens_preserves V)
      (contMDiff_subtype_val (n := 1) (U := V)) p).1.2 k =
        (pushMap hf hc (finrank_euclideanSpace_fin.trans h.symm)
          ((otherHomeomorph (o := _root_.Manifold.Orientation.ofOther o)
            finrank_euclideanSpace_fin).symm e)).1.2 k := fun k =>
    (hp k (Fin.cast h k) rfl).trans (congrArg (tangentMap (𝓡 3) I f)
      (congrArg e.1 (Fin.ext rfl)))
  have hfoot : ∀ a : _root_.Manifold.OrientedFrameBundle o',
      a.1.1 = (a.1.2 (Fin.cast h.symm 0)).proj := fun a =>
    a.2.elim fun _ hb => (congrArg Bundle.TotalSpace.proj (hb.2 _)).symm
  exact Subtype.ext (Prod.ext ((hfoot _).trans ((congrArg Bundle.TotalSpace.proj (hv _)).trans
    (hfoot _).symm)) (funext hv))

omit [FiniteDimensional ℝ E] in
/-- A frame is carried from one frame only. -/
theorem IsCarriedFrame.eq_left (h : finrank ℝ E = 3)
    (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f) (hi : Injective f)
    {e e' : PositiveFrames o 3} {p : _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)}
    (hp : IsCarriedFrame f e p) (hp' : IsCarriedFrame f e' p) : e = e' := by
  refine Subtype.ext (funext fun j => ?_)
  have hfoot : PositiveFrames.foot o 3 e = PositiveFrames.foot o 3 e' :=
    hi ((hp.coe_proj h).symm.trans (hp'.coe_proj h))
  have hj : (e.1 j).proj = (e'.1 j).proj :=
    (PositiveFrames.proj_eq e j).trans (hfoot.trans (PositiveFrames.proj_eq e' j).symm)
  have hv := (hp (Fin.cast h.symm j) j rfl).symm.trans (hp' (Fin.cast h.symm j) j rfl)
  revert hj hv
  generalize (e.1 j : TangentBundle (𝓡 3) M) = u
  generalize (e'.1 j : TangentBundle (𝓡 3) M) = v
  intro hj hv
  obtain ⟨x, a⟩ := u
  obtain ⟨y, b⟩ := v
  obtain rfl : x = y := hj
  obtain ⟨A, hA, -⟩ := hf x
  have he : mfderiv (𝓡 3) I f x a = mfderiv (𝓡 3) I f x b :=
    eq_of_heq (Bundle.TotalSpace.mk.inj hv).2
  exact congrArg (Bundle.TotalSpace.mk x) (A.injective ((hA a).trans (he.trans (hA b).symm)))

omit [FiniteDimensional ℝ E] in
/-- The turn of a plane of a frame is carried to the turn of the carried frame. -/
theorem isCarriedFrame_rotationLoop (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hc : ContMDiff (𝓡 3) I 1 f) (h : finrank ℝ E = 3)
    {p : _root_.Manifold.OrientedFrameBundle (_root_.Manifold.Orientation.ofOther o)}
    {p' : _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)}
    (hp : IsCarriedFrame f (otherHomeomorph (o := _root_.Manifold.Orientation.ofOther o)
      finrank_euclideanSpace_fin p) p')
    {i j : Fin (finrank ℝ E3)} (hij : i ≠ j) {i' j' : Fin (finrank ℝ E)} (hij' : i' ≠ j')
    (hi : (i' : ℕ) = i) (hj : (j' : ℕ) = j) (z : Circle) :
    IsCarriedFrame f (otherHomeomorph (o := _root_.Manifold.Orientation.ofOther o)
      finrank_euclideanSpace_fin (rotationLoop p i j hij z)) (rotationLoop p' i' j' hij' z) := by
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  obtain rfl : i' = Fin.cast (h3.trans h.symm) i := Fin.ext hi
  obtain rfl : j' = Fin.cast (h3.trans h.symm) j := Fin.ext hj
  have hval : push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V)) p' =
      pushMap hf hc (h3.trans h.symm) p :=
    (hp.push_eq h hf hc).trans (congrArg _ (Homeomorph.symm_apply_apply _ p))
  intro k l hkl
  have h1 := _root_.Manifold.OrientedFrameBundle.pushMap_comp_rotationLoop
    (hf := o'.restrictOpens_preserves V) (hc := contMDiff_subtype_val (n := 1) (U := V))
    (h := rfl) p' hij'
  have h2 := _root_.Manifold.OrientedFrameBundle.pushMap_comp_rotationLoop
    (hf := hf) (hc := hc) (h := h3.trans h.symm) p hij
  have hh : rotationLoop (push (o'.restrictOpens_preserves V)
        (contMDiff_subtype_val (n := 1) (U := V)) p')
        (Fin.cast rfl (Fin.cast (h3.trans h.symm) i)) (Fin.cast rfl (Fin.cast (h3.trans h.symm) j))
        (fun e => hij' (Fin.cast_injective rfl e)) =
      rotationLoop (pushMap hf hc (h3.trans h.symm) p) (Fin.cast (h3.trans h.symm) i)
        (Fin.cast (h3.trans h.symm) j) hij' := by
    congr 1
  exact (congrArg (fun d : C(Circle, _root_.Manifold.OrientedFrameBundle o') => (d z).1.2 k)
    ((h1.trans hh).trans h2.symm)).trans (congrArg (tangentMap (𝓡 3) I f)
      (congrArg (rotationLoop p i j hij z).1.2 (Fin.ext hkl)))

section Family

variable {ι : Type} {N : ι → Type} [∀ l, TopologicalSpace (N l)] [∀ l, ChartedSpace E3 (N l)]
  [∀ l, IsManifold (𝓡 3) ∞ (N l)] {oN : ∀ l, ManifoldOrientation (𝓡 3) (N l)}
  {Xn : ∀ l, Set (N l)} {φ : ∀ l, N l → W}

/-- **Classes with the value one on turns are the classes of a structure.** -/
theorem exists_isStructureClass_of_hasTurnValue
    (hf : ∀ l, (_root_.Manifold.Orientation.ofOther (oN l)).Preserves o' (φ l))
    (hl : ∀ l, IsLocalDiffeomorph (𝓡 3) I ∞ (φ l)) (hi : ∀ l, Injective (φ l))
    (h : finrank ℝ E = 3) (hV : ∀ l x, φ l x ∈ V ↔ x ∉ Xn l)
    (hdis : Pairwise (onFun Disjoint fun l => range (φ l))) (hcov : ∀ x ∈ V, ∃ l, x ∈ range (φ l))
    (s : ∀ l, OffClass (oN l) (Xn l)) (hs : ∀ l, HasTurnValue (1 : ZMod 2) (s l)) :
    ∃ q : _root_.Manifold.RigidSpinStructure (o'.restrictOpens V),
      ∀ l, IsStructureClass q (φ l) (s l) := by
  let A : ι → Set (_root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)) := fun l =>
    {p | ((proj p : V) : W) ∈ range (φ l)}
  have hA : ∀ l, IsOpen (A l) := fun l => (hl l).isOpen_range.preimage
    (continuous_subtype_val.comp (proj (o := o'.restrictOpens V)).continuous)
  have hlift : ∀ l, ∃ Λ : C(A l, ↥(framesOver (oN l) (Xn l)ᶜ)),
      ∀ p, IsCarriedFrame (φ l) (Λ p).1 p.1 := fun l => by
    rcases isEmpty_or_nonempty (N l) with hN | hN
    · have : IsEmpty (A l) := ⟨fun p => p.2.elim fun x _ => hN.false x⟩
      exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim⟩
    · exact exists_carriedBack (hf l) (hl l) (hi l) h (fun x => (hV l x).1)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A l, _)) fun p => p.2
  choose Λ hΛ using hlift
  choose τ hτ using fun l =>
    PathTransport.exists_signEquiv_circleLoop ((s l).comp (singularHomologyMap 1 (Λ l)))
  obtain ⟨σ, hσ⟩ := PathTransport.exists_comap_eq_of_isOpen_partition hA
    (fun l l' p hp hp' => not_not.1 fun hne => disjoint_left.1 (hdis hne) hp hp')
    (fun p => hcov _ (proj p).2) τ
  have key : ∀ (l : ι) (δ : C(Circle, _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)))
      (γ : C(Circle, ↥(framesOver (oN l) (Xn l)ᶜ))), (∀ z, IsCarriedFrame (φ l) (γ z).1 (δ z)) →
      signEquiv (Additive.ofMul (σ.toFun (FundamentalGroup.circleLoop δ))) =
        s l (closedCurveClass γ) := by
    intro l δ γ hγ
    let δA : C(Circle, A l) := ⟨fun z => ⟨δ z, ⟨_, ((hγ z).coe_proj h).symm⟩⟩,
      δ.continuous.subtype_mk _⟩
    have e : (Λ l).comp δA = γ := ContinuousMap.ext fun z =>
      Subtype.ext ((hΛ l (δA z)).eq_left h (hf l) (hi l) (hγ z))
    rw [← e, ← singularHomologyMap_closedCurveClass, ← AddMonoidHom.comp_apply, ← hτ l δA]
    refine congrArg (fun u : ℤˣ => signEquiv (Additive.ofMul u)) ?_
    rw [← hσ l]
    exact σ.toFun_congr _ ((FundamentalGroup.circleLoop δA).map continuous_subtype_val) fun _ => rfl
  refine ⟨_root_.Manifold.RigidSpinStructure.ofTransport σ fun p i j hij => ?_,
    fun l γ δ hγ => (key l δ γ hγ).symm⟩
  obtain ⟨q, ⟨F⟩⟩ := _root_.Manifold.OrientedFrameBundle.rotationLoop_homotopic (by omega) p hij
  rw [σ.toFun_circleLoop_eq_of_homotopic F]
  obtain ⟨l, hlq⟩ := hcov _ (proj q).2
  have : Nonempty (N l) := ⟨hlq.choose⟩
  obtain ⟨γ₀, hγ₀⟩ := exists_carriedBack (hf l) (hl l) (hi l) h (fun x => (hV l x).1)
    (ContinuousMap.const PUnit q) fun _ => hlq
  let O := _root_.Manifold.Orientation.ofOther (oN l)
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let J : _root_.Manifold.OrientedFrameBundle O ≃ₜ PositiveFrames (oN l) 3 :=
    otherHomeomorph (o := O) h3
  let p₀ := J.symm (γ₀ PUnit.unit).1
  let i₀ : Fin (finrank ℝ E3) := ⟨0, by omega⟩
  let j₀ : Fin (finrank ℝ E3) := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  let δ₀ := rotationLoop q (⟨0, by omega⟩ : Fin (finrank ℝ E)) ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have hcarry : ∀ z, IsCarriedFrame (φ l) (J (rotationLoop p₀ i₀ j₀ hij₀ z)) (δ₀ z) :=
    isCarriedFrame_rotationLoop (hf l) ((hl l).contMDiff.of_le (by simp)) h
      (by rw [show otherHomeomorph (o := O) h3 p₀ = (γ₀ PUnit.unit).1 from J.apply_symm_apply _]
          exact hγ₀ PUnit.unit) hij₀ _ rfl rfl
  let γ : C(Circle, ↥(framesOver (oN l) (Xn l)ᶜ)) :=
    ⟨fun z => ⟨J (rotationLoop p₀ i₀ j₀ hij₀ z),
      (hV l _).1 ((hcarry z).coe_proj h ▸ (proj (δ₀ z)).2)⟩, by fun_prop⟩
  have hturn : s l (closedCurveClass γ) = 1 :=
    hs l γ ((_root_.Manifold.SpinStructureB.isPlaneTurn_iff (o := O) h3 le_rfl _).2 ⟨p₀, rfl⟩)
  have h1 := (key l δ₀ γ hcarry).trans hturn
  exact Additive.ofMul.injective (signEquiv.injective (h1.trans signEquiv_neg_one.symm))

end Family

/-- **Twisted classes come from twisted structures.** -/
theorem IsStructureClass.isTwistedAt (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hl : IsLocalDiffeomorph (𝓡 3) I ∞ f) (h : finrank ℝ E = 3) (hV : ∀ x, x ∉ X → f x ∈ V)
    {q : _root_.Manifold.RigidSpinStructure (o'.restrictOpens V)} {s : OffClass o X}
    (hs : IsStructureClass q f s) (ht : IsTwistedClass s) {x : M} (hx : x ∈ X) :
    q.IsTwistedAt (f x) := by
  intro U hU hxU
  let O := _root_.Manifold.Orientation.ofOther o
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let J : _root_.Manifold.OrientedFrameBundle O ≃ₜ PositiveFrames o 3 :=
    otherHomeomorph (o := O) h3
  have hc : ContMDiff (𝓡 3) I 1 f := hl.contMDiff.of_le (by simp)
  obtain ⟨U₂, hU₂, hxU₂, T, hT, hTp, -⟩ :=
    _root_.Manifold.OrientedFrameBundle.exists_isOpen_transport O x
  obtain ⟨q₀, hq₀⟩ := _root_.Manifold.OrientedFrameBundle.exists_proj_eq O
    (lt_of_lt_of_eq three_pos finrank_euclideanSpace_fin.symm) x
  set c := chartAt E3 x
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (f ⁻¹' U ∩ U₂)) :=
    c.isOpen_inter_preimage_symm ((hU.preimage hc.continuous).inter hU₂)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen (c x)
    ⟨c.map_source (mem_chart_source E3 x), by
      show c.symm (c x) ∈ f ⁻¹' U ∩ U₂
      rw [c.left_inv (mem_chart_source E3 x)]
      exact ⟨hxU, hxU₂⟩⟩
  set B : Set M := c.source ∩ c ⁻¹' Metric.ball (c x) ρ
  have hBo : IsOpen B := c.isOpen_inter_preimage Metric.isOpen_ball
  have hB : ∀ y ∈ B, f y ∈ U ∧ y ∈ U₂ := fun y hy => by
    have hy2 := (hball hy.2).2
    rwa [mem_preimage, c.left_inv hy.1] at hy2
  obtain ⟨γ, hγB, hγ0, hγ1⟩ :=
    ht x hx B hBo ⟨mem_chart_source E3 x, Metric.mem_ball_self hρ⟩
  let γB : C(Circle, ↥(framesOver o B)) := ⟨fun z => ⟨(γ z).1, hγB z⟩, by fun_prop⟩
  -- the field of frames over the ball and the curve relative to it
  let fld : C(↥B, PositiveFrames o 3) := ⟨fun y => J (T q₀ y.1), J.continuous.comp
    (hT.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun y => ⟨mem_of_eq_of_mem hq₀ hxU₂, (hB y.1 y.2).2⟩)⟩
  have hfld : ∀ y : ↥B, PositiveFrames.foot o 3 (fld y) = y.1 := fun y => by
    obtain ⟨b, -, hb⟩ := (T q₀ y.1).2
    exact (congrArg Bundle.TotalSpace.proj (hb _)).trans
      (hTp q₀ y.1 (mem_of_eq_of_mem hq₀ hxU₂) (hB y.1 y.2).2)
  let ft : C(↥(framesOver o B), ↥B) := ⟨fun e => ⟨PositiveFrames.foot o 3 e.1, e.2⟩,
    ((PositiveFrames.foot o 3).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let Q : C(↥(framesOver o B), PosMatrix) := PositiveFrames.ratioMap (fld.comp ft)
    ⟨Subtype.val, continuous_subtype_val⟩ fun e => hfld (ft e)
  have hG : ∀ p : ↥B × PosMatrix, PositiveFrames.combine p.2 (fld p.1) ∈ framesOver o B :=
    fun p => by
    show PositiveFrames.foot o 3 _ ∈ B
    rw [PositiveFrames.foot_combine, hfld]
    exact p.1.2
  let G : C(↥B × PosMatrix, ↥(framesOver o B)) := ⟨fun p => ⟨_, hG p⟩,
    (PositiveFrames.continuous_combine continuous_snd
      (fld.continuous.comp continuous_fst)).subtype_mk hG⟩
  have hγG : γB = G.comp ((ft.comp γB).prodMk (Q.comp γB)) := ContinuousMap.ext fun z =>
    Subtype.ext (PositiveFrames.combine_ratio (fld (ft (γB z))) _ (hfld _)).symm
  obtain ⟨A₀, hA₀⟩ := SpinBall.nullhomotopic_of_matrixParity_eq_zero (Q.comp γB) (by
    rw [← singularHomologyMap_closedCurveClass, hγ0, map_zero, map_zero])
  have : ContractibleSpace ↥(Metric.ball (c x) ρ) :=
    (convex_ball (c x) ρ).contractibleSpace ⟨c x, Metric.mem_ball_self hρ⟩
  have : ContractibleSpace ↥B := by
    let e : ↥B ≃ₜ ↥(Metric.ball (c x) ρ) :=
      { toFun := fun y => ⟨c y.1, y.2.2⟩
        invFun := fun v => ⟨c.symm v.1, c.map_target (hball v.2).1, by
          show c (c.symm v.1) ∈ Metric.ball (c x) ρ
          rw [c.right_inv (hball v.2).1]
          exact v.2⟩
        left_inv := fun y => Subtype.ext (c.left_inv y.2.1)
        right_inv := fun v => Subtype.ext (c.right_inv (hball v.2).1)
        continuous_toFun := (c.continuousOn.comp_continuous continuous_subtype_val
          fun y => y.2.1).subtype_mk _
        continuous_invFun := (c.continuousOn_symm.comp_continuous continuous_subtype_val
          fun v => (hball v.2).1).subtype_mk _ }
    exact e.contractibleSpace
  obtain ⟨b₀, hb₀⟩ := (id_nullhomotopic ↥B)
  have hnull : γB.Nullhomotopic := by
    refine ⟨G (b₀, A₀), ?_⟩
    rw [hγG]
    have h1 : (ft.comp γB).Homotopic (ContinuousMap.const Circle b₀) :=
      hb₀.comp (ContinuousMap.Homotopic.refl (ft.comp γB))
    exact (ContinuousMap.Homotopic.refl G).comp (h1.prodMk hA₀)
  -- carried into the part and into the manifold
  obtain ⟨C, hC⟩ := exists_carriedFrames (o' := o') hf hc h hV
  let D : C(↥(framesOver o B), _root_.Manifold.OrientedFrameBundle o') :=
    (pushMap hf hc (h3.trans h.symm)).comp
      ((J.symm : C(_, _)).comp ⟨Subtype.val, continuous_subtype_val⟩)
  let incl := push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V))
  have hDC : ∀ z, incl (C (γ z)) = D (γB z) := fun z => (hC (γ z)).push_eq h hf hc
  obtain ⟨F⟩ := (FundamentalGroup.circleLoop_homotopic_refl_iff γB).2 hnull
  refine ⟨C (γ 1), FundamentalGroup.circleLoop (C.comp γ),
    ((F.map D).pathCast (hDC 1) (hDC 1)).cast (Path.ext (funext fun t => (hDC _).symm))
      (Path.ext (funext fun _ => (hDC 1).symm)), fun st => ?_, ?_⟩
  · refine Eq.mpr (congrArg (· ∈ U) ?_) (hB _ (F st).2).1
    obtain ⟨b, -, hb⟩ := (J.symm (F st).1).2
    show f (J.symm (F st).1).1.1 = f (PositiveFrames.foot o 3 (F st).1)
    refine congrArg f ?_
    conv_rhs => rw [← J.apply_symm_apply (F st).1]
    exact (congrArg Bundle.TotalSpace.proj (hb _)).symm
  · have h1 := hs γ (C.comp γ) fun z => hC _
    rw [hγ1] at h1
    exact Additive.ofMul.injective (signEquiv.injective (h1.symm.trans signEquiv_neg_one.symm))

end Canon.SpinModular

end
