import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps

/-!
# Coloured graphs along steps of surgeries

Along an isotopy step of surgeries giving one manifold, two coloured graphs that become one graph
there are carried onto one another by the isotopy. Along a unit circle step they are, after
isotopies off their links, carried onto one another by a full twist.

## Main results

* `Canon.RibbonValue.exists_isotopyTransfer`
* `Canon.RibbonValue.exists_circleTransfer`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An isotopy whose end fixes the points near a link moves a graph off it to one off it. -/
lemma disjoint_moved {G : ClosedGraph C} {L : SpatialFramedLink}
    (hd : Disjoint L.toLink.image G.1.image) {Φ : AmbientIsotopy}
    (hΦ : ∀ᶠ x in 𝓝ˢ L.toLink.image, Φ.toFun 1 x = x) :
    Disjoint L.toLink.image (moved G Φ).1.image := by
  rw [image_moved, disjoint_left]
  rintro x hx ⟨y, hy, hyx⟩
  rw [Φ.injective_at 1 (hyx.trans (hΦ.self_of_nhdsSet x hx).symm)] at hy
  exact disjoint_left.1 hd hx hy

/-- An isotopy whose end fixes the points near a link moves a graph beside it by isotopy. -/
lemma withLoops_isIsotopic_moved (G : ClosedGraph C) (L : SpatialFramedLink)
    {Φ : AmbientIsotopy} (hΦ : ∀ᶠ x in 𝓝ˢ L.toLink.image, Φ.toFun 1 x = x)
    (c : Fin L.numComponents → C)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint L.toFramedLink.image (moved G Φ).1.image) :
    (withLoops G L.toFramedLink c hd).IsIsotopic
      (withLoops (moved G Φ) L.toFramedLink c hd') := by
  refine withLoops_isIsotopic_of_motion L L (Equiv.refl _) Φ (fun i => ⟨.id, ?_⟩)
    (isCarriedBy_moved G Φ) c hd hd'
  have hev : ∀ t, Φ.toFun 1 =ᶠ[𝓝 (L.curve i t)] id := fun t =>
    eventually_nhdsSet_iff_forall.1 hΦ _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨fun t => (hev t).self_of_nhds, ?_⟩
  have hfr : (fun t => fderiv ℝ (Φ.toFun 1) (L.curve i t) (L.framing i t)) = L.framing i :=
    funext fun t => by rw [(hev t).fderiv_eq, fderiv_id]; rfl
  rw [hfr]
  exact (L.isFraming i).homotopic_refl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {A B : SpatialFramedLink}
  {ψA ψB : SphereThree → M}

/-- Along an isotopy step, with reversals `s` and renumbering `e`, the end of the isotopy carries
a graph onto one that becomes the same graph in the manifold, and with their links they are
isotopic. -/
theorem exists_isotopyTransfer (h : A.IsIsotopyStep ψA B ψB) (gB : B.IsGluedBy o ψB) :
    ∃ (s : Fin A.numComponents → Bool) (e : Fin A.numComponents ≃ Fin B.numComponents)
      (φ : AmbientIsotopy),
      (∀ i t, φ.toFun 1 ((A.reverseComponents s).curve i t) = B.curve (e i) t) ∧
      (∀ i, B.framingNumber (e i) = A.framingNumber i) ∧
      (∀ x ∉ A.toLink.image, φ.toFun 1 x ∉ B.toLink.image ∧
        ψB (toSphereThree (φ.toFun 1 x)) = ψA (toSphereThree x)) ∧
      ∀ (GA GB : ClosedGraph C)
        (G' : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M),
        Disjoint A.toLink.image GA.1.image → Disjoint B.toLink.image GB.1.image →
        IsCarriedBy (ψA ∘ toSphereThree) GA.1 G' → IsCarriedBy (ψB ∘ toSphereThree) GB.1 G' →
        IsCarriedBy (φ.toFun 1) GA.1 GB.1 ∧
          ∀ c hd hd', (withLoops GA (A.reverseComponents s).toFramedLink c hd).IsIsotopic
            (withLoops GB B.toFramedLink (c ∘ e.symm) hd') := by
  obtain ⟨s, φ, Φ, e, -, hΦ, hcurve, hnum, hmem, hψ⟩ := h
  have hext : ∀ x ∉ A.toLink.image, φ.toFun 1 x ∉ B.toLink.image ∧
      ψB (toSphereThree (φ.toFun 1 x)) = ψA (toSphereThree x) := fun x hx => by
    have hq : toSphereThree x ∉ A.toLink.sphereImage := fun h =>
      hx (toSphereThree_injective.mem_set_image.1 h)
    exact ⟨fun hb => hq ((hmem _).1 ((hΦ x).symm ▸ mem_image_of_mem _ hb)), hΦ x ▸ hψ _ hq⟩
  refine ⟨s, e, φ, hcurve, hnum, hext, fun GA GB G' hdA hdB cA cB => ?_⟩
  obtain ⟨τ, σ, -, g⟩ := gB
  have hout : ∀ y ∈ B.toLink.imageᶜ, toSphereThree y ∉ B.toLink.sphereImage := fun y hy h =>
    hy (toSphereThree_injective.mem_set_image.1 h)
  have hcar : IsCarriedBy (φ.toFun 1) GA.1 GB.1 :=
    IsCarriedBy.of_comp B.toLink.isCompact_image.isClosed.isOpen_compl
      (fun y hy z hz he => toSphereThree_injective
        (g.exterior_injective (hout y hy) (hout z hz) he))
      (fun y hy => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).comp
        (hg := g.exterior_localDiffeomorph _ (hout y hy)))
      (fun y hy => disjoint_right.1 hdB hy)
      (fun x hx => ⟨((φ.smooth_at 1).differentiable (by simp) x).mdifferentiableAt,
        eventually_of_mem (A.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds
          (disjoint_right.1 hdA hx)) hext⟩) cA cB
  -- the pushed framings and those of `B` have the same numbers
  set A' := A.reverseComponents s
  set w : Fin B.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun j t =>
    fderiv ℝ (φ.toFun 1) (A'.curve (e.symm j) t) (A'.framing (e.symm j) t)
  have hw : ∀ j, IsFraming (B.curve j) (w j) := fun j => by
    rw [show B.curve j = fun t => φ.toFun 1 (A'.curve (e.symm j) t) from funext fun t =>
      ((hcurve (e.symm j) t).trans (by rw [e.apply_symm_apply])).symm]
    exact (A'.isFraming _).map (φ.smooth_at 1) (φ.smooth_inv_at 1) (φ.left_inv 1)
      (A'.smooth _) (A'.periodic _)
  have hwe : ∀ i, w (e i) = fun t => fderiv ℝ (φ.toFun 1) (A'.curve i t) (A'.framing i t) :=
    fun i => by simp only [w, e.symm_apply_apply]
  have hfr : ∀ i, AreFramingsHomotopic (B.curve (e i)) (w (e i)) (B.framing (e i)) := fun i => by
    refine SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq hw B.isFraming (e i) ?_
    refine (SpatialFramedLink.framingNumber_eq_of_isotopy (F := A')
        (G := ⟨B.toLink, w, hw⟩) e φ (fun _ => .id)
      hcurve (fun k => ?_) i).trans ((A.framingNumber_reverseComponents s i).trans (hnum i).symm)
    show AreFramingsHomotopic (B.curve (e k)) _ (w (e k))
    rw [← hwe k]
    exact (hw (e k)).homotopic_refl
  refine ⟨hcar, fun c hd hd' => withLoops_isIsotopic_of_motion A' B e φ
    (fun i => ⟨.id, fun t => hcurve i t, ?_⟩) hcar c hd hd'⟩
  exact hwe i ▸ hfr i

/-- Along a unit circle step, with circle `e none` and sign `ε`, two graphs that become one graph
in the manifold are moved off their links by isotopy to graphs carried onto one another by `-ε`
full twists, the first off the wall of the cylinder by an isotopy fixed near its link. -/
theorem exists_circleTransfer (h : A.IsUnitCircleStep ψA B ψB)
    (gA : A.IsGluedBy o ψA) (gB : B.IsGluedBy o ψB) :
    ∃ (e : Option (Fin B.numComponents) ≃ Fin A.numComponents) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ A.curve (e none) = HopfPair.horizontalCircle ∧
      A.IsCircleTwistVia B e ε ∧
      (∀ k t, A.curve (e (some k)) t ∉ twistWall ∧
        B.curve k t = fullTwist (-ε) (A.curve (e (some k)) t) ∧
        B.framing k t =
          fderiv ℝ (fullTwist (-ε)) (A.curve (e (some k)) t) (A.framing (e (some k)) t)) ∧
      ∀ (GA GB : ClosedGraph C)
        (G' : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M),
        Disjoint A.toLink.image GA.1.image → Disjoint B.toLink.image GB.1.image →
        IsCarriedBy (ψA ∘ toSphereThree) GA.1 G' → IsCarriedBy (ψB ∘ toSphereThree) GB.1 G' →
        ∃ (RA RB : ClosedGraph C) (dA : Disjoint A.toFramedLink.image RA.1.image)
          (dB : Disjoint B.toFramedLink.image RB.1.image) (φ : AmbientIsotopy),
          RA = moved GA φ ∧ (∀ᶠ x in 𝓝ˢ A.toLink.image, φ.toFun 1 x = x) ∧
          Disjoint RA.1.image twistWall ∧ IsCarriedBy (fullTwist (-ε)) RA.1 RB.1 ∧
          (∀ c hd, (withLoops GA A.toFramedLink c hd).IsIsotopic
            (withLoops RA A.toFramedLink c dA)) ∧
          ∀ c hd, (withLoops GB B.toFramedLink c hd).IsIsotopic
            (withLoops RB B.toFramedLink c dB) := by
  obtain ⟨e, ε, hε, hc, hn, hk, hN, hsub, hC⟩ := h
  refine ⟨e, ε, hε, hc, ⟨by rw [hc, SurgeryExamples.range_horizontalCircle]; rfl, hn, hk⟩, hk,
    fun GA GB G' hdA hdB cA cB => ?_⟩
  obtain ⟨F, hFs, hFi, hFd⟩ := gA.exists_exteriorMap gB hN hsub
  set UA := A.toLink.imageᶜ
  set UB := B.toLink.imageᶜ
  have hUA : IsOpen UA := A.toLink.isCompact_image.isClosed.isOpen_compl
  have hUB : IsOpen UB := B.toLink.isCompact_image.isClosed.isOpen_compl
  set fB := ψB ∘ toSphereThree
  have hBloc : ∀ y ∈ UB, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ fB y := fun y hy => by
    obtain ⟨τ, σ, -, g⟩ := gB
    exact (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).comp
      (hg := g.exterior_localDiffeomorph _ fun h => hy (toSphereThree_injective.mem_set_image.1 h))
  have hBi : InjOn fB UB := fun y hy z hz he => by
    obtain ⟨τ, σ, -, g⟩ := gB
    exact toSphereThree_injective (g.exterior_injective
      (fun h => hy (toSphereThree_injective.mem_set_image.1 h))
      (fun h => hz (toSphereThree_injective.mem_set_image.1 h)) he)
  -- push the first graph off the wall
  have hFc : IsCompact (⋃ k, range (A.curve (e (some k)))) :=
    isCompact_iUnion fun k => ((A.toLink.periodic (e (some k))).compact_of_continuous one_ne_zero
      (A.toLink.smooth (e (some k))).continuous)
  have hAsub : A.toLink.image ⊆ horizontalUnitCircle ∪ ⋃ k, range (A.curve (e (some k))) := by
    rintro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    · exact .inl ((SurgeryExamples.range_horizontalCircle).subset ⟨t, (congrFun hc t).symm⟩)
    · exact .inr (mem_iUnion.2 ⟨k, t, rfl⟩)
  have hKd : Disjoint GA.1.image (horizontalUnitCircle ∪ ⋃ k, range (A.curve (e (some k)))) := by
    refine hdA.symm.mono_right (union_subset ?_ (iUnion_subset fun k => ?_))
    · refine (SurgeryExamples.range_horizontalCircle).symm.subset.trans ?_
      rw [← hc]
      exact subset_iUnion (fun i => range (A.toLink.curve i)) (e none)
    · exact subset_iUnion (fun i => range (A.toLink.curve i)) (e (some k))
  obtain ⟨φ, K₀, hC₀, hCd, hout, hoff⟩ := exists_ambientIsotopy_off_twistWall
    GA.1.isCompact_image hFc (disjoint_left.2 fun x hx hxW => by
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
      exact (hk k t).1 hxW) hKd
  have hCA : K₀ ⊆ UA := fun x hx hxA => disjoint_left.1 hCd hx (hAsub hxA)
  obtain ⟨ψ, hψout, hψF⟩ := AmbientIsotopy.exists_transplant hUA hFs hFi
    (fun x hx => (hFd x hx).1) φ hC₀ hCA hout
  have hφA : ∀ᶠ x in 𝓝ˢ A.toLink.image, φ.toFun 1 x = x :=
    eventually_of_mem (hC₀.isClosed.isOpen_compl.mem_nhdsSet.2 fun x hx hxC => hCA hxC hx)
      fun x hx => hout 1 x hx
  have hψB : ∀ᶠ x in 𝓝ˢ B.toLink.image, ψ.toFun 1 x = x :=
    eventually_of_mem
      ((hC₀.image_of_continuousOn (hFs.continuousOn.mono hCA)).isClosed.isOpen_compl.mem_nhdsSet.2
        fun x hx hxC => by
          obtain ⟨y, hy, rfl⟩ := hxC
          exact (hFd y (hCA hy)).2.1 hx) fun x hx => hψout 1 x hx
  set RA := moved GA φ
  have hRA : RA.1.image = φ.toFun 1 '' GA.1.image := image_moved GA φ
  have hRW : Disjoint RA.1.image twistWall := hRA ▸ hoff
  have hdRA : Disjoint A.toLink.image RA.1.image := disjoint_moved hdA hφA
  -- the exterior map carries the first graph to the second, also after the push
  have hGAU : ∀ x ∈ GA.1.image, x ∈ UA := fun x hx => disjoint_right.1 hdA hx
  have hRAU : ∀ x ∈ RA.1.image, x ∈ UA := fun x hx => disjoint_right.1 hdRA hx
  have hF' : ∀ x ∈ UA, MDifferentiableAt (𝓡 3) (𝓡 3) F x := fun x hx =>
    ((hFs.contDiffAt (hUA.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
  have h₁ : IsCarriedBy F GA.1 GB.1 := by
    refine IsCarriedBy.of_comp hUB hBi hBloc (fun y hy => disjoint_right.1 hdB hy)
      (fun x hx => ⟨hF' x (hGAU x hx),
        (hUA.eventually_mem (hGAU x hx)).mono fun z hz => (hFd z hz).2⟩) cA cB
  have h₂ : IsCarriedBy F RA.1 (moved GB ψ).1 := by
    refine IsCarriedBy.map_source (φ.smooth_at 1).contMDiff (φ.injective_at 1)
      (injective_mfderiv_end φ) (fun x hx => hF' _ (hψF 1 x (hGAU x hx)).1) ?_
    refine (h₁.comp_map (ψ.smooth_at 1).contMDiff (ψ.injective_at 1)
      (injective_mfderiv_end ψ) fun x hx => hF' x (hGAU x hx)).congr fun x hx => ?_
    exact (hUA.eventually_mem (hGAU x hx)).mono fun z hz => ((hψF 1 z hz).2).symm
  -- the step turns the exterior map into the twist
  have hwall : IsClosed twistWall :=
    (isClosed_eq (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2) (by fun_prop)
      continuous_const).inter (isClosed_le
        (f := fun p : EuclideanSpace ℝ (Fin 3) => |p 2|) (by fun_prop) continuous_const)
  obtain ⟨C', hC', hRC, hC'U⟩ := exists_compact_between RA.1.isCompact_image
    (hUA.inter hwall.isOpen_compl) fun x hx =>
      ⟨hRAU x hx, disjoint_left.1 hRW hx⟩
  obtain ⟨φ', -, hφ'B, hφ'⟩ := hC C' hC' (disjoint_left.2 fun x hx => (hC'U hx).2)
  have hev : ∀ x ∈ RA.1.image, F =ᶠ[𝓝 x] fun z => φ'.toFun 1 (fullTwist (-ε) z) := fun x hx =>
    eventually_of_mem (mem_interior_iff_mem_nhds.1 (hRC hx)) fun z hz => by
      obtain ⟨hzU, hze⟩ := hφ' z hz (hC'U hz).1
      exact hBi (hFd z (hC'U hz).1).2.1 hzU ((hFd z (hC'U hz).1).2.2.trans hze.symm)
  have hφ'B' : ∀ᶠ x in 𝓝ˢ B.toLink.image, φ'.symm.toFun 1 x = x := hφ'B.mono fun x hx => by
    show φ'.invFun 1 x = x
    conv_lhs => rw [← hx 1]
    exact φ'.left_inv 1 x
  have htw : ∀ x ∈ RA.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) (fullTwist (-ε)) x := fun x hx =>
    ((contDiffAt_fullTwist (-ε) (disjoint_left.1 hRW hx)).differentiableAt
      (by simp)).mdifferentiableAt
  refine ⟨RA, moved (moved GB ψ) φ'.symm, A.toFramedLink_image_eq ▸ hdRA,
    B.toFramedLink_image_eq ▸
      disjoint_moved (disjoint_moved hdB hψB) hφ'B',
    φ, rfl, hφA, hRW, ?_, fun c hd => withLoops_isIsotopic_moved GA A hφA c hd _, fun c hd => ?_⟩
  · refine ((h₂.congr fun x hx => (hev x hx).symm).comp_map (φ'.symm.smooth_at 1).contMDiff
      (φ'.symm.injective_at 1) (injective_mfderiv_end φ'.symm) fun x hx => ?_).congr fun x hx => ?_
    · exact (((φ'.smooth_at 1).differentiable (by simp) _).mdifferentiableAt).comp x (htw x hx)
    · exact .of_forall fun z => (φ'.left_inv 1 (fullTwist (-ε) z)).symm
  · exact (withLoops_isIsotopic_moved GB B hψB c hd
      (B.toFramedLink_image_eq ▸ disjoint_moved hdB hψB)).trans _ _ _
      (withLoops_isIsotopic_moved (moved GB ψ) B hφ'B' c _ _)

end Canon.RibbonValue

end
