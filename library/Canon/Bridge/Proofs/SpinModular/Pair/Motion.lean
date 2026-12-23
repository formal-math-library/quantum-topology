import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Position

/-!
# Coloured graphs in space under isotopies, surgeries and diffeomorphisms of the sphere

Graphs that the end of an ambient isotopy, or an orientation-preserving diffeomorphism of the
sphere, carries onto one another are isotopic. An isotopy of the graph that a surgery of the
sphere produces, supported among the points coming from the exterior, is pulled back to one beside
the surgery link, and a graph off the new cores and the pole pulls back to one off the link.

## Main definitions

* `Canon.RibbonValue.inSphere`

## Main results

* `Canon.RibbonValue.withLoops_isIsotopic_of_motion`
* `Canon.RibbonValue.isIsotopic_of_isCarriedBy_sphere`
* `Canon.RibbonValue.exists_move`
* `Canon.RibbonValue.exists_pullback`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open EmbeddedRibbonGraph Skein.RibbonLevel

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph in the three-sphere, framed by the differential of the inverse projection. -/
def inSphere (G : ClosedGraph C) :
    EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) SphereThree :=
  G.1.map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective

/-- Graphs carried onto one another by the end of an ambient isotopy are isotopic. -/
theorem isIsotopic_of_isCarriedBy_motion {G G' : ClosedGraph C} (Φ : AmbientIsotopy)
    (h : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1) : G.IsIsotopic G' := by
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ.toFun p.1 p.2 := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ.toFun p.1 p.2 := Φ.smooth.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.toFun s) x) := fun s x => by
    have d1 : Differentiable ℝ (Φ.toFun s) :=
      (Φ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have d2 : Differentiable ℝ (Φ.invFun s) :=
      (Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e := ((d2 _).hasFDerivAt.comp x (d1 x).hasFDerivAt).unique
      ((funext (Φ.left_inv s) : Φ.invFun s ∘ Φ.toFun s = id) ▸ hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  exact Relation.EqvGen.trans _ _ _
    (G.isIsotopic_map hg (fun s => LeftInverse.injective (Φ.left_inv s)) himm Φ.map_zero)
    (EmbeddedRibbonGraph.IsCarriedBy.isIsotopic (h.map_id
      (hg.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id))
      (LeftInverse.injective (Φ.left_inv 1)) (himm 1)))

/-- Graphs with loops that an ambient isotopy carries onto one another are isotopic. -/
theorem withLoops_isIsotopic_of_motion {G G' : ClosedGraph C} (L L' : SpatialFramedLink)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (Φ : AmbientIsotopy)
    (hL : ∀ i, ∃ h : CircleReparam, (∀ t, Φ.toFun 1 (L.curve i t) = L'.curve (e i) (h.toFun t)) ∧
      AreFramingsHomotopic (fun t => L'.curve (e i) (h.toFun t))
        (fun t => fderiv ℝ (Φ.toFun 1) (L.curve i t) (L.framing i t))
        (fun t => L'.framing (e i) (h.toFun t)))
    (hG : EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) G.1 G'.1)
    (c : Fin L.numComponents → C)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint L'.toFramedLink.image G'.1.image) :
    (withLoops G L.toFramedLink c hd).IsIsotopic (withLoops G' L'.toFramedLink (c ∘ e.symm) hd') :=
  isIsotopic_of_isCarriedBy_motion Φ
    ((L.isCarriedBy_toRibbonGraph L' e _ hL c).union hG
      (hd.mono_left (FramedLink.image_toRibbonGraph L.toFramedLink c).le)
      (hd'.mono_left (FramedLink.image_toRibbonGraph L'.toFramedLink _).le))

/-- Beside a link, a diffeomorphism isotopic to the identity off the link moves a graph by
isotopy. -/
theorem isIsotopic_withLoops_map (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) E3) {U : Set E3} (hLU : Disjoint L.image U) {h : E3 → E3}
    (hh : IsIsotopicToIdIn (𝓡 3) U h) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
    (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x))
    (c : Fin L.numComponents → C) (hd : Disjoint L.image G.1.image)
    (hd' : Disjoint L.image (ClosedEmbeddedRibbonGraph.map G hs hi hm).1.image) :
    (withLoops G L c hd).IsIsotopic
      (withLoops (ClosedEmbeddedRibbonGraph.map G hs hi hm) L c hd') := by
  obtain ⟨Φ, hΦ, -, h0, h1, K, hK, hKU, hfix⟩ := hh
  subst h1
  have hsm : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => Φ s x := fun s => (Φ s).contMDiff
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => Φ s x) x) := fun s x =>
    ((Φ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hid : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (fun x => Φ 1 x) (L.band i t) = L.band i t := by
    intro i t
    have e : (fun x => Φ 1 x) =ᶠ[𝓝 (L.band i t).proj] id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hk =>
        disjoint_left.1 hLU ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩ (hKU hk)) fun x hx => hfix 1 x hx
    refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (fun x => Φ 1 x) (L.band i t).proj (L.band i t).2 = (L.band i t).2
    rw [e.mfderiv_eq, mfderiv_id]
    rfl
  have hstep := ClosedEmbeddedRibbonGraph.isIsotopic_map (g := fun s x => Φ s x)
    (withLoops G L c hd) hΦ (fun s => (Φ s).injective) himm h0
  refine hstep.trans _ _ _ (.rel _ _ (.of_hasPieces ?_))
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · show Fin.append L.band (ClosedEmbeddedRibbonGraph.map G hs hi hm).1.loop i t =
      tangentMap (𝓡 3) (𝓡 3) (fun x => Φ 1 x) (Fin.append L.band G.1.loop i t)
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · erw [Fin.append_left, Fin.append_left]
      exact (hid j t).symm
    · erw [Fin.append_right, Fin.append_right]
      rfl
  · show Sum.elim (fun e : Fin 0 => e.elim0) (ClosedEmbeddedRibbonGraph.map G hs hi hm).1.edge
        (finSumFinEquiv.symm i) t =
      tangentMap (𝓡 3) (𝓡 3) (fun x => Φ 1 x)
        (Sum.elim (fun e : Fin 0 => e.elim0) G.1.edge (finSumFinEquiv.symm i) t)
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact j.elim0
    · erw [Equiv.symm_apply_apply]
      rfl
  · show Sum.elim (fun e : Fin 0 => e.elim0) (ClosedEmbeddedRibbonGraph.map G hs hi hm).1.coupon
        (finSumFinEquiv.symm i) p =
      Φ 1 (Sum.elim (fun e : Fin 0 => e.elim0) G.1.coupon (finSumFinEquiv.symm i) p)
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact j.elim0
    · erw [Equiv.symm_apply_apply]
      rfl

/-- Graphs of space that an orientation-preserving diffeomorphism of the sphere carries onto one
another are isotopic. -/
theorem isIsotopic_of_isCarriedBy_sphere {G G' : ClosedGraph C}
    (h : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (ho : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) h)
    (hc : EmbeddedRibbonGraph.IsCarriedBy h (inSphere G) (inSphere G')) : G.IsIsotopic G' := by
  have hs : EmbeddedRibbonGraph.IsCarriedBy toSphereThree G.1 (inSphere G) :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨ψ, hψ, -⟩ := EmbeddedRibbonGraph.exists_ambientIsotopy_isCarriedBy h ho
    (hs.trans contMDiff_toSphereThree h.contMDiff
      (fun y => (h.mfderivToContinuousLinearEquiv (by simp) y).injective) hc)
  exact isIsotopic_of_isCarriedBy_motion ψ hψ

/-- An isotopy of the graph that a surgery produces, supported among the points coming from the
exterior, is pulled back to an isotopy beside the link, the class and its values moving along. -/
theorem exists_move (P : SphereSurgery) {G G' : ClosedGraph C}
    (hR : Disjoint P.link.toLink.image G.1.image)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G'))
    {h : E3 → E3}
    (hh : IsIsotopicToIdIn (𝓡 3)
      (toSphereThree ⁻¹' ((P.glue ∘ toSphereThree) '' P.link.toLink.imageᶜ)) h) :
    ∃ (G₂ G₂' : ClosedGraph C)
      (hd : Disjoint P.link.toFramedLink.image G.1.image)
      (hd₂ : Disjoint P.link.toFramedLink.image G₂.1.image),
      G₂'.1.image = h '' G'.1.image ∧ G'.IsIsotopic G₂' ∧
      (G₂'.1.numEdges = G'.1.numEdges ∧ G₂'.1.numCoupons = G'.1.numCoupons) ∧
      (∀ c, (withLoops G P.link.toFramedLink c hd).IsIsotopic
        (withLoops G₂ P.link.toFramedLink c hd₂)) ∧
      Disjoint P.link.toLink.image G₂.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G₂.1 (inSphere G₂') := by
  set U := P.link.toLink.imageᶜ
  set f := P.glue ∘ toSphereThree
  have hU : IsOpen U := by
    refine (isCompact_iUnion fun i => ?_).isClosed.isOpen_compl
    rw [← (P.link.periodic i).image_Icc one_pos 0]
    exact isCompact_Icc.image (P.link.smooth i).continuous
  have hnm : ∀ {x}, x ∈ U → toSphereThree x ∉ P.link.toLink.sphereImage := fun {x} hx =>
    fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy)
  have hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp (K := 𝓡 3) (P := SphereThree)
      (P.gluing.exterior_localDiffeomorph _ (hnm hx))
  have hinj : InjOn f U := fun x hx y hy e =>
    toSphereThree_injective (P.gluing.exterior_injective (hnm hx) (hnm hy) e)
  obtain ⟨hVo, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn hU hf hinj
  set η := invFunOn f U
  set V := toSphereThree ⁻¹' (f '' U)
  have hV : IsOpen V := hVo.preimage continuous_toSphereThree
  set q := η ∘ toSphereThree
  have hfq : ∀ x ∈ V, f (q x) = toSphereThree x ∧ q x ∈ U := fun x hx =>
    ⟨invFunOn_eq hx, invFunOn_mem hx⟩
  have hqs : ∀ x ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ q x := fun x hx =>
    (hη _ hx).comp x contMDiff_toSphereThree.contMDiffAt
  have hqinj : InjOn q V := fun x hx y hy e => toSphereThree_injective <| by
    rw [← (hfq x hx).1, e, (hfq y hy).1]
  have hq : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q x := fun x hx =>
    isLocalDiffeomorphAt_of_injOn hV (fun y hy => (hqs y hy).contMDiffWithinAt) hqinj (fun y hy =>
      by
      have hd : Injective (mfderiv (𝓡 3) (𝓡 3) q y) := fun v w e => by
        have hc : f ∘ q =ᶠ[𝓝 y] toSphereThree :=
          eventually_of_mem (hV.mem_nhds hy) fun z hz => (hfq z hz).1
        have he := hc.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
        rw [mfderiv_comp y ((hf _ (hfq y hy).2).mdifferentiableAt (by simp))
          ((hqs y hy).mdifferentiableAt (by simp))] at he
        refine mfderiv_toSphereThree_injective y ?_
        rw [← he]
        exact congrArg (mfderiv (𝓡 3) (𝓡 3) f (q y)) e
      let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) q y
      exact ⟨hd, LinearMap.surjective_of_injective (f := D.toLinearMap) hd⟩) hx
  obtain ⟨H, hH, hHq⟩ := hh.exists_push hV hq hqinj
  obtain ⟨Hs, hHs, hHsf⟩ := hh.exists_push hV (f := toSphereThree)
    (fun x _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree x) toSphereThree_injective.injOn
  -- the three diffeomorphisms
  obtain ⟨H', hH', hHl, hHr⟩ := hH.exists_inverse
  obtain ⟨Hi, hHi, hHsl, hHsr⟩ := hHs.exists_inverse
  obtain ⟨Φ, rfl⟩ := hh.exists_diffeomorph
  obtain ⟨Ψ, rfl⟩ := hH.exists_diffeomorph
  obtain ⟨Ψ', rfl⟩ := hH'.exists_diffeomorph
  obtain ⟨Ξ, rfl⟩ := hHs.exists_diffeomorph
  obtain ⟨Ξ', rfl⟩ := hHi.exists_diffeomorph
  have hqU : q '' V ⊆ U := image_subset_iff.2 fun x hx => (hfq x hx).2
  -- the motion in the sphere covers the one in space, and is conjugate to the one beside the link
  have hΞ : ∀ x, Ξ (toSphereThree x) = toSphereThree (Φ x) := fun x => by
    by_cases hx : x ∈ V
    · exact hHsf x hx
    · rw [hh.apply_of_notMem hx]
      exact hHs.apply_of_notMem fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy)
  have hΨU : ∀ y ∈ U, Ψ y ∈ U := (hH.mono hqU).mapsTo
  have hconj : ∀ y ∈ U, f (Ψ y) = Ξ (f y) := fun y hy => by
    by_cases hn : f y = SphereThree.northPole
    · have h1 : y ∉ q '' V := by
        rintro ⟨x, hx, rfl⟩
        exact toSphereThree_ne_northPole x ((hfq x hx).1.symm.trans hn)
      rw [hH.apply_of_notMem h1, hn]
      exact (hHs.apply_of_notMem fun ⟨x, _, e⟩ => toSphereThree_ne_northPole x e).symm
    · have hx : ofSphereThree (f y) ∈ V := by
        show toSphereThree _ ∈ f '' U
        rw [toSphereThree_ofSphereThree hn]
        exact mem_image_of_mem f hy
      have hy' : q (ofSphereThree (f y)) = y := by
        show η (toSphereThree _) = y
        rw [toSphereThree_ofSphereThree hn]
        exact hinj.leftInvOn_invFunOn hy
      calc f (Ψ y) = f (q (Φ (ofSphereThree (f y)))) := by rw [← hHq _ hx, hy']
        _ = toSphereThree (Φ (ofSphereThree (f y))) := (hfq _ (hh.mapsTo hx)).1
        _ = Ξ (f y) := by rw [← hΞ, toSphereThree_ofSphereThree hn]
  have hGU : G.1.image ⊆ U := fun y hy hyL => disjoint_left.1 hR hyL hy
  have hinjD : ∀ (e : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) x, Injective (mfderiv (𝓡 3) (𝓡 3) e x) := fun e x =>
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  let G₂ : ClosedGraph C := G.map Ψ.contMDiff Ψ.injective (hinjD Ψ)
  let G₂' : ClosedGraph C := G'.map Φ.contMDiff Φ.injective (hinjD Φ)
  have himg : G₂'.1.image = Φ '' G'.1.image :=
    G'.1.image_map Φ.contMDiff Φ.injective (hinjD Φ)
  have himg₂ : G₂.1.image = Ψ '' G.1.image := G.1.image_map Ψ.contMDiff Ψ.injective (hinjD Ψ)
  have hd₂ : Disjoint P.link.toLink.image G₂.1.image := by
    rw [himg₂]
    exact disjoint_right.2 fun _ ⟨y, hy, e⟩ hL => hΨU y (hGU hy) (e ▸ hL)
  refine ⟨G₂, G₂', P.link.toFramedLink_image_eq ▸ hR, P.link.toFramedLink_image_eq ▸ hd₂, himg,
    ?_, ⟨rfl, rfl⟩, fun c => ?_, hd₂, ?_⟩
  · obtain ⟨Θ, hΘ, -, hΘ0, hΘ1, -⟩ := hh
    have h := ClosedEmbeddedRibbonGraph.isIsotopic_map (g := fun s x => Θ s x) G' hΘ
      (fun s => (Θ s).injective) (fun s x => hinjD (Θ s) x) hΘ0
    have key : ∀ (v : E3 → E3) (hv : ContMDiff (𝓡 3) (𝓡 3) ∞ v) (hvi : Injective v)
        (hvm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) v x)), v = Φ →
        G'.IsIsotopic (G'.map hv hvi hvm) → G'.IsIsotopic G₂' := by
      rintro v hv hvi hvm rfl h'
      exact h'
    exact key _ _ _ _ hΘ1 h
  · exact isIsotopic_withLoops_map G P.link.toFramedLink
      (U := q '' V) (P.link.toFramedLink_image_eq ▸ disjoint_left.2 fun y hy hyV => hqU hyV hy)
      hH Ψ.contMDiff Ψ.injective (hinjD Ψ) c _ _
  · have h1 : EmbeddedRibbonGraph.IsCarriedBy (f ∘ Ψ) G.1
        ((inSphere G').map Ξ.contMDiff Ξ.injective fun y =>
          (Ξ.mfderivToContinuousLinearEquiv (by simp) y).injective) :=
      (hc.comp_map Ξ.contMDiff Ξ.injective _ fun x hx =>
        (hf x (hGU hx)).mdifferentiableAt (by simp)).congr fun x hx =>
          eventually_of_mem (hU.mem_nhds (hGU hx)) hconj
    have h2 := h1.map_source Ψ.contMDiff Ψ.injective (hinjD Ψ) fun x hx =>
      (hf _ (hΨU x (hGU hx))).mdifferentiableAt (by simp)
    refine cast (congrArg _ ?_) h2
    show _ = inSphere G₂'
    have hloop : ∀ v : TangentBundle (𝓡 3) E3,
        tangentMap (𝓡 3) (𝓡 3) Ξ (tangentMap (𝓡 3) (𝓡 3) toSphereThree v) =
          tangentMap (𝓡 3) (𝓡 3) toSphereThree (tangentMap (𝓡 3) (𝓡 3) Φ v) := fun v => by
      have e₁ := tangentMap_comp_at v (Ξ.mdifferentiable (by simp) _)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      have e₂ := tangentMap_comp_at v (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (Φ.mdifferentiable (by simp) v.proj)
      rw [← e₁, ← e₂, show Ξ ∘ toSphereThree = toSphereThree ∘ Φ from funext hΞ]
    simp only [inSphere, EmbeddedRibbonGraph.map, G₂',
      ClosedEmbeddedRibbonGraph.map, hloop]
    congr 1
    exact funext fun c => funext fun p => hΞ _

/-- A graph that misses the new cores and the point at infinity pulls back off the link. -/
theorem exists_pullback (P : SphereSurgery) (G' : ClosedGraph C)
    (hcore : ∀ i t, P.core i (t, 0) ∉ toSphereThree '' G'.1.image)
    (hpole : P.glue SphereThree.northPole ∉ toSphereThree '' G'.1.image) :
    ∃ G : ClosedGraph C, Disjoint P.link.toLink.image G.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G') := by
  have himg : (inSphere G').image = toSphereThree '' G'.1.image := G'.1.image_map _ _ _
  exact P.gluing.exists_isCarriedBy (inSphere G') G'.2 (by rwa [himg]) (by rwa [himg])

end Canon.RibbonValue

end
