import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold3.YFiltration.Classes
import Canon.Bridge.Proofs.Manifold3.YFiltration.FlatModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.StandardTubesSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Domain

/-!
# The two filtrations by Y-graphs

The bijection of the classes of homology spheres carries `Manifold3.yFiltration` to
`Canon.yGraphFiltration`, once the flat Y-clasper with its six solid tori is compared with the
standard handlebody of genus three with its six tubes: an embedding `J` of the handlebody in the
region covered by the charts, with standard tubes that go to the solid tori, gives one inclusion,
and an embedding `K` the other way, with standard tubes that are the images of the solid tori,
gives the other.

## Main results

* `Clasper.map_yFiltration_le`: the inclusion that uses `J`.
* `Clasper.yGraphFiltration_le_map`: the inclusion that uses `K`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- A map which is injective, smooth and orientation preserving on the standard handlebody is a
Y-graph. -/
theorem isYGraph_of_preservesAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {f : EuclideanSpace ℝ (Fin 3) → M}
    (hinj : InjOn f Canon.yGraphDomain)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f Canon.yGraphDomain)
    (hor : ∀ p ∈ Canon.yGraphDomain, (Manifold.Orientation.euclidean 3).PreservesAt o f p) :
    Canon.IsYGraph o.toOther f := by
  have hD := Canon.isOpen_yGraphDomain
  have hloc : ∀ p ∈ Canon.yGraphDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hD.mem_nhds hp] with q hq using hf.contMDiffAt (hD.mem_nhds hq))
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor p hp))
  have hh : IsLocalHomeomorphOn f Canon.yGraphDomain :=
    IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞) fun p => hloc p p.2
  refine ⟨.of_continuous_injective_isOpenMap (hf.continuousOn.comp_continuous
    continuous_subtype_val fun p => p.2) (fun p q h => Subtype.ext (hinj p.2 q.2 h))
    (isOpenMap_iff_nhds_le.2 fun p => le_of_eq ?_), hloc, fun p hp => ?_⟩
  · show 𝓝 (f p) = Filter.map (fun q : Canon.yGraphDomain => f q) (𝓝 p)
    rw [← hh.map_nhds_eq p.2, ← hD.isOpenEmbedding_subtypeVal.map_nhds_eq p, Filter.map_map]
    rfl
  · have h := ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o f p).1 (hor p hp)
    show Canon.PreservesOrientation _ ((Canon.standardOrientation 3).orient p) _
    rw [← Manifold.Orientation.toOther_euclidean]
    exact h

/-- A solid torus of the flat Y-clasper depends on its angle only modulo `2π`. -/
theorem flatYTube_eq_of_exp_eq (c : Bool × Fin 3) {s t : ℝ} (h : Circle.exp s = Circle.exp t)
    (w : ℂ) : flatYTube c (s, w) = flatYTube c (t, w) := by
  have h' : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
    simpa using congrArg (fun z : Circle => (z : ℂ)) h
  simp only [flatYTube, placeTube, discMap, stdTube_eq_of_exp_eq h']

/-- The inclusion of the filtration of this library in that of the other, given an embedding of
the standard handlebody in the region of the flat Y-clasper with standard tubes that go to the
solid tori. -/
theorem map_yFiltration_le {J : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ}
    {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {π : Bool × Fin 3 ≃ Bool × Fin 3} (hθ : Canon.IsStandardYGraphTubes θ)
    (hJinj : InjOn J Canon.yGraphDomain)
    (hJ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ J Canon.yGraphDomain)
    (hJo : ∀ p ∈ Canon.yGraphDomain,
      (Manifold.Orientation.euclidean 3).PreservesAt stdOr J p)
    (hJD : MapsTo J Canon.yGraphDomain flatYDomain)
    (hJθ : ∀ c q, J (θ c q) = tubeCircleForm flatYTube (π c) q)
    (R : Type) [CommRing R] (d : ℕ) :
    (Manifold3.yFiltration R d).map
        (Finsupp.lmapDomain R R Manifold3.HomologySphereClass.otherEquiv) ≤
      Canon.yGraphFiltration R d := by
  classical
  rw [Manifold3.yFiltration, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, ⟨M, S, κ, hM, U, W, hW, hS, hU, hsurg, rfl⟩, rfl⟩
  choose F σ s hFinj hF hFo hFU hFκ using fun i => (hS i).2.exists_flatYModel (hS i).1
  let e : Fin d → EuclideanSpace ℝ (Fin 3) → M.carrier := fun i => F i ∘ J
  let τ : Fin d × Bool × Fin 3 → Circle × ℂ → M.carrier := fun c => e c.1 ∘ θ c.2
  have he : Canon.IsYGraphFamily M.orientation.toOther e := by
    refine ⟨fun i => isYGraph_of_preservesAt ((hFinj i).comp hJinj hJD)
      ((hF i).comp hJ hJD) fun p hp => ?_, fun i j hij => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (hFo i _ (hJD hp)) (hJo p hp)
        (((hF i).contMDiffAt (isOpen_flatYDomain.mem_nhds (hJD hp))).mdifferentiableAt (by simp))
        ((hJ.contMDiffAt (Canon.isOpen_yGraphDomain.mem_nhds hp)).mdifferentiableAt (by simp))
    · refine (hU hij).mono ?_ ?_ <;>
        · rw [← hFU, image_comp]
          exact image_mono hJD.image_subset
  refine ⟨Canon.OrientedHomologySphere.ofBundled M hM, e, τ,
    fun T => Canon.OrientedHomologySphere.ofBundled (W T) (hW T),
    ⟨he, θ, hθ, fun _ _ => rfl⟩, fun T => ?_,
    Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
  -- the solid tori of the subfamily, numbered as the tubes
  obtain ⟨ψ₀, f₀, g₀⟩ := (hsurg T).isFramedSurgery
  let ε : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} ≃ Σ i : T, Fin (S i).numEdges × Bool :=
    { toFun := fun c => ⟨⟨c.1.1, c.2⟩, σ c.1.1 (π c.1.2)⟩
      invFun := fun p => ⟨(p.1.1, π.symm ((σ p.1.1).symm p.2)), p.1.2⟩
      left_inv := fun c => by simp
      right_inv := fun ⟨i, x⟩ => by simp }
  have g₁ := g₀.reindex ε
  let ρ : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} →
      (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) := fun c =>
    if s c.1.1 (π c.1.2) then Canon.tubeReversal else Diffeomorph.refl _ _ _
  have hρ : ∀ c, ρ c = Canon.tubeReversal ∨ ρ c = Diffeomorph.refl _ _ _ := fun c => by
    by_cases h : s c.1.1 (π c.1.2) <;> simp [ρ, h]
  have hρ0 : ∀ c q, (ρ c q).2 = 0 ↔ q.2 = 0 := fun c q => by
    rcases hρ c with h | h <;> simp [h, Canon.tubeReversal_apply]
  have hρr : ∀ c (T : Circle × ℂ → M.carrier), range (T ∘ ρ c) = range T := fun c T =>
    (ρ c).surjective.range_comp T
  have hl : Canon.IsFramedLinkTubes M.orientation.toOther fun c =>
      ((tubeCircleForm fun p : Σ i : T, Fin (S i).numEdges × Bool => κ p.1 p.2) ∘ ε) c ∘ ρ c := by
    refine ⟨fun c => ?_, fun a b hab => ?_, g₁.link.finite⟩
    · rcases hρ c with h | h <;> rw [h]
      · exact (g₁.link.tube c).comp_tubeReversal
      · exact g₁.link.tube c
    · simp only [hρr]
      exact g₁.link.disjoint hab
  have g₂ := g₁.precomp ρ ρ hl hρ0 hρ0 fun c q hq => by
    rcases hρ c with h | h <;> rw [h]
    · exact Canon.tubeReversal_exchangeCircles hq
    · rfl
  have hτ : Canon.IsFramedLinkTubes M.orientation.toOther
      fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} => τ c := by
    refine ⟨fun c => (hθ.1 c.1.2).1.1.comp_of_subset (hθ.1 c.1.2).2
      (fun p hp q hq h => congrArg Subtype.val ((he.yGraph c.1.1).isOpenEmbedding.injective
        (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h))
      (he.yGraph c.1.1).isLocalDiffeomorphAt (he.yGraph c.1.1).orientation,
      fun a b hab => ?_, inferInstance⟩
    show Disjoint (range (e a.1.1 ∘ θ a.1.2)) (range (e b.1.1 ∘ θ b.1.2))
    rw [range_comp, range_comp]
    by_cases h1 : a.1.1 = b.1.1
    · rw [h1]
      refine disjoint_image_image fun p hp q hq e' => ?_
      exact (hθ.2 fun h => hab (Subtype.ext (Prod.ext h1 h))).ne_of_mem hp hq
        (congrArg Subtype.val ((he.yGraph b.1.1).isOpenEmbedding.injective
          (a₁ := ⟨p, (hθ.1 _).2 hp⟩) (a₂ := ⟨q, (hθ.1 _).2 hq⟩) e'))
    · exact (he.disjoint h1).mono (image_mono (hθ.1 _).2) (image_mono (hθ.1 _).2)
  obtain ⟨_, g₃⟩ := g₂.of_germ hτ (δ := fun _ => 1) (fun _ => one_pos) fun c q hq => by
    show F c.1.1 (J (θ c.1.2 q)) =
      κ c.1.1 (σ c.1.1 (π c.1.2)) (Complex.arg ((ρ c q).1 : ℂ), (ρ c q).2)
    have hq' : ‖(ρ c q).2‖ ≤ 1 := by
      rcases hρ c with h | h <;> simp [h, Canon.tubeReversal_apply, hq.le]
    rw [hJθ, hFκ _ _ _ _ hq', tubeCircleForm]
    congr 1
    by_cases h : s c.1.1 (π c.1.2)
    · simp only [h, ρ, if_true, Canon.tubeReversal_apply]
      simp only [Clasper.turn, if_true, turnOver, Complex.conj_conj]
      refine flatYTube_eq_of_exp_eq _ ?_ _
      rw [Circle.exp_neg, Circle.exp_arg, Circle.exp_arg, inv_inv]
    · simp [h, ρ, Clasper.turn]
  exact ⟨_, _, g₃⟩

/-- The inclusion of the filtration of the other part of the library in that of this one, given an embedding
of the region of the flat Y-clasper in the standard handlebody with standard tubes that are the
images of the solid tori. -/
theorem yGraphFiltration_le_map {K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {π : Bool × Fin 3 ≃ Bool × Fin 3} (hθ : Canon.IsStandardYGraphTubes θ)
    (hKinj : InjOn K flatYDomain)
    (hK : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ K flatYDomain)
    (hKo : ∀ y ∈ flatYDomain, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K y)
    (hKD : MapsTo K flatYDomain Canon.yGraphDomain)
    (hKθ : ∀ c q, θ c q = K (tubeCircleForm flatYTube (π c) q))
    (R : Type) [CommRing R] (d : ℕ) :
    Canon.yGraphFiltration R d ≤ (Manifold3.yFiltration R d).map
        (Finsupp.lmapDomain R R Manifold3.HomologySphereClass.otherEquiv) := by
  classical
  rw [Manifold3.yFiltration, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨P, e, τ, N, ⟨he, θ', hθ', hτ⟩, hsurg, rfl⟩
  let M := BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold
  let W := fun T => BordismB.ClosedOrientedManifold.ofOther (N T).toClosedOrientedManifold
  have hW := fun T => Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther (N T)
  let F : Fin d → ℝ × ℂ → M.carrier := fun i => e i ∘ K
  have hej : ∀ i, InjOn (e i) Canon.yGraphDomain := fun i p hp q hq h =>
    congrArg Subtype.val ((he.yGraph i).isOpenEmbedding.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
  have heo : ∀ i, ∀ p ∈ Canon.yGraphDomain,
      (Manifold.Orientation.euclidean 3).PreservesAt M.orientation (e i) p := fun i p hp => by
    refine ((Manifold.Orientation.euclidean 3).preservesAt_iff_other M.orientation (e i) p).2 ?_
    show Canon.PreservesOrientation _ ((Manifold.Orientation.euclidean 3).toOther.orient p) _
    rw [Manifold.Orientation.toOther_euclidean]
    exact (he.yGraph i).orientation p hp
  choose G σ hG hκ using fun i => exists_isYGraph_isSurgeryTube (o := M.orientation) (J := F i)
    ((hej i).comp hKinj hKD)
    (fun y hy => (((he.yGraph i).isLocalDiffeomorphAt _ (hKD hy)).contMDiffAt.comp_contMDiffWithinAt
      y (hK y hy)))
    fun y hy => Manifold.Orientation.PreservesAt.comp (heo i _ (hKD hy)) (hKo y hy)
      (((he.yGraph i).isLocalDiffeomorphAt _ (hKD hy)).mdifferentiableAt (by simp))
      ((hK.contMDiffAt (isOpen_flatYDomain.mem_nhds hy)).mdifferentiableAt (by simp))
  refine ⟨_, ⟨M, G, fun i x => F i ∘ flatYTube (σ i x),
    Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther P,
    fun i => F i '' flatYDomain, W, hW, fun i => ⟨hG i, hκ i⟩, fun i j hij => ?_, fun T => ?_,
    rfl⟩, Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
  · refine (he.disjoint hij).mono ?_ ?_ <;>
      · exact image_subset_iff.2 fun y hy => mem_image_of_mem _ (hKD hy)
  · -- pass to the standard tubes that are the images of the solid tori
    have hT : Canon.IsYGraphFamily P.orientation fun i : T => e i :=
      ⟨fun i => he.yGraph i, fun a b hab => he.disjoint fun h => hab (Subtype.ext h)⟩
    let ε : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} ≃ T × Bool × Fin 3 :=
      { toFun := fun c => (⟨c.1.1, c.2⟩, c.1.2)
        invFun := fun c => ⟨(c.1.1, c.2), c.1.2⟩
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    obtain ⟨ψ₀, f₀, g₀⟩ := hsurg T
    have h₁ : Canon.IsFramedSurgery P.orientation (N T).orientation
        fun x : T × Bool × Fin 3 => e x.1 ∘ θ' x.2 := by
      have g₁ := g₀.reindex ε.symm
      rw [show (fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} => τ c) ∘ ε.symm =
        fun x : T × Bool × Fin 3 => e x.1 ∘ θ' x.2 from funext fun x => hτ _ _] at g₁
      exact ⟨_, _, g₁⟩
    have h₂ := (hT.isFramedSurgery_standardTubes hθ' hθ h₁).reindex
      (show (Σ i : T, Fin (G i).numEdges × Bool) ≃ T × Bool × Fin 3 from
        { toFun := fun p => (p.1, π.symm (σ p.1 p.2))
          invFun := fun x => ⟨x.1, (σ x.1).symm (π x.2)⟩
          left_inv := fun ⟨i, x⟩ => by simp
          right_inv := fun x => by simp })
    have h₃ := isTubeSurgery_of_isFramedSurgery (oM := M.orientation) (oN := (W T).orientation) h₂
    convert h₃ using 1
    funext p q
    show e p.1 (K (flatYTube (σ p.1 p.2) q)) =
      e p.1 (θ (π.symm (σ p.1 p.2)) (Circle.exp q.1, q.2))
    rw [hKθ, π.apply_symm_apply, tubeCircleForm]
    refine congrArg (e p.1 ∘ K) (flatYTube_eq_of_exp_eq _ ?_ _).symm
    rw [Circle.exp_arg]

end Clasper

end
