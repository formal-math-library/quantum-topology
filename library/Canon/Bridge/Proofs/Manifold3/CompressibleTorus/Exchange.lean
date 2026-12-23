/-
The exchange of a cube with a knotted hole for a solid torus in three-space.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Sides
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SphereFilling
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusTheorem
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.TubeSide
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# A torus in three-space

A bicollared torus in `ℝ³` either bounds a solid torus there, or its unbounded side `Y` embeds
again, by a map fixed outside a ball, so that what is left is a solid torus: in the 3-sphere the
side of infinity is a solid torus by Alexander's theorem, and it is carried to the standard one.
The bounded side is then a cube with a knotted hole, exchanged for a solid torus.

## Main results

* `Manifold3.CompressibleTorus.exists_tube_or_exchange`
-/

noncomputable section

open Set Metric Topology Function
open Canon (SphereThree SolidTorus IsTube toSphereThree ofSphereThree)
open Canon.SphereThree (northPole)

namespace Manifold3.CompressibleTorus

/-- A point of the boundary of a tube has nearby points outside the tube. -/
theorem boundary_mem_closure_compl {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}
    (hτ : IsTube τ) (t : Canon.Torus) : τ (SolidTorus.boundaryMap t) ∈ closure (range τ)ᶜ := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hc : Continuous fun s : ℝ => f (t.1, (1 + s) • (t.2 : ℂ)) :=
    hf.continuous.comp (by fun_prop)
  have h := mem_closure_image (x := (0 : ℝ)) hc.continuousAt
    (s := Ioi 0) (by rw [closure_Ioi]; exact self_mem_Ici)
  simp only [add_zero, one_smul] at h
  rw [hτf]
  refine closure_mono ?_ h
  rintro _ ⟨s, hs, rfl⟩ ⟨q, hq⟩
  have h2 := congrArg (fun z : ℂ => ‖z‖) (congrArg Prod.snd (hf.injective ((hτf q).symm.trans hq)))
  simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 1 + s by linarith [show (0 : ℝ) < s from hs])] at h2
  linarith [mem_closedBall_zero_iff.1 q.2.2, show (0 : ℝ) < s from hs]

/-- A tube is a closed set with interior points whose frontier is its boundary torus, and it is
not the whole space. -/
theorem tube_region {X : Type*} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X}
    (hτ : IsTube τ) :
    IsOpen (τ '' SolidTorus.openPart) ∧ IsClosed (range τ) ∧
      frontier (range τ) ⊆ τ '' range SolidTorus.boundaryMap ∧ (interior (range τ)).Nonempty ∧
      range τ ≠ univ := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hO : IsOpen (τ '' SolidTorus.openPart) := by
    rw [show τ = fun p : SolidTorus => f (p.1, p.2) from funext hτf, Canon.image_openPart_eq f]
    exact hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  refine ⟨hO, (isCompact_range hτ.isEmbedding.continuous).isClosed, fun y hy => ?_,
    ⟨τ (1, ⟨0, by simp⟩), interior_maximal (image_subset_range _ _) hO
      (mem_image_of_mem τ (by simp [SolidTorus.openPart]))⟩, fun h => ?_⟩
  · obtain ⟨q, rfl⟩ := (isCompact_range hτ.isEmbedding.continuous).isClosed.frontier_subset hy
    rcases (Canon.openPart_union_range_boundaryMap ▸ mem_univ q :
      q ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap) with hq | hq
    · exact absurd (interior_maximal (image_subset_range _ _) hO (mem_image_of_mem τ hq)) hy.2
    · exact mem_image_of_mem τ hq
  · have := boundary_mem_closure_compl hτ (1, 1)
    simp [h] at this

/-- A tube in the 3-sphere that misses the pole is a tube of three-space. -/
theorem exists_tube_lift {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hp : northPole ∉ range τ) :
    ∃ τ' : SolidTorus → EuclideanSpace ℝ (Fin 3), IsTube τ' ∧
      ∀ q, toSphereThree (τ' q) = τ q := by
  obtain ⟨f, hf, hfr, hτf⟩ :=
    hτ.exists_extension_subset (U := ({northPole}ᶜ : Set SphereThree)) isOpen_compl_singleton
      fun y hy h => hp ((mem_singleton_iff.1 h : y = northPole) ▸ hy)
  have h : ∀ q, toSphereThree (ofSphereThree (f q)) = f q := fun q =>
    Canon.toSphereThree_ofSphereThree (hfr (mem_range_self q))
  refine ⟨fun q => ofSphereThree (f (q.1, q.2)), ⟨fun q => ofSphereThree (f q), ?_, fun q => rfl⟩,
    fun q => (h _).trans (hτf q).symm⟩
  refine IsOpenEmbedding.of_comp _ Canon.isOpenEmbedding_toSphereThree ?_
  rw [show toSphereThree ∘ (fun q => ofSphereThree (f q)) = f from funext h]
  exact hf

/-- Far points of three-space lie in any given open set around the pole. -/
theorem exists_radius {U : Set SphereThree} (hU : IsOpen U) (hp : northPole ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, toSphereThree x ∉ U → ‖x‖ < R := by
  have hne : ∀ y ∈ Uᶜ, y ∈ ({northPole}ᶜ : Set SphereThree) := fun y hy h => hy (h ▸ hp)
  obtain ⟨r, hr⟩ := ((hU.isClosed_compl.isCompact).image_of_continuousOn
    (Canon.continuousOn_ofSphereThree.mono hne)).isBounded.subset_ball 0
  refine ⟨max r 1, lt_max_of_lt_right one_pos, fun x hx => lt_of_lt_of_le ?_ (le_max_left _ _)⟩
  exact mem_ball_zero_iff.1 (hr ⟨_, hx, Canon.ofSphereThree_toSphereThree x⟩)

/-- An injective continuous map of the 3-sphere into itself is bijective. -/
theorem surjective_of_injective {H : SphereThree → SphereThree} (hc : Continuous H)
    (hi : Injective H) : Surjective H := by
  have hS : ∀ y : SphereThree, y ∈ Canon.manifoldInterior 3 SphereThree := fun y => by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)]
    trivial
  have hopen : IsOpen (range H) := by
    rw [← image_univ]
    exact Canon.isOpenMap_of_injective_interior hS hS hc hi _ isOpen_univ
  have : ConnectedSpace SphereThree := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 zero_le_one)
  exact range_eq_univ.1
    (IsClopen.eq_univ ⟨(isCompact_range hc).isClosed, hopen⟩ (range_nonempty H))

/-- A bicollared torus in three-space bounds a solid torus, or its unbounded side embeds again,
fixed outside a ball, with a solid torus as what is left. -/
theorem exists_tube_or_exchange {θ : Canon.Torus × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : IsOpenEmbedding θ) :
    (∃ τ : SolidTorus → EuclideanSpace ℝ (Fin 3), IsTube τ ∧
      τ '' range SolidTorus.boundaryMap = range fun x => θ (x, 0)) ∨
    ∃ (R : ℝ) (Y : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σ : SolidTorus → EuclideanSpace ℝ (Fin 3)),
      0 < R ∧ IsClosed Y ∧ frontier Y ⊆ range (fun x => θ (x, 0)) ∧
      range (fun x => θ (x, 0)) ⊆ Y ∧ Yᶜ.Nonempty ∧ Yᶜ ⊆ ball 0 R ∧
      ContinuousOn g Y ∧ InjOn g Y ∧ (∀ x, R ≤ ‖x‖ → g x = x) ∧ IsTube σ ∧
      range σ ⊆ ball 0 R ∧ g '' Y ∪ range σ = univ ∧
      g '' Y ∩ range σ = g '' range (fun x => θ (x, 0)) ∧
      σ '' range SolidTorus.boundaryMap = g '' range (fun x => θ (x, 0)) := by
  classical
  let ι := toSphereThree
  obtain ⟨τ, hτ, hτb⟩ := Canon.exists_tube_of_bicollared_torus Canon.Smoothing.handleStraightens
    (Canon.isOpenEmbedding_toSphereThree.comp hθ)
  have hlev : ∀ t, ∃ x, τ (SolidTorus.boundaryMap t) = ι (θ (x, 0)) := fun t => by
    obtain ⟨x, hx⟩ := hτb.subset (mem_image_of_mem τ (mem_range_self t))
    exact ⟨x, hx.symm⟩
  have hlev' : ∀ x, ∃ t, τ (SolidTorus.boundaryMap t) = ι (θ (x, 0)) := fun x => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hτb.superset (mem_range_self x)
    exact ⟨t, ht⟩
  by_cases hp : northPole ∈ range τ
  swap
  · obtain ⟨τ', hτ', hτ'e⟩ := exists_tube_lift hτ hp
    refine Or.inl ⟨τ', hτ', Canon.toSphereThree_injective.image_injective ?_⟩
    rw [image_image, ← range_comp' toSphereThree]
    simp only [hτ'e]
    exact hτb
  obtain ⟨hO, hTc, hTfr, -, hTne⟩ := tube_region hτ
  set O := τ '' SolidTorus.openPart
  have hpO : northPole ∈ O := by
    obtain ⟨q, hq⟩ := hp
    rcases (Canon.openPart_union_range_boundaryMap ▸ mem_univ q :
      q ∈ SolidTorus.openPart ∪ range SolidTorus.boundaryMap) with h | ⟨t, rfl⟩
    · exact ⟨q, h, hq⟩
    · obtain ⟨x, hx⟩ := hlev t
      exact absurd (hx.symm.trans hq) (Canon.toSphereThree_ne_northPole _)
  obtain ⟨R, hR, hRO⟩ := exists_radius hO hpO
  have hfar : ∀ x, R ≤ ‖x‖ → ι x ∈ O := fun x hx => by_contra fun h => (hRO x h).not_ge hx
  -- the side of infinity, carried to the standard tube
  let T : SolidTorus ≃ₜ range τ := hτ.isEmbedding.toHomeomorph
  let ψ : SphereThree → SphereThree := fun y =>
    if h : y ∈ range τ then Canon.standardTube (T.symm ⟨y, h⟩) else y
  have hψ : ∀ q, ψ (τ q) = Canon.standardTube q := fun q => by
    simp only [ψ, dif_pos (mem_range_self q)]
    exact congrArg Canon.standardTube (T.symm_apply_eq.2 (Subtype.ext rfl))
  have hstd : IsTube Canon.standardTube :=
    ⟨Canon.standardTubeMap, Canon.isOpenEmbedding_standardTubeMap, fun q => rfl⟩
  have hψc : ContinuousOn ψ (range τ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hstd.isEmbedding.continuous.comp T.symm.continuous).congr fun y =>
      (dif_pos y.2 : ψ y = _).symm
  have hψi : InjOn ψ (range τ) := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
    rw [hψ, hψ] at h
    rw [hstd.isEmbedding.injective h]
  -- the far shell, and a homeomorphism of the sphere which is the transport there
  let D : Set SphereThree := insert northPole (ι '' {x | R < ‖x‖})
  have hDO : D ⊆ O := insert_subset hpO (image_subset_iff.2 fun x hx => hfar x (le_of_lt hx))
  have hDc : IsPreconnected D := by
    have hA : IsPreconnected {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} := by
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
        rw [← Module.finrank_eq_rank]; exact_mod_cast by simp
      have := ((isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
        (isPreconnected_Ioi (a := R))).image
          (fun p => p.2 • p.1) (by fun_prop)
      convert this using 1
      ext x
      symm
      constructor
      · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
        show R < ‖r • u‖
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
          Real.norm_of_nonneg (hR.le.trans (le_of_lt hr))]
        exact hr
      · intro hx
        have hx0 : ‖x‖ ≠ 0 := (hR.trans hx).ne'
        refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
        · show ‖x‖ • ‖x‖⁻¹ • x = x
          rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]
    refine (hA.image ι Canon.continuous_toSphereThree.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine mem_closure_iff.2 fun U hU hpU => ?_
    obtain ⟨r, hr, hrU⟩ := exists_radius hU hpU
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (r + R)
    have hx : ‖x‖ = r + R := by simp [x, abs_of_pos (by linarith : (0 : ℝ) < r + R)]
    exact ⟨ι x, by_contra fun h => by linarith [hrU x h],
      mem_image_of_mem ι (show R < ‖x‖ by linarith)⟩
  have hsph : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ι x ∈ O := fun x hx =>
    hfar x (mem_sphere_zero_iff_norm.1 hx).ge
  have hOT : O ⊆ range τ := image_subset_range _ _
  obtain ⟨χ, hχc, hχi, hχψ, hχD⟩ := Canon.exists_injOn_extension_of_frontier
    (F := EuclideanSpace ℝ (Fin 3)) (by simp) (K := closedBall 0 R) (isCompact_closedBall 0 R)
    (convex_closedBall 0 R) ⟨0, ball_subset_interior_closedBall (mem_ball_self hR)⟩
    (N := ι ⁻¹' O) (hO.preimage Canon.continuous_toSphereThree)
    (by rw [frontier_closedBall _ hR.ne']; exact hsph) (G := ψ ∘ ι)
    (hψc.comp Canon.continuous_toSphereThree.continuousOn fun x hx => hOT hx)
    (fun x hx y hy h => Canon.toSphereThree_injective (hψi (hOT hx) (hOT hy) h))
    (C := ψ '' D) (hDc.image ψ (hψc.mono (hDO.trans hOT))) ⟨_, mem_image_of_mem ψ (mem_insert _ _)⟩
    (by
      rw [frontier_closedBall _ hR.ne', disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, h⟩
      rw [← hψi (hOT (hsph x hx)) (hOT (hDO hy)) h] at hy
      rcases hy with hy | ⟨x', hx', hx''⟩
      · exact Canon.toSphereThree_ne_northPole x hy
      · rw [Canon.toSphereThree_injective hx''] at hx'
        exact (mem_sphere_zero_iff_norm.1 hx).not_gt hx')
  rw [frontier_closedBall _ hR.ne'] at hχψ
  let A := ι '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  let B := D ∪ ι '' sphere (0 : EuclideanSpace ℝ (Fin 3)) R
  have hA : IsClosed A :=
    ((isCompact_closedBall 0 R).image Canon.continuous_toSphereThree).isClosed
  have hB : B = (ι '' ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ := by
    ext y
    rcases em (y = northPole) with rfl | hy
    · simp only [mem_compl_iff, show northPole ∈ B from Or.inl (mem_insert _ _), true_iff]
      rintro ⟨x, -, hx⟩
      exact Canon.toSphereThree_ne_northPole x hx
    · obtain ⟨x, rfl⟩ : y ∈ range ι := Canon.range_toSphereThree.superset hy
      simp only [B, D, mem_union, mem_insert_iff, hy, false_or, mem_compl_iff,
        Canon.toSphereThree_injective.mem_set_image, ι, mem_ofPred_eq, mem_sphere_zero_iff_norm,
        mem_ball_zero_iff, not_lt]
      exact ⟨fun h => h.elim le_of_lt ge_of_eq, fun h => h.lt_or_eq.imp id Eq.symm⟩
  have hBc : IsClosed B := hB ▸
    (Canon.isOpenEmbedding_toSphereThree.isOpenMap _ isOpen_ball).isClosed_compl
  have hBT : B ⊆ range τ :=
    (union_subset hDO (image_subset_iff.2 fun x hx => hsph x hx)).trans hOT
  let H : SphereThree → SphereThree := fun y => if y ∈ B then ψ y else χ (ofSphereThree y)
  have hHA : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, H (ι x) = χ x := fun x hx => by
    simp only [H]
    split_ifs with h
    · rw [hB, mem_compl_iff, Canon.toSphereThree_injective.mem_set_image, mem_ball_zero_iff,
        not_lt] at h
      exact (hχψ (mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx) h))).symm
    · rw [Canon.ofSphereThree_toSphereThree]
  have hHB : ∀ y ∈ B, H y = ψ y := fun y hy => if_pos hy
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y => (em (y ∈ B)).symm.imp (fun h => by
    rw [hB, notMem_compl_iff] at h
    exact image_mono ball_subset_closedBall h) id
  have hHc : Continuous H := continuousOn_univ.1 <| hAB ▸ ContinuousOn.union_of_isClosed
    (((hχc.comp (s := A) (Canon.continuousOn_ofSphereThree.mono fun y (hy : y ∈ A) => by
        obtain ⟨x, -, rfl⟩ := hy
        exact Canon.toSphereThree_ne_northPole x) fun y (hy : y ∈ A) => by
        obtain ⟨x, hx, rfl⟩ := hy
        rwa [Canon.ofSphereThree_toSphereThree])).congr fun y (hy : y ∈ A) => by
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hHA x hx, comp_apply, Canon.ofSphereThree_toSphereThree])
    ((hψc.mono hBT).congr hHB) hA hBc
  have hHi : Injective H := by
    have key : ∀ y ∈ B, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        H y = H (ι x) → y = ι x := by
      intro y hy x hx h
      rcases hy with hy | ⟨z, hz, rfl⟩
      · rw [hHB y (Or.inl hy), hHA x hx] at h
        exact absurd h.symm fun h => hχD.notMem_of_mem_left ⟨x, hx, h⟩ (mem_image_of_mem ψ hy)
      · rw [hHA z (sphere_subset_closedBall hz), hHA x hx] at h
        rw [hχi (sphere_subset_closedBall hz) hx h]
    intro y y' h
    rcases em (y ∈ B) with hy | hy
    · rcases em (y' ∈ B) with hy' | hy'
      · rw [hHB y hy, hHB y' hy'] at h
        exact hψi (hBT hy) (hBT hy') h
      · obtain ⟨x, hx, rfl⟩ := (hAB.superset (mem_univ y')).resolve_right hy'
        exact key y hy x hx h
    · obtain ⟨x, hx, rfl⟩ := (hAB.superset (mem_univ y)).resolve_right hy
      rcases em (y' ∈ B) with hy' | hy'
      · exact (key y' hy' x hx h.symm).symm
      · obtain ⟨x', hx', rfl⟩ := (hAB.superset (mem_univ y')).resolve_right hy'
        rw [hHA x hx, hHA x' hx'] at h
        rw [hχi hx hx' h]
  let G : SphereThree ≃ₜ SphereThree := hHc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective H ⟨hHi, surjective_of_injective hHc hHi⟩)
  have hG : ∀ y, G y = H y := fun y => rfl
  have hGn : G northPole = ψ northPole := (hG _).trans (hHB _ (Or.inl (mem_insert _ _)))
  -- the pole stays out of the images of the side and of the other solid torus
  let η : SolidTorus → SphereThree := fun q =>
    G.symm (Canon.planeSwap (Canon.standardTube q))
  have hη : IsTube η := (hstd.homeomorph_comp Canon.planeSwap).homeomorph_comp G.symm
  have hext : Canon.knotExterior Canon.standardTube =
      range fun q => Canon.planeSwap (Canon.standardTube q) :=
    Canon.knotExterior_standardTube
  have hopen : ∀ y ∈ O, ψ y ∉ Canon.knotExterior Canon.standardTube := by
    rintro _ ⟨q, hq, rfl⟩ h
    rw [hψ] at h
    simp only [Canon.tubeExterior, iUnion_const, mem_compl_iff] at h
    exact h ⟨q, hq, rfl⟩
  have hηn : northPole ∉ range η := by
    rintro ⟨q, hq⟩
    refine hopen _ hpO ?_
    rw [hext, ← hGn]
    exact ⟨q, by rw [← hq]; exact (G.apply_symm_apply _).symm⟩
  obtain ⟨σ, hσ, hσe⟩ := exists_tube_lift hη hηn
  have hσG : ∀ q, G (ι (σ q)) = Canon.planeSwap (Canon.standardTube q) := fun q => by
    rw [show ι (σ q) = η q from hσe q]
    exact G.apply_symm_apply _
  let Y := ι ⁻¹' range τ
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    ofSphereThree (G.symm (ψ (ι x)))
  have hgne : ∀ x ∈ Y, G.symm (ψ (ι x)) ≠ northPole := fun x hx h => by
    refine Canon.toSphereThree_ne_northPole x (hψi hx hp ?_)
    rw [← hGn, ← h]
    exact (G.apply_symm_apply _).symm
  have hgG : ∀ x ∈ Y, G (ι (g x)) = ψ (ι x) := fun x hx => by
    simp only [g, ι, Canon.toSphereThree_ofSphereThree (hgne x hx)]
    exact G.apply_symm_apply _
  have hlevY : range (fun x => θ (x, 0)) ⊆ Y := range_subset_iff.2 fun x => by
    obtain ⟨t, ht⟩ := hlev' x
    exact ⟨_, ht⟩
  refine Or.inr ⟨R, Y, g, σ, hR, hTc.preimage Canon.continuous_toSphereThree, ?_, hlevY, ?_, ?_,
    ?_, ?_, ?_, hσ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : ι x ∈ frontier (range τ) := by
      rw [← mem_preimage, Canon.isOpenEmbedding_toSphereThree.isOpenMap
        |>.preimage_frontier_eq_frontier_preimage Canon.continuous_toSphereThree]
      exact hx
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hTfr hx'
    obtain ⟨z, hz⟩ := hlev t
    exact ⟨z, Canon.toSphereThree_injective (hz.symm.trans ht)⟩
  · obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hTne
    obtain ⟨x, rfl⟩ : y ∈ range ι :=
      Canon.range_toSphereThree.superset fun h => hy (mem_singleton_iff.1 h ▸ hp)
    exact ⟨x, hy⟩
  · exact fun x hx => mem_ball_zero_iff.2 (hRO x fun h => hx (hOT h))
  · exact Canon.continuousOn_ofSphereThree.comp (G.symm.continuous.comp_continuousOn
      (hψc.comp Canon.continuous_toSphereThree.continuousOn fun x hx => hx)) hgne
  · intro x hx y hy h
    have := congrArg (fun z => G (ι z)) h
    simp only [hgG x hx, hgG y hy] at this
    exact Canon.toSphereThree_injective (hψi hx hy this)
  · intro x hx
    have hxY : x ∈ Y := hOT (hfar x hx)
    refine Canon.toSphereThree_injective (G.injective ((hgG x hxY).trans ?_))
    rw [hG, hHB]
    rw [hB, mem_compl_iff, Canon.toSphereThree_injective.mem_set_image, mem_ball_zero_iff]
    exact hx.not_gt
  · rintro _ ⟨q, rfl⟩
    by_contra h
    rw [mem_ball_zero_iff, not_lt] at h
    refine hopen _ (hfar _ h) (hext ▸ ⟨q, ?_⟩)
    beta_reduce
    rw [← hσG q, hG, hHB]
    rw [hB, mem_compl_iff, Canon.toSphereThree_injective.mem_set_image, mem_ball_zero_iff]
    exact h.not_gt
  · refine eq_univ_of_forall fun x => ?_
    rcases Canon.IsTube.knotExterior_union_range hstd ▸ mem_univ (G (ι x)) with h | ⟨q, hq⟩
    · rw [hext] at h
      obtain ⟨q, hq⟩ := h
      exact Or.inr ⟨q, Canon.toSphereThree_injective (G.injective ((hσG q).trans hq))⟩
    · have hne : τ q ≠ northPole := fun h => Canon.toSphereThree_ne_northPole x
        (G.injective (by rw [hGn, ← h, hψ, hq]))
      obtain ⟨y, hy⟩ : τ q ∈ range ι := Canon.range_toSphereThree.superset hne
      have hyY : y ∈ Y := ⟨q, hy.symm⟩
      refine Or.inl ⟨y, hyY, Canon.toSphereThree_injective (G.injective ?_)⟩
      rw [hgG y hyY, hy, hψ, hq]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, q, hq⟩
      have h1 : ψ (ι y) ∈ Canon.knotExterior Canon.standardTube ∩ range Canon.standardTube := by
        obtain ⟨q', hq'⟩ := id hy
        refine ⟨hext ▸ ⟨q, ?_⟩, q', by rw [← hq', hψ]⟩
        beta_reduce
        rw [← hσG q, hq]
        exact hgG y hy
      rw [Canon.IsTube.knotExterior_inter_range hstd] at h1
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h1
      obtain ⟨z, hz⟩ := hlev t
      refine ⟨y, ⟨z, Canon.toSphereThree_injective (hz.symm.trans ?_)⟩, rfl⟩
      exact hψi (mem_range_self _) hy ((hψ _).trans ht)
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨⟨a, b⟩, ht⟩ := hlev' z
      refine ⟨mem_image_of_mem g (hlevY (mem_range_self z)), SolidTorus.boundaryMap (b, a),
        Canon.toSphereThree_injective (G.injective ?_)⟩
      rw [hσG, Canon.planeSwap_standardTube_boundaryMap, hgG _ (hlevY (mem_range_self z)),
        show ι (θ (z, 0)) = τ (SolidTorus.boundaryMap (a, b)) from ht.symm, hψ]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨b, a⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := hlev (a, b)
      refine ⟨_, mem_range_self z, Canon.toSphereThree_injective (G.injective ?_)⟩
      rw [hσG, Canon.planeSwap_standardTube_boundaryMap, hgG _ (hlevY (mem_range_self z)),
        show ι (θ (z, 0)) = τ (SolidTorus.boundaryMap (a, b)) from hz.symm, hψ]
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨⟨a, b⟩, ht⟩ := hlev' z
      refine ⟨_, mem_range_self (b, a), Canon.toSphereThree_injective (G.injective ?_)⟩
      rw [hσG, Canon.planeSwap_standardTube_boundaryMap, hgG _ (hlevY (mem_range_self z)),
        show ι (θ (z, 0)) = τ (SolidTorus.boundaryMap (a, b)) from ht.symm, hψ]

end Manifold3.CompressibleTorus
