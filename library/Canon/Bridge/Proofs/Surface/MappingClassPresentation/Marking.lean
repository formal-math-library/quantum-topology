/-
A marking of a closed surface off a point with realised peripheral automorphisms.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inducing
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso

/-!
# Realising automorphisms that fix the peripheral word

The fundamental group of a closed orientable surface of positive genus off a point is free, on a
basis in which a word `R` is a small circle about the point. Every automorphism of the free group
that fixes `R` is induced by a homeomorphism that is the identity near the point.

Route: outside a disc about the point the automorphism respects the rim, so
`Canon.RimCollar.exists_homeomorph_of_boundaryPathIso` realises it there by a homeomorphism fixed
on the rim, and the disc is left fixed.

## Main results

* `Surface.exists_marking_realise`
-/

open Set Filter Topology Metric Function
open scoped unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath map)
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M]

/-- Carried back along its path, a tied loop is the loop. -/
private theorem mulEquivOfPath_tie {X : Type*} [TopologicalSpace X] {x b : X} (w : Path x b)
    (ℓ : Path b b) :
    fundamentalGroupMulEquivOfPath w (fromPath (mk ((w.trans ℓ).trans w.symm))) =
      fromPath (mk ℓ) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  show (mk w.symm).trans ((mk ((w.trans ℓ).trans w.symm)).trans (mk w)) = mk ℓ
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- An automorphism fixing the word that a marking sends to the image of a cyclic generator fixes,
carried over by the marking, the whole image. -/
private theorem congr_apply_of_apply_eq {F π Z : Type*} [Group F] [Group π] [Group Z]
    (θ : F ≃* π) (f : Z →* π) (p : Multiplicative ℤ →* Z) (hp : Surjective p) {R : F}
    (hR : θ R = f (p (Multiplicative.ofAdd 1))) {α : MulAut F} (hα : α R = R) (a : Z) :
    MulAut.congr θ α (f a) = f a := by
  obtain ⟨k, rfl⟩ := hp a
  refine DFunLike.congr_fun (MonoidHom.ext_mint (f := (MulAut.congr θ α).toMonoidHom.comp
    (f.comp p)) (g := f.comp p) ?_) k
  show θ (α (θ.symm (f (p _)))) = f (p _)
  rw [← hR, θ.symm_apply_apply, hα]

/-- A closed orientable surface, not simply connected, has off some point a free fundamental
group with a word given by a small circle about the point, and every automorphism fixing the word
is induced by a homeomorphism that is the identity near the point. -/
private theorem exists_marking_realise_of_closed [ConnectedSpace M]
    (hC : Canon.IsClosedTopologicalManifold 2 M) (hCo : Canon.IsOrientableManifold 2 M)
    (hπ : ∀ x : M, Nontrivial (FundamentalGroup M x)) :
    ∃ (n : ℕ) (y : M) (e : EuclideanSpace ℝ (Fin 2) → M) (c : C(Circle, ↥({y}ᶜ : Set M)))
      (θ : FreeGroup (Fin n × Fin 2) ≃* FundamentalGroup ↥({y}ᶜ : Set M) (c 1))
      (R : FreeGroup (Fin n × Fin 2)),
      IsOpenEmbedding e ∧ e 0 = y ∧
      (∀ z : Circle, (c z : M) = e (Complex.orthonormalBasisOneI.repr z)) ∧
      θ R ∈ (map c 1).range ∧
      ∀ α : MulAut (FreeGroup (Fin n × Fin 2)), α R = R →
        ∃ (h : M ≃ₜ M) (h' : ↥({y}ᶜ : Set M) ≃ₜ ↥({y}ᶜ : Set M)),
          (∀ z, (h' z : M) = h z) ∧ (h : M → M) =ᶠ[𝓝 y] id ∧ h'.Induces θ.toMonoidHom α := by
  have := hC.compactSpace
  have := hC.t2Space
  have := hC.secondCountable
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hC.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨n, y, φ, x, b, θ₀, w, ℓ, hφ, rfl, hb, hℓ, hθ₀⟩ :=
    Canon.CassonHeegaard.exists_centreMarking hC hCo hπ
  obtain ⟨hUc, -⟩ := Canon.isPathConnected_compl_point_and_surjective
    (hC.interior_eq_univ ▸ mem_univ (φ 0) : φ 0 ∈ Canon.manifoldInterior 2 M)
  set Q : Set M := (φ '' ball 0 1)ᶜ
  let κ : Circle × ℝ → M := fun p => φ (Canon.expPolarPoint p)
  have hmem : ∀ p, κ p ∈ Q ↔ 0 ≤ p.2 := fun p => by
    simp only [Q, κ, mem_compl_iff, hφ.injective.mem_set_image, mem_ball_zero_iff,
      Canon.norm_expPolarPoint, Real.exp_lt_one_iff, not_lt]
  have hdisc : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hφ.continuous).isClosed
  -- the points of the disc outside its interior are those of the rim
  have hrimPoint : ∀ z ∈ Q, z ∈ φ '' closedBall 0 1 → ∃ p, κ (p, 0) = z := by
    rintro _ hz ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv)
      (not_lt.1 fun hl => hz ⟨v, mem_ball_zero_iff.2 hl, rfl⟩)
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv1⟩, by simp [κ, Canon.expPolarPoint]⟩
  have hrim : Canon.RimCollar κ Q := ⟨hφ.comp Canon.isOpenEmbedding_expPolarPoint, hmem,
    fun z hz => (em (z ∈ φ '' closedBall 0 1)).symm.imp
      (fun h => interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
        hdisc.isOpen_compl h) (hrimPoint z hz)⟩
  have hQ : IsCompact Q := (hφ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  set i := hrim.rimIncl
  set j := Canon.complBallToPunctured φ
  set c : C(Circle, ↥({φ 0}ᶜ : Set M)) := j.comp i
  have hc : ∀ z : Circle, (c z : M) = φ z := fun z => by
    show φ (Canon.expPolarPoint (z, 0)) = φ z
    simp [Canon.expPolarPoint]
  obtain rfl : b = c 1 := Subtype.ext (by rw [hb, hc, Circle.coe_one])
  let θ := θ₀.trans (fundamentalGroupMulEquivOfPath w)
  have hθ : θ (Canon.SurfaceWord.orientableWord n) =
      map c 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) := by
    show fundamentalGroupMulEquivOfPath w (θ₀ _) = _
    rw [hθ₀, mulEquivOfPath_tie]
    refine congrArg fromPath (congrArg mk (Path.ext (funext fun t => Subtype.ext ?_)))
    rw [hℓ]
    show _ = (c (Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * t)) : M)
    rw [hc, Int.cast_one, mul_one]
  refine ⟨n, φ 0, φ ∘ Complex.orthonormalBasisOneI.repr.symm, c, θ,
    Canon.SurfaceWord.orientableWord n,
    hφ.comp Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenEmbedding, by simp,
    fun z => by simp [hc], ⟨_, hθ.symm⟩, fun α hα => ?_⟩
  let Ej := MulEquiv.ofBijective (map j (i 1)) (Canon.bijective_map_compl_image_ball hφ (i 1))
  let θQ : FreeGroup (Fin n × Fin 2) ≃* FundamentalGroup Q (i 1) := θ.trans Ej.symm
  let b : Circle ≃ₜ Circle := Homeomorph.refl Circle
  have hR : θQ (Canon.SurfaceWord.orientableWord n) =
      map i 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) := by
    refine Ej.injective ?_
    simp only [θQ, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [MulEquiv.ofBijective_apply, hθ]
    exact FundamentalGroup.map_comp_apply j i 1 _
  have hfix := congr_apply_of_apply_eq θQ (map i 1) Circle.powerLoopHom
    Circle.bijective_powerLoopHom.2 hR hα
  obtain ⟨Θ, hΘ⟩ := Canon.exists_boundaryPathIso (i := i) (i' := i) (b := (b : C(Circle, Circle)))
    1 (MulAut.congr θQ α) fun a => (hfix a).trans (congrArg _ (FundamentalGroup.map_id_apply 1 a).symm)
  obtain ⟨G, hG, hGΘ⟩ := hrim.exists_homeomorph_of_boundaryPathIso hrim hY hY hCo hCo
    (Homeomorph.punitProd Circle : Unit × Circle ≃ₜ Circle) hQ hQ
    (Canon.isConnected_compl_image_ball hφ hUc.isConnected)
    (Canon.isConnected_compl_image_ball hφ hUc.isConnected) Θ
  -- the homeomorphism of the outside, extended by the identity
  classical
  let H : M → M := fun z => if hz : z ∈ Q then (G ⟨z, hz⟩ : M) else z
  let H' : M → M := fun z => if hz : z ∈ Q then (G.symm ⟨z, hz⟩ : M) else z
  have hHQ : ∀ z : Q, H z = G z := fun z => dif_pos z.2
  have hHc : ∀ z, z ∉ Q → H z = z := fun z hz => dif_neg hz
  have hleft : LeftInverse H' H := fun z => by
    by_cases hz : z ∈ Q
    · simp only [H, H', dif_pos hz, dif_pos (G ⟨z, hz⟩).2, Subtype.coe_eta, G.symm_apply_apply]
    · simp [H, H', dif_neg hz]
  have hright : RightInverse H' H := fun z => by
    by_cases hz : z ∈ Q
    · simp only [H, H', dif_pos hz, dif_pos (G.symm ⟨z, hz⟩).2, Subtype.coe_eta,
        G.apply_symm_apply]
    · simp [H, H', dif_neg hz]
  have hdiscId : EqOn H id (φ '' closedBall 0 1) := fun z hz => by
    by_cases hzQ : z ∈ Q
    · obtain ⟨p, rfl⟩ := hrimPoint z hzQ hz
      exact (hHQ ⟨_, hzQ⟩).trans (congrArg Subtype.val (hG p))
    · exact hHc z hzQ
  have hcont : Continuous H := by
    rw [← continuousOn_univ, show (univ : Set M) = Q ∪ φ '' closedBall 0 1 from
      (eq_univ_of_forall fun z => (em (z ∈ Q)).imp id fun h =>
        image_mono ball_subset_closedBall (not_not.1 h)).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hdiscId) hQ.isClosed hdisc
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp G.continuous).congr fun z => (hHQ z).symm
  let h : M ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := ⟨H, H', hleft, hright⟩) hcont
  have hy : h (φ 0) = φ 0 := hdiscId ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  let h' : ↥({φ 0}ᶜ : Set M) ≃ₜ ↥({φ 0}ᶜ : Set M) := h.subtype fun z =>
    not_congr ⟨fun e => e ▸ hy, fun e => h.injective (e.trans hy.symm)⟩
  refine ⟨h, h', fun _ => rfl, ?_, ?_⟩
  · filter_upwards [(hφ.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, rfl⟩]
      with z hz using hdiscId (image_mono ball_subset_closedBall hz)
  have hind : G.Induces θQ.toMonoidHom α := by
    have key : ∀ (z : Q) (e : G (i 1) = z) (a : FundamentalGroup Q (i 1)),
        Canon.quotientHomeomorphEquiv G e e (FundamentalGroup.toPath a) =
          fundamentalGroupMulEquivOfPath ((Path.refl z).cast e rfl)
            (map (G : C(Q, Q)) (i 1) a) := by
      rintro z rfl a
      refine (Path.Homotopic.Quotient.cast_rfl_rfl _).trans ?_
      exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm
    refine ⟨(Path.refl (i 1)).cast (hG 1) rfl, fun z => ?_⟩
    refine ((show θQ (α z) = MulAut.congr θQ α (θQ z) by
      simp [MulAut.congr]).trans (hΘ (θQ z)).symm).trans ?_
    exact (hGΘ 1 1 (θQ z)).trans (key _ (hG 1) (θQ z))
  have hpush := hind.push (k := j) (f' := h') fun q => Subtype.ext (hHQ q)
  rwa [show (map j (i 1)).comp θQ.toMonoidHom = θ.toMonoidHom from
    MonoidHom.ext fun z => Ej.apply_symm_apply (θ z)] at hpush

/-- A closed orientable surface of positive genus has off some point a free fundamental group
with a word given by a small circle about the point, and every automorphism fixing the word is
induced by a homeomorphism that is the identity near the point. -/
theorem exists_marking_realise {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    (hg : 1 ≤ g) :
    ∃ (n : ℕ) (y : S) (e : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ↥({y}ᶜ : Set S)))
      (θ : FreeGroup (Fin n × Fin 2) ≃* FundamentalGroup ↥({y}ᶜ : Set S) (c 1))
      (R : FreeGroup (Fin n × Fin 2)),
      IsOpenEmbedding e ∧ e 0 = y ∧
      (∀ z : Circle, (c z : S) = e (Complex.orthonormalBasisOneI.repr z)) ∧
      θ R ∈ (map c 1).range ∧
      ∀ α : MulAut (FreeGroup (Fin n × Fin 2)), α R = R →
        ∃ (h : S ≃ₜ S) (h' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S)),
          (∀ z, (h' z : S) = h z) ∧ (h : S → S) =ᶠ[𝓝 y] id ∧ h'.Induces θ.toMonoidHom α := by
  obtain ⟨d⟩ := hS.nonempty_homeomorph_closedModel
  have hT := Canon.StandardSurface.isSurfaceOfType g
  obtain ⟨n, y, e, c, θ, R, he, he0, hc, ⟨a, ha⟩, hreal⟩ := exists_marking_realise_of_closed
    (M := Canon.HandlebodyProfile.Surface g) ⟨inferInstance, inferInstance,
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _,
      Canon.manifoldInterior_eq_univ_of_chartedSpace⟩
    hT.orientable (nontrivial_fundamentalGroup_closedModel hg)
  let K : ↥({y}ᶜ : Set (Canon.HandlebodyProfile.Surface g)) ≃ₜ ↥({d.symm y}ᶜ : Set S) :=
    d.symm.subtype fun z => not_congr d.symm.injective.eq_iff.symm
  let Kc : C(↥({y}ᶜ : Set (Canon.HandlebodyProfile.Surface g)), ↥({d.symm y}ᶜ : Set S)) := K
  let E := MulEquiv.ofBijective (map Kc (c 1)) (FundamentalGroup.map_homeomorph_bijective K (c 1))
  refine ⟨n, d.symm y, d.symm ∘ e, Kc.comp c, θ.trans E, R, d.symm.isOpenEmbedding.comp he,
    congrArg d.symm he0, fun z => congrArg d.symm (hc z),
    ⟨a, (FundamentalGroup.map_comp_apply Kc c 1 a).trans (congrArg E ha)⟩, fun α hα => ?_⟩
  obtain ⟨h, h', hh', hid, hind⟩ := hreal α hα
  refine ⟨(d.trans h).trans d.symm, (K.symm.trans h').trans K,
    fun z => congrArg d.symm (hh' (K.symm z)), ?_, ?_⟩
  · have hd : Tendsto d (𝓝 (d.symm y)) (𝓝 y) :=
      d.continuous.tendsto' _ _ (d.apply_symm_apply y)
    filter_upwards [hd.eventually hid] with z hz
    show d.symm (h (d z)) = z
    rw [hz]
    exact d.symm_apply_apply z
  · have hk : ∀ q, ((K.symm.trans h').trans K) (Kc q) = Kc (h' q) := fun q =>
      congrArg (fun r => K (h' r)) (K.symm_apply_apply q)
    exact hind.push (k := Kc) hk

end Surface
