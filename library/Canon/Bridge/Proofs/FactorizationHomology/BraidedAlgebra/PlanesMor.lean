/-
Morphisms of families of planes as morphisms of families of half planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Morphisms
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneHoms
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.DiscMoves
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Embeddings
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Families

/-!
# Families of planes read on half planes

A smooth positive injection of the plane, read in the open unit disc by the radial identification
and in the half plane by the Cayley transform, is a disc of the half plane.  Reading every member
of a morphism of families of planes in this way gives a morphism of families of half planes.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.planeDisc`: the disc of a map of the plane.
* `FactorizationHomology.Bridge.HalfPlane.planesMor`: the continuous translation of morphisms.

## Main results

* `HalfPlane.planesMor_comp`, `HalfPlane.planesMor_id`: composites and identities are preserved.
* `HalfPlane.planesMor_spreadConfig`: configurations of round discs go to themselves.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set Topology Metric Filter Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op

/-- The disc of a map of the plane: the map read on the open disc and then on the half plane. -/
def planeDisc (g : ℂ → ℂ) (hg : Continuous g) : C(PlaneDisc, Carrier) :=
  ⟨fun z => toDisc.symm (spreadDisc.symm (g (spreadDisc z))),
    toDisc.symm.continuous.comp (spreadDisc.symm.continuous.comp (hg.comp spreadDisc.continuous))⟩

/-- The disc of a plane embedding is an open embedding. -/
theorem isOpenEmbedding_planeDisc {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) :
    IsOpenEmbedding (planeDisc g hg.contDiff.continuous) := by
  have h : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hg.contDiff.continuous
    hg.injective fun U hU =>
      Canon.isOpen_image_of_continuousOn_injOn hU hg.contDiff.continuous.continuousOn
        hg.injective.injOn
  exact toDisc.symm.isOpenEmbedding.comp
    (spreadDisc.symm.isOpenEmbedding.comp (h.comp spreadDisc.isOpenEmbedding))

/-- The radial identification read backwards is the squeeze. -/
theorem coe_spreadDisc_symm (v : ℂ) : ((spreadDisc.symm v : PlaneDisc) : ℂ) = squeeze 1 v :=
  ((congrArg (squeeze 1) (spreadDisc.apply_symm_apply v)).symm.trans
    (squeeze_spreadDisc (spreadDisc.symm v))).symm

/-- A positive disc precomposed with a plane embedding read on the disc is positive. -/
theorem isPositiveAt_spread_conj {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M}
    {h : ℂ → M} (hp : ∀ z ∈ ball (0 : ℂ) 1, o.IsPositiveAt h z)
    (hc : ContinuousOn h (ball 0 1))
    (hi : InjOn h (ball (0 : ℂ) 1)) {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    o.IsPositiveAt
      (fun v => h (squeeze 1 (g ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm v))))
      z := by
  set s := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hF : IsPlaneEmbedding (squeeze 1 ∘ g) := isPlaneEmbedding_squeeze_one.comp hg
  have hmem : ∀ v, (squeeze 1 ∘ g) v ∈ ball (0 : ℂ) 1 := fun v =>
    mem_ball_zero_iff.2 (norm_squeeze_one_lt _)
  have hFp : ∀ v, IsPlaneOrientationPreservingAt (squeeze 1 ∘ g) v := fun v =>
    (Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
      (A := (LinearMap.equivOfDetNeZero _ (hF.det_pos v).ne').toContinuousLinearEquiv)
      ((hF.differentiable v).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w => rfl))
      (Eventually.of_forall fun w => hF.contDiff.continuous.continuousAt)).2 (hF.det_pos v)
  have hin : o.IsPositiveAt (h ∘ squeeze 1 ∘ g) (s.symm z) :=
    (hp _ (hmem _)).comp (hFp _) hF.contDiff.continuous.continuousAt
      (isOpen_ball.mem_nhds (hmem _)) hc hi
  exact hin.comp (f := s.symm) (isPlaneOrientationPreservingAt_spread hz)
    (s.symm.continuousAt hz) univ_mem
    (hc.comp_continuous hF.contDiff.continuous hmem).continuousOn
    (fun v _ w _ e => hF.injective (hi (hmem v) (hmem w) e))

/-- The disc of a plane embedding is positive. -/
theorem isPositiveAt_planeDisc {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    orientation.IsPositiveAt (discToPlane (planeDisc g hg.contDiff.continuous)) z := by
  have hc : ContinuousOn (discToPlane fun w => whole.1 (0, w)) (ball (0 : ℂ) 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (whole.1.continuous.comp (Continuous.prodMk_right 0)).congr fun w => ?_
    exact (discToPlane_coe _ w).symm
  have hi : InjOn (discToPlane fun w => whole.1 (0, w)) (ball (0 : ℂ) 1) := fun v hv w hw e => by
    have e' : whole.1 (0, ⟨v, hv⟩) = whole.1 (0, ⟨w, hw⟩) :=
      (discToPlane_coe _ ⟨v, hv⟩).symm.trans (e.trans (discToPlane_coe _ ⟨w, hw⟩))
    exact congrArg (fun p : Fin 1 × PlaneDisc => (p.2 : ℂ)) (whole.2.1.injective e')
  refine (isPositiveAt_spread_conj (whole.2.2 0) hc hi hg hz).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with v hv
  refine Eq.trans ?_
    (discToPlane_coe (fun w => planeDisc g hg.contDiff.continuous w) ⟨v, hv⟩).symm
  rw [← coe_spreadDisc_symm, discToPlane_coe, whole_apply]
  rfl

variable {l m n : ℕ}

/-- The disc of a member under a morphism of families of planes. -/
def memberDisc (φ : planes.{u} m ⟶ planes.{u} n) (i : Fin m) : C(PlaneDisc, Carrier) :=
  planeDisc (planeMemberMap φ i) (isPlaneEmbedding_planeMemberMap φ i).contDiff.continuous

/-- The disc of a morphism of the plane. -/
def componentDisc (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    C(PlaneDisc, Carrier) :=
  planeDisc (planeComplexMap f) (isPlaneEmbedding_planeComplexMap f).contDiff.continuous

/-- The disc of a morphism of the plane varies continuously with it. -/
theorem continuous_componentDisc : Continuous componentDisc.{u} := by
  have : LocallyCompactSpace (ModelDisk.{u} (Orthant (∅ : Finset (Fin 2)))) :=
    ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans
      FactorizationHomology.planeHomeomorph.symm).isOpenEmbedding.locallyCompactSpace
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun q : (Surface.plane.{u} false ⟶ Surface.plane.{u} false) × PlaneDisc =>
    toDisc.symm (spreadDisc.symm (planeComplexMap q.1 (spreadDisc q.2)))
  refine toDisc.symm.continuous.comp (spreadDisc.symm.continuous.comp
    (planeCoords.symm.continuous.comp (ModelDisk.continuous_toPlane.comp ?_)))
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (ModelDisk.continuous_ofPlane.comp (planeCoords.continuous.comp
      (spreadDisc.continuous.comp continuous_snd))))

/-- The disc of a member varies continuously with the morphism of families. -/
theorem continuous_memberDisc (i : Fin m) :
    Continuous fun φ : planes.{u} m ⟶ planes.{u} n => memberDisc φ i := by
  have h : Continuous fun c : Fam.Component (planes.{u} m) (planes.{u} n) i =>
      Sum.elim (fun _ => planeDisc id continuous_id) (fun p => componentDisc p.2) c := by
    refine Continuous.sumElim continuous_const ?_
    exact continuous_sigma fun _ => continuous_componentDisc
  refine (h.comp ((continuous_apply i).comp continuous_subtype_val)).congr fun φ => ?_
  refine ContinuousMap.ext fun z => ?_
  rcases hc : φ.1 i with c | p <;>
    simp [memberDisc, componentDisc, planeDisc, planeMemberMap, hc]

/-- The discs of the members that go into one plane. -/
def discs (φ : planes.{u} m ⟶ planes.{u} n) (p : Fin m → Option (Fin n))
    (hp : Fam.Hom.index φ = p) (j : Fin n) : Emb {i : Fin m // p i = some j} :=
  ⟨⟨fun q => memberDisc φ q.1.1 q.2,
      continuous_prod_of_discrete_left.2 fun q => (memberDisc φ q.1).continuous⟩, by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun q => (memberDisc φ q.1).continuous) ?_
      fun U hU => ?_
    · rintro ⟨a, z⟩ ⟨b, w⟩ e
      have e' : planeMemberMap φ a.1 (spreadDisc z) = planeMemberMap φ b.1 (spreadDisc w) :=
        spreadDisc.symm.injective (toDisc.symm.injective e)
      rcases eq_or_ne a b with rfl | hab
      · exact Prod.ext rfl (spreadDisc.injective
          ((isPlaneEmbedding_planeMemberMap φ a.1).injective e'))
      · exact absurd e' (planeMemberMap_ne (fun h => hab (Subtype.ext h))
          ((congrFun hp _).trans a.2) ((congrFun hp _).trans b.2) _ _)
    · rw [show U = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' U) by ext ⟨i, z⟩; simp, image_iUnion]
      refine isOpen_iUnion fun i => ?_
      rw [← image_comp]
      exact (isOpenEmbedding_planeDisc (isPlaneEmbedding_planeMemberMap φ i.1)).isOpenMap _
        (hU.preimage (Continuous.prodMk_right i)),
    fun q _ hz => isPositiveAt_planeDisc (isPlaneEmbedding_planeMemberMap φ q.1) hz⟩

/-- A morphism of families of planes as a morphism of families of half planes. -/
def planesMorFun (φ : planes.{u} m ⟶ planes.{u} n) : Mor m n :=
  ⟨Fam.Hom.index φ, discs φ _ rfl⟩

theorem planesMorFun_eq (φ : planes.{u} m ⟶ planes.{u} n) {p : Fin m → Option (Fin n)}
    (hp : Fam.Hom.index φ = p) : planesMorFun φ = ⟨p, discs φ p hp⟩ := by
  subst hp
  rfl

/-- Among the morphisms of one index the discs vary continuously. -/
theorem continuous_discs (p : Fin m → Option (Fin n)) (j : Fin n) :
    Continuous fun φ : {φ : planes.{u} m ⟶ planes.{u} n // Fam.Hom.index φ = p} =>
      discs φ.1 p φ.2 j := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have h : Continuous fun x : {i : Fin m // p i = some j} ×
      ({φ : planes.{u} m ⟶ planes.{u} n // Fam.Hom.index φ = p} × PlaneDisc) =>
      memberDisc x.2.1.1 x.1.1 x.2.2 :=
    continuous_prod_of_discrete_left.2 fun q => continuous_eval.comp
      (((continuous_memberDisc q.1).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  have h' : Continuous fun y : {φ : planes.{u} m ⟶ planes.{u} n // Fam.Hom.index φ = p} ×
      ({i : Fin m // p i = some j} × PlaneDisc) => memberDisc y.1.1 y.2.1.1 y.2.2 :=
    Continuous.comp (f := fun y : {φ : planes.{u} m ⟶ planes.{u} n // Fam.Hom.index φ = p} ×
      ({i : Fin m // p i = some j} × PlaneDisc) => (y.2.1, (y.1, y.2.2))) h
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  exact h'.congr fun y => rfl

/-- The translation of morphisms is continuous. -/
theorem continuous_planesMorFun : Continuous (planesMorFun.{u} (m := m) (n := n)) := by
  refine continuous_iff_continuousAt.2 fun φ₀ => ?_
  have hU : IsOpen {φ : planes.{u} m ⟶ planes.{u} n |
      Fam.Hom.index φ = Fam.Hom.index φ₀} :=
    (Fam.isLocallyConstant_hom_index (planes.{u} m) (planes.{u} n)).isOpen_fiber _
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds rfl)
  exact (continuous_sigmaMk.comp (continuous_pi fun j =>
    continuous_discs (Fam.Hom.index φ₀) j)).congr fun φ => (planesMorFun_eq φ.1 φ.2).symm

/-- The continuous translation of morphisms of families of planes. -/
def planesMor : C(planes.{u} m ⟶ planes.{u} n, Mor m n) :=
  ⟨planesMorFun, continuous_planesMorFun⟩

theorem index_planesMor (φ : planes.{u} m ⟶ planes.{u} n) :
    (planesMor φ).index = Fam.Hom.index φ :=
  rfl

theorem disc_planesMor (φ : planes.{u} m ⟶ planes.{u} n) (i : Fin m) (j : Fin n)
    (h : (planesMor φ).index i = some j) (z : PlaneDisc) :
    (planesMor φ).disc i j h z =
      toDisc.symm (spreadDisc.symm (planeMemberMap φ i (spreadDisc z))) :=
  rfl

/-- Composites are preserved. -/
theorem planesMor_comp (φ : planes.{u} l ⟶ planes.{u} m) (ψ : planes.{u} m ⟶ planes.{u} n) :
    planesMor (φ ≫ ψ) = (planesMor φ).comp (planesMor ψ) := by
  refine Mor.ext (funext fun i => Fam.Hom.index_comp φ ψ i) fun i x h₁ h₂ z => ?_
  obtain ⟨j, hi, hj⟩ := Mor.exists_of_index_comp _ _ h₂
  rw [Mor.disc_comp _ _ hi hj, disc_planesMor, disc_planesMor, disc_planesMor,
    planeMemberMap_comp_of_index φ ψ hi hj, toDisc.apply_symm_apply, spreadDisc.apply_symm_apply]
  rfl

/-- Identities are preserved. -/
theorem planesMor_id (n : ℕ) : planesMor (𝟙 (planes.{u} n)) = Mor.id n := by
  refine Mor.ext rfl fun i x h₁ h₂ z => ?_
  have h : planeMemberMap (𝟙 (planes.{u} n)) i = id := planeComplexMap_id.{u}
  refine ((disc_planesMor _ i x h₁ z).trans ?_).trans
    (Mor.disc_inert some Mor.isInert_some h₂ z).symm
  rw [h, id_eq, spreadDisc.symm_apply_apply]

/-- A configuration of round discs goes to itself. -/
theorem planesMor_spreadConfig {s r : ℕ} (c : DiscConfiguration s r) :
    planesMor (spreadConfig c).toHom.{u} = Mor.ofConfig c := by
  refine Mor.ext rfl fun i x h₁ h₂ z => ?_
  rw [disc_planesMor, Mor.disc_ofConfig, planeMemberMap_toHom, complexMap_spreadConfig]
  refine congrArg toDisc.symm (Subtype.ext ?_)
  rw [coe_spreadDisc_symm, squeeze_spreadMap (c.scale_ne_zero i) (c.inside i), squeeze_spreadDisc]
  rfl

end FactorizationHomology.Bridge.HalfPlane

end
