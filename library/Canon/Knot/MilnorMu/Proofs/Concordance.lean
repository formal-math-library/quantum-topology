/-
Proof that Milnor's numbers modulo their indeterminacy are invariants of concordance.
-/
import Canon.Knot.MilnorMu.Proofs.WellDefined
import Canon.Lemmas.Knot.ConcordanceComplement.Framing

/-!
# Concordance invariance of Milnor's invariants

The complement of the cylinders of a concordance in `ℝ⁴` minus the origin receives the groups of
both links, the meridians freely generate its abelianised group, and the tori around the cylinders
carry its second homology. Both peripheral systems go to the tori around the cylinders, so that
they differ there by one conjugation for each component, and Milnor's congruences apply.
-/

open scoped Manifold
open Set Metric AlgebraicTopology Topology

namespace Knot

/-- A torus homotopic to another one, joined to a base point along a path, gives the same classes
there as the other one joined along some path. -/
theorem exists_path_transport {Y : Type} [TopologicalSpace Y] {f g : C(Circle × Circle, Y)}
    (h : f.Homotopic g) {y : Y} (d : Path (f (1, 1)) y) :
    ∃ δ : Path (g (1, 1)) y, ∀ c,
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map g (1, 1) c) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath d (FundamentalGroup.map f (1, 1) c) := by
  obtain ⟨H⟩ := h
  refine ⟨(H.evalAt (1, 1)).symm.trans d, fun c => ?_⟩
  rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt H,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
      (q := d) ((Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
        (Path.Homotopic.hcomp ⟨(Path.Homotopy.reflTransSymm _).symm⟩ (Path.Homotopic.refl d))).trans
          ⟨Path.Homotopy.reflTrans d⟩)]

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C)

/-- A peripheral system of the link at one end goes, on a sphere far out, to the meridians and
parallels of the tori around the cylinders. -/
theorem exists_paths {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1)
    (hpar : ∀ i, Abelianization.of
      ((T.isPositiveTube_endTube i hu).isTube.parallel (1, 1)) = 1)
    {K : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hK : ∀ i t, T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) = K i t)
    {a : ℝ} (ha : ∀ i (x : Circle × Circle), 0 ≤ s *
      (a - Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖))
    (ι : C(↥(⋃ j, range (K j))ᶜ, ↥(TubeCores.compl T.embedding)))
    (hι : ∀ y, ((ι y).1 : EuclideanSpace ℝ (Fin 4)) =
      Real.exp a • (y.1 : EuclideanSpace ℝ (Fin 4)))
    {x : ↥(⋃ j, range (K j))ᶜ} {mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (K j))ᶜ x}
    (hsys : IsPeripheralSystem K mer lon) :
    ∀ i, ∃ δ : Path (TubeCores.torus T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding i
        (1, 1)) (ι x),
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.map
            (TubeCores.torus T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding i) (1, 1)
            ((FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1))) =
          FundamentalGroup.map ι x (mer i) ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.map
            (TubeCores.torus T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding i) (1, 1)
            ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))) =
          FundamentalGroup.map ι x (lon i) := by
  intro i
  obtain ⟨ν, hν, hd, θ, γ, hθ, hcore, hpar', hmer, hlon⟩ := hsys i
  have hr : (range fun t => T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      range (K i) := congrArg range (funext (hK i))
  have hp := T.isPositiveTube_endTube i hu
  -- the end as a tube of the component
  have key : ∀ S, (range fun t => T.endTube i u
      (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) = S →
      ∃ h : IsPositiveTube S (T.endTube i u), Abelianization.of (h.isTube.parallel (1, 1)) = 1 := by
    rintro _ rfl
    exact ⟨hp, hpar i⟩
  obtain ⟨h₁, hpar₁⟩ := key _ hr
  have hd₁ : ∀ j, j ≠ i → Disjoint (range (T.endTube i u)) (range (K j)) := by
    intro j hj
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨t, ht⟩
    rw [← hK] at ht
    exact hj (T.endTube_injective j hu ht).1
  have hsub : ∀ {ρ : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (∀ j, j ≠ i → Disjoint (range ρ) (range (K j))) →
        range ρ ∩ ⋃ j, range (K j) ⊆ range (K i) := by
    rintro ρ hρ y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (Set.disjoint_left.1 (hρ j hji) hy)
  have h1 := IsPositiveTube.homotopic_boundaryTori (subset_iUnion (fun j => range (K j)) i)
    hν h₁ (hsub hd) (hsub hd₁) (T := hν.isTube.linkTorus hd) (T' := h₁.isTube.linkTorus hd₁)
    (fun _ => rfl) (fun _ => rfl) θ (OrderIso.refl ℝ) hθ (fun _ => rfl)
    (fun t => (hcore t).symm.trans (hK i t).symm) hpar' hpar₁
  have h2 := T.homotopic_torus hu (ha i) (Y := TubeCores.compl T.embedding)
    (fun v hv => (TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
      T.pairwise_disjoint_embedding).2 hv)
    (ι.comp (h₁.isTube.linkTorus hd₁))
    (TubeCores.torus T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding i)
    (fun v => hι _) (fun v => rfl)
  obtain ⟨δ, hδ⟩ := exists_path_transport
    (((ContinuousMap.Homotopic.refl ι).comp h1).trans h2) (γ.map ι.continuous)
  refine ⟨δ, ?_, ?_⟩
  · rw [hδ, ← hmer, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    simp only [torusEquiv_symm_eq_loops.2, FundamentalGroup.map_comp_apply]
  · rw [hδ, ← hlon, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    simp only [torusEquiv_symm_eq_loops.1, FundamentalGroup.map_comp_apply]

end CylinderTubes

/-- A homomorphism carries a word in inverted elements to the word in their inverted images. -/
theorem map_lift_inv {ι G H : Type*} [Group G] [Group H] (ψ : G →* H) (me : ι → G)
    (v : FreeGroup ι) :
    ψ (FreeGroup.lift (fun i => (me i)⁻¹) v) = FreeGroup.lift (fun i => (ψ (me i))⁻¹) v :=
  DFunLike.congr_fun (FreeGroup.ext_hom (ψ.comp (FreeGroup.lift fun i => (me i)⁻¹))
    (FreeGroup.lift fun i => (ψ (me i))⁻¹) fun _ => by simp) v

/-- Words of two groups whose meridians and longitudes become conjugate, component by component,
in a group with Milnor's presentation of the nilpotent quotients have congruent numbers. -/
theorem milnor_congruence_of_maps {m : ℕ} {G H H' : Type} [Group G] [Group H] [Group H']
    (φ : H →* G) (φ' : H' →* G) (mer lon : Fin m → H) (mer' lon' : Fin m → H') (g : Fin m → G)
    (hg : ∀ i, φ' (mer' i) = g i * φ (mer i) * (g i)⁻¹ ∧
      φ' (lon' i) = g i * φ (lon i) * (g i)⁻¹)
    (hab : Function.Bijective (Abelianization.map (FreeGroup.lift fun i => (φ (mer i))⁻¹)))
    (hlift : FreeGroup.HasTorusLifting (FreeGroup.lift fun i => (φ (mer i))⁻¹)
      fun i => (φ (lon i))⁻¹)
    {I : List (Fin m)} (hI : 2 ≤ I.length) {q q' : ℕ} (hq : I.length ≤ q) (hq' : I.length ≤ q')
    {w w' : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, (FreeGroup.lift (fun i => MulOpposite.op (mer i)) (w j)).unop⁻¹ * lon j ∈
      (⊤ : Subgroup H).lowerCentralSeries (q - 1))
    (hw' : ∀ j, (FreeGroup.lift (fun i => MulOpposite.op (mer' i)) (w' j)).unop⁻¹ * lon' j ∈
      (⊤ : Subgroup H').lowerCentralSeries (q' - 1)) :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] := by
  refine milnorDelta_eq_and_milnorMu_modEq w w' hI fun d u j hu => ?_
  have hlen : I.length = u.length + 1 := by simp [hu]
  rw [hu]
  refine FreeGroup.milnor_congruence_of_conj (l := fun i => (φ (lon i))⁻¹)
    (f' := FreeGroup.lift fun i => (φ' (mer' i))⁻¹) (l' := fun i => (φ' (lon' i))⁻¹) (g := g)
    hab hlift (fun i => ?_) (N := q - 1) (N' := q' - 1) (fun i => ?_) (fun i => ?_) d u j
    (by omega) (by omega)
  · simp only [FreeGroup.lift_apply_of]
    rw [(hg i).1, (hg i).2]
    exact ⟨by group, by group⟩
  · have h1 := Subgroup.mem_map_of_mem φ (inv_mul_mem_of_milnorWord mer lon (hw i))
    rw [Subgroup.map_lowerCentralSeries, map_mul, map_inv, map_inv, map_lift_inv φ mer] at h1
    exact Subgroup.lowerCentralSeries_mono _ le_top h1
  · have h1 := Subgroup.mem_map_of_mem φ' (inv_mul_mem_of_milnorWord mer' lon' (hw' i))
    rw [Subgroup.map_lowerCentralSeries, map_mul, map_inv, map_inv, map_lift_inv φ' mer'] at h1
    exact Subgroup.lowerCentralSeries_mono _ le_top h1

/-- Milnor's invariants of concordant smooth links agree.

Route: the page refers to Stallings for the proof. A concordance is read as cylinders in `ℝ⁴` minus
the origin with continuous tubes around them, zero-framed at both ends
(`Knot.Link.Concordant.exists_zeroFramed_cylinderTubes`); in their complement both peripheral
systems are conjugate component by component (`Knot.CylinderTubes.exists_paths`), and the
congruences are Milnor's (`FreeGroup.milnor_congruence_of_conj`, through
`Knot.milnor_congruence_of_maps`).

Departure: Stallings' theorem on maps inducing isomorphisms of nilpotent quotients is not used;
Milnor's presentation of the nilpotent quotients of the group of the complement is got from its
homology instead (`TubeCores.bijective_abelianization`, `TubeCores.hasTorusLifting`). -/
theorem milnorMu_of_concordant_proved {m : ℕ}
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (h : L.Concordant L')
    (I : List (Fin m)) (hI : 2 ≤ I.length) (q q' : ℕ) (hq : I.length ≤ q) (hq' : I.length ≤ q')
    (w w' : Fin m → FreeGroup (Fin m)) (hw : IsMilnorWords (fun i => L i) q w)
    (hw' : IsMilnorWords (fun i => L' i) q' w') :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] := by
  obtain ⟨x, mer, lon, hsys, hcond⟩ := hw
  obtain ⟨x', mer', lon', hsys', hcond'⟩ := hw'
  obtain ⟨C, T, hpar⟩ := h.exists_zeroFramed_cylinderTubes
  -- the ambient space
  have : PathConnectedSpace ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by rw [← Module.finrank_eq_rank]; simp) 0)
  have : LocallyPathConnectedSpace ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))))) :=
    subsingleton_singularHomology_compl_singleton (d := 3) one_ne_zero (by norm_num) 0
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))))) :=
    subsingleton_singularHomology_compl_singleton (d := 3) two_ne_zero (by norm_num) 0
  -- the two spheres
  have hincl : ∀ (u s : ℝ) (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1)
      (K : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i t, T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) = K i t) →
      ∃ a : ℝ, (∀ i (x : Circle × Circle), 0 ≤ s *
          (a - Real.log ‖T.toFun i (x.1, u, (√2)⁻¹ • (x.2 : ℂ))‖)) ∧
        ∃ ι : C(↥(⋃ j, range (K j))ᶜ, ↥(TubeCores.compl T.embedding)),
          ∀ y, ((ι y).1 : EuclideanSpace ℝ (Fin 4)) =
            Real.exp a • (y.1 : EuclideanSpace ℝ (Fin 4)) := by
    intro u s hu K hK
    obtain ⟨a, ha, hb⟩ := T.exists_height u s (by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    have hmem : ∀ y : ↥(⋃ j, range (K j))ᶜ,
        (⟨Real.exp a • (y.1 : EuclideanSpace ℝ (Fin 4)),
          smul_ne_zero (Real.exp_pos a).ne' (ne_zero_of_mem_unit_sphere y.1)⟩ :
            ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) ∈ TubeCores.compl T.embedding := by
      intro y hy
      obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 hy
      obtain ⟨t, ht⟩ := T.mem_core_of_smul_eq hu ha hv (congrArg Subtype.val hvy)
      exact y.2 (mem_iUnion.2 ⟨i, t, (hK i t).symm.trans ht⟩)
    exact ⟨a, hb, ⟨fun y => ⟨_, hmem y⟩, (((show Continuous fun y : ↥(⋃ j, range (K j))ᶜ =>
      Real.exp a • (y.1 : EuclideanSpace ℝ (Fin 4)) by fun_prop).subtype_mk _)).subtype_mk _⟩,
      fun y => rfl⟩
  obtain ⟨a, ha, ι, hι⟩ := hincl 0 (-1) (Or.inl ⟨rfl, rfl⟩) (fun i => L i) fun i t =>
    Subtype.ext (T.endTube_core_zero i t)
  obtain ⟨b, hb, ι', hι'⟩ := hincl 1 1 (Or.inr ⟨rfl, rfl⟩) (fun i => L' i) fun i t =>
    Subtype.ext (T.endTube_core_one i t)
  choose δ hδ using T.exists_paths (Or.inl ⟨rfl, rfl⟩)
    (fun i => hpar i 0 (-1) (Or.inl ⟨rfl, rfl⟩))
    (fun i t => Subtype.ext (T.endTube_core_zero i t)) ha ι hι hsys
  choose δ' hδ' using T.exists_paths (Or.inr ⟨rfl, rfl⟩)
    (fun i => hpar i 1 1 (Or.inr ⟨rfl, rfl⟩))
    (fun i t => Subtype.ext (T.endTube_core_one i t)) hb ι' hι' hsys'
  have hW := isPathConnected_iff_pathConnectedSpace.1 (TubeCores.isPathConnected_compl
    T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding T.isClosed_image_core)
  let pth := PathConnectedSpace.somePath (ι' x') (ι x)
  let φ := FundamentalGroup.map ι x
  let φ' := (FundamentalGroup.fundamentalGroupMulEquivOfPath pth).toMonoidHom.comp
    (FundamentalGroup.map ι' x')
  let g : Fin m → FundamentalGroup ↥(TubeCores.compl T.embedding) (ι x) := fun i =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ i).symm.trans ((δ' i).trans pth)))
  have hg : ∀ i, φ' (mer' i) = g i * φ (mer i) * (g i)⁻¹ ∧
      φ' (lon' i) = g i * φ (lon i) * (g i)⁻¹ := by
    intro i
    have hk : ∀ c, FundamentalGroup.fundamentalGroupMulEquivOfPath pth
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (δ' i) c) =
          g i * FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i) c * (g i)⁻¹ := fun c =>
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath_trans (δ' i) pth c).symm.trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj (δ i) ((δ' i).trans pth) c)).trans
          (MulAut.conj_apply _ _)
    have e1 := (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath pth) (hδ' i).1).symm.trans
      (hk _)
    have e2 := (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath pth) (hδ' i).2).symm.trans
      (hk _)
    exact ⟨e1.trans (congrArg (fun z => g i * z * (g i)⁻¹) (hδ i).1),
      e2.trans (congrArg (fun z => g i * z * (g i)⁻¹) (hδ i).2)⟩
  have hspan : ∀ i, φ (lon i) ∈ (FreeGroup.lift fun i => (φ (mer i))⁻¹).range ⊔
      commutator (FundamentalGroup ↥(TubeCores.compl T.embedding) (ι x)) := by
    intro i
    obtain ⟨c, hc⟩ := hsys.bijective_abelianization.2 (Abelianization.of (lon i))
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective c
    have h1 := congrArg (Abelianization.map φ) hc
    change Abelianization.of (φ (FreeGroup.lift (fun i => (mer i)⁻¹) v)) =
      Abelianization.of (φ (lon i)) at h1
    rw [map_lift_inv φ mer v] at h1
    rw [← mul_inv_cancel_left (FreeGroup.lift (fun i => (φ (mer i))⁻¹) v) (φ (lon i))]
    exact Subgroup.mul_mem_sup ⟨v, rfl⟩ (QuotientGroup.eq.1 h1)
  have hab := TubeCores.bijective_abelianization T.isOpenEmbedding_embedding
    T.pairwise_disjoint_embedding T.isClosed_image_core δ (fun i => (hδ i).1) (fun i => (hδ i).2)
    hspan
  have hlift := TubeCores.hasTorusLifting T.isOpenEmbedding_embedding
    T.pairwise_disjoint_embedding T.isClosed_image_core δ (fun i => (hδ i).1) (fun i => (hδ i).2)
    hab
  exact milnor_congruence_of_maps φ φ' mer lon mer' lon' g hg hab hlift hI hq hq' hcond hcond'

end Knot
