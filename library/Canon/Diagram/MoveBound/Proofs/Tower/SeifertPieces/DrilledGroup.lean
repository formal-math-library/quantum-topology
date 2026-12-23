/-
The group of a drilled level with one torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledToral
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OneTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SpaceHomology
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Meridian
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SeamTorus

/-!
# The group of a drilled level

A toral level with one torus, drilled along a fibre, has the bordered group of two cones and two
circles with the fibre class a power of the fibre up to powers.  The loops of the two tori
normally generate the group, as the piece lies in space, so there are two cones at most.  The loops
of the tube are powers of the fibre in the level, so with one cone or none the torus of the level
would be virtually cyclic there.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_borderedGroup`
-/

noncomputable section

open Set Topology Diagram
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.SeifertClass
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace LowDimensionalTopology.Tower

/-- With one cone at most a homomorphism that kills the subgroup of one boundary circle has torsion
on those of both. -/
theorem exists_pow_eq_one_of_cones_le_one {r : ℕ} (hr : r ≤ 1) {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hα : ∀ a, α a ≠ 0) {H : Type*} [Group H] (q : BorderedGroup true 0 2 α β →* H) {j : Fin 2}
    (hj : ∀ y ∈ (peripheralSubgroup j : Subgroup (BorderedGroup true 0 2 α β)), q y = 1)
    (i : Fin 2) {y : BorderedGroup true 0 2 α β} (hy : y ∈ peripheralSubgroup i) :
    ∃ k : ℕ, k ≠ 0 ∧ q y ^ k = 1 := by
  have hf : q fibre = 1 := hj _ (Subgroup.subset_closure (Or.inr rfl))
  have hp : q (periph j) = 1 := hj _ (Subgroup.subset_closure (Or.inl rfl))
  suffices h : ∀ i, ∃ k : ℕ, k ≠ 0 ∧ q (periph i) ^ k = 1 by
    obtain ⟨k, hk, hk1⟩ := h i
    obtain ⟨a, b, rfl⟩ := mem_peripheralSubgroup.1 hy
    refine ⟨k, hk, ?_⟩
    rw [map_mul, map_zpow, map_zpow, hf, one_zpow, mul_one, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, hk1, one_zpow]
  intro i
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨1, one_ne_zero, by rw [hp, one_pow]⟩
  interval_cases r
  · have hrel : periph 0 * periph 1 = (1 : BorderedGroup true 0 2 α β) := by
      simpa [baseWord, surfaceWord, List.finRange, periph] using
        lift_baseWord_eq_one (ε := true) (g := 0) (n := 2) (α := α) (β := β)
    have h := congrArg q hrel
    rw [map_mul, map_one] at h
    refine ⟨1, one_ne_zero, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, by simpa [show q (periph 1) = 1 from hp] using h,
      by simpa [show q (periph 0) = 1 from hp] using h, absurd rfl hij]
  · obtain ⟨c, hc, hrel⟩ : ∃ c : BorderedGroup true 0 2 α β, c ^ α 0 = fibre ^ (-β 0) ∧
        c * periph 0 * periph 1 = 1 := by
      refine ⟨PresentedGroup.of (some (cone (Fin.castAdd 2 0))), ?_, ?_⟩
      · simpa [liftWord, coneGen, PresentedGroup.of] using
          (cone_pow_eq (ε := true) (g := 0) (n := 2) (α := α) (β := β) 0)
      · simpa [baseWord, surfaceWord, List.finRange, periph, mul_assoc] using
          lift_baseWord_eq_one (ε := true) (g := 0) (n := 2) (α := α) (β := β)
    have h := congrArg q hrel
    rw [map_mul, map_mul, map_one] at h
    have hqc : q c ^ α 0 = 1 := by rw [← map_pow, hc, map_zpow, hf, one_zpow]
    refine ⟨α 0, hα 0, ?_⟩
    have hi : q (periph i) = (q c)⁻¹ := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [show q (periph 1) = 1 from hp, mul_one] at h
        exact eq_inv_of_mul_eq_one_right h
      · rw [show q (periph 0) = 1 from hp, mul_one] at h
        exact eq_inv_of_mul_eq_one_right h
      · exact absurd rfl hij
    rw [hi, inv_pow, hqc, inv_one]

namespace IsCollarDrilled

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x} {t N u : ℕ}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ} {τ : SolidTori 1}

/-- **The loops of the tube are powers of the fibre in the level.** -/
theorem mem_zpowers_of_tube (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    {x : X} (l : Path x x) (hl : ∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ closure τ.openSet) :
    fromPath (qmk l) ∈ Subgroup.zpowers (h x) := by
  let K := Circle × Metric.closedBall (0 : ℂ) 1
  have : SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have hmem : ∀ q : K, τ.map 0 (q.1, (q.2 : ℂ)) ∈ closure τ.openSet := fun q => by
    rw [τ.closure_openSet]
    exact mem_iUnion.2 ⟨0, mem_image_of_mem _ ⟨mem_univ _, q.2.2⟩⟩
  let ι : C(K, X) := ⟨fun q => ⟨τ.map 0 (q.1, (q.2 : ℂ)),
      interior_subset (hd.closure_subset (hmem q))⟩,
    ((τ.isOpenEmbedding 0).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hι : IsEmbedding ι := IsEmbedding.of_comp ι.continuous continuous_subtype_val
    ((τ.isOpenEmbedding 0).isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  have hlr : ∀ s, l s ∈ range ι := fun s => by
    have h1 := hl s
    rw [τ.closure_openSet] at h1
    obtain ⟨i, ⟨θ, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 h1
    obtain rfl := Subsingleton.elim i 0
    exact ⟨(θ, ⟨w, hw⟩), Subtype.ext he⟩
  choose a ha using hlr
  obtain ⟨k, rfl⟩ : x ∈ range ι := ⟨a 0, (ha 0).trans l.source⟩
  let l' : Path k k := ⟨⟨a, hι.continuous_iff.2 (l.continuous.congr fun s => (ha s).symm)⟩,
    hι.injective ((ha 0).trans l.source), hι.injective ((ha 1).trans l.target)⟩
  have hll : l'.map ι.continuous = l := Path.ext (funext ha)
  -- the group of the solid torus is that of the core
  let w₀ : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have := (convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, w₀.2⟩
  rw [isPathConnected_iff_pathConnectedSpace] at this
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let p : Path k ((1, w₀) : K) := PathConnectedSpace.somePath _ _
  let core : C(Circle, K) := ⟨fun z => (z, w₀), by fun_prop⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, fundamentalGroupMulEquivOfPath p (fromPath (qmk l')) =
      FundamentalGroup.map core 1 (Circle.positiveGenerator 1) ^ n := by
    refine ⟨(FundamentalGroup.circleProdEquiv 1 w₀
      (fundamentalGroupMulEquivOfPath p (fromPath (qmk l')))).toAdd,
      (FundamentalGroup.circleProdEquiv 1 w₀).injective ?_⟩
    have hgen : FundamentalGroup.circleProdEquiv 1 w₀ (FundamentalGroup.map core 1
        (Circle.positiveGenerator 1)) = Multiplicative.ofAdd 1 := by
      refine Eq.trans ?_ (Circle.fundamentalGroupEquiv_positiveGenerator 1)
      refine congrArg (Circle.fundamentalGroupEquiv 1) ?_
      exact ((FundamentalGroup.map_comp_apply ContinuousMap.fst core 1 _).symm).trans
        (FundamentalGroup.map_id_apply _ _)
    rw [map_zpow, hgen, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hcore : FundamentalGroup.map (ι.comp core) 1 (Circle.positiveGenerator 1) =
      h (ι.comp core 1) := by
    rw [positiveGenerator_one, ← hd.fromPath_core hX (ι.comp core) fun _ => rfl]
    rfl
  have h1 := congrArg (FundamentalGroup.map ι _) hn
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, map_zpow,
    show FundamentalGroup.map ι (1, w₀)
        (FundamentalGroup.map core 1 (Circle.positiveGenerator 1)) = _ from
      (FundamentalGroup.map_comp_apply ι core 1 _).symm.trans hcore] at h1
  have hl2 : FundamentalGroup.map ι k (fromPath (qmk l')) = fromPath (qmk l) := by
    rw [← hll]
    rfl
  rw [hl2] at h1
  refine ⟨n, (fundamentalGroupMulEquivOfPath (p.map ι.continuous)).injective ?_⟩
  simp only
  rw [h1, map_zpow, hX.isFibreClass.natural]
  rfl

/-- **The group of a drilled level.** -/
theorem exists_borderedGroup (hd : IsCollarDrilled X h c ci N χ d τ) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hinj : IsToralPiece X)
    {hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y}
    (hYl : IsSeifertLevel u (X \ τ.openSet) hY)
    (y₀ : ↥(X \ τ.openSet)) :
    ∃ (α : Fin 2 → ℕ) (β : Fin 2 → ℤ) (φ : Fin 2 → C(Circle × Circle, ↥(X \ τ.openSet)))
      (e : FundamentalGroup ↥(X \ τ.openSet) y₀ ≃* BorderedGroup true 0 2 α β),
      (∀ i, 2 ≤ α i) ∧ (∀ i, IsEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = Canon.manifoldBoundary 3 ↥(X \ τ.openSet) ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) y₀,
        (FundamentalGroup.map (φ i) (1, 1)).range.map
          (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
            peripheralSubgroup i) ∧
      ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ e (hY y₀) ^ i = SeifertBordered.fibre ^ j := by
  classical
  have hYc := hYl.polyhedron.isCompact
  have := isCompact_iff_compactSpace.1 hYc
  have := isConnected_iff_connectedSpace.1 hYl.isConnected
  have := hYl.isManifold.pathConnectedSpace
  have hXc := hX.polyhedron.isCompact
  have hnorm : (Subgroup.zpowers (hY y₀)).Normal := ⟨fun v hv a => by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [← conj_zpow, hYl.commute_fibreClass, mul_inv_cancel_right]
    exact zpow_mem (Subgroup.mem_zpowers _) _⟩
  have hW : ∀ (z : Canon.manifoldBoundary 3 ↥(X \ τ.openSet)) (γ : Path (z : ↥(X \ τ.openSet)) y₀),
      hY y₀ ∈
        FundamentalGroup.peripheralSubgroupB (Canon.manifoldBoundary 3 ↥(X \ τ.openSet)) z γ :=
    fun z γ => ⟨hY z, hYl.mem_range_boundary z, hYl.isFibreClass.natural _ _ γ⟩
  obtain ⟨ε, g, r, n, α, β, φ, e, hn, hg, hα, -, hφ, hdis, hcov, hper, i₀, j₀, hi₀, hj₀, hij⟩ :=
    Chambers.exists_borderedGroup_of_normal (hd.isToralPiece hX) y₀
      (hYl.isFibreClass.infinite y₀) hnorm (Chambers.smul_piece_eq_of_forall_mem hW)
  obtain ⟨rfl, rfl, -⟩ := planar_of_borderedGroup hYc hYl.isConnected hYl.isManifold hg
    (fun i => by have := hα i; omega) φ hφ hdis hcov e hper
  -- two tori
  have hfr := frontier_drilled hXc.isClosed hd.closure_subset
  have hside : ∀ {A : Set (EuclideanSpace ℝ (Fin 3))}, IsConnected A →
      A ⊆ frontier (X \ τ.openSet) →
      ∃ i, Subtype.val ⁻¹' A ⊆ range (φ i) := fun {A} hA hAf => by
    have hAY : A ⊆ (X \ τ.openSet) := hAf.trans hYc.isClosed.frontier_subset
    have hP : IsPreconnected (Subtype.val ⁻¹' A : Set ↥(X \ τ.openSet)) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hAY]
      exact hA.isPreconnected
    have hsub : (Subtype.val ⁻¹' A : Set ↥(X \ τ.openSet)) ⊆ ⋃ i, range (φ i) := by
      rw [hcov, hYl.manifoldBoundary_eq]
      exact preimage_mono hAf
    obtain ⟨a, ha⟩ := hA.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.1
      (hsub (show (⟨a, hAY ha⟩ : ↥(X \ τ.openSet)) ∈ Subtype.val ⁻¹' A from ha))
    exact ⟨i, Chambers.subset_range_of_isPreconnected φ hdis hP hsub ⟨_, ha, hi⟩⟩
  obtain ⟨iA, hiA⟩ := hside hconn (hfr ▸ subset_union_left)
  obtain ⟨iB, hiB⟩ := hside (A := frontier τ.openSet)
    ⟨by
      rw [frontier_openSet_eq]
      exact (univ_nonempty.prod (NormedSpace.sphere_nonempty.2 zero_le_one)).image _,
      by rw [frontier_openSet_eq]; exact τ.isPreconnected_torus 0⟩ (hfr ▸ subset_union_right)
  have hkind : ∀ i a, (φ i a : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ∪ frontier τ.openSet :=
    fun i a => by
    rw [← hfr]
    exact hYl.manifoldBoundary_eq.subset (hcov.subset (mem_iUnion_of_mem i (mem_range_self a)))
  have hall : ∀ i, i = iA ∨ i = iB := fun i => by
    refine (hkind i (1, 1)).imp (fun h1 => ?_) fun h1 => ?_ <;> by_contra hne
    · exact disjoint_left.1 (hdis hne) (mem_range_self _) (hiA h1)
    · exact disjoint_left.1 (hdis hne) (mem_range_self _) (hiB h1)
  have hne : iA ≠ iB := fun hAB => by
    refine hd.not_isConnected_frontier hXc.isClosed ?_
    have hr : frontier (X \ τ.openSet) = Subtype.val '' range (φ iA) := by
      have h1 : Subtype.val ⁻¹' frontier (X \ τ.openSet) = range (φ iA) := by
        rw [← hYl.manifoldBoundary_eq, ← hcov]
        exact Subset.antisymm (iUnion_subset fun i => by
          rcases hall i with rfl | rfl
          exacts [subset_rfl, hAB ▸ subset_rfl]) (subset_iUnion (fun i => range (φ i)) iA)
      rw [← h1, Subtype.image_preimage_coe, inter_eq_right.2 hYc.isClosed.frontier_subset]
    rw [hr]
    have := FundamentalGroup.pathConnectedSpace_torus
    exact (isConnected_range (φ iA).continuous).image _ continuous_subtype_val.continuousOn
  obtain rfl : n = 2 := by
    have h1 : (Finset.univ : Finset (Fin n)) = {iA, iB} :=
      (Finset.eq_univ_iff_forall.2 fun i => by simpa using hall i).symm
    simpa [Finset.card_pair hne] using congrArg Finset.card h1
  choose p hp using hper
  -- two cones at most
  have hle : r ≤ 2 := card_cones_le_two hα fun F hF hFp y => by
    have h1 : F.comp e.toMonoidHom = 1 := eq_one_of_tori hYc hYl.isConnected hYl.isManifold
      φ hφ hdis hcov _ fun i => ⟨p i, fun v => by
        have hv : e (fundamentalGroupMulEquivOfPath (p i) (FundamentalGroup.map (φ i) (1, 1) v)) ∈
            peripheralSubgroup i := hp i ▸ ⟨_, ⟨v, rfl⟩, rfl⟩
        obtain ⟨a, b, hab⟩ := mem_peripheralSubgroup.1 hv
        show F (e _) = 1
        rw [← hab, map_mul, map_zpow, map_zpow, hF, hFp i, one_zpow, one_zpow, one_mul]⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    exact DFunLike.congr_fun h1 y
  -- two cones at least
  obtain rfl : r = 2 := by
    refine le_antisymm hle ?_
    by_contra hlt
    let ι : C(↥(X \ τ.openSet), X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
    let Z := Subgroup.zpowers (h (ι y₀))
    have : Z.Normal := ⟨fun v hv a => by
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
      rw [← conj_zpow, hX.commute_fibreClass, mul_inv_cancel_right]
      exact zpow_mem (Subgroup.mem_zpowers _) _⟩
    let q : BorderedGroup true 0 2 α β →* FundamentalGroup X (ι y₀) ⧸ Z :=
      (QuotientGroup.mk' Z).comp ((FundamentalGroup.map ι y₀).comp e.symm.toMonoidHom)
    let m := fun i => fundamentalGroupMulEquivOfPath ((p i).map ι.continuous)
    have hqv : ∀ i v, q (e (fundamentalGroupMulEquivOfPath (p i)
        (FundamentalGroup.map (φ i) (1, 1) v))) =
          QuotientGroup.mk (m i (FundamentalGroup.map (ι.comp (φ i)) (1, 1) v)) := fun i v => by
      show QuotientGroup.mk (FundamentalGroup.map ι y₀ (e.symm (e _))) = _
      rw [e.symm_apply_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
        ← FundamentalGroup.map_comp_apply]
    have hj : ∀ y ∈ (peripheralSubgroup iB : Subgroup (BorderedGroup true 0 2 α β)), q y = 1 := by
      intro y hy
      obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := (hp iB).ge hy
      refine (hqv iB v).trans ((QuotientGroup.eq_one_iff _).2 ?_)
      induction v using Path.Homotopic.Quotient.ind with
      | mk l =>
        obtain ⟨k, hk⟩ := hd.mem_zpowers_of_tube hX (l.map (ι.comp (φ iB)).continuous) fun s =>
          frontier_subset_closure ((hkind iB (l s)).resolve_left fun h1 =>
            disjoint_left.1 (hdis hne) (hiA h1) (mem_range_self _))
        refine ⟨k, ?_⟩
        show h (ι y₀) ^ k = m iB (fromPath (qmk (l.map (ι.comp (φ iB)).continuous)))
        rw [← hk, map_zpow]
        exact congrArg (· ^ k) (hX.isFibreClass.natural _ _ ((p iB).map ι.continuous)).symm
    -- so the torus of the level is virtually cyclic
    have hinjA : Function.Injective (FundamentalGroup.map (ι.comp (φ iA)) (1, 1)) := by
      have hbd : ∀ a, ι (φ iA a) ∈ Canon.manifoldBoundary 3 X := fun a => by
        rw [hX.manifoldBoundary_eq]
        exact (hkind iA a).resolve_right fun h1 =>
          disjoint_left.1 (hdis hne) (mem_range_self a) (hiB h1)
      let ψ : C(Circle × Circle, Canon.manifoldBoundary 3 X) :=
        ⟨fun a => ⟨ι (φ iA a), hbd a⟩, (ι.continuous.comp (φ iA).continuous).subtype_mk _⟩
      have hψ : Function.Bijective ψ := by
        refine ⟨fun a b hab => (hφ iA).injective (Subtype.ext ?_), fun z => ?_⟩
        · exact congrArg (fun z : Canon.manifoldBoundary 3 X =>
            ((z : X) : EuclideanSpace ℝ (Fin 3))) hab
        · have hz : ((z : X) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X :=
            hX.manifoldBoundary_eq.subset z.2
          obtain ⟨a, ha⟩ := hiA (show (⟨_, hYc.isClosed.frontier_subset
            (hfr.ge (Or.inl hz))⟩ : ↥(X \ τ.openSet)) ∈ Subtype.val ⁻¹' frontier X from hz)
          exact ⟨a, Subtype.ext (Subtype.ext (congrArg Subtype.val ha :))⟩
      have hb := (FundamentalGroup.map_homeomorph_bijective
        (ψ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ)) (1, 1)).1
      intro v w hvw
      refine hb (hinj.isPi1Injective _ ?_)
      rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
      exact hvw
    have hpow : ∀ v, ∃ (k : ℕ) (j : ℤ), k ≠ 0 ∧
        m iA (FundamentalGroup.map (ι.comp (φ iA)) (1, 1) v) ^ k = h (ι y₀) ^ j := fun v => by
      obtain ⟨k, hk, hk1⟩ := exists_pow_eq_one_of_cones_le_one (by omega)
        (fun a => by have := hα a; omega) q hj iA (hp iA ▸ ⟨_, ⟨v, rfl⟩, rfl⟩ :
          e (fundamentalGroupMulEquivOfPath (p iA) (FundamentalGroup.map (φ iA) (1, 1) v)) ∈
            peripheralSubgroup iA)
      rw [hqv, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk1
      obtain ⟨j, hj⟩ := hk1
      exact ⟨k, j, hk, hj.symm⟩
    let T := FundamentalGroup.torusEquiv (1 : Circle) 1
    obtain ⟨k, a, hk, ha⟩ := hpow (T.symm (.ofAdd 1, 1))
    obtain ⟨l, b, hl, hb⟩ := hpow (T.symm (1, .ofAdd 1))
    let Ψ := (m iA).toMonoidHom.comp (FundamentalGroup.map (ι.comp (φ iA)) (1, 1))
    have hΨ : Function.Injective Ψ := (m iA).injective.comp hinjA
    have h3 : Ψ ((T.symm (.ofAdd 1, 1) ^ k) ^ b) = Ψ ((T.symm (1, .ofAdd 1) ^ l) ^ a) := by
      rw [map_zpow, map_zpow, map_pow, map_pow]
      show (m iA _ ^ k) ^ b = (m iA _ ^ l) ^ a
      rw [ha, hb, ← zpow_mul, ← zpow_mul, mul_comm]
    have h4 := congrArg (fun v => (T v).1.toAdd) (hΨ h3)
    simp only [map_zpow, map_pow, MulEquiv.apply_symm_apply, Prod.pow_fst,
      one_pow, one_zpow, toAdd_zpow, toAdd_pow, toAdd_ofAdd, toAdd_one, smul_eq_mul,
      nsmul_eq_mul, mul_one] at h4
    obtain rfl : b = 0 := (mul_eq_zero.1 h4).resolve_right (by exact_mod_cast hk)
    rw [zpow_zero] at hb
    have h5 : T.symm (1, .ofAdd 1) ^ l = 1 :=
      hΨ ((map_pow Ψ _ l).trans (hb.trans (map_one Ψ).symm))
    have h6 := congrArg (fun v => (T v).2.toAdd) h5
    simp only [map_pow, map_one, MulEquiv.apply_symm_apply, Prod.pow_snd, Prod.snd_one,
      toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one] at h6
    exact hl (by exact_mod_cast h6)
  exact ⟨α, β, φ, e, hα, fun i => (hφ i).isEmbedding, hdis, hcov, fun i => ⟨p i, hp i⟩,
    i₀, j₀, hi₀, hj₀, hij⟩

end IsCollarDrilled

end LowDimensionalTopology.Tower
