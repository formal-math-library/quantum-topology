/-
The difference of two Euler structures from the difference of their charges.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldTop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Position

/-!
# Charges and the action of first homology

Two fields that correspond to Euler structures of one triangulation are compared with the singular
field of the triangulation, made adapted on narrow tubes of a surgery whose cores miss the centres
of the cells.  The invariant modulo the linking matrix then gives the difference of the structures:
it is the sum of the meridians with half the differences of the charges, torsion included.

* `Canon.SpatialFramedLink.exists_quotient_eq_sum_of_hasCharge`: the formula.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

open Link FieldDegree SphereThree

/-- The characters with values in `ℂ / 2 ℤ` separate the elements of an abelian group. -/
private theorem exists_character_apply_ne_zero {A : Type*} [AddCommGroup A] {d : A} (hd : d ≠ 0) :
    ∃ c : A →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), c d ≠ 0 := by
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hd
  let j : AddCircle (1 : ℚ) →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    QuotientAddGroup.map _ _ ((AddMonoidHom.mulLeft (2 : ℂ)).comp (Rat.castHom ℂ).toAddMonoidHom)
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_comap.2
        (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)))
  have hj : Injective j := (injective_iff_map_eq_zero j).2 fun q => by
    induction q using QuotientAddGroup.induction_on with | _ q
    intro hq
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hq)
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    simp only [zsmul_eq_mul, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, Rat.coe_castHom, AddMonoidHom.coe_mulLeft] at hn ⊢
    rw [mul_comm (2 : ℂ), mul_one] at *
    exact_mod_cast mul_right_cancel₀ two_ne_zero hn
  exact ⟨j.comp χ, (map_ne_zero_iff j hj).2 hχ⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

omit [CompactSpace M] [ConnectedSpace M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] in
/-- An isotopy carries the new cores and the added point off finitely many given points. -/
private theorem exists_isotopy_avoiding (g : L.toLink.IsSurgeryGluing o τ ψ σ) {P : Set M}
    (hP : P.Finite) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
      ∀ x ∈ tubeCores σ ∪ {ψ northPole}, h x ∉ P := by
  have := hP.to_subtype
  obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_of_subset_curves
    (k := fun (p : P) (_ : ℝ) => (p : M)) (m := ∞) (fun _ => contMDiff_const) hP.isClosed
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, 0, rfl⟩)
    (γ := Sum.elim (fun i t => σ i (t, 0)) fun (_ : Unit) _ => ψ northPole)
    (S := fun _ => univ) (fun _ => convex_univ) (by
      rintro (i | _)
      · have hσ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) := fun p =>
          (g.solid_localDiffeomorph i p).contMDiffAt
        exact (hσ.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℂ))
          (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffOn
      · exact contMDiffOn_const)
    (A := tubeCores σ ∪ {ψ northPole})
    (g.isTubeSystem_solid.isCompact_tubeCores.union isCompact_singleton) (by
      rintro q (hq | rfl)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨.inl i, t, trivial, rfl⟩
      · exact mem_iUnion.2 ⟨.inr (), 0, trivial, rfl⟩)
    isCompact_empty (empty_disjoint _) isOpen_univ (subset_univ _)
  exact ⟨h, hh, fun x hx hxP => disjoint_left.1 hd ⟨x, Or.inr hx, rfl⟩ hxP⟩

omit [CompactSpace M] [ConnectedSpace M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] in
/-- Finitely many points have disjoint contractible neighbourhoods off a closed set off them. -/
private theorem exists_regions {P B : Set M} (hP : P.Finite) (hB : IsClosed B)
    (hBP : Disjoint B P) :
    ∃ R : P → Set M, (∀ p, IsPuncturedRegion (R p) {(p : M)} ∧ Disjoint (R p) B) ∧
      Pairwise fun p q => Disjoint (R p) (R q) := by
  obtain ⟨U, hU, hdis⟩ := hP.t2_separation
  choose e he hemb heU he0 using fun p : P => exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 3)) ((hU p).2.inter hB.isOpen_compl)
    (x := (p : M)) ⟨(hU p).1, fun h => disjoint_left.1 hBP h p.2⟩
  refine ⟨fun p => e p '' ball 0 1, fun p => ⟨?_, ?_⟩, fun p q hpq => ?_⟩
  · have := (isPuncturedRegion_point (0 : EuclideanSpace ℝ (Fin 3)) one_pos).image (hemb p)
    rwa [image_singleton, he0] at this
  · exact (disjoint_compl_left (a := B)).mono_left
      ((image_subset_range _ _).trans ((heU p).trans inter_subset_right))
  · exact (hdis p.2 q.2 fun h => hpq (Subtype.ext h)).mono
      ((image_subset_range _ _).trans ((heU p).trans inter_subset_left))
      ((image_subset_range _ _).trans ((heU q).trans inter_subset_left))

omit [CompactSpace M] in
/-- **The difference of two charged structures.**  Fields with charges `k`, `k'` that correspond to
two structures of one triangulation have `k = k' + 2 m`, and the translation between the
structures is the sum of the classes of the meridians with the coefficients `m`. -/
theorem exists_quotient_eq_sum_of_hasCharge (T : SmoothTriangulation 3 M)
    {e e' : EulerStructure M} {u u' : NonsingularVectorField 3 M} (hu : T.Corresponds e u)
    (hu' : T.Corresponds e' u') (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    {k k' : Fin L.numComponents → ℤ} (hk : L.toLink.HasCharge o τ ψ σ u k)
    (hk' : L.toLink.HasCharge o τ ψ σ u' k')
    {γ : Fin L.numComponents → C(Circle, ↥L.toLink.imageᶜ)}
    (hγ : ∀ i, IsMeridianLoop (standardOrientation 3) L.toLink.image (L.curve i) univ (γ i)) :
    ∃ m : Fin L.numComponents → ℤ, (∀ j, k j = k' j + 2 * m j) ∧
      EulerStructure.quotient e e' =
        ∑ j, m j • loopHomologyClass ((exteriorInSpace hk.1).comp (γ j)) := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hfin : Finite (Σ n, Cell M n) := RelCWComplex.finite_cells_of_finite
  have := Fintype.ofFinite (Σ n, Cell M n)
  -- the cores miss the centres
  set P : Set M := range fun a : Σ n, Cell M n => cellCenter a.1 a.2
  have hP : P.Finite := finite_range _
  obtain ⟨h₀, hh, hoffP⟩ := exists_isotopy_avoiding hk.1 hP
  obtain ⟨h, rfl⟩ := hh.exists_diffeomorph
  set ψ₁ := h ∘ ψ
  set σ₁ := fun i => h ∘ σ i
  have g₁ : L.toLink.IsSurgeryGluing o τ ψ₁ σ₁ := (hk.comp_isIsotopicToIdIn hh).1
  have hNP : ψ₁ northPole ∉ P := hoffP _ (Or.inr rfl)
  have hPspace : ∀ a : Σ n, Cell M n, cellCenter a.1 a.2 ∈ range g₁.spatial := fun a => by
    rw [g₁.range_spatial]
    refine ⟨fun hc => ?_, fun hn => hNP ⟨a, hn⟩⟩
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 hc
    exact hoffP (σ i (t, 0)) (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)) ⟨a, hit.symm⟩
  -- an Euler chain of arcs in space
  choose y hy using hPspace
  obtain ⟨y₀, hy₀⟩ := L.toLink.isPathConnected_complement.nonempty
  have : PathConnectedSpace ↥L.toLink.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.toLink.isPathConnected_complement
  let r : ∀ a, Path (⟨y₀, hy₀⟩ : ↥L.toLink.complement) (y a) := fun a =>
    PathConnectedSpace.somePath _ _
  let arc : ∀ a : Σ n, Cell M n, Path (g₁.spatial ⟨y₀, hy₀⟩) (cellCenter a.1 a.2) := fun a =>
    ((r a).map g₁.spatial.continuous).cast rfl (hy a).symm
  obtain ⟨sp, -⟩ := EulerStructure.exists_spider (X := M) (g₁.spatial ⟨y₀, hy₀⟩) e
  let E₀ : EulerChain M :=
    { chain := ∑ᶠ a : Σ n, Cell M n, cellSign a • Hurewicz.chain (Hurewicz.pathSimplex (arc a))
      point := fun a => cellCenter a.1 a.2
      point_mem := cellCenter_mem_openCell
      boundary_eq := by
        have h := sp.sum_neg_one_pow
        simp only [finsum_eq_sum_of_fintype] at h ⊢
        simp only [map_sum, map_zsmul, EulerChain.singularBoundary_pathSimplex, zsmul_sub,
          Finset.sum_sub_distrib]
        rw [sub_eq_self]
        exact ((map_sum ((zmultiplesHom _) (Hurewicz.pointChain _)) _ _).symm.trans
          (congrArg _ h)).trans (map_zero _) }
  have hchain : E₀.chain = ∑ a : Σ n, Cell M n,
      cellSign a • Hurewicz.chain (Hurewicz.pathSimplex (arc a)) := finsum_eq_sum_of_fintype _
  -- narrow tubes off the arcs and the centres
  set K : Set M := P ∪ ⋃ a, range (arc a)
  have hKc : IsClosed K := hP.isClosed.union
    (isClosed_iUnion_of_finite fun a => (isCompact_range (arc a).continuous).isClosed)
  have hKspace : ∀ q ∈ K, q ∈ range g₁.spatial := by
    rintro q (⟨a, rfl⟩ | hq)
    · exact ⟨y a, hy a⟩
    · obtain ⟨a, l, rfl⟩ := mem_iUnion.1 hq
      exact ⟨r a l, rfl⟩
  obtain ⟨R, hR, hRK⟩ := g₁.exists_solid_subset hKc.isOpen_compl fun q hq hqK =>
    (g₁.range_spatial.subset (hKspace q hqK)).1 hq
  set c := min (R / 4) 1 with hc_def
  have hc : 0 < c := lt_min (by linarith) one_pos
  have hsolid : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 4 * c → σ₁ i p ∉ K := fun i p hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (g₁.solid_mem_iUnion i p
      (hp.trans (by linarith [min_le_left (R / 4) (1 : ℝ)] : 4 * c ≤ R)))
    exact hRK j hj
  have hbar : ∀ q, T.stiefelField q = 0 → q ∈ P := fun q hq => by
    obtain ⟨cell, hcell⟩ := hu.1.exists_cellEquiv
    have hb : q ∈ T.barycentres := by
      by_contra hb
      exact T.stiefelField_ne_zero_of_notMem_barycentres hb hq
    obtain ⟨x, ⟨fs, hfs, hx⟩, rfl⟩ := hb
    refine ⟨cell.symm ⟨fs, hfs⟩, ?_⟩
    show cellCenter _ _ = _
    rw [(hcell _).2.2, Equiv.apply_symm_apply, ← hx, T.extend_apply]
  obtain ⟨Y, hY, hY0, hYh, hYa, hYoff⟩ := g₁.exists_section_adapted
    T.continuous_stiefelField hc fun i p hp h0 => hsolid i p hp (Or.inl (hbar _ h0))
  have hY0' : ∀ q, Y q = 0 → q ∈ P := fun q hq => hbar q ((hY0 q).1 hq)
  have hYoff' : ∀ q ∈ K, Y q = T.stiefelField q := fun q hq =>
    hYoff q fun i p hp hpq => hsolid i p hp.le (hpq ▸ hq)
  -- the narrow gluing
  have hc1 : c ≤ 1 := min_le_right _ _
  have hk₂ := (hk.comp_isIsotopicToIdIn hh).scale hc hc1
  have hk₂' := (hk'.comp_isIsotopicToIdIn hh).scale hc hc1
  have hτ₂ := hτ.scale hc
  have g₂ := hk₂.1
  set τ₂ := fun i => τ i ∘ tubeScale c
  set σ₂ := fun i => σ₁ i ∘ tubeScale c
  have hYa₂ : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (Y (σ₂ i p) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ₂ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ₂ i) p (1, 0) := fun i p hp => by
    rw [g₁.tubes.tubeSign_scale hc, differential_comp_tubeScale
      ((g₁.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)),
      show tubeScale c (1, 0) = (1, 0) by simp]
    exact hYa i _ (by rw [norm_tubeScale_snd hc.le]; nlinarith)
  have hYI : HasFieldIndices Y (singularBoundary M 0 E₀.chain) := by
    refine (T.hasFieldIndices_stiefelField hu.1 E₀ fun a => rfl).congr hY0 fun q hq => ?_
    refine eventually_of_mem ((g₁.isCompact_iUnion_solid (4 * c)).isClosed.isOpen_compl.mem_nhds
      fun hm => ?_) fun x hx => hYoff x fun i p hp hpx => hx (hpx ▸ g₁.solid_mem_iUnion i p hp.le)
    obtain ⟨j, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hm
    exact hsolid j p (mem_closedBall_zero_iff.1 hp) (Or.inl (hbar _ hq))
  have hξA : E₀.chain ∈ chainsWithin
      {q | q ≠ ψ₁ northPole ∧ ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → σ₂ i p ≠ q} 1 := by
    rw [hchain]
    refine sum_mem fun a _ => zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨l, rfl⟩
    have hK : arc a ((stdSimplexHomeomorphUnitInterval l)) ∈ K :=
      Or.inr (mem_iUnion.2 ⟨a, _, rfl⟩)
    refine ⟨(g₁.range_spatial.subset (hKspace _ hK)).2, fun i p hp hpq => hsolid i _ ?_ (hpq ▸ hK)⟩
    rw [norm_tubeScale_snd hc.le]
    nlinarith
  -- Seifert chains off the ends
  obtain ⟨ε, -, hS⟩ := exists_chain_boundary_eq_tubeBoundary hτ₂
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  have hr4 : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  set Q : Set (EuclideanSpace ℝ (Fin 3)) :=
    insert y₀ (range fun a => (y a : EuclideanSpace ℝ (Fin 3)))
  have hrK : ∀ a l, ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → τ₂ i p ≠
      (r a l : EuclideanSpace ℝ (Fin 3)) := fun a l i p hp hpe => by
    have hp0 : p.2 ≠ 0 := fun h0 => (r a l).2 (mem_iUnion.2 ⟨i, p.1, by
      rw [← hpe, ← g₂.tubes.core i p.1, show p = (p.1, 0) from Prod.ext rfl h0]⟩)
    obtain ⟨j, q, hq, hqe⟩ := g₂.exists_solid_eq_of_mem_thinCollar (R := 1)
      (x := ((r a l : EuclideanSpace ℝ (Fin 3)))) ⟨i, p, hp0, hp, hpe⟩
    have hK : ψ₁ (toSphereThree (r a l : EuclideanSpace ℝ (Fin 3))) ∈ K :=
      Or.inr (mem_iUnion.2 ⟨a, l, (g₁.spatial_apply _).symm.trans rfl⟩)
    refine hsolid j (tubeScale c q) ?_ (by
      rw [show σ₁ j (tubeScale c q) = ψ₁ (toSphereThree (r a l : EuclideanSpace ℝ (Fin 3))) from
        hqe]
      exact hK)
    rw [norm_tubeScale_snd hc.le]
    nlinarith
  have hQc : Disjoint Q (Link.thinCollar τ₂ 1) := disjoint_left.2 fun x hx ⟨i, p, _, hp, hpe⟩ => by
    rcases hx with rfl | ⟨a, rfl⟩
    · obtain ⟨cell, -⟩ := hu.1.exists_cellEquiv
      obtain ⟨fs, hfs, -⟩ := mem_iUnion₂.1 (T.homeo.symm (ψ₁ northPole)).2
      let a := cell.symm ⟨fs, hfs⟩
      exact hrK a 0 i p hp (hpe.trans (congrArg Subtype.val (r a).source).symm)
    · exact hrK a 1 i p hp (hpe.trans (congrArg Subtype.val (r a).target).symm)
  have hmem : ∀ i, tubeBoundary g₂.tubes i (fun j => ε j * L.linkingMatrix i j) (1 / 8) ∈
      chainsWithin (Link.thinCollar τ₂ (1 / 4)) 1 := fun i =>
    g₂.tubes.tubeBoundary_mem_thinCollar i _ h8 hr4
  have hSoff : ∀ i, ∃ S ∈ chainsWithin (L.toLink.complement \ Q) 2,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
        tubeBoundary g₂.tubes i (fun j => ε j * L.linkingMatrix i j) (1 / 8) := fun i => by
    obtain ⟨S, hS₁, hS₂⟩ := hS i h8
    exact exists_boundary_eq_off_finite L.toLink.isCompact_image.isClosed.isOpen_compl
      ((finite_range _).insert _) (by rw [finrank_euclideanSpace_fin]; omega)
      (chainsWithin_mono (B := L.toLink.complement \ Q) (fun x hx =>
        ⟨g₂.tubes.thinCollar_subset_complement hx, fun hxQ => disjoint_left.1 hQc hxQ
          (Link.thinCollar_mono (by norm_num) hx)⟩) (hmem i)) hS₁ hS₂
  choose S hSQ hSb using hSoff
  choose cb hcb hb using fun i => g₂.tubes.exists_filling g₂.tubes.tubeSign_ne_zero (hmem i)
    (singularBoundary_tubeBoundary _ _ _ _)
  have hSE : ∀ i, ∃ B ⊆ g₂.spaceDomain {q | Y q ≠ 0}, S i ∈ chainsWithin B 2 ∧
      g₂.spaceChain 1 E₀.chain ∈ chainsOf (IsSweepEdge B (Link.thinCollar τ₂ 1)) := fun i => by
    refine ⟨L.toLink.complement \ Q, fun x hx => ⟨hx.1, fun h0 => ?_⟩, hSQ i, ?_⟩
    · obtain ⟨a, ha⟩ := hY0' _ h0
      refine hx.2 (Or.inr ⟨a, ?_⟩)
      refine ( congrArg Subtype.val (g₁.isOpenEmbedding_spatial.injective (a₂ := ⟨x, hx.1⟩) ?_))
      exact (hy a).trans (ha.trans (g₁.spatial_apply ⟨x, hx.1⟩).symm)
    · have hpush : E₀.chain = pushChain g₂.spatial 1 (∑ a : Σ n, Cell M n,
          cellSign a • SingularSimplex.toChain (Hurewicz.pathSimplex (r a))) := by
        rw [hchain]
        simp only [map_sum, map_zsmul, pushChain_toChain]
        rfl
      rw [hpush, g₂.spaceChain_pushChain, map_sum]
      refine sum_mem fun a _ => ?_
      rw [map_zsmul, pushChain_toChain]
      refine zsmul_mem (toChain_mem_chainsOf ⟨fun h0 => h0.2 (Or.inl ?_),
        fun h1 => h1.2 (Or.inr ⟨a, ?_⟩), fun l ⟨i, p, _, hp, hpe⟩ => hrK a _ i p hp hpe⟩) _
      · change ((Hurewicz.pathSimplex (r a) (stdSimplex.vertex 0)) :
          (EuclideanSpace ℝ (Fin 3))) = y₀
        simp [Hurewicz.pathSimplex]
      · change (y a : (EuclideanSpace ℝ (Fin 3))) =
          Hurewicz.pathSimplex (r a) (stdSimplex.vertex 1)
        simp [Hurewicz.pathSimplex]
  -- the thin regions are points
  have hcurves : (⋃ p : P, (fun _ : ℝ => (p : M)) '' Icc 0 1) = P := by
    ext q
    simp
  have hregions : ∀ B : Set M, IsClosed B →
      Disjoint B (⋃ p : P, (fun _ : ℝ => (p : M)) '' Icc 0 1) →
      ∃ (κ : Type) (_ : Finite κ) (R K : κ → Set M),
        (∀ i, IsPuncturedRegion (R i) (K i) ∧ Disjoint (R i) B) ∧
        Pairwise (fun i j => Disjoint (R i) (R j)) ∧
        (⋃ p : P, (fun _ : ℝ => (p : M)) '' Icc 0 1) ⊆ ⋃ i, K i ∧
        AreHomotopicOn (⋃ i, K i)ᶜ T.stiefelField Y := fun B hB hd => by
    rw [hcurves] at hd ⊢
    obtain ⟨R, hR, hdis⟩ := exists_regions hP hB hd
    exact ⟨P, hP.to_subtype, R, fun p => {(p : M)}, hR, hdis,
      fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, rfl⟩,
      hYh.mono fun q hq h0 => hq (mem_iUnion.2 ⟨⟨q, hbar q h0⟩, rfl⟩)⟩
  have := hP.to_subtype
  -- the invariants
  obtain ⟨f, hf⟩ := exists_coresLinking_hom hτ₂ g₂
  let k₀ : Fin L.numComponents → ℤ := fun i =>
    fieldInvariant (pullVector (ψ₁ ∘ toSphereThree) Y) (S i) (cb i) (g₂.spaceChain 1 E₀.chain) -
      fieldInvariant (FieldDegree.turnedField (pullVector (ψ₁ ∘ toSphereThree) Y)
        (collarRadial τ₂) (turnWeight τ₂)) (S i) (cb i) (-g₂.spaceChain 1 E₀.chain)
  have key : ∀ {E : EulerStructure M} {v : NonsingularVectorField 3 M}
      {l : Fin L.numComponents → ℤ}, T.Corresponds E v →
      L.toLink.HasCharge o τ₂ ψ₁ σ₂ v l →
      ∃ I I₀ d : Fin L.numComponents → ℤ, (∀ j, l j = 2 * I j - d j) ∧
        (∀ j, k₀ j = 2 * I₀ j - d j) ∧
        (QuotientAddGroup.mk I : (Fin L.numComponents → ℤ) ⧸
            L.linkingMatrix.mulVecLin.range.toAddSubgroup) =
          QuotientAddGroup.mk I₀ + f (EulerStructure.quotient E (EulerStructure.mk E₀)) :=
    fun {E v l} hE hl => exists_invariants_of_field g₂ hf hl T hE (E₀ := E₀) (fun a => rfl)
      (s := fun (p : P) _ => (p : M)) (fun _ => contMDiffOn_const) hregions (t := 0)
      (zero_mem _) (add_zero _) hY hYa₂
      (fun h0 => hNP (hY0' _ h0)) (fun q hq => (hY0' q hq).imp fun a ha => ha.symm) hYI hξA
      h8 hr4 hSb hSE hcb hb fun _ => rfl
  obtain ⟨I, I₀, d, hI, hI₀, hf₁⟩ := key hu hk₂
  obtain ⟨I', I₀', d', hI', hI₀', hf₂⟩ := key hu' hk₂'
  refine ⟨fun j => I j - I₀ j - (I' j - I₀' j), fun j => ?_, ?_⟩
  · linarith [hI j, hI₀ j, hI' j, hI₀' j]
  have hfq : f (EulerStructure.quotient e e') =
      QuotientAddGroup.mk fun j => I j - I₀ j - (I' j - I₀' j) := by
    have hadd : EulerStructure.quotient e (EulerStructure.mk E₀) =
        EulerStructure.quotient e e' + EulerStructure.quotient e' (EulerStructure.mk E₀) :=
      (EulerStructure.quotient_add _ _ _).symm
    rw [show (fun j => I j - I₀ j - (I' j - I₀' j)) = (I - I₀) - (I' - I₀') from rfl,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hf₁, hf₂, hadd,
      map_add]
    abel
  by_contra hd
  obtain ⟨cl, hcl⟩ := exists_character_apply_ne_zero (sub_ne_zero.2 hd)
  choose a ha using fun i =>
    QuotientAddGroup.mk_surjective (cl (loopHomologyClass ((exteriorInSpace hk.1).comp (γ i))))
  have hlift : L.IsMeridianLift ψ₁ cl a := fun i γ₁ γ' hm hγ' => by
    let γ₀ : C(Circle, M) := ⟨fun z => ψ (toSphereThree (γ₁ z)),
      hk.1.spatial.continuous.comp γ₁.continuous⟩
    rw [isMeridianLift_of_apply hk.1 hγ ha i γ₁ γ₀ hm fun _ => rfl,
      loopHomologyClass_comp_of_isIsotopicToIdIn hh γ₀ γ' hγ']
  refine hcl ?_
  rw [map_sub, map_sum, hlift.apply_eq_of_coresLinking hτ₂ g₂ hf hfq, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, ← ha]

end Canon.SpatialFramedLink

end
