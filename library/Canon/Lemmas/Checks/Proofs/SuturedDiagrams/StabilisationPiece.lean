/-
The new piece of a stabilisation is a punctured torus.
-/
import Canon.Lemmas.Checks.Proofs.SuturedDiagrams.LevelEuler
import Canon.Lemmas.Checks.Proofs.SuturedDiagrams.Replacement
import Canon.Lemmas.Checks.Proofs.SuturedDiagrams.SideType
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.PuncturedBallEuler
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique

/-!
# The new piece of a stabilisation

A stabilisation changes the surface of a diagram inside a ball that meets it in a disc, and the new
diagram has one more circle of each kind.  Whatever replaces the disc is then a punctured torus.
The rim of the disc lies on both surfaces, and on the new one it is the middle of an annulus, so
the new piece has one boundary circle.  Outside the piece the middle levels of the two heights are
the same, and the new level has an Euler characteristic smaller by two, so that of the piece is
`-1`.

## Main results

* `Checks.SuturedDiagrams.isOfType_of_isDiscReplacement`: the piece is a torus without a disc.
* `Checks.SuturedDiagrams.isStabilisation_iff`: stabilisation with the piece named.
-/

open scoped Manifold ContDiff
open Set Function Topology Surface Sutured Sutured.BalancedDiagram HandleCalculus AlgebraicTopology

noncomputable section

namespace Checks.SuturedDiagrams

/-- **Taking out a closed part.** If a neighbourhood in `G` of its common part with `C` deforms to
that part and has Euler characteristic zero off it, then `G` off `C` has the Euler characteristic
of the union less that of `C`. -/
theorem hasFiniteEuler_sdiff {X : Type} [TopologicalSpace X] {G C W : Set X} (hG : IsClosed G)
    (hC : IsClosed C) (hW : IsOpen W) (h : DeformsTo (G ∩ W) (G ∩ C)) {a b : ℤ}
    (hI : HasFiniteEuler ↥((G ∩ W) \ C) 0) (hF : HasFiniteEuler ↥(G ∪ C) a)
    (hb : HasFiniteEuler C b) : HasFiniteEuler ↥(G \ C) (a - b) := by
  have hsub := h.1
  have hN : DeformsTo (C ∪ G ∩ W) C := by
    have h' := DeformsTo.union hC hG (DeformsTo.refl C) h subset_rfl inter_subset_left
      (fun x hx => hx.2) (fun x hx => hsub ⟨hx.2, hx.1⟩) fun x hx => ⟨hx.1, hx.2.1, hx.1⟩
    rwa [union_eq_left.2 (inter_subset_right (s := G) (t := C))] at h'
  let U : Set ↥(G ∪ C) := Subtype.val ⁻¹' (W ∪ Gᶜ)
  let V : Set ↥(G ∪ C) := Subtype.val ⁻¹' Cᶜ
  have hU : IsOpen U := (hW.union hG.isOpen_compl).preimage continuous_subtype_val
  have hV : IsOpen V := hC.isOpen_compl.preimage continuous_subtype_val
  have eU : U ≃ₜ ↥(C ∪ G ∩ W) :=
    SingularHomology.subspaceHomeomorph _ (union_subset subset_union_right
      (inter_subset_left.trans subset_union_left)) fun x => by
        have := x.2
        have := @hsub (x : X)
        simp only [U, mem_preimage, mem_union, mem_compl_iff, mem_inter_iff] at *
        tauto
  have eV : V ≃ₜ ↥(G \ C) :=
    SingularHomology.subspaceHomeomorph _ (sdiff_subset.trans subset_union_left) fun x => by
        have := x.2
        simp only [V, mem_preimage, mem_union, mem_compl_iff, Set.mem_sdiff] at *
        tauto
  have eI : ↥(U ∩ V) ≃ₜ ↥((G ∩ W) \ C) :=
    SingularHomology.subspaceHomeomorph (T := G ∪ C) _
      (sdiff_subset.trans (inter_subset_left.trans subset_union_left)) fun x => by
        have := x.2
        simp only [U, V, mem_preimage, mem_union, mem_compl_iff, mem_inter_iff, Set.mem_sdiff] at *
        tauto
  have hcov : U ∪ V = univ := eq_univ_of_forall fun x => by
    have := x.2
    have := @hsub (x : X)
    simp only [U, V, mem_preimage, mem_union, mem_compl_iff, mem_inter_iff] at *
    tauto
  have fI := hI.of_homeomorph eI
  have fU := (hN.hasFiniteEuler hb).of_homeomorph eU
  obtain ⟨m, hm, -⟩ := id hF
  obtain ⟨n, hn, -⟩ := id fI
  have fV : HasFiniteEuler V (eulerCharacteristic V) := ⟨_, IsHomologyFinite.left_of_cover (V := U)
    (by rw [hV.interior_eq, hU.interior_eq, union_comm V U, hcov]) (hm.mono (le_max_left m n))
    ((hn.of_homeomorph (Homeomorph.setCongr (inter_comm U V))).mono (le_max_right m n)), rfl⟩
  have heq := (HasFiniteEuler.of_cover hU hV hcov fU fV fI).eq.symm.trans hF.eq
  have hab : eulerCharacteristic V = a - b := by linarith
  exact (hab ▸ fV).of_homeomorph eV.symm

/-- A compact part of a surface without compact components is connected when it is open off a
connected part of it. -/
theorem isPreconnected_of_isOpen_sdiff {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) {K Q : Set S} (hK : IsCompact K)
    (hQ : IsPreconnected Q) (hQK : Q ⊆ K) (ho : IsOpen (K \ Q)) : IsPreconnected K := by
  have key : ∀ t t' : Set S, IsClosed t → IsClosed t' → K ⊆ t ∪ t' → K ∩ (t ∩ t') = ∅ → Q ⊆ t →
      ¬ (K ∩ t').Nonempty := by
    rintro t t' ht ht' hcov hd hQt ⟨x, hx⟩
    have hoff : K ∩ t' = (K \ Q) ∩ tᶜ := Set.ext fun y => by
      refine ⟨fun hy => ?_, fun hy => ⟨hy.1.1, (hcov hy.1.1).resolve_left hy.2⟩⟩
      have hyt : y ∉ t := fun h => eq_empty_iff_forall_notMem.1 hd y ⟨hy.1, h, hy.2⟩
      exact ⟨⟨hy.1, fun h => hyt (hQt h)⟩, hyt⟩
    exact hS x ((hK.inter_right ht').of_isClosed_subset isClosed_connectedComponent
      (IsClopen.connectedComponent_subset
        ⟨hK.isClosed.inter ht', hoff ▸ ho.inter ht.isOpen_compl⟩ hx))
  refine isPreconnected_closed_iff.2 fun t t' ht ht' hcov hne hne' =>
    nonempty_iff_ne_empty.2 fun hd => ?_
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hQ t t' ht ht' (hQK.trans hcov)
    (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hQK)) with h | h
  · exact key t t' ht ht' hcov hd h hne'
  · exact key t' t ht' ht (union_comm t t' ▸ hcov) (inter_comm t t' ▸ hd) h hne

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} {B : Set M}

/-- **The piece of a diagram inside a circle.** A compact part of the surface of a diagram whose
rim is a circle with the surface on both of its sides has one boundary circle, about which lies an
open annulus. -/
theorem exists_isOfType_and_annulus (D : BalancedDiagram γ) {c : Circle → M} (hc : IsEmbedding c)
    (hcB : range c ⊆ B) (hcD : range c ⊆ range D.inclusion) (hK : IsCompact (D.inclusion ⁻¹' B))
    (ho : IsOpen (D.inclusion ⁻¹' (B \ range c)))
    (hin : D.inclusion ⁻¹' range c ⊆ closure (D.inclusion ⁻¹' (B \ range c)))
    (hout : D.inclusion ⁻¹' range c ⊆ closure (D.inclusion ⁻¹' B)ᶜ) :
    (∃ k, IsOfType ↥(range D.inclusion ∩ B) k 1 0) ∧
      ∃ κ : Circle × ℝ → D.Surface, IsOpenEmbedding κ ∧
        range (fun z => D.inclusion (κ (z, 0))) = range c ∧
        ∀ z t, D.inclusion (κ (z, t)) ∈ B \ range c ↔ t < 0 := by
  have : T2Space D.Surface := D.t2Space_surface
  have : Nonempty D.Surface := let ⟨x, _⟩ := hcD (mem_range_self 1); ⟨x⟩
  obtain ⟨C⟩ := D.exists_capping hK
  set K := D.inclusion ⁻¹' B
  set U := D.inclusion ⁻¹' (B \ range c)
  set P := D.inclusion ⁻¹' range c
  have hKs : K ⊆ C.map.source := C.subset_source
  have hUK : U ⊆ K := preimage_mono sdiff_subset
  have hPK : P ⊆ K := preimage_mono hcB
  have hPs : P ⊆ C.map.source := hPK.trans hKs
  have hKU : K \ U = P := by
    ext x
    simp only [K, U, P, Set.mem_sdiff, mem_preimage, not_and_not_right]
    exact ⟨fun h => h.2 h.1, fun h => ⟨hcB h, fun _ => h⟩⟩
  choose c' hc' using fun u => hcD (mem_range_self u)
  have hcc : Continuous c' := D.isEmbedding.isInducing.continuous_iff.2
    (hc.continuous.congr fun u => (hc' u).symm)
  have hPr : P = range c' := by
    ext x
    refine ⟨fun ⟨u, hu⟩ => ⟨u, D.isEmbedding.injective ((hc' u).trans hu)⟩, ?_⟩
    rintro ⟨u, rfl⟩
    exact ⟨u, (hc' u).symm⟩
  set V := C.map '' U
  have hVo : IsOpen V := C.map.isOpen_image_of_subset_source ho (hUK.trans hKs)
  have hcl : closure V = C.map '' K := by
    refine Subset.antisymm (closure_minimal (image_mono hUK)
      (hK.image_of_continuousOn (C.map.continuousOn.mono hKs)).isClosed) ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxP : x ∈ P
    · exact mem_closure_image (C.map.continuousAt (hKs hx)) (hin hxP)
    · exact subset_closure ⟨x, ⟨hx, hxP⟩, rfl⟩
  have hfr : frontier V = C.map '' P := by
    rw [hVo.frontier_eq, hcl, ← (C.map.injOn.mono hKs).image_sdiff_subset hUK, hKU]
  have hcurve : IsSimpleClosedCurve (frontier V) := by
    refine ⟨C.map ∘ c', ((C.map.continuousOn.comp_continuous hcc fun u =>
      hPs (hPr ▸ mem_range_self u)).isClosedEmbedding fun u v huv => ?_).isEmbedding, ?_⟩
    · have := C.map.injOn (hPs (hPr ▸ mem_range_self u)) (hPs (hPr ▸ mem_range_self v)) huv
      exact hc.injective (by rw [← hc', ← hc', this])
    · rw [hfr, hPr, range_comp]
  have hout' : frontier V ⊆ closure (closure V)ᶜ := by
    rw [hfr, hcl]
    rintro _ ⟨x, hx, rfl⟩
    refine closure_mono ?_ (mem_closure_image (C.map.continuousAt (hPs hx))
      (C.map.open_source.inter_closure ⟨hPs hx, hout hx⟩))
    rintro _ ⟨y, ⟨hys, hyK⟩, rfl⟩ ⟨z, hz, hzy⟩
    exact hyK (C.map.injOn (hKs hz) hys hzy ▸ hz)
  have hconn : IsConnected (closure V) := by
    rw [hcl]
    refine ⟨⟨_, c' 1, hPK (hPr ▸ mem_range_self 1), rfl⟩, (isPreconnected_of_isOpen_sdiff
      D.not_isCompact_connectedComponent hK (hPr ▸ isPreconnected_range hcc) hPK ho).image _
      (C.map.continuousOn.mono hKs)⟩
  obtain ⟨g, hg⟩ := C.exists_isOfType
  obtain ⟨k, hk⟩ := exists_isOfType_closure hg hVo hcurve hout' hconn
  refine ⟨⟨k, hk.of_homeomorph ((Homeomorph.setCongr hcl).trans
    ((C.map.homeomorphOfImageSubsetSource hKs rfl).symm.trans
      ((D.isEmbedding.homeomorphImage K).trans (Homeomorph.setCongr
        image_preimage_eq_range_inter))))⟩, ?_⟩
  obtain ⟨a, ha, ha0, haV⟩ := exists_sideCollar
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) hVo hcurve hout'
  have hat : ∀ z, a (z, 0) ∈ C.map.target := fun z => by
    obtain ⟨x, hx, h⟩ : a (z, 0) ∈ C.map '' P := hfr ▸ ha0 ▸ mem_range_self z
    exact h ▸ C.map.map_source (hPs hx)
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℝ))) (C.map.open_target.preimage ha.continuous) (by
      rintro ⟨z, t⟩ ⟨-, rfl⟩
      exact hat z)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  -- the annulus in thinner coordinates
  let φ : ℝ → ℝ := fun t => ε * OpenPartialHomeomorph.univUnitBall t
  have hφe : IsOpenEmbedding φ := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    (OpenPartialHomeomorph.isOpenEmbedding _ OpenPartialHomeomorph.univUnitBall_source)
  have hφv : ∀ t, φ t ∈ v := fun t => hεv (mem_ball_zero_iff.2 (by
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ t)))))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφn : ∀ t, φ t < 0 ↔ t < 0 := fun t => by
    simp only [φ, OpenPartialHomeomorph.univUnitBall_apply, smul_eq_mul]
    rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hε,
      mul_nonneg_iff_of_pos_left (inv_pos.2 (by positivity))]
  have hb : IsOpenEmbedding fun p : Circle × ℝ => a (p.1, φ p.2) :=
    ha.comp (IsOpenEmbedding.id.prodMap hφe)
  have hbt : ∀ p : Circle × ℝ, a (p.1, φ p.2) ∈ C.map.target := fun p =>
    huv ⟨hu (mem_univ _), hφv _⟩
  refine ⟨fun p => C.map.symm (a (p.1, φ p.2)), .of_continuous_injective_isOpenMap
    (C.map.continuousOn_symm.comp_continuous hb.continuous hbt)
    (fun p q hpq => hb.injective (C.map.symm.injOn (hbt p) (hbt q) hpq)) fun W hW => ?_, ?_,
    fun z t => ?_⟩
  · rw [← image_image C.map.symm]
    exact C.map.symm.isOpen_image_of_subset_source (hb.isOpenMap W hW)
      (image_subset_iff.2 fun p _ => hbt p)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy, h⟩ : a (z, 0) ∈ C.map '' P := hfr ▸ ha0 ▸ mem_range_self z
      simp only [hφ0, ← h, C.map.left_inv (hPs hy)]
      exact hy
    · rintro ⟨u, rfl⟩
      obtain ⟨z, hz⟩ : C.map (c' u) ∈ range fun z => a (z, 0) :=
        ha0 ▸ hfr ▸ ⟨c' u, hPr ▸ mem_range_self u, rfl⟩
      refine ⟨z, ?_⟩
      simp only [hφ0] at hz ⊢
      rw [hz, C.map.left_inv (hPs (hPr ▸ mem_range_self u)), hc']
  · rw [← hφn t, ← haV z]
    refine ⟨fun h => ⟨_, h, C.map.right_inv (hbt (z, t))⟩, fun ⟨x, hx, h⟩ => ?_⟩
    simp only [← h, C.map.left_inv (hKs (hUK hx))]
    exact hx

/-- The middle level without an inner part that is open in the surface is closed. -/
theorem isClosed_level_sdiff (D : BalancedDiagram γ) {A : Set M} (hA : A ⊆ (𝓡∂ 3).interior M)
    (ho : IsOpen (D.inclusion ⁻¹' A)) : IsClosed ({q | D.height q = 0} \ A) := by
  obtain ⟨W, hW, hWA⟩ := D.isEmbedding.isInducing.isOpen_iff.1 ho
  have heq : {q | D.height q = 0} \ A = {q | D.height q = 0} \ ((𝓡∂ 3).interior M ∩ W) := by
    ext q
    refine and_congr_right fun hq => not_congr ?_
    by_cases hi : q ∈ (𝓡∂ 3).interior M
    · obtain ⟨s, rfl⟩ := D.range_inclusion.superset ⟨hi, hq⟩
      exact (Set.ext_iff.1 hWA s).symm.trans (and_iff_right hi).symm
    · exact iff_of_false (fun h => hi (hA h)) fun h => hi h.1
  rw [heq]
  exact (isClosed_eq D.isGradientLike.2.1.continuous continuous_const).sdiff
    (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).inter hW)

/-- The middle levels of two diagrams agree where their surfaces do. -/
theorem height_eq_zero_of_range {q : M} (h : q ∈ range D.inclusion → q ∈ range D'.inclusion)
    (hq : D.height q = 0) : D'.height q = 0 := by
  by_cases hi : q ∈ (𝓡∂ 3).interior M
  · exact (D'.range_inclusion.subset (h (D.range_inclusion.superset ⟨hi, hq⟩))).2
  · obtain ⟨i, z, rfl⟩ := D.exists_eq_suture_of_height_eq_zero
      (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).2 hi) hq
    exact D'.isGradientLike.2.2.2.2.2.2.1.2.2.2 i z

/-- **The new piece of a stabilisation is a punctured torus.** If a disc of the surface of a diagram
in an interior ball is replaced so that a diagram with one more circle of each kind arises, then
the new piece is a torus without an open disc. -/
theorem isOfType_of_isDiscReplacement (hn : D'.size = D.size + 1) (hB : IsInteriorBall B)
    (h : IsDiscReplacement (range D.inclusion) (range D'.inclusion) B) :
    IsOfType ↥(range D'.inclusion ∩ B) 1 1 0 := by
  obtain ⟨c, hc, hcB, hcD, hcD', ho, ho', hin, hout⟩ := exists_rim D.isEmbedding D'.isEmbedding h
  have hBi : B ⊆ (𝓡∂ 3).interior M := by
    obtain ⟨Φ, c', r, -, hsub, rfl⟩ := hB.exists_flat
    rintro _ ⟨u, hu, rfl⟩
    exact Manifold.isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub hu))
  have hlev : ∀ E : BalancedDiagram γ, range E.inclusion ∩ B = {q | E.height q = 0} ∩ B :=
    fun E => by
      rw [E.range_inclusion]
      exact Set.ext fun q => ⟨fun hq => ⟨hq.1.2, hq.2⟩, fun hq => ⟨⟨hBi hq.2, hq.1⟩, hq.2⟩⟩
  have hpc : ∀ E : BalancedDiagram γ, IsClosed (range E.inclusion ∩ B) := fun E => by
    rw [hlev]
    exact (isClosed_eq E.isGradientLike.2.1.continuous continuous_const).inter hB.isClosed
  obtain ⟨⟨k, hk⟩, κ, hκ, hκ0, hκB⟩ := exists_isOfType_and_annulus D' hc hcB hcD'
    (D'.isEmbedding.isCompact_iff.2 (by
      rw [image_preimage_eq_range_inter]
      exact (hpc D').isCompact)) ho' hin hout
  set R := range c
  set G := {q | D.height q = 0} \ (B \ R)
  have hG : G = {q | D'.height q = 0} \ (B \ R) := by
    ext q
    by_cases hq : q ∈ R
    · exact iff_of_true ⟨(D.range_inclusion.subset (hcD hq)).2, fun h => h.2 hq⟩
        ⟨(D'.range_inclusion.subset (hcD' hq)).2, fun h => h.2 hq⟩
    · refine and_congr_left fun hqB => ?_
      have hqi : q ∉ interior B := fun hi => hqB ⟨interior_subset hi, hq⟩
      exact ⟨height_eq_zero_of_range fun hqD => (h.2.superset ⟨hqD, hqi⟩).1,
        height_eq_zero_of_range fun hqD => (h.2.subset ⟨hqD, hqi⟩).1⟩
  -- the common rest of the two levels has a collar at the rim
  let θ : Circle × Ici (0 : ℝ) → M := fun p => D'.inclusion (κ (p.1, p.2))
  have hθ : IsEmbedding θ :=
    D'.isEmbedding.comp (hκ.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  obtain ⟨W₀, hW₀, hWκ⟩ := D'.isEmbedding.isInducing.isOpen_iff.1 hκ.isOpen_range
  have hr : range θ = G ∩ ((𝓡∂ 3).interior M ∩ W₀) := by
    rw [hG]
    ext q
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      have := D'.range_inclusion.subset (mem_range_self (κ (z, t)))
      exact ⟨⟨this.2, fun hm => ((hκB z t).1 hm).not_ge t.2⟩, this.1,
        hWκ.superset (mem_range_self (z, (t : ℝ)))⟩
    · rintro ⟨hq, hi, hqW⟩
      obtain ⟨s, rfl⟩ := D'.range_inclusion.superset ⟨hi, hq.1⟩
      obtain ⟨⟨z, t⟩, rfl⟩ := hWκ.subset hqW
      exact ⟨(z, ⟨t, not_lt.1 fun ht => hq.2 ((hκB z t).2 ht)⟩), rfl⟩
  obtain ⟨W, hW, hWr, hdef⟩ := exists_deformsTo_of_collar (convex_Ici (0 : ℝ))
    (mem_Ici.2 le_rfl) hθ (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).inter hW₀) hr isOpen_univ
    (DeformsTo.refl univ)
  rw [univ_prod_univ, image_univ] at hWr
  rw [image_univ, show range (fun y => θ (y, ⟨0, mem_Ici.2 le_rfl⟩)) = R from hκ0] at hdef
  have hI : HasFiniteEuler ↥((G ∩ W) \ R) 0 := by
    let θ' : Circle × Ioi (0 : ℝ) → M := fun p => D'.inclusion (κ (p.1, p.2))
    have hθ' : IsEmbedding θ' :=
      D'.isEmbedding.comp (hκ.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
    have hr' : range θ' = (G ∩ W) \ R := by
      rw [hWr]
      ext q
      constructor
      · rintro ⟨⟨z, t⟩, rfl⟩
        refine ⟨⟨(z, ⟨t, mem_Ici.2 (mem_Ioi.1 t.2).le⟩), rfl⟩, fun hm => ?_⟩
        obtain ⟨w, hw⟩ := hκ0.superset hm
        exact t.2.ne (congrArg Prod.snd (hκ.injective (D'.isEmbedding.injective hw)))
      · rintro ⟨⟨⟨z, t⟩, rfl⟩, hq⟩
        refine ⟨(z, ⟨t, mem_Ioi.2 (lt_of_le_of_ne (mem_Ici.1 t.2) fun h0 =>
          hq (hκ0.subset ⟨z, ?_⟩))⟩), rfl⟩
        simp only [θ, ← h0]
    obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
      (isHomologyFinite_of_convex (convex_Ioi (0 : ℝ)))
    exact HasFiniteEuler.of_homeomorph ⟨_, h1, h2⟩
      ((Homeomorph.setCongr hr').symm.trans hθ'.toHomeomorph.symm)
  -- the rest has the number of either level less that of its piece
  have hrest : ∀ E : BalancedDiagram γ, G = {q | E.height q = 0} \ (B \ R) →
      R ⊆ range E.inclusion → ∀ {a b : ℤ}, HasFiniteEuler {q | E.height q = 0} a →
      HasFiniteEuler ↥(range E.inclusion ∩ B) b → HasFiniteEuler ↥(G \ R) (a - b) := by
    intro E hE hRE a b fa fb
    have hRB : ∀ q ∈ R, E.height q = 0 ∧ q ∈ B := fun q hq =>
      ⟨(E.range_inclusion.subset (hRE hq)).2, hcB hq⟩
    have hcap : G ∩ (range E.inclusion ∩ B) = R := by
      rw [hlev, hE]
      ext q
      have := hRB q
      simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      tauto
    have hcup : G ∪ (range E.inclusion ∩ B) = {q | E.height q = 0} := by
      rw [hlev, hE]
      ext q
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      tauto
    have hoff : ∀ A ⊆ G, A \ (range E.inclusion ∩ B) = A \ R := fun A hA =>
      Set.ext fun q => and_congr_right fun hq => not_congr
        ⟨fun h => hcap.subset ⟨hA hq, h⟩, fun h => (hcap.superset h).2⟩
    have := hasFiniteEuler_sdiff (isClosed_level_sdiff D (sdiff_subset.trans hBi) ho) (hpc E) hW
      (hcap.symm ▸ hdef) (hoff _ inter_subset_left ▸ hI) (hcup.symm ▸ fa) fb
    rwa [hoff _ subset_rfl] at this
  obtain ⟨θ₀⟩ := h.1
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have h1 := hrest D rfl hcD (hasFiniteEuler_level D)
    ((hasFiniteEuler_of_contractibleSpace _).of_homeomorph θ₀)
  obtain ⟨⟨N, hN⟩, hχ⟩ := hk.eulerCharacteristic_eq_of_compact
  have h2 := h1.eq.symm.trans (hrest D' hG hcD' (hasFiniteEuler_level D') ⟨N, hN, hχ⟩).eq
  rw [hn] at h2
  push_cast at h2
  obtain rfl : k = 1 := by omega
  exact hk

/-- **Stabilisation, with the piece named.** A stabilisation replaces the disc in a ball by a
punctured torus that holds the two new circles. -/
theorem isStabilisation_iff :
    IsStabilisation D D' ↔ ∃ (h : D'.size = D.size + 1) (B : Set M), IsInteriorBall B ∧
      IsDiscReplacement (range D.inclusion) (range D'.inclusion) B ∧
      IsOfType ↥(range D'.inclusion ∩ B) 1 1 0 ∧
      ∃ a e : Fin (D.size + 1) ≃ Fin (D.size + 1),
        (∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧ Disjoint (range (D.upperInM i)) B ∧
          range (D'.lowerInM (Fin.cast h.symm (a i.castSucc))) = range (D.lowerInM i) ∧
          range (D'.upperInM (Fin.cast h.symm (e i.castSucc))) = range (D.upperInM i)) ∧
        MeetOnceInside B (range (D'.lowerInM (Fin.cast h.symm (a (Fin.last _)))))
          (range (D'.upperInM (Fin.cast h.symm (e (Fin.last _))))) :=
  ⟨fun ⟨h, B, hB, hd, r⟩ => ⟨h, B, hB, hd, isOfType_of_isDiscReplacement h hB hd, r⟩,
    fun ⟨h, B, hB, hd, _, r⟩ => ⟨h, B, hB, hd, r⟩⟩

end Checks.SuturedDiagrams

end
