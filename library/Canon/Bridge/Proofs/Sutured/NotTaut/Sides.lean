/-
The two sides of the sutures when their loops that are null homotopic in `M` are so in the side.
-/
import Canon.Bridge.Proofs.Surface.Piece
import Canon.Bridge.Proofs.Sutured.NotTaut.SideDiscs
import Canon.Lemmas.Surface.CurveSystem
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion

/-!
# The sides of a sutured manifold without compressing loops

If every loop of `R₊` and of `R₋` that is null homotopic in `M` is null homotopic in its side then
`R` is loop incompressible.  If moreover every component of the boundary meets an annulus, the
disc components of `R₊` and of `R₋` are paired through their annuli: a boundary component of `M`
is a sphere exactly if it is a disc, its annulus and another disc.  With `d` of these,
`χ(R±) = -c± + d`.

## Main results

* `Sutured.SuturedManifold.isLoopIncompressible_surfaceR`: loop incompressibility.
* `Sutured.SuturedManifold.not_nonempty_homeomorph_sphere_surfaceR`: no component is a sphere.
* `Sutured.SuturedManifold.exists_sphere_annuli`: the pairing and the count.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

/-- A preconnected set in the union of two disjoint closed sets that meets one of them lies in
it. -/
theorem subset_of_isPreconnected_of_isClosed {X : Type*} [TopologicalSpace X] {T P P' : Set X}
    (hPc : IsClosed P) (hP'c : IsClosed P') (hd : Disjoint P P') (hT : IsPreconnected T)
    (hsub : T ⊆ P ∪ P') (hne : (T ∩ P).Nonempty) : T ⊆ P := fun y hy => by
  refine (hsub hy).resolve_right fun hyP' => ?_
  obtain ⟨w, -, hwP, hwP'⟩ :=
    isPreconnected_closed_iff.1 hT P P' hPc hP'c hsub hne ⟨y, hy, hyP'⟩
  exact disjoint_left.1 hd hwP hwP'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The rim of a disc in `M` bounds a disc in the side that has it, if loops of the side null
homotopic in `M` are so in the side. -/
theorem IsSide.boundsDisk_rim {σ : ℝ} {P : Set M} (hP : γ.IsSide σ P)
    (hnull : ∀ f : C(Circle, P),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(P, M)).comp f).Nullhomotopic → f.Nullhomotopic)
    {d : closedBall (0 : ℂ) 1 → M} (hd : IsEmbedding d)
    (hrim : ∀ z : Circle, d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ ∈ P) :
    ∃ f : closedBall (0 : ℂ) 1 → P, IsEmbedding f ∧
      Subtype.val ∘ f '' {z | ‖(z : ℂ)‖ = 1} = d '' {z | ‖(z : ℂ)‖ = 1} := by
  let r : Circle → closedBall (0 : ℂ) 1 := fun z =>
    ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  let l : C(Circle, P) := ⟨fun z => ⟨d (r z), hrim z⟩, (hd.continuous.comp hr).subtype_mk _⟩
  have hl : IsPreconnected (range fun z => (l z : M)) := isPreconnected_range (hd.continuous.comp hr)
  have hmem : ∀ z, (l z : M) ∈ connectedComponentIn P (l 1 : M) := fun z =>
    hl.subset_connectedComponentIn (mem_range_self 1) (range_subset_iff.2 fun w => (l w).2)
      (mem_range_self z)
  let l' : C(Circle, connectedComponentIn P (l 1 : M)) :=
    ⟨fun z => ⟨l z, hmem z⟩, (continuous_subtype_val.comp l.continuous).subtype_mk _⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let rim : C(Circle, closedBall (0 : ℂ) 1) := ⟨r, hr⟩
  let d' : C(closedBall (0 : ℂ) 1, M) := ⟨d, hd.continuous⟩
  have hdr := ((id_nullhomotopic (X := closedBall (0 : ℂ) 1)).comp_left rim).comp_right d'
  have hnull' : l'.Nullhomotopic := nullhomotopic_connectedComponentIn (hnull l hdr)
  obtain ⟨f, hf, hfrim⟩ := Manifold3.boundsDisk_range_of_nullhomotopic
    (hP.isBorderedPart (l 1).2).isTopologicalManifoldWithBoundary
    (fun u v h => by
      have h' : r u = r v := hd.injective (congrArg Subtype.val h : d (r u) = d (r v))
      exact Subtype.ext (congrArg Subtype.val h' :)) hnull'
  refine ⟨inclusion (connectedComponentIn_subset _ _) ∘ f,
    (IsEmbedding.inclusion _).comp hf, ?_⟩
  rw [show Subtype.val ∘ inclusion (connectedComponentIn_subset _ _) ∘ f = Subtype.val ∘ f from rfl,
    image_comp, hfrim, ← range_comp]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨r z, Circle.norm_coe z, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, congrArg d (Subtype.ext rfl)⟩

/-- **`R` is loop incompressible** if its loops null homotopic in `M` are so in their side. -/
theorem isLoopIncompressible_surfaceR
    (hplus : ∀ f : C(Circle, γ.rPlus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic)
    (hminus : ∀ f : C(Circle, γ.rMinus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic) :
    Manifold3.IsLoopIncompressible γ.surfaceR := by
  intro d hd hpre
  set T := range fun z : Circle => d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hrim : Continuous fun z : Circle =>
      (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ : closedBall (0 : ℂ) 1) :=
    continuous_subtype_val.subtype_mk _
  have hT : IsPreconnected T := isPreconnected_range (hd.continuous.comp hrim)
  have hTR : T ⊆ γ.rPlus ∪ γ.rMinus := range_subset_iff.2 fun z => hpre.superset (Circle.norm_coe z)
  have key : ∃ σ P, γ.IsSide σ P ∧ P ⊆ γ.surfaceR ∧ T ⊆ P ∧ ∀ f : C(Circle, P),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(P, M)).comp f).Nullhomotopic →
        f.Nullhomotopic := by
    rcases hTR (mem_range_self 1) with h | h
    · exact ⟨1, _, γ.isSide_rPlus, subset_union_left, subset_of_isPreconnected_of_isClosed
        γ.isClosed_rPlus γ.isClosed_rMinus γ.disjoint_rPlus_rMinus hT hTR
        ⟨_, mem_range_self 1, h⟩, hplus⟩
    · exact ⟨-1, _, γ.isSide_rMinus, subset_union_right, subset_of_isPreconnected_of_isClosed
        γ.isClosed_rMinus γ.isClosed_rPlus γ.disjoint_rPlus_rMinus.symm hT
        (hTR.trans (union_comm _ _).subset) ⟨_, mem_range_self 1, h⟩, hminus⟩
  obtain ⟨σ, P, hP, hPR, hTP, hnull⟩ := key
  obtain ⟨f, hf, hfrim⟩ := hP.boundsDisk_rim hnull hd fun z => hTP (mem_range_self z)
  refine ⟨inclusion hPR ∘ f, (IsEmbedding.inclusion _).comp hf, Subtype.val_injective.image_injective ?_⟩
  rw [← image_comp, show Subtype.val ∘ inclusion hPR ∘ f = Subtype.val ∘ f from rfl, hfrim,
    image_preimage_eq_of_subset]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨d z, hpre.superset hz⟩, rfl⟩

/-- **No component of `R` is a sphere** if every boundary component meets an annulus. -/
theorem not_nonempty_homeomorph_sphere_surfaceR
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {x : M} (hx : x ∈ γ.surfaceR) :
    ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  have key : ∃ g n, 1 ≤ n ∧ Surface.IsOfType ↥(connectedComponentIn γ.surfaceR x) g n 0 := by
    have hxc := mem_connectedComponentIn hx
    have hsub := connectedComponentIn_subset γ.surfaceR x
    rcases hx with h | h
    · rw [show connectedComponentIn γ.surfaceR x = connectedComponentIn γ.rPlus x from
        subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxc
          (subset_of_isPreconnected_of_isClosed γ.isClosed_rPlus γ.isClosed_rMinus
            γ.disjoint_rPlus_rMinus isPreconnected_connectedComponentIn hsub ⟨x, hxc, h⟩))
          (connectedComponentIn_mono x subset_union_left)]
      exact γ.isSide_rPlus.exists_isOfType_component hb h
    · rw [show connectedComponentIn γ.surfaceR x = connectedComponentIn γ.rMinus x from
        subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxc
          (subset_of_isPreconnected_of_isClosed γ.isClosed_rMinus γ.isClosed_rPlus
            γ.disjoint_rPlus_rMinus.symm isPreconnected_connectedComponentIn
            (hsub.trans (union_comm _ _).subset) ⟨x, hxc, h⟩))
          (connectedComponentIn_mono x subset_union_right)]
      exact γ.isSide_rMinus.exists_isOfType_component hb h
  obtain ⟨g, n, hn, ht⟩ := key
  refine Nat.one_le_iff_ne_zero.1 hn (ht.forall_isPlanarAt_iff.1 fun y => ?_)
  exact (Surface.isPlanarAt_homeomorph_iff
    (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))).1
    (Surface.isPlanarAt_standard 0 _)

/-- A disc, its annulus and a disc on the other side make a boundary component, which meets no
other collar and is a sphere. -/
theorem component_eq_of_discs {i : Fin γ.numAnnuli}
    (hp : Nonempty (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1))
    (hm : Nonempty (connectedComponentIn γ.rMinus (γ.collar i (1, -1)) ≃ₜ closedBall (0 : ℂ) 1)) :
    connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) =
        connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ∪
          γ.collar i '' (univ ×ˢ Icc (-1 : ℝ) 1) ∪
          connectedComponentIn γ.rMinus (γ.collar i (1, -1)) ∧
      (∀ j p, γ.collar j p ∈ connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) →
        j = i) ∧
      Nonempty (connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set B := (𝓡∂ 3).boundary M
  set Kp := connectedComponentIn γ.rPlus (γ.collar i (1, 1))
  set Km := connectedComponentIn γ.rMinus (γ.collar i (1, -1))
  set A := γ.collar i '' (univ ×ˢ Icc (-1 : ℝ) 1)
  set U := Kp ∪ A ∪ Km
  have hP := γ.isSide_rPlus
  have hM := γ.isSide_rMinus
  have hQp : γ.IsBorderedPart 1 (-1) {i} (Kp ∪ A) := by
    have h := hP.isBorderedPart_union_band hp (a := -1) (by norm_num)
    rwa [hP.image_Icc_eq] at h
  have hQm : γ.IsBorderedPart (-1) (-1) {i} (Km ∪ A) := by
    have h := hM.isBorderedPart_union_band hm (a := -1) (by norm_num)
    rwa [hM.image_Icc_eq] at h
  have hKm := hM.isBorderedPart (hM.mem_edge i 1)
  have him : i ∈ {j | γ.collar j (1, -1) ∈ Km} := mem_connectedComponentIn (hM.mem_edge i 1)
  have hUp : Kp ∪ A ⊆ U := subset_union_left
  have hUm : Km ∪ A ⊆ U :=
    union_subset subset_union_right (subset_union_right.trans subset_union_left)
  have hUB : U ⊆ B := union_subset hQp.subset_boundary hKm.subset_boundary
  have hc0 : γ.collar i (1, 0) ∈ U :=
    hUp (.inr ⟨(1, 0), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩)
  have hUc : IsPreconnected U := IsPreconnected.union (γ.collar i (1, -1))
    (.inr ⟨(1, -1), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩)
    (mem_connectedComponentIn (hM.mem_edge i 1)) hQp.isConnected.isPreconnected
    isPreconnected_connectedComponentIn
  -- the union is clopen in the boundary
  have hcollar : ∀ p, γ.collar i p ∈ U := fun p => by
    rcases le_total (-1) p.2 with h | h
    · exact hUp ((hQp.mem_iff i rfl p).2 (by rwa [one_mul]))
    · exact .inr ((hKm.mem_iff i him p).2 (by linarith))
  have hUn : ∀ y ∈ U, U ∈ 𝓝[B] y := fun y hy => by
    have hor : (∃ p, γ.collar i p = y) ∨ U ∈ 𝓝[B] y := by
      rcases hy with hy | hy
      · exact (hQp.mem_nhds_or y hy).symm.imp (fun ⟨j, hj, z, hz⟩ => ⟨(z, _), hj ▸ hz.symm⟩)
          fun h => Filter.mem_of_superset h hUp
      · exact (hQm.mem_nhds_or y (.inl hy)).symm.imp (fun ⟨j, hj, z, hz⟩ => ⟨(z, _), hj ▸ hz.symm⟩)
          fun h => Filter.mem_of_superset h hUm
    refine hor.elim (fun ⟨p, hpy⟩ => ?_) id
    subst hpy
    let κ : Circle × ℝ → B := fun q => ⟨γ.collar i q, γ.collar_subset i (mem_range_self q)⟩
    have hκ : IsOpenEmbedding κ := γ.isOpenEmbedding_collar i
    refine Filter.mem_of_superset (mem_nhds_subtype_iff_nhdsWithin.1
      (hκ.isOpen_range.mem_nhds (mem_range_self p))) ?_
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact hcollar q
  have hc0B : γ.collar i (1, 0) ∈ B := hUB hc0
  have heq : connectedComponentIn B (γ.collar i (1, 0)) = U := by
    refine subset_antisymm ?_ (hUc.subset_connectedComponentIn hc0 hUB)
    have hclopen : IsClopen (Subtype.val ⁻¹' U : Set B) :=
      ⟨(hQp.isCompact.union hKm.isCompact).isClosed.preimage continuous_subtype_val,
        isOpen_iff_mem_nhds.2 fun y hy => preimage_coe_mem_nhds_subtype.2 (hUn y hy)⟩
    rw [connectedComponentIn_eq_image hc0B, image_subset_iff]
    exact hclopen.connectedComponent_subset hc0
  refine ⟨heq, fun j p hj => ?_, ?_⟩
  · rw [heq] at hj
    by_contra hji
    rcases hj with (hj | ⟨q, -, hq⟩) | hj
    · have h1 : 1 ≤ (1 : ℝ) * p.2 := (hP.mem_iff j p).1 (connectedComponentIn_subset _ _ hj)
      refine hji (hP.eq_of_mem_disc hp ?_)
      rw [connectedComponentIn_eq hj, ← connectedComponentIn_eq (hP.collar_mem_component h1)]
      exact mem_connectedComponentIn (hP.mem_edge j 1)
    · exact disjoint_left.1 (γ.collar_disjoint hji) (mem_range_self p) ⟨q, hq⟩
    · have h1 : 1 ≤ (-1 : ℝ) * p.2 := (hM.mem_iff j p).1 (connectedComponentIn_subset _ _ hj)
      refine hji (hM.eq_of_mem_disc hm ?_)
      rw [connectedComponentIn_eq hj, ← connectedComponentIn_eq (hM.collar_mem_component h1)]
      exact mem_connectedComponentIn (hM.mem_edge j 1)
  -- two discs with one rim
  obtain ⟨f, hf, hfr, hfrim⟩ := hP.exists_disc_union_band hp (a := -1) (by norm_num)
  rw [hP.image_Icc_eq] at hfr
  have hnullm : (hKm.circle him).Nullhomotopic := by
    obtain ⟨e⟩ := hm
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : ContractibleSpace Km := e.contractibleSpace
    have h := (id_nullhomotopic (X := Km)).comp_left (hKm.circle him)
    rwa [ContinuousMap.id_comp] at h
  obtain ⟨g, hg, hgr, hgrim⟩ := hKm.exists_disc him hnullm
  let c := Complex.closedBallHomeomorphEuclidean.symm
  have hc : ∀ v : closedBall (0 : ℂ) 1 → M,
      (v ∘ c) '' {p | ‖p.1‖ = 1} = v '' {z | ‖(z : ℂ)‖ = 1} := fun v => by
    rw [image_comp, show c '' {p | ‖p.1‖ = 1} = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} from ?_]
    rw [← Homeomorph.preimage_symm]
    ext z
    simp [c, Complex.norm_closedBallHomeomorphEuclidean]
  have hrange : ∀ v : closedBall (0 : ℂ) 1 → M, range (v ∘ c) = range v := fun v =>
    c.surjective.range_comp v
  have h1 : (-1 : ℝ) * 1 = -1 := mul_one _
  obtain ⟨e⟩ := Canon.nonempty_homeomorph_sphere_of_discs (hf.comp c.isEmbedding)
    (hg.comp c.isEmbedding) (by rw [hc, hc, hfrim, hgrim, one_mul, h1]) (by
      rw [hrange, hrange, hc, hfr, hgr, hfrim]
      rintro y ⟨hy | ⟨q, hq, rfl⟩, hym⟩
      · exact absurd (connectedComponentIn_subset _ _ hym)
          (disjoint_left.1 γ.disjoint_rPlus_rMinus (connectedComponentIn_subset _ _ hy))
      · have h := (γ.mem_rMinus_iff i q).1 (connectedComponentIn_subset _ _ hym)
        refine ⟨q.1, ?_⟩
        show γ.collar i (q.1, 1 * -1) = _
        rw [one_mul, show (-1 : ℝ) = q.2 from le_antisymm hq.2.1 h])
  exact ⟨(Homeomorph.setCongr (by rw [hrange, hrange, hfr, hgr, heq])).trans e⟩

/-- **The spheres of the boundary.**  The disc components of `R₊` and `R₋` are paired through
their annuli to the spheres among the boundary components, and these make up the difference
between the complexity and the Euler characteristic of the sides. -/
theorem exists_sphere_annuli
    (hplus : ∀ f : C(Circle, γ.rPlus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic)
    (hminus : ∀ f : C(Circle, γ.rMinus),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp f).Nullhomotopic →
        f.Nullhomotopic)
    (hγ : γ.IsBalanced) :
    ∃ (cp cm : ℕ) (J : Finset (Fin γ.numAnnuli)),
      Surface.HasChiMinus γ.rPlus cp ∧ Surface.HasChiMinus γ.rMinus cm ∧
      Surface.HasChiMinus γ.surfaceR (cp + cm) ∧
      Canon.HasEulerChar γ.rPlus (-(cp : ℤ) + J.card) ∧
      Canon.HasEulerChar γ.rMinus (-(cm : ℤ) + J.card) ∧
      (∀ i, i ∈ J ↔
        Nonempty (connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∀ i ∈ J,
        Nonempty (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1) ∧
        Nonempty (connectedComponentIn γ.rMinus (γ.collar i (1, -1)) ≃ₜ closedBall (0 : ℂ) 1) ∧
        connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) =
          connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ∪
            γ.collar i '' (univ ×ˢ Icc (-1 : ℝ) 1) ∪
            connectedComponentIn γ.rMinus (γ.collar i (1, -1)) ∧
        ∀ j p, γ.collar j p ∈ connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) →
          j = i := by
  classical
  have hP := γ.isSide_rPlus
  have hM := γ.isSide_rMinus
  let Dp := fun i =>
    Nonempty (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1)
  let Dm := fun i =>
    Nonempty (connectedComponentIn γ.rMinus (γ.collar i (1, -1)) ≃ₜ closedBall (0 : ℂ) 1)
  -- a null homotopic suture gives two discs
  have hdp : ∀ i, (γ.levelLoop i 1).Nullhomotopic → Dp i := fun i h =>
    hP.nonempty_homeomorph_closedBall_of_nullhomotopic (hplus (hP.edgeLoop i) h)
  have hdm : ∀ i, (γ.levelLoop i (-1)).Nullhomotopic → Dm i := fun i h =>
    hM.nonempty_homeomorph_closedBall_of_nullhomotopic (hminus (hM.edgeLoop i) h)
  have hiff : ∀ i, Dp i ↔ Dm i := fun i =>
    ⟨fun h => hdm i (hP.levelLoop_nullhomotopic_of_disc h _),
      fun h => hdp i (hM.levelLoop_nullhomotopic_of_disc h _)⟩
  let J : Finset (Fin γ.numAnnuli) := Finset.univ.filter Dp
  have hJ : ∀ i, i ∈ J ↔ Dp i := fun i => by simp [J]
  obtain ⟨cp, hcp, hχp⟩ := hP.exists_hasChiMinus hγ.2.2 hJ
  obtain ⟨cm, hcm, hχm⟩ := hM.exists_hasChiMinus hγ.2.2 fun i => (hJ i).trans (hiff i)
  refine ⟨cp, cm, J, hcp, hcm, ?_, hχp, hχm, fun i => ?_, fun i hi => ?_⟩
  · -- the two sides make up `R`
    obtain ⟨k, C, g, n, hCo, hCd, hCu, hCt, rfl⟩ := hcp
    obtain ⟨k', C', g', n', hCo', hCd', hCu', hCt', rfl⟩ := hcm
    let ip : γ.rPlus → γ.surfaceR := inclusion subset_union_left
    let im : γ.rMinus → γ.surfaceR := inclusion subset_union_right
    have hop : ∀ {P P' : Set M} (hsub : P ⊆ γ.surfaceR), γ.surfaceR ⊆ P ∪ P' → IsClosed P' →
        Disjoint P P' → IsOpenEmbedding (inclusion hsub) := fun {P P'} hsub hcov hP'c hdd => by
      refine ⟨IsEmbedding.inclusion hsub, ?_⟩
      rw [show range (inclusion hsub) = Subtype.val ⁻¹' P'ᶜ by
        ext ⟨y, hy⟩
        rw [range_inclusion]
        exact ⟨fun h => disjoint_left.1 hdd h, fun h => (hcov hy).resolve_right h⟩]
      exact hP'c.isOpen_compl.preimage continuous_subtype_val
    have hip : IsOpenEmbedding ip :=
      hop _ subset_rfl γ.isClosed_rMinus γ.disjoint_rPlus_rMinus
    have him : IsOpenEmbedding im :=
      hop _ (union_comm _ _).subset γ.isClosed_rPlus γ.disjoint_rPlus_rMinus.symm
    have hne : ∀ a b, ip a ≠ im b := fun a b h =>
      disjoint_left.1 γ.disjoint_rPlus_rMinus a.2 (by
        rw [show (a : M) = b from congrArg Subtype.val h]; exact b.2)
    have := Surface.hasChiMinus_of_fintype (S := γ.surfaceR)
      (Sum.elim (fun j => ip '' C j) fun j => im '' C' j) (Sum.elim g g') (Sum.elim n n')
      (by
        rintro (j | j)
        exacts [hip.isOpenMap _ (hCo j), him.isOpenMap _ (hCo' j)])
      (by
        rintro (j | j) (j' | j') hjj
        · exact (disjoint_image_iff hip.injective).2 (hCd fun h => hjj (congrArg Sum.inl h))
        · exact disjoint_left.2 fun y ⟨a, _, ha⟩ ⟨b, _, hb⟩ => hne a b (ha.trans hb.symm)
        · exact disjoint_left.2 fun y ⟨b, _, hb⟩ ⟨a, _, ha⟩ => hne a b (ha.trans hb.symm)
        · exact (disjoint_image_iff him.injective).2 (hCd' fun h => hjj (congrArg Sum.inr h)))
      (eq_univ_of_forall fun ⟨y, hy⟩ => mem_iUnion.2 (by
        rcases hy with h | h
        · obtain ⟨j, hj⟩ := mem_iUnion.1 (hCu.superset (mem_univ ⟨y, h⟩))
          exact ⟨.inl j, ⟨y, h⟩, hj, rfl⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 (hCu'.superset (mem_univ ⟨y, h⟩))
          exact ⟨.inr j, ⟨y, h⟩, hj, rfl⟩))
      (by
        rintro (j | j)
        exacts [(hCt j).of_homeomorph (hip.isEmbedding.homeomorphImage _),
          (hCt' j).of_homeomorph (him.isEmbedding.homeomorphImage _)])
    simpa [Fintype.sum_sum_type] using this
  · rw [hJ]
    refine ⟨fun h => (component_eq_of_discs h ((hiff i).1 h)).2.2, fun ⟨e⟩ => ?_⟩
    -- on a sphere the suture is null homotopic
    set C := connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0))
    have hrC : range (γ.levelLoop i 0) ⊆ C :=
      (isPreconnected_range (γ.levelLoop i 0).continuous).subset_connectedComponentIn
        (mem_range_self 1) (range_subset_iff.2 fun z => γ.collar_subset i (mem_range_self _))
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace C := e.toHomotopyEquiv.simplyConnectedSpace
    let l : C(Circle, C) := ⟨fun z => ⟨γ.levelLoop i 0 z, hrC (mem_range_self z)⟩,
      (γ.levelLoop i 0).continuous.subtype_mk _⟩
    exact hdp i (γ.levelLoop_nullhomotopic_congr 1
      ((Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace l).comp_right
        (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M))))
  · have hi' := (hJ i).1 hi
    obtain ⟨h1, h2, -⟩ := component_eq_of_discs hi' ((hiff i).1 hi')
    exact ⟨hi', (hiff i).1 hi', h1, h2⟩

end Sutured.SuturedManifold
