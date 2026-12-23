/-
A manifold with Seifert blocks is presented by the star shaped model link.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Manifold3.SeifertPresentation.Filling
import Canon.Bridge.Proofs.Manifold3.SeifertPresentation.Orientation
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BlockFilling
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Chains
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelTubes
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Presentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SamePieces

/-!
# The model link presents Seifert blocks

A manifold with Seifert blocks of positive multiplicities is the surgery on a central unknot with
three chains attached, the chains expanding the slopes `β i / -α i`. The blocks of a filling of
the exterior of the model tubes are filled along the slopes of the blocks of the manifold over
the sphere less three discs, so the two are homeomorphic, preserving orientations at one point.

## Main results

* `Manifold3.SeifertBlocks.exists_seifertModel_isPresentedBy`: the presentation.
* `Manifold3.SeifertBlocks.exists_diffeomorph_seifertModel_isPresentedBy`: the same for a
  manifold in any universe, through a diffeomorphic manifold in the lowest one.
-/

open Set Metric Topology Sum Filter Function
open Canon (chainMatrix SeifertPiece IsBlockPlacing SolidTorus Torus Slope)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Canon.ClosedOrientedManifold 3} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks (Manifold.Orientation.ofOther M.orientation) α β a b)

include B in
open Canon.Link.IsOpenTubeFamily in
/-- A link on the pieces of a placed model of three chains with the framings of the model presents
the manifold, if the chains have the slopes of the blocks. -/
theorem isPresentedBy_of_placing {cs : List (List ℤ)} (hlen : cs.length = 3)
    (hcol : ∀ i : Fin 3,
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = β i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -α i) ∨
      (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -β i ∧
        chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -(-α i)))
    {y : Fin (cs.length + 1 + 0) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ)
    (L : Canon.SpatialFramedLink) (π : SeifertPiece cs 0 ≃ Fin L.numComponents)
    (hπ : ∀ x, range (L.curve (π x)) = Canon.pieceCore y ρ x ∧
      L.framingNumber (π x) = Canon.pieceFraming x) :
    M.IsPresentedBy L := by
  obtain ⟨R, L', τ, π, hiso, hτ⟩ := Canon.exists_modelTubes hy (r := 1 / 20) (by norm_num) le_rfl
    L π hπ
  obtain ⟨N, ψ, σ, g⟩ := hτ.hasTubeFramings.1.exists_isSurgeryGluing
  refine ⟨N, ⟨L', hiso, τ, ψ, σ, hτ.hasTubeFramings, g⟩, ?_⟩
  -- the centres of the three blocks and of the spare disc
  let idx : Fin 4 → Fin (cs.length + 1 + 0) := fun a => Fin.cast (by omega) a
  let y' : Fin 3 → ℂ := (y ∘ idx) ∘ Fin.castSucc
  have hidx : Injective idx := Fin.cast_injective _
  have hρy : Pairwise fun a b =>
      Disjoint (closedBall ((y ∘ idx) a) ρ) (closedBall ((y ∘ idx) b) ρ) :=
    fun a b hab => (hy.disjoint (hidx.ne hab)).mono
      (closedBall_subset_closedBall (by linarith [hy.pos]))
      (closedBall_subset_closedBall (by linarith [hy.pos]))
  have hy' : ∀ i : Fin cs.length, y' (Fin.cast hlen i) = y (Fin.castAdd 0 i.castSucc) := fun i =>
    congrArg y (Fin.ext rfl)
  let blk : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin 0 × Fin 2 → Fin 3 :=
    Sum.elim (fun x => Fin.cast hlen x.1) fun x => x.1.elim0
  let block : {x // x ≠ π (inl ())} → Fin 3 := fun x =>
    blk ((π.symm x.1).getRight (by
      rcases hx : π.symm x.1 with u | z
      · exact absurd (by rw [← π.apply_symm_apply x.1, hx]) x.2
      · rfl))
  have hblock : ∀ z hz, block ⟨π (inr z), hz⟩ = blk z := fun z hz => by simp [block]
  have hpiece : ∀ x : {x // x ≠ π (inl ())}, ∃ z hz, x = ⟨π (inr (inl z)), hz⟩ := fun x => by
    rcases hx : π.symm x.1 with u | (z | ⟨k, -⟩)
    · exact absurd (by rw [← π.apply_symm_apply x.1, hx]) x.2
    · have e : x.1 = π (inr (inl z)) := by rw [← hx, π.apply_symm_apply]
      exact ⟨z, e ▸ x.2, Subtype.ext e⟩
    · exact k.elim0
  have htube : ∀ (z : Σ i : Fin cs.length, Fin (cs.get i).length) p,
      closedTube τ (π (inr (inl z))) p =
        Canon.blockPoint (y' (Fin.cast hlen z.1)) ρ (Canon.chainTubes (cs.get z.1) z.2 p) := by
    intro z p
    rw [hτ.chain z p, hy.toSphereThree_blockTube, hy']
  have H : Canon.IsBlockTubes y' ρ R (closedTube τ) (π (inl ())) block := by
    refine ⟨hy.pos, hτ.pos, hτ.lt_one, fun a b hab => hρy fun h => hab (Fin.castSucc_injective _ h),
      fun a => (closedBall_subset_closedBall (by linarith [hy.pos])).trans (hτ.subset_ball _),
      g.tubes.isTubeFamily_closedTube, hτ.firstCoord_centre, hτ.secondCoord_centre, ?_⟩
    intro x p
    obtain ⟨z, hz, rfl⟩ := hpiece x
    exact ⟨_, Canon.chainTubes_mem_openPart _ _ _, by rw [hblock]; exact htube z p⟩
  have hf := g.isDehnFillingBy
  have hglue : ∀ t : Torus, ψ (H.family.boundaryTorus (π (inl ())) (t.2, t.1) : Canon.SphereThree) =
      Canon.Link.onSolidTorus (σ (π (inl ()))) (t.1, (t.2 : ℂ)) := fun t => by
    have e := g.onSolidTorus_eq (π (inl ())) t.1 t.2 one_pos
    simp only [Complex.ofReal_one, one_mul] at e
    exact e.symm
  -- the fillings of the chains
  choose j₀ h₀ A hA hslope hAin hAbd using fun i : Fin 3 =>
    Canon.fillsToSlope_chainTubes (cs.get (Fin.cast hlen.symm i))
  have hchainF : ∀ i, ∃ F : SolidTorus → N.carrier, Canon.IsBlockFilling y' ρ block
      (fun q : Canon.tubeExterior (closedTube τ) => ψ q)
      (fun k p => Canon.Link.onSolidTorus (σ k) (p.1, p.2)) i
      (SolidTorus.boundaryMap ∘ (A i).symm) F := fun i => by
    refine H.exists_isBlockFilling hf (hy.subset_ball _)
      (em := ⟨fun k => π (inr (inl ⟨Fin.cast hlen.symm i, k⟩)), fun k k' e => by simpa using e⟩)
      (fun k => ⟨π.injective.ne inr_ne_inl, (hblock _ _).trans (by simp [blk])⟩) (fun x hx => ?_)
      (hχ := Canon.isTubeFamily_chainTubes _) (fun k => funext fun p => ?_) (hA i) fun t => ?_
    · obtain ⟨⟨i', k⟩, hz, rfl⟩ := hpiece x
      rw [hblock] at hx
      simp only [blk, Sum.elim_inl] at hx
      obtain rfl : i' = Fin.cast hlen.symm i := by rw [← hx]; simp
      exact ⟨k, rfl⟩
    · exact (htube ⟨Fin.cast hlen.symm i, k⟩ p).trans rfl
    · have hm : SolidTorus.boundaryMap t ∈
          Canon.tubeExterior (Canon.chainTubes (cs.get (Fin.cast hlen.symm i))) :=
        fun hm => by
          obtain ⟨k, p, -, e⟩ := mem_iUnion.1 hm
          exact SolidTorus.boundaryMap_notMem_openPart t (e ▸ hAin i k ⟨p, rfl⟩)
      exact ⟨hm, hAbd i _ ⟨_, hm⟩ (congrArg SolidTorus.boundaryMap ((A i).apply_symm_apply t).symm)⟩
  choose F hF using hchainF
  -- the base
  obtain ⟨φ, hφd, hφK⟩ := exists_homeomorph_endDisc (y := y ∘ idx) hy.pos hρy
  have hsymm : ∀ p ∈ planarPart, φ.symm p ∈ Canon.blocksComplement y' ρ := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hφK.symm ▸ hp
    simpa using hq
  have hrimP : ∀ i (u : Circle),
      φ.symm (endDisc i.castSucc u) = ((y' i + ρ * u : ℂ) : OnePoint ℂ) := fun i u => by
    rw [← hφd i.castSucc u (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le),
      Homeomorph.symm_apply_apply]
    rfl
  let fN : OnePoint ℂ × Circle → N.carrier := fun x =>
    Canon.surgeredMap R H.pos (fun q : Canon.tubeExterior (closedTube τ) => ψ q)
      (fun p => Canon.Link.onSolidTorus (σ (π (inl ()))) (p.1, p.2)) (φ.symm x.1, x.2)
  have hfc : ContinuousOn fN (planarPart ×ˢ univ) :=
    (H.continuousOn_surgeredMap hf hglue).comp
      ((φ.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun x hx => ⟨hsymm _ hx.1, mem_univ _⟩
  have hfib : ∀ x ∈ planarPart ×ˢ univ, ∀ x' ∈ planarPart ×ˢ univ,
      fN x = fN x' ↔ B.pantsMap x = B.pantsMap x' := fun x hx x' hx' => by
    refine ⟨fun e => ?_, fun e => by rw [B.injOn_pantsMap hx hx' e]⟩
    have h := Prod.ext_iff.1 (H.injOn_surgeredMap hf
      (show (φ.symm x.1, x.2) ∈ _ from ⟨hsymm _ hx.1, mem_univ _⟩)
      (show (φ.symm x'.1, x'.2) ∈ _ from ⟨hsymm _ hx'.1, mem_univ _⟩) e)
    rw [Prod.ext (φ.symm.injective h.1) h.2]
  have hrim : ∀ i (t : Torus), fN (endDisc i.castSucc t.2, t.1) =
      F i (SolidTorus.boundaryMap ((A i).symm t)) := fun i t => by
    show Canon.surgeredMap R H.pos _ _ (φ.symm _, _) = _
    rw [hrimP]
    exact H.surgeredMap_eq_filling hF i t
  have hfill : Canon.IsDehnFillingBy
      (fun i (t : Torus) => (⟨fN (endDisc i.castSucc t.2, t.1),
        mem_image_of_mem fN
          (show (endDisc i.castSucc t.2, t.1) ∈ planarPart ×ˢ (univ : Set Circle) from
            ⟨endDisc_mem_planarPart i t.2, mem_univ _⟩)⟩ : fN '' (planarPart ×ˢ univ)))
      (fun i => Slope.ofCoprime (β i) (-α i) (B.isCoprime_neg i)) Subtype.val F := by
    have hbdry : ∀ i, F i '' SolidTorus.boundary = range fun t : Torus =>
        fN (endDisc i.castSucc t.2, t.1) := fun i => by
      rw [SolidTorus.boundary, ← range_comp, ← (A i).symm.surjective.range_comp]
      exact congrArg range (funext fun t => (hrim i t).symm)
    refine
      { isEmbedding := fun i => ?_
        isClosedEmbedding :=
          ((isCompact_planarPart.prod isCompact_univ).image_of_continuousOn hfc).isClosed
            |>.isClosedEmbedding_subtypeVal
        isClosedEmbedding_solidTorus := fun i => (hF i).isClosedEmbedding
        disjoint := H.disjoint_range hf hF
        union_eq_univ := ?_
        inter_eq := fun i => ?_
        image_torus := fun i => by rw [← range_comp]; exact (hbdry i).symm
        meridian_slope := fun i => ?_ }
    · refine IsEmbedding.codRestrict (IsClosedEmbedding.isEmbedding ?_) _ _
      simp only [hrim i]
      exact (hF i).isClosedEmbedding.comp ((SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).comp (A i).symm.isClosedEmbedding)
    · refine eq_univ_of_forall fun x => ?_
      rw [Subtype.range_coe]
      rcases (H.union_eq_univ hf hglue hF ▸ mem_univ x : x ∈ _ ∪ ⋃ b, range (F b)) with
        ⟨⟨u, z⟩, ⟨hu, -⟩, rfl⟩ | hx
      · exact .inl ⟨(φ u, z), ⟨hφK ▸ mem_image_of_mem _ hu, mem_univ _⟩,
          by simp [fN]⟩
      · exact .inr hx
    · rw [Subtype.range_coe]
      refine subset_antisymm ?_ (subset_inter ?_ (image_subset_range _ _))
      · rintro _ ⟨⟨x, hx, rfl⟩, p, hp⟩
        obtain ⟨s, -, rfl⟩ := H.exists_of_surgeredMap_eq hf hF
          (x := (φ.symm x.1, x.2)) (b := i) (hsymm _ hx.1) hp.symm
        exact ⟨_, ⟨(A i).symm s, rfl⟩, hp⟩
      · rw [hbdry i]
        rintro _ ⟨t, rfl⟩
        exact mem_image_of_mem fN ⟨endDisc_mem_planarPart i t.2, mem_univ _⟩
    · rw [← (Canon.Slope.ofCoprime_eq_iff (Canon.isCoprime_chainMatrix _)
        (B.isCoprime_neg i)).2 (hcol i)]
      convert hslope i using 1
      ext t
      simp only [mem_preimage, Function.comp_apply]
      rw [hrim i]
      refine (Function.Injective.mem_set_image (f := F i ∘ SolidTorus.boundaryMap)
        ((hF i).isClosedEmbedding.injective.comp SolidTorus.boundaryMap_injective)
        (a := (A i).symm t)).trans ?_
      exact ⟨fun hm => ⟨_, hm, (A i).apply_symm_apply t⟩, fun ⟨q, hq, hqe⟩ => by simpa [← hqe]⟩
  obtain ⟨Φ, hΦ⟩ := Canon.exists_homeomorph_of_fillings_of_fibres
    (isCompact_planarPart.prod isCompact_univ) hfc B.continuousOn_pantsMap hfib
    (e := fun i t => (endDisc i.castSucc t.2, t.1))
    (fun i t => ⟨endDisc_mem_planarPart i t.2, mem_univ _⟩) hfill B.isDehnFillingBy_pantsMap
  refine ⟨Φ, ?_⟩
  -- near the centre of the spare disc
  set y₀ : ℂ := y (idx 3) with hy₀
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.pos.ne'
  have hP₀ : ∀ u ∈ ball y₀ ρ, (u : OnePoint ℂ) ∈ Canon.blocksComplement y' ρ := by
    intro u hu hm
    obtain ⟨i, v, hv, ev⟩ := mem_iUnion.1 hm
    obtain rfl := OnePoint.coe_injective ev
    exact disjoint_left.1 (hρy (show i.castSucc ≠ (3 : Fin 4) from Fin.castSucc_lt_last i |>.ne))
      (ball_subset_closedBall hv) (ball_subset_closedBall hu)
  have hR₀ : ∀ u ∈ ball y₀ ρ, ‖u‖ < R := fun u hu => mem_ball_zero_iff.1
    (hτ.subset_ball _ (closedBall_subset_closedBall (by linarith [hy.pos])
      (ball_subset_closedBall hu)))
  have hdom : ∀ z, ∀ u ∈ ball y₀ ρ, ((z, u) : Circle × ℂ) ∈ Canon.chartDomain := fun z u hu => by
    have hu2 : u ∈ closedBall y₀ (2 * ρ) :=
      closedBall_subset_closedBall (by linarith [hy.pos]) (ball_subset_closedBall hu)
    exact ⟨fun e => hy.ne_zero _ ((show u = 0 from e) ▸ hu2),
      mem_ball_zero_iff.1 (hy.subset_ball _ hu2)⟩
  have hspare : ∀ u ∈ ball y₀ ρ, φ u =
      ((((1 / (4 * ρ) : ℝ) : ℂ) * u + (innerCentre 2 - ((1 / (4 * ρ) : ℝ) : ℂ) * y₀) : ℂ) :
        OnePoint ℂ) ∧
      ((1 / (4 * ρ) : ℝ) : ℂ) * u + (innerCentre 2 - ((1 / (4 * ρ) : ℝ) : ℂ) * y₀) ∈ domain := by
    intro u hu
    have hu' : ‖(u - y₀) / (ρ : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy.pos.le, div_lt_one hy.pos]
      exact mem_ball_iff_norm.1 hu
    have h := hφd 3 ((u - y₀) / (ρ : ℂ)) (mem_closedBall_zero_iff.2 hu'.le)
    rw [show (y ∘ idx) 3 + (ρ : ℂ) * ((u - y₀) / ρ) = u by
      rw [mul_div_cancel₀ _ hρ0]; exact add_sub_cancel y₀ u] at h
    have e : ((1 / (4 * ρ) : ℝ) : ℂ) * u + (innerCentre 2 - ((1 / (4 * ρ) : ℝ) : ℂ) * y₀) =
        innerCentre 2 + ((1 / 4 : ℝ) : ℂ) * ((u - y₀) / ρ) := by
      push_cast
      field_simp
      ring
    rw [e]
    refine ⟨h, ?_⟩
    have hn : ‖((1 / 4 : ℝ) : ℂ) * ((u - y₀) / ρ)‖ < 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hn)
    refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), fun h => ?_⟩
    · simp only [innerCentre, Matrix.cons_val, norm_neg, norm_one]
      linarith
    · rcases h with h | h <;> have h := congrArg Complex.re h <;>
        simp only [innerCentre, Matrix.cons_val, Complex.add_re, Complex.neg_re, Complex.one_re,
          Complex.zero_re, Complex.ofReal_re] at h <;> linarith
  let v : EuclideanSpace ℝ (Fin 3) := !₂[0, y₀.re, y₀.im]
  have hv : Canon.solidTorusCoord v = (1, y₀) := by simp [v, Canon.solidTorusCoord]
  have hv2 : (Canon.solidTorusCoord v).2 = y₀ := by rw [hv]
  have hy₀m : y₀ ∈ ball y₀ ρ := mem_ball_self hy.pos
  refine B.isTopologicallyOrientationPreserving_of_exteriorChart g Φ
    (κ := 1 / (4 * ρ)) (div_pos one_pos (mul_pos four_pos hy.pos))
    (A := innerCentre 2 - ((1 / (4 * ρ) : ℝ) : ℂ) * y₀) (v := v)
    (show Canon.solidTorusCoord v ∈ Canon.chartDomain from hv ▸ hdom 1 y₀ hy₀m) ?_
    (fun hm => ?_) ?_
  · rw [scaledCoord_apply, hv2]
    simpa only [Prod.snd_add] using (hspare y₀ hy₀m).2
  · have hm' : Canon.exteriorPoint 1 y₀ ∈ L'.sphereImage := by
      rw [Canon.exteriorPoint_eq_exteriorChart (hdom 1 y₀ hy₀m), ← hv]
      exact ⟨_, hm, rfl⟩
    obtain ⟨i, s, es⟩ := g.tubes.mem_sphereImage_iff.1 hm'
    exact H.exteriorPoint_mem (hR₀ _ hy₀m).le (hP₀ _ hy₀m) 1
      (mem_iUnion.2 ⟨i, SolidTorus.core s, by simp [SolidTorus.openPart, SolidTorus.core], es⟩)
  · have hcont : Continuous fun w : EuclideanSpace ℝ (Fin 3) => (Canon.solidTorusCoord w).2 := by
      show Continuous fun w : EuclideanSpace ℝ (Fin 3) => (⟨w 1, w 2⟩ : ℂ)
      exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun w : EuclideanSpace ℝ (Fin 3) => ((w 1, w 2) : ℝ × ℝ))
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by rw [hv2]; exact ball_mem_nhds y₀ hy.pos)] with w hw
    obtain ⟨h1, h2⟩ := hspare _ hw
    set u := (Canon.solidTorusCoord w).2
    set z := (Canon.solidTorusCoord w).1
    have hm := H.exteriorPoint_mem (hR₀ u hw).le (hP₀ u hw) z
    have e := hΦ (φ u, z) ⟨hφK ▸ mem_image_of_mem _ (hP₀ u hw), mem_univ _⟩
    simp only [fN, Homeomorph.symm_apply_apply] at e
    rw [H.surgeredMap_of_lt (h := fun k p => Canon.Link.onSolidTorus (σ k) (p.1, p.2))
      (x := ((u : OnePoint ℂ), z)) (hR₀ u hw) rfl hm] at e
    rw [← Canon.exteriorPoint_eq_exteriorChart (hdom z u hw)]
    refine e.trans ?_
    rw [h1, show z = Circle.exp (w 0) from rfl, B.pantsMap_exp h2, scaledCoord_apply]
    simp only [Prod.mk_add_mk, add_zero]

include B in
/-- **The star shaped presentation.** A manifold with Seifert blocks of positive multiplicities
is presented by a model link of three chains with the slopes `β i / -α i`, whose entries are at
least two after the first and no suffix of which has numerator zero. -/
theorem exists_seifertModel_isPresentedBy (hβ : ∀ i, 0 < β i) :
    ∃ (cs : List (List ℤ)) (hlen : cs.length = 3) (L : Canon.SpatialFramedLink)
      (e : Fin (Canon.seifertStrands cs 0) ≃ Fin L.numComponents),
      L.IsSeifertModel cs 0 e ∧ M.IsPresentedBy L ∧
      (∀ i : Fin 3,
        (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = β i ∧
          chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -α i) ∨
        (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -β i ∧
          chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -(-α i))) ∧
      ∀ c ∈ cs, (∀ x ∈ c.tail, 2 ≤ x) ∧ ∀ t, t <:+ c → chainMatrix t 0 0 ≠ 0 := by
  choose ch hcol _ htail hsuf using fun i : Fin 3 =>
    Canon.exists_chainMatrix_col (hβ i) (B.isCoprime_neg i)
  obtain ⟨cs, rfl⟩ : ∃ cs, cs = List.ofFn ch := ⟨_, rfl⟩
  have hlen : (List.ofFn ch).length = 3 := List.length_ofFn
  have hcol' : ∀ i : Fin 3,
      (chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 0 0 = β i ∧
        chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 1 0 = -α i) ∨
      (chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 0 0 = -β i ∧
        chainMatrix ((List.ofFn ch).get (Fin.cast hlen.symm i)) 1 0 = -(-α i)) := fun i => by
    rw [List.get_ofFn]
    simpa using hcol i
  obtain ⟨y, ρ, hy, L, e, hL, π, hπ⟩ := Canon.exists_isSeifertModel_pieces (List.ofFn ch) 0
  refine ⟨_, hlen, L, e, hL, B.isPresentedBy_of_placing hlen hcol' hy L π hπ, hcol', fun l hl => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  exact ⟨htail i, hsuf i⟩

/-- A closed manifold with Seifert blocks of positive multiplicities is diffeomorphic, preserving
orientations, to one in the lowest universe presented by such a model link. -/
theorem exists_diffeomorph_seifertModel_isPresentedBy {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o : Manifold.Orientation (𝓡 3) X} (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) :
    ∃ (T : Canon.ClosedOrientedManifold 3) (Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ T.carrier),
      o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ ∧
      ∃ (cs : List (List ℤ)) (hlen : cs.length = 3) (L : Canon.SpatialFramedLink)
        (e : Fin (Canon.seifertStrands cs 0) ≃ Fin L.numComponents),
        L.IsSeifertModel cs 0 e ∧ T.IsPresentedBy L ∧
        (∀ i : Fin 3,
          (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = β i ∧
            chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -α i) ∨
          (chainMatrix (cs.get (Fin.cast hlen.symm i)) 0 0 = -β i ∧
            chainMatrix (cs.get (Fin.cast hlen.symm i)) 1 0 = -(-α i))) ∧
        ∀ c ∈ cs, (∀ x ∈ c.tail, 2 ≤ x) ∧ ∀ t, t <:+ c → chainMatrix t 0 0 ≠ 0 := by
  obtain ⟨T₀, ⟨ψ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  obtain ⟨o', ho', -⟩ := o.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    ψ.symm.isLocalDiffeomorph ψ.symm.surjective fun x y h =>
      ⟨id, ψ.symm.injective h, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        o.preservesAt_id x⟩
  refine ⟨{ T₀ with orientation := o'.toOther }, ψ.symm, ho', ?_⟩
  exact SeifertBlocks.exists_seifertModel_isPresentedBy
    (M := { T₀ with orientation := o'.toOther }) (B.map ψ.symm ho') hβ

end Manifold3.SeifertBlocks
