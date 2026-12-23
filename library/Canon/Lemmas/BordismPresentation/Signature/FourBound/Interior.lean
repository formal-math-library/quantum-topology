/-
The interiors of the components of a bounding 4-manifold as open fillings.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# Interiors of bounding manifolds

A part of a bounding manifold of dimension 4 whose boundary is a copy of a closed 3-manifold `Y`,
without this boundary, is a filling of `Y`: its end is the collar, the point at height `exp (-t)`
being at `t` on the line, so that `t → +∞` runs into the boundary.

## Main definitions

* `BordismPresentation.Signature.IsInterior W U e A j`: the filling `A` is, by `j`, the interior
  of the part `U` of `W`, whose boundary is parametrised by `e`.

## Main results

* `Manifold.exists_euclidean_oriented`: an oriented manifold without boundary over Euclidean
  space.
* `BordismPresentation.Signature.exists_isInterior`.
* `BordismPresentation.Signature.IsInterior.apply_ne_collar`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace Manifold

/-- An oriented manifold without boundary of dimension `n` is, by an orientation-preserving
diffeomorphism, a manifold over `ℝⁿ`. -/
theorem exists_euclidean_oriented {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] (o : Orientation I M) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M')
      (_ : IsManifold (𝓡 n) ∞ M') (o' : Orientation (𝓡 n) M') (Φ : M ≃ₘ^∞⟮I, 𝓡 n⟯ M'),
      o.Preserves o' Φ := by
  obtain ⟨M', _, _, _, ⟨Ψ⟩⟩ :=
    exists_diffeomorph_euclideanSpace 𝓘(ℝ, E) hn ∞ (OverVectorSpace I M)
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (by simp) o
    ((OverVectorSpace.diffeomorph I M ∞).trans Ψ)
  exact ⟨M', inferInstance, inferInstance, inferInstance, o', _, ho'⟩

end Manifold

namespace BordismPresentation.Signature

open BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {Y : ClosedOrientedManifold 3}

/-- The filling `A` is, by `j`, the interior of the part `U` of the bounding manifold `W`, the
boundary of the part being parametrised by `e`; the end of `A` is the collar. -/
structure IsInterior (W : Bounding I P o) (U : Set W.carrier) (e : Y.carrier → P) (A : Filling Y)
    (j : A.carrier → W.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ j
  injective : Injective j
  preserves : A.orientation.Preserves W.orientation j
  range_eq : range j = U \ ((𝓡∂ 1).prod I).boundary W.carrier
  apply_endMap : ∀ t y,
    j (A.endMap (t, y)) = W.collar (Manifold.halfLineMk (Real.exp (-t)), e y)

omit [FiniteDimensional ℝ E] in
/-- The parametrisation `(t, y) ↦ (exp (-t), y)` of the positive half of the half line is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_prod_halfLineMk_exp_neg {N : Type} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      fun p : ℝ × N => (Manifold.halfLineMk (Real.exp (-p.1)), p.2) := fun p =>
  Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := I) (N := N)
    Manifold.isRealCoord_halfLine (U := univ) (V := Ioi 0) isOpen_univ isOpen_Ioi
    (φ := fun s => Real.exp (-s)) (ψ := fun t => -Real.log t)
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    ((Real.contDiffOn_log.mono fun t ht => (show (0 : ℝ) < t from ht).ne').neg)
    (fun t _ _ => ⟨Real.exp_pos _, (Real.exp_pos _).le⟩)
    (fun s _ _ => ⟨trivial, trivial⟩) (fun t _ _ => by simp)
    (fun s hs _ => by simp [Real.exp_log (show (0 : ℝ) < s from hs)]) (p := p) trivial

/-- The parametrisation `t ↦ exp (-t)` of the positive half of the half line reverses
orientation. -/
theorem reverses_halfLineMk_exp_neg :
    Manifold.lineOrientation.Reverses halfLine
      fun t : ℝ => Manifold.halfLineMk (Real.exp (-t)) := fun t => by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  exact Manifold.Orientation.PreservesAt.comp (g := Manifold.halfLineMk)
    (f := fun s => Real.exp (-s)) (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (FusionFieldTheory.preservesAt_halfLineMk (Real.exp_pos (-t))))
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd
      (neg_lt_zero.2 (Real.exp_pos _)) _)
    (Manifold.hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt

variable (W : Bounding I P o) {e : Y.carrier → P}

include W in
/-- The boundary of a bounding manifold is a Hausdorff space. -/
theorem t2Space_boundary : T2Space P :=
  (W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (Manifold.halfLineMk 0))).t2Space

/-- The end, read in the bounding manifold: the image of a set of heights. -/
theorem image_collar_exp (A : Set ℝ) :
    (fun p : ℝ × Y.carrier => W.collar (Manifold.halfLineMk (Real.exp (-p.1)), e p.2)) ''
        {p | p.1 ∈ A} =
      W.collar '' {q | Manifold.halfLineCoord q.1 ∈ (fun t => Real.exp (-t)) '' A ∧
        q.2 ∈ range e} := by
  ext w
  constructor
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    exact ⟨_, ⟨⟨t, ht, (Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le).symm⟩,
      mem_range_self y⟩, rfl⟩
  · rintro ⟨⟨s, x⟩, ⟨⟨t, ht, hts⟩, ⟨y, rfl⟩⟩, rfl⟩
    refine ⟨(t, y), ht, ?_⟩
    show W.collar (Manifold.halfLineMk (Real.exp (-t)), e y) = _
    rw [show Real.exp (-t) = Manifold.halfLineCoord s from hts, Manifold.halfLineMk_coord]

variable (hE : Module.finrank ℝ E = 3) (he : IsLocalDiffeomorph (𝓡 3) I ∞ e) (hei : Injective e)
  (heo : Y.orientation.Preserves o e) {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
  (hUe : ∀ x, x ∈ W.boundaryPart U ↔ x ∈ range e)

include hE he hei heo hU hUe in
/-- **The interior of a part of a bounding manifold is a filling of its boundary.** -/
theorem exists_isInterior :
    ∃ (A : Filling Y) (j : A.carrier → W.carrier), IsInterior W U e A j := by
  have := W.compactSpace_boundary
  let X : Opens W.carrier := ⟨(U : Set W.carrier) \ ((𝓡∂ 1).prod I).boundary W.carrier,
    U.2.sdiff (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))⟩
  have : BoundarylessManifold ((𝓡∂ 1).prod I) X := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2.2)⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = 4 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hE]
  obtain ⟨M, _, _, _, oM, Φ, hΦ⟩ := Manifold.exists_euclidean_oriented ((𝓡∂ 1).prod I) hd X
    (W.orientation.restrictOpens X)
  have : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  let c : ℝ × Y.carrier → W.carrier := fun p =>
    W.collar (Manifold.halfLineMk (Real.exp (-p.1)), e p.2)
  have hcU : ∀ p, c p ∈ X := fun p =>
    ⟨(W.collar_mem_iff hU _ _).2 ((hUe _).2 (mem_range_self p.2)), fun h =>
      (Real.exp_pos (-p.1)).ne' (by
        simpa [Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le] using
          (W.collar_mem_boundary_iff _ _).1 h)⟩
  have hscale : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I) ∞
      fun p : ℝ × Y.carrier => (Manifold.halfLineMk (Real.exp (-p.1)), e p.2) := fun p =>
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap (he p.2)).comp _ _
      (isLocalDiffeomorph_prod_halfLineMk_exp_neg (p.1, e p.2))
  have hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I) ∞ c := fun p =>
    (hscale p).comp _ _ (W.isLocalDiffeomorph_collar _)
  have hcX : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod I) ∞
      fun p => (⟨c p, hcU p⟩ : X) := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val X _) (hc p)
      (hc.contMDiff.continuous.subtype_mk hcU).continuousAt
  have hci : Injective c := fun p q h => by
    have h' := Prod.ext_iff.1 (W.injective_collar h)
    refine Prod.ext (neg_injective (Real.exp_injective ?_)) (hei h'.2)
    simpa [Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le] using
      congrArg Manifold.halfLineCoord h'.1
  let endMap : ℝ × Y.carrier → M := fun p => Φ ⟨c p, hcU p⟩
  have himg : ∀ S : Set (ℝ × Y.carrier),
      endMap '' S = Φ '' (Subtype.val ⁻¹' (c '' S) : Set X) := fun S => by
    ext m
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨p, hp, hpx⟩, rfl⟩
      exact ⟨p, hp, congrArg Φ (Subtype.ext hpx)⟩
  have hrange : IsClosed (range e) := by
    have := t2Space_boundary W
    exact (isCompact_range he.contMDiff.continuous).isClosed
  have hopen : IsOpen (range e) := he.isOpenMap.isOpen_range
  refine ⟨⟨M, oM, endMap, fun p => (hcX p).comp _ _ (Φ.isLocalDiffeomorph _),
    fun p q h => hci (congrArg Subtype.val (Φ.injective h)), fun p => ?_, fun a => ?_,
    fun a => ?_⟩, fun m => (Φ.symm m).1, ?_⟩
  · -- orientation
    have hs : (Manifold.lineOrientation.prod Y.orientation).PreservesAt
        (-(halfLine.prod o))
        (fun p : ℝ × Y.carrier => (Manifold.halfLineMk (Real.exp (-p.1)), e p.2)) p := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.Preserves.prodMap reverses_halfLineMk_exp_neg heo
        (fun t => MDifferentiableAt.comp (g := Manifold.halfLineMk)
          (f := fun s : ℝ => Real.exp (-s)) t
          (Manifold.hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
          (Real.differentiable_exp.comp differentiable_neg).differentiableAt.mdifferentiableAt)
        (he.contMDiff.mdifferentiable (by simp)) p
    have hW : (Manifold.lineOrientation.prod Y.orientation).PreservesAt W.orientation c p := by
      have := ((Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_collar) _).comp hs
        (W.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp) _)
        (hscale.contMDiff.mdifferentiable (by simp) _)
      rwa [Manifold.Orientation.neg_neg] at this
    exact (hΦ _).comp (Manifold.Orientation.PreservesAt.of_comp_left
      (W.orientation.restrictOpens_preserves X _) hW
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hcX p).mdifferentiableAt (by simp))) (Φ.mdifferentiable (by simp) _)
      ((hcX p).mdifferentiableAt (by simp))
  · -- the far end is closed
    rw [himg, show {p : ℝ × Y.carrier | a ≤ p.1} = {p | p.1 ∈ Ici a} from rfl,
      image_collar_exp W (Ici a)]
    refine Φ.toHomeomorph.isClosedMap _ ?_
    have h : Subtype.val ⁻¹' (W.collar '' {q | Manifold.halfLineCoord q.1 ∈
        (fun t => Real.exp (-t)) '' Ici a ∧ q.2 ∈ range e}) =
        (Subtype.val ⁻¹' (W.collar ''
          {q | Manifold.halfLineCoord q.1 ≤ Real.exp (-a)}) : Set X) := by
      refine subset_antisymm (preimage_mono (image_mono fun q hq => ?_)) fun x hx => ?_
      · obtain ⟨⟨t, ht, htq⟩, -⟩ := hq
        rw [mem_ofPred_eq, ← htq]
        exact Real.exp_le_exp.2 (neg_le_neg ht)
      · obtain ⟨⟨s, z⟩, hs, hsx⟩ := hx
        have hpos : 0 < Manifold.halfLineCoord s :=
          (Manifold.halfLineCoord_nonneg s).lt_of_ne fun h =>
            x.2.2 (hsx ▸ (W.collar_mem_boundary_iff s z).2 h.symm)
        refine ⟨(s, z), ⟨⟨-Real.log (Manifold.halfLineCoord s), ?_, ?_⟩, ?_⟩, hsx⟩
        · exact le_neg.2 ((Real.log_le_iff_le_exp hpos).2 hs)
        · simp [Real.exp_log hpos]
        · exact (hUe z).1 ((W.collar_mem_iff hU s z).1 (hsx ▸ x.2.1))
    rw [h]
    exact (Manifold.isClosed_image_halfLineCoord_le W.isOpenEmbedding_collar.continuous _).preimage
      continuous_subtype_val
  · -- compact off the far end
    rw [himg, show {p : ℝ × Y.carrier | a < p.1} = {p | p.1 ∈ Ioi a} from rfl,
      image_collar_exp W (Ioi a), ← image_compl_eq (f := Φ) Φ.bijective,
      ← preimage_compl]
    refine IsCompact.image ?_ Φ.continuous
    set K : Set W.carrier := W.collar '' {q | Manifold.halfLineCoord q.1 < Real.exp (-a) ∧
      q.2 ∈ range e}
    have hK : IsOpen K := W.isOpenEmbedding_collar.isOpenMap _
      ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
        (hopen.preimage continuous_snd))
    have hsub : (U : Set W.carrier) \ K ⊆ X := fun w hw => ⟨hw.1, fun hb => by
      obtain ⟨⟨s, z⟩, hs, rfl⟩ := W.boundary_eq.le hb
      refine hw.2 ⟨(s, z), ⟨?_, (hUe z).1 ((W.collar_mem_iff hU s z).1 hw.1)⟩, rfl⟩
      rw [show Manifold.halfLineCoord s = 0 from hs]
      exact Real.exp_pos _⟩
    have h : Subtype.val ⁻¹' (W.collar '' {q | Manifold.halfLineCoord q.1 ∈
        (fun t => Real.exp (-t)) '' Ioi a ∧ q.2 ∈ range e})ᶜ =
        (Subtype.val ⁻¹' ((U : Set W.carrier) \ K) : Set X) := by
      ext x
      refine ⟨fun hx => ⟨x.2.1, fun ⟨⟨s, z⟩, ⟨hs, hz⟩, hsx⟩ => hx ?_⟩, fun hx hx' => hx.2 ?_⟩
      · have hpos : 0 < Manifold.halfLineCoord s :=
          (Manifold.halfLineCoord_nonneg s).lt_of_ne fun h =>
            x.2.2 (hsx ▸ (W.collar_mem_boundary_iff s z).2 h.symm)
        exact ⟨(s, z), ⟨⟨-Real.log (Manifold.halfLineCoord s),
          lt_neg.2 ((Real.log_lt_iff_lt_exp hpos).2 hs), by simp [Real.exp_log hpos]⟩, hz⟩, hsx⟩
      · obtain ⟨q, ⟨⟨t, ht, htq⟩, hq⟩, hqx⟩ := hx'
        refine ⟨q, ⟨?_, hq⟩, hqx⟩
        rw [← htq]
        exact Real.exp_lt_exp.2 (neg_lt_neg ht)
    rw [h, Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      inter_eq_left.2 (show (U : Set W.carrier) \ K ⊆ range (Subtype.val : X → W.carrier) from
        fun w hw => ⟨⟨w, hsub hw⟩, rfl⟩)]
    exact (hU.isCompact.diff hK)
  · refine ⟨fun m => (Φ.symm.isLocalDiffeomorph m).comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val X _),
      Subtype.val_injective.comp Φ.symm.injective, fun m => ?_, ?_, fun t y => ?_⟩
    · exact (W.orientation.restrictOpens_preserves X _).comp
        ((Manifold.Orientation.Preserves.diffeomorph_symm hΦ) m)
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
        (Φ.symm.mdifferentiable (by simp) _)
    · exact (Φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
    · exact congrArg Subtype.val (Φ.symm_apply_apply _)

/-- The points of the interior off the end are those off the open collar. -/
theorem IsInterior.apply_ne_collar {U : Set W.carrier} {A : Filling Y}
    {j : A.carrier → W.carrier} (hA : IsInterior W U e A j) {a : A.carrier}
    (ha : a ∉ range A.endMap) {t : EuclideanHalfSpace 1} {y : Y.carrier} :
    j a ≠ W.collar (t, e y) := fun h => by
  have hb : j a ∉ ((𝓡∂ 1).prod I).boundary W.carrier := (hA.range_eq.le (mem_range_self a)).2
  have hpos : 0 < Manifold.halfLineCoord t :=
    (Manifold.halfLineCoord_nonneg t).lt_of_ne fun h0 =>
      hb (h ▸ (W.collar_mem_boundary_iff t (e y)).2 h0.symm)
  refine ha ⟨(-Real.log (Manifold.halfLineCoord t), y), hA.injective ?_⟩
  rw [hA.apply_endMap, neg_neg, Real.exp_log hpos, Manifold.halfLineMk_coord, h]

end BordismPresentation.Signature

end
