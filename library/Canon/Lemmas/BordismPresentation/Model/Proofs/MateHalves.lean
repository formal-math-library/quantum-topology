/-
A mate whose middle homeomorphism keeps real points over halved surfaces is a mapping cylinder.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.ProductHalves
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Halved
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateTarget

/-!
# Mates over halves

Let the source surface of a mate and the surface `F` be halved by sets made of halves of the
pieces, let the backward copy keep the halves and let the middle homeomorphism keep the real
points, the points of both halves.  Then the middle homeomorphism keeps the halves, the halves and
arcs of `F` consist of lines of the collars, and source and sides of the product model lie over
the halves and arcs of the same names.  So a class with that shape is a mapping cylinder.  When
the other backward copy keeps the halves too, the target lies over the halves of the same names,
so the inverse of the isomorphism is isotopic, keeping the ends, to a map which carries the halves
of the target onto those of the source.

## Main results

* `BordismPresentation.Rigidity.MateData.exists_isotopic_ofDiffeo_of_halves`: the criterion.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function BordismB BordismB.TwoBordism BallCut
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

/-- The ends of a bordism are its two collars at height zero. -/
theorem range_endsCollar_eq {M N : ClosedOrientedManifold 1} (S : BordismB M N) :
    (range fun z => endsCollar S (halfLineMk 0, z)) = endsSet S := by
  ext p
  constructor
  · rintro ⟨x | y, rfl⟩
    exacts [.inl ⟨x, rfl⟩, .inr ⟨y, rfl⟩]
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]

variable {M A N : ClosedOrientedManifold 1} {R : BordismB A M} {f f' : BordismB M A}
  {g : BordismB A N} {g' : BordismB N A}

/-- **A mate over halves is a mapping cylinder.**  The backward copies keep the halves, the middle
homeomorphism keeps the real points, both surfaces are halved, and the point `x k` of the seam
lies on the arc `e k` of the source and on the arc `arc k` of `F`.  The inverse of the
isomorphism is isotopic, keeping the ends, to a map which carries halves exactly to halves. -/
theorem MateData.exists_isotopic_ofDiffeo_of_halves (D : MateData R f f' g g')
    {a : Class (glue (glue R f') (cylinder A)) (glue (cylinder A) (glue g g'))}
    (ha : HasShape a D.shape)
    {RM : Bool → Set M.carrier} {RA : Bool → Set A.carrier} {RN : Bool → Set N.carrier}
    {HR : Bool → Set R.carrier} {Hf : Bool → Set f.carrier} {Hf' : Bool → Set f'.carrier}
    {Hg : Bool → Set g.carrier} {Hg' : Bool → Set g'.carrier}
    (hR : ∀ b, IsRealSet (RA b) (RM b) R (HR b)) (hf : ∀ b, IsRealSet (RM b) (RA b) f (Hf b))
    (hf' : ∀ b, IsRealSet (RM b) (RA b) f' (Hf' b)) (hg : ∀ b, IsRealSet (RA b) (RN b) g (Hg b))
    (hclosed : ∀ b, IsClosed (Hf' b) ∧ IsClosed (Hg b))
    (hcover : Hf' true ∪ Hf' false = univ) (hcover' : Hg true ∪ Hg false = univ)
    (hr : ∀ b p, D.r p ∈ HR b ↔ p ∈ Hf b)
    (hg' : ∀ b, IsRealSet (RN b) (RA b) g' (Hg' b)) (hrg : ∀ b p, D.rg p ∈ Hg' b ↔ p ∈ Hg b)
    (hc : ∀ z, D.c z ∈ glueSet (Hf true) (Hg true) ∩ glueSet (Hf false) (Hg false) ↔
      z ∈ glueSet (Hf' true) (Hg true) ∩ glueSet (Hf' false) (Hg false))
    (hN : ∀ b, ∃ y, y ∈ RN b ∧ y ∉ RN (!b))
    {κ : Type*} [Finite κ] {e : κ → Set (glue (glue R f') (cylinder A)).carrier}
    {arc : κ → Set (glue f g).carrier}
    (hS : IsHalved (glue (glue R f') (cylinder A))
      (fun b => glueSet (glueSet (HR b) (Hf' b)) (segmentSet (RA b))) e)
    (hF : IsHalved (glue f g) (fun b => glueSet (Hf b) (Hg b)) arc)
    (x : κ → M.carrier)
    (he : ∀ k, glueL (glue R f') (cylinder A)
      (glueL R f' (R.outCollar (halfLineMk 0, x k))) ∈ e k)
    (harc : ∀ k, glueL f g (f.inCollar (halfLineMk 0, x k)) ∈ arc k) :
    ∃ (p : CollarDiffeo (glue (glue R f') (cylinder A)) (glue (cylinder A) (glue g g')))
      (h : (glue (cylinder A) (glue g g')).carrier → (glue (glue R f') (cylinder A)).carrier),
      a = Class.ofDiffeo p ∧ IsotopicToInverse h p ∧
      ∀ b q, h q ∈ glueSet (glueSet (HR b) (Hf' b)) (segmentSet (RA b)) ↔
        q ∈ glueSet (segmentSet (RA b)) (glueSet (Hg b) (Hg' b)) := by
  let F' : Bool → Set (glue f g).carrier := fun b => glueSet (Hf b) (Hg b)
  let X : Bool → Set (glue (glue R f') (cylinder A)).carrier :=
    fun b => glueSet (glueSet (HR b) (Hf' b)) (segmentSet (RA b))
  have hSb : ∀ b, IsRealSet (RA b) (RA b) (glue (glue R f') (cylinder A)) (X b) := fun b =>
    ((hR b).glue (hf' b)).glue (isRealSet_segmentSet _)
  have hδ0 : halfLineCoord (halfLineMk 0) ≤ D.δ := by simpa using D.δ_pos.le
  -- the middle homeomorphism keeps the halves
  have hkeep : ∀ b z, D.c z ∈ F' b ↔ z ∈ glueSet (Hf' b) (Hg b) := by
    refine hF.halves_eq_of_real (K := fun b => glueSet (Hf' b) (Hg b)) (fun b => ?_) ?_ D.c hc
      fun b => ?_
    · exact ((hclosed b).1.isCompact.image
        (isGluing_glueL_glueR f' g).continuous_left).isClosed.union
        ((hclosed b).2.isCompact.image (isGluing_glueL_glueR f' g).continuous_right).isClosed
    · refine eq_univ_of_forall fun z => ?_
      rcases glue_cases f' g z with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (hcover.symm.subset (mem_univ q)).imp (fun h => Or.inl (mem_image_of_mem _ h))
          fun h => Or.inl (mem_image_of_mem _ h)
      · exact (hcover'.symm.subset (mem_univ q)).imp (fun h => Or.inr (mem_image_of_mem _ h))
          fun h => Or.inr (mem_image_of_mem _ h)
    · obtain ⟨y, hy, hy'⟩ := hN b
      refine ⟨glueR f' g (g.outCollar (halfLineMk 0, y)),
        (glueR_mem_glueSet (hf' b) (hg b) _).2 (((hg b).outCollar_mem _ y).2 hy),
        fun h => hy' (((hg _).outCollar_mem _ y).1 ((glueR_mem_glueSet (hf' _) (hg _) _).1 h)), ?_⟩
      rw [D.c_outCollar _ y hδ0]
      exact (glueR_mem_glueSet (hf b) (hg b) _).2 (((hg b).outCollar_mem _ y).2 hy)
  -- the halves and the arcs consist of lines
  have hlineF : ∀ b, D.IsLineSet (F' b) := fun b => by
    refine ⟨⟨fun τ p => ?_, fun τ p => ?_, fun τ p => ?_⟩, fun τ p => ?_⟩
    · exact ((glueL_mem_glueSet (hf b) (hg b) _).trans ((hf b).inCollar_mem _ p)).trans
        ((glueL_mem_glueSet (hf b) (hg b) _).trans ((hf b).inCollar_mem _ p)).symm
    · exact ((glueL_mem_glueSet (hf b) (hg b) _).trans ((hf b).outCollar_mem _ p)).trans
        ((glueL_mem_glueSet (hf b) (hg b) _).trans ((hf b).outCollar_mem _ p)).symm
    · exact ((glueR_mem_glueSet (hf b) (hg b) _).trans ((hg b).outCollar_mem _ p)).trans
        ((glueR_mem_glueSet (hf b) (hg b) _).trans ((hg b).outCollar_mem _ p)).symm
    · rw [hkeep, hkeep]
      exact ((glueR_mem_glueSet (hf' b) (hg b) _).trans ((hg b).inCollar_mem _ p)).trans
        ((glueR_mem_glueSet (hf' b) (hg b) _).trans ((hg b).inCollar_mem _ p)).symm
  have hline : ∀ γ : I → (glue f g).carrier, Continuous γ →
      (∀ b τ, γ τ ∈ F' b ↔ γ 0 ∈ F' b) → ∀ k τ, γ τ ∈ arc k ↔ γ 0 ∈ arc k := by
    intro γ hγ hmem k τ
    have key : ∀ s, γ s ∈ arc k → ∀ t, γ t ∈ arc k := fun s hs t => by
      have h₀ : γ s ∈ F' true ∩ F' false := hF.meet.symm.subset (mem_iUnion.2 ⟨k, hs⟩)
      refine hF.subset_arc (isPreconnected_range hγ) ?_ (mem_range_self s) hs (mem_range_self t)
      rintro _ ⟨t', rfl⟩
      exact ⟨(hmem true t').2 ((hmem true s).1 h₀.1), (hmem false t').2 ((hmem false s).1 h₀.2)⟩
    exact ⟨fun h => key τ h 0, fun h => key 0 h τ⟩
  have hcol : ∀ {K : Type} [TopologicalSpace K] {W : Type} [TopologicalSpace W]
      (c : EuclideanHalfSpace 1 × K → W), Continuous c → ∀ p : K,
      Continuous fun τ : I => colScaled D.δ c (τ, p) := fun c hc p =>
    (continuous_colScaled D.δ hc).comp (continuous_id.prodMk continuous_const)
  have hlineA : ∀ k, D.IsLineSet (arc k) := fun k => by
    have hl := (isGluing_glueL_glueR f g).continuous_left
    have hr' := (isGluing_glueL_glueR f g).continuous_right
    have hr'' := (isGluing_glueL_glueR f' g).continuous_right
    refine ⟨⟨fun τ p => ?_, fun τ p => ?_, fun τ p => ?_⟩, fun τ p => ?_⟩
    · exact hline _ (hl.comp (hcol _ (continuous_inCollar f) p))
        (fun b t => (hlineF b).1.1 t p) k τ
    · exact hline _ (hl.comp (hcol _ (continuous_outCollar f) p))
        (fun b t => (hlineF b).1.2.1 t p) k τ
    · exact hline _ (hr'.comp (hcol _ (continuous_outCollar g) p))
        (fun b t => (hlineF b).1.2.2 t p) k τ
    · exact hline _ (D.c.continuous.comp (hr''.comp (hcol _ (continuous_inCollar g) p)))
        (fun b t => (hlineF b).2 t p) k τ
  -- the source lies over the halves
  have hsrc : ∀ b p, (D.src p).2 ∈ F' b ↔ p ∈ X b := fun b p => by
    rcases glue_cases (glue R f') (cylinder A) p with ⟨p, rfl⟩ | ⟨z, rfl⟩
    · refine Iff.trans ?_
        (glueL_mem_glueSet ((hR b).glue (hf' b)) (isRealSet_segmentSet (RA b)) p).symm
      rcases glue_cases R f' p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [D.src_left_mem_iff (hlineF b), glueL_mem_glueSet (hR b) (hf' b)]
        refine (glueL_mem_glueSet (hf b) (hg b) _).trans ((hr b _).symm.trans ?_)
        rw [D.r.apply_symm_apply]
      · rw [D.src_right_mem_iff (hlineF b), glueR_mem_glueSet (hR b) (hf' b), hkeep]
        exact glueL_mem_glueSet (hf' b) (hg b) q
    · rw [D.src_band_mem_iff (hlineF b), hkeep, glueR_mem_glueSet (hf' b) (hg b),
        (hg b).inCollar_mem]
      exact (glueR_mem_glueSet ((hR b).glue (hf' b)) (isRealSet_segmentSet (RA b)) z).symm
  have hend₁ : ∀ {Z : Set (glue f g).carrier}, D.IsLineSet Z → ∀ q : A.carrier,
      (D.src ((glue (glue R f') (cylinder A)).inCollar (halfLineMk 0, q))).2 ∈ Z ↔
        glueL f g (f.outCollar (halfLineMk 0, q)) ∈ Z := fun hZ q => by
    refine (D.src_left_mem_iff hZ _).trans ?_
    rw [← D.r_outCollar, D.r.symm_apply_apply]
  have hend₂ : ∀ {Z : Set (glue f g).carrier}, D.IsLineSet Z → ∀ q : A.carrier,
      (D.src ((glue (glue R f') (cylinder A)).outCollar (halfLineMk 0, q))).2 ∈ Z ↔
        D.c (glueR f' g (g.inCollar (halfLineMk 0, q))) ∈ Z := fun hZ q => by
    refine (D.src_band_mem_iff hZ _).trans ?_
    rw [cylinderDiffeomorph_outCollar_zero]
  -- the source and the sides lie in the frontier
  have hfront : ∀ z, D.IsFrontier z → z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ endsSet (glue f g) := by
    rintro z (h | h | ⟨q, h⟩ | ⟨q, h⟩)
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl ⟨q, h.symm⟩)),
      .inr (.inr (.inr ⟨q, h.symm⟩))]
  have hsrcc : Continuous fun p => (D.src p).2 := by
    refine continuous_snd.comp ((isGluing_glueL_glueR _ _).continuous_desc D.src_seam
      (D.continuous_slabBelow.comp (continuous_const.prodMk continuous_id)) ?_)
    have hb : Continuous Fold.bottomArm := Continuous.subtype_mk (by fun_prop) _
    exact D.continuous_foldTile.comp ((hb.comp (continuous_fst.comp
      (cylinderDiffeomorph A).continuous)).prodMk ((continuous_inCollar g).comp
      (continuous_const.prodMk (continuous_snd.comp (cylinderDiffeomorph A).continuous))))
  have hsrcR : ∀ k, ∀ p ∈ e k, (D.src p).2 ∈ arc k := fun k p hp => by
    refine hF.subset_arc ((hS.arc k).isConnected.isPreconnected.image _ hsrcc.continuousOn) ?_
      (mem_image_of_mem _ (he k)) ?_ (mem_image_of_mem _ hp)
    · rintro _ ⟨p', hp', rfl⟩
      obtain ⟨h₁, h₂⟩ := hS.meet.symm.subset (mem_iUnion.2 ⟨k, hp'⟩)
      exact ⟨(hsrc true p').2 h₁, (hsrc false p').2 h₂⟩
    · rw [D.src_left_mem_iff (hlineA k), ← D.r_inCollar, D.r.symm_apply_apply]
      exact harc k
  -- the target lies over the halves
  have htgt : ∀ b q, (D.tgt q).2 ∈ F' b ↔
      q ∈ glueSet (segmentSet (RA b)) (glueSet (Hg b) (Hg' b)) := fun b q => by
    have hcyl := isRealSet_segmentSet (RA b)
    have hgg := (hg b).glue (hg' b)
    rcases glue_cases (cylinder A) (glue g g') q with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · rw [D.tgt_band_mem_iff (hlineF b), glueL_mem_glueSet hcyl hgg]
      exact (glueL_mem_glueSet (hf b) (hg b) _).trans ((hf b).outCollar_mem _ _)
    · refine Iff.trans ?_ (glueR_mem_glueSet hcyl hgg w).symm
      rcases glue_cases g g' w with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [D.tgt_left_mem_iff (hlineF b), glueL_mem_glueSet (hg b) (hg' b)]
        exact glueR_mem_glueSet (hf b) (hg b) v
      · rw [D.tgt_right_mem_iff (hlineF b), hkeep, glueR_mem_glueSet (hf' b) (hg b),
          glueR_mem_glueSet (hg b) (hg' b), ← hrg, D.rg.apply_symm_apply]
  have hends := range_endsCollar_eq (glue (glue R f') (cylinder A))
  have : T2Space D.shape.carrier := inferInstanceAs (T2Space (I × (glue f g).carrier))
  refine (exists_isotopic_ofDiffeo_of_productHalves ha (Homeomorph.refl (I × (glue f g).carrier))
    (endsSet (glue f g)) X e F' arc hS.cover hS.meet (fun b => hends ▸ hS.disc b)
    (fun k => hends ▸ hS.arc k) hF.cover hF.meet hF.disjoint hF.disc hF.arc
    (fun p => hfront _ (D.isFrontier_src p)) ?_ hsrc ?_ ?_ ?_).imp
      fun p => Exists.imp fun h hh => ⟨hh.1, hh.2.1, fun b q => (hh.2.2 b q).trans (htgt b q)⟩
  · rintro ⟨u, q | q⟩
    exacts [hfront _ (D.isFrontier_inSide (u, q)), hfront _ (D.isFrontier_outSide (u, q))]
  · rintro b u (q | q)
    · exact ((D.inSide_mem_iff (hlineF b) (u, q)).trans (hend₁ (hlineF b) q).symm).trans
        (hsrc b _)
    · exact ((D.outSide_mem_iff (hlineF b) (u, q)).trans (hend₂ (hlineF b) q).symm).trans
        (hsrc b _)
  · exact hsrcR
  · rintro k u (q | q) hq
    · exact (D.inSide_mem_iff (hlineA k) (u, q)).2 ((hend₁ (hlineA k) q).1 (hsrcR k _ hq))
    · exact (D.outSide_mem_iff (hlineA k) (u, q)).2 ((hend₂ (hlineA k) q).1 (hsrcR k _ hq))

end BordismPresentation.Rigidity
