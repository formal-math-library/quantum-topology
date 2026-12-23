/-
The piecewise affine bijection of two triangulations relative to the boundary.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.AbsorbedCopy
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.CollarPairs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.DoubleWhitehead
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport

/-!
# The Hauptvermutung of 3-manifolds relative to the boundary

Two triangulations of a compact 3-manifold with a collar, equal on the boundary, are joined by a
piecewise affine bijection which is the identity of the boundary and, as a map of the manifold,
homotopic to the identity through maps keeping the boundary.  It is the bijection of the doubles
between the complements of the cores, with the shells absorbed.

## Main results

* `FieldTheoryResults.Orbifold.exists_plMap`: the bijection.
-/

open Set Function Topology AbstractSimplicialComplex TriangulationB
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary IsPiecewiseAffineOn
  IsPiecewiseAffineBijOn)
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X : Type} [TopologicalSpace X] {T S : TriangulationB X} {B : Set X}

/-- The retraction of a collar: the point below a point of the raised set. -/
theorem exists_retraction {ε : ℝ} (hε : 0 < ε)
    {G : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) × ℝ}
    {g : (Fin T.numVertices → ℝ) × ℝ → Fin T.numVertices → ℝ}
    (hG : IsPiecewiseAffineBijOn G T.complex.stdRealization (raisedSet T B ε))
    (hinv : InvOn G g (raisedSet T B ε) T.complex.stdRealization)
    (htop : ∀ z ∈ boundaryCoords T B, g (z, ε) = z) {O : Set X} (hBO : B ⊆ O)
    (hfix : ∀ y : T.complex.stdRealization, T.toHomeomorph y ∉ O → g (y.1, 0) = y.1) :
    ∃ k : C(X, X), (∀ (y : T.complex.stdRealization) (v : T.complex.stdRealization),
      (G y.1).1 = v.1 → k (T.toHomeomorph y) = T.toHomeomorph v) ∧
      (∀ x ∈ B, k x = x) ∧ (∀ x ∉ O, k x = x) ∧ MapsTo k O O := by
  have hmem : ∀ y : T.complex.stdRealization, (G y.1).1 ∈ T.complex.stdRealization := fun y =>
    ((mem_raisedSet hε.le).1 (hG.bijOn.mapsTo y.2)).1
  let k : C(X, X) := ⟨fun x => T.toHomeomorph ⟨_, hmem (T.toHomeomorph.symm x)⟩,
    T.toHomeomorph.continuous.comp (((continuous_fst.comp
      (continuousOn_iff_continuous_domRestrict.1 hG.isPiecewiseAffineOn.1)).comp
        T.toHomeomorph.symm.continuous).subtype_mk _)⟩
  have hk : ∀ (y v : T.complex.stdRealization), (G y.1).1 = v.1 →
      k (T.toHomeomorph y) = T.toHomeomorph v := fun y v h => by
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    show (G (T.toHomeomorph.symm (T.toHomeomorph y)).1).1 = v.1
    rw [T.toHomeomorph.symm_apply_apply, h]
  have hB : ∀ x ∈ B, k x = x := fun x hx => by
    obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
    refine hk y y ?_
    have hy := coe_mem_boundaryCoords.2 hx
    have h := hinv.1 (show (y.1, ε) ∈ raisedSet T B ε from
      (mem_raisedSet hε.le).2 ⟨y.2, hε.le, Or.inr ⟨hy, le_rfl⟩⟩)
    rw [htop _ hy] at h
    rw [h]
  have hbase : ∀ y : T.complex.stdRealization, T.toHomeomorph y ∉ O → G y.1 = (y.1, 0) :=
    fun y hy => by
      have h := hinv.1 (show (y.1, (0 : ℝ)) ∈ raisedSet T B ε from
        (mem_raisedSet hε.le).2 ⟨y.2, le_rfl, Or.inl rfl⟩)
      rwa [hfix y hy] at h
  refine ⟨k, hk, hB, fun x hx => ?_, fun x hx => by_contra fun hn => ?_⟩
  · obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
    exact hk y y (by rw [hbase y hx])
  · obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
    set v : T.complex.stdRealization := ⟨_, hmem y⟩
    rw [hk y v rfl] at hn
    obtain ⟨-, -, h0 | ⟨hv, -⟩⟩ := (mem_raisedSet hε.le).1 (hG.bijOn.mapsTo y.2)
    · have e : (G y.1) = (v.1, 0) := Prod.ext rfl h0
      have h := hinv.2 y.2
      rw [e, hfix v hn] at h
      exact hn ((Subtype.ext h : v = y) ▸ hx)
    · exact hn (hBO (coe_mem_boundaryCoords.1 (show v.1 ∈ boundaryCoords T B from hv)))

open Classical in
/-- **The Hauptvermutung relative to the boundary.**  Two triangulations equal on the boundary are
piecewise affinely the same by a bijection that is the identity of the boundary and homotopic to
the identity of the manifold through maps keeping the boundary. -/
theorem exists_plMap [Nonempty X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : B = manifoldBoundary 3 X)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 X)ᶜ)
    (D : BoundaryMatch T S B) {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    {c : C(Z × I, X)} (hc : Injective c) (hopen : IsOpen (c '' {p | p.2 < 1}))
    (hcB : c '' {p | p.2 = 0} = B) :
    ∃ (q : (Fin T.numVertices → ℝ) → Fin S.numVertices → ℝ)
      (cq : C(T.complex.stdRealization, S.complex.stdRealization)),
      IsPiecewiseAffineBijOn q T.complex.stdRealization S.complex.stdRealization ∧
        (∀ y, (cq y : Fin S.numVertices → ℝ) = q y.1) ∧
        (∀ y, T.toHomeomorph y ∈ B → cq y = S.toHomeomorph.symm (T.toHomeomorph y)) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, X)).HomotopicWith
          ((S.toHomeomorph : C(S.complex.stdRealization, X)).comp cq)
          fun f => ∀ y, T.toHomeomorph y ∈ B → f y ∈ B := by
  have := hX.t2Space
  obtain ⟨A⟩ := MixedDouble.nonempty D
  obtain ⟨A'⟩ := MixedDouble.nonempty D.diag
  set O := c '' {p : Z × I | (p.2 : ℝ) < 1 / 2}
  have hO : IsOpen O := isOpen_lowerHalf hc hopen
  have hBO : B ⊆ O := hcB ▸ image_mono fun p (hp : p.2 = 0) => by simp [hp]
  obtain ⟨εT, hεT, hpushT⟩ := exists_collarPush (T := T) hX hB hO hBO
  obtain ⟨εS, hεS, hpushS⟩ := exists_collarPush (T := S) hX hB hO hBO
  set ε := min εT εS
  have hε : 0 < ε := lt_min hεT hεS
  obtain ⟨gT, GT, -, hGT, hinvT, htopT, hfixT⟩ := hpushT ε hε (min_le_left _ _)
  obtain ⟨gS, GS, hgS, hGS, hinvS, htopS, hfixS⟩ := hpushS ε hε (min_le_right _ _)
  have hBc : ∀ R : TriangulationB X, IsClosed (boundaryCoords R B) := fun R =>
    ((isCompact_iff_compactSpace.2 R.complex.compactSpace_realization).isClosed
      |>.isClosedEmbedding_subtypeVal.isClosedMap) _
      ((hcB ▸ ((isClosed_eq continuous_snd continuous_const).isCompact.image
        c.continuous).isClosed : IsClosed B).preimage R.toHomeomorph.continuous)
  -- the core lies in the open second copy
  have hcoreS : ∀ y ∈ S.complex.stdRealization,
      (y, (0 : ℝ)) ∈ raisedSet S B ε ∧ gS (y, 0) ∈ S.complex.stdRealization ∧
        gS (y, 0) ∉ boundaryCoords S B := fun y hy => by
    have hm : (y, (0 : ℝ)) ∈ raisedSet S B ε :=
      (mem_raisedSet hε.le).2 ⟨hy, le_rfl, Or.inl rfl⟩
    refine ⟨hm, hgS.bijOn.mapsTo hm, fun hb => ?_⟩
    obtain ⟨w, hw, e⟩ := id hb
    have h := hgS.bijOn.injOn hm (show (w.1, ε) ∈ raisedSet S B ε from
      (mem_raisedSet hε.le).2 ⟨w.2, hε.le, Or.inr ⟨mem_image_of_mem _ hw, le_rfl⟩⟩)
      (by rw [htopS _ (mem_image_of_mem _ hw), e])
    exact hε.ne (congrArg Prod.snd h)
  let coreMap : S.complex.stdRealization → A.Space := fun y =>
    A.sndPoint ⟨_, (hcoreS y.1 y.2).2.1⟩
  have hcoreMap : Continuous coreMap :=
    A.isClosedEmbedding_sndPoint.continuous.comp (((continuousOn_iff_continuous_domRestrict.1
      hgS.isPiecewiseAffineOn.1).comp (((continuous_subtype_val.prodMk continuous_const).subtype_mk
        fun y => (hcoreS y.1 y.2).1))).subtype_mk _)
  have : CompactSpace S.complex.stdRealization := S.complex.compactSpace_realization
  obtain ⟨τ, ψ, h, H, hτ, hψ, hhsnd, hhfst, hτP, hH0, hH1, hHP⟩ :=
    A.exists_doubleMap hX hB μ A' (isCompact_range hcoreMap) (by
      rintro _ ⟨y, rfl⟩
      refine (A.heightFun_sndPoint _).1.lt_of_ne fun e => (hcoreS y.1 y.2).2.2 ?_
      exact coe_mem_boundaryCoords.2 ((A.heightFun_sndPoint _).2.1 e.symm))
  have hτcore : ∀ y : S.complex.stdRealization, τ (coreMap y).1 =
      extend A'.snd (gS (y.1, 0)) 0 := fun y => by
    rw [hτP _ (mem_range_self y), hhsnd]
    rfl
  -- the two copies with shells
  set M := A.absorbMap ε gS ∘ GT
  set M' := A'.absorbMap ε gS ∘ GS
  have hM := (A.absorbMap_spec hε (hBc T) hgS htopS).comp hGT
  have hM' := (A'.absorbMap_spec hε (hBc S) hgS htopS).comp hGS
  have hmap : τ '' (A.complex.stdRealization \ A.core gS ∪ A.coreEdge gS) =
      A'.complex.stdRealization \ A'.core gS ∪ A'.coreEdge gS := by
    have himg : ∀ Y, Y ⊆ S.complex.stdRealization →
        τ '' ((fun y => extend A.snd (gS (y, 0)) 0) '' Y) =
          (fun y => extend A'.snd (gS (y, 0)) 0) '' Y := fun Y hY => by
      rw [image_image]
      exact image_congr fun y hy => hτcore ⟨y, hY hy⟩
    have hsub : A.core gS ⊆ A.complex.stdRealization := by
      rintro _ ⟨y, hy, rfl⟩
      exact (A.sndPoint ⟨_, (hcoreS y hy).2.1⟩).2
    rw [image_union, hτ.bijOn.injOn.image_sdiff_subset hsub, hτ.bijOn.image_eq]
    simp only [MixedDouble.core, MixedDouble.coreEdge]
    rw [himg _ subset_rfl, himg (boundaryCoords S B) (Subtype.coe_image_subset _ _)]
  have hτ' : IsPiecewiseAffineBijOn τ (A.complex.stdRealization \ A.core gS ∪ A.coreEdge gS)
      (A'.complex.stdRealization \ A'.core gS ∪ A'.coreEdge gS) := by
    have hsub : A.complex.stdRealization \ A.core gS ∪ A.coreEdge gS ⊆
        A.complex.stdRealization := by
      refine union_subset sdiff_subset ((A.coreEdge_subset gS).trans ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact (A.sndPoint ⟨_, (hcoreS y hy).2.1⟩).2
    exact ⟨hτ.isPiecewiseAffineOn.mono hsub, hmap ▸ (hτ.bijOn.injOn.mono hsub).bijOn_image⟩
  set K := (⟨S.numVertices, S.complex, S.toHomeomorph⟩ : Canon.Triangulation X).geometricComplex
  have hKsp : K.space = S.complex.stdRealization :=
    Canon.Triangulation.space_geometricComplex _
  obtain ⟨N, hN, hNinv⟩ := Canon.Ends.exists_symm_space (L := K)
    (Canon.Triangulation.finite_faces_geometricComplex _) (f := M') (by rw [hKsp]; exact hM')
  rw [hKsp] at hN hNinv
  set q := N ∘ τ ∘ M
  have hq : IsPiecewiseAffineBijOn q T.complex.stdRealization S.complex.stdRealization :=
    hN.comp (hτ'.comp hM)
  let cq : C(T.complex.stdRealization, S.complex.stdRealization) :=
    ⟨fun y => ⟨q y.1, hq.bijOn.mapsTo y.2⟩,
      (continuousOn_iff_continuous_domRestrict.1 hq.isPiecewiseAffineOn.1).subtype_mk _⟩
  have hMq : ∀ y : T.complex.stdRealization, M' (cq y).1 = τ (M y.1) := fun y =>
    hNinv.2 (hτ'.bijOn.mapsTo (hM.bijOn.mapsTo y.2))
  -- on the boundary
  have hGtop : ∀ {R : TriangulationB X}
      {G : (Fin R.numVertices → ℝ) → (Fin R.numVertices → ℝ) × ℝ} {g},
      InvOn G g (raisedSet R B ε) R.complex.stdRealization →
      (∀ z ∈ boundaryCoords R B, g (z, ε) = z) →
      ∀ z ∈ boundaryCoords R B, G z = (z, ε) := fun {R G g} hinv htop z hz => by
    have h := hinv.1 (show (z, ε) ∈ raisedSet R B ε from (mem_raisedSet hε.le).2
      ⟨Subtype.coe_image_subset _ _ hz, hε.le, Or.inr ⟨hz, le_rfl⟩⟩)
    rwa [htop z hz] at h
  have hMB : ∀ (y : T.complex.stdRealization) (hy : T.toHomeomorph y ∈ B),
      M y.1 = (coreMap (S.toHomeomorph.symm (T.toHomeomorph y))).1 := fun y hy => by
    show A.absorbMap ε gS (GT y.1) = _
    rw [hGtop hinvT htopT _ (coe_mem_boundaryCoords.2 hy),
      A.absorbMap_wall htopS (coe_mem_boundaryCoords.2 hy), sub_self,
      MixedDouble.relabelCLM_boundary y hy]
    rfl
  have hqB : ∀ y, T.toHomeomorph y ∈ B → cq y = S.toHomeomorph.symm (T.toHomeomorph y) :=
    fun y hy => by
      set w := S.toHomeomorph.symm (T.toHomeomorph y)
      have hw : S.toHomeomorph w ∈ B := by rwa [S.toHomeomorph.apply_symm_apply]
      have hw' : M' w.1 = extend A'.snd (gS (w.1, 0)) 0 := by
        show A'.absorbMap ε gS (GS w.1) = _
        rw [hGtop hinvS htopS _ (coe_mem_boundaryCoords.2 hw),
          A'.absorbMap_wall htopS (coe_mem_boundaryCoords.2 hw), sub_self,
          MixedDouble.relabelCLM_boundary w hw, S.toHomeomorph.symm_apply_apply]
      refine Subtype.ext ?_
      show q y.1 = w.1
      simp only [q, comp_apply]
      rw [hMB y hy, hτcore, ← hw', hNinv.1 w.2]
  -- the retractions and the fold
  obtain ⟨kT, hkT, hkTB, hkTout, hkTin⟩ := exists_retraction hε hGT hinvT htopT hBO hfixT
  obtain ⟨kS, hkS, hkSB, hkSout, hkSin⟩ := exists_retraction hε hGS hinvS htopS hBO hfixS
  have hkid : ∀ k : C(X, X), (∀ x ∈ B, k x = x) → (∀ x ∉ O, k x = x) → MapsTo k O O →
      k.HomotopicWith (ContinuousMap.id X) fun f => MapsTo f B B := fun k h0 hout hin => by
    rw [← hcB] at h0 ⊢
    exact homotopicWith_id_of_collar hc hopen k (fun x hx => (h0 x hx).symm ▸ hx) hout hin
  obtain ⟨j₁, j₂, hu⟩ := A'.isGlued
  obtain ⟨fold, hfold₁, hfold₂⟩ : ∃ fold : C(A'.Space, X),
      (∀ x, fold (A'.fstPoint (S.toHomeomorph.symm x)) = x) ∧
        ∀ x, fold (A'.sndPoint (S.toHomeomorph.symm x)) = kS x := by
    let i₁ := A'.fstPoint ∘ S.toHomeomorph.symm
    let i₂ := A'.sndPoint ∘ S.toHomeomorph.symm
    let F : A'.Space → X := fun p => if hp : p ∈ range i₁ then hp.choose else
      if hp' : p ∈ range i₂ then kS hp'.choose else Classical.arbitrary X
    have h₁ : ∀ x, F (i₁ x) = x := fun x => by
      have hp : i₁ x ∈ range i₁ := mem_range_self x
      simp only [F, dif_pos hp]
      exact j₁.injective hp.choose_spec
    have h₂ : ∀ x, F (i₂ x) = kS x := fun x => by
      by_cases hp : i₂ x ∈ range i₁
      · obtain ⟨y, hy⟩ := hp
        obtain ⟨rfl, hyB⟩ := A'.fst_eq_snd_iff.1 hy
        rw [← hy, h₁, hkSB y hyB]
      · have hp' : i₂ x ∈ range i₂ := mem_range_self x
        simp only [F, dif_neg hp, dif_pos hp']
        rw [j₂.injective hp'.choose_spec]
    have hon : ∀ {j : X → A'.Space} {k : X → X}, IsClosedEmbedding j → Continuous k →
        (∀ x, F (j x) = k x) → ContinuousOn F (range j) := fun {j k} hj hk h => by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hk.comp hj.isEmbedding.toHomeomorph.symm.continuous).congr fun p => ?_
      obtain ⟨x, rfl⟩ := hj.isEmbedding.toHomeomorph.surjective p
      simp only [comp_apply, Homeomorph.symm_apply_apply]
      exact (h x).symm
    refine ⟨⟨F, ?_⟩, h₁, h₂⟩
    rw [← continuousOn_univ, ← hu]
    exact (hon j₁ continuous_id h₁).union_of_isClosed (hon j₂ kS.continuous h₂)
      j₁.isClosed_range j₂.isClosed_range
  -- the fold of the shelled second copy forgets the shell
  have hfoldS : ∀ w : S.complex.stdRealization, ∀ p : A'.Space, p.1 = M' w.1 →
      fold p = kS (S.toHomeomorph w) := fun w p hp => by
    obtain ⟨hv, -, h0 | ⟨hvB, hle⟩⟩ := (mem_raisedSet hε.le).1 (hGS.bijOn.mapsTo w.2)
    · rw [hkS w ⟨_, hv⟩ rfl,
        show p = A'.fstPoint (S.toHomeomorph.symm (S.toHomeomorph ⟨_, hv⟩)) from
          Subtype.ext (by
            rw [hp, S.toHomeomorph.symm_apply_apply]
            show A'.absorbMap ε gS (GS w.1) = _
            refine (congrArg (A'.absorbMap ε gS) (Prod.ext rfl h0 : GS w.1 = (_, 0))).trans ?_
            rw [A'.absorbMap_base]
            rfl), hfold₁]
    · obtain ⟨-, h0', -⟩ := (mem_raisedSet hε.le).1 (hGS.bijOn.mapsTo w.2)
      set v : S.complex.stdRealization := ⟨_, hv⟩
      have hvB' : S.toHomeomorph v ∈ B := coe_mem_boundaryCoords.1 (show v.1 ∈ _ from hvB)
      have hm : (v.1, ε - (GS w.1).2) ∈ raisedSet S B ε := (mem_raisedSet hε.le).2
        ⟨v.2, sub_nonneg.2 hle, Or.inr ⟨hvB, sub_le_self _ h0'⟩⟩
      set u : S.complex.stdRealization := ⟨_, hgS.bijOn.mapsTo hm⟩
      rw [hkS w v rfl, show p = A'.sndPoint (S.toHomeomorph.symm (S.toHomeomorph u)) from
          Subtype.ext (by
            rw [hp, S.toHomeomorph.symm_apply_apply]
            show A'.absorbMap ε gS (GS w.1) = _
            rw [show GS w.1 = (v.1, (GS w.1).2) from rfl, A'.absorbMap_wall htopS hvB,
              MixedDouble.relabelCLM_boundary v hvB', S.toHomeomorph.symm_apply_apply]
            rfl), hfold₂]
      have hu : (GS u.1).1 = v.1 := congrArg (fun x => x.1) (hinvS.1 hm :)
      exact hkS u v hu
  -- so does that of the first
  let P : C(T.complex.stdRealization, X) → Prop := fun f => ∀ y, T.toHomeomorph y ∈ B → f y ∈ B
  have hMmem : ∀ y : T.complex.stdRealization, M y.1 ∈ A.complex.stdRealization := fun y => by
    rcases hM.bijOn.mapsTo y.2 with h | ⟨w, hw, e⟩
    · exact h.1
    · show M y.1 ∈ _
      rw [show M y.1 = _ from e.symm]
      exact (A.sndPoint ⟨_, (hcoreS w (Subtype.coe_image_subset _ _ hw)).2.1⟩).2
  let cM : C(T.complex.stdRealization, A.Space) := ⟨fun y => ⟨_, hMmem y⟩,
    (continuousOn_iff_continuous_domRestrict.1 hM.isPiecewiseAffineOn.1).subtype_mk _⟩
  have hfoldT : ∀ y, fold (h (cM y)) = ψ (kT (T.toHomeomorph y)) := fun y => by
    obtain ⟨hv, h0', h0 | ⟨hvB, hle⟩⟩ := (mem_raisedSet hε.le).1 (hGT.bijOn.mapsTo y.2)
    · rw [hkT y ⟨_, hv⟩ rfl, show cM y =
          A.fstPoint (T.toHomeomorph.symm (T.toHomeomorph ⟨_, hv⟩)) from Subtype.ext (by
            rw [T.toHomeomorph.symm_apply_apply]
            show A.absorbMap ε gS (GT y.1) = _
            refine (congrArg (A.absorbMap ε gS) (Prod.ext rfl h0 : GT y.1 = (_, 0))).trans ?_
            rw [A.absorbMap_base]
            rfl), hhfst, hfold₁]
    · set v : T.complex.stdRealization := ⟨_, hv⟩
      have hvB' : T.toHomeomorph v ∈ B := coe_mem_boundaryCoords.1 (show v.1 ∈ _ from hvB)
      set v' := S.toHomeomorph.symm (T.toHomeomorph v)
      have hv' : S.toHomeomorph v' ∈ B := by rwa [S.toHomeomorph.apply_symm_apply]
      have hm : (v'.1, ε - (GT y.1).2) ∈ raisedSet S B ε := (mem_raisedSet hε.le).2
        ⟨v'.2, sub_nonneg.2 hle, Or.inr ⟨coe_mem_boundaryCoords.2 hv', sub_le_self _ h0'⟩⟩
      set u : S.complex.stdRealization := ⟨_, hgS.bijOn.mapsTo hm⟩
      obtain ⟨Fψ⟩ := hψ
      have hψB : ψ (T.toHomeomorph v) = T.toHomeomorph v := by
        have h1 := Fψ.apply_one (T.toHomeomorph v)
        rw [Fψ.eq_fst 1 hvB'] at h1
        simpa using h1
      rw [hkT y v rfl, hψB, show cM y = A.sndPoint u from Subtype.ext (by
            show A.absorbMap ε gS (GT y.1) = _
            rw [show GT y.1 = (v.1, (GT y.1).2) from rfl, A.absorbMap_wall htopS hvB,
              MixedDouble.relabelCLM_boundary v hvB']
            rfl), hhsnd, ← S.toHomeomorph.symm_apply_apply u, hfold₂,
        hkS u v' (congrArg Prod.fst (hinvS.1 hm)), S.toHomeomorph.apply_symm_apply]
  have hmiddle : ((ψ : C(X, X)).comp (kT.comp (T.toHomeomorph : C(_, X)))).HomotopicWith
      (kS.comp ((S.toHomeomorph : C(_, X)).comp cq)) P := by
    refine ⟨{
      toFun := fun p => fold (H (p.1, cM p.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun y => ?_
      map_one_left := fun y => ?_
      prop' := fun t y hy => ?_ }⟩
    · show fold (H (0, cM y)) = _
      rw [hH0]
      exact hfoldT y
    · exact hfoldS (cq y) _ ((hH1 (cM y)).trans (hMq y).symm)
    · show fold (H (t, cM y)) ∈ B
      have e : cM y = coreMap (S.toHomeomorph.symm (T.toHomeomorph y)) := Subtype.ext (hMB y hy)
      rw [hHP t _ (e ▸ mem_range_self _), hfoldT y, hkTB _ hy]
      obtain ⟨Fψ⟩ := hψ
      have h1 := Fψ.apply_one (T.toHomeomorph y)
      rw [Fψ.eq_fst 1 hy] at h1
      simpa using h1.symm ▸ hy
  -- assemble
  have hpost : ∀ {k k' : C(X, X)} (f : C(T.complex.stdRealization, X)), P f →
      k.HomotopicWith k' (fun m => MapsTo m B B) → (k.comp f).HomotopicWith (k'.comp f) P :=
    fun {k k'} f hf ⟨G⟩ => ⟨{
      toFun := fun p => G (p.1, f p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun y => G.apply_zero _
      map_one_left := fun y => G.apply_one _
      prop' := fun t y hy => G.prop' t (hf y hy) }⟩
  have hψid : (ψ : C(X, X)).HomotopicWith (ContinuousMap.id X) fun m => MapsTo m B B := by
    obtain ⟨Fψ⟩ := hψ
    exact ⟨⟨Fψ.toHomotopy, fun t x hx => by
      show Fψ (t, x) ∈ B
      have h1 := (Fψ.eq_fst t hx).trans ((Fψ.eq_fst 1 hx).symm.trans (Fψ.apply_one x))
      rw [h1]
      exact hx⟩⟩
  have hTP : P (T.toHomeomorph : C(_, X)) := fun y hy => hy
  have hkTP : P (kT.comp (T.toHomeomorph : C(_, X))) := fun y hy => by
    show kT (T.toHomeomorph y) ∈ B
    rwa [hkTB _ hy]
  have hqP : P ((S.toHomeomorph : C(_, X)).comp cq) := fun y hy => by
    show S.toHomeomorph (cq y) ∈ B
    rwa [hqB y hy, S.toHomeomorph.apply_symm_apply]
  refine ⟨q, cq, hq, fun y => rfl, hqB, ?_⟩
  refine (hpost _ hTP (hkid kT hkTB hkTout hkTin)).symm.trans ?_
  refine (hpost _ hkTP hψid).symm.trans ?_
  exact hmiddle.trans (hpost _ hqP (hkid kS hkSB hkSout hkSin))

end FieldTheoryResults.Orbifold
