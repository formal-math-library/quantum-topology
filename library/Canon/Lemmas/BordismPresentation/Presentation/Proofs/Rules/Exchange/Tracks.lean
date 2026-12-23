/-
Maps to the two faces of a class of two-bordisms which are homotopic in it.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Slab
import Canon.Lemmas.BordismPresentation.Generation.Translation.Laws
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitLeft
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitRight
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Tracks in classes of two-bordisms

A class tracks a map to its source by a map to its target when the two are homotopic in a bordism
of the class.  Identities track every map by itself, horizontal composites what their factors
track, and composites with mapping cylinders the same maps moved.  For bordisms of surfaces a
tracked circle is carried.

## Main definitions

* `BordismPresentation.Tracks a i j`: the relation.

## Main results

* `Tracks.hglue_left`, `Tracks.hglue_right`, `Tracks.ofDiffeo_vcomp`, `Tracks.vcomp_ofDiffeo`,
  `Tracks.timeReverse`, `tracks_id`: the operations.
* `exists_homotopy_rightUnit`, `exists_homotopy_leftUnit`, `Tracks.homotopy_target`,
  `Tracks.homotopy_source`: a cylinder glued on and taken off again moves maps only by a homotopy.
* `Tracks.carried`: circles are carried.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation

open Generation Surgery

private theorem coord_zero_lt {r : ℝ} (hr : 0 < r) : (halfLineMk 0).1 0 < r := by
  show Manifold.halfLineCoord (halfLineMk 0) < r
  rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The maps `i` to the source and `j` to the target are homotopic in a bordism of the class. -/
def Tracks (a : Class S T) (i : X → S.carrier) (j : X → T.carrier) : Prop :=
  ∃ (V : TwoBordism S T) (F : X × I → V.carrier), Class.mk V = a ∧ Continuous F ∧
    (∀ x, F (x, 0) = V.sourceCollar (halfLineMk 0, i x)) ∧
      ∀ x, F (x, 1) = V.targetCollar (halfLineMk 0, j x)

variable {a : Class S T} {i : X → S.carrier} {j : X → T.carrier}

/-- Tracked maps composed with a continuous one are tracked. -/
theorem Tracks.comp (h : Tracks a i j) {g : Y → X} (hg : Continuous g) :
    Tracks a (i ∘ g) (j ∘ g) :=
  let ⟨V, F, e, hF, h₀, h₁⟩ := h
  ⟨V, fun q => F (g q.1, q.2), e, hF.comp (hg.prodMap continuous_id), fun _ => h₀ _,
    fun _ => h₁ _⟩

/-- Tracking depends only on the values of the maps. -/
theorem Tracks.congr (h : Tracks a i j) {i' : X → S.carrier} {j' : X → T.carrier}
    (hi : ∀ x, i' x = i x) (hj : ∀ x, j' x = j x) : Tracks a i' j' :=
  funext hi ▸ funext hj ▸ h

/-- An identity class tracks a map by itself. -/
theorem tracks_id {f : X → S.carrier} (hf : Continuous f) : Tracks (Class.id S) f f := by
  refine ⟨TwoBordism.cylinder S, fun q => (q.2, f q.1), rfl,
    continuous_snd.prodMk (hf.comp continuous_fst), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) rfl
    show (0 : ℝ) = ((cylinderInCollar S.carrier (halfLineMk 0, f x)).1 : ℝ)
    rw [cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp [collarProfile]
  · refine Prod.ext (Subtype.ext ?_) rfl
    show (1 : ℝ) = ((cylinderOutCollar S.carrier (halfLineMk 0, f x)).1 : ℝ)
    rw [cylinderOutCollar_fst]
    simp [collarProfile]

/-- A bordism of the class shows what the class tracks. -/
theorem Tracks.mem_rep (h : Tracks a i j) {V : TwoBordism S T} (e : Class.mk V = a) :
    ∃ F : X × I → V.carrier, Continuous F ∧
      (∀ x, F (x, 0) = V.sourceCollar (halfLineMk 0, i x)) ∧
        ∀ x, F (x, 1) = V.targetCollar (halfLineMk 0, j x) := by
  obtain ⟨V', F, e', hF, h₀, h₁⟩ := h
  obtain ⟨ψ, -, ε, hε, hs, ht, -, -⟩ := Class.mk_eq_mk_iff.1 (e'.trans e.symm)
  exact ⟨ψ ∘ F, ψ.continuous.comp hF, fun x => (congrArg ψ (h₀ x)).trans (hs _ (coord_zero_lt hε)),
    fun x => (congrArg ψ (h₁ x)).trans (ht _ (coord_zero_lt hε))⟩

/-- The first factor of a horizontal composite. -/
theorem Tracks.hglue_left (h : Tracks a i j) (b : Class S' T') :
    Tracks (Class.hglue a b) (fun x => glueL S S' (i x)) fun x => glueL T T' (j x) := by
  obtain ⟨W, W', Z, k, k', hW, -, hZ', hZ⟩ := Class.isHComp_hglue a b
  obtain ⟨F, hF, h₀, h₁⟩ := h.mem_rep hW
  obtain ⟨-, -, ⟨⟨hk, -⟩, -⟩, -, -, ⟨ε₁, hε₁, hsrc⟩, ε₂, hε₂, htar⟩ := hZ
  exact ⟨Z, k ∘ F, hZ', hk.comp hF,
    fun x => (congrArg k (h₀ x)).trans ((hsrc _ (coord_zero_lt hε₁)).1 _),
    fun x => (congrArg k (h₁ x)).trans ((htar _ (coord_zero_lt hε₂)).1 _)⟩

/-- The second factor of a horizontal composite. -/
theorem Tracks.hglue_right {b : Class S' T'} {i' : X → S'.carrier} {j' : X → T'.carrier}
    (h : Tracks b i' j') (a : Class S T) :
    Tracks (Class.hglue a b) (fun x => glueR S S' (i' x)) fun x => glueR T T' (j' x) := by
  obtain ⟨W, W', Z, k, k', -, hW', hZ', hZ⟩ := Class.isHComp_hglue a b
  obtain ⟨F, hF, h₀, h₁⟩ := h.mem_rep hW'
  obtain ⟨-, -, ⟨⟨-, hk⟩, -⟩, -, -, ⟨ε₁, hε₁, hsrc⟩, ε₂, hε₂, htar⟩ := hZ
  exact ⟨Z, k' ∘ F, hZ', hk.comp hF,
    fun x => (congrArg k' (h₀ x)).trans ((hsrc _ (coord_zero_lt hε₁)).2 _),
    fun x => (congrArg k' (h₁ x)).trans ((htar _ (coord_zero_lt hε₂)).2 _)⟩

/-- A mapping cylinder first moves the maps to the source. -/
theorem Tracks.ofDiffeo_vcomp {R : BordismB M N} {p : CollarDiffeo R S} {i' : X → R.carrier}
    (h : Tracks a (fun x => p (i' x)) j) :
    Tracks (Class.vcomp (Class.ofDiffeo p) a) i' j := by
  obtain ⟨V, F, rfl, hF, h₀, h₁⟩ := h
  exact ⟨V.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar, F,
    Class.mk_relabelSource V p, hF, h₀, h₁⟩

/-- A mapping cylinder afterwards moves the maps to the target. -/
theorem Tracks.vcomp_ofDiffeo (h : Tracks a i j) {U : BordismB M N} (q : CollarDiffeo T U) :
    Tracks (Class.vcomp a (Class.ofDiffeo q)) i fun x => q (j x) := by
  obtain ⟨V, F, rfl, hF, h₀, h₁⟩ := h
  refine ⟨V.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar, F,
    Class.mk_relabelTarget V q, hF, h₀, fun x => (h₁ x).trans ?_⟩
  exact congrArg (fun z => V.targetCollar (halfLineMk 0, z))
    (q.toDiffeomorph.symm_apply_apply (j x)).symm

/-- The reversed class tracks backwards. -/
theorem Tracks.timeReverse (h : Tracks a i j) : Tracks (classTimeReverse a) j i := by
  obtain ⟨V, F, rfl, hF, h₀, h₁⟩ := h
  refine ⟨BordismPresentation.timeReverse V, fun q => F (q.1, σ q.2), (classTimeReverse_mk V).symm,
    hF.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)),
    fun x => ?_, fun x => ?_⟩
  · show F (x, σ 0) = _
    rw [unitInterval.symm_zero]
    exact h₁ x
  · show F (x, σ 1) = _
    rw [unitInterval.symm_one]
    exact h₀ x

/-- A map to the target may be moved by a homotopy. -/
theorem Tracks.homotopy_target (h : Tracks a i j) {G : X × I → T.carrier} (hG : Continuous G)
    (h1 : ∀ x, G (x, 0) = j x) : Tracks a i fun x => G (x, 1) := by
  obtain ⟨V, F, e, hF, h₀, h₁⟩ := h
  let H : X × I → V.carrier := fun q => V.targetCollar (halfLineMk 0, G q)
  have hH : Continuous H := V.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
    (continuous_const.prodMk hG)
  let f₀ : C(X, V.carrier) := ⟨fun x => F (x, 0), hF.comp (continuous_id.prodMk continuous_const)⟩
  let f₁ : C(X, V.carrier) := ⟨fun x => F (x, 1), hF.comp (continuous_id.prodMk continuous_const)⟩
  let f₂ : C(X, V.carrier) := ⟨fun x => H (x, 1), hH.comp (continuous_id.prodMk continuous_const)⟩
  let A : f₀.Homotopy f₁ :=
    ⟨⟨fun q => F (q.2, q.1), hF.comp continuous_swap⟩, fun _ => rfl, fun _ => rfl⟩
  let B : f₁.Homotopy f₂ := ⟨⟨fun q => H (q.2, q.1), hH.comp continuous_swap⟩,
    fun x => (congrArg (fun z => V.targetCollar (halfLineMk 0, z)) (h1 x)).trans (h₁ x).symm,
    fun _ => rfl⟩
  exact ⟨V, fun q => A.trans B (q.2, q.1), e, (A.trans B).continuous.comp continuous_swap,
    fun x => ((A.trans B).apply_zero x).trans (h₀ x), fun x => (A.trans B).apply_one x⟩

/-- Twists of a collar by functions which vary continuously and are fixed far out vary
continuously. -/
theorem continuous_collarTwist_family {W N : Type*} [TopologicalSpace W] [TopologicalSpace N]
    [T2Space W] [CompactSpace N] {c : EuclideanHalfSpace 1 × N → W} (hc : IsOpenEmbedding c)
    {φ : I → ℝ → ℝ} (hφ : Continuous fun q : I × ℝ => φ q.1 q.2) {R : ℝ}
    (hR : ∀ s t, R ≤ t → φ s t = t) :
    Continuous fun q : W × I => Manifold.collarTwist c (φ q.2) q.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨w, s⟩ => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨z, rfl⟩ := hw
    have h : Continuous ((fun q : W × I => Manifold.collarTwist c (φ q.2) q.1) ∘
        Prod.map c id) := by
      refine Continuous.congr (hc.continuous.comp (((Manifold.continuous_halfLineMk.comp
        (hφ.comp (continuous_snd.prodMk (Manifold.continuous_halfLineCoord.comp
          (continuous_fst.comp continuous_fst))))).prodMk (continuous_snd.comp continuous_fst)) :
            Continuous fun q : (EuclideanHalfSpace 1 × N) × I =>
              (halfLineMk (φ q.2 (Manifold.halfLineCoord q.1.1)), q.1.2))) fun q => ?_
      exact (Manifold.collarTwist_apply hc.injective (φ q.2) q.1).symm
    exact (hc.prodMap IsOpenEmbedding.id).continuousAt_iff.1 (h.continuousAt (x := (z, s)))
  · have hcl : IsClosed (c '' {q | Manifold.halfLineCoord q.1 ≤ R}) := by
      rw [show {q : EuclideanHalfSpace 1 × N | Manifold.halfLineCoord q.1 ≤ R} =
          {p : EuclideanHalfSpace 1 | Manifold.halfLineCoord p ≤ R} ×ˢ univ from by ext; simp]
      exact (((Manifold.isCompact_halfLineCoord_le R).prod isCompact_univ).image
        hc.continuous).isClosed
    refine continuousAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_fst).mem_nhds
      (x := ((w, s) : W × I)) fun ⟨q, _, e⟩ => hw ⟨q, e⟩] with q hq
    exact Manifold.collarTwist_of_notMem_image hc.injective (hR q.2) hq

/-- The squeeze along a shrunk collar is the end of a homotopy from the identity. -/
theorem exists_homotopy_shrunkCollar {W N : Type*} [TopologicalSpace W] [TopologicalSpace N]
    [T2Space W] [CompactSpace N] {c : EuclideanHalfSpace 1 × N → W} (hci : Injective c) {δ : ℝ}
    (hc : IsOpenEmbedding (Manifold.shrunkCollar c δ)) (hδ : 0 < δ) :
    ∃ G : W × I → W, Continuous G ∧ (∀ w, G (w, 0) = w) ∧
      ∀ w, G (w, 1) = Manifold.collarTwist (Manifold.shrunkCollar c δ)
        Unoriented.BordismB.stdShift w := by
  let φ : I → ℝ → ℝ := fun s t =>
    (1 - (s : ℝ)) * t + (s : ℝ) * Unoriented.BordismB.stdShift t
  have hφ : Continuous fun q : I × ℝ => φ q.1 q.2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (Unoriented.BordismB.stdShift.continuous.comp continuous_snd))
  have hfix : ∀ s t, 1 + 2 ≤ t → φ s t = t := fun s t ht => by
    simp only [φ, Unoriented.BordismB.stdShift_of_le' t ht]
    ring
  have hinj := Manifold.injective_shrunkCollar hci hδ
  refine ⟨fun q => Manifold.collarTwist (Manifold.shrunkCollar c δ) (φ q.2) q.1,
    continuous_collarTwist_family hc hφ hfix, fun w => ?_, fun w => ?_⟩
  · show Manifold.collarTwist _ (φ 0) w = w
    rw [show φ 0 = id from funext fun t => by simp [φ], Manifold.collarTwist_id hinj]
    rfl
  · show Manifold.collarTwist _ (φ 1) w = _
    rw [show φ 1 = ⇑Unoriented.BordismB.stdShift from funext fun t => by simp [φ]]

/-- **A bordism with a cylinder glued on and squeezed back is moved by a homotopy of itself.** -/
theorem exists_homotopy_rightUnit (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : W.carrier × I → W.carrier, Continuous G ∧ (∀ w, G (w, 0) = w) ∧
      ∀ w, G (w, 1) = rightUnitDiffeo W δ hδ (glueL W (BordismB.cylinder N) w) := by
  obtain ⟨G, hG, h₀, h₁⟩ := exists_homotopy_shrunkCollar (c := W.outCollar) W.injective_outCollar
    ((Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ
      ).isLocalHomeomorph.isOpenEmbedding_of_injective
        (Manifold.injective_shrunkCollar W.injective_outCollar hδ)) hδ
  exact ⟨G, hG, h₀, fun w => (h₁ w).trans (rightUnitDiffeo_glueL W hδ w).symm⟩

/-- **A bordism with a cylinder glued before it and squeezed back is moved by a homotopy of
itself.** -/
theorem exists_homotopy_leftUnit (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : W.carrier × I → W.carrier, Continuous G ∧ (∀ w, G (w, 0) = w) ∧
      ∀ w, G (w, 1) = leftUnitDiffeo W δ hδ (glueR (BordismB.cylinder M) W w) := by
  obtain ⟨G, hG, h₀, h₁⟩ := exists_homotopy_shrunkCollar (c := W.inCollar) W.injective_inCollar
    ((Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ
      ).isLocalHomeomorph.isOpenEmbedding_of_injective
        (Manifold.injective_shrunkCollar W.injective_inCollar hδ)) hδ
  exact ⟨G, hG, h₀, fun w => (h₁ w).trans (leftUnitDiffeo_glueR W hδ w).symm⟩

/-- A map to the source may be moved by a homotopy. -/
theorem Tracks.homotopy_source (h : Tracks a i j) {G : X × I → S.carrier} (hG : Continuous G)
    (h1 : ∀ x, G (x, 0) = i x) : Tracks a (fun x => G (x, 1)) j := by
  obtain ⟨V, F, e, hF, h₀, h₁⟩ := h
  let H : X × I → V.carrier := fun q => V.sourceCollar (halfLineMk 0, G q)
  have hH : Continuous H := V.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp
    (continuous_const.prodMk hG)
  let f₀ : C(X, V.carrier) := ⟨fun x => F (x, 0), hF.comp (continuous_id.prodMk continuous_const)⟩
  let f₁ : C(X, V.carrier) := ⟨fun x => F (x, 1), hF.comp (continuous_id.prodMk continuous_const)⟩
  let f₂ : C(X, V.carrier) := ⟨fun x => H (x, 1), hH.comp (continuous_id.prodMk continuous_const)⟩
  let A : f₀.Homotopy f₁ :=
    ⟨⟨fun q => F (q.2, q.1), hF.comp continuous_swap⟩, fun _ => rfl, fun _ => rfl⟩
  let B : f₀.Homotopy f₂ := ⟨⟨fun q => H (q.2, q.1), hH.comp continuous_swap⟩,
    fun x => (congrArg (fun z => V.sourceCollar (halfLineMk 0, z)) (h1 x)).trans (h₀ x).symm,
    fun _ => rfl⟩
  exact ⟨V, fun q => B.symm.trans A (q.2, q.1), e,
    (B.symm.trans A).continuous.comp continuous_swap,
    fun x => (B.symm.trans A).apply_zero x,
    fun x => ((B.symm.trans A).apply_one x).trans (h₁ x)⟩

section Surfaces

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S T : BordismB M N}

/-- **Tracked circles are carried.** -/
theorem Tracks.carried {x : toSurface S ⟶ toSurface T} {i : Circle → S.carrier}
    {j : Circle → T.carrier} (h : Tracks (toClass x) i j) {γ : C(Circle, (toSurface S).carrier)}
    {δ : C(Circle, (toSurface T).carrier)} (hγ : ∀ u, γ u = surfaceEquiv S (i u))
    (hδ : ∀ u, δ u = surfaceEquiv T (j u)) : Carried x (some γ) (some δ) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep x
  obtain ⟨F, hF, h₀, h₁⟩ := h.mem_rep (toClass_mk W).symm
  refine .some ⟨W, rfl, .inl ⟨⟨⟨fun q => (twoCarrierEquiv W).symm (F (q.2, q.1)),
    (twoCarrierEquiv W).symm.continuous.comp (hF.comp continuous_swap)⟩, fun u => ?_,
    fun u => ?_⟩⟩⟩
  · show (twoCarrierEquiv W).symm (F (u, 0)) = W.inEnd (γ u)
    rw [h₀, hγ]
    show (twoCarrierEquiv W).symm (twoCarrierEquiv W
      (W.inCollar (collarEquiv S (halfLineMk 0, i u)))) = _
    rw [Diffeomorph.symm_apply_apply]
    rfl
  · show (twoCarrierEquiv W).symm (F (u, 1)) = W.outEnd (δ u)
    rw [h₁, hδ]
    show (twoCarrierEquiv W).symm (twoCarrierEquiv W
      (W.outCollar (collarEquiv T (halfLineMk 0, j u)))) = _
    rw [Diffeomorph.symm_apply_apply]
    rfl

end Surfaces

end BordismPresentation
