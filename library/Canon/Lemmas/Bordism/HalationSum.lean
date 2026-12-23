import Canon.Lemmas.Bordism.HalationMap
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphImmersion
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Disjoint unions of halations

## Main definitions

* `OpenManifold`: manifolds of a fixed dimension without boundary, with their disjoint unions,
  charted over `ℝᵏ`.
* `sumHalationOf`: the disjoint union of two halations.

## Main results

* `exists_coorientation_sum`: coorientations of two halations make one of their disjoint union.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

/-- What holds at the values of a local diffeomorphism near a point holds near its value there. -/
theorem eventually_of_isLocalDiffeomorphAt {E E' H H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {n : WithTop ℕ∞} {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J n f x) {P : N → Prop}
    (hP : ∀ᶠ y in 𝓝 x, P (f y)) : ∀ᶠ z in 𝓝 (f x), P z := by
  have hc := hf.localInverse_contMDiffAt.continuousAt
  rw [ContinuousAt, hf.localInverse_left_inv hf.localInverse_mem_target] at hc
  filter_upwards [hf.localInverse_eventuallyEq_right, hc.eventually hP] with z hz hz'
  rwa [← id_eq (a := z), ← hz]

variable {k k' : ℕ} {X Y W : SmoothManifoldCat} {M M' : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [IsManifold (𝓡 k) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin k')) M'] [IsManifold (𝓡 k') ∞ M'] {g : M → M'}

/-- An immersion, read in manifolds over `ℝᵏ` and `ℝᵏ'` that are locally diffeomorphic to its source
and target, has the normal form with complement `ℝᵏ'⁻ᵏ`. -/
theorem isImmersionAtOfComplement_euclidean {f : X.M → Y.M} {a : M → X.M} {b : M' → Y.M} {x : M}
    (hf : IsImmersionAt X.I Y.I ∞ f (a x)) (ha : IsLocalDiffeomorphAt (𝓡 k) X.I ∞ a x)
    (hb : IsLocalDiffeomorphAt (𝓡 k') Y.I ∞ b (g x)) (hg : ContinuousAt g x)
    (hab : ∀ᶠ y in 𝓝 x, b (g y) = f (a y)) :
    IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin (k' - k))) (𝓡 k) (𝓡 k') ∞ g x := by
  obtain ⟨F, _, _, hf⟩ := hf
  let A : EuclideanSpace ℝ (Fin k) ≃L[ℝ] X.E := ha.mfderivToContinuousLinearEquiv (by simp)
  let B : EuclideanSpace ℝ (Fin k') ≃L[ℝ] Y.E := hb.mfderivToContinuousLinearEquiv (by simp)
  have h := isImmersionAtOfComplement_of_comp_eq (by simp) hf ha hb hg hab A.symm B.symm
  let e := h.equiv
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin k) × F) :=
    e.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) F)
      LinearMap.snd_surjective
  have hr := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hr
  exact h.trans_F (.ofFinrankEq (by simp; omega))

/-- A map `g` has the normal form of an immersion where it is an immersion `f` between open pieces
`ι`, `κ` of its source and target. -/
theorem isImmersionAtOfComplement_of_pieces {f : X.M → W.M} {v : W.M → Y.M} {ι : X.M → M}
    {κ : W.M → M'} {x : X.M} (hf : IsImmersionAt X.I Y.I ∞ (v ∘ f) x) (hfc : ContinuousAt f x)
    (hv : IsLocalDiffeomorphAt W.I Y.I ∞ v (f x)) (hι : IsLocalDiffeomorphAt X.I (𝓡 k) ∞ ι x)
    (hκ : IsLocalDiffeomorphAt W.I (𝓡 k') ∞ κ (f x)) (hg : ∀ y, g (ι y) = κ (f y)) :
    IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin (k' - k))) (𝓡 k) (𝓡 k') ∞ g (ι x) := by
  have hιx := hι.localInverse_left_inv hι.localInverse_mem_target
  have hκx := hκ.localInverse_left_inv hκ.localInverse_mem_target
  refine isImmersionAtOfComplement_euclidean (f := v ∘ f) (a := hι.localInverse)
    (b := v ∘ hκ.localInverse) (hιx.symm ▸ hf) hι.localInverse_isLocalDiffeomorphAt ?_ ?_
    (eventually_of_isLocalDiffeomorphAt hι ?_)
  · rw [hg]
    exact hκ.localInverse_isLocalDiffeomorphAt.comp Y.I Y.M (hκx.symm ▸ hv)
  · have hc := (hκ.contMDiffAt.continuousAt.comp hfc).comp_of_eq
      hι.localInverse_contMDiffAt.continuousAt hιx
    exact hc.congr (eventually_of_isLocalDiffeomorphAt hι
      (hι.localInverse_eventuallyEq_left.mono fun y hy => by simp_all))
  · filter_upwards [hι.localInverse_eventuallyEq_left,
      hfc.eventually hκ.localInverse_eventuallyEq_left] with y hy hy'
    simp_all

/-- A manifold of dimension `k` without boundary. -/
structure OpenManifold (k : ℕ) where
  toCat : SmoothManifoldCat
  finrank_eq : finrank ℝ toCat.E = k
  isInteriorPoint : ∀ z : toCat.M, toCat.I.IsInteriorPoint z

namespace OpenManifold

/-- The model space of a manifold, read in `ℝᵏ` at the interior points. -/
def model (Z : OpenManifold k) : OpenPartialHomeomorph Z.toCat.H (EuclideanSpace ℝ (Fin k)) :=
  modelMap Z.toCat.I (𝓡 k) (.ofFinrankEq (Z.finrank_eq.trans finrank_euclideanSpace_fin.symm)) 0

/-- The charts of `Z` take values where its model space is read in `ℝᵏ`. -/
theorem chartAt_mem_source_model (Z : OpenManifold k) (z : Z.toCat.M) :
    chartAt Z.toCat.H z z ∈ Z.model.source :=
  ⟨Z.isInteriorPoint z, by simp⟩

/-- The manifold `Z`, charted over `ℝᵏ`. -/
abbrev Euclidean (Z : OpenManifold k) : Type :=
  ModelChange Z.model Z.toCat.M Z.chartAt_mem_source_model

instance (Z : OpenManifold k) : IsManifold (𝓡 k) ∞ Z.Euclidean :=
  ModelChange.isManifold Z.toCat.I (𝓡 k) (contMDiffOn_modelMap _ _ _)
    (contMDiffOn_modelMap_symm _ _ _) Z.toCat.M _

/-- The identity of `Z`, from its own charts to those over `ℝᵏ`. -/
def toEuclidean (Z : OpenManifold k) :
    Diffeomorph Z.toCat.I (𝓡 k) Z.toCat.M Z.Euclidean ∞ :=
  ModelChange.diffeomorph Z.toCat.I (𝓡 k) (contMDiffOn_modelMap _ _ _)
    (contMDiffOn_modelMap_symm _ _ _) Z.toCat.M Z.chartAt_mem_source_model

/-- The disjoint union of two manifolds without boundary, charted over `ℝᵏ`. -/
def sum (Z Z' : OpenManifold k) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin k)
  H := EuclideanSpace ℝ (Fin k)
  I := 𝓡 k
  M := Z.Euclidean ⊕ Z'.Euclidean

variable (Z Z' : OpenManifold k)

instance : ChartedSpace (EuclideanSpace ℝ (Fin k)) (Z.sum Z').M := (Z.sum Z').chartedSpace

instance : IsManifold (𝓡 k) ∞ (Z.sum Z').M := (Z.sum Z').isManifold

/-- The first summand of a disjoint union. -/
def inl (z : Z.toCat.M) : (Z.sum Z').M :=
  Sum.inl (Z.toEuclidean z)

/-- The second summand of a disjoint union. -/
def inr (z : Z'.toCat.M) : (Z.sum Z').M :=
  Sum.inr (Z'.toEuclidean z)

/-- The inclusion of the first summand is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inl :
    IsLocalDiffeomorph Z.toCat.I (Z.sum Z').I ∞ (Z.inl Z') := fun z =>
  (Z.toEuclidean.isLocalDiffeomorph z).comp (𝓡 k) (Z.Euclidean ⊕ Z'.Euclidean)
    (isLocalDiffeomorphAt_inl _)

/-- The inclusion of the second summand is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inr :
    IsLocalDiffeomorph Z'.toCat.I (Z.sum Z').I ∞ (Z.inr Z') := fun z =>
  (Z'.toEuclidean.isLocalDiffeomorph z).comp (𝓡 k) (Z.Euclidean ⊕ Z'.Euclidean)
    (isLocalDiffeomorphAt_inr _)

/-- The two summands are complementary. -/
theorem isCompl_range : IsCompl (range (Z.inl Z')) (range (Z.inr Z')) := by
  have h : range (Z.inl Z') = range Sum.inl := Z.toEuclidean.surjective.range_comp _
  have h' : range (Z.inr Z') = range Sum.inr := Z'.toEuclidean.surjective.range_comp _
  rw [h, h']
  exact isCompl_range_inl_range_inr

/-- An open set of interior points of a manifold of dimension `k`. -/
def part (Y : SmoothManifoldCat) (hY : finrank ℝ Y.E = k) (U : Opens Y.M)
    (hU : (U : Set Y.M) ⊆ Y.I.interior Y.M) : OpenManifold k where
  toCat := Y.ofOpens U
  finrank_eq := hY
  isInteriorPoint z := (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (I := Y.I)
    (u := U)).2 (hU z.2)

/-- The inclusion of an open set of interior points. -/
def part.val {Y : SmoothManifoldCat} {hY : finrank ℝ Y.E = k} {U : Opens Y.M}
    {hU : (U : Set Y.M) ⊆ Y.I.interior Y.M} : (part Y hY U hU).toCat.M → Y.M :=
  (Subtype.val : U → Y.M)

/-- The inclusion of an open set is a local diffeomorphism. -/
theorem part.isLocalDiffeomorph_val {Y : SmoothManifoldCat} {hY : finrank ℝ Y.E = k} {U : Opens Y.M}
    {hU : (U : Set Y.M) ⊆ Y.I.interior Y.M} :
    IsLocalDiffeomorph (part Y hY U hU).toCat.I Y.I ∞ (part.val (hY := hY) (hU := hU)) :=
  (Manifold.isLocalDiffeomorph_subtype_val (I := Y.I) (n := ∞) U :)

/-- A disjoint union of manifolds without boundary has none. -/
theorem isInteriorPoint_sum (p : (Z.sum Z').M) : (Z.sum Z').I.IsInteriorPoint p :=
  BoundarylessManifold.isInteriorPoint (I := 𝓡 k) (M := Z.Euclidean ⊕ Z'.Euclidean) (x := p)

variable {Z Z'}

/-- The disjoint union of two maps. -/
def map {W W' : OpenManifold k'} (f : Z.toCat.M → W.toCat.M) (f' : Z'.toCat.M → W'.toCat.M) :
    (Z.sum Z').M → (W.sum W').M :=
  Sum.map (W.toEuclidean ∘ f ∘ Z.toEuclidean.symm) (W'.toEuclidean ∘ f' ∘ Z'.toEuclidean.symm)

/-- Every point of a disjoint union lies in a summand. -/
theorem exists_eq (p : (Z.sum Z').M) : (∃ z, Z.inl Z' z = p) ∨ ∃ z, Z.inr Z' z = p := by
  obtain z | z := p
  exacts [.inl ⟨Z.toEuclidean.symm z, rfl⟩, .inr ⟨Z'.toEuclidean.symm z, rfl⟩]

/-- The disjoint union of two topological embeddings is one. -/
theorem isEmbedding_map {W W' : OpenManifold k'} {f : Z.toCat.M → W.toCat.M}
    {f' : Z'.toCat.M → W'.toCat.M} (hf : IsEmbedding f) (hf' : IsEmbedding f') :
    IsEmbedding (map f f') :=
  (IsEmbedding.inl.comp (W.toEuclidean.toHomeomorph.isEmbedding.comp
    (hf.comp Z.toEuclidean.symm.toHomeomorph.isEmbedding))).sumElim_of_separatedNhds
    (IsEmbedding.inr.comp (W'.toEuclidean.toHomeomorph.isEmbedding.comp
      (hf'.comp Z'.toEuclidean.symm.toHomeomorph.isEmbedding)))
    ⟨range Sum.inl, range Sum.inr, isOpen_range_inl, isOpen_range_inr, range_comp_subset_range _ _,
      range_comp_subset_range _ _, isCompl_range_inl_range_inr.disjoint⟩

variable {Y Y' : SmoothManifoldCat}

/-- The disjoint union of two embeddings, into neighbourhoods of their images. -/
def sumEmb (hY : finrank ℝ Y.E = k') (hY' : finrank ℝ Y'.E = k') (e : Z.toCat.InteriorEmbedding Y)
    (e' : Z'.toCat.InteriorEmbedding Y') (U : e.NbhdIndex) (U' : e'.NbhdIndex) :
    (Z.sum Z').InteriorEmbedding ((part Y hY U.1 U.2.2).sum (part Y' hY' U'.1 U'.2.2)) where
  toFun := map (W := part Y hY U.1 U.2.2) (W' := part Y' hY' U'.1 U'.2.2) (e.corestrict U).1
    (e'.corestrict U').1
  isSmoothEmbedding := by
    refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin (k' - k))) fun p => ?_,
      isEmbedding_map (e.isSmoothEmbedding.isEmbedding.codRestrict _ _)
        (e'.isSmoothEmbedding.isEmbedding.codRestrict _ _)⟩
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_eq p
    · exact isImmersionAtOfComplement_of_pieces (W := (part Y hY U.1 U.2.2).toCat) (v := part.val)
        (f := (e.corestrict U).1) (e.isSmoothEmbedding.isImmersion.isImmersionAt z)
        (e.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _).continuousAt
        (part.isLocalDiffeomorph_val _) (Z.isLocalDiffeomorph_inl Z' z)
        ((part Y hY U.1 U.2.2).isLocalDiffeomorph_inl (part Y' hY' U'.1 U'.2.2) _) fun _ => rfl
    · exact isImmersionAtOfComplement_of_pieces (W := (part Y' hY' U'.1 U'.2.2).toCat)
        (v := part.val) (f := (e'.corestrict U').1)
        (e'.isSmoothEmbedding.isImmersion.isImmersionAt z)
        (e'.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _).continuousAt
        (part.isLocalDiffeomorph_val _) (Z.isLocalDiffeomorph_inr Z' z)
        ((part Y hY U.1 U.2.2).isLocalDiffeomorph_inr (part Y' hY' U'.1 U'.2.2) _) fun _ => rfl
  range_subset_interior _ _ := isInteriorPoint_sum _ _ _

/-- The inclusion of the first summand, a smooth map. -/
def inlHom (Z Z' : OpenManifold k) : Z.toCat ⟶ Z.sum Z' :=
  ⟨Z.inl Z', (Z.isLocalDiffeomorph_inl Z').contMDiff⟩

/-- The inclusion of the second summand, a smooth map. -/
def inrHom (Z Z' : OpenManifold k) : Z'.toCat ⟶ Z.sum Z' :=
  ⟨Z.inr Z', (Z.isLocalDiffeomorph_inr Z').contMDiff⟩

end OpenManifold

namespace OpenManifold

variable {k k' : ℕ} (Z Z' : OpenManifold k)

/-- The first summand is open. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (Z.inl Z') :=
  IsOpenEmbedding.inl.comp Z.toEuclidean.toHomeomorph.isOpenEmbedding

/-- The second summand is open. -/
theorem isOpenEmbedding_inr : IsOpenEmbedding (Z.inr Z') :=
  IsOpenEmbedding.inr.comp Z'.toEuclidean.toHomeomorph.isOpenEmbedding

/-- The first summand is closed. -/
theorem isClosed_range_inl : IsClosed (range (Z.inl Z')) := by
  rw [← (Z.isCompl_range Z').symm.compl_eq]
  exact (Z.isOpenEmbedding_inr Z').isOpen_range.isClosed_compl

/-- The second summand is closed. -/
theorem isClosed_range_inr : IsClosed (range (Z.inr Z')) := by
  rw [← (Z.isCompl_range Z').compl_eq]
  exact (Z.isOpenEmbedding_inl Z').isOpen_range.isClosed_compl

end OpenManifold

section Sum

variable {k k' : ℕ} {Z Z' : OpenManifold k} (h : Z.toCat.CoorientedHalation k')
  (h' : Z'.toCat.CoorientedHalation k') (U : h.emb.NbhdIndex) (U' : h'.emb.NbhdIndex)

/-- The neighbourhood `U` in a halation. -/
abbrev haloPart {X : SmoothManifoldCat} (h : X.CoorientedHalation k') (U : h.emb.NbhdIndex) :
    OpenManifold k' :=
  .part h.Y h.dim_eq U.1 U.2.2

/-- The disjoint union of the neighbourhoods `U` and `U'` in two halations. -/
def sumAmbient : SmoothManifoldCat := (haloPart h U).sum (haloPart h' U')

/-- The inclusion of the neighbourhood `U` in the first halation. -/
def ambientInl : h.Y.ofOpens U.1 ⟶ sumAmbient h h' U U' := (haloPart h U).inlHom (haloPart h' U')

/-- The inclusion of the neighbourhood `U'` in the second halation. -/
def ambientInr : h'.Y.ofOpens U'.1 ⟶ sumAmbient h h' U U' := (haloPart h U).inrHom (haloPart h' U')

/-- The disjoint union of the embeddings of two halations. -/
def ambientEmb : (Z.sum Z').InteriorEmbedding (sumAmbient h h' U U') :=
  OpenManifold.sumEmb h.dim_eq h'.dim_eq h.emb h'.emb U U'

/-- The neighbourhood `U` is an open piece of the disjoint union. -/
theorem isLocalDiffeomorph_ambientInl : IsLocalDiffeomorph h.Y.I (sumAmbient h h' U U').I ∞
    ((ambientInl h h' U U').1 : U.1 → (sumAmbient h h' U U').M) :=
  (haloPart h U).isLocalDiffeomorph_inl (haloPart h' U')

/-- The neighbourhood `U'` is an open piece of the disjoint union. -/
theorem isLocalDiffeomorph_ambientInr : IsLocalDiffeomorph h'.Y.I (sumAmbient h h' U U').I ∞
    ((ambientInr h h' U U').1 : U'.1 → (sumAmbient h h' U U').M) :=
  (haloPart h U).isLocalDiffeomorph_inr (haloPart h' U')

/-- The codimension of a halation, from the dimensions. -/
theorem codim_eq_sub {X : SmoothManifoldCat} (h : X.CoorientedHalation k')
    (hX : finrank ℝ X.E = k) :
    h.emb.codim = k' - k := by
  rw [InteriorEmbedding.codim, h.dim_eq, hX]

/-- The codimension of a disjoint union of halations. -/
theorem codim_ambientEmb : (ambientEmb h h' U U').codim = k' - k :=
  congrArg₂ (· - ·) finrank_euclideanSpace_fin finrank_euclideanSpace_fin

/-- The disjoint union of two halations, cooriented by `c`. -/
def sumHalationOf (c : (ambientEmb h h' U U').Coorientation) : (Z.sum Z').CoorientedHalation k' :=
  ⟨sumAmbient h h' U U', ambientEmb h h' U U', finrank_euclideanSpace_fin, c⟩

/-- The coorientations of two halations make one of their disjoint union. -/
theorem exists_coorientation_sum : ∃ c : (ambientEmb h h' U U').Coorientation,
    (∀ z, CarriesNormal h (sumHalationOf h h' U U' c) z (Z.inl Z' z)
      (mfderiv h.Y.I (sumAmbient h h' U U').I
        ((ambientInl h h' U U').1 : U.1 → (sumAmbient h h' U U').M)
        ⟨h.emb.toFun z, U.2.1 ⟨z, rfl⟩⟩)) ∧
    ∀ z, CarriesNormal h' (sumHalationOf h h' U U' c) z (Z.inr Z' z)
      (mfderiv h'.Y.I (sumAmbient h h' U U').I
        ((ambientInr h h' U U').1 : U'.1 → (sumAmbient h h' U U').M)
        ⟨h'.emb.toFun z, U'.2.1 ⟨z, rfl⟩⟩) := by
  have hc := (codim_eq_sub h Z.finrank_eq).trans (codim_ambientEmb h h' U U').symm
  have hc' := (codim_eq_sub h' Z'.finrank_eq).trans (codim_ambientEmb h h' U U').symm
  choose Q hQ using fun z => exists_normalEquiv_of_piece (e := h.emb) (e' := ambientEmb h h' U U')
    (ambientInl h h' U U') (Z.inlHom Z') (Z.isLocalDiffeomorph_inl Z' z)
    (isLocalDiffeomorph_ambientInl h h' U U' _) fun _ => rfl
  choose Q' hQ' using fun z => exists_normalEquiv_of_piece (e := h'.emb)
    (e' := ambientEmb h h' U U') (ambientInr h h' U U') (Z.inrHom Z')
    (Z.isLocalDiffeomorph_inr Z' z) (isLocalDiffeomorph_ambientInr h h' U U' _) fun _ => rfl
  let o : ∀ p : Z.Euclidean ⊕ Z'.Euclidean,
      Orientation ℝ ((ambientEmb h h' U U').normalSpace p) (Fin (ambientEmb h h' U U').codim) :=
    Sum.rec (fun z => Orientation.reindex ℝ _ (finCongr hc) (Orientation.map _
      (Q (Z.toEuclidean.symm z)) (h.coorientation.orientation (Z.toEuclidean.symm z))))
      fun z => Orientation.reindex ℝ _ (finCongr hc') (Orientation.map _
      (Q' (Z'.toEuclidean.symm z)) (h'.coorientation.orientation (Z'.toEuclidean.symm z)))
  refine ⟨⟨o, fun p => ?_⟩, fun z => ⟨hc, Q z, hQ z, rfl⟩, fun z => ⟨hc', Q' z, hQ' z, rfl⟩⟩
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq p
  · exact exists_frame_of_piece h.coorientation (ambientInl h h' U U') (Z.isOpenEmbedding_inl Z')
      (Z.isClosed_range_inl Z') (fun _ => rfl) hc Q hQ (fun _ => rfl) z
  · exact exists_frame_of_piece h'.coorientation (ambientInr h h' U U') (Z.isOpenEmbedding_inr Z')
      (Z.isClosed_range_inr Z') (fun _ => rfl) hc' Q' hQ' (fun _ => rfl) z

end Sum

end AdditionalLemmas
