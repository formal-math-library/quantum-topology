import Canon.FactorizationHomology.FramedOperad

/-!
# Gluing framed embeddings along a decomposition of a piece

A piece is the union of other pieces when these embed in it with disjoint images that cover it
and the embeddings have smooth inverses on their images.  Then framed embeddings of the parts
with disjoint images are the same as a framed embedding of the whole, continuously in a
parameter.

## Main definitions and results

* `FactorizationHomology.Emb1.HasSmoothInverse`, `FactorizationHomology.Emb1.IsUnion`.
* `FactorizationHomology.Emb1.IsUnion.glue`, with `glue_comp`, `eq_glue`, `continuous_glue`.
-/

open CategoryTheory Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- Smooth maps to spaces `ℝ^s × ℝ^n` on finitely many disjoint open sets are, after extension
by zero, one smooth map to one such space, with the same derivatives. -/
theorem exists_contDiffOn_glue {ι : Type*} [Finite ι] (U : ι → Set (Fin n → ℝ))
    (hU : ∀ i, IsOpen (U i)) (hd : ∀ i i', i ≠ i' → Disjoint (U i) (U i')) (s : ι → ℕ)
    (F : ∀ i, (Fin n → ℝ) → (Fin (s i) → ℝ) × (Fin n → ℝ))
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (U i)) :
    ∃ (N : ℕ) (f : (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)), ContDiffOn ℝ ∞ f (⋃ i, U i) ∧
      ∀ i, ∀ y ∈ U i, toInf N n (f y) = toInf (s i) n (F i y) ∧
        ∀ v, toInf N n (fderiv ℝ f y v) = toInf (s i) n (fderiv ℝ (F i) y v) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, s i ≤ N :=
    ⟨Finset.univ.sup s, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  let f : (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) := fun y =>
    if h : ∃ i, y ∈ U i then padCLM (s h.choose) N n (F h.choose y) else 0
  have heq : ∀ i, ∀ y ∈ U i, f =ᶠ[𝓝 y] fun y => padCLM (s i) N n (F i y) := by
    intro i y hy
    filter_upwards [(hU i).mem_nhds hy] with z hz
    have hex : ∃ i, z ∈ U i := ⟨i, hz⟩
    have hc : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd _ _ hne) hex.choose_spec hz
    simp only [f, dif_pos hex]
    exact congrArg (fun j => padCLM (s j) N n (F j z)) hc
  have hdiff : ∀ i, ∀ y ∈ U i, DifferentiableAt ℝ (F i) y := fun i y hy =>
    ((hF i).contDiffAt ((hU i).mem_nhds hy)).differentiableAt (by simp)
  refine ⟨N, f, fun y hy => ?_, fun i y hy => ⟨?_, fun v => ?_⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    exact ((((padCLM _ N n).contDiff.contDiffAt).comp y
      ((hF i).contDiffAt ((hU i).mem_nhds hi))).congr_of_eventuallyEq
        (heq i y hi)).contDiffWithinAt
  · rw [(heq i y hy).eq_of_nhds, toInf_padCLM (hN i)]
  · rw [(((padCLM (s i) N n).hasFDerivAt).comp y
      (hdiff i y hy).hasFDerivAt |>.congr_of_eventuallyEq (heq i y hy)).fderiv]
    exact toInf_padCLM (hN i) _

namespace Piece

/-- A piece is a subspace of `ℝ^∞ × ℝ^n`. -/
theorem isEmbedding_incl : ∀ P : Piece n, IsEmbedding P.incl
  | Sum.inl k => by
    have h : IsEmbedding fun c : Fin k => (fun _ : Fin 1 => ((c : ℕ) : ℝ)) := by
      refine (Continuous.isClosedEmbedding continuous_of_discreteTopology ?_).isEmbedding
      intro c c' hcc
      exact Fin.ext (Nat.cast_injective (congrFun hcc 0 :))
    exact (isEmbedding_toInf 1 n).comp (h.prodMap IsEmbedding.subtypeVal)
  | Sum.inr _ => IsEmbedding.subtypeVal

/-- A map to a piece that is continuous in the coordinates is continuous. -/
theorem continuous_of_incl_eq {P : Piece n} {r : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)} (hf : ContinuousOn f U) {g : U → P.pts}
    (hg : ∀ y, P.incl (g y) = toInf r n (f y)) : Continuous g := by
  refine (isEmbedding_incl P).continuous_iff.2 ?_
  exact ((continuous_toInf r n).comp hf.domRestrict).congr fun y => (hg y).symm

end Piece

namespace Emb1

/-- An embedding of pieces has a *smooth inverse* if a smooth map to the target with values in
the image lifts to a smooth map to the source, the coordinates of tangent vectors changing by
the inverse of the matrix at the end of the paths of the embedding. -/
def HasSmoothInverse {P Q : Piece n} (e : Emb1 P Q) : Prop :=
  ∀ (r : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (g : U → Q.pts),
    IsOpen U → ContDiffOn ℝ ∞ f U → (∀ y, Q.incl (g y) = toInf r n (f y)) →
      (∀ y, g y ∈ Set.range e.map) →
        ∃ (h : U → P.pts) (s : ℕ) (f' : (Fin n → ℝ) → (Fin s → ℝ) × (Fin n → ℝ)),
          ContDiffOn ℝ ∞ f' U ∧ ∀ y : U, e.map (h y) = g y ∧ P.incl (h y) = toInf s n (f' y) ∧
            ∀ v w : Fin n → ℝ, (Q.incl (g y), toInf r n (fderiv ℝ f y v), w) ∈ Q.graph →
              (P.incl (h y), toInf s n (fderiv ℝ f' y v),
                (((e.path (h y, 1))⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w) ∈ P.graph

/-- The identity has a smooth inverse. -/
theorem hasSmoothInverse_id (P : Piece n) : (Emb1.id P).HasSmoothInverse :=
  fun r _ f g _ hf hg _ => ⟨g, r, f, hf, fun y => ⟨rfl, hg y, fun _ _ h => by
    rw [id_path_apply, inv_one]
    exact h⟩⟩

/-- Composites of embeddings with smooth inverses have smooth inverses. -/
theorem HasSmoothInverse.comp {P Q R : Piece n} {e : Emb1 P Q} {e' : Emb1 Q R}
    (h' : e'.HasSmoothInverse) (h : e.HasSmoothInverse) : (e'.comp e).HasSmoothInverse := by
  intro r U f g hU hf hg hr
  obtain ⟨h₁, s, f₁, hf₁, H₁⟩ := h' r U f g hU hf hg fun y =>
    let ⟨p, hp⟩ := hr y; ⟨e.map p, hp⟩
  obtain ⟨h₂, t, f₂, hf₂, H₂⟩ := h s U f₁ h₁ hU hf₁ (fun y => (H₁ y).2.1) fun y => by
    obtain ⟨p, hp⟩ := hr y
    exact ⟨p, e'.injective_map (hp.trans (H₁ y).1.symm)⟩
  refine ⟨h₂, t, f₂, hf₂, fun y => ⟨?_, (H₂ y).2.1, fun v w hw => ?_⟩⟩
  · rw [comp_map, ContinuousMap.comp_apply, (H₂ y).1, (H₁ y).1]
  · rw [comp_path_apply, mul_inv_rev, (H₂ y).1]
    exact (H₂ y).2.2 v _ ((H₁ y).2.2 v w hw)

variable {ι : Type*} {P : ι → Piece n} {Q : Piece n}

/-- The embeddings `e i` make `Q` *the union* of the pieces `P i`: their images are disjoint and
cover `Q`, and they have smooth inverses. -/
structure IsUnion (e : ∀ i, Emb1 (P i) Q) : Prop where
  /-- Different parts have disjoint images. -/
  disjoint : ∀ i i', i ≠ i' → Disjoint (Set.range (e i).map) (Set.range (e i').map)
  /-- The parts cover the union. -/
  exists_map_eq : ∀ q, ∃ i p, (e i).map p = q
  /-- The embeddings of the parts have smooth inverses. -/
  hasSmoothInverse : ∀ i, (e i).HasSmoothInverse

namespace IsUnion

variable {e : ∀ i, Emb1 (P i) Q} (he : IsUnion e)
include he

theorem bijective_sigma :
    Function.Bijective fun z : Σ i, (P i).pts => (e z.1).map z.2 := by
  refine ⟨?_, fun q => ?_⟩
  · rintro ⟨i, p⟩ ⟨i', p'⟩ h
    obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (he.disjoint i i' hne) ⟨p, rfl⟩ ⟨p', h.symm⟩
    exact congrArg (Sigma.mk i) ((e i).injective_map h)
  · obtain ⟨i, p, h⟩ := he.exists_map_eq q
    exact ⟨⟨i, p⟩, h⟩

/-- A union is, as a space, the disjoint union of its parts. -/
def homeomorph : (Σ i, (P i).pts) ≃ₜ Q.pts :=
  (Equiv.ofBijective _ he.bijective_sigma).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => (e i).map.continuous)
    (isOpenMap_sigma.2 fun i => (e i).isOpenEmbedding_map.isOpenMap)

theorem homeomorph_symm_map (i : ι) (p : (P i).pts) :
    he.homeomorph.symm ((e i).map p) = ⟨i, p⟩ :=
  he.homeomorph.symm_apply_eq.2 rfl

theorem continuous_homeomorph_symm_prod {X : Type*} [TopologicalSpace X] {Y : Type*}
    [TopologicalSpace Y] (F : ∀ i, (P i).pts × X → Y) (hF : ∀ i, Continuous (F i)) :
    Continuous fun q : Q.pts × X => F (he.homeomorph.symm q.1).1 ((he.homeomorph.symm q.1).2, q.2) :=
  ((continuous_sigma (f := fun z : Σ i, (P i).pts × X => F z.1 z.2) hF).comp
    (Homeomorph.sigmaProdDistrib (X := fun i => (P i).pts) (Y := X)).continuous).comp
      ((he.homeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)

variable {R : Piece n} (g : ∀ i, Emb1 (P i) R)

/-- The map of points of the glued embedding. -/
def glueMap : C(Q.pts, R.pts) :=
  ⟨fun q => (g (he.homeomorph.symm q).1).map (he.homeomorph.symm q).2,
    (continuous_sigma (f := fun z : Σ i, (P i).pts => (g z.1).map z.2)
      fun i => (g i).map.continuous).comp he.homeomorph.symm.continuous⟩

/-- The paths of the glued embedding. -/
def gluePath : C(Q.pts × I, GLn n) :=
  ⟨fun q => (g (he.homeomorph.symm q.1).1).path ((he.homeomorph.symm q.1).2, q.2) *
      ((e (he.homeomorph.symm q.1).1).path ((he.homeomorph.symm q.1).2, q.2))⁻¹,
    he.continuous_homeomorph_symm_prod (fun i z => (g i).path z * ((e i).path z)⁻¹)
      fun i => (g i).path.continuous.mul (e i).path.continuous.inv⟩

theorem glueMap_map (i : ι) (p : (P i).pts) :
    he.glueMap g ((e i).map p) = (g i).map p := by
  exact congrArg (fun z : Σ i, (P i).pts => (g z.1).map z.2) (he.homeomorph_symm_map i p)

theorem gluePath_map (i : ι) (p : (P i).pts) (t : I) :
    he.gluePath g ((e i).map p, t) = (g i).path (p, t) * ((e i).path (p, t))⁻¹ := by
  exact congrArg (fun z : Σ i, (P i).pts => (g z.1).path (z.2, t) * ((e z.1).path (z.2, t))⁻¹)
    (he.homeomorph_symm_map i p)

variable (hg : ∀ i i', i ≠ i' → Disjoint (Set.range (g i).map) (Set.range (g i').map))
include hg

theorem isOpenEmbedding_glueMap : IsOpenEmbedding (he.glueMap g) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (he.glueMap g).continuous ?_ ?_
  · intro q q' h
    obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    obtain ⟨i', p', rfl⟩ := he.exists_map_eq q'
    rw [he.glueMap_map, he.glueMap_map] at h
    obtain rfl : i = i' := by
      by_contra hne
      exact Set.disjoint_left.1 (hg i i' hne) ⟨p, rfl⟩ ⟨p', h.symm⟩
    rw [(g i).injective_map h]
  · have h : IsOpenMap fun z : Σ i, (P i).pts => (g z.1).map z.2 :=
      isOpenMap_sigma.2 fun i => (g i).isOpenEmbedding_map.isOpenMap
    exact h.comp he.homeomorph.symm.isOpenMap

theorem isEmb1_glue [Finite ι] : IsEmb1 Q R (he.glueMap g) (he.gluePath g) := by
  refine ⟨he.isOpenEmbedding_glueMap g hg, fun q => ?_, fun r U f γ hU hf hγ => ?_⟩
  · obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    rw [he.gluePath_map, (show (g i).path (p, 0) = 1 from (g i).2.2.1 p),
      (show (e i).path (p, 0) = 1 from (e i).2.2.1 p), inv_one, mul_one]
  · let V : ι → Set (Fin n → ℝ) := fun i =>
      Subtype.val '' (γ ⁻¹' Set.range (e i).map)
    have hV : ∀ i, IsOpen (V i) := fun i => hU.isOpenEmbedding_subtypeVal.isOpenMap _
      ((e i).isOpenEmbedding_map.isOpen_range.preimage
        (Piece.continuous_of_incl_eq hf.continuousOn hγ))
    have hVU : ∀ i, V i ⊆ U := fun i y ⟨z, _, hz⟩ => hz ▸ z.2
    have hVr : ∀ i (y : V i), γ ⟨y, hVU i y.2⟩ ∈ Set.range (e i).map := by
      rintro i ⟨y, z, hz, rfl⟩
      exact hz
    have hlift := fun i => (he.hasSmoothInverse i) r (V i) f (fun y => γ ⟨y, hVU i y.2⟩) (hV i)
      (hf.mono (hVU i)) (fun y => hγ _) (hVr i)
    choose h s f' hf' H using hlift
    have hpush := fun i => (g i).2.2.2 (s i) (V i) (f' i) (h i) (hV i) (hf' i)
      fun y => (H i y).2.1
    choose t F hF G using hpush
    obtain ⟨N, Φ, hΦ, hΦv⟩ := exists_contDiffOn_glue V hV (fun i i' hne => by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
      obtain rfl : z' = z := Subtype.ext hzz
      exact Set.disjoint_left.1 (he.disjoint i i' hne) hz hz') t F hF
    refine ⟨N, Φ, hΦ.mono fun y hy => ?_, fun y => ?_⟩
    · obtain ⟨i, p, hp⟩ := he.exists_map_eq (γ ⟨y, hy⟩)
      exact Set.mem_iUnion.2 ⟨i, ⟨y, hy⟩, ⟨p, hp⟩, rfl⟩
    · obtain ⟨i, p, hp⟩ := he.exists_map_eq (γ y)
      have hy : (y : Fin n → ℝ) ∈ V i := ⟨y, ⟨p, hp⟩, rfl⟩
      obtain ⟨hΦ₁, hΦ₂⟩ := hΦv i y hy
      obtain ⟨hmap, -, hinv⟩ := H i ⟨y, hy⟩
      obtain ⟨hval, hgraph⟩ := G i ⟨y, hy⟩
      have hq : γ y = (e i).map (h i ⟨y, hy⟩) := hmap.symm
      refine ⟨?_, fun v w hw => ?_⟩
      · rw [hq, he.glueMap_map, hΦ₁]
        exact hval
      · rw [hq, he.glueMap_map, he.gluePath_map, hΦ₂]
        exact hgraph v _ (hinv v w hw)

/-- Framed embeddings of the parts with disjoint images as one framed embedding of the union. -/
def glue [Finite ι] : Emb1 Q R := ⟨(he.glueMap g, he.gluePath g), he.isEmb1_glue g hg⟩

theorem glue_comp [Finite ι] (i : ι) : (he.glue g hg).comp (e i) = g i := by
  refine Emb1.ext (ContinuousMap.ext fun p => he.glueMap_map g i p)
    (ContinuousMap.ext fun x => ?_)
  obtain ⟨p, t⟩ := x
  rw [Emb1.comp_path_apply]
  change he.gluePath g _ * _ = _
  rw [he.gluePath_map, inv_mul_cancel_right]

theorem range_glue [Finite ι] : Set.range (he.glue g hg).map = ⋃ i, Set.range (g i).map := by
  ext x
  simp only [Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    exact ⟨i, p, (he.glueMap_map g i p).symm⟩
  · rintro ⟨i, p, rfl⟩
    exact ⟨_, he.glueMap_map g i p⟩

/-- An embedding of the union is the glued embedding of its restrictions to the parts. -/
theorem eq_glue [Finite ι] (ε : Emb1 Q R) (h : ∀ i, ε.comp (e i) = g i) : ε = he.glue g hg := by
  refine Emb1.ext (ContinuousMap.ext fun q => ?_) (ContinuousMap.ext fun x => ?_)
  · obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    exact (DFunLike.congr_fun (congrArg Emb1.map (h i)) p).trans (he.glueMap_map g i p).symm
  · obtain ⟨q, t⟩ := x
    obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    have h1 : ε.path ((e i).map p, t) * (e i).path (p, t) = (g i).path (p, t) :=
      DFunLike.congr_fun (congrArg Emb1.path (h i)) (p, t)
    refine Eq.trans ?_ (he.gluePath_map g i p t).symm
    rw [← h1, mul_inv_cancel_right]

/-- The glued embedding has a smooth inverse if the embeddings of the parts have. -/
theorem hasSmoothInverse_glue [Finite ι] (hi : ∀ i, (g i).HasSmoothInverse) :
    (he.glue g hg).HasSmoothInverse := by
  intro r U f γ hU hf hγ hr
  let V : ι → Set (Fin n → ℝ) := fun i => Subtype.val '' (γ ⁻¹' Set.range (g i).map)
  have hV : ∀ i, IsOpen (V i) := fun i => hU.isOpenEmbedding_subtypeVal.isOpenMap _
    ((g i).isOpenEmbedding_map.isOpen_range.preimage
      (Piece.continuous_of_incl_eq hf.continuousOn hγ))
  have hVU : ∀ i, V i ⊆ U := fun i y ⟨z, _, hz⟩ => hz ▸ z.2
  have hVr : ∀ i (y : V i), γ ⟨y, hVU i y.2⟩ ∈ Set.range (g i).map := by
    rintro i ⟨y, z, hz, rfl⟩
    exact hz
  have hlift := fun i => (hi i) r (V i) f (fun y => γ ⟨y, hVU i y.2⟩) (hV i)
    (hf.mono (hVU i)) (fun y => hγ _) (hVr i)
  choose h s f' hf' H using hlift
  have hpush := fun i => (e i).2.2.2 (s i) (V i) (f' i) (h i) (hV i) (hf' i)
    fun y => (H i y).2.1
  choose t F hF G using hpush
  obtain ⟨N, Φ, hΦ, hΦv⟩ := exists_contDiffOn_glue V hV (fun i i' hne => by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    obtain rfl : z' = z := Subtype.ext hzz
    exact Set.disjoint_left.1 (hg i i' hne) hz hz') t F hF
  have hcov : ∀ y : U, ∃ i p, (g i).map p = γ y := fun y => by
    have hy := hr y
    rw [he.range_glue g hg] at hy
    exact Set.mem_iUnion.1 hy
  choose ix px hpx using hcov
  refine ⟨fun y => (e (ix y)).map (px y), N, Φ,
    hΦ.mono fun y hy => Set.mem_iUnion.2 ⟨ix ⟨y, hy⟩, ⟨y, hy⟩, ⟨_, hpx _⟩, rfl⟩, fun y => ?_⟩
  have hy : (y : Fin n → ℝ) ∈ V (ix y) := ⟨y, ⟨_, hpx y⟩, rfl⟩
  obtain ⟨hΦ₁, hΦ₂⟩ := hΦv _ _ hy
  obtain ⟨hmap, -, hinv⟩ := H (ix y) ⟨y, hy⟩
  obtain ⟨hval, hgraph⟩ := G (ix y) ⟨y, hy⟩
  have hp : h (ix y) ⟨y, hy⟩ = px y := (g (ix y)).injective_map (hmap.trans (hpx y).symm)
  rw [hp] at hval hgraph hinv
  refine ⟨(he.glueMap_map g _ _).trans (hpx y), by rw [hΦ₁]; exact hval, fun v w hw => ?_⟩
  change (_, _, ((((he.gluePath g) ((e (ix y)).map (px y), 1))⁻¹ : GLn n) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w) ∈ Q.graph
  rw [he.gluePath_map, mul_inv_rev, inv_inv, hΦ₂]
  exact hgraph v _ (hinv v w hw)

omit hg in
/-- The glued embedding is continuous in the embeddings of the parts. -/
theorem continuous_glue [Finite ι] {T : Type*} [TopologicalSpace T] (g : T → ∀ i, Emb1 (P i) R)
    (hg : ∀ t i i', i ≠ i' → Disjoint (Set.range (g t i).map) (Set.range (g t i').map))
    (hc : ∀ i, Continuous fun t => g t i) : Continuous fun t => he.glue (g t) (hg t) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (he.continuous_homeomorph_symm_prod (fun i z => (g z.2 i).map z.1) fun i =>
      continuous_eval.comp ((((Emb1.continuous_map _ _).comp (hc i)).comp
        continuous_snd).prodMk continuous_fst)).comp continuous_swap
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h := he.continuous_homeomorph_symm_prod
      (fun i (z : (P i).pts × (T × I)) =>
        (g z.2.1 i).path (z.1, z.2.2) * ((e i).path (z.1, z.2.2))⁻¹) fun i =>
      (continuous_eval.comp ((((Emb1.continuous_path _ _).comp (hc i)).comp
        (continuous_fst.comp continuous_snd)).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul
        ((e i).path.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inv
    exact h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

end IsUnion

/-- A union of unions is a union. -/
theorem IsUnion.comp {κ : ι → Type*} {P' : ∀ i, κ i → Piece n} {e : ∀ i, Emb1 (P i) Q}
    {e' : ∀ i a, Emb1 (P' i a) (P i)} (he : IsUnion e) (he' : ∀ i, IsUnion (e' i)) :
    IsUnion (P := fun z : Σ i, κ i => P' z.1 z.2) fun z => (e z.1).comp (e' z.1 z.2) where
  disjoint := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ hne
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
    obtain rfl : i = i' := by
      by_contra hii
      exact Set.disjoint_left.1 (he.disjoint i i' hii) ⟨_, rfl⟩ ⟨_, hp⟩
    exact Set.disjoint_left.1 ((he' i).disjoint a a' fun h => hne (congrArg (Sigma.mk i) h))
      ⟨p, rfl⟩ ⟨p', (e i).injective_map hp⟩
  exists_map_eq q := by
    obtain ⟨i, p, rfl⟩ := he.exists_map_eq q
    obtain ⟨a, p', rfl⟩ := (he' i).exists_map_eq p
    exact ⟨⟨i, a⟩, p', rfl⟩
  hasSmoothInverse z := (he.hasSmoothInverse z.1).comp ((he' z.1).hasSmoothInverse z.2)

end Emb1

end FactorizationHomology
