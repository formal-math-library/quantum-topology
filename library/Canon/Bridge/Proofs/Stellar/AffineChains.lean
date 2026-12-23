import Canon.Bridge.Proofs.Stellar.TopChain
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Triangulation.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Affine singular chains of cycles in a realisation

Positions of the vertices of a cycle in the realisation of a simplicial complex, those of each
simplex lying in one closed face, make the cycle a singular cycle of affine simplices.  Positions
that lie in common closed faces give homologous singular cycles, and a continuous map which is
affine on each simplex takes the affine chain to the affine chain of the images.

## Main definitions and results

* `Canon.Stellar.affineChain`: the singular chain.
* `Canon.Stellar.exists_boundary_affineChain_sub`: homologous chains.
* `Canon.Stellar.singularChainPush_affineChain`: piecewise affine maps.
-/

open Function CategoryTheory Simplicial Opposite AlgebraicTopology AbstractSimplicialComplex

namespace Canon.Stellar

variable {U : Type} [DecidableEq U] {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : AbstractSimplicialComplex ι} {K : AbstractSimplicialComplex κ} {m : ℕ}

/-- A closed face is convex. -/
theorem convex_closedFace (M : Finset ι) : Convex ℝ (closedFace M) := fun _ hx _ hy _ _ ha hb hab =>
  ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩

/-- The positions `p` of the vertices of `s` lie in one closed face of `L`. -/
def InFace (L : AbstractSimplicialComplex ι) (p : U → ι → ℝ) {n : ℕ} (s : Fin n → U) : Prop :=
  ∃ M ∈ L.faces, ∀ i, p (s i) ∈ closedFace M

omit [DecidableEq U] in
/-- Affine combinations of positions in one closed face lie in the realization. -/
theorem InFace.sum_mem {p : U → ι → ℝ} {s : Fin (m + 1) → U} (h : InFace L p s)
    (x : stdSimplex ℝ (Fin (m + 1))) : ∑ i, x i • p (s i) ∈ L.stdRealization := by
  obtain ⟨M, hM, hp⟩ := h
  exact Set.mem_biUnion hM
    ((convex_closedFace M).sum_mem (fun i _ => x.2.1 i) x.2.2 fun i _ => hp i)

omit [DecidableEq U] in
/-- Tuples of vertices of a tuple in a face are in it. -/
theorem InFace.comp {p : U → ι → ℝ} {n n' : ℕ} {s : Fin n → U} (h : InFace L p s)
    (f : Fin n' → Fin n) : InFace L p (s ∘ f) :=
  h.imp fun _ hM => ⟨hM.1, fun i => hM.2 (f i)⟩

/-- The affine singular simplex on positions in a closed face, and a constant one otherwise. -/
noncomputable def affineSimplexIn (L : AbstractSimplicialComplex ι) [Nonempty L.stdRealization]
    (p : U → ι → ℝ) (s : Fin (m + 1) → U) :
    (TopCat.toSSet.obj (TopCat.of L.stdRealization)) _⦋m⦌ :=
  open Classical in
  if h : InFace L p s then
    SingularSimplex.ofMap ⟨fun x => ⟨_, h.sum_mem x⟩,
      Continuous.subtype_mk (SingularSimplex.affine fun i => p (s i)).continuous _⟩
  else SingularSimplex.ofMap (ContinuousMap.const _ (Classical.arbitrary _))

/-- The affine singular chain of a chain of tuples. -/
noncomputable def affineChain (L : AbstractSimplicialComplex ι) [Nonempty L.stdRealization]
    (p : U → ι → ℝ) (c : (Fin (m + 1) → U) →₀ ℤ) : singularChain L.stdRealization m :=
  c.mapDomain (affineSimplexIn L p)

variable [Nonempty L.stdRealization]

omit [DecidableEq U] in
/-- The affine simplex on positions in a face is affine. -/
theorem toMap_affineSimplexIn {p : U → ι → ℝ} {s : Fin (m + 1) → U} (h : InFace L p s)
    (x : stdSimplex ℝ (Fin (m + 1))) :
    (SingularSimplex.toMap (affineSimplexIn L p s) x : ι → ℝ) = ∑ i, x i • p (s i) := by
  rw [affineSimplexIn, dif_pos h, SingularSimplex.toMap_ofMap]
  rfl

omit [DecidableEq U] in
/-- The faces of an affine simplex are affine. -/
theorem δ_affineSimplexIn {p : U → ι → ℝ} {s : Fin (m + 2) → U} (h : InFace L p s)
    (i : Fin (m + 2)) :
    (TopCat.toSSet.obj (TopCat.of L.stdRealization)).δ i (affineSimplexIn L p s) =
      affineSimplexIn L p fun j => s (i.succAbove j) := by
  have h' : InFace L p fun j => s (i.succAbove j) := h.comp _
  refine SingularSimplex.ext_toMap fun x => Subtype.ext ?_
  rw [toMap_affineSimplexIn h', affineSimplexIn, dif_pos h, SingularSimplex.δ_ofMap,
    SingularSimplex.toMap_ofMap]
  exact SingularSimplex.affine_map (fun j => p (s j)) i.succAbove x

omit [DecidableEq U] in
/-- Pushing forward vertices and then placing them is placing the vertices. -/
theorem affineChain_push {V : Type} [DecidableEq V] (q : V → ι → ℝ) (φ : U → V)
    (c : (Fin (m + 1) → U) →₀ ℤ) : affineChain L q (push φ c) = affineChain L (q ∘ φ) c := by
  rw [affineChain, push, ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun s _ => ?_
  classical
  by_cases h : InFace L q (φ ∘ s)
  · have h' : InFace L (q ∘ φ) s := h
    refine SingularSimplex.ext_toMap fun x => Subtype.ext ?_
    rw [comp_apply, toMap_affineSimplexIn h, toMap_affineSimplexIn h']
    rfl
  · have h' : ¬ InFace L (q ∘ φ) s := h
    simp [affineSimplexIn, dif_neg h, dif_neg h']

omit [DecidableEq U] in
/-- The boundary of the affine chain of an alternating chain is the affine chain of its faces at
the first vertex, once for each vertex. -/
theorem singularChainBoundary_affineChain_of_swap {c : (Fin (m + 2) → U) →₀ ℤ}
    (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ Equiv.swap i j) = -c) {p : U → ι → ℝ}
    (hp : ∀ s ∈ c.support, InFace L p s) :
    singularChainBoundary _ (m + 1) (affineChain L p c) =
      ((m + 2 : ℕ) : ℤ) • affineChain L p (c.mapDomain Fin.tail) := by
  simp only [singularChainBoundary, affineChain, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rw [Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← natCast_zsmul]
  rw [Finsupp.mapDomain_congr (f := ((TopCat.toSSet.obj (TopCat.of L.stdRealization)).δ i : _ → _) ∘
      affineSimplexIn L p) (g := affineSimplexIn L p ∘ fun s j => s (i.succAbove j))
      fun s hs => δ_affineSimplexIn (hp s hs) i,
    Finsupp.mapDomain_comp, mapDomain_succAbove_of_swap hc, Finsupp.mapDomain_smul, smul_smul,
    ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul, Finsupp.mapDomain_comp]

/-- The affine chain of a cycle is a cycle. -/
theorem singularChainBoundary_affineChain {A : Set (Finset U)}
    {c : (Fin (m + 2) → U) →₀ ℤ} (hc : IsCycle A c) {p : U → ι → ℝ}
    (hp : ∀ s ∈ c.support, InFace L p s) :
    singularChainBoundary _ (m + 1) (affineChain L p c) = 0 := by
  rw [singularChainBoundary_affineChain_of_swap hc.mapDomain_swap hp, hc.mapDomain_tail,
    affineChain, Finsupp.mapDomain_zero, smul_zero]

omit [DecidableEq U] [Nonempty L.stdRealization] in
/-- The straight homotopy between two positions of the vertices `S` stays in `L`. -/
theorem segment_mem {S : Finset U} {p p' : U → ι → ℝ} {y : S → ℝ} (hy : y ∈ stdSimplex ℝ S)
    {s : Fin (m + 1) → U} (hys : ∀ x : S, y x ≠ 0 → (x : U) ∈ Set.range s)
    {M : Finset ι} (hM : M ∈ L.faces)
    (hp : ∀ i, p (s i) ∈ closedFace M ∧ p' (s i) ∈ closedFace M) (τ : unitInterval) :
    ∑ x, y x • ((1 - (τ : ℝ)) • p (x : U) + (τ : ℝ) • p' (x : U)) ∈ L.stdRealization := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun x => y x ≠ 0) fun x _ hx h0 => hx (by rw [h0, zero_smul])]
  refine Set.mem_biUnion hM ((convex_closedFace M).sum_mem (fun x _ => hy.1 x) ?_ fun x hx => ?_)
  · rw [Finset.sum_filter_ne_zero]
    exact hy.2
  · obtain ⟨i, hi⟩ := hys x (Finset.mem_filter.1 hx).2
    rw [← hi]
    exact convex_closedFace M (hp i).1 (hp i).2 (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel _ _)

/-- **Positions in common closed faces give chains homologous relative to the faces.**  For an
alternating chain the two affine chains differ by a boundary and a chain carried by a set that
contains a closed face with both positions of each face of the chain at the first vertex. -/
theorem exists_boundary_affineChain_sub_of_swap {c : (Fin (m + 2) → U) →₀ ℤ}
    (hc : ∀ i j, i ≠ j → c.mapDomain (· ∘ Equiv.swap i j) = -c) {p p' : U → ι → ℝ}
    (hp : ∀ s ∈ c.support, ∃ M ∈ L.faces, ∀ i, p (s i) ∈ closedFace M ∧ p' (s i) ∈ closedFace M)
    {S : Set L.stdRealization}
    (hS : ∀ r ∈ (c.mapDomain Fin.tail).support, ∃ b : Finset ι,
      (∀ y : L.stdRealization, (y : ι → ℝ) ∈ closedFace b → y ∈ S) ∧
        ∀ i, p (r i) ∈ closedFace b ∧ p' (r i) ∈ closedFace b) :
    ∃ w u, u ∈ singularChainsIn L.stdRealization S (m + 1) ∧
      singularChainBoundary L.stdRealization (m + 2) w =
        affineChain L p' c - affineChain L p c + u := by
  classical
  rcases eq_or_ne c 0 with rfl | hne
  · exact ⟨0, 0, Submodule.zero_mem _, by simp [affineChain]⟩
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.2 hne
  -- the space of the simplices of the chain
  let V : Finset U := c.support.biUnion fun s => Finset.univ.image s
  let D : AbstractSimplicialComplex V :=
    { faces := {M | M.Nonempty ∧ ∃ s ∈ c.support, ∀ x ∈ M, (x : U) ∈ Set.range s}
      isRelLowerSet_faces := fun M ⟨hne, s, hs, hM⟩ =>
        ⟨hne, fun b hb hb' => ⟨hb', s, hs, fun x hx => hM x (hb hx)⟩⟩
      singleton_mem := fun x => by
        obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.1 x.2
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
        exact ⟨Finset.singleton_nonempty x, s, hs, fun y hy => ⟨i, by
          rw [Finset.mem_singleton.1 hy, hi]⟩⟩ }
  have hV : ∀ s ∈ c.support, ∀ i, s i ∈ V := fun s hs i =>
    Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  let e : U → V → ℝ := fun u x => if (x : U) = u then 1 else 0
  have he : ∀ s ∈ c.support, InFace D e s := fun s hs => by
    refine ⟨Finset.univ.filter fun x : V => (x : U) ∈ Set.range s,
      ⟨⟨⟨s 0, hV s hs 0⟩, by simp⟩, s, hs, fun x hx => (Finset.mem_filter.1 hx).2⟩, fun i => ?_⟩
    refine ⟨⟨fun x => by simp only [e]; split_ifs <;> norm_num, ?_⟩, fun x hx => ?_⟩
    · rw [Finset.sum_eq_single (⟨s i, hV s hs i⟩ : V) (fun x _ hx => if_neg fun h =>
        hx (Subtype.ext h)) fun h => absurd (Finset.mem_univ _) h]
      simp
    · exact if_neg fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, h.symm⟩)
  have : Nonempty D.stdRealization := ⟨⟨_, (he s₀ hs₀).sum_mem stdSimplex.barycenter⟩⟩
  have hmem : ∀ (y : D.stdRealization) (τ : unitInterval),
      ∑ x, y.1 x • ((1 - (τ : ℝ)) • p (x : U) + (τ : ℝ) • p' (x : U)) ∈ L.stdRealization := by
    intro y τ
    obtain ⟨M, hM, hy⟩ := Set.mem_iUnion₂.1 y.2
    obtain ⟨-, s, hs, hMs⟩ := hM
    obtain ⟨M', hM', hp'⟩ := hp s hs
    exact segment_mem hy.1 (fun x hx => hMs x (by_contra fun h => hx (hy.2 x h))) hM' hp' τ
  have hcont : Continuous fun z : unitInterval × D.stdRealization =>
      ∑ x, z.2.1 x • ((1 - (z.1 : ℝ)) • p (x : U) + (z.1 : ℝ) • p' (x : U)) := by
    refine continuous_finsetSum _ fun x _ => ?_
    have h1 : Continuous fun z : unitInterval × D.stdRealization => z.2.1 x :=
      (continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  let H : C(unitInterval × D.stdRealization, L.stdRealization) :=
    ⟨fun z => ⟨_, hmem z.2 z.1⟩, Continuous.subtype_mk hcont _⟩
  have hends : ∀ (τ : unitInterval) (r : U → ι → ℝ),
      (∀ u, r u = (1 - (τ : ℝ)) • p u + (τ : ℝ) • p' u) → (∀ s ∈ c.support, InFace L r s) →
      singularChainPush (m + 1) (homotopySlice H τ) (affineChain D e c) = affineChain L r c := by
    intro τ r hr hrs
    simp only [singularChainPush, affineChain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun s hs => SingularSimplex.ext_toMap fun t => Subtype.ext ?_
    rw [toMap_affineSimplexIn (hrs s hs)]
    show ∑ x, (SingularSimplex.toMap (affineSimplexIn D e s) t : V → ℝ) x • _ = _
    rw [toMap_affineSimplexIn (he s hs)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, Finset.sum_eq_single (⟨s i, hV s hs i⟩ : V) (fun x _ hx => by
        rw [show e (s i) x = 0 from if_neg fun h => hx (Subtype.ext h), zero_smul])
      fun h => absurd (Finset.mem_univ _) h, show e (s i) ⟨s i, hV s hs i⟩ = 1 from if_pos rfl,
      one_smul, hr]
    rfl
  refine ⟨prismOperator H (m + 1) (affineChain D e c),
    -((m + 2 : ℕ) : ℤ) • prismOperator H m (affineChain D e (c.mapDomain Fin.tail)), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ ?_
    refine prismOperator_mem_singularChainsIn H m
      (S := {y | ∀ τ, H (τ, y) ∈ S}) (fun y hy τ => hy τ) ((mem_singularChainsIn_iff _).2 ?_)
    intro σ hσ t τ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    obtain ⟨b, hbS, hb⟩ := hS r hr
    obtain ⟨s, hs, hsr⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    have her : InFace D e r := hsr ▸ (he s hs).comp Fin.succ
    refine hbS _ ?_
    show ∑ x, (SingularSimplex.toMap (affineSimplexIn D e r) t : V → ℝ) x • _ ∈ _
    rw [toMap_affineSimplexIn her]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun i => t i • ((1 - (τ : ℝ)) • p (r i) + (τ : ℝ) • p' (r i)))
      fun i _ => ?_]
    · exact (convex_closedFace b).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ =>
        convex_closedFace b (hb i).1 (hb i).2 (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel _ _)
    · have hri : r i ∈ V := hsr ▸ hV s hs i.succ
      rw [← Finset.smul_sum, Finset.sum_eq_single (⟨r i, hri⟩ : V) (fun x _ hx => by
          rw [show e (r i) x = 0 from if_neg fun h => hx (Subtype.ext h), zero_smul])
        fun h => absurd (Finset.mem_univ _) h, show e (r i) ⟨r i, hri⟩ = 1 from if_pos rfl, one_smul]
  · rw [singularChainBoundary_prismOperator_succ, singularChainBoundary_affineChain_of_swap hc he,
      map_smul, neg_smul, hends 1 p' (fun u => by simp) fun s hs => (hp s hs).imp fun M hM =>
        ⟨hM.1, fun i => (hM.2 i).2⟩,
      hends 0 p (fun u => by simp) fun s hs => (hp s hs).imp fun M hM =>
        ⟨hM.1, fun i => (hM.2 i).1⟩]
    abel

/-- **Positions in common closed faces give homologous chains.** -/
theorem exists_boundary_affineChain_sub {A : Set (Finset U)} {c : (Fin (m + 2) → U) →₀ ℤ}
    (hc : IsCycle A c) {p p' : U → ι → ℝ}
    (hp : ∀ s ∈ c.support, ∃ M ∈ L.faces, ∀ i, p (s i) ∈ closedFace M ∧ p' (s i) ∈ closedFace M) :
    ∃ w, singularChainBoundary L.stdRealization (m + 2) w =
      affineChain L p' c - affineChain L p c := by
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_affineChain_sub_of_swap hc.mapDomain_swap hp (S := ∅)
    fun r hr => absurd hr (by simp [hc.mapDomain_tail])
  exact ⟨w, by rw [hw, eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left hu
    hu, add_zero]⟩

omit [DecidableEq U] in
/-- A map that is affine on the simplices takes the affine chain to that of the images. -/
theorem singularChainPush_affineChain [Nonempty K.stdRealization]
    (G : C(L.stdRealization, K.stdRealization)) {p : U → ι → ℝ} {q : U → κ → ℝ}
    {c : (Fin (m + 1) → U) →₀ ℤ} (hp : ∀ s ∈ c.support, InFace L p s)
    (hq : ∀ s ∈ c.support, InFace K q s)
    (hG : ∀ s ∈ c.support, ∀ (x : stdSimplex ℝ (Fin (m + 1))) (y : L.stdRealization),
      (y : ι → ℝ) = ∑ i, x i • p (s i) → (G y : κ → ℝ) = ∑ i, x i • q (s i)) :
    singularChainPush m G (affineChain L p c) = affineChain K q c := by
  simp only [singularChainPush, affineChain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun s hs => SingularSimplex.ext_toMap fun t => Subtype.ext ?_
  rw [toMap_affineSimplexIn (hq s hs)]
  exact hG s hs t _ (toMap_affineSimplexIn (hp s hs) t)

end Canon.Stellar
