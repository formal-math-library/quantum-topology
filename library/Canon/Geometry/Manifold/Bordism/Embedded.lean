import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space

universe u v w

open CategoryTheory Manifold Set Simplicial Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Manifold

section EmbeddingTopology

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type v} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ F H)

/-- The `k`-th derivative of a smooth map `M → E` read in the preferred chart at `x`, a continuous
map on the target of the chart. -/
def chartDerivative (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (f : C^∞⟮I, M; 𝓘(ℝ, E), E⟯) (x : M) (k : ℕ) : C((extChartAt I x).target, F [×k]→L[ℝ] E) :=
  ⟨(extChartAt I x).target.domRestrict
      (iteratedFDerivWithin ℝ k (⇑f ∘ (extChartAt I x).symm) (extChartAt I x).target),
    continuousOn_iff_continuous_domRestrict.1
      ((contMDiffOn_iff_contDiffOn.1
        (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).continuousOn_iteratedFDerivWithin
          (mod_cast le_top) (uniqueDiffOn_extChartAt_target x))⟩

/-- The weak `C^∞` topology on the smooth maps `M → E`: uniform convergence of every derivative
on compact subsets of the charts. -/
@[instance_reducible]
def smoothMapTopology (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    TopologicalSpace C^∞⟮I, M; 𝓘(ℝ, E), E⟯ :=
  ⨅ p : M × ℕ, .induced (fun f => chartDerivative E I M f p.1 p.2) inferInstance

/-- `Emb(M, E)` with the subspace topology of `C^∞(M, E)`. -/
def Emb (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  {f : C^∞⟮I, M; 𝓘(ℝ, E), E⟯ // IsSmoothEmbedding I 𝓘(ℝ, E) ∞ f}

instance (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    TopologicalSpace (Emb E I M) :=
  .induced Subtype.val (smoothMapTopology E I M)

/-- The finest topology on `S` for which, for every compact manifold `M` on the model `I`, the
image map from the embeddings `M → E` with image in `S` is continuous. -/
@[instance_reducible]
def imageTopology (S : Set (Set E)) : TopologicalSpace S :=
  ⨆ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
    (_ : CompactSpace M),
    coinduced (fun f : {f : Emb E I M // range f.1 ∈ S} => (⟨range f.1.1, f.2⟩ : S)) inferInstance

theorem isOpen_imageTopology_iff {S : Set (Set E)} {U : Set S} :
    IsOpen[imageTopology E I S] U ↔ ∀ (M : Type u) (_ : TopologicalSpace M)
      (_ : ChartedSpace H M) (_ : IsManifold I ∞ M) (_ : CompactSpace M),
      IsOpen ((fun f : {f : Emb E I M // range f.1 ∈ S} => (⟨range f.1.1, f.2⟩ : S)) ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

end EmbeddingTopology

section Levels

variable (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)

/-- `Sub₀(V)`: compact subsets of `V` that are smooth embedded `(n-1)`-submanifolds, for `n ≥ 1`
(the standing assumption of §2.2, carried by `[NeZero n]`).
See more: Lurie, On the classification of topological field theories, Notation 2.2.1 (Sub0(V)).
See more: Lurie, On the classification of topological field theories, Notation 2.2.1.
Catalogue: qt-def-sub-0-v-closed-n-1-submanifolds-of-a-vector-space. -/
def closedSubmanifolds [NeZero n] : Set (Set V) :=
  {M | M ∈ embeddedSubmanifolds 𝓘(ℝ, V) V (n - 1) ∧ IsCompact M}

/-- The topology of `Sub₀(V)`: `W` is open exactly when, for every compact `(n-1)`-manifold `M`
without boundary, the smooth embeddings of `M` in `V` with image in `W` are open among all smooth
embeddings of `M` in `V`, these carrying the weak `C^∞` topology. -/
@[instance_reducible]
def closedSubmanifoldsTopology [NeZero n] : TopologicalSpace (closedSubmanifolds V n) :=
  imageTopology V (𝓡 (n - 1)) (closedSubmanifolds V n)

variable [NeZero n]

/-- `Sub(V)`: the compact subsets `M` of `V × [0, 1]` with the structure of a smooth
`n`-manifold with boundary, smoothly embedded in `V × ℝ`, that meet the two ends `V × {0}` and
`V × {1}` exactly in their boundary.

See more: lurie-classification-tft-cobordism-hypothesis p.35
See more: lurie-classification-tft-cobordism-hypothesis p.35
Convention: `V` is meant finite-dimensional; the definition makes sense for every normed space. -/
def properSubmanifolds : Set (Set (V × ℝ)) :=
  {M | IsCompact M ∧ M ⊆ {p | p.2 ∈ Icc 0 1} ∧ ∃ _ : ChartedSpace (EuclideanHalfSpace n) M,
    IsManifold (𝓡∂ n) ∞ M ∧ IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : M → V × ℝ) ∧
    Subtype.val '' (𝓡∂ n).boundary M = M ∩ {p | p.2 = 0 ∨ p.2 = 1}}

/-- The topology of `Sub(V)`: `W` is open exactly when, for every compact `n`-manifold `M`, perhaps
with boundary, the proper smooth embeddings of `M` in `V × [0, 1]` with image in `W` are open
among all of them, these carrying the weak `C^∞` topology. -/
@[instance_reducible]
def properSubmanifoldsTopology : TopologicalSpace (properSubmanifolds V n) :=
  imageTopology (V × ℝ) (𝓡∂ n) (properSubmanifolds V n)

/-- The topologies of `Sub₀(V)` and of `Sub(V)`: a set of submanifolds is open exactly when, for
every compact manifold `M` of the right dimension (closed for `Sub₀(V)`, perhaps with boundary for
`Sub(V)`), the smooth embeddings of `M` with image in it are open among those with image in the
whole space, in the weak `C^∞` topology.

See more: lurie-classification-tft-cobordism-hypothesis p.35
See more: lurie-classification-tft-cobordism-hypothesis p.35
Convention: `M` runs over all compact manifolds in `V`'s universe, so over all diffeomorphism types. An embedding in `V × ℝ` with image in `Sub(V)` is the source's proper embedding in `V × [0, 1]`. `C^∞(M, V)`: uniform convergence of each derivative on compacta of charts. `V` is meant finite-dimensional. -/
def subTopologies :
    TopologicalSpace (closedSubmanifolds V n) × TopologicalSpace (properSubmanifolds V n) :=
  (closedSubmanifoldsTopology V n, properSubmanifoldsTopology V n)

instance : TopologicalSpace (closedSubmanifolds V n) := (subTopologies V n).1

instance : TopologicalSpace (properSubmanifolds V n) := (subTopologies V n).2

/-- `M ⋔ V × {c}`: each point `x ∈ M` of height `c` starts a smooth curve `γ` that stays in `M`
for small `s ≥ 0` and has velocity `γ'(0)` of nonzero height. Curves are one-sided so that this
is satisfiable at the boundary of `M` (the end levels of a bordism), where inward velocities span
`T_x M`; at interior points it says that `T_x M` is not horizontal.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
def IsTransverseAt (M : Set (V × ℝ)) (c : ℝ) : Prop :=
  ∀ x ∈ M, x.2 = c → ∃ γ : ℝ → V × ℝ, ContDiff ℝ ∞ γ ∧ γ 0 = x ∧
    (∀ᶠ s in 𝓝[≥] 0, γ s ∈ M) ∧ (deriv γ 0).2 ≠ 0

/-- The slab `V × [a, b]`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
def slab (a b : ℝ) : Set (V × ℝ) := Prod.snd ⁻¹' Icc a b

/-- `M ⊆ V × [a, b]` moved to `V × [0, 1]` by the linear reparametrisation `s ↦ a + (b - a) s`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
def rescale (a b : ℝ) (M : Set (V × ℝ)) : Set (V × ℝ) :=
  (fun p => (p.1, a + (b - a) * p.2)) ⁻¹' M

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Two slabs meet in the preimage of the intersection of their intervals.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
@[simp] theorem slab_inter_slab (a b c d : ℝ) :
    slab V a b ∩ slab V c d = Prod.snd ⁻¹' (Icc a b ∩ Icc c d) := rfl

/-- `(t₀ < ⋯ < t_k; M)` is a `k`-simplex of `SemiCob(n)^V`: `M ⊆ V × [t₀, t_k]`, each slice
`M ∩ V × {tᵢ}` lies in `Sub₀(V)`, each piece `M ∩ V × [tᵢ, tⱼ]` (`i < j`), rescaled, in `Sub(V)`,
transverse to every level `tₗ` with `i ≤ l ≤ j`, its two end levels included (so `M` meets every
`V × {tᵢ}` transversely). For `k = 0` this is `ℝ × Sub₀(V)`. For `k > 0` the source asks for
`t₀ < ⋯ < t_k`, the whole rescaled `M` in `Sub(V)` and `M` transverse to every `V × {tᵢ}`, which
this definition implies (`IsSemiCob.printed` in the tests); it asks in addition for the slices
and the pieces between two levels, which the faces of `SemiCob(n)^V_•` use.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
def IsSemiCob {k : ℕ} (t : Fin (k + 1) → ℝ) (M : Set (V × ℝ)) : Prop :=
  StrictMono t ∧ M ⊆ slab V (t 0) (t (Fin.last k)) ∧
    (∀ i, {v | (v, t i) ∈ M} ∈ closedSubmanifolds V n) ∧ ∀ i j, i < j →
      rescale V (t i) (t j) (M ∩ slab V (t i) (t j)) ∈ properSubmanifolds V n ∧
        ∀ l, i ≤ l → l ≤ j → IsTransverseAt V (M ∩ slab V (t i) (t j)) (t l)

/-- Subbasic open sets of pairs `(t, M)`: `t ∈ O`, a slice in `G ⊆ Sub₀(V)`, a piece in
`G ⊆ Sub(V)`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
def slabGenerators (k : ℕ) : Set (Set ((Fin (k + 1) → ℝ) × Set (V × ℝ))) :=
  {U | ∃ O : Set (Fin (k + 1) → ℝ), IsOpen O ∧ U = Prod.fst ⁻¹' O} ∪
  {U | ∃ (i : Fin (k + 1)) (G : Set (closedSubmanifolds V n)), IsOpen G ∧
    U = {p | ∃ h : {v | (v, p.1 i) ∈ p.2} ∈ closedSubmanifolds V n, ⟨_, h⟩ ∈ G}} ∪
  {U | ∃ (i j : Fin (k + 1)) (G : Set (properSubmanifolds V n)), IsOpen G ∧
    U = {p | p.1 i < p.1 j ∧ ∃ h : rescale V (p.1 i) (p.1 j) (p.2 ∩ slab V (p.1 i) (p.1 j)) ∈
      properSubmanifolds V n, ⟨_, h⟩ ∈ G}}

/-- The underlying set of `SemiCob(n)^V_k` only; its topology is the separate instance below,
generated by `t`, slices and pieces.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
abbrev SemiCob (k : ℕ) : Type u :=
  {p : (Fin (k + 1) → ℝ) × Set (V × ℝ) // IsSemiCob V n p.1 p.2}

/-- The topology of `SemiCob(n)^V_k`: generated by `t`, the slices in `Sub₀(V)` and the rescaled
pieces in `Sub(V)`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
instance (k : ℕ) : TopologicalSpace (SemiCob V n k) :=
  .induced Subtype.val (generateFrom (slabGenerators V n k))

/-- The face `f^*(t; M) = (t ∘ f; M ∩ V × [t_{f 0}, t_{f k}])` along `f : [k] ↪ [m]`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3.
Catalogue: qt-def-semicob-n-v-k-and-the-semisimplicial-space-semicob-n-v. -/
def SemiCob.face {k m : ℕ} (f : Fin (k + 1) ↪o Fin (m + 1)) (x : SemiCob V n m) :
    SemiCob V n k :=
  ⟨(x.1.1 ∘ f, x.1.2 ∩ slab V (x.1.1 (f 0)) (x.1.1 (f (Fin.last k)))), by
    obtain ⟨⟨t, M⟩, ht, -, hs, hp⟩ := x
    have h0 i := ht.monotone (f.monotone (Fin.zero_le i))
    have h1 i := ht.monotone (f.monotone (Fin.le_last i))
    refine ⟨ht.comp f.strictMono, inter_subset_right, fun i => ?_, fun i j hij => ?_⟩
    · have e : {v | (v, t (f i)) ∈ M ∩ slab V (t (f 0)) (t (f (Fin.last k)))} =
          {v | (v, t (f i)) ∈ M} :=
        ext fun v => ⟨fun h => h.1, fun h => ⟨h, mem_Icc.2 ⟨h0 i, h1 i⟩⟩⟩
      simpa only [Function.comp_apply, e] using hs (f i)
    · simp only [Function.comp_apply, inter_assoc, slab_inter_slab, Icc_inter_Icc,
        max_eq_right (h0 i), min_eq_right (h1 j)]
      exact ⟨(hp _ _ (f.lt_iff_lt.2 hij)).1, fun l hil hlj =>
        (hp _ _ (f.lt_iff_lt.2 hij)).2 (f l) (f.le_iff_le.2 hil) (f.le_iff_le.2 hlj)⟩⟩

/-- The semisimplicial space `SemiCob(n)^V_•`: its `k`-simplices are the pairs
`(t₀ < ⋯ < t_k; M)` of `SemiCob(n)^V_k`, and the face along a strictly increasing
`f : [k] → [m]` is the restriction `(t; M) ↦ (t ∘ f; M ∩ V × [t_{f 0}, t_{f k}])`.
The space of `k`-simplices has the topology generated by the times `t`, the slices
`M ∩ V × {tᵢ}` in `Sub₀(V)` and the pieces `M ∩ V × [tᵢ, tⱼ]`, rescaled to `V × [0, 1]`, in
`Sub(V)`; for `k = 0` it is `ℝ × Sub₀(V)`.

See more: lurie-classification-tft-cobordism-hypothesis p.35
See more: lurie-classification-tft-cobordism-hypothesis p.35
Convention: `V` is meant finite-dimensional. Slices and intermediate pieces are asked for and generate open sets, so that faces are maps of spaces. -/
def semiCob : SemiSimplicialObject TopCat.{u} where
  obj k := TopCat.of (SemiCob V n k.unop.len)
  map {a b} θ := TopCat.ofHom ⟨SemiCob.face V n (SemiSimplexCategory.homEquiv θ.unop), by
    set f := SemiSimplexCategory.homEquiv θ.unop
    let _ : TopologicalSpace ((Fin (b.unop.len + 1) → ℝ) × Set (V × ℝ)) :=
      generateFrom (slabGenerators V n _)
    let _ : TopologicalSpace ((Fin (a.unop.len + 1) → ℝ) × Set (V × ℝ)) :=
      generateFrom (slabGenerators V n _)
    refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
    have e : ∀ x : SemiCob V n a.unop.len, ∀ c, x.1.1 (f 0) ≤ c → c ≤ x.1.1 (f (Fin.last _)) →
        ∀ d, d ≤ x.1.1 (f (Fin.last _)) → (x.1.2 ∩ slab V (x.1.1 (f 0)) (x.1.1 (f (Fin.last _))))
          ∩ slab V c d = x.1.2 ∩ slab V c d := fun x c hc _ d hd => by
      ext q; simp only [slab, mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hc.trans h.2.1, h.2.2.trans hd⟩, h.2⟩⟩
    have hm (x : SemiCob V n a.unop.len) i := x.2.1.monotone (f.monotone (Fin.zero_le i))
    have hM (x : SemiCob V n a.unop.len) i := x.2.1.monotone (f.monotone (Fin.le_last i))
    rintro U ((⟨O, hO, rfl⟩ | ⟨i, G, hG, rfl⟩) | ⟨i, j, G, hG, rfl⟩)
    · exact isOpen_induced (isOpen_generateFrom_of_mem (g := slabGenerators V n _) (Or.inl (Or.inl
        ⟨_, hO.preimage (continuous_pi fun i => continuous_apply (f i)), rfl⟩)))
    · refine isOpen_induced_iff.2 ⟨_, isOpen_generateFrom_of_mem (g := slabGenerators V n _)
        (Or.inl (Or.inr ⟨f i, G, hG, rfl⟩)), ext fun x => ?_⟩
      have : {v | (v, x.1.1 (f i)) ∈ x.1.2 ∩ slab V (x.1.1 (f 0)) (x.1.1 (f (Fin.last _)))} =
          {v | (v, x.1.1 (f i)) ∈ x.1.2} :=
        ext fun v => ⟨fun h => h.1, fun h => ⟨h, mem_Icc.2 ⟨hm x i, hM x i⟩⟩⟩
      change (∃ h, _) ↔ (∃ h, _)
      simp only [SemiCob.face, Function.comp_apply, this]
    · refine isOpen_induced_iff.2 ⟨_, isOpen_generateFrom_of_mem (g := slabGenerators V n _)
        (Or.inr ⟨f i, f j, G, hG, rfl⟩), ext fun x => ?_⟩
      change (_ ∧ ∃ h, _) ↔ (_ ∧ ∃ h, _)
      simp only [SemiCob.face, Function.comp_apply, e x _ (hm x i) (hM x i) _ (hM x j)]⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change x.1.1 ∘ SemiSimplexCategory.homEquiv (𝟙 k).unop = x.1.1
      rw [unop_id, SemiSimplexCategory.homEquiv_id]; rfl
    · change x.1.2 ∩ slab V (x.1.1 (SemiSimplexCategory.homEquiv (𝟙 k).unop 0))
        (x.1.1 (SemiSimplexCategory.homEquiv (𝟙 k).unop (Fin.last _))) = x.1.2
      rw [unop_id, SemiSimplexCategory.homEquiv_id]; exact inter_eq_left.2 x.2.2.1
  map_comp {a b c} f g := ConcreteCategory.hom_ext _ _ fun x => by
    have h := x.2.1.monotone
    have e := (SemiSimplexCategory.homEquiv f.unop).monotone
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change x.1.1 ∘ SemiSimplexCategory.homEquiv (f ≫ g).unop = (x.1.1 ∘ _) ∘ _
      rw [unop_comp, SemiSimplexCategory.homEquiv_comp]; rfl
    · change x.1.2 ∩ slab V (x.1.1 (SemiSimplexCategory.homEquiv (f ≫ g).unop 0))
        (x.1.1 (SemiSimplexCategory.homEquiv (f ≫ g).unop (Fin.last _))) = _
      rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
      show x.1.2 ∩ slab V (x.1.1 (SemiSimplexCategory.homEquiv f.unop
          (SemiSimplexCategory.homEquiv g.unop 0))) (x.1.1 (SemiSimplexCategory.homEquiv f.unop
          (SemiSimplexCategory.homEquiv g.unop (Fin.last _)))) =
        (x.1.2 ∩ slab V (x.1.1 (SemiSimplexCategory.homEquiv f.unop 0))
          (x.1.1 (SemiSimplexCategory.homEquiv f.unop (Fin.last _)))) ∩
        slab V (x.1.1 (SemiSimplexCategory.homEquiv f.unop (SemiSimplexCategory.homEquiv g.unop 0)))
          (x.1.1 (SemiSimplexCategory.homEquiv f.unop
            (SemiSimplexCategory.homEquiv g.unop (Fin.last _))))
      ext q; simp only [slab, mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun hq => ⟨⟨hq.1, (h (e (Fin.zero_le _))).trans hq.2.1,
        hq.2.2.trans (h (e (Fin.le_last _)))⟩, hq.2⟩, fun hq => ⟨hq.1.1, hq.2⟩⟩

end Levels

section Colim

variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) [NeZero n]

/-- `(t, M ⊆ V × ℝ) ↦ (t, M ⊆ W × ℝ)`, along the inclusion of a subspace `V ⊆ W`: a piece of
the colimit `semiCobColim` (its carrier `SemiCobColim`, the `⨆`-coinduced topology, the faces),
the map on pairs beneath the map from `SemiCob(n)^V_k` into it; it is injective and, for
`V ≤ V'`, factors through the push to `V'` (`pushPair_injective` and `pushPair_factor`).
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
See more: Lurie, On the classification of topological field theories, p. 35, prose following
Definition 2.2.3.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
def pushPair {V : Submodule ℝ W} {k : ℕ} (p : (Fin (k + 1) → ℝ) × Set (V × ℝ)) :
    (Fin (k + 1) → ℝ) × Set (W × ℝ) :=
  (p.1, Prod.map Subtype.val id '' p.2)

/-- `SemiCob(n)_k = lim_→ SemiCob(n)^V_k` over finite-dimensional `V ⊆ W`: the union of the images
in `W × ℝ`, with the final topology of the inclusions.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
See more: Lurie, On the classification of topological field theories, p. 35, prose following
Definition 2.2.3.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
abbrev SemiCobColim (k : ℕ) : Type u :=
  {p : (Fin (k + 1) → ℝ) × Set (W × ℝ) //
    ∃ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V) (x : SemiCob V n k), pushPair W x.1 = p}

/-- The topology of `SemiCob(n)_k`: the final topology of the inclusions of the
`SemiCob(n)^V_k`, `V ⊆ W` finite-dimensional. -/
@[instance_reducible]
def semiCobColimTopology (k : ℕ) : TopologicalSpace (SemiCobColim W n k) :=
  ⨆ V : {V : Submodule ℝ W // FiniteDimensional ℝ V}, coinduced (fun x : SemiCob V.1 n k =>
    (⟨pushPair W x.1, V.1, V.2, x, rfl⟩ : SemiCobColim W n k))
    ((semiCob V.1 n).obj (Opposite.op ⟨k⟩)).str

instance (k : ℕ) : TopologicalSpace (SemiCobColim W n k) := semiCobColimTopology W n k

/-- The inclusion of `SemiCob(n)^V_k` into `SemiCob(n)_k` is continuous. -/
theorem continuous_pushPair (V : Submodule ℝ W) [hV : FiniteDimensional ℝ V] (k : ℕ) :
    Continuous fun x : SemiCob V n k => (⟨pushPair W x.1, V, hV, x, rfl⟩ : SemiCobColim W n k) :=
  continuous_iSup_rng (i := ⟨V, hV⟩) continuous_coinduced_rng

/-- Cutting commutes with the inclusion of `V × ℝ` in `W × ℝ`. -/
theorem pushPair_inter_slab {V : Submodule ℝ W} {k : ℕ} (t : Fin (k + 1) → ℝ) (M : Set (V × ℝ))
    (a b : ℝ) :
    pushPair W (t, M ∩ slab V a b) = (t, (pushPair W (t, M)).2 ∩ slab W a b) :=
  Prod.ext rfl (by
    simp only [pushPair]
    exact image_inter_preimage (Prod.map Subtype.val id) M (slab W a b))

/-- The face of `SemiCob(n)_m` along `f : [k] ↪ [m]`: restriction to `[t_{f 0}, t_{f k}]`. -/
def SemiCobColim.face {k m : ℕ} (f : Fin (k + 1) ↪o Fin (m + 1)) (p : SemiCobColim W n m) :
    SemiCobColim W n k :=
  ⟨(p.1.1 ∘ f, p.1.2 ∩ slab W (p.1.1 (f 0)) (p.1.1 (f (Fin.last k)))), by
    obtain ⟨V, hV, x, hx⟩ := p.2
    exact ⟨V, hV, SemiCob.face V n f x, by rw [← hx]; exact pushPair_inter_slab W _ _ _ _⟩⟩

/-- The faces of `SemiCob(n)_•` are continuous. -/
theorem SemiCobColim.continuous_face {a b : SemiSimplexCategoryᵒᵖ} (θ : a ⟶ b) :
    Continuous (SemiCobColim.face W n (SemiSimplexCategory.homEquiv θ.unop)) :=
  continuous_iSup_dom.2 fun V => continuous_coinduced_dom.2 <|
    have := V.2
    ((continuous_pushPair W n V.1 _).comp ((semiCob V.1 n).map θ).hom.continuous).congr
      fun _ => Subtype.ext (pushPair_inter_slab W _ _ _ _)

/-- The semisimplicial space `SemiCob(n)_•`: levelwise the colimit of `SemiCob(n)^V_k` over the
finite-dimensional subspaces `V` of `W`, which is the union of their images in `W × ℝ` with the
final topology of the inclusions; faces are by restriction.

See more: lurie-classification-tft-cobordism-hypothesis p.35
See more: lurie-classification-tft-cobordism-hypothesis p.35
Convention: the source takes `W = ℝ^∞`, infinite-dimensional. The colimit is defined for every normed space `W`, whose norm plays no part beyond the topology of its finite-dimensional subspaces. -/
def semiCobColim : SemiSimplicialObject TopCat.{u} where
  obj k := TopCat.of (SemiCobColim W n k.unop.len)
  map {_ _} θ := TopCat.ofHom
    ⟨SemiCobColim.face W n (SemiSimplexCategory.homEquiv θ.unop),
      SemiCobColim.continuous_face W n θ⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨V, hV, x, hx⟩ := p.2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1.1 ∘ SemiSimplexCategory.homEquiv (𝟙 k).unop = p.1.1
      rw [unop_id, SemiSimplexCategory.homEquiv_id]; rfl
    · change p.1.2 ∩ slab W (p.1.1 (SemiSimplexCategory.homEquiv (𝟙 k).unop 0))
        (p.1.1 (SemiSimplexCategory.homEquiv (𝟙 k).unop (Fin.last _))) = p.1.2
      rw [unop_id, SemiSimplexCategory.homEquiv_id]
      refine inter_eq_left.2 ?_
      rw [← hx]; rintro _ ⟨q, hq, rfl⟩; exact x.2.2.1 hq
  map_comp {a b c} f g := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨V, hV, x, hx⟩ := p.2
    have h : Monotone p.1.1 := by rw [← hx]; exact x.2.1.monotone
    have e := (SemiSimplexCategory.homEquiv f.unop).monotone
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1.1 ∘ SemiSimplexCategory.homEquiv (f ≫ g).unop = (p.1.1 ∘ _) ∘ _
      rw [unop_comp, SemiSimplexCategory.homEquiv_comp]; rfl
    · change p.1.2 ∩ slab W (p.1.1 (SemiSimplexCategory.homEquiv (f ≫ g).unop 0))
        (p.1.1 (SemiSimplexCategory.homEquiv (f ≫ g).unop (Fin.last _))) = _
      rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
      show p.1.2 ∩ slab W (p.1.1 (SemiSimplexCategory.homEquiv f.unop
          (SemiSimplexCategory.homEquiv g.unop 0))) (p.1.1 (SemiSimplexCategory.homEquiv f.unop
          (SemiSimplexCategory.homEquiv g.unop (Fin.last _)))) =
        (p.1.2 ∩ slab W (p.1.1 (SemiSimplexCategory.homEquiv f.unop 0))
          (p.1.1 (SemiSimplexCategory.homEquiv f.unop (Fin.last _)))) ∩
        slab W (p.1.1 (SemiSimplexCategory.homEquiv f.unop (SemiSimplexCategory.homEquiv g.unop 0)))
          (p.1.1 (SemiSimplexCategory.homEquiv f.unop
            (SemiSimplexCategory.homEquiv g.unop (Fin.last _))))
      ext q; simp only [slab, mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun hq => ⟨⟨hq.1, (h (e (Fin.zero_le _))).trans hq.2.1,
        hq.2.2.trans (h (e (Fin.le_last _)))⟩, hq.2⟩, fun hq => ⟨hq.1.1, hq.2⟩⟩

/-- The cocone map `SemiCob(n)^V_k → SemiCob(n)_k` of a finite-dimensional `V ⊆ W`.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
def SemiCob.toColim (V : Submodule ℝ W) [FiniteDimensional ℝ V] {k : ℕ} :
    C(SemiCob V n k, SemiCobColim W n k) where
  toFun x := ⟨pushPair W x.1, V, inferInstance, x, rfl⟩
  continuous_toFun := continuous_pushPair W n V k

/-- The cocone map `SemiCob(n)^V_• → SemiCob(n)_•` of a finite-dimensional `V ⊆ W`, a map of
semisimplicial spaces.
See more: Lurie, On the classification of topological field theories, Definition 2.2.3, concluding
paragraph.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
def semiCobColimι (V : Submodule ℝ W) [FiniteDimensional ℝ V] :
    semiCob V n ⟶ semiCobColim W n where
  app k := TopCat.ofHom (SemiCob.toColim W n V (k := k.unop.len))
  naturality {a b} θ := ConcreteCategory.hom_ext _ _ fun x => by
    change SemiCob V n a.unop.len at x
    exact Subtype.ext (pushPair_inter_slab W _ _ _ _)

end Colim

section BDiff

variable (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- `Emb(M, V)/Diff(M)`: the images of smooth embeddings `M ↪ V`, with the quotient topology.
See more: Lurie, On the classification of topological field theories, Warning 2.2.8, unnumbered.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
def embeddingImages : Set (Set V) :=
  {N | ∃ e : M → V, IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e ∧ N = range e}

/-- The quotient topology on `Emb(M, V)/Diff(M)` of the weak `C^∞` topology on `Emb(M, V)`.
See more: Lurie, On the classification of topological field theories, Warning 2.2.8, unnumbered.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
instance [IsManifold I ∞ M] : TopologicalSpace (embeddingImages V I M) :=
  .coinduced (fun f : Emb V I M => (⟨range f.1, f.1, f.2, rfl⟩ : embeddingImages V I M))
    inferInstance

/-- `BDiff(M) = lim_→ Emb(M, V)/Diff(M)` over finite-dimensional `V ⊆ W`: the submanifolds of `W`
diffeomorphic to `M` lying in some such `V`, with the final topology of the inclusions. This is
the model of Warning 2.2.8 for compact `M` and infinite-dimensional `W` (the source's `ℝ^∞`), where
`Emb(M, W)` is contractible with a free `Diff(M)`-action; both are hypotheses.
See more: Lurie, On the classification of topological field theories, Warning 2.2.8, unnumbered.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
def classifyingSpaceDiff [CompactSpace M] (_hW : ¬ FiniteDimensional ℝ W) : Set (Set W) :=
  {N | ∃ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V), ∃ N' ∈ embeddingImages V I M,
    N = Subtype.val '' N'}

/-- The topology of `BDiff(M)`: the final topology of the inclusions of the
`Emb(M, V)/Diff(M)`, `V ⊆ W` finite-dimensional.
See more: Lurie, On the classification of topological field theories, Warning 2.2.8, unnumbered.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
instance [CompactSpace M] [IsManifold I ∞ M] (hW : ¬ FiniteDimensional ℝ W) :
    TopologicalSpace (classifyingSpaceDiff W I M hW) :=
  ⨆ V : {V : Submodule ℝ W // FiniteDimensional ℝ V}, coinduced (fun N : embeddingImages V.1 I M =>
    (⟨_, V.1, V.2, N.1, N.2, rfl⟩ : classifyingSpaceDiff W I M hW)) inferInstance

end BDiff

end Manifold
