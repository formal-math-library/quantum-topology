/-
The embedding of the Levin–Wen model into its form with full vertex registers.
-/
import Canon.FusionTheory.LevinWen.Witnesses.FullRegister

/-!
# From the Levin–Wen model to its form with full vertex registers

On a trivalent map with a branching, a configuration of the Levin–Wen model of
`Canon.FusionTheory.LevinWen` is decoded into a configuration of the form with full vertex
registers of `Canon.FusionTheory.LevinWen.Witnesses.FullRegister`: each edge gets its label along
the orientation, and each vertex gets the vertex state that the configuration shows at its root.
The decoding `FusionTheory.FullRegister.dec` is injective, and the vertex projections, the
operators `B_p^s`, the plaquette operators and the Hamiltonian of the model are the compressions
of those of the full-register form along it (`IsCompression`): their matrix entries between two
configurations are the entries between the decoded configurations.
-/

namespace FusionTheory

namespace FullRegister

section Compression

variable {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]

/-- The linear map between the spaces with bases `n` and `o` that takes the basis vector of `c`
to the basis vector of `f c`. -/
noncomputable def basisMap (f : n → o) : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ o where
  toFun x := WithLp.toLp 2 fun c' => ∑ c, if f c = c' then x.ofLp c else 0
  map_add' x y := by
    ext c'
    change (∑ c, if f c = c' then (x + y).ofLp c else 0) =
      (∑ c, if f c = c' then x.ofLp c else 0) + ∑ c, if f c = c' then y.ofLp c else 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' a x := by
    ext c'
    change (∑ c, if f c = c' then (a • x).ofLp c else 0) =
      a • ∑ c, if f c = c' then x.ofLp c else 0
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rfl
    · rw [smul_zero]

omit [DecidableEq n] [Fintype o] in
/-- The component of the image of a vector under `basisMap f` at `f c` is its component at `c`,
for an injective map `f`. -/
theorem basisMap_apply {f : n → o} (hf : Function.Injective f) (x : EuclideanSpace ℂ n) (c : n) :
    (basisMap f x).ofLp (f c) = x.ofLp c := by
  change (∑ c₁, if f c₁ = f c then x.ofLp c₁ else 0) = x.ofLp c
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) fun c₁ _ h => if_neg fun h' => h (hf h'),
    if_pos rfl]

omit [Fintype o] in
/-- The map `basisMap f` takes the basis vector of `c` to the basis vector of `f c`. -/
theorem basisMap_single (f : n → o) (c : n) :
    basisMap f (EuclideanSpace.single c 1) = EuclideanSpace.single (f c) (1 : ℂ) := by
  ext c'
  change (∑ c₁, if f c₁ = c' then (EuclideanSpace.single c (1 : ℂ)).ofLp c₁ else 0) =
    (EuclideanSpace.single (f c) (1 : ℂ)).ofLp c'
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) fun c₁ _ h => by simp [h]]
  by_cases h : f c = c'
  · subst h
    simp
  · simp [h, Ne.symm h]

omit [DecidableEq n] [Fintype o] in
/-- The map `basisMap f` is injective when `f` is. -/
theorem basisMap_injective {f : n → o} (hf : Function.Injective f) :
    Function.Injective (basisMap f) := by
  intro x y h
  ext c
  rw [← basisMap_apply hf x c, ← basisMap_apply hf y c, h]

/-- The operator `A` is the compression of the operator `B` along the map `f` of basis vectors:
the matrix entries of `A` are the entries of `B` between the images under `f`. -/
def IsCompression (f : n → o) (B : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o)
    (A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) : Prop :=
  ∀ c' c, (B (EuclideanSpace.single (f c) 1)).ofLp (f c') = (A (EuclideanSpace.single c 1)).ofLp c'

omit [Fintype o] in
/-- The entries of a compression: the component at `f c'` of the image under `B` of the image
of a vector is the component at `c'` of its image under `A`. -/
theorem IsCompression.apply {f : n → o} {B : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A)
    (x : EuclideanSpace ℂ n) (c' : n) : (B (basisMap f x)).ofLp (f c') = (A x).ofLp c' := by
  have key : (EuclideanSpace.proj (f c') : EuclideanSpace ℂ o →L[ℂ] ℂ).toLinearMap ∘ₗ
      B.toLinearMap ∘ₗ basisMap f =
      (EuclideanSpace.proj c' : EuclideanSpace ℂ n →L[ℂ] ℂ).toLinearMap ∘ₗ A.toLinearMap := by
    apply (EuclideanSpace.basisFun n ℂ).toBasis.ext
    intro c
    simpa [basisMap_single] using h c' c
  exact LinearMap.congr_fun key x

omit [Fintype o] in
/-- If `B` takes the image of `x` to the image of `y`, then its compression takes `x` to `y`. -/
theorem IsCompression.apply_eq {f : n → o} {B : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A)
    (hf : Function.Injective f) {x y : EuclideanSpace ℂ n}
    (hB : B (basisMap f x) = basisMap f y) : A x = y := by
  ext c'
  rw [← h.apply x c', hB, basisMap_apply hf]

/-- The sum of compressions is the compression of the sum. -/
theorem IsCompression.add {f : n → o} {B B' : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A A' : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A)
    (h' : IsCompression f B' A') : IsCompression f (B + B') (A + A') := fun c' c => by
  simp only [_root_.add_apply, PiLp.add_apply, h c' c, h' c' c]

/-- The negative of a compression is the compression of the negative. -/
theorem IsCompression.neg {f : n → o} {B : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A) :
    IsCompression f (-B) (-A) := fun c' c => by
  simp only [_root_.neg_apply, WithLp.ofLp_neg, Pi.neg_apply, h c' c]

/-- The difference of compressions is the compression of the difference. -/
theorem IsCompression.sub {f : n → o} {B B' : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A A' : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A)
    (h' : IsCompression f B' A') : IsCompression f (B - B') (A - A') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

/-- A multiple of a compression is the compression of the multiple. -/
theorem IsCompression.smul {f : n → o} {B : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A) (a : ℂ) :
    IsCompression f (a • B) (a • A) := fun c' c => by
  simp only [_root_.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, h c' c]

/-- A finite sum of compressions is the compression of the sum. -/
theorem IsCompression.sum {ι : Type*} (s : Finset ι) {f : n → o}
    {B : ι → EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A : ι → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : ∀ i, IsCompression f (B i) (A i)) :
    IsCompression f (∑ i ∈ s, B i) (∑ i ∈ s, A i) := fun c' c => by
  simp only [_root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, h _ c' c]

/-- The compression of a self-adjoint operator is self-adjoint. -/
theorem IsCompression.star_eq {f : n → o} {B : EuclideanSpace ℂ o →L[ℂ] EuclideanSpace ℂ o}
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (h : IsCompression f B A)
    (hB : star B = B) : star A = A := by
  refine star_eq_self_of_apply A fun c c' => ?_
  rw [← h c c', ← h c' c]
  have hB' : B = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((Matrix.toEuclideanCLM (n := o) (𝕜 := ℂ)).symm B) :=
    (StarAlgEquiv.apply_symm_apply _ B).symm
  generalize (Matrix.toEuclideanCLM (n := o) (𝕜 := ℂ)).symm B = N at hB'
  subst hB'
  rw [← map_star] at hB
  have hN : star N = N := (Matrix.toEuclideanCLM (n := o) (𝕜 := ℂ)).injective hB
  rw [toEuclideanCLM_single, toEuclideanCLM_single]
  change star (N (f c) (f c')) = N (f c') (f c)
  conv_rhs => rw [← hN]
  rfl

end Compression

section Decode

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

omit [DecidableEq D] in
/-- The label of a dart, read from the basis state of its edge. -/
theorem dartLabel_eq (c : (x : E ⊕ V) → T.SiteBasis Γ x) {e : E} (d : D) (h : Γ.edge d = e) :
    T.dartLabel Γ c d = (c (Sum.inl e)).1 ⟨d, h⟩ := by
  subst h
  rfl

omit [DecidableEq D] in
/-- Reversing the direction of an edge conjugates its label: the label of the other dart of the
edge is the dual label. -/
theorem dartLabel_flip (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ c (Γ.flip d) = T.dual (T.dartLabel Γ c d) := by
  rw [dartLabel_eq T Γ c (Γ.flip d)
    (((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm : Γ.edge (Γ.flip d) = Γ.edge d)]
  exact (c (Sum.inl (Γ.edge d))).2 ⟨d, rfl⟩

omit [DecidableEq D] in
/-- A dart of an edge is the tail of the edge or the other end of the tail. -/
theorem dir_edge_eq_or (hdir : ∀ e, Γ.edge (dir e) = e) (d : D) :
    dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d :=
  (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir (Γ.edge d)).symm

omit [DecidableEq D] in
/-- Two configurations with the same labels on all darts and the same vertex registers are
equal. -/
theorem config_ext {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : ∀ d, T.dartLabel Γ c d = T.dartLabel Γ c' d)
    (hv : ∀ v, c (Sum.inr v) = c' (Sum.inr v)) : c = c' := by
  funext x
  rcases x with e | v
  · refine Subtype.ext (funext fun d => ?_)
    obtain ⟨d, hd⟩ := d
    have h1 := h d
    rw [dartLabel_eq T Γ c d hd, dartLabel_eq T Γ c' d hd] at h1
    exact h1
  · exact hv v

omit [DecidableEq D] in
/-- Two configurations with the same labels along the orientation have the same labels on all
darts. -/
theorem dartLabel_eq_of_dir (hdir : ∀ e, Γ.edge (dir e) = e)
    {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : ∀ e, T.dartLabel Γ c (dir e) = T.dartLabel Γ c' (dir e)) (d : D) :
    T.dartLabel Γ c d = T.dartLabel Γ c' d := by
  rcases dir_edge_eq_or Γ dir hdir d with h1 | h1
  · have h2 := h (Γ.edge d)
    rwa [h1] at h2
  · have h2 := h (Γ.edge d)
    have h3 : d = Γ.flip (dir (Γ.edge d)) := by rw [h1, Γ.flip_flip]
    rw [h3, dartLabel_flip, dartLabel_flip, h2]

/-- A configuration has at most one state at a dart. -/
theorem IsStateAt.unique {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    {x x' : Σ a b c, T.V a b c} (h : T.IsStateAt Γ dir c r x)
    (h' : T.IsStateAt Γ dir c r x') : x = x' := by
  obtain ⟨hl, hreg⟩ := h
  obtain ⟨hl', hreg'⟩ := h'
  cases hc : c (Sum.inr (Γ.vert r)) with
  | some y =>
    rw [hc] at hreg hreg'
    exact hreg.symm.trans hreg'
  | none =>
    rw [hc] at hreg
    obtain ⟨a, b, c₀, ψ⟩ := x
    obtain ⟨a', b', c₀', ψ'⟩ := x'
    have h1 : (a, b, c₀) = (a', b', c₀') := hl.trans hl'.symm
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    have h2 : Subsingleton (T.V a b c₀) := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hreg)
    rw [Subsingleton.elim ψ ψ']

open Classical in
/-- The vertex state that a configuration `c` shows at the dart `r`: its state at `r` if it has
one; otherwise the state that the vertex of `r` holds, or, at a blank vertex, the state `φ` of
the labels at `r`. -/
noncomputable def stateAt (φ : M × M × M → Σ a b c, T.V a b c)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) : Σ a b c, T.V a b c :=
  if h : ∃ x, T.IsStateAt Γ dir c r x then h.choose
  else Option.elim (c (Sum.inr (Γ.vert r))) (φ (T.stateLabels Γ dir c r)) fun y => y.1

variable (φ : M × M × M → Σ a b c, T.V a b c)

/-- The state that a configuration shows at a dart where it has a state is that state. -/
theorem stateAt_eq {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D} {x : Σ a b c, T.V a b c}
    (h : T.IsStateAt Γ dir c r x) : stateAt T Γ dir φ c r = x := by
  unfold stateAt
  rw [dif_pos ⟨x, h⟩]
  exact IsStateAt.unique T Γ dir
    (Exists.choose_spec (⟨x, h⟩ : ∃ x, T.IsStateAt Γ dir c r x)) h

/-- At a vertex that holds a state, a configuration shows this state. -/
theorem stateAt_of_some {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    {y : {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}}
    (hc : c (Sum.inr (Γ.vert r)) = some y) : stateAt T Γ dir φ c r = y.1 := by
  by_cases h : ∃ x, T.IsStateAt Γ dir c r x
  · obtain ⟨x, hx⟩ := h
    rw [stateAt_eq T Γ dir φ hx]
    have h2 := hx.2
    rw [hc] at h2
    exact h2.symm
  · unfold stateAt
    rw [dif_neg h, hc]
    rfl

/-- At a blank vertex, a configuration shows a state whose splitting space has one basis vector,
as soon as `φ` gives such states. -/
theorem card_stateAt_of_none (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D} (hc : c (Sum.inr (Γ.vert r)) = none) :
    Fintype.card (T.V (stateAt T Γ dir φ c r).1 (stateAt T Γ dir φ c r).2.1
      (stateAt T Γ dir φ c r).2.2.1) = 1 := by
  by_cases h : ∃ x, T.IsStateAt Γ dir c r x
  · obtain ⟨x, hx⟩ := h
    rw [stateAt_eq T Γ dir φ hx]
    have h2 := hx.2
    rw [hc] at h2
    exact h2
  · have h1 : stateAt T Γ dir φ c r = φ (T.stateLabels Γ dir c r) := by
      unfold stateAt
      rw [dif_neg h, hc]
      rfl
    rw [h1]
    exact hφ _

/-- If the state that a configuration shows at a dart has the labels of the edges at the dart,
then it is the state of the configuration at the dart. -/
theorem isStateAt_stateAt_of_labels
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    (h : ((stateAt T Γ dir φ c r).1, (stateAt T Γ dir φ c r).2.1,
      (stateAt T Γ dir φ c r).2.2.1) = T.stateLabels Γ dir c r) :
    T.IsStateAt Γ dir c r (stateAt T Γ dir φ c r) := by
  refine ⟨h, ?_⟩
  cases hc : c (Sum.inr (Γ.vert r)) with
  | some y => exact (stateAt_of_some T Γ dir φ hc).symm
  | none => exact card_stateAt_of_none T Γ dir φ hφ hc

/-- Two configurations with the same register at the vertex of a dart and the same labels at the
dart show the same state there. -/
theorem stateAt_congr {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D}
    (hreg : c' (Sum.inr (Γ.vert r)) = c (Sum.inr (Γ.vert r)))
    (hl : T.stateLabels Γ dir c' r = T.stateLabels Γ dir c r) :
    stateAt T Γ dir φ c' r = stateAt T Γ dir φ c r := by
  have hiff : ∀ x, T.IsStateAt Γ dir c' r x ↔ T.IsStateAt Γ dir c r x := fun x => by
    unfold IsStateAt
    rw [hreg, hl]
  by_cases h : ∃ x, T.IsStateAt Γ dir c r x
  · obtain ⟨x, hx⟩ := h
    rw [stateAt_eq T Γ dir φ hx, stateAt_eq T Γ dir φ ((hiff x).2 hx)]
  · have h' : ¬ ∃ x, T.IsStateAt Γ dir c' r x := fun ⟨x, hx⟩ => h ⟨x, (hiff x).1 hx⟩
    unfold stateAt
    rw [dif_neg h, dif_neg h', hreg, hl]

/-- Two configurations that show the same state at a dart have the same register at its
vertex. -/
theorem site_eq_of_stateAt_eq
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1)
    {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D} {v : V} (hv : Γ.vert r = v)
    (h : stateAt T Γ dir φ c' r = stateAt T Γ dir φ c r) : c' (Sum.inr v) = c (Sum.inr v) := by
  subst hv
  cases hc : c (Sum.inr (Γ.vert r)) with
  | some y =>
    cases hc' : c' (Sum.inr (Γ.vert r)) with
    | some y' =>
      rw [stateAt_of_some T Γ dir φ hc, stateAt_of_some T Γ dir φ hc'] at h
      rw [Subtype.ext h]
    | none =>
      have h1 := card_stateAt_of_none T Γ dir φ hφ hc'
      rw [h, stateAt_of_some T Γ dir φ hc] at h1
      exact absurd h1 (ne_of_gt y.2)
  | none =>
    cases hc' : c' (Sum.inr (Γ.vert r)) with
    | some y' =>
      have h1 := card_stateAt_of_none T Γ dir φ hφ hc
      rw [← h, stateAt_of_some T Γ dir φ hc'] at h1
      exact absurd h1 (ne_of_gt y'.2)
    | none => rfl

/-- The full-register configuration of a configuration of the Levin–Wen model: each edge gets
its label along the orientation, and each vertex `v` the state that the configuration shows at
the dart `ρ v`. -/
noncomputable def dec (ρ : V → D) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (x : E ⊕ V) → T.FullSiteBasis x
  | Sum.inl e => T.dartLabel Γ c (dir e)
  | Sum.inr v => stateAt T Γ dir φ c (ρ v)

/-- Decoding is injective, when the orientation picks a dart of each edge, `ρ` a dart at each
vertex, and `φ` gives states whose splitting space has one basis vector. -/
theorem dec_injective (hdir : ∀ e, Γ.edge (dir e) = e) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v)
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1) :
    Function.Injective (dec T Γ dir φ ρ) := by
  intro c c' h
  refine config_ext T Γ (dartLabel_eq_of_dir T Γ dir hdir fun e => congrFun h (Sum.inl e))
    fun v => ?_
  exact site_eq_of_stateAt_eq T Γ dir φ hφ (hρ v) (congrFun h (Sum.inr v))

/-- At a root, the labels that a vertex state must have are the labels of the edges of the first
leg, of the second leg and of the root, read along the orientation. -/
theorem stateLabels_of_isRoot (hdir : ∀ e, Γ.edge (dir e) = e)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) {r : D} (hr : Γ.IsRoot dir r) :
    T.stateLabels Γ dir c r = (T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))),
      T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r))),
      T.dartLabel Γ c (dir (Γ.edge r))) := by
  unfold stateLabels CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  obtain ⟨hr1, hr2⟩ := hr
  by_cases h : dir (Γ.edge r) = r
  · have h1 : dir (Γ.edge (Γ.rot r)) = Γ.flip (Γ.rot r) :=
      (dir_edge_eq_or Γ dir hdir _).resolve_left (hr1.1 h)
    have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.flip (Γ.rot (Γ.rot r)) :=
      (dir_edge_eq_or Γ dir hdir _).resolve_left (hr2.1 h)
    rw [if_pos ⟨⟨hr1, hr2⟩, h⟩, if_pos h, if_pos h, h1, h2, h, dartLabel_flip,
      dartLabel_flip]
  · have h0 : dir (Γ.edge r) = Γ.flip r := (dir_edge_eq_or Γ dir hdir r).resolve_left h
    have h1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by
      by_contra hc
      exact h (hr1.2 hc)
    have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := by
      by_contra hc
      exact h (hr2.2 hc)
    rw [if_neg fun hh => h hh.2, if_neg h, if_neg h, h1, h2, h0, dartLabel_flip]

/-- On a trivalent map with a branching, with `ρ` the roots of the vertices, the full-register
configuration of a configuration is admissible at a vertex exactly when the configuration is. -/
theorem isFullAdmissibleAt_dec_iff (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    T.IsFullAdmissibleAt Γ dir (dec T Γ dir φ ρ c) v ↔ T.IsAdmissibleAt Γ dir c v := by
  have huniq : ∀ r, Γ.vert r = v → Γ.IsRoot dir r → ρ v = r := fun r hr hroot =>
    (existsUnique_isRoot Γ dir hΓ hdir v).unique (hρ v) ⟨hr, hroot⟩
  constructor
  · intro h r hr hroot
    have hroot' : Γ.IsRoot dir r :=
      hroot.resolve_right fun hno => hno (ρ v) (hρ v).1 (hρ v).2
    have h1 := h r hr hroot'
    obtain rfl := huniq r hr hroot'
    refine ⟨stateAt T Γ dir φ c (ρ v), isStateAt_stateAt_of_labels T Γ dir φ hφ ?_⟩
    rw [stateLabels_of_isRoot T Γ dir hdir.1 c hroot']
    exact Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2)
  · intro h r hr hroot
    obtain ⟨x, hx⟩ := h r hr (Or.inl hroot)
    obtain rfl := huniq r hr hroot
    have h1 : T.fullVertexState (dec T Γ dir φ ρ c) v = x := stateAt_eq T Γ dir φ hx
    have h2 := hx.1
    rw [stateLabels_of_isRoot T Γ dir hdir.1 c hroot] at h2
    rw [h1]
    exact ⟨congrArg Prod.fst h2, congrArg (fun t => t.2.1) h2, congrArg (fun t => t.2.2) h2⟩

omit [DecidableEq D] in
/-- On a trivalent map with a branching, the roots of the vertices can be chosen: there is a
function that gives each vertex its root. -/
theorem exists_roots (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    ∃ ρ : V → D, ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v) :=
  ⟨fun v => (existsUnique_isRoot Γ dir hΓ hdir v).exists.choose,
    fun v => (existsUnique_isRoot Γ dir hΓ hdir v).exists.choose_spec⟩

/-- The vertex state of three vacuum labels, for all labels at a dart. -/
def vacuumState (_ : M × M × M) : Σ a b c, T.V a b c :=
  ⟨T.one, T.one, T.one, T.unitL T.one⟩

/-- The splitting space of the vacuum into two vacua has one basis vector. -/
theorem card_vacuumState (t : M × M × M) :
    Fintype.card (T.V (vacuumState T t).1 (vacuumState T t).2.1 (vacuumState T t).2.2.1) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨T.unitL T.one, fun y => T.unitL_unique _ y⟩

/-- The full-register configuration of a configuration `c` is the configuration `c₀`, when `c₀`
is admissible at every vertex, has the labels of `c` along the orientation, and each vertex of
`c` holds the state of `c₀`, or is blank while this state is the only one of its labels. -/
theorem dec_eq (hdir : ∀ e, Γ.edge (dir e) = e) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {c₀ : (x : E ⊕ V) → T.FullSiteBasis x}
    (hl : ∀ e, T.dartLabel Γ c (dir e) = T.fullEdgeLabel c₀ e)
    (hreg : ∀ v, Option.elim (c (Sum.inr v))
      (Fintype.card (T.V (T.fullVertexState c₀ v).1 (T.fullVertexState c₀ v).2.1
        (T.fullVertexState c₀ v).2.2.1) = 1) fun y => y.1 = T.fullVertexState c₀ v)
    (hadm : ∀ v, T.IsFullAdmissibleAt Γ dir c₀ v) : dec T Γ dir φ ρ c = c₀ := by
  funext x
  rcases x with e | v
  · exact hl e
  · refine stateAt_eq T Γ dir φ ⟨?_, ?_⟩
    · rw [stateLabels_of_isRoot T Γ dir hdir c (hρ v).2, hl, hl, hl]
      obtain ⟨h1, h2, h3⟩ := hadm v (ρ v) (hρ v).1 (hρ v).2
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rw [(hρ v).1]
      exact hreg v

omit [DecidableEq D] in
/-- In a theory without fusion multiplicities every vertex is blank. -/
theorem eq_none_of_subsingleton (hT : ∀ a b c, Subsingleton (T.V a b c)) (v : V)
    (y : T.SiteBasis Γ (Sum.inr v : E ⊕ V)) : y = none := by
  cases hy : y with
  | none => rfl
  | some z =>
    have h1 := z.2
    have h2 := Fintype.card_le_one_iff_subsingleton.2 (hT z.1.1 z.1.2.1 z.1.2.2.1)
    omega

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- On a trivalent map with a branching, the vertex projections of the Levin–Wen model are the
compressions of the vertex projections of its full-register form along the decoding. -/
theorem isCompression_fullVertexProj (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    {ρ : V → D} (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1) (v : V) :
    IsCompression (dec T Γ dir φ ρ) (T.fullVertexProj Γ dir v)
      (T.vertexProj Γ ⟨dir, hdir⟩ v) := by
  intro c' c
  unfold fullVertexProj vertexProj
  rw [toEuclideanCLM_single, toEuclideanCLM_single]
  change Matrix.diagonal _ (dec T Γ dir φ ρ c') (dec T Γ dir φ ρ c) = Matrix.diagonal _ c' c
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hc : c' = c
  · subst hc
    rw [if_pos rfl, if_pos rfl]
    exact if_congr (isFullAdmissibleAt_dec_iff T Γ dir φ hΓ hdir hρ hφ c' v) rfl rfl
  · rw [if_neg hc, if_neg fun h => hc (dec_injective T Γ dir φ hdir.1 (fun v => (hρ v).1) hφ h)]

/-- On a trivalent map with a branching, the operators `B_p^s` of the Levin–Wen model are the
compressions of the operators `B_p^s` of its full-register form along the decoding. -/
theorem isCompression_fullLoopOp [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    {ρ : V → D} (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1) (p : F) (s : M) :
    IsCompression (dec T Γ dir φ ρ) (T.fullLoopOp Γ dir p s) (T.loopOp Γ dir p s) := by
  intro c' c
  have huniq : ∀ r, Γ.IsRoot dir r → ρ (Γ.vert r) = r := fun r hroot =>
    (existsUnique_isRoot Γ dir hΓ hdir (Γ.vert r)).unique (hρ _) ⟨rfl, hroot⟩
  unfold fullLoopOp loopOp
  rw [toEuclideanCLM_single, toEuclideanCLM_single]
  change (Matrix.of _) (dec T Γ dir φ ρ c') (dec T Γ dir φ ρ c) = (Matrix.of _) c' c
  rw [Matrix.of_apply, Matrix.of_apply]
  have hguard : (∀ d, Γ.face d = p →
      T.IsFullAdmissibleAt Γ dir (dec T Γ dir φ ρ c) (Γ.vert d)) ↔
      ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d) :=
    forall_congr' fun d => imp_congr_right fun _ =>
      isFullAdmissibleAt_dec_iff T Γ dir φ hΓ hdir hρ hφ c _
  by_cases hadm : ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d)
  · rw [if_pos (hguard.2 hadm), if_pos hadm]
    refine Finset.sum_congr rfl fun Ψ _ => ?_
    refine ite_congr rfl (fun hΨ => ?_) fun _ => rfl
    refine Finset.prod_congr rfl fun r hr => ?_
    have hroot : Γ.IsRoot dir r := (Finset.mem_filter.1 hr).2
    change T.vertexMove s Γ dir Ψ r (stateAt T Γ dir φ c' (ρ (Γ.vert r)))
      (stateAt T Γ dir φ c (ρ (Γ.vert r))) = _
    rw [huniq r hroot]
    have hl := fun c₀ : (x : E ⊕ V) → T.SiteBasis Γ x =>
      stateLabels_of_isRoot T Γ dir hdir.1 c₀ hroot
    by_cases hon : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r
    · rw [if_pos hon]
      obtain ⟨d, hd, hdv⟩ := hon
      obtain ⟨x, hx⟩ := hadm d hd r hdv.symm (Or.inl hroot)
      rw [stateAt_eq T Γ dir φ hx]
      by_cases hs' : ∃ x', T.IsStateAt Γ dir c' r x'
      · obtain ⟨x', hx'⟩ := hs'
        rw [stateAt_eq T Γ dir φ hx', Finset.sum_eq_single_of_mem x' (Finset.mem_univ _),
          Finset.sum_eq_single_of_mem x (Finset.mem_univ _), if_pos ⟨hx', hx⟩]
        · intro y _ hy
          exact if_neg fun h => hy (IsStateAt.unique T Γ dir h.2 hx)
        · intro y' _ hy'
          exact Finset.sum_eq_zero fun y _ =>
            if_neg fun h => hy' (IsStateAt.unique T Γ dir h.1 hx')
      · have hz : (∑ x' : Σ a b c, T.V a b c, ∑ x₀ : Σ a b c, T.V a b c,
            if T.IsStateAt Γ dir c' r x' ∧ T.IsStateAt Γ dir c r x₀ then
              T.vertexMove s Γ dir Ψ r x' x₀ else 0) = 0 :=
          Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ =>
            if_neg fun h => hs' ⟨y', h.1⟩
        rw [hz]
        by_contra hne
        obtain ⟨g1, g2, g3⟩ := vertexMove_apply_ne_zero T Γ dir hne
          (l := fun e => T.dartLabel Γ c (dir e)) (l' := fun e => T.dartLabel Γ c' (dir e))
          fun e => (hΨ e).2.2
        have hxl := hx.1
        rw [hl c] at hxl
        apply hs'
        refine ⟨_, isStateAt_stateAt_of_labels T Γ dir φ hφ ?_⟩
        rw [hl c']
        exact Prod.ext (g1.2 (congrArg Prod.fst hxl))
          (Prod.ext (g2.2 (congrArg (fun t => t.2.1) hxl)) (g3.2 (congrArg (fun t => t.2.2) hxl)))
    · rw [if_neg hon]
      obtain ⟨f1, f2, f3⟩ := exists_face_eq_of_isRoot Γ dir hΓ hdir hroot
      obtain ⟨l1, l2, l3⟩ := face_legs_of_isRoot Γ dir hΓ hdir r hroot
      have hne : ∀ q, (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = q) → q ≠ p :=
        fun q ⟨d, hdv, hdq⟩ hq => hon ⟨d, hdq.trans hq, hdv⟩
      have n1 : (Ψ (Γ.edge r)).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => hne _ f1 ((hΨ _).1.1 hs)
      have n2 : (Ψ (Γ.edge r)).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => hne _ f2 ((hΨ _).2.1.1 hs)
      have n3 : (Ψ (Γ.edge (Γ.secondLeg dir r))).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => hne _ f3 ((hΨ _).1.1 hs)
      have n4 : (Ψ (Γ.edge (Γ.firstLeg dir r))).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => hne _ f1 (l1 ▸ (hΨ _).1.1 hs)
      have n5 : (Ψ (Γ.edge (Γ.firstLeg dir r))).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => hne _ f3 (l2 ▸ (hΨ _).2.1.1 hs)
      have n6 : (Ψ (Γ.edge (Γ.secondLeg dir r))).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => hne _ f2 (l3 ▸ (hΨ _).2.1.1 hs)
      have hvm : T.vertexMove s Γ dir Ψ r = 1 := by
        unfold vertexMove
        rw [n1, n2, n3, n4, n5, n6]
        have hL : T.moveL s none none = 1 := rfl
        have hR : T.moveR s none none = 1 := rfl
        have hMid : T.moveMid s none none = 1 := rfl
        rw [hL, hR, hMid, one_mul, one_mul]
        split_ifs
        · exact Matrix.map_one _ (star_zero _) (star_one _)
        · rfl
      rw [hvm, Matrix.one_apply]
      have e1 : T.dartLabel Γ c (dir (Γ.edge r)) = T.dartLabel Γ c' (dir (Γ.edge r)) := by
        have h := (hΨ (Γ.edge r)).2.2
        rw [n1, n2] at h
        exact h
      have e2 : T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r))) =
          T.dartLabel Γ c' (dir (Γ.edge (Γ.secondLeg dir r))) := by
        have h := (hΨ (Γ.edge (Γ.secondLeg dir r))).2.2
        rw [n3, n6] at h
        exact h
      have e3 : T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))) =
          T.dartLabel Γ c' (dir (Γ.edge (Γ.firstLeg dir r))) := by
        have h := (hΨ (Γ.edge (Γ.firstLeg dir r))).2.2
        rw [n4, n5] at h
        exact h
      have hll : T.stateLabels Γ dir c' r = T.stateLabels Γ dir c r := by
        rw [hl c', hl c, e1, e2, e3]
      exact if_congr ⟨fun h => site_eq_of_stateAt_eq T Γ dir φ hφ rfl h,
        fun h => stateAt_congr T Γ dir φ h hll⟩ rfl rfl
  · rw [if_neg fun h => hadm (hguard.1 h), if_neg hadm]

/-- On a trivalent map with a branching, the plaquette operators of the Levin–Wen model are the
compressions of the plaquette operators of its full-register form along the decoding. -/
theorem isCompression_fullPlaquetteOp [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {ρ : V → D} (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1) (p : F) :
    IsCompression (dec T Γ dir φ ρ) (T.fullPlaquetteOp Γ dir p)
      (T.plaquetteOp Γ ⟨dir, hdir⟩ p) := by
  unfold fullPlaquetteOp plaquetteOp
  exact (IsCompression.sum _ fun s =>
    (isCompression_fullLoopOp T Γ dir φ hΓ hdir hρ hφ p s).smul _).smul _

/-- On a trivalent map with a branching, the Hamiltonian of the Levin–Wen model is the
compression of the Hamiltonian of its full-register form along the decoding. -/
theorem isCompression_fullHamiltonian [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) {ρ : V → D} (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    (hφ : ∀ t, Fintype.card (T.V (φ t).1 (φ t).2.1 (φ t).2.2.1) = 1) :
    IsCompression (dec T Γ dir φ ρ) (T.fullHamiltonian Γ dir)
      (T.levinWenHamiltonian Γ ⟨dir, hdir⟩) := by
  unfold fullHamiltonian levinWenHamiltonian
  exact (IsCompression.sum _ fun v =>
    isCompression_fullVertexProj T Γ dir φ hΓ hdir hρ hφ v).neg.sub
      (IsCompression.sum _ fun p => isCompression_fullPlaquetteOp T Γ dir φ hΓ hdir hρ hφ p)

end Decode

section Roots

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  (T : FusionTheory M) {Γ : CombinatorialMapB D V E F} {dir : E → D} {ρ : V → D}

/-- The function `ρ` gives the roots of the vertices of a trivalent map with the branching
`dir`. -/
structure IsRootChoice (Γ : CombinatorialMapB D V E F) (dir : E → D) (ρ : V → D) : Prop where
  /-- The map is trivalent. -/
  trivalent : Γ.IsTrivalent
  /-- The orientation is a branching. -/
  branching : Γ.IsBranching dir
  /-- The dart `ρ v` is the root of the vertex `v`. -/
  root : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v)

omit [DecidableEq D] in
/-- Every trivalent map with a branching has a choice of roots. -/
theorem exists_isRootChoice (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    ∃ ρ : V → D, IsRootChoice Γ dir ρ := by
  obtain ⟨ρ, hρ⟩ := exists_roots Γ dir hΓ hdir
  exact ⟨ρ, hΓ, hdir, hρ⟩

/-- The full-register configuration of a configuration, for the roots `ρ`, with the vacuum
state at the blank vertices at which the configuration has no state. -/
noncomputable def decode (Γ : CombinatorialMapB D V E F) (dir : E → D) (ρ : V → D)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) : (x : E ⊕ V) → T.FullSiteBasis x :=
  dec T Γ dir (vacuumState T) ρ c

/-- Decoding is injective. -/
theorem decode_injective (h : IsRootChoice Γ dir ρ) : Function.Injective (decode T Γ dir ρ) :=
  dec_injective T Γ dir _ h.branching.1 (fun v => (h.root v).1) (card_vacuumState T)

/-- The full-register configuration is admissible at a vertex exactly when the configuration
is. -/
theorem isFullAdmissibleAt_decode_iff (h : IsRootChoice Γ dir ρ)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    T.IsFullAdmissibleAt Γ dir (decode T Γ dir ρ c) v ↔ T.IsAdmissibleAt Γ dir c v :=
  isFullAdmissibleAt_dec_iff T Γ dir _ h.trivalent h.branching h.root (card_vacuumState T) c v

/-- The full-register configuration of a configuration `c` is `c₀`, when `c₀` is admissible at
every vertex, has the labels of `c` along the orientation, and each vertex of `c` holds the
state of `c₀`, or is blank while this state is the only one of its labels. -/
theorem decode_eq (h : IsRootChoice Γ dir ρ) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {c₀ : (x : E ⊕ V) → T.FullSiteBasis x}
    (hl : ∀ e, T.dartLabel Γ c (dir e) = T.fullEdgeLabel c₀ e)
    (hreg : ∀ v, Option.elim (c (Sum.inr v))
      (Fintype.card (T.V (T.fullVertexState c₀ v).1 (T.fullVertexState c₀ v).2.1
        (T.fullVertexState c₀ v).2.2.1) = 1) fun y => y.1 = T.fullVertexState c₀ v)
    (hadm : ∀ v, T.IsFullAdmissibleAt Γ dir c₀ v) : decode T Γ dir ρ c = c₀ :=
  dec_eq T Γ dir _ h.branching.1 h.root hl hreg hadm

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The operators `B_p^s` are the compressions of those of the full-register form. -/
theorem isCompression_loopOp [DecidableEq F] (h : IsRootChoice Γ dir ρ) (p : F) (s : M) :
    IsCompression (decode T Γ dir ρ) (T.fullLoopOp Γ dir p s) (T.loopOp Γ dir p s) :=
  isCompression_fullLoopOp T Γ dir _ h.trivalent h.branching h.root (card_vacuumState T) p s

/-- The plaquette operators are the compressions of those of the full-register form. -/
theorem isCompression_plaquetteOp [DecidableEq F] (h : IsRootChoice Γ dir ρ) (p : F) :
    IsCompression (decode T Γ dir ρ) (T.fullPlaquetteOp Γ dir p)
      (T.plaquetteOp Γ ⟨dir, h.branching⟩ p) :=
  isCompression_fullPlaquetteOp T Γ dir _ h.trivalent h.branching h.root (card_vacuumState T) p

end Roots

section EdgeConfig

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)
  (hdir : ∀ e, Γ.edge (dir e) = e)

/-- The configuration with the label `l e` on each edge `e`, read along the orientation `dir`,
and with all vertices blank: the dart `dir e` has the label `l e`, the other dart of `e` the
dual label. -/
def _root_.FusionTheory.edgeConfig (l : E → M) : (x : E ⊕ V) → T.SiteBasis Γ x
  | Sum.inl e => ⟨fun d => if d.1 = dir e then l e else T.dual (l e), fun d => by
      change (if Γ.flip d.1 = dir e then l e else T.dual (l e)) =
        T.dual (if d.1 = dir e then l e else T.dual (l e))
      have h2 := (Γ.edge_eq_iff (dir e) d.1).1 ((hdir e).trans d.2.symm)
      by_cases h : d.1 = dir e
      · rw [if_pos h, if_neg (by rw [h]; exact Γ.flip_ne (dir e))]
      · have h3 : d.1 = Γ.flip (dir e) := h2.resolve_left h
        rw [if_neg h, if_pos (by rw [h3, Γ.flip_flip]), BasicTest.dual_dual]⟩
  | Sum.inr _ => none

/-- The configuration of a labelling has the label of an edge on the dart at which the edge
starts. -/
theorem dartLabel_edgeConfig_dir (l : E → M) (e : E) :
    T.dartLabel Γ (T.edgeConfig Γ dir hdir l) (dir e) = l e := by
  rw [dartLabel_eq T Γ _ (dir e) (hdir e)]
  exact if_pos rfl

/-- Different labellings have different configurations. -/
theorem edgeConfig_injective : Function.Injective (T.edgeConfig (V := V) Γ dir hdir) := by
  intro l l' h
  funext e
  rw [← dartLabel_edgeConfig_dir T Γ dir hdir l e, ← dartLabel_edgeConfig_dir T Γ dir hdir l' e,
    h]

/-- In a theory without fusion multiplicities every configuration is the configuration of a
labelling of the edges: of its labels along the orientation. -/
theorem edgeConfig_dartLabel (hT : ∀ a b c, Subsingleton (T.V a b c))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.edgeConfig Γ dir hdir (fun e => T.dartLabel Γ c (dir e)) = c :=
  config_ext T Γ
    (dartLabel_eq_of_dir T Γ dir hdir fun e => dartLabel_edgeConfig_dir T Γ dir hdir _ e)
    fun v => (eq_none_of_subsingleton T Γ hT v _).symm

variable {Γ dir}

/-- The full-register configuration of the configuration of a labelling `l` is `c₀`, when `c₀`
is admissible at every vertex, has the labels `l`, and the state of each of its vertices is the
only one of its labels. -/
theorem decode_edgeConfig {ρ : V → D} (h : IsRootChoice Γ dir ρ) (l : E → M)
    {c₀ : (x : E ⊕ V) → T.FullSiteBasis x} (hl : ∀ e, T.fullEdgeLabel c₀ e = l e)
    (hcard : ∀ v, Fintype.card (T.V (T.fullVertexState c₀ v).1 (T.fullVertexState c₀ v).2.1
      (T.fullVertexState c₀ v).2.2.1) = 1)
    (hadm : ∀ v, T.IsFullAdmissibleAt Γ dir c₀ v) :
    decode T Γ dir ρ (T.edgeConfig Γ dir h.branching.1 l) = c₀ :=
  decode_eq T h (fun e => (dartLabel_edgeConfig_dir T Γ dir _ l e).trans (hl e).symm) hcard hadm

/-- In a theory without fusion multiplicities, the full-register configuration of the
configuration of a labelling `l` is `c₀`, when `c₀` is admissible at every vertex and has the
labels `l`. -/
theorem decode_edgeConfig_of_subsingleton {ρ : V → D} (h : IsRootChoice Γ dir ρ)
    (hT : ∀ a b c, Subsingleton (T.V a b c)) (l : E → M)
    {c₀ : (x : E ⊕ V) → T.FullSiteBasis x} (hl : ∀ e, T.fullEdgeLabel c₀ e = l e)
    (hadm : ∀ v, T.IsFullAdmissibleAt Γ dir c₀ v) :
    decode T Γ dir ρ (T.edgeConfig Γ dir h.branching.1 l) = c₀ :=
  decode_edgeConfig T h l hl
    (fun v => Fintype.card_eq_one_iff.2
      ⟨(T.fullVertexState c₀ v).2.2.2, fun _ => Subsingleton.elim _ _⟩) hadm

end EdgeConfig

section ZModTwo

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The vertex state of the theory `zmodTwo` with the first two of three labels. -/
def zmodTwoChoice (t : ZMod 2 × ZMod 2 × ZMod 2) : Σ a b c, zmodTwo.V a b c :=
  zmodTwoState t.1 t.2.1

/-- The splitting space of a vertex state `zmodTwoChoice t` has one basis vector. -/
theorem card_zmodTwoChoice (t : ZMod 2 × ZMod 2 × ZMod 2) :
    Fintype.card (zmodTwo.V (zmodTwoChoice t).1 (zmodTwoChoice t).2.1 (zmodTwoChoice t).2.2.1) =
      1 :=
  Fintype.card_eq_one_iff.2 ⟨PLift.up rfl, fun y => by
    cases y
    rfl⟩

omit [Fintype V] [Fintype E] in
/-- The full-register configuration of the configuration of a labelling of the edges by `ℤ/2`,
with the states `zmodTwoChoice` at the vertices where the labels do not fuse, is the
configuration `fullEdgeConfig` of the labelling. -/
theorem dec_edgeConfig_zmodTwo (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v)) (x : E → ZMod 2) :
    dec zmodTwo Γ dir zmodTwoChoice ρ (zmodTwo.edgeConfig Γ dir hdir.1 x) =
      fullEdgeConfig Γ dir x := by
  funext y
  rcases y with e | v
  · exact dartLabel_edgeConfig_dir zmodTwo Γ dir hdir.1 x e
  · change stateAt zmodTwo Γ dir zmodTwoChoice _ (ρ v) =
      zmodTwoState (legSum Γ dir x v).1 (legSum Γ dir x v).2
    have hl : zmodTwo.stateLabels Γ dir (zmodTwo.edgeConfig Γ dir hdir.1 x) (ρ v) =
        (x (Γ.edge (Γ.firstLeg dir (ρ v))), x (Γ.edge (Γ.secondLeg dir (ρ v))),
          x (Γ.edge (ρ v))) := by
      rw [stateLabels_of_isRoot zmodTwo Γ dir hdir.1 _ (hρ v).2]
      simp only [dartLabel_edgeConfig_dir]
    have hleg := legSum_vert Γ dir hΓ hdir x (hρ v).2
    rw [(hρ v).1] at hleg
    rw [hleg]
    by_cases h : ∃ s, zmodTwo.IsStateAt Γ dir (zmodTwo.edgeConfig Γ dir hdir.1 x) (ρ v) s
    · obtain ⟨s, hs⟩ := h
      rw [stateAt_eq zmodTwo Γ dir _ hs]
      have h1 := hs.1
      rw [hl] at h1
      exact zmodTwo_state_ext (congrArg Prod.fst h1) (congrArg (fun t => t.2.1) h1)
    · have h1 : stateAt zmodTwo Γ dir zmodTwoChoice (zmodTwo.edgeConfig Γ dir hdir.1 x) (ρ v) =
          zmodTwoChoice (zmodTwo.stateLabels Γ dir (zmodTwo.edgeConfig Γ dir hdir.1 x) (ρ v)) := by
        unfold stateAt
        rw [dif_neg h]
        rfl
      rw [h1, hl]
      rfl

/-- The matrix entries of an operator `A` of the Levin–Wen model of the theory `zmodTwo`
between the configurations of two labellings of the edges are the entries of an operator `L` on
the space of the labellings, when `A` is the compression of an operator of the full-register
form that restricts to `L` along the embedding `edgeEmbedding`. -/
theorem apply_edgeConfig_zmodTwo (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {ρ : V → D}
    (hρ : ∀ v, Γ.vert (ρ v) = v ∧ Γ.IsRoot dir (ρ v))
    {B : EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y) →L[ℂ]
      EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y)}
    {A : EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.SiteBasis Γ y) →L[ℂ]
      EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.SiteBasis Γ y)}
    {L : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2)}
    (hA : IsCompression (dec zmodTwo Γ dir zmodTwoChoice ρ) B A)
    (hB : ∀ ψ, B (edgeEmbedding Γ dir ψ) = edgeEmbedding Γ dir (L ψ)) (x' x : E → ZMod 2) :
    (A (EuclideanSpace.single (zmodTwo.edgeConfig Γ dir hdir.1 x) 1)).ofLp
      (zmodTwo.edgeConfig Γ dir hdir.1 x') = (L (EuclideanSpace.single x 1)).ofLp x' := by
  rw [← hA, dec_edgeConfig_zmodTwo Γ dir hΓ hdir hρ, dec_edgeConfig_zmodTwo Γ dir hΓ hdir hρ,
    ← edgeEmbedding_single, hB, edgeEmbedding_apply_fullEdgeConfig]

end ZModTwo

open CombinatorialMapB in
/-- The roots of the theta graph on the sphere with the edges `0` and `1` leaving the vertex
`0` and the edge `2` entering it: the dart `2` at the vertex `0` and the dart `5` at the vertex
`1`. -/
theorem thetaSphere_isRootChoice : IsRootChoice thetaSphere ![0, 1, 5] ![2, 5] :=
  ⟨CombinatorialMapB.BranchingTest.thetaSphere_isTrivalent, by unfold IsBranching; decide,
    by decide⟩

open CombinatorialMapB in
/-- The roots of the theta graph on the torus with the edges `0` and `1` leaving the vertex
`0` and the edge `2` entering it: the dart `2` at the vertex `0` and the dart `5` at the vertex
`1`. -/
theorem thetaTorus_isRootChoice : IsRootChoice thetaTorus ![0, 1, 5] ![2, 5] :=
  ⟨CombinatorialMapB.BranchingTest.thetaTorus_isTrivalent,
    CombinatorialMapB.BranchingTest.thetaTorus_isBranching, by decide⟩

end FullRegister

end FusionTheory
