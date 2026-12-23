/-
Edges between bordisms that are images of one compact manifold, prescribed near a part of it.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameSimplex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceFrames
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceSimplices
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantHomotopy
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity

/-!
# Bordisms that are images of a manifold

A vertex of any multi-index is the image of an oriented compact manifold under a map when its
points are the images that lie in its boxes and its structure sends a positive basis at each of
these points to a positive frame. Two images of one manifold under the ends of a family of
embeddings are joined by an edge along the family; near a compact part, for instance a collar of
the boundary, the edge may be prescribed by a family of linear maps to the fibres, so that its
faces there are given ones.

## Main definitions and results

* `FusionFieldTheory.IsBordismImage φ o p j`: the notion.
* `FusionFieldTheory.exists_edge_of_family`: the edge.
* `FusionFieldTheory.exists_image_of_maps`: a closed manifold as an image, prescribed near a
  compact part.
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {φ : Q → OrthonormalFrameB n E}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

/-- The vertex `p` is the image of `(M, o)` under `j`: its points are the images in its boxes and
its structure sends some positive basis at each of them to a positive frame. -/
structure IsBordismImage (φ : Q → OrthonormalFrameB n E) (o : Manifold.Orientation (𝓡∂ n) M)
    {K : Fin n → ℕ} {r : ℕ} (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0)
    (j : M → (Fin r → ℝ) × (Fin n → ℝ)) : Prop where
  /-- The points are the images in the boxes. -/
  support_eq : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) =
    (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1))) ''
      {m | ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1}
  /-- A positive basis goes to a positive frame. -/
  exists_frame : ∀ m, ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1 →
    ∃ (b : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) m)) (y : PositiveFrame φ),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)),
            extendZeroProd r n
              (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i))),
          (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The extended differential of a combination of tangent vectors. -/
theorem extendZeroProd_mfderiv_sum {r : ℕ} (j : M → (Fin r → ℝ) × (Fin n → ℝ)) (m : M)
    (c : Fin n → ℝ) (v : Fin n → TangentSpace (𝓡∂ n) m) :
    extendZeroProd r n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (∑ k, c k • v k)) =
      ∑ k, c k • extendZeroProd r n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (v k)) :=
  ((congrArg (extendZeroProd r n) (map_sum _ _ _)).trans (map_sum _ _ _)).trans
    (Finset.sum_congr rfl fun _ _ => (congrArg (extendZeroProd r n) (map_smul _ _ _)).trans
      (map_smul _ _ _))

omit [NeZero n] in
/-- The values of a tuple at a point and a vector are unique. -/
theorem graph_value_unique {K : Fin n → ℕ} {l : ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K l) {y : TotalInf n l}
    {u : (ℕ → ℝ) × (Fin n → ℝ)} {a a' : TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (h : ((y, u), a) ∈ p.1.2 0) (h' : ((y, u), a') ∈ p.1.2 0) : a = a' := by
  obtain ⟨x, V, T, hG⟩ := p.exists_linearEquiv_graph 0 ⟨_, h, rfl⟩
  obtain ⟨_, h1⟩ := (hG _ _).1 h
  obtain ⟨_, h2⟩ := (hG _ _).1 h'
  exact h1.trans h2.symm

variable {o : Manifold.Orientation (𝓡∂ n) M} {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {L : ∀ m : M, TangentSpace (𝓡∂ n) m →ₗ[ℝ] W} [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] [TopologicalSpace X]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [FiniteDimensional ℝ W] in
/-- The image of a frame under a family of linear maps that sends one positive basis at the point
to a positive frame is a positive frame. -/
theorem exists_positiveFrame_of_basis (z : EmbeddedFrames o L) {x : X}
    (Φ : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z) →ₗ[ℝ] E x)
    {c : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z))} {y : PositiveFrame φ}
    (hc : (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun (EmbeddedFrames.proj z))
    (hy : ∀ i, (⟨x, Φ (c i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩)
    {b : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z))}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun (EmbeddedFrames.proj z)) :
    ∃ y' : PositiveFrame φ, y'.proj = x ∧ ∀ i,
      (⟨x, Φ (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y'.proj, y'.vec i⟩ := by
  obtain rfl : x = y.proj := congrArg TotalSpace.proj (hy 0)
  obtain ⟨y', hy'⟩ := y.exists_recombine (D := (c.toMatrix b).transpose) (by
    rw [Matrix.det_transpose, ← Basis.det_apply]
    exact EmbeddedFrames.det_pos_of_orientation_eq hc hb)
  refine ⟨y', (congrArg TotalSpace.proj (hy' 0)).symm, fun i => Eq.trans ?_ (hy' i)⟩
  refine congrArg (TotalSpace.mk _) ?_
  conv_lhs => rw [← c.sum_repr (b i), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, TotalSpace.mk_inj.1 (hy k)]
  rfl

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- **The positive frames of an image.** Over the points in the boxes the structure reads off
continuous equivariant positive frames from the frames of the manifold. -/
theorem IsBordismImage.exists_frames (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle (𝓡∂ n) M => L ξ.1 ξ.2) [Nonempty (PositiveFrame φ)]
    {K : Fin n → ℕ} {r : ℕ} {p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} (h : IsBordismImage φ o p j)
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) :
    ∃ F : EmbeddedFrames o L → PositiveFrame φ,
      ContinuousOn F (EmbeddedFrames.proj ⁻¹'
        {m | ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1}) ∧
      (∀ (g : Matrix.rotationGroup n) z,
        ((j (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1 →
          F (g • z) = g • F z) ∧
      ∀ z i (v : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        ((j (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1 →
        ((Total.toInf ((j (EmbeddedFrames.proj z)).1, (j (EmbeddedFrames.proj z)).2,
          ExtSimplex.vertex (0 : Fin 1)), extendZeroProd r n (mfderiv (𝓡∂ n)
            𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) v)),
        (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := by
  classical
  let B : Set M := {m | ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1}
  choose b hbo hb using fun z : EmbeddedFrames o L => exists_basis_vec z rfl
  let u : EmbeddedFrames o L → Fin n → (Fin r → ℝ) × (Fin n → ℝ) := fun z i =>
    mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) (b z i)
  let pt : M → TotalInf n 0 := fun m =>
    Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1))
  have hex : ∀ z, EmbeddedFrames.proj z ∈ B → ∃ y : PositiveFrame φ, ∀ i,
      ((pt (EmbeddedFrames.proj z), extendZeroProd r n (u z i)),
        (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := by
    intro z hz
    obtain ⟨c, y, hc, hy⟩ := h.exists_frame _ hz
    let Φ : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z) →ₗ[ℝ] E y.proj := c.constr ℝ y.vec
    obtain ⟨y', hy'p, hy'⟩ := exists_positiveFrame_of_basis (y := y) z Φ hc
      (fun i => by simp [Φ]) (hbo z)
    refine ⟨y', fun i => ?_⟩
    let dj : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z) → (ℕ → ℝ) × (Fin n → ℝ) := fun v =>
      extendZeroProd r n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) v)
    have hsum := p.sum_smul_mem_graph 0 (x := pt (EmbeddedFrames.proj z))
      (u := fun k => dj (c k)) (y := y.proj) (e := y.vec) hy (fun k => c.repr (b z i) k)
    have hd : ∑ k, c.repr (b z i) k • dj (c k) = extendZeroProd r n (u z i) :=
      (extendZeroProd_mfderiv_sum j _ _ _).symm.trans (congrArg dj (c.sum_repr (b z i)))
    rw [hd] at hsum
    rw [← hy' i]
    convert hsum using 2
    simp [Φ, Basis.constr_apply_fintype]
  choose F₀ hF₀ using hex
  let F : EmbeddedFrames o L → PositiveFrame φ := fun z =>
    if hz : EmbeddedFrames.proj z ∈ B then F₀ z hz else Classical.arbitrary _
  have hmem : ∀ z i (v : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z)),
      L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i → EmbeddedFrames.proj z ∈ B →
      ((pt (EmbeddedFrames.proj z), extendZeroProd r n (mfderiv (𝓡∂ n)
          𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) v)),
        (⟨(F z).proj, (F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := by
    intro z i v hv hz
    obtain rfl : v = b z i := hL _ (hv.trans (hb z i).symm)
    rw [show F z = F₀ z hz from dif_pos hz]
    exact hF₀ z hz i
  refine ⟨F, ?_, fun g z hz => ?_, hmem⟩
  · -- continuity, from the simplex of the vertex
    obtain ⟨r', hr'⟩ := p.2.1
    obtain ⟨σ₀, -, hσ₀⟩ := hr' 0
    obtain ⟨σ, -, hσ'⟩ := σ₀.exists_graphInf_eq (le_max_right r r')
    have hσ : σ.graphInf = p.1.2 0 := hσ'.trans hσ₀
    have hu : ∀ i, Continuous fun z : EmbeddedFrames o L => u z i := fun i => by
      exact ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))).continuous).comp
          (hj.continuous_tangentMap (by simp))).comp
        (continuous_mk_of_comp_injective hL hLc EmbeddedFrames.continuous_proj
          (v := fun z => b z i) (((continuous_apply i).comp EmbeddedFrames.continuous_vec).congr
            fun z => (hb z i).symm))
    let P : EmbeddedFrames o L → Fin n → Total (max r r') n 0 ×
        ((Fin (max r r') → ℝ) × (Fin n → ℝ)) := fun z i =>
      (((padProd r (max r r') n (j (EmbeddedFrames.proj z))).1,
        (j (EmbeddedFrames.proj z)).2, ExtSimplex.vertex 0), padProd r (max r r') n (u z i))
    have hP : ∀ (z : EmbeddedFrames o L) (hz : EmbeddedFrames.proj z ∈ B) i,
        ∃ hq : P z i ∈ verticalBundle σ.M, σ.total ⟨P z i, hq⟩ =
          ⟨(F z).proj, (F z).vec i⟩ := by
      intro z hz i
      obtain ⟨q, hq⟩ := hσ.ge (hmem z i (b z i) (hb z i) hz)
      have e1 : q.1.1.toInf = pt (EmbeddedFrames.proj z) := congrArg (fun w => w.1.1) hq
      have e2 : extendZeroProd (max r r') n q.1.2 = extendZeroProd r n (u z i) :=
        congrArg (fun w => w.1.2) hq
      have h1 : q.1.1 = (P z i).1 := Total.toInf_injective
        (e1.trans (Prod.ext (extendZero_padCLM (le_max_left r r') _).symm rfl))
      have h2 : q.1.2 = (P z i).2 := extendZeroProd_injective _ _
        (e2.trans (extendZeroProd_padProd (le_max_left r r') n (u z i)).symm)
      exact ⟨(Prod.ext h1 h2 : q.1 = P z i) ▸ q.2,
        (σ.total_congr (Prod.ext h1 h2).symm).trans (congrArg Prod.snd hq)⟩
    refine continuousOn_iff_continuous_domRestrict.2
      (PositiveFrame.isInducing_toProd.continuous_iff.2 ?_)
    have hjz : Continuous fun z : EmbeddedFrames.proj (o := o) (L := L) ⁻¹' B =>
        j (EmbeddedFrames.proj (o := o) (L := L) z.1) :=
      hj.continuous.comp (EmbeddedFrames.continuous_proj.comp continuous_subtype_val)
    have hPc : ∀ i, Continuous fun z : EmbeddedFrames.proj (o := o) (L := L) ⁻¹' B =>
        P z.1 i := fun i =>
      ((continuous_fst.comp ((padProd r (max r r') n).continuous.comp hjz)).prodMk
        ((continuous_snd.comp hjz).prodMk continuous_const)).prodMk
          ((padProd r (max r r') n).continuous.comp ((hu i).comp continuous_subtype_val))
    have hc : ∀ i, Continuous fun z : EmbeddedFrames.proj ⁻¹' B =>
        (⟨(F z.1).proj, (F z.1).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := fun i =>
      (σ.continuous_total.comp ((hPc i).subtype_mk fun z => (hP z.1 z.2 i).1)).congr
        fun z => (hP z.1 z.2 i).2
    exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hc 0)).prodMk
      (continuous_pi hc)
  · have hgz : EmbeddedFrames.proj (g • z) ∈ B := hz
    have key : ∀ i, ((pt (EmbeddedFrames.proj z), extendZeroProd r n (mfderiv (𝓡∂ n)
          𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z)
            (∑ k, g.1.1 i k • b z k))),
        (⟨(F z).proj, (g • F z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
          p.1.2 0 := by
      intro i
      have hsum := p.sum_smul_mem_graph 0 (x := pt (EmbeddedFrames.proj z))
        (u := fun k => extendZeroProd r n (u z k)) (y := (F z).proj) (e := (F z).vec)
        (fun k => hmem z k (b z k) (hb z k) hz) (fun k => g.1.1 i k)
      rwa [PositiveFrame.vec_smul, extendZeroProd_mfderiv_sum]
    have e : ∀ i, (⟨(F (g • z)).proj, (F (g • z)).vec i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨(F z).proj, (g • F z).vec i⟩ := fun i => by
      refine graph_value_unique p (hmem (g • z) i (∑ k, g.1.1 i k • b z k) ?_ hgz) (key i)
      rw [EmbeddedFrames.vec_smul, ← Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (hb z k)]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
    exact PositiveFrame.ext_totalSpace (congrArg TotalSpace.proj (e 0)) e

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- An image under a map is one under the map followed by an inclusion of coordinates. -/
theorem IsBordismImage.pad {K : Fin n → ℕ} {r R : ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} (h : IsBordismImage φ o p j) (hr : r ≤ R)
    (hj : ∀ m, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m) :
    IsBordismImage φ o p fun m => padProd r R n (j m) := by
  have hpt : ∀ m, Total.toInf ((padProd r R n (j m)).1, (padProd r R n (j m)).2,
      ExtSimplex.vertex (0 : Fin 1)) =
        Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)) := fun m =>
    Prod.ext (extendZero_padCLM hr _) rfl
  refine ⟨h.support_eq.trans (image_congr fun m _ => (hpt m).symm), fun m hm => ?_⟩
  obtain ⟨b, y, hb, hy⟩ := h.exists_frame m hm
  refine ⟨b, y, hb, fun i => ?_⟩
  have e : extendZeroProd R n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (fun m => padProd r R n (j m)) m (b i)) =
      extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)) :=
    (congrArg (extendZeroProd R n) (mfderiv_padProd_comp _ (hj m) (b i))).trans
      (extendZeroProd_padProd hr n _)
  rw [hpt m, e]
  exact hy i

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- An end of an edge along a family is the image under the member there when it has its
intervals and agrees with it on independent vectors. -/
theorem spatial_eq_of_isBordismImage {K : Fin n → ℕ} {R : ℕ}
    (γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 1)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0) (b : Fin 2)
    {J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin n → ℝ)} {a : Fin 1 → ℝ}
    (ha : timePoint a = ExtSimplex.vertex b)
    (hI : ∀ i, (γ.1.1 i).spatial (fun _ : Fin (0 + 1) => b) = p.1.1 i)
    (hγ : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
      (fun q => (familyPoint J q).toInf) '' {q | (familyPoint J q).2 ∈ boxFamily γ.1.1})
    (hp : IsBordismImage φ o p (J a))
    (hval : ∀ m, ((J a m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1 →
      ∃ u : Fin n → (ℕ → ℝ) × (Fin n → ℝ), LinearIndependent ℝ u ∧ ∀ i, ∃ e,
        (((familyPoint J (a, m)).toInf, u i), e) ∈ γ.1.2 0 ∧
        ((Total.toInf ((J a m).1, (J a m).2, ExtSimplex.vertex (0 : Fin 1)), u i), e) ∈ p.1.2 0) :
    γ.spatial (fun _ : Fin (0 + 1) => b) = p := by
  let f : Fin (0 + 1) → Fin 2 := fun _ => b
  have hmap : ∀ s : ExtSimplex 0, ExtSimplex.map f s = timePoint a := fun s => by
    rw [ha, ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
  have hbox : ∀ (h : Fin n → ℝ),
      (h, timePoint a) ∈ boxFamily γ.1.1 ↔
        (h, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1 := by
    intro h
    rw [← funext hI]
    simp only [boxFamily, IntSimplex.spatial, mem_ofPred_eq]
    rw [show ExtSimplex.map (fun _ : Fin (0 + 1) => b) (ExtSimplex.vertex (0 : Fin 1)) =
      timePoint a from hmap _]
  have hpt : ∀ m, TotalInf.map f (Total.toInf ((J a m).1, (J a m).2,
      ExtSimplex.vertex (0 : Fin 1))) = (familyPoint J (a, m)).toInf := fun m =>
    Prod.ext rfl (Prod.ext rfl (hmap _))
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n)) E
      ((γ.spatial f).1.2 0) = GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := by
    rw [hp.support_eq]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨t, m⟩, hq, hqz⟩ := hγ.le ⟨_, hz, rfl⟩
      obtain rfl : t = a := timePoint_injective
        ((congrArg (fun w : TotalInf n 1 => w.2.2) hqz).trans (hmap _))
      refine ⟨m, (hbox _).1 hq, Prod.ext ?_ (Prod.ext ?_ (ExtSimplex.eq_vertex_zero _).symm)⟩
      · exact (congrArg (fun w : TotalInf n 1 => w.1) hqz :)
      · exact (congrArg (fun w : TotalInf n 1 => w.2.1) hqz :)
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨⟨⟨y, w⟩, e⟩, hz, hy⟩ := hγ.ge ⟨(a, m), (hbox _).2 hm, rfl⟩
      obtain rfl : y = _ := hy
      refine ⟨((Total.toInf ((J a m).1, (J a m).2, ExtSimplex.vertex (0 : Fin 1)), w), e), ?_,
        rfl⟩
      change ((TotalInf.map f _, w), e) ∈ γ.1.2 0
      rwa [hpt]
  refine Subtype.ext (Prod.ext (funext hI) (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine graph_eq_of_forall_mem (γ.spatial f) p hsupp fun y hy => ?_
  obtain ⟨m, hm, rfl⟩ := hp.support_eq.le (hsupp.le hy)
  obtain ⟨u, hu, he⟩ := hval m hm
  refine ⟨u, hu, fun i => ?_⟩
  obtain ⟨e, h1, h2⟩ := he i
  refine ⟨e, ?_, h2⟩
  change ((TotalInf.map f _, u i), e) ∈ γ.1.2 0
  rwa [hpt]

omit [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
set_option synthInstance.maxHeartbeats 400000 in
/-- Linear maps to the fibres, continuous over a part of the base and positive on positive bases,
read a frame as a positive frame, equivariantly and continuously, at every time. -/
theorem exists_positiveFrames_of_maps [Nonempty (PositiveFrame φ)] (hL : ∀ m, Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle (𝓡∂ n) M => L ξ.1 ξ.2) {R : ℕ}
    {J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin n → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × M => J q.1 q.2))
    {V : Set M} (g : (Fin 1 → ℝ) × M → X) (A : ∀ q, (Fin R → ℝ) × (Fin n → ℝ) →ₗ[ℝ] E (g q))
    (hA : ContinuousOn (fun w : ((Fin 1 → ℝ) × M) × ((Fin R → ℝ) × (Fin n → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1) (A w.1 w.2)) ((univ ×ˢ V) ×ˢ univ))
    (hpos : ∀ t, ∀ m ∈ V, ∃ (b : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) m)) (y : PositiveFrame φ),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, (⟨g (t, m), A (t, m)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) m (b i))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩) :
    ∃ G₀ : EmbeddedFrames o L × ℝ → PositiveFrame φ,
      (∀ z t, EmbeddedFrames.proj z ∈ V → ∀ i (v : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        (⟨g (fun _ => t, EmbeddedFrames.proj z), A (fun _ => t, EmbeddedFrames.proj z)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t)
            (EmbeddedFrames.proj z) v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(G₀ (z, t)).proj, (G₀ (z, t)).vec i⟩) ∧
      ContinuousOn G₀ ((EmbeddedFrames.proj ⁻¹' V) ×ˢ univ) ∧
      ∀ (γ : Matrix.rotationGroup n) z t, EmbeddedFrames.proj z ∈ V →
        G₀ (γ • z, t) = γ • G₀ (z, t) := by
  classical
  choose b hbo hb using fun z : EmbeddedFrames o L => exists_basis_vec z rfl
  have hex : ∀ (z : EmbeddedFrames o L) (t : ℝ), EmbeddedFrames.proj z ∈ V →
      ∃ y : PositiveFrame φ, y.proj = g (fun _ => t, EmbeddedFrames.proj z) ∧ ∀ i,
        (⟨g (fun _ => t, EmbeddedFrames.proj z), A (fun _ => t, EmbeddedFrames.proj z)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t)
            (EmbeddedFrames.proj z) (b z i))⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨y.proj, y.vec i⟩ := fun z t hz => by
    obtain ⟨c, y, hc, hy⟩ := hpos (fun _ => t) _ hz
    exact exists_positiveFrame_of_basis (y := y) z ((A (fun _ => t, EmbeddedFrames.proj z)).comp
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t)
        (EmbeddedFrames.proj z)).toLinearMap) hc hy (hbo z)
  choose G hGp hGv using hex
  let G₀ : EmbeddedFrames o L × ℝ → PositiveFrame φ := fun w =>
    if hw : EmbeddedFrames.proj w.1 ∈ V then G w.1 w.2 hw else Classical.arbitrary _
  have hG₀v : ∀ z t (hz : EmbeddedFrames.proj z ∈ V) i (v : TangentSpace (𝓡∂ n)
      (EmbeddedFrames.proj z)), L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
      (⟨g (fun _ => t, EmbeddedFrames.proj z), A (fun _ => t, EmbeddedFrames.proj z)
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t)
          (EmbeddedFrames.proj z) v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(G₀ (z, t)).proj, (G₀ (z, t)).vec i⟩ := by
    intro z t hz i v hv
    obtain rfl : v = b z i := hL _ (hv.trans (hb z i).symm)
    rw [show G₀ (z, t) = G z t hz from dif_pos hz]
    exact hGv z t hz i
  have hG₀c : ContinuousOn G₀ ((EmbeddedFrames.proj ⁻¹' V) ×ˢ univ) := by
    refine continuousOn_iff_continuous_domRestrict.2
      (PositiveFrame.isInducing_toProd.continuous_iff.2 ?_)
    let S : Set (EmbeddedFrames o L × ℝ) := (EmbeddedFrames.proj ⁻¹' V) ×ˢ univ
    have hq : Continuous fun w : S => ((fun _ : Fin 1 => w.1.2), EmbeddedFrames.proj w.1.1) :=
      (continuous_pi fun _ => continuous_snd.comp continuous_subtype_val).prodMk
        (EmbeddedFrames.continuous_proj.comp (continuous_fst.comp continuous_subtype_val))
    have hv : ∀ i, Continuous fun w : S =>
        (⟨(G₀ w.1).proj, (G₀ w.1).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) := fun i => by
      have h1 : Continuous fun z : EmbeddedFrames o L =>
          (⟨EmbeddedFrames.proj z, b z i⟩ : TangentBundle (𝓡∂ n) M) :=
        continuous_mk_of_comp_injective hL hLc EmbeddedFrames.continuous_proj
          (v := fun z => b z i) (((continuous_apply i).comp EmbeddedFrames.continuous_vec).congr
            fun z => (hb z i).symm)
      refine (hA.comp_continuous (hq.prodMk ((continuous_mfderiv_family (hJ.of_le (by simp))).comp
        ((continuous_fst.comp hq).prodMk (h1.comp (continuous_fst.comp continuous_subtype_val)))))
        fun w => ⟨⟨mem_univ _, w.2.1⟩, mem_univ _⟩).congr fun w => ?_
      exact hG₀v w.1.1 w.1.2 w.2.1 i _ (hb w.1.1 i)
    exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hv 0)).prodMk
      (continuous_pi hv)
  have hG₀g : ∀ (γ : Matrix.rotationGroup n) z t, EmbeddedFrames.proj z ∈ V →
      G₀ (γ • z, t) = γ • G₀ (z, t) := by
    intro γ z t hz
    have e : ∀ i, (⟨(G₀ (γ • z, t)).proj, (G₀ (γ • z, t)).vec i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(G₀ (z, t)).proj, (γ • G₀ (z, t)).vec i⟩ := fun i => by
      have hgz : L (EmbeddedFrames.proj z) (∑ k, γ.1.1 i k • b z k) =
          EmbeddedFrames.vec (γ • z) i := by
        rw [EmbeddedFrames.vec_smul, map_sum]
        simp only [map_smul, hb]
      refine (hG₀v (γ • z) t hz i (∑ k, γ.1.1 i k • b z k) hgz).symm.trans ?_
      have hval := fun k => hG₀v z t hz k (b z k) (hb z k)
      have hp0 : g (fun _ => t, EmbeddedFrames.proj z) = (G₀ (z, t)).proj :=
        congrArg TotalSpace.proj (hval 0)
      rw [PositiveFrame.vec_smul]
      change (⟨g (fun _ => t, EmbeddedFrames.proj z), A (fun _ => t, EmbeddedFrames.proj z) (mfderiv
        (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t) (EmbeddedFrames.proj z)
          (∑ k, γ.1.1 i k • b z k))⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = _
      generalize hy : G₀ (z, t) = y at hval hp0 ⊢
      obtain ⟨x, w, hw⟩ := y
      obtain rfl : g (fun _ => t, EmbeddedFrames.proj z) = x := hp0
      refine congrArg (TotalSpace.mk _) ?_
      refine ((congrArg _ (map_sum _ _ _)).trans (map_sum _ _ _)).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      exact ((congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)).trans
        (congrArg (_ • ·) (TotalSpace.mk_inj.1 (hval k)))
    exact PositiveFrame.ext_totalSpace (congrArg TotalSpace.proj (e 0)) e
  exact ⟨G₀, hG₀v, hG₀c, hG₀g⟩

/-- **The edge along a family, prescribed near a compact part.** Let `J` be a family of embeddings
of a compact oriented manifold with the boundary outside the boxes, submersive at the cuts, from
one image to another, and `g`, `A` linear maps to the fibres near the compact part `Kc`, positive
on positive bases and agreeing near the ends with the structures of the two images. Some edge
joins the two images along `J` and is `A` on `Kc`. -/
theorem exists_edge_of_family {pr : Q → X} [T2Space M] [CompactSpace M]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {K : Fin n → ℕ} {R : ℕ} {p p' : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0}
    (I : ∀ i, IntSimplex (K i) 1)
    (hI₀ : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = p.1.1 i)
    (hI₁ : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) = p'.1.1 i)
    (J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin n → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × M => J q.1 q.2))
    (hinj : ∀ t, Function.Injective (J t))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin 1 → ℝ) × M => (J q.1 q.2).1))
    (hbdry : ∀ q : (Fin 1 → ℝ) × M, (𝓡∂ n).IsBoundaryPoint q.2 →
      (familyPoint J q).2 ∉ boxFamily I)
    (hcut : ∀ t x, (familyPoint J (t, x)).2 ∈ boxFamily I → ∀ i k,
      (I i).a k (timePoint t) ≤ (J t x).2 i → (J t x).2 i ≤ (I i).b k (timePoint t) →
      ∀ w : Fin n → ℝ, ∃ v : TangentSpace (𝓡∂ n) x, ∀ i', i ≤ i' →
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) x v).2 i' = w i')
    (hp : IsBordismImage φ o p (J fun _ => 0)) (hp' : IsBordismImage φ o p' (J fun _ => 1))
    {V Kc : Set M} (hV : IsOpen V) (hKc : IsCompact Kc) (hKV : Kc ⊆ V)
    (hcov₀ : ∀ m, m ∉ V →
      ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1)
    (hcov₁ : ∀ m, m ∉ V →
      ((J (fun _ => 1) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p'.1.1)
    (g : (Fin 1 → ℝ) × M → X) (A : ∀ q, (Fin R → ℝ) × (Fin n → ℝ) →ₗ[ℝ] E (g q))
    (hA : ContinuousOn (fun w : ((Fin 1 → ℝ) × M) × ((Fin R → ℝ) × (Fin n → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1) (A w.1 w.2)) ((univ ×ˢ V) ×ˢ univ))
    (hpos : ∀ t, ∀ m ∈ V, ∃ (b : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) m)) (y : PositiveFrame φ),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, (⟨g (t, m), A (t, m)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) m (b i))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩)
    (hA₀ : ∀ t : ℝ, t < 1 / 3 → ∀ m ∈ V,
      ((J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p.1.1 → ∀ v,
        ((Total.toInf ((J (fun _ => 0) m).1, (J (fun _ => 0) m).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd R n
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => 0) m v)),
        (⟨g (fun _ => t, m), A (fun _ => t, m)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t) m v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0)
    (hA₁ : ∀ t : ℝ, 2 / 3 < t → ∀ m ∈ V,
      ((J (fun _ => 1) m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily p'.1.1 → ∀ v,
        ((Total.toInf ((J (fun _ => 1) m).1, (J (fun _ => 1) m).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd R n
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => 1) m v)),
        (⟨g (fun _ => t, m), A (fun _ => t, m)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => t) m v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p'.1.2 0)
    (hclamp : ∀ (t : Fin 1 → ℝ), ∀ m ∈ Kc, ∀ v,
      (⟨g (t, m), A (t, m)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) m v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨g (fun _ => (Set.projIcc 0 1 zero_le_one (t 0) : ℝ), m),
          A (fun _ => (Set.projIcc 0 1 zero_le_one (t 0) : ℝ), m)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
            (J fun _ => (Set.projIcc 0 1 zero_le_one (t 0) : ℝ)) m v)⟩) :
    ∃ γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 1,
      γ.1.1 = I ∧
      γ.spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = p ∧
      γ.spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) = p' ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
        (fun q => (familyPoint J q).toInf) '' {q | (familyPoint J q).2 ∈ boxFamily I} ∧
      ∀ t, ∀ m ∈ Kc, (familyPoint J (t, m)).2 ∈ boxFamily I → ∀ v,
        (((familyPoint J (t, m)).toInf, extendZeroProd R n
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) m v)),
        (⟨g (t, m), A (t, m) (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) m v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ γ.1.2 0 := by
  classical
  -- the frames are read in the first member of the family
  let L : ∀ m : M, TangentSpace (𝓡∂ n) m →ₗ[ℝ] EuclideanSpace ℝ (Fin R ⊕ Fin n) := fun m =>
    (euclid R n).toLinearEquiv.toLinearMap.comp
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => 0) m).toLinearMap
  have hJt : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hL : ∀ m, Injective (L m) := fun m => (euclid R n).injective.comp (hd _ m)
  have hLc : Continuous fun ξ : TangentBundle (𝓡∂ n) M => L ξ.1 ξ.2 :=
    (euclid R n).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))).continuous).comp
        ((hJt _).continuous_tangentMap (by simp)))
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let : SMul (Matrix.rotationGroup n) (EmbeddedFrames o L) :=
    (inferInstance : MulAction (Matrix.rotationGroup n) (EmbeddedFrames o L)).toSMul
  have := hφ.2.1.1
  have : Nonempty (PositiveFrame φ) := ⟨PositiveFrame.ofPoint (Classical.arbitrary Q)⟩
  obtain ⟨f₀, hf₀, hf₀g, hf₀m⟩ := hp.exists_frames hL hLc (hJt _)
  obtain ⟨f₁, hf₁, hf₁g, hf₁m⟩ := hp'.exists_frames hL hLc (hJt _)
  have hBo : ∀ (q : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0)
      (j : M → (Fin R → ℝ) × (Fin n → ℝ)), Continuous j →
      IsOpen {m | ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1} := by
    intro q j hj
    obtain ⟨O, hOo, hO⟩ := exists_isOpen_ambient_box R q.1.1
    have : {m | ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1} =
        (fun m => Total.toAmbient ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1))) ⁻¹' O :=
      Set.ext fun m => (hO ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1))).symm
    rw [this]
    exact hOo.preimage ((continuous_fst.comp hj).prodMk
      ((continuous_snd.comp hj).prodMk continuous_const))
  -- the frames near the compact part
  choose b hbo hb using fun z : EmbeddedFrames o L => exists_basis_vec z rfl
  obtain ⟨G₀, hG₀v, hG₀c, hG₀g⟩ := exists_positiveFrames_of_maps hL hLc hJ g A hA hpos
  -- the homotopy
  let ι : EuclideanHalfSpace n → Fin n → ℝ := fun x => x.1
  let ρ : (Fin n → ℝ) → EuclideanHalfSpace n := fun y =>
    ⟨WithLp.toLp 2 (update y 0 (max (y 0) 0)), by simp⟩
  have hρ : LeftInverse ρ ι := fun x => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rcases eq_or_ne i 0 with rfl | hi
    · simp [ρ, ι, x.2]
    · simp [ρ, ι, hi]
  obtain ⟨F, hF, hF₀, hF₁, hFK⟩ := exists_equivariant_homotopy_rel (ι := ι) (r := ρ)
    (by fun_prop) (by fun_prop) hρ hP
    (fun x => ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩)
    (PositiveFrame.subsingleton_homotopyGroup hφ) (hBo p _ (hJt _).continuous)
    (hBo p' _ (hJt _).continuous) hV hKc hKV
    (eq_univ_of_forall fun m => or_iff_not_imp_right.2 (hcov₀ m))
    (eq_univ_of_forall fun m => or_iff_not_imp_right.2 (hcov₁ m))
    hf₀ hf₁ hf₀g hf₁g hG₀c hG₀g
    (fun z t hz hzV ht => by
      have e : ∀ i, (⟨(G₀ (z, t)).proj, (G₀ (z, t)).vec i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨(f₀ z).proj, (f₀ z).vec i⟩ := fun i =>
        (hG₀v z t hzV i _ (hb z i)).symm.trans
          (graph_value_unique p (hA₀ t ht _ hzV hz (b z i)) (hf₀m z i _ (hb z i) hz))
      exact PositiveFrame.ext_totalSpace (congrArg TotalSpace.proj (e 0)) e)
    (fun z t hz hzV ht => by
      have e : ∀ i, (⟨(G₀ (z, t)).proj, (G₀ (z, t)).vec i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨(f₁ z).proj, (f₁ z).vec i⟩ := fun i =>
        (hG₀v z t hzV i _ (hb z i)).symm.trans
          (graph_value_unique p' (hA₁ t ht _ hzV hz (b z i)) (hf₁m z i _ (hb z i) hz))
      exact PositiveFrame.ext_totalSpace (congrArg TotalSpace.proj (e 0)) e)
  let F' : C(EmbeddedFrames o L × (Fin 1 → ℝ), PositiveFrame φ) :=
    ⟨fun w => F (w.1, projIcc (0 : ℝ) 1 zero_le_one (w.2 0)), F.continuous.comp
      (continuous_fst.prodMk
        (continuous_projIcc.comp ((continuous_apply (0 : Fin 1)).comp continuous_snd)))⟩
  obtain ⟨γ, hγI, hγM, hγv⟩ := exists_tuple_positiveFrames hL hLc I J hJ hinj hd hbdd hbdry hcut
    F' fun g z t => hF g z _
  -- the ends
  have hend : ∀ (c : Fin 2) (q : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0)
      (f : EmbeddedFrames o L → PositiveFrame φ),
      (∀ i, (I i).spatial (fun _ : Fin (0 + 1) => c) = q.1.1 i) →
      IsBordismImage φ o q (J fun _ => ((c : ℕ) : ℝ)) →
      (∀ z, ((J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).2,
          ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily q.1.1 →
        F' (z, fun _ => ((c : ℕ) : ℝ)) = f z) →
      (∀ z i (v : TangentSpace (𝓡∂ n) (EmbeddedFrames.proj z)),
        L (EmbeddedFrames.proj z) v = EmbeddedFrames.vec z i →
        ((J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)) ∈
          boxFamily q.1.1 →
        ((Total.toInf ((J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).1,
          (J (fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
            (J fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z) v)),
        (⟨(f z).proj, (f z).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ q.1.2 0) →
      γ.spatial (fun _ : Fin (0 + 1) => c) = q := by
    intro c q f hIc hq hFc hfm
    have hc := timePoint_const_eq_vertex c
    refine spatial_eq_of_isBordismImage γ q c hc (fun i => by rw [hγI]; exact hIc i)
      (by rw [hγI]; exact hγM) hq fun m hm => ?_
    obtain ⟨z, rfl⟩ := hP.surjective m
    have hbox : (familyPoint J (fun _ => ((c : ℕ) : ℝ), EmbeddedFrames.proj z)).2 ∈
        boxFamily I := by
      intro i
      have h := hm i
      rw [← funext hIc] at h
      simp only [IntSimplex.spatial, ExtSimplex.map_vertex] at h
      simpa [familyPoint, hc] using h
    refine ⟨fun i => extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
      (J fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z) (b z i)), ?_, fun i => ?_⟩
    · let G' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ) :=
        (extendZeroProd R n).comp (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
          (J fun _ => ((c : ℕ) : ℝ)) (EmbeddedFrames.proj z)).toLinearMap
      exact (b z).linearIndependent.map' G' (LinearMap.ker_eq_bot.2 fun v v' h =>
        hd _ _ (extendZeroProd_injective R n h))
    · exact ⟨_, hγv z _ i _ (hb z i) hbox, by
        rw [hFc z hm]
        exact hfm z i _ (hb z i) hm⟩
  have e0 : (fun _ : Fin 1 => (((0 : Fin 2) : ℕ) : ℝ)) = fun _ => 0 := by simp
  have e1 : (fun _ : Fin 1 => (((1 : Fin 2) : ℕ) : ℝ)) = fun _ => 1 := by simp
  refine ⟨γ, hγI, hend 0 p f₀ hI₀ (by rw [e0]; exact hp) (fun z hz => ?_)
      (by rw [e0]; exact hf₀m),
    hend 1 p' f₁ hI₁ (by rw [e1]; exact hp') (fun z hz => ?_) (by rw [e1]; exact hf₁m), hγM,
    fun t m hm hbox v => ?_⟩
  · change F (z, projIcc (0 : ℝ) 1 zero_le_one (((0 : Fin 2) : ℕ) : ℝ)) = f₀ z
    rw [show (((0 : Fin 2) : ℕ) : ℝ) = 0 by simp, projIcc_left]
    exact hF₀ z (by rw [e0] at hz; exact hz)
  · change F (z, projIcc (0 : ℝ) 1 zero_le_one (((1 : Fin 2) : ℕ) : ℝ)) = f₁ z
    rw [show (((1 : Fin 2) : ℕ) : ℝ) = 1 by simp, projIcc_right]
    exact hF₁ z (by rw [e1] at hz; exact hz)
  · obtain ⟨z, rfl⟩ := hP.surjective m
    have key : ∀ i, (((familyPoint J (t, EmbeddedFrames.proj z)).toInf, extendZeroProd R n
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z) (b z i))),
        (⟨g (t, EmbeddedFrames.proj z), A (t, EmbeddedFrames.proj z) (mfderiv (𝓡∂ n)
          𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z) (b z i))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ γ.1.2 0 := fun i => by
      rw [hclamp t _ hm, hG₀v z _ (hKV hm) i _ (hb z i), ← hFK z _ hm]
      exact hγv z t i _ (hb z i) hbox
    have hsum := γ.sum_smul_mem_graph 0 key fun k => (b z).repr v k
    rw [← extendZeroProd_mfderiv_sum, (b z).sum_repr] at hsum
    have e : A (t, EmbeddedFrames.proj z) (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t)
        (EmbeddedFrames.proj z) v) = ∑ k, (b z).repr v k • A (t, EmbeddedFrames.proj z)
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) (EmbeddedFrames.proj z)
            (b z k)) := by
      conv_lhs => rw [← (b z).sum_repr v]
      rw [map_sum]
      exact ((congrArg _ (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).trans
        (map_sum _ _ _)).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
    rw [e]
    exact hsum

/-- **A closed manifold is a bordism with structure prescribed near a compact part.** Let all
points of an embedded closed oriented manifold be in the boxes, submersive at the cuts, and let
linear maps to the fibres be given near a compact part, positive on positive bases. Some vertex is
the image of the manifold and has these maps as its structure on the part. -/
theorem exists_image_of_maps {pr : Q → X} [T2Space M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {K : Fin n → ℕ} (I : ∀ i, IntSimplex (K i) 0) {R : ℕ} {j : M → (Fin R → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j x))
    (hin : ∀ m, ((j m).2, ExtSimplex.vertex (0 : Fin 1)) ∈ boxFamily I)
    (hcut : ∀ m i k, (I i).a k (ExtSimplex.vertex 0) ≤ (j m).2 i →
      (j m).2 i ≤ (I i).b k (ExtSimplex.vertex 0) → ∀ w : Fin n → ℝ,
      ∃ v : TangentSpace (𝓡∂ n) m, ∀ i', i ≤ i' →
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j m v).2 i' = w i')
    {V Kc : Set M} (hV : IsOpen V) (hKc : IsCompact Kc) (hKV : Kc ⊆ V) (g : M → X)
    (A : ∀ m, (Fin R → ℝ) × (Fin n → ℝ) →ₗ[ℝ] E (g m))
    (hA : ContinuousOn (fun w : M × ((Fin R → ℝ) × (Fin n → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1) (A w.1 w.2)) (V ×ˢ univ))
    (hpos : ∀ m ∈ V, ∃ (b : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) m)) (y : PositiveFrame φ),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, (⟨g m, A m (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j m (b i))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 0,
      p.1.1 = I ∧ IsBordismImage φ o p j ∧
      ∀ m ∈ Kc, ∀ v, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j m v)),
        (⟨g m, A m (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j m v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := by
  classical
  let L : ∀ m : M, TangentSpace (𝓡∂ n) m →ₗ[ℝ] EuclideanSpace ℝ (Fin R ⊕ Fin n) := fun m =>
    (euclid R n).toLinearEquiv.toLinearMap.comp
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j m).toLinearMap
  have hL : ∀ m, Injective (L m) := fun m => (euclid R n).injective.comp (hd m)
  have hLc : Continuous fun ξ : TangentBundle (𝓡∂ n) M => L ξ.1 ξ.2 :=
    (euclid R n).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))).continuous).comp (hj.continuous_tangentMap (by simp)))
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let : SMul (Matrix.rotationGroup n) (EmbeddedFrames o L) :=
    (inferInstance : MulAction (Matrix.rotationGroup n) (EmbeddedFrames o L)).toSMul
  have := hφ.2.1.1
  have : Nonempty (PositiveFrame φ) := ⟨PositiveFrame.ofPoint (Classical.arbitrary Q)⟩
  obtain ⟨G₀, hG₀v, hG₀c, hG₀g⟩ := exists_positiveFrames_of_maps (o := o) (φ := φ) hL hLc
    (J := fun _ => j) (hj.comp contMDiff_snd) (V := V) (fun w => g w.2) (fun w => A w.2)
    (hA.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun w hw => ⟨hw.1.2, mem_univ _⟩)
    (fun _ m hm => hpos m hm)
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ n) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph, hxc⟩
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_smul_eqOn hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) hKc hV hKV (f₀ := fun z => G₀ (z, 0))
    (hG₀c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => ⟨hz, mem_univ _⟩) (fun z hz γ => hG₀g γ z 0 hz)
  have ht : ∀ t : Fin 0 → ℝ, timePoint t = ExtSimplex.vertex (0 : Fin 1) := fun t =>
    ExtSimplex.eq_vertex_zero _
  have hpt : ∀ (t : Fin 0 → ℝ) m,
      familyPoint (fun _ => j) (t, m) = ((j m).1, (j m).2, ExtSimplex.vertex 0) := fun t m =>
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _))
  obtain ⟨p, hpI, hpS, hpv⟩ := exists_tuple_positiveFrames hL hLc (l := 0) I (fun _ => j)
    (hj.comp contMDiff_snd) (fun _ => hinj) (fun _ => hd)
    (((isCompact_range (continuous_fst.comp hj.continuous)).isBounded).subset
      (range_subset_iff.2 fun q => mem_range_self q.2))
    (fun q hq => absurd hq
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q.2).1
        (BoundarylessManifold.isInteriorPoint (x := q.2))))
    (fun t m _ i k ha hb => hcut m i k (ht t ▸ ha) (ht t ▸ hb))
    ⟨fun w => F w.1, F.continuous.comp continuous_fst⟩ fun γ z _ => hF γ z
  let t₀ : Fin 0 → ℝ := fun i => i.elim0
  have hbox : ∀ m, (familyPoint (fun _ => j) (t₀, m)).2 ∈ boxFamily I := fun m => by
    rw [hpt]
    exact hin m
  refine ⟨p, hpI, ⟨?_, fun m _ => ?_⟩, fun m hm v => ?_⟩
  · rw [hpS, hpI]
    ext y
    constructor
    · rintro ⟨⟨t, m⟩, -, rfl⟩
      exact ⟨m, hin m, congrArg Total.toInf (hpt t m).symm⟩
    · rintro ⟨m, -, rfl⟩
      exact ⟨(t₀, m), hbox m, congrArg Total.toInf (hpt t₀ m)⟩
  · obtain ⟨z, rfl⟩ := hP.surjective m
    obtain ⟨b, hb, hbv⟩ := exists_basis_vec z rfl
    refine ⟨b, F z, hb, fun i => ?_⟩
    rw [← hpt t₀]
    exact hpv z t₀ i (b i) (hbv i) (hbox _)
  · obtain ⟨z, rfl⟩ := hP.surjective m
    obtain ⟨b, -, hbv⟩ := exists_basis_vec z rfl
    have key : ∀ i, (((Total.toInf ((j (EmbeddedFrames.proj z)).1,
          (j (EmbeddedFrames.proj z)).2, ExtSimplex.vertex (0 : Fin 1))),
          extendZeroProd R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j
            (EmbeddedFrames.proj z) (b i))),
        (⟨g (EmbeddedFrames.proj z), A (EmbeddedFrames.proj z) (mfderiv (𝓡∂ n)
          𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) (b i))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0 := fun i => by
      rw [hG₀v z 0 (hKV hm) i _ (hbv i), show G₀ (z, 0) = F z from (hFK hm).symm, ← hpt t₀]
      exact hpv z t₀ i _ (hbv i) (hbox _)
    have hsum := p.sum_smul_mem_graph 0 key fun k => b.repr v k
    rw [← extendZeroProd_mfderiv_sum, b.sum_repr] at hsum
    have e : A (EmbeddedFrames.proj z) (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j
        (EmbeddedFrames.proj z) v) = ∑ k, b.repr v k • A (EmbeddedFrames.proj z) (mfderiv (𝓡∂ n)
          𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) j (EmbeddedFrames.proj z) (b k)) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      exact ((congrArg _ (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).trans
        (map_sum _ _ _)).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
    rw [e]
    exact hsum

end FusionFieldTheory
