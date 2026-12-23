import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Tools for working with the site of small manifolds

Objects of `SmallSmoothManifoldCat` are manifolds with real numbers as points.  We transport the
line into this category.

We then study pullback squares along a submersion.  If the submersion kills a tangent vector of
its total space, that vector is the image of a vertical tangent vector of the pullback.  To see
this, one takes the slices in the local product decompositions of the submersion and lifts them
to the pullback.

## Main results

* `SmallSmoothManifoldCat.Sanity.ofEmbedding.diffeo`: transporting a manifold does not change its
  diffeomorphism type.
* `SmallSmoothManifoldCat.Sanity.subcanonical`: every representable presheaf is a sheaf.
* `StructuredManifoldSite.Sanity.exists_mem_range_of_mem`: the members of a covering sieve are
  jointly surjective on points.
* `StructuredManifoldSite.Sanity.exists_mfderiv_eq`: vertical tangent vectors lift through a
  pullback square of manifolds along a submersion.
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped Manifold ContDiff

noncomputable section

namespace SmallSmoothManifoldCat.Sanity

end SmallSmoothManifoldCat.Sanity

namespace StructuredManifoldSite.Sanity

/-- For the site of manifolds, local diffeomorphisms have their ordinary meaning, since every
morphism is cartesian over the identity functor. -/
theorem ofMan_isLocalDiffeomorph_iff {X₁ X₂ : SmallSmoothManifoldCat} (h : X₁ ⟶ X₂) :
    StructuredManifoldSite.IsLocalDiffeomorph (S := ofMan) h ↔
      _root_.IsLocalDiffeomorph (𝓡 X₁.dim) (𝓡 X₂.dim) ∞ h := by
  refine ⟨fun both => both.2, fun smooth => ⟨?_, smooth⟩⟩
  change (𝟭 SmallSmoothManifoldCat).IsStronglyCartesian h h
  have over : (𝟭 SmallSmoothManifoldCat).IsHomLift h h := IsHomLift.map (𝟭 _) h
  refine { universal_property' := fun {W} r t ht => ⟨r, ⟨IsHomLift.map (𝟭 _) r, ?_⟩, ?_⟩ }
  · exact IsHomLift.eq_of_isHomLift (𝟭 _) (r ≫ h) t
  · rintro r' ⟨over', -⟩
    exact (IsHomLift.eq_of_isHomLift (𝟭 _) r r').symm

end StructuredManifoldSite.Sanity

/-- Smoothness of order `∞` is smoothness of nonzero order. -/
theorem smoothness_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr ENat.top_ne_zero

/-- A point of Euclidean one-space is determined by its single coordinate. -/
theorem coord_injective : Function.Injective fun v : EuclideanSpace ℝ (Fin 1) => v 0 := by
  intro p q hpq
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  exact hpq

namespace SmallSmoothManifoldCat.Sanity

/-- The line as a small manifold: each point is encoded by its coordinate. -/
def line : SmallSmoothManifoldCat := ofEmbedding (𝓡 1) 1
  (ContinuousLinearEquiv.refl ℝ _) _ coord_injective

/-- The encoded line is diffeomorphic to Euclidean one-space. -/
theorem line_isDiffeomorphicEuclidean : line.IsDiffeomorphicEuclidean 1 := by
  exact Nonempty.intro (ofEmbedding.diffeo _ _ _ _ _)

end SmallSmoothManifoldCat.Sanity

namespace StructuredManifoldSite.Sanity

open SmallSmoothManifoldCat.Sanity

/-- The structured manifold site given by manifolds lying over themselves. -/
def manSite : StructuredManifoldSite :=
  ofMan

section Submersion

variable {M₁ M₂ M₃ : SmallSmoothManifoldCat}

/-- A morphism of small manifolds is differentiable at each point. -/
theorem mdiff (h : M₁ ⟶ M₂) (a : M₁) : MDifferentiableAt (𝓡 M₁.dim) (𝓡 M₂.dim) h a := by
  have smooth_at := h.contMDiff a
  exact smooth_at.mdifferentiableAt smoothness_ne_zero

/-- The derivative of a composite morphism, applied to a tangent vector. -/
theorem mfderiv_hom_comp_apply (h : M₁ ⟶ M₂) (k : M₂ ⟶ M₃) (a : M₁) {b : M₂} (hab : h a = b)
    (ξ : TangentSpace (𝓡 M₁.dim) a) :
    mfderiv (𝓡 M₁.dim) (𝓡 M₃.dim) (h ≫ k) a ξ =
      mfderiv (𝓡 M₂.dim) (𝓡 M₃.dim) k b (mfderiv (𝓡 M₁.dim) (𝓡 M₂.dim) h a ξ) := by
  have outer := mdiff k b
  have inner := mdiff h a
  exact mfderiv_comp_apply_of_eq a outer inner hab ξ

/-- Replacing the base point by an equal one does not affect the derivative. -/
theorem mfderiv_congr_pt (h : M₁ ⟶ M₂) {a b : M₁} (hab : a = b)
    (ξ : TangentSpace (𝓡 M₁.dim) a) :
    mfderiv (𝓡 M₁.dim) (𝓡 M₂.dim) h a ξ = mfderiv (𝓡 M₁.dim) (𝓡 M₂.dim) h b ξ := by
  subst hab
  rfl

/-- For an isomorphism, differentiating the inverse gives a left inverse of the derivative. -/
theorem mfderiv_inv_hom (θ : M₁ ≅ M₂) (a : M₁) {b : M₂} (hab : θ.hom a = b)
    (ξ : TangentSpace (𝓡 M₁.dim) a) :
    mfderiv (𝓡 M₂.dim) (𝓡 M₁.dim) θ.inv b (mfderiv (𝓡 M₁.dim) (𝓡 M₂.dim) θ.hom a ξ) = ξ := by
  refine (mfderiv_hom_comp_apply θ.hom θ.inv a hab ξ).symm.trans ?_
  rw [θ.hom_inv_id]
  exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 M₁.dim) (x := a)) ξ

/-- Decoding a product and encoding it again acts as the identity on tangent vectors. -/
theorem mfderiv_prodDiffeo_symm (F G : SmallSmoothManifoldCat) (q : prodObj F G)
    (ξ : TangentSpace (𝓡 (prodObj F G).dim) q) :
    mfderiv ((𝓡 F.dim).prod (𝓡 G.dim)) (𝓡 (prodObj F G).dim) (prodDiffeo F G).symm
      (prodDiffeo F G q) (mfderiv (𝓡 (prodObj F G).dim) ((𝓡 F.dim).prod (𝓡 G.dim))
        (prodDiffeo F G) q ξ) = ξ := by
  have cancel : ⇑(prodDiffeo F G).symm ∘ ⇑(prodDiffeo F G) = id :=
    funext (prodDiffeo F G).symm_apply_apply
  have encode := (prodDiffeo F G).symm.contMDiff
  have decode := (prodDiffeo F G).contMDiff
  refine (mfderiv_comp_apply q (encode.mdifferentiableAt smoothness_ne_zero)
    (decode.mdifferentiableAt smoothness_ne_zero) ξ).symm.trans ?_
  rw [cancel, mfderiv_id]
  rfl

/-- The inclusion of the first factor into an encoded product, with the second coordinate held
fixed. -/
def slice (F G : SmallSmoothManifoldCat) (g₀ : G) : F ⟶ prodObj F G :=
  (⟨fun s => (prodDiffeo F G).symm (s, g₀), (prodDiffeo F G).symm.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)⟩ :
      C^∞⟮𝓡 F.dim, F; 𝓡 (prodObj F G).dim, prodObj F G⟯)

/-- If the second projection of an encoded product kills a tangent vector, then that vector comes
from the slice passing through its base point. -/
theorem exists_mfderiv_slice_eq (F G : SmallSmoothManifoldCat) (q : prodObj F G)
    (ξ : TangentSpace (𝓡 (prodObj F G).dim) q)
    (hξ : mfderiv (𝓡 (prodObj F G).dim) (𝓡 G.dim) (Prod.snd ∘ prodDiffeo F G) q ξ = 0) :
    ∃ η : TangentSpace (𝓡 F.dim) (prodDiffeo F G q).1,
      mfderiv (𝓡 F.dim) (𝓡 (prodObj F G).dim) (slice F G (prodDiffeo F G q).2)
        (prodDiffeo F G q).1 η = ξ := by
  let δ := prodDiffeo F G
  -- The derivative of `s ↦ (s, b)`, where `b` is the second coordinate of `q`.
  have hincl := ((hasMFDerivAt_id (I := 𝓡 F.dim) (δ q).1).prodMk
    (hasMFDerivAt_const (I := 𝓡 F.dim) (I' := 𝓡 G.dim) (δ q).2 (δ q).1))
  let ζ := mfderiv (𝓡 (prodObj F G).dim) ((𝓡 F.dim).prod (𝓡 G.dim)) δ q ξ
  have hζ : ζ.2 = 0 := by
    have chain := mfderiv_comp_apply q (mdifferentiableAt_snd (I := 𝓡 F.dim) (I' := 𝓡 G.dim))
      (δ.contMDiff.mdifferentiableAt smoothness_ne_zero) ξ
    rw [mfderiv_snd] at chain
    exact chain.symm.trans hξ
  have along := mfderiv_comp_apply_of_eq (δ q).1
    (δ.symm.contMDiff.mdifferentiableAt smoothness_ne_zero (x := δ q)) hincl.mdifferentiableAt
    (Prod.mk.eta : ((δ q).1, (δ q).2) = δ q) ζ.1
  rw [hincl.mfderiv] at along
  refine ⟨ζ.1, along.trans ((congrArg _ ?_).trans (mfderiv_prodDiffeo_symm F G q ξ))⟩
  exact Prod.ext rfl hζ.symm

/-- Around each point, a submersion of manifolds becomes a product projection after passing to
open embeddings. -/
theorem submersion_data (m : ℕ) {E B : SmallSmoothManifoldCat} {f : E ⟶ B}
    (hf : StructuredManifoldSite.IsSubmersion (S := manSite) m f) (x : E) :
    ∃ (Z F W : SmallSmoothManifoldCat) (i : Z ⟶ E) (j : W ⟶ B) (ε : Z ≅ F ⨯ W) (z : Z),
      Manifold.IsSmoothOpenEmbedding i ∧ Manifold.IsSmoothOpenEmbedding j ∧
        i ≫ f = ε.hom ≫ prod.snd ≫ j ∧ i z = x := by
  obtain ⟨O, _, ⟨Z, r, i, ⟨hi, F, W, j, ε, -, -, hj, comm⟩, rfl⟩, -, z, rfl⟩ :=
    isLocallyOpen_of_mem hf x
  refine ⟨Z, F, W, i, j, ε, Subtype.val r z, ?_, ?_, comm, rfl⟩
  · exact hi.2
  · exact hj.2

/-- Let a submersion kill a tangent vector.  Then the vector lifts to the pullback, and the lift
can be chosen to be killed by the projection to the base.  The lift is found by mapping the slice
through the base point into the pullback. -/
theorem exists_mfderiv_eq (m : ℕ) {Q E T B : SmallSmoothManifoldCat} {u : Q ⟶ E}
    {w : Q ⟶ T} {f : E ⟶ B} {h : T ⟶ B} (sq : IsPullback u w f h)
    (hf : StructuredManifoldSite.IsSubmersion (S := manSite) m f) (x : Q) :
    ∀ ξ : TangentSpace (𝓡 E.dim) (u x), mfderiv (𝓡 E.dim) (𝓡 B.dim) f (u x) ξ = 0 →
      ∃ η : TangentSpace (𝓡 Q.dim) x, mfderiv (𝓡 Q.dim) (𝓡 T.dim) w x η = 0 ∧
        mfderiv (𝓡 Q.dim) (𝓡 E.dim) u x η = ξ := by
  obtain ⟨Z, F, W, i, j, ε, z, hi, hj, fac, hz⟩ := submersion_data m hf (u x)
  -- Replace the abstract product by the encoded one.
  let δ := prodDiffeo F W
  let enc : F ⨯ W ≅ prodObj F W :=
    (prodIsProd F W).conePointUniqueUpToIso (prodFanIsLimit F W)
  let Θ : Z ≅ prodObj F W := ε ≪≫ enc
  let pr : prodObj F W ⟶ W := (prodFan F W).snd
  have enc_pr : enc.hom ≫ pr = prod.snd :=
    (prodIsProd F W).conePointUniqueUpToIso_hom_comp (prodFanIsLimit F W)
      ⟨WalkingPair.right⟩
  have enc_pr_j : enc.hom ≫ pr ≫ j = prod.snd ≫ j :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) enc_pr)
  have hΘ : i ≫ f = Θ.hom ≫ pr ≫ j := by
    have step := congrArg (fun r : F ⨯ W ⟶ B => ε.hom ≫ r) enc_pr_j
    exact fac.trans (step.symm.trans (Category.assoc ε.hom enc.hom (pr ≫ j)).symm)
  -- The slice through the chosen point, as a map into the total space.
  let a₀ := (δ (Θ.hom z)).1
  let b₀ := (δ (Θ.hom z)).2
  let s : F ⟶ Z := slice F W b₀ ≫ Θ.inv
  let k : F ⟶ T := ContMDiffMap.const (w x)
  have slice_a₀ : slice F W b₀ a₀ = Θ.hom z := δ.symm_apply_apply _
  have s_a₀ : s a₀ = z := by
    change Θ.inv (slice F W b₀ a₀) = z
    rw [slice_a₀]
    exact DFunLike.congr_fun Θ.hom_inv_id z
  have s_pr : ∀ t, pr (Θ.hom (s t)) = b₀ := by
    intro t
    have undo : Θ.hom (Θ.inv (slice F W b₀ t)) = slice F W b₀ t :=
      DFunLike.congr_fun Θ.inv_hom_id _
    change (δ (Θ.hom (Θ.inv (slice F W b₀ t)))).2 = b₀
    rw [undo]
    exact (congrArg (fun r => r.2) (δ.apply_symm_apply (t, b₀)) :)
  -- The submersion is constant on the slice, so the slice maps to the pullback.
  have compat : (s ≫ i) ≫ f = k ≫ h := by
    refine ContMDiffMap.ext ?_
    intro t
    have at_slice : f (i (s t)) = j (pr (Θ.hom (s t))) := DFunLike.congr_fun hΘ (s t)
    have at_z : f (i z) = j b₀ := DFunLike.congr_fun hΘ z
    have at_x : f (u x) = h (w x) := DFunLike.congr_fun sq.w x
    change f (i (s t)) = h (w x)
    rw [at_slice, s_pr, ← at_z, hz, at_x]
  let l := sq.lift (s ≫ i) k compat
  have l_fst : l ≫ u = s ≫ i := sq.lift_fst _ _ compat
  have l_snd : l ≫ w = k := sq.lift_snd _ _ compat
  have l_a₀ : l a₀ = x := by
    have same : pt a₀ ≫ l = pt x := by
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, l_fst, pt_comp, pt_comp]
        exact congrArg pt ((congrArg i s_a₀).trans hz)
      · rw [Category.assoc, l_snd, pt_comp, pt_comp]
        rfl
    exact DFunLike.congr_fun same default
  have foot : u (l a₀) = i z := by rw [l_a₀, hz]
  rw [← l_a₀]
  intro ξ hker
  -- Move the vector to the encoded product, where it is tangent to the slice.
  let lin := (hi.2 z).mfderivToContinuousLinearEquiv smoothness_ne_zero
  let ξ₁ : TangentSpace (𝓡 Z.dim) z := lin.symm ξ
  have hξ₁ : mfderiv (𝓡 Z.dim) (𝓡 E.dim) i z ξ₁ = ξ := lin.apply_symm_apply ξ
  let ξ₂ := mfderiv (𝓡 Z.dim) (𝓡 (prodObj F W).dim) Θ.hom z ξ₁
  have vertical : mfderiv (𝓡 (prodObj F W).dim) (𝓡 W.dim) pr (Θ.hom z) ξ₂ = 0 := by
    apply
      ((hj.2 (pr (Θ.hom z))).mfderivToContinuousLinearEquiv smoothness_ne_zero).map_eq_zero_iff.1
    change mfderiv (𝓡 W.dim) (𝓡 B.dim) j (pr (Θ.hom z))
      (mfderiv (𝓡 (prodObj F W).dim) (𝓡 W.dim) pr (Θ.hom z) ξ₂) = 0
    rw [← mfderiv_hom_comp_apply pr j (Θ.hom z) rfl,
      ← mfderiv_hom_comp_apply Θ.hom (pr ≫ j) z rfl, ← hΘ,
      mfderiv_hom_comp_apply i f z rfl, hξ₁, ← mfderiv_congr_pt f foot ξ]
    exact hker
  obtain ⟨τ, hτ⟩ := exists_mfderiv_slice_eq F W (Θ.hom z) ξ₂ vertical
  refine ⟨mfderiv (𝓡 F.dim) (𝓡 Q.dim) l a₀ τ, ?_, ?_⟩
  · rw [← mfderiv_hom_comp_apply l w a₀ rfl, l_snd]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓡 F.dim) (I' := 𝓡 T.dim) (c := w x)) τ
  · rw [← mfderiv_hom_comp_apply l u a₀ rfl, l_fst, mfderiv_hom_comp_apply s i a₀ s_a₀,
      mfderiv_hom_comp_apply (slice F W b₀) Θ.inv a₀ slice_a₀, hτ]
    exact (congrArg _ (mfderiv_inv_hom Θ z rfl ξ₁)).trans hξ₁

end Submersion

/-- For the site of manifolds, open embeddings are exactly the smooth open embeddings. -/
theorem manSite_isOpenEmbedding_iff {M X₂ : SmallSmoothManifoldCat} (h : M ⟶ X₂) :
    StructuredManifoldSite.IsOpenEmbedding (S := manSite) h ↔
      Manifold.IsSmoothOpenEmbedding h := by
  refine ⟨fun emb => emb.2, fun emb => ?_⟩
  exact ⟨((ofMan_isLocalDiffeomorph_iff h).mpr emb.2).1, emb⟩

section Covers

variable {S : StructuredManifoldSite} {X : S.C}

/-- Given an open embedding of a manifold into the reduction of an object, some open embedding
into the object itself has the same image. -/
theorem exists_isOpenEmbedding_lift {P : SmallSmoothManifoldCat} (i : P ⟶ S.reduction.obj X)
    (hi : Manifold.IsSmoothOpenEmbedding i) :
    ∃ (Y : S.C) (e : Y ⟶ X), StructuredManifoldSite.IsOpenEmbedding e ∧
      Set.range (S.reduction.map e) = Set.range i := by
  obtain ⟨Y, e, he⟩ := S.exists_isFiberedPullback X P i hi
  have := he
  obtain rfl := IsHomLift.domain_eq S.reduction i e
  have i_eq : i = S.reduction.map e := by
    simpa using (IsHomLift.fac' S.reduction i e).symm
  subst i_eq
  exact ⟨Y, e, ⟨he, hi⟩, rfl⟩

/-- Each point of an object is hit by some member of any given covering sieve. -/
theorem exists_mem_range_of_mem {J : Sieve X} (hJ : J ∈ S.topology X)
    (a : S.reduction.obj X) :
    ∃ (Y : S.C) (h : Y ⟶ X), J h ∧ a ∈ Set.range (S.reduction.map h) := by
  have covers := (S.mem_topology_iff X J).1 hJ
  obtain ⟨O, _, ⟨Y, h, r, hh, rfl⟩, -, t, rfl⟩ := isLocallyOpen_of_mem covers a
  exact ⟨Y, h, hh, r t, rfl⟩

/-- A family of open embeddings that is jointly surjective on points generates a covering
sieve. -/
theorem generate_mem_topology (P : Presieve X)
    (emb : ∀ ⦃Z⦄ (h : Z ⟶ X), P h → StructuredManifoldSite.IsOpenEmbedding h)
    (surj : ∀ a : S.reduction.obj X, ∃ (Z : S.C) (h : Z ⟶ X), P h ∧
      a ∈ Set.range (S.reduction.map h)) :
    Sieve.generate P ∈ S.topology X := by
  refine (S.mem_topology_iff X (Sieve.generate P)).2 ?_
  rw [← Sieve.generate_map_eq_functorPushforward]
  refine Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩
  · rintro O h ⟨hh⟩
    exact (emb _ hh).2
  · intro a
    obtain ⟨Z, h, hh, ha⟩ := surj a
    exact ⟨_, _, Presieve.map.of hh, ha⟩

/-- For a family of open embeddings, generating a covering sieve is the same as having images that
together exhaust the points of the target. -/
theorem generate_mem_topology_iff (P : Presieve X)
    (emb : ∀ ⦃Z⦄ (h : Z ⟶ X), P h → StructuredManifoldSite.IsOpenEmbedding h) :
    Sieve.generate P ∈ S.topology X ↔
      ∀ a : S.reduction.obj X, ∃ (Z : S.C) (h : Z ⟶ X), P h ∧
        a ∈ Set.range (S.reduction.map h) := by
  constructor
  · intro hcover a
    obtain ⟨W, h, hh, w, hw⟩ := exists_mem_range_of_mem hcover a
    obtain ⟨Z, s, j, hj, hsj⟩ := hh
    subst hsj
    subst hw
    refine ⟨Z, j, hj, S.reduction.map s w, ?_⟩
    rw [S.reduction.map_comp]
    rfl
  · exact generate_mem_topology P emb

end Covers

section Tangent

/-- The reduction of a submersion is a submersion of manifolds: since reduction preserves finite
products, it carries each local product decomposition to another one. -/
theorem isSubmersion_reduction_map {S : StructuredManifoldSite} {m : ℕ} {X₁ X₂ : S.C}
    {q : X₁ ⟶ X₂} (hq : IsSubmersion m q) :
    StructuredManifoldSite.IsSubmersion (S := manSite) m (S.reduction.map q) := by
  refine generate_mem_topology _ ?_ ?_
  · intro _ _ h
    exact h.1
  · intro n
    obtain ⟨W, _, ⟨N', s, j, ⟨hj, F, B, k, ε, hF, hB, hk, hsquare⟩, rfl⟩, w, rfl⟩ :=
      exists_mem_range_of_mem hq n
    -- the reduced decomposition of the source of `j`
    let θ : S.reduction.obj N' ≅ (F ⨯ S.reduction.obj B : SmallSmoothManifoldCat) :=
      S.reduction.mapIso ε ≪≫ asIso (prodComparison S.reduction _ _) ≪≫
        prod.mapIso (eqToIso (Functor.congr_obj S.embedding_comp_reduction F)) (Iso.refl _)
    have hθ : S.reduction.map j ≫ S.reduction.map q =
        θ.hom ≫ prod.snd ≫ S.reduction.map k := by
      rw [← Functor.map_comp, hsquare]
      simp [θ, prodComparison_snd_assoc]
    refine ⟨_, S.reduction.map j, ⟨(manSite_isOpenEmbedding_iff _).mpr hj.2, F, _,
      S.reduction.map k, θ, hF, hB, (manSite_isOpenEmbedding_iff _).mpr hk.2, ?_⟩,
      S.reduction.map s w, ?_⟩
    · exact hθ
    · rw [S.reduction.map_comp]
      rfl

end Tangent

end StructuredManifoldSite.Sanity

end
