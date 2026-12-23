import Canon.Geometry.Manifold.Bordism.Halation.Composite
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

namespace TransversalitySanity

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory

variable {X Y : SSet.{0}}

/-- A homotopy `H : X ⊗ Δ[1] ⟶ Y` from `f` to `g` (Mathlib's `SSet.Homotopy`) gives an
edge from `f` to `g` of the simplicial hom-object of `SSet`. -/
noncomputable def edgeOfHomotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Edge (homEquiv' X Y f) (homEquiv' X Y g) :=
  Edge.mk
    (show (sHom X Y) _⦋1⦌ from
      { app := fun c a => ↾fun (x : X.obj c) => H.h.app c
          (show X.obj c × Δ[1].obj c from (x, stdSimplex.objEquiv.symm a.unop))
        naturality := fun {c d} φ a => by
          ext x
          exact H.h.naturality_apply φ
            (show X.obj c × Δ[1].obj c from (x, stdSimplex.objEquiv.symm a.unop)) })
    (by
      apply Functor.functorHom_ext
      intro c a
      ext x
      refine Eq.trans ?_ (congrArg (fun h => h.app c x) H.h₀)
      refine congrArg (H.h.app c) (Prod.ext rfl ?_)
      obtain ⟨m⟩ := c
      induction m using SimplexCategory.rec with | _ m => ?_
      ext i
      change ((SimplexCategory.δ (n := 0) 1).toOrderHom
        ((a.unop : ⦋m⦌ ⟶ ⦋0⦌).toOrderHom i) : ℕ) = ((0 : Fin 2) : ℕ)
      generalize (a.unop : ⦋m⦌ ⟶ ⦋0⦌).toOrderHom i = j
      fin_cases j
      rfl)
    (by
      apply Functor.functorHom_ext
      intro c a
      ext x
      refine Eq.trans ?_ (congrArg (fun h => h.app c x) H.h₁)
      refine congrArg (H.h.app c) (Prod.ext rfl ?_)
      obtain ⟨m⟩ := c
      induction m using SimplexCategory.rec with | _ m => ?_
      ext i
      change ((SimplexCategory.δ (n := 0) 0).toOrderHom
        ((a.unop : ⦋m⦌ ⟶ ⦋0⦌).toOrderHom i) : ℕ) = ((1 : Fin 2) : ℕ)
      generalize (a.unop : ⦋m⦌ ⟶ ⦋0⦌).toOrderHom i = j
      fin_cases j
      rfl)

/-- An edge from `f` to `g` of the simplicial hom-object, evaluated at a vertex `v` of `X`,
is an edge of `Y` from `f v` to `g v`. -/
noncomputable def edgeEvalVertex {f g : X ⟶ Y} (e : Edge (homEquiv' X Y f) (homEquiv' X Y g))
    (v : X _⦋0⦌) : Edge (f.app _ v) (g.app _ v) :=
  Edge.mk (e.edge.app (op ⦋1⦌) (𝟙 _) (X.σ 0 v))
    (by
      have h1 := congrArg (fun h => (h.app (op ⦋0⦌) (𝟙 _)) v) e.src_eq
      have h2 := ConcreteCategory.congr_hom (e.edge.naturality (SimplexCategory.δ 1).op (𝟙 _))
        (X.σ 0 v)
      simp only [comp_apply] at h2
      have h3 : X.map (SimplexCategory.δ 1).op (X.σ 0 v) = v :=
        SSet.δ_comp_σ_succ_apply (0 : Fin 1) v
      rw [h3] at h2
      exact h2.symm.trans h1)
    (by
      have h1 := congrArg (fun h => (h.app (op ⦋0⦌) (𝟙 _)) v) e.tgt_eq
      have h2 := ConcreteCategory.congr_hom (e.edge.naturality (SimplexCategory.δ 0).op (𝟙 _))
        (X.σ 0 v)
      simp only [comp_apply] at h2
      have h3 : X.map (SimplexCategory.δ 0).op (X.σ 0 v) = v :=
        SSet.δ_comp_σ_self_apply (0 : Fin 1) v
      rw [h3] at h2
      exact h2.symm.trans h1)

/-- The two faces of a `1`-simplex of `∂Δ[1]` agree (its `1`-simplices are degenerate). -/
theorem boundary_one_δ_eq (s : (∂Δ[1] : SSet.{0}) _⦋1⦌) :
    (∂Δ[1] : SSet.{0}).δ 1 s = (∂Δ[1] : SSet.{0}).δ 0 s := by
  obtain ⟨s, hs⟩ := s
  apply Subtype.ext
  ext k
  fin_cases k
  change ((s 0 : Fin 2) : ℕ) = s 1
  by_contra h
  apply hs
  have hmono : ((s 0 : Fin 2) : ℕ) ≤ s 1 := stdSimplex.monotone_apply s (Fin.zero_le 1)
  intro t
  fin_cases t
  · refine ⟨0, Fin.ext ?_⟩
    change ((s 0 : Fin 2) : ℕ) = 0
    omega
  · refine ⟨1, Fin.ext ?_⟩
    change ((s 1 : Fin 2) : ℕ) = 1
    omega

/-- An edge of `∂Δ[1]` joins a vertex to itself. -/
theorem eq_of_edge_boundaryOne {a b : (∂Δ[1] : SSet.{0}) _⦋0⦌} (e : Edge a b) : a = b :=
  e.src_eq.symm.trans ((boundary_one_δ_eq e.edge).trans e.tgt_eq)

/-- The vertex `k` of `∂Δ[1]`. -/
def boundaryOneVertex (k : Fin 2) : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm k, fun h => by
    obtain ⟨a, ha⟩ := h (k + 1)
    change k = k + 1 at ha
    fin_cases k <;> simp at ha⟩

/-- Evaluation `holim G ⟶ G i` at the vertex `𝟙 i` of `N(J/i)`. -/
noncomputable def holimEval {J : Type} [SmallCategory J] (i : J) (G : J ⥤ SSet.{0}) :
    holim G ⟶ G.obj i where
  app m := ↾fun η => (η.1 i).app m
    (((Functor.const _).obj (Over.mk (𝟙 i)), stdSimplex.objEquiv.symm (𝟙 m.unop)) :
      (nerve (Over i)).obj m × (stdSimplex.obj m.unop).obj m)
  naturality m m' θ := by
    ext η
    change (η.1 i).app m' _ = (G.obj i).map θ ((η.1 i).app m _)
    refine Eq.trans ?_ ((η.1 i).naturality_apply θ _)
    refine congrArg ((η.1 i).app m') (Prod.ext rfl ?_)
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ θ.unop) = stdSimplex.objEquiv.symm (θ.unop ≫ 𝟙 _)
    rw [Category.id_comp, Category.comp_id]

variable {J : Type} [Preorder J] [OrderBot J]

/-- The contraction of a simplex `p` of `N(J/j)` along `s : [n] → [1]` towards the
object `⊥ ≤ j`, for a preorder `J` with a least element. -/
def contractSimplex {j : J} {n : ℕ} (p : Fin (n + 1) ⥤ Over j) (s : Fin (n + 1) →o Fin 2) :
    Fin (n + 1) ⥤ Over j where
  obj l := if s l = 0 then Over.mk (homOfLE (bot_le : ⊥ ≤ j)) else p.obj l
  map {l l'} φ := Over.homMk (homOfLE (by
    have hs := s.monotone φ.le
    by_cases h : s l = 0
    · simp only [h, if_true]; exact bot_le
    · have h' : s l' ≠ 0 := fun h' => h (le_antisymm (h' ▸ hs) (Fin.zero_le _))
      simp only [h, h', if_false]
      exact (p.map φ).left.le))
  map_id _ := Over.OverMorphism.ext (Subsingleton.elim _ _)
  map_comp _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The contraction `N(J/j) ⊗ Δ[1] ⟶ N(J/j)` from the object `⊥ ≤ j` to the identity. -/
def overContraction (j : J) : nerve (Over j) ⊗ Δ[1] ⟶ nerve (Over j) where
  app m := ↾fun x => contractSimplex x.1 (stdSimplex.objEquiv x.2).toOrderHom
  naturality m m' θ := by
    ext x
    exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _))

theorem overContraction_naturality {i j : J} (f : i ⟶ j) :
    nerveMap (Over.map f) ▷ Δ[1] ≫ overContraction j =
      overContraction i ≫ nerveMap (Over.map f) := by
  ext m x
  refine CategoryTheory.Functor.ext (fun l => ?_)
    (fun _ _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _))
  obtain ⟨p, s⟩ := x
  change (if (stdSimplex.objEquiv s).toOrderHom l = 0 then Over.mk (homOfLE bot_le)
      else (Over.map f).obj (p.obj l)) = (Over.map f).obj
    (if (stdSimplex.objEquiv s).toOrderHom l = 0 then Over.mk (homOfLE bot_le) else p.obj l)
  split_ifs <;> rfl

theorem holim_compat (G : J ⥤ SSet.{0}) {m : SimplexCategoryᵒᵖ} (η : (holim G).obj m)
    (σ : stdSimplex.obj m.unop ⟶ Δ[1]) {a b : J} (f : a ⟶ b) :
    nerveMap (Over.map f) ▷ stdSimplex.obj m.unop ≫
        (lift (lift (fst _ _) (snd _ _ ≫ σ) ≫ overContraction b) (snd _ _) ≫ η.1 b) =
      (lift (lift (fst _ _) (snd _ _ ≫ σ) ≫ overContraction a) (snd _ _) ≫ η.1 a) ≫ G.map f := by
  simp only [comp_lift_assoc, whiskerRight_snd_assoc, whiskerRight_snd, whiskerRight_fst]
  rw [← lift_whiskerRight (fst _ _) (snd _ _ ≫ σ) (nerveMap (Over.map f)), Category.assoc,
    overContraction_naturality, ← Category.assoc, ← lift_whiskerRight_assoc, η.2 f,
    Category.assoc]

/-- The map `G ⊥ ⟶ holim G` of the cone `G ⊥ ⟶ G j`. -/
noncomputable def holimBotLift (G : J ⥤ SSet.{0}) : G.obj ⊥ ⟶ holim G :=
  holimLift (fun j => G.map (homOfLE bot_le)) (fun _ _ _ => by rw [← G.map_comp]; rfl)

/-- A homotopy from `holimEval ⊥ G ≫ holimBotLift G` to the identity of `holim G`. -/
noncomputable def holimContraction (G : J ⥤ SSet.{0}) :
    SSet.Homotopy (holimEval ⊥ G ≫ holimBotLift G) (𝟙 (holim G)) where
  h :=
    { app m := ↾fun x => ⟨fun j => lift (lift (fst _ _) (snd _ _ ≫ yonedaEquiv.symm x.2) ≫
          overContraction j) (snd _ _) ≫ x.1.1 j, fun _ _ f => holim_compat G x.1 _ f⟩
      naturality m m' θ := by
        ext x
        apply Subtype.ext
        funext j
        ext k ⟨p, t⟩
        rfl }
  h₀ := by
    ext m η
    apply Subtype.ext
    funext j
    ext k ⟨p, t⟩
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (η.2 (homOfLE (bot_le : ⊥ ≤ j))) k)
      (((Functor.const _).obj (Over.mk (𝟙 ⊥)), t) :
        (nerve (Over (⊥ : J))).obj k × (stdSimplex.obj m.unop).obj k)
    have h2 := (η.1 ⊥).naturality_apply (stdSimplex.objEquiv t).op
      (((Functor.const _).obj (Over.mk (𝟙 ⊥)), stdSimplex.objEquiv.symm (𝟙 m.unop)) :
        (nerve (Over (⊥ : J))).obj m × (stdSimplex.obj m.unop).obj m)
    have h3 : (nerve (Over (⊥ : J)) ⊗ stdSimplex.obj m.unop).map (stdSimplex.objEquiv t).op
        (((Functor.const _).obj (Over.mk (𝟙 ⊥)), stdSimplex.objEquiv.symm (𝟙 m.unop)) :
          (nerve (Over (⊥ : J))).obj m × (stdSimplex.obj m.unop).obj m) =
        (((Functor.const _).obj (Over.mk (𝟙 ⊥)), t) :
          (nerve (Over (⊥ : J))).obj k × (stdSimplex.obj m.unop).obj k) := by
      refine Prod.ext rfl ?_
      change stdSimplex.objEquiv.symm (stdSimplex.objEquiv t ≫ 𝟙 _) = t
      rw [Category.comp_id, Equiv.symm_apply_apply]
    rw [h3] at h2
    exact h1.trans (congrArg (fun y => (G.map (homOfLE (bot_le : ⊥ ≤ j))).app k y) h2)
  h₁ := by
    ext m η
    apply Subtype.ext
    funext j
    ext k ⟨p, t⟩
    refine congrArg (fun q : (nerve (Over j)).obj k => (η.1 j).app k
      ((q, t) : (nerve (Over j)).obj k × (stdSimplex.obj m.unop).obj k)) ?_
    exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _))
  rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact (hx : False).elim

end TransversalitySanity

section

open CategoryTheory Opposite Simplicial TransversalitySanity SSet

/-- The homotopy half of `SSet.IsHomotopyEquiv`: the map `∂Δ[1] ⟶ Δ[0]` has a map back, but it is
not a homotopy equivalence. A homotopy from `g ∘ f` to the identity would join both vertices of
`∂Δ[1]` to `g(pt)` by edges, and `∂Δ[1]` has no edge between distinct vertices.
Catalogue: qt-con-transversality-sheaves. -/
theorem SSet.not_isHomotopyEquiv_boundary_one :
    Nonempty (Δ[0] ⟶ (∂Δ[1] : SSet.{0})) ∧
      ¬ SSet.IsHomotopyEquiv
        (SSet.const (X := (∂Δ[1] : SSet.{0})) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
  refine ⟨⟨SSet.const (boundaryOneVertex 0)⟩, ?_⟩
  rintro ⟨e, he⟩
  have h : ∀ k, boundaryOneVertex k = e.inv.app _ (e.hom.app _ (boundaryOneVertex k)) :=
    fun k => (eq_of_edge_boundaryOne (edgeEvalVertex e.homInvHomotopy (boundaryOneVertex k))).symm
  have h01 : boundaryOneVertex 0 = boundaryOneVertex 1 := by
    rw [h 0, h 1, he]
    rfl
  have := congrArg (fun x => ((x.1 : Δ[1] _⦋0⦌) 0 : ℕ)) h01
  exact absurd this (by decide)

/-- `SSet.holim` on a nonempty diagram: over a preorder `J` with a least element `⊥`, evaluation
`holim G ⟶ G ⊥` at the vertex `𝟙 ⊥` of `N(J/⊥)` is a homotopy equivalence for every diagram `G`,
with homotopy inverse the map of the cone `G ⊥ ⟶ G j`. No Kan condition is needed: the homotopy
contracts each `N(J/j)` onto the object `⊥ ≤ j`. This checks the variance of the Bousfield–Kan
weight `N(J/j)`. A least element is needed: for `J = {0 < 1}`, `holim G ≃ G 0`, and evaluation
at the greatest element `1` is `G 0 → G 1` up to homotopy, which is not an equivalence in general.
Catalogue: qt-con-transversality-sheaves. -/
theorem SSet.isHomotopyEquiv_holimEval_bot {J : Type} [Preorder J] [OrderBot J]
    (G : J ⥤ SSet.{0}) : SSet.IsHomotopyEquiv (holimEval ⊥ G) := by
  have h : holimBotLift G ≫ holimEval ⊥ G = 𝟙 _ := by
    ext m x
    change (G.map (homOfLE le_rfl)).app m ((G.obj ⊥).map (𝟙 m.unop).op x) = x
    rw [op_id, CategoryTheory.Functor.map_id, show (homOfLE le_rfl : (⊥ : J) ⟶ ⊥) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  exact ⟨{ hom := holimEval ⊥ G
           inv := holimBotLift G
           homInvHomotopy := edgeOfHomotopy (holimContraction G)
           invHomHomotopy := by rw [h]; exact SSet.Edge.id _ }, rfl⟩

end

open Set CategoryTheory Opposite Module Simplicial Manifold SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace CodimOneHaloedManifold

variable {n : ℕ}

/-- The halation `Y ⊆ Ŷ` of a haloed `(d - 1)`-manifold has codimension one.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem codim_eq_one (Y : CodimOneHaloedManifold n) : Y.halo.emb.codim = 1 := by
  have h₁ := Y.halo.dim_eq
  have h₂ := Y.finrank_eq
  simp only [InteriorEmbedding.codim]
  omega

end CodimOneHaloedManifold

namespace ComplementaryLemmas.CodimOneHaloedManifold

/-- The objects are closed manifolds: a haloed `0`-manifold is a finite set of points. An infinite
discrete set, which is boundaryless and has a cooriented halation in the line, is none.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem finite_of_dim_zero (Y : CodimOneHaloedManifold 0) : Finite Y.X.M := by
  have := Y.compactSpace
  have hE : Subsingleton Y.X.E := Module.finrank_zero_iff.1 Y.finrank_eq
  have : Subsingleton Y.X.H := Y.X.I.injective.subsingleton
  have : DiscreteTopology Y.X.M := ChartedSpace.discreteTopology Y.X.H Y.X.M
  exact finite_of_compact_of_discrete

end ComplementaryLemmas.CodimOneHaloedManifold

namespace CodimOneHaloedBordism

variable {n : ℕ} {Y₀ Y₁ : CodimOneHaloedManifold n}

/-- A haloed bordism from the empty manifold to the empty manifold has empty boundary.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem boundary_eq_empty (b : CodimOneHaloedBordism Y₀ Y₁) [IsEmpty Y₀.X.M] [IsEmpty Y₁.X.M] :
    b.W.I.boundary b.W.M = ∅ := by
  rw [← b.range_union, range_eq_empty, range_eq_empty, union_empty]

/-- At every point `y` of the incoming end, there is a nonzero normal vector of `Y₀ ⊆ Ŷ₀` whose
image in `Ŵ` is the velocity of a smooth curve through `y` that lies in `W` at small positive
times: the incoming coorientation points inward.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem exists_inward_curve (b : CodimOneHaloedBordism Y₀ Y₁) (y : Y₀.X.M) :
    ∃ v : TangentSpace Y₀.halo.Y.I (Y₀.halo.emb.toFun y),
      (Submodule.Quotient.mk v : Y₀.halo.emb.normalSpace y) ≠ 0 ∧
      ∃ γ : ℝ → b.hatW.M, γ 0 = b.halo.toFun (b.inclIn y) ∧ ContMDiff 𝓘(ℝ, ℝ) b.hatW.I ∞ γ ∧
        mfderiv 𝓘(ℝ, ℝ) b.hatW.I γ 0 (1 : ℝ) = mfderiv Y₀.halo.Y.I b.hatW.I
          b.germIn.toEmb.toFun ⟨Y₀.halo.emb.toFun y, b.germIn.nbhd.2.1 ⟨y, rfl⟩⟩ v ∧
        ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ t ∈ range b.halo.toFun := by
  obtain ⟨e, -, he⟩ := b.germIn_normal y
  obtain ⟨v, hv, γ, h0, hγ, hd, ε, hε, hmem⟩ :=
    he ⟨0, by rw [Y₀.codim_eq_one]; exact Nat.one_pos⟩
  refine ⟨v, fun h => e.ne_zero _ (hv.trans h), γ, h0, hγ, hd, ε, hε, fun t ht => ?_⟩
  simpa only [one_mul] using hmem t ht

/-- At every point `y` of the outgoing end, there is a nonzero normal vector of `Y₁ ⊆ Ŷ₁` whose
image in `Ŵ` is the velocity of a smooth curve through `y` that lies in `W` at small negative
times: the outgoing coorientation points outward.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem exists_outward_curve (b : CodimOneHaloedBordism Y₀ Y₁) (y : Y₁.X.M) :
    ∃ v : TangentSpace Y₁.halo.Y.I (Y₁.halo.emb.toFun y),
      (Submodule.Quotient.mk v : Y₁.halo.emb.normalSpace y) ≠ 0 ∧
      ∃ γ : ℝ → b.hatW.M, γ 0 = b.halo.toFun (b.inclOut y) ∧ ContMDiff 𝓘(ℝ, ℝ) b.hatW.I ∞ γ ∧
        mfderiv 𝓘(ℝ, ℝ) b.hatW.I γ 0 (1 : ℝ) = mfderiv Y₁.halo.Y.I b.hatW.I
          b.germOut.toEmb.toFun ⟨Y₁.halo.emb.toFun y, b.germOut.nbhd.2.1 ⟨y, rfl⟩⟩ v ∧
        ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, γ (-t) ∈ range b.halo.toFun := by
  obtain ⟨e, -, he⟩ := b.germOut_normal y
  obtain ⟨v, hv, γ, h0, hγ, hd, ε, hε, hmem⟩ :=
    he ⟨0, by rw [Y₁.codim_eq_one]; exact Nat.one_pos⟩
  refine ⟨v, fun h => e.ne_zero _ (hv.trans h), γ, h0, hγ, hd, ε, hε, fun t ht => ?_⟩
  simpa only [neg_one_mul] using hmem t ht

end CodimOneHaloedBordism

namespace TransversalitySheaf

variable {S : TransversalitySite}

/-- If the empty sieve is a closed cover of `X` (as for the empty stratified space), then every
transversality sheaf has a vertex over `X`. The homotopy limit over the empty diagram is a point,
and descent makes `F X` homotopy equivalent to it.
Catalogue: qt-con-transversality-sheaves. -/
theorem nonempty_of_bot_mem (F : TransversalitySheaf S) {X : S.Bun}
    (hX : (⊥ : Sieve X) ∈ S.closedCovers X) : Nonempty ((F.toPresheaf.obj (op X)) _⦋0⦌) := by
  obtain ⟨e, -⟩ := F.descent ⊥ hX
  have hempty : ∀ j : ((⊥ : Sieve X).arrows.category)ᵒᵖ, False := fun j =>
    (Sieve.bot_apply j.unop.obj.hom).mp j.unop.property
  exact ⟨e.inv.app (op ⦋0⦌) ⟨fun j => (hempty j).elim, fun i _ _ => (hempty i).elim⟩⟩

/-- A transversality sheaf inverts the univalence maps: if `f : X ⟶ Y` is one and `F X` has a
vertex, then so does `F Y`.
Catalogue: qt-con-transversality-sheaves. -/
theorem nonempty_of_univalence (F : TransversalitySheaf S) {X Y : S.Bun} (f : X ⟶ Y)
    (hf : S.univalence f) (hX : Nonempty ((F.toPresheaf.obj (op X)) _⦋0⦌)) :
    Nonempty ((F.toPresheaf.obj (op Y)) _⦋0⦌) := by
  obtain ⟨e, -⟩ := F.univalent f hf
  obtain ⟨x⟩ := hX
  exact ⟨e.inv.app (op ⦋0⦌) x⟩

end TransversalitySheaf

/-- The degenerate transversality site: the empty category, with the trivial topology and no
univalence maps. It is not Ayala–Rozenblyum's `Bun`, which Mathlib cannot build.
Catalogue: qt-con-transversality-sheaves. -/
def TransversalitySite.empty : TransversalitySite where
  Bun := Discrete PEmpty
  closedCovers := ⊥
  univalence := ⊥

/-- The unique transversality sheaf on the empty site: the empty presheaf, all of whose
conditions are vacuous.
Catalogue: qt-con-transversality-sheaves. -/
def TransversalitySheaf.ofEmpty : TransversalitySheaf TransversalitySite.empty where
  toPresheaf :=
    { obj := fun X => X.unop.as.elim
      map := fun {X} => X.unop.as.elim
      map_id := fun X => X.unop.as.elim
      map_comp := fun {X} => X.unop.as.elim }
  kanComplex X := X.unop.as.elim
  descent X := X.as.elim
  univalent X := X.as.elim

namespace CodimOneHaloedSanity

open TopologicalSpace

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A translation of a vector space is a chart of its maximal atlas.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem translate_mem_maximalAtlas (c : E') :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have : ContDiff ℝ ∞ (fun y : E' => y + c) := by fun_prop
    simpa only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_source, contMDiffOn_iff_contDiffOn,
      contDiffOn_univ] using this
  · have : ContDiff ℝ ∞ (fun y : E' => y + -c) := by fun_prop
    simpa only [Homeomorph.addRight, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.homeomorph_mk_coe_symm, Equiv.addRight_symm, Equiv.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_target, contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      using this

/-- A constant vector along a continuous map into a vector space is a continuous section.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem continuous_constVector {X : Type} [TopologicalSpace X] {f : X → E'} (hf : Continuous f)
    (v : E') : Continuous (fun x => (⟨f x, v⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
    (hf.prodMk continuous_const)

variable {X : SmoothManifoldCat}

/-- The constant frame `w` is a basis of every normal space of `e`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def IsNormalFrame {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ} (w : Fin k → Y.E) :
    Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x))

/-- The constant frame `w` read in the normal spaces of `e`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def frameBasis {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → Y.E) (hw : IsNormalFrame e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The vectors of `frameBasis` are the classes of the frame.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem frameBasis_apply {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ}
    (hk : e.codim = k) (w : Fin k → Y.E) (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w (finCongr hk i)) := by
  simp only [frameBasis, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- A frame complementary to the image of `de` is a normal frame.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isNormalFrame_of {Y : SmoothManifoldCat} (e : InteriorEmbedding X Y) {k : ℕ}
    (w : Fin k → Y.E)
    (hli : ∀ x (c : Fin k → ℝ) (u : TangentSpace X.I x),
      @id Y.E (mfderiv X.I Y.I e.toFun x u) = ∑ i, c i • w i → c = 0)
    (hsp : ∀ x (v : Y.E), ∃ (c : Fin k → ℝ) (u : TangentSpace X.I x),
      v = @id Y.E (mfderiv X.I Y.I e.toFun x u) + ∑ i, c i • w i) :
    IsNormalFrame e w := by
  intro x
  let w' : Fin k → TangentSpace Y.I (e.toFun x) := w
  let p := LinearMap.range (mfderiv X.I Y.I e.toFun x).toLinearMap
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : p.mkQ (∑ i, g i • w' i) = 0 := by
      rw [map_sum]
      simpa only [map_smul, Submodule.mkQ_apply] using hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    exact congrFun (hli x g u hu)
  · rintro q -
    induction q using Submodule.Quotient.induction_on with | _ v => ?_
    obtain ⟨c, u, hv⟩ := hsp x v
    have hq : (Submodule.Quotient.mk v : e.normalSpace x) = p.mkQ (∑ i, c i • w' i) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨u, ?_⟩
      rw [hv]
      exact (add_sub_cancel_right (G := Y.E) _ _).symm
    rw [hq, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- The circle `S¹ ⊆ ℂ` as a smooth manifold.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev circleCat : SmoothManifoldCat where
  E := E₁
  H := E₁
  I := 𝓡 1
  M := Circle

/-- The cylinder `S¹ × ℝ`, the total space of the trivial line bundle over `S¹`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev cylCat : SmoothManifoldCat where
  E := E₁ × ℝ
  H := ModelProd E₁ ℝ
  I := (𝓡 1).prod 𝓘(ℝ, ℝ)
  M := Circle × ℝ

/-- The compact cylinder `S¹ × [0, 1]`, a manifold with boundary.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
abbrev annulusCat : SmoothManifoldCat where
  E := E₁ × E₁
  H := ModelProd E₁ (EuclideanHalfSpace 1)
  I := (𝓡 1).prod (𝓡∂ 1)
  M := Circle × Icc (0 : ℝ) 1

/-- The section `z ↦ (z, c)` of `S¹ × ℝ` is a smooth embedding.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isSmoothEmbedding_prodMk_const (c : ℝ) :
    IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun z : Circle => (z, c)) := by
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, isEmbedding_prodMkLeft c⟩
  apply IsImmersionAtOfComplement.mk_of_continuousAt (f := fun z : Circle => (z, c))
    (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (by fun_prop) (ContinuousLinearEquiv.refl ℝ (E₁ × ℝ)) (chartAt E₁ x)
    ((chartAt E₁ x).prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph)
    (mem_chart_source E₁ x) ⟨mem_chart_source E₁ x, mem_univ _⟩
    (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas x)
      (translate_mem_maximalAtlas (-c)))
  intro y hy
  rw [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
    modelWithCornersSelf_coe, range_id, inter_univ] at hy
  rw [OpenPartialHomeomorph.extend_prod]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm, PartialEquiv.prod_coe]
  simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq, (chartAt E₁ x).right_inv hy,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight, add_neg_cancel,
    ContinuousLinearEquiv.refl_apply]

/-- The shift `(z, t) ↦ (z, t + c)` of `S¹ × ℝ`, on an open subset, is a smooth embedding.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem isSmoothEmbedding_opens_shift (U : Opens (Circle × ℝ)) (c : ℝ) :
    IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : U => ((p : Circle × ℝ).1, (p : Circle × ℝ).2 + c)) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt
      (f := fun p : U => ((p : Circle × ℝ).1, (p : Circle × ℝ).2 + c))
      (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (by fun_prop) (ContinuousLinearEquiv.prodUnique ℝ (E₁ × ℝ) PUnit)
      (chartAt (ModelProd E₁ ℝ) x)
      ((chartAt E₁ (x : Circle × ℝ).1).prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph)
      (mem_chart_source _ x) ⟨mem_chart_source E₁ _, mem_univ _⟩
      (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas _)
        (translate_mem_maximalAtlas (-c)))
    intro y hy
    rw [← modelWithCornersSelf_prod, OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe_symm, preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ,
      id_eq, Opens.chartAt_eq] at hy
    have h₁ := (chartAt (ModelProd E₁ ℝ) (x : Circle × ℝ)).subtypeRestr_symm_apply ⟨x⟩ hy
    have h₂ := (chartAt (ModelProd E₁ ℝ) (x : Circle × ℝ)).subtypeRestr_target_subset ⟨x⟩ hy
    simp only [prodChartedSpace_chartAt, chartAt_self_eq, OpenPartialHomeomorph.prod_target,
      OpenPartialHomeomorph.refl_target] at h₂
    simp only [Function.comp_apply] at h₁
    rw [← modelWithCornersSelf_prod]
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, Opens.chartAt_eq]
    rw [h₁, prodChartedSpace_chartAt, chartAt_self_eq, ContinuousLinearEquiv.prodUnique_apply]
    change ((chartAt E₁ (x : Circle × ℝ).1) ((chartAt E₁ (x : Circle × ℝ).1).symm y.1),
      y.2 + c + -c) = y
    rw [(chartAt E₁ (x : Circle × ℝ).1).right_inv h₂.1, add_neg_cancel_right]
  · exact (Homeomorph.prodCongr (Homeomorph.refl Circle) (Homeomorph.addRight c)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal

/-- The zero section `S¹ ⊆ S¹ × ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def zeroSectionEmb : InteriorEmbedding circleCat cylCat :=
  ⟨fun z => (z, 0), isSmoothEmbedding_prodMk_const 0,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The zero section has codimension `1`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem zeroSectionEmb_codim : zeroSectionEmb.codim = 1 := by
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim, finrank_prod, finrank_self,
    finrank_euclideanSpace, Fintype.card_unique]

/-- The differential of the zero section is `u ↦ (u, 0)`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_zeroSectionEmb (x : Circle) (u : TangentSpace circleCat.I x) :
    @id (E₁ × ℝ) (mfderiv circleCat.I cylCat.I zeroSectionEmb.toFun x u) = (u, 0) := by
  have h : HasMFDerivAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun z : Circle => (id z, (0 : ℝ))) x
      ((ContinuousLinearMap.id ℝ E₁).prod 0) :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const 0 x)
  rw [show zeroSectionEmb.toFun = fun z : Circle => (id z, (0 : ℝ)) from rfl, h.mfderiv]
  rfl

/-- `∂_t = (0, 1)` is a normal frame of the zero section.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem zeroSection_frame : IsNormalFrame zeroSectionEmb fun _ : Fin 1 => ((0 : E₁), (1 : ℝ)) := by
  refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨fun _ => v.2, v.1, ?_⟩)
  · rw [mfderiv_zeroSectionEmb] at hu
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] at hu
    ext i
    fin_cases i
    exact (Prod.ext_iff.mp hu).2.symm
  · erw [mfderiv_zeroSectionEmb]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    change v = (v.1 + 0, 0 + v.2)
    rw [add_zero, zero_add]

/-- The vector field `∂_t` on `S¹ × ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def dt (p : Circle × ℝ) : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
  (equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).symm (⟨p.1, 0⟩, ⟨p.2, (1 : ℝ)⟩)

/-- `∂_t` is continuous.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem continuous_dt : Continuous dt := by
  refine (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (Continuous.prodMk ?_ (continuous_constVector continuous_snd (1 : ℝ)))
  exact (Bundle.Trivialization.continuous_zeroSection ℝ (F := E₁)
    (E := TangentSpace (𝓡 1) (M := Circle))).comp continuous_fst

/-- The coorientation of the zero section by `∂_t`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def zeroSectionCoorientation : zeroSectionEmb.Coorientation where
  orientation x :=
    (frameBasis zeroSectionEmb zeroSectionEmb_codim _ zeroSection_frame x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun _ x => dt (zeroSectionEmb.toFun x),
    fun _ => continuous_dt.comp zeroSectionEmb.isSmoothEmbedding.contMDiff.continuous,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply zeroSectionEmb zeroSectionEmb_codim _
      zeroSection_frame x, rfl⟩⟩

/-- The inclusion of an open subset has the identity as differential.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem hasMFDerivAt_opens_val (Y : SmoothManifoldCat) (U : Opens Y.M) (y : U) :
    HasMFDerivAt Y.I Y.I (Subtype.val : U → Y.M) y (ContinuousLinearMap.id ℝ Y.E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := Y.I) y] with z hz
    rw [extChartAt_target] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have h₁ : Y.I.symm z ∈ ((chartAt Y.H (y : Y.M)).subtypeRestr ⟨y⟩).target := by
      simpa only [Opens.chartAt_eq, mem_preimage] using hz₁
    have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₁
    simp only [Function.comp_apply] at this
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq]
    rw [this, (chartAt Y.H (y : Y.M)).right_inv
      ((chartAt Y.H (y : Y.M)).subtypeRestr_target_subset ⟨y⟩ h₁), Y.I.right_inv hz₂]
  · have h₀ := (chartAt Y.H (y : Y.M)).map_subtype_source (hs := ⟨y⟩)
      (mem_chart_source Y.H (y : Y.M))
    have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₀
    simp only [Function.comp_apply] at this
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq,
      Y.I.left_inv]
    rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, this,
      (chartAt Y.H (y : Y.M)).left_inv (mem_chart_source Y.H _)]

/-- `S¹ × [0, 1] ⊆ S¹ × ℝ`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def cylinderEmb : InteriorEmbedding annulusCat cylCat :=
  ⟨Prod.map id Subtype.val, IsSmoothEmbedding.id.prodMap isSmoothEmbedding_subtypeVal_Icc,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The shift `(z, t) ↦ (z, t + c)` on a neighbourhood `U` of the zero section.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def shiftEmb (U : Opens (Circle × ℝ)) (c : ℝ) : InteriorEmbedding (cylCat.ofOpens U) cylCat :=
  ⟨fun p => ((p : Circle × ℝ).1, (p : Circle × ℝ).2 + c), isSmoothEmbedding_opens_shift U c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The differential of `shiftEmb U c` is the identity.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem mfderiv_shiftEmb (U : Opens (Circle × ℝ)) (c : ℝ) (y : U) (v : E₁ × ℝ) :
    mfderiv cylCat.I cylCat.I (shiftEmb U c).toFun y v = v := by
  have h₁ := hasMFDerivAt_opens_val cylCat U y
  have hD : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) (y : Circle × ℝ).2
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id ((y : Circle × ℝ).2)).add_const c).hasMFDerivAt
  have h₂ : HasMFDerivAt cylCat.I cylCat.I (Prod.map id fun t : ℝ => t + c) (y : Circle × ℝ)
      _ := (hasMFDerivAt_id (I := 𝓡 1) (y : Circle × ℝ).1).prodMap hD
  rw [show (shiftEmb U c).toFun = Prod.map id (fun t : ℝ => t + c) ∘ Subtype.val from rfl,
    (h₂.comp y h₁).mfderiv]
  change ((mfderiv (𝓡 1) (𝓡 1) id (y : Circle × ℝ).1 v.1 : E₁),
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) (y : Circle × ℝ).2 v.2) = v
  rw [mfderiv_id, hD.mfderiv]
  rfl

/-- The circle `S¹`, with the halation `S¹ ⊆ S¹ × ℝ` (the zero section) cooriented by `∂_t`, as a
haloed `1`-manifold for codimension-one bordisms: a nonempty compact `1`-manifold with a genuine
codimension-one collar.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def circle_prepWitness : CodimOneHaloedManifold 1 where
  X := circleCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique]
  boundaryless := inferInstance
  halo := ⟨cylCat, zeroSectionEmb, by
    simp only [InteriorEmbedding.dim, finrank_prod, finrank_self, finrank_euclideanSpace,
      Fintype.card_unique], zeroSectionCoorientation⟩

/-- The germ of `Ŷ = S¹ × ℝ` onto the end `S¹ × {c}` of `S¹ × [0, 1] ⊆ S¹ × ℝ`: translation by `c`
in the `ℝ` factor.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def cylEndGerm (c : ℝ) : circle_prepWitness.halo.Germ cylCat (fun z : Circle => (z, c)) :=
  ⟨(CoorientedHalation.Germ.refl circle_prepWitness.halo).nbhd,
    shiftEmb (CoorientedHalation.Germ.refl circle_prepWitness.halo).nbhd.1 c, fun x => by
      change (x, (0 : ℝ) + c) = (x, c)
      rw [zero_add]⟩

/-- `cylEndGerm c` carries `∂_t` into `S¹ × [0, 1]` at sign `s` whenever `s t + c ∈ [0, 1]` for
small `t > 0`.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
theorem cylEndGerm_isNormalTo (c s : ℝ)
    (hs : ∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) :
    (cylEndGerm c).IsNormalTo (range cylinderEmb.toFun) s := by
  obtain ⟨ε, hε, hs⟩ := hs
  intro x
  refine ⟨frameBasis zeroSectionEmb zeroSectionEmb_codim _ zeroSection_frame x, rfl, fun i => ?_⟩
  refine ⟨((0 : E₁), (1 : ℝ)), frameBasis_apply zeroSectionEmb zeroSectionEmb_codim _
    zeroSection_frame x i, fun t => (x, t + c), by simp only [zero_add], ?_, ?_, ε, hε,
    fun t ht => ⟨(x, ⟨_, hs t ht⟩), rfl⟩⟩
  · exact contMDiff_const.prodMk (contMDiff_iff_contDiff.mpr (by fun_prop))
  · have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) cylCat.I (fun t : ℝ => ((show Circle from x), t + c)) 0
        ((0 : ℝ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (show Circle from x) 0).prodMk
        ((hasFDerivAt_id (0 : ℝ)).add_const c).hasMFDerivAt
    erw [hγ.mfderiv, mfderiv_shiftEmb]
    rfl

/-- The cylinder `S¹ × [0, 1] ⊆ S¹ × ℝ` as a codimension-one haloed bordism from the circle to
itself: in-end `t = 0`, out-end `t = 1`, the germs the translations by `0` and `1` in the `ℝ`
factor; the coorientation `∂_t` points into `S¹ × [0, 1]` at `t = 0` and out of it at `t = 1`.
Both ends are nonempty circles, so the inward and outward conventions are both exercised.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
def cylinder_prepWitness : CodimOneHaloedBordism circle_prepWitness circle_prepWitness where
  W := annulusCat
  finrank_eq := by simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_unique]
  compactSpace := inferInstance
  hatW := cylCat
  halo := cylinderEmb
  halo_dim := by
    simp only [InteriorEmbedding.dim, finrank_prod, finrank_self, finrank_euclideanSpace,
      Fintype.card_unique]
  inclIn z := (z, ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩)
  inclOut z := (z, ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩)
  disjoint_range := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    exact zero_ne_one (congrArg Subtype.val (congrArg Prod.snd h)).symm
  range_union := by
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    ext ⟨z, t⟩
    change _ ↔ z ∈ univ ∧ t ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))
    simp only [mem_union, mem_range, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl (congrArg Prod.snd h).symm
      · exact Or.inr (congrArg Prod.snd h).symm
    · rintro (rfl | rfl)
      exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩]
  germIn := cylEndGerm 0
  germIn_normal := cylEndGerm_isNormalTo 0 1
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  germOut := cylEndGerm 1
  germOut_normal := cylEndGerm_isNormalTo 1 (-1)
    ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

end CodimOneHaloedSanity

end

namespace TransversalityWitness

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory TransversalitySanity

/-- The constant simplicial set on a type `S` (the discrete space on `S`). -/
abbrev discreteSSet (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- The value of a map `Δ[m] ⟶ S` into a discrete simplicial set. -/
def stdSimplexVal {S : Type} {m : ℕ} (ψ : Δ[m] ⟶ discreteSSet S) : S := SSet.yonedaEquiv ψ

/-- The constant map `Δ[m] ⟶ S` at `c`. -/
def stdSimplexConst (S : Type) (m : ℕ) (c : S) : Δ[m] ⟶ discreteSSet S :=
  SSet.yonedaEquiv.symm c

/-- A map `Δ[m] ⟶ S` into a discrete simplicial set is constant. -/
theorem app_stdSimplex_discrete {S : Type} {m : ℕ} (ψ : Δ[m] ⟶ discreteSSet S)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) :
    ψ.app k y = stdSimplexVal ψ := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply ψ]
  rfl

/-- The discrete simplicial set is a Kan complex. -/
theorem kanComplex_discreteSSet (S : Type) : (discreteSSet S).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  refine ⟨stdSimplexConst S (n + 1) (stdSimplexVal (f j₀ hj₀)), fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete, stdSimplexVal, stdSimplexConst,
    SSet.yonedaEquiv.apply_symm_apply]
  change stdSimplexVal (f j₀ hj₀) = stdSimplexVal (f j hj)
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    rcases lt_trichotomy j₀ j with h | h | h
    · have := congrArg SSet.yonedaEquiv (hf j₀ j hj₀ hj h)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, app_stdSimplex_discrete,
        app_stdSimplex_discrete] at this
      exact this
    · subst h; rfl
    · have := congrArg SSet.yonedaEquiv (hf j j₀ hj hj₀ h)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, app_stdSimplex_discrete,
        app_stdSimplex_discrete] at this
      exact this.symm

/-- Over an object of a discrete category every object of the slice is the identity. -/
theorem over_discrete_eq {α : Type} {X : Discrete α} (x y : Over X) : x = y := by
  obtain ⟨⟨l⟩, ⟨⟨⟩⟩, ⟨⟨h⟩⟩⟩ := x
  obtain ⟨⟨l'⟩, ⟨⟨⟩⟩, ⟨⟨h'⟩⟩⟩ := y
  dsimp at h h'
  subst h h'
  rfl

/-- The slice over an object of a category with one object and one map per pair is a point. -/
theorem over_obj_eq {J : Type} [SmallCategory J] (hJ : ∀ a b : J, a = b)
    (hJ' : ∀ (a b : J) (f g : a ⟶ b), f = g) (j : J) (x y : Over j) : x = y := by
  obtain ⟨l, ⟨⟨⟩⟩, h⟩ := x
  obtain ⟨l', ⟨⟨⟩⟩, h'⟩ := y
  obtain rfl := hJ l l'
  obtain rfl := hJ' _ _ h h'
  rfl

/-- The nerve of such a slice has one simplex in each degree. -/
theorem nerve_over_eq {J : Type} [SmallCategory J] (hJ : ∀ a b : J, a = b)
    (hJ' : ∀ (a b : J) (f g : a ⟶ b), f = g) (j : J) {k : SimplexCategoryᵒᵖ}
    (a b : (nerve (Over j)).obj k) : a = b := by
  have : ∀ x y : Over j, Subsingleton (x ⟶ y) := fun _ _ =>
    ⟨fun f g => Over.OverMorphism.ext (hJ' _ _ _ _)⟩
  exact CategoryTheory.Functor.ext (fun i => over_obj_eq hJ hJ' j _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- A map with a strict two-sided inverse is a homotopy equivalence of simplicial sets.
Catalogue: qt-con-transversality-sheaves. -/
theorem isHomotopyEquiv_of_inverse {X Y : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : f ≫ g = 𝟙 X) (h₂ : g ≫ f = 𝟙 Y) : SSet.IsHomotopyEquiv f :=
  ⟨{ hom := f
     inv := g
     homInvHomotopy := by rw [h₁]; exact SSet.Edge.id _
     invHomHomotopy := by rw [h₂]; exact SSet.Edge.id _ }, rfl⟩

/-- Descent for the constant diagram at a discrete simplicial set over an index category with
one object and one map per pair: `holimLift` of the identity cone is inverse to evaluation.
Catalogue: qt-con-transversality-sheaves. -/
theorem isHomotopyEquiv_holimLift_discrete (J : Type) [SmallCategory J]
    (hJ : ∀ a b : J, a = b) (hJ' : ∀ (a b : J) (f g : a ⟶ b), f = g) (j₀ : J) (S : Type)
    (hc : ∀ ⦃i j : J⦄ (f : i ⟶ j),
      𝟙 (discreteSSet S) ≫ ((Functor.const J).obj (discreteSSet S)).map f = 𝟙 _) :
    SSet.IsHomotopyEquiv (SSet.holimLift (G := (Functor.const J).obj (discreteSSet S))
      (fun _ => 𝟙 (discreteSSet S)) hc) := by
  refine isHomotopyEquiv_of_inverse _ (holimEval j₀ _) ?_ ?_
  · ext m x
    rfl
  · ext m η
    apply Subtype.ext
    funext j
    obtain rfl : j = j₀ := hJ _ _
    ext k x
    have key : (nerve (Over j) ⊗ SSet.stdSimplex.obj m.unop).map (stdSimplex.objEquiv x.2).op
        (((Functor.const _).obj (Over.mk (𝟙 j)), stdSimplex.objEquiv.symm (𝟙 m.unop)) :
          (nerve (Over j)).obj m × (stdSimplex.obj m.unop).obj m) = x := by
      refine Prod.ext (nerve_over_eq hJ hJ' j _ _) ?_
      change stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.2 ≫ 𝟙 _) = x.2
      rw [Category.comp_id, Equiv.symm_apply_apply]
    change (η.1 j).app m _ = (η.1 j).app k x
    rw [← key]
    exact ((η.1 j).naturality_apply (stdSimplex.objEquiv x.2).op _).symm

/-- A non-degenerate transversality site: the walking arrow `0 ⟶ 1` (two objects and a
non-identity map), with the dense topology, in which the non-maximal sieve on `1` generated by
`0 ⟶ 1` covers `1` while the empty sieve covers nothing, and with every map in the localising
class. It is non-degenerate: neither the carrier, nor the topology (neither trivial nor
discrete), nor the class (it contains a non-isomorphism) is trivial.
Catalogue: qt-con-transversality-sheaves. -/
def walkingArrowSite_prepWitness : TransversalitySite :=
  { Bun := Fin 2
    closedCovers := GrothendieckTopology.dense
    univalence := ⊤ }

/-- The two-point site: the discrete category on `Bool` with the trivial topology (only maximal
sieves cover) and every map in the localising class.
Catalogue: qt-con-transversality-sheaves. -/
def twoPointSite : TransversalitySite where
  Bun := Discrete Bool
  closedCovers := ⊥
  univalence := ⊤

/-- The objects of the slice category of the maximal sieve on an object of `twoPointSite`. -/
theorem topSieve_obj_eq (X : twoPointSite.Bun)
    (a b : ((⊤ : Sieve X).arrows.category)ᵒᵖ) : a = b := by
  obtain ⟨⟨oa, _⟩⟩ := a
  obtain ⟨⟨ob, _⟩⟩ := b
  obtain rfl := over_discrete_eq (α := Bool) oa ob
  rfl

/-- The maps of the slice category of the maximal sieve on an object of `twoPointSite`. -/
theorem topSieve_hom_eq (X : twoPointSite.Bun) (a b : ((⊤ : Sieve X).arrows.category)ᵒᵖ)
    (f g : a ⟶ b) : f = g := by
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom (α := Bool) _ _) _ _

/-- A value-non-degenerate transversality sheaf: on the two-point site (trivial topology), the
constant presheaf with value the discrete simplicial set `S⁰` on `Bool`. Only the value is
non-degenerate: each value `S⁰` is a Kan complex with two components, neither empty nor
contractible. The sheaf axioms are not exercised: under the trivial topology descent is only
asked at maximal sieves, where it holds for every presheaf, and univalence reduces to `𝟙` being
a homotopy equivalence.
Catalogue: qt-con-transversality-sheaves. -/
def constSheaf_prepWitness : TransversalitySheaf twoPointSite :=
  { toPresheaf := (Functor.const _).obj (discreteSSet Bool)
    kanComplex := fun _ => kanComplex_discreteSSet Bool
    descent := fun X R hR => by
      obtain rfl : R = ⊤ := GrothendieckTopology.bot_covering.mp hR
      exact isHomotopyEquiv_holimLift_discrete _ (topSieve_obj_eq X) (topSieve_hom_eq X)
        (op ⟨Over.mk (𝟙 X), trivial⟩) Bool _
    univalent := fun _ _ _ _ =>
      isHomotopyEquiv_of_inverse (𝟙 (discreteSSet Bool)) (𝟙 _) (Category.comp_id _)
        (Category.comp_id _) }

end TransversalityWitness

