import Canon.FurtherTheory.OverLink
import Canon.Lemmas.FurtherTheory.LinkManifold.Equivalence
import Canon.Lemmas.FurtherTheory.LinkManifold.Monoidal
import Canon.Lemmas.FurtherTheory.LinkManifold.OverCategory
import Canon.Lemmas.FurtherTheory.LinkManifold.Restriction
import Canon.Lemmas.FurtherTheory.OpenParts
import Canon.Lemmas.Supplements.OverLink.Basics.Cubes
import Canon.Lemmas.Supplements.OverLink.CubeLoops
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.OverSmooth
import Canon.Lemmas.Supplements.OverLink.TangentLift.OverCategory
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the framed manifolds over the link

* The link of `ℝ^d` in `ℝ^n` is the sphere `S^(n-d-1)`.  For `d = n` it is empty, and so are all
  manifolds over it.
* The framed manifolds over the link are the smooth manifolds with a lift of the tangent classifier
  to `ℝ^n` without `ℝ^d`, as an ∞-category and, with disjoint unions, as an ∞-operad.  On the basics
  they are the category of the open cubes in `S^(n-d-1) × ℝ^(d+1)`.
* The framed manifolds over the link are the fibre product of the ∞-category of framed manifolds and
  that of spaces over the link.
* With disjoint unions the framed manifolds over the link are a symmetric monoidal ∞-category, and
  to forget the maps to the link is a symmetric monoidal functor to the framed manifolds.
* An operation of framed manifolds comes from one over the link exactly if the maps to the link are
  homotopic along each of its embeddings.  In codimension one, where the link is two points, these
  are the embeddings that keep the sides.  In higher codimension every embedding of a contractible
  manifold is one.
* In the plane a translation from the right of the origin to the left changes all directions from
  the origin, but it is a morphism over the link, by a turn of the directions.
* Isotopies are homotopies: a translation of `ℝ^n` is equivalent to the identity.
* Every framed manifold over the link is equivalent to one off `ℝ^d` with its direction from `ℝ^d`.
* Maps to the link restrict along framed embeddings, with unique factorisation.
* The endomorphisms of an open cube are the loops in the link.
* The lengths of the homotopies do not change the homotopy type of the spaces of morphisms.
-/

noncomputable section

namespace FurtherTheory.OverLinkSanity

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization
open OpenParts

variable {d n : ℕ}

/-- The link of `ℝ^d` in `ℝ^n` is the sphere `S^(n-d-1)`. -/
theorem nonempty_homeomorph_link (h : d ≤ n) :
    Nonempty (Link d n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1) :=
  ⟨LinkManifold.linkHomeomorph h⟩

/-- The link of `ℝ^n` in itself is empty, so over it are only empty manifolds. -/
theorem isEmpty_pts (M : LinkManifold n n) : IsEmpty M.piece.pts :=
  ⟨fun p => by
    obtain ⟨h, h'⟩ := (M.toLink p).2
    simp [h _ (Fin.is_lt _)] at h'⟩

/-- Without its map to the link, a framed manifold over the link is this framed manifold. -/
theorem forget_app_pt (M : LinkManifold d n) :
    (overLink d n).hom.app (op ⦋0⦌)
        (OperadicNerve.pt (LinkManifold.points d n) LinkManifold.continuous_comp M) =
      FrOp.vertex (FrFam.single M.piece) :=
  CoherentNerve.vertex_ext rfl

theorem homotopic_of_contractibleSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [PathConnectedSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  have h (f : C(X, Y)) : f.Homotopic (.const X (f x)) := (ContinuousMap.Homotopic.refl f).comp hx
  refine ((h f).trans ?_).trans (h g).symm
  exact ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined _ _)

/-- The link of `ℝ^d` is path connected if its codimension is at least two. -/
theorem pathConnectedSpace_link (h : d + 2 ≤ n) : PathConnectedSpace (Link d n) := by
  have h' : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n - d))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_sub_of_add_lt (by omega)
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h' 0 zero_le_one)
  have e := LinkManifold.linkHomeomorph (show d ≤ n by omega)
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- A morphism of families of framed manifolds, so an operation that embeds several manifolds in one
with disjoint images, comes from the framed manifolds over the link exactly if the maps to the link
are homotopic along each of its embeddings. -/
theorem exists_edge_iff_homotopic {X Y : LinkManifold.Families d n}
    (F : LinkManifold.forgetObj X ⟶ LinkManifold.forgetObj Y) :
    (∃ ε : SSet.Edge (OperadicNerve.vertex X) (OperadicNerve.vertex Y),
        (overLink d n).hom.app _ ε.edge =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) ↔
      ∀ (i : Fin X.1) (j : Fin Y.1) (e : Emb1 (X.2 i).piece (Y.2 j).piece),
        F.1 i = Sum.inr ⟨j, e⟩ → (X.2 i).toLink.Homotopic ((Y.2 j).toLink.comp e.map) := by
  simp only [LinkManifold.exists_edge_iff, LinkManifold.exists_forgetMap_eq_iff,
    LinkManifold.exists_hom_iff_homotopic]

/-- A framed embedding comes from an edge between framed manifolds over the link exactly if the maps
to the link are homotopic along it. -/
theorem exists_edge_singleHom_iff {M N : LinkManifold d n} (e : Emb1 M.piece N.piece) :
    (∃ ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points d n) LinkManifold.continuous_comp M)
        (OperadicNerve.pt _ _ N), (overLink d n).hom.app _ ε.edge =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{1} e))) ↔
      M.toLink.Homotopic (N.toLink.comp e.map) := by
  refine (exists_edge_iff_homotopic (X := OperadicNerve.Fam.singleObj _ _ M)
    (Y := OperadicNerve.Fam.singleObj _ _ N) (FrFam.singleHom.{1} e)).trans
      ⟨fun h => h 0 0 e rfl, fun h i j e' he => ?_⟩
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj (Sum.inr.inj he)
  exact eq_of_heq h' ▸ h

/-- In codimension at least two every framed embedding of a contractible manifold is an embedding
over the link. -/
theorem exists_edge_of_contractibleSpace (h : d + 2 ≤ n) {M N : LinkManifold d n}
    [ContractibleSpace M.piece.pts] (e : Emb1 M.piece N.piece) :
    ∃ ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points d n) LinkManifold.continuous_comp M)
      (OperadicNerve.pt _ _ N), (overLink d n).hom.app _ ε.edge =
        (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{1} e)) :=
  have := pathConnectedSpace_link h
  (exists_edge_singleHom_iff e).2 (homotopic_of_contractibleSpace _ _)

theorem contractibleSpace_cube (n : ℕ) : ContractibleSpace (Piece.pts (Sum.inl 1 : Piece n)) := by
  have : ContractibleSpace (FactorizationHomology.Cube n) := by
    refine Convex.contractibleSpace ?_ ⟨0, fun _ => by simp⟩
    have h : FactorizationHomology.Cube n = Set.pi Set.univ fun _ => Metric.ball (0 : ℝ) 1 := by
      ext x
      simp [FactorizationHomology.Cube]
    exact h ▸ convex_pi fun _ _ => convex_ball _ _
  exact inferInstanceAs (ContractibleSpace (Fin 1 × FactorizationHomology.Cube n))

/-- The link of the origin in the plane is a circle.  There is a morphism between a disc with any
map to the circle and the disc with any other. -/
theorem exists_edge_disc (f g : C(Piece.pts (Sum.inl 1 : Piece 2), Link 0 2)) :
    ∃ ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points 0 2) LinkManifold.continuous_comp
        (.of _ f)) (OperadicNerve.pt _ _ (.of _ g)),
      (overLink.proj 0 2).app _ ε.edge = (NFin.{1}).σ 0 (NFin.pt 1) := by
  have := pathConnectedSpace_link (d := 0) (n := 2) le_rfl
  have := contractibleSpace_cube 2
  obtain ⟨φ, -⟩ := (LinkManifold.exists_hom_iff_homotopic (M := .of _ f) (N := .of _ g)
    (Emb1.id _)).2 (homotopic_of_contractibleSpace (X := Piece.pts (Sum.inl 1)) _ _)
  exact LinkManifold.exists_edge_proj_iff.2 ⟨φ⟩

/-- An open subset of `ℝ^n` off `ℝ^d` as a framed manifold over the link: its map to the link is the
direction from `ℝ^d`. -/
def openPart {V : Set (Fin n → ℝ)} (hV : IsOpen V) (h : ∀ x ∈ V, SliceExtension.rest d n x ≠ 0) :
    LinkManifold d n :=
  LinkManifold.offLinear (Sum.inr (part V hV)) fun p => h _ (mem_part p.2)

/-- A translation of the plane that takes an open set `V` to the right of the origin to an open set
`W` to the left changes every direction from the origin, but it is a morphism over the link, since
the directions from the origin to points of `V` can be turned. -/
theorem exists_edge_translate {V W : Set (Fin 2 → ℝ)} (hV : IsOpen V) (hW : IsOpen W)
    (hV₀ : ∀ x ∈ V, 0 < x 0) (hW₀ : ∀ x ∈ W, x 0 < 0) (c : Fin 2 → ℝ) (h : ∀ x ∈ V, x + c ∈ W) :
    ∃ ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points 0 2) LinkManifold.continuous_comp
        (openPart hV fun x hx h => (hV₀ x hx).ne' ((SliceExtension.rest_apply _ 0).symm.trans
          (congrFun h 0)))) (OperadicNerve.pt _ _
        (openPart hW fun x hx h => (hW₀ x hx).ne ((SliceExtension.rest_apply _ 0).symm.trans
          (congrFun h 0)))),
      (overLink 0 2).hom.app _ ε.edge = (FrOp.ofNerve 2).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom.{1} (translate hV hW c h))) := by
  have := pathConnectedSpace_link (d := 0) (n := 2) le_rfl
  let v (a : ℝ) (ha : a ^ 2 = 1) : Link 0 2 := ⟨![a, 0], by simp, by simp [ha]⟩
  have hv (a : ℝ) (ha) (x : Fin 2 → ℝ) (h : 0 < x 0 * a) :
      0 < Collar.normalInner 0 x (v a ha).1 := by
    simpa [Collar.normalInner, v, SliceExtension.rest_apply] using h
  have hc : Continuous fun p : (part V hV).support => (p : Inf 2).2 :=
    continuous_snd.comp continuous_subtype_val
  have h₁ := LinkManifold.homotopic_direction ⟨_, hc⟩ (.const _ (v 1 (one_pow 2)))
    fun p => hv 1 (one_pow 2) _ ((hV₀ _ (mem_part p.2)).trans_eq (mul_one _).symm)
  have h₂ := LinkManifold.homotopic_direction ⟨_, hc.add_const c⟩ (.const _ (v (-1) neg_one_sq))
    fun p => hv (-1) neg_one_sq _
      ((neg_pos.2 (hW₀ _ (h _ (mem_part p.2)))).trans_eq (mul_neg_one _).symm)
  exact (exists_edge_singleHom_iff _).2
    (h₁.trans (.trans ⟨(PathConnectedSpace.somePath _ _).toHomotopyConst⟩ h₂.symm))

/-- The link of `ℝ^d` in `ℝ^(d+1)` is two points, so homotopic maps to it are equal. -/
theorem homotopic_iff_eq {X : Type*} [TopologicalSpace X] {f g : C(X, Link d (d + 1))} :
    f.Homotopic g ↔ f = g := by
  refine ⟨fun ⟨H⟩ => ContinuousMap.ext fun x => ?_, fun h => h ▸ .refl f⟩
  have h₁ : ∀ v : Link d (d + 1), v.1 (Fin.last d) * v.1 (Fin.last d) = 1 := fun v => by
    have h := v.2.2
    rwa [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => by simp [v.2.1 i.castSucc i.2],
      zero_add, sq] at h
  have hc : Continuous fun t => (H (t, x)).1 (Fin.last d) := (continuous_apply _).comp
    (continuous_subtype_val.comp (H.continuous.comp (.prodMk_left x)))
  have hne : (0 : ℝ) ∉ Set.range fun t => (H (t, x)).1 (Fin.last d) := fun ⟨t, ht⟩ => by
    have h := h₁ (H (t, x))
    simp_all
  refine Subtype.ext (funext fun i => ?_)
  induction i using Fin.lastCases with
  | cast i => rw [(f x).2.1 _ i.2, (g x).2.1 _ i.2]
  | last =>
    rcases mul_self_eq_one_iff.1 (h₁ (f x)) with hf | hf <;>
      rcases mul_self_eq_one_iff.1 (h₁ (g x)) with hg | hg
    · rw [hf, hg]
    · exact (hne (mem_range_of_exists_le_of_exists_ge hc ⟨1, by simp [hg]⟩ ⟨0, by simp [hf]⟩)).elim
    · exact (hne (mem_range_of_exists_le_of_exists_ge hc ⟨0, by simp [hf]⟩ ⟨1, by simp [hg]⟩)).elim
    · rw [hf, hg]

/-- In codimension one a framed embedding is an embedding over the link exactly if it keeps the
sides: it commutes with the maps to the link, which is two points. -/
theorem exists_edge_iff_toLink_eq {M N : LinkManifold d (d + 1)} (e : Emb1 M.piece N.piece) :
    (∃ ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points d (d + 1)) LinkManifold.continuous_comp
        M) (OperadicNerve.pt _ _ N), (overLink d (d + 1)).hom.app _ ε.edge =
          (FrOp.ofNerve (d + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{1} e))) ↔
      ∀ p, N.toLink (e.map p) = M.toLink p :=
  (exists_edge_singleHom_iff e).trans (homotopic_iff_eq.trans
    ⟨fun h p => (DFunLike.congr_fun h p).symm, fun h => ContinuousMap.ext fun p => (h p).symm⟩)

/-- Isotopies are homotopies: over a point `v` of the link every translation of `ℝ^n` is equivalent
to the identity. -/
theorem exists_compStruct_translate (v : Link d n) (c : Fin n → ℝ) :
    ∃ ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points d n) LinkManifold.continuous_comp
        (.of (Sum.inr (part Set.univ isOpen_univ)) (.const _ v))) (OperadicNerve.pt _ _ (.of _ _)),
      (overLink d n).hom.app _ ε.edge = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁
        (FrFam.singleHom.{1} (translate isOpen_univ isOpen_univ c fun _ _ => trivial))) ∧
      Nonempty (SSet.Edge.CompStruct ε (SSet.Edge.id _) (SSet.Edge.id _)) := by
  let M : LinkManifold d n := .of (Sum.inr (part Set.univ isOpen_univ)) (.const _ v)
  let t (c : Fin n → ℝ) : M ⟶ M :=
    .ofStrict (translate isOpen_univ isOpen_univ c fun _ _ => trivial) fun _ => rfl
  have ht : Continuous t := Continuous.subtype_mk ((continuous_translate isOpen_univ isOpen_univ
    continuous_id fun _ _ _ => trivial).prodMk continuous_const) _
  have h₀ : t 0 = 𝟙 M :=
    LinkManifold.Hom.ext (translate_zero isOpen_univ fun _ _ => trivial) rfl rfl
  have h : Joined (𝟙 _) (LinkManifold.singleHom (t c)) := LinkManifold.singleHom_id M ▸ h₀ ▸
    ((PathConnectedSpace.joined 0 c).map ht).map LinkManifold.continuous_singleHom
  exact ⟨SSet.Edge.mk _ (OperadicNerve.δ_one_edge (LinkManifold.singleHom (t c)))
    (OperadicNerve.δ_zero_edge _), LinkManifold.forget_app_edge _,
    ⟨SSet.Edge.CompStruct.mk (OperadicNerve.homotopy h.somePath) (OperadicNerve.δ_two_homotopy _)
      ((OperadicNerve.δ_zero_homotopy _).trans (OperadicNerve.σ_zero_vertex _).symm)
      ((OperadicNerve.δ_one_homotopy _).trans (OperadicNerve.σ_zero_vertex _).symm)⟩⟩

/-- With disjoint unions the framed manifolds over the link are a symmetric monoidal ∞-category, and
the functor that forgets the maps to the link is symmetric monoidal. -/
theorem isSymMonFunctor_forget (d n : ℕ) : IsSymmetricMonoidal (overLink.proj d n) ∧
    IsSymMonFunctor (overLink.proj d n) (FrOp.proj.{1} n) (overLink d n).hom :=
  ⟨LinkManifold.isSymmetricMonoidal_overLink d n, LinkManifold.isSymMonFunctor_forget d n⟩

/-- The lengths of the homotopies are harmless: over the space of framed embeddings the space of
morphisms is homotopy equivalent to that of embeddings with a homotopy over the unit interval. -/
theorem exists_homotopicWith_unitHom (M N : LinkManifold d n) :
    ∃ (a : C(LinkManifold.UnitHom M N, M ⟶ N)) (b : C(M ⟶ N, LinkManifold.UnitHom M N)),
      (∀ q, LinkManifold.Hom.emb (a q) = q.1.1) ∧ b.comp a = .id _ ∧
        ContinuousMap.HomotopicWith (.id _) (a.comp b) LinkManifold.KeepsEmbedding :=
  ⟨⟨_, LinkManifold.continuous_ofUnit⟩, ⟨_, LinkManifold.continuous_toUnit⟩, fun _ => rfl,
    ContinuousMap.ext LinkManifold.toUnit_ofUnit, LinkManifold.homotopicWith_ofUnit_toUnit M N⟩

/-- The map of `N` to the link restricts along every framed embedding `e` in `N`: morphisms to `N`
whose embedding factors over `e` are the morphisms to the source of `e`. -/
theorem exists_restriction {N : LinkManifold d n} {P : Piece n} (e : Emb1 P N.piece) :
    ∃ r : LinkManifold.of P (N.toLink.comp e.map) ⟶ N, LinkManifold.Hom.emb r = e ∧
      ∀ (M : LinkManifold d n) (f : M ⟶ N) (e' : Emb1 M.piece P),
        LinkManifold.Hom.emb f = e.comp e' → ∃! g, LinkManifold.Hom.emb g = e' ∧ g ≫ r = f :=
  ⟨LinkManifold.restrictHom e, rfl, fun _ => LinkManifold.existsUnique_comp_restrictHom e⟩

/-- Every framed manifold over the link of `ℝ^d` is equivalent to one that lies off `ℝ^d`, with the
direction from `ℝ^d` as its map to the link. -/
theorem exists_isInvertibleEdge_offLinear (M : LinkManifold d n) :
    ∃ (P : Piece n) (hP : ∀ p, SliceExtension.rest d n (P.incl p).2 ≠ 0)
      (ε : SSet.Edge (OperadicNerve.pt (LinkManifold.points d n) LinkManifold.continuous_comp
        (LinkManifold.offLinear P hP)) (OperadicNerve.pt _ _ M)), IsInvertibleEdge ε :=
  LinkManifold.exists_isInvertibleEdge_offLinear M

end FurtherTheory.OverLinkSanity

namespace Supplements.OverLinkSanity

open CategoryTheory Simplicial InfinityCat FactorizationHomology FurtherTheory

/-- A framed manifold over the link is a framed manifold with a map from the space of its points to
the link: the ∞-category of framed manifolds over the link is the fibre product of that of framed
manifolds and that of spaces over the link, taken over the ∞-category of spaces. -/
theorem exists_isEquivalence_overObjects (d n : ℕ) :
    ∃ T : (underlying (overLink.proj d n) : SSet.{1}) ⟶
        overObjects (OverLink.points n) (OverLink.link d n),
      IsEquivalence T ∧ T ≫ overObjects.base _ _ ≫ (underlying (FrOp.proj.{1} n)).ι =
        (underlying (overLink.proj d n)).ι ≫ (overLink d n).hom :=
  OverLink.exists_isEquivalence_overObjects_points d n

/-- **The right fibration over the basics**: the part of the framed manifolds over the link on the
open cubes is, over the framed cubes, the category of the open cubes with a framed embedding in
`S^(n-d-1) × ℝ^(d+1)`, which is diffeomorphic to `ℝ^n` without `ℝ^d`. -/
theorem exists_isEquivalence_basics {d n : ℕ} (h : d ≤ n) :
    ∃ T : (fullSubcomplex (underlying (overLink.proj d n) : SSet.{1})
        {x | (OverLink.forget d n).app _ x = OverLink.framed (Sum.inl 1)} : SSet.{1}) ⟶
          overObjects (OverLink.basics n).ι
            (OverLink.framed (Sum.inr (ChainFactorization.collar h 1))),
      IsEquivalence T ∧ T ≫ overObjects.base _ _ ≫ (OverLink.basics n).ι =
        (fullSubcomplex _ _).ι ≫ OverLink.forget d n :=
  OverLink.exists_isEquivalence_overLink_basics h

/-- **The pullback that defines manifolds with a structure**: the ∞-category of framed manifolds
over the link is the pullback, along the tangent classifier of smooth manifolds and smooth open
embeddings, of the bundles over the tangent bundle of `ℝ^n` without `ℝ^d`. -/
theorem exists_isEquivalence_overTangent (d n : ℕ) :
    ∃ T : (underlying (overLink.proj d n) : SSet.{1}) ⟶
        TangentLift.overTangent (TangentLift.complement d n),
      IsEquivalence T ∧ T ≫ overObjects.base _ _ =
        underlyingMap (overLink d n).hom rfl ≫ TangentLift.unframe n :=
  TangentLift.exists_isEquivalence_overLink d n

/-- **The same with disjoint unions**: over the ∞-operad of all smooth manifolds, that of framed
manifolds over the link is the one of the manifolds with a map of bundles from their tangent bundle
to that of `ℝ^n` without `ℝ^d`, an isomorphism on every fibre. -/
theorem exists_isEquivalence_operad (d n : ℕ) :
    ∃ T : (overLink d n).left ⟶ TangentLift.Lift.operad n (OverLink.Complement d n),
      IsEquivalence T ∧ T ≫ TangentLift.Lift.operad.forget n _ =
        (overLink d n).hom ≫ TangentLift.unframeOperad n :=
  OverLink.exists_isEquivalence_operad_over d n

/-- For open cubes with constant maps to the link the morphisms are the paths between the two points
up to homotopy, and composition is concatenation.  So the endomorphisms of a cube are the loops at a
point of the link. -/
theorem exists_homotopyEquiv_path (d n : ℕ) :
    let cube (v : Link d n) : LinkManifold d n := .of (Sum.inl 1) (.const _ v)
    ∃ P : ∀ v w, C(cube v ⟶ cube w, Path v w),
      (∀ v w, ∃ E : ContinuousMap.HomotopyEquiv (cube v ⟶ cube w) (Path v w), E.toFun = P v w) ∧
      ∀ u v w, ((P u w).comp ⟨fun f : (cube u ⟶ cube v) × (cube v ⟶ cube w) => f.1 ≫ f.2,
        LinkManifold.continuous_comp _ _ _⟩).Homotopic ⟨fun f => (P u v f.1).trans (P v w f.2),
          Path.continuous_trans.comp ((P u v).continuous.prodMap (P v w).continuous)⟩ :=
  ⟨fun _ _ => Supplements.OverLink.track, Supplements.OverLink.exists_homotopyEquiv_path,
    Supplements.OverLink.homotopic_track_comp⟩

end Supplements.OverLinkSanity

end
