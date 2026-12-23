import Canon.FactorizationHomology.Grid
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesFibration

/-!
# Invariants of pieces and the conditions of topological chiral homology

A property `P` of pieces that is inherited along embeddings gives a map from `FrOp n` to the
symmetric monoidal ∞-category of truth values, with disjunction as tensor product.  We say when
this map satisfies each of the conditions that make a map topological chiral homology.

## Main results

* `FrOp.ofNerve_app_mk₁_mem_underlying_iff`: the edges of the underlying ∞-category of `FrOp n`
  are the embeddings of pieces.
* `FrOp.exists_hom_of_isCoCartesianEdge`: a morphism of families out of the source of a
  coCartesian edge gives a morphism out of its target, with any index map that fits.
* `FrOp.isSymMonFunctor_ofInvariant`: the map of `P` is symmetric monoidal if the targets of
  coCartesian edges have the property `P` only where a member of the source that is sent
  there has it.
* `FrOp.isSymMonFunctor_ofInvariant_nonempty`: the invariant *has a point* is symmetric
  monoidal.
* `FrOp.exists_isColimitCocone_preimage_ofInvariant_iff`: the map of `P` is, at a piece `M`, a
  left Kan extension of its restriction to a simplicial subset exactly when `P M` holds only
  if some piece in the subset with the property `P` embeds in `M`.
* `FrOp.areNaturallyEquivalentOver_constAlg_ofInvariant`: on a diagram of families of pieces
  with one member for each cell, the map of `P` is the constant algebra at a truth value `b`
  if every member has the property `P` exactly when `b` holds.
* `CubeGrid.areNaturallyEquivalentOver_toCubes_ofInvariant`: the case of the grids of boxes in
  the cube.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace InfinityCat

/-- A natural isomorphism between two functors whose components a functor `P` sends to
identities gives an equivalence between the nerves of the two functors over the nerve of
`P`. -/
theorem areNaturallyEquivalentOver_nerveMap_of_natIso {A B E : Type w} [Category.{0} A]
    [Category.{0} B] [Category.{0} E] (P : B ⥤ E) {F G : A ⥤ B} (e : F ≅ G)
    (he : ∀ a, ∃ h : P.obj (F.obj a) = P.obj (G.obj a), P.map (e.hom.app a) = eqToHom h) :
    AreNaturallyEquivalentOver (nerveMap P) (nerveMap F) (nerveMap G) := by
  choose ho hm using he
  have hFP : F ⋙ P = G ⋙ P := by
    refine CategoryTheory.Functor.ext ho fun a a' f => ?_
    have hn : P.map (F.map f) ≫ P.map (e.hom.app a') =
        P.map (e.hom.app a) ≫ P.map (G.map f) := by
      rw [← P.map_comp, ← P.map_comp, e.hom.naturality]
    rw [hm a, hm a'] at hn
    change P.map (F.map f) = eqToHom (ho a) ≫ P.map (G.map f) ≫ eqToHom (ho a').symm
    rw [← Category.assoc, ← hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hw : Functor.whiskerRight e.hom P = eqToHom hFP := by
    ext a
    rw [eqToHom_app]
    exact hm a
  have hid : nerveHomotopy (eqToHom hFP) = fst _ _ ≫ nerveMap (F ⋙ P) := by
    have key : ∀ (H : A ⥤ E) (h : F ⋙ P = H),
        nerveHomotopy (eqToHom h) = fst _ _ ≫ nerveMap (F ⋙ P) := by
      intro H h
      subst h
      exact nerveHomotopy_id (F ⋙ P)
    exact key _ hFP
  have := innerFibration_nerveMap P
  refine areNaturallyEquivalentOver_of_transformation (nerveHomotopy e.hom) (ι₀_nerveHomotopy _)
    (ι₁_nerveHomotopy _) ?_ ((isInvertibleTransformation_nerveHomotopy_iff _).2 fun j => inferInstance)
  rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight, hw, hid]
  rfl

end InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

namespace Emb1

/-- A piece without points embeds in the empty framed manifold. -/
theorem nonempty_of_isEmpty_pts (Q : Piece n) (h : IsEmpty Q.pts) :
    Nonempty (Emb1 Q (Sum.inr (FramedManifold.empty n))) := by
  rcases Q with k | G
  · let j : C(Fin k × Cube n, (FramedManifold.empty n).support) :=
      ⟨fun p => h.elim p, continuous_of_const fun p => h.elim p⟩
    exact ⟨⟨(j, 1), isEmb1_inl_iff.2
      ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous (fun p => h.elim p)
        (isOpenMap_prod_of_discrete_left.2 fun c => h.elim (c, ⟨0, fun i => by simp⟩)),
      fun p => h.elim p, fun c => h.elim (c, ⟨0, fun i => by simp⟩)⟩⟩⟩
  · obtain rfl : G = FramedManifold.empty n := FramedManifold.ext
      (Set.eq_empty_iff_forall_notMem.2 fun ⟨y, u, v⟩ hy => h.false ⟨y, u, v, hy⟩)
    exact ⟨Emb1.id _⟩

end Emb1

namespace FrFam

/-- A family with one member determines its member. -/
theorem single_injective :
    Function.Injective (FrFam.single.{w} : Piece n → FrFam.{w} n) := fun _ _ h =>
  congrFun (eq_of_heq (Sigma.mk.inj h).2) 0

end FrFam

namespace FrOp

/-- The edge of a morphism between two families with one member lies in the underlying
∞-category of `FrOp n`, over the identity of `⟨1⟩`, exactly when the morphism embeds the first
member in the second, rather than sending it to the base point. -/
theorem ofNerve_app_mk₁_mem_underlying_iff {P Q : Piece n}
    (f : FrFam.single.{w} P ⟶ FrFam.single Q) :
    (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (underlying (proj.{w} n)).obj (op ⦋1⦌) ↔
      ∃ e : Emb1 P Q, f.1 0 = Sum.inr ⟨0, e⟩ := by
  have h1 : (NFin.{w}).map (SimplexCategory.σ (0 : Fin 1)).op (NFin.pt 1) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w} 1)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
    obtain rfl : ψ = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
    obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 (h1.symm.trans (hψ.trans (proj_app_edge f)))
    have hidx : FrFam.Hom.index f 0 = some 0 :=
      (congrFun (hf.trans ((Category.id_comp _).trans (Category.comp_id _))) (0 : Fin 1)).symm
    rcases hf0 : f.1 0 with u | ⟨j, e⟩
    · have : FrFam.Hom.index f 0 = none := by
        change (f.1 0).index = none
        rw [hf0]
        rfl
      exact absurd (this.symm.trans hidx) (Option.some_ne_none _).symm
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨e, rfl⟩
  · rintro ⟨e, he⟩
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ (0 : Fin 1), ?_⟩
    have hidx : (FrFam.indexFunctor n).map f = 𝟙 (FinPtd.of.{w} 1) :=
      funext fun i : Fin 1 => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        change (f.1 0).index = some 0
        rw [he]
        rfl
    exact h1.trans ((congrArg ComposableArrows.mk₁ hidx.symm).trans (proj_app_edge f).symm)

/-- The edge of an embedding of pieces lies in the underlying ∞-category of `FrOp n`. -/
theorem ofNerve_app_mk₁_ofEmb_mem_underlying {P Q : Piece n} (e : Emb1 P Q) :
    (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} e)) ∈
      (underlying (proj.{w} n)).obj (op ⦋1⦌) :=
  (ofNerve_app_mk₁_mem_underlying_iff _).2 ⟨e, rfl⟩

/-- A vertex of the underlying ∞-category of `FrOp n` is the vertex of a family with one
member. -/
theorem exists_eq_vertex_single_of_mem_underlying (v : (FrOp.{w} n) _⦋0⦌)
    (hv : v ∈ (underlying (proj.{w} n)).obj (op ⦋0⦌)) :
    ∃ P : Piece n, v = vertex (FrFam.single P) := by
  have h1 : (family v).card = 1 := by
    have h := (vertex_mem_fibre_iff _ _ _).1 hv
    rw [proj_app_vertex] at h
    exact congrArg ULift.down ((nerveEquiv (C := FinPtd.{w})).symm.injective h)
  rcases hX : family v with ⟨⟨k⟩, Q⟩
  rw [hX] at h1
  change k = 1 at h1
  subst h1
  refine ⟨Q 0, (vertex_family v).symm.trans (congrArg vertex (hX.trans ?_))⟩
  exact congrArg (Sigma.mk (⟨1⟩ : ULift.{w} ℕ)) (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)

/-- An edge of the underlying ∞-category of `FrOp n` between the vertices of two pieces is the
edge of an embedding of the first piece in the second. -/
theorem exists_emb1_of_mem_underlying {P Q : Piece n} (e : (FrOp.{w} n) _⦋1⦌)
    (he : e ∈ (underlying (proj.{w} n)).obj (op ⦋1⦌))
    (h1 : (FrOp.{w} n).δ 1 e = vertex (FrFam.single P))
    (h0 : (FrOp.{w} n).δ 0 e = vertex (FrFam.single Q)) :
    ∃ ε : Emb1 P Q, e = (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom ε)) := by
  obtain ⟨f, rfl⟩ := exists_eq_ofNerve_app_mk₁_of_δ e h1 h0
  obtain ⟨ε, hε⟩ := (ofNerve_app_mk₁_mem_underlying_iff f).1 he
  refine ⟨ε, congrArg _ (congrArg ComposableArrows.mk₁ (Subtype.ext (funext fun i => ?_)))⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hε

section Invariant

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)

/-- The image under the map of an invariant of a vertex over `⟨1⟩` is a truth value. -/
theorem ofInvariant_app_mem_underlying (v : (FrOp.{w} n) _⦋0⦌)
    (hv : v ∈ (underlying (proj.{w} n)).obj (op ⦋0⦌)) :
    (ofInvariant P hP).app _ v ∈ (underlying PropFam.proj.{w}).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff _ _ _).1 hv)

/-- The truth value of the image of the vertex of a piece `M` under the map of an invariant
`P` is `P M`. -/
theorem val_ofInvariant_app_vertex_single (M : Piece n)
    (hv : (ofInvariant P hP).app _ (vertex (FrFam.single.{w} M)) ∈
      (underlying PropFam.proj.{w}).obj (op ⦋0⦌)) :
    PropFam.val ⟨(ofInvariant P hP).app _ (vertex (FrFam.single.{w} M)), hv⟩ ↔ P M :=
  (val_ofInvariant_app P hP _ hv).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- The map of an invariant `P` is a symmetric monoidal functor to truth values as soon as a
member of the target of a coCartesian edge has the property `P` only if a member of the source
that is embedded in it has the property: disjoint unions go to disjunctions. -/
theorem isSymMonFunctor_ofInvariant
    (hadd : ∀ ⦃X Y : FrFam.{w} n⦄ (f : X ⟶ Y),
      IsCoCartesianEdge (proj.{w} n) ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) →
      ∀ j, P (Y.piece j) → ∃ i, FrFam.Hom.index f i = some j ∧ P (X.piece i)) :
    IsSymMonFunctor (proj.{w} n) PropFam.proj (ofInvariant P hP) := by
  refine ⟨ofInvariant_comp_proj P hP, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := exists_eq_ofNerve_app_mk₁ e
  rw [ofInvariant_app_edge]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => hadd f he j hj

end Invariant

/-- The universal property of a coCartesian edge of `FrOp n` on index maps: if the edge of a
morphism `f` from `X` to `Y` is coCartesian, then every morphism `g` out of `X` whose index
map is that of `f` followed by a map `β` of pointed finite sets gives a morphism out of `Y`
with the index map `β`. -/
theorem exists_hom_of_isCoCartesianEdge {X Y Z : FrFam.{w} n} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge (proj.{w} n) ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (g : X ⟶ Z) (β : (FrFam.indexFunctor n).obj Y ⟶ (FrFam.indexFunctor n).obj Z)
    (hβ : (FrFam.indexFunctor n).map f ≫ β = (FrFam.indexFunctor n).map g) :
    ∃ h : Y ⟶ Z, (FrFam.indexFunctor n).map h = β := by
  obtain ⟨σ, h2, h1, hσ⟩ := hf.exists_two_simplex
    ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    ((δ_one_ofNerve_app_mk₁ g).trans (δ_one_ofNerve_app_mk₁ f).symm)
    (ComposableArrows.mk₂ ((FrFam.indexFunctor n).map f) β)
    ((nerve.δ₂_mk₂_eq _ _).trans (proj_app_edge f).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ hβ).trans (proj_app_edge g).symm))
  have hd1 : (FrOp.{w} n).δ 1 ((FrOp.{w} n).δ 0 σ) = vertex Y := by
    have h := SSet.δ_comp_δ_apply (S := FrOp.{w} n) (i := (0 : Fin 2)) (j := 1)
      (Fin.zero_le _) σ
    exact h.symm.trans ((congrArg _ h2).trans (δ_zero_ofNerve_app_mk₁ f))
  have hd0 : (FrOp.{w} n).δ 0 ((FrOp.{w} n).δ 0 σ) = vertex Z := by
    have h := SSet.δ_comp_δ_apply (S := FrOp.{w} n) (i := (0 : Fin 2)) (j := 0) le_rfl σ
    exact h.symm.trans ((congrArg _ h1).trans (δ_zero_ofNerve_app_mk₁ g))
  obtain ⟨h, hh⟩ := exists_eq_ofNerve_app_mk₁_of_δ _ hd1 hd0
  refine ⟨h, ?_⟩
  have h0 : (proj n).app _ ((FrOp.{w} n).δ 0 σ) = ComposableArrows.mk₁ β := by
    rw [SSet.δ_naturality_apply, hσ]
    exact nerve.δ₀_mk₂_eq _ _
  rw [hh, proj_app_edge] at h0
  obtain ⟨_, _, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 h0
  simpa using hv

/-- A member with a point of the target of a coCartesian edge of `FrOp n` contains the image of
a member with a point of the source: the target is the union of the images. -/
theorem exists_index_of_isCoCartesianEdge_of_nonempty {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge (proj.{w} n) ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (j : Fin Y.card) (hj : Nonempty (Y.piece j).pts) :
    ∃ i, FrFam.Hom.index f i = some j ∧ Nonempty (X.piece i).pts := by
  classical
  by_contra hcon
  have hex : ∀ i, FrFam.Hom.index f i = some j →
      Nonempty (Emb1 (X.piece i) (Sum.inr (FramedManifold.empty n))) := fun i hi =>
    Emb1.nonempty_of_isEmpty_pts _ (not_nonempty_iff.1 fun hne => hcon ⟨i, hi, hne⟩)
  let Z : FrFam.{w} n := FrFam.single (Sum.inr (FramedManifold.empty n))
  let g : X ⟶ Z := (⟨fun i => if hi : FrFam.Hom.index f i = some j then
      Sum.inr ⟨(0 : Fin 1), (hex i hi).some⟩ else Sum.inl PUnit.unit, by
    intro i i' m e e' _ _ _
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ -
    obtain ⟨u, v, hy⟩ := (e.map p).2
    exact hy⟩ : FrFam.Hom X Z)
  let β : (FrFam.indexFunctor n).obj Y ⟶ (FrFam.indexFunctor n).obj Z :=
    fun j' : Fin Y.card => if j' = j then some (0 : Fin 1) else none
  have hβ : (FrFam.indexFunctor n).map f ≫ β = (FrFam.indexFunctor n).map g := by
    funext i
    change (FrFam.Hom.index f i).bind β = (g.1 i).index
    by_cases hi : FrFam.Hom.index f i = some j
    · have h1 : g.1 i = Sum.inr ⟨(0 : Fin 1), (hex i hi).some⟩ := dif_pos hi
      rw [h1, hi]
      exact if_pos rfl
    · have h1 : g.1 i = Sum.inl PUnit.unit := dif_neg hi
      rw [h1]
      rcases hfi : FrFam.Hom.index f i with _ | j'
      · rfl
      · exact if_neg fun hj' => hi (hfi.trans (congrArg some hj'))
  obtain ⟨h, hh⟩ := exists_hom_of_isCoCartesianEdge f hf g β hβ
  have hidx : FrFam.Hom.index h j = some (0 : Fin 1) :=
    (congrFun hh j).trans (if_pos rfl)
  obtain ⟨e⟩ := FrFam.nonempty_emb1_of_index h hidx
  obtain ⟨p⟩ := hj
  obtain ⟨u, v, hy⟩ := (e.map p).2
  exact hcon (hy.elim)

/-- The map of the invariant *has a point* is a symmetric monoidal functor to truth values. -/
theorem isSymMonFunctor_ofInvariant_nonempty :
    IsSymMonFunctor (proj.{w} n) PropFam.proj
      (ofInvariant (fun Q : Piece n => Nonempty Q.pts) fun _ _ e h => h.map e.map) :=
  isSymMonFunctor_ofInvariant _ _ fun _ _ f hf j hj =>
    exists_index_of_isCoCartesianEdge_of_nonempty f hf j hj

/-- The vertex of a family with one member lies in `CubeUnions n` exactly when the member is
a disjoint union of cubes. -/
theorem vertex_single_mem_cubeUnions_iff (N : Piece n) :
    vertex (FrFam.single.{w} N) ∈ (CubeUnions.{w} n).obj (op ⦋0⦌) ↔ ∃ k : ℕ, N = Sum.inl k := by
  have hr : vertex (FrFam.single.{w} N) ∈ (rectilinearPart n).obj (op ⦋0⦌) ↔
      (Emb1.id N).IsRect := by
    refine (ofNerve_app_mem_rectilinearPart_iff _).trans ⟨fun h => h 0 0 le_rfl (0 : Fin 1),
      fun h a b hab => ?_⟩
    obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
    exact fun _ => h
  constructor
  · rintro ⟨-, h⟩
    rcases N with k | M
    · exact ⟨k, rfl⟩
    · exact (hr.1 h).elim
  · rintro ⟨k, rfl⟩
    exact ⟨(vertex_mem_fibre_iff _ _ _).2 (proj_vertex _), hr.2 (IsRectPair.id k)⟩

section Over

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)
  (D : (FrOp.{w} n).Subcomplex) (R : Piece n → Prop)
  (hD : ∀ N : Piece n, vertex (FrFam.single N) ∈ D.obj (op ⦋0⦌) ↔ R N)
  (M : Piece n) (m : (underlying (proj.{w} n) : SSet.{w}) _⦋0⦌)
  (hm : m.1 = vertex (FrFam.single M))

include hD hm in
/-- Let `D` be a simplicial subset of `FrOp n` that contains the vertex of a piece exactly when
the piece has the property `R`.  An object of the part of `D` over a piece `M` projects to the
vertex of a piece with the property `R` that embeds in `M`. -/
theorem exists_emb1_of_vertex_preimage
    (k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying (proj.{w} n)).ι) : SSet.{w}) _⦋0⦌) :
    ∃ N : Piece n, R N ∧ Nonempty (Emb1 N M) ∧
      (D.fromPreimage _ ≫ D.ι).app _ k = vertex (FrFam.single N) := by
  obtain ⟨e, he, h1, h0⟩ := exists_edge_of_vertex_preimage (proj.{w} n) D m k
  have hk : (D.fromPreimage _ ≫ D.ι).app _ k ∈ D.obj (op ⦋0⦌) := k.2
  have hu : (FrOp.{w} n).δ 1 e ∈ (underlying (proj.{w} n)).obj (op ⦋0⦌) :=
    (underlying (proj.{w} n)).map (SimplexCategory.δ (1 : Fin 2)).op he
  obtain ⟨N, hN⟩ := exists_eq_vertex_single_of_mem_underlying _ hu
  obtain ⟨ε, -⟩ := exists_emb1_of_mem_underlying e he hN (h0.trans hm)
  refine ⟨N, (hD N).1 ?_, ⟨ε⟩, h1.symm.trans hN⟩
  rw [← hN, h1]
  exact hk

include hD hm in
/-- An embedding in `M` of a piece `N` with the property `R` gives an object of the part of `D`
over `M` that projects to the vertex of `N`. -/
theorem exists_vertex_preimage_of_emb1 {N : Piece n} (hN : R N) (g : Emb1 N M) :
    ∃ k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) _⦋0⦌,
      (D.fromPreimage _ ≫ D.ι).app _ k = vertex (FrFam.single N) := by
  obtain ⟨k, hk⟩ := exists_vertex_preimage_of_edge (proj.{w} n) D m _
    (ofNerve_app_mk₁_ofEmb_mem_underlying g)
    ((δ_zero_ofNerve_app_mk₁ _).trans hm.symm)
    (by rw [δ_one_ofNerve_app_mk₁]; exact (hD N).2 hN)
  exact ⟨k, hk.trans (δ_one_ofNerve_app_mk₁ _)⟩

include hD hm in
/-- Some object of the part of `D` over a piece `M` has the property `P` exactly when some
piece with the properties `R` and `P` embeds in `M`. -/
theorem exists_vertex_preimage_iff :
    (∃ (k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) _⦋0⦌) (i : _),
        P ((family ((D.fromPreimage _ ≫ D.ι).app _ k)).piece i)) ↔
      ∃ N : Piece n, R N ∧ Nonempty (Emb1 N M) ∧ P N := by
  have key : ∀ (v : (FrOp.{w} n) _⦋0⦌) (N : Piece n), v = vertex (FrFam.single N) →
      ((∃ i, P ((family v).piece i)) ↔ P N) := by
    rintro _ N rfl
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  constructor
  · rintro ⟨k, hi⟩
    obtain ⟨N, hN, hg, hk⟩ := exists_emb1_of_vertex_preimage D R hD M m hm k
    exact ⟨N, hN, hg, (key _ N hk).1 hi⟩
  · rintro ⟨N, hN, ⟨g⟩, hPN⟩
    obtain ⟨k, hk⟩ := exists_vertex_preimage_of_emb1 D R hD M m hm hN g
    exact ⟨k, (key _ N hk).2 hPN⟩

/-- The cocone that the map of an invariant makes on the part of a simplicial subset over a
vertex is a cocone in the underlying ∞-category of truth values, with the value of the map at
the vertex as its vertex. -/
theorem exists_cocone_preimage_ofInvariant :
    ∃ (h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{w} : SSet.{w}))
      (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{w}).ι =
        (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (proj.{w} n)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (proj.{w} n)).ι ≫ ofInvariant P hP ∧
        x.1 = (ofInvariant P hP).app _ m.1 ∧ ι₁ ≫ h = const x := by
  have hmem : (ofInvariant P hP).app _ m.1 ∈ (underlying PropFam.proj.{w}).obj (op ⦋0⦌) :=
    ofInvariant_app_mem_underlying P hP _ m.2
  have hR : ((((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying (proj.{w} n)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
        (underlying (proj.{w} n)).ι ≫ ofInvariant P hP) ≫ PropFam.proj =
      const (NFin.pt 1) := by
    simp only [Category.assoc]
    rw [ofInvariant_comp_proj, fibre_ι_comp, comp_const, comp_const]
  let h := Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  have he : h ≫ (underlying PropFam.proj.{w}).ι = _ := Subcomplex.lift_ι _ _
  refine ⟨h, ⟨_, hmem⟩, he, rfl, ?_⟩
  rw [← cancel_mono (underlying PropFam.proj.{w}).ι, Category.assoc, he,
    ι₁_cocone_preimage_comp]
  rfl

include hD hm in
/-- Left Kan extensions at a piece, with values in truth values.  Let `D` be a simplicial
subset of `FrOp n` that contains the vertex of a piece exactly when the piece has the property
`R`, and let `P` be an invariant of pieces.  The cocone that the map of `P` makes on the part
of `D` over a piece `M` is a colimit cocone exactly when `M` has the property `P` only if some
piece with the properties `R` and `P` embeds in `M`. -/
theorem exists_isColimitCocone_preimage_ofInvariant_iff :
    (∃ (h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{w} : SSet.{w}))
      (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{w}).ι =
        (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (proj.{w} n)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (proj.{w} n)).ι ≫ ofInvariant P hP ∧
        x.1 = (ofInvariant P hP).app _ m.1 ∧ IsColimitCocone h x) ↔
      (P M → ∃ N : Piece n, R N ∧ Nonempty (Emb1 N M) ∧ P N) := by
  have hmem : (ofInvariant P hP).app _ m.1 ∈ (underlying PropFam.proj.{w}).obj (op ⦋0⦌) :=
    ofInvariant_app_mem_underlying P hP _ m.2
  have hvalm : PropFam.val ⟨_, hmem⟩ ↔ P M := by
    have key : ∀ (v : (FrOp.{w} n) _⦋0⦌) (hv : (ofInvariant P hP).app _ v ∈
        (underlying PropFam.proj.{w}).obj (op ⦋0⦌)), v = vertex (FrFam.single M) →
        (PropFam.val ⟨_, hv⟩ ↔ P M) := by
      rintro _ hv rfl
      exact val_ofInvariant_app_vertex_single P hP M hv
    exact key _ hmem hm
  have hval : ∀ h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{w} : SSet.{w}),
      h ≫ (underlying PropFam.proj.{w}).ι =
        (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
            (underlying (proj.{w} n)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
              (underlying (proj.{w} n)).ι ≫ ofInvariant P hP →
      ∀ k, PropFam.val ((ι₀ ≫ h).app _ k) ↔
        ∃ i, P ((family ((D.fromPreimage _ ≫ D.ι).app _ k)).piece i) := by
    intro h he k
    have h1 : ((ι₀ ≫ h).app _ k).1 =
        (ofInvariant P hP).app _ ((D.fromPreimage _ ≫ D.ι).app _ k) := by
      have := congrArg (fun φ => (ι₀ ≫ φ).app (op ⦋0⦌) k) he
      rw [ι₀_cocone_preimage_comp] at this
      exact this
    exact (iff_of_eq (congrArg PropFam.val (Subtype.ext h1))).trans
      (val_ofInvariant_app P hP _ (h1 ▸ Subtype.property _))
  constructor
  · rintro ⟨h, x, he, hx, hcol⟩ hPM
    obtain ⟨-, hsup⟩ := (PropFam.isColimitCocone_iff h x).1 hcol
    obtain rfl : x = ⟨_, hmem⟩ := Subtype.ext hx
    obtain ⟨k, hk⟩ := hsup (hvalm.2 hPM)
    exact (exists_vertex_preimage_iff P D R hD M m hm).1 ⟨k, (hval h he k).1 hk⟩
  · intro himp
    obtain ⟨h, x, he, hx, hcone⟩ := exists_cocone_preimage_ofInvariant P hP D m
    obtain rfl : x = ⟨_, hmem⟩ := Subtype.ext hx
    refine ⟨h, _, he, rfl, (PropFam.isColimitCocone_iff h _).2 ⟨hcone, fun hv => ?_⟩⟩
    obtain ⟨k, hk⟩ := (exists_vertex_preimage_iff P D R hD M m hm).2 (himp (hvalm.1 hv))
    exact ⟨k, (hval h he k).2 hk⟩

end Over

section Const

variable {C : SSet.{w}} {t : C ⟶ nerve PropFam.{w}} {p : C ⟶ NDelta.{w} n}
  (sq : IsPullback t p PropFam.proj.{w} (NDelta.cut.{w} n))
  (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)
  {J : Type w} [Category.{0} J] (G : J ⥤ (DeltaN.{w} n)ᵒᵖ) (Φ : J ⥤ FrFam.{w} n)

/-- The functor to families of propositions that sends an object `j` to one copy of the
proposition `b` for each cell of the value at `j` of a functor `G` to the opposite of `Δⁿ`. -/
def constFunctor (b : Prop) : J ⥤ PropFam.{w} :=
  G ⋙ PropFam.famFunctor (Φ := DeltaN.cut n) (𝟭 (DeltaN.{w} n)ᵒᵖ) (fun _ _ => b)
    fun _ _ _ _ h => h

/-- The truth value `b` as an algebra with `n` compatible multiplications, restricted along
the nerve of a functor `G` and followed by the projection to truth values, is the nerve of the
functor that sends `j` to one copy of `b` for each cell of `G j`. -/
theorem nerveMap_comp_constAlg_comp (b : Prop) :
    (nerveMap G : nerve J ⟶ NDelta.{w} n) ≫ PropFam.constAlg sq b ≫ t =
      nerveMap (constFunctor G b) :=
  congrArg (fun φ : NDelta.{w} n ⟶ nerve PropFam.{w} => (nerveMap G : nerve J ⟶ NDelta.{w} n) ≫ φ)
    (PropFam.pullMap_comp_fst (Φ := DeltaN.cut n) sq (𝟭 (DeltaN.{w} n)ᵒᵖ) (fun _ _ => b)
      fun _ _ _ _ h => h)

/-- The map of an invariant `P`, restricted along the nerve of a functor `Φ` to families of
pieces, is the nerve of the functor that sends `j` to the propositions `P (Φ j)_i`. -/
theorem nerveMap_comp_ofNerve_comp_ofInvariant :
    nerveMap Φ ≫ ofNerve.{w} n ≫ ofInvariant P hP =
      nerveMap (Φ ⋙ FrFam.invariantFunctor P hP) := by
  rw [ofNerve_comp_ofInvariant]
  rfl

/-- Let `G` be a functor to the opposite of `Δⁿ` and `Φ` a functor to families of pieces with
one member for each cell of the values of `G`, compatibly with the maps of cells.  If every
member of every value of `Φ` has the property `P` exactly when `b` holds, then the map of the
invariant `P` on the values of `Φ` is equivalent, over the nerve of pointed finite sets, to
the truth value `b` as an algebra with `n` compatible multiplications, restricted along `G`. -/
theorem areNaturallyEquivalentOver_constAlg_ofInvariant
    (hΦ : Φ ⋙ FrFam.indexFunctor n = G ⋙ DeltaN.cut n) (b : Prop)
    (h : ∀ j i, P ((Φ.obj j).piece i) ↔ b) :
    AreNaturallyEquivalentOver PropFam.proj.{w}
      ((nerveMap G : nerve J ⟶ NDelta.{w} n) ≫ PropFam.constAlg sq b ≫ t)
      (nerveMap Φ ≫ ofNerve n ≫ ofInvariant P hP) := by
  refine (congrArg₂ (AreNaturallyEquivalentOver PropFam.proj.{w})
    (nerveMap_comp_constAlg_comp sq G b) (nerveMap_comp_ofNerve_comp_ofInvariant P hP Φ)).mpr ?_
  have hobj : ∀ j, (FrFam.indexFunctor n).obj (Φ.obj j) = (DeltaN.cut n).obj (G.obj j) :=
    fun j => Functor.congr_obj hΦ j
  refine areNaturallyEquivalentOver_nerveMap_of_natIso PropFam.index
    (F := constFunctor G b) (G := Φ ⋙ FrFam.invariantFunctor P hP)
    (NatIso.ofComponents (fun j => ⟨⟨eqToHom (hobj j).symm, fun _ _ _ hb => (h j _).2 hb⟩,
      ⟨eqToHom (hobj j), fun _ _ _ hp => (h j _).1 hp⟩,
      PropFam.index_map_injective (by
        change eqToHom (hobj j).symm ≫ eqToHom (hobj j) = 𝟙 _
        rw [eqToHom_trans, eqToHom_refl]),
      PropFam.index_map_injective (by
        change eqToHom (hobj j) ≫ eqToHom (hobj j).symm = 𝟙 _
        rw [eqToHom_trans, eqToHom_refl])⟩) fun {j j'} f => ?_)
    fun j => ⟨(hobj j).symm, rfl⟩
  refine PropFam.index_map_injective ?_
  change (DeltaN.cut n).map (G.map f) ≫ eqToHom (hobj j').symm =
    eqToHom (hobj j).symm ≫ (FrFam.indexFunctor n).map (Φ.map f)
  have h1 := Functor.congr_hom hΦ f
  change (FrFam.indexFunctor n).map (Φ.map f) = _ ≫ (DeltaN.cut n).map (G.map f) ≫ _ at h1
  rw [h1]
  simp

end Const

end FrOp

namespace CubeGrid

/-- The index map of the morphism of families of cubes given by a morphism of grids is the map
of cells. -/
theorem index_cubesMap {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    FrFam.Hom.index ((toCubes n).map f) = Grid.cells.map f :=
  funext fun _ => FrFam.Slot.index_ofOption _ _ fun _ _ => Option.some_ne_none _

/-- The family of cubes of a grid has one cube for each cell, compatibly with the maps of
cells. -/
theorem toCubes_comp_indexFunctor :
    toCubes.{w} n ⋙ FrFam.indexFunctor n =
      ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ⋙ DeltaN.cut n :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (index_cubesMap f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On the grids of boxes in the standard cube, the map of an invariant `P` of pieces is the
truth value `a`, as an algebra with `n` compatible multiplications, as soon as the cube has the
property `P` exactly when `a` holds. -/
theorem areNaturallyEquivalentOver_toCubes_ofInvariant {C : SSet.{w}}
    {t : C ⟶ nerve PropFam.{w}} {p : C ⟶ NDelta.{w} n}
    (sq : IsPullback t p PropFam.proj.{w} (NDelta.cut.{w} n))
    (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R) (a : Prop)
    (h : P (Sum.inl 1) ↔ a) :
    AreNaturallyEquivalentOver PropFam.proj.{w}
      (nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫
        PropFam.constAlg sq a ≫ t)
      (nerveMap (toCubes n) ≫ FrOp.ofNerve n ≫ FrOp.ofInvariant P hP) :=
  FrOp.areNaturallyEquivalentOver_constAlg_ofInvariant sq P hP _ _ toCubes_comp_indexFunctor a
    fun _ _ => h

end CubeGrid

end FactorizationHomology
