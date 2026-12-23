import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.SimplicialSet.Marked
import Mathlib.AlgebraicTopology.SimplicialNerve
/-!
# ∞-preoperads

Marked simplicial sets over the nerve of the category of finite pointed sets, with their simplicial
mapping spaces and products, the ∞-category of ∞-operads, and the categorical pattern on an
∞-operad.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- An *∞-preoperad*: a marked simplicial set `(X, M)` with a map `X → N(Fin∗)` carrying every
marked edge to an inert morphism of `Fin∗`.
See more: Lurie, Higher Algebra, Definition 2.1.4.2.
Catalogue: ht-def-preoperad. -/
structure Preoperad extends Marked.{u} where
  /-- The structure map `X → N(Fin∗)`. -/
  toFin : toSSet ⟶ finPointedNerve.{u}
  marked_inert : ∀ e ∈ marked, FinPointed.inert (toFin.app _ e).down.hom

namespace Preoperad

/-- A morphism of ∞-preoperads: a map of marked simplicial sets over `N(Fin∗)`.
See more: Lurie, Higher Algebra, Definition 2.1.4.2.
Catalogue: ht-def-preoperad. -/
@[ext]
structure Hom (X Y : Preoperad.{u}) where
  /-- The underlying map of marked simplicial sets. -/
  hom : X.toMarked ⟶ Y.toMarked
  w : hom.hom ≫ Y.toFin = X.toFin

/-- The category `POp∞` of ∞-preoperads.
See more: Lurie, Higher Algebra, Definition 2.1.4.2.
Catalogue: ht-def-preoperad. -/
instance : Category Preoperad.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toMarked, Category.id_comp X.toFin⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    show (f.hom.hom ≫ g.hom.hom) ≫ _ = _
    rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The tensoring `X ⊗ K = X × K♯` of `POp∞` over simplicial sets, functorial in `K`: the
structure map is the projection to `X`, and `(e, k)` is marked iff `e` is.
See more: Lurie, Higher Algebra, Remark 2.1.4.4.
Catalogue: ht-con-tensoring-of-preoperads-over-simplicial-sets. -/
def tensor (X : Preoperad.{u}) : SSet.{u} ⥤ Preoperad.{u} where
  obj K :=
    { toMarked := X.toMarked.prod (Marked.sharp K)
      toFin := fst _ _ ≫ X.toFin
      marked_inert := fun e h => X.marked_inert e.1 h.1 }
  map f := ⟨⟨X.toSSet ◁ f, fun _ h => ⟨h.1, (Marked.sharpFunctor.map f).map_marked _ h.2⟩⟩,
    whiskerLeft_fst_assoc _ _ _⟩
  map_id _ := Hom.ext (Marked.Hom.ext (MonoidalCategory.whiskerLeft_id _ _))
  map_comp _ _ := Hom.ext (Marked.Hom.ext (MonoidalCategory.whiskerLeft_comp _ _ _))

/-- The map `X ⊗ K → Y ⊗ K`, `(x, k) ↦ (σ(x, k), k)`, of `σ : X ⊗ K → Y` (composition in `POp∞`).
See more: Lurie, Higher Algebra, Remark 2.1.4.4.
Catalogue: ht-con-tensoring-of-preoperads-over-simplicial-sets. -/
def tensorPair {X Y : Preoperad.{u}} {K : SSet.{u}} (σ : X.tensor.obj K ⟶ Y) :
    X.tensor.obj K ⟶ Y.tensor.obj K :=
  ⟨⟨lift σ.hom.hom (snd _ _), fun _ h => ⟨σ.hom.map_marked _ h, h.2⟩⟩,
    (lift_fst_assoc _ _ _).trans σ.w⟩

/-- The simplicial mapping space `Map(X, Y)`, whose `n`-simplices are the maps `X ⊗ Δⁿ ⟶ Y`.
See more: Lurie, Higher Algebra, Remark 2.1.4.4.
Catalogue: ht-con-tensoring-of-preoperads-over-simplicial-sets. -/
def mapSpace (X Y : Preoperad.{u}) : SSet.{u} := (stdSimplex ⋙ X.tensor).op ⋙ yoneda.obj Y

/-- The simplicial category `POp∞` (Mathlib's `SimplicialCategory`, on the category `POp∞`):
identities are the projections `X ⊗ Δⁿ → X`, `τ ∘ σ` is `X ⊗ Δⁿ → Y ⊗ Δⁿ → Z`,
`(x, s) ↦ τ(σ(x, s), s)`, and `X ⟶ Y` is identified with the vertices of `Map(X, Y)` through
`X ⊗ Δ⁰ ≅ X`, `f ↦ f ∘ pr`.
See more: Lurie, Higher Algebra, Remark 2.1.4.4.
Catalogue: ht-con-tensoring-of-preoperads-over-simplicial-sets. -/
instance instSimplicialCategory : SimplicialCategory Preoperad.{u} where
  Hom := mapSpace
  id X :=
    { app n := ↾fun _ => (⟨⟨fst _ _, fun _ h => h.1⟩, rfl⟩ :
        X.tensor.obj (stdSimplex.obj n.unop) ⟶ X)
      naturality _ _ _ := by ext x; exact Hom.ext (Marked.Hom.ext (by ext; rfl)) }
  comp X Y Z :=
    { app n := ↾fun (στ : (X.tensor.obj (stdSimplex.obj n.unop) ⟶ Y) ×
        (Y.tensor.obj (stdSimplex.obj n.unop) ⟶ Z)) => tensorPair στ.1 ≫ στ.2
      naturality _ _ _ := by ext x; exact Hom.ext (Marked.Hom.ext (by ext; rfl)) }
  id_comp _ _ := by ext n x; exact Hom.ext (Marked.Hom.ext (by ext; rfl))
  comp_id _ _ := by ext n x; exact Hom.ext (Marked.Hom.ext (by ext; rfl))
  assoc _ _ _ _ := by ext n x; exact Hom.ext (Marked.Hom.ext (by ext; rfl))
  homEquiv {X Y} := Equiv.trans
    { toFun f := (⟨⟨fst _ _, fun _ h => h.1⟩, rfl⟩ : X.tensor.obj Δ[0] ⟶ X) ≫ f
      invFun g := (⟨⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _), fun _ h => ⟨h, trivial⟩⟩,
        lift_fst_assoc _ _ _⟩ : X ⟶ X.tensor.obj Δ[0]) ≫ g
      left_inv _ := Hom.ext (Marked.Hom.ext (by ext; rfl))
      right_inv g := Hom.ext (Marked.Hom.ext (by
        ext n ⟨x, t⟩
        exact congrArg (g.hom.hom.app n) (Prod.ext rfl
          (stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm)))) }
    (mapSpace X Y).unitHomEquiv.symm
  homEquiv_id _ := by ext n x; exact Hom.ext (Marked.Hom.ext (by ext; rfl))
  homEquiv_comp _ _ := by ext n x; exact Hom.ext (Marked.Hom.ext (by ext; rfl))

/-- `N(∧) : N(Fin∗) × N(Fin∗) → N(Fin∗)`, the nerve of the smash product `⟨m⟩ ∧ ⟨n⟩ = ⟨mn⟩`.
See more: Lurie, Higher Algebra, Notation 2.2.5.5.
Catalogue: ht-not-product-of-preoperads. -/
def finPointedSmash : finPointedNerve.{u} ⊗ finPointedNerve.{u} ⟶ finPointedNerve.{u} where
  app _ := ↾fun x => ULift.up (x.1.down.prod' x.2.down ⋙ FinPointed.smash)
  naturality _ _ _ := rfl

/-- The product `X ⊙ Y = (X × Y, M × M')` of ∞-preoperads, over `N(Fin∗)` through `N(∧)`.
See more: Lurie, Higher Algebra, Notation 2.2.5.5.
Catalogue: ht-not-product-of-preoperads. -/
def smashProd (X Y : Preoperad.{u}) : Preoperad.{u} where
  toMarked := X.toMarked.prod Y.toMarked
  toFin := (X.toFin ⊗ₘ Y.toFin) ≫ finPointedSmash
  marked_inert e h := by
    have key {a a' b b' : FinPointed} (f : a ⟶ a') (g : b ⟶ b') (hf : FinPointed.inert f)
        (hg : FinPointed.inert g) :
        FinPointed.inert (FinPointed.smash.map (X := (a, b)) (Y := (a', b')) (f, g)) := by
      intro j
      obtain ⟨_ | x, hx, hx'⟩ := hf ((finProdFinEquiv (m := a') (n := b')).symm j).1
      · exact absurd (hx.symm.trans f.hom.map_point) (Option.some_ne_none _)
      obtain ⟨_ | y, hy, hy'⟩ := hg ((finProdFinEquiv (m := a') (n := b')).symm j).2
      · exact absurd (hy.symm.trans g.hom.map_point) (Option.some_ne_none _)
      refine ⟨some (finProdFinEquiv (x, y)), ?_, ?_⟩
      · simp only [FinPointed.smash, FinPointed.ofPartial, InducedCategory.homMk_hom,
          Option.bind_some, Equiv.symm_apply_apply, hx, hy, Option.map_some, Prod.mk.eta]
        exact congrArg some ((finProdFinEquiv (m := a') (n := b')).apply_symm_apply j)
      rintro (_ | k) hk
      · exact (Option.some_ne_none j hk.symm).elim
      let e := finProdFinEquiv (m := a) (n := b)
      change (f.hom.toFun (some (e.symm k).1)).bind (fun c => (g.hom.toFun
        (some (e.symm k).2)).map fun d => finProdFinEquiv (m := a') (n := b') (c, d)) = some j at hk
      rcases hc : f.hom.toFun (some (e.symm k).1) with _ | c
      · rw [hc] at hk; exact (Option.some_ne_none j hk.symm).elim
      rcases hd : g.hom.toFun (some (e.symm k).2) with _ | d
      · rw [hc, hd] at hk; exact (Option.some_ne_none j hk.symm).elim
      rw [hc, hd] at hk
      have hj := Option.some_injective _ hk
      have h := ((finProdFinEquiv (m := a') (n := b')).symm_apply_apply (c, d)).symm.trans
        (congrArg (finProdFinEquiv (m := a') (n := b')).symm hj)
      have h1 := Option.some_injective _
        (hx' (some (e.symm k).1) (hc.trans (congrArg (some ·.1) h)))
      have h2 := Option.some_injective _
        (hy' (some (e.symm k).2) (hd.trans (congrArg (some ·.2) h)))
      rw [← h1, ← h2, Prod.mk.eta]
      exact congrArg some (e.apply_symm_apply k).symm
    exact key _ _ (X.marked_inert _ h.1) (Y.marked_inert _ h.2)

/-- `F : sSet⁺ ⥤ POp∞`: `(X, M)` over the vertex `⟨1⟩`, i.e. composed with
`{⟨1⟩}♭ ↪ N(Fin∗)♭`; the left Quillen functor `Set⁺_Δ ≃ (POp∞)/{⟨1⟩}♭ → POp∞`.
See more: Lurie, Higher Algebra, Remark 2.1.4.10.
See more: Lurie, Higher Algebra, §2.1.4, p. 190, prose.
Catalogue: ht-con-the-induced-marked-model-structure-and-the-adjunction-betwee. -/
def ofMarked : Marked.{u} ⥤ Preoperad.{u} where
  obj M :=
    { M with
      toFin := const (finStarVertex 1)
      marked_inert := fun _ _ k => ⟨some k, rfl, fun _ h => h⟩ }
  map f := ⟨f, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `G : POp∞ ⥤ sSet⁺`, `X ↦ X ×_{N(Fin∗)♭} {⟨1⟩}♭`: the fibre over `⟨1⟩`, an edge marked iff its
image in `X` is; the right adjoint of `ofMarked`.
See more: Lurie, Higher Algebra, Remark 2.1.4.10.
See more: Lurie, Higher Algebra, §2.1.4, p. 190, prose.
Catalogue: ht-con-the-induced-marked-model-structure-and-the-adjunction-betwee. -/
def underlying : Preoperad.{u} ⥤ Marked.{u} where
  obj X := ⟨underlyingCategory X.toFin, {e | (pullback.fst X.toFin _).app _ e ∈ X.marked},
    fun _ h => X.degenerate_subset (degenerate_app_apply h (pullback.fst _ _))⟩
  map {X Y} f := ⟨pullback.lift (pullback.fst _ _ ≫ f.hom.hom) (pullback.snd _ _)
      (by rw [Category.assoc, f.w, pullback.condition]), fun e h => by
    have := congrArg (fun φ => φ.app (op ⦋1⦌) e) (pullback.lift_fst (pullback.fst X.toFin
      (const (X := Δ[0]) (finStarVertex 1)) ≫ f.hom.hom) (pullback.snd _ _)
        (by rw [Category.assoc, f.w, pullback.condition]))
    exact (congrArg (· ∈ Y.marked) this).mpr (f.hom.map_marked _ h)⟩
  map_id _ := Marked.Hom.ext (pullback.hom_ext ((pullback.lift_fst _ _ _).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  map_comp _ _ := Marked.Hom.ext (pullback.hom_ext (by
      show pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]; rfl) (by
      show pullback.lift _ _ _ ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
      simp only [Category.assoc, pullback.lift_snd]))

end Preoperad

/-- A small ∞-operad `O^⊗ → N(Fin∗)`, bundled: the objects of `Op^Δ_∞`.
See more: Lurie, Higher Algebra, §2.1.4, unnumbered.
See more: Lurie, Higher Algebra, §2.1.4, p. 188, prose.
Catalogue: ht-con-the-simplicial-category-of-operads. -/
structure InfinityOperad where
  /-- The total simplicial set `O^⊗`. -/
  toSSet : SSet.{u}
  /-- The structure map `O^⊗ → N(Fin∗)`. -/
  proj : toSSet ⟶ finPointedNerve.{u}
  isInfinityOperad : IsInfinityOperad proj

namespace InfinityOperad

/-- `O^{⊗,♮}`: the ∞-preoperad `(O^⊗, M)`, `M` the inert edges (and the degenerate ones).
See more: Lurie, Higher Algebra, Notation 2.1.4.5.
Catalogue: ht-not-the-preoperad-associated-to-an-operad. -/
def toPreoperad (O : InfinityOperad.{u}) : Preoperad.{u} where
  toSSet := O.toSSet
  marked := {e | IsInertOver O.proj e} ∪ O.toSSet.degenerate 1
  degenerate_subset := Set.subset_union_right
  toFin := O.proj
  marked_inert e := by
    rintro (⟨h, -⟩ | h)
    · exact h
    obtain ⟨m, hm, f, y, hy⟩ := degenerate_app_apply h O.proj
    obtain rfl : m = 0 := by omega
    rw [← hy]
    have key (a : ComposableArrows FinPointed 0) (i j : Fin 1) (φ : i ⟶ j) :
        FinPointed.inert (a.map φ) := by
      obtain rfl : i = j := Subsingleton.elim _ _
      rw [show φ = 𝟙 i from rfl, a.map_id]
      exact fun k => ⟨some k, rfl, fun _ h => h⟩
    exact key y.down _ _ _

/-- The simplicial enrichment of `Op^Δ_∞`: `Map(O, O') = Map_{POp∞}(O^{⊗,♮}, O'^{⊗,♮})`, whose
`n`-simplices are the maps `O^{⊗,♮} × (Δⁿ)♯ → O'^{⊗,♮}` (the tensoring of HA Remark 2.1.4.4), in
place of the printed Kan complex `Alg_O(O')^≃` of maps of ∞-operads (HA p. 188). Its vertices are
the maps `O^⊗ → O'^⊗` over `N(Fin∗)` carrying inert edges to marked edges. Not claimed: that it is
a Kan complex, or isomorphic to `Alg_O(O')^≃` (in the source Kan-ness follows from HA Proposition
2.1.4.6; the isomorphism is not stated on HA pp. 188–189).
See more: Lurie, Higher Algebra, §2.1.4, unnumbered.
See more: Lurie, Higher Algebra, §2.1.4, p. 188, prose.
Catalogue: ht-con-the-simplicial-category-of-operads. -/
instance : EnrichedCategory SSet.{u} InfinityOperad.{u} where
  Hom O O' := Preoperad.mapSpace O.toPreoperad O'.toPreoperad
  id O := eId SSet.{u} O.toPreoperad
  comp O O' O'' := eComp SSet.{u} O.toPreoperad O'.toPreoperad O''.toPreoperad
  id_comp O O' := e_id_comp SSet.{u} O.toPreoperad O'.toPreoperad
  comp_id O O' := e_comp_id SSet.{u} O.toPreoperad O'.toPreoperad
  assoc O₁ O₂ O₃ O₄ := e_assoc SSet.{u} O₁.toPreoperad O₂.toPreoperad O₃.toPreoperad O₄.toPreoperad

/-- The simplicial category `Op^Δ_∞` of small ∞-operads (Mathlib's `ForgetEnrichment`: morphisms
are the vertices of `Map(O, O')`, the maps of ∞-operads).
See more: Lurie, Higher Algebra, §2.1.4, unnumbered.
See more: Lurie, Higher Algebra, §2.1.4, p. 188, prose.
Catalogue: ht-con-the-simplicial-category-of-operads. -/
abbrev SimplicialCat : Type (u + 1) := ForgetEnrichment SSet.{u} InfinityOperad.{u}

/-- `Op∞ = N(Op^Δ_∞)`, the ∞-category of ∞-operads: the homotopy coherent nerve. Its mapping spaces
are `Map_{POp∞}(O^{⊗,♮}, O'^{⊗,♮})`, with the tensoring `X ⊗ K = X × K♯` of HA Remark 2.1.4.4, not
the printed `Alg_O(O')^≃` (HA p. 188); the source makes them Kan complexes through HA Proposition
2.1.4.6, so that `Op∞` is an ∞-category. Not claimed: that they are Kan complexes, or that `Op∞` is
a quasicategory.
See more: Lurie, Higher Algebra, Definition 2.1.4.1.
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 1.10
(Definition 2.1.2.7 and Definition 2.1.4.1 of [Lu2]).
Catalogue: ht-def-category-of-operads. -/
def infinityCategory : SSet.{u + 1} := SimplicialNerve SimplicialCat.{u}

/-- `Z♭ = (Z, I_Z)` for `q : Z → A^⊗`: the edges of `Z` inert over `N(Fin∗)` through `q`
(`IsInertOver (q ≫ p)`) are marked, together with the degenerate ones.
See more: Lurie, Higher Algebra, p. 236, prose (inside the proof of Proposition 2.2.6.20).
Catalogue: ht-con-the-categorical-pattern-p-a-attached-to-an-operad-a. -/
def inertMarking (A : InfinityOperad.{u}) {Z : SSet.{u}} (q : Z ⟶ A.toSSet) : Marked.{u} where
  toSSet := Z
  marked := {e | IsInertOver (q ≫ A.proj) e} ∪ Z.degenerate 1
  degenerate_subset := Set.subset_union_right

/-- The categorical pattern `P(A^⊗) = (M, T, {v_α}_{α ∈ D})` on `A^⊗`: `M` the marked edges of
`A^{⊗,♮}`, `T` all 2-simplices, `D` the diagrams `v : Λ²₀ = (Δ⁰ ⊔ Δ⁰)^◁ → A^⊗`, `A₀ ← A → A₁`,
carrying every edge into `M` whose legs (the edges from the cone point to the two base points)
are inert over a splitting of `⟨n⟩°`: each `i` goes to a non-base point under exactly one leg.
See more: Lurie, Higher Algebra, p. 236, prose (inside the proof of Proposition 2.2.6.20).
Catalogue: ht-con-the-categorical-pattern-p-a-attached-to-an-operad-a. -/
def categoricalPattern (A : InfinityOperad.{u}) : CategoricalPattern A.toSSet where
  markedEdges := A.toPreoperad.marked
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := A.toPreoperad.degenerate_subset
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := {σ : leftCone ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ A.toSSet //
    (∀ e, σ.app _ e ∈ A.toPreoperad.marked) ∧
    let K : SSet.{u} := Δ[0] ⨿ Δ[0]
    let c : (leftCone K) _⦋0⦌ := yonedaEquiv (leftConePoint.app K : Δ[0] ⟶ leftCone K)
    ∃ e₀ e₁ : (leftCone K) _⦋1⦌,
      (leftCone K).δ 1 e₀ = c ∧
      (leftCone K).δ 0 e₀ = yonedaEquiv (X := leftCone K)
        ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ K) ≫ (leftConeIncl.app K : K ⟶ leftCone K)) ∧
      (leftCone K).δ 1 e₁ = c ∧
      (leftCone K).δ 0 e₁ = yonedaEquiv (X := leftCone K)
        ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ K) ≫ (leftConeIncl.app K : K ⟶ leftCone K)) ∧
      IsInertOver A.proj (σ.app _ e₀) ∧ IsInertOver A.proj (σ.app _ e₁) ∧
      ∀ (i₀ : Fin (A.proj.app _ (σ.app _ e₀)).down.left)
        (i₁ : Fin (A.proj.app _ (σ.app _ e₁)).down.left), i₀.val = i₁.val →
        ((A.proj.app _ (σ.app _ e₀)).down.hom.hom.toFun (some i₀)).isSome ≠
          ((A.proj.app _ (σ.app _ e₁)).down.hom.hom.toFun (some i₁)).isSome}
  diagramBase _ := Δ[0] ⨿ Δ[0]
  diagram α := α.1
  diagram_edge_mem α := α.2.1
  diagram_triangle_mem _ _ := trivial

end InfinityOperad

end SSet
