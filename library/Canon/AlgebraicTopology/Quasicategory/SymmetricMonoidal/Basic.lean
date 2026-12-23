import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic

/-!
# Symmetric monoidal ∞-categories

A symmetric monoidal ∞-category is an ∞-operad that is a cocartesian fibration over the nerve of the
finite pointed sets. Associative algebras are the maps of ∞-operads from the associative ∞-operad.
Every ∞-operad has a symmetric monoidal envelope.

## Main definitions

* `SSet.IsSymmetricMonoidalInfinityCategory`
* `SSet.symmetricMonoidalEnvelope`: the envelope of an ∞-operad, with its structure map `proj` and
  the inclusion `incl` of the operad.
* `SSet.assNerve`, `SSet.IsAssociativeAlgebra`, `SSet.algE₁`: the associative ∞-operad and its
  algebras.
* `SSet.TensorFunctor`, `SSet.IsStablySymmetricMonoidal`: the tensor product as a functor of two
  variables, and the stable ∞-categories in which it is exact in each of them.
* `SSet.IsLocalizationAt`: localizations of ∞-categories.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory

/-- The objects `⟨n⟩`, `n ≥ 0`, of the category `Assoc^⊗` of finite sets with linearly ordered
fibres, whose nerve is the associative ∞-operad: the natural numbers. -/
def Assoc : Type := ℕ

/-- A morphism `⟨m⟩ → ⟨n⟩` of `Assoc^⊗`: a based map `α` with, for each place `j` of `⟨n⟩`, a
linear order of the fibre `α⁻¹ {j}`, recorded as the list of the fibre in increasing order. The
lists are the same as linear orders of the fibres
(`CategoryTheory.Ass.Hom.existsUnique_linearOrder`,
`CategoryTheory.Ass.Hom.existsUnique_of_linearOrder`), and composites have the lexicographic order
(`CategoryTheory.Ass.Hom.pair_sublist_comp_iff`).

Convention: the morphism part of the operad's category of operators `Assoc^⊗`, which determines it: over the fold `⟨j⟩ → ⟨1⟩` the `j!` orders of the letters are `M(j) = Σ_j` (one point for `j = 0`); unit, `γ` and right action are identity and composition in `CategoryTheory.Assoc.category`.

See more: lurie-ha p.455 -/
@[ext] structure Ass.Hom (m n : ℕ) where
  /-- The based map `α`. -/
  toFinPointed : FinPointed.of m ⟶ FinPointed.of n
  /-- The fibre `α⁻¹ {j}`, listed in increasing order. -/
  fibre : Fin n → List (Fin m)
  /-- The lists have no repetitions. -/
  nodup (j : Fin n) : (fibre j).Nodup
  /-- The list of `j` consists of the elements of `α⁻¹ {j}`. -/
  mem_fibre (i : Fin m) (j : Fin n) : i ∈ fibre j ↔ toFinPointed.hom.toFun (some i) = some j

instance Assoc.category : Category Assoc where
  Hom m n := Ass.Hom m n
  id n := ⟨𝟙 _, fun j => [j], fun _ => List.nodup_singleton _, fun i j => by
    simp only [List.mem_singleton]
    exact ⟨fun h => h ▸ rfl, fun h => Option.some_injective _ h⟩⟩
  comp f g := ⟨f.toFinPointed ≫ g.toFinPointed, fun k => (g.fibre k).flatMap f.fibre,
    fun k => List.nodup_flatMap.2 ⟨fun j _ => f.nodup j, (g.nodup k).imp fun hab i h₁ h₂ =>
      hab (Option.some_injective _
        (((f.mem_fibre i _).1 h₁).symm.trans ((f.mem_fibre i _).1 h₂)))⟩,
    fun i k => by
      simp only [List.mem_flatMap, f.mem_fibre, g.mem_fibre]
      change _ ↔ g.toFinPointed.hom.toFun (f.toFinPointed.hom.toFun (some i)) = some k
      constructor
      · rintro ⟨j, hj, hi⟩; rw [hi, hj]
      · intro h
        cases hf : f.toFinPointed.hom.toFun (some i) with
        | none =>
          rw [hf] at h
          exact absurd (g.toFinPointed.hom.map_point.symm.trans h)
            (by simp only [reduceCtorEq, not_false_eq_true])
        | some j => exact ⟨j, by rwa [hf] at h, rfl⟩⟩
  id_comp f := Ass.Hom.ext (Category.id_comp _) (funext fun _ => List.flatMap_singleton' _)
  comp_id f := Ass.Hom.ext (Category.comp_id _) (funext fun _ => List.flatMap_singleton _ _)
  assoc f g h := Ass.Hom.ext (Category.assoc _ _ _) (funext fun _ => List.flatMap_assoc.symm)

/-- The functor from `Assoc^⊗` to the finite pointed sets that forgets the orders of the fibres. -/
def Ass.toFinPointed : Assoc ⥤ FinPointed where
  obj n := FinPointed.of n
  map f := Ass.Hom.toFinPointed f

end CategoryTheory

namespace SSet

variable {O C : SSet.{u}}

/-- A *symmetric monoidal ∞-category* is an ∞-operad `O` whose map `p` to the nerve of the finite
pointed sets is a cocartesian fibration. -/
def IsSymmetricMonoidalInfinityCategory (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsCocartesianFibration p ∧ IsInfinityOperad p






/-- The source (`i = 0`) or the target (`i = 1`) of the arrows in a simplicial set. -/
def evalArrow (X : SSet.{u}) (i : Fin 2) : (ihom Δ[1]).obj X ⟶ X :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X

/-- The symmetric monoidal envelope of an ∞-operad `O`. Its objects are the objects of `O` with an
active morphism of finite pointed sets out of the set below them. -/
def symmetricMonoidalEnvelope (p : O ⟶ finPointedNerve.{u}) : SSet.{u} :=
  pullback p ((activeArrowCategory (𝟙 finPointedNerve.{u})).ι ≫ evalArrow _ 0)

/-- The structure map of the envelope, which takes the targets of the active morphisms. -/
def symmetricMonoidalEnvelope.proj (p : O ⟶ finPointedNerve.{u}) :
    symmetricMonoidalEnvelope p ⟶ finPointedNerve.{u} :=
  pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1

/-- The identity arrows in a simplicial set. -/
def constArrow (X : SSet.{u}) : X ⟶ (ihom Δ[1]).obj X := curry (snd _ _)

/-- The inclusion of an ∞-operad in its envelope, whose active morphisms are identities. -/
def symmetricMonoidalEnvelope.incl (p : O ⟶ finPointedNerve.{u}) :
    O ⟶ symmetricMonoidalEnvelope p :=
  have ev (i : Fin 2) : constArrow finPointedNerve.{u} ≫ evalArrow _ i = 𝟙 _ := by
    rw [evalArrow, comp_lift_assoc,
      show lift (constArrow _ ≫ const (stdSimplex.obj₀Equiv.symm i)) (constArrow _ ≫ 𝟙 _) =
        lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        (Δ[1] ◁ constArrow _) by
          simp only [constArrow, Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, comp_const,
            Category.comp_id, lift_whiskerLeft, Category.id_comp],
      Category.assoc, constArrow,
      whiskerLeft_curry_ihom_ev_app, lift_snd]
  pullback.lift (𝟙 O) (Subcomplex.lift (B := activeArrowCategory (𝟙 finPointedNerve.{u}))
    (p ≫ constArrow _) (by
      refine le_sSup fun s ⟨x, hx⟩ => ?_
      subst hx
      have he (y : finPointedNerve.{u} _⦋0⦌) :
          edgeOfArrowVertex ((constArrow _).app _ y) = finPointedNerve.σ 0 y := by
        rw [edgeOfArrowVertex, ← yonedaEquiv_symm_comp, constArrow, uncurry_natural_left,
          uncurry_curry]
        simp only [whiskerLeft_snd, lift_snd_assoc]
        rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.map (SimplexCategory.σ 0)), SSet.yonedaEquiv_symm_naturality_left,
          Equiv.apply_symm_apply]
        rfl
      show IsActiveOver _ (edgeOfArrowVertex ((constArrow _).app _ (p.app _ x)))
      rw [he]
      change FinPointed.IsActive ((finPointedNerve.σ 0 (p.app _ x)).down.hom)
      rw [show (finPointedNerve.σ 0 (p.app _ x)).down.hom = 𝟙 _ from (p.app _ x).down.map_id _]
      exact fun _ h => h))
    (by
      rw [Category.id_comp]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      change p = (p ≫ constArrow _) ≫ evalArrow _ 0
      rw [Category.assoc, ev, Category.comp_id])

/-- The associative ∞-operad `Assoc^⊗`, the nerve of the category of finite pointed sets and based
maps with linearly ordered fibres.  By `LinearOrderings.exists_iso_assNerve` it is the nerve of the
category of operators of the associative operad, the coloured operad with one colour whose
operations are the linear orderings.
See more: lurie-ha p.455 -/
abbrev assNerve : SSet.{u} := uliftFunctor.obj (nerve Assoc)

/-- The structure map `Assoc^⊗ → N(Fin∗)` of the associative ∞-operad, which forgets the orders
of the fibres.  By `LinearOrderings.exists_iso_assNerve` it is the projection of the category of
operators of the associative operad to the finite pointed sets.
See more: lurie-ha p.455 -/
def assProj : assNerve.{u} ⟶ finPointedNerve.{u} := uliftFunctor.map (nerveMap Ass.toFinPointed)

/-- An associative algebra object of an ∞-operad `C`: a map `A` from the associative ∞-operad to `C`
over the finite pointed sets that takes inert edges to inert edges. -/
def IsAssociativeAlgebra (q : C ⟶ finPointedNerve.{u}) (A : assNerve.{u} ⟶ C) : Prop :=
  A ≫ q = assProj ∧ ∀ e, IsInertOver assProj e → IsInertOver q (A.app _ e)

/-- The ∞-category of the associative algebra objects of `C`, a full subcategory of the maps from
the associative ∞-operad to `C` over the finite pointed sets. -/
def algE₁ (q : C ⟶ finPointedNerve.{u}) : SSet.{u} :=
  (fullSubcomplex (fiber ((ihom assNerve.{u}).map q)
    (yonedaEquiv (curry (fst _ _ ≫ assProj)))) fun v =>
      IsAssociativeAlgebra q (homOfVertex ((pullback.fst ((ihom assNerve.{u}).map q)
        (const (X := Δ[0]) (yonedaEquiv (curry (fst _ _ ≫ assProj))))).app _ v))).toSSet

/-- The inclusion of the underlying ∞-category, the fibre of `O` over `⟨1⟩`. -/
abbrev underlyingι (p : O ⟶ finPointedNerve.{u}) : underlyingCategory p ⟶ O :=
  pullback.fst p (const (X := Δ[0]) (finStarVertex.{u} 1))

/-- The homotopy `H` from `F₀` to `F₁` transports the objects of the family `F₀` along the edge `g`
of the base: it lies over `g` and its components are cocartesian edges. -/
def IsCocartesianTransport {A : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (g : finPointedNerve.{u} _⦋1⦌) (F₀ F₁ : A ⟶ O) (H : A ⊗ Δ[1] ⟶ O) : Prop :=
  lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = F₀ ∧
    lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = F₁ ∧
    H ≫ p = snd _ _ ≫ yonedaEquiv.symm g ∧
    ∀ a : A _⦋0⦌, IsCocartesianEdge p (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))

/-- The tensor product of a symmetric monoidal ∞-category as a functor of two variables: two objects
give an object over `⟨2⟩`, which is transported along the fold `⟨2⟩ → ⟨1⟩`. -/
structure TensorFunctor (p : O ⟶ finPointedNerve.{u}) where
  /-- The object over `⟨2⟩` with two given components. -/
  pair : underlyingCategory p ⊗ underlyingCategory p ⟶ O
  /-- The tensor product of two objects. -/
  tensor : underlyingCategory p ⊗ underlyingCategory p ⟶ underlyingCategory p
  /-- The first component of the pair. -/
  transport_fst : ∃ H, IsCocartesianTransport p (finStarEdge (FinPointed.proj 2 0)) pair
    (fst _ _ ≫ underlyingι p) H
  /-- The second component of the pair. -/
  transport_snd : ∃ H, IsCocartesianTransport p (finStarEdge (FinPointed.proj 2 1)) pair
    (snd _ _ ≫ underlyingι p) H
  /-- The tensor product is the transport of the pair along the fold. -/
  transport_tensor : ∃ H, IsCocartesianTransport p
    (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)) pair
    (tensor ≫ underlyingι p) H

/-- A functor of stable ∞-categories is *exact* if it preserves zero objects and pushout squares. -/
def IsExactFunctor {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  (∀ z, IsZeroVertex X z → IsZeroVertex Y (F.app _ z)) ∧
    ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
      ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      IsPushoutSquare τ₁ τ₂ → IsPushoutSquare (τ₁.map F) (τ₂.map F)

/-- A stably symmetric monoidal stable ∞-category: a symmetric monoidal ∞-category whose underlying
∞-category is stable and whose tensor product is exact in each of its two arguments separately. The
choice of the tensor functor makes no difference
(`Supplements.StablyMonoidal.isStablySymmetricMonoidal_iff_forall`).

See more: nikolaus-scholze-tc p.19
Convention: the tensor product is any functor of two variables obtained from the cocartesian fibration over `N(Fin∗)` by transporting pairs along the fold `⟨2⟩ → ⟨1⟩`; exact means preserving zero objects and pushout squares. -/
def IsStablySymmetricMonoidal (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧ IsStableCategory (underlyingCategory p) ∧
    ∃ T : TensorFunctor p, ∀ y, IsExactFunctor (lift (𝟙 _) (const y) ≫ T.tensor) ∧
      IsExactFunctor (lift (const y) (𝟙 _) ≫ T.tensor)

/-- For a class `W` of edges of the underlying ∞-category, the edges `e` of the fibre over some
`⟨n⟩` whose `n` components all lie in `W`. -/
def IsTensorWeakEquivalence (p : O ⟶ finPointedNerve.{u})
    (W : (underlyingCategory p) _⦋1⦌ → Prop) (e : O _⦋1⦌) : Prop :=
  ∃ n : ℕ, p.app _ e = finStarEdge (𝟙 (FinPointed.of n)) ∧ ∀ i : Fin n,
    ∃ (c c' : O _⦋1⦌) (w : (underlyingCategory p) _⦋1⦌) (σ σ' : O _⦋2⦌),
      IsCocartesianEdge p c ∧ IsCocartesianEdge p c' ∧
      p.app _ c = finStarEdge (FinPointed.proj n i) ∧
      p.app _ c' = finStarEdge (FinPointed.proj n i) ∧ W w ∧ O.δ 2 σ = e ∧
      O.δ 0 σ = c' ∧
      O.δ 2 σ' = c ∧ O.δ 0 σ' = (underlyingι p).app _ w ∧ O.δ 1 σ = O.δ 1 σ'

/-- The map `i : X ⟶ L` is a localization of `X` at the edges `S`: it inverts `S`, and for every
∞-category `E` the functors `L ⟶ E` are, up to isomorphism, the functors `X ⟶ E` that invert `S`,
with the same morphisms in the homotopy categories. -/
def IsLocalizationAt {X L : SSet.{u}} (S : X _⦋1⦌ → Prop) (i : X ⟶ L) : Prop :=
  (∀ e, S e → L.IsInvertibleEdge (i.app _ e)) ∧ ∀ E : SSet.{u}, E.Quasicategory →
    (hoFunctor.map ((pre i).app E)).toFunctor.Full ∧
    (hoFunctor.map ((pre i).app E)).toFunctor.Faithful ∧
    ∀ G : ((ihom X).obj E) _⦋0⦌,
      (hoFunctor.map ((pre i).app E)).toFunctor.essImage (hoObj G) ↔
      ∀ e, S e → E.IsInvertibleEdge ((homOfVertex G).app _ e)

end SSet
