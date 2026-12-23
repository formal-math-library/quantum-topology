import Canon.CategoryTheory.Globular.Basic
import Canon.CategoryTheory.Monad.Monadic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.InducedCategory

universe u₂ v₂

namespace CategoryTheory

open Limits

namespace GlobeCategory

variable {k n : ℕ}

/-- The inclusion `i_k : G_k → G_n` for `k ≤ n`, the identity on dimensions, sources and targets.
The source takes `k < n`; `k = n` is admitted here.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 137, prose
(start of §2.9).
Catalogue: qt-con-induced-monad-on-k-dimensional-globular-sets. -/
def inclusion (h : k ≤ n) : GlobeCategory k ⥤ GlobeCategory n where
  obj j := ⟨j.dim, j.le.trans h⟩
  map {a b} (f : Hom a b) := match f with
    | .id _ => .id _
    | .face lt s => .face lt s
  map_id _ := rfl
  map_comp f g := by cases f <;> cases g <;> rfl

end GlobeCategory

namespace GlobularSet

variable {k n : ℕ}

/-- The restriction `i_k^* : gSet_n → gSet_k`, precomposition with the inclusion `i_k`, for
`k ≤ n` (the source takes `k < n`).
Not claimed: that `i_k^*` is fully faithful, as the source calls it; and its right adjoint
`i_{k,*}`, which is not declared here (Mathlib's
`(GlobeCategory.inclusion h).op.ranAdjunction Type`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 137, prose
(start of §2.9).
Catalogue: qt-con-induced-monad-on-k-dimensional-globular-sets. -/
abbrev restriction (h : k ≤ n) : GlobularSet n ⥤ GlobularSet k :=
  (Functor.whiskeringLeft _ _ Type).obj (GlobeCategory.inclusion h).op

/-- The adjunction `i_{k,!} ⊣ i_k^*`, `i_{k,!}` the left Kan extension along `i_k` (which extends
by empty sets of higher cells).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 137, prose
(start of §2.9).
Catalogue: qt-con-induced-monad-on-k-dimensional-globular-sets. -/
noncomputable abbrev extensionAdjunction (h : k ≤ n) :
    (GlobeCategory.inclusion h).op.lan ⊣ restriction (n := n) h :=
  (GlobeCategory.inclusion h).op.lanAdjunction Type

/-- The monad `T_k = i_k^* T i_{k,!}` on `gSet_k` induced by `T`: the monad of the composite
adjunction `F^T i_{k,!} ⊣ i_k^* U^T`. The source writes the endofunctor `i_k^* T i_{k,!}` only,
for `k < n`; the unit and the multiplication are those of the composite adjunction, and `k = n` is
admitted here.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 137, prose
(start of §2.9).
Catalogue: qt-con-induced-monad-on-k-dimensional-globular-sets. -/
noncomputable def inducedMonad (T : Monad (GlobularSet n)) (h : k ≤ n) : Monad (GlobularSet k) :=
  ((extensionAdjunction h).comp T.adj).toMonad

/-- The canonical transformation `T_k i_k^* → i_k^* T`: `i_k^* T` applied to the counit
`i_{k,!} i_k^* → 1`. The source calls the transformation canonical and does not write it; this is
the reading taken.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.56.
Catalogue: qt-def-monotone-monad-on-globular-sets. -/
noncomputable def inducedMonadComparison (T : Monad (GlobularSet n)) (h : k ≤ n) :
    restriction h ⋙ (inducedMonad T h).toFunctor ⟶ T.toFunctor ⋙ restriction h :=
  Functor.whiskerRight (extensionAdjunction h).counit (T.toFunctor ⋙ restriction h)

/-- `T` is monotone if `T_k i_k^* → i_k^* T` is an isomorphism for every `k < n`. For `n = 0`
there is no such `k` and every monad is monotone.
Not claimed: the source's rephrasing, that the `k`-dimensional part of a free `T`-algebra on
`X` depends only on the `k`-dimensional part of `X`. It is a characterisation, not this
definition.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.56.
Catalogue: qt-def-monotone-monad-on-globular-sets. -/
def IsMonotone (T : Monad (GlobularSet n)) : Prop :=
  ∀ (k : ℕ) (h : k < n), IsIso (inducedMonadComparison T h.le)

/-- A notion of higher structure with forgetful functor `U : D ⥤ gSet_n` is algebraic if `U` is
the right adjoint of a monadic adjunction. This is Mathlib's `MonadicRightAdjoint U` (a left
adjoint `L`, `adj : L ⊣ U` and the comparison `D ⥤ Alg_{UL}` an equivalence), truncated to a
proposition by `Nonempty`; the name is the source's vocabulary. The source says this of
symmetric monoidal bicategories and `n = 2`; here `n` is any dimension and `D : Type u₂` with
`Category.{v₂} D` is any category, so this is wider.
Not claimed: the algebraicity over `gSet_2` that Remark 2.4 asserts.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Remark 2.4.
Catalogue: qt-def-algebraic-notion-of-higher-structure. -/
def IsAlgebraic {D : Type u₂} [Category.{v₂} D] (U : D ⥤ GlobularSet n) : Prop :=
  Nonempty (MonadicRightAdjoint U)

/-- The cell attached by a generator of level `m ≤ n + 1`: `∂C_m → C_m` for `m ≤ n`, and the
collapse `∂C_{n+1} → C_n` for `m = n + 1`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def attachingMap (m : ℕ) (hm : m ≤ n + 1) :
    Σ C : GlobularSet n, boundary m hm ⟶ C :=
  if h : m ≤ n then ⟨cell m h, boundaryInclusion m h⟩
  else ⟨cell n le_rfl, eqToHom (by obtain rfl : m = n + 1 := (by omega); rfl) ≫ collapse n le_rfl⟩

/-- Level-`m` generators on a set `X`: the map `X × ∂C_m → X × C_m` (`C_n` through the collapse
when `m = n + 1`), functorial in `X`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def generators (m : ℕ) (hm : m ≤ n + 1) : Type ⥤ Arrow (GlobularSet n) :=
  Functor.const _ ⋙
    (prod.functor ⋙ Functor.mapArrowFunctor _ _).flip.obj (Arrow.mk (attachingMap m hm).2)

/-- The map `X × B → Y`, `(x, z) ↦ b x z`, of a family `b : X → gSet_n(B, Y)`; with
`X = gSet_n(B, Y)` and `b = id` it is the evaluation map.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def uncurry {X : Type} {B Y : GlobularSet n} (b : X → (B ⟶ Y)) :
    (Functor.const _).obj X ⨯ B ⟶ Y where
  app j := TypeCat.ofHom fun w =>
    (b ((prod.fst : _ ⨯ B ⟶ _).app j w)).app j ((prod.snd : _ ⨯ B ⟶ B).app j w)
  naturality j j' f := by
    ext w
    have h₁ := NatTrans.naturality_apply (prod.fst : (Functor.const _).obj X ⨯ B ⟶ _) f w
    have h₂ := NatTrans.naturality_apply (prod.snd : (Functor.const _).obj X ⨯ B ⟶ B) f w
    exact (congrArg₂ (fun x z => (b x).app j' z) h₁ h₂).trans (NatTrans.naturality_apply (b _) f _)

/-- `uncurry` against `X × B → X' × B'`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
theorem prod_map_uncurry {X X' : Type} {B B' Y : GlobularSet n} (g : X ⟶ X') (a : B ⟶ B')
    (b : X' → (B' ⟶ Y)) : prod.map ((Functor.const _).map g) a ≫ uncurry b =
      uncurry fun x => a ≫ b (g x) := by
  ext j w
  have h₁ := ConcreteCategory.congr_hom (congr_app (prod.map_fst ((Functor.const _).map g) a) j) w
  have h₂ := ConcreteCategory.congr_hom (congr_app (prod.map_snd ((Functor.const _).map g) a) j) w
  simp only [NatTrans.comp_app, types_comp_apply] at h₁ h₂
  exact congrArg₂ (fun x z => (b x).app j z) h₁ h₂

/-- A level of the construction of computads: a category of computads, the functor `F` sending
a computad to the `T`-algebra it presents, the functor `V : Alg_T → Comp^T` and the counit
`ε : F V → 1`. The source's levels are the values of `computadStage`.
Not claimed: the structure has no axioms, so any category with two such functors and such a
transformation is a term of it. In particular `F ⊣ V` is not a field; the adjointness is
qt-prop-well-definedness-of-the-computad-adjunction.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
structure ComputadStage (T : Monad (GlobularSet n)) where
  /-- The computads of this level. -/
  Obj : Type 1
  /-- The morphisms of computads. -/
  [category : Category.{0} Obj]
  /-- The `T`-algebra presented by a computad. -/
  present : Obj ⥤ T.Algebra
  /-- The functor `V` from `T`-algebras to computads. -/
  forget : T.Algebra ⥤ Obj
  /-- The counit `ε : F V → 1`. -/
  counit : forget ⋙ present ⟶ 𝟭 T.Algebra

attribute [instance] ComputadStage.category

namespace ComputadStage

variable {T : Monad (GlobularSet n)}

/-- The `(-1)`-computads: one object and one morphism, presenting the initial `T`-algebra. `V`
is the constant functor and `ε_A` is the map from the initial algebra to `A`; the source does not
write these two.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def initial (T : Monad (GlobularSet n)) [HasInitial T.Algebra] :
    ComputadStage T where
  Obj := InducedCategory (Discrete PUnit.{1}) fun _ : PUnit.{2} => ⟨PUnit.unit⟩
  present := (Functor.const _).obj (⊥_ T.Algebra)
  forget := (Functor.const _).obj PUnit.unit
  counit := { app A := initial.to A, naturality _ _ _ := initial.hom_ext _ _ }

section next

variable [HasPushouts T.Algebra] (S : ComputadStage T) (m : ℕ) (hm : m ≤ n + 1)

/-- The functor `F` of the next level: an `m`-computad is `(C, X, x)` with `C` an
`(m-1)`-computad, `X` a set and `x : X × ∂C_m → U F C` (an object of a comma category, whose
morphisms are the commuting squares); it presents the pushout `F C ⊔_{T(X × ∂C_m)} T(X × C_m)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def nextPresent :
    Comma (generators m hm ⋙ Arrow.leftFunc) (S.present ⋙ T.forget) ⥤ T.Algebra where
  obj D := pushout ((T.adj.homEquiv _ _).symm D.hom) (T.free.map ((generators m hm).obj D.left).hom)
  map {D D'} φ := pushout.map _ _ _ _ (S.present.map φ.right)
    (T.free.map ((generators m hm).map φ.left).right)
    (T.free.map ((generators m hm ⋙ Arrow.leftFunc).map φ.left))
    (by rw [← T.adj.homEquiv_naturality_left_symm, ← T.adj.homEquiv_naturality_right_symm]
        exact congrArg _ φ.w.symm)
    (by have h := congrArg T.free.map (Arrow.w ((generators m hm).map φ.left))
        simp only [Functor.map_comp] at h
        exact h.symm)
  map_id _ := pushout.hom_ext
    (by simp only [Functor.comp_obj, Comma.id_right, Functor.map_id, Comma.id_left,
          Arrow.id_right, Functor.comp_map, pushout.map_id, Category.comp_id])
    (by simp only [Functor.comp_obj, Comma.id_right, Functor.map_id, Comma.id_left,
          Arrow.id_right, Functor.comp_map, pushout.map_id, Category.comp_id])
  map_comp _ _ := by
    refine Eq.trans ?_ (pushout.map_comp _ _ _ _ _ _ _ _ _ _).symm
    congr 1
    · simp only [Comma.comp_right, Functor.map_comp]
    · simp only [Comma.comp_left, Functor.map_comp, Arrow.comp_right]
    · simp only [Functor.comp_obj, Comma.comp_left, Functor.comp_map, Functor.map_comp]

/-- The generators `X_A` of `V A` at the next level: the pullback of
`gSet_n(C_m, UA) → gSet_n(∂C_m, UA) ← gSet_n(∂C_m, U F V A)` (restriction along `∂C_m → C_m`,
and composition with `U ε_A`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
def nextGenerators (A : T.Algebra) : Type :=
  { p : ((attachingMap m hm).1 ⟶ A.A) × (boundary m hm ⟶ (S.present.obj (S.forget.obj A)).A) //
    (attachingMap m hm).2 ≫ p.1 = p.2 ≫ (S.counit.app A).f }

/-- The functor `V` of the next level. In the source's indexing, with `F_{m-1}` and `V_{m-1}` the
`present` and `forget` of `S`: `V_m A = (V_{m-1} A, X_A, x_A)`, where `X_A` is `nextGenerators`
and `x_A : X_A × ∂C_m → U F_{m-1} V_{m-1} A` is the evaluation of the second component.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def nextForget :
    T.Algebra ⥤ Comma (generators m hm ⋙ Arrow.leftFunc) (S.present ⋙ T.forget) where
  obj A := ⟨nextGenerators S m hm A, S.forget.obj A, uncurry fun p => p.1.2⟩
  map {A A'} f :=
    { left := TypeCat.ofHom fun (p : nextGenerators S m hm A) =>
        (⟨(p.1.1 ≫ f.f, p.1.2 ≫ (S.present.map (S.forget.map f)).f), by
          rw [← Category.assoc, p.2, Category.assoc, Category.assoc, ← Monad.Algebra.comp_f,
            ← Monad.Algebra.comp_f]
          exact congrArg (fun g => p.1.2 ≫ Monad.Algebra.Hom.f g) (S.counit.naturality f).symm⟩ :
          nextGenerators S m hm A')
      right := S.forget.map f
      w := (prod_map_uncurry _ (𝟙 _) fun (p : nextGenerators S m hm A') => p.1.2).trans
        (congrArg uncurry (funext fun _ => Category.id_comp _)) }
  map_id A := Comma.hom_ext _ _ (by
      ext (p : nextGenerators S m hm A)
      refine Subtype.ext (Prod.ext (Category.comp_id p.1.1) ?_)
      change p.1.2 ≫ (S.present.map (S.forget.map (𝟙 A))).f = p.1.2
      rw [Functor.map_id, Functor.map_id, Monad.Algebra.id_f, Category.comp_id])
    (S.forget.map_id A)
  map_comp {A _ _} f g := Comma.hom_ext _ _ (by
      ext (p : nextGenerators S m hm A)
      refine Subtype.ext (Prod.ext (Category.assoc p.1.1 _ _).symm ?_)
      change p.1.2 ≫ (S.present.map (S.forget.map (f ≫ g))).f = _
      rw [Functor.map_comp, Functor.map_comp, Monad.Algebra.comp_f]
      exact (Category.assoc _ _ _).symm)
    (S.forget.map_comp f g)

/-- The counit `ε_m : F_m V_m → 1` of the next level. In the source's indexing, with `F_{m-1}`,
`V_{m-1}`, `ε_{m-1}` those of `S`: on the pushout
`F_m V_m A = F_{m-1} V_{m-1} A ⊔_{T(X_A × ∂C_m)} T(X_A × C_m)` it is `ε_{m-1}` on the first
leg and the adjunct of the evaluation of the first component on the second. The source writes
this map in the proof of Proposition 2.38 (p. 132).
Not claimed: that it is the counit of an adjunction `F_m ⊣ V_m`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def nextCounit : nextForget S m hm ⋙ nextPresent S m hm ⟶ 𝟭 T.Algebra where
  app A := pushout.desc (S.counit.app A)
    ((T.adj.homEquiv _ _).symm (uncurry fun (p : nextGenerators S m hm A) => p.1.1)) (by
      refine (T.adj.homEquiv_naturality_right_symm _ _).symm.trans (Eq.trans (congrArg _ ?_)
        (T.adj.homEquiv_naturality_left_symm _ _))
      exact (congrArg uncurry (funext fun (p : nextGenerators S m hm A) => p.2.symm)).trans
        (prod_map_uncurry (𝟙 (nextGenerators S m hm A)) (attachingMap m hm).2 fun p => p.1.1).symm)
  naturality A A' f := by
    refine pushout.hom_ext ?_ ?_
    · simp only [Functor.comp_map, Functor.id_map, nextPresent, pushout.inl_desc_assoc,
        Category.assoc]
      erw [pushout.inl_desc, pushout.inl_desc_assoc]
      exact S.counit.naturality f
    · simp only [Functor.comp_map, Functor.id_map, nextPresent, pushout.inr_desc_assoc,
        Category.assoc]
      erw [pushout.inr_desc, pushout.inr_desc_assoc]
      have H₀ : prod.map ((Functor.const _).map ((nextForget S m hm).map f).left)
          (𝟙 (attachingMap m hm).1) ≫ uncurry (fun p : nextGenerators S m hm A' => p.1.1) =
          uncurry (fun p : nextGenerators S m hm A => p.1.1) ≫ f.f :=
        (prod_map_uncurry _ _ _).trans (congrArg uncurry (funext fun _ => Category.id_comp _))
      have H : ((generators m hm).map ((nextForget S m hm).map f).left).right ≫
          uncurry (fun p : nextGenerators S m hm A' => p.1.1) =
          uncurry (fun p : nextGenerators S m hm A => p.1.1) ≫ T.forget.map f := H₀
      have h₁ := T.adj.homEquiv_naturality_left_symm
        ((generators m hm).map ((nextForget S m hm).map f).left).right
        (uncurry (fun p : nextGenerators S m hm A' => p.1.1) : _ ⟶ T.forget.obj A')
      have h₂ := T.adj.homEquiv_naturality_right_symm
        (uncurry (fun p : nextGenerators S m hm A => p.1.1) : _ ⟶ T.forget.obj A) f
      exact h₁.symm.trans ((congrArg (T.adj.homEquiv _ A').symm H).trans h₂)

/-- The next level of the construction, from `nextPresent`, `nextForget` and `nextCounit`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def next : ComputadStage T where
  Obj := Comma (generators m hm ⋙ Arrow.leftFunc) (S.present ⋙ T.forget)
  present := nextPresent S m hm
  forget := nextForget S m hm
  counit := nextCounit S m hm

end next

end ComputadStage

variable (T : Monad (GlobularSet n)) [HasInitial T.Algebra] [HasPushouts T.Algebra]

/-- The levels of the construction: level `m + 1` holds the `m`-computads, for `m ≤ n + 1`, and
level `0` the `(-1)`-computads. `T` is any monad on `gSet_n` whose algebras have an initial object
and pushouts; the source takes `T` finitary, which gives both, so this is wider.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
noncomputable def computadStage : (m : ℕ) → m ≤ n + 2 → ComputadStage T
  | 0, _ => ComputadStage.initial T
  | m + 1, hm => (computadStage m (by omega)).next m (by omega)

/-- The category `Comp^T_k` of `k`-computads with respect to `T`, `k ≤ n + 1`; the functor
`F_k : Comp^T_k → Alg_T` is `(computadStage T (k + 1) _).present`, and `V_k`, `ε_k` are its
`forget` and `counit`. The `(-1)`-computads are `(computadStage T 0 _).Obj`. `T` is any monad
whose algebras have an initial object and pushouts; the source takes `T` finitary.
Not claimed: the adjunction `F_k ⊣ V_k` of Proposition 2.38, which is
qt-prop-well-definedness-of-the-computad-adjunction.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.7,
p. 131-132, prose.
Catalogue: qt-con-computad. -/
abbrev Computad (k : ℕ) (hk : k ≤ n + 1) : Type 1 := (computadStage T (k + 1) (by omega)).Obj

/-- A `T`-algebra is computadic if it is presented, up to isomorphism, by an `(n+1)`-computad: it
lies in the essential image of `F_{n+1}`. The source prints the index as `k + 1`, just after
extending the construction to `k = n + 1`, and says image; the index is read as `n + 1` and the
image as the essential image, `F_{n+1}` being defined through chosen pushouts. `T` is any monad
whose algebras have an initial object and pushouts; the source takes `T` finitary.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 132, prose.
Catalogue: qt-def-computadic-t-algebra. -/
def IsComputadic (A : T.Algebra) : Prop :=
  ∃ D : Computad T (n + 1) le_rfl, Nonempty ((computadStage T (n + 2) le_rfl).present.obj D ≅ A)

end GlobularSet

end CategoryTheory
