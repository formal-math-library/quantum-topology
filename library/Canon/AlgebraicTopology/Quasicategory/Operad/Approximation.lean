import Canon.AlgebraicTopology.Operad.Generalized
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Homotopy.Contractible

/-!
# Approximations to ∞-operads

An approximation to an ∞-operad is a map from another ∞-category that has enough inert and active
lifts for algebras to be computed on it. Besides approximations this file has the ∞-operad `C^⨿` of
finite families of objects of an ∞-category, and the ∞-category of ∞-categories with a class of weak
equivalences.

## Main definitions

* `SSet.IsApproximation`, `SSet.IsWeakApproximation`
* `SSet.coproductOperad`: the ∞-operad `C^⨿`.
* `SSet.IsAlphaGood`: edges that stay locally cocartesian after transport.
* `SSet.System`, `SSet.quasicategoryOfWCat`: classes of weak equivalences, and the ∞-category of
  ∞-categories with such a class.
-/

universe u v

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- A finite pointed set `⟨n⟩` with a chosen element other than the base point. -/
structure FinPointed.Marked : Type where
  /-- The number `n`. -/
  card : ℕ
  /-- The chosen element. -/
  pt : Fin card

instance : Category FinPointed.Marked where
  Hom a b := {f : FinPointed.of a.card ⟶ FinPointed.of b.card //
    f.hom.toFun (some a.pt) = some b.pt}
  id _ := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    change g.1.hom.toFun (f.1.hom.toFun _) = _
    rw [f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor that forgets the chosen element. -/
def FinPointed.markedProj : FinPointed.Marked ⥤ FinPointed where
  obj a := FinPointed.of a.card
  map f := f.1

/-- A finite family of objects of `J`. A morphism of families is a partial map of their indices with
a morphism of `J` at each index where it is defined. -/
structure Amalg (J : Type u) where
  /-- The number of members. -/
  len : ℕ
  /-- The members. -/
  obj : Fin len → J

instance (J : Type u) [Category.{v} J] : Category (Amalg J) where
  Hom I K := ∀ i : Fin I.len, Option (Σ j : Fin K.len, I.obj i ⟶ K.obj j)
  id I i := some ⟨i, 𝟙 _⟩
  comp f g i := (f i).bind fun a => (g a.1).map fun b => ⟨b.1, a.2 ≫ b.2⟩
  id_comp g := funext fun i => by
    change Option.map _ (g i) = g i
    rcases g i with _ | ⟨j, b⟩ <;>
      simp only [Category.id_comp, Sigma.eta, Option.map_none, Option.map_some]
  comp_id f := funext fun i => by
    rcases f i with _ | ⟨j, b⟩ <;>
      simp only [Option.map_some, Category.comp_id, Sigma.eta, Option.bind_fun_some]
  assoc f g h := funext fun i => by
    change Option.bind (Option.bind (f i) _) _ = Option.bind (f i) _
    rcases f i with _ | ⟨j, a⟩
    · rfl
    change Option.bind (Option.map _ (g j)) _ = Option.map _ (Option.bind (g j) _)
    rcases g j with _ | ⟨k, b⟩
    · rfl
    change Option.map _ (h k) = Option.map _ (Option.map _ (h k))
    rcases h k with _ | ⟨l, c⟩ <;> simp only [Category.assoc, Option.map_none, Option.map_some]

/-- The functor that takes a family to the pointed set of its indices. -/
def Amalg.proj (J : Type u) [Category.{v} J] : Amalg J ⥤ FinPointed where
  obj K := FinPointed.of K.len
  map f := FinPointed.ofPartial fun i => (f i).map Sigma.fst
  map_id K := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x <;> rfl
  map_comp {A B D} f g := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · rfl
    change Option.map _ (Option.bind (f x) _) = Option.bind (Option.map _ (f x)) _
    rcases f x with _ | ⟨j, b⟩
    · rfl
    change Option.map _ (Option.map _ (g j)) = Option.map _ (g j)
    rcases g j with _ | ⟨k, c⟩ <;> rfl

/-- The functor that takes a finite family of finite pointed sets to their wedge. -/
def FinPointed.sumFunctor : Amalg FinPointed ⥤ FinPointed where
  obj K := FinPointed.of (∑ i, (K.obj i : ℕ))
  map f := FinPointed.ofPartial fun x =>
    (f (finSigmaFinEquiv.symm x).1).bind fun b =>
      (b.2.hom.toFun (some (finSigmaFinEquiv.symm x).2)).map fun c => finSigmaFinEquiv ⟨b.1, c⟩
  map_id K := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · rfl
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [ofPartial, CategoryStruct.id, Option.bind_some, Pointed.Hom.id_toFun, _root_.id_eq,
      Option.map_some, Sigma.eta, Equiv.apply_symm_apply, Option.bind_fun_some,
      InducedCategory.homMk_hom]
  map_comp {A B D} f g := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    rcases x with _ | x
    · rfl
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    change Option.bind _ _ = Option.bind (Option.bind _ _) _
    rw [Equiv.symm_apply_apply]
    change Option.bind (Option.bind (f i) _) _ = Option.bind (Option.bind (f i) _) _
    rcases f i with _ | ⟨j, b⟩
    · rfl
    change Option.bind (Option.map _ (g j)) _ =
      Option.bind (Option.map _ (b.hom.toFun (some a))) _
    rcases hb : b.hom.toFun (some a) with _ | y
    · rcases g j with _ | ⟨k, d⟩
      · rfl
      simp only [Option.map_some, Option.bind_some, InducedCategory.comp_hom,
        Pointed.Hom.comp_toFun', Function.comp_apply, hb, Option.map_none, Option.bind_none,
        Option.map_eq_none_iff]
      exact d.hom.map_point
    simp only [Option.map_some, Option.bind_some]
    rw [Equiv.symm_apply_apply]
    rcases g j with _ | ⟨k, d⟩
    · rfl
    simp only [Option.map_some, Option.bind_some, InducedCategory.comp_hom,
      Pointed.Hom.comp_toFun', Function.comp_apply, hb]

/-- The wedge of finite pointed sets as a map of nerves. -/
def FinPointed.sumNerveMap : nerve (Amalg FinPointed) ⟶ nerve FinPointed :=
  nerveMap FinPointed.sumFunctor

/-- In a chain `τ` of maps of finite pointed sets, the element `j` of the `i`-th set is a *leaf*: no
element of the set before is sent to it. -/
def FinPointed.IsLeaf {n : ℕ} (τ : ComposableArrows FinPointed n) (i : Fin (n + 1))
    (j : Fin (τ.obj i)) : Prop :=
  (i : ℕ) = 0 ∨ ∀ x : Option (Fin (τ.obj ⟨i - 1, by have := i.isLt; omega⟩)),
    (τ.map (homOfLE (show (⟨i - 1, by have := i.isLt; omega⟩ : Fin (n + 1)) ≤ i
      from Nat.sub_le _ _))).hom.toFun x ≠ some j

/-- In a chain `τ` of maps of finite pointed sets, the element `j` of the `i`-th set is a *root*:
this set is the last one, or the next map sends `j` to the base point. -/
def FinPointed.IsRoot {n : ℕ} (τ : ComposableArrows FinPointed n) (i : Fin (n + 1))
    (j : Fin (τ.obj i)) : Prop :=
  (i : ℕ) = n ∨ (τ.map (homOfLE (show i ≤ (⟨min (i + 1) n, by omega⟩ : Fin (n + 1))
    from by have := i.isLt; exact le_min (Nat.le_succ _) (by omega)))).hom.toFun (some j) = none

end CategoryTheory

namespace SSet

/-- The functor that forgets the chosen element, as a map of nerves. -/
def markedNerveProj :
    uliftFunctor.{u, 0}.obj (nerve FinPointed.Marked) ⟶ finPointedNerve.{u} :=
  uliftFunctor.map (nerveMap FinPointed.markedProj)

/-- The ∞-operad `C^⨿`, whose objects over `⟨n⟩` are the families of `n` objects of `C`. -/
def coproductOperad (C : SSet.{u}) : SSet.{u} :=
  RelativeSections markedNerveProj.{u} (toUnit _) (toUnit C)

/-- The projection of `C^⨿` to the finite pointed sets. -/
def coproductOperad.proj (C : SSet.{u}) : coproductOperad C ⟶ finPointedNerve.{u} :=
  RelativeSections.proj _ _ _

/-- A simplex `σ` of `C^⨿` is *quasidegenerate* at its `i`-th edge if all simplices of `C` that
occur in it are degenerate there. -/
def IsQuasidegenerateAt {C : SSet.{u}} {n : ℕ} (σ : (coproductOperad C) _⦋n⦌) (i : Fin n) :
    Prop :=
  ∀ (lo d : ℕ) (h₁ : lo ≤ (i : ℕ)) (h₂ : (i : ℕ) < lo + d + 1) (h₃ : lo + d + 1 ≤ n)
    (x : (uliftFunctor.{u, 0}.obj (nerve FinPointed.Marked)) _⦋d + 1⦌) (c : C _⦋d + 1⦌),
    RelativeSections.Simplex.sec σ ⦋d + 1⦌ (SimplexCategory.subinterval lo (d + 1) h₃) x =
        some c →
      ∃ c' : C _⦋d⦌, c = C.map (SimplexCategory.σ (⟨i - lo, by omega⟩ : Fin (d + 1))).op c'

variable {C O : SSet.{u}}

/-- An edge `e` is *locally `q`-cocartesian* if it is cocartesian for the pullback of `q` to the
edge below `e`. -/
def IsLocallyCocartesianEdge {X : SSet.{u}} (q : C ⟶ X) (e : C _⦋1⦌) : Prop :=
  IsCocartesianEdge (pullback.snd q (yonedaEquiv.symm (q.app _ e)))
    (yonedaEquiv (pullback.lift (yonedaEquiv.symm e) (𝟙 _)
      (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp])))

variable (p : O ⟶ finPointedNerve.{u})

/-- For every object of `C` over `⟨n⟩` the projections `⟨n⟩ → ⟨1⟩` have locally cocartesian lifts to
`C` with inert images in `O`. -/
def HasInertLocalLifts (f : C ⟶ O) : Prop :=
  ∀ (c : C _⦋0⦌) (n : ℕ), (f ≫ p).app _ c = finStarVertex n → ∀ i : Fin n, ∃ e : C _⦋1⦌,
    C.δ 1 e = c ∧ (f ≫ p).app _ e = finStarEdge (FinPointed.proj n i) ∧
      IsLocallyCocartesianEdge (f ≫ p) e ∧ IsInertOver p (f.app _ e)

/-- An approximation `f` to the ∞-operad `O` that is an isofibration: the inert projections have
local lifts, and every active edge of `O` into the image of an object of `C` has a cartesian lift.
-/
def IsFibrantApproximation (f : C ⟶ O) : Prop :=
  IsIsofibration f ∧ HasInertLocalLifts p f ∧ ∀ (c : C _⦋0⦌) (a : O _⦋1⦌),
    O.δ 0 a = f.app _ c → IsActiveOver p a →
      ∃ e : C _⦋1⦌, C.δ 0 e = c ∧ f.app _ e = a ∧ IsCartesianEdge f e

/-- An *approximation* to the ∞-operad `O` is a map that factors into a weak categorical equivalence
and an approximation that is an isofibration. -/
def IsApproximation (f : C ⟶ O) : Prop :=
  ∃ (D : SSet.{u}) (g : C ⟶ D) (f' : D ⟶ O),
    g ≫ f' = f ∧ IsWeakCategoricalEquivalence g ∧ IsFibrantApproximation p f'

/-- The factorizations of the edge `α` of `O` into an inert edge and the image of an edge of `C`
with target `c`. -/
def approximationFactorizations (f : C ⟶ O) (c : C _⦋0⦌) (α : O _⦋1⦌) : SSet.{u} :=
  let t := pre (stdSimplex.δ (n := 1) 1) |>.app O
  let v := diagramVertex (yonedaEquiv.symm α)
  let g₁ := lift ((ihom Δ[1]).map f) (evalAt C (stdSimplex.obj₀Equiv.symm 1))
  let g₂ : fiber t v ⟶ _ := lift (pullback.fst t (const v) ≫ (pre (stdSimplex.δ 0)).app O)
    (const c)
  (Subcomplex.largestWith (pullback g₁ g₂) 0 fun z =>
    IsInertOver p (edgeOfArrowVertex (((pre (stdSimplex.δ (n := 1) 2)).app O).app _
      ((pullback.fst t (const v)).app _ ((pullback.snd g₁ g₂).app _ z)))) : SSet.{u})

/-- A weak approximation `f` to the ∞-operad `O` that is an isofibration: the inert projections have
local lifts, and the factorizations of every edge of `O` into the image of an object of `C` form a
contractible space. -/
def IsFibrantWeakApproximation (f : C ⟶ O) : Prop :=
  IsIsofibration f ∧ HasInertLocalLifts p f ∧ ∀ (c : C _⦋0⦌) (α : O _⦋1⦌),
    O.δ 0 α = f.app _ c → ContractibleSpace (toTop.obj (approximationFactorizations p f c α))

/-- A *weak approximation* to the ∞-operad `O` is a map that factors into a weak categorical
equivalence and a weak approximation that is an isofibration. -/
def IsWeakApproximation (f : C ⟶ O) : Prop :=
  ∃ (D : SSet.{u}) (g : C ⟶ D) (f' : D ⟶ O),
    g ≫ f' = f ∧ IsWeakCategoricalEquivalence g ∧ IsFibrantWeakApproximation p f'

/-- The edge `e` is a cocartesian lift of `α` with source `X` in the fibre of `C` over a vertex of
`S`. -/
def IsFiberwiseCocartesianLift {S : SSet.{u}} (q : C ⟶ S ⊗ finPointedNerve.{u}) (X : C _⦋0⦌)
    {n n' : ℕ} (α : FinPointed.of n ⟶ FinPointed.of n') (e : C _⦋1⦌) : Prop :=
  let i := pullback.fst (q ≫ fst _ _) (const (X := Δ[0]) ((q ≫ fst _ _).app _ X))
  ∃ a : (fiber (q ≫ fst _ _) ((q ≫ fst _ _).app _ X)) _⦋1⦌, i.app _ a = e ∧
    C.δ 1 e = X ∧ (i ≫ q ≫ snd _ _).app _ a = finStarEdge α ∧
      IsCocartesianEdge (i ≫ q ≫ snd _ _) a

/-- The edge `f` over a fixed `⟨n⟩` is *`α`-good*: it is locally cocartesian, and so is every edge
that it induces between the transports of its ends along `α`. -/
def IsAlphaGood {S : SSet.{u}} (q : C ⟶ S ⊗ finPointedNerve.{u}) {n n' : ℕ}
    (α : FinPointed.of n ⟶ FinPointed.of n') (f : C _⦋1⦌) : Prop :=
  IsLocallyCocartesianEdge q f ∧ (q ≫ snd _ _).app _ f = finStarEdge (𝟙 (FinPointed.of n)) ∧
    ∀ (ax ay f' : C _⦋1⦌) (σ₁ σ₂ : C _⦋2⦌), IsFiberwiseCocartesianLift q (C.δ 1 f) α ax →
      IsFiberwiseCocartesianLift q (C.δ 0 f) α ay → C.δ 2 σ₁ = ax → C.δ 0 σ₁ = f' →
        C.δ 2 σ₂ = f → C.δ 0 σ₂ = ay → C.δ 1 σ₁ = C.δ 1 σ₂ → IsLocallyCocartesianEdge q f'

/-- A *system* of edges of `C` is a class of edges that is closed under homotopy and composition and
contains the equivalences. -/
structure System (C : SSet.{u}) where
  /-- The edges in the system. -/
  W : Set (C _⦋1⦌)
  /-- The system is closed under homotopy. -/
  homotopic_mem {x y : C _⦋0⦌} {e e' : Edge x y} : e.Homotopic e' → e.edge ∈ W → e'.edge ∈ W
  /-- The system is closed under composition. -/
  comp_mem {x y z : C _⦋0⦌} {e : Edge x y} {e' : Edge y z} {e'' : Edge x z} :
    Nonempty (Edge.CompStruct e e' e'') → e.edge ∈ W → e'.edge ∈ W → e''.edge ∈ W
  /-- The system contains the equivalences. -/
  invertible_mem (e : C _⦋1⦌) : C.IsInvertibleEdge e → e ∈ W

/-- The smallest system of edges. -/
def System.equivalences (C : SSet.{u}) : System C where
  W := {e | ∀ W : System C, e ∈ W.W}
  homotopic_mem h he W := W.homotopic_mem h (he W)
  comp_mem h he he' W := W.comp_mem h (he W) (he' W)
  invertible_mem e he W := W.invertible_mem e he

/-- The preimage of a system of edges under a map. -/
def System.comap {C D : SSet.{u}} (f : C ⟶ D) (W : System D) : System C where
  W := {e | f.app _ e ∈ W.W}
  homotopic_mem {x y e e'} h he := W.homotopic_mem (e := e.map f) (e' := e'.map f) (by
    rcases h with h | h | h | h <;> obtain ⟨c⟩ := h
    · exact Or.inl ⟨(c.map f).ofEq rfl (Edge.ext_iff.mp (Edge.map_id _ _)) rfl⟩
    · exact Or.inr (Or.inl ⟨(c.map f).ofEq rfl (Edge.ext_iff.mp (Edge.map_id _ _)) rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(c.map f).ofEq (Edge.ext_iff.mp (Edge.map_id _ _)) rfl rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(c.map f).ofEq (Edge.ext_iff.mp (Edge.map_id _ _)) rfl
        rfl⟩))) he
  comp_mem {x y z e e' e''} h he he' :=
    W.comp_mem (e := e.map f) (e' := e'.map f) (e'' := e''.map f) (h.map fun c => c.map f) he he'
  invertible_mem e he := W.invertible_mem _ (he.map fun I => (I.map f).ofEq rfl)

/-- An ∞-category with a system of edges. Morphisms are the functors that preserve the systems. -/
structure WCat : Type (u + 1) where
  /-- The ∞-category. -/
  carrier : QCat.{u}
  /-- The system of edges. -/
  system : System carrier.obj

instance : Category WCat.{u} where
  Hom X Y := {f : X.carrier ⟶ Y.carrier // ∀ e ∈ X.system.W, f.hom.app _ e ∈ Y.system.W}
  id _ := ⟨𝟙 _, fun _ he => he⟩
  comp f g := ⟨f.1 ≫ g.1, fun e he => g.2 _ (f.2 e he)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor that forgets the systems. -/
def WCat.forget : WCat.{u} ⥤ QCat.{u} where
  obj X := X.carrier
  map f := f.1

/-- The functor that takes an ∞-category with its smallest system of edges. -/
def WCat.ofEquivalences : QCat.{u} ⥤ WCat.{u} where
  obj C := ⟨C, System.equivalences C.obj⟩
  map f := ⟨f, fun _ he W => he (W.comap f.hom)⟩

/-- The map of simplicial sets that a vertex of the function complex is. -/
def vertexMap {C D : SSet.{u}} (w : (C.functorHom D) _⦋0⦌) : C ⟶ D :=
  Functor.natTransEquiv ((SSet.unitHomEquiv _).symm w)

/-- The mapping space of two ∞-categories with systems of edges: it consists of the functors that
preserve the systems and of the equivalences between them. -/
def WCat.homCore (X Y : WCat.{u}) :
    (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier Y.carrier).Subcomplex
    where
  obj n := {σ | ∀ (v : ⦋0⦌ ⟶ n.unop) (e : X.carrier.obj _⦋1⦌), e ∈ X.system.W →
    (vertexMap ((EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier
      Y.carrier).map v.op σ).1).app _ e ∈ Y.system.W}
  map f σ hσ v := by
    have h := hσ (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

/-- The simplicial category of ∞-categories with systems of edges. -/
def WCat.KanCore : Type (u + 1) := WCat.{u}

instance : Category WCat.KanCore.{u} := inferInstanceAs (Category WCat.{u})

noncomputable instance : EnrichedOrdinaryCategory SSet.{u} WCat.KanCore.{u} where
  Hom X Y := (WCat.homCore X Y).toSSet
  id X := Subcomplex.lift (eId SSet (C := QCat.KanCore.{u}) X.carrier) (by
    rintro n _ ⟨x, rfl⟩ v e he
    rw [← NatTrans.naturality_apply]
    exact he)
  comp X Y Z := Subcomplex.lift ((Subcomplex.ι _ ⊗ₘ Subcomplex.ι _) ≫
      eComp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier Z.carrier) (by
    rintro n _ ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, rfl⟩ v e he
    have key := NatTrans.naturality_apply
      (eComp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier Z.carrier) v.op
      (x := ((σ, τ) : (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier
        Y.carrier).obj n × (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u})
          Y.carrier Z.carrier).obj n))
    change (vertexMap ((EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier
      Z.carrier).map v.op ((eComp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier
        Z.carrier).app n (σ, τ))).1).app (op ⦋1⦌) e ∈ Z.system.W
    erw [← key]
    exact hτ v _ (hσ v e he))
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_id_comp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier) n) ((WCat.homCore X Y).ι.app n x)
    exact h
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_comp_id SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier) n) ((WCat.homCore X Y).ι.app n x)
    exact h
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet (C := QCat.KanCore.{u}) W.carrier X.carrier Y.carrier Z.carrier) n)
      ((Subcomplex.ι (WCat.homCore W X) ⊗ₘ (Subcomplex.ι (WCat.homCore X Y) ⊗ₘ
        Subcomplex.ι (WCat.homCore Y Z))).app n x)
    exact h
  homEquiv {X Y} :=
    { toFun f := Subcomplex.lift (eHomEquiv SSet (C := QCat.KanCore.{u}) f.1) (by
        rintro n _ ⟨x, rfl⟩ v e he
        rw [← NatTrans.naturality_apply]
        exact f.2 e he)
      invFun g := ⟨(eHomEquiv SSet (C := QCat.KanCore.{u})).symm (g ≫ Subcomplex.ι _),
        fun e he => by
          have h := (g.app (op ⦋0⦌) PUnit.unit).2 (𝟙 _) e he
          rw [op_id, Functor.map_id_apply] at h
          change (vertexMap ((g ≫ Subcomplex.ι _).app (op ⦋0⦌) PUnit.unit).1).app _ e ∈ _ at h
          rw [← (eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply
            (g ≫ Subcomplex.ι _)] at h
          exact h⟩
      left_inv f := Subtype.ext ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm_apply_apply f.1)
      right_inv g := (cancel_mono (Subcomplex.ι _)).1
        ((eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply (g ≫ Subcomplex.ι _)) }
  homEquiv_id X := (cancel_mono (Subcomplex.ι _)).1
    (eHomEquiv_id SSet (C := QCat.KanCore.{u}) X.carrier)
  homEquiv_comp f g := by
    ext n x
    exact Subtype.ext (ConcreteCategory.congr_hom
      (NatTrans.congr_app (eHomEquiv_comp SSet (C := QCat.KanCore.{u}) f.1 g.1) n) x)

/-- The simplicial functor that forgets the systems. -/
noncomputable def WCat.forgetKanCore : EnrichedFunctor SSet.{u} WCat.KanCore.{u} QCat.KanCore.{u}
    where
  obj X := X.carrier
  map X Y := Subcomplex.ι (WCat.homCore X Y)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The simplicial functor that takes an ∞-category with its smallest system of edges. -/
noncomputable def WCat.ofEquivalencesKanCore :
    EnrichedFunctor SSet.{u} QCat.KanCore.{u} WCat.KanCore.{u} where
  obj C := WCat.mk (show QCat.{u} from C) (System.equivalences (show QCat.{u} from C).obj)
  map C D := Subcomplex.lift (𝟙 _) (by
    rintro n _ ⟨σ, rfl⟩ v e he W
    exact he (W.comap (vertexMap ((EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u})
      C D).map v.op σ).1)))
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The map of homotopy coherent nerves that a simplicial functor induces. -/
def _root_.CategoryTheory.SimplicialNerve.map {C D : Type u} [Category.{v} C]
    [SimplicialCategory C] [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) : SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾fun σ => σ.comp SSet F
  naturality _ _ _ := rfl

/-- The ∞-category of ∞-categories with a system of edges. -/
noncomputable def quasicategoryOfWCat : SSet.{u + 1} :=
  SimplicialNerve WCat.KanCore.{u}

/-- The functor that forgets the systems. -/
noncomputable def quasicategoryOfWCat.forget :
    quasicategoryOfWCat.{u} ⟶ quasicategoryOfQuasicategories.{u} :=
  SimplicialNerve.map WCat.forgetKanCore

/-- The functor that takes an ∞-category with its smallest system of edges. -/
noncomputable def quasicategoryOfWCat.ofEquivalences :
    quasicategoryOfQuasicategories.{u} ⟶ quasicategoryOfWCat.{u} :=
  SimplicialNerve.map WCat.ofEquivalencesKanCore

end SSet
