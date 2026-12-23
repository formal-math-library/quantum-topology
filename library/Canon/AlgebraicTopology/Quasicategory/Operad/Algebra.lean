import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# Algebras over ∞-operads

Maps over a base that preserve given classes of edges, among them the algebras over an ∞-operad and
the symmetric monoidal functors; the infinity-category of symmetric monoidal infinity-categories;
and natural transformations with inert components.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SimplexCategory

/-- The map `α` is inert: it is the inclusion of an interval. -/
def IsInert {a b : SimplexCategory} (α : a ⟶ b) : Prop :=
  ∃ (j : ℕ) (h : j + a.len ≤ b.len), α = subinterval j a.len h

end SimplexCategory

namespace CategoryTheory.FinPointed

/-- The inert maps `f` and `g` divide the elements of `a`: each element is sent to the base point by
exactly one of them. -/
def IsSplitting {a b c : FinPointed} (f : a ⟶ b) (g : a ⟶ c) : Prop :=
  inert f ∧ inert g ∧ ∀ i : Fin a, (f.hom.toFun (some i)).isSome ≠ (g.hom.toFun (some i)).isSome

end CategoryTheory.FinPointed

namespace SSet

variable {A C D K O Q S : SSet.{u}}

/-- The simplicial set of the maps from `A` to `C` over `S`. -/
abbrev relativeFunctorSpace (f : A ⟶ S) (q : C ⟶ S) : SSet.{u} :=
  fiber ((ihom A).map q) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))

/-- The map that a vertex of the simplicial set of maps over `S` stands for. -/
def relativeFunctorSpace.toHom {f : A ⟶ S} {q : C ⟶ S} (v : (relativeFunctorSpace f q) _⦋0⦌) :
    A ⟶ C :=
  homOfVertex ((pullback.fst ((ihom A).map q) _).app _ v)

/-- The simplices of the space of maps `A ⟶ C` over `S` all of whose vertices send each edge in
`IA` to an edge in `IC`: the full subcomplex on the maps over `S` that preserve the two classes of
edges. It is `Map♭_S` of the two marked simplicial sets. For the inert edges of maps to
`N(Fin∗)` it is `SSet.inertPreservingFunctors`. Maps from `K` to it are the maps `A × K ⟶ C` over
`S` that send the edges in `IA`, taken at each vertex of `K`, to edges in `IC`
(`SSet.AlgebraExamples.existsUnique_uncurry_edgePreservingFunctors`).

See more: lurie-htt p.172
Convention: `Map♭_S(X, Y)` for the marked simplicial sets `(A, IA)` and `(C, IC)` over `S`; as only degenerate edges of `K♭` are marked, the condition is on the vertices of a simplex; the classes need not contain the degenerate edges, a generalisation. -/
def edgePreservingFunctors (f : A ⟶ S) (q : C ⟶ S) (IA : A _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) :
    (relativeFunctorSpace f q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e, IA e → IC ((relativeFunctorSpace.toHom v).app _ e)

/-- The ∞-category `Alg_O(P)` of `O`-algebras in `P`, for ∞-operads `p : O^⊗ ⟶ N(Fin∗)` and
`q : P^⊗ ⟶ N(Fin∗)`: the full subcomplex of the functors over `N(Fin∗)` on those that send every
inert edge, one over an inert map and coCartesian for the structure map, to an inert edge. A map
from a simplicial set `K` to it is a map `O^⊗ × K ⟶ P^⊗` over `N(Fin∗)` that is a map of ∞-operads
at every vertex of `K` (`SSet.existsUnique_inertPreservingFunctors_iff`).

See more: standard textbooks
See more: lurie-ha p.180
Convention: `p` and `q` are any maps to `N(Fin∗)`, ∞-operads being the source's case; on the others the same condition is the default. -/
def inertPreservingFunctors (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace p q).Subcomplex :=
  edgePreservingFunctors p q (IsInertOver p) (IsInertOver q)

/-- The algebras over the ∞-operad `p` in the ∞-operad `q`: another name for
`SSet.inertPreservingFunctors`. -/
def operadAlgebras (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace p q).Subcomplex :=
  inertPreservingFunctors p q

/-- The non-unital algebras: the maps over `D` from the non-unital part of `O` to `C` that preserve
inert edges. -/
def nonunitalAlgebras (f : O ⟶ D) (q : C ⟶ D) (pD : D ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace ((nonunitalSuboperad (f ≫ pD)).ι ≫ f) q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver ((nonunitalSuboperad (f ≫ pD)).ι ≫ f ≫ pD))
    (IsInertOver (q ≫ pD))

/-- The nerve of the opposite of the simplex category. -/
abbrev deltaOpNerve : SSet.{u} := uliftFunctor.obj (nerve SimplexCategoryᵒᵖ)

/-- The edge of the nerve belongs to the inclusion of an interval. -/
def IsInertDeltaOpEdge (e : deltaOpNerve.{u} _⦋1⦌) : Prop := SimplexCategory.IsInert e.down.hom.unop

/-- The maps over the nerve of the category of finite pointed sets that preserve coCartesian edges.
-/
def symmetricMonoidalFunctors (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u}) :
    (relativeFunctorSpace p q).Subcomplex :=
  edgePreservingFunctors p q (IsCocartesianEdge p) (IsCocartesianEdge q)

/-- A quasi-category with a map to the nerve of the category of finite pointed sets that makes it a
symmetric monoidal infinity-category. -/
structure SymmetricMonoidalQCat : Type (u + 1) where
  /-- The quasi-category. -/
  carrier : QCat.{u}
  /-- The map to the nerve of the category of finite pointed sets. -/
  proj : carrier.obj ⟶ finPointedNerve.{u}
  isSymmetricMonoidal : IsSymmetricMonoidalInfinityCategory proj

instance : Category SymmetricMonoidalQCat.{u} where
  Hom X Y := {F : X.carrier ⟶ Y.carrier // IsSymmetricMonoidalFunctor X.proj Y.proj F.hom}
  id X := ⟨𝟙 _, Category.id_comp _, fun _ _ he => he⟩
  comp f g := ⟨f.1 ≫ g.1, by
      change f.1.hom ≫ g.1.hom ≫ _ = _
      rw [g.2.1, f.2.1], fun e _ he => g.2.2 _ trivial (f.2.2 e trivial he)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The simplicial set of the symmetric monoidal functors from `X` to `Y` and the coherently
invertible edges between them. -/
def SymmetricMonoidalQCat.homCore (X Y : SymmetricMonoidalQCat.{u}) :
    (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier Y.carrier).Subcomplex
    where
  obj n := {σ | (∀ m (a : (coyoneda.rightOp.obj n).unop.obj m) (x : X.carrier.obj.obj m),
      Y.proj.app m ((σ.1 : (X.carrier.obj.functorHom Y.carrier.obj).obj n).app m a x) =
        X.proj.app m x) ∧
    ∀ (v : ⦋0⦌ ⟶ n.unop) (e : X.carrier.obj _⦋1⦌), IsCocartesianEdge X.proj e →
      IsCocartesianEdge Y.proj ((vertexMap ((EnrichedCategory.Hom (V := SSet.{u})
        (C := QCat.KanCore.{u}) X.carrier Y.carrier).map v.op σ).1).app _ e)}
  map f σ hσ := ⟨fun m a x => hσ.1 m _ x, fun v => by
    have h := hσ.2 (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at h⟩

/-- The symmetric monoidal quasi-categories, as a category enriched in simplicial sets by
`SSet.SymmetricMonoidalQCat.homCore`. -/
def SymmetricMonoidalQCat.KanCore : Type (u + 1) := SymmetricMonoidalQCat.{u}

instance : Category SymmetricMonoidalQCat.KanCore.{u} :=
  inferInstanceAs (Category SymmetricMonoidalQCat.{u})

noncomputable instance : EnrichedOrdinaryCategory SSet.{u} SymmetricMonoidalQCat.KanCore.{u}
    where
  Hom X Y := (SymmetricMonoidalQCat.homCore X Y).toSSet
  id X := Subcomplex.lift (eId SSet (C := QCat.KanCore.{u}) X.carrier) (by
    rintro n _ ⟨x, rfl⟩
    refine ⟨fun m a y => rfl, fun v e he => ?_⟩
    rw [← NatTrans.naturality_apply]
    exact he)
  comp X Y Z := Subcomplex.lift ((Subcomplex.ι _ ⊗ₘ Subcomplex.ι _) ≫
      eComp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier Z.carrier) (by
    rintro n _ ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, rfl⟩
    refine ⟨fun m a x => (hτ.1 m a _).trans (hσ.1 m a x), fun v e he => ?_⟩
    have key := NatTrans.naturality_apply
      (eComp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier Z.carrier) v.op
      (x := ((σ, τ) : (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier
        Y.carrier).obj n × (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u})
          Y.carrier Z.carrier).obj n))
    change IsCocartesianEdge Z.proj ((vertexMap ((EnrichedCategory.Hom (V := SSet.{u})
      (C := QCat.KanCore.{u}) X.carrier Z.carrier).map v.op ((eComp SSet
        (C := QCat.KanCore.{u}) X.carrier Y.carrier Z.carrier).app n (σ, τ))).1).app (op ⦋1⦌) e)
    erw [← key]
    exact hτ.2 v _ (hσ.2 v e he))
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_id_comp SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier) n)
      ((SymmetricMonoidalQCat.homCore X Y).ι.app n x)
    exact h
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_comp_id SSet (C := QCat.KanCore.{u}) X.carrier Y.carrier) n)
      ((SymmetricMonoidalQCat.homCore X Y).ι.app n x)
    exact h
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet (C := QCat.KanCore.{u}) W.carrier X.carrier Y.carrier Z.carrier) n)
      ((Subcomplex.ι (SymmetricMonoidalQCat.homCore W X) ⊗ₘ
        (Subcomplex.ι (SymmetricMonoidalQCat.homCore X Y) ⊗ₘ
          Subcomplex.ι (SymmetricMonoidalQCat.homCore Y Z))).app n x)
    exact h
  homEquiv {X Y} :=
    { toFun f := Subcomplex.lift (eHomEquiv SSet (C := QCat.KanCore.{u}) f.1) (by
        rintro n _ ⟨x, rfl⟩
        refine ⟨fun m a y => ?_, fun v e he => ?_⟩
        · exact congrArg (fun φ => φ.app m y) f.2.1
        · rw [← NatTrans.naturality_apply]
          exact f.2.2 e trivial he)
      invFun g := ⟨(eHomEquiv SSet (C := QCat.KanCore.{u})).symm (g ≫ Subcomplex.ι _), by
          have h := (g.app (op ⦋0⦌) PUnit.unit).2
          change (g ≫ Subcomplex.ι _).app (op ⦋0⦌) PUnit.unit ∈ _ at h
          rw [← (eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply
            (g ≫ Subcomplex.ι _)] at h
          refine ⟨?_, fun e _ he => ?_⟩
          · ext m x
            exact h.1 m (SimplexCategory.const m.unop ⦋0⦌ 0).op x
          · have h2 := h.2 (𝟙 _) e he
            rw [op_id, Functor.map_id_apply] at h2
            exact h2⟩
      left_inv f := Subtype.ext ((eHomEquiv SSet (C := QCat.KanCore.{u})).symm_apply_apply f.1)
      right_inv g := (cancel_mono (Subcomplex.ι _)).1
        ((eHomEquiv SSet (C := QCat.KanCore.{u})).apply_symm_apply (g ≫ Subcomplex.ι _)) }
  homEquiv_id X := (cancel_mono (Subcomplex.ι _)).1
    (eHomEquiv_id SSet (C := QCat.KanCore.{u}) X.carrier)
  homEquiv_comp f g := by
    ext n x
    exact Subtype.ext (ConcreteCategory.congr_hom
      (NatTrans.congr_app (eHomEquiv_comp SSet (C := QCat.KanCore.{u}) f.1 g.1) n) x)

/-- The infinity-category of the symmetric monoidal quasi-categories, as a simplicial nerve. -/
noncomputable def symmetricMonoidalQuasicategories : SSet.{u + 1} :=
  SimplicialNerve SymmetricMonoidalQCat.KanCore.{u}

/-- The diagrams of shape `K` in the fibres of `p`, as a simplicial set over `O`. -/
def pointwiseFunctorOperad (p : C ⟶ O) (K : SSet.{u}) : Over O :=
  Over.mk (pullback.snd ((ihom K).map p) (curry (snd K O)))

/-- The map that `p` induces on the fibres over `⟨1⟩`. -/
def operadUnderlyingMap (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) :
    underlyingCategory (p ≫ pO) ⟶ underlyingCategory pO :=
  pullback.lift (pullback.fst (p ≫ pO) (const (X := Δ[0]) (finStarVertex 1)) ≫ p)
    (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)

/-- The component of the natural transformation `α` at the vertex `k`. -/
def natTransComponent (α : K ⊗ Δ[1] ⟶ O) (k : K _⦋0⦌) : O _⦋1⦌ :=
  yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ α)

/-- Every component of the natural transformation `α` is inert. -/
def IsInertNatTrans (q : O ⟶ finPointedNerve.{u}) (α : K ⊗ Δ[1] ⟶ O) : Prop :=
  ∀ k, IsInertOver q (natTransComponent α k)

/-- The natural transformations `α` and `β` begin at the same map, their components are inert, and
at every vertex of `K` the two maps of pointed sets beneath divide the elements. -/
def IsOperadSplitting (q : O ⟶ finPointedNerve.{u}) (α β : K ⊗ Δ[1] ⟶ O) : Prop :=
  ι₀ ≫ α = ι₀ ≫ β ∧ IsInertNatTrans q α ∧ IsInertNatTrans q β ∧ ∀ k, ∃ (a b c : FinPointed)
    (f : a ⟶ b) (g : a ⟶ c), FinPointed.IsSplitting f g ∧
      q.app _ (natTransComponent α k) = ULift.up (ComposableArrows.mk₁ f) ∧
      q.app _ (natTransComponent β k) = ULift.up (ComposableArrows.mk₁ g)

/-- The natural transformation `α` is one of the two parts of such a division. -/
def IsSplitInert (q : O ⟶ finPointedNerve.{u}) (α : K ⊗ Δ[1] ⟶ O) : Prop :=
  ∃ β : K ⊗ Δ[1] ⟶ O, IsOperadSplitting q α β

end SSet
