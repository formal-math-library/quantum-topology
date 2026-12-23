import Canon.Lemmas.ComplementaryLemmas.MixedStratification.GradedSpaces
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.PathCategory.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Mixed perverse sheaves on the projective line

The mixed perverse sheaves on the projective line that are constructible for the affine line and the
point at infinity are the finite-dimensional graded modules over the path algebra of the quiver with
two vertices and two opposite arrows, in which one of the two composites is zero.
`ComplementaryLemmas.LineReps k` is this category: the representations of the quiver
`ComplementaryLemmas.LineVertex` with a vertex for every degree and each of the two strata.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory Limits

universe u

/-- The vertices of the graded quiver of the projective line: one for each degree and each of the
two strata. -/
inductive LineVertex : Type
  /-- The point at infinity. -/
  | closed (n : ℤ)
  /-- The affine line. -/
  | opened (n : ℤ)

/-- The arrows of the graded quiver of the projective line. -/
inductive LineArrow : LineVertex → LineVertex → Type
  /-- The arrows from the open to the closed stratum have degree zero. -/
  | toClosed (n : ℤ) : LineArrow (.opened n) (.closed n)
  /-- The arrows from the closed to the open stratum have degree two. -/
  | toOpened (n : ℤ) {m : ℤ} (h : m = n + 2) : LineArrow (.closed n) (.opened m)

instance : Quiver LineVertex := ⟨LineArrow⟩

/-- The arrows to the closed vertices as paths. -/
abbrev toClosed (n : ℤ) :
    (Paths.of LineVertex).obj (.opened n) ⟶ (Paths.of LineVertex).obj (.closed n) :=
  (Paths.of LineVertex).map (LineArrow.toClosed n)

/-- The arrows to the open vertices as paths. -/
abbrev toOpened (n : ℤ) {m : ℤ} (h : m = n + 2) :
    (Paths.of LineVertex).obj (.closed n) ⟶ (Paths.of LineVertex).obj (.opened m) :=
  (Paths.of LineVertex).map (LineArrow.toOpened n h)

/-- The relation: the paths from an open vertex over a closed one to an open one are zero. -/
def lineRelation : MorphismProperty (Paths LineVertex) :=
  MorphismProperty.ofHoms fun n : ℤ => toClosed n ≫ toOpened n rfl

variable (k : Type u) [Field k]

/-- The mixed perverse sheaves on the projective line. -/
abbrev LineReps : Type _ := Reps k lineRelation

section Diagram

variable {k} {A : Type*} [Category* A]

/-- The values of the functors `F n` at every object are finite-dimensional, and zero for almost all
`n`. -/
def FinitelySupported (F : ℤ → A ⥤ ModuleCat.{u} k) : Prop :=
  ∀ X, (∀ n, Module.Finite k ((F n).obj X)) ∧ {n | Nontrivial ((F n).obj X)}.Finite

variable (O S : ℤ → A ⥤ ModuleCat.{u} k) (b : ∀ n, O n ⟶ S n) (a : ∀ n, S n ⟶ O (n + 2))

/-- The representation of the quiver in the category of functors given by `O n` at the open
vertices, `S n` at the closed vertices and the arrows `b n` and `a n`. -/
def lineDiagram : LineVertex ⥤q (A ⥤ ModuleCat.{u} k) where
  obj
    | .opened n => O n
    | .closed n => S n
  map
    | .toClosed n => b n
    | .toOpened n rfl => a n

variable {O S b a} in
/-- The representation satisfies the relation if `b n ≫ a n = 0`. -/
theorem lineDiagram_relation (h : ∀ n, b n ≫ a n = 0) (V : A) ⦃v w : Paths LineVertex⦄ (f : v ⟶ w)
    (hf : lineRelation f) : ((Paths.lift (lineDiagram O S b a)).flip.obj V).map f = 0 := by
  obtain ⟨n⟩ := hf
  have : (Paths.lift (lineDiagram O S b a)).map (toClosed n ≫ toOpened n rfl) = 0 := by
    rw [Functor.map_comp]
    exact (congrArg₂ (· ≫ ·) (Paths.lift_toPath _ _) (Paths.lift_toPath _ _)).trans (h n)
  exact congr(($this).app V)

/-- The functor to representations given by a representation in the category of functors. -/
def lineFunctor (h : ∀ n, b n ≫ a n = 0) (hO : FinitelySupported O) (hS : FinitelySupported S) :
    A ⥤ LineReps k :=
  (finiteReps k _).lift (Paths.lift (lineDiagram O S b a)).flip fun X =>
    ⟨lineDiagram_relation h X, fun v => match v with
      | .opened n => (hO X).1 n
      | .closed n => (hS X).1 n, by
      refine (((hO X).2.image LineVertex.opened).union ((hS X).2.image LineVertex.closed)).subset
        fun v hv => ?_
      match v with
      | .opened n => exact Or.inl ⟨n, hv, rfl⟩
      | .closed n => exact Or.inr ⟨n, hv, rfl⟩⟩

variable {O S b a} (h : ∀ n, b n ≫ a n = 0) (hO : FinitelySupported O) (hS : FinitelySupported S)

/-- The functor to representations is left exact if its components are. -/
theorem preservesFiniteLimits_lineFunctor [∀ n, PreservesFiniteLimits (O n)]
    [∀ n, PreservesFiniteLimits (S n)] : PreservesFiniteLimits (lineFunctor O S b a h hO hS) :=
  preservesFiniteLimits_of_evalRep _ fun v => match v with
    | .opened n => inferInstanceAs (PreservesFiniteLimits (O n))
    | .closed n => inferInstanceAs (PreservesFiniteLimits (S n))

/-- The functor to representations is right exact if its components are. -/
theorem preservesFiniteColimits_lineFunctor [∀ n, PreservesFiniteColimits (O n)]
    [∀ n, PreservesFiniteColimits (S n)] : PreservesFiniteColimits (lineFunctor O S b a h hO hS) :=
  preservesFiniteColimits_of_evalRep _ fun v => match v with
    | .opened n => inferInstanceAs (PreservesFiniteColimits (O n))
    | .closed n => inferInstanceAs (PreservesFiniteColimits (S n))

/-- The functor to representations is additive if its components are. -/
theorem additive_lineFunctor {A : Type*} [Category* A] [Preadditive A]
    {O S : ℤ → A ⥤ ModuleCat.{u} k} {b : ∀ n, O n ⟶ S n} {a : ∀ n, S n ⟶ O (n + 2)}
    (h : ∀ n, b n ≫ a n = 0) (hO : FinitelySupported O) (hS : FinitelySupported S)
    [∀ n, (O n).Additive] [∀ n, (S n).Additive] : (lineFunctor O S b a h hO hS).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun v => match v with
    | .opened n => (O n).map_add (f := f) (g := g)
    | .closed n => (S n).map_add (f := f) (g := g)

/-- The functor to representations is linear if its components are. -/
theorem linear_lineFunctor {A : Type*} [Category* A] [Preadditive A] [Linear k A]
    {O S : ℤ → A ⥤ ModuleCat.{u} k} {b : ∀ n, O n ⟶ S n} {a : ∀ n, S n ⟶ O (n + 2)}
    (h : ∀ n, b n ≫ a n = 0) (hO : FinitelySupported O) (hS : FinitelySupported S)
    [∀ n, (O n).Linear k] [∀ n, (S n).Linear k] : (lineFunctor O S b a h hO hS).Linear k where
  map_smul f c := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun v => match v with
    | .opened n => (O n).map_smul c f
    | .closed n => (S n).map_smul c f

variable {O' S' : ℤ → A ⥤ ModuleCat.{u} k} {b' : ∀ n, O' n ⟶ S' n} {a' : ∀ n, S' n ⟶ O' (n + 2)}
  (h' : ∀ n, b' n ≫ a' n = 0) (hO' : FinitelySupported O') (hS' : FinitelySupported S')

/-- The natural transformation between functors to representations given by maps of the components
that commute with the arrows. -/
def lineFunctorMap (f : ∀ n, O n ⟶ O' n) (g : ∀ n, S n ⟶ S' n) (hb : ∀ n, b n ≫ g n = f n ≫ b' n)
    (ha : ∀ n, a n ≫ f (n + 2) = g n ≫ a' n) :
    lineFunctor O S b a h hO hS ⟶ lineFunctor O' S' b' a' h' hO' hS' :=
  let α : Paths.lift (lineDiagram O S b a) ⟶ Paths.lift (lineDiagram O' S' b' a') :=
    Paths.liftNatTrans (fun v => match v with
      | .opened n => f n
      | .closed n => g n) fun {v w} e => by
        rw [Paths.lift_toPath, Paths.lift_toPath]
        match v, w, e with
        | _, _, .toClosed n => exact hb n
        | _, _, .toOpened n rfl => exact ha n
  { app := fun X => (finiteReps k _).homMk (((flipFunctor _ _ _).map α).app X)
    naturality := fun X Y e => ObjectProperty.hom_ext _ (((flipFunctor _ _ _).map α).naturality e) }

end Diagram

section Hom

variable {k}

/-- The composite of the two arrows acts as zero. -/
theorem map_toClosed_comp_map_toOpened (X : LineReps k) (n : ℤ) :
    X.obj.map (toClosed n) ≫ X.obj.map (toOpened n rfl) = 0 :=
  (X.obj.map_comp _ _).symm.trans (X.property.1 _ (MorphismProperty.ofHoms.mk n))

/-- A map of representations is given by maps at the vertices that commute with the arrows. -/
def lineHom {X Y : LineReps k}
    (f : ∀ n, X.obj.obj (LineVertex.opened n) ⟶ Y.obj.obj (LineVertex.opened n))
    (g : ∀ n, X.obj.obj (LineVertex.closed n) ⟶ Y.obj.obj (LineVertex.closed n))
    (hb : ∀ n, X.obj.map (toClosed n) ≫ g n = f n ≫ Y.obj.map (toClosed n))
    (ha : ∀ n, X.obj.map (toOpened n rfl) ≫ f (n + 2) = g n ≫ Y.obj.map (toOpened n rfl)) :
    X ⟶ Y :=
  (finiteReps k _).homMk (Paths.liftNatTrans (fun v => match v with
    | .opened n => f n
    | .closed n => g n) fun {v w} e => match v, w, e with
      | _, _, .toClosed n => hb n
      | _, _, .toOpened n rfl => ha n)

/-- Maps of representations that agree at the vertices are equal. -/
theorem lineHom_ext {X Y : LineReps k} {f g : X ⟶ Y}
    (h : ∀ n, f.hom.app (LineVertex.opened n) = g.hom.app (LineVertex.opened n))
    (h' : ∀ n, f.hom.app (LineVertex.closed n) = g.hom.app (LineVertex.closed n)) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun v => match v with
    | .opened n => h n
    | .closed n => h' n

variable {A : Type*} [Category* A] {O S : ℤ → A ⥤ ModuleCat.{u} k} {b : ∀ n, O n ⟶ S n}
  {a : ∀ n, S n ⟶ O (n + 2)} (h : ∀ n, b n ≫ a n = 0) (hO : FinitelySupported O)
  (hS : FinitelySupported S)

/-- The arrows to the closed vertices of a representation given by functors. -/
theorem lineFunctor_obj_map_toClosed (V : A) (n : ℤ) :
    ((lineFunctor O S b a h hO hS).obj V).obj.map (toClosed n) = (b n).app V :=
  congr(($(Paths.lift_toPath (lineDiagram O S b a) (LineArrow.toClosed n))).app V)

/-- The arrows to the open vertices of a representation given by functors. -/
theorem lineFunctor_obj_map_toOpened (V : A) (n : ℤ) :
    ((lineFunctor O S b a h hO hS).obj V).obj.map (toOpened n rfl) = (a n).app V :=
  congr(($(Paths.lift_toPath (lineDiagram O S b a) (LineArrow.toOpened n rfl))).app V)

end Hom

section Functors

open ZeroObject

/-- The space of degree `n`. -/
abbrev degreePart (n : ℤ) : GradedSpaces k ⥤ ModuleCat.{u} k := evalRep k _ ⟨n⟩

variable {k} in
/-- The zero functors are finitely supported. -/
theorem finitelySupported_zero {A : Type*} [Category* A] :
    FinitelySupported fun _ : ℤ => (0 : A ⥤ ModuleCat.{u} k) := fun X =>
  have h : Subsingleton ((0 : A ⥤ ModuleCat.{u} k).obj X) :=
    ModuleCat.subsingleton_of_isZero ((isZero_zero _).obj X)
  ⟨fun _ => inferInstance, Set.finite_empty.subset fun _ hn =>
    absurd h (not_subsingleton_iff_nontrivial.2 hn)⟩

/-- The spaces of a graded space are finitely supported. -/
theorem finitelySupported_degreePart {f : ℤ → ℤ} (hf : Function.Injective f) :
    FinitelySupported fun n : ℤ => degreePart k (f n) := fun X =>
  ⟨fun n => X.property.2.1 ⟨f n⟩, (Set.Finite.preimage (f := fun n : ℤ => (⟨f n⟩ : Discrete ℤ))
    (fun _ _ _ _ h => hf (congrArg Discrete.as h)) X.property.2.2 :)⟩

section Prod

variable {k} {A : Type*} [Category* A] (F G : A ⥤ ModuleCat.{u} k)

/-- The product of two functors to vector spaces. -/
def prodFunctor : A ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (F.obj X × G.obj X)
  map f := ModuleCat.ofHom ((F.map f).hom.prodMap (G.map f).hom)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The inclusion of the first factor. -/
def prodInl : F ⟶ prodFunctor F G where
  app X := ModuleCat.ofHom (LinearMap.inl k (F.obj X) (G.obj X))
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun _ =>
    Prod.ext rfl (map_zero (G.map f).hom).symm

/-- The projection to the first factor. -/
def prodFst : prodFunctor F G ⟶ F where
  app X := ModuleCat.ofHom (LinearMap.fst k (F.obj X) (G.obj X))

/-- The projection to the second factor. -/
def prodSnd : prodFunctor F G ⟶ G where
  app X := ModuleCat.ofHom (LinearMap.snd k (F.obj X) (G.obj X))

/-- The inclusion of the first factor followed by the projection to the second one is zero. -/
theorem prodInl_comp_prodSnd : prodInl F G ≫ prodSnd F G = 0 := rfl

/-- Products of finitely supported families are finitely supported. -/
theorem FinitelySupported.prod {F G : ℤ → A ⥤ ModuleCat.{u} k} (hF : FinitelySupported F)
    (hG : FinitelySupported G) : FinitelySupported fun n => prodFunctor (F n) (G n) := fun X =>
  ⟨fun n => by
    have := (hF X).1 n
    have := (hG X).1 n
    exact inferInstanceAs (Module.Finite k ((F n).obj X × (G n).obj X)),
    ((hF X).2.union (hG X).2).subset fun n hn => by
      by_contra h
      have hF : Subsingleton ((F n).obj X) := not_nontrivial_iff_subsingleton.1 (h <| Or.inl ·)
      have hG : Subsingleton ((G n).obj X) := not_nontrivial_iff_subsingleton.1 (h <| Or.inr ·)
      exact not_subsingleton_iff_nontrivial.2 hn
        (inferInstanceAs (Subsingleton ((F n).obj X × (G n).obj X)))⟩

variable {A : Type*} [Category* A] [Abelian A] (F G : A ⥤ ModuleCat.{u} k) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

instance : (prodFunctor F G).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext
    (congr($(F.map_add (f := f) (g := g)) x.1)) (congr($(G.map_add (f := f) (g := g)) x.2))

/-- The product of two exact functors is exact. -/
theorem preservesFinite_prodFunctor :
    PreservesFiniteLimits (prodFunctor F G) ∧ PreservesFiniteColimits (prodFunctor F G) := by
  refine ((prodFunctor F G).exact_tfae.out 1 3).1 fun S hS => ?_
  have hF := (F.exact_tfae.out 1 3 rfl rfl).2 ⟨inferInstance, inferInstance⟩ S hS
  have hG := (G.exact_tfae.out 1 3 rfl rfl).2 ⟨inferInstance, inferInstance⟩ S hS
  rw [ShortComplex.moduleCat_exact_iff] at hF hG ⊢
  intro x hx
  obtain ⟨y, hy⟩ := hF x.1 (congrArg Prod.fst hx)
  obtain ⟨z, hz⟩ := hG x.2 (congrArg Prod.snd hx)
  exact ⟨(y, z), Prod.ext hy hz⟩

end Prod

end Functors

end ComplementaryLemmas
