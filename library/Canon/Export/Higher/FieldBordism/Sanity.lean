/-
Tests for bordisms with fields.
-/
import Canon.Export.Higher.FieldBordism
import Canon.Geometry.Manifold.Bordism.Structured.Basic.Sanity
import Canon.Geometry.Manifold.StructuredManifold.Site.Sanity
import Canon.Lemmas.Export.Higher.FieldBordismGerms

/-!
# Tests for `Export.fieldBordismSpace` and `Export.FieldsCorrespond`

The vertices are the bordisms with a germ of fields along the core.  A morphism of bordisms and a
germ of fields on its target determine the germ on its source.  For a fixed simplicial set `T` of
fields on every family one gets the product of the bordisms with `T`: with one field the bordisms
come back, with no field there is nothing, and two fields on one bordism are joined when an edge of
`T` joins them.  So the plane cut along the axes carries two vertices that no edge joins for two
isolated fields, and one does for the two ends of an interval.  The spaces carry the structure maps
of bordisms, the fields being pulled back along changes of base.

Only the fields near the core matter.  Two fields on the family of a bordism give one vertex exactly
when they agree on a neighbourhood of the core, and a germ need not come from a field on the family:
two points of which one is in the trash bin can carry a field although none exists on two points.
Which germ an edge lies over matters: two labelled points carry functions that are joined over the
exchange of the points and not over the identity, so a function separating them has one loop where
the bordism has two.
-/

namespace Export.FieldBordismTest

open CategoryTheory Limits Opposite Set Topology Simplicial TopologicalSpace Manifold
open Manifold.StructuredSite MonoidalCategory
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity FEmb CutTest BordismTest

noncomputable section

variable {S : StructuredSite} {d : ℕ} {x : BordismIndex S d} {n : SimplexCategoryᵒᵖ}
  {T : SSet.{0}}

/-- A vertex is a bordism with the germ of a vertex of fields along its core. -/
theorem nonempty_equiv_vertices (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty (((fieldBordismSpace S d D).obj x).obj (op ⦋0⦌) ≃
      Σ A : Bordism S x.1.1.unop x.1.2 x.2.unop, FieldGerm D A.family A.core (op ⦋0⦌)) :=
  ⟨nerveEquiv⟩

/-- A bordism with the germ of a vertex of fields along its core, as a vertex. -/
def vertex (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (A : Bordism S x.1.1.unop x.1.2 x.2.unop)
    (s : FieldGerm D A.family A.core (op ⦋0⦌)) :
    ((fieldBordismSpace S d D).obj x).obj (op ⦋0⦌) :=
  ComposableArrows.mk₀ ⟨A, s⟩

/-- The structure on the source of a morphism is pulled back from the target: a morphism of
bordisms and a germ of fields on its target lift to exactly one morphism of bordisms with fields. -/
theorem existsUnique_lift (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0})
    {A B : Bordism S x.1.1.unop x.1.2 x.2.unop} (φ : A ⟶ B) (t : FieldGerm D B.family B.core n) :
    ∃! s : FieldGerm D A.family A.core n,
      ∃ ψ : FieldBordismHom (⟨A, s⟩ : FieldBordismObj D (x, n)) ⟨B, t⟩, ψ.1 = φ := by
  refine (existsUnique_congr fun s => ?_).1 (existsUnique_source φ t)
  exact ⟨fun h => ⟨⟨φ, h⟩, rfl⟩, fun ⟨ψ, hψ⟩ => hψ ▸ ψ.2⟩

/-- The fields with one simplicial set of values on every family. -/
def constantFields (S : StructuredSite) (d : ℕ) (T : SSet.{0}) : (S.FEmb d)ᵒᵖ ⥤ SSet.{0} :=
  (Functor.const _).obj T

/-- The value of a germ of constant fields. -/
def value {X : S.FEmb d} {c : Set X.Tot} (s : FieldGerm (constantFields S d T) X c n) : T.obj n :=
  Quotient.lift (s := nearFieldSetoid (constantFields S d T) X c n) (fun s => s.2)
    (fun _ _ ⟨_, _, _, _, e⟩ => e) s

/-- The germ of constant fields with a given value. -/
abbrev ofValue {X : S.FEmb d} {c : Set X.Tot} (t : T.obj n) :
    FieldGerm (constantFields S d T) X c n :=
  fieldGerm c t

/-- Germs of constant fields are given by their values. -/
theorem ofValue_value {X : S.FEmb d} {c : Set X.Tot} (s : FieldGerm (constantFields S d T) X c n) :
    ofValue (value s) = s := by
  induction s using Quotient.ind with | _ s => ?_
  exact Quotient.sound (s := nearFieldSetoid (constantFields S d T) X c n)
    ⟨s.1.1, s.1.2, le_top, le_rfl, rfl⟩

/-- The value of a pullback. -/
theorem value_pullback {X Y : S.FEmb d} {c : Set X.Tot} {c' : Set Y.Tot} {n' : SimplexCategoryᵒᵖ}
    (a : X ⟶ Y) (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c') (θ : n ⟶ n')
    (s : FieldGerm (constantFields S d T) Y c' n) :
    value (s.pullback a h θ) = T.map θ (value s) := by
  induction s using Quotient.ind with | _ s => ?_
  rfl

/-- A morphism for constant fields joins only equal values. -/
theorem constant_hom_eq {P Q : FieldBordismObj (constantFields S d T) (x, n)}
    (φ : FieldBordismHom P Q) : value P.2 = value Q.2 := by
  obtain ⟨σ, -, h⟩ := φ.2
  exact (T.map_id_apply _ _).symm.trans ((value_pullback _ _ _ _).symm.trans
    ((congrArg value h).trans ((value_pullback _ _ _ _).trans (T.map_id_apply _ _))))

/-- Constant fields of one value correspond under every span. -/
theorem constant_correspond {A B : Bordism S x.1.1.unop x.1.2 x.2.unop} (σ : Bordism.Span A B)
    (t : T.obj n) : FieldsCorrespond (constantFields S d T) σ (ofValue t) (ofValue t) := by
  have key : ∀ {X Y : S.FEmb d} {c : Set X.Tot} {c' : Set Y.Tot} (a : X ⟶ Y)
      (h : ∀ x ∈ c, S.reduction.map a.total x ∈ c'),
      (ofValue t : FieldGerm (constantFields S d T) Y c' n).pullback a h (𝟙 n) = ofValue t :=
    fun a h => (pullback_fieldGerm a h (𝟙 n) _).trans
      (congrArg (fieldGerm _) (T.map_id_apply _ t))
  exact (key _ _).trans (key (spanRight σ) _).symm

/-- With a fixed simplicial set of fields on every family one gets the product of the bordisms with
that simplicial set. -/
def constantIso (T : SSet.{0}) :
    fieldBordismSpace S d (constantFields S d T) ≅ upleBordism S d ⋙ tensorRight T := by
  let F : ∀ (x : BordismIndex S d) (n : SimplexCategoryᵒᵖ),
      FieldBordismObj (constantFields S d T) (x, n) ⥤
        Bordism S x.1.1.unop x.1.2 x.2.unop :=
    fun _ _ => { obj := fun P => P.1, map := fun φ => φ.1 }
  let G : ∀ (x : BordismIndex S d) (n : SimplexCategoryᵒᵖ) (t : T.obj n),
      Bordism S x.1.1.unop x.1.2 x.2.unop ⥤
        FieldBordismObj (constantFields S d T) (x, n) := fun x n t =>
    { obj := fun A => ⟨A, ofValue t⟩
      map := fun φ => ⟨φ, by
        induction φ using Quotient.ind with | _ σ => exact ⟨σ, rfl, constant_correspond σ t⟩⟩
      map_id := fun _ => Subtype.ext rfl
      map_comp := fun _ _ => Subtype.ext rfl }
  refine NatIso.ofComponents (fun x => NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun s => ((s ⋙ F x n : ComposableArrows _ _), value (s.obj 0).2)
      invFun := fun p => (p.1 ⋙ G x n p.2 : ComposableArrows _ _)
      left_inv := ?_
      right_inv := fun _ => rfl }) ?_) ?_
  · intro s
    have h : ∀ i, (⟨(s.obj i).1, ofValue (value (s.obj 0).2)⟩ :
        FieldBordismObj (constantFields S d T) (x, n)) = s.obj i := fun i =>
      congrArg (Sigma.mk (s.obj i).1) ((congrArg ofValue
        (constant_hom_eq (s.map (homOfLE (Fin.zero_le i))))).trans (ofValue_value _))
    exact Functor.hext h fun i j f => FieldBordismHom.heq_ext (h i) (h j) HEq.rfl
  · intro n n' θ
    ext s
    refine Prod.ext ?_ ((value_pullback _ _ _ _).trans (congrArg (T.map θ)
      (constant_hom_eq (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm))
    exact congrArg (fun H => (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ s ⋙ F x n ⋙ H)
      (Bordism.transformFunctor_id x.1.1.unop x.1.2 x.2.unop)
  · intro x y f
    ext n s
    exact Prod.ext rfl ((value_pullback _ _ _ _).trans (T.map_id_apply _ _))

/-- With one field on every family the simplicial presheaf is that of bordisms, structure maps
included. -/
theorem nonempty_natIso_upleBordism :
    Nonempty (fieldBordismSpace S d (constantFields S d (𝟙_ SSet)) ≅ upleBordism S d) :=
  ⟨constantIso _ ≪≫ Functor.isoWhiskerLeft _ (rightUnitorNatIso SSet) ≪≫
    Functor.rightUnitor _⟩

/-- Without fields there are no bordisms with fields. -/
theorem isEmpty_of_empty (n : ℕ) :
    IsEmpty (((fieldBordismSpace S d (constantFields S d ((Functor.const _).obj PEmpty))).obj
      x).obj (op ⦋n⦌)) :=
  ⟨fun s => (value (s.obj 0).2).elim⟩

/-- The bordisms with fields in a fixed simplicial set, at one index. -/
abbrev constantSpace (x : BordismIndex S d) (T : SSet.{0}) : SSet.{0} :=
  (fieldBordismSpace S d (constantFields S d T)).obj x

/-- A bordism with a field of a fixed simplicial set, as a vertex. -/
def constantVertex (A : Bordism S x.1.1.unop x.1.2 x.2.unop) (t : T.obj (op ⦋0⦌)) :
    (constantSpace x T).obj (op ⦋0⦌) :=
  vertex _ A (ofValue t)

/-- Two fields of a fixed simplicial set on one bordism are joined by an edge exactly when an edge
of the simplicial set joins them. -/
theorem exists_edge_constant_iff (A : Bordism S x.1.1.unop x.1.2 x.2.unop)
    (t t' : T.obj (op ⦋0⦌)) :
    (∃ e, (constantSpace x T).δ 1 e = constantVertex A t ∧
      (constantSpace x T).δ 0 e = constantVertex A t') ↔ ∃ e, T.δ 1 e = t ∧ T.δ 0 e = t' := by
  let B := (upleBordism S d).obj x
  let Φ : constantSpace x T ≅ B ⊗ T := (constantIso T).app x
  have key : ∀ i (e : (constantSpace x T).obj (op ⦋1⦌)),
      Φ.hom.app _ ((constantSpace x T).δ i e) = _ :=
    fun i e => NatTrans.naturality_apply Φ.hom (SimplexCategory.δ i).op e
  constructor
  · rintro ⟨e, h, h'⟩
    exact ⟨(Φ.hom.app _ e).2,
      (congrArg Prod.snd (key 1 e)).symm.trans (congrArg (fun v => (Φ.hom.app _ v).2) h),
      (congrArg Prod.snd (key 0 e)).symm.trans (congrArg (fun v => (Φ.hom.app _ v).2) h')⟩
  · rintro ⟨e, rfl, rfl⟩
    let a : B.obj (op ⦋0⦌) := ComposableArrows.mk₀ A
    let y := Φ.inv.app (op ⦋1⦌) (B.σ 0 a, e)
    have hy : Φ.hom.app _ y = (B.σ 0 a, e) := by
      change (Φ.inv ≫ Φ.hom).app _ _ = _
      rw [Iso.inv_hom_id]
      rfl
    have hinj : Function.Injective (Φ.hom.app (op ⦋0⦌)) :=
      ((Φ.app (op ⦋0⦌)).toEquiv).injective
    refine ⟨y, hinj ((key 1 y).trans ?_), hinj ((key 0 y).trans ?_)⟩ <;> rw [hy]
    · exact Prod.ext ((B.δ_comp_σ_succ_apply 0 a).trans (ComposableArrows.ext₀ rfl)) rfl
    · exact Prod.ext ((B.δ_comp_σ_self_apply 0 a).trans (ComposableArrows.ext₀ rfl)) rfl

/-- No edge joins the plane cut along the axes with one of two isolated fields to the plane with the
other. -/
theorem not_exists_edge_plane :
    let x : BordismIndex manifolds 2 :=
      ((op ⟨pointCart.obj, pointCart.property⟩, FinPointed.of 1), op fun _ => ⦋0⦌)
    let T : SSet.{0} := (Functor.const _).obj Bool
    let A := boxBordism (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    ¬ ∃ e, (constantSpace x T).δ 1 e = constantVertex A false ∧
      (constantSpace x T).δ 0 e = constantVertex A true :=
  fun h => let ⟨_, h, h'⟩ := (exists_edge_constant_iff _ _ _).1 h
    Bool.false_ne_true (h.symm.trans h')

/-- A morphism over the identity germ joins two germs of fields on one bordism exactly when they are
equal. -/
theorem exists_edge_id_iff (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (A : Bordism S x.1.1.unop x.1.2 x.2.unop)
    (s t : FieldGerm D A.family A.core n) :
    (∃ φ : FieldBordismHom (⟨A, s⟩ : FieldBordismObj D (x, n)) ⟨A, t⟩, φ.1 = 𝟙 A) ↔ s = t := by
  have key : ∃ φ : FieldBordismHom (⟨A, t⟩ : FieldBordismObj D (x, n)) ⟨A, t⟩, φ.1 = 𝟙 A :=
    ⟨⟨𝟙 A, _, rfl, fieldsCorrespond_refl t⟩, rfl⟩
  exact ⟨fun h => (existsUnique_lift D (𝟙 A) t).unique h key, fun h => h ▸ key⟩

/-- Two fields on the family of one bordism give one vertex exactly when they agree on an open
neighbourhood of the core. -/
theorem vertex_eq_iff (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (A : Bordism S x.1.1.unop x.1.2 x.2.unop)
    (s t : (D.obj (op A.family)).obj (op ⦋0⦌)) :
    vertex D A (fieldGerm _ s) = vertex D A (fieldGerm _ t) ↔ ∃ O : Opens A.family.Tot,
      A.core ⊆ O ∧ (D.map (openPartIncl A.family O).op).app _ s =
        (D.map (openPartIncl A.family O).op).app _ t := by
  rw [← fieldGerm_eq_iff]
  refine ⟨fun h => ?_, fun h => congrArg (vertex D A) h⟩
  have h' : (⟨A, fieldGerm _ s⟩ : FieldBordismObj D (x, op ⦋0⦌)) = ⟨A, fieldGerm _ t⟩ :=
    congrArg (fun v => v.obj 0) h
  exact eq_of_heq (Sigma.mk.inj h').2

/-- On vertices a structure map carries the bordism by the change of bordisms and pulls the field
back along the change of base. -/
theorem map_vertex (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) {y : BordismIndex S d} (φ : x ⟶ y)
    (A : Bordism S x.1.1.unop x.1.2 x.2.unop) (s : (D.obj (op A.family)).obj (op ⦋0⦌)) :
    ((fieldBordismSpace S d D).map φ).app (op ⦋0⦌) (vertex D A (fieldGerm _ s)) =
      vertex D (A.transform φ.1.1.unop φ.1.2 φ.2.unop) (fieldGerm _
        ((D.map (FEmb.trivialBaseChange A.manifold A.dim_eq φ.1.1.unop).op).app (op ⦋0⦌) s)) := by
  refine ComposableArrows.ext₀ (congrArg (Sigma.mk _) ?_)
  exact (pullback_fieldGerm _ _ _ s).trans
    (congrArg (fun v => fieldGerm _ ((D.map _).app _ v)) ((D.obj _).map_id_apply _ s))

/-- Relabelling and removing or repeating cuts keep the field. -/
theorem map_vertex_keeps_field (D : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) {l' : FinPointed}
    {m' : (Multisimplex d)ᵒᵖ} (F : x.1.2 ⟶ l') (f : x.2 ⟶ m')
    (A : Bordism S x.1.1.unop x.1.2 x.2.unop) (s : (D.obj (op A.family)).obj (op ⦋0⦌)) :
    let φ : x ⟶ ((x.1.1, l'), m') := ((𝟙 x.1.1, F), f)
    ((fieldBordismSpace S d D).map φ).app (op ⦋0⦌) (vertex D A (fieldGerm _ s)) =
      vertex (x := ((x.1.1, l'), m')) D (A.transform (𝟙 _) F f.unop)
        (fieldGerm (X := A.family) _ s) := by
  intro φ
  have h : FEmb.trivialBaseChange A.manifold A.dim_eq (𝟙 x.1.1.unop) = 𝟙 _ :=
    FEmb.hom_ext prod.map_id_id rfl
  refine (map_vertex D φ A s).trans (congrArg (fun v => vertex (x := ((x.1.1, l'), m')) D
    (A.transform (𝟙 _) F f.unop) (fieldGerm (X := A.family) _ v)) ?_)
  exact (congrArg (fun e => (D.map (Quiver.Hom.op e)).app (op ⦋0⦌) s) h).trans
    (congrArg (fun e : D.obj (op A.family) ⟶ _ => e.app (op ⦋0⦌) s) (D.map_id _))

/-- The exchange of the two points. -/
def swapTwoPoints : StructuredManifoldSite.SiteSanity.twoPoints ⟶
    StructuredManifoldSite.SiteSanity.twoPoints :=
  haveI : DiscreteTopology StructuredManifoldSite.SiteSanity.twoPoints := ⟨rfl⟩
  ⟨fun x => ⟨1 - x.1, by
    obtain ⟨v, rfl | rfl⟩ := x
    · exact Or.inr (sub_zero (1 : ℝ))
    · exact Or.inl (sub_self (1 : ℝ))⟩, contMDiff_of_discreteTopology⟩

/-- The base point. -/
def pointBase : manifolds.StCart := ⟨point, 0, point_isDiffeomorphicEuclidean_zero⟩

/-- The projection of the two points times the point to the two points. -/
def toTwoPoints : (manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints ⨯
    pointBase.obj : manifolds.Obj) ⟶
    manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints :=
  prod.fst

/-- The map of the two points to the base. -/
def twoPointsToBase : manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints ⟶
    pointBase.obj :=
  (ContMDiffMap.const default : StructuredManifoldSite.SiteSanity.twoPoints ⟶ point)

/-- The two points over the point, as the two points times the point. -/
def ofTwoPoints : manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints ⟶
    (manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints ⨯ pointBase.obj :
      manifolds.Obj) :=
  prod.lift (𝟙 _) twoPointsToBase

theorem toTwoPoints_ofTwoPoints : toTwoPoints ≫ ofTwoPoints = 𝟙 _ := prod.hom_ext
  (by rw [toTwoPoints, ofTwoPoints, Category.assoc, prod.lift_fst, Category.comp_id,
    Category.id_comp])
  (isTerminalPoint.hom_ext _ _)

theorem ofTwoPoints_toTwoPoints : ofTwoPoints ≫ toTwoPoints = 𝟙 _ := prod.lift_fst _ _

/-- The two points over the point. -/
abbrev twoPointsFamily : manifolds.FEmb 0 :=
  FEmb.trivial manifolds StructuredManifoldSite.SiteSanity.twoPoints rfl pointBase

/-- A point of the two points times the point, as one of the two points. -/
def pointOf (x : twoPointsFamily.Tot) : StructuredManifoldSite.SiteSanity.twoPoints :=
  manifolds.reduction.map toTwoPoints x

/-- One of the two points, as a point of the two points times the point. -/
def atPoint (p : StructuredManifoldSite.SiteSanity.twoPoints) : twoPointsFamily.Tot :=
  manifolds.reduction.map ofTwoPoints p

theorem pointOf_atPoint (p : StructuredManifoldSite.SiteSanity.twoPoints) :
    pointOf (atPoint p) = p :=
  (map_comp_apply ofTwoPoints toTwoPoints p).symm.trans ((congrArg
    (fun f : manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints ⟶
      manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints =>
        manifolds.reduction.map f p) ofTwoPoints_toTwoPoints).trans rfl)

theorem injective_pointOf : Function.Injective pointOf :=
  Function.LeftInverse.injective (g := atPoint) fun x => by
    change manifolds.reduction.map ofTwoPoints (manifolds.reduction.map toTwoPoints x) = x
    rw [← map_comp_apply, toTwoPoints_ofTwoPoints, map_id_apply]

instance : DiscreteTopology twoPointsFamily.Tot :=
  have h : DiscreteTopology StructuredManifoldSite.SiteSanity.twoPoints := ⟨rfl⟩
  @DiscreteTopology.of_continuous_injective _ _ _ _ h pointOf
    (manifolds.reduction.map toTwoPoints).contMDiff.continuous injective_pointOf

/-- The two points, labelled in some way, as a bordism. -/
def twoPointsBordism (label : StructuredManifoldSite.SiteSanity.twoPoints → Option (Fin 1)) :
    Bordism manifolds pointBase 1 (fun i : Fin 0 => i.elim0) :=
  have hreg : ∀ (s : Finset (Fin 0)) (t : ↥s → ℝ) (u : twoPointsFamily.Bas),
      twoPointsFamily.IsFiberwiseRegularValueAt (fun _ => (0 : ↥s → ℝ)) t u :=
    fun s t u x _ _ w => ⟨0, map_zero _, (map_zero _).trans (funext fun i => i.1.elim0)⟩
  let C : twoPointsFamily.CutGrid (fun i : Fin 0 => i.elim0) :=
    { tuple := fun i => i.elim0
      transversal := fun s _ => ⟨fun _ => 0, ⟨contMDiff_const,
        by simp [hreg], by simp [hreg], hreg s 0⟩, fun i => i.1.elim0⟩ }
  { manifold := StructuredManifoldSite.SiteSanity.twoPoints
    dim_eq := rfl
    grid := C
    partition := fun x => label (pointOf x)
    isLocallyConstant := .of_discrete _
    isProperMap_core := fun j j' _ => by
      have : Finite StructuredManifoldSite.SiteSanity.twoPoints :=
        inferInstanceAs (Finite ({0, 1} : Set ℝ))
      have : Finite twoPointsFamily.Tot := Finite.of_injective pointOf injective_pointOf
      exact Continuous.isProperMap (ContMDiff.continuous (ContMDiffMap.contMDiff
        (manifolds.reduction.map twoPointsFamily.proj)) |>.comp continuous_subtype_val) }

/-- The core consists of the points outside the trash bin. -/
theorem mem_core_twoPoints {label : StructuredManifoldSite.SiteSanity.twoPoints → Option (Fin 1)}
    {x : (twoPointsBordism label).family.Tot} :
    x ∈ (twoPointsBordism label).core ↔ label (pointOf x) ≠ none :=
  ⟨fun h => h.2, fun h => ⟨mem_iInter.2 fun i : Fin 0 => i.elim0, h⟩⟩

/-- The functions on the total spaces with values in `Bool`, pulled back by composition. -/
def functions (S : StructuredSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ Type where
  obj Y := Y.unop.Tot → Bool
  map f := ↾fun g x => g (S.reduction.map f.unop.total x)
  map_id _ := ConcreteCategory.hom_ext _ _ fun g => funext fun x => congrArg g (map_id_apply x)
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun g => funext fun x =>
    congrArg g (map_comp_apply f'.unop.total f.unop.total x)

/-- The fields given by the functions on the total spaces with values in `Bool`. -/
def functionFields (S : StructuredSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ SSet.{0} :=
  functions S d ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Functions with one germ have equal values. -/
theorem eqOn_of_fieldGerm_eq {X : S.FEmb d} {c : Set X.Tot} {f g : X.Tot → Bool}
    (h : (fieldGerm c f : FieldGerm (functionFields S d) X c n) = fieldGerm c g) : EqOn f g c := by
  intro x hx
  obtain ⟨O, hO, e⟩ := fieldGerm_eq_iff.1 h
  obtain ⟨y, rfl⟩ := (range_openIncl X.total O).superset (hO hx)
  exact congrFun e y

/-- The two points, both labelled, as a bordism. -/
abbrev twoLabelled : Bordism manifolds pointBase 1 (fun i : Fin 0 => i.elim0) :=
  twoPointsBordism fun _ => some 0

/-- The germ of the function which is true at the point `0` alone. -/
def atZero : FieldGerm (functionFields manifolds 0) twoLabelled.family twoLabelled.core (op ⦋0⦌) :=
  fieldGerm _ fun x : twoPointsFamily.Tot => decide ((pointOf x).1 = (0 : ℝ))

/-- The germ of the function which is true at the point `1` alone. -/
def atOne : FieldGerm (functionFields manifolds 0) twoLabelled.family twoLabelled.core (op ⦋0⦌) :=
  fieldGerm _ fun x : twoPointsFamily.Tot => decide ((pointOf x).1 = (1 : ℝ))

/-- The exchange of the two points, on the bordism. -/
def swapTotal : twoPointsFamily.total ⟶ twoPointsFamily.total :=
  prod.map (manifolds.embedding.map swapTwoPoints) (𝟙 _)

theorem swapTotal_swapTotal : swapTotal ≫ swapTotal = 𝟙 twoPointsFamily.total := by
  have hswap : swapTwoPoints ≫ swapTwoPoints = 𝟙 _ :=
    ContMDiffMap.ext fun x => Subtype.ext (sub_sub_cancel (1 : ℝ) x.1)
  have h : manifolds.embedding.map swapTwoPoints ≫ manifolds.embedding.map swapTwoPoints = 𝟙 _ :=
    hswap
  exact (prod.map_map _ _ _ _).trans
    ((congrArg₂ prod.map h (Category.id_comp _)).trans prod.map_id_id)

theorem pointOf_swapTotal (x : twoPointsFamily.Tot) :
    (pointOf (manifolds.reduction.map swapTotal x)).1 = 1 - (pointOf x).1 :=
  congrArg Subtype.val (((map_comp_apply swapTotal toTwoPoints x).symm.trans (congrArg
    (fun f : twoPointsFamily.total ⟶
      manifolds.embedding.obj StructuredManifoldSite.SiteSanity.twoPoints =>
        manifolds.reduction.map f x) (prod.map_fst _ _))).trans (map_comp_apply _ _ x))

/-- The span of the exchange. -/
def swapSpan : Bordism.Span twoLabelled twoLabelled :=
  { obj := twoPointsFamily.total
    left := 𝟙 _
    right := swapTotal
    openEmbedding_left := openEmbedding_id _
    openEmbedding_right := @isStructuredOpenEmbedding_of_iso _ _ manifolds.reduction _ _ swapTotal
      ⟨swapTotal, swapTotal_swapTotal, swapTotal_swapTotal⟩
    over_base := isTerminalPoint.hom_ext _ _
    lt_eq := fun i => i.elim0
    eq_eq := fun i => i.elim0
    gt_eq := fun i => i.elim0
    partition_eq := fun _ => rfl
    core_left := fun x _ => ⟨x, map_id_apply x⟩
    core_right := fun x _ => ⟨manifolds.reduction.map swapTotal x,
      (map_comp_apply swapTotal swapTotal x).symm.trans
        ((congrArg (fun f : twoPointsFamily.total ⟶ twoPointsFamily.total =>
          manifolds.reduction.map f x) swapTotal_swapTotal).trans (map_id_apply x))⟩ }

/-- Under the exchange of the points the two functions correspond. -/
theorem correspond_swap :
    FieldsCorrespond (functionFields manifolds 0) swapSpan atZero atOne := by
  refine (pullback_fieldGerm (spanLeft swapSpan) _ (𝟙 (op ⦋0⦌)) _).trans
    ((congrArg (fieldGerm _) (funext fun x : twoPointsFamily.Tot => ?_)).trans
      (pullback_fieldGerm (spanRight swapSpan) _ (𝟙 (op ⦋0⦌)) _).symm)
  change decide ((pointOf (manifolds.reduction.map (𝟙 _) x)).1 = (0 : ℝ)) =
    decide ((pointOf (manifolds.reduction.map swapTotal x)).1 = (1 : ℝ))
  rw [decide_eq_decide, pointOf_swapTotal, sub_eq_self]
  exact iff_of_eq (congrArg (fun y => (pointOf y).1 = (0 : ℝ)) (map_id_apply x))

/-- The two functions have different germs. -/
theorem atZero_ne_atOne : atZero ≠ atOne := fun h => by
  let p : StructuredManifoldSite.SiteSanity.twoPoints := ⟨0, Or.inl rfl⟩
  have e : decide ((pointOf (atPoint p)).1 = (0 : ℝ)) =
      decide ((pointOf (atPoint p)).1 = (1 : ℝ)) :=
    eqOn_of_fieldGerm_eq h (mem_core_twoPoints.2 (Option.some_ne_none _))
  have hp : (pointOf (atPoint p)).1 = (0 : ℝ) := congrArg Subtype.val (pointOf_atPoint p)
  simp [hp] at e

/-- The index of the two points. -/
abbrev pointIndex : BordismIndex manifolds 0 × SimplexCategoryᵒᵖ :=
  (((op pointBase, FinPointed.of 1), op fun i : Fin 0 => i.elim0), op ⦋0⦌)

/-- The exchange of the two points is not the identity germ. -/
theorem mk_swapSpan_ne : Bordism.Germ.mk swapSpan ≠ 𝟙 twoLabelled := fun h =>
  atZero_ne_atOne ((existsUnique_source (𝟙 twoLabelled) atOne).unique ⟨_, h, correspond_swap⟩
    ⟨_, rfl, fieldsCorrespond_refl _⟩)

/-- Two labelled points carry two germs of functions that a morphism over the exchange of the points
joins, although no morphism over the identity germ does. -/
theorem exists_edge_germ_matters :
    ∃ (x : BordismIndex manifolds 0 × SimplexCategoryᵒᵖ) (D : (manifolds.FEmb 0)ᵒᵖ ⥤ SSet.{0})
      (A : Bordism manifolds x.1.1.1.unop x.1.1.2 x.1.2.unop)
      (s t : FieldGerm D A.family A.core x.2),
      Nonempty (FieldBordismHom (⟨A, s⟩ : FieldBordismObj D x) ⟨A, t⟩) ∧
        ¬ ∃ φ : FieldBordismHom (⟨A, s⟩ : FieldBordismObj D x) ⟨A, t⟩, φ.1 = 𝟙 A :=
  ⟨pointIndex, _, twoLabelled, atZero, atOne,
    ⟨⟨Bordism.Germ.mk swapSpan, swapSpan, rfl, correspond_swap⟩⟩,
    fun h => atZero_ne_atOne ((exists_edge_id_iff _ _ _ _).1 h)⟩

/-- A span under which the function true at one point alone corresponds to itself has the identity
germ. -/
theorem germ_eq_id_of_correspond {σ : Bordism.Span twoLabelled twoLabelled}
    (h : FieldsCorrespond (functionFields manifolds 0) σ atZero atZero) :
    Bordism.Germ.mk σ = 𝟙 twoLabelled := by
  have hcore : ∀ x : twoPointsFamily.Tot, x ∈ twoLabelled.core := fun x =>
    mem_core_twoPoints.2 (Option.some_ne_none _)
  obtain ⟨k, hk⟩ := openEmbedding_exists_lift σ.openEmbedding_left (𝟙 twoPointsFamily.total)
    fun x => σ.core_left (hcore x)
  have hke : IsStructuredOpenEmbedding manifolds.reduction k :=
    openEmbedding_of_comp (hk.symm ▸ openEmbedding_id _) σ.openEmbedding_left
  let g : twoPointsFamily.total ⟶ twoPointsFamily.total := k ≫ σ.right
  let b : twoPointsFamily ⟶ twoPointsFamily :=
    FEmb.trivialHom (U := pointBase) g (isTerminalPoint.hom_ext _ _)
      (openEmbedding_comp hke σ.openEmbedding_right)
  have h' := h.pullback_eq (c := univ) (𝟙 twoPointsFamily) b k hk.symm rfl rfl (fun _ _ => hcore _)
    (fun _ _ => hcore _) (𝟙 _)
  have e : ∀ x : twoPointsFamily.Tot,
      decide ((pointOf x).1 = (0 : ℝ)) =
        decide ((pointOf (manifolds.reduction.map g x)).1 = (0 : ℝ)) := fun x =>
    (congrArg (fun y => decide ((pointOf y).1 = (0 : ℝ))) (map_id_apply x)).symm.trans
      (eqOn_of_fieldGerm_eq ((pullback_fieldGerm (𝟙 twoPointsFamily) _ (𝟙 _) _).symm.trans
        (h'.trans (pullback_fieldGerm b _ (𝟙 _) _))) (mem_univ x))
  have e' : ∀ x : twoPointsFamily.Tot, pointOf (manifolds.reduction.map g x) = pointOf x := by
    intro x
    have e := e x
    rw [decide_eq_decide] at e
    generalize pointOf (manifolds.reduction.map g x) = v at e
    generalize pointOf x = u at e
    obtain ⟨u, rfl | rfl⟩ := u <;> obtain ⟨v, rfl | rfl⟩ := v <;>
      first | rfl | (exact absurd (e.1 rfl) one_ne_zero) | (exact absurd (e.2 rfl) one_ne_zero)
  have key : ∀ {X Y : SmallSmoothManifoldCat} {f g : X ⟶ Y}, (∀ x, f x = g x) → f = g :=
    fun h => ContMDiffMap.ext h
  have hg : g = 𝟙 _ := key (X := twoPointsFamily.total) fun x => injective_pointOf (e' x)
  exact Bordism.Germ.sound twoPointsFamily.total k (𝟙 _) hke
    (hk.trans (Category.comp_id _).symm) (hg.trans (Category.comp_id _).symm)
    fun x _ => ⟨x, by rw [hk]; exact map_id_apply x⟩

/-- The two labelled points have more than one loop, but only one under which the function true at
one of them alone corresponds to itself: a morphism lies over the germ along which the fields
correspond. -/
theorem exists_loops_fewer_than_germs :
    ∃ (x : BordismIndex manifolds 0 × SimplexCategoryᵒᵖ) (D : (manifolds.FEmb 0)ᵒᵖ ⥤ SSet.{0})
      (A : Bordism manifolds x.1.1.1.unop x.1.1.2 x.1.2.unop) (s : FieldGerm D A.family A.core x.2),
      Nontrivial (A ⟶ A) ∧
        Subsingleton (FieldBordismHom (⟨A, s⟩ : FieldBordismObj D x) ⟨A, s⟩) := by
  refine ⟨pointIndex, functionFields manifolds 0, twoLabelled, atZero,
    ⟨⟨_, _, mk_swapSpan_ne⟩⟩, ⟨fun φ ψ => Subtype.ext ?_⟩⟩
  obtain ⟨σ, hσ, hs⟩ := φ.2
  obtain ⟨τ, hτ, ht⟩ := ψ.2
  exact (hσ.symm.trans (germ_eq_id_of_correspond hs)).trans
    ((germ_eq_id_of_correspond ht).symm.trans hτ)

/-- Only the field near the core counts: two points of which one is in the trash bin carry a field
that is defined near the other point alone, although no field exists on the two points. -/
theorem exists_vertex_isEmpty_fields :
    ∃ (x : BordismIndex manifolds 0) (D : (manifolds.FEmb 0)ᵒᵖ ⥤ SSet.{0})
      (A : Bordism manifolds x.1.1.unop x.1.2 x.2.unop),
      IsEmpty ((D.obj (op A.family)).obj (op ⦋0⦌)) ∧
        Nonempty (FieldGerm D A.family A.core (op ⦋0⦌)) := by
  let p : StructuredManifoldSite.SiteSanity.twoPoints := ⟨0, Or.inl rfl⟩
  let q : StructuredManifoldSite.SiteSanity.twoPoints := ⟨1, Or.inr rfl⟩
  have hpq : atPoint q ≠ atPoint p := fun h => one_ne_zero
    (congrArg Subtype.val ((pointOf_atPoint q).symm.trans ((congrArg pointOf h).trans
      (pointOf_atPoint p))))
  let O : Opens twoPointsFamily.Tot := ⟨{atPoint p}, isOpen_discrete _⟩
  have hO : ∀ y : (openPart twoPointsFamily O).Tot,
      manifolds.reduction.map (openIncl twoPointsFamily.total O) y = atPoint p := fun y =>
    (range_openIncl twoPointsFamily.total O).subset ⟨y, rfl⟩
  classical
  refine ⟨pointIndex.1, yoneda.obj (openPart twoPointsFamily O),
    twoPointsBordism fun x => if x = p then some 0 else none, ⟨fun f => hpq ?_⟩,
    ⟨Quotient.mk (nearFieldSetoid _ _ _ _) ⟨⟨O, fun x hx => ?_⟩, 𝟙 (openPart twoPointsFamily O)⟩⟩⟩
  · let f' : twoPointsFamily ⟶ openPart twoPointsFamily O := f
    have hf := f'.isFiberwiseOpenEmbedding
    rw [show f'.base = 𝟙 pointBase.obj from isTerminalPoint.hom_ext _ _] at hf
    refine hf.openEmbedding_of_id.2.1.injective
      ((openEmbedding_openIncl twoPointsFamily.total O).2.1.injective ((hO _).trans (hO _).symm))
  · have := mem_core_twoPoints.1 hx
    have hxp : pointOf x = p := by
      by_contra h
      exact this (if_neg h)
    exact injective_pointOf (hxp.trans (pointOf_atPoint p).symm)

end

end Export.FieldBordismTest
