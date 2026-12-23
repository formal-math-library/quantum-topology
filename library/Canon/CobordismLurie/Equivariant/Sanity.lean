import Canon.CobordismLurie.Equivariant
import Canon.HigherCat.SingularAction
import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.DiscreteAction
import Canon.Lemmas.HigherCat.Anodyne
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Module.PUnit
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tests for free actions, composition of equivariant maps and the action on mapping spaces

The regular action and the universal space are free, a trivial action of a nontrivial group is
not, and freeness on vertices does not give freeness on edges.  Composition of equivariant maps
is functorial and is composition of maps inside the mapping spaces.  The map to the
homotopy fixed points of the mapping space lies over the inclusion of the equivariant maps into
all maps.
-/

namespace CobordismLurie.EquivariantSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

open homotopyFixedPoints (universalSpace)

universe u

/-! ### Free actions -/

/-- An action of a simplicial group is free at every level exactly when in every dimension only
the unit fixes a simplex. -/
theorem free_iff_stabilisers (G P : SSet.{u}) [GrpObj G] [ModObj G P] :
    IsLevelwiseFree G P ↔
      ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (p : P.obj c),
        smulApp G P g p = p → g = oneApp G c := by
  constructor
  · intro h c g p hg
    exact h c p (hg.trans (oneApp_smulApp G P p).symm)
  · intro h c p g g' e
    have e' := congrArg (smulApp G P (invApp G g')) e
    change smulApp G P (invApp G g') (smulApp G P g p) =
      smulApp G P (invApp G g') (smulApp G P g' p) at e'
    rw [← mulApp_smulApp, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp] at e'
    exact mulApp_left_cancel G ((h c _ p e').trans (invApp_mulApp G g').symm)

/-- The universal space is free. -/
theorem universalSpace_free (G : SSet.{u}) [GrpObj G] : IsLevelwiseFree G (universalSpace G) :=
  (free_iff_stabilisers G _).2 fun _ g x => HigherCat.universalSpace_free G g x

/-- A group acts freely on itself by multiplication. -/
theorem regular_free (G : SSet.{u}) [GrpObj G] :
    letI := ModObj.regular G
    IsLevelwiseFree G G :=
  fun _ p _ _ e => mulApp_right_cancel G (c := p) e

/-- For a discrete group acting on a set, levelwise freeness is freeness of the action. -/
theorem discrete_free_iff (Γ S : Type u) [Group Γ] [MulAction Γ S] :
    IsLevelwiseFree (discreteSSet Γ) (discreteSSet S) ↔
      ∀ (γ : Γ) (s : S), γ • s = s → γ = 1 :=
  (free_iff_stabilisers _ _).trans
    ⟨fun h γ s e => h (op ⦋0⦌) γ s e, fun h _ g p e => h g p e⟩

/-- The permutations of three letters do not act freely on the letters. -/
theorem perm_three_not_free :
    ¬ IsLevelwiseFree (discreteSSet (Equiv.Perm (Fin 3))) (discreteSSet (Fin 3)) := fun h =>
  absurd ((discrete_free_iff _ _).1 h (Equiv.swap 0 1) 2 (by decide)) (by decide)

/-- A subgroup of a group acts freely on it by translation. -/
theorem subgroup_translation_free (Γ : Type u) [Group Γ] (H : Subgroup Γ) :
    IsLevelwiseFree (discreteSSet H) (discreteSSet Γ) :=
  (discrete_free_iff _ _).2 fun γ s e => Subtype.ext ((mul_eq_right (a := (γ : Γ)) (b := s)).1 e)

/-- The permutations that keep two blocks of `m` and `n` letters apart act freely on all
permutations of the `m + n` letters. -/
theorem block_permutations_free (m n : ℕ) :
    IsLevelwiseFree (discreteSSet (Equiv.Perm.sumCongrHom (Fin m) (Fin n)).range)
      (discreteSSet (Equiv.Perm (Fin m ⊕ Fin n))) :=
  subgroup_translation_free _ _

/-- A group with a fixed base point added to it: the action is free away from the base point, and
is not free. -/
theorem pointed_not_free :
    (∀ γ x : Equiv.Perm Bool, γ • some x = some x → γ = 1) ∧
      ¬ IsLevelwiseFree (discreteSSet (Equiv.Perm Bool))
        (discreteSSet (Option (Equiv.Perm Bool))) :=
  ⟨fun γ x e => mul_eq_right.1 (Option.some.inj e : γ * x = x), fun h =>
    absurd ((discrete_free_iff _ _).1 h (Equiv.swap true false) none rfl) (by decide)⟩

/-- The product of a free simplicial set with any other, with the diagonal action, is free. -/
theorem tensor_free (G Q P : SSet.{u}) [GrpObj G] [ModObj G Q] [ModObj G P]
    (hQ : IsLevelwiseFree G Q) :
    letI := tensorModObj G Q P
    IsLevelwiseFree G (Q ⊗ P) :=
  fun c x _ _ e => hQ c x.1 (congrArg (fun y : (Q ⊗ P).obj c => y.1) e)

/-- Words in two letters move a natural number up by their length. -/
abbrev lengthAction : MulAction (FreeMonoid Bool) ℕ where
  smul w p := w.toList.length + p
  one_smul := Nat.zero_add
  mul_smul v w p := by
    show (v.toList ++ w.toList).length + p = v.toList.length + (w.toList.length + p)
    rw [List.length_append, Nat.add_assoc]

/-- For a monoid freeness is more than trivial stabilisers: only the empty word fixes a natural
number, and the two letters move zero to the same number. -/
theorem length_not_free :
    letI := lengthAction
    (∀ (w : FreeMonoid Bool) (p : ℕ), w • p = p → w = 1) ∧
      ¬ IsLevelwiseFree (discreteSSet (FreeMonoid Bool)) (discreteSSet ℕ) := by
  let := lengthAction
  refine ⟨fun w p (e : w.toList.length + p = p) => ?_, fun h => ?_⟩
  · exact FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero (by omega))
  · have e := @h (op ⦋0⦌) (0 : ℕ) (FreeMonoid.of true) (FreeMonoid.of false) rfl
    exact absurd (congrArg FreeMonoid.toList e) (by simp [FreeMonoid.toList_of])

/-- The simplicial group of singular simplices of the real line with addition. -/
abbrev realLine : SSet := ContinuousMap.yonedaPresheaf extSimplexTop (Multiplicative ℝ)

/-- The families of reals indexed by the vertices. -/
abbrev realVertices : SSet where
  obj n := Fin n.unop.len.succ → Multiplicative ℝ
  map θ := ↾fun x i => x (θ.unop.toOrderHom i)
  map_id n := by
    ext x i
    rfl
  map_comp θ τ := by
    ext x i
    rfl

/-- A simplex of the real line translates a family of reals by its values at the vertices. -/
abbrev vertexAction : ModObj realLine realVertices where
  smul :=
    { app := fun n => ↾fun x i =>
        (show C(HigherBord.ExtSimplex n.unop.len, Multiplicative ℝ) from x.1)
          (HigherBord.ExtSimplex.vertex i) * x.2 i
      naturality := fun n m θ => by
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        let a : C(HigherBord.ExtSimplex n.unop.len, Multiplicative ℝ) := x.1
        change a (extSimplexMap θ.unop (HigherBord.ExtSimplex.vertex i)) *
            x.2 (θ.unop.toOrderHom i) =
          a (HigherBord.ExtSimplex.vertex (θ.unop.toOrderHom i)) * x.2 (θ.unop.toOrderHom i)
        exact congrArg (fun t => a t * x.2 (θ.unop.toOrderHom i))
          (HigherBord.ExtSimplex.map_vertex _ i) }
  one_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact one_mul _
  mul_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact mul_assoc _ _ _

/-- Freeness in every dimension is more than freeness on vertices: the vertices of the real line
act freely on the vertices of the families of reals, and a loop at the unit fixes every edge. -/
theorem vertices_free_edges_not :
    letI := vertexAction
    (∀ p : realVertices.obj (op ⦋0⦌),
      Function.Injective fun g : realLine.obj (op ⦋0⦌) => smulApp realLine realVertices g p) ∧
    ¬ IsLevelwiseFree realLine realVertices := by
  let _ := vertexAction
  refine ⟨fun p g g' e => ?_, fun h => ?_⟩
  · let a : C(HigherBord.ExtSimplex 0, Multiplicative ℝ) := g
    let a' : C(HigherBord.ExtSimplex 0, Multiplicative ℝ) := g'
    refine ContinuousMap.ext fun t => ?_
    have ht : t = HigherBord.ExtSimplex.vertex 0 := by
      refine Subtype.ext (funext fun i => ?_)
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hi
      have h1 : t.1 0 = 1 :=
        (Fin.sum_univ_one t.1).symm.trans (HigherBord.ExtSimplex.sum_eq_one t)
      exact h1.trans (by simp [HigherBord.ExtSimplex.vertex])
    change a t = a' t
    rw [ht]
    exact mul_right_cancel (congrFun e 0 : a _ * p 0 = a' _ * p 0)
  · let g : C(HigherBord.ExtSimplex 1, Multiplicative ℝ) :=
      ⟨fun t => Multiplicative.ofAdd (t.1 0 * t.1 1), by
        exact continuous_ofAdd.comp (((continuous_apply 0).comp continuous_subtype_val).mul
          ((continuous_apply 1).comp continuous_subtype_val))⟩
    have hg : g = ContinuousMap.const _ 1 := (free_iff_stabilisers _ _).1 h (op ⦋1⦌) g 1 (by
      funext i
      change Multiplicative.ofAdd ((HigherBord.ExtSimplex.vertex i : HigherBord.ExtSimplex 1).1 0 *
        (HigherBord.ExtSimplex.vertex i : HigherBord.ExtSimplex 1).1 1) * 1 = 1
      rw [mul_one]
      refine (congrArg Multiplicative.ofAdd ?_).trans ofAdd_zero
      match i with
      | 0 => simp [HigherBord.ExtSimplex.vertex]
      | 1 => simp [HigherBord.ExtSimplex.vertex])
    have h2 := congrArg (fun f : C(HigherBord.ExtSimplex 1, Multiplicative ℝ) =>
      Multiplicative.toAdd (f ⟨![1 / 2, 1 / 2], by simp [Fin.sum_univ_two]; norm_num⟩)) hg
    simp [g] at h2

/-! ### Composition -/

/-- Composition with an equivariant map sends the vertex of an equivariant map to that of the
composite. -/
theorem postcompose_vertex {G P Y Y' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]
    [ModObj G Y'] (f : Y ⟶ Y') [IsModHom G f] (φ : P ⟶ Y)
    (a : (equivariantHom G P Y).toSSet.obj (op ⦋0⦌))
    (ha : a.1 = Functor.HomObj.ofNatTrans φ) :
    ((equivariantPostcompose (G := G) P f).app (op ⦋0⦌) a).1 =
      Functor.HomObj.ofNatTrans (φ ≫ f) := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext p
  exact congrArg (fun z : ((ihom P).obj Y).obj (op ⦋0⦌) => f.app c (z.app c b p)) ha

/-- Restriction along an equivariant map sends the vertex of an equivariant map to that of the
composite. -/
theorem precompose_vertex {G P' P Y : SSet.{u}} [GrpObj G] [ModObj G P'] [ModObj G P]
    [ModObj G Y] (v : P' ⟶ P) [IsModHom G v] (φ : P ⟶ Y)
    (a : (equivariantHom G P Y).toSSet.obj (op ⦋0⦌))
    (ha : a.1 = Functor.HomObj.ofNatTrans φ) :
    ((equivariantPrecompose (G := G) v Y).app (op ⦋0⦌) a).1 =
      Functor.HomObj.ofNatTrans (v ≫ φ) := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext p
  exact congrArg (fun z : ((ihom P).obj Y).obj (op ⦋0⦌) => z.app c b (v.app c p)) ha

/-- Composition with an identity is the identity. -/
theorem postcompose_id (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y]
    [IsModHom G (𝟙 Y)] : equivariantPostcompose (G := G) P (𝟙 Y) = 𝟙 _ :=
  CobordismLow.equivariantPostcomp_id

/-- Composition respects composites. -/
theorem postcompose_comp {G P Y Y' Y'' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]
    [ModObj G Y'] [ModObj G Y''] (f : Y ⟶ Y') (g : Y' ⟶ Y'') [IsModHom G f] [IsModHom G g]
    [IsModHom G (f ≫ g)] :
    equivariantPostcompose (G := G) P (f ≫ g) =
      equivariantPostcompose P f ≫ equivariantPostcompose P g :=
  (CobordismLow.equivariantPostcomp_comp f g).symm

/-- Restriction along an identity is the identity. -/
theorem precompose_id (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y]
    [IsModHom G (𝟙 P)] : equivariantPrecompose (G := G) (𝟙 P) Y = 𝟙 _ := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Restriction reverses composites. -/
theorem precompose_comp {G P'' P' P Y : SSet.{u}} [GrpObj G] [ModObj G P''] [ModObj G P']
    [ModObj G P] [ModObj G Y] (w : P'' ⟶ P') (v : P' ⟶ P) [IsModHom G w] [IsModHom G v]
    [IsModHom G (w ≫ v)] :
    equivariantPrecompose (G := G) (w ≫ v) Y =
      equivariantPrecompose v Y ≫ equivariantPrecompose w Y := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Inside the mapping spaces composition is composition of maps. -/
theorem postcompose_ι {G P Y Y' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y] [ModObj G Y']
    (f : Y ⟶ Y') [IsModHom G f] :
    equivariantPostcompose (G := G) P f ≫ (equivariantHom G P Y').ι =
      (equivariantHom G P Y).ι ≫ (ihom P).map f :=
  rfl

/-- Inside the mapping spaces restriction is precomposition of maps. -/
theorem precompose_ι {G P' P Y : SSet.{u}} [GrpObj G] [ModObj G P'] [ModObj G P] [ModObj G Y]
    (v : P' ⟶ P) [IsModHom G v] :
    equivariantPrecompose (G := G) v Y ≫ (equivariantHom G P' Y).ι =
      (equivariantHom G P Y).ι ≫ ihomPrecomp v Y := by
  ext n a
  rfl

/-- An equivariant isomorphism of targets gives an isomorphism of the equivariant mapping
spaces. -/
theorem postcompose_isIso {G P Y Y' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]
    [ModObj G Y'] (f : Y ⟶ Y') [IsModHom G f] [IsIso f] :
    IsIso (equivariantPostcompose (G := G) P f) := by
  have : IsModHom G (asIso f).hom := ‹IsModHom G f›
  have : IsModHom G (inv f) := inferInstanceAs (IsModHom G (asIso f).inv)
  refine ⟨⟨equivariantPostcompose (G := G) P (inv f), ?_, ?_⟩⟩
  all_goals ext n a; refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  all_goals ext p
  · exact congrArg (fun φ => φ (a.1.app c b p))
      (congrArg (fun φ => φ.app c) (IsIso.hom_inv_id f))
  · exact congrArg (fun φ => φ (a.1.app c b p))
      (congrArg (fun φ => φ.app c) (IsIso.inv_hom_id f))

/-- An equivariant isomorphism of sources gives an isomorphism of the equivariant mapping
spaces. -/
theorem precompose_isIso {G P' P Y : SSet.{u}} [GrpObj G] [ModObj G P'] [ModObj G P]
    [ModObj G Y] (v : P' ⟶ P) [IsModHom G v] [IsIso v] :
    IsIso (equivariantPrecompose (G := G) v Y) := by
  have : IsModHom G (asIso v).hom := ‹IsModHom G v›
  have : IsModHom G (inv v) := inferInstanceAs (IsModHom G (asIso v).inv)
  refine ⟨⟨equivariantPrecompose (G := G) (inv v) Y, ?_, ?_⟩⟩
  all_goals ext n a; refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  all_goals ext p
  · exact congrArg (a.1.app c b)
      (congrArg (fun φ => φ p) (congrArg (fun φ => φ.app c) (IsIso.inv_hom_id v)))
  · exact congrArg (a.1.app c b)
      (congrArg (fun φ => φ p) (congrArg (fun φ => φ.app c) (IsIso.hom_inv_id v)))

/-- For maps of a simplicial set to itself the composite has `f` last: `φ` goes to `φ ≫ f`. -/
theorem postcompose_order {G X : SSet.{u}} [GrpObj G] [ModObj G X] (f φ : X ⟶ X) [IsModHom G f]
    (a : (equivariantHom G X X).toSSet.obj (op ⦋0⦌)) (ha : a.1 = Functor.HomObj.ofNatTrans φ) :
    ((equivariantPostcompose (G := G) X f).app (op ⦋0⦌) a).1 =
      Functor.HomObj.ofNatTrans (φ ≫ f) :=
  postcompose_vertex f φ a ha

/-- For maps of a simplicial set to itself the restriction has `v` first: `φ` goes to `v ≫ φ`. -/
theorem precompose_order {G X : SSet.{u}} [GrpObj G] [ModObj G X] (v φ : X ⟶ X) [IsModHom G v]
    (a : (equivariantHom G X X).toSSet.obj (op ⦋0⦌)) (ha : a.1 = Functor.HomObj.ofNatTrans φ) :
    ((equivariantPrecompose (G := G) v X).app (op ⦋0⦌) a).1 =
      Functor.HomObj.ofNatTrans (v ≫ φ) :=
  precompose_vertex v φ a ha

/-- A map out of a simplicial set without vertices is no weak equivalence to one with a vertex. -/
theorem not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsEmpty (X _⦋0⦌))
    (y : Y _⦋0⦌) : ¬ IsWeakEquivalence f := by
  intro h
  let W : SSet.{u} := ((⊥ : Y.Subcomplex) : SSet.{u})
  have : IsEmpty (W _⦋0⦌) := ⟨fun w => w.2⟩
  have := kanComplex_of_isEmpty W
  have h0 : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), False := fun n x =>
    hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)
  let g : X ⟶ W :=
    { app := fun n => ↾fun x => (h0 n x).elim
      naturality := fun n m θ => by
        ext x
        exact (h0 n x).elim }
  obtain ⟨c, -⟩ := (h W).2 (HomotopyClass.mk g)
  obtain ⟨k, -⟩ := Quot.exists_rep c
  exact IsEmpty.false (k.app _ y)

/-- The permutations of the booleans have no equivariant map from a point to their universal
space. -/
theorem no_fixed_point_universalSpace :
    IsEmpty ((equivariantHom (discreteSSet (Equiv.Perm Bool)) (discreteSSet PUnit.{1})
      (universalSpace (discreteSSet (Equiv.Perm Bool)))).toSSet _⦋0⦌) := by
  let Γ : SSet.{0} := discreteSSet (Equiv.Perm Bool)
  refine ⟨fun a => ?_⟩
  have e : a.1.app (op ⦋0⦌) (𝟙 _) (discreteSSet.ofPoint _ PUnit.unit) =
      smulApp Γ (universalSpace Γ) (discreteSSet.ofPoint _ (Equiv.swap true false))
        (a.1.app (op ⦋0⦌) (𝟙 _) (discreteSSet.ofPoint _ PUnit.unit)) :=
    a.2 (op ⦋0⦌) (𝟙 _) (discreteSSet.ofPoint _ (Equiv.swap true false))
      (discreteSSet.ofPoint _ PUnit.unit)
  have h1 := HigherCat.universalSpace_free Γ _ _ e.symm
  exact absurd (congrArg (fun γ : Equiv.Perm Bool => γ true) (congrArg discreteSSet.toPoint h1))
    (by decide)

/-- Restriction along the projection of the universal space to a point, from the fixed points to
the homotopy fixed points, need not be a weak equivalence: source and target are then free and
not free. -/
theorem precompose_not_isWeakEquivalence :
    ∃ (v : universalSpace (discreteSSet (Equiv.Perm Bool)) ⟶ discreteSSet PUnit.{1})
      (_ : IsModHom (discreteSSet (Equiv.Perm Bool)) v),
      ¬ IsWeakEquivalence (equivariantPrecompose (G := discreteSSet (Equiv.Perm Bool)) v
        (universalSpace (discreteSSet (Equiv.Perm Bool)))) := by
  let Γ : SSet.{0} := discreteSSet (Equiv.Perm Bool)
  let E : SSet.{0} := universalSpace Γ
  let v : E ⟶ discreteSSet PUnit.{1} :=
    { app := fun n => ↾fun _ => discreteSSet.ofPoint n PUnit.unit }
  have hv : IsModHom Γ v := (isModHom_iff_smulApp Γ E (discreteSSet PUnit.{1}) v).2 fun _ _ _ => rfl
  exact ⟨v, hv, not_isWeakEquivalence_of_isEmpty _ no_fixed_point_universalSpace
    ⟨Functor.HomObj.ofNatTrans (𝟙 E), fun _ _ _ _ => rfl⟩⟩

/-! ### The exponential law -/

/-- The map attached to `a` sends `q` to the map `p ↦ a (q, p)`. -/
theorem curry_value (G Q P Y : SSet.{u}) [GrpObj G] [ModObj G Q] [ModObj G P] [ModObj G Y] :
    letI := tensorModObj G Q P
    letI := mappingSpaceModObj G P Y
    ∀ (n c : SimplexCategoryᵒᵖ) (a : (equivariantHom G (Q ⊗ P) Y).toSSet.obj n) (b : n ⟶ c)
      (q : Q.obj c) (p : P.obj c),
      (((equivariantCurryIso G Q P Y).hom.app n a).1.app c b q).app c (𝟙 c) p =
        a.1.app c b (q, p) := by
  intro n c a b q p
  let _ := tensorModObj G Q P
  change a.1.app c (b ≫ 𝟙 c) (Q.map (𝟙 c) q, p) = a.1.app c b (q, p)
  rw [Category.comp_id, Functor.map_id_apply]

/-- The inverse sends a family of maps to its evaluation. -/
theorem uncurry_value (G Q P Y : SSet.{u}) [GrpObj G] [ModObj G Q] [ModObj G P] [ModObj G Y] :
    letI := tensorModObj G Q P
    letI := mappingSpaceModObj G P Y
    ∀ (n c : SimplexCategoryᵒᵖ) (h : (equivariantHom G Q ((ihom P).obj Y)).toSSet.obj n)
      (b : n ⟶ c) (q : Q.obj c) (p : P.obj c),
      ((equivariantCurryIso G Q P Y).inv.app n h).1.app c b (q, p) =
        (h.1.app c b q).app c (𝟙 c) p :=
  fun _ _ _ _ _ _ => rfl

/-- With two equal factors, the first one is the variable of the outer map: the map attached to
`a` sends `q` to `p ↦ a (q, p)`, in this order. -/
theorem curry_value_square (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y] :
    letI := tensorModObj G P P
    letI := mappingSpaceModObj G P Y
    ∀ (n c : SimplexCategoryᵒᵖ) (a : (equivariantHom G (P ⊗ P) Y).toSSet.obj n) (b : n ⟶ c)
      (q p : P.obj c),
      (((equivariantCurryIso G P P Y).hom.app n a).1.app c b q).app c (𝟙 c) p =
        a.1.app c b (q, p) :=
  fun n c a b q p => curry_value G P P Y n c a b q p

/-! ### The map to the homotopy fixed points of the mapping space -/

/-- Its value at an equivariant map `φ` sends a simplex `e` of the universal space to the map
`p ↦ φ p`, the transpose of `φ` composed with the projection from the product with `EG`. -/
theorem comparison_vertex (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y] (φ : P ⟶ Y)
    (a : (equivariantHom G P Y).toSSet.obj (op ⦋0⦌))
    (ha : a.1 = Functor.HomObj.ofNatTrans φ) :
    letI := mappingSpaceModObj G P Y
    ∀ (c : SimplexCategoryᵒᵖ) (b : op ⦋0⦌ ⟶ c) (e : (universalSpace G).obj c) (p : P.obj c),
      (((toHomotopyFixedPointsMappingSpace G P Y).app (op ⦋0⦌) a).1.app c b e).app c (𝟙 c) p =
        (snd (universalSpace G) P ≫ φ).app c (e, p) := by
  intro c b e p
  exact congrArg (fun z : ((ihom P).obj Y).obj (op ⦋0⦌) => z.app c (b ≫ 𝟙 c) p) ha

/-- Maps out of the universal space are read on the second factor: `φ` goes to the family that
sends every `e` to `p ↦ φ p`, and not to `p ↦ φ e`. -/
theorem comparison_universal (G Y : SSet.{u}) [GrpObj G] [ModObj G Y] :
    letI := mappingSpaceModObj G (universalSpace G) Y
    ∀ (n c : SimplexCategoryᵒᵖ) (a : (equivariantHom G (universalSpace G) Y).toSSet.obj n)
      (b : n ⟶ c) (e p : (universalSpace G).obj c),
      (((toHomotopyFixedPointsMappingSpace G (universalSpace G) Y).app n a).1.app c b e).app c
        (𝟙 c) p = a.1.app c b p := by
  intro n c a b e p
  change a.1.app c (b ≫ 𝟙 c) p = a.1.app c b p
  rw [Category.comp_id]

/-- It lies over the inclusion of the equivariant maps into all maps. -/
theorem comparison_forget (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y] :
    letI := mappingSpaceModObj G P Y
    toHomotopyFixedPointsMappingSpace G P Y ≫ homotopyFixedPoints.forget G ((ihom P).obj Y) =
      (equivariantHom G P Y).ι := by
  ext n a
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext p
  change a.1.app c (𝟙 n ≫ b) p = a.1.app c b p
  rw [Category.id_comp]

/-- Its values do not depend on the simplex of the universal space. -/
theorem comparison_constant (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y] :
    letI := mappingSpaceModObj G P Y
    ∀ (n c : SimplexCategoryᵒᵖ) (a : (equivariantHom G P Y).toSSet.obj n) (b : n ⟶ c)
      (e e' : (universalSpace G).obj c),
      ((toHomotopyFixedPointsMappingSpace G P Y).app n a).1.app c b e =
        ((toHomotopyFixedPointsMappingSpace G P Y).app n a).1.app c b e' :=
  fun _ _ _ _ _ _ => rfl

/-- It is injective in every dimension. -/
theorem comparison_injective (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y]
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((toHomotopyFixedPointsMappingSpace G P Y).app n) := by
  let _ := mappingSpaceModObj G P Y
  intro a a' e
  refine Subtype.ext ?_
  have h := congrArg (fun φ => φ.app n a) (comparison_forget G P Y)
  have h' := congrArg (fun φ => φ.app n a') (comparison_forget G P Y)
  exact h.symm.trans ((congrArg ((homotopyFixedPoints.forget G ((ihom P).obj Y)).app n) e).trans h')

/-- For the trivial group it is an isomorphism. -/
theorem comparison_trivial_group (P Y : SSet.{u}) :
    IsIso (toHomotopyFixedPointsMappingSpace (𝟙_ SSet.{u}) P Y) := by
  let _ := mappingSpaceModObj (𝟙_ SSet.{u}) P Y
  have := homotopyFixedPoints.isIso_forget_tensorUnit ((ihom P).obj Y)
  have : IsIso (equivariantHom (𝟙_ SSet.{u}) P Y).ι := by
    rw [equivariantHom_tensorUnit P Y]
    infer_instance
  have : IsIso (toHomotopyFixedPointsMappingSpace (𝟙_ SSet.{u}) P Y ≫
      homotopyFixedPoints.forget (𝟙_ SSet.{u}) ((ihom P).obj Y)) := by
    rw [comparison_forget]
    infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (homotopyFixedPoints.forget (𝟙_ SSet.{u}) ((ihom P).obj Y))
    (homotopyFixedPoints.isIso_forget_tensorUnit ((ihom P).obj Y)) this

/-- The homotopy fixed points can be more than the fixed points: the permutations of the
booleans, acting on their universal space, fix no map from a point to it, while the projection
to the universal space is a homotopy fixed point of the maps from a point. -/
theorem comparison_not_surjective :
    ¬ Function.Surjective ((toHomotopyFixedPointsMappingSpace (discreteSSet (Equiv.Perm Bool))
      (discreteSSet PUnit.{1}) (universalSpace (discreteSSet (Equiv.Perm Bool)))).app
        (op ⦋0⦌)) := by
  let Γ : SSet.{0} := discreteSSet (Equiv.Perm Bool)
  let pt : SSet.{0} := discreteSSet PUnit.{1}
  let E : SSet.{0} := universalSpace Γ
  let _ := tensorModObj Γ E pt
  let _ := mappingSpaceModObj Γ pt E
  intro h
  let x : (equivariantHom Γ (E ⊗ pt) E).toSSet.obj (op ⦋0⦌) :=
    ⟨Functor.HomObj.ofNatTrans (fst E pt), fun c b g y => rfl⟩
  obtain ⟨a, -⟩ := h ((equivariantCurryIso Γ E pt E).hom.app (op ⦋0⦌) x)
  exact no_fixed_point_universalSpace.false a

/-- Without freeness the comparison can fail to be a weak equivalence: for a point with values in
the universal space its source is empty and its target is not. -/
theorem comparison_not_isWeakEquivalence :
    ¬ IsWeakEquivalence (toHomotopyFixedPointsMappingSpace (discreteSSet (Equiv.Perm Bool))
      (discreteSSet PUnit.{1}) (universalSpace (discreteSSet (Equiv.Perm Bool)))) := by
  let Γ : SSet.{0} := discreteSSet (Equiv.Perm Bool)
  let pt : SSet.{0} := discreteSSet PUnit.{1}
  let E : SSet.{0} := universalSpace Γ
  let _ := tensorModObj Γ E pt
  let _ := mappingSpaceModObj Γ pt E
  exact not_isWeakEquivalence_of_isEmpty _ no_fixed_point_universalSpace
    ((equivariantCurryIso Γ E pt E).hom.app (op ⦋0⦌)
      ⟨Functor.HomObj.ofNatTrans (fst E pt), fun c b g y => rfl⟩)

end CobordismLurie.EquivariantSanity
