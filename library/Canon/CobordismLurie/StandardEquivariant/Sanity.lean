import Canon.CobordismLurie.StandardEquivariant
import Canon.CobordismLurie.TopologicalEquivariant
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for continuous equivariant maps on standard simplices

Vertices of the simplicial group are the group, the group and its actions restrict from extended
simplices, the simplices of equivariant maps are the singular simplices of the space of equivariant
maps, and passing to singular complexes is composition on vertices and agrees with the passage on
extended simplices.
-/

namespace CobordismLurie.StandardEquivariantSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

open HigherBord (ExtSimplex)

attribute [local instance] stdSingularGroup stdSingularAction

universe u

variable {G P Y : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y]

omit [Group G] [IsTopologicalGroup G] in
/-- The values of the singular simplex made from a map are those of the map. -/
theorem singularSimplex_values {n : SimplexCategoryᵒᵖ}
    (f : C(stdSimplex ℝ (Fin (n.unop.len + 1)), G)) :
    (TopCat.of G).toSSetObjEquiv n (singularSimplex f) = f :=
  Equiv.apply_symm_apply _ f

/-- The vertices of the simplicial group are the group, with its product and unit. -/
theorem group_vertices :
    ∃ e : (TopCat.toSSet.obj (TopCat.of G)) _⦋0⦌ → G, Function.Bijective e ∧
      (∀ a b, e (mulApp (TopCat.toSSet.obj (TopCat.of G)) a b) = e a * e b) ∧
      e (oneApp (TopCat.toSSet.obj (TopCat.of G)) (op ⦋0⦌)) = 1 := by
  let t₀ : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
  have hsub : ∀ t : stdSimplex ℝ (Fin 1), t = t₀ := fun t => Subsingleton.elim _ _
  refine ⟨fun a => (TopCat.of G).toSSetObjEquiv (op ⦋0⦌) a t₀, ⟨fun a b h => ?_, fun g => ?_⟩,
    fun a b => rfl, rfl⟩
  · refine singularSimplex_ext fun t => ?_
    rw [hsub t]
    exact h
  · exact ⟨singularSimplex (ContinuousMap.const _ g), rfl⟩

/-- The simplicial group of a group that is not commutative is not commutative. -/
theorem group_not_commutative {x y : G} (h : x * y ≠ y * x) :
    ∃ a b : (TopCat.toSSet.obj (TopCat.of G)) _⦋0⦌,
      mulApp (TopCat.toSSet.obj (TopCat.of G)) a b ≠
        mulApp (TopCat.toSSet.obj (TopCat.of G)) b a := by
  obtain ⟨e, he, hm, -⟩ := group_vertices (G := G)
  obtain ⟨a, ha⟩ := he.2 x
  obtain ⟨b, hb⟩ := he.2 y
  refine ⟨a, b, fun hab => h ?_⟩
  rw [← ha, ← hb, ← hm, ← hm, hab]

/-- The simplicial group of the permutations of three letters is not commutative. -/
theorem perm_three_not_commutative [TopologicalSpace (Equiv.Perm (Fin 3))]
    [IsTopologicalGroup (Equiv.Perm (Fin 3))] :
    ∃ a b : (TopCat.toSSet.obj (TopCat.of (Equiv.Perm (Fin 3)))) _⦋0⦌,
      mulApp (TopCat.toSSet.obj (TopCat.of (Equiv.Perm (Fin 3)))) a b ≠
        mulApp (TopCat.toSSet.obj (TopCat.of (Equiv.Perm (Fin 3)))) b a :=
  group_not_commutative (x := Equiv.swap 0 1) (y := Equiv.swap 1 2)
    fun e => absurd (congrArg (fun σ => σ 0) e) (by decide)

/-- Restriction to standard simplices carries the product of the simplicial group on extended
simplices to this product. -/
theorem restrict_mul (n : SimplexCategoryᵒᵖ)
    (a b : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj n) :
    (extSing.toSing G).app n (mulApp (ContinuousMap.yonedaPresheaf extSimplexTop G) a b) =
      mulApp (TopCat.toSSet.obj (TopCat.of G)) ((extSing.toSing G).app n a)
        ((extSing.toSing G).app n b) :=
  singularSimplex_ext fun _ => rfl

/-- Restriction to standard simplices carries the action on extended simplices to this action. -/
theorem restrict_smul (n : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj n)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop Y).obj n) :
    (extSing.toSing Y).app n (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop Y) g σ) =
      smulApp (TopCat.toSSet.obj (TopCat.of G)) (TopCat.toSSet.obj (TopCat.of Y))
        ((extSing.toSing G).app n g) ((extSing.toSing Y).app n σ) :=
  singularSimplex_ext fun _ => rfl

/-- A constant simplex of the group moves a constant simplex to the translated point. -/
theorem action_const (n : SimplexCategoryᵒᵖ) (γ : G) (y : Y) :
    smulApp (TopCat.toSSet.obj (TopCat.of G)) (TopCat.toSSet.obj (TopCat.of Y))
        (singularSimplex (ContinuousMap.const (stdSimplex ℝ (Fin (n.unop.len + 1))) γ))
        (singularSimplex (ContinuousMap.const (stdSimplex ℝ (Fin (n.unop.len + 1))) y)) =
      singularSimplex (ContinuousMap.const (stdSimplex ℝ (Fin (n.unop.len + 1))) (γ • y)) :=
  singularSimplex_ext fun _ => rfl

/-- The translations of the line move its singular simplices. -/
theorem translation_moves :
    ∃ (g : (TopCat.toSSet.obj (TopCat.of (Multiplicative ℝ))) _⦋1⦌)
      (σ : (TopCat.toSSet.obj (TopCat.of (Multiplicative ℝ))) _⦋1⦌),
      smulApp (TopCat.toSSet.obj (TopCat.of (Multiplicative ℝ)))
        (TopCat.toSSet.obj (TopCat.of (Multiplicative ℝ))) g σ ≠ σ := by
  refine ⟨singularSimplex (ContinuousMap.const _ (Multiplicative.ofAdd 1)),
    singularSimplex (ContinuousMap.const _ 1), fun e => ?_⟩
  rw [action_const (op ⦋1⦌)] at e
  have h := congrArg (fun τ => (TopCat.of (Multiplicative ℝ)).toSSetObjEquiv (op ⦋1⦌) τ
    (stdSimplex.vertex 0)) e
  change Multiplicative.ofAdd (1 : ℝ) * 1 = 1 at h
  rw [mul_one] at h
  exact one_ne_zero (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- The vertices are exactly the continuous equivariant maps. -/
theorem vertex_bijective :
    ∃ e : (stdTopEquivariantHom G P Y) _⦋0⦌ → {φ : C(P, Y) // ∀ (g : G) p, φ (g • p) = g • φ p},
      Function.Bijective e ∧ ∀ f p, (e f).1 p = f.1 (p, stdSimplex.vertex 0) := by
  refine ⟨fun f => ⟨f.1.comp ((ContinuousMap.id P).prodMk (ContinuousMap.const P _)),
    fun g p => f.2 g p _⟩, ⟨fun f f' e => Subtype.ext (ContinuousMap.ext fun x => ?_), fun φ => ?_⟩,
    fun f p => rfl⟩
  · have h := congrArg
      (fun ψ : {φ : C(P, Y) // ∀ (g : G) p, φ (g • p) = g • φ p} => ψ.1 x.1) e
    obtain ⟨p, t⟩ := x
    obtain rfl : t = stdSimplex.vertex (S := ℝ) 0 :=
      Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    exact h
  · exact ⟨⟨φ.1.comp ContinuousMap.fst, fun g p _ => φ.2 g p⟩,
      Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- A simplicial operator sends a family to the family that at the `i`-th vertex has the value of
the given one at the image of `i`. -/
theorem operator_vertex {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (f : (stdTopEquivariantHom G P Y).obj n) (p : P) (i : Fin (m.unop.len + 1)) :
    ((stdTopEquivariantHom G P Y).map θ f).1 (p, stdSimplex.vertex i) =
      f.1 (p, stdSimplex.vertex (θ.unop.toOrderHom i)) :=
  congrArg (fun t => f.1 (p, t)) (stdSimplex.map_vertex _ i)

/-- For a locally compact source this is the singular complex of the subspace of equivariant
maps in the space of all maps, a family being read as a map of the parameter. -/
theorem subspace_of_maps {G P Y : Type u} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Y] [SMul G P] [SMul G Y] :
    ∃ e : stdTopEquivariantHom G P Y ≅
        TopCat.toSSet.obj (TopCat.of {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p}),
      ∀ (n : SimplexCategoryᵒᵖ) (f : (stdTopEquivariantHom G P Y).obj n)
        (t : stdSimplex ℝ (Fin (n.unop.len + 1))) (p : P),
        (((TopCat.of {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p}).toSSetObjEquiv n
          (e.hom.app n f)) t).1 p = f.1 (p, t) := by
  refine ⟨NatIso.ofComponents (fun n => Equiv.toIso
    (Equiv.trans
      { toFun := fun f => ⟨fun t => ⟨(f.1.comp ContinuousMap.prodSwap).curry t,
            fun g p => f.2 g p t⟩,
          (f.1.comp ContinuousMap.prodSwap).curry.continuous.subtype_mk _⟩
        invFun := fun (c : C(stdSimplex ℝ (Fin (n.unop.len + 1)),
            {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p})) =>
          ⟨(ContinuousMap.uncurry ⟨fun t => (c t).1,
              continuous_subtype_val.comp c.continuous⟩).comp ContinuousMap.prodSwap,
            fun g p t => (c t).2 g p⟩
        left_inv := fun f => Subtype.ext (ContinuousMap.ext fun _ => rfl)
        right_inv := fun c =>
          ContinuousMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl) }
      ((TopCat.of _).toSSetObjEquiv n).symm))
    (fun {n m} θ => by
      apply ConcreteCategory.hom_ext
      intro f
      exact singularSimplex_ext fun t => Subtype.ext (ContinuousMap.ext fun p => rfl)),
    fun n f t p => rfl⟩

omit [IsTopologicalGroup G] in
/-- The free orbit: a family of equivariant maps out of the group is determined by, and can have
as values at the unit, any family of points of the target. -/
theorem regular_bijective (n : SimplexCategoryᵒᵖ) :
    ∃ e : (stdTopEquivariantHom G G Y).obj n → C(stdSimplex ℝ (Fin (n.unop.len + 1)), Y),
      Function.Bijective e ∧ ∀ f t, e f t = f.1 (1, t) := by
  refine ⟨fun f => f.1.comp ((ContinuousMap.const _ (1 : G)).prodMk (ContinuousMap.id _)),
    ⟨fun f f' e => Subtype.ext (ContinuousMap.ext fun x => ?_), fun γ => ?_⟩, fun f t => rfl⟩
  · obtain ⟨g, t⟩ := x
    have h : f.1 ((1 : G), t) = f'.1 ((1 : G), t) :=
      congrArg (fun ψ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), Y) => ψ t) e
    calc f.1 (g, t) = f.1 (g • (1 : G), t) := by rw [smul_eq_mul, mul_one]
      _ = g • f'.1 (1, t) := (f.2 g 1 t).trans (congrArg (g • ·) h)
      _ = f'.1 (g • (1 : G), t) := (f'.2 g 1 t).symm
      _ = f'.1 (g, t) := by rw [smul_eq_mul, mul_one]
  · exact ⟨⟨⟨fun x => x.1 • γ x.2, continuous_fst.smul (γ.continuous.comp continuous_snd)⟩,
      fun g h t => mul_smul g h (γ t)⟩, ContinuousMap.ext fun t => one_smul G (γ t)⟩

/-- The translations of the line are joined by an edge that runs from the identity to the
translation by one. -/
theorem real_edge :
    ∃ f : (stdTopEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)) _⦋1⦌,
      f.1 (1, stdSimplex.vertex 0) = 1 ∧
        f.1 (1, stdSimplex.vertex 1) = Multiplicative.ofAdd 1 := by
  refine ⟨⟨⟨fun x => x.1 * Multiplicative.ofAdd (x.2.1 1), ?_⟩, fun g p t => mul_assoc g p _⟩,
    ?_, ?_⟩
  · exact continuous_fst.mul (continuous_ofAdd.comp
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)))
  · simp [stdSimplex.vertex]
  · simp [stdSimplex.vertex]

/-- The translations of the line are joined by edges: some edge has two different ends. -/
theorem real_edge_distinct_ends :
    ∃ f : (stdTopEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)) _⦋1⦌,
      (stdTopEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)).δ 0 f ≠
        (stdTopEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)).δ 1 f := by
  obtain ⟨f, h0, h1⟩ := real_edge
  refine ⟨f, fun e => ?_⟩
  have e0 : ((stdTopEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ)
      (Multiplicative ℝ)).δ 1 f).1 (1, stdSimplex.vertex 0) = f.1 (1, stdSimplex.vertex 0) :=
    congrArg (fun t => f.1 (1, t)) ((stdSimplex.map_vertex _ (0 : Fin 1)).trans rfl)
  have e1 : ((stdTopEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ)
      (Multiplicative ℝ)).δ 0 f).1 (1, stdSimplex.vertex 0) = f.1 (1, stdSimplex.vertex 1) :=
    congrArg (fun t => f.1 (1, t)) ((stdSimplex.map_vertex _ (0 : Fin 1)).trans rfl)
  rw [e, e0, h0, h1] at e1
  exact one_ne_zero (Multiplicative.ofAdd.injective (e1.symm.trans ofAdd_zero.symm))

/-- There is no equivariant map from a point fixed by the permutations of the booleans to the
booleans, in any dimension. -/
theorem perm_bool_empty [TopologicalSpace Bool] (n : SimplexCategoryᵒᵖ) :
    letI : SMul (Equiv.Perm Bool) PUnit.{1} := ⟨fun _ x => x⟩
    IsEmpty ((stdTopEquivariantHom (Equiv.Perm Bool) PUnit.{1} Bool).obj n) := by
  let _ : SMul (Equiv.Perm Bool) PUnit.{1} := ⟨fun _ x => x⟩
  refine ⟨fun f => ?_⟩
  have h := f.2 (Equiv.swap true false) PUnit.unit (stdSimplex.vertex 0)
  change f.1 (PUnit.unit, stdSimplex.vertex 0) =
    Equiv.swap true false (f.1 (PUnit.unit, stdSimplex.vertex 0)) at h
  revert h
  cases f.1 (PUnit.unit, stdSimplex.vertex 0) <;> decide

/-- Out of the frames of a trivial bundle, for every orthogonal matrix `γ` there is a continuous
equivariant map to the orthogonal group with value `γ` at the standard frames. -/
theorem frames_map (B : Type) [TopologicalSpace B] (n : ℕ)
    (γ : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ f : (stdTopEquivariantHom (Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.orthonormalFrameBundle n
          (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).TotalSpace
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj (op ⦋0⦌),
      ∀ (b : B) (t : stdSimplex ℝ (Fin 1)),
        f.1 ((Bundle.OrthonormalFrameB.trivialHomeomorph B n).symm (b, 1), t) = γ := by
  refine ⟨⟨⟨fun x => (Bundle.OrthonormalFrameB.trivialHomeomorph B n x.1).2 * γ,
    ((continuous_snd.comp ((Bundle.OrthonormalFrameB.trivialHomeomorph B n).continuous.comp
      continuous_fst)).mul continuous_const)⟩, fun g p t => ?_⟩, fun b t => ?_⟩
  · change (Bundle.OrthonormalFrameB.trivialHomeomorph B n (g • p)).2 * γ =
      g * ((Bundle.OrthonormalFrameB.trivialHomeomorph B n p).2 * γ)
    exact (congrArg (fun q => q.2 * γ)
      (Bundle.OrthonormalFrameB.trivialHomeomorph_smul g p)).trans (mul_assoc _ _ _)
  · change (Bundle.OrthonormalFrameB.trivialHomeomorph B n
      ((Bundle.OrthonormalFrameB.trivialHomeomorph B n).symm (b, 1))).2 * γ = γ
    rw [Homeomorph.apply_symm_apply, one_mul]

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- Restricting the parameter from extended to standard simplices is a map from the simplicial
set formed on extended simplices, surjective in every dimension. -/
theorem restriction :
    ∃ r : topEquivariantHom G P Y ⟶ stdTopEquivariantHom G P Y,
      (∀ n f p t, (r.app n f).1 (p, t) = f.1 (p, ExtSimplex.ofStdSimplex t)) ∧
        ∀ n, Function.Surjective (r.app n) :=
  ⟨{ app := fun n => ↾fun f => ⟨f.1.comp ((ContinuousMap.id P).prodMap
        (stdSimplexIncl n.unop.len)), fun g p t => f.2 g p (stdSimplexIncl n.unop.len t)⟩
     naturality := fun n m θ => by
      apply ConcreteCategory.hom_ext
      intro f
      refine Subtype.ext (ContinuousMap.ext fun x => ?_)
      exact congrArg (fun z => f.1 (x.1, z)) (ExtSimplex.map_ofStdSimplex _ x.2) },
    fun n f p t => rfl, fun n f =>
    ⟨⟨f.1.comp ((ContinuousMap.id P).prodMap
        ⟨ExtSimplex.toStdSimplex, ExtSimplex.continuous_toStdSimplex⟩), fun g p _ => f.2 g p _⟩,
      Subtype.ext (ContinuousMap.ext fun x =>
        congrArg (fun z => f.1 (x.1, z)) (ExtSimplex.toStdSimplex_ofStdSimplex x.2))⟩⟩

/-- The two passages to singular complexes agree under restriction: if `f'` restricts `f`, its
image sends restricted simplices to the restrictions of the values of the image of `f`. -/
theorem passage_restrict (n : SimplexCategoryᵒᵖ) (f : (topEquivariantHom G P Y).obj n)
    (f' : (stdTopEquivariantHom G P Y).obj n)
    (hf : ∀ p t, f'.1 (p, t) = f.1 (p, ExtSimplex.ofStdSimplex t)) (c : SimplexCategoryᵒᵖ)
    (b : n ⟶ c) (σ : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    ((stdSingularEquivariantMap G P Y).app n f').1.app c b ((extSing.toSing P).app c σ) =
      (extSing.toSing Y).app c (((singularEquivariantMap G P Y).app n f).1.app c b σ) :=
  singularSimplex_ext fun t => (hf _ _).trans
    (congrArg (fun z => f.1 ((show C(ExtSimplex c.unop.len, P) from σ)
      (ExtSimplex.ofStdSimplex t), z)) (ExtSimplex.map_ofStdSimplex _ t).symm)

/-- On vertices the passage to singular complexes is composition with the map. -/
theorem vertex_composition (f : (stdTopEquivariantHom G P Y).obj (op ⦋0⦌)) (φ : C(P, Y))
    (hφ : ∀ p t, f.1 (p, t) = φ p) :
    ((stdSingularEquivariantMap G P Y).app (op ⦋0⦌) f).1 =
      Functor.HomObj.ofNatTrans (TopCat.toSSet.map (TopCat.ofHom φ)) := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext σ
  exact singularSimplex_ext fun t => hφ _ _

/-- The member at the identity operator, evaluated at a constant simplex, is the family itself at
that point. -/
theorem value_const (n : SimplexCategoryᵒᵖ) (f : (stdTopEquivariantHom G P Y).obj n) (p : P)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (TopCat.of Y).toSSetObjEquiv n (((stdSingularEquivariantMap G P Y).app n f).1.app n (𝟙 n)
      (singularSimplex (ContinuousMap.const (stdSimplex ℝ (Fin (n.unop.len + 1))) p))) t =
      f.1 (p, t) :=
  congrArg (fun s => f.1 (p, s)) (stdSimplexOperator_id t)

/-- The member at a simplicial operator, at the vertices of a constant simplex, has the values of
the family at the images of the vertices. -/
theorem value_vertex {n c : SimplexCategoryᵒᵖ} (f : (stdTopEquivariantHom G P Y).obj n) (b : n ⟶ c)
    (p : P) (i : Fin (c.unop.len + 1)) :
    (TopCat.of Y).toSSetObjEquiv c (((stdSingularEquivariantMap G P Y).app n f).1.app c b
      (singularSimplex (ContinuousMap.const (stdSimplex ℝ (Fin (c.unop.len + 1))) p)))
        (stdSimplex.vertex i) = f.1 (p, stdSimplex.vertex (b.unop.toOrderHom i)) :=
  congrArg (fun s => f.1 (p, s)) (stdSimplex.map_vertex _ i)

/-- It is injective in every dimension. -/
theorem singular_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((stdSingularEquivariantMap G P Y).app n) := by
  intro f f' e
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  obtain ⟨p, t⟩ := x
  rw [← value_const n f p t, ← value_const n f' p t, e]

/-- It commutes with composition by a continuous equivariant map of targets. -/
theorem singular_postcompose {Y' : Type u} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (ψ : C(Y, Y')) (n : SimplexCategoryᵒᵖ)
    (f : (stdTopEquivariantHom G P Y).obj n) (f' : (stdTopEquivariantHom G P Y').obj n)
    (hf : ∀ x, f'.1 x = ψ (f.1 x)) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (σ : (TopCat.toSSet.obj (TopCat.of P)).obj c) :
    ((stdSingularEquivariantMap G P Y').app n f').1.app c b σ =
      (TopCat.toSSet.map (TopCat.ofHom ψ)).app c
        (((stdSingularEquivariantMap G P Y).app n f).1.app c b σ) :=
  singularSimplex_ext fun _ => hf _

/-- On the free orbit it is bijective in every dimension. -/
theorem singular_regular_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((stdSingularEquivariantMap G G Y).app n) := by
  refine ⟨singular_injective n, fun a => ?_⟩
  let S : SSet.{u} := TopCat.toSSet.obj (TopCat.of G)
  let T : SSet.{u} := TopCat.toSSet.obj (TopCat.of Y)
  obtain ⟨e, ⟨-, he⟩, hval⟩ := regular_bijective (G := G) (Y := Y) n
  obtain ⟨f, hf⟩ := he ((TopCat.of Y).toSSetObjEquiv n (a.1.app n (𝟙 n) (oneApp S n)))
  refine ⟨f, ?_⟩
  have key : ∀ (z : (equivariantHom S S T).obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
      (σ : S.obj c), z.1.app c b σ =
        smulApp S T σ (T.map b (z.1.app n (𝟙 n) (oneApp S n))) := by
    intro z c b σ
    have hs : smulApp S S σ (oneApp S c) = σ := singularSimplex_ext fun t => mul_one _
    refine (congrArg (z.1.app c b) hs.symm).trans
      ((z.2 c b σ _).trans (congrArg (smulApp S T σ) ?_))
    refine Eq.trans ?_ (congrArg (fun φ => φ (oneApp S n)) (z.1.naturality b (𝟙 n)))
    exact congrArg₂ (fun β q => z.1.app c β q) ((Category.id_comp b).symm) (map_oneApp _ b).symm
  have hu : ((stdSingularEquivariantMap G G Y).app n f).1.app n (𝟙 n) (oneApp S n) =
      a.1.app n (𝟙 n) (oneApp S n) :=
    singularSimplex_ext fun t => (value_const n f 1 t).trans
      ((hval f t).symm.trans (congrArg (fun ψ : C(_, Y) => ψ t) hf))
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext σ
  exact (key ((stdSingularEquivariantMap G G Y).app n f) c b σ).trans
    ((congrArg (fun y => smulApp S T σ (T.map b y)) hu).trans (key a c b σ).symm)

end CobordismLurie.StandardEquivariantSanity
