import Canon.CobordismLurie.TopologicalEquivariant
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for the continuous equivariant maps and the passage to singular complexes

Vertices are the continuous equivariant maps, a line of equivariant maps is an edge with the
expected ends, the free orbit gives back the target, and the passage to singular complexes is
composition on vertices and is injective.
-/

namespace CobordismLurie.TopologicalEquivariantSanity

open CategoryTheory Simplicial Opposite HigherCat

open HigherBord (ExtSimplex)

universe u

variable {G P Y : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y]

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- The vertices are exactly the continuous equivariant maps. -/
theorem vertex_bijective :
    ∃ e : (topEquivariantHom G P Y) _⦋0⦌ → {φ : C(P, Y) // ∀ (g : G) p, φ (g • p) = g • φ p},
      Function.Bijective e ∧ ∀ f p, (e f).1 p = f.1 (p, ExtSimplex.vertex 0) := by
  have hsub : ∀ t : ExtSimplex 0, t = ExtSimplex.vertex 0 := fun t => by
    refine Subtype.ext (funext fun i => ?_)
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    exact ((Fin.sum_univ_one t.1).symm.trans (ExtSimplex.sum_eq_one t)).trans
      (by simp [ExtSimplex.vertex])
  refine ⟨fun f => ⟨f.1.comp ((ContinuousMap.id P).prodMk (ContinuousMap.const P _)),
    fun g p => f.2 g p _⟩, ⟨fun f f' e => Subtype.ext (ContinuousMap.ext fun x => ?_), fun φ => ?_⟩,
    fun f p => rfl⟩
  · have h := congrArg
      (fun ψ : {φ : C(P, Y) // ∀ (g : G) p, φ (g • p) = g • φ p} => ψ.1 x.1) e
    obtain ⟨p, t⟩ := x
    rw [hsub t]
    exact h
  · exact ⟨⟨φ.1.comp ContinuousMap.fst, fun g p _ => φ.2 g p⟩,
      Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- The faces of an edge are its values at the two ends of the interval. -/
theorem edge_ends (f : (topEquivariantHom G P Y) _⦋1⦌) (p : P) :
    ((topEquivariantHom G P Y).δ 1 f).1 (p, ExtSimplex.vertex 0) = f.1 (p, ExtSimplex.vertex 0) ∧
    ((topEquivariantHom G P Y).δ 0 f).1 (p, ExtSimplex.vertex 0) =
      f.1 (p, ExtSimplex.vertex 1) :=
  ⟨congrArg (fun t => f.1 (p, t))
      ((ExtSimplex.map_vertex _ (0 : Fin 1)).trans rfl),
    congrArg (fun t => f.1 (p, t))
      ((ExtSimplex.map_vertex _ (0 : Fin 1)).trans rfl)⟩

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- A simplicial operator sends a family to the family that at the `i`-th vertex has the value of
the given one at the image of `i`. -/
theorem operator_vertex {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (f : (topEquivariantHom G P Y).obj n) (p : P) (i : Fin (m.unop.len + 1)) :
    ((topEquivariantHom G P Y).map θ f).1 (p, ExtSimplex.vertex i) =
      f.1 (p, ExtSimplex.vertex (θ.unop.toOrderHom i)) :=
  congrArg (fun t => f.1 (p, t)) (ExtSimplex.map_vertex _ i)

/-- For a locally compact source this is the singular complex of the subspace of equivariant
maps in the space of all maps, a family being read as a map of the parameter. -/
theorem subspace_of_maps {G P Y : Type u} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Y] [SMul G P] [SMul G Y] :
    ∃ e : topEquivariantHom G P Y ≅
        ContinuousMap.yonedaPresheaf extSimplexTop
          {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p},
      ∀ (n : SimplexCategoryᵒᵖ) (f : (topEquivariantHom G P Y).obj n)
        (t : ExtSimplex n.unop.len) (p : P),
        ((show C(ExtSimplex n.unop.len, {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p})
          from e.hom.app n f) t).1 p = f.1 (p, t) := by
  refine ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun f => ⟨fun t => ⟨(f.1.comp ContinuousMap.prodSwap).curry t, fun g p => f.2 g p t⟩,
        (f.1.comp ContinuousMap.prodSwap).curry.continuous.subtype_mk _⟩
      invFun := fun (c : C(ExtSimplex n.unop.len,
          {φ : C(P, Y) // ∀ (g : G) (p : P), φ (g • p) = g • φ p})) =>
        ⟨(ContinuousMap.uncurry ⟨fun t => (c t).1,
            continuous_subtype_val.comp c.continuous⟩).comp ContinuousMap.prodSwap,
          fun g p t => (c t).2 g p⟩
      left_inv := fun f => Subtype.ext (ContinuousMap.ext fun _ => rfl)
      right_inv := fun c =>
        ContinuousMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl) })
    (fun {n m} θ => by
      apply ConcreteCategory.hom_ext
      intro f
      exact ContinuousMap.ext fun t => Subtype.ext (ContinuousMap.ext fun p => rfl)),
    fun n f t p => rfl⟩

omit [IsTopologicalGroup G] in
/-- The free orbit: a family of equivariant maps out of the group is determined by, and can have
as values at the unit, any family of points of the target. -/
theorem regular_bijective (n : SimplexCategoryᵒᵖ) :
    ∃ e : (topEquivariantHom G G Y).obj n → C(ExtSimplex n.unop.len, Y),
      Function.Bijective e ∧ ∀ f t, e f t = f.1 (1, t) := by
  refine ⟨fun f => f.1.comp ((ContinuousMap.const _ (1 : G)).prodMk (ContinuousMap.id _)),
    ⟨fun f f' e => Subtype.ext (ContinuousMap.ext fun x => ?_), fun γ => ?_⟩, fun f t => rfl⟩
  · obtain ⟨g, t⟩ := x
    have h : f.1 ((1 : G), t) = f'.1 ((1 : G), t) :=
      congrArg (fun ψ : C(ExtSimplex n.unop.len, Y) => ψ t) e
    calc f.1 (g, t) = f.1 (g • (1 : G), t) := by rw [smul_eq_mul, mul_one]
      _ = g • f'.1 (1, t) := (f.2 g 1 t).trans (congrArg (g • ·) h)
      _ = f'.1 (g • (1 : G), t) := (f'.2 g 1 t).symm
      _ = f'.1 (g, t) := by rw [smul_eq_mul, mul_one]
  · exact ⟨⟨⟨fun x => x.1 • γ x.2, continuous_fst.smul (γ.continuous.comp continuous_snd)⟩,
      fun g h t => mul_smul g h (γ t)⟩, ContinuousMap.ext fun t => one_smul G (γ t)⟩

/-- The line of translations `t ↦ (x ↦ x + t₁)` is an edge between equivariant maps, from the
identity to the translation by one. -/
theorem real_edge :
    ∃ f : (topEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)) _⦋1⦌,
      f.1 (1, ExtSimplex.vertex 0) = 1 ∧
        f.1 (1, ExtSimplex.vertex 1) = Multiplicative.ofAdd 1 := by
  refine ⟨⟨⟨fun x => x.1 * Multiplicative.ofAdd (x.2.1 1), ?_⟩, fun g p t => mul_assoc g p _⟩,
    ?_, ?_⟩
  · exact continuous_fst.mul (continuous_ofAdd.comp
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)))
  · simp [ExtSimplex.vertex]
  · simp [ExtSimplex.vertex]

/-- The translations of the line are joined by edges: some edge has two different ends. -/
theorem real_edge_distinct_ends :
    ∃ f : (topEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)) _⦋1⦌,
      (topEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)).δ 0 f ≠
        (topEquivariantHom (Multiplicative ℝ) (Multiplicative ℝ) (Multiplicative ℝ)).δ 1 f := by
  obtain ⟨f, h0, h1⟩ := real_edge
  refine ⟨f, fun e => ?_⟩
  obtain ⟨e1, e2⟩ := edge_ends (G := Multiplicative ℝ) f 1
  rw [e, e1, h0, h1] at e2
  exact one_ne_zero (Multiplicative.ofAdd.injective e2.symm)

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- For the trivial group the simplices are all continuous maps out of the products with
simplices. -/
theorem trivial_group_bijective [Subsingleton G] (n : SimplexCategoryᵒᵖ) :
    ∃ e : (topEquivariantHom G P Y).obj n → C(P × ExtSimplex n.unop.len, Y),
      Function.Bijective e ∧ ∀ f x, e f x = f.1 x :=
  ⟨fun f => f.1, ⟨fun _ _ e => Subtype.ext e, fun φ => ⟨⟨φ, fun g p t => by
    rw [Subsingleton.elim g 1, one_smul, one_smul]⟩, rfl⟩⟩, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] [TopologicalSpace G] in
/-- A family of equivariant maps on a standard simplex, `P × Δ^l → Y`, is the restriction of some
simplex, so the use of extended simplices loses none of them. -/
theorem standard_simplices (n : SimplexCategoryᵒᵖ)
    (f : C(P × stdSimplex ℝ (Fin (n.unop.len + 1)), Y))
    (hf : ∀ (g : G) (p : P) (t : stdSimplex ℝ (Fin (n.unop.len + 1))),
      f (g • p, t) = g • f (p, t)) :
    ∃ a : (topEquivariantHom G P Y).obj n,
      ∀ p t, a.1 (p, ExtSimplex.ofStdSimplex t) = f (p, t) :=
  ⟨⟨f.comp ((ContinuousMap.id P).prodMap
      ⟨ExtSimplex.toStdSimplex, ExtSimplex.continuous_toStdSimplex⟩), fun g p _ => hf g p _⟩,
    fun p t => congrArg (fun z => f (p, z)) (ExtSimplex.toStdSimplex_ofStdSimplex t)⟩

/-- There is no equivariant map from a point fixed by the permutations of the booleans to the
booleans, in any dimension. -/
theorem perm_bool_empty [TopologicalSpace Bool] (n : SimplexCategoryᵒᵖ) :
    letI : SMul (Equiv.Perm Bool) PUnit.{1} := ⟨fun _ x => x⟩
    IsEmpty ((topEquivariantHom (Equiv.Perm Bool) PUnit.{1} Bool).obj n) := by
  let _ : SMul (Equiv.Perm Bool) PUnit.{1} := ⟨fun _ x => x⟩
  refine ⟨fun f => ?_⟩
  have h := f.2 (Equiv.swap true false) PUnit.unit (ExtSimplex.vertex 0)
  change f.1 (PUnit.unit, ExtSimplex.vertex 0) =
    Equiv.swap true false (f.1 (PUnit.unit, ExtSimplex.vertex 0)) at h
  revert h
  cases f.1 (PUnit.unit, ExtSimplex.vertex 0) <;> decide

/-- The homotopy fixed points of the real line under translation by the integers, the equivariant
maps out of the line itself, which is contractible with a free action: the identity is one, and
there are no fixed points. -/
theorem homotopy_fixed_points_line :
    letI : MulAction (Multiplicative ℤ) ℝ :=
      { smul := fun n x => ((Multiplicative.toAdd n : ℤ) : ℝ) + x
        one_smul := fun x => (by simp : ((0 : ℤ) : ℝ) + x = x)
        mul_smul := fun n m x => (by simp [add_assoc] :
          ((Multiplicative.toAdd n + Multiplicative.toAdd m : ℤ) : ℝ) + x =
            ((Multiplicative.toAdd n : ℤ) : ℝ) + (((Multiplicative.toAdd m : ℤ) : ℝ) + x)) }
    Nonempty ((topEquivariantHom (Multiplicative ℤ) ℝ ℝ).obj (op ⦋0⦌)) ∧
      MulAction.fixedPoints (Multiplicative ℤ) ℝ = ∅ := by
  let i : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun n x => ((Multiplicative.toAdd n : ℤ) : ℝ) + x
      one_smul := fun x => (by simp : ((0 : ℤ) : ℝ) + x = x)
      mul_smul := fun n m x => (by simp [add_assoc] :
        ((Multiplicative.toAdd n + Multiplicative.toAdd m : ℤ) : ℝ) + x =
          ((Multiplicative.toAdd n : ℤ) : ℝ) + (((Multiplicative.toAdd m : ℤ) : ℝ) + x)) }
  refine ⟨⟨⟨⟨fun x => x.1, continuous_fst⟩, fun g p t => rfl⟩⟩, Set.eq_empty_of_forall_notMem
    fun x hx => ?_⟩
  have h := hx (Multiplicative.ofAdd 1)
  change ((1 : ℤ) : ℝ) + x = x at h
  simp at h

/-- Out of the frames of a trivial bundle, for every orthogonal matrix `γ` there is a continuous
equivariant map to the orthogonal group with value `γ` at the standard frames: the matrix of a
frame times `γ`. -/
theorem frames_map (B : Type) [TopologicalSpace B] (n : ℕ)
    (γ : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ f : (topEquivariantHom (Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.orthonormalFrameBundle n
          (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).TotalSpace
        (Matrix.orthogonalGroup (Fin n) ℝ)).obj (op ⦋0⦌),
      ∀ (b : B) (t : ExtSimplex 0),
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

/-- The frames of the line over a point have two different equivariant maps to `O(1)`. -/
theorem frames_two_maps :
    Nontrivial ((topEquivariantHom (Matrix.orthogonalGroup (Fin 1) ℝ)
      (Bundle.orthonormalFrameBundle 1
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))).TotalSpace
      (Matrix.orthogonalGroup (Fin 1) ℝ)).obj (op ⦋0⦌)) := by
  obtain ⟨f, hf⟩ := frames_map PUnit.{1} 1 1
  obtain ⟨f', hf'⟩ := frames_map PUnit.{1} 1 (-1)
  refine ⟨f, f', fun e => ?_⟩
  have h := (hf PUnit.unit (ExtSimplex.vertex 0)).symm.trans
    (e ▸ hf' PUnit.unit (ExtSimplex.vertex 0))
  have h2 := congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ =>
    (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 at h2
  simp at h2
  linarith

/-- On vertices the passage to singular complexes is composition with the map. -/
theorem vertex_composition (f : (topEquivariantHom G P Y).obj (op ⦋0⦌)) (φ : C(P, Y))
    (hφ : ∀ p t, f.1 (p, t) = φ p) :
    ((singularEquivariantMap G P Y).app (op ⦋0⦌) f).1 =
      Functor.HomObj.ofNatTrans (extSing.map φ) := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext σ
  let σ' : C(ExtSimplex c.unop.len, P) := σ
  exact ContinuousMap.ext fun t => hφ (σ' t) _

/-- The member at the identity operator, evaluated at a constant simplex, is the family itself at
that point. -/
theorem value_const (n : SimplexCategoryᵒᵖ) (f : (topEquivariantHom G P Y).obj n) (p : P)
    (t : ExtSimplex n.unop.len) :
    (show C(ExtSimplex n.unop.len, Y) from ((singularEquivariantMap G P Y).app n f).1.app n (𝟙 n)
      (ContinuousMap.const (ExtSimplex n.unop.len) p)) t = f.1 (p, t) := by
  change f.1 (p, extSimplexMap (𝟙 n.unop) t) = f.1 (p, t)
  rw [extSimplexMap_id]
  rfl

/-- It is injective in every dimension. -/
theorem singular_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((singularEquivariantMap G P Y).app n) := by
  intro f f' e
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  obtain ⟨p, t⟩ := x
  rw [← value_const n f p t, ← value_const n f' p t, e]

/-- It commutes with composition by a continuous equivariant map of targets: if `f'` is `f`
followed by `ψ`, so is each member of its image. -/
theorem singular_postcompose {Y' : Type u} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (ψ : C(Y, Y')) (n : SimplexCategoryᵒᵖ)
    (f : (topEquivariantHom G P Y).obj n) (f' : (topEquivariantHom G P Y').obj n)
    (hf : ∀ x, f'.1 x = ψ (f.1 x)) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (σ : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    ((singularEquivariantMap G P Y').app n f').1.app c b σ =
      (ψ.comp (((singularEquivariantMap G P Y).app n f).1.app c b σ :
        C(ExtSimplex c.unop.len, Y)) : (ContinuousMap.yonedaPresheaf extSimplexTop Y').obj c) :=
  ContinuousMap.ext fun _ => hf _

/-- Without cell structures it can miss vertices: for the trivial group every function on the
rationals gives a map of singular complexes, since it is constant on the image of each simplex,
and few of these functions are continuous. -/
theorem singular_not_surjective :
    letI : MulAction PUnit.{1} ℚ :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul PUnit.{1} ℚ := ⟨continuous_snd⟩
    ¬ Function.Surjective ((singularEquivariantMap PUnit.{1} ℚ ℚ).app (op ⦋0⦌)) := by
  let i : MulAction PUnit.{1} ℚ :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let _ : ContinuousSMul PUnit.{1} ℚ := ⟨continuous_snd⟩
  let χ : ℚ → ℚ := fun x => if x = 0 then 1 else 0
  have hconst : ∀ (l : ℕ) (σ : C(ExtSimplex l, ℚ)) (s t : ExtSimplex l), σ s = σ t := by
    intro l σ s t
    have := HigherBord.ExtSimplex.pathConnectedSpace l
    exact (isPreconnected_range σ.continuous).subsingleton ⟨s, rfl⟩ ⟨t, rfl⟩
  let S : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop ℚ
  let a : (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop PUnit.{1}) S S).toSSet.obj
      (op ⦋0⦌) :=
    ⟨{ app := fun c _ => ↾fun (σ : C(ExtSimplex c.unop.len, ℚ)) =>
         ContinuousMap.const (ExtSimplex c.unop.len) (χ (σ (ExtSimplex.vertex 0)))
       naturality := fun {c d} θ _ => by
         ext σ
         let σ' : C(ExtSimplex c.unop.len, ℚ) := σ
         exact ContinuousMap.ext fun t => congrArg χ (hconst _ σ' _ _) },
      fun c b g σ => rfl⟩
  intro h
  obtain ⟨f, hf⟩ := h a
  have key : ∀ x, f.1 (x, ExtSimplex.vertex 0) = χ x := fun x => by
    have e := value_const (G := PUnit.{1}) (op ⦋0⦌) f x (ExtSimplex.vertex 0)
    rw [hf] at e
    exact e.symm
  have hc : Continuous χ := (f.1.continuous.comp
    (continuous_id.prodMk continuous_const)).congr key
  have h0 : Filter.Tendsto (fun n : ℕ => χ (1 / (n + 1))) Filter.atTop (nhds (χ 0)) :=
    (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : (fun n : ℕ => χ (1 / ((n : ℚ) + 1))) = fun _ => 0 := funext fun n => by
    have hn : (1 : ℚ) / ((n : ℚ) + 1) ≠ 0 := one_div_ne_zero (Nat.cast_add_one_ne_zero n)
    simp only [χ, if_neg hn]
  rw [h1] at h0
  have h2 := tendsto_nhds_unique tendsto_const_nhds h0
  simp [χ] at h2

/-- On the free orbit it is bijective in every dimension. -/
theorem singular_regular_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((singularEquivariantMap G G Y).app n) := by
  refine ⟨singular_injective n, fun a => ?_⟩
  obtain ⟨e, ⟨-, he⟩, hval⟩ := regular_bijective (G := G) (Y := Y) n
  obtain ⟨f, hf⟩ := he (show C(ExtSimplex n.unop.len, Y) from a.1.app n (𝟙 n)
    (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) n))
  refine ⟨f, ?_⟩
  have key : ∀ (z : (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Y)).obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
      (σ : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c),
      z.1.app c b σ = smulApp _ _ σ ((ContinuousMap.yonedaPresheaf extSimplexTop Y).map b
        (z.1.app n (𝟙 n) (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) n))) := by
    intro z c b σ
    have h1 := congrArg (fun φ => φ (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) n))
      (z.1.naturality b (𝟙 n))
    have hs : smulApp _ (ContinuousMap.yonedaPresheaf extSimplexTop G) σ
        (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) c) = σ :=
      ContinuousMap.ext fun t => mul_one _
    refine (congrArg (z.1.app c b) hs.symm).trans
      ((z.2 c b σ _).trans (congrArg (smulApp _ _ σ) ?_))
    refine Eq.trans ?_ h1
    exact congrArg₂ (fun β q => z.1.app c β q) ((Category.id_comp b).symm) (map_oneApp _ b).symm
  have hu : ((singularEquivariantMap G G Y).app n f).1.app n (𝟙 n)
      (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) n) =
      a.1.app n (𝟙 n) (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) n) := by
    refine Eq.trans ?_ hf
    exact ContinuousMap.ext fun t => (value_const n f 1 t).trans (hval f t).symm
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext σ
  exact (key ((singularEquivariantMap G G Y).app n f) c b σ).trans
    ((congrArg (fun y => smulApp _ _ σ ((ContinuousMap.yonedaPresheaf extSimplexTop Y).map b y))
      hu).trans (key a c b σ).symm)

end CobordismLurie.TopologicalEquivariantSanity
