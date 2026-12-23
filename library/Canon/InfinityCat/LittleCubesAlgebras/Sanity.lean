/-
Tests of the algebras over the little cubes ∞-operad.
-/
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.InfinityCat.LittleCubesOperad.Sanity
import Canon.InfinityCat.Models.MonoidLittleCubes
import Canon.InfinityCat.OperadAlgebra.Sanity
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal

/-!
# Tests of `E_n`-algebras

In the commutative ∞-operad there is one `E_n`-algebra, the structure map; forgetting every cube
is none.  The vertices are the maps of ∞-operads, and the structure map in a larger universe is
that of `E_n`.  In `E_0` an edge is no more than its map of pointed sets; an operation on two
cubes needs disjoint cubes, two cubes can be exchanged along a path when `n ≥ 2` and not when
`n = 1`.  In sets with the cartesian product commutative monoids are algebras over every `E_n`,
monoids over `E_1`, with the product in the order of the intervals; the pointed sets as families
of types are none over `E_0`.  Homomorphisms of commutative monoids are maps of algebras, and in a
partial order with finite joins there is one from `x` to `y` exactly when `x ≤ y`.
-/

namespace InfinityCat

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

universe u

variable (n : ℕ)

/-- The vertices are the maps of ∞-operads from `E_n`. -/
theorem homVertexEquiv_mem_littleCubesAlgebras_iff (C : SymmetricMonoidalInfinityCategory.{u})
    (F : LittleCubesOperad.lift.{u} n ⟶ C.total) :
    homVertexEquiv _ _ F ∈ (littleCubesAlgebras n C).obj (op ⦋0⦌) ↔
      IsOperadMap (LittleCubesOperad.liftProj n) C.proj F :=
  homVertexEquiv_mem_operadAlgebras_iff _ _ F

/-- The structure map is an `E_n`-algebra in pointed finite sets and forgetting every cube is
none. -/
theorem littleCubesAlgebras_nFin (h : IsSymmetricMonoidal (𝟙 NFin.{u})) :
    homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n) ∈
        (littleCubesAlgebras n ⟨NFin, 𝟙 _, h⟩).obj (op ⦋0⦌) ∧
      homVertexEquiv (LittleCubesOperad.lift.{u} n) NFin.{u} (SSet.const (NFin.pt 0)) ∉
        (littleCubesAlgebras n ⟨NFin, 𝟙 _, h⟩).obj (op ⦋0⦌) := by
  refine ⟨(homVertexEquiv_mem_littleCubesAlgebras_iff n ⟨NFin, 𝟙 _, h⟩ _).2
    ((isOperadMap_comm_iff _ _).2 rfl), fun hx => ?_⟩
  have h' := (isOperadMap_comm_iff _ _).1
    ((homVertexEquiv_mem_littleCubesAlgebras_iff n ⟨NFin, 𝟙 _, h⟩ _).1 hx)
  have h'' := congrArg (fun F : LittleCubesOperad.lift.{u} n ⟶ NFin.{u} =>
    F.app (op ⦋0⦌) (ULift.up (LittleCubesOperad.vertex n 1))) h'
  exact Nat.zero_ne_one (congrArg (fun x : NFin.{u} _⦋0⦌ => (nerveEquiv x).card) h'')

/-- In a larger universe the structure map sends each simplex to that of `E_n`, up to the change
of universe of pointed finite sets. -/
theorem liftProj_app (d : SimplexCategoryᵒᵖ) (x : (LittleCubesOperad n).obj d) :
    (LittleCubesOperad.liftProj.{u} n).app d (ULift.up x) =
      ((LittleCubesOperad.proj n).app d x ⋙ LittleCubesOperad.liftFinPtd :
        ComposableArrows FinPtd.{u} _) :=
  rfl

/-- In a larger universe `E_n` has the simplices of `E_n`, compatibly with faces and
degeneracies. -/
theorem lift_simplices :
    ∃ e : ∀ d, (LittleCubesOperad.lift.{u} n).obj d ≃ (LittleCubesOperad n).obj d,
      ∀ (d d' : SimplexCategoryᵒᵖ) (f : d ⟶ d') (x : (LittleCubesOperad.lift.{u} n).obj d),
        e d' ((LittleCubesOperad.lift.{u} n).map f x) = (LittleCubesOperad n).map f (e d x) :=
  ⟨fun _ => Equiv.ulift, fun _ _ _ _ => rfl⟩

/-- The vertices of `E_n` in a larger universe are the numbers of cubes. -/
theorem bijective_lift_vertex :
    Function.Bijective fun m : ℕ =>
      (ULift.up (LittleCubesOperad.vertex n m) : (LittleCubesOperad.lift.{u} n) _⦋0⦌) :=
  Equiv.ulift.symm.bijective.comp LittleCubesOperad.bijective_vertex

/-- In `E_0` there is exactly one cube, so an edge is no more than its map of pointed sets. -/
theorem lift_zero_edge_ext (e e' : (LittleCubesOperad.lift.{u} 0) _⦋1⦌)
    (h : (LittleCubesOperad.liftProj.{u} 0).app _ e = (LittleCubesOperad.liftProj.{u} 0).app _ e') :
    e = e' := by
  obtain ⟨x⟩ := e
  obtain ⟨y⟩ := e'
  obtain ⟨m, n, f, rfl⟩ := LittleCubesOperad.exists_eq_edge x
  obtain ⟨m', n', g, rfl⟩ := LittleCubesOperad.exists_eq_edge y
  replace h := ((congrArg (fun F => (F ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} 1))
    (LittleCubesOperadSanity.proj_app f).2).symm.trans h).trans
      (congrArg (fun F => (F ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} 1))
        (LittleCubesOperadSanity.proj_app g).2)
  obtain rfl : m = m' := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 0).card) h
  obtain rfl : n = n' := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 1).card) h
  have hi : f.index = g.index :=
    (Arrow.mk_inj (T := FinPtd.{u}) _ _).1 (congrArg ComposableArrows.arrowEquiv h)
  obtain rfl : f = g := Subtype.ext (funext fun i => by
    have hj : (f.1 i).index = (g.1 i).index := congrFun hi i
    rcases hf : f.1 i with u | ⟨j, c⟩ <;> rcases hg : g.1 i with u' | ⟨j', c'⟩ <;>
      rw [hf, hg] at hj
    · exact (Option.some_ne_none j' hj.symm).elim
    · exact (Option.some_ne_none j hj).elim
    · obtain rfl : j = j' := Option.some.inj hj
      rw [RectEmb.ext (c := c) (c' := c') (Subsingleton.elim _ _) (Subsingleton.elim _ _)])
  rfl

/-- The vertex of `m` cubes lies over `{*, 1, …, m}`. -/
theorem liftProj_vertex (m : ℕ) :
    (LittleCubesOperad.liftProj.{u} n).app (op ⦋0⦌) (ULift.up (LittleCubesOperad.vertex n m)) =
      NFin.pt m :=
  ComposableArrows.ext₀ rfl

/-! ### Operations on two cubes -/

/-- In a larger universe the edge of an operation lies over its map of pointed sets. -/
theorem liftProj_edge {m k : ℕ} (f : CubeFam.Hom n m k) :
    (LittleCubesOperad.liftProj.{u} n).app (op ⦋1⦌) (ULift.up (LittleCubesOperad.edge f)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u} m) (X₁ := FinPtd.of.{u} k) f.index := by
  refine (congrArg (fun F => (F ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} 1))
    (LittleCubesOperadSanity.proj_app f).2).trans ?_
  exact CoherentNerve.mk₁_comp (C := FinPtd.{0}) (X := FinPtd.of m) (Y := FinPtd.of k) f.index
    LittleCubesOperad.liftFinPtd

/-- For `n ≥ 1` there is an edge that puts two cubes in one, keeping both: the two halves. -/
theorem exists_lift_edge_halves :
    ∃ e : (LittleCubesOperad.lift.{u} 1) _⦋1⦌, (LittleCubesOperad.liftProj.{u} 1).app _ e =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u} 2) (X₁ := FinPtd.of.{u} 1)
        fun _ => some (0 : Fin 1) := by
  obtain ⟨f, c₀, c₁, h0, h1, -, -⟩ := LittleCubesOperadSanity.exists_hom_halves
  refine ⟨ULift.up (LittleCubesOperad.edge f), (liftProj_edge 1 f).trans (congrArg _ ?_)⟩
  refine funext fun i => ?_
  change Fin 2 at i
  change (f.1 i).index = some (0 : Fin 1)
  fin_cases i
  · exact congrArg CubeFam.Slot.index h0
  · exact congrArg CubeFam.Slot.index h1

/-- An edge that puts two cubes in one, keeping both, is given by two cubes with disjoint
images: two copies of the same cube give none. -/
theorem exists_of_lift_edge_fold (e : (LittleCubesOperad.lift.{u} n) _⦋1⦌)
    (h : (LittleCubesOperad.liftProj.{u} n).app _ e =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{u} 2) (X₁ := FinPtd.of.{u} 1)
        fun _ => some (0 : Fin 1)) :
    ∃ (f : CubeFam.Hom n 2 1) (c₀ c₁ : RectEmb n), e = ULift.up (LittleCubesOperad.edge f) ∧
      f.1 0 = Sum.inr ⟨0, c₀⟩ ∧ f.1 1 = Sum.inr ⟨0, c₁⟩ ∧ Disjoint c₀.image c₁.image ∧
        c₀ ≠ c₁ := by
  obtain ⟨x⟩ := e
  obtain ⟨m, k, f, rfl⟩ := LittleCubesOperad.exists_eq_edge x
  replace h := (liftProj_edge n f).symm.trans h
  obtain rfl : m = 2 := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 0).card) h
  obtain rfl : k = 1 := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 1).card) h
  have hi : f.index = fun _ => some (0 : Fin 1) :=
    (Arrow.mk_inj (T := FinPtd.{u}) _ _).1 (congrArg ComposableArrows.arrowEquiv h)
  have key : ∀ i, ∃ c, f.1 i = Sum.inr ⟨0, c⟩ := fun i => by
    have hi' : (f.1 i).index = some (0 : Fin 1) := congrFun hi i
    rcases hf : f.1 i with u | ⟨j, c⟩
    · rw [hf] at hi'
      exact absurd hi' (by simp [CubeFam.Slot.index])
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨c, rfl⟩
  obtain ⟨c₀, h0⟩ := key 0
  obtain ⟨c₁, h1⟩ := key 1
  have hd := f.2 0 1 0 c₀ c₁ (by decide) h0 h1
  exact ⟨f, c₀, c₁, rfl, h0, h1, hd, fun e => RectEmb.shift_ne_of_disjoint hd (congrArg _ e)⟩

/-- For `n ≥ 2` two cubes can be exchanged: a 2-simplex with a degenerate face has two different
other faces over one map of pointed sets. -/
theorem exists_lift_two_simplex (k : ℕ) :
    ∃ S : (LittleCubesOperad.lift.{u} (k + 2)) _⦋2⦌,
      (∃ v, (LittleCubesOperad.lift.{u} (k + 2)).δ 0 S =
        (LittleCubesOperad.lift.{u} (k + 2)).σ 0 v) ∧
      (LittleCubesOperad.lift.{u} (k + 2)).δ 1 S ≠ (LittleCubesOperad.lift.{u} (k + 2)).δ 2 S := by
  obtain ⟨S, ⟨v, hv⟩, hne⟩ := LittleCubesOperadSanity.exists_two_simplex_δ_one_ne_δ_two k
  exact ⟨ULift.up S, ⟨ULift.up v, congrArg ULift.up hv⟩, fun h => hne (congrArg ULift.down h)⟩

/-- For `n = 1` two intervals cannot be exchanged: the two operations are the faces of no
2-simplex whose third face is degenerate. -/
theorem not_exists_lift_two_simplex_swap (c₀ c₁ : RectEmb 1) (f g : CubeFam.Hom 1 2 1)
    (hf0 : f.1 0 = Sum.inr ⟨0, c₀⟩) (hf1 : f.1 1 = Sum.inr ⟨0, c₁⟩)
    (hg0 : g.1 0 = Sum.inr ⟨0, c₁⟩) (hg1 : g.1 1 = Sum.inr ⟨0, c₀⟩) :
    ¬ ∃ S : (LittleCubesOperad.lift.{u} 1) _⦋2⦌,
      (LittleCubesOperad.lift.{u} 1).δ 0 S =
          ULift.up (LittleCubesOperad.edge (CubeFam.Hom.id 1 1)) ∧
        (LittleCubesOperad.lift.{u} 1).δ 1 S = ULift.up (LittleCubesOperad.edge f) ∧
        (LittleCubesOperad.lift.{u} 1).δ 2 S = ULift.up (LittleCubesOperad.edge g) :=
  fun ⟨S, h0, h1, h2⟩ => LittleCubesOperadSanity.not_exists_two_simplex_swap c₀ c₁ f g hf0 hf1
    hg0 hg1 ⟨S.down, congrArg ULift.down h0, congrArg ULift.down h1, congrArg ULift.down h2⟩

/-! ### Algebras in pointed finite sets and in sets -/

/-- The structure map is an `E_n`-algebra in the commutative ∞-operad, a symmetric monoidal
∞-category. -/
theorem liftProj_mem_littleCubesAlgebras :
    homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n) ∈
      (littleCubesAlgebras n ⟨NFin, 𝟙 _, isSymmetricMonoidal_id⟩).obj (op ⦋0⦌) :=
  (littleCubesAlgebras_nFin n isSymmetricMonoidal_id).1

/-- The algebras in the commutative ∞-operad form a point: as a transformation of algebras lies over
pointed finite sets, there is none but the identity. -/
theorem littleCubesAlgebras_comm :
    littleCubesAlgebras n ⟨NFin.{u}, 𝟙 _, isSymmetricMonoidal_id⟩ =
      Subcomplex.ofSimplex (homVertexEquiv _ _ (LittleCubesOperad.liftProj.{u} n)) :=
  operadAlgebras_comm _

namespace LittleCubesAlgebrasSanity

/-- Sets with the cartesian product. -/
noncomputable abbrev sets : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨_, TypeProd.proj, inferInstance⟩

/-- A commutative monoid is an `E_n`-algebra in sets, for every `n`. -/
theorem commMonoid_mem (M : Type) [CommMonoid M] :
    homVertexEquiv _ sets.total
        (LittleCubesOperad.liftProj.{1} n ≫ nerveMap (TypeProd.commMonoidFunctor M)) ∈
      (littleCubesAlgebras n sets).obj (op ⦋0⦌) :=
  (homVertexEquiv_mem_littleCubesAlgebras_iff n _ _).2
    (TypeProd.isOperadMap_commMonoid M n)

/-- A homomorphism of commutative monoids, as a transformation of the functors that multiply over
the fibres of pointed maps. -/
def commMonoidTransformation {M N : Type} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    TypeProd.commMonoidFunctor M ⟶ TypeProd.commMonoidFunctor N where
  app _ := ⟨some, fun j x => f (x j rfl)⟩
  naturality a b α := TypeProd.hom_ext (funext fun i => Option.bind_fun_some (α i)) fun j x => by
    change f (TypeProd.fibreProd M α j _) = TypeProd.fibreProd N α j _
    exact (map_prod f _ _).trans (Finset.prod_congr rfl fun i _ => (apply_dite f _ _ _).trans
      (dite_congr rfl (fun _ => rfl) fun _ => map_one f))

/-- **Homomorphisms of commutative monoids are maps of `E_n`-algebras** in sets, whether they have
an inverse or not. -/
theorem exists_edge_of_monoidHom {M N : Type} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    ∃ e ∈ (littleCubesAlgebras n sets).obj (op ⦋1⦌),
      ((ihom (LittleCubesOperad.lift.{1} n)).obj sets.total).δ 1 e = homVertexEquiv _ sets.total
        (LittleCubesOperad.liftProj.{1} n ≫ nerveMap (TypeProd.commMonoidFunctor M)) ∧
      ((ihom (LittleCubesOperad.lift.{1} n)).obj sets.total).δ 0 e = homVertexEquiv _ sets.total
        (LittleCubesOperad.liftProj.{1} n ≫ nerveMap (TypeProd.commMonoidFunctor N)) := by
  let p := LittleCubesOperad.liftProj.{1} n
  let H : LittleCubesOperad.lift.{1} n ⊗ Δ[1] ⟶ nerve TypeProd :=
    p ▷ Δ[1] ≫ nerveHomotopy (commMonoidTransformation f)
  have h₀ : ι₀ ≫ H = p ≫ nerveMap (TypeProd.commMonoidFunctor M) :=
    (ι₀_comp_assoc p _).symm.trans (congrArg (p ≫ ·) (ι₀_nerveHomotopy _))
  have h₁ : ι₁ ≫ H = p ≫ nerveMap (TypeProd.commMonoidFunctor N) :=
    (ι₁_comp_assoc p _).symm.trans (congrArg (p ≫ ·) (ι₁_nerveHomotopy _))
  have hH : H ≫ TypeProd.proj = CartesianMonoidalCategory.fst _ Δ[1] ≫ p := by
    have hw : nerveHomotopy (commMonoidTransformation f) ≫ TypeProd.proj =
        CartesianMonoidalCategory.fst NFin.{1} Δ[1] :=
      (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ TypeProd.index).trans
        (nerveHomotopy_id (𝟭 FinPtd.{1}))
    exact (Category.assoc _ _ _).trans ((congrArg (p ▷ Δ[1] ≫ ·) hw).trans
      (CartesianMonoidalCategory.whiskerRight_fst _ _))
  refine ⟨yonedaEquiv (MonoidalClosed.curry H), (edge_mem_operadAlgebras_iff _ _ H).2 ⟨hH, ?_, ?_⟩,
    ?_, ?_⟩
  · exact h₀ ▸ TypeProd.isOperadMap_commMonoid M n
  · exact h₁ ▸ TypeProd.isOperadMap_commMonoid N n
  · exact (SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H).trans (congrArg _ h₀)
  · exact (SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H).trans (congrArg _ h₁)

/-- A monoid, commutative or not, is an `E_1`-algebra in sets. -/
theorem monoid_mem (M : Type) [Monoid M] :
    homVertexEquiv _ sets.total (TypeProd.monoidAlgebra M) ∈
      (littleCubesAlgebras 1 sets).obj (op ⦋0⦌) :=
  (homVertexEquiv_mem_littleCubesAlgebras_iff 1 _ _).2 (TypeProd.isOperadMap_monoidAlgebra M)

/-- The multiplication of the algebra of a monoid: two intervals, the first to the left of the
second, multiply the first value by the second, and with the intervals exchanged the second
by the first. -/
theorem monoidAlgebra_mul (M : Type) [Monoid M] :
    ∃ f g : CubeFam.Hom 1 2 1,
      (TypeProd.monoidAlgebra M).app (op ⦋1⦌) (ULift.up (LittleCubesOperad.edge f)) =
          ComposableArrows.mk₁ ((TypeProd.monoidFunctor M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) f) ∧
        (TypeProd.monoidAlgebra M).app (op ⦋1⦌) (ULift.up (LittleCubesOperad.edge g)) =
          ComposableArrows.mk₁ ((TypeProd.monoidFunctor M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) g) ∧
        f.index = g.index ∧
        ∀ x : Fin 2 → M, TypeProd.orderedProd M f 0 (fun i _ => x i) = x 0 * x 1 ∧
          TypeProd.orderedProd M g 0 (fun i _ => x i) = x 1 * x 0 := by
  obtain ⟨f, c₀, c₁, h0, h1, i0, i1⟩ := LittleCubesOperadSanity.exists_hom_halves
  have hlt : c₀.shift 0 < c₁.shift 0 := by
    have a := i0.subset c₀.shift_mem_image
    have b := i1.subset c₁.shift_mem_image
    exact lt_trans a.2 b.1
  let g : CubeFam.Hom 1 2 1 :=
    LittleCubesOperadSanity.pair c₁ c₀ (f.2 1 0 0 c₁ c₀ (by decide) h1 h0)
  have hf : f.index = fun _ => some (0 : Fin 1) := funext fun i => by
    change (f.1 i).index = _
    fin_cases i
    · exact congrArg CubeFam.Slot.index h0
    · exact congrArg CubeFam.Slot.index h1
  have hg : g.index = fun _ => some (0 : Fin 1) := funext fun i => by
    fin_cases i <;> rfl
  refine ⟨f, g, TypeProd.monoidAlgebra_edge M f, TypeProd.monoidAlgebra_edge M g,
    hf.trans hg.symm, fun x => ?_⟩
  have lf : TypeProd.fibreList f 0 = [0, 1] := by
    refine TypeProd.fibreList_eq f 0 _ (fun i => ?_) (List.pairwise_pair.2 ?_)
    · rw [hf]; fin_cases i <;> simp
    · rw [h0, h1]
      exact hlt
  have lg : TypeProd.fibreList g 0 = [1, 0] := by
    refine TypeProd.fibreList_eq g 0 _ (fun i => ?_) (List.pairwise_pair.2 ?_)
    · rw [hg]; fin_cases i <;> simp
    · exact hlt
  constructor
  · simp only [TypeProd.orderedProd, lf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, dif_pos (congrFun hf 0), dif_pos (congrFun hf 1)]
  · simp only [TypeProd.orderedProd, lg, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, dif_pos (congrFun hg 0), dif_pos (congrFun hg 1)]

/-- The algebra of a monoid that is not commutative does not factor through pointed finite
sets: it is no commutative algebra. -/
theorem monoidAlgebra_not_factor (M : Type) [Monoid M] (a b : M) (hab : a * b ≠ b * a) :
    ¬ ∃ G : NFin.{1} ⟶ nerve TypeProd,
      LittleCubesOperad.liftProj.{1} 1 ≫ G = TypeProd.monoidAlgebra M := by
  rintro ⟨G, hG⟩
  obtain ⟨f, g, ef, eg, hfg, hx⟩ := monoidAlgebra_mul M
  have h : (TypeProd.monoidAlgebra M).app (op ⦋1⦌) (ULift.up (LittleCubesOperad.edge f)) =
      (TypeProd.monoidAlgebra M).app (op ⦋1⦌) (ULift.up (LittleCubesOperad.edge g)) := by
    rw [← hG]
    change G.app _ ((LittleCubesOperad.liftProj.{1} 1).app _ _) =
      G.app _ ((LittleCubesOperad.liftProj.{1} 1).app _ _)
    rw [liftProj_edge, liftProj_edge, hfg]
  have hm : (TypeProd.monoidFunctor M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) f =
      (TypeProd.monoidFunctor M).map (X := (2 : ℕ)) (Y := (1 : ℕ)) g :=
    (Arrow.mk_inj (T := TypeProd) _ _).1
      (congrArg ComposableArrows.arrowEquiv ((ef.symm.trans h).trans eg))
  obtain ⟨ha, -⟩ := hx ![a, b]
  obtain ⟨-, hb⟩ := hx ![a, b]
  exact hab ((ha.symm.trans (TypeProd.map_eq_of_eq hm (0 : Fin 1) fun i _ => ![a, b] i)).trans hb)

/-- **Maps of `E_n`-algebras need no inverse**: in a partial order with finite joins as tensor
product there is one from `x` to `y` exactly when `x ≤ y`. -/
theorem exists_edge_constSection_iff {L : Type u} [SemilatticeSup L] [OrderBot L]
    (h : IsSymmetricMonoidal (JoinFam.proj L)) (x y : L) :
    (∃ e ∈ (littleCubesAlgebras n ⟨_, JoinFam.proj L, h⟩).obj (op ⦋1⦌),
      ((ihom (LittleCubesOperad.lift.{u} n)).obj (nerve (JoinFam L))).δ 1 e = homVertexEquiv _ _
        (LittleCubesOperad.liftProj.{u} n ≫ nerveMap (JoinFam.constSection x)) ∧
      ((ihom (LittleCubesOperad.lift.{u} n)).obj (nerve (JoinFam L))).δ 0 e = homVertexEquiv _ _
        (LittleCubesOperad.liftProj.{u} n ≫ nerveMap (JoinFam.constSection y))) ↔ x ≤ y := by
  let p := LittleCubesOperad.liftProj.{u} n
  constructor
  · rintro ⟨e, he, h₁, h₀⟩
    let k : (LittleCubesOperad.lift.{u} n) _⦋0⦌ := ULift.up (LittleCubesOperad.vertex n 1)
    let ev := evalVertex (nerve (JoinFam L)) k
    obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (ev.app _ e)
    have hpk : p.app _ k = NFin.pt 1 := liftProj_vertex n 1
    have hk (z : L) : ev.app _ (homVertexEquiv _ _ (p ≫ nerveMap (JoinFam.constSection z))) =
        ComposableArrows.mk₀ (⟨1, fun _ => z⟩ : JoinFam L) := by
      refine (evalVertex_homVertexEquiv (p ≫ nerveMap (JoinFam.constSection z)) k).trans ?_
      exact congrArg ((nerveMap (JoinFam.constSection z)).app (op ⦋0⦌)) hpk
    have hs : (nerve (JoinFam L)).δ 1 (ev.app _ e) = ComposableArrows.mk₀ ⟨1, fun _ => x⟩ :=
      (δ_naturality_apply ev 1 e).symm.trans ((congrArg (ev.app (op ⦋0⦌)) h₁).trans (hk x))
    have ht : (nerve (JoinFam L)).δ 0 (ev.app _ e) = ComposableArrows.mk₀ ⟨1, fun _ => y⟩ :=
      (δ_naturality_apply ev 0 e).symm.trans ((congrArg (ev.app (op ⦋0⦌)) h₀).trans (hk y))
    have hp : ev.app _ e ∈ (fibre (JoinFam.proj L) (p.app _ k)).obj (op ⦋1⦌) :=
      range_evalVertex_le (JoinFam.proj L) p k (Z := operadAlgebras p (JoinFam.proj L)) inf_le_left
        _ ⟨⟨e, he⟩, rfl⟩
    rw [hf] at hs ht hp
    obtain rfl : X = ⟨1, fun _ => x⟩ :=
      congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0) hs
    obtain rfl : Y = ⟨1, fun _ => y⟩ :=
      congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0) ht
    obtain ⟨g, hg⟩ := hp
    have hd : (NFin.{u}.map g) (NFin.pt 1) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) :=
      ComposableArrows.ext₁ rfl rfl rfl
    obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (JoinFam.index L) f).symm.trans
      (hg.symm.trans ((congrArg (NFin.{u}.map g) hpk).trans hd)))
    exact f.2 (0 : Fin 1) (0 : Fin 1) (congrFun h3 (0 : Fin 1))
  · intro hxy
    obtain ⟨h0, h1, hq⟩ := constSectionHomotopy_spec hxy
    let H : LittleCubesOperad.lift.{u} n ⊗ Δ[1] ⟶ nerve (JoinFam L) :=
      p ▷ Δ[1] ≫ constSectionHomotopy hxy
    have h₀ : ι₀ ≫ H = p ≫ nerveMap (JoinFam.constSection x) :=
      (ι₀_comp_assoc p _).symm.trans (congrArg (p ≫ ·) h0)
    have h₁ : ι₁ ≫ H = p ≫ nerveMap (JoinFam.constSection y) :=
      (ι₁_comp_assoc p _).symm.trans (congrArg (p ≫ ·) h1)
    have hp (z : L) : IsOperadMap p (JoinFam.proj L) (p ≫ nerveMap (JoinFam.constSection z)) :=
      isOperadMap_comp ((isOperadMap_comm_iff p p).2 rfl) (isOperadMap_constSection z)
    refine ⟨yonedaEquiv (MonoidalClosed.curry H),
      (edge_mem_operadAlgebras_iff _ _ H).2 ⟨?_, h₀ ▸ hp x, h₁ ▸ hp y⟩,
        (SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H).trans (congrArg _ h₀),
        (SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H).trans (congrArg _ h₁)⟩
    exact (Category.assoc _ _ _).trans ((congrArg (p ▷ Δ[1] ≫ ·) hq).trans
      (CartesianMonoidalCategory.whiskerRight_fst_assoc p _ _))

/-- Types with disjoint union. -/
noncomputable abbrev disjointSums : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨_, TypeFam.proj, TypeFam.isSymmetricMonoidal_proj⟩

/-- The pointed finite sets, as families of types, lie over pointed finite sets and are no
`E_0`-algebra: an inert edge does not go to a coCartesian one. -/
theorem pointedSets_not_mem :
    homVertexEquiv _ disjointSums.total
        (LittleCubesOperad.liftProj.{1} 0 ≫ nerveMap TypeFam.pointedSetFunctor) ∉
      (littleCubesAlgebras 0 disjointSums).obj (op ⦋0⦌) :=
  fun h => TypeFam.not_isOperadMap_pointedSet
    ((homVertexEquiv_mem_littleCubesAlgebras_iff 0 _ _).1 h)

end LittleCubesAlgebrasSanity

end InfinityCat
