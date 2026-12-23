import Canon.HigherCat.Duals.Witnesses.PicardPaths
import Canon.HigherCat.Duals.Witnesses.PicardSpace

/-!
# Picard `∞`-groupoids: inverses up to paths

In the `Γ`-space `HigherCat.gammaSpace N` of a simplicial commutative monoid `N` a vertex `y`
is a dual of a vertex `x` as soon as an edge of `N` joins `0` to `x + y`: the unit of the
adjunction is that edge and the counit is the same edge read backwards. The triangle identities
hold because `N` is strictly commutative, so that the two translates `E + y` and `y + E` of the
edge `E` coincide. The 2-morphisms needed are the arrows `HigherCat.HoArrow.ofLegs` of the homotopy
category that come from paths of objects.

Consequently, when the simplicial set underlying `N` is a Kan complex, `gammaSpace N` has duals
exactly when all its objects are invertible, that is, when the path components of `N` form a
group; it then has duals in every dimension in which it is regarded. For every such `N` the
simplices with invertible vertices form a Picard `∞`-groupoid `HigherCat.gammaSpace.units N`
mapping to `gammaSpace N`, and the fully dualizable objects of `gammaSpace N` are exactly its
invertible objects.

## Main definitions and statements

* `HigherCat.isInvertibleObj_of_isFullyDualizable`: fully dualizable objects of a functor from
  Segal's category to spaces are invertible.
* `HigherCat.gammaSpace.isAdjointPair_of_edge`: duals from inverses up to a path.
* `HigherCat.hasDuals_gammaSpace_iff`, `HigherCat.hasDuals_gammaSpace_iff_forall_isInvertibleObj`,
  `HigherCat.hasDuals_gammaSpace_comp_iteratedExtensionFunctor_iff`: the `Γ`-spaces of this kind
  that have duals.
* `HigherCat.gammaSpace.units`, `HigherCat.hasDuals_gammaSpace_units`,
  `HigherCat.isFullyDualizable_gammaSpace_iff`: the invertible part and the fully dualizable
  objects.
* `HigherCat.natTuples`, `HigherCat.hasDuals_gammaSpace_natTuples`,
  `HigherCat.natTuples_add_ne_zero`: duals that are inverses up to a path only.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

section Dualizable

/-- A fully dualizable object of a functor from Segal's category to spaces is invertible: it is
equivalent to the image of an object of a functor with duals, all of whose objects are
invertible, and natural transformations and equivalences preserve invertible objects. -/
theorem isInvertibleObj_of_isFullyDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) : IsInvertibleObj A x := by
  obtain ⟨D, F, d, -, hD, he⟩ := h
  obtain ⟨y, p, e, h0, h1, hf⟩ := isInvertibleObj_of_hasDuals D hD d
  have nat : ∀ {a b : SegalGamma} (f : a ⟶ b) (q : (D.obj a).Obj),
      objMap (A.map f) (objMap (F.app a) q) = objMap (F.app b) (objMap (D.map f) q) :=
    fun {a b} f q => by
      change objMap (F.app a ≫ A.map f) q = objMap (D.map f ≫ F.app b) q
      rw [F.naturality]
  refine ⟨objMap (F.app (1 : ℕ)) y, objMap (F.app (2 : ℕ)) p, objMap (F.app (0 : ℕ)) e,
    ?_, ?_, ?_⟩
  · rw [nat]
    exact Eq.trans (h0.map (F.app (1 : ℕ))) he
  · rw [nat]
    exact h1.map (F.app (1 : ℕ))
  · rw [nat, nat]
    exact hf.map (F.app (1 : ℕ))

end Dualizable

section Faces

variable {M : Type u} [AddCommMonoid M]

/-- The face `d₀` of a pair in the bar construction of a commutative monoid drops its first
entry. -/
theorem gammaPush_cutIndex_δ_zero (q : Fin 2 → M) :
    gammaPush (cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom) q = ![q 1] := by
  funext j
  rw [gammaPush_cutIndex]
  fin_cases j
  simp [Fin.sum_univ_two, SimplexCategory.δ]

/-- The face `d₁` of a pair in the bar construction of a commutative monoid adds its
entries. -/
theorem gammaPush_cutIndex_δ_one (q : Fin 2 → M) :
    gammaPush (cutIndex (SimplexCategory.δ (1 : Fin 3)).toOrderHom) q = ![q 0 + q 1] := by
  funext j
  rw [gammaPush_cutIndex]
  fin_cases j
  simp [Fin.sum_univ_two, SimplexCategory.δ]

/-- The face `d₂` of a pair in the bar construction of a commutative monoid drops its second
entry. -/
theorem gammaPush_cutIndex_δ_two (q : Fin 2 → M) :
    gammaPush (cutIndex (SimplexCategory.δ (2 : Fin 3)).toOrderHom) q = ![q 0] := by
  have h : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide
  funext j
  rw [gammaPush_cutIndex]
  fin_cases j
  simp [Fin.sum_univ_two, SimplexCategory.δ, h]

end Faces

section PathModel

variable {N : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u}}

variable (N) in
/-- A tuple of edges of `N`, as an edge of the space of simplices of the first direction of the
bar construction of the `Γ`-space of `N`. -/
def gammaSpace.path {a : ℕ} (σ : Fin a → N.obj (op ⦋1⦌)) :
    ((((deloopingSpace (gammaSpace N)).cells 1) _⦋a⦌) _⦋0⦌) _⦋1⦌ :=
  σ

variable (N) in
/-- The 2-morphism of the bar construction of the `Γ`-space of `N` given by two tuples `σ` and
`τ` of edges of `N` with the same starting points: it goes from the tuple of the ends of `σ`
to the tuple of the ends of `τ`. -/
noncomputable def gammaSpace.arrow {a : ℕ} (σ τ : Fin a → N.obj (op ⦋1⦌))
    (h : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (σ j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ j)) :
    HoArrow (((deloopingSpace (gammaSpace N)).cells 1) _⦋a⦌) :=
  HoArrow.ofLegs _ (gammaSpace.path N σ) (gammaSpace.path N τ)
    (congrArg (gammaSpace.simplex N) (funext h))

/-- The source of the 2-morphism of two tuples of edges. -/
theorem gammaSpace.src_arrow {a : ℕ} (σ τ : Fin a → N.obj (op ⦋1⦌))
    (h : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (σ j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ j)) :
    (gammaSpace.arrow N σ τ h).src = gammaSpace.simplex N (fun j => (N.map (SimplexCategory.δ (0 : Fin 2)).op).hom (σ j)) :=
  rfl

/-- The target of the 2-morphism of two tuples of edges. -/
theorem gammaSpace.tgt_arrow {a : ℕ} (σ τ : Fin a → N.obj (op ⦋1⦌))
    (h : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (σ j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ j)) :
    (gammaSpace.arrow N σ τ h).tgt = gammaSpace.simplex N (fun j => (N.map (SimplexCategory.δ (0 : Fin 2)).op).hom (τ j)) :=
  rfl

/-- The simplicial operators of the first direction push the 2-morphism of two tuples of edges
forward to the 2-morphism of the pushed tuples. -/
theorem gammaSpace.map_arrow {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {σ τ : Fin a → N.obj (op ⦋1⦌)}
    (h : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (σ j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ j))
    {σ' τ' : Fin b → N.obj (op ⦋1⦌)} (hσ : gammaPush (cutIndex θ.toOrderHom) σ = σ')
    (hτ : gammaPush (cutIndex θ.toOrderHom) τ = τ')
    (h' : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (σ' j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ' j)) :
    (gammaSpace.arrow N σ τ h).map (((deloopingSpace (gammaSpace N)).cells 1).map θ.op) =
      gammaSpace.arrow N σ' τ' h' :=
  (HoArrow.map_ofLegs _ _ _ _).trans
    (HoArrow.ofLegs_congr (congrArg (gammaSpace.path N) hσ) (congrArg (gammaSpace.path N) hτ) _ _)

/-- The 2-morphism of a tuple of edges taken twice is the identity of the tuple of its ends. -/
theorem gammaSpace.arrow_self {a : ℕ} (σ : Fin a → N.obj (op ⦋1⦌)) {ω : Fin a → N.obj (op ⦋0⦌)}
    (hω : ∀ j, (N.map (SimplexCategory.δ (0 : Fin 2)).op).hom (σ j) = ω j) :
    gammaSpace.arrow N σ σ (fun _ => rfl) = HoArrow.id (gammaSpace.simplex N ω) :=
  HoArrow.ofLegs_self _ (congrArg (gammaSpace.simplex N) (funext hω))

/-- The 2-morphisms of tuples of edges with the same starting points compose by dropping the
middle tuple. -/
theorem gammaSpace.isComposite_arrow {a : ℕ} (σ τ ρ : Fin a → N.obj (op ⦋1⦌))
    (h : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (σ j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ j))
    (h' : ∀ j, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (τ j) = (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (ρ j)) :
    HoArrow.IsComposite (gammaSpace.arrow N σ τ h) (gammaSpace.arrow N τ ρ h')
      (gammaSpace.arrow N σ ρ fun j => (h j).trans (h' j)) :=
  HoArrow.isComposite_ofLegs _ _ _ _ _

/-- In the bar construction of the `Γ`-space of a simplicial commutative monoid `N`, the
1-morphism of a vertex `x` is left adjoint to the 1-morphism of a vertex `y` as soon as an edge
`E` of `N` joins `0` to `x + y`. The 4-simplex is the tuple `(y, x, y, x)`; the unit is the
edge `E` and the counit is `E` read backwards, and the triangle identities hold because the
two translates `E + y` and `y + E` of `E` are the same edge. -/
theorem gammaSpace.isAdjointPair_of_edge (x y : N.obj (op ⦋0⦌)) (E : N.obj (op ⦋1⦌))
    (h₁ : (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom E = 0)
    (h₀ : (N.map (SimplexCategory.δ (0 : Fin 2)).op).hom E = x + y) :
    AdmitsAdjoints.IsAdjointPair ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![x]) (gammaSpace.simplex N ![y]) := by
  let c : N.obj (op ⦋0⦌) → N.obj (op ⦋1⦌) := fun z =>
    (N.map (SimplexCategory.σ (0 : Fin 1)).op).hom z
  have hc : ∀ (i : Fin 2) (z : N.obj (op ⦋0⦌)),
      (N.map (SimplexCategory.δ i).op).hom (c z) = z := fun i z => by
    have h : SimplexCategory.δ i ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    have h2 := congrArg (fun f => f.hom z)
      (N.map_comp (SimplexCategory.σ (0 : Fin 1)).op (SimplexCategory.δ i).op)
    rw [← op_comp, h, op_id, N.map_id] at h2
    exact h2.symm
  have hcz : c 0 = 0 := map_zero _
  have h₀' : (N.map (SimplexCategory.δ (0 : Fin 2)).op).hom E = y + x := h₀.trans (add_comm x y)
  have t334 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 3 3 4 = gammaSpace.simplex N ![0, x] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t134 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 1 3 4 = gammaSpace.simplex N ![x + y, x] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t124 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 1 2 4 = gammaSpace.simplex N ![x, y + x] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t122 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 1 2 2 = gammaSpace.simplex N ![x, 0] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t011 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 0 1 1 = gammaSpace.simplex N ![y, 0] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t013 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 0 1 3 = gammaSpace.simplex N ![y, x + y] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t023 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 0 2 3 = gammaSpace.simplex N ![y + x, y] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t223 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 2 2 3 = gammaSpace.simplex N ![0, y] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t012 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 0 1 2 = gammaSpace.simplex N ![y, x] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have t234 : triangleOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 2 3 4 = gammaSpace.simplex N ![y, x] := by
    rw [gammaSpace.triangleOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp]
  have e34 : edgeOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 3 4 = gammaSpace.simplex N ![x] := by
    rw [gammaSpace.edgeOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  have e12 : edgeOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 1 2 = gammaSpace.simplex N ![x] := by
    rw [gammaSpace.edgeOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  have e01 : edgeOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 0 1 = gammaSpace.simplex N ![y] := by
    rw [gammaSpace.edgeOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  have e23 : edgeOf ((deloopingSpace (gammaSpace N)).cells 1)
      (gammaSpace.simplex N ![y, x, y, x]) 2 3 = gammaSpace.simplex N ![y] := by
    rw [gammaSpace.edgeOf_simplex]
    refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
    rw [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  have hA : ∀ j : Fin 2, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c 0, c x] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![E, c x] j) := fun j => by
    fin_cases j <;> simp [hc, h₁]
  have hB : ∀ j : Fin 2, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c x, E] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c x, c 0] j) := fun j => by
    fin_cases j <;> simp [hc, h₁]
  have hC : ∀ j : Fin 2, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c y, c 0] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c y, E] j) := fun j => by
    fin_cases j <;> simp [hc, h₁]
  have hD : ∀ j : Fin 2, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![E, c y] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c 0, c y] j) := fun j => by
    fin_cases j <;> simp [hc, h₁]
  have hη : ∀ j : Fin 1, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c 0] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![E] j) := fun j => by
    fin_cases j; simp [hc, h₁]
  have hε : ∀ j : Fin 1, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![E] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c 0] j) := fun j => (hη j).symm
  have hx : ∀ j : Fin 1, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c x] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![E + c x] j) := fun j => by
    fin_cases j; simp [hc, h₁]
  have hy : ∀ j : Fin 1, (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![c y] j) =
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom (![E + c y] j) := fun j => by
    fin_cases j; simp [hc, h₁]
  set Y := (deloopingSpace (gammaSpace N)).cells 1 with hY
  have hA0 : (gammaSpace.arrow N ![c 0, c x] ![E, c x] hA).map (Y.δ 0) =
      gammaSpace.arrow N ![c x] ![c x] (fun _ => rfl) :=
    gammaSpace.map_arrow (SimplexCategory.δ 0) hA (gammaPush_cutIndex_δ_zero _)
      (gammaPush_cutIndex_δ_zero _) _
  have hA2 : (gammaSpace.arrow N ![c 0, c x] ![E, c x] hA).map (Y.δ 2) =
      gammaSpace.arrow N ![c 0] ![E] hη :=
    gammaSpace.map_arrow (SimplexCategory.δ 2) hA (gammaPush_cutIndex_δ_two _)
      (gammaPush_cutIndex_δ_two _) _
  have hA1 : (gammaSpace.arrow N ![c 0, c x] ![E, c x] hA).map (Y.δ 1) =
      gammaSpace.arrow N ![c x] ![E + c x] hx :=
    gammaSpace.map_arrow (SimplexCategory.δ 1) hA
      (by rw [gammaPush_cutIndex_δ_one]; simp [hcz]) (gammaPush_cutIndex_δ_one _) _
  have hB2 : (gammaSpace.arrow N ![c x, E] ![c x, c 0] hB).map (Y.δ 2) =
      gammaSpace.arrow N ![c x] ![c x] (fun _ => rfl) :=
    gammaSpace.map_arrow (SimplexCategory.δ 2) hB (gammaPush_cutIndex_δ_two _)
      (gammaPush_cutIndex_δ_two _) _
  have hB0 : (gammaSpace.arrow N ![c x, E] ![c x, c 0] hB).map (Y.δ 0) =
      gammaSpace.arrow N ![E] ![c 0] hε :=
    gammaSpace.map_arrow (SimplexCategory.δ 0) hB (gammaPush_cutIndex_δ_zero _)
      (gammaPush_cutIndex_δ_zero _) _
  have hB1 : (gammaSpace.arrow N ![c x, E] ![c x, c 0] hB).map (Y.δ 1) =
      gammaSpace.arrow N ![E + c x] ![c x] (fun j => (hx j).symm) :=
    gammaSpace.map_arrow (SimplexCategory.δ 1) hB
      ((gammaPush_cutIndex_δ_one _).trans (congrArg (fun t => ![t]) (add_comm (c x) E)))
      (by rw [gammaPush_cutIndex_δ_one]; simp [hcz]) _
  have hC2 : (gammaSpace.arrow N ![c y, c 0] ![c y, E] hC).map (Y.δ 2) =
      gammaSpace.arrow N ![c y] ![c y] (fun _ => rfl) :=
    gammaSpace.map_arrow (SimplexCategory.δ 2) hC (gammaPush_cutIndex_δ_two _)
      (gammaPush_cutIndex_δ_two _) _
  have hC0 : (gammaSpace.arrow N ![c y, c 0] ![c y, E] hC).map (Y.δ 0) =
      gammaSpace.arrow N ![c 0] ![E] hη :=
    gammaSpace.map_arrow (SimplexCategory.δ 0) hC (gammaPush_cutIndex_δ_zero _)
      (gammaPush_cutIndex_δ_zero _) _
  have hC1 : (gammaSpace.arrow N ![c y, c 0] ![c y, E] hC).map (Y.δ 1) =
      gammaSpace.arrow N ![c y] ![E + c y] hy :=
    gammaSpace.map_arrow (SimplexCategory.δ 1) hC
      (by rw [gammaPush_cutIndex_δ_one]; simp [hcz])
      ((gammaPush_cutIndex_δ_one _).trans (congrArg (fun t => ![t]) (add_comm (c y) E))) _
  have hD0 : (gammaSpace.arrow N ![E, c y] ![c 0, c y] hD).map (Y.δ 0) =
      gammaSpace.arrow N ![c y] ![c y] (fun _ => rfl) :=
    gammaSpace.map_arrow (SimplexCategory.δ 0) hD (gammaPush_cutIndex_δ_zero _)
      (gammaPush_cutIndex_δ_zero _) _
  have hD2 : (gammaSpace.arrow N ![E, c y] ![c 0, c y] hD).map (Y.δ 2) =
      gammaSpace.arrow N ![E] ![c 0] hε :=
    gammaSpace.map_arrow (SimplexCategory.δ 2) hD (gammaPush_cutIndex_δ_two _)
      (gammaPush_cutIndex_δ_two _) _
  have hD1 : (gammaSpace.arrow N ![E, c y] ![c 0, c y] hD).map (Y.δ 1) =
      gammaSpace.arrow N ![E + c y] ![c y] (fun j => (hy j).symm) :=
    gammaSpace.map_arrow (SimplexCategory.δ 1) hD (gammaPush_cutIndex_δ_one _)
      (by rw [gammaPush_cutIndex_δ_one]; simp [hcz]) _
  have hidx : gammaSpace.arrow N ![c x] ![c x] (fun _ => rfl) =
      HoArrow.id (gammaSpace.simplex N ![x]) :=
    gammaSpace.arrow_self _ fun j => by fin_cases j; simp [hc]
  have hidy : gammaSpace.arrow N ![c y] ![c y] (fun _ => rfl) =
      HoArrow.id (gammaSpace.simplex N ![y]) :=
    gammaSpace.arrow_self _ fun j => by fin_cases j; simp [hc]
  have hid0 : gammaSpace.arrow N ![c 0] ![c 0] (fun _ => rfl) =
      HoArrow.id (gammaSpace.simplex N ![0]) :=
    gammaSpace.arrow_self _ fun j => by fin_cases j; simp [hc]
  have hidE : gammaSpace.arrow N ![E] ![E] (fun _ => rfl) =
      HoArrow.id (gammaSpace.simplex N ![y + x]) :=
    gammaSpace.arrow_self _ fun j => by fin_cases j; simp [h₀']
  have hω : AdmitsAdjoints.IsAdjunctionCell Y (gammaSpace.simplex N ![y, x, y, x]) := by
    refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
    rw [t334, t134, t124, t122, t011, t013, t023, t223, t012, t234, e34, e12, e01, e23]
    refine ⟨gammaSpace.arrow N ![c 0, c x] ![E, c x] hA,
      gammaSpace.arrow N ![c x, E] ![c x, c 0] hB, gammaSpace.arrow N ![c y, c 0] ![c y, E] hC,
      gammaSpace.arrow N ![E, c y] ![c 0, c y] hD, HoArrow.id (gammaSpace.simplex N ![y, x]),
      HoArrow.id (gammaSpace.simplex N ![y, x]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
      HoArrow.isComposite_id _, HoArrow.isComposite_id _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (gammaSpace.src_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc]))
    · exact (gammaSpace.tgt_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc, h₀]))
    · exact (gammaSpace.src_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc, h₀']))
    · exact (gammaSpace.tgt_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc]))
    · exact (gammaSpace.src_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc]))
    · exact (gammaSpace.tgt_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc, h₀]))
    · exact (gammaSpace.src_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc, h₀']))
    · exact (gammaSpace.tgt_arrow _ _ _).trans (congrArg (gammaSpace.simplex N) (funext fun j => by
        fin_cases j <;> simp [hc]))
    · exact hA0.trans hidx
    · exact hB2.trans hidx
    · exact hC2.trans hidy
    · exact hD0.trans hidy
    · have hv : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (gammaSpace.simplex N ![y, x]))) =
          gammaSpace.simplex N ![0] := by
        change gammaSpace.simplex N (gammaPush (cutIndex (SimplexCategory.σ (0 : Fin 1)).toOrderHom)
          (gammaPush (cutIndex (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
            (gammaPush (cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom) ![y, x]))) = _
        refine congrArg (gammaSpace.simplex N) (funext fun j => ?_)
        rw [gammaPush_cutIndex]
        fin_cases j
        simp
      rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow, hv, ← hid0, hC0, hA2]
      exact gammaSpace.isComposite_arrow _ _ _ _ _
    · have hv : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (gammaSpace.simplex N ![y, x]) =
          gammaSpace.simplex N ![y + x] :=
        congrArg (gammaSpace.simplex N) (gammaPush_cutIndex_δ_one _)
      rw [HoArrow.map_id_arrow, hv, ← hidE, hD2, hB0]
      exact gammaSpace.isComposite_arrow _ _ _ _ _
    · refine ⟨HoArrow.id (gammaSpace.simplex N ![x]), ?_, ?_⟩
      · rw [hA1, hB1, ← hidx]
        exact gammaSpace.isComposite_arrow _ _ _ _ _
      · have hv : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (gammaSpace.simplex N ![y, x]) =
            gammaSpace.simplex N ![x] :=
          congrArg (gammaSpace.simplex N) (gammaPush_cutIndex_δ_zero _)
        rw [HoArrow.map_id_arrow, hv]
        exact HoArrow.isComposite_id _
    · refine ⟨HoArrow.id (gammaSpace.simplex N ![y]), ?_, ?_⟩
      · rw [hC1, hD1, ← hidy]
        exact gammaSpace.isComposite_arrow _ _ _ _ _
      · have hv : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) (gammaSpace.simplex N ![y, x]) =
            gammaSpace.simplex N ![y] :=
          congrArg (gammaSpace.simplex N) (gammaPush_cutIndex_δ_two _)
        rw [HoArrow.map_id_arrow, hv]
        exact HoArrow.isComposite_id _
  exact ⟨gammaSpace.simplex N ![y, x, y, x], hω, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, e12.symm⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, e23.symm⟩⟩

variable (N)

/-- The `Γ`-space of a simplicial commutative monoid has duals as soon as every vertex `x` has
an inverse up to a path: a vertex `y` and an edge from `0` to `x + y`. -/
theorem hasDuals_gammaSpace_of_forall_exists_edge
    (h : ∀ x : N.obj (op ⦋0⦌), ∃ (y : N.obj (op ⦋0⦌)) (E : N.obj (op ⦋1⦌)),
      (N.map (SimplexCategory.δ (1 : Fin 2)).op).hom E = 0 ∧
        (N.map (SimplexCategory.δ (0 : Fin 2)).op).hom E = x + y) :
    HasDuals (gammaSpace N) := by
  refine ⟨fun f => ?_, hasAdjoints_of_le_one _ (Nat.zero_le 1)⟩
  obtain ⟨y, E, h₁, h₀⟩ := h ((show Fin 1 → N.obj (op ⦋0⦌) from f) 0)
  have hf : f = gammaSpace.simplex N ![(show Fin 1 → N.obj (op ⦋0⦌) from f) 0] := by
    change (show Fin 1 → N.obj (op ⦋0⦌) from f) = ![(show Fin 1 → N.obj (op ⦋0⦌) from f) 0]
    funext j
    fin_cases j
    rfl
  rw [hf]
  exact ⟨⟨_, gammaSpace.isAdjointPair_of_edge y _ E h₁ (h₀.trans (add_comm _ _))⟩,
    ⟨_, gammaSpace.isAdjointPair_of_edge _ y E h₁ h₀⟩⟩

/-- A simplicial commutative monoid whose underlying simplicial set is a Kan complex gives a
`Γ`-space with duals exactly when each of its vertices has an inverse up to paths, that is,
when its path components form a group. -/
theorem hasDuals_gammaSpace_iff [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] :
    HasDuals (gammaSpace N) ↔ ∀ x : N.obj (op ⦋0⦌), ∃ y : N.obj (op ⦋0⦌),
      SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (x + y) = SSet.π₀.mk 0 := by
  refine ⟨fun h x => exists_π₀_mk_add_eq_of_hasDuals_gammaSpace N h x, fun h => ?_⟩
  refine hasDuals_gammaSpace_of_forall_exists_edge N fun x => ?_
  obtain ⟨y, hy⟩ := h x
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (K := N ⋙ forget AddCommMonCat.{u}) hy.symm
  exact ⟨y, e.edge, e.src_eq, e.tgt_eq⟩

/-- A simplicial commutative monoid whose underlying simplicial set is a Kan complex gives a
`Γ`-space with duals exactly when all of its objects are invertible: the symmetric monoidal
`∞`-groupoids of this kind that have duals are the Picard `∞`-groupoids. -/
theorem hasDuals_gammaSpace_iff_forall_isInvertibleObj
    [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] :
    HasDuals (gammaSpace N) ↔
      ∀ a : ((gammaSpace N).obj (1 : ℕ)).Obj, IsInvertibleObj (gammaSpace N) a := by
  refine ⟨fun h a => isInvertibleObj_of_hasDuals _ h a, fun h => ?_⟩
  exact (hasDuals_gammaSpace_iff N).2 fun x =>
    (isInvertibleObj_gammaSpace_iff N x).1 (h (gammaSpace.object N x))

/-- A Picard `∞`-groupoid of this kind has duals when it is regarded as an `(∞, k)`-category,
for every `k`, and only a Picard `∞`-groupoid does. -/
theorem hasDuals_gammaSpace_comp_iteratedExtensionFunctor_iff
    [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] (k : ℕ) :
    HasDuals (gammaSpace N ⋙ iteratedExtensionFunctor 0 k) ↔
      ∀ a : ((gammaSpace N).obj (1 : ℕ)).Obj, IsInvertibleObj (gammaSpace N) a :=
  (hasDuals_comp_iteratedExtensionFunctor_zero_iff _ k).trans
    (hasDuals_gammaSpace_iff_forall_isInvertibleObj N)

/-- A vertex `w` of a simplicial commutative monoid has an inverse up to paths: some vertex `y`
such that `w + y` lies in the path component of `0`. -/
def gammaSpace.HasInverse (w : N.obj (op ⦋0⦌)) : Prop :=
  ∃ y : N.obj (op ⦋0⦌), SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (w + y) = SSet.π₀.mk 0

/-- The vertex `0` has an inverse up to paths. -/
theorem gammaSpace.hasInverse_zero : gammaSpace.HasInverse N 0 :=
  ⟨0, congrArg SSet.π₀.mk (add_zero _)⟩

variable {N} in
/-- The vertices with an inverse up to paths are closed under addition. -/
theorem gammaSpace.HasInverse.add {w w' : N.obj (op ⦋0⦌)} (h : gammaSpace.HasInverse N w)
    (h' : gammaSpace.HasInverse N w') : gammaSpace.HasInverse N (w + w') := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  refine ⟨y + y', ?_⟩
  have h1 := (gammaSpace.π₀_mk_add_right N hy (w' + y')).trans
    (congrArg SSet.π₀.mk (zero_add _))
  exact (congrArg SSet.π₀.mk (add_add_add_comm w w' y y')).trans (h1.trans hy')

/-- The simplices of a simplicial commutative monoid all of whose vertices have an inverse up
to paths form a submonoid in each dimension. -/
def gammaSpace.unitsSubmonoid (l : SimplexCategoryᵒᵖ) : AddSubmonoid (N.obj l) where
  carrier := {z | ∀ v : ⦋0⦌ ⟶ l.unop, gammaSpace.HasInverse N ((N.map v.op).hom z)}
  zero_mem' v := by
    rw [map_zero]
    exact gammaSpace.hasInverse_zero N
  add_mem' hz hz' v := by
    rw [map_add]
    exact (hz v).add (hz' v)

/-- The invertible part of a simplicial commutative monoid `N`: the simplicial commutative
monoid of the simplices of `N` all of whose vertices have an inverse up to paths. -/
def gammaSpace.units : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u} where
  obj l := AddCommMonCat.of (gammaSpace.unitsSubmonoid N l)
  map {l l'} θ := AddCommMonCat.ofHom
    (((N.map θ).hom.comp (gammaSpace.unitsSubmonoid N l).subtype).codRestrict
      (gammaSpace.unitsSubmonoid N l') fun z v => by
        have h := z.2 (v ≫ θ.unop)
        rw [op_comp, N.map_comp] at h
        exact h)
  map_id l := by
    ext z
    exact congrArg (fun f => f.hom z.1) (N.map_id l)
  map_comp θ θ' := by
    ext z
    exact congrArg (fun f => f.hom z.1) (N.map_comp θ θ')

/-- The inclusion of the invertible part. -/
def gammaSpace.unitsι : gammaSpace.units N ⟶ N where
  app l := AddCommMonCat.ofHom (gammaSpace.unitsSubmonoid N l).subtype
  naturality _ _ _ := rfl

variable {N} in
/-- The map of `Γ`-spaces induced by a map of simplicial commutative monoids: it applies the
map to every entry of a tuple. -/
def gammaSpace.map {N' : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u}} (φ : N' ⟶ N) :
    gammaSpace N' ⟶ gammaSpace N :=
  Functor.whiskerRight ((flipFunctor _ _ _).map (Functor.whiskerRight φ gammaSet))
    (Functor.const _)

variable {N} in
/-- A vertex of `N` that has an inverse up to paths, as a vertex of the invertible part. -/
def gammaSpace.unitsVertex (x : N.obj (op ⦋0⦌)) (hx : gammaSpace.HasInverse N x) :
    (gammaSpace.units N).obj (op ⦋0⦌) :=
  ⟨x, fun v => by
    obtain rfl : v = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    rw [op_id, N.map_id]
    exact hx⟩

/-- The invertible part of a simplicial commutative monoid whose underlying simplicial set is a
Kan complex gives a `Γ`-space with duals: a Picard `∞`-groupoid. -/
theorem hasDuals_gammaSpace_units [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] :
    HasDuals (gammaSpace (gammaSpace.units N)) := by
  refine hasDuals_gammaSpace_of_forall_exists_edge _ fun x => ?_
  have hx : gammaSpace.HasInverse N x.1 := by
    have h := x.2 (𝟙 ⦋0⦌)
    rwa [op_id, N.map_id] at h
  obtain ⟨y, hy⟩ := hx
  have hy' : gammaSpace.HasInverse N y := ⟨x.1, by rwa [add_comm]⟩
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (K := N ⋙ forget AddCommMonCat.{u}) hy.symm
  have hE : e.edge ∈ gammaSpace.unitsSubmonoid N (op ⦋1⦌) := fun v => by
    have hv := SimplexCategory.eq_const_of_zero v
    generalize v.toOrderHom 0 = i at hv
    subst hv
    fin_cases i
    · have h : (N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).hom e.edge = 0 := by
        rw [← SimplexCategory.δ_one_eq_const]
        exact e.src_eq
      change gammaSpace.HasInverse N ((N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).hom e.edge)
      rw [h]
      exact gammaSpace.hasInverse_zero N
    · have h : (N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).hom e.edge = x.1 + y := by
        rw [← SimplexCategory.δ_zero_eq_const]
        exact e.tgt_eq
      change gammaSpace.HasInverse N ((N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).hom e.edge)
      rw [h]
      exact ⟨0, (congrArg SSet.π₀.mk (add_zero _)).trans hy⟩
  exact ⟨gammaSpace.unitsVertex y hy', ⟨e.edge, hE⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩

/-- In the `Γ`-space of a simplicial commutative monoid whose underlying simplicial set is a
Kan complex, the object of a vertex with an inverse up to paths is fully dualizable: it comes
from the invertible part, a Picard `∞`-groupoid. -/
theorem isFullyDualizable_gammaSpace_object [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})]
    (x : N.obj (op ⦋0⦌)) (hx : gammaSpace.HasInverse N x) :
    IsFullyDualizable (gammaSpace N) (gammaSpace.object N x) :=
  ⟨gammaSpace (gammaSpace.units N), gammaSpace.map (gammaSpace.unitsι N),
    gammaSpace.object _ (gammaSpace.unitsVertex x hx), isSymmetricMonoidal_gammaSpace _,
    hasDuals_gammaSpace_units N, rfl⟩

/-- In the `Γ`-space of a simplicial commutative monoid whose underlying simplicial set is a
Kan complex, the fully dualizable objects are the invertible objects: the fully dualizable part
of a symmetric monoidal `∞`-groupoid of this kind is its Picard `∞`-groupoid. -/
theorem isFullyDualizable_gammaSpace_iff [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})]
    (a : ((gammaSpace N).obj (1 : ℕ)).Obj) :
    IsFullyDualizable (gammaSpace N) a ↔ IsInvertibleObj (gammaSpace N) a := by
  refine ⟨isInvertibleObj_of_isFullyDualizable, fun h => ?_⟩
  rw [← gammaSpace.object_vertex N a] at h ⊢
  exact isFullyDualizable_gammaSpace_object N _ ((isInvertibleObj_gammaSpace_iff N _).1 h)

end PathModel

section Tuples

/-- The simplicial commutative monoid of tuples of natural numbers, added entrywise: its
`l`-simplices are the `(l + 1)`-tuples, and a simplicial operator reindexes them. It is the
nerve of the groupoid whose objects are the natural numbers, with exactly one isomorphism
between any two of them. -/
def natTuples : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{0} where
  obj l := AddCommMonCat.of (Fin (l.unop.len + 1) → ℕ)
  map θ := AddCommMonCat.ofHom
    { toFun := fun a => a ∘ θ.unop.toOrderHom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `Γ`-space of the tuples of natural numbers has duals: any two numbers are joined by an
edge, so every number is an inverse, up to a path, of every other. -/
theorem hasDuals_gammaSpace_natTuples : HasDuals (gammaSpace natTuples) :=
  hasDuals_gammaSpace_of_forall_exists_edge _ fun x =>
    ⟨0, (![0, x 0] : Fin 2 → ℕ), by
      funext j
      fin_cases j
      rfl, by
      funext j
      fin_cases j
      rfl⟩

/-- In the tuples of natural numbers the vertex `1` has no inverse: its duals are inverses up
to a path only, and the unit and the counit of its adjunctions are not identities. -/
theorem natTuples_add_ne_zero (y : natTuples.obj (op ⦋0⦌)) :
    (show natTuples.obj (op ⦋0⦌) from fun _ => 1) + y ≠ 0 := fun h => by
  have h0 : 1 + (show Fin 1 → ℕ from y) 0 = 0 := congrFun h 0
  omega

/-- The tuples of natural numbers have duals in every dimension in which they are regarded. -/
theorem hasDuals_gammaSpace_natTuples_comp_iteratedExtensionFunctor (k : ℕ) :
    HasDuals (gammaSpace natTuples ⋙ iteratedExtensionFunctor 0 k) :=
  (hasDuals_comp_iteratedExtensionFunctor_zero_iff _ k).2 hasDuals_gammaSpace_natTuples

end Tuples

end HigherCat
