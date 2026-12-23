import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSliceArrow
import Canon.Lemmas.HigherCat.IdentityInvertible

/-!
# The identity is initial among the arrows out of a point

In the arrows out of a point `x`, the extra degeneracy turns an arrow into a triangle under the
identity of `x`, and the paths to `x` contract.  So every endomorphism of the identity is trivial,
as is every arrow between two points in its path component.

## Main results

* `HigherCat.underSlice.subsingleton_hom_of_π₀_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The start of the contraction of paths towards their end is the time of the contraction. -/
theorem pathSpace.contractionEnd_ev_zero (Z : SSet.{u}) :
    pathSpace.contractionEnd Z ≫ pathSpace.ev Z 0 =
      lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (𝟙 (pathSpace Z)) := by
  rw [pathSpace.comp_ev, pathSpace.contractionEnd, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  rw [pathSpace.incl, comp_lift]
  ext : 1
  · rw [lift_fst, lift_fst, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, Category.id_comp]
    refine Eq.trans ?_ (Category.comp_id _)
    rw [← lift_const_zero_id_intervalMax, ← Category.assoc, comp_lift, Category.comp_id,
      SSet.comp_const]
  · rw [lift_snd, lift_snd, lift_snd_assoc, Category.id_comp]

variable {K Z : SSet.{u}}

/-- The contraction of a family of paths towards their ends. -/
noncomputable def pathSpace.contractAlong (ψ : K ⟶ pathSpace Z) : Δ[1] ⊗ K ⟶ pathSpace Z :=
  lift (snd _ _ ≫ ψ) (fst _ _) ≫ pathSpace.contractionEnd Z

/-- The starts of the contracted paths are the paths. -/
theorem pathSpace.contractAlong_ev_zero (ψ : K ⟶ pathSpace Z) :
    pathSpace.contractAlong ψ ≫ pathSpace.ev Z 0 = MonoidalClosed.uncurry ψ := by
  rw [pathSpace.contractAlong, Category.assoc, pathSpace.contractionEnd_ev_zero, ← Category.assoc,
    comp_lift, lift_snd, lift_fst, MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.uncurry_eq]
  congr 1

/-- The contraction keeps the ends. -/
theorem pathSpace.contractAlong_ev_one (ψ : K ⟶ pathSpace Z) :
    pathSpace.contractAlong ψ ≫ pathSpace.ev Z 1 = snd _ _ ≫ ψ ≫ pathSpace.ev Z 1 := by
  rw [pathSpace.contractAlong, Category.assoc, pathSpace.contractionEnd_ev_one, ← Category.assoc,
    lift_fst, Category.assoc]

/-- At time `0` the contraction is the family of paths. -/
theorem pathSpace.incl_zero_contractAlong (ψ : K ⟶ pathSpace Z) :
    pathSpace.incl K 0 ≫ pathSpace.contractAlong ψ = ψ := by
  refine Eq.trans ?_ ((congrArg (ψ ≫ ·) (pathSpace.ι₀_contractionEnd Z)).trans (Category.comp_id _))
  rw [pathSpace.contractAlong, pathSpace.incl, ← Category.assoc, ← Category.assoc]
  congr 1

/-- At time `1` the contraction is constant at the ends. -/
theorem pathSpace.incl_one_contractAlong (ψ : K ⟶ pathSpace Z) :
    pathSpace.incl K 1 ≫ pathSpace.contractAlong ψ =
      (ψ ≫ pathSpace.ev Z 1) ≫ pathSpace.const Z := by
  refine Eq.trans ?_ ((congrArg (ψ ≫ ·) (pathSpace.ι₁_contractionEnd Z)).trans
    (Category.assoc _ _ _).symm)
  rw [pathSpace.contractAlong, pathSpace.incl, ← Category.assoc, ← Category.assoc]
  congr 1

namespace underSlice

variable {X : SimplicialObject SSet.{u}} {x : (X _⦋0⦌) _⦋0⦌}

variable (X x) in
/-- The identity of `x`, as a map from the point to the arrows out of `x`. -/
noncomputable def idHom : (Δ[0] : SSet.{u}) ⟶ (underSlice X x) _⦋0⦌ :=
  hoPullback.lift (f := (decalage.vertex X).app (op ⦋0⦌))
    (g := (constSpaceMap (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌)).app (op ⦋0⦌))
    (a := SSet.const x ≫ X.σ 0) (b := 𝟙 _) (by
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (SSet.const x ≫ ·) (σ_comp_map_const X 0)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))

variable (X x) in
/-- The identity of `x`, as a point of the arrows out of `x`. -/
noncomputable def idPoint : ((underSlice X x) _⦋0⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (idHom X x)

/-- The constant map at the identity of `x`. -/
theorem const_idPoint : (SSet.const (idPoint X x) : (Δ[0] : SSet.{u}) ⟶ _) = idHom X x := by
  rw [idPoint, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

variable (X x) in
/-- The simplices of the simplices of arrows out of `x`. -/
noncomputable abbrev simplex (n : ℕ) : (underSlice X x) _⦋n⦌ ⟶ X _⦋n + 1⦌ :=
  hoPullback.fst ((decalage.vertex X).app (op ⦋n⦌))
    ((constSpaceMap (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌)).app (op ⦋n⦌))

variable (X x) in
/-- The paths to `x` of the simplices of arrows out of `x`. -/
noncomputable abbrev pathTo (n : ℕ) : (underSlice X x) _⦋n⦌ ⟶ pathSpace (X _⦋0⦌) :=
  hoPullback.path ((decalage.vertex X).app (op ⦋n⦌))
    ((constSpaceMap (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌)).app (op ⦋n⦌))

/-- Maps to the arrows out of `x` agree when their simplices and their paths to `x` do. -/
theorem hom_ext {K : SSet.{u}} {n : ℕ} {φ ψ : K ⟶ (underSlice X x) _⦋n⦌}
    (h₁ : φ ≫ simplex X x n = ψ ≫ simplex X x n) (h₂ : φ ≫ pathTo X x n = ψ ≫ pathTo X x n) :
    φ = ψ :=
  hoPullback.hom_ext h₁ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) h₂

/-- The identity of `x` is degenerate. -/
theorem idHom_simplex : idHom X x ≫ simplex X x 0 = SSet.const x ≫ X.σ 0 :=
  hoPullback.lift_fst _

/-- The path of the identity of `x` is constant. -/
theorem idHom_pathTo : idHom X x ≫ pathTo X x 0 = SSet.const x ≫ pathSpace.const _ :=
  (hoPullback.lift_path _).trans ((Category.assoc _ _ _).trans (congrArg (SSet.const x ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (σ_comp_map_const X 0)).trans
      (Category.id_comp _)))))

/-- A map of simplices with a first vertex adjoined. -/
abbrev shiftMap {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) : ⦋n + 1⦌ ⟶ ⦋m + 1⦌ :=
  shiftUp.map θ

/-- Simplicial maps act on the underlying simplices. -/
theorem map_simplex {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    (underSlice X x).map θ.op ≫ simplex X x n = simplex X x m ≫ X.map (shiftMap θ).op :=
  (hoPullbackFunctor.fst (decalage.vertex X) (constSpaceMap (SSet.const x))).naturality θ.op

/-- Simplicial maps keep the paths to `x`. -/
theorem map_pathTo {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    (underSlice X x).map θ.op ≫ pathTo X x n = pathTo X x m :=
  map_comp_path θ.op

/-- The start of an edge of arrows out of `x` is the first short edge of the triangle. -/
theorem map_const_zero_simplex :
    (underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ simplex X x 0 =
      simplex X x 1 ≫ X.δ (2 : Fin 3) := by
  refine (map_simplex _).trans (congrArg (simplex X x 1 ≫ X.map ·) (Quiver.Hom.unop_inj ?_))
  ext k : 3
  fin_cases k <;> rfl

/-- The end of an edge of arrows out of `x` is the long edge of the triangle. -/
theorem map_const_one_simplex :
    (underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ≫ simplex X x 0 =
      simplex X x 1 ≫ X.δ (1 : Fin 3) := by
  refine (map_simplex _).trans (congrArg (simplex X x 1 ≫ X.map ·) (Quiver.Hom.unop_inj ?_))
  ext k : 3
  fin_cases k <;> rfl

/-- The paths to `x` of arrows start at their sources. -/
theorem pathTo_ev_zero :
    pathTo X x 0 ≫ pathSpace.ev _ 0 = simplex X x 0 ≫ X.δ (1 : Fin 2) := by
  refine (hoPullback.condition₀ _ _).symm.trans
    (congrArg (simplex X x 0 ≫ X.map ·) (Quiver.Hom.unop_inj ?_))
  ext k : 3
  fin_cases k
  rfl

/-- The paths to `x` end at `x`. -/
theorem pathTo_ev_one (n : ℕ) :
    pathTo X x n ≫ pathSpace.ev _ 1 =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌) :=
  (hoPullback.condition₁ _ _).symm.trans
    (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Repeating the first vertex keeps the first vertex. -/
theorem map_σ_comp_vertex (n : ℕ) :
    (decalage.vertex X).app (op ⦋n⦌) ≫ 𝟙 _ =
      X.map (SimplexCategory.σ (n := n + 1) 0).op ≫ (decalage.vertex X).app (op ⦋n + 1⦌) := by
  refine (Category.comp_id _).trans (Eq.symm ((X.map_comp _ _).symm.trans
    (congrArg X.map (Quiver.Hom.unop_inj ?_))))
  ext i : 3
  fin_cases i
  rfl

/-- Repeating the first vertex. -/
noncomputable def extraDegeneracy (n : ℕ) :
    (underSlice X x) _⦋n⦌ ⟶ (underSlice X x) _⦋n + 1⦌ :=
  hoPullback.map (X.map (SimplexCategory.σ (n := n + 1) 0).op) (𝟙 _) (𝟙 _)
    (map_σ_comp_vertex n) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The simplex below the repeated vertex. -/
theorem extraDegeneracy_simplex (n : ℕ) :
    extraDegeneracy (X := X) (x := x) n ≫ simplex X x (n + 1) =
      simplex X x n ≫ X.map (SimplexCategory.σ (n := n + 1) 0).op :=
  hoPullback.map_fst _ _ _ (map_σ_comp_vertex n)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Repeating the first vertex keeps the paths to `x`. -/
theorem extraDegeneracy_pathTo (n : ℕ) :
    extraDegeneracy (X := X) (x := x) n ≫ pathTo X x (n + 1) = pathTo X x n :=
  (hoPullback.map_path _ _ _ (map_σ_comp_vertex n)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      ((congrArg (_ ≫ ·) ((ihom (Δ[1] : SSet.{u})).map_id _)).trans (Category.comp_id _))

variable (X x) in
/-- The contraction of the paths to `x`, as points of the arrows out of `x`. -/
noncomputable def contraction : Δ[1] ⊗ (underSlice X x) _⦋0⦌ ⟶ (underSlice X x) _⦋0⦌ :=
  hoPullback.mk (MonoidalClosed.uncurry (pathTo X x 0) ≫ X.σ 0)
    (SSet.stdSimplex.isTerminalObj₀.from _) (pathSpace.contractAlong (pathTo X x 0))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (σ_comp_map_const X 0)).trans
      ((Category.comp_id _).trans (pathSpace.contractAlong_ev_zero _).symm)))
    (by
      refine Eq.trans ?_ (pathSpace.contractAlong_ev_one _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (pathTo_ev_one 0).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The contracted points are degenerate. -/
theorem contraction_simplex :
    contraction X x ≫ simplex X x 0 = MonoidalClosed.uncurry (pathTo X x 0) ≫ X.σ 0 :=
  hoPullback.mk_fst _ _ _ _ _

/-- The paths of the contracted points are contracted. -/
theorem contraction_pathTo :
    contraction X x ≫ pathTo X x 0 = pathSpace.contractAlong (pathTo X x 0) :=
  hoPullback.mk_path _ _ _ _ _

variable (X x) in
/-- The contraction of the paths to `x`, as paths of arrows out of `x`. -/
noncomputable def contract : (underSlice X x) _⦋0⦌ ⟶ pathSpace ((underSlice X x) _⦋0⦌) :=
  MonoidalClosed.curry (contraction X x)

/-- The triangle with the first vertex repeated runs from the contracted point. -/
theorem contract_ev_zero :
    contract X x ≫ pathSpace.ev _ 0 = extraDegeneracy 0 ≫
      (underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
  rw [pathSpace.comp_ev, contract, MonoidalClosed.uncurry_curry]
  refine hom_ext ?_ ?_
  · have e : extraDegeneracy (X := X) (x := x) 0 ≫ simplex X x 1 = simplex X x 0 ≫ X.σ 0 :=
      extraDegeneracy_simplex 0
    rw [Category.assoc, contraction_simplex, Category.assoc, map_const_zero_simplex,
      reassoc_of% e, ← Category.assoc, ← pathSpace.comp_ev, pathTo_ev_zero, Category.assoc]
    exact congrArg (_ ≫ ·) (X.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)).symm
  · rw [Category.assoc, contraction_pathTo, pathSpace.incl_zero_contractAlong, Category.assoc,
      map_pathTo, extraDegeneracy_pathTo]

/-- The contraction ends at the identity. -/
theorem contract_ev_one :
    contract X x ≫ pathSpace.ev _ 1 =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (idPoint X x) := by
  rw [pathSpace.comp_ev, contract, MonoidalClosed.uncurry_curry, const_idPoint]
  refine hom_ext ?_ ?_
  · rw [Category.assoc, contraction_simplex, Category.assoc, idHom_simplex, ← Category.assoc,
      ← pathSpace.comp_ev, pathTo_ev_one, Category.assoc]
  · rw [Category.assoc, contraction_pathTo, pathSpace.incl_one_contractAlong, pathTo_ev_one,
      Category.assoc, Category.assoc, idHom_pathTo]

/-- The target of the repeated vertex is the point. -/
theorem extraDegeneracy_target :
    extraDegeneracy 0 ≫ (underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = 𝟙 _ := by
  refine hom_ext ?_ ?_
  · have e : extraDegeneracy (X := X) (x := x) 0 ≫ simplex X x 1 = simplex X x 0 ≫ X.σ 0 :=
      extraDegeneracy_simplex 0
    rw [Category.assoc, map_const_one_simplex, reassoc_of% e, Category.id_comp]
    exact (congrArg (_ ≫ ·) (X.δ_comp_σ_succ' (by decide))).trans (Category.comp_id _)
  · rw [Category.assoc, map_pathTo, extraDegeneracy_pathTo, Category.id_comp]

/-- Simplicial maps commute with the repeated vertex. -/
theorem extraDegeneracy_map {m n : ℕ} (θ : ⦋n + 1⦌ ⟶ ⦋m + 1⦌) (θ' : ⦋n⦌ ⟶ ⦋m⦌)
    (h : shiftUp.map θ ≫ SimplexCategory.σ (n := m + 1) 0 =
      SimplexCategory.σ (n := n + 1) 0 ≫ shiftUp.map θ') :
    extraDegeneracy m ≫ (underSlice X x).map θ.op =
      (underSlice X x).map θ'.op ≫ extraDegeneracy n := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, map_simplex, extraDegeneracy_simplex,
      reassoc_of% (extraDegeneracy_simplex (X := X) (x := x) m),
      reassoc_of% (map_simplex (X := X) (x := x) θ')]
    refine congrArg (simplex X x m ≫ ·) ?_
    exact (X.map_comp _ _).symm.trans ((congrArg (fun k => X.map k.op) h).trans (X.map_comp _ _))
  · rw [Category.assoc, Category.assoc, map_pathTo, extraDegeneracy_pathTo,
      extraDegeneracy_pathTo, map_pathTo]

/-- The face opposite to the repeated vertex is the simplex. -/
theorem extraDegeneracy_δ_zero :
    extraDegeneracy 1 ≫ (underSlice X x).δ (0 : Fin 3) = 𝟙 _ := by
  refine hom_ext ?_ ?_
  · rw [SimplicialObject.δ, Category.assoc, map_simplex,
      reassoc_of% (extraDegeneracy_simplex (X := X) (x := x) 1), Category.id_comp]
    refine (congrArg (_ ≫ ·) ((X.map_comp _ _).symm.trans ((congrArg X.map
      (Quiver.Hom.unop_inj ?_)).trans (X.map_id _)))).trans (Category.comp_id _)
    ext k : 3
    fin_cases k <;> rfl
  · rw [SimplicialObject.δ, Category.assoc, map_pathTo, extraDegeneracy_pathTo,
      Category.id_comp]

/-- The face without the end of an edge runs to its start. -/
theorem extraDegeneracy_δ_two :
    extraDegeneracy 1 ≫ (underSlice X x).δ (2 : Fin 3) =
      (underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ extraDegeneracy 0 :=
  extraDegeneracy_map _ _ (by ext k : 3; fin_cases k <;> rfl)

/-- The face without the start of an edge runs to its end. -/
theorem extraDegeneracy_δ_one :
    extraDegeneracy 1 ≫ (underSlice X x).δ (1 : Fin 3) =
      (underSlice X x).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ≫ extraDegeneracy 0 :=
  extraDegeneracy_map _ _ (by ext k : 3; fin_cases k <;> rfl)

/-- Repeating the vertex of the identity of `x` is degenerate. -/
theorem idHom_extraDegeneracy :
    idHom X x ≫ extraDegeneracy 0 = idHom X x ≫ (underSlice X x).σ 0 := by
  refine hom_ext ?_ ?_
  · rw [SimplicialObject.σ, Category.assoc, Category.assoc, map_simplex,
      extraDegeneracy_simplex, reassoc_of% (idHom_simplex (X := X) (x := x)),
      reassoc_of% (idHom_simplex (X := X) (x := x))]
    refine congrArg (SSet.const x ≫ ·) ((X.map_comp _ _).symm.trans ((congrArg X.map
      (Quiver.Hom.unop_inj ?_)).trans (X.map_comp _ _)))
    exact Subsingleton.elim _ _
  · rw [SimplicialObject.σ, Category.assoc, Category.assoc, map_pathTo,
      extraDegeneracy_pathTo]

/-- The contraction only depends on the paths to `x`. -/
theorem comp_contract_congr {K : SSet.{u}} {k k' : K ⟶ (underSlice X x) _⦋0⦌}
    (h : k ≫ pathTo X x 0 = k' ≫ pathTo X x 0) : k ≫ contract X x = k' ≫ contract X x := by
  have e : ∀ k : K ⟶ (underSlice X x) _⦋0⦌,
      Δ[1] ◁ k ≫ pathSpace.contractAlong (pathTo X x 0) =
        pathSpace.contractAlong (k ≫ pathTo X x 0) := fun k => by
    rw [pathSpace.contractAlong, pathSpace.contractAlong, ← Category.assoc, comp_lift]
    simp
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, contract,
    MonoidalClosed.uncurry_curry]
  refine hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, contraction_simplex, ← Category.assoc,
      ← MonoidalClosed.uncurry_natural_left, h, MonoidalClosed.uncurry_natural_left,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, contraction_pathTo, e, e, h]

/-- The two ends of an edge contract in the same way. -/
theorem const_contract_eq (t : ((underSlice X x) _⦋1⦌) _⦋0⦌) :
    (SSet.const (edgeSource (underSlice X x) t) : Δ[0] ⟶ _) ≫ contract X x =
      (SSet.const (edgeTarget (underSlice X x) t) : Δ[0] ⟶ _) ≫ contract X x :=
  comp_contract_congr ((const_comp_path t 0).trans (const_comp_path t 1).symm)

variable (X x) in
/-- The points with a path to the identity, as endomorphisms of the identity. -/
noncomputable def toEnd :
    hoPullback (𝟙 ((underSlice X x) _⦋0⦌)) (SSet.const (idPoint X x) : Δ[0] ⟶ _) ⟶
      mapSpace (underSlice X x) (idPoint X x) (idPoint X x) :=
  hoPullback.mk (hoPullback.fst _ _ ≫ extraDegeneracy 0) (SSet.stdSimplex.isTerminalObj₀.from _)
    (pathSpace.pair (hoPullback.fst _ _ ≫ contract X x) (hoPullback.path _ _))
    (by
      rw [pathSpace.pair_ev, Category.assoc, Category.assoc, comp_lift, comp_lift,
        extraDegeneracy_target, ← contract_ev_zero, hoPullback.condition₀])
    (by
      rw [pathSpace.pair_ev, Category.assoc, contract_ev_one, ← hoPullback.condition₁, comp_lift,
        ← Category.assoc]
      refine congrArg₂ lift ?_ ?_ <;>
        exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The contracted point is the start of the repeated vertex. -/
theorem vertex_zero_eq {r : ((underSlice X x) _⦋0⦌) _⦋0⦌} {P : Δ[1] ⟶ (underSlice X x) _⦋0⦌}
    (hP : pathSpace.ofHom P = SSet.const r ≫ contract X x) :
    intervalVertex 0 ≫ P =
      SSet.const (edgeSource (underSlice X x) ((extraDegeneracy 0).app (op ⦋0⦌) r)) := by
  rw [← pathSpace.ofHom_ev, hP, Category.assoc, contract_ev_zero, ← Category.assoc,
    SSet.const_comp, SSet.const_comp]

/-- The contraction of a point ends at the identity. -/
theorem vertex_one_eq {r : ((underSlice X x) _⦋0⦌) _⦋0⦌} {P : Δ[1] ⟶ (underSlice X x) _⦋0⦌}
    (hP : pathSpace.ofHom P = SSet.const r ≫ contract X x) :
    intervalVertex 1 ≫ P = SSet.const (idPoint X x) := by
  rw [← pathSpace.ofHom_ev, hP, Category.assoc, contract_ev_one, ← Category.assoc]
  exact (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
    (Category.id_comp _)

variable (hX : IsSegalSpace X)

include hX in
/-- All the endomorphisms of the identity with a repeated vertex as edge are equal. -/
theorem mk_pathPoint_extraDegeneracy_eq {r r' : ((underSlice X x) _⦋0⦌) _⦋0⦌}
    {P Q P' Q' : Δ[1] ⟶ (underSlice X x) _⦋0⦌} {a a' : ((underSlice X x) _⦋1⦌) _⦋0⦌}
    (ha : (extraDegeneracy 0).app (op ⦋0⦌) r = a)
    (ha' : (extraDegeneracy 0).app (op ⦋0⦌) r' = a')
    (hP : pathSpace.ofHom P = SSet.const r ≫ contract X x)
    (hP' : pathSpace.ofHom P' = SSet.const r' ≫ contract X x)
    (hQ : intervalVertex 0 ≫ Q = SSet.const r) (hQ' : intervalVertex 0 ≫ Q' = SSet.const r')
    (hP₀ : intervalVertex 0 ≫ P = SSet.const (edgeSource (underSlice X x) a))
    (hP₁ : intervalVertex 1 ≫ P = SSet.const (idPoint X x))
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const (edgeTarget (underSlice X x) a))
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const (idPoint X x))
    (hP₀' : intervalVertex 0 ≫ P' = SSet.const (edgeSource (underSlice X x) a'))
    (hP₁' : intervalVertex 1 ≫ P' = SSet.const (idPoint X x))
    (hQ₀' : intervalVertex 0 ≫ Q' = SSet.const (edgeTarget (underSlice X x) a'))
    (hQ₁' : intervalVertex 1 ≫ Q' = SSet.const (idPoint X x)) :
    SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint _ a P Q hP₀ hP₁ hQ₀ hQ₁)) =
      SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint _ a' P' Q' hP₀' hP₁' hQ₀' hQ₁')) := by
  subst ha ha'
  have := subsingleton_π₀_paths hX (idPoint X x)
  have e : ∀ {r : ((underSlice X x) _⦋0⦌) _⦋0⦌} {P Q : Δ[1] ⟶ (underSlice X x) _⦋0⦌}
      (_ : pathSpace.ofHom P = SSet.const r ≫ contract X x)
      (_ : intervalVertex 0 ≫ Q = SSet.const r) (k₀ k₁ k₂)
      (k₃ : intervalVertex 1 ≫ Q = SSet.const (idPoint X x)),
      ∃ φ, φ ≫ toEnd X x = mapSpace.pathPoint (x := idPoint X x) (y := idPoint X x) _
        ((extraDegeneracy 0).app (op ⦋0⦌) r) P Q k₀ k₁ k₂ k₃ := by
    intro r P Q hP hQ k₀ k₁ k₂ k₃
    refine ⟨hoPullback.mk (SSet.const r) (𝟙 _) (pathSpace.ofHom Q)
      (by rw [pathSpace.ofHom_ev, hQ, Category.comp_id])
      (by rw [pathSpace.ofHom_ev, k₃, Category.id_comp]), ?_⟩
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [hoPullback.mk_fst_assoc, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [pathSpace.comp_pair, hoPullback.mk_path, hoPullback.mk_fst_assoc, ← hP,
        pathSpace.pair_ofHom]
  obtain ⟨φ, hφ⟩ := e hP hQ hP₀ hP₁ hQ₀ hQ₁
  obtain ⟨φ', hφ'⟩ := e hP' hQ' hP₀' hP₁' hQ₀' hQ₁'
  rw [← hφ, ← hφ', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk,
    ← SSet.mapπ₀_mk, Subsingleton.elim (SSet.π₀.mk (SSet.yonedaEquiv φ))
      (SSet.π₀.mk (SSet.yonedaEquiv φ'))]

include hX in
/-- The only endomorphism of the identity of `x` in the arrows out of `x` is the identity. -/
theorem eq_id_of_idPoint (hS : IsSegalSpace (underSlice X x))
    (w : (⟨idPoint X x⟩ : HoPoint hS) ⟶ ⟨idPoint X x⟩) : w = 𝟙 _ := by
  let S := underSlice X x
  let i := idPoint X x
  -- the endomorphism with the repeated vertex of the identity as edge
  obtain ⟨P₀, hP₀⟩ := pathSpace.exists_ofHom_eq (SSet.const i ≫ contract X x)
  have hQ₀ : intervalVertex 0 ≫ SSet.const i =
      (SSet.const (edgeTarget S ((extraDegeneracy 0).app (op ⦋0⦌) i)) : Δ[0] ⟶ _) := by
    rw [SSet.comp_const]
    exact congrArg SSet.const
      (congrArg (fun k => k.app (op ⦋0⦌) i) (extraDegeneracy_target (X := X) (x := x))).symm
  let v : (⟨i⟩ : HoPoint hS) ⟶ ⟨i⟩ := SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S
    ((extraDegeneracy 0).app (op ⦋0⦌) i) P₀ (SSet.const i) (vertex_zero_eq hP₀)
      (vertex_one_eq hP₀) hQ₀ (SSet.comp_const _ _)))
  have hv : IsIso v := by
    have hi : (extraDegeneracy 0).app (op ⦋0⦌) i = (S.σ 0).app (op ⦋0⦌) i :=
      eq_of_const_eq (by
        rw [← SSet.const_comp, ← SSet.const_comp, const_idPoint, idHom_extraDegeneracy])
    obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := (isInvertible_iff_pathPoint S hS.1
      ((extraDegeneracy 0).app (op ⦋0⦌) i) P₀ (SSet.const i) (vertex_zero_eq hP₀)
      (vertex_one_eq hP₀) hQ₀ (SSet.comp_const _ _)).1 (hi ▸ isInvertible_σ_zero S i)
    exact (HoPoint.isIso_iff v).2 ⟨⟨⟨i, i, g⟩, _, _, _, _, _, _, hg, rfl, rfl, rfl⟩,
      ⟨⟨i, i, g'⟩, _, _, _, _, _, _, hg', rfl, rfl, rfl⟩⟩
  -- the triangle of the endomorphism with the repeated vertex
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective w
  obtain ⟨t, P, Q, h₀, h₁, h₂, h₃, hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint _ t P Q h₀ h₁ h₂ h₃) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  obtain ⟨R, hR⟩ := pathSpace.exists_ofHom_eq (SSet.const (edgeSource S t) ≫ contract X x)
  let T : (S _⦋2⦌) _⦋0⦌ := (extraDegeneracy 1).app (op ⦋0⦌) t
  have f₂ : (S.δ 2).app (op ⦋0⦌) T = (extraDegeneracy 0).app (op ⦋0⦌) (edgeSource S t) :=
    congrArg (fun k => k.app (op ⦋0⦌) t) (extraDegeneracy_δ_two (X := X) (x := x))
  have f₁ : (S.δ 1).app (op ⦋0⦌) T = (extraDegeneracy 0).app (op ⦋0⦌) (edgeTarget S t) :=
    congrArg (fun k => k.app (op ⦋0⦌) t) (extraDegeneracy_δ_one (X := X) (x := x))
  have f₀ : (S.δ 0).app (op ⦋0⦌) T = t :=
    congrArg (fun k => k.app (op ⦋0⦌) t) (extraDegeneracy_δ_zero (X := X) (x := x))
  have v₀ : intervalVertex 0 ≫ R = SSet.const (triangleVertex S T 0) := by
    refine (vertex_zero_eq hR).trans (congrArg SSet.const ?_)
    exact (congrArg (edgeSource S) f₂.symm).trans (edgeSource_δ S T 2)
  have v₁ : intervalVertex 0 ≫ P = SSet.const (triangleVertex S T 1) := by
    refine h₀.trans (congrArg SSet.const ?_)
    exact (congrArg (edgeSource S) f₀.symm).trans (edgeSource_δ S T 0)
  have v₂ : intervalVertex 0 ≫ Q = SSet.const (triangleVertex S T 2) := by
    refine h₂.trans (congrArg SSet.const ?_)
    exact (congrArg (edgeTarget S) f₀.symm).trans (edgeTarget_δ S T 0)
  have key : v ≫ SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint _ t P Q h₀ h₁ h₂ h₃)) = v := by
    refine HoPoint.composite_eq hS ⟨SSet.yonedaEquiv (compSpace.pathPoint S T R P Q v₀
      (vertex_one_eq hR) v₁ h₁ v₂ h₃), ?_, ?_, ?_⟩
    · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg
        SSet.yonedaEquiv (compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _)))).trans ?_
      exact mk_pathPoint_extraDegeneracy_eq hX f₂.symm rfl hR hP₀ h₀ (SSet.comp_const _ _)
        _ _ _ _ _ _ _ _
    · exact (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg
        SSet.yonedaEquiv ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
          (mapSpace.pathPoint_congr S f₀ P Q _ _ _ _ _ _)))))
    · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg
        SSet.yonedaEquiv (compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _)))).trans ?_
      exact mk_pathPoint_extraDegeneracy_eq hX f₁.symm rfl (hR.trans (const_contract_eq t)) hP₀
        h₂ (SSet.comp_const _ _) _ _ _ _ _ _ _ _
  exact (cancel_epi v).1 (key.trans (Category.comp_id v).symm)

include hX in
/-- Between two points in the component of the identity there is only one arrow. -/
theorem subsingleton_hom_of_π₀_eq (hS : IsSegalSpace (underSlice X x)) {r r' : HoPoint hS}
    (hr : SSet.π₀.mk r.point = SSet.π₀.mk (idPoint X x))
    (hr' : SSet.π₀.mk r'.point = SSet.π₀.mk (idPoint X x)) : Subsingleton (r ⟶ r') := by
  obtain ⟨e⟩ := HoPoint.nonempty_iso_of_π₀_eq (p := r) (q := ⟨idPoint X x⟩) hr
  obtain ⟨e'⟩ := HoPoint.nonempty_iso_of_π₀_eq (p := r') (q := ⟨idPoint X x⟩) hr'
  exact ⟨fun f g => (cancel_epi e.inv).1 ((cancel_mono e'.hom).1
    ((eq_id_of_idPoint hX hS _).trans (eq_id_of_idPoint hX hS _).symm))⟩

end underSlice

end HigherCat
