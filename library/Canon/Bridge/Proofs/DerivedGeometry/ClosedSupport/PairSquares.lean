import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleSquare
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic

/-!
# Squares of semifree pairs with coCartesian edges

The map to a base change followed by an equality of modules gives a coCartesian edge of single
modules, composites of such maps are of the same kind, and base change is natural in the module.
So a commutative square of them gives a square of single modules all whose edges are coCartesian.

## Main results

* `DerivedGeometry.SemifreePair.toBaseChange_comp`,
  `DerivedGeometry.SemifreePair.ofHom_toBaseChange`;
* `DerivedGeometry.SemifreePair.isCoCartesianEdge_squareSingle`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CoherentNerve

noncomputable section

namespace DerivedGeometry.SemifreePair

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- An equality of modules, as a map of pairs. -/
abbrev castHom {M N : SemifreeModule R.1.obj} (h : M = N) :
    (⟨R, M⟩ : SemifreePair k) ⟶ ⟨R, N⟩ :=
  eqToHom (congrArg (SemifreePair.mk R) h)

/-- Equalities of modules compose. -/
theorem castHom_trans {M N P : SemifreeModule R.1.obj} (h : M = N) (h' : N = P) :
    castHom h ≫ castHom h' = castHom (h.trans h') :=
  eqToHom_trans _ _

/-- An equality of modules keeps the algebra. -/
theorem algHom_castHom {M N : SemifreeModule R.1.obj} (h : M = N) :
    DGModuleOver.Hom.algHom (castHom h) = 𝟙 R.1.obj := by
  subst h
  rfl

/-- An equality of modules keeps the generators. -/
theorem apply_castHom_gen {M N : SemifreeModule R.1.obj} (h : M = N) (i : M.basis)
    (j : N.basis) (hj : HEq i j) :
    DGModuleOver.Hom.apply (castHom h) (M.gen i).val = (N.gen j).val := by
  subst h
  rw [eq_of_heq hj]
  rfl

/-- Composition of maps of pairs on the algebras. -/
theorem algHom_comp {X Y Z : SemifreePair k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    DGModuleOver.Hom.algHom (f ≫ g) =
      DGModuleOver.Hom.algHom f ≫ DGModuleOver.Hom.algHom g :=
  rfl

/-- Composition of maps of pairs on the elements. -/
theorem apply_comp {X Y Z : SemifreePair k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.module.toDGModule.carrier) :
    DGModuleOver.Hom.apply (f ≫ g) x = DGModuleOver.Hom.apply g (DGModuleOver.Hom.apply f x) :=
  rfl

/-- Base changes compose. -/
theorem baseChange_comp (φ : R.1 ⟶ S.1) (ψ : S.1 ⟶ T.1) (M : SemifreeModule R.1.obj) :
    M.baseChange (φ ≫ ψ).hom = (M.baseChange φ.hom).baseChange ψ.hom :=
  (SemifreeModule.baseChange_baseChange M φ.hom ψ.hom).symm

/-- The maps to base changes compose. -/
theorem toBaseChange_comp (φ : R.1 ⟶ S.1) (ψ : S.1 ⟶ T.1) (M : SemifreeModule R.1.obj) :
    toBaseChange φ M ≫ toBaseChange ψ (M.baseChange φ.hom) =
      toBaseChange (φ ≫ ψ) M ≫ castHom (baseChange_comp φ ψ M) := by
  refine DGModuleOver.hom_ext_gen ?_ fun i => ?_
  · refine (algHom_comp _ _).trans (Eq.trans ?_ (algHom_comp _ _).symm)
    rw [algHom_castHom]
    exact (Category.comp_id _).symm
  · refine (apply_comp _ _ _).trans (Eq.trans ?_ (apply_comp _ _ _).symm)
    refine (congrArg ((M.baseChange φ.hom).toBaseChange ψ.hom)
      (M.toBaseChange_gen φ.hom i)).trans ?_
    refine ((M.baseChange φ.hom).toBaseChange_gen ψ.hom i).trans ?_
    exact Eq.trans (apply_castHom_gen (baseChange_comp φ ψ M) i i HEq.rfl).symm
      (congrArg _ (M.toBaseChange_gen (φ ≫ ψ).hom i).symm)

/-- Base change is natural in the module. -/
theorem ofHom_toBaseChange (φ : R.1 ⟶ S.1) {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) :
    ofHom g ≫ toBaseChange φ N =
      toBaseChange φ M ≫ ofHom (SemifreeModule.baseChangeHom φ.hom g) := by
  refine DGModuleOver.hom_ext_gen ((Category.id_comp _).trans (Category.comp_id _).symm)
    fun i => ?_
  show N.toBaseChange φ.hom (g.toLinearMap (M.gen i).val) =
    (SemifreeModule.baseChangeHom φ.hom g).toLinearMap (M.toBaseChange φ.hom (M.gen i).val)
  exact (SemifreeModule.baseChangeHom_gen φ.hom g i).symm.trans
    (congrArg (SemifreeModule.baseChangeHom φ.hom g).toLinearMap (M.toBaseChange_gen φ.hom i).symm)

/-- The edge of a map to a base change is the base change edge. -/
theorem edgeOne_toBaseChange_val (φ : R.1 ⟶ S.1) {M : SemifreeModule R.1.obj}
    {N : SemifreeModule S.1.obj} (h : M.baseChange φ.hom = N) :
    (edgeOne (toBaseChange φ M ≫ castHom h)).1 = baseChangeEdge φ 1 fun _ => M := by
  subst h
  rw [castHom, eqToHom_refl, Category.comp_id]
  exact edge_toBaseChange φ M

/-- The edge of a map to a base change is coCartesian. -/
theorem isCoCartesianEdge_edgeOne_toBaseChange [Algebra ℚ k] (φ : R.1 ⟶ S.1)
    {M : SemifreeModule R.1.obj} {N : SemifreeModule S.1.obj} (h : M.baseChange φ.hom = N) :
    IsCoCartesianEdge (moduleOneProj k) (edgeOne (toBaseChange φ M ≫ castHom h)) := by
  refine IsCoCartesianEdge.of_isPullback (isPullback_moduleOneProj (k := k)) ?_
  show IsCoCartesianEdge (moduleFamilyProj k) (edgeOne (toBaseChange φ M ≫ castHom h)).1
  rw [edgeOne_toBaseChange_val φ h]
  exact isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => M

/-- The edges of the square. -/
theorem exists_unitSquareEdge_eq (e : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
    ∃ (a b c d : Fin 2) (h₁ : a ≤ c) (h₂ : b ≤ d), e = (unitSquareEdge a b c d h₁ h₂).edge := by
  refine ⟨stdSimplex.asOrderHom e.1 0, stdSimplex.asOrderHom e.2 0, stdSimplex.asOrderHom e.1 1,
    stdSimplex.asOrderHom e.2 1, (stdSimplex.asOrderHom e.1).monotone (Fin.zero_le _),
    (stdSimplex.asOrderHom e.2).monotone (Fin.zero_le _), ?_⟩
  exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- **A square whose sides and diagonal give coCartesian edges has all edges coCartesian.** -/
theorem isCoCartesianEdge_squareSingle [Algebra ℚ k] (P : Fin 2 × Fin 2 ⥤ SemifreePair k)
    (h : ∀ (x y : Fin 2 × Fin 2) (hxy : x ≤ y), x ≠ y →
      IsCoCartesianEdge (moduleOneProj k) (edgeOne (P.map (homOfLE hxy))))
    (e : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleOneProj k) ((squareSingle P).app _ e) := by
  obtain ⟨a, b, c, d, h₁, h₂, rfl⟩ := exists_unitSquareEdge_eq e
  rw [squareSingle_edge]
  by_cases hne : (a, b) = (c, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hne
    rw [show P.map (homOfLE (show (a, b) ≤ (a, b) from ⟨h₁, h₂⟩)) = 𝟙 (P.obj (a, b)) from
      P.map_id (a, b)]
    have := quasicategory_dgAlgebra k
    have hq : InnerFibration (moduleOneProj k) := (IsCoCartesianFibration.of_isPullback
      (isPullback_moduleOneProj (k := k)) (isCoCartesianFibration_moduleFamilyProj k)).1
    refine cast (congrArg (IsCoCartesianEdge (moduleOneProj k)) ?_) (isCoCartesianEdge_σ
      (p := moduleOneProj k) hq ((toSingle k).app _ (nerveEquiv.symm (P.obj (a, b)))))
    exact (SSet.σ_naturality_apply (toSingle k) (0 : Fin 1) _).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm _))
  · exact h _ _ _ hne

end DerivedGeometry.SemifreePair
