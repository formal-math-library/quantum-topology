import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.BaseChangeSections
import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.CellConservative
import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.KoszulPushout
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.StableSections.SectionCylinders

/-!
# Squares of Koszul algebras are stable for modules

Over the pushout square of `R → R[e]` and `R → R'`, an arrow of sections over the top that gives a
universal arrow to restriction to the end on the left gives one on the right: every module over
`R[e]` has, by self-duality of the cells, a model given by strict base changes.  On the left, the
sections of such a model are torsion at the cycles.

## Main results

* `DerivedGeometry.isStableSquare_koszulSquare`;
* `DerivedGeometry.exists_isUniversalArrow_torsion_koszul`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair CoherentNerve CommDGAlgCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

open SemifreePair (castHom edgeOne squareSingle)

variable {k : Type u} [CommRing k]

/-- A square of pairs, along an arm. -/
theorem comp_squareSingle_eq (P : Fin 2 × Fin 2 ⥤ SemifreePair k)
    (φ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) {a b c d : Fin 2} (h₁ : a ≤ c) (h₂ : b ≤ d)
    (hφ : SSet.yonedaEquiv φ = (unitSquareEdge a b c d h₁ h₂).edge) :
    φ ≫ squareSingle P =
      SSet.yonedaEquiv.symm (edgeOne (P.map (homOfLE (show (a, b) ≤ (c, d) from ⟨h₁, h₂⟩)))) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, hφ, Equiv.apply_symm_apply, SemifreePair.squareSingle_edge]

/-- The arms of the unit square. -/
theorem yonedaEquiv_arms (j : Fin 2) :
    SSet.yonedaEquiv (endIncl j (Δ[1] : SSet.{u + 1})) =
        (unitSquareEdge.{u + 1} j 0 j 1 le_rfl (Fin.zero_le _)).edge ∧
      SSet.yonedaEquiv (![(ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ _ ⊗ Δ[1]), ι₁] j) =
        (unitSquareEdge.{u + 1} 0 j 1 j (Fin.zero_le _) le_rfl).edge := by
  constructor <;> refine Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
    (SSet.stdSimplex.ext _ _ fun l => ?_) <;> fin_cases j <;> fin_cases l <;> rfl

section Congr

variable {C : Type*} [Category C] {a b c d : C}

/-- Squares with equal sides are equal. -/
theorem squareOf_congr {i i' : a ⟶ b} {f f' : a ⟶ c} {p p' : b ⟶ d} {q q' : c ⟶ d}
    (w : i ≫ p = f ≫ q) (w' : i' ≫ p' = f' ≫ q') (hi : i = i') (hf : f = f') (hp : p = p')
    (hq : q = q') : squareOf w = squareOf w' := by
  subst hi hf hp hq
  rfl

/-- The diagonal of a square. -/
theorem squareOf_diagonal {i : a ⟶ b} {f : a ⟶ c} {p : b ⟶ d} {q : c ⟶ d} (w : i ≫ p = f ≫ q)
    (h : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 1)) : (squareOf w).map (homOfLE h) = i ≫ p := by
  have h₁ : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) := by decide
  have h₂ : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (squareOf_first w h₁) (squareOf_third w h₂))
  exact (squareOf w).map_comp (homOfLE h₁) (homOfLE h₂)

/-- A square constant in the second direction is an edge. -/
theorem strictSquare_squareOf_id {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {x y : C} (g : x ⟶ y) (w : g ≫ 𝟙 y = 𝟙 x ≫ g) :
    strictSquare (squareOf w) = fst _ _ ≫ edgeMap g := by
  let π : Fin 2 × Fin 2 ⥤ Fin 2 :=
    { obj := fun p => p.1, map := fun e => homOfLE (leOfHom e).1 }
  have hS : squareOf w = π ⋙ ComposableArrows.mk₁ g := by
    refine CategoryTheory.Functor.ext (fun ⟨x₁, x₂⟩ => by fin_cases x₁ <;> fin_cases x₂ <;> rfl)
      fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h => ?_
    have h' := leOfHom h
    have hc : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
    obtain rfl | rfl := hc x₁ <;> obtain rfl | rfl := hc x₂ <;> obtain rfl | rfl := hc y₁ <;>
      obtain rfl | rfl := hc y₂ <;>
      first
        | exact absurd h'.1 (by decide)
        | exact absurd h'.2 (by decide)
        | (refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
           first
             | exact Category.id_comp _
             | exact Category.comp_id _)
  rw [hS]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact NatTrans.naturality_apply (ofNerve C) (SSet.stdSimplex.objEquiv z.1).op
    (ComposableArrows.mk₁ g)

end Congr

namespace SemifreePair

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The algebra map of a map to a base change. -/
theorem algMap_toBaseChange_castHom (φ : R.1 ⟶ S.1) {M : SemifreeModule R.1.obj}
    {N : SemifreeModule S.1.obj} (h : M.baseChange φ.hom = N) :
    algMap (toBaseChange φ M ≫ castHom h) = φ := by
  subst h
  rw [castHom, eqToHom_refl, Category.comp_id]
  rfl

/-- Maps to base changes along equal maps of algebras agree. -/
theorem toBaseChange_castHom_eq {φ φ' : R.1 ⟶ S.1} (e : φ = φ') {M : SemifreeModule R.1.obj}
    {N : SemifreeModule S.1.obj} (h : M.baseChange φ.hom = N) (h' : M.baseChange φ'.hom = N) :
    toBaseChange φ M ≫ castHom h = toBaseChange φ' M ≫ castHom h' := by
  subst e
  rfl

/-- The maps to base changes along the two ways around a square agree. -/
theorem toBaseChange_square {T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {U : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ₁ : R.1 ⟶ S.1) (ψ₁ : S.1 ⟶ U.1)
    (φ₂ : R.1 ⟶ T.1) (ψ₂ : T.1 ⟶ U.1) (e : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂) (M : SemifreeModule R.1.obj)
    (hN : (M.baseChange φ₂.hom).baseChange ψ₂.hom = (M.baseChange φ₁.hom).baseChange ψ₁.hom) :
    toBaseChange φ₁ M ≫ toBaseChange ψ₁ (M.baseChange φ₁.hom) =
      toBaseChange φ₂ M ≫ (toBaseChange ψ₂ (M.baseChange φ₂.hom) ≫ castHom hN) := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (toBaseChange_comp φ₁ ψ₁ M).trans (Eq.trans ?_
    (congrArg (fun t => t ≫ castHom hN) (toBaseChange_comp φ₂ ψ₂ M)).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (toBaseChange_castHom_eq (R := R) (S := U) (φ := φ₁ ≫ ψ₁) (φ' := φ₂ ≫ ψ₂) e
    (baseChange_comp φ₁ ψ₁ M) ((baseChange_comp φ₂ ψ₂ M).trans hN)).trans ?_
  exact congrArg (toBaseChange (φ₂ ≫ ψ₂) M ≫ ·) (castHom_trans (baseChange_comp φ₂ ψ₂ M) hN).symm

end SemifreePair

section Square

variable [Algebra ℚ k] {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- The edge of a map of modules over one algebra, in the fibre of the family. -/
theorem moduleFibreEdge_moduleHom_val {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) :
    (moduleFibreEdge (moduleHom (M := moduleObj (R := R) M) (N := moduleObj N) g)).1 =
      SemifreePair.edge (SemifreePair.ofHom g) := by
  rw [SemifreePair.edge_ofHom, ← toModuleCategory_edge]
  rfl

variable {A A' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (i : R.1 ⟶ A.1) (χ : A.1 ⟶ A'.1)
  (ψ : R.1 ⟶ R'.1) (i' : R'.1 ⟶ A'.1) (e : i ≫ χ = ψ ≫ i') (D : SemifreeModule R.1.obj)

include e in
omit [Algebra ℚ k] in
/-- The strict base changes of a module over a commutative square of algebras. -/
theorem baseChange_baseChange_comm :
    (D.baseChange ψ.hom).baseChange i'.hom = (D.baseChange i.hom).baseChange χ.hom := by
  rw [SemifreeModule.baseChange_baseChange, SemifreeModule.baseChange_baseChange]
  exact congrArg (fun F : R.1 ⟶ A'.1 => D.baseChange F.hom) e.symm

/-- The square of strict base changes of a module. -/
abbrev baseChangePairSquare : Fin 2 × Fin 2 ⥤ SemifreePair k :=
  squareOf (SemifreePair.toBaseChange_square i χ ψ i' e D
    (baseChange_baseChange_comm i χ ψ i' e D))

/-- The strict square of a commutative square of maps of algebras. -/
abbrev algebraSquare (e : i ≫ χ = ψ ≫ i') : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOf ((homOfMap_comp (X := R) (Y := A) (Z := A') i χ).symm.trans
    ((congrArg (homOfMap (X := R) (Y := A')) e).trans
      (homOfMap_comp (X := R) (Y := R') (Z := A') ψ i')))

omit [Algebra ℚ k] in
/-- The sides of the strict square. -/
theorem strictSquare_algebraSquare_sides :
    ι₀ ≫ strictSquare (algebraSquare i χ ψ i' e) =
        SSet.yonedaEquiv.symm (algebraEdge i).edge ∧
      endIncl 1 (Δ[1] : SSet.{u + 1}) ≫ strictSquare (algebraSquare i χ ψ i' e) =
        SSet.yonedaEquiv.symm (algebraEdge χ).edge ∧
      ι₁ ≫ strictSquare (algebraSquare i χ ψ i' e) =
        SSet.yonedaEquiv.symm (algebraEdge i').edge := by
  have harm : ∀ (φ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) {a b c d : Fin 2} (h₁ : a ≤ c)
      (h₂ : b ≤ d), SSet.yonedaEquiv φ = (unitSquareEdge a b c d h₁ h₂).edge →
      φ ≫ strictSquare (algebraSquare i χ ψ i' e) =
        SSet.yonedaEquiv.symm ((ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((algebraSquare i χ ψ i' e).map
            (homOfLE (show (a, b) ≤ (c, d) from ⟨h₁, h₂⟩))))) := fun φ a b c d h₁ h₂ hφ => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, hφ]
    exact (strictSquare_edge _ _ _ _ _ _ _).trans (Equiv.apply_symm_apply _ _).symm
  exact ⟨(harm ι₀ _ _ (yonedaEquiv_arms 0).2).trans (congrArg (fun g => SSet.yonedaEquiv.symm
      ((ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g))) (squareOf_first _ _)),
    (harm (endIncl 1 _) _ _ (yonedaEquiv_arms 1).1).trans (congrArg (fun g =>
      SSet.yonedaEquiv.symm ((ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g)))
        (squareOf_third _ _)),
    (harm ι₁ _ _ (yonedaEquiv_arms 1).2).trans (congrArg (fun g => SSet.yonedaEquiv.symm
      ((ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g))) (squareOf_fourth _ _))⟩

omit [Algebra ℚ k] in
/-- It lies over the square of algebras. -/
theorem squareSingle_baseChangePairSquare_comp :
    squareSingle (baseChangePairSquare i χ ψ i' e D) ≫ moduleOneProj k =
      strictSquare (algebraSquare i χ ψ i' e) := by
  rw [SemifreePair.squareSingle_comp_proj, squareOf_comp]
  refine congrArg strictSquare (squareOf_congr _ _ ?_ ?_ ?_ ?_)
  · exact SemifreePair.algebraFunctor_map _
  · exact SemifreePair.algebraFunctor_map _
  · exact SemifreePair.algebraFunctor_map _
  · exact (SemifreePair.algebraFunctor_map _).trans
      (congrArg homOfMap (SemifreePair.algMap_toBaseChange_castHom _ _))

/-- Its edges are coCartesian. -/
theorem isCoCartesianEdge_baseChangePairSquare
    (z : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleOneProj k)
      ((squareSingle (baseChangePairSquare i χ ψ i' e D)).app _ z) := by
  refine SemifreePair.isCoCartesianEdge_squareSingle _ (fun x y hxy hne => ?_) z
  have key : ∀ {A B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : A.1 ⟶ B.1)
      (M : SemifreeModule A.1.obj),
      IsCoCartesianEdge (moduleOneProj k) (edgeOne (SemifreePair.toBaseChange φ M)) := fun φ M => by
    have e := SemifreePair.isCoCartesianEdge_edgeOne_toBaseChange φ (M := M) rfl
    rwa [castHom, eqToHom_refl, Category.comp_id] at e
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  have hc : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  obtain rfl | rfl := hc x₁ <;> obtain rfl | rfl := hc x₂ <;> obtain rfl | rfl := hc y₁ <;>
    obtain rfl | rfl := hc y₂ <;>
    first
      | exact absurd rfl hne
      | exact absurd hxy.1 (by decide)
      | exact absurd hxy.2 (by decide)
      | skip
  · rw [baseChangePairSquare, squareOf_second]
    exact key _ _
  · rw [baseChangePairSquare, squareOf_first]
    exact key _ _
  · rw [baseChangePairSquare, squareOf_diagonal, SemifreePair.toBaseChange_comp]
    exact SemifreePair.isCoCartesianEdge_edgeOne_toBaseChange _ _
  · rw [baseChangePairSquare, squareOf_fourth]
    exact SemifreePair.isCoCartesianEdge_edgeOne_toBaseChange _ _
  · rw [baseChangePairSquare, squareOf_third]
    exact key _ _

end Square

section Models

variable [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {r : ℕ}

omit [Algebra ℚ k] in
/-- The values of a section over a point are those of a module. -/
theorem exists_module_of_section {v : (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hv : v.app _ (stdSimplex.obj₀Equiv.symm 0) = algebraVertex R)
    (m : (sectionsOver (moduleOneProj k) v) _⦋0⦌) :
    ∃ M : SemifreeModule R.1.obj,
      ((sectionsOverValue (moduleOneProj k) v (stdSimplex.obj₀Equiv.symm 0)).app _ m).1.1 =
        (moduleFibreVertex R M).1 := by
  have key : ∀ {s : (DGAlgebra k) _⦋0⦌}, s = algebraVertex R →
      ∀ z : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌,
        ∃ M, z.1.1 = (moduleFibreVertex R M).1 := by
    rintro s rfl z
    obtain ⟨M, hM⟩ := exists_eq_moduleFibreVertex ((moduleOneFibreIso R).inv.app _ z)
    exact ⟨M, congrArg Subtype.val hM⟩
  exact key hv _

/-- An edge of single modules gives sections over its algebras when it is coCartesian. -/
theorem exists_section_of_edgeOne {γ : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k}
    {e : (singleModules k : SSet.{u + 1}) _⦋1⦌}
    (he : SSet.yonedaEquiv.symm e ≫ moduleOneProj k = γ)
    (hc : IsCoCartesianEdge (moduleOneProj k) e) :
    ∃ a : (sectionsOver (moduleOneProj k) γ) _⦋0⦌,
      InfinityCat.sectionsAt.value (moduleOneProj k) _ _ a = SSet.yonedaEquiv.symm e := by
  have := quasicategory_dgAlgebra k
  have hq : InnerFibration (moduleOneProj k) := (IsCoCartesianFibration.of_isPullback
    (isPullback_moduleOneProj (k := k)) (isCoCartesianFibration_moduleFamilyProj k)).1
  refine exists_section_of_value _ he fun z => ?_
  obtain ⟨j, rfl⟩ := stdSimplex.objMk₁_surjective z
  have hd : ∀ w : (Δ[1] : SSet.{u + 1}) _⦋0⦌, IsCoCartesianEdge (moduleOneProj k)
      ((SSet.yonedaEquiv.symm e).app _ ((Δ[1] : SSet.{u + 1}).σ 0 w)) := fun w => by
    rw [SSet.σ_naturality_apply]
    exact isCoCartesianEdge_σ (p := moduleOneProj k) hq _
  fin_cases j
  · exact cast (congrArg (fun w => IsCoCartesianEdge (moduleOneProj k)
      ((SSet.yonedaEquiv.symm e).app _ w)) (SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l <;> rfl)) (hd (stdSimplex.obj₀Equiv.symm 1))
  · refine cast (congrArg (IsCoCartesianEdge (moduleOneProj k)) ?_) hc
    refine (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm.trans ?_
    exact congrArg ((SSet.yonedaEquiv.symm e).app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  · exact cast (congrArg (fun w => IsCoCartesianEdge (moduleOneProj k)
      ((SSet.yonedaEquiv.symm e).app _ w)) (SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l <;> rfl)) (hd (stdSimplex.obj₀Equiv.symm 0))

omit [Algebra ℚ k] in
/-- The edge of a map of pairs starts at its source. -/
theorem toFamily_δ_one_edge {X Y : SemifreePair k} (φ : X ⟶ Y) :
    (moduleFamily k).δ 1 (SemifreePair.edge φ) =
      (SemifreePair.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm X) :=
  (SSet.δ_naturality_apply (SemifreePair.toFamily k) 1 (ComposableArrows.mk₁ φ)).symm.trans
    (congrArg ((SemifreePair.toFamily k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

omit [Algebra ℚ k] in
/-- The edge of a map of pairs ends at its target. -/
theorem toFamily_δ_zero_edge {X Y : SemifreePair k} (φ : X ⟶ Y) :
    (moduleFamily k).δ 0 (SemifreePair.edge φ) =
      (SemifreePair.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm Y) :=
  (SSet.δ_naturality_apply (SemifreePair.toFamily k) 0 (ComposableArrows.mk₁ φ)).symm.trans
    (congrArg ((SemifreePair.toFamily k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

omit [Algebra ℚ k] in
/-- A section over a point is determined by its vertex. -/
theorem section_eq_of_vertex_eq {v : (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k}
    {m m' : (sectionsOver (moduleOneProj k) v) _⦋0⦌}
    (h : ((sectionsOverValue (moduleOneProj k) v (stdSimplex.obj₀Equiv.symm 0)).app _ m).1 =
      ((sectionsOverValue (moduleOneProj k) v (stdSimplex.obj₀Equiv.symm 0)).app _ m').1) :
    m = m' := by
  rw [sectionsOverValue_app_val, sectionsOverValue_app_val] at h
  refine eq_of_value_eq (SSet.yonedaEquiv.injective ?_)
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg ((InfinityCat.sectionsAt.value _ _ _ m).app _)
      (SSet.stdSimplex.ext _ _ fun l => Subsingleton.elim (α := Fin 1) _ _)
  · exact congrArg ((InfinityCat.sectionsAt.value _ _ _ m').app _)
      (SSet.stdSimplex.ext _ _ fun l => Subsingleton.elim (α := Fin 1) _ _)

variable (f : Fin r → zeroCycles R.1) {R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (ψ : R.1 ⟶ R'.1) {f' : Fin r → zeroCycles R'.1}

/-- **The square of Koszul algebras is stable for modules**: universality on the left gives it on
the right. -/
theorem isStableSquare_koszulSquare (h : ∀ a, zeroCyclesMap ψ (f a) = f' a) :
    IsStableSquare (moduleOneProj k) (strictSquare (koszulSquare (R := R) (R' := R') ψ h)) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    IsCoCartesianFibration.of_isPullback (isPullback_moduleOneProj (k := k)) hM
  let A : {R : CommDGAlgCat.{u} k // IsSemifree R} := koszulSemifree f
  let A' : {R : CommDGAlgCat.{u} k // IsSemifree R} := koszulSemifree f'
  let i : R.1 ⟶ A.1 := koszulIncl f
  let i' : R'.1 ⟶ A'.1 := koszulIncl f'
  let χ : A.1 ⟶ A'.1 := koszulMap ψ h
  have hcomm : i ≫ χ = ψ ≫ i' := koszulIncl_koszulMap ψ h
  let w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ DGAlgebra k :=
    strictSquare (algebraSquare i χ ψ i' hcomm)
  have hsides := strictSquare_algebraSquare_sides i χ ψ i' hcomm
  have hw₀ : ι₀ ≫ w = SSet.yonedaEquiv.symm (algebraEdge i).edge := hsides.1
  have hwχ : endIncl 1 (Δ[1] : SSet.{u + 1}) ≫ w = SSet.yonedaEquiv.symm (algebraEdge χ).edge :=
    hsides.2.1
  have hw₁ : ι₁ ≫ w = SSet.yonedaEquiv.symm (algebraEdge i').edge := hsides.2.2
  change IsStableSquare (moduleOneProj k) w
  have : Mono ((ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ _ ⊗ Δ[1]) ≫ fst _ _) := by
    rw [ι₀_fst]
    infer_instance
  have := mono_of_mono (ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ _ ⊗ Δ[1]) (fst _ _)
  have := mono_of_point (edgeStart : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
  intro a' b' ε' hε'
  refine isStableSquare_of_models (u := w) hq (descends_of_leftAnodyne hq (leftAnodyne_ι₀ _) w)
    (descends_of_leftAnodyne hq leftAnodyne_edgeStart _) (fun m => ?_) ε' hε'
  have hptA : (edgeEnd ≫ ι₀ ≫ w).app _ (stdSimplex.obj₀Equiv.symm 0) = algebraVertex A := by
    rw [hw₀, const_comp, SSet.const_app_vertex]
    exact (yonedaEquiv_symm_app_one _).trans (algebraEdge i).tgt_eq
  obtain ⟨x, hx⟩ := exists_module_of_section hptA m
  obtain ⟨D, g, e₀, -, he₀, hu₀, hbc⟩ := exists_isUniversalArrow_koszul f x
  obtain ⟨e₁, he₁, hu₁⟩ := hbc R' ψ f' h
  -- the section on the square
  let P := baseChangePairSquare i χ ψ i' hcomm D
  obtain ⟨a, ha⟩ := exists_section_of_value (q := moduleOneProj k) (squareSingle P)
    (squareSingle_baseChangePairSquare_comp i χ ψ i' hcomm D)
    (isCoCartesianEdge_baseChangePairSquare i χ ψ i' hcomm D)
  -- the cylinder over the top
  let g' := SemifreeModule.baseChangeHom χ.hom g
  let P₂ : Fin 2 × Fin 2 ⥤ SemifreePair k :=
    squareOf (SemifreePair.ofHom_toBaseChange (S := A') χ g).symm
  let l := squareSingle P₂
  have hl₀ : ι₀ ≫ l =
      SSet.yonedaEquiv.symm (edgeOne (SemifreePair.toBaseChange (S := A') χ x)) := by
    rw [comp_squareSingle_eq P₂ ι₀ _ _ (yonedaEquiv_arms 0).2, squareOf_first]
    rfl
  have hl₁ : ι₁ ≫ l = SSet.yonedaEquiv.symm
      (edgeOne (SemifreePair.toBaseChange (S := A') χ (D.baseChange i.hom))) := by
    rw [comp_squareSingle_eq P₂ ι₁ _ _ (yonedaEquiv_arms 1).2, squareOf_fourth]
    rfl
  have hP₁ : endIncl 1 (Δ[1] : SSet.{u + 1}) ≫ squareSingle P = SSet.yonedaEquiv.symm
      (edgeOne (SemifreePair.toBaseChange (S := A') χ (D.baseChange i.hom))) := by
    rw [comp_squareSingle_eq P (endIncl 1 _) _ _ (yonedaEquiv_arms 1).1, squareOf_third]
    rfl
  have hlq : l ≫ moduleOneProj k = fst _ _ ≫ endIncl 1 _ ≫ w := by
    rw [SemifreePair.squareSingle_comp_proj, squareOf_comp, hwχ]
    have halg : ∀ {M N : SemifreeModule A.1.obj} (g : M.toDGModule ⟶ N.toDGModule),
        (SemifreePair.algebraFunctor k).map (SemifreePair.ofHom g) =
          CategoryStruct.id (obj := (semifreeAlgebras k).Obj) A := fun g =>
      (SemifreePair.algebraFunctor_map _).trans homOfMap_id
    have halg' : ∀ {M N : SemifreeModule A'.1.obj} (g : M.toDGModule ⟶ N.toDGModule),
        (SemifreePair.algebraFunctor k).map (SemifreePair.ofHom g) =
          CategoryStruct.id (obj := (semifreeAlgebras k).Obj) A' := fun g =>
      (SemifreePair.algebraFunctor_map _).trans homOfMap_id
    refine Eq.trans (congrArg strictSquare (squareOf_congr (C := (semifreeAlgebras k).Obj) _
      (show homOfMap (X := A) (Y := A') χ ≫ CategoryStruct.id (obj := (semifreeAlgebras k).Obj) A' =
          CategoryStruct.id (obj := (semifreeAlgebras k).Obj) A ≫ homOfMap (X := A) (Y := A') χ from
        (Category.comp_id _).trans (Category.id_comp _).symm)
      (SemifreePair.algebraFunctor_map _) (halg g) (halg' g') (SemifreePair.algebraFunctor_map _)))
      ?_
    exact strictSquare_squareOf_id _ _
  obtain ⟨b, hb⟩ := exists_section_of_edgeOne (γ := endIncl 1 _ ≫ w)
    (e := edgeOne (SemifreePair.toBaseChange (S := A') χ x))
    (by rw [← hl₀, Category.assoc, hlq, ι₀_fst_assoc])
    (by
      have e := SemifreePair.isCoCartesianEdge_edgeOne_toBaseChange (S := A') χ (M := x) rfl
      rwa [castHom, eqToHom_refl, Category.comp_id] at e)
  obtain ⟨ε, hε⟩ := exists_edge_of_cylinder l hlq (a := b)
    (b := (restriction (moduleOneProj k) (endIncl 1 (Δ[1] : SSet.{u + 1})) rfl).app _ a)
    (hl₀.trans hb.symm) (hl₁.trans (by rw [value_restriction, ha, hP₁]))
  -- the components of the cylinder
  have hcomp : ∀ j : Fin 2, SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j))
      (𝟙 Δ[1]) ≫ InfinityCat.sectionsAt.cylinder ε) =
      edgeOne (P₂.map (homOfLE (show (j, (0 : Fin 2)) ≤ (j, 1) from
        ⟨le_rfl, Fin.zero_le _⟩))) := fun j => by
    rw [hε]
    exact (congrArg SSet.yonedaEquiv (comp_squareSingle_eq P₂ (endIncl j _) _ _
      (yonedaEquiv_arms j).1)).trans (Equiv.apply_symm_apply _ _)
  refine ⟨a, b, ε, ?_, ?_, ⟨eqToIso (congrArg hoObj ?_)⟩⟩
  · refine isUniversalAlong_baseChange (R := R) (S := A) i hw₀ ?_ hu₀ ?_ ε ?_
    · rw [restriction_comp, restriction_comp]
      exact restriction_congr _ _ edgeStart_endIncl_one
    · rw [value_restriction, ha, comp_squareSingle_eq P ι₀ _ _ (yonedaEquiv_arms 0).2,
        Equiv.apply_symm_apply, squareOf_first]
      exact SemifreePair.edge_toBaseChange i D
    · rw [sectionsOverValue_restriction, SSet.const_app_vertex, sectionsOverValue_app_edge, hcomp 0,
        squareOf_second, he₀]
      exact (moduleFibreEdge_moduleHom_val g).symm
  · let e₂ : Edge (moduleFibreVertex A' (x.baseChange χ.hom))
        ((fibreBaseChange i').app _ (moduleFibreVertex R' (D.baseChange ψ.hom))) :=
      Edge.mk e₁.edge (e₁.src_eq.trans (fibreBaseChange_moduleFibreVertex χ x))
        (e₁.tgt_eq.trans (congrArg ((fibreBaseChange i').app _)
          (fibreBaseChange_moduleFibreVertex ψ D)))
    have hu₂ : IsUniversalArrow (fibreBaseChange i') e₂ :=
      hu₁.of_endpoints_eq (fibreBaseChange_moduleFibreVertex χ x)
        (fibreBaseChange_moduleFibreVertex ψ D) e₂ rfl
    refine isUniversalAlong_baseChange (R := R') (S := A') i' hw₁ ?_ hu₂ ?_ ε ?_
    · rw [restriction_comp, restriction_comp]
      exact restriction_congr _ _ edgeEnd_endIncl_one
    · rw [value_restriction, ha, comp_squareSingle_eq P ι₁ _ _ (yonedaEquiv_arms 1).2,
        Equiv.apply_symm_apply, squareOf_fourth]
      exact SemifreePair.edgeOne_toBaseChange_val i' _
    · rw [sectionsOverValue_restriction, SSet.const_app_vertex, sectionsOverValue_app_edge, hcomp 1,
        squareOf_third]
      refine (moduleFibreEdge_moduleHom_val (R := A') g').symm.trans (congrArg Subtype.val ?_)
      refine (Eq.trans ?_ he₁.symm)
      rw [he₀, fibreBaseChange_moduleFibreEdge]
      exact congrArg moduleFibreEdge (underlying_moduleBaseChange_map_moduleHom χ g).symm
  · refine section_eq_of_vertex_eq (Subtype.ext (hx.trans ?_))
    rw [sectionsOverValue_restriction, sectionsOverValue_app_val, SSet.const_app_vertex, hb]
    refine ((congrArg Subtype.val e₀.src_eq.symm).trans ?_).trans
      (congrArg Subtype.val (yonedaEquiv_symm_app_zero
        (edgeOne (SemifreePair.toBaseChange (S := A') χ x))).symm)
    show (moduleFamily k).δ 1 e₀.edge.1 = (moduleFamily k).δ 1
      (edgeOne (SemifreePair.toBaseChange (S := A') χ x)).1
    rw [he₀, moduleFibreEdge_moduleHom_val]
    exact ((toFamily_δ_one_edge _).trans (toFamily_δ_one_edge _).symm)

end Models

/-- **Universal arrows with torsion values**: every section over the point `R[e]` has a universal
arrow to restriction of a section over `R → R[e]` whose value at `R` is torsion at the cycles. -/
theorem exists_isUniversalArrow_torsion_koszul {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {r : ℕ} (f : Fin r → zeroCycles R.1)
    {γ : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hγ : γ = SSet.yonedaEquiv.symm
      (algebraEdge (R := R) (S := koszulSemifree f) (koszulIncl f)).edge)
    (m : (sectionsOver (moduleOneProj k) (edgeEnd ≫ γ)) _⦋0⦌) :
    ∃ (a : (sectionsOver (moduleOneProj k) γ) _⦋0⦌)
      (e : Edge m ((restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = _)).app _ a))
      (z : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌),
      IsUniversalArrow (restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = _)) e ∧
        z.1 = ((sectionsOverValue (moduleOneProj k) γ (stdSimplex.obj₀Equiv.symm 0)).app _ a).1 ∧
        ∀ b, (fibreModule z).toDGModule.IsTorsionAt (f b).1 := by
  have := quasicategory_dgAlgebra k
  let A : {R : CommDGAlgCat.{u} k // IsSemifree R} := koszulSemifree f
  let i : R.1 ⟶ A.1 := koszulIncl f
  have hpt : (edgeEnd ≫ γ).app _ (stdSimplex.obj₀Equiv.symm 0) = algebraVertex A := by
    rw [hγ, const_comp, SSet.const_app_vertex]
    exact (yonedaEquiv_symm_app_one _).trans (algebraEdge i).tgt_eq
  obtain ⟨x, hx⟩ := exists_module_of_section hpt m
  obtain ⟨D, g, e₀, htor, he₀, hu₀, -⟩ := exists_isUniversalArrow_koszul f x
  have hproj : SSet.yonedaEquiv.symm (edgeOne (SemifreePair.toBaseChange (S := A) i D)) ≫
      moduleOneProj k = γ := by
    rw [hγ, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ((SemifreePair.moduleOneProj_edgeOne _).trans ?_)
    rw [SemifreePair.algebraFunctor_map]
    rfl
  obtain ⟨a, ha⟩ := exists_section_of_edgeOne hproj (by
    have e := SemifreePair.isCoCartesianEdge_edgeOne_toBaseChange (S := A) i (M := D) rfl
    rwa [castHom, eqToHom_refl, Category.comp_id] at e)
  let l : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1}) :=
    snd _ _ ≫ SSet.yonedaEquiv.symm (edgeOne (SemifreePair.ofHom g))
  have hlq : l ≫ moduleOneProj k = fst _ _ ≫ edgeEnd ≫ γ := by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hγ, const_comp, comp_const]
    refine Eq.trans (congrArg (snd _ _ ≫ ·) ?_) (comp_const _ _)
    rw [show (SSet.yonedaEquiv.symm (algebraEdge i).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = algebraVertex A from
      (yonedaEquiv_symm_app_one _).trans (algebraEdge i).tgt_eq]
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    rw [SemifreePair.moduleOneProj_edgeOne, SemifreePair.algebraFunctor_map,
      show SemifreePair.algMap (SemifreePair.ofHom g) = 𝟙 A.1 from rfl]
    refine (congrArg (fun φ => (ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ)) (homOfMap_id (X := A))).trans ?_
    refine ((congrArg ((ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
      (nerve.σ_zero_nerveEquiv_symm (C := (semifreeAlgebras k).Obj) A).symm).trans
      (SSet.σ_naturality_apply (ofNerve (semifreeAlgebras k).Obj) 0 _)).trans ?_
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map r.op _) (Subsingleton.elim _ _)
  have hl : ∀ j : Fin 2, lift (𝟙 (Δ[0] : SSet.{u + 1}))
      (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ l = SSet.const
        ((SSet.yonedaEquiv.symm (edgeOne (SemifreePair.ofHom g))).app _
          (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    rw [lift_snd_assoc, const_comp]
  have hm₀ : ι₀ ≫ l = InfinityCat.sectionsAt.value (moduleOneProj k) _ _ m := by
    obtain ⟨m', hm'⟩ := exists_section_of_value (q := moduleOneProj k) (ι₀ ≫ l)
      (by rw [Category.assoc, hlq, ι₀_fst_assoc]) (fun z => by
        show IsCoCartesianEdge _ ((lift (𝟙 (Δ[0] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ l).app _ z)
        rw [hl 0]
        refine cast (congrArg (IsCoCartesianEdge (moduleOneProj k)) ?_)
          (isCoCartesianEdge_σ (p := moduleOneProj k) ((IsCoCartesianFibration.of_isPullback
            (isPullback_moduleOneProj (k := k)) (isCoCartesianFibration_moduleFamilyProj k)).1)
            ((SSet.yonedaEquiv.symm (edgeOne (SemifreePair.ofHom g))).app _
              (stdSimplex.obj₀Equiv.symm 0)))
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (singleModules k : SSet.{u + 1}).map r.op _)
          (Subsingleton.elim _ _))
    obtain rfl : m' = m := section_eq_of_vertex_eq (by
      refine Subtype.ext (Eq.trans ?_ hx.symm)
      rw [sectionsOverValue_app_val, hm']
      show ((lift (𝟙 (Δ[0] : SSet.{u + 1}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ l).app _ _).1 = _
      rw [hl 0, SSet.const_app_vertex, yonedaEquiv_symm_app_zero]
      refine Eq.trans ?_ (congrArg Subtype.val e₀.src_eq)
      show (moduleFamily k).δ 1 (SemifreePair.edge (SemifreePair.ofHom g)) =
        (moduleFamily k).δ 1 e₀.edge.1
      rw [he₀, moduleFibreEdge_moduleHom_val])
    exact hm'.symm
  have hm₁ : ι₁ ≫ l = InfinityCat.sectionsAt.value (moduleOneProj k) _ _
      ((restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = _)).app _ a) := by
    show lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ l = _
    rw [hl 1, value_restriction, ha, const_comp]
    refine congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans
      (Eq.trans ?_ (yonedaEquiv_symm_app_one _).symm))
    exact Subtype.ext ((toFamily_δ_zero_edge _).trans (toFamily_δ_zero_edge _).symm)
  obtain ⟨ε, hε⟩ := exists_edge_of_cylinder l hlq hm₀ hm₁
  refine ⟨a, ε, fibreObject D, ?_, ?_, ?_⟩
  · obtain ⟨e', he', hue'⟩ := isUniversalAlong_baseChange (R := R) (S := A) i hγ
      (G := restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = _))
      (a := 𝟙 _) (c := 𝟙 _) (by rw [Category.comp_id, Category.id_comp]) hu₀
      (x := a) (w := m) (by
        show (SSet.yonedaEquiv (InfinityCat.sectionsAt.value (moduleOneProj k) _ _ a)).1 = _
        rw [ha, Equiv.apply_symm_apply]
        exact SemifreePair.edge_toBaseChange i D) ε (by
        show ((sectionsOverValue (moduleOneProj k) (edgeEnd ≫ γ) _).app _ ε.edge).1.1 = _
        rw [sectionsOverValue_app_edge, hε, lift_snd_assoc, Category.id_comp,
          Equiv.apply_symm_apply, he₀]
        exact (moduleFibreEdge_moduleHom_val g).symm)
    obtain rfl : e' = ε := Edge.ext he'
    exact hue'
  · rw [sectionsOverValue_app_val, ha]
    refine Eq.trans ?_ (yonedaEquiv_symm_app_zero _).symm
    refine Subtype.ext (Eq.trans ?_ (toFamily_δ_one_edge _).symm)
    exact congrArg ((ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · rw [fibreModule_fibreObject]
    exact htor

end DerivedGeometry
