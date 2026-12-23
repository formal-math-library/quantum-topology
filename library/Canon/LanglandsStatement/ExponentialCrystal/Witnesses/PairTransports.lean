import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.LeafDetection
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PairEdges

/-!
# CoCartesian maps of tuples of lines

A map of tuples of free modules of rank one that takes generators to generators is coCartesian, and
so is a map over one algebra whose composites with the projections to the positions are.

## Main results

* `DerivedGeometry.isCoCartesianMap_lineMap_one`
* `DerivedGeometry.isCoCartesianMap_of_positions`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The edge of a map of tuples is coCartesian. -/
abbrev IsCoCartesianMap {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) : Prop :=
  IsCoCartesianEdge (moduleFamilyProj k)
    ((ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f))

/-- The triangle of two maps of tuples. -/
abbrev triangle {X Y Z : (moduleTuples k).Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : (moduleFamily k) _⦋2⦌ :=
  (ofNerve (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)

/-- The faces of the triangle of two maps. -/
theorem faces_triangle {X Y Z : (moduleTuples k).Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (moduleFamily k).δ 2 (triangle f g) = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (moduleFamily k).δ 0 (triangle f g) = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
      (moduleFamily k).δ 1 (triangle f g) =
        (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) :=
  let N := ofNerve (moduleTuples k).Obj
  have h (j : Fin 3) : (moduleFamily k).δ j (triangle f g) =
      N.app (op ⦋1⦌) ((nerve (moduleTuples k).Obj).δ j (ComposableArrows.mk₂ f g)) :=
    (SSet.δ_naturality_apply N j _).symm
  ⟨(h 2).trans (congrArg (N.app _) (nerve.δ₂_mk₂_eq f g)),
    (h 0).trans (congrArg (N.app _) (nerve.δ₀_mk₂_eq f g)),
    (h 1).trans (congrArg (N.app _) (nerve.δ₁_mk₂_eq f g))⟩

variable [Algebra ℚ k]

/-- Composites of coCartesian maps are coCartesian. -/
theorem IsCoCartesianMap.comp {X Y Z : (moduleTuples k).Obj} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCoCartesianMap f) (hg : IsCoCartesianMap g) : IsCoCartesianMap (f ≫ g) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨h₂, h₀, h₁⟩ := faces_triangle f g
  rw [IsCoCartesianMap, ← h₁]
  exact IsCoCartesianEdge.long_of_triangle (innerFibration_moduleFamilyProj k) _
    (h₂.symm ▸ (hf :)) (h₀.symm ▸ (hg :))

/-- A map is coCartesian if a coCartesian map before it gives a coCartesian composite. -/
theorem IsCoCartesianMap.of_comp {X Y Z : (moduleTuples k).Obj} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCoCartesianMap f) (hg : IsCoCartesianMap (f ≫ g)) : IsCoCartesianMap g := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨h₂, h₀, h₁⟩ := faces_triangle f g
  rw [IsCoCartesianMap, ← h₀]
  exact IsCoCartesianEdge.second_of_triangle (innerFibration_moduleFamilyProj k) _
    (h₂.symm ▸ (hf :)) (h₁.symm ▸ (hg :))

omit [Algebra ℚ k]

variable {R S T : (semifreeAlgebras k).Obj} {m n p : ℕ}

/-- The map of lines with given values. -/
def lineMap (ψ : (sHom R S) _⦋0⦌) (α : FinPtd.of.{u} m ⟶ FinPtd.of n)
    (v : Fin n → levelCycles S (op ⦋0⦌)) :
    @Quiver.Hom (moduleTuples k).Obj _ (lineTuple m R) (lineTuple n S) :=
  (homEquiv' (C := (moduleTuples k).Obj) _ _).symm (lineSimplex ψ α v)

/-- Composites of maps of lines. -/
theorem lineMap_comp (ψ : (sHom R S) _⦋0⦌) (χ : (sHom S T) _⦋0⦌) (α : FinPtd.of.{u} m ⟶ FinPtd.of n)
    (β : FinPtd.of.{u} n ⟶ FinPtd.of p) (v : Fin n → levelCycles S (op ⦋0⦌))
    (w : Fin p → levelCycles T (op ⦋0⦌)) :
    lineMap ψ α v ≫ lineMap χ β w = lineMap (sComp ψ χ) (α ≫ β) fun l =>
      zeroCyclesMap (A := (tensorForms S.1).obj (op ⦋0⦌)) (B := (tensorForms T.1).obj (op ⦋0⦌))
        (χ.1.app (op ⦋0⦌) (𝟙 _)) (∏ j ∈ Koszul.fibre β l, v j) * w l := by
  refine (homEquiv' (C := (moduleTuples k).Obj) _ _).injective ((homEquiv'_comp _ _).trans ?_)
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine Eq.trans ?_ (lineSimplex_comp ψ χ α β v w)
  exact congrArg₂ (sComp (C := (moduleTuples k).Obj)) (Equiv.apply_symm_apply _ _)
    (Equiv.apply_symm_apply _ _)

variable (ψ : (sHom R S) _⦋0⦌) (α : FinPtd.of.{u} m ⟶ FinPtd.of n)
  (v : Fin n → levelCycles S (op ⦋0⦌))

/-- The constant simplices at a map of lines. -/
theorem constSimplex_lineMap (d : SimplexCategoryᵒᵖ) : constSimplex (lineMap ψ α v) d =
    lineSimplex ((sHom R S).map (d.unop.const ⦋0⦌ 0).op ψ) α
      fun j => zeroCyclesMap ((tensorForms S.1).map (d.unop.const ⦋0⦌ 0).op) (v j) :=
  (congrArg ((sHom (C := (moduleTuples k).Obj) (lineTuple m R) (lineTuple n S)).map
    (d.unop.const ⦋0⦌ 0).op) (Equiv.apply_symm_apply _ _)).trans (lineSimplex_map _ _ _ _)

/-- Maps of lines that take generators to generators are coCartesian. -/
theorem isCoCartesianMap_lineMap_one [Algebra ℚ k] :
    IsCoCartesianMap (lineMap ψ α fun _ => 1) := by
  let G (d : SimplexCategoryᵒᵖ) : (lineTuple m R).level d ⟶ (lineTuple n S).level d :=
    (lineMap ψ α fun _ => 1).1.app d
  have hG (d : SimplexCategoryᵒᵖ) (j : Fin n) : lineValue (G d) j = 1 :=
    (congrArg (fun F => lineValue (m := m) (n := n) (F.1.app d (𝟙 d)) j)
      (constSimplex_lineMap ψ α (fun _ => 1) d)).trans
        (((lineSimplex_spec (m := m) _ α _).2.2 j).trans (map_one _))
  have hg {d : SimplexCategoryᵒᵖ} {j : Fin n} (i : Gens ((lineTuple m R).levelModule d)
      (Koszul.fibre (G d).indexHom j)) (a) (ha : a ∈ Koszul.fibre (G d).indexHom j) :
      genTuple i a = lineGens m R d a := genTuple_of_mem i ha
  refine isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map (lineMap ψ α fun _ => 1)
    (isStrictlyCoCartesianPair_of_genTuple (lineMap ψ α fun _ => 1)
      (fun d j => Equiv.ofUnique PUnit.{u + 1} (Koszul.fibre (G d).indexHom j → PUnit.{u + 1}))
      fun d j i => DGModule.Homog.ext ?_ ?_)
  · exact Finset.sum_eq_zero fun a ha => congrArg DGModule.Homog.degree (hg (j := j) _ a ha)
  · refine (((G d).maps j).congr' (hg _)).trans ((toFun_lineGens (G d) j).trans ?_)
    exact (congrArg (fun v : levelCycles S d => (show ((lineTuple n S).level d).alg.obj.carrier
      from v.1) • (lineGens n S d j).val) (hG d j)).trans (Finsupp.ext fun _ => one_mul _)

/-- The map of algebras under a map of lines. -/
theorem underlying_lineMap : (underlying (moduleTuplesToAlgebras k)).map (lineMap ψ α v) =
    (homEquiv' R S).symm ψ :=
  (underlying_map _ _).trans (congrArg (homEquiv' R S).symm
    ((congrArg (((moduleTuplesToAlgebras k).map _ _).app _) (Equiv.apply_symm_apply
      (homEquiv' (C := (moduleTuples k).Obj) (lineTuple m R) (lineTuple n S))
        (lineSimplex ψ α v))).trans (Subtype.ext (lineSimplex_spec ψ α v).1)))

/-- The map of positions under a map of lines. -/
theorem toFinPtd_map_lineMap : (moduleTuplesToFinPtd k).map (lineMap ψ α v) =
    (show FinPtd.of.{u + 1} m ⟶ FinPtd.of n from α) :=
  (LanglandsStatement.PlanePoint.toFinPtd_map_symm _).trans (lineSimplex_spec ψ α v).2.1

/-- A map of lines over one algebra is coCartesian when its composites with the projections to the
positions are. -/
theorem isCoCartesianMap_of_positions [Algebra ℚ k] (w : Fin n → levelCycles S (op ⦋0⦌))
    (h : ∀ i, IsCoCartesianMap (lineMap (sId S _) (𝟙 (FinPtd.of.{u} n)) w ≫
      lineMap (sId S _) (FinPtd.rho.{u} n i) fun _ => 1)) :
    IsCoCartesianMap (lineMap (sId S _) (𝟙 (FinPtd.of.{u} n)) w) := by
  have := quasicategory_dgAlgebra k
  let N := ofNerve (semifreeAlgebras k).Obj
  let U := underlying (moduleTuplesToAlgebras k)
  let b : (DGAlgebra k) _⦋0⦌ := N.app (op ⦋0⦌) (ComposableArrows.mk₀ S)
  have hA {l : ℕ} (x : ComposableArrows (moduleTuples k).Obj l) :
      (moduleFamilyToAlgebra k).app (op ⦋l⦌) ((ofNerve _).app (op ⦋l⦌) x) =
        N.app (op ⦋l⦌) (x ⋙ U) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched
      (G := moduleTuplesToAlgebras k)) (op ⦋l⦌)) x
  have hU {l : ℕ} (β : FinPtd.of.{u} n ⟶ FinPtd.of l) (w : Fin l → levelCycles S (op ⦋0⦌)) :
      U.map (lineMap (sId S _) β w) = 𝟙 S :=
    (underlying_lineMap _ _ _).trans ((homEquiv' S S).symm_apply_eq.2 (homEquiv'_id S).symm)
  have hF {l : ℕ} (x : ComposableArrows (moduleTuples k).Obj l) :
      (moduleFamilyToNFin k).app (op ⦋l⦌) ((ofNerve _).app (op ⦋l⦌) x) =
        x ⋙ moduleTuplesToFinPtd k :=
    toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) l x
  refine LanglandsTheory.isCoCartesianEdge_of_positions (isCoCartesianFamily_moduleFamilyProj k)
    (b := b) (n := n) ?_ ?_ fun i => ?_
  · refine (hA _).trans (Eq.trans ?_ (SSet.σ_naturality_apply N 0 (ComposableArrows.mk₀ S)))
    refine congrArg (N.app _) (ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp
      _).trans
      (Category.comp_id _)).symm))
    exact hU _ _
  · refine (SSet.δ_naturality_apply (moduleFamilyToNFin k) 0 _).trans ?_
    exact (congrArg (NFin.{u + 1}.δ 0) (hF _)).trans (ComposableArrows.ext₀ rfl)
  · let V := lineMap (sId S _) (𝟙 (FinPtd.of.{u} n)) w
    let P := lineMap (m := n) (sId S _) (FinPtd.rho.{u} n i) fun _ => 1
    obtain ⟨h₂, h₀, h₁⟩ := faces_triangle V P
    have hP : IsCoCartesianMap P := isCoCartesianMap_lineMap_one _ _
    refine ⟨triangle V P, h₂, ?_, h₀.symm ▸ (hP :), ?_, h₁.symm ▸ (h i :)⟩
    · refine (hA _).trans (Eq.trans ?_ (NatTrans.naturality_apply N
        (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ S)))
      refine congrArg (N.app _) (ComposableArrows.ext₂ rfl rfl rfl (Eq.trans ?_
        ((Category.id_comp _).trans (Category.comp_id _)).symm) (Eq.trans ?_
          ((Category.id_comp _).trans (Category.comp_id _)).symm))
      · exact hU _ _
      · exact hU _ _
    · refine (congrArg (fun z => (moduleFamilyToNFin k).app _ z) h₀).trans ((hF _).trans ?_)
      exact ComposableArrows.ext₁ rfl rfl (Eq.trans (toFinPtd_map_lineMap _ _ _)
        ((Category.id_comp _).trans (Category.comp_id _)).symm)

end DerivedGeometry
