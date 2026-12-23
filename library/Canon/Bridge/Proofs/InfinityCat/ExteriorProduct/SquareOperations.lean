import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Balanced
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.Lemmas.InfinityCat.SmallModel

/-!
# Operations on the squares of an exterior product

In a symmetric monoidal infinity-category `E`, a square of the exterior product has a family of
all entries, edges from it to the family with the last entry left out, to that with the first
left out and to the value, and the edges that forget one more entry.  In the homotopy category
these are operations, and the two ways of forgetting both ends agree.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main definitions and results

* `InfinityCat.arrowTrans`: the transformation of homotopy categories of a map to arrows.
* `InfinityCat.exteriorSquares.dropLastArrow`, `InfinityCat.exteriorSquares.dropFirstArrow`,
  `InfinityCat.exteriorSquares.valueArrow`: the edges out of the family of all entries.
* `InfinityCat.exteriorSquares.homMk_square_entries`: the two ways to the middle family agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- The transformation on homotopy categories of a map to arrows with given ends. -/
noncomputable def arrowTrans {K X : SSet.{u}} [Quasicategory X]
    (j : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) {a b : K ⟶ X} (h₀ : j ≫ arrowEnd X 0 = a)
    (h₁ : j ≫ arrowEnd X 1 = b) :
    mapHomotopyCategory ((truncation 2).map a) ⟶ mapHomotopyCategory ((truncation 2).map b) :=
  HomotopyCategory.mkNatTrans
    (fun k => HomotopyCategory.homMk (Edge.mk (arrowOf (j.app _ k)).edge
      ((arrowOf (j.app _ k)).src_eq.trans (congrArg (fun φ : K ⟶ X => φ.app _ k) h₀))
      ((arrowOf (j.app _ k)).tgt_eq.trans
        (congrArg (fun φ : K ⟶ X => φ.app _ k) h₁))).toTruncated)
    fun x y e => by
      subst h₀ h₁
      exact (homMk_arrowOf_square ((Edge.ofTruncated e).map j)).symm

open Operators SymmetricMonoidalInfinityCategory

namespace exteriorSquares

variable (E : SymmetricMonoidalInfinityCategory.{u})

/-- The projection of an arrow of the associative monoidal infinity-category to an arrow. -/
noncomputable abbrev fstArrow :
    (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj) ⟶
      (ihom (Δ[1] : SSet.{u})).obj E.total :=
  (ihom (Δ[1] : SSet.{u})).map (pullback.fst E.proj (NDelta.cut.{u} 1))

/-- The family of all entries of a square. -/
noncomputable abbrev family : exteriorSquares (associativeMonoidal E.proj) ⟶ E.total :=
  pullback.snd _ _ ≫ rightSelfTensored.source (selfTensored.toBase (associativeMonoidal E.proj)) ≫
    selfTensored.source (associativeMonoidal E.proj) ≫ pullback.fst E.proj (NDelta.cut 1)

/-- The edge that forgets the last entry. -/
noncomputable abbrev dropLastArrow :
    exteriorSquares (associativeMonoidal E.proj) ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total :=
  pullback.snd _ _ ≫ rightSelfTensored.source (selfTensored.toBase (associativeMonoidal E.proj)) ≫
    (selfTensored (associativeMonoidal E.proj)).ι ≫ fstArrow E

/-- The edge that forgets the first entry. -/
noncomputable abbrev dropFirstArrow :
    exteriorSquares (associativeMonoidal E.proj) ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total :=
  pullback.snd _ _ ≫ (rightSelfTensored (selfTensored.toBase (associativeMonoidal E.proj))).ι ≫
    (ihom (Δ[1] : SSet.{u})).map (selfTensored.source (associativeMonoidal E.proj)) ≫ fstArrow E

/-- The edge to the value. -/
noncomputable abbrev valueArrow :
    exteriorSquares (associativeMonoidal E.proj) ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total :=
  pullback.fst _ _ ≫ (coCartesianArrows (associativeMonoidal E.proj)).ι ≫ fstArrow E

/-- The first side of a square, in `E`. -/
noncomputable abbrev sideFstArrow :
    exteriorSquares (associativeMonoidal E.proj) ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total :=
  sides (associativeMonoidal E.proj) ≫ fst _ _ ≫ fstArrow E

/-- The second side of a square, in `E`. -/
noncomputable abbrev sideSndArrow :
    exteriorSquares (associativeMonoidal E.proj) ⟶ (ihom (Δ[1] : SSet.{u})).obj E.total :=
  sides (associativeMonoidal E.proj) ≫ snd _ _ ≫ fstArrow E

theorem dropLastArrow_zero : dropLastArrow E ≫ arrowEnd E.total 0 = family E := by
  refine (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) ?_)
  simp only [fstArrow, selfTensored.source, Category.assoc, map_arrowEnd]

theorem dropFirstArrow_zero : dropFirstArrow E ≫ arrowEnd E.total 0 = family E := by
  refine (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) ?_)
  simp only [fstArrow, rightSelfTensored.source, Category.assoc, map_arrowEnd,
    reassoc_of% map_arrowEnd]

theorem valueArrow_zero : valueArrow E ≫ arrowEnd E.total 0 = family E := by
  have h := congrArg (fun φ => φ ≫ fst _ _ ≫ pullback.fst E.proj (NDelta.cut 1))
    (pullback.condition : pullback.fst _ _ ≫ _ =
      (pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _) ≫ _)
  simp only [Category.assoc, lift_fst_assoc] at h
  refine Eq.trans ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)) h
  simp only [fstArrow, Category.assoc, map_arrowEnd]

theorem valueArrow_one : valueArrow E ≫ arrowEnd E.total 1 =
    value (associativeMonoidal E.proj) ≫ pullback.fst E.proj (NDelta.cut 1) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (pullback.fst _ _ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  simp only [fstArrow, Category.assoc, map_arrowEnd]

theorem dropLastArrow_one :
    dropLastArrow E ≫ arrowEnd E.total 1 = sideFstArrow E ≫ arrowEnd E.total 0 := by
  refine (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) ?_).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)
  simp only [fstArrow, selfTensored.toOperad, rightSelfTensored.source, Category.assoc,
    lift_fst_assoc, map_arrowEnd, reassoc_of% map_arrowEnd]

theorem dropFirstArrow_one :
    dropFirstArrow E ≫ arrowEnd E.total 1 = sideSndArrow E ≫ arrowEnd E.total 0 := by
  refine (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) ?_).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)
  simp only [fstArrow, rightSelfTensored.toOperad, selfTensored.source, Category.assoc,
    lift_snd_assoc, map_arrowEnd, reassoc_of% map_arrowEnd]

variable {E}

private theorem edge_fstArrow {K : SSet.{u}}
    (j : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj)) (x : K _⦋0⦌) :
    (arrowOf ((j ≫ fstArrow E).app _ x)).edge =
      (pullback.fst E.proj (NDelta.cut 1)).app _ (ihomEdge (j.app _ x)) := by
  refine (arrowOf_edge _).trans ?_
  exact ihomEdge_ihomMap _ _

private theorem proj_fstArrow {K : SSet.{u}}
    (j : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal E.proj)) (x : K _⦋0⦌)
    {δ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌}
    (hx : ihomEdge (((ihom (Δ[1] : SSet.{u})).map (associativeMonoidal E.proj)).app _
      (j.app _ x)) = (NDelta.edgeOf δ).edge) :
    E.proj.app _ (arrowOf ((j ≫ fstArrow E).app _ x)).edge =
      ComposableArrows.mk₁ ((DeltaN.cut.{u} 1).map (Quiver.Hom.op (show DeltaN.of.{u}
        (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin 1 => ⦋2⦌) from fun _ => δ))) := by
  rw [edge_fstArrow]
  exact proj_app_fst ((ihomEdge_ihomMap _ _).symm.trans hx)

/-- The three edges out of the family of all entries are coCartesian. -/
theorem isCoCartesianEdge_arrows (x : (exteriorSquares (associativeMonoidal E.proj)) _⦋0⦌) :
    IsCoCartesianEdge E.proj (arrowOf ((dropLastArrow E).app _ x)).edge ∧
      IsCoCartesianEdge E.proj (arrowOf ((dropFirstArrow E).app _ x)).edge ∧
      IsCoCartesianEdge E.proj (arrowOf ((valueArrow E).app _ x)).edge := by
  have hc := (isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal)
    E.proj).isCoCartesianFibration
  let z := (pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (IsCoCartesianEdge E.proj)
      (edge_fstArrow (selfTensored (associativeMonoidal E.proj)).ι
        ((rightSelfTensored.source _).app _ z))).mpr
      (isCoCartesianEdge_fst (selfTensored.isCoCartesianEdge_vertex _))
  · refine (congrArg (IsCoCartesianEdge E.proj)
      (edge_fstArrow ((rightSelfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map
        (selfTensored.source (associativeMonoidal E.proj))) z)).mpr (isCoCartesianEdge_fst ?_)
    refine (congrArg (IsCoCartesianEdge _) (ihomEdge_ihomMap
      (selfTensored.source (associativeMonoidal E.proj))
      ((rightSelfTensored _).ι.app _ z))).mpr ?_
    exact selfTensored.isCoCartesianEdge_source hc (rightSelfTensored.isCoCartesianEdge_vertex _)
  · exact (congrArg (IsCoCartesianEdge E.proj)
      (edge_fstArrow (coCartesianArrows (associativeMonoidal E.proj)).ι
        ((pullback.fst _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x))).mpr
      (isCoCartesianEdge_fst ((vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x).2))

variable {x : (exteriorSquares (associativeMonoidal E.proj)) _⦋0⦌}
  (hx : (rightSelfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj))).app _
    ((pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x) =
      NDelta.pt fun _ => ⦋0⦌)

private theorem cut_δ_last : (DeltaN.cut.{u} 1).map (Quiver.Hom.op (show DeltaN.of.{u}
    (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin 1 => ⦋2⦌) from
      fun _ => SimplexCategory.δ (Fin.last 2))) = FinPtd.rho.{u} 2 0 := by
  funext (j : Fin 2); fin_cases j <;> rfl

private theorem cut_δ_zero : (DeltaN.cut.{u} 1).map (Quiver.Hom.op (show DeltaN.of.{u}
    (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin 1 => ⦋2⦌) from
      fun _ => SimplexCategory.δ (0 : Fin 3))) = FinPtd.rho.{u} 2 1 := by
  funext (j : Fin 2); fin_cases j <;> rfl

private theorem cut_δ_one : (DeltaN.cut.{u} 1).map (Quiver.Hom.op (show DeltaN.of.{u}
    (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin 1 => ⦋2⦌) from
      fun _ => SimplexCategory.δ (1 : Fin 3))) = FinPtd.fold.{u} 2 := by
  funext (j : Fin 2); fin_cases j <;> rfl

include hx in
/-- Over `[0]`, the edge that forgets the last entry lies over the first projection. -/
theorem proj_app_dropLastArrow : E.proj.app _ (arrowOf ((dropLastArrow E).app _ x)).edge =
    ComposableArrows.mk₁ (FinPtd.rho.{u} 2 0) := by
  refine (proj_fstArrow (selfTensored (associativeMonoidal E.proj)).ι
    ((rightSelfTensored.source _).app _
      ((pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x))
    (δ := SimplexCategory.δ (Fin.last 2)) ?_).trans (congrArg ComposableArrows.mk₁ cut_δ_last)
  let z := (pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x
  have h₀ : (selfTensored.toBase (associativeMonoidal E.proj)).app _
      ((rightSelfTensored.source (selfTensored.toBase (associativeMonoidal E.proj))).app _ z) =
      NDelta.addMarkedFirst.app _ ((rightSelfTensored.toBase
        (selfTensored.toBase (associativeMonoidal E.proj))).app _ z) :=
    congrArg (fun φ : (rightSelfTensored (selfTensored.toBase (associativeMonoidal E.proj)) :
      SSet.{u}) ⟶ NDelta.{u} 1 => φ.app _ z) rightSelfTensored.source_comp
  exact (congrArg ihomEdge ((congrArg
    (fun φ : (selfTensored (associativeMonoidal E.proj) : SSet.{u}) ⟶ _ => φ.app _
      ((rightSelfTensored.source _).app _ z))
    (selfTensored.ι_map (p := associativeMonoidal E.proj))).trans
    (congrArg (NDelta.markedArrow.app _) (h₀.trans ((congrArg (NDelta.addMarkedFirst.app _)
      hx).trans (NDelta.addMarkedFirst_pt 0)))))).trans (NDelta.ihomEdge_markedArrow 1)

include hx in
/-- Over `[0]`, the edge that forgets the first entry lies over the second projection. -/
theorem proj_app_dropFirstArrow : E.proj.app _ (arrowOf ((dropFirstArrow E).app _ x)).edge =
    ComposableArrows.mk₁ (FinPtd.rho.{u} 2 1) := by
  refine (proj_fstArrow ((rightSelfTensored (selfTensored.toBase (associativeMonoidal E.proj))).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source (associativeMonoidal E.proj)))
    ((pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x)
    (δ := SimplexCategory.δ (0 : Fin 3)) ?_).trans (congrArg ComposableArrows.mk₁ cut_δ_zero)
  refine (congrArg ihomEdge ?_).trans (exteriorSquares.ihomEdge_addMarked_markedFirstArrow 0)
  have h : (rightSelfTensored (selfTensored.toBase (associativeMonoidal E.proj))).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source (associativeMonoidal E.proj)) ≫
      (ihom (Δ[1] : SSet.{u})).map (associativeMonoidal E.proj) =
    rightSelfTensored.toBase (selfTensored.toBase (associativeMonoidal E.proj)) ≫
      NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map NDelta.addMarked := by
    rw [← Functor.map_comp, selfTensored.source_comp, Functor.map_comp,
      reassoc_of% rightSelfTensored.ι_map]
  exact (congrArg (fun φ : (rightSelfTensored (selfTensored.toBase
    (associativeMonoidal E.proj)) : SSet.{u}) ⟶ _ => φ.app _ _) h).trans (congrArg (fun z =>
      ((ihom (Δ[1] : SSet.{u})).map NDelta.addMarked).app _
        (NDelta.markedFirstArrow.app _ z)) hx)

include hx in
/-- Over `[0]`, the edge to the value lies over the sum of two entries. -/
theorem proj_app_valueArrow : E.proj.app _ (arrowOf ((valueArrow E).app _ x)).edge =
    ComposableArrows.mk₁ (FinPtd.fold.{u} 2) := by
  refine (proj_fstArrow (coCartesianArrows (associativeMonoidal E.proj)).ι
    ((pullback.fst _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x)
    (δ := SimplexCategory.δ (1 : Fin 3)) ?_).trans (congrArg ComposableArrows.mk₁ cut_δ_one)
  refine (congrArg ihomEdge ?_).trans NDelta.ihomEdge_outerArrow_zero
  have h := (pullback.condition : pullback.fst _ _ ≫ _ =
    (pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _) ≫ _) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact (congrArg (fun φ : exteriorSquares (associativeMonoidal E.proj) ⟶ _ => φ.app _ x)
    h).trans (congrArg (NDelta.outerArrow.app _) hx)

/-- The two ways to the family with both ends left out agree. -/
theorem homMk_square_entries (x : (exteriorSquares (associativeMonoidal E.proj)) _⦋0⦌)
    {a b c d : E.total _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge b d} {e₃ : Edge a c} {e₄ : Edge c d}
    (h₁ : (arrowOf ((dropLastArrow E).app _ x)).edge = e₁.edge)
    (h₂ : (arrowOf ((sideFstArrow E).app _ x)).edge = e₂.edge)
    (h₃ : (arrowOf ((dropFirstArrow E).app _ x)).edge = e₃.edge)
    (h₄ : (arrowOf ((sideSndArrow E).app _ x)).edge = e₄.edge) :
    edgeClass E e₁ ≫ edgeClass E e₂ = edgeClass E e₃ ≫ edgeClass E e₄ := by
  let s := (pullback.snd _ _ : exteriorSquares (associativeMonoidal E.proj) ⟶ _).app _ x
  let M := (ihom (Δ[1] : SSet.{u})).map (pullback.fst E.proj (NDelta.cut.{u} 1))
  let ε := (arrowOf ((rightSelfTensored
    (selfTensored.toBase (associativeMonoidal E.proj))).ι.app _ s)).map
      ((selfTensored (associativeMonoidal E.proj)).ι ≫ M)
  let r := (rightSelfTensored (selfTensored.toBase (associativeMonoidal E.proj))).ι.app _ s
  refine HoCat.square_congr (homMk_arrowOf_square ε) h₁ ?_ ?_ ?_
  · refine Eq.trans ?_ h₂
    refine Eq.trans ?_ (edge_fstArrow ((rightSelfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map
      (selfTensored.toOperad (associativeMonoidal E.proj))) s).symm
    refine (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ E.total => φ.app _ _)
      (map_arrowEnd (pullback.fst E.proj (NDelta.cut.{u} 1)) 1)).trans ?_
    exact congrArg ((pullback.fst E.proj (NDelta.cut 1)).app _) ((congrArg
      (fun e => (selfTensored.toOperad (associativeMonoidal E.proj)).app _ e)
      (arrowOf_edge r)).trans (ihomEdge_ihomMap _ r).symm)
  · refine Eq.trans ?_ h₃
    refine Eq.trans ?_ (edge_fstArrow ((rightSelfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map
      (selfTensored.source (associativeMonoidal E.proj))) s).symm
    refine (congrArg (fun φ : (ihom (Δ[1] : SSet.{u})).obj _ ⟶ E.total => φ.app _ _)
      (map_arrowEnd (pullback.fst E.proj (NDelta.cut.{u} 1)) 0)).trans ?_
    exact congrArg ((pullback.fst E.proj (NDelta.cut 1)).app _) ((congrArg
      (fun e => (selfTensored.source (associativeMonoidal E.proj)).app _ e)
      (arrowOf_edge r)).trans (ihomEdge_ihomMap _ r).symm)
  · exact h₄

end exteriorSquares

end InfinityCat
