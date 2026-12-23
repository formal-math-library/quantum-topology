import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Edges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSection
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.EdgeSplit
import Canon.Lemmas.HigherCat.IdentityInvertible

/-!
# Edges of the strict line of the levels are composites

Every edge of the total simplicial space of the undercategory is one with idle vertical side
followed by one of the vertical line. A section of the undercategory at the point of the grid
carries this to the strict line of the levels: up to homotopy, each of its edges is the long side
of a triangle with horizontal first side and second side from the vertical line. The strict line
of a family reaches every component of edges of its total spaces.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_strictTotal_edge`
* `FusionFieldTheory.CosliceTwo.exists_verticalTotal_split`
* `FusionFieldTheory.CosliceTwo.exists_line_split`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Every point of the total space at a vertex is, up to paths, one of the target at the
point. -/
theorem surjective_mapπ₀_strictLine_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    Function.Surjective (SSet.mapπ₀ ((strictLine C r).app (op ⦋0⦌))) := by
  have hR := Codiagonal.isIso_restrict_zero C r
  have hu : IsIso ((Functor.whiskerRight (NatTrans.op verSlice) (C.obj (r : SegalGamma))).app
      (op ⦋0⦌)) := by
    have : IsIso (verSlice.app ⦋0⦌) :=
      ⟨Codiagonal.entriesHom (𝟙 _) (𝟙 _), Codiagonal.entries_ext rfl rfl,
        Codiagonal.entries_ext rfl rfl⟩
    change IsIso ((C.obj (r : SegalGamma)).map (verSlice.app ⦋0⦌).op)
    infer_instance
  have hv : IsWeakEquivalence ((Codiagonal.verticalTotal C r).app (op ⦋0⦌) ≫
      Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)) := by
    rw [Codiagonal.verticalTotal_restrict]
    have e : SimplexCategory.isTerminalZero.from ⦋0⦌ = 𝟙 ⦋0⦌ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    rw [e, Codiagonal.levMap, Codiagonal.pairHom_id, op_id, CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  have h : IsWeakEquivalence ((Functor.whiskerRight (NatTrans.op verSlice)
      (C.obj (r : SegalGamma))).app (op ⦋0⦌) ≫ (Codiagonal.toLevels C r).app _ ≫
      (Codiagonal.verticalTotal C r).app (op ⦋0⦌) ≫
      Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)) :=
    (@isWeakEquivalence_of_isIso _ _ _ hu).comp
      ((Codiagonal.isWeakEquivalence_toLevels C r _).comp hv)
  intro z
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨w, hw⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk ((Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _)).app (op ⦋0⦌) z))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  exact ⟨SSet.π₀.mk w, (isWeakEquivalence_of_isIso (Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _))).bijective_mapπ₀.1 hw⟩

/-- So the strict line of a family reaches every component of edges of its total spaces. -/
theorem exists_strictTotal_edge
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : ℕ) (x : levelPoint (((familyObj T).obj (r : SegalGamma)).cells 1) 1) :
    ∃ e : levelPoint (lineCells T (r : SegalGamma) 1) 1,
      SSet.π₀.mk (mapPoint (strictTotal T r) e) = SSet.π₀.mk x := by
  obtain ⟨w, hw⟩ := surjective_mapπ₀_strictLine_zero (T.obj (op ⦋1⦌)) r (SSet.π₀.mk x)
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective w
  exact ⟨e, hw⟩

/-- **An edge is one with idle vertical side followed by one of the vertical line.** -/
theorem exists_verticalTotal_split (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    (e : ((Codiagonal.total C r) _⦋1⦌) _⦋0⦌) :
    ∃ S : ((Codiagonal.total C r) _⦋2⦌) _⦋0⦌,
      HigherCat.IsInvertible (Codiagonal.vertical C r) ((Codiagonal.verEdge C r).app (op ⦋0⦌)
        (((Codiagonal.total C r).δ (2 : Fin 3)).app (op ⦋0⦌) S)) ∧
      ((Codiagonal.total C r).δ (0 : Fin 3)).app (op ⦋0⦌) S ∈
        Set.range (((Codiagonal.verticalTotal C r).app (op ⦋1⦌)).app (op ⦋0⦌)) ∧
      ((Codiagonal.total C r).δ (1 : Fin 3)).app (op ⦋0⦌) S = e := by
  obtain ⟨S₀, -, hh, hv, -⟩ := Codiagonal.exists_edge_split r C e
  obtain ⟨S, h₂, h₀, h₁⟩ := Codiagonal.exists_triangle_of_edge e
    (((Codiagonal.total C r).δ (2 : Fin 3)).app (op ⦋0⦌) S₀) hh.symm (by rw [hh]; exact hv)
  refine ⟨S, ?_, ⟨_, h₀.symm⟩, h₁⟩
  rw [h₂]
  refine (congrArg (HigherCat.IsInvertible (Codiagonal.vertical C r)) ?_).mp
    (isInvertible_σ_zero (Codiagonal.vertical C r) ((Codiagonal.levMap C r
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).app (op ⦋0⦌)
        ((Codiagonal.horEdge C r).app (op ⦋0⦌) e)))
  refine Eq.trans ?_ hv.symm
  symm
  change _ = ((Codiagonal.levMap C r (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).app (op ⦋0⦌)) _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app ((Codiagonal.levMap_comp
    (C := C) (r := r) (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (𝟙 ⦋0⦌)).symm) (op ⦋0⦌)) ((Codiagonal.horEdge C r).app (op ⦋0⦌) e))
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) ≫ 𝟙 ⦋0⦌ by decide,
    show 𝟙 ⦋0⦌ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]

section Split

variable (Z : Canon.GammaSpace.{0} 3) (r : ℕ) (q : Fin 2 → SimplexCategory)

/-- The sides of a triangle. -/
abbrev triangleSide (i : Fin 3) : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.δ i

/-- The image of a point of a level of the levels at one grid under an operator. -/
abbrev gridMap {a b : SimplexCategory} (θ : a ⟶ b)
    (x : ((((levels Z).obj (op b)).obj (r : SegalGamma)).obj (op q)) _⦋0⦌) :
    ((((levels Z).obj (op a)).obj (r : SegalGamma)).obj (op q)) _⦋0⦌ :=
  ((((levels Z).map θ.op).app (r : SegalGamma)).app (op q)).app (op ⦋0⦌) x

/-- **A strict edge is a horizontal one followed by one of the vertical line.** -/
theorem exists_strict_split
    {sec : ∀ n : SimplexCategory,
      (Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj (op q))) r).obj (op n) ⟶
        (((levels Z).obj (op n)).obj (r : SegalGamma)).obj (op q)}
    (hnat : ∀ {n n' : SimplexCategory} (u : n ⟶ n'),
      (Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj (op q))) r).map u.op ≫ sec n =
        sec n' ≫ (((levels Z).map u.op).app (r : SegalGamma)).app (op q))
    (hweq : IsWeakEquivalence (sec ⦋1⦌))
    (hsec : ∀ n : SimplexCategory, sec n ≫ underAt Z r n q = 𝟙 _)
    (x : ((((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op q)) _⦋0⦌) :
    ∃ t : ((((levels Z).obj (op ⦋2⦌)).obj (r : SegalGamma)).obj (op q)) _⦋0⦌,
      SSet.π₀.mk (gridMap Z r q (triangleSide 1) t) = SSet.π₀.mk x ∧
      IsHorizontalEdge ((gridPower Z).obj (op q)) r
        (underEdge Z r q (gridMap Z r q (triangleSide 2) t)) ∧
      underEdge Z r q (gridMap Z r q (triangleSide 0) t) ∈ Set.range
        (((Codiagonal.verticalTotal (Codiagonal.decalage ((gridPower Z).obj (op q))) r).app
          (op ⦋1⦌)).app (op ⦋0⦌)) := by
  obtain ⟨S, hS₂, hS₀, hS₁⟩ := exists_verticalTotal_split
    (Codiagonal.decalage ((gridPower Z).obj (op q))) r (underEdge Z r q x)
  have hback : ∀ (n : SimplexCategory) y,
      (underAt Z r n q).app (op ⦋0⦌) ((sec n).app (op ⦋0⦌) y) = y := fun n y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hsec n) (op ⦋0⦌)) y
  have hface : ∀ i : Fin 3, gridMap Z r q (triangleSide i) ((sec ⦋2⦌).app (op ⦋0⦌) S) =
      (sec ⦋1⦌).app (op ⦋0⦌) (((Codiagonal.total
        (Codiagonal.decalage ((gridPower Z).obj (op q))) r).δ i).app (op ⦋0⦌) S) := fun i =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hnat (triangleSide i)) (op ⦋0⦌)) S).symm
  refine ⟨(sec ⦋2⦌).app (op ⦋0⦌) S, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hweq.bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    rw [hface, hS₁, ← hz, ← SSet.mapπ₀_mk]
    refine congrArg (SSet.mapπ₀ (sec ⦋1⦌)) ?_
    have := congrArg (SSet.mapπ₀ (underAt Z r ⦋1⦌ q)) hz
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, hback] at this
    exact this.symm
  · rw [underEdge, hface, hback]
    exact hS₂
  · rw [underEdge, hface, hback]
    exact hS₀

end Split

/-- A triangle of a family at the point of the strict line is one of the strict line, with the
same properties of its sides. -/
theorem exists_strictTriangle
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : SegalGamma)
    (e : levelPoint (lineCells T r 1) 1) :
    ∃ x : (((T.obj (op ⦋1⦌)).obj r).obj (op pointGridIndex)) _⦋0⦌,
      ∀ (t : (((T.obj (op ⦋2⦌)).obj r).obj (op pointGridIndex)) _⦋0⦌)
        (P P' : (((T.obj (op ⦋1⦌)).obj r).obj (op pointGridIndex)) _⦋0⦌ → Prop),
        SSet.π₀.mk ((((T.map (triangleSide 1).op).app r).app _).app (op ⦋0⦌) t) = SSet.π₀.mk x →
        P ((((T.map (triangleSide 2).op).app r).app _).app (op ⦋0⦌) t) →
        P' ((((T.map (triangleSide 0).op).app r).app _).app (op ⦋0⦌) t) →
        ∃ y : levelPoint (lineCells T r 1) 2, SSet.π₀.mk (edgeOf _ y 0 2) = SSet.π₀.mk e ∧
          P (lineEdge T r 1 (edgeOf _ y 0 1)) ∧ P' (lineEdge T r 1 (edgeOf _ y 1 2)) := by
  refine ⟨lineEdge T r 1 e, fun t P P' h₁ h₂ h₀ => ?_⟩
  have h : ∀ (θ φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌), θ = φ →
      lineEdge T r 1 (levelMap (W := lineCells T r 1) θ t) =
        (((T.map φ.op).app r).app _).app (op ⦋0⦌) t := by
    rintro θ _ rfl
    rfl
  exact ⟨t, (congrArg SSet.π₀.mk (h _ (triangleSide 1) (by decide))).trans h₁,
    (congrArg P (h _ (triangleSide 2) (by decide))).mpr h₂,
    (congrArg P' (h _ (triangleSide 0) (by decide))).mpr h₀⟩

/-- **An edge of the strict line of the levels is a horizontal one followed by one of the vertical
line.** -/
theorem exists_line_split {Z : Canon.GammaSpace.{0} 3}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (r : ℕ) (e : levelPoint (lineCells (levels Z) (r : SegalGamma) 1) 1) :
    ∃ y : levelPoint (lineCells (levels Z) (r : SegalGamma) 1) 2,
      SSet.π₀.mk (edgeOf _ y 0 2) = SSet.π₀.mk e ∧
      IsHorizontalLine Z r (edgeOf _ y 0 1) ∧
      underEdge Z r _ (lineEdge (levels Z) (r : SegalGamma) 1 (edgeOf _ y 1 2)) ∈
        Set.range (((Codiagonal.verticalTotal (Codiagonal.decalage
          ((gridPower Z).obj (op pointGridIndex))) r).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  obtain ⟨sec, secBase, hnat, -, -, hsec⟩ := exists_strictSection r hZ hZ'
  have hh := exists_strictTriangle (levels Z) (r : SegalGamma) e
  refine Exists.elim hh fun x hx => ?_
  refine Exists.elim (exists_strict_split Z r pointGridIndex hnat (hsec _).1
    (fun n => (hsec n).2.2) x) fun t ht => ?_
  exact hx t (fun x => IsHorizontalEdge (pointGrid Z) r (underEdge Z r pointGridIndex x))
    (fun x => underEdge Z r pointGridIndex x ∈ _) ht.1 ht.2.1 ht.2.2

end FusionFieldTheory.CosliceTwo
