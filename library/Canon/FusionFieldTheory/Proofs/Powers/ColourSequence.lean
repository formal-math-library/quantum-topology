/-
The loops of a homotopy fibre over the constant one.
-/
import Canon.FusionFieldTheory.Proofs.Powers.ColourSpace
import Canon.FusionFieldTheory.Proofs.Powers.NerveMaps
import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# The loops of a homotopy fibre over the constant one

Let `q : S ⟶ T` be a map of Kan complexes with `q s = t`. A loop of the fibre at `t` whose image
is null homotopic comes from a loop of loops of `T` at `t`, and such a loop of loops gives a null
homotopic loop of the fibre exactly when it comes, up to homotopy, from one of `S` at `s`.

## Main results

* `FusionFieldTheory.exists_loopsInFibre_eq`: loops over the constant one come from `T`.
* `FusionFieldTheory.exists_loopsMap_eq`: those of them that are null homotopic come from `S`.
* `FusionFieldTheory.pathArrow_loopsMap_loopsInFibre`: those from `S` are null homotopic.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {K : SSet.{0}}

/-- The space of loops at a vertex. -/
abbrev loopsAt (x : K _⦋0⦌) : SSet.{0} :=
  hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const x : Δ[0] ⟶ K)

/-- The constant loop. -/
abbrev constantLoop (x : K _⦋0⦌) : (loopsAt x) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl)

/-- The constant loop as a map from the point. -/
theorem const_constantLoop (x : K _⦋0⦌) : (SSet.const (constantLoop x) : Δ[0] ⟶ loopsAt x) =
    hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl :=
  (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)

/-- The family of loops of a family of paths from the vertex to itself. -/
def familyOfLoops {A : SSet.{0}} (x : K _⦋0⦌) (G : Δ[1] ⊗ A ⟶ K)
    (h : ∀ i, pathSpace.incl A i ≫ G = SSet.const x) : A ⟶ loopsAt x :=
  hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (curry G) (by rw [pathSpace.comp_ev, uncurry_curry, h, SSet.comp_const])
    (by rw [pathSpace.comp_ev, uncurry_curry, h, SSet.comp_const])

/-- Maps into the space of loops agree when their families of paths do. -/
theorem loops_hom_ext {A : SSet.{0}} {x : K _⦋0⦌} {f g : A ⟶ loopsAt x}
    (h : uncurry (f ≫ hoPullback.path _ _) = uncurry (g ≫ hoPullback.path _ _)) : f = g :=
  hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective h)

/-- The paths of the constant family of loops are constant. -/
theorem uncurry_const_constantLoop {A : SSet.{0}} (x : K _⦋0⦌) :
    uncurry ((SSet.const (constantLoop x) : A ⟶ loopsAt x) ≫ hoPullback.path _ _) =
      SSet.const x := by
  rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from A), Category.assoc, const_constantLoop,
    hoPullback.lift_path]
  simp [pathSpace.const, ← curry_natural_left, SSet.comp_const]

/-- The paths of a reparametrised family of loops. -/
theorem uncurry_familyOfLoops {A B : SSet.{0}} (x : K _⦋0⦌) (G : Δ[1] ⊗ A ⟶ K)
    (h : ∀ i, pathSpace.incl A i ≫ G = SSet.const x) (k : B ⟶ A) :
    uncurry ((k ≫ familyOfLoops x G h) ≫ hoPullback.path _ _) = Δ[1] ◁ k ≫ G := by
  rw [familyOfLoops, Category.assoc, hoPullback.mk_path, uncurry_natural_left, uncurry_curry]

/-- The minimum with `0` is `0`. -/
theorem lift_const_zero_intervalMin {A : SSet.{0}} (f : A ⟶ Δ[1]) :
    lift f (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMin =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  simpa [comp_lift_assoc, SSet.comp_const] using congrArg (f ≫ ·) lift_id_const_zero_intervalMin

/-- The minimum with `1` is the other map. -/
theorem lift_const_one_intervalMin {A : SSet.{0}} (f : A ⟶ Δ[1]) :
    lift f (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ intervalMin = f := by
  simpa [comp_lift_assoc, SSet.comp_const] using congrArg (f ≫ ·) lift_id_const_one_intervalMin

/-- The minimum of `0` with a map is `0`. -/
theorem lift_const_zero_left_intervalMin {A : SSet.{0}} (f : A ⟶ Δ[1]) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) f ≫ intervalMin =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  simpa [comp_lift_assoc, SSet.comp_const] using congrArg (f ≫ ·) lift_const_zero_id_intervalMin

/-- The minimum of `1` with a map is that map. -/
theorem lift_const_one_left_intervalMin {A : SSet.{0}} (f : A ⟶ Δ[1]) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) f ≫ intervalMin = f := by
  simpa [comp_lift_assoc, SSet.comp_const] using congrArg (f ≫ ·) lift_const_one_id_intervalMin

variable [SSet.KanComplex K] {z : K _⦋0⦌}

/-- The edge of a loop. -/
abbrev loopEdge (P : Δ[1] ⟶ K) (hP : ∀ i, intervalVertex i ≫ P = SSet.const z) :
    SSet.Edge z z :=
  SSet.Edge.mk (SSet.yonedaEquiv P)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
        exact (congrArg SSet.yonedaEquiv (hP 0)).trans (SSet.yonedaEquiv_const _))
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
        exact (congrArg SSet.yonedaEquiv (hP 1)).trans (SSet.yonedaEquiv_const _))

omit [SSet.KanComplex K] in
/-- The path of the edge of a loop is the loop. -/
theorem yonedaEquiv_symm_loopEdge (P : Δ[1] ⟶ K) (hP : ∀ i, intervalVertex i ≫ P = SSet.const z) :
    SSet.yonedaEquiv.symm (loopEdge P hP).edge = P :=
  Equiv.symm_apply_apply _ _

omit [SSet.KanComplex K] in
/-- The edge of the constant loop is degenerate. -/
theorem yonedaEquiv_symm_id : SSet.yonedaEquiv.symm (SSet.Edge.id z).edge =
    (SSet.const z : Δ[1] ⟶ K) := by
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  exact (congrArg (fun α ↦ K.map α z) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).symm

/-- Loops joined by a square with constant sides have one arrow. -/
theorem pathArrow_eq_of_square (H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ K) {P Q : Δ[1] ⟶ K}
    (hP : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = P)
    (hQ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = Q)
    (hH : ∀ i : Fin 2, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H =
      SSet.const z) : pathArrow P = pathArrow Q := by
  have hP' : ∀ i, intervalVertex i ≫ P = SSet.const z := fun i ↦ by
    rw [← hP, intervalVertex, comp_lift_assoc, Category.comp_id, SSet.comp_const]
    have := congrArg ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
      Δ[0] ⟶ (Δ[1] : SSet.{0})) ≫ ·) (hH i)
    simpa [comp_lift_assoc, SSet.comp_const] using this
  have hQ' : ∀ i, intervalVertex i ≫ Q = SSet.const z := fun i ↦ by
    rw [← hQ, intervalVertex, comp_lift_assoc, Category.comp_id, SSet.comp_const]
    have := congrArg ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      Δ[0] ⟶ (Δ[1] : SSet.{0})) ≫ ·) (hH i)
    simpa [comp_lift_assoc, SSet.comp_const] using this
  rw [← yonedaEquiv_symm_loopEdge P hP', ← yonedaEquiv_symm_loopEdge Q hQ',
    pathArrow_eq_iff_cls_eq]
  have h := cls_comp_eq_of_square H (loopEdge P hP') (loopEdge Q hQ') (SSet.Edge.id z)
    (SSet.Edge.id z) (hP.trans (yonedaEquiv_symm_loopEdge P hP').symm)
    (hQ.trans (yonedaEquiv_symm_loopEdge Q hQ').symm) ((hH 0).trans yonedaEquiv_symm_id.symm)
    ((hH 1).trans yonedaEquiv_symm_id.symm)
  simpa using h

/-- A null homotopic loop bounds a triangle with the other sides constant. -/
theorem exists_triangle_of_pathArrow_eq_id (P : Δ[1] ⟶ K)
    (hP : ∀ i, intervalVertex i ≫ P = SSet.const z) (h : pathArrow P = HoArrow.id z) :
    ∃ U : Δ[2] ⟶ K, SSet.stdSimplex.δ 2 ≫ U = P ∧ SSet.stdSimplex.δ 0 ≫ U = SSet.const z ∧
      SSet.stdSimplex.δ 1 ≫ U = SSet.const z := by
  have hc : Canon.PathGroupoid.cls (loopEdge P hP) =
      Canon.PathGroupoid.cls (SSet.Edge.id z) := by
    rw [← pathArrow_eq_iff_cls_eq, yonedaEquiv_symm_loopEdge, yonedaEquiv_symm_id,
      pathArrow_const, h]
  obtain ⟨t⟩ := Canon.PathGroupoid.nonempty_compStruct
    (a := loopEdge P hP) (b := SSet.Edge.id z) (c := SSet.Edge.id z) (by simp [hc])
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, yonedaEquiv_symm_loopEdge]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, yonedaEquiv_symm_id]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, yonedaEquiv_symm_id]

variable {S T : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex T] (q : S ⟶ T) {s : S _⦋0⦌}
  {t : T _⦋0⦌} (ht : q.app (op ⦋0⦌) s = t)

/-- The loops at the image of `s` in the fibre, over `s`. -/
def loopsInFibre : loopsAt t ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T) :=
  hoPullback.map (SSet.const s) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, SSet.const_comp, ht]) (by simp)

/-- The map of loop spaces. -/
def loopsMap : loopsAt s ⟶ loopsAt t :=
  hoPullback.map (𝟙 _) (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp, ht])
    (by rw [Category.id_comp, SSet.const_comp, ht])

omit [SSet.KanComplex S] [SSet.KanComplex T] in
/-- The loops of the fibre over `s` lie over `s`. -/
theorem loopsInFibre_ι : loopsInFibre q ht ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) =
    SSet.const s :=
  (hoPullback.map_fst _ _ _ _ _).trans (SSet.comp_const _ _)

omit [SSet.KanComplex S] [SSet.KanComplex T] in
/-- The constant loop lies over `s`. -/
theorem ι_app_loopsInFibre :
    (hoPullback.fst q (SSet.const t : Δ[0] ⟶ T)).app (op ⦋0⦌)
      ((loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t)) = s :=
  (congrArg (fun f ↦ f.app (op ⦋0⦌) (constantLoop t)) (loopsInFibre_ι q ht)).trans
    (const_app_vertex _ _)

omit [SSet.KanComplex S] [SSet.KanComplex T] in
/-- The paths of the loops in the fibre are those of the loops. -/
theorem loopsInFibre_path : loopsInFibre q ht ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T) =
    hoPullback.path (SSet.const t : Δ[0] ⟶ T) (SSet.const t) := by
  refine (hoPullback.map_path _ _ _ _ _).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Loops of the fibre over null homotopic ones come from loops of loops.** -/
theorem exists_loopsInFibre_eq (P : Δ[1] ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T))
    (hP : ∀ i, intervalVertex i ≫ P =
      SSet.const ((loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t)))
    (h : pathArrow (P ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T)) = HoArrow.id s) :
    ∃ a : Δ[1] ⟶ loopsAt t, (∀ i, intervalVertex i ≫ a = SSet.const (constantLoop t)) ∧
      pathArrow (a ≫ loopsInFibre q ht) = pathArrow P := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback q (SSet.const t : Δ[0] ⟶ T)) := kanComplex_hoPullback _ _
  have : HomotopicalAlgebra.Fibration (hoPullback.fst q (SSet.const t : Δ[0] ⟶ T)) :=
    fibration_hoPullback_fst _ _
  have hι := ι_app_loopsInFibre q ht
  let z := (loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t)
  obtain ⟨U, hU₂, hU₀, hU₁⟩ := exists_triangle_of_pathArrow_eq_id
    (P ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T))
    (fun i ↦ by rw [← Category.assoc, hP, SSet.const_comp, hι]) h
  have hf : SSet.horn.IsCompatible (i := (1 : Fin 3))
      (fun j _ ↦ if j = 2 then P else SSet.const z) := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.const z = SSet.stdSimplex.δ (0 : Fin 2) ≫ P
    rw [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
    exact (hP 1).symm
  obtain ⟨τ, hτ, hτp⟩ := exists_lift_of_isCompatible (hoPullback.fst q (SSet.const t : Δ[0] ⟶ T))
    hf U (by
    intro j hj
    fin_cases j
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      exact ((SSet.const_comp _ _).trans (congrArg SSet.const hι)).trans hU₀.symm
    · exact absurd rfl hj
    · simp only [Fin.reduceFinMk, ↓reduceIte]
      exact hU₂.symm)
  let P' := SSet.stdSimplex.δ (1 : Fin 3) ≫ τ
  have hP'ι : P' ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) = SSet.const s := by
    rw [Category.assoc, hτp, hU₁]
  have hP' : ∀ i, intervalVertex i ≫ P' = SSet.const z := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const]
      have e : (SSet.stdSimplex.δ 1 : Δ[0] ⟶ (Δ[1] : SSet.{0})) ≫ SSet.stdSimplex.δ 1 =
          SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 2 :=
        (SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl).symm
      rw [reassoc_of% e, hτ 2 (by decide), if_pos rfl, SSet.stdSimplex.δ_one_eq_const]
      exact hP 0
    · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const]
      have e : (SSet.stdSimplex.δ 0 : Δ[0] ⟶ (Δ[1] : SSet.{0})) ≫ SSet.stdSimplex.δ 1 =
          SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 :=
        SSet.stdSimplex.{0}.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl
      rw [reassoc_of% e, hτ 0 (by decide), if_neg (by decide), SSet.comp_const]
  have hPP' : pathArrow P = pathArrow P' := by
    rw [← yonedaEquiv_symm_loopEdge P hP, ← yonedaEquiv_symm_loopEdge P' hP',
      pathArrow_eq_iff_cls_eq]
    have hface : ∀ (i : Fin 3) (R : Δ[1] ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)),
        SSet.stdSimplex.δ i ≫ τ = R →
        (hoPullback q (SSet.const t : Δ[0] ⟶ T)).δ i (SSet.yonedaEquiv τ) = SSet.yonedaEquiv R :=
          fun i R hR ↦ by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hR]
    simpa [z] using Canon.PathGroupoid.cls_comp (a := loopEdge P hP) (b := SSet.Edge.id z)
      (c := loopEdge P' hP')
      { simplex := SSet.yonedaEquiv τ
        d₂ := hface 2 P (hτ 2 (by decide))
        d₀ := (hface 0 _ (hτ 0 (by decide))).trans
          ((congrArg SSet.yonedaEquiv yonedaEquiv_symm_id.symm).trans (Equiv.apply_symm_apply _ _))
        d₁ := hface 1 P' rfl }
  have hend : ∀ i, pathSpace.incl (Δ[1] : SSet.{0}) i ≫
      uncurry (P' ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T)) = SSet.const t := fun i ↦ by
    rw [← pathSpace.comp_ev]
    fin_cases i
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (P' ≫ ·) (hoPullback.condition₀ _ _).symm).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hP'ι)).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const ht))
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (P' ≫ ·) (hoPullback.condition₁ _ _).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)
  let a := familyOfLoops t (uncurry (P' ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T))) hend
  refine ⟨a, fun i ↦ loops_hom_ext ?_, ?_⟩
  · rw [uncurry_familyOfLoops, uncurry_const_constantLoop, ← uncurry_natural_left,
      ← Category.assoc, hP',
      show (SSet.const z : Δ[0] ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)) =
        SSet.const (constantLoop t) ≫ loopsInFibre q ht from (SSet.const_comp _ _).symm,
      Category.assoc, loopsInFibre_path, uncurry_const_constantLoop]
  · rw [hPP']
    refine congrArg pathArrow (hoPullback.hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    · exact ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (loopsInFibre_ι q ht))).trans
        ((SSet.comp_const _ _).trans hP'ι.symm)
    · refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (loopsInFibre_path q ht))).trans ?_
      exact (hoPullback.mk_path _ _ _ _ _).trans (curry_uncurry _)

/-- **A loop of loops which is null homotopic in the fibre comes from one of `S`.** -/
theorem exists_loopsMap_eq (a : Δ[1] ⟶ loopsAt t)
    (ha : ∀ i, intervalVertex i ≫ a = SSet.const (constantLoop t))
    (h : pathArrow (a ≫ loopsInFibre q ht) =
      HoArrow.id ((loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t))) :
    ∃ b : Δ[1] ⟶ loopsAt s, (∀ i, intervalVertex i ≫ b = SSet.const (constantLoop s)) ∧
      pathArrow (b ≫ loopsMap q ht) = pathArrow a := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback q (SSet.const t : Δ[0] ⟶ T)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (loopsAt t) := kanComplex_hoPullback _ _
  let z := (loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t)
  obtain ⟨V, hV₂, hV₀, hV₁⟩ := exists_triangle_of_pathArrow_eq_id (a ≫ loopsInFibre q ht)
    (fun i ↦ by rw [← Category.assoc, ha, SSet.const_comp]) h
  let U : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T) := SSet.squareMap ≫ V
  have hbot : lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ U =
      a ≫ loopsInFibre q ht := by
    rw [← hV₂, ← Category.assoc]
    refine congrArg (· ≫ V) (SSet.yonedaEquiv.injective ?_)
    ext i
    fin_cases i <;> rfl
  have htop : lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ U =
      SSet.const z := by
    rw [← Category.assoc, SSet.lift_const_one_squareMap, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (const_app_vertex z (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
    rw [← hV₀]
    refine congrArg (V.app (op ⦋0⦌)) ?_
    ext i
    fin_cases i
    rfl
  have hside : ∀ i : Fin 2, lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
      (𝟙 (Δ[1] : SSet.{0})) ≫ U = SSet.const z := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← hV₁, ← Category.assoc]
      refine congrArg (· ≫ V) (SSet.yonedaEquiv.injective ?_)
      ext i
      fin_cases i <;> rfl
    · rw [← hV₀, ← Category.assoc]
      refine congrArg (· ≫ V) (SSet.yonedaEquiv.injective ?_)
      ext i
      fin_cases i <;> rfl
  -- the prism of the paths
  let C : Δ[1] ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ T :=
    uncurry (U ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T))
  have hC : ∀ {A : SSet.{0}} (u : A ⟶ Δ[1]) (k : A ⟶ Δ[1] ⊗ Δ[1])
      {R : A ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)},
      k ≫ U = R → lift u k ≫ C = lift u (𝟙 A) ≫
        uncurry (R ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T)) := by
    intro A u k R hR
    rw [← hR, Category.assoc, uncurry_natural_left, lift_whiskerLeft_assoc, Category.id_comp]
  have hz : ∀ {A : SSet.{0}}, uncurry ((SSet.const z : A ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)) ≫
      hoPullback.path q (SSet.const t : Δ[0] ⟶ T)) = SSet.const t := by
    intro A
    rw [show (SSet.const z : A ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)) =
        SSet.const (constantLoop t) ≫ loopsInFibre q ht
      from (SSet.const_comp _ _).symm, Category.assoc, loopsInFibre_path,
      uncurry_const_constantLoop]
  have hCz : ∀ {A : SSet.{0}} (u : A ⟶ Δ[1]) (k : A ⟶ Δ[1] ⊗ Δ[1]),
      k ≫ U = SSet.const z → lift u k ≫ C = SSet.const t := fun u k hk ↦ by
    rw [hC u k hk, hz, SSet.comp_const]
  have hCe : ∀ (e : Fin 2) {A : SSet.{0}} (u w : A ⟶ Δ[1]),
      lift u (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) w) ≫ C = SSet.const t :=
    fun e A u w ↦ hCz u _ (by
      rw [show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) w = w ≫ lift
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) (𝟙 _) by simp [SSet.comp_const],
        Category.assoc, hside, SSet.comp_const])
  have hCw : ∀ {A : SSet.{0}} (u x : A ⟶ Δ[1]),
      lift u (lift x (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))) ≫ C = SSet.const t :=
    fun u x ↦ hCz u _ (by
      rw [show lift x (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = x ≫ lift (𝟙 _)
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) by simp [SSet.comp_const],
        Category.assoc, htop, SSet.comp_const])
  have hC₁ : ∀ {A : SSet.{0}} (k : A ⟶ Δ[1] ⊗ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) k ≫ C = SSet.const t := fun k ↦ by
    rw [hC _ _ rfl, ← pathSpace.incl, ← pathSpace.comp_ev, Category.assoc]
    exact (congrArg (_ ≫ ·) (hoPullback.condition₁ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _))
  have hC₀ : ∀ {A : SSet.{0}} (k : A ⟶ Δ[1] ⊗ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) k ≫ C =
        k ≫ U ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) ≫ q := fun k ↦ by
    rw [hC _ _ rfl, ← pathSpace.incl, ← pathSpace.comp_ev, Category.assoc]
    exact (congrArg (_ ≫ ·) (hoPullback.condition₀ _ _).symm).trans (Category.assoc _ _ _)
  clear_value C
  clear_value U
  -- the loop of loops of `S`
  have hι := ι_app_loopsInFibre q ht
  have hbs : ∀ (e : Fin 2), lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ U ≫
        hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) =
        SSet.const s := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← Category.assoc, hbot, Category.assoc, loopsInFibre_ι, SSet.comp_const]
    · rw [← Category.assoc, htop, SSet.const_comp, hι]
  let B : Δ[1] ⊗ Δ[1] ⟶ S :=
    lift (snd _ _) (fst _ _) ≫ U ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T)
  have hB : ∀ i, pathSpace.incl (Δ[1] : SSet.{0}) i ≫ B = SSet.const s := fun i ↦ by
    rw [show pathSpace.incl (Δ[1] : SSet.{0}) i ≫ B = (pathSpace.incl (Δ[1] : SSet.{0}) i ≫
      lift (snd _ _) (fst _ _)) ≫ U ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) from
        (Category.assoc _ _ _).symm, comp_lift, pathSpace.incl, lift_fst, lift_snd]
    exact hbs i
  let b := familyOfLoops s B hB
  refine ⟨b, fun i ↦ loops_hom_ext ?_, ?_⟩
  · rw [uncurry_familyOfLoops, uncurry_const_constantLoop]
    have : (Δ[1] : SSet.{0}) ◁ intervalVertex i ≫ lift (snd _ _) (fst _ _) = fst _ _ ≫ lift
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := by
      ext : 1 <;> simp [intervalVertex, SSet.comp_const]
    rw [reassoc_of% this, ← Category.assoc (lift _ _), hside, SSet.const_comp, hι,
      SSet.comp_const]
  -- both are homotopic to the diagonal
  let A₂ : SSet.{0} := (Δ[1] : SSet.{0}) ⊗ Δ[1]
  let r : (Δ[1] : SSet.{0}) ⊗ A₂ ⟶ Δ[1] := fst _ _
  let x : (Δ[1] : SSet.{0}) ⊗ A₂ ⟶ Δ[1] := snd _ _ ≫ fst _ _
  let m : (Δ[1] : SSet.{0}) ⊗ A₂ ⟶ Δ[1] :=
    lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin
  let G₁ := lift r (lift x m) ≫ C
  let G₂ := lift m (lift x r) ≫ C
  have hm : ∀ {A : SSet.{0}} (k : A ⟶ Δ[1] ⊗ A₂), k ≫ m =
      lift (k ≫ fst _ _) (k ≫ snd _ _ ≫ snd _ _) ≫ intervalMin := fun k ↦
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ intervalMin) (comp_lift _ _ _))
  have he : ∀ {A : SSet.{0}} (k : A ⟶ Δ[1] ⊗ A₂),
      k ≫ G₁ = lift (k ≫ fst _ _) (lift (k ≫ snd _ _ ≫ fst _ _) (k ≫ m)) ≫ C ∧
      k ≫ G₂ = lift (k ≫ m) (lift (k ≫ snd _ _ ≫ fst _ _) (k ≫ fst _ _)) ≫ C := fun k ↦
    ⟨(Category.assoc _ _ _).symm.trans (congrArg (· ≫ C)
      ((comp_lift _ _ _).trans (congrArg (lift _) (comp_lift _ _ _)))),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ C)
      ((comp_lift _ _ _).trans (congrArg (lift _) (comp_lift _ _ _))))⟩
  have hcorner : ∀ {A : SSet.{0}} (f : A ⟶ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (lift f (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ C = SSet.const t := fun f ↦ by
    rw [hC₀, show lift f (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) = f ≫ lift (𝟙 _)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) by simp [SSet.comp_const], Category.assoc,
      reassoc_of% hbs 0, SSet.const_comp, ht, SSet.comp_const]
  have hend₁ : ∀ i, pathSpace.incl A₂ i ≫ G₁ = SSet.const t := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [(he _).1, hm]
      simp only [pathSpace.incl, lift_fst, lift_snd_assoc, Category.id_comp,
        lift_const_zero_left_intervalMin]
      exact hcorner _
    · rw [(he _).1]
      simp only [pathSpace.incl, lift_fst]
      exact hC₁ _
  have hend₂ : ∀ i, pathSpace.incl A₂ i ≫ G₂ = SSet.const t := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [(he _).2, hm]
      simp only [pathSpace.incl, lift_fst, lift_snd_assoc, Category.id_comp,
        lift_const_zero_left_intervalMin]
      exact hcorner _
    · rw [(he _).2]
      simp only [pathSpace.incl, lift_fst]
      exact hCw _ _
  let D : Δ[1] ⊗ (Δ[1] : SSet.{0}) ⟶ T := lift (fst _ _) (lift (snd _ _) (fst _ _)) ≫ C
  have hD : ∀ i, pathSpace.incl (Δ[1] : SSet.{0}) i ≫ D = SSet.const t := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      simp only [D, pathSpace.incl, comp_lift_assoc, comp_lift, lift_fst, lift_snd]
    · exact hcorner _
    · exact hC₁ _
  have hk : ∀ (k : (Δ[1] : SSet.{0}) ⟶ A₂),
      (Δ[1] : SSet.{0}) ◁ k ≫ fst _ A₂ = fst _ _ ∧
        (Δ[1] : SSet.{0}) ◁ k ≫ snd _ A₂ = snd _ _ ≫ k :=
    fun k ↦ ⟨whiskerLeft_fst _ _, whiskerLeft_snd _ _⟩
  have hxe : ∀ (e : Fin 2), (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) (𝟙 _) :
      (Δ[1] : SSet.{0}) ⟶ A₂) ≫ familyOfLoops t G₁ hend₁ = SSet.const (constantLoop t) ∧
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) (𝟙 _) :
      (Δ[1] : SSet.{0}) ⟶ A₂) ≫ familyOfLoops t G₂ hend₂ = SSet.const (constantLoop t) :=
    fun e ↦ by
    constructor <;> refine loops_hom_ext ?_ <;>
      rw [uncurry_familyOfLoops, uncurry_const_constantLoop]
    · rw [(he _).1, ← Category.assoc _ (snd _ _), (hk _).2, Category.assoc, lift_fst,
        SSet.comp_const]
      exact hCe e _ _
    · rw [(he _).2, ← Category.assoc _ (snd _ _), (hk _).2, Category.assoc, lift_fst,
        SSet.comp_const]
      exact hCe e _ _
  have hleft : pathArrow a = pathArrow (familyOfLoops t D hD) := by
    refine pathArrow_eq_of_square (z := constantLoop t) (familyOfLoops t G₁ hend₁) ?_ ?_
      fun e ↦ (hxe e).1
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, (he _).1, hm]
      rw [(hk _).1, ← Category.assoc _ (snd _ _) (fst _ _), ← Category.assoc _ (snd _ _) (snd _ _),
        (hk _).2, Category.assoc, Category.assoc, lift_fst, lift_snd, Category.comp_id,
        SSet.comp_const, lift_const_zero_intervalMin]
      rw [show lift (snd _ _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
          snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}) ≫ lift (𝟙 _)
            (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) by simp [SSet.comp_const],
        hC _ _ (Category.assoc _ _ _ |>.trans (congrArg (_ ≫ ·) hbot)), Category.assoc,
        Category.assoc, loopsInFibre_path, uncurry_natural_left, lift_whiskerLeft_assoc,
        Category.id_comp, lift_fst_snd, Category.id_comp]
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, (he _).1, hm]
      rw [(hk _).1, ← Category.assoc _ (snd _ _) (fst _ _), ← Category.assoc _ (snd _ _) (snd _ _),
        (hk _).2, Category.assoc, Category.assoc, lift_fst, lift_snd, Category.comp_id,
        SSet.comp_const, lift_const_one_intervalMin]
      exact ((congrArg uncurry (hoPullback.mk_path _ _ _ _ _)).trans (uncurry_curry _)).symm
  have hright : pathArrow (b ≫ loopsMap q ht) = pathArrow (familyOfLoops t D hD) := by
    refine pathArrow_eq_of_square (z := constantLoop t) (familyOfLoops t G₂ hend₂) ?_ ?_
      fun e ↦ (hxe e).2
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, (he _).2, hm]
      rw [(hk _).1, ← Category.assoc _ (snd _ _) (fst _ _), ← Category.assoc _ (snd _ _) (snd _ _),
        (hk _).2, Category.assoc, Category.assoc, lift_fst, lift_snd, Category.comp_id,
        SSet.comp_const, lift_const_zero_intervalMin]
      rw [hC₀, loopsMap, Category.assoc, hoPullback.map_path, ← Category.assoc b]
      rw [show b ≫ hoPullback.path _ _ = curry B from hoPullback.mk_path _ _ _ _ _,
        uncurry_natural_right, uncurry_curry]
      simp [B]
    · refine loops_hom_ext ?_
      rw [uncurry_familyOfLoops, (he _).2, hm]
      rw [(hk _).1, ← Category.assoc _ (snd _ _) (fst _ _), ← Category.assoc _ (snd _ _) (snd _ _),
        (hk _).2, Category.assoc, Category.assoc, lift_fst, lift_snd, Category.comp_id,
        SSet.comp_const, lift_const_one_intervalMin]
      exact ((congrArg uncurry (hoPullback.mk_path _ _ _ _ _)).trans (uncurry_curry _)).symm
  rw [hright, hleft]

/-- **Loops of loops of `S` are null homotopic in the fibre.** -/
theorem pathArrow_loopsMap_loopsInFibre (b : Δ[1] ⟶ loopsAt s)
    (hb : ∀ i, intervalVertex i ≫ b = SSet.const (constantLoop s)) :
    pathArrow (b ≫ loopsMap q ht ≫ loopsInFibre q ht) =
      HoArrow.id ((loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback q (SSet.const t : Δ[0] ⟶ T)) := kanComplex_hoPullback _ _
  let z := (loopsInFibre q ht).app (op ⦋0⦌) (constantLoop t)
  let A₂ : SSet.{0} := (Δ[1] : SSet.{0}) ⊗ Δ[1]
  let β := uncurry (b ≫ hoPullback.path _ _)
  have hβ : ∀ (e : Fin 2) {A : SSet.{0}} (x : A ⟶ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) x ≫ β = SSet.const s := fun e A x ↦ by
    rw [show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) x = x ≫ pathSpace.incl _ e by
      simp [pathSpace.incl, SSet.comp_const], Category.assoc, ← pathSpace.comp_ev, Category.assoc]
    fin_cases e
    · refine (congrArg (x ≫ ·) (congrArg (b ≫ ·) (hoPullback.condition₀ _ _).symm)).trans ?_
      simp [SSet.comp_const]
    · refine (congrArg (x ≫ ·) (congrArg (b ≫ ·) (hoPullback.condition₁ _ _).symm)).trans ?_
      simp [SSet.comp_const]
  have hβx : ∀ (e : Fin 2) {A : SSet.{0}} (w : A ⟶ Δ[1]),
      lift w (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ β = SSet.const s := fun e A w ↦ by
    rw [show lift w (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) =
      lift w (SSet.stdSimplex.isTerminalObj₀.from A) ≫ (Δ[1] : SSet.{0}) ◁ intervalVertex e by
        simp [intervalVertex, SSet.comp_const], Category.assoc, ← uncurry_natural_left,
      ← Category.assoc (intervalVertex e), hb, uncurry_const_constantLoop, SSet.comp_const]
  let M : (Δ[1] : SSet.{0}) ⊗ A₂ ⟶ Δ[1] :=
    lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMax
  let f : A₂ ⟶ S := lift (snd _ _) (fst _ _) ≫ β
  let G : Δ[1] ⊗ A₂ ⟶ T := lift M (snd _ _ ≫ fst _ _) ≫ β ≫ q
  have hmax₀ : ∀ {A : SSet.{0}} (g : A ⟶ Δ[1]),
      lift g (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMax = g := fun g ↦ by
    simpa [comp_lift_assoc, SSet.comp_const] using
      congrArg (g ≫ ·) lift_id_const_zero_intervalMax
  have hmax₁ : ∀ {A : SSet.{0}} (g : A ⟶ Δ[1]),
      lift g (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ intervalMax =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := fun g ↦ by
    simpa [comp_lift_assoc, SSet.comp_const] using
      congrArg (g ≫ ·) lift_id_const_one_intervalMax
  have hmax₀' : ∀ {A : SSet.{0}} (g : A ⟶ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) g ≫ intervalMax = g := fun g ↦ by
    simpa [comp_lift_assoc, SSet.comp_const] using
      congrArg (g ≫ ·) lift_const_zero_id_intervalMax
  have hmax₁' : ∀ {A : SSet.{0}} (g : A ⟶ Δ[1]),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) g ≫ intervalMax =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := fun g ↦ by
    simpa [comp_lift_assoc, SSet.comp_const] using
      congrArg (g ≫ ·) lift_const_one_id_intervalMax
  have hG₀ : pathSpace.incl A₂ 0 ≫ G = f ≫ q := by
    simp only [G, M, f, comp_lift_assoc, Category.assoc, lift_fst, lift_snd_assoc,
      Category.id_comp, pathSpace.incl, hmax₀']
  have hG₁ : pathSpace.incl A₂ 1 ≫ G = SSet.const t := by
    simp only [G, M, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, pathSpace.incl,
      hmax₁', reassoc_of% hβ 1, SSet.const_comp, ht]
  let H : A₂ ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T) :=
    hoPullback.mk f (SSet.stdSimplex.isTerminalObj₀.from _) (curry G)
    (by rw [pathSpace.comp_ev, uncurry_curry, hG₀])
    (by rw [pathSpace.comp_ev, uncurry_curry, hG₁, SSet.comp_const])
  have hH : ∀ {A : SSet.{0}} (k : A ⟶ A₂) (R : A ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)),
      k ≫ f = R ≫ hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) →
      Δ[1] ◁ k ≫ G = uncurry (R ≫ hoPullback.path q (SSet.const t : Δ[0] ⟶ T)) → k ≫ H = R := by
    intro A k R h₁ h₂
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (hoPullback.mk_fst ..)).trans h₁)
    · refine (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (hoPullback.mk_path ..)).trans ?_)
      exact uncurry_injective ((uncurry_natural_left _ _).trans (uncurry_curry G ▸ h₂))
  have hzι : (SSet.const z : (Δ[1] : SSet.{0}) ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)) ≫
      hoPullback.fst q (SSet.const t : Δ[0] ⟶ T) = SSet.const s :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ι_app_loopsInFibre q ht))
  have hzp : uncurry ((SSet.const z : (Δ[1] : SSet.{0}) ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)) ≫
      hoPullback.path q (SSet.const t : Δ[0] ⟶ T)) = SSet.const t := by
    rw [show (SSet.const z : (Δ[1] : SSet.{0}) ⟶ hoPullback q (SSet.const t : Δ[0] ⟶ T)) =
        SSet.const (constantLoop t) ≫
      loopsInFibre q ht from (SSet.const_comp _ _).symm, Category.assoc, loopsInFibre_path,
      uncurry_const_constantLoop]
  rw [← pathArrow_const z]
  refine pathArrow_eq_of_square (z := z) H ?_ ?_ fun e ↦ ?_
  · refine hH _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc]
      refine Eq.trans ?_ (congrArg (b ≫ ·) (congrArg (loopsMap q ht ≫ ·)
        (loopsInFibre_ι q ht).symm))
      simp only [f, comp_lift_assoc, lift_fst, lift_snd, SSet.comp_const, hβ]
    · rw [Category.assoc, Category.assoc, loopsInFibre_path, loopsMap, hoPullback.map_path,
        ← Category.assoc b, uncurry_natural_right]
      simp only [G, M, comp_lift_assoc, lift_fst, lift_snd, whiskerLeft_fst,
        whiskerLeft_snd_assoc, Category.comp_id, Category.id_comp, SSet.comp_const, hmax₀,
        lift_fst_snd, β]
  · refine hH _ _ ?_ ?_
    · rw [hzι]
      simp only [f, comp_lift_assoc, lift_fst, lift_snd, hβ]
    · rw [hzp]
      simp only [G, M, comp_lift_assoc, lift_fst, lift_snd, whiskerLeft_fst,
        whiskerLeft_snd_assoc, Category.comp_id, SSet.comp_const, hmax₁, reassoc_of% hβ 1,
        SSet.const_comp, ht]
  · refine hH _ _ ?_ ?_
    · rw [hzι]
      simp only [f, comp_lift_assoc, lift_fst, lift_snd, hβx]
    · rw [hzp]
      simp only [G, M, comp_lift_assoc, lift_fst, lift_snd, whiskerLeft_fst,
        whiskerLeft_snd_assoc, Category.comp_id, SSet.comp_const, reassoc_of% hβx e,
        SSet.const_comp, ht]

end FusionFieldTheory
