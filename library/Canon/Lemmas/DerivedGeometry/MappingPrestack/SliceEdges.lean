import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The edge of an arrow out of a point

A vertex of the slice of `S` under a point `s` gives an edge out of `s`, and an edge of the slice
gives a triangle in every category to which `S` maps.

## Main definitions and results

* `InfinityCat.LeftLocalization.sliceEdge`: the edge of an arrow out of `s`.
* `InfinityCat.LeftLocalization.homEquiv_sliceEdge_comp`: the triangle.
* `InfinityCat.LeftLocalization.exists_sliceEdge_eq`: every edge out of `s` is one of them.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S X : SSet.{u}} {s : S _⦋0⦌}

/-- Evaluation of the arrows out of `s`. -/
def sliceEval (s : S _⦋0⦌) : Δ[1] ⊗ slice s ⟶ S :=
  MonoidalClosed.uncurry (pullback.snd _ _)

/-- The start of an arrow out of `s` is `s`. -/
theorem endIncl_zero_sliceEval (s : S _⦋0⦌) : endIncl 0 (slice s) ≫ sliceEval s = SSet.const s := by
  have e : endIncl 0 (slice s) ≫ sliceEval s = pullback.snd _ _ ≫ arrowSource S := by
    dsimp only [arrowSource, SSet.evalAt]
    rw [sliceEval, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
      comp_lift_assoc, SSet.comp_const, Category.comp_id]
    rfl
  rw [e, ← pullback.condition, SSet.comp_const]

/-- The end of an arrow out of `s`. -/
theorem endIncl_one_sliceEval (s : S _⦋0⦌) : endIncl 1 (slice s) ≫ sliceEval s = sliceEnd s := by
  dsimp only [sliceEnd, arrowTarget, SSet.evalAt]
  rw [sliceEval, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
    comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- Evaluation commutes with maps of slices. -/
theorem sliceMap_sliceEval (p : X ⟶ S) (x : X _⦋0⦌) :
    (Δ[1] ◁ sliceMap p x) ≫ sliceEval (p.app _ x) = sliceEval x ≫ p := by
  rw [sliceEval, sliceEval, ← MonoidalClosed.uncurry_natural_left, sliceMap, pullback.lift_snd,
    MonoidalClosed.uncurry_natural_right]

/-- A simplex of the cylinder on the slice, from its coordinates. -/
abbrev cyl {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj n) (z : (slice s).obj n) :
    (Δ[1] ⊗ slice s : SSet.{u}).obj n :=
  (t, z)

/-- The nondegenerate edge of `Δ[1]`. -/
abbrev arrow : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  SSet.yonedaEquiv (𝟙 Δ[1])

/-- The start of the arrow. -/
theorem δ_one_arrow : (Δ[1] : SSet.{u}).δ 1 arrow = SSet.stdSimplex.obj₀Equiv.symm 0 := by
  refine SSet.stdSimplex.objEquiv.injective ?_
  decide

/-- The end of the arrow. -/
theorem δ_zero_arrow : (Δ[1] : SSet.{u}).δ 0 arrow = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  refine SSet.stdSimplex.objEquiv.injective ?_
  decide

/-- The value of the evaluation at the start. -/
theorem sliceEval_app_zero (z : (slice s) _⦋0⦌) :
    (sliceEval s).app _ (cyl (SSet.stdSimplex.obj₀Equiv.symm 0) z) = s := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (endIncl_zero_sliceEval s) (op ⦋0⦌)) z
  have e : ∀ {Y : SSet.{u}} (y : Y _⦋0⦌) (a : (slice s) _⦋0⦌),
      (SSet.const y : slice s ⟶ Y).app _ a = y := fun {Y} y a ↦ by
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  refine Eq.trans ?_ (h.trans (e s z))
  exact congrArg ((sliceEval s).app _) (Prod.ext (e _ z).symm rfl)

/-- The value of the evaluation at the end. -/
theorem sliceEval_app_one (z : (slice s) _⦋0⦌) :
    (sliceEval s).app _ (cyl (SSet.stdSimplex.obj₀Equiv.symm 1) z) = (sliceEnd s).app _ z := by
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app (endIncl_one_sliceEval s) (op ⦋0⦌)) z)
  refine congrArg ((sliceEval s).app _) (Prod.ext ?_ rfl)
  change _ = (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- An edge of `S` from a simplex of the cylinder on the slice. -/
theorem δ_sliceEval {n : ℕ} (i : Fin (n + 2)) (t : (Δ[1] : SSet.{u}) _⦋n + 1⦌)
    (z : (slice s) _⦋n + 1⦌) :
    S.δ i ((sliceEval s).app _ (cyl t z)) =
      (sliceEval s).app _ (cyl ((Δ[1] : SSet.{u}).δ i t) ((slice s).δ i z)) :=
  (NatTrans.naturality_apply (sliceEval s) (SimplexCategory.δ i).op (cyl t z)).symm

/-- The edge of an arrow out of `s`. -/
def sliceEdge (a : (slice s) _⦋0⦌) : SSet.Edge s ((sliceEnd s).app _ a) :=
  SSet.Edge.mk ((sliceEval s).app _ (cyl arrow ((slice s).σ 0 a)))
    (by rw [δ_sliceEval, δ_one_arrow, SSet.δ_comp_σ_succ'_apply (by rfl), sliceEval_app_zero])
    (by rw [δ_sliceEval, δ_zero_arrow, SSet.δ_comp_σ_self'_apply (by rfl), sliceEval_app_one])

/-- The edge of an arrow is sent to that of its image. -/
theorem map_sliceEdge_edge (p : X ⟶ S) (x : X _⦋0⦌) (a : (slice x) _⦋0⦌) :
    ((sliceEdge a).map p).edge = (sliceEdge ((sliceMap p x).app _ a)).edge := by
  refine Eq.trans ?_
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (sliceMap_sliceEval p x) (op ⦋1⦌))
      (cyl arrow ((slice x).σ 0 a))).symm.trans ?_)
  · rfl
  · refine congrArg ((sliceEval (p.app _ x)).app _) (Prod.ext rfl ?_)
    exact NatTrans.naturality_apply (sliceMap p x) (SimplexCategory.σ (0 : Fin 1)).op a

/-- The diagonal of the square of an edge of the slice. -/
def sliceDiagonal {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) :
    SSet.Edge s ((sliceEnd s).app _ b) :=
  SSet.Edge.mk ((sliceEval s).app _ (cyl arrow e.edge))
    (by rw [δ_sliceEval, δ_one_arrow, e.src_eq, sliceEval_app_zero])
    (by rw [δ_sliceEval, δ_zero_arrow, e.tgt_eq, sliceEval_app_one])

/-- The upper triangle of the square of an edge of the slice. -/
theorem nonempty_compStruct_upper {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) :
    Nonempty (SSet.Edge.CompStruct (sliceEdge a) (e.map (sliceEnd s)) (sliceDiagonal e)) := by
  refine ⟨SSet.Edge.CompStruct.mk
    ((sliceEval s).app _ (cyl ((Δ[1] : SSet.{u}).σ 1 arrow) ((slice s).σ 0 e.edge))) ?_ ?_ ?_⟩
  · rw [δ_sliceEval, SSet.δ_comp_σ_succ'_apply (by rfl)]
    refine congrArg ((sliceEval s).app _) (Prod.ext rfl ?_)
    refine Eq.trans ?_ (congrArg ((slice s).σ 0) e.src_eq)
    exact SSet.δ_comp_σ_of_gt_apply (S := slice s) (i := 1) (j := 0) (by decide) e.edge
  · rw [SSet.Edge.map_edge]
    refine (δ_sliceEval _ _ _).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (endIncl_one_sliceEval s) (op ⦋1⦌)) e.edge)
    refine congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    · exact SSet.δ_comp_σ_self'_apply (by rfl) _
  · rw [δ_sliceEval]
    refine congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_)
    · exact SSet.δ_comp_σ_self'_apply (by rfl) _
    · exact SSet.δ_comp_σ_succ'_apply (by rfl) _

/-- The lower triangle of the square of an edge of the slice. -/
theorem nonempty_compStruct_lower {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) :
    Nonempty (SSet.Edge.CompStruct (SSet.Edge.id s) (sliceEdge b) (sliceDiagonal e)) := by
  refine ⟨SSet.Edge.CompStruct.mk
    ((sliceEval s).app _ (cyl ((Δ[1] : SSet.{u}).σ 0 arrow) ((slice s).σ 1 e.edge))) ?_ ?_ ?_⟩
  · rw [δ_sliceEval, SSet.Edge.id_edge]
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (endIncl_zero_sliceEval s) (op ⦋1⦌)) e.edge).trans ?_)
    · refine congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_)
      · exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
      · exact SSet.δ_comp_σ_succ'_apply (by rfl) _
    · exact congrArg (fun g ↦ S.map g s) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  · refine (δ_sliceEval _ _ _).trans ?_
    refine congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_)
    · exact SSet.δ_comp_σ_self'_apply (by rfl) _
    · refine Eq.trans ?_ (congrArg ((slice s).σ 0) e.tgt_eq)
      exact SSet.δ_comp_σ_of_le_apply (S := slice s) (i := 0) (j := 0) (by decide) e.edge
  · rw [δ_sliceEval]
    refine congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_)
    · exact SSet.δ_comp_σ_succ'_apply (by rfl) _
    · exact SSet.δ_comp_σ_self'_apply (by rfl) _

/-- **The triangle of an edge of the slice**, in a category to which `S` maps. -/
theorem homEquiv_sliceEdge_comp {C : Type w} [Category.{v} C] {S : SSet.{max w v}} {s : S _⦋0⦌}
    (F : S ⟶ nerve C)
    {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) :
    nerve.homEquiv ((sliceEdge a).map F) ≫ nerve.homEquiv ((e.map (sliceEnd s)).map F) =
      nerve.homEquiv ((sliceEdge b).map F) := by
  obtain ⟨h₁⟩ := nonempty_compStruct_upper e
  obtain ⟨h₂⟩ := nonempty_compStruct_lower e
  rw [nerve.homEquiv_comp (h₁.map F), ← nerve.homEquiv_comp (h₂.map F)]
  have hid : (SSet.Edge.id s).map F = SSet.Edge.id (F.app _ s) :=
    SSet.Edge.ext (NatTrans.naturality_apply F (SimplexCategory.σ 0).op s)
  rw [hid]
  exact (congrArg (· ≫ _) (nerve.homEquiv_id _)).trans (Category.id_comp _)

/-- Every edge out of `s` is the edge of an arrow out of `s`. -/
theorem exists_sliceEdge_eq {t : S _⦋0⦌} (e : SSet.Edge s t) :
    ∃ a : (slice s) _⦋0⦌, (sliceEnd s).app _ a = t ∧ (sliceEdge a).edge = e.edge := by
  let f : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have hf : endIncl 0 _ ≫ f = SSet.const s := by
    rw [lift_fst_assoc, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [← InfinityCat.δ_one_yonedaEquiv, Equiv.apply_symm_apply, e.src_eq]
  let l : (Δ[0] : SSet.{u}) ⟶ slice s := pullback.lift (𝟙 _) (MonoidalClosed.curry f) (by
    rw [Category.id_comp, ← hf]
    dsimp only [arrowSource, SSet.evalAt]
    rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
    conv_lhs => rw [← MonoidalClosed.uncurry_curry f]
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp])
  have hl : (Δ[1] ◁ l) ≫ sliceEval s = f := by
    rw [sliceEval, ← MonoidalClosed.uncurry_natural_left, pullback.lift_snd,
      MonoidalClosed.uncurry_curry]
  let a : (slice s) _⦋0⦌ := SSet.yonedaEquiv l
  refine ⟨a, ?_, ?_⟩
  · rw [← sliceEval_app_one a, ← e.tgt_eq, ← (SSet.yonedaEquiv).apply_symm_apply e.edge,
      InfinityCat.δ_zero_yonedaEquiv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌))
      ((SSet.stdSimplex.obj₀Equiv.symm 1, SSet.yonedaEquiv (𝟙 Δ[0])) :
        ((Δ[1] : SSet.{u}) ⊗ Δ[0] : SSet.{u}) _⦋0⦌)
  · have hσ : (slice s).σ 0 a = l.app _ ((Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))) :=
      (NatTrans.naturality_apply l (SimplexCategory.σ 0).op _).symm
    change (sliceEval s).app _ (cyl arrow ((slice s).σ 0 a)) = _
    rw [hσ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌))
      ((arrow, (Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))) :
        ((Δ[1] : SSet.{u}) ⊗ Δ[0] : SSet.{u}) _⦋1⦌)).trans (SSet.yonedaEquiv.apply_symm_apply e.edge)

end InfinityCat.LeftLocalization
