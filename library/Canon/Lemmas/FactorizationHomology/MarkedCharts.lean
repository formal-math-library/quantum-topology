/-
The map that forgets marked points, the edges of charts and the simplices of surfaces that lift to
marked surfaces.
-/
import Canon.Lemmas.FactorizationHomology.MarkedLift
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate

/-!
# Marked surfaces over surfaces

* `Mkd2Op.forgetMarks_comp_proj`: forgetting the marks keeps the map to pointed finite sets.
* `Mkd2Op.chartEdge_id`: the identity chart gives the degenerate edge of the marked plane.
* `Mkd2Op.exists_isFirstMarkedLift_singleHom_iff`: an embedding of the plane in itself lifts to
  the marked plane exactly when it fixes the origin.
* `Mkd2Op.IsFirstMarkedLiftUpTo.unique`: a simplex has one lift with given marks at most.
* `Mkd2Op.isFirstMarkedLiftUpTo_three_iff`: with the plane marked at all vertices this is a lift
  with the first plane marked.
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Mkd2Op

open MarkedPointSurface

/-- Forgetting the marks keeps the map to pointed finite sets. -/
theorem forgetMarks_comp_proj :
    forgetMarks.{u} ≫ (Mfld2Op.{u} false).2 = (Mkd2Op.{u}).2 := by
  ext d S
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.comp_id _).trans (Category.id_comp _)).symm
  funext a
  have key : ∀ (X Y : Families.{u}) (a : Fin X.1) (c : Fam.Component X Y a),
      Sum.elim (fun _ => none) (fun p => some p.1)
          (mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
            (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
            forgetMarksFunctor c) =
        (Sum.elim (fun _ => none) (fun p => some p.1) c : Option (Fin Y.1)) := fun X Y a c => by
    rcases c with c | ⟨b, g⟩ <;> rfl
  exact key _ _ a _

/-- The identity chart of the plane gives the degenerate edge of the marked plane. -/
theorem chartEdge_id :
    chartEdge (𝟙 (Surface.plane.{u} false)) = (Mkd2Op.{u}).1.σ 0 (vertex markedPlane) := by
  refine Subtype.ext (Eq.trans (congrArg OperadicNerve.edge ?_)
    (OperadicNerve.σ_zero_vertex (Fam.singleObj _ _ markedPlane.{u})).symm)
  exact Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rfl)

/-- A simplex has at most one lift with the first plane marked before a given vertex. -/
theorem IsFirstMarkedLiftUpTo.unique {n : ℕ} {x x' : (Mkd2Op.{u}).1 _⦋2⦌}
    {y : (Mfld2Op.{u} false).1 _⦋2⦌} (h : IsFirstMarkedLiftUpTo n x y)
    (h' : IsFirstMarkedLiftUpTo n x' y) : x = x' := by
  refine Subtype.ext (@CoherentNerve.eq_of_comp_eq _ _ _ _ _ _ _ _ _ _
    (fun A B => mono_toSSet_map_famFunctor A B) _ _ (funext fun i => ?_) (h.1.trans h'.1.symm))
  obtain ⟨⟨i⟩⟩ := i
  have e := congrArg (fun z : (OperadicNerve (Surface.forget.{u} false)
    (Surface.continuous_comp.{u} false)) _⦋2⦌ => z.obj ⟨⟨i⟩⟩) (h.1.trans h'.1.symm)
  have key : ∀ {A B : Families.{u}} {G : ℕ → MarkedPointSurface.{u}}, A.1 = B.1 →
      (∀ a, A.2 a = G a.val) → (∀ b, B.2 b = G b.val) → A = B := by
    rintro ⟨k, A⟩ ⟨k', B⟩ G (rfl : k = k') hA hB
    obtain rfl : A = B := funext fun a => (hA a).trans (hB a).symm
    rfl
  exact key (congrArg (fun z : SurfaceFamilies.{u} => z.1) e)
    (G := fun a => if a = 0 ∧ i.val < n then markedPlane else plane)
    (h.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)) (h'.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i))

/-- A lift with the plane marked at all three vertices is a lift with the first plane marked. -/
theorem isFirstMarkedLiftUpTo_three_iff (x : (Mkd2Op.{u}).1 _⦋2⦌)
    (y : (Mfld2Op.{u} false).1 _⦋2⦌) : IsFirstMarkedLiftUpTo 3 x y ↔ IsFirstMarkedLift x y :=
  ⟨fun h => ⟨h.1, fun v i => (h.2.1 v i).trans (if_congr
      (and_iff_left (v.toOrderHom 0).isLt) rfl rfl), fun v => h.2.2 v (v.toOrderHom 0).isLt⟩,
    fun h => ⟨h.1, fun v i => (h.2.1 v i).trans (if_congr
      (and_iff_left (v.toOrderHom 0).isLt).symm rfl rfl), fun v _ => h.2.2 v⟩⟩

/-- The marked surfaces of a lift of an embedding of the plane in itself: the embedding fixes the
origin. -/
private theorem map_origin_eq_of_isFirstMarkedLift
    {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false} {x : (Mkd2Op.{u}).1 _⦋2⦌}
    (h : IsFirstMarkedLift x
      (OperadicNerve.triangle (Mfld2Op.singleHom f) (𝟙 _) (Path.refl _))) :
    Surface.Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
  obtain ⟨hx, hv, -⟩ := h
  let p := CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide)
  have hy : ∀ i : Fin (((forgetMarks.app _ x).obj ⟨⟨0⟩⟩).1),
      ∀ b (g : ((forgetMarks.app _ x).obj ⟨⟨0⟩⟩).2 i ⟶ ((forgetMarks.app _ x).obj ⟨⟨1⟩⟩).2 b),
      ((CoherentNerve.underlying (forgetMarks.app _ x)).map p).1 i = Sum.inr ⟨b, g⟩ → g ≍ f := by
    rw [hx]
    intro i b g hg
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) i _
    have e := (congrFun (congrArg Subtype.val (CoherentNerve.edge₀₁_triangle
      (Mfld2Op.singleHom f) (𝟙 (Mfld2Op.single (Surface.plane.{u} false)))
      (Fam.pathEdge (Path.refl _)) (Fam.δ_zero_pathEdge _))) _).symm.trans hg
    obtain ⟨-, he⟩ := Sigma.mk.inj (Sum.inr.inj e)
    exact he.symm
  have hF : (CoherentNerve.underlying (forgetMarks.app _ x)).map p =
      (famFunctor (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor).map
        ((CoherentNerve.underlying x.1).map p) :=
    (CoherentNerve.underlying_comp_map _ _ _).trans rfl
  have hc : CoversMarks ((CoherentNerve.underlying x.1).map p) := by
    refine (congrArg CoversMarks ?_).mp (x.2 (SimplexCategory.δ (n := 1) 2))
    exact (CoherentNerve.underlying_comp_map _ _ _).trans (congrArg
      (CoherentNerve.underlying x.1).map (CoherentNerve.underlying_functor_map_edgePath _ _ _ _))
  have h1 : (x.1.obj ⟨⟨1⟩⟩).1 = 1 := congrArg (fun z => (z.obj ⟨⟨1⟩⟩).1) hx
  have h0 : (x.1.obj ⟨⟨0⟩⟩).1 = 1 := congrArg (fun z => (z.obj ⟨⟨0⟩⟩).1) hx
  have m1 : (x.1.obj ⟨⟨1⟩⟩).2 ⟨0, h1.symm ▸ Nat.one_pos⟩ = markedPlane :=
    (hv (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ⟨0, h1.symm ▸ Nat.one_pos⟩).trans (if_pos rfl)
  obtain ⟨q, hq⟩ : ((x.1.obj ⟨⟨1⟩⟩).2 ⟨0, h1.symm ▸ Nat.one_pos⟩).marks.Nonempty := by
    rw [m1]; exact Finset.singleton_nonempty _
  obtain ⟨i, g, hg, r, rfl⟩ := hc _ q hq
  have m0 : (x.1.obj ⟨⟨0⟩⟩).2 i = markedPlane :=
    (hv (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) i).trans (if_pos (Nat.lt_one_iff.1 (i.isLt.trans_eq h0)))
  have hgf : g.1 ≍ f := hy i _ g.1 ((congrFun (congrArg Subtype.val hF) i).trans
    (congrArg (mapComponent (hC := MarkedPointSurface.continuous_comp.{u}) _) hg))
  have key : ∀ (A B : MarkedPointSurface.{u}) (g : A ⟶ B) (a : A.surface),
      A = markedPlane → B = markedPlane → g.1 ≍ f → (Surface.forget false).map g.1 a ∈ B.marks →
        Surface.Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
    rintro _ _ g a rfl rfl hgf ha
    obtain rfl := eq_of_heq hgf
    obtain rfl := Finset.mem_singleton.1 ((g.2 a).1 ha)
    exact Finset.mem_singleton.1 ha
  exact key _ _ g r m0 m1 hgf hq

/-- An embedding of the plane in itself lifts to the marked plane exactly when it fixes the
origin: the marked point goes to the marked point. -/
theorem exists_isFirstMarkedLift_singleHom_iff
    (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    (∃ x, IsFirstMarkedLift x
        (OperadicNerve.triangle (Mfld2Op.singleHom f) (𝟙 _) (Path.refl _))) ↔
      Surface.Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
  refine ⟨fun ⟨x, hx⟩ => map_origin_eq_of_isFirstMarkedLift hx, fun h => ?_⟩
  let p : Points (Mfld2Op.single (Surface.plane.{u} false)) :=
    ⟨fun _ => ModelDisk.ofPlane 0, fun _ => ModelDisk.not_isBoundaryPoint_orthant_empty _⟩
  have hp : IsFirstMarked (markFam p) := fun i => by fin_cases i; rfl
  have hf : FixesFirst p p (Mfld2Op.singleHom f) := fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact ⟨0, f, rfl, rfl, h⟩
  exact exists_isFirstMarkedLift_triangle Nat.one_pos Nat.one_pos hp hp hp _ hf fixesFirst_id
    fun _ => hf.comp fixesFirst_id

end Mkd2Op

end FactorizationHomology

end
