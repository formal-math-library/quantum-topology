/-
The functor that inserts the objects of a marked point module in a surface depends on the point
alone and is the identity for the marked plane.
-/
import Canon.Lemmas.FactorizationHomology.ChartIsotopy
import Canon.Lemmas.FactorizationHomology.MarkedCharts
import Canon.Lemmas.PrOperad.Composites

/-!
# The pushforward from a marked point

* `IsPointPushforward.unique`: a chart has one pushforward at most.
* `IsMarkedFactorizationHomologyOf.exists_isPointPushforward`: factorization homology of marked
  surfaces has a pushforward along every chart, and it is linear and cocontinuous.
* `IsPointPushforward.nonempty_iso_of_map_origin_eq`: charts with the same centre have isomorphic
  pushforwards.
* `isPointPushforward_id_iff`: along the identity chart of the plane it is the identity.
* `IsMarkedFactorizationHomologyOf.exists_isPointPushforward_iso_id`: along an embedding of the
  plane in itself that fixes the origin it is isomorphic to the identity.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open MarkedPointSurface Mkd2Op PrTensor

variable {k : Type w} [CommRing k] {A M D : CategoryTheory.Pr.{w, w, w + 1} k}
  {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
  {e e' : Surface.plane.{w + 1} false ⟶ S} {i i' : M.carrier ⥤ D.carrier}

/-- A chart has at most one pushforward to a given category. -/
theorem IsPointPushforward.unique (h : IsPointPushforward 𝔾 e M D i)
    (h' : IsPointPushforward 𝔾 e M D i') : i = i' := by
  obtain ⟨hi, h⟩ := h
  obtain ⟨hi', h'⟩ := h'
  exact PrOp.edge_ofFunctor_injective hi hi' (h.symm.trans h')

/-- The pushforward goes to the value at the surface marked at the centre of the chart. -/
theorem IsPointPushforward.app_ofChart (h : IsPointPushforward 𝔾 e M D i) :
    𝔾.app _ (Mkd2Op.vertex (ofChart e)) = PrOp.pt D := by
  rw [show Mkd2Op.vertex (ofChart e) = (Mkd2Op.{w + 1}).1.δ 0 (chartEdge e) from
    Subtype.ext (δ_zero_edge _).symm, SSet.δ_naturality_apply, h.2]
  exact PrOp.δ_zero_edge _

/-- An embedding of the marked plane in a surface marked at the centre of a chart which is this
chart gives its edge. -/
private theorem edge_eq_chartEdge {X : MarkedPointSurface.{w + 1}} (hX : X = ofChart e)
    (f : markedPlane.{w + 1} ⟶ X) (hf : HEq f.1 e) (hc : CoversMarks (singleHom f)) :
    (⟨OperadicNerve.edge (singleHom f), edge_mem _ hc⟩ : (Mkd2Op.{w + 1}).1 _⦋1⦌) =
      chartEdge e := by
  subst hX
  obtain rfl : f = chartHom e := Subtype.ext (eq_of_heq hf)
  rfl

/-- The pushforward depends on the marked point alone: along two charts with the same centre it is
the same functor up to isomorphism. -/
theorem IsPointPushforward.nonempty_iso_of_map_origin_eq
    (h : IsPointPushforward 𝔾 e M D i) (h' : IsPointPushforward 𝔾 e' M D i')
    (h₀ : Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0) =
      Surface.Hom.toContinuousMap e' (ModelDisk.ofPlane 0)) :
    Nonempty (i ≅ i') := by
  obtain ⟨γ, hγ⟩ := Surface.joinedIn_of_map_origin_eq h₀
  let f (t : unitInterval) : markedPlane.{w + 1} ⟶ ofChart e := ⟨γ t, fun p =>
    Finset.mem_singleton.trans (Iff.trans ⟨fun hp => Surface.Hom.injective (γ t)
      (hp.trans (hγ t).symm), fun hp => (congrArg _ hp).trans (hγ t)⟩
        (Finset.mem_singleton (a := ModelDisk.ofPlane.{w + 1} 0) (b := p)).symm)⟩
  have hf : Continuous fun t => singleHom (f t) := by
    refine Fam.Hom.continuous_ofIndexed (X := Fam.singleObj MarkedPointSurface.forget _ _)
      (Y := Fam.singleObj _ _ (ofChart e)) (fun _ => 0) (fun t _ => f t) _ _ fun _ => ?_
    exact Continuous.subtype_mk γ.continuous _
  have hc (t : unitInterval) : CoversMarks (singleHom (f t)) := fun j q hq => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact ⟨0, f t, rfl, ModelDisk.ofPlane 0, (hγ t).trans (Finset.mem_singleton.1 hq).symm⟩
  have hX : ofChart e = ofChart e' := by
    unfold ofChart
    simp only [h₀]
  have hD := h.app_ofChart
  obtain ⟨hi, h⟩ := h
  obtain ⟨hi', h'⟩ := h'
  obtain ⟨hF, hσ⟩ := PrOp.exists_σ_pt_eq D
  let γ' : Path (singleHom (f 0)) (singleHom (f 1)) := ⟨⟨_, hf⟩, rfl, rfl⟩
  have hm : OperadicNerve.homotopy γ' ∈ coveringSubcomplex.{w + 1}.obj (op ⦋2⦌) :=
    triangle_mem _ (hc 1) (coversMarks_id _) (hc 0)
  refine Nonempty.map (fun φ : i ≅ i' ⋙ 𝟭 D.carrier => φ ≪≫ i'.rightUnitor)
    ((PrOp.exists_two_simplex_ofFunctor_iff hi' hF hi).1 ⟨𝔾.app _ ⟨_, hm⟩, ?_, ?_, ?_⟩)
  · refine (SSet.δ_naturality_apply 𝔾 (2 : Fin 3) _).symm.trans ((congrArg (𝔾.app _) ?_).trans h')
    exact (Subtype.ext (δ_two_homotopy γ')).trans
      (edge_eq_chartEdge hX (f 1) (heq_of_eq γ.target) (hc 1))
  · refine (SSet.δ_naturality_apply 𝔾 (0 : Fin 3) _).symm.trans ?_
    refine (congrArg (𝔾.app _) (a₂ := (Mkd2Op.{w + 1}).1.σ 0 (Mkd2Op.vertex (ofChart e)))
      (Subtype.ext ((δ_zero_homotopy γ').trans (OperadicNerve.σ_zero_vertex _).symm))).trans ?_
    exact (SSet.σ_naturality_apply 𝔾 0 _).trans ((congrArg _ hD).trans hσ)
  · refine (SSet.δ_naturality_apply 𝔾 (1 : Fin 3) _).symm.trans ((congrArg (𝔾.app _) ?_).trans h)
    exact (Subtype.ext (δ_one_homotopy γ')).trans
      (edge_eq_chartEdge rfl (f 0) (heq_of_eq γ.source) (hc 0))

section Module

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}

/-- A marked point module is the value at the marked plane. -/
theorem IsMarkedPointModuleOf.app_markedPlane
    (h : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E) :
    𝔾.app _ (Mkd2Op.vertex markedPlane) = PrOp.pt M := by
  obtain ⟨⟨⟨t, _⟩, _, _, _, _, _, ⟨ht, -⟩, ⟨_, _, ⟨_, a, hG, -⟩, -⟩, -⟩, -⟩ := h
  change 𝔾.app _ t = _ at hG
  have hv : (Mkd2Op.{w + 1}).1.δ 0 ((Mkd2Op.{w + 1}).1.δ 0 t) = Mkd2Op.vertex markedPlane := by
    refine Subtype.ext ?_
    have m := ht.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    change ∀ i : Fin (t.1.obj ⟨⟨2⟩⟩).1, (t.1.obj ⟨⟨2⟩⟩).2 i = _ at m
    have hc : (t.1.obj ⟨⟨2⟩⟩).1 = 1 := congrArg (fun z => (z.obj ⟨⟨2⟩⟩).1) ht.1
    have hX : t.1.obj ⟨⟨2⟩⟩ = Fam.singleObj _ _ markedPlane :=
      IsFirstMarked.eq m (fun i => (if_pos (Nat.lt_one_iff.1 i.isLt)).symm) hc
    refine (OperadicNerve.vertex_family _).symm.trans ?_
    exact congrArg OperadicNerve.vertex hX
  rw [← hv, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
  exact (congrArg (fun z => (PrOp.{w} k).δ 0 ((PrOp.{w} k).δ 0 z)) hG).trans
    ((congrArg ((PrOp.{w} k).δ 0) (PrOp.δ_zero_triangle _ _ _)).trans (PrOp.δ_zero_edge _))

/-- Along the identity chart of the plane a marked point module `M` is pushed forward by the
identity of `M` and by nothing else. -/
theorem isPointPushforward_id_iff
    (h : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E) (j : M.carrier ⥤ M.carrier) :
    IsPointPushforward 𝔾 (𝟙 (Surface.plane.{w + 1} false)) M M j ↔ j = 𝟭 M.carrier := by
  have h₀ : IsPointPushforward 𝔾 (𝟙 (Surface.plane.{w + 1} false)) M M (𝟭 M.carrier) := by
    obtain ⟨hF, hσ⟩ := PrOp.exists_σ_pt_eq M
    refine ⟨hF, Eq.trans ?_ hσ⟩
    rw [chartEdge_id]
    exact (SSet.σ_naturality_apply 𝔾 0 _).trans
      (congrArg ((PrOp.{w} k).σ 0) h.app_markedPlane)
  exact ⟨fun h' => h'.unique h₀, fun h' => h' ▸ h₀⟩

variable {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}

/-- The edge of a chart lies over the identity of the pointed set `⟨1⟩`. -/
private theorem proj_app_chartEdge (e : Surface.plane.{w + 1} false ⟶ S) :
    (Mkd2Op.{w + 1}).2.app _ (chartEdge e) =
      (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1) :=
  (OperadicNerve.proj_app_edge _).trans ((congrArg
    (fun α => ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of.{w + 2} 1)
      (X₁ := InfinityCat.FinPtd.of 1) α)
    (funext fun i => congrArg some (Subsingleton.elim (0 : Fin 1) i))).trans
    (nerve.σ_zero_nerveEquiv_symm (InfinityCat.FinPtd.of.{w + 2} 1)).symm)

/-- Factorization homology of marked surfaces pushes its coefficient forward along every chart of
every surface, by a functor that is additive, linear and cocontinuous. -/
theorem IsMarkedFactorizationHomologyOf.exists_isPointPushforward
    (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) (e : Surface.plane.{w + 1} false ⟶ S) :
    ∃ (D : CategoryTheory.Pr.{w, w, w + 1} k) (i : M.carrier ⥤ D.carrier),
      IsPointPushforward 𝔾 e M D i ∧
        i.Additive ∧ i.Linear k ∧ PreservesColimitsOfSize.{w, w} i := by
  have hp : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2 := h.1.2.2.1.1
  obtain ⟨D, hD⟩ := PrOp.exists_eq_pt_of_proj_app_eq (𝔾.app _ (Mkd2Op.vertex (ofChart e)))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) _).trans
      (OperadicNerve.proj_pt _ _ (ofChart e)))
  obtain ⟨F, hF, hE⟩ := PrOp.exists_edge_ofFunctor_eq (C := M) (D := D) (𝔾.app _ (chartEdge e))
    ((SSet.δ_naturality_apply 𝔾 1 _).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_one_edge _))).trans h.2.2.1.app_markedPlane))
    ((SSet.δ_naturality_apply 𝔾 0 _).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_zero_edge _))).trans hD))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋1⦌)) _).trans (proj_app_chartEdge e))
  exact ⟨D, F, ⟨hF, hE⟩, hF⟩

/-- Factorization homology with coefficients in `M` pushes `M` forward along every oriented
embedding of the plane in itself that fixes the origin, and the functor is isomorphic to the
identity of `M`. -/
theorem IsMarkedFactorizationHomologyOf.exists_isPointPushforward_iso_id
    (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ)
    {e : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false}
    (h₀ : Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    ∃ i : M.carrier ⥤ M.carrier, IsPointPushforward 𝔾 e M M i ∧ Nonempty (i ≅ 𝟭 M.carrier) := by
  have h₁ := (isPointPushforward_id_iff h.2.2.1 _).2 rfl
  obtain ⟨D, i, hi, -⟩ := h.exists_isPointPushforward e
  have hX : ofChart e = ofChart (𝟙 (Surface.plane.{w + 1} false)) := by
    unfold ofChart
    simp only [h₀]
    rfl
  obtain rfl : M = D := PrOp.pt_injective (h₁.app_ofChart.symm.trans (hX ▸ hi.app_ofChart))
  exact ⟨i, hi, hi.nonempty_iso_of_map_origin_eq h₁ h₀⟩

end Module

end FactorizationHomology

end
