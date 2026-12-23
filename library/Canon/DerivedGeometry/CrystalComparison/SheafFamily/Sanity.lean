import Canon.DerivedGeometry.CrystalComparison.SheafFamily
import Canon.Lemmas.DerivedGeometry.EmptyFamilyTotal
import Canon.Lemmas.DerivedGeometry.QCohFibration.Fibres

/-!
# Tests for the family of the sheaves on some prestacks

* The family projects to `Cᵒᵖ` and pointed finite sets, as a coCartesian fibration; over an object
  `c` it is `QCoh (G c)`.
* The edges out of a sheaf over a map are the edges out of its pullback.
* The family of one prestack, repeated, is a product.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.SheafFamilySanity

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  (G : C ⥤ Prestack k)

/-- **The family is a coCartesian fibration over `Cᵒᵖ` and pointed finite sets, with fibre
`QCoh (G c)` and its tensor product over an object `c`.** -/
theorem exists_isPullback :
    ∃ p : sheafFamily G ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}), IsCoCartesianFibration p ∧
      ∀ c, ∃ i : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) ⟶ sheafFamily G,
        IsPullback i (Prestack.qcohProj (G.obj c)) p (QCohFibration.atObject c) := by
  let b : nerve (Cᵒᵖ × FinPtd.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1} :=
    { app := fun _ => ↾fun x =>
        ((x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up,
          (x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙ CategoryTheory.Prod.snd _ _) }
  have : IsIso b := ⟨QCohFibration.toPairs C, rfl, rfl⟩
  have sq : CommSq (𝟙 _) (QCohFibration.proj G ≫ QCohFibration.toPairs C)
    (QCohFibration.proj G) b := ⟨Category.id_comp _⟩
  exact ⟨_, .of_isPullback (.of_horiz_isIso sq) (QCohFibration.isCoCartesianFibration_proj G),
    fun c => ⟨_, QCohFibration.isPullback_inclusion G c⟩⟩

/-- A vertex of a relative nerve over an object is given by its value. -/
theorem eq_inclusion {c : C} {s : (sheafFamily G) _⦋0⦌}
    {M : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) _⦋0⦌}
    (h : (Export.relativeNerve.proj _).app _ s =
      Monadicity.objVertex (AsSmall.up.{u, u + 1, u + 1}.obj (op c)))
    (hs : (show Export.RelativeNerveSimplex (QCohFibration.diagram G) ⦋0⦌ from s).family ⦋0⦌ (𝟙 _) ≍
      M) : s = (QCohFibration.inclusion G c).app _ M := by
  obtain ⟨N, rfl⟩ := RelativeNerve.exists_valueIncl_eq s h
  have hN : Published3.relativeNerve.lastValue (show Export.RelativeNerveSimplex
      (QCohFibration.diagram G) ⦋0⦌ from (QCohFibration.inclusion G c).app _ N) = N :=
    (Monadicity.map_eqToHom_heq (QCohFibration.diagram G) rfl _).eq.trans
      ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_id_apply _ N)
  exact congrArg ((QCohFibration.inclusion G c).app _) (eq_of_heq ((heq_of_eq hN).symm.trans hs))

/-- **The edges out of a sheaf `M` over a map `f` are those out of its pullback.** -/
theorem exists_edge {c c' : C} (f : c' ⟶ c)
    (M : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) _⦋0⦌)
    (v : (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}) _⦋1⦌)
    (hv : (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}).δ 1 v =
      (Prestack.pullback (G.map f)).app _ M) :
    ∃ e : (sheafFamily G) _⦋1⦌,
      (sheafFamily G).δ 1 e = (QCohFibration.inclusion G c).app _ M ∧
      (sheafFamily G).δ 0 e = (QCohFibration.inclusion G c').app _
        ((Prestack.QCohTensor (G.obj c') : SSet.{u + 1}).δ 0 v) := by
  let g := AsSmall.up.{u, u + 1, u + 1}.map f.op
  have h := hv.trans (QCohFibration.diagram_map_app G f.op (g := g) rfl M).symm
  refine ⟨Published3.RelativeNerveEdge.mk (F := QCohFibration.diagram G) g M v h,
    eq_inclusion G (ComposableArrows.ext₀ rfl) ?_, eq_inclusion G (ComposableArrows.ext₀ rfl) ?_⟩
  · exact heq_of_eq (Published3.RelativeNerveEdge.family_δ_one_mk (F := QCohFibration.diagram G)
      g M v h)
  · exact heq_of_eq (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}).map θ.op v) (Category.id_comp _))

/-- An edge `v` out of the pullback of a sheaf `M` along `f` gives an edge over `f` out of `M`, which
is coCartesian if and only if `v` is. -/
theorem exists_edge_over {c c' : C} (f : c' ⟶ c)
    {M : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) _⦋0⦌}
    {N : (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}) _⦋0⦌}
    (v : Edge ((Prestack.pullback (G.map f)).app _ M) N) :
    ∃ e : Edge ((QCohFibration.inclusion G c).app _ M) ((QCohFibration.inclusion G c').app _ N),
      ((QCohFibration.proj G).app _ e.edge).1 = ComposableArrows.mk₁ (AsSmall.up.map f.op) ∧
      (IsCoCartesianEdge (QCohFibration.proj G) e.edge ↔
        IsCoCartesianEdge (Prestack.qcohProj (G.obj c')) v.edge) := by
  let g := AsSmall.up.{u, u + 1, u + 1}.map f.op
  have h := v.src_eq.trans (QCohFibration.diagram_map_app G f.op (g := g) rfl M).symm
  refine ⟨.mk (Published3.RelativeNerveEdge.mk (F := QCohFibration.diagram G) g M v.edge h)
    (eq_inclusion G (ComposableArrows.ext₀ rfl) ?_) (eq_inclusion G (ComposableArrows.ext₀ rfl) ?_),
    rfl, (QCohFibration.isCoCartesianEdge_comp_toPairs_iff G _).symm.trans
      (QCohFibration.isCoCartesianEdge_mk_iff G f M v.edge v.src_eq)⟩
  · exact heq_of_eq (Published3.RelativeNerveEdge.family_δ_one_mk (F := QCohFibration.diagram G)
      g M v.edge h)
  · exact heq_of_eq ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ =>
      (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}).map θ.op v.edge) (Category.id_comp _)).trans
        v.tgt_eq)

/-- **The family of a constant functor is a product.** -/
theorem nonempty_iso_const (Y : Prestack k) :
    Nonempty (sheafFamily ((Functor.const C).obj Y) ≅
      nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ (Prestack.QCohTensor Y : SSet.{u + 1})) := by
  let ε : QCohFibration.diagram ((Functor.const C).obj Y) ⟶
      (Functor.const _).obj (Prestack.QCohTensor Y : SSet.{u + 1}) :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ _ => (Category.comp_id _).trans (Prestack.pullback_id Y) }
  have : IsIso ε := by
    have : ∀ c, IsIso (ε.app c) := fun _ => inferInstanceAs (IsIso (𝟙 _))
    exact NatIso.isIso_of_isIso_app ε
  have := isIso_overProj ε
  exact ⟨asIso (RelativeNerve.overProj ε)⟩

end DerivedGeometry.SheafFamilySanity

end
