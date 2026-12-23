/-
The restriction to marked discs of a symmetric monoidal functor on marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSymMon
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Restriction to marked discs

A coCartesian edge among the families of marked discs is the edge to the disjoint unions of the
members followed by an equivalence, and the disjoint unions are marked discs. So the restriction
of a symmetric monoidal functor on marked surfaces is one on marked discs.

* `isDiskUnion_of_isCover`: a marked surface covered disjointly by marked discs is one of marked
  discs.
* `isSymMonFunctor_restrict_markedDiscs`: the restriction.
-/

universe u w

open CategoryTheory Simplicial Opposite Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface PrTensor

/-- A marked surface covered disjointly by unions of marked discs is one. -/
theorem isDiskUnion_of_isCover {ι : Type} [Finite ι] {M : ι → MarkedPointSurface.{u}}
    (hM : ∀ i, (M i).IsDiskUnion) {S : MarkedPointSurface.{u}} (inc : ∀ i, M i ⟶ S)
    (h : IsCover fun i => (inc i).1) : S.IsDiskUnion := by
  have := Fintype.ofFinite ι
  choose k P φ hP hd hc using hM
  let σ := (Fintype.equivFin (Σ i, Fin (k i))).symm
  have hval : ∀ i a x, forget.map (φ i a ≫ inc i) x = forget.map (inc i) (forget.map (φ i a) x) :=
    fun i a x => forget.map_comp_apply _ _ x
  have key : ∀ s s' : Σ i, Fin (k i), s ≠ s' → ∀ x x',
      forget.map (φ s'.1 s'.2 ≫ inc s'.1) x' ≠ forget.map (φ s.1 s.2 ≫ inc s.1) x := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ hne x x' e
    rw [hval, hval] at e
    by_cases hi : i = i'
    · subst hi
      exact disjoint_left.1 (hd i fun h => hne (congrArg (Sigma.mk i) h)) ⟨x, rfl⟩
        ⟨x', injective_markedForget_map (inc i) e⟩
    · exact disjoint_left.1 (h.disjoint hi) ⟨_, rfl⟩ ⟨_, e⟩
  refine ⟨_, fun n => P (σ n).1 (σ n).2, fun n => φ (σ n).1 (σ n).2 ≫ inc (σ n).1,
    fun n => hP _ _, fun n n' hn => disjoint_left.2 ?_, iUnion_eq_univ_iff.2 fun y => ?_⟩
  · rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
    exact key _ _ (fun h => hn (σ.injective h)) x x' hx'
  · obtain ⟨i, z, rfl⟩ := h.exists_eq y
    obtain ⟨a, x, rfl⟩ := mem_iUnion.1 ((hc i).symm ▸ mem_univ z)
    refine σ.surjective.exists (p := fun s : Σ i, Fin (k i) =>
      forget.map (inc i) (forget.map (φ i a) x) ∈ range (forget.map (φ s.1 s.2 ≫ inc s.1))).1
      ⟨⟨i, a⟩, x, hval i a x⟩

variable {k : Type w} [Field k] {G : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

/-- The restriction to marked discs of a symmetric monoidal functor is symmetric monoidal. -/
theorem isSymMonFunctor_restrict_markedDiscs
    (h : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) G) :
    IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k)
      ((Disk2MkdOp.{w + 1}).ι ≫ G) := by
  refine ⟨by rw [Category.assoc, h.1], ?_⟩
  rintro ⟨⟨e, heA⟩, heD⟩ he
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
  have hX : ∀ i, (X.2 i).IsDiskUnion := by
    have h₀ : family ((OperadicNerve _ _).map (SimplexCategory.δ (1 : Fin 2)).op (edge F)) = X :=
      (congrArg family (δ_one_edge F)).trans (family_vertex X)
    exact (show ∀ i, (X.2 i).IsDiskUnion from h₀ ▸ heD (SimplexCategory.δ (1 : Fin 2)))
  choose S inc hS using fun j : Fin Y.1 =>
    exists_markedUnion fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} => X.2 i.1
  obtain ⟨u, hu, hus⟩ := exists_hom_of_slots (X := X) (Y := (⟨Y.1, S⟩ : Families.{w + 1}))
    (Fam.Hom.index (X := X) (Y := Y) F) (fun i j h => inc j ⟨i, h⟩)
    (fun i j h => injective_markedForget_map _)
    (fun i i' hne j h h' => (hS j).disjoint (i := ⟨i, h⟩) (j := ⟨i', h'⟩) fun e =>
      hne (congrArg Subtype.val e))
  have huc : IsMarkedCover u := fun j y => by
    obtain ⟨⟨i, hi⟩, x, hx⟩ := (hS j).exists_eq y
    refine ⟨i, (congrFun hu i).trans hi, x, ?_⟩
    rw [hus i j hi]
    exact hx
  have hSd : ∀ j, (S j).IsDiskUnion := fun j => isDiskUnion_of_isCover
    (ι := {i : Fin X.1 // Fam.Hom.index F i = some j}) (fun i => hX i.1) (inc j) (hS j)
  let E : (Mkd2Op.{w + 1}).1 _⦋1⦌ := ⟨edge F, heA⟩
  let U : (Mkd2Op.{w + 1}).1 _⦋1⦌ := ⟨edge u, Mkd2Op.edge_mem u huc.coversMarks⟩
  have key : ∀ Z : Families.{w + 1}, Z = X ∨ Z = ⟨Y.1, S⟩ → ∀ i, (Z.2 i).IsDiskUnion := by
    rintro Z (rfl | rfl)
    exacts [hX, hSd]
  have hUm : U ∈ (Disk2MkdOp.{w + 1}).obj (op ⦋1⦌) := fun v => key _ (family_map_edge u v)
  let α : FinPtd.of.{w + 2} X.1 ⟶ FinPtd.of Y.1 := Fam.Hom.index F
  have hU : (Mkd2Op.{w + 1}).2.app _ U = ComposableArrows.mk₁ α :=
    (proj_app_edge u).trans (congrArg (fun β : Fin X.1 → Option (Fin Y.1) =>
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} X.1) (X₁ := FinPtd.of.{w + 2} Y.1) β) hu)
  have hE : (Mkd2Op.{w + 1}).2.app _ E = ComposableArrows.mk₁ α := proj_app_edge F
  let p := (Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2
  let U' : (Disk2MkdOp.{w + 1} : SSet.{w + 2}) _⦋1⦌ := ⟨U, hUm⟩
  let E' : (Disk2MkdOp.{w + 1} : SSet.{w + 2}) _⦋1⦌ := ⟨E, heD⟩
  have hU' : IsCoCartesianEdge p U' :=
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ U' huc.isCoCartesianEdge
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hU'.exists_two_simplex E'
    (Subtype.ext (Subtype.ext ((δ_one_edge F).trans (δ_one_edge u).symm)))
    (ComposableArrows.mk₂ α (𝟙 _)) ((nerve.δ₂_mk₂_eq _ _).trans hU.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ (Category.comp_id α)).trans hE.symm))
  let g := (Disk2MkdOp.{w + 1} : SSet.{w + 2}).δ 0 σ
  have hg₀ : p.app _ g =
      NFin.{w + 2}.σ 0 (ComposableArrows.mk₀ (FinPtd.of.{w + 2} Y.1)) := by
    rw [SSet.δ_naturality_apply, hσ]
    exact (nerve.δ₀_mk₂_eq _ _).trans (nerve.σ₀_mk₀_eq _).symm
  have : SSet.Quasicategory (Disk2MkdOp.{w + 1} : SSet.{w + 2}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  have hp : SSet.InnerFibration p := innerFibration_of_quasicategory_nerve (D := FinPtd.{w + 2}) _
  have hg : IsCoCartesianEdge p g :=
    IsCoCartesianEdge.of_triangle hp σ (hσ₂ ▸ hU') (hσ₁ ▸ he)
  obtain ⟨I⟩ := hg.isEquivalenceEdge_of_degenerate hp hg₀
  let H := (Disk2MkdOp.{w + 1}).ι ≫ G
  change IsCoCartesianEdge (PrOp.proj k) (H.app _ E')
  rw [show E' = _ from hσ₁.symm, SSet.δ_naturality_apply]
  refine IsCoCartesianEdge.comp_triangle PrOp.innerFibration_proj _ ?_ ?_
  · rw [← SSet.δ_naturality_apply, hσ₂]
    exact h.2 U huc.isCoCartesianEdge
  · rw [← SSet.δ_naturality_apply]
    exact isCoCartesianEdge_of_isEquivalenceEdge PrOp.innerFibration_proj
      (SSet.isEquivalenceEdge_of_edge_eq (e := (SSet.Edge.mk' g).map H) rfl ⟨I.map H⟩)

end FactorizationHomology.Bridge

end
