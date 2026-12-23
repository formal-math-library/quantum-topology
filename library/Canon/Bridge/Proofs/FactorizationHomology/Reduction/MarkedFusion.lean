/-
Fusion of families of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Cover
import Canon.Bridge.Proofs.FactorizationHomology.Products.SymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Covering
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles
import Canon.Lemmas.FactorizationHomology.MarkedLift

/-!
# Fusion of families of marked surfaces

A morphism of families of marked surfaces is a fusion when every member goes to a member and the
images cover.  It then hits every mark, exhibits the members of its target as disjoint unions,
and is coCartesian among the covering morphisms, so symmetric monoidal functors with values in
`PrOp k` send it to universal functors of several variables.

* `Bridge.isCoCartesianEdge_covering`: covering edges that are coCartesian among all morphisms
  are coCartesian among the covering ones.
* `Bridge.IsFusion`, `IsFusion.isCoCartesianEdge`, `IsFusion.isUniversalHom`.
* `Bridge.exists_isFusion_isFirstMarked`: marked discs are fusions of
  planes, the marked one first.
-/

universe u w

open CategoryTheory Set Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- The second edge of a triangle covers the marks when the long edge does. -/
theorem edgeCovers_δ_zero
    (S : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋2⦌)
    (h : Mkd2Op.EdgeCovers ((OperadicNerve _ _).δ 1 S)) :
    Mkd2Op.EdgeCovers ((OperadicNerve _ _).δ 0 S) := by
  have h02 : CoversMarks ((CoherentNerve.underlying S).map (CoherentNerve.edgePath
      (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2))) :=
    (iff_of_eq (congrArg CoversMarks (CoherentNerve.underlying_face_map S 1))).1 h
  refine (iff_of_eq (congrArg CoversMarks (CoherentNerve.underlying_face_map S 0))).2 ?_
  have p : CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2) ⟶
      CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1) ≫
        CoherentNerve.edgePath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2) := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro t (rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  refine coversMarks_of_comp
    (F := (CoherentNerve.underlying S).map (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩
      (by decide : (0 : Fin 3) ≤ 1))) ((coversMarks_congr ?_).1 h02)
  exact (CoherentNerve.map_underlying_eq_of_hom
    (Fam.isConstantOnEdges_indexFunctor forget.{u} MarkedPointSurface.continuous_comp.{u}) S
      p).trans (congrArg Fam.Hom.index ((CoherentNerve.underlying S).map_comp _ _))

/-- A covering edge that is coCartesian among all morphisms is coCartesian among the covering
ones: a filler of a horn has no edge that fails to cover. -/
theorem isCoCartesianEdge_covering (e : (Mkd2Op.{u}).1 _⦋1⦌)
    (h : IsCoCartesianEdge
      (proj forget.{u} MarkedPointSurface.continuous_comp.{u}) e.1) :
    IsCoCartesianEdge (Mkd2Op.{u}).2 e := by
  intro n σ₀ τ hτ he
  obtain ⟨σ, hσ, hστ⟩ := h n (σ₀ ≫ Mkd2Op.coveringSubcomplex.ι) τ
    ((Category.assoc _ _ _).trans hτ) (congrArg Subtype.val he)
  have hmem : ∀ y : (Δ[n + 2] : SSet.{u + 1}) _⦋1⦌, y ∈ (SSet.horn (n + 2) 0).obj (op ⦋1⦌) →
      Mkd2Op.EdgeCovers (σ.app _ y) := fun y hy => by
    have h1 : (σ₀.app (op ⦋1⦌) ⟨y, hy⟩).1 = σ.app (op ⦋1⦌) y :=
      (congrArg (fun φ => φ.app (op ⦋1⦌) ⟨y, hy⟩) hσ).symm
    have h2 := (σ₀.app (op ⦋1⦌) ⟨y, hy⟩).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply, h1] at h2
    exact h2
  have hedges : ∀ y : (Δ[n + 2] : SSet.{u + 1}) _⦋1⦌, Mkd2Op.EdgeCovers (σ.app _ y) := by
    intro y
    by_cases hy : y ∈ (SSet.horn (n + 2) 0).obj (op ⦋1⦌)
    · exact hmem y hy
    · obtain rfl : n = 0 := by
        by_contra hn
        exact hy ((SSet.horn_obj_eq_univ (0 : Fin (n + 2 + 1)) 1 (by omega)).symm ▸ mem_univ y)
      obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
      have hf : f = SimplexCategory.δ 0 := by
        have h12 : ∀ j : Fin 3, j ≠ 0 → j ∈ range f.toOrderHom := by
          intro j hj
          by_contra hc
          exact hy ((SSet.mem_horn_iff_notMem_range _ _).2 ⟨j, hj, hc⟩)
        have key : ∀ a b : Fin 3, a ≤ b → (a = 1 ∨ b = 1) → (a = 2 ∨ b = 2) →
            a = 1 ∧ b = 2 := by decide
        obtain ⟨i, hi⟩ := h12 1 (by decide)
        obtain ⟨l, hl⟩ := h12 2 (by decide)
        have hk := key (f.toOrderHom 0) (f.toOrderHom 1)
          (f.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))
          (by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi])
          (by fin_cases l <;> [exact Or.inl hl; exact Or.inr hl])
        ext i
        fin_cases i
        · exact congrArg Fin.val hk.1
        · exact congrArg Fin.val hk.2
      subst hf
      let S := σ.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have hface : ∀ k : Fin 3, σ.app _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k)) =
          (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}).δ k S := fun k => by
        refine Eq.trans ?_ (SSet.δ_naturality_apply σ k _)
        rfl
      rw [hface 0]
      refine edgeCovers_δ_zero S ?_
      rw [← hface 1]
      exact hmem _ ((SSet.objEquiv_symm_δ_mem_horn_iff 1 0).2 (by decide))
  have hrange : SSet.Subcomplex.range σ ≤ Mkd2Op.coveringSubcomplex := by
    rintro Δ _ ⟨y, rfl⟩ f
    have := hedges ((Δ[n + 2] : SSet.{u + 1}).map f.op y)
    rwa [NatTrans.naturality_apply] at this
  refine ⟨SSet.Subcomplex.lift σ hrange, ?_, ?_⟩
  · refine (cancel_mono Mkd2Op.coveringSubcomplex.ι).1 ?_
    exact ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι σ hrange))).trans hσ
  · exact (SSet.Subcomplex.lift_ι_assoc σ hrange _).trans hστ

/-- Disjoint images that cover exhibit a marked surface as the disjoint union. -/
theorem isDisjointUnion_marked {ι : Type} {M : ι → MarkedPointSurface.{u}}
    {S : MarkedPointSurface.{u}} (inc : ∀ i, M i ⟶ S) (h : IsCover fun i => (inc i).1) :
    IsDisjointUnion forget.{u} M S inc := by
  refine ⟨fun i => injective_markedForget_map (inc i), h.disjoint,
    iUnion_eq_univ_iff.2 h.exists_eq, fun Z => ?_, fun Z f hf hff => ?_⟩
  · let Φ : (S ⟶ Z) → ∀ i, M i ⟶ Z := fun g i => inc i ≫ g
    have hinj : Function.Injective Φ := fun g g' e =>
      Subtype.ext (h.hom_ext fun i => congrArg Subtype.val (congrFun e i))
    let Ψ : range Φ → (S ⟶ Z) := fun p => p.2.choose
    have hΨ : Continuous Ψ := by
      refine (Topology.IsInducing.induced _).continuous_iff.2 (h.continuous_of_comp _ fun i => ?_)
      refine ((continuous_val _ _).comp
        ((continuous_apply i).comp continuous_subtype_val)).congr fun p => ?_
      exact (congrArg Subtype.val (congrFun p.2.choose_spec i)).symm
    have hΦ : Continuous Φ :=
      continuous_pi fun i => InfinityCat.continuous_precomp continuous_comp.{u} (inc i) Z
    exact Topology.IsEmbedding.subtypeVal.comp
      (Function.LeftInverse.isEmbedding (f := Ψ) (g := rangeFactorization Φ)
        (fun g => hinj (rangeFactorization Φ g).2.choose_spec) hΨ
        (hΦ.subtype_mk _))
  · obtain ⟨e, he⟩ := h.exists_glue (fun i => (f i).1) hff
    refine ⟨⟨e, fun y => ?_⟩, fun i => Subtype.ext (he i)⟩
    obtain ⟨i, x, rfl⟩ := h.exists_eq y
    have hx : (Surface.forget false).map e ((Surface.forget false).map (inc i).1 x) =
        (Surface.forget false).map (f i).1 x :=
      ((Surface.forget false).map_comp_apply _ _ x).symm.trans
        (congrArg (fun g => (Surface.forget false).map g x) (he i))
    exact (iff_of_eq (congrArg (· ∈ Z.marks) hx)).trans (((f i).2 x).trans ((inc i).2 x).symm)

variable {X Y : Families.{u}}

/-- The morphism sends every member into one of the target, and the images cover. -/
structure IsFusion (F : X ⟶ Y) : Prop where
  /-- Every member is sent to one. -/
  exists_index : ∀ i, ∃ j, Fam.Hom.index F i = some j
  /-- Every point of the target is in an image. -/
  exists_eq : ∀ (j : Fin Y.1) (y : (Y.2 j).surface),
    ∃ (i : Fin X.1) (h : Fam.Hom.index F i = some j) (x : (X.2 i).surface),
      forget.map (slot F h) x = y

namespace IsFusion

variable {F : X ⟶ Y}

/-- The members sent to a member cover it disjointly. -/
theorem isCover (hF : IsFusion F) (j : Fin Y.1) :
    IsCover fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} => (slot F i.2).1 where
  disjoint i i' hne := disjoint_slot F (fun e => hne (Subtype.ext e)) i.2 i'.2
  exists_eq y := by
    obtain ⟨i, h, x, hx⟩ := hF.exists_eq j y
    exact ⟨⟨i, h⟩, x, hx⟩

/-- A fusion covers the marked points. -/
theorem coversMarks (hF : IsFusion F) : CoversMarks F := fun j q _ => by
  obtain ⟨i, h, x, hx⟩ := hF.exists_eq j q
  exact ⟨i, slot F h, slot_spec F h, x, hx⟩

/-- A fusion is coCartesian in the nerve of all morphisms. -/
theorem isCoCartesianEdge_edge (hF : IsFusion F) :
    IsCoCartesianEdge (proj forget.{u} MarkedPointSurface.continuous_comp.{u}) (edge F) := by
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion F fun j inc hinc => ?_
  obtain rfl : inc = fun i => slot F i.2 := funext fun i => (slot_eq F i.2 (hinc i)).symm
  exact isDisjointUnion_marked _ (hF.isCover j)

/-- A fusion is coCartesian in the ∞-category of marked surfaces. -/
theorem isCoCartesianEdge (hF : IsFusion F) :
    IsCoCartesianEdge (Mkd2Op.{u}).2 ⟨edge F, Mkd2Op.edge_mem F hF.coversMarks⟩ :=
  isCoCartesianEdge_covering _ hF.isCoCartesianEdge_edge

/-- **The value of a symmetric monoidal functor at a fusion is universal.** -/
theorem isUniversalHom {k : Type w} [Field k] {X Y : Families.{w + 1}} {F : X ⟶ Y}
    (hF : IsFusion F) {G : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) G)
    {A B : PrTensor.PrOp.Fam.{w} k} (f : A ⟶ B)
    (h : G.app _ ⟨edge F, Mkd2Op.edge_mem F hF.coversMarks⟩ = PrTensor.PrOp.edge f) :
    IsUniversalHom f :=
  isUniversalHom_of_isSymMonFunctor hG hF.isCoCartesianEdge f h

end IsFusion

/-- A union of marked discs with one marked point is the fusion of the marked plane, taken
first, and planes. -/
theorem exists_isFusion_isFirstMarked {M : MarkedPointSurface.{u}} (hM : M.IsDiskUnion)
    {q : M.surface} (hq : M.marks = {q}) :
    ∃ (A : Families.{u})
      (F : A ⟶ Fam.singleObj forget.{u} MarkedPointSurface.continuous_comp.{u} M),
      IsFusion F ∧ 0 < A.1 ∧ Mkd2Op.IsFirstMarked A := by
  obtain ⟨m, P, φ, hP, hdisj, hcov⟩ := hM
  obtain ⟨i₀, x₀, hx₀⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ q))
  have hm₀ : x₀ ∈ (P i₀).marks :=
    ((φ i₀).2 x₀).1 ((congrArg (· ∈ M.marks) hx₀).mpr (hq ▸ Finset.mem_singleton_self q))
  have hi₀ : P i₀ = markedPlane := (hP i₀).resolve_left fun e => by
    have key : ∀ (Q : MarkedPointSurface.{u}) (x : Q.surface), Q = plane → x ∉ Q.marks := by
      rintro Q x rfl
      exact Finset.notMem_empty x
    exact key _ x₀ e hm₀
  have hother : ∀ i, i ≠ i₀ → P i = plane := fun i hne => (hP i).resolve_right fun e => by
    have key : ∀ Q : MarkedPointSurface.{u}, Q = markedPlane → ∃ x, x ∈ Q.marks := by
      rintro Q rfl
      exact ⟨_, Finset.mem_singleton_self _⟩
    obtain ⟨x, hx⟩ := key _ e
    have hxq : forget.map (φ i) x = q := Finset.mem_singleton.1 (hq ▸ ((φ i).2 x).2 hx)
    exact disjoint_left.1 (hdisj hne) ⟨x, hxq⟩ ⟨x₀, hx₀⟩
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  let σ : Fin m ≃ Fin m := Equiv.swap ⟨0, hm⟩ i₀
  obtain ⟨F, hidx, hslot⟩ := exists_hom_of_slots
    (X := (⟨m, fun i => P (σ i)⟩ : Families.{u}))
    (Y := Fam.singleObj forget.{u} MarkedPointSurface.continuous_comp.{u} M)
    (fun _ => some (0 : Fin 1)) (fun i _ _ => φ (σ i))
    (fun i _ _ => injective_markedForget_map _) (fun i i' hne _ _ _ => hdisj (σ.injective.ne hne))
  refine ⟨⟨m, fun i => P (σ i)⟩, F, ⟨fun i => ⟨_, congrFun hidx i⟩, fun j y => ?_⟩, hm,
    fun i => ?_⟩
  · obtain ⟨a, hy⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ y))
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨x, hx⟩ := hy
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨a, congrFun hidx a, x, ?_⟩
    rw [hslot a 0 rfl (congrFun hidx a)]
    exact hx
  · by_cases hi : i.val = 0
    · obtain rfl : i = ⟨0, hm⟩ := Fin.ext hi
      simpa [σ] using hi₀
    · rw [if_neg hi]
      refine hother _ fun e => hi (congrArg Fin.val (σ.injective ?_ : i = ⟨0, hm⟩))
      rw [e]
      exact (Equiv.swap_apply_left _ _).symm

end FactorizationHomology.Bridge

end
