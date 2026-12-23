import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.RelativeDescent
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Descent along first vertices over the nerve of a category

Over the nerve of a category a transformation is determined by its class, so a map descended
along first vertices is compared with the given one by a transformation that lies strictly over
the base.  On an edge the descended map is invertible or coCartesian as soon as the given map is
so at the arrow from the edge to its target.

## Main results

* `InfinityCat.SpanDescent.exists_strict_descent`: the descended map.
* `InfinityCat.SpanDescent.isInvertibleEdge_descended`,
  `InfinityCat.SpanDescent.isCoCartesianEdge_descended`: its edges.
* `InfinityCat.SpanDescent.exists_invertible_fibre_edge_descended`: its values in the fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.SpanDescent

open MapEdge (cls component)

variable {J : Type u} [Category.{0} J]

/-- Maps into the nerve of a category that agree on edges are equal. -/
theorem hom_ext_of_edges {L : SSet.{u}} {a b : L ⟶ nerve J}
    (h : ∀ e : L _⦋1⦌, a.app _ e = b.app _ e) : a = b := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨⟨n⟩⟩ := Δ
  rcases n with _ | n
  · have e := congrArg ((nerve J).δ 0) (h (L.σ 0 x))
    rw [← δ_naturality_apply, ← δ_naturality_apply] at e
    rwa [show L.δ 0 (L.σ 0 x) = x from δ_comp_σ_self_apply (i := (0 : Fin 1)) x] at e
  · refine (StrictSegal.ofIsStrictSegal (nerve J)).spineInjective ?_
    refine SSet.Path.ext' fun i => ?_
    exact ((NatTrans.naturality_apply a (SimplexCategory.mkOfSucc i).op x).symm.trans (h _)).trans
      (NatTrans.naturality_apply b (SimplexCategory.mkOfSucc i).op x)

/-- Two transformations into the nerve of a category with one class are equal. -/
theorem eq_of_cls_eq {K : SSet.{u}} {f g : K ⟶ nerve J} (a b : K ⊗ Δ[1] ⟶ nerve J)
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g)
    (h : cls a a₀ a₁ = cls b b₀ b₁) : a = b := by
  have hc : ∀ k, component a a₀ a₁ k = component b b₀ b₁ k := fun k => by
    obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff a (fst K Δ[1] ≫ g) b a₀ a₁
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁).1 (by rw [MapEdge.cls_fst, Category.comp_id, h])
    obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁)
      (b₀ := ι₀_fst_assoc _ g) (b₁ := ι₁_fst_assoc _ g) (c₀ := b₀) (c₁ := b₁) s₂ s₀ s₁ k
    rw [MapEdge.component_fst] at s
    apply nerve.homEquiv.injective
    have := nerve.homEquiv_comp s
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (nerve.homEquiv_id _).symm).trans this)
  refine hom_ext_of_edges fun ⟨e, t⟩ => ?_
  have two : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  have hm : stdSimplex.asOrderHom t 0 ≤ stdSimplex.asOrderHom t 1 :=
    (stdSimplex.asOrderHom t).monotone (Fin.zero_le _)
  have side₀ : (∀ l, stdSimplex.asOrderHom t l = 0) →
      a.app _ (e, t) = b.app _ (e, t) := fun ht => by
    have ee : (e, t) = (ι₀ (X := K)).app _ e :=
      Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (ht l).trans rfl)
    rw [ee, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, a₀, b₀]
  have side₁ : (∀ l, stdSimplex.asOrderHom t l = 1) →
      a.app _ (e, t) = b.app _ (e, t) := fun ht => by
    have ee : (e, t) = (ι₁ (X := K)).app _ e :=
      Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (ht l).trans rfl)
    rw [ee, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, a₁, b₁]
  have all : ∀ {v}, stdSimplex.asOrderHom t 0 = v → stdSimplex.asOrderHom t 1 = v →
      ∀ l, stdSimplex.asOrderHom t l = v := fun h₀ h₁ l => (two l).elim (· ▸ h₀) (· ▸ h₁)
  rcases two (stdSimplex.asOrderHom t 0) with t₀ | t₀
  · rcases two (stdSimplex.asOrderHom t 1) with t₁ | t₁
    · exact side₀ (all t₀ t₁)
    -- the diagonal of the square of the edge
    · let y : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (K.σ 0 e, (Δ[1] : SSet.{u}).σ 1 t)
      have y₂ : (K ⊗ Δ[1] : SSet.{u}).δ 2 y = (K.σ 0 (K.δ 1 e), t) :=
        Prod.ext (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)
          (δ_comp_σ_succ_apply (i := (1 : Fin 2)) t)
      have y₀ : (K ⊗ Δ[1] : SSet.{u}).δ 0 y = (ι₁ (X := K)).app _ e :=
        Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 2)) e) (SSet.stdSimplex.ext _ _ fun l => by
          refine Eq.trans ?_ (rfl : (1 : Fin 2) = _)
          fin_cases l <;> exact t₁)
      have y₁ : (K ⊗ Δ[1] : SSet.{u}).δ 1 y = (e, t) :=
        Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 2)) e)
          (δ_comp_σ_self_apply (i := (1 : Fin 2)) t)
      have hid : t = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) :=
        SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exacts [t₀, t₁]
      have h₂ : ∀ (k : K _⦋0⦌) (c : K ⊗ Δ[1] ⟶ nerve J),
          c.app _ (K.σ 0 k, t) = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) :=
        fun k c => by
          refine Eq.trans ?_ (TwoCells.component_eq_app c k).symm
          refine congrArg (c.app _) (Prod.ext ?_ (hid.trans (SSet.stdSimplex.ext _ _ fun _ => rfl)))
          exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => K.map g.op k) (Subsingleton.elim _ _)
      have d₂ : a.app _ ((K ⊗ Δ[1] : SSet.{u}).δ 2 y) = b.app _ ((K ⊗ Δ[1] : SSet.{u}).δ 2 y) := by
        rw [y₂, h₂, h₂]
        exact congrArg Edge.edge (hc _)
      have d₀ : a.app _ ((K ⊗ Δ[1] : SSet.{u}).δ 0 y) = b.app _ ((K ⊗ Δ[1] : SSet.{u}).δ 0 y) := by
        rw [y₀, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, a₁, b₁]
      have key : a.app _ y = b.app _ y := by
        refine (StrictSegal.ofIsStrictSegal (nerve J)).spineInjective (SSet.Path.ext' fun i => ?_)
        fin_cases i
        · change (nerve J).map (SimplexCategory.mkOfSucc 0).op (a.app _ y) =
            (nerve J).map (SimplexCategory.mkOfSucc 0).op (b.app _ y)
          rw [show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by decide]
          exact ((δ_naturality_apply a 2 y).symm.trans d₂).trans (δ_naturality_apply b 2 y)
        · change (nerve J).map (SimplexCategory.mkOfSucc 1).op (a.app _ y) =
            (nerve J).map (SimplexCategory.mkOfSucc 1).op (b.app _ y)
          rw [show SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 by decide]
          exact ((δ_naturality_apply a 0 y).symm.trans d₀).trans (δ_naturality_apply b 0 y)
      rw [← y₁, δ_naturality_apply, δ_naturality_apply, key]
  · rcases two (stdSimplex.asOrderHom t 1) with t₁ | t₁
    · exact absurd (t₁ ▸ t₀ ▸ hm) (by decide)
    · exact side₁ (all t₀ t₁)

variable {X E : SSet.{u}} {p : E ⟶ nerve J} {π : X ⟶ nerve J}

/-- **Descent over the nerve of a category.**  A map that lies strictly over the first vertices
and inverts the operators fixing them descends by a transformation strictly over the base. -/
theorem exists_strict_descent (hp : IsIsofibration p) (Ψ : nerve X.Elements ⟶ E)
    (hΨ : ∀ e, FixesFirst X e → E.IsInvertibleEdge (Ψ.app _ e))
    (hπ : Ψ ≫ p = firstVertex X ≫ π) :
    ∃ (Φ : X ⟶ E) (η : nerve X.Elements ⊗ Δ[1] ⟶ E), ι₀ ≫ η = firstVertex X ≫ Φ ∧
      ι₁ ≫ η = Ψ ∧ Φ ≫ p = π ∧ η ≫ p = fst _ _ ≫ firstVertex X ≫ π ∧
        IsInvertibleTransformation η := by
  let κ : nerve X.Elements ⊗ Δ[1] ⟶ nerve J := fst _ _ ≫ firstVertex X ≫ π
  have hκ : IsInvertibleTransformation κ :=
    (MapEdge.isInvertibleTransformation_iff κ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).2 fun k => by
      rw [MapEdge.component_fst]
      exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨Φ, η, η₀, η₁, hΦ, hη, hcls⟩ := exists_descent_over hp π Ψ hΨ κ (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans hπ.symm) hκ
  exact ⟨Φ, η, η₀, η₁, hΦ, eq_of_cls_eq _ _ _ _ _ _ hcls, hη⟩

variable [Quasicategory E] {Φ : X ⟶ E} {Ψ : nerve X.Elements ⟶ E}
  {η : nerve X.Elements ⊗ Δ[1] ⟶ E}

/-- An edge of a descended map is invertible when the given map is invertible at the arrow from
the edge to its target. -/
theorem isInvertibleEdge_descended (η₀ : ι₀ ≫ η = firstVertex X ≫ Φ) (η₁ : ι₁ ≫ η = Ψ)
    (hη : IsInvertibleTransformation η) {x y : X _⦋0⦌} (e : Edge x y)
    (h : E.IsInvertibleEdge (Ψ.app _ (ComposableArrows.mk₁ (toTarget e)))) :
    E.IsInvertibleEdge (Φ.app _ e.edge) := by
  obtain ⟨hc, he⟩ := exists_edges_of_transformation η η₀ η₁ hη
  obtain ⟨w, -, d', hw, -, -, ⟨s⟩, ⟨t⟩⟩ := he e
  have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
  have iw := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hw)
  have ie : IsIso (Truncated.HomotopyCategory.homMk
      ((nerve.edgeMk (toTarget e)).map Ψ).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 h
  have : IsIso (Truncated.HomotopyCategory.homMk d'.toTruncated) :=
    Eq.mp (congrArg (fun m => IsIso m) e₁) (@IsIso.comp_isIso _ _ _ _ _ _ _ iw ie)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 (hc y))
  have : IsIso (Truncated.HomotopyCategory.homMk (e.map Φ).toTruncated) :=
    IsIso.of_isIso_fac_right e₂
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ this
  exact ⟨I.ofEq rfl⟩

/-- An edge of a descended map is coCartesian when the given map is coCartesian at the arrow
from the edge to its target. -/
theorem isCoCartesianEdge_descended {B : SSet.{u}} [Quasicategory B] {q : E ⟶ B}
    (hq : InnerFibration q) (η₀ : ι₀ ≫ η = firstVertex X ≫ Φ) (η₁ : ι₁ ≫ η = Ψ)
    (hη : IsInvertibleTransformation η) {x y : X _⦋0⦌} (e : Edge x y)
    (h : IsCoCartesianEdge q (Ψ.app _ (ComposableArrows.mk₁ (toTarget e)))) :
    IsCoCartesianEdge q (Φ.app _ e.edge) := by
  obtain ⟨hc, he⟩ := exists_edges_of_transformation η η₀ η₁ hη
  obtain ⟨w, -, d', hw, -, -, ⟨s⟩, ⟨t⟩⟩ := he e
  have hd' : IsCoCartesianEdge q d'.edge := by
    refine cast (congrArg (IsCoCartesianEdge q) s.d₁)
      (IsCoCartesianEdge.long_of_triangle hq s.simplex ?_ ?_)
    · rw [s.d₂]
      exact isCoCartesianEdge_of_isInvertibleEdge hq w ((isInvertibleEdge_iff_edge _).1 hw)
    · rw [s.d₀]
      exact h
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hc y)
  let I' := I.ofEq (hom' := vertexArrow η η₀ η₁ y) rfl
  have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I'.homInvId⟩
  have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
  obtain ⟨r⟩ := (TwoCells.nonempty_compStruct_iff d' I'.inv (e.map Φ)).2 (by
    rw [← e₂, Category.assoc, e₁]
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  change IsCoCartesianEdge q (e.map Φ).edge
  refine cast (congrArg (IsCoCartesianEdge q) r.d₁)
    (IsCoCartesianEdge.long_of_triangle hq r.simplex ?_ ?_)
  · rw [r.d₂]
    exact hd'
  · rw [r.d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hq I'.inv 
      ⟨Edge.InvStruct.ofEq
        (⟨vertexArrow η η₀ η₁ y, I'.invHomId, I'.homInvId⟩ : I'.inv.InvStruct) rfl⟩

/-- The value of a descended map at a vertex over `b` is, in the fibre over `b`, the given one. -/
theorem exists_invertible_fibre_edge_descended [InnerFibration p]
    (η₀ : ι₀ ≫ η = firstVertex X ≫ Φ) (η₁ : ι₁ ≫ η = Ψ)
    (hηp : η ≫ p = fst _ _ ≫ firstVertex X ≫ π)
    (hη : IsInvertibleTransformation η) (x : X _⦋0⦌) :
    ∃ e : (fibre p (π.app _ x) : SSet.{u}) _⦋1⦌,
      e.1 = (vertexArrow η η₀ η₁ x).edge ∧ IsInvertibleEdge (Edge.mk' e) := by
  refine exists_invertible_fibre_edge ((exists_edges_of_transformation η η₀ η₁ hη).1 x) ?_
  refine (SSet.yonedaEquiv_comp _ p).symm.trans ?_
  rw [Category.assoc, hηp]
  refine (component_fst_comp (firstVertex X ≫ π) (Pair.vertexElement x)).trans ?_
  exact congrArg (fun v => (nerve J).σ 0 (π.app _ v)) (Pair.firstVertex_vertexElement x)

omit [Quasicategory E] in
/-- Over a shape read in one fibre, the transformation of a descended map is an invertible
transformation in that fibre. -/
theorem exists_fibre_transformation [InnerFibration p]
    (hηp : η ≫ p = fst _ _ ≫ firstVertex X ≫ π) (hη : IsInvertibleTransformation η) {L : SSet.{u}}
    (a : L ⟶ nerve X.Elements) (b : (nerve J) _⦋0⦌)
    (ha : a ≫ firstVertex X ≫ π = SSet.const b) :
    ∃ h : L ⊗ Δ[1] ⟶ (fibre p b : SSet.{u}),
      h ≫ (fibre p b).ι = a ▷ Δ[1] ≫ η ∧ IsInvertibleTransformation h := by
  have hp : (a ▷ Δ[1] ≫ η) ≫ p = SSet.const b := by
    rw [Category.assoc, hηp, whiskerRight_fst_assoc, ha, SSet.comp_const]
  refine ⟨Subcomplex.lift (a ▷ Δ[1] ≫ η) (range_le_fibre p _ _ hp), Subcomplex.lift_ι _ _,
    fun k => ?_⟩
  obtain ⟨e, he, hi⟩ := exists_invertible_fibre_edge (q := p) (s := b)
    (hη.restrict a k) (by
      refine (SSet.yonedaEquiv_comp _ p).symm.trans ?_
      rw [Category.assoc, hp]
      refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (component_fst_comp (SSet.const b) k)
        |>.trans ?_
      · rw [SSet.comp_const, SSet.comp_const, SSet.comp_const]
      · exact congrArg _ (const_app_zero b k))
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext ?_) hi
  change e.1 = (fibre p b).ι.app (op ⦋1⦌) (SSet.yonedaEquiv
    (lift (SSet.const k) (𝟙 Δ[1]) ≫ Subcomplex.lift (a ▷ Δ[1] ≫ η) (range_le_fibre p _ _ hp)))
  rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι]
  exact he

omit [Quasicategory E] in
/-- An arrow of simplices over a degenerate edge gives a square with invertible sides in the
fibre, from the value of the descended map to that of the given one. -/
theorem exists_fibre_square [InnerFibration p] (η₀ : ι₀ ≫ η = firstVertex X ≫ Φ)
    (η₁ : ι₁ ≫ η = Ψ) (hηp : η ≫ p = fst _ _ ≫ firstVertex X ≫ π)
    (hη : IsInvertibleTransformation η) (f : (nerve X.Elements) _⦋1⦌) (b : (nerve J) _⦋0⦌)
    (hf : π.app _ ((firstVertex X).app _ f) = (nerve J).σ 0 b) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p b : SSet.{u}),
      (z.app _ (unitSquareEdge.{u} 0 0 1 0).edge).1 = Φ.app _ ((firstVertex X).app _ f) ∧
      (z.app _ (unitSquareEdge.{u} 0 1 1 1).edge).1 = Ψ.app _ f ∧
      (fibre p b : SSet.{u}).IsInvertibleEdge (z.app _ (unitSquareEdge.{u} 0 0 0 1).edge) ∧
      (fibre p b : SSet.{u}).IsInvertibleEdge (z.app _ (unitSquareEdge.{u} 1 0 1 1).edge) := by
  have ha : SSet.yonedaEquiv.symm f ≫ firstVertex X ≫ π = SSet.const b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.comp_app_apply, hf,
      ← Category.id_comp (SSet.const b : (Δ[1] : SSet.{u}) ⟶ nerve J), SSet.yonedaEquiv_comp,
      const_app_one]
  obtain ⟨z, hz, hzi⟩ := exists_fibre_transformation hηp hη (SSet.yonedaEquiv.symm f) b ha
  have side : ∀ i : Fin 2, (fibre p b : SSet.{u}).IsInvertibleEdge
      (z.app _ (unitSquareEdge.{u} i 0 i 1 le_rfl (Fin.zero_le _)).edge) := fun i => by
    refine cast (congrArg _ ?_) ((isInvertibleEdge_iff_edge _).1
      (hzi (SSet.stdSimplex.obj₀Equiv.symm i)))
    refine (SSet.yonedaEquiv_comp _ z).trans (congrArg (z.app _) ?_)
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have hs : (SSet.yonedaEquiv.symm f).app _ (SSet.yonedaEquiv (𝟙 _)) = f := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  refine ⟨z, ?_, ?_, side 0, side 1⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) _).trans ?_
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app η₀ _) _).trans
      (congrArg (fun w => Φ.app _ ((firstVertex X).app _ w)) hs))
    exact congrArg (η.app _) (Prod.ext (congrArg ((SSet.yonedaEquiv.symm f).app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) _).trans ?_
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app η₁ _) _).trans
      (congrArg (fun w => Ψ.app _ w) hs))
    exact congrArg (η.app _) (Prod.ext (congrArg ((SSet.yonedaEquiv.symm f).app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

end InfinityCat.SpanDescent
