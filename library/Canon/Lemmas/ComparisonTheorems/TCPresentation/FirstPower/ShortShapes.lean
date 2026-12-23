/-
Algebras of short shapes are composite.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveFactorisation
import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.TerminalColimit
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison

/-!
# Algebras of short shapes are composite

In a shape with all lengths at most one there is nothing to compose: every morphism from the corolla
is cellular, so the value of an algebra at such a morphism is the last of the values of which it is
the colimit.

## Main results

* `ComparisonTheorems.TCPresentation.isColimitCocone_of_isTerminal`: a cocone on a diagram with a terminal
  index is a colimit cocone if its leg there is invertible.
* `ComparisonTheorems.TCPresentation.isComposite_of_le_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.TCPresentation

open InfinityCat FurtherNotions.GluedExcision

/-- In a triangle of a quasicategory whose long side is invertible, one short side is invertible if
the other is. -/
theorem isInvertibleEdge_of_long_side {X : SSet.{u}} [Quasicategory X] (τ : X _⦋2⦌)
    (h₁ : X.IsInvertibleEdge (X.δ 1 τ)) :
    X.IsInvertibleEdge (X.δ 2 τ) ↔ X.IsInvertibleEdge (X.δ 0 τ) := by
  let a : Edge (X.δ 1 (X.δ 2 τ)) (X.δ 0 (X.δ 2 τ)) := Edge.mk' _
  let b : Edge (X.δ 0 (X.δ 2 τ)) (X.δ 0 (X.δ 0 τ)) := Edge.mk (X.δ 0 τ)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).symm rfl
  let l : Edge (X.δ 1 (X.δ 2 τ)) (X.δ 0 (X.δ 0 τ)) := Edge.mk (X.δ 1 τ)
    (δ_comp_δ_self_apply (i := (1 : Fin 2)) τ) (δ_comp_δ_self_apply (i := (0 : Fin 2)) τ).symm
  have h := Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) (e₀₂ := l) τ rfl rfl rfl).toTruncated
  have hl := (SSet.isInvertibleEdge_iff_isIso_homMk l).1 h₁
  rw [← h] at hl
  refine (SSet.isInvertibleEdge_iff_isIso_homMk a).trans (Iff.trans ?_
    (SSet.isInvertibleEdge_iff_isIso_homMk b).symm)
  exact ⟨fun _ => IsIso.of_isIso_comp_left (Truncated.HomotopyCategory.homMk a.toTruncated) _,
    fun _ => IsIso.of_isIso_comp_right _ (Truncated.HomotopyCategory.homMk b.toTruncated)⟩

/-- The side of a triangle over a vertex. -/
theorem δ_yonedaEquiv_lift_const {K X : SSet.{u}} (σ : K ⊗ Δ[2] ⟶ X) (k : K _⦋0⦌) (i : Fin 3) :
    X.δ i (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
      yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (K ◁ stdSimplex.δ i) ≫ σ) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- A cocone on a diagram whose index category has a terminal object `t` is a colimit cocone if its
leg at `t` is invertible. -/
theorem isColimitCocone_of_isTerminal {J : Type u} [Category.{0} J] {X : SSet.{u}} [Quasicategory X]
    {t : J} (ht : IsTerminal t) {h : nerve J ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (h₁ : ι₁ ≫ h = SSet.const x)
    (hx : X.IsInvertibleEdge
      (yonedaEquiv (lift (SSet.const (nerveEquiv.symm t)) (𝟙 Δ[1]) ≫ h))) :
    IsColimitCocone h x := by
  let α : 𝟭 J ⟶ (Functor.const J).obj t :=
    { app := fun _ => ht.from _, naturality := fun _ _ _ => ht.hom_ext _ _ }
  have hc := isColimitCocone_nerveHomotopy_of_isTerminal ht α (ι₀ ≫ h)
  have h₀ : ι₀ ≫ h = ι₀ ≫ nerveHomotopy α ≫ ι₀ ≫ h := by
    rw [ι₀_nerveHomotopy_assoc]
    rfl
  obtain ⟨u, σ, e₂, e₀, e₁⟩ := exists_isFollowedBy hc h₀ h₁
  refine (isColimitCocone_iff_isInvertibleEdge hc h₀ h₁ ⟨σ, e₂, e₀, e₁⟩).2
    ((isInvertibleEdge_iff_edge u).2 ?_)
  have e := δ_yonedaEquiv_lift_const (K := nerve J) σ (nerveEquiv.symm t)
  have H := isInvertibleEdge_of_long_side (X := X)
    (yonedaEquiv (lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ σ))
  have d₂ := (e 2).trans (congrArg (fun g => yonedaEquiv (lift _ (𝟙 _) ≫ g)) e₂)
  have d₁ := (e 1).trans (congrArg (fun g => yonedaEquiv (lift _ (𝟙 _) ≫ g)) e₁)
  have d₀ := ((e 0).trans (congrArg (fun g => yonedaEquiv (lift _ (𝟙 _) ≫ g)) e₀)).trans
    (edge_component_constEdge u _)
  refine d₀ ▸ (H (d₁ ▸ hx)).1 (d₂ ▸ ?_)
  have := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ι₀ ≫ h) (lift_const_nerveHomotopy_of_isTerminal ht α)).trans
      (SSet.const_comp _ _))
  exact (congrArg X.IsInvertibleEdge ((congrArg SSet.yonedaEquiv this).trans
    (yonedaEquiv_const_edge _))).mpr ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- Every morphism from the corolla to a short shape is cellular. -/
theorem isCellular_of_le_one (hI : ∀ i, (I i).len ≤ 1) (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I) :
    DeltaN.IsCellular ξ := fun k i =>
  (Nat.lt_succ_iff.1 ((ξ k).toOrderHom i.succ).isLt).trans ((hI k).trans (Nat.le_add_left 1 _))

/-- With good relative tensor products an algebra of a short shape is composite. -/
theorem isComposite_of_le_one (hp : IsDeltaMonoidal n p)
    (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hI : ∀ i, (I i).len ≤ 1) {M : NDelta.over.{u} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj I) p M) : DeltaAlg.IsComposite p I M := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  refine ⟨hp, hg, hM, fun ξ => ?_⟩
  let a : DeltaN.ActCell ξ := ⟨⟨DeltaN.corolla n, 𝟙 _, ξ⟩, fun _ => ⟨rfl, rfl⟩,
    isCellular_of_le_one hI ξ, Category.id_comp _⟩
  have ha : IsInitial a := IsInitial.ofUniqueHom (fun b => ⟨b.act, Category.id_comp _, b.fac⟩)
    fun b g => Subtype.ext ((Category.id_comp g.1).symm.trans g.2.1)
  let y : (NDelta.over.{u} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk ξ))
  have hy : M.app _ y ∈ (deltaUnderlying n p).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff p _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hM.1 (op ⦋0⦌)) y)
  have hleg : ∀ b : DeltaN.ActCell ξ, p.app _ (yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (op b))) (𝟙 Δ[1]) ≫
        nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M)) = ComposableArrows.mk₁ b.act.op := by
    intro b
    have e := congrArg (fun f => yonedaEquiv (lift (SSet.const (nerveEquiv.symm (op b))) (𝟙 Δ[1]) ≫
      nerveCocone (DeltaN.ActCell.cocone ξ) ≫ f)) hM.1
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))).trans (e.trans ?_))
    refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).trans ((congrArg ((NDelta.overProj I).app _)
        (component_nerveHomotopy (DeltaN.ActCell.cocone ξ).ι (op b))).trans ?_))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨G, h, h₁, h₂, h₀, hx⟩ := ComparisonTheorems.CompositeAlgebra.exists_activeFactorisation hc
    (x := ⟨_, hy⟩) (g := nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M)
    ((ι₁_nerveCocone_assoc _ _).trans (SSet.const_comp _ _)) fun k => by
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
      exact (congrArg NDelta.IsActiveEdge (hleg b.unop)).mpr b.unop.2.1
  refine ⟨G, h, _, h₁, h₂, h₀, isColimitCocone_of_isTerminal (terminalOpOfInitial ha) hx ?_⟩
  let t : (nerve (DeltaN.ActCell ξ)ᵒᵖ) _⦋0⦌ := nerveEquiv.symm (op a)
  let l : (deltaUnderlying n p : SSet.{u}) _⦋1⦌ := yonedaEquiv (lift (SSet.const t) (𝟙 _) ≫ h)
  let τ := yonedaEquiv (lift (SSet.const t) (𝟙 _) ≫ G)
  have e := δ_yonedaEquiv_lift_const (K := nerve (DeltaN.ActCell ξ)ᵒᵖ) G t
  have d₁ := (e 1).trans (congrArg (fun g => yonedaEquiv (lift _ (𝟙 _) ≫ g)) h₁)
  have d₀ : C.δ 0 τ = l.1 := (e 0).trans
    ((congrArg (fun g => yonedaEquiv (lift _ (𝟙 _) ≫ g)) h₀).trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)))
  have hl : p.app _ l.1 = (NDelta.{u} n).σ 0 (NDelta.corolla n) :=
    (SSet.yonedaEquiv_comp (lift (SSet.const t) (𝟙 _) ≫ h) ((deltaUnderlying n p).ι ≫ p)).symm.trans
      ((congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (fibre_ι_comp p _)).trans
        (comp_const _ _))).trans (yonedaEquiv_const_edge _))
  have b₁ : (NDelta.{u} n).IsInvertibleEdge ((NDelta.{u} n).δ 1 (p.app _ τ)) := by
    rw [← δ_naturality_apply, d₁]
    exact (congrArg (NDelta.{u} n).IsInvertibleEdge ((hleg a).trans (congrArg Edge.edge
      (nerve.edgeMk_id (op (DeltaN.corolla.{u} n)))))).mpr ⟨Edge.InvStruct.invStructId _⟩
  have b₀ : (NDelta.{u} n).IsInvertibleEdge ((NDelta.{u} n).δ 0 (p.app _ τ)) := by
    rw [← δ_naturality_apply, d₀, hl]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  have c₁ : C.IsInvertibleEdge (C.δ 1 τ) := by
    have : yonedaEquiv (lift (SSet.const t) (𝟙 _) ≫ nerveCocone (DeltaN.ActCell.cocone ξ)) =
        (Edge.id y).edge := (component_nerveHomotopy (DeltaN.ActCell.cocone ξ).ι (op a)).trans
      (congrArg Edge.edge (nerve.edgeMk_id (op (Over.mk ξ))))
    refine (congrArg C.IsInvertibleEdge (d₁.trans ((congrArg SSet.yonedaEquiv
      (Category.assoc _ _ _).symm).trans ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (M.app _) this))))).mpr (LocalizationExistence.isInvertibleEdge_app M
          ⟨Edge.InvStruct.invStructId _⟩)
  have c₂ : C.IsInvertibleEdge (C.δ 2 τ) := by
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hc.1 (Edge.mk' (C.δ 2 τ)) ?_ ?_
    · rw [Edge.mk'_edge, e 2]
      exact (h₂ t).1
    · rw [Edge.mk'_edge, δ_naturality_apply]
      exact (isInvertibleEdge_of_long_side _ b₁).2 b₀
  have := (isInvertibleEdge_of_long_side τ c₁).1 c₂
  rw [d₀] at this
  obtain ⟨l', hl', H⟩ := exists_invertible_fibre_edge (q := p) (f := Edge.mk' l.1)
    ((isInvertibleEdge_iff_edge _).2 this) hl
  obtain rfl := Subtype.ext hl'
  exact (isInvertibleEdge_iff_edge _).1 H

end ComparisonTheorems.TCPresentation
