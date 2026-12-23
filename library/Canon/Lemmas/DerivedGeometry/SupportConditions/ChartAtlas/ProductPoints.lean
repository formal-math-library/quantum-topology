import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteProducts
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteTriangles
import Canon.Lemmas.InfinityCat.StarDiagramLifts

/-!
# Points over finite products of discrete algebras

In a left fibration that takes finite products of algebras to products, finitely many points over
discrete algebras `R i` come from a point over an algebra with bijective map to `Π i, R i`, and
the edges into that point from a point over a discrete algebra are the families of edges into the
points at the factors, in the homotopy category.  So equations of composites at such a point hold
as soon as they hold at the factors.

## Main results

* `DerivedGeometry.isProductDiagram_starDiagram_discreteEdge`: products of discrete algebras.
* `DerivedGeometry.DiscretePoint.exists_product`: the point of a finite family of points.
* `DerivedGeometry.DiscretePoint.exists_edge_comp`: the edge of a family of edges.
* `DerivedGeometry.DiscretePoint.homMk_eq_of_comp_eq`: its uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Maps of algebras that are bijective onto the product give a product diagram of their discrete
animated algebras. -/
theorem isProductDiagram_starDiagram_discreteEdge {R : CommAlgCat.{u} k}
    {S : Fin n → CommAlgCat.{u} k} (π : ∀ i, R ⟶ S i)
    (hπ : Function.Bijective fun (a : R) i => (π i).hom a) :
    IsProductDiagram
      (starDiagram fun i : ULift.{u + 1} (Fin n) => discreteEdge (π i.down)) := by
  let Φ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ nerve (CommAlgCat.{u} k) :=
    starDiagram fun i => nerve.edgeMk (π i.down)
  have hΦ : Φ ≫ animatedAlgebras.ofAlgebraFunctor k =
      starDiagram fun i : ULift.{u + 1} (Fin n) => discreteEdge (π i.down) :=
    starDiagram_comp _ _ _ rfl fun _ => rfl
  rw [← hΦ]
  exact isProductDiagram_comp_ofAlgebraFunctor (isProductDiagram_of_bijective_legs Φ hπ)

/-- Families of maps into the factors come from maps into the product. -/
theorem exists_comp_eq_of_bijective {R Z : CommAlgCat.{u} k} {S : Fin n → CommAlgCat.{u} k}
    (π : ∀ i, R ⟶ S i) (h : Function.Bijective fun (a : R) i => (π i).hom a)
    (g : ∀ i, Z ⟶ S i) : ∃ φ : Z ⟶ R, ∀ i, φ ≫ π i = g i := by
  let F : R →ₐ[k] ∀ i, S i := AlgHom.pi fun i => (π i).hom
  refine ⟨CommAlgCat.ofHom
    ((AlgEquiv.ofBijective F h).symm.toAlgHom.comp (AlgHom.pi fun i => (g i).hom)),
    fun i => CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)⟩
  exact congrFun ((AlgEquiv.ofBijective F h).apply_symm_apply fun j => (g j).hom a) i

/-- Maps into the product are determined by their composites. -/
theorem hom_ext_of_bijective {R Z : CommAlgCat.{u} k} {S : Fin n → CommAlgCat.{u} k}
    (π : ∀ i, R ⟶ S i) (h : Function.Bijective fun (a : R) i => (π i).hom a) {φ ψ : Z ⟶ R}
    (hφψ : ∀ i, φ ≫ π i = ψ ≫ π i) : φ = ψ :=
  CommAlgCat.hom_ext (AlgHom.ext fun a => h.1 (funext fun i =>
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (hφψ i)) a))

/-- The edge of an identity is degenerate. -/
theorem discreteEdge_id_edge (R : CommAlgCat.{u} k) :
    (discreteEdge (𝟙 R)).edge = (animatedAlgebras k).σ 0 (discreteVertex R) :=
  congrArg Edge.edge ((congrArg (Edge.map · _) (nerve.edgeMk_id R)).trans (Edge.map_id _ _))

namespace DiscretePoint

variable {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- Edges of one class have one map. -/
theorem hom_eq_of_homMk_eq [Quasicategory P] {x y : DiscretePoint p} {e e' : Edge x.pt y.pt}
    (h : homMk (V := (truncation 2).obj P) e.toTruncated = homMk e'.toTruncated) :
    hom e = hom e' :=
  congrArg (fun f => x.ringIso.inv ≫ f ≫ y.ringIso.hom)
    (edgeMap_eq_of_homMk_eq (p ≫ animatedAlgebras.piZero k) h)

/-- The map of a composite class. -/
theorem hom_eq_of_comp_eq [Quasicategory P] {x y z : DiscretePoint p} {a : Edge x.pt y.pt}
    {b : Edge y.pt z.pt} {c : Edge x.pt z.pt}
    (h : homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated =
      homMk c.toTruncated) :
    hom a ≫ hom b = hom c := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  exact hom_comp t

variable (hp : leftFibrations p)
include hp

/-- Every class of edges contains one over its map. -/
theorem exists_edge_over_homMk [Quasicategory P] {x y : DiscretePoint p} (e : Edge x.pt y.pt) :
    ∃ e' : Edge x.pt y.pt, p.app _ e'.edge = (discreteEdge (hom e)).edge ∧
      homMk (V := (truncation 2).obj P) e'.toTruncated = homMk e.toTruncated := by
  obtain ⟨e', he', t⟩ := exists_edge_over hp e
  refine ⟨e', he', ?_⟩
  have h := (TwoCells.nonempty_compStruct_iff _ _ _).1 t
  exact ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.id_comp _)).symm.trans h

variable (hP : PreservesFiniteProductsOfPoints (Over.mk p)) {x : Fin n → DiscretePoint p}
include hP

/-- **A finite family of points comes from a point over the product of the algebras.** -/
theorem exists_product (x : Fin n → DiscretePoint p) {R : CommAlgCat.{u} k}
    (π : ∀ i, R ⟶ (x i).R) (hπ : Function.Bijective fun (a : R) i => (π i).hom a) :
    ∃ (y : P _⦋0⦌) (hy : p.app _ y = discreteVertex R) (e : ∀ i, Edge y (x i).pt),
      ∀ i, p.app _ (e i).edge = (discreteEdge (π i)).edge ∧
        hom (x := ⟨y, R, hy⟩) (e i) = π i := by
  have hprod := isProductDiagram_starDiagram_discreteEdge (R := R)
    (S := fun i => (x i).R) π hπ
  obtain ⟨y, e, hy, he⟩ := IsLocalAlong.exists_legs (W := Over.mk p) hp (hP n _ hprod)
    (z := fun i => (x i.down).pt) fun i => (x i.down).over
  exact ⟨y, hy, fun i => e ⟨i⟩,
    fun i => ⟨he ⟨i⟩, hom_eq_of_edge (x := ⟨y, R, hy⟩) (e := e ⟨i⟩) (he ⟨i⟩)⟩⟩

variable [Quasicategory P] {y : DiscretePoint p} (e : ∀ i, Edge y.pt (x i).pt)
  (hy : Function.Bijective fun (a : y.R) i => (hom (e i)).hom a)
include hy

/-- **Families of edges into the factors come from edges into the product.** -/
theorem exists_edge_comp (z : DiscretePoint p) (g : ∀ i, Edge z.pt (x i).pt) :
    ∃ g' : Edge z.pt y.pt, ∀ i,
      homMk (V := (truncation 2).obj P) g'.toTruncated ≫ homMk (e i).toTruncated =
        homMk (g i).toTruncated := by
  choose e' he' hee' using fun i => exists_edge_over_homMk hp (e i)
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_bijective (R := y.R) (Z := z.R)
    (S := fun i => (x i).R) (fun i => hom (e i)) hy fun i => hom (g i)
  obtain ⟨w, hw, d, -, hd⟩ := exists_lift hp z φ
  choose f hf hdf using fun i => exists_factor hp (x := z) (y := ⟨w, y.R, hw⟩) d (g i)
    (φ := hom (x := y) (y := x i) (e i)) (by rw [hd, hφ])
  have : Quasicategory (Over.mk p).left := ‹Quasicategory P›
  obtain ⟨l, -, hl⟩ := IsLocalAlong.exists_edge_comp_legs (W := Over.mk p) hp
    (hP n _ (isProductDiagram_starDiagram_discreteEdge (R := y.R)
      (S := fun i => (x i).R) (fun i => hom (e i)) hy))
    hw y.over (fun i => f i.down) (fun i => e' i.down) (fun i => hf i.down) fun i => he' i.down
  obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj P) d.toTruncated ≫ homMk l.toTruncated)
  refine ⟨g', fun i => ?_⟩
  rw [hg', ← hee' i, Category.assoc]
  exact (congrArg (_ ≫ ·) (hl ⟨i⟩)).trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 (hdf i))

/-- **An edge into the product is determined by its composites to the factors.** -/
theorem homMk_eq_of_comp_eq {z : DiscretePoint p} {g g' : Edge z.pt y.pt}
    (h : ∀ i, homMk (V := (truncation 2).obj P) g.toTruncated ≫ homMk (e i).toTruncated =
      homMk g'.toTruncated ≫ homMk (e i).toTruncated) :
    homMk (V := (truncation 2).obj P) g.toTruncated = homMk g'.toTruncated := by
  have hgg : hom g = hom g' := by
    refine hom_ext_of_bijective (S := fun i => (x i).R) (fun i => hom (e i)) hy fun i => ?_
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj P) g.toTruncated ≫ homMk (e i).toTruncated)
    have h₁ := hom_eq_of_comp_eq (x := z) (y := y) (z := x i) (c := c) hc.symm
    have h₂ := hom_eq_of_comp_eq (x := z) (y := y) (z := x i) (c := c) ((h i).symm.trans hc.symm)
    exact h₁.trans h₂.symm
  choose e' he' hee' using fun i => exists_edge_over_homMk hp (e i)
  obtain ⟨g₁, hg₁, hgg₁⟩ := exists_edge_over_homMk hp g
  obtain ⟨g₂, hg₂, hgg₂⟩ := exists_edge_over_homMk hp g'
  rw [← hgg] at hg₂
  obtain ⟨w, hw, hgw⟩ := exists_factor hp (x := z) (y := y) (z := y) g₁ g₂ (φ := 𝟙 y.R) (by
    rw [Category.comp_id, hom_eq_of_homMk_eq hgg₁, hom_eq_of_homMk_eq hgg₂, hgg])
  have hgw' := (TwoCells.nonempty_compStruct_iff _ _ _).1 hgw
  obtain ⟨A, A₂, A₀, A₁, hA⟩ := exists_triangle_over_discrete hp hg₁ hw
    (by rw [Category.comp_id]; exact hg₂) hgw'
  have legs : ∀ i, ∃ s : P _⦋2⦌, P.δ 2 s = w.edge ∧ P.δ 0 s = (e' i).edge ∧
      P.δ 1 s = (e' i).edge ∧
      p.app _ s = (animatedAlgebras k).σ 0 (discreteEdge (hom (e i))).edge := by
    intro i
    obtain ⟨c₀, hc₀⟩ := TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj P) g₁.toTruncated ≫ homMk (e' i).toTruncated)
    obtain ⟨c, hc, hcc₀⟩ := exists_edge_over_homMk hp c₀
    rw [← hom_eq_of_comp_eq (x := z) (y := y) (z := x i) (c := c₀) hc₀.symm, hom_eq_of_homMk_eq hgg₁,
      hom_eq_of_homMk_eq (hee' i)] at hc
    obtain ⟨C, C₂, C₀, C₁, hC⟩ := exists_triangle_over_discrete hp hg₁ (he' i) hc
      (hcc₀.trans hc₀).symm
    obtain ⟨B, B₂, B₀, B₁, hB⟩ := exists_triangle_over_discrete hp hg₂ (he' i) hc (by
      rw [hcc₀, hc₀, hgg₁, hgg₂, hee' i, h i])
    let τ := (animatedAlgebras k).σ 1 (discreteTriangle (hom g) (hom (e i)))
    obtain ⟨ρ, ρ₁, ρ₂, ρ₃, hρ⟩ := (hp.isCoCartesianEdge g₁.edge).exists_three_simplex B C A A₂
      (C₂.trans A₂.symm) (B₂.trans A₁.symm) (B₁.trans C₁.symm) τ
      ((δ_comp_σ_self_apply (i := (1 : Fin 3)) _).trans hB.symm)
      ((δ_comp_σ_succ_apply (i := (1 : Fin 3)) _).trans hC.symm)
      ((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (1 : Fin 2)) (by decide) _).trans
        ((congrArg _ (δ_two_discreteTriangle _ _)).trans
          ((σ_one_discreteEdge _).trans hA.symm)))
    refine ⟨P.δ 0 ρ, ?_, ?_, ?_, ?_⟩
    · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) ρ).symm.trans
        ((congrArg (P.δ 0) ρ₃).trans A₀)
    · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl ρ).symm.trans
        ((congrArg (P.δ 0) ρ₁).trans B₀)
    · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) ρ).symm.trans
        ((congrArg (P.δ 0) ρ₂).trans C₀)
    · rw [δ_naturality_apply, hρ]
      refine (δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (0 : Fin 2)) le_rfl _).trans ?_
      exact congrArg _ (δ_zero_discreteTriangle _ _)
  choose S S₂ S₀ S₁ hS using legs
  have : Quasicategory (Over.mk p).left := ‹Quasicategory P›
  have hw1 : homMk (V := (truncation 2).obj P) w.toTruncated = 𝟙 _ :=
    IsLocalAlong.homMk_eq_id_of_legs (W := Over.mk p) hp
      (hP n _ (isProductDiagram_starDiagram_discreteEdge (R := y.R)
        (S := fun i => (x i).R) (fun i => hom (e i)) hy))
      y.over (fun i => e' i.down) (fun i => he' i.down) w (hw.trans (discreteEdge_id_edge _))
      (fun i => S i.down) (fun i => S₂ i.down) (fun i => S₀ i.down) (fun i => S₁ i.down)
      fun i => hS i.down
  rw [hw1, Category.comp_id] at hgw'
  rw [← hgg₁, ← hgg₂, hgw']

end DiscretePoint

end DerivedGeometry

end
