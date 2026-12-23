/-
Paths lifted along fibrations and weak equivalences up to homotopy relative to their ends.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops
import Canon.FusionFieldTheory.Proofs.Powers.ColourSequence
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FamilyTransport
import Canon.Lemmas.FusionFieldTheory.FixedPoints.VertexLift

/-!
# Lifts of paths

Two paths of a Kan complex with the same ends have one arrow exactly when they bound a triangle
with a constant side.  So paths with one arrow are lifted along fibrations, points and paths
along squares of fibrations and weak equivalences, and homotopies along weak equivalences, all
up to the arrows of paths, that is up to homotopy relative to the ends.

## Main results

* `FusionFieldTheory.exists_triangle_of_pathArrow_eq`: paths with one arrow bound a triangle.
* `FusionFieldTheory.exists_path_over`: **paths over a path with one arrow.**
* `FusionFieldTheory.exists_point_over_square`: **points over points joined by paths.**
* `FusionFieldTheory.exists_path_trans`: composite paths and their cells.
* `FusionFieldTheory.exists_homotopy_of_map`: **homotopies through a weak equivalence.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra HigherCat
  CobordismLow.DualLink
open CartesianMonoidalCategory (lift fst snd)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {K : SSet.{0}}

/-- The map from the constant simplicial space on the points of one is the identity. -/
theorem constMap_constSimplicialSpace (K : SSet.{0}) :
    constMap (constSimplicialSpace K) = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- A path with given ends is the arrow of a morphism between them. -/
theorem exists_hom_pathArrow {hK : IsSegalSpace (constSimplicialSpace K)} {P : Δ[1] ⟶ K}
    {x y : K _⦋0⦌} (h₀ : intervalVertex 0 ≫ P = SSet.const x)
    (h₁ : intervalVertex 1 ≫ P = SSet.const y) :
    ∃ u : (⟨x⟩ : HoPoint hK) ⟶ ⟨y⟩, HoPoint.arrow u = pathArrow P :=
  HoPoint.exists_arrow_eq _ (pathEnd_eq_of_comp_eq h₀) (pathEnd_eq_of_comp_eq h₁)

/-- The sides of a triangle as composable paths. -/
theorem exists_hom_triangle {hK : IsSegalSpace (constSimplicialSpace K)} (T : Δ[2] ⟶ K) :
    ∃ (x : Fin 3 → HoPoint hK) (u : x 0 ⟶ x 1) (v : x 1 ⟶ x 2) (w : x 0 ⟶ x 2),
      HoPoint.arrow u = pathArrow (SSet.stdSimplex.δ 2 ≫ T) ∧
        HoPoint.arrow v = pathArrow (SSet.stdSimplex.δ 0 ≫ T) ∧
        HoPoint.arrow w = pathArrow (SSet.stdSimplex.δ 1 ≫ T) ∧ u ≫ v = w := by
  let x : Fin 3 → HoPoint hK := fun v ↦
    ⟨T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)⟩
  have hend : ∀ (a : Fin 3) (j : Fin 2), pathEnd (SSet.stdSimplex.δ a ≫ T) j =
      (x ((SimplexCategory.δ a).toOrderHom j)).point := fun a j ↦ by
    rw [pathEnd, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow (SSet.stdSimplex.δ 2 ≫ T))
    (p := x 0) (q := x 1) (hend 2 0) (hend 2 1)
  obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow (SSet.stdSimplex.δ 0 ≫ T))
    (p := x 1) (q := x 2) (hend 0 0) (hend 0 1)
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow (SSet.stdSimplex.δ 1 ≫ T))
    (p := x 0) (q := x 2) (hend 1 0) (hend 1 1)
  have e : ∀ {p q : HoPoint hK} (f : p ⟶ q) {P : Δ[1] ⟶ K}, HoPoint.arrow f = pathArrow P →
      HoPoint.arrow f = (pathArrow P).map (constMap (constSimplicialSpace K)) := fun f P h ↦ by
    rw [constMap_constSimplicialSpace, HoPoint.map_id_arrow_eq]
    exact h
  exact ⟨x, u, v, w, hu, hv, hw, HoPoint.comp_eq_of_pathTriangle (Z := constSimplicialSpace K)
    (hZ := hK) T u v w (e u hu) (e v hv) (e w hw)⟩

/-- An arrow after which an arrow of a constant simplicial space has the same class is an
identity. -/
theorem arrow_eq_id_of_comp_eq [SSet.KanComplex K] {hK : IsSegalSpace (constSimplicialSpace K)}
    {p q r : HoPoint hK} (u : p ⟶ q) (v : q ⟶ r) (w : p ⟶ r)
    (h : HoPoint.arrow u = HoPoint.arrow w) (e : u ≫ v = w) :
    HoPoint.arrow v = HoArrow.id q.point := by
  obtain rfl : q = r := congrArg HoPoint.mk (congrArg (fun a : HoArrow _ ↦ a.tgt) h)
  obtain rfl := HoPoint.arrow_injective h
  have := HoPoint.isIso_constSpace u
  rw [(cancel_epi u).1 (e.trans (Category.comp_id u).symm), HoPoint.arrow_id]

/-- **A triangle with a constant side joins paths with one arrow.** -/
theorem pathArrow_eq_of_triangle [SSet.KanComplex K] (T : Δ[2] ⟶ K) {y : K _⦋0⦌}
    (h₀ : SSet.stdSimplex.δ 0 ≫ T = SSet.const y) :
    pathArrow (SSet.stdSimplex.δ 1 ≫ T) = pathArrow (SSet.stdSimplex.δ 2 ≫ T) := by
  have hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  obtain ⟨x, u, v, w, hu, hv, hw, h⟩ := exists_hom_triangle (hK := hK) T
  rw [h₀, pathArrow_const] at hv
  have e₁ : (x 1).point = y := congrArg (fun a : HoArrow _ ↦ a.src) hv
  have e₂ : (x 2).point = y := congrArg (fun a : HoArrow _ ↦ a.tgt) hv
  have hc := HoPoint.isComposite_arrow u v
  rw [h, hu, hv, hw] at hc
  have hi := HoPoint.isComposite_arrow u (𝟙 (x 1))
  rw [Category.comp_id, HoPoint.arrow_id, e₁, hu] at hi
  exact HoArrow.IsComposite.unique hK hc hi

/-- **Paths with the same ends and one arrow bound a triangle with a constant side.** -/
theorem exists_triangle_of_pathArrow_eq [SSet.KanComplex K] {x y : K _⦋0⦌} {P Q : Δ[1] ⟶ K}
    (hP₀ : intervalVertex 0 ≫ P = SSet.const x) (hP₁ : intervalVertex 1 ≫ P = SSet.const y)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const x) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const y)
    (h : pathArrow P = pathArrow Q) :
    ∃ T : Δ[2] ⟶ K, SSet.stdSimplex.δ 2 ≫ T = P ∧ SSet.stdSimplex.δ 0 ≫ T = SSet.const y ∧
      SSet.stdSimplex.δ 1 ≫ T = Q := by
  let a : SSet.Edge x y := (edgeOfEndpoints P hP₀ hP₁).ofEq (SSet.yonedaEquiv_const _)
    (SSet.yonedaEquiv_const _)
  let c : SSet.Edge x y := (edgeOfEndpoints Q hQ₀ hQ₁).ofEq (SSet.yonedaEquiv_const _)
    (SSet.yonedaEquiv_const _)
  have ha : SSet.yonedaEquiv.symm a.edge = P := Equiv.symm_apply_apply _ _
  have hc : SSet.yonedaEquiv.symm c.edge = Q := Equiv.symm_apply_apply _ _
  obtain ⟨b, hb⟩ := Canon.PathGroupoid.cls_surjective
    (inv (Canon.PathGroupoid.cls a) ≫ Canon.PathGroupoid.cls c)
  obtain ⟨t⟩ := Canon.PathGroupoid.nonempty_compStruct (a := a) (b := b) (c := c) (by simp [hb])
  let T := SSet.yonedaEquiv.symm t.simplex
  have d₂ : SSet.stdSimplex.δ 2 ≫ T = P := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, ha]
  have d₁ : SSet.stdSimplex.δ 1 ≫ T = Q := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, hc]
  have d₀ : SSet.stdSimplex.δ 0 ≫ T = SSet.yonedaEquiv.symm b.edge := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  have hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  obtain ⟨x', u, v, w, hu, hv, hw, he⟩ := exists_hom_triangle (hK := hK) T
  rw [d₂] at hu
  rw [d₀] at hv
  rw [d₁] at hw
  have e₁ : (x' 1).point = y := (congrArg (fun a : HoArrow _ ↦ a.tgt) hu).trans
    (pathEnd_eq_of_comp_eq hP₁)
  have hid : HoPoint.arrow v = HoArrow.id y :=
    (arrow_eq_id_of_comp_eq u v w (by rw [hu, hw, h]) he).trans (congrArg HoArrow.id e₁)
  have hcls : Canon.PathGroupoid.cls b = 𝟙 _ := by
    rw [← Canon.PathGroupoid.cls_id]
    refine cls_eq_of_pathArrow_eq b (SSet.Edge.id y) ?_
    rw [yonedaEquiv_symm_id, pathArrow_const, ← hv, hid]
  obtain ⟨t'⟩ := Canon.PathGroupoid.nonempty_compStruct (a := a) (b := SSet.Edge.id y) (c := c) (by
    rw [Canon.PathGroupoid.cls_id, Category.comp_id, ← Category.comp_id (Canon.PathGroupoid.cls a),
      ← hcls, hb, IsIso.hom_inv_id_assoc])
  refine ⟨SSet.yonedaEquiv.symm t'.simplex, ?_, ?_, ?_⟩
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t'.d₂, ha]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t'.d₀, yonedaEquiv_symm_id]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t'.d₁, hc]

/-- **Paths over a path with one arrow.** Along a Kan fibration, a path whose image has the arrow
of a given path of the same ends is homotopic relative to its ends to a path over that one. -/
theorem exists_path_over {S S₁ : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex S₁] (p : S ⟶ S₁)
    [Fibration p] (g : Δ[1] ⟶ S) (G : Δ[1] ⟶ S₁)
    (hG : ∀ i, intervalVertex i ≫ G = intervalVertex i ≫ g ≫ p)
    (h : pathArrow G = pathArrow (g ≫ p)) :
    ∃ r : Δ[1] ⟶ S, (∀ i, intervalVertex i ≫ r = intervalVertex i ≫ g) ∧ r ≫ p = G ∧
      pathArrow r = pathArrow g := by
  have he : ∀ i, intervalVertex i ≫ g = SSet.const (pathEnd g i) := fun i ↦ eq_const_yonedaEquiv _
  have hgp : ∀ i, intervalVertex i ≫ g ≫ p =
      SSet.const (p.app (op ⦋0⦌) (pathEnd g i)) := fun i ↦ by
    rw [← Category.assoc, he, SSet.const_comp]
  obtain ⟨T, hT₂, hT₀, hT₁⟩ := exists_triangle_of_pathArrow_eq (hgp 0) (hgp 1)
    ((hG 0).trans (hgp 0)) ((hG 1).trans (hgp 1)) h.symm
  let t := SSet.yonedaEquiv T
  have ht : ∀ k, S₁.δ k t = SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ T) := fun k ↦
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm
  let c : S _⦋1⦌ := SSet.yonedaEquiv (SSet.const (pathEnd g 1))
  obtain ⟨x, hx, hxp⟩ := exists_horn_filler_over p (1 : Fin 3) t
    ![c, c, SSet.yonedaEquiv g]
    (fun j hj ↦ by
      fin_cases j
      · refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (ht 0).symm)
        rw [SSet.const_comp, hT₀]
      · exact absurd rfl hj
      · exact (SSet.yonedaEquiv_comp _ _).symm.trans
          ((congrArg SSet.yonedaEquiv hT₂.symm).trans (ht 2).symm))
    (fun j k hjk hj hk ↦ by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      change S.δ (1 : Fin 2) c = S.δ (0 : Fin 2) (SSet.yonedaEquiv g)
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        SSet.comp_const, SSet.stdSimplex.δ_zero_eq_const]
      exact congrArg SSet.yonedaEquiv (he 1).symm)
  let U := SSet.yonedaEquiv.symm x
  have hU : ∀ k, k ≠ 1 → SSet.stdSimplex.δ k ≫ U = SSet.yonedaEquiv.symm
      (![c, c, SSet.yonedaEquiv g] k) := fun k hk ↦ by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hx k hk]
  have hU₀ : SSet.stdSimplex.δ 0 ≫ U = SSet.const (pathEnd g 1) :=
    (hU 0 (by decide)).trans (Equiv.symm_apply_apply _ _)
  have hU₂ : SSet.stdSimplex.δ 2 ≫ U = g :=
    (hU 2 (by decide)).trans (Equiv.symm_apply_apply _ _)
  refine ⟨SSet.stdSimplex.δ 1 ≫ U, fun i ↦ ?_, ?_,
    (pathArrow_eq_of_triangle U hU₀).trans (congrArg pathArrow hU₂)⟩
  · fin_cases i
    · conv_rhs => rw [← hU₂]
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ U) (SSet.yonedaEquiv.injective ?_)
      ext k
      fin_cases k
      rfl
    · refine Eq.trans ?_ ((congrArg (intervalVertex 1 ≫ ·) hU₀).trans
        ((SSet.comp_const _ _).trans (he 1).symm))
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ U) (SSet.yonedaEquiv.injective ?_)
      ext k
      fin_cases k
      rfl
  · rw [Category.assoc, ← hT₁]
    refine congrArg (SSet.stdSimplex.δ 1 ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hxp

/-- A morphism between points of a constant simplicial space is the arrow of a path. -/
theorem exists_path_of_hom [SSet.KanComplex K] {hK : IsSegalSpace (constSimplicialSpace K)}
    {x y : HoPoint hK} (u : x ⟶ y) :
    ∃ R : Δ[1] ⟶ K, intervalVertex 0 ≫ R = SSet.const x.point ∧
      intervalVertex 1 ≫ R = SSet.const y.point ∧ pathArrow R = HoPoint.arrow u :=
  exists_pathArrow_eq (HoPoint.arrow u)

/-- **Points over points joined by paths.** In a square of a Kan fibration and a map, compared by
weak equivalences, a point below and a path from it to the image of a point give a point over it
and a path whose image has the arrow of the given one. -/
theorem exists_point_over_square {S S₁ R R₁ : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex S₁]
    [SSet.KanComplex R] [SSet.KanComplex R₁] (p : S ⟶ S₁) [Fibration p] (q : R ⟶ R₁)
    (a : S ⟶ R) (ha : IsWeakEquivalence a) (a₁ : S₁ ⟶ R₁) (ha₁ : IsWeakEquivalence a₁)
    (hpq : p ≫ a₁ = a ≫ q) (y : S₁ _⦋0⦌) (x : R _⦋0⦌) (g : Δ[1] ⟶ R₁)
    (g₀ : intervalVertex 0 ≫ g = SSet.const (a₁.app (op ⦋0⦌) y))
    (g₁ : intervalVertex 1 ≫ g = SSet.const (q.app (op ⦋0⦌) x)) :
    ∃ (D : S _⦋0⦌) (d : Δ[1] ⟶ R), p.app (op ⦋0⦌) D = y ∧
      intervalVertex 0 ≫ d = SSet.const (a.app (op ⦋0⦌) D) ∧
      intervalVertex 1 ≫ d = SSet.const x ∧ pathArrow (d ≫ q) = pathArrow g := by
  obtain ⟨c, hc⟩ := ha.bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨D₀, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq R hc
  have e₀ := intervalVertex_zero_comp_edge ε
  have e₁ := intervalVertex_one_comp_edge ε
  have hR : IsSegalSpace (constSimplicialSpace R) := isSegalSpace_const _
  have hR₁ : IsSegalSpace (constSimplicialSpace R₁) := isSegalSpace_const _
  let Q := HoPoint.map (hZ := hR) (hZ' := hR₁) (constSpaceMap q)
  have hQ : ∀ {z w : HoPoint hR} (f : z ⟶ w) {P : Δ[1] ⟶ R}, HoPoint.arrow f = pathArrow P →
      HoPoint.arrow (Q.map f) = pathArrow (P ≫ q) := fun f P hf ↦ by
    rw [HoPoint.arrow_map, hf, pathArrow_map]
  obtain ⟨u, hu⟩ := exists_hom_pathArrow (hK := hR) e₀ e₁
  obtain ⟨γ, hγ⟩ : ∃ γ : (⟨a₁.app (op ⦋0⦌) y⟩ : HoPoint hR₁) ⟶ Q.obj ⟨x⟩,
      HoPoint.arrow γ = pathArrow g :=
    exists_hom_pathArrow g₀ g₁
  have := HoPoint.isIso_constSpace γ
  -- the move of the point below
  obtain ⟨R₀, hR₀, hR₀', hR₀a⟩ := exists_path_of_hom (Q.map u ≫ inv γ)
  have hend : (Q.obj ⟨a.app (op ⦋0⦌) D₀⟩).point = a₁.app (op ⦋0⦌) (p.app (op ⦋0⦌) D₀) :=
    congrArg (fun t ↦ t.app (op ⦋0⦌) D₀) hpq.symm
  obtain ⟨k, k₀, k₁, hk⟩ := exists_path_map_eq ha₁ (IsComponentInclusion.of_isIso (𝟙 R₁)) R₀
    (x := p.app (op ⦋0⦌) D₀) (y := y)
    (by rw [Category.comp_id, hR₀, hend]) (by rw [Category.comp_id]; exact hR₀')
  rw [Category.comp_id, hR₀a] at hk
  obtain ⟨k', hk', hk'p⟩ := exists_path_lift p (SSet.const D₀) k
    (by rw [k₀, SSet.const_comp])
  let D := pathEnd k' 1
  have hD : intervalVertex 1 ≫ k' = SSet.const D := eq_const_yonedaEquiv _
  have hDy : p.app (op ⦋0⦌) D = y := eq_of_const_eq (by
    rw [← SSet.const_comp, ← hD, Category.assoc, hk'p, k₁])
  obtain ⟨κ, hκ⟩ := exists_hom_pathArrow (hK := hR) (P := k' ≫ a)
    (x := a.app (op ⦋0⦌) D₀) (y := a.app (op ⦋0⦌) D)
    (by rw [← Category.assoc, hk', SSet.const_comp]) (by rw [← Category.assoc, hD, SSet.const_comp])
  have := HoPoint.isIso_constSpace κ
  obtain ⟨d, d₀, d₁, hd⟩ := exists_path_of_hom (inv κ ≫ u)
  refine ⟨D, d, hDy, d₀, d₁, ?_⟩
  have hkq : HoPoint.arrow (Q.map κ) = HoPoint.arrow (Q.map u ≫ inv γ) := by
    rw [hQ κ hκ, ← hk, Category.assoc, ← hpq, ← Category.assoc, hk'p]
  rw [← hQ (inv κ ≫ u) hd.symm, ← hγ]
  have key : ∀ {b b' e' : HoPoint hR₁} (ξ : b ⟶ b') (η : b ⟶ e') (ξ' : b ⟶ b') (hξ : b' = b')
      (ζ : b' ⟶ e'), HoPoint.arrow ξ = HoPoint.arrow ξ' → η = ξ' ≫ ζ → ξ ≫ ζ = η :=
    fun ξ η ξ' _ ζ h e ↦ by rw [HoPoint.arrow_injective h, e]
  have hb : Q.obj (⟨a.app (op ⦋0⦌) D⟩ : HoPoint hR) = ⟨a₁.app (op ⦋0⦌) y⟩ :=
    congrArg HoPoint.mk ((congrArg (fun t ↦ t.app (op ⦋0⦌) D) hpq.symm).trans
      (congrArg (fun z ↦ a₁.app (op ⦋0⦌) z) hDy))
  have hκ' : Q.map κ ≫ eqToHom hb = Q.map u ≫ inv γ :=
    HoPoint.arrow_injective ((HoPoint.arrow_comp_eqToHom _ _).trans hkq)
  have : Q.map (inv κ ≫ u) = eqToHom hb ≫ γ := by
    rw [Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, hκ',
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [this, HoPoint.arrow_eqToHom_comp]

/-- **Composite paths**, whose cells in every Segal space are the composites of the cells of the
two paths. -/
theorem exists_path_trans [SSet.KanComplex K] {x y z : K _⦋0⦌} (g g' : Δ[1] ⟶ K)
    (h₀ : intervalVertex 0 ≫ g = SSet.const x) (h₁ : intervalVertex 1 ≫ g = SSet.const y)
    (h₀' : intervalVertex 0 ≫ g' = SSet.const y) (h₁' : intervalVertex 1 ≫ g' = SSet.const z) :
    ∃ g'' : Δ[1] ⟶ K, intervalVertex 0 ≫ g'' = SSet.const x ∧
      intervalVertex 1 ≫ g'' = SSet.const z ∧
      ∀ {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} (f : K ⟶ Z _⦋0⦌)
        {p q r : HoPoint hZ} (e₀ : pathEnd (g ≫ f) 0 = p.point)
        (e₁ : pathEnd (g ≫ f) 1 = q.point) (e₀' : pathEnd (g' ≫ f) 0 = q.point)
        (e₁' : pathEnd (g' ≫ f) 1 = r.point) (e₀'' : pathEnd (g'' ≫ f) 0 = p.point)
        (e₁'' : pathEnd (g'' ≫ f) 1 = r.point),
        HoPoint.pathCell (g'' ≫ f) e₀'' e₁'' =
          HoPoint.pathCell (g ≫ f) e₀ e₁ ≫ HoPoint.pathCell (g' ≫ f) e₀' e₁' := by
  have hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  obtain ⟨u, hu⟩ := exists_hom_pathArrow (hK := hK) h₀ h₁
  obtain ⟨v, hv⟩ := exists_hom_pathArrow (hK := hK) h₀' h₁'
  obtain ⟨g'', k₀, k₁, hg⟩ := exists_path_of_hom (u ≫ v)
  refine ⟨g'', k₀, k₁, fun {Z hZ} f {p q r} e₀ e₁ e₀' e₁' e₀'' e₁'' ↦ ?_⟩
  refine ((HoPoint.isComposite_arrow_iff _ _ _).1 ?_).symm
  have h := (HoPoint.isComposite_arrow u v).map (constSpaceMap f ≫ constMap Z)
  rw [← hg, hu, hv, ← HoArrow.map_map, ← HoArrow.map_map, ← HoArrow.map_map, pathArrow_map,
    pathArrow_map, pathArrow_map] at h
  rwa [HoPoint.arrow_pathCell, HoPoint.arrow_pathCell, HoPoint.arrow_pathCell]

/-- Paths with one arrow have one cell. -/
theorem pathCell_congr_arrow {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p q : HoPoint hZ} {γ γ' : Δ[1] ⟶ Z _⦋0⦌} (h : pathArrow γ = pathArrow γ')
    (h₀ : pathEnd γ 0 = p.point) (h₁ : pathEnd γ 1 = q.point) (h₀' : pathEnd γ' 0 = p.point)
    (h₁' : pathEnd γ' 1 = q.point) :
    HoPoint.pathCell γ h₀ h₁ = HoPoint.pathCell γ' h₀' h₁' :=
  HoPoint.arrow_injective (by rw [HoPoint.arrow_pathCell, HoPoint.arrow_pathCell, h])

/-- **Homotopies through a weak equivalence.** Maps into a Kan complex whose images along a weak
equivalence are homotopic are homotopic, by a homotopy whose image has at every point the arrow
of the given one. -/
theorem exists_homotopy_of_map {X X' W : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex X']
    {w : X ⟶ X'} (hw : IsWeakEquivalence w) (x x' : W ⟶ X) (H' : Δ[1] ⊗ W ⟶ X')
    (h₀ : pathSpace.incl W 0 ≫ H' = x ≫ w) (h₁ : pathSpace.incl W 1 ≫ H' = x' ≫ w) :
    ∃ H : Δ[1] ⊗ W ⟶ X, pathSpace.incl W 0 ≫ H = x ∧ pathSpace.incl W 1 ≫ H = x' ∧
      ∀ c : W _⦋0⦌, pathArrow (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const c) ≫ H ≫ w) =
        pathArrow (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const c) ≫ H') := by
  have hm := (Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map
    (L := W) ((Bridge.isWeakEquivalence_iff w).2 hw))
  have : SSet.KanComplex ((ihom W).obj X) := inferInstance
  have : SSet.KanComplex ((ihom W).obj X') := inferInstance
  let nm : ∀ {Y : SSet.{0}}, (W ⟶ Y) → (Δ[0] ⟶ (ihom W).obj Y) := fun f ↦
    MonoidalClosed.curry (fst W (Δ[0] : SSet.{0}) ≫ f)
  let P : Δ[1] ⟶ (ihom W).obj X' := MonoidalClosed.curry ((β_ W (Δ[1] : SSet.{0})).hom ≫ H')
  have hv : ∀ (i : Fin 2) {Y : SSet.{0}} (G : Δ[1] ⊗ W ⟶ Y) (f : W ⟶ Y),
      pathSpace.incl W i ≫ G = f →
        intervalVertex i ≫ MonoidalClosed.curry ((β_ W (Δ[1] : SSet.{0})).hom ≫ G) = nm f := by
    intro i Y G f hG
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
    rw [← hG, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ G) ?_
    ext n t <;> rfl
  have hn : ∀ f : W ⟶ X, ((MonoidalClosed.curry (fst W (Δ[0] : SSet.{0}) ≫ f)) ≫ (ihom W).map w) =
      nm (f ≫ w) := fun f ↦
    ((MonoidalClosed.curry_natural_right _ _).symm.trans
      (congrArg MonoidalClosed.curry (Category.assoc _ _ _)))
  obtain ⟨Q, Q₀, Q₁, hQ⟩ := exists_path_map_eq hm
    (IsComponentInclusion.of_isIso (𝟙 ((ihom W).obj X'))) P
    (x := SSet.yonedaEquiv (nm x)) (y := SSet.yonedaEquiv (nm x'))
    (by
      rw [Category.comp_id]
      exact (hv 0 H' _ h₀).trans ((hn x).symm.trans ((eq_const_yonedaEquiv _).trans
        (congrArg SSet.const (SSet.yonedaEquiv_comp _ _)))))
    (by
      rw [Category.comp_id]
      exact (hv 1 H' _ h₁).trans ((hn x').symm.trans ((eq_const_yonedaEquiv _).trans
        (congrArg SSet.const (SSet.yonedaEquiv_comp _ _)))))
  rw [Category.comp_id] at hQ
  let H := (β_ (Δ[1] : SSet.{0}) W).hom ≫ MonoidalClosed.uncurry Q
  have hH : MonoidalClosed.curry ((β_ W (Δ[1] : SSet.{0})).hom ≫ H) = Q := by
    simp [H, SymmetricCategory.symmetry_assoc]
  have hinj : ∀ i (f : W ⟶ X), intervalVertex i ≫ Q = SSet.const (SSet.yonedaEquiv (nm f)) →
      pathSpace.incl W i ≫ H = f := fun i f hi ↦ by
    rw [← eq_const_yonedaEquiv, ← hH, hv i H _ rfl] at hi
    have hi' := MonoidalClosed.curry_injective hi
    have : IsSplitEpi (fst W (Δ[0] : SSet.{0})) :=
      ⟨⟨⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
        CartesianMonoidalCategory.lift_fst _ _⟩⟩⟩
    exact (cancel_epi (fst W (Δ[0] : SSet.{0}))).1 hi'
  refine ⟨H, hinj 0 x Q₀, hinj 1 x' Q₁, fun c ↦ ?_⟩
  let ev : (ihom W).obj X' ⟶ X' :=
    lift (SSet.const c) (𝟙 _) ≫ (ihom.ev W).app X'
  have hev : ∀ G : Δ[1] ⊗ W ⟶ X',
      MonoidalClosed.curry ((β_ W (Δ[1] : SSet.{0})).hom ≫ G) ≫ ev =
        lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const c) ≫ G := fun G ↦ by
    rw [comp_lift_const_ev, MonoidalClosed.uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ G) ?_
    ext n t <;> rfl
  have hQw : MonoidalClosed.curry ((β_ W (Δ[1] : SSet.{0})).hom ≫ H ≫ w) = Q ≫ (ihom W).map w := by
    rw [← hH, ← MonoidalClosed.curry_natural_right]
    simp only [H, Category.assoc]
  rw [← hev (H ≫ w), hQw, ← pathArrow_map, hQ, pathArrow_map, hev]

end FusionFieldTheory
