/-
Maps which lift simplices up to a vertical homotopy relative to the boundary.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# Lifts up to vertical homotopies relative to boundaries

A map `f` over `q` lifts simplices up to vertical homotopy when vertices lift and a simplex with
a lift of its boundary has a lift extending it, with a homotopy from its image which is constant
on the boundary and lies over a constant one.  The property passes to pullbacks along maps of the
base and makes a map of quasicategories a categorical equivalence.

## Main results

* `SSet.HasVerticalLifts.of_isPullback`
* `SSet.HasVerticalLifts.isCategoricalEquivalence`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace SSet

variable {X Y S : SSet.{u}}

/-- Lifts of vertices, and of simplices relative to their boundaries up to homotopies which are
constant on the boundaries and in the base. -/
structure HasVerticalLifts (f : X ⟶ Y) (q : Y ⟶ S) : Prop where
  vertex : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌, f.app _ x = y
  simplex : ∀ (k : ℕ) (a : (∂Δ[k + 1] : SSet.{u}) ⟶ X) (y : (Δ[k + 1] : SSet.{u}) ⟶ Y),
    a ≫ f = (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ y →
      ∃ (z : (Δ[k + 1] : SSet.{u}) ⟶ X) (W : (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Y),
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ z = a ∧ ι₀ ≫ W = z ≫ f ∧ ι₁ ≫ W = y ∧
          (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ W = fst _ _ ≫ a ≫ f ∧
            W ≫ q = fst _ _ ≫ y ≫ q

/-- Lifts up to vertical homotopy pass to pullbacks along maps of the base. -/
theorem HasVerticalLifts.of_isPullback {X' Y' S' : SSet.{u}} {f : X ⟶ Y} {q : Y ⟶ S}
    {f' : X' ⟶ Y'} {q' : Y' ⟶ S'} {g : S' ⟶ S} {gX : X' ⟶ X} {gY : Y' ⟶ Y}
    (hX : IsPullback gX (f' ≫ q') (f ≫ q) g) (hY : IsPullback gY q' q g)
    (e : f' ≫ gY = gX ≫ f) (h : HasVerticalLifts f q) : HasVerticalLifts f' q' where
  vertex y := by
    obtain ⟨x, hx⟩ := h.vertex (gY.app _ y)
    obtain ⟨x', h₁, h₂⟩ := Types.exists_of_isPullback (hX.map ((evaluation _ _).obj _)) x
      (q'.app _ y) ((congrArg (q.app _) hx).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hY.w _) y))
    refine ⟨x', Types.ext_of_isPullback (hY.map ((evaluation _ _).obj _)) ?_ h₂⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x').trans
      ((congrArg (f.app _) h₁).trans hx)
  simplex k a y w := by
    obtain ⟨z, W, hza, hW₀, hW₁, hWA, hWq⟩ := h.simplex k (a ≫ gX) (y ≫ gY) (by
      rw [Category.assoc, ← e, ← Category.assoc a, w, Category.assoc])
    have hz : z ≫ f ≫ q = (y ≫ q') ≫ g := by
      rw [← Category.assoc, ← hW₀, Category.assoc, hWq, ι₀_fst_assoc, Category.assoc, hY.w,
        Category.assoc]
    have hW : W ≫ q = (fst _ _ ≫ y ≫ q') ≫ g := by
      rw [hWq, Category.assoc, Category.assoc, Category.assoc, hY.w]
    refine ⟨hX.lift z (y ≫ q') hz, hY.lift W (fst _ _ ≫ y ≫ q') hW, hX.hom_ext ?_ ?_,
      hY.hom_ext ?_ ?_, hY.hom_ext ?_ ?_, hY.hom_ext ?_ ?_, hY.lift_snd _ _ _⟩
    · rw [Category.assoc, hX.lift_fst, hza]
    · rw [Category.assoc, hX.lift_snd, ← Category.assoc, ← w, Category.assoc]
    · rw [Category.assoc, hY.lift_fst, hW₀, Category.assoc, e, hX.lift_fst_assoc]
    · rw [Category.assoc, hY.lift_snd, ι₀_fst_assoc, Category.assoc, hX.lift_snd]
    · rw [Category.assoc, hY.lift_fst, hW₁]
    · rw [Category.assoc, hY.lift_snd, ι₁_fst_assoc]
    · rw [Category.assoc, hY.lift_fst, hWA, Category.assoc, Category.assoc, Category.assoc, e]
    · rw [Category.assoc, hY.lift_snd, whiskerRight_fst_assoc, Category.assoc, Category.assoc,
        ← Category.assoc (_ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) y q', ← w, Category.assoc]

open MonoidalClosed in
/-- A constant cylinder is a degenerate edge of maps. -/
theorem yonedaEquiv_curry_fst {K T : SSet.{u}} (g : K ⟶ T) :
    yonedaEquiv (curry (fst K Δ[1] ≫ g)) = (Edge.id (homVertex_o g)).edge := by
  refine yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
  refine Eq.trans ?_ (yonedaEquiv_symm_naturality_left (SimplexCategory.σ 0) (homVertex_o g))
  rw [homVertex_o, Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc]

variable {M N : SSet.{u}} [Quasicategory M] [Quasicategory N] {f : M ⟶ N} {q : N ⟶ S}

omit [Quasicategory M] in
/-- With lifts up to vertical homotopy the ends of invertible paths form a trivial fibration. -/
theorem HasVerticalLifts.rlp_pathEnd (h : HasVerticalLifts f q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathEnd f) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨H₀, hH₀, hHw⟩ := exists_homotopy_pathSpace a
  let H : Homotopy ((a ≫ pathStart f) ≫ f) ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ b) :=
    Homotopy.ofCylinder H₀.h (H₀.h₀.trans (Category.assoc _ _ _).symm) (H₀.h₁.trans sq.w)
  have hH : H.IsInvertible := fun x ↦
    isEquivalenceEdge_of_edge_eq (e := H₀.track x) rfl (hH₀ x)
  suffices ∃ (z : (Δ[m] : SSet.{u}) ⟶ M) (K : Homotopy (z ≫ f) b), K.IsInvertible ∧
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ z = a ≫ pathStart f ∧
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ K.h = H.h by
    obtain ⟨z, K, hK, hz, hKh⟩ := this
    obtain ⟨l, hl, hlb, hlp⟩ := exists_hom_pathSpace z K hK
    refine ⟨⟨⟨l, ?_, hlb⟩⟩⟩
    refine hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun w ↦ PathSimplex.ext ?_ ?_
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((congrArg (∂Δ[m].ι ≫ ·) hl).trans hz) n) w
    · show (l.app n (((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι).app n w)).path = (a.app n w).path
      rw [hlp, ← yonedaEquiv_symm_comp, comp_whiskerRight_assoc, hKh]
      exact hHw n w
  obtain ⟨y', L, hL, hy', hLi⟩ := exists_homotopy_extension ∂Δ[m].ι b H hH
  match m, a, b, H, y', L, hL, hy', hLi with
  | 0, a, b, H, y', L, hL, hy', hLi =>
    obtain ⟨x, hx⟩ := h.vertex (yonedaEquiv b)
    have hxb : yonedaEquiv.symm x ≫ f = b := by
      rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
    have he : ∀ {n : SimplexCategoryᵒᵖ}, IsEmpty ((∂Δ[0] : SSet.{u}).obj n) := fun {n} ↦
      ⟨fun w ↦ by simpa [boundary_zero] using w.2⟩
    refine ⟨yonedaEquiv.symm x, Homotopy.ofCylinder (fst _ _ ≫ b)
      (by rw [ι₀_fst_assoc, hxb]) (by rw [ι₁_fst_assoc]), fun c ↦ ?_, ?_, ?_⟩
    · exact isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant b).track c) rfl
        (Homotopy.isInvertible_constant b c)
    · exact hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun w ↦ he.elim w
    · exact hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun w ↦ he.elim w.1
  | k + 1, a, b, H, y', L, hL, hy', hLi =>
    obtain ⟨z, W, hz, hW₀, hW₁, hWA, -⟩ := h.simplex k (a ≫ pathStart f) y' hy'.symm
    let K₀ : Homotopy (z ≫ f) y' := Homotopy.ofCylinder W hW₀ hW₁
    have hK₀ : K₀.IsInvertible := fun c ↦ by
      let c' : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌ := ⟨c, by
        rw [boundary_obj_eq_univ 0 (k + 1)]; trivial⟩
      refine isEquivalenceEdge_of_edge_eq ?_
        (Homotopy.isInvertible_constant ((a ≫ pathStart f) ≫ f) c')
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hWA (op ⦋1⦌))
        (((Edge.id c').edge, stdSimplex.objMk₁ 1) :
          ((∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌)).symm.trans rfl
    let p := (MonoidalClosed.pre ((∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι)).app N
    have hz' : (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ z ≫ f =
        (a ≫ pathStart f) ≫ f := by rw [← Category.assoc, hz]
    let d : Edge (p.app _ (homVertex_o (z ≫ f))) (p.app _ (homVertex_o b)) :=
      H.edgeOfMaps.ofEq ((congrArg homVertex_o hz'.symm).trans (pre_app_homVertex _ _).symm)
        (pre_app_homVertex _ b).symm
    have e₀ : (K₀.edgeOfMaps.map p).edge =
        (Edge.id (homVertex_o ((a ≫ pathStart f) ≫ f))).edge :=
      (K₀.edgeOfMaps_pre _).trans ((congrArg (fun g ↦ yonedaEquiv (MonoidalClosed.curry g))
        hWA).trans (yonedaEquiv_curry_fst _))
    have e₁ : (L.edgeOfMaps.map p).edge = H.edgeOfMaps.edge :=
      (L.edgeOfMaps_pre _).trans (congrArg (fun g ↦ yonedaEquiv (MonoidalClosed.curry g)) hLi)
    have t : Edge.CompStruct (K₀.edgeOfMaps.map p) (L.edgeOfMaps.map p) d :=
      (Edge.CompStruct.idComp H.edgeOfMaps).ofEq e₀.symm e₁.symm rfl
    obtain ⟨c, hc, ⟨s⟩⟩ := exists_composite_over K₀.edgeOfMaps L.edgeOfMaps t
    obtain ⟨K, rfl⟩ := Homotopy.edgeOfMaps_surjective c
    refine ⟨z, K, Homotopy.isInvertible_of_edgeOfMaps
      ((Canon.isEquivalenceEdge_iff_isIso_homMk _).2 ?_), hz,
      Homotopy.h_eq_of_edge_eq (H := K.precomp _) ((K.edgeOfMaps_pre _).symm.trans hc)⟩
    show IsIso (HoCat.cls K.edgeOfMaps)
    rw [← HoCat.cls_comp s]
    have := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 hK₀.isEquivalenceEdge_funEdge
    have := (Canon.isEquivalenceEdge_iff_isIso_homMk _).1 hL.isEquivalenceEdge_funEdge
    infer_instance

/-- A map of quasicategories with lifts up to vertical homotopy is a categorical equivalence. -/
theorem HasVerticalLifts.isCategoricalEquivalence (h : HasVerticalLifts f q) :
    IsCategoricalEquivalence_o f := by
  have hs := rlp_pathStart f
  have : Quasicategory (pathSpace_o f) := quasicategory_of_rlp hs
  have hc : IsCategoricalEquivalence_o (constPath f) := by
    refine IsCategoricalEquivalence_o.of_comp (isCategoricalEquivalence_of_rlp hs) ?_
    rw [show constPath f ≫ pathStart f = 𝟙 M from
      NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ rfl)]
    exact isCategoricalEquivalence_of_isIso _
  exact constPath_pathEnd f ▸ hc.comp (isCategoricalEquivalence_of_rlp h.rlp_pathEnd)

end SSet
