/-
The slice under an inert arrow onto the arrows that factor through its index.
-/
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.ArrowLabels
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertCylinders
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SquaresExtension

/-!
# Slices under a coCartesian edge with epimorphic index

Over pointed sets let `τ` be a coCartesian edge whose index is an epimorphism.  Restriction of the
slice under `τ` to its start is a trivial fibration onto any part of the slice under the start
whose arrows have indices that factor through the index of `τ` (compare Lurie, *Higher topos
theory*, 2.4.1.10).

## Main results

* `FieldTheoryResults.DefectTriple.InertSlices.exists_chain_cellsMap`.
* `FieldTheoryResults.DefectTriple.InertSlices.trivialFibrations_fromPreimage_cellsMap`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.InertSlices

open Squares (cells cellsMap vertexMap)
open InertCylinders (Factors edgeAt)

variable {D : SSet.{u}} (t : D ⟶ NFin.{u}) (τ : (Δ[1] : SSet.{u}) ⟶ D)

/-- The index of an edge, a chain of length one of pointed sets. -/
abbrev baseChain : ComposableArrows FinPtd.{u} 1 :=
  SSet.yonedaEquiv (τ ≫ (t : D ⟶ nerve FinPtd.{u}))

variable {t τ}

/-- Edges at vertices along a map of the vertices. -/
theorem edgeAt_comp {X X' Z : SSet.{u}} (f : X' ⟶ X) (H : X ⊗ Δ[1] ⟶ Z) (x : X' _⦋0⦌) :
    edgeAt (f ▷ Δ[1] ≫ H) x = edgeAt H (f.app _ x) := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [lift_whiskerRight_assoc, const_comp]

/-- The leg of a simplex of a slice given by a cylinder. -/
theorem legEdge_lift {K Z C : SSet.{u}} {p : K ⟶ C} (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) (z : Z _⦋0⦌) (k : K _⦋0⦌) :
    altSlice.legEdge ((altSlice.lift G v h₀ h₁).app _ z) k = edgeAt G (k, z) := by
  refine Eq.trans ?_ (component_eq_app_σ G _).symm
  refine congrArg (fun w => G.app _ ((w : (K ⊗ Z) _⦋1⦌), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
    (Prod.ext rfl ?_)
  exact (σ_naturality_apply (SSet.yonedaEquiv.symm z) (n := 0) 0 _).trans
    (congrArg (Z.σ 0) (yonedaEquiv_symm_app_id z))

/-- The start of the index. -/
theorem vertexMap_zero_comp :
    vertexMap (0 : Fin 2) ≫ τ ≫ (t : D ⟶ nerve FinPtd.{u}) =
      SSet.const (nerveEquiv.symm ((baseChain t τ).obj 0)) := by
  rw [const_comp]
  refine congrArg SSet.const ?_
  rw [← SSet.yonedaEquiv.symm_apply_apply (τ ≫ (t : D ⟶ nerve FinPtd.{u}))]
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (ComposableArrows.ext₀ rfl)

/-- **The indices of the two restrictions of an arrow under `τ`.** -/
theorem exists_chain_cellsMap (x : (cells (𝟙 D) τ) _⦋0⦌) :
    ∃ (y : FinPtd.{u}) (g : (baseChain t τ).obj 1 ⟶ y),
      ArrowLabels.chain t ((cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl).app _ x) =
        ComposableArrows.mk₁ g ∧
      ArrowLabels.chain t ((cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl).app _ x) =
        ComposableArrows.mk₁ ((baseChain t τ).hom ≫ g) := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq (SSet.yonedaEquiv.symm x)
  let t' : D ⟶ nerve FinPtd.{u} := t
  obtain ⟨g, hg₁, hg₀⟩ := InertCylinders.exists_factor (T := baseChain t τ) (H := G ≫ t')
    (c := v ≫ t')
    (by
      rw [reassoc_of% h₀]
      exact congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply (τ ≫ t')).symm)
    (by rw [reassoc_of% h₁]) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  have hc : ∀ i : Fin 2, ArrowLabels.chain t ((cellsMap (𝟙 D) (vertexMap i) rfl).app _ x) =
      edgeAt (G ≫ t') (stdSimplex.obj₀Equiv.symm i, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
    fun i => by
    have h : (cellsMap (𝟙 D) (vertexMap i) rfl).app _ x =
        (altSlice.lift G v h₀ h₁ ≫ cellsMap (𝟙 D) (vertexMap i) rfl).app _
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by
      rw [hG]
      exact congrArg _ (yonedaEquiv_symm_app_id x).symm
    rw [h, cellsMap, altSlice.lift_restrictTo]
    refine (congrArg (t'.app _) ((legEdge_lift _ _ _ _ _ _).trans (edgeAt_comp _ _ _))).trans ?_
    exact (SSet.yonedaEquiv_comp _ t').symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  exact ⟨_, g, (hc 1).trans hg₁, (hc 0).trans hg₀⟩

variable {B : SSet.{u}}

/-- **Arrows under the start lift to arrows under the edge.** -/
theorem exists_lift_cells [Quasicategory D] [Epi (baseChain t τ).hom]
    (hτ : IsCoCartesianEdge t (SSet.yonedaEquiv τ)) (A : B.Subcomplex)
    (a : (A : SSet.{u}) ⟶ cells (𝟙 D) τ) (b : B ⟶ cells (𝟙 D) (vertexMap 0 ≫ τ))
    (hab : a ≫ cellsMap (𝟙 D) (vertexMap 0) rfl = A.ι ≫ b)
    (hb : ∀ x : B _⦋0⦌, Factors (baseChain t τ) (ArrowLabels.chain t (b.app _ x))) :
    ∃ l : B ⟶ cells (𝟙 D) τ, A.ι ≫ l = a ∧ l ≫ cellsMap (𝟙 D) (vertexMap 0) rfl = b := by
  let t' : D ⟶ nerve FinPtd.{u} := t
  have : InnerFibration t' := innerFibration_of_quasicategory_nerve _
  obtain ⟨Ga, va, a₀, a₁, rfl⟩ := altSlice.exists_lift_eq a
  obtain ⟨Gb, vb, b₀, b₁, rfl⟩ := altSlice.exists_lift_eq b
  rw [cellsMap, altSlice.lift_restrictTo, altSlice.comp_lift] at hab
  obtain ⟨hG, rfl⟩ := altSlice.eq_of_lift_eq hab
  have hK : ∀ x : B _⦋0⦌,
      Factors (baseChain t τ) (edgeAt (Gb ≫ t') (stdSimplex.obj₀Equiv.symm 0, x)) := fun x => by
    refine (congrArg (Factors (baseChain t τ)) ?_).mp (hb x)
    refine (congrArg (t'.app _) (legEdge_lift _ _ _ _ _ _)).trans ?_
    exact (SSet.yonedaEquiv_comp _ t').symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  obtain ⟨V, v₀, v₁, hV⟩ := InertCylinders.exists_cylinder (T := baseChain t τ) (c := vb ≫ t')
    (Gb ≫ t')
    (by
      rw [reassoc_of% b₀]
      exact congrArg (fst _ _ ≫ ·) vertexMap_zero_comp)
    (by rw [reassoc_of% b₁]) hK
  have hT : SSet.yonedaEquiv.symm (baseChain t τ) = τ ≫ t' := SSet.yonedaEquiv.symm_apply_apply _
  have hVA : ((Δ[1] : SSet.{u}) ◁ A.ι) ▷ Δ[1] ≫ V = Ga ≫ t' := by
    refine InertCylinders.ext (T := baseChain t τ) (c := A.ι ≫ vb ≫ t') ?_ ?_ ?_ ?_ fun x => ?_
    · rw [ι₀_comp_assoc, v₀, whiskerLeft_fst_assoc]
    · rw [ι₁_comp_assoc, v₁, whiskerLeft_snd_assoc]
    · rw [reassoc_of% a₀]
      exact congrArg (fst _ _ ≫ ·) hT.symm
    · rw [reassoc_of% a₁]
    · let y : ((Δ[0] : SSet.{u}) ⊗ (A : SSet.{u})) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, x)
      refine Eq.trans (?_ : _ = edgeAt
        ((vertexMap (0 : Fin 2) ▷ (A : SSet.{u})) ▷ Δ[1] ≫
          ((Δ[1] : SSet.{u}) ◁ A.ι) ▷ Δ[1] ≫ V) y)
        (Eq.trans ?_ (edgeAt_comp (vertexMap (0 : Fin 2) ▷ (A : SSet.{u})) (Ga ≫ t') y))
      · exact (edgeAt_comp (vertexMap (0 : Fin 2) ▷ (A : SSet.{u}))
          (((Δ[1] : SSet.{u}) ◁ A.ι) ▷ Δ[1] ≫ V) y).symm
      · refine congrArg (edgeAt · y) ?_
        rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc, hV,
          reassoc_of% hG]
  -- The data on `A ⊗ Δ[1]` and both ends of `B ⊗ Δ[1]`.
  have huncurry : ∀ {Y : SSet.{u}} (h : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj D) d
      (s : (Δ[1] : SSet.{u}).obj d) (y : Y.obj d), (uncurry h).app d (s, y) =
        ((ihom.ev (Δ[1] : SSet.{u})).app D).app d (s, h.app d y) := fun h d s y => by
    rw [uncurry_eq]
    rfl
  have hcurry : ∀ {Y : SSet.{u}} (h : (Δ[1] : SSet.{u}) ⊗ Y ⟶ D) d
      (s : (Δ[1] : SSet.{u}).obj d) (y : Y.obj d),
      ((ihom.ev (Δ[1] : SSet.{u})).app D).app d (s, (curry h).app d y) = h.app d (s, y) :=
    fun h d s y => by rw [← huncurry, uncurry_curry]
  obtain ⟨f, hf₀, hf₁, hfA⟩ := exists_glueEnds A
    (curry ((α_ (Δ[1] : SSet.{u}) (A : SSet.{u}) Δ[1]).inv ≫ Ga))
    (curry (fst (Δ[1] : SSet.{u}) B ≫ τ)) (curry (snd (Δ[1] : SSet.{u}) B ≫ vb))
    (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry (Eq.trans (?_ : _ = ι₀ ≫ Ga) ?_)
      · ext d x
        rfl
      · rw [a₀, Category.comp_id, whiskerLeft_fst_assoc])
    (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry (Eq.trans (?_ : _ = ι₁ ≫ Ga) ?_)
      · ext d x
        rfl
      · rw [a₁, whiskerLeft_snd_assoc])
  let U := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let g : (Δ[1] : SSet.{u}) ⊗ (U : SSet.{u}) ⟶ D := uncurry f
  have g₀ : ∀ d s (y : (U : SSet.{u}).obj d), y.1.2 = endSimplex d 0 →
      g.app d (s, y) = τ.app d s := fun d s y h =>
    (huncurry f d s y).trans ((congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app D).app d (s, z))
      (hf₀ d y h)).trans (hcurry _ d s y.1.1))
  have g₁ : ∀ d s (y : (U : SSet.{u}).obj d), y.1.2 = endSimplex d 1 →
      g.app d (s, y) = vb.app d y.1.1 := fun d s y h =>
    (huncurry f d s y).trans ((congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app D).app d (s, z))
      (hf₁ d y h)).trans (hcurry _ d s y.1.1))
  have gA : ∀ d s (y : (U : SSet.{u}).obj d) (hy : y.1.1 ∈ A.obj d),
      g.app d (s, y) = Ga.app d ((s, ⟨y.1.1, hy⟩), y.1.2) := fun d s y hy =>
    (huncurry f d s y).trans ((congrArg (fun z => ((ihom.ev (Δ[1] : SSet.{u})).app D).app d (s, z))
      (hfA d y hy)).trans (hcurry _ d s _))
  have hcases : ∀ d (y : (U : SSet.{u}).obj d),
      (∃ i, y.1.2 = endSimplex d i) ∨ y.1.1 ∈ A.obj d := fun d y =>
    ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).imp exists_eq_endSimplex_of_mem_boundary id
  let w : B ⊗ Δ[1] ⟶ D :=
    lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst _ _)) (snd _ _) ≫ Gb
  have hΔ₀ : ∀ d (z z' : (Δ[0] : SSet.{u}).obj d), z = z' := fun d z z' =>
    SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
  have hwapp : ∀ d (y : (B ⊗ Δ[1] : SSet.{u}).obj d) (o : (Δ[0] : SSet.{u}).obj d),
      w.app d y = Gb.app d ((o, y.1), y.2) := fun d y o =>
    congrArg (fun z => Gb.app d ((z, y.1), y.2)) (hΔ₀ d _ _)
  have hA : ∀ z : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨l, hlU, hl₀, -⟩ := exists_lift_homotopy_zero (p := t') U hA g w
    ((α_ (Δ[1] : SSet.{u}) B Δ[1]).inv ≫ V)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
      let o : (Δ[0] : SSet.{u}).obj d := SSet.stdSimplex.isTerminalObj₀.from _ |>.app d y
      change g.app d ((vertexMap (0 : Fin 2)).app d o, y) = w.app d y.1
      rw [hwapp d y.1 o]
      rcases hcases d y with ⟨i, hi⟩ | hy
      · fin_cases i
        · rw [g₀ d _ y hi]
          exact (congrArg (fun z => Gb.app d ((o, y.1.1), z)) hi).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app b₀ d)
              ((o, y.1.1) : ((Δ[0] : SSet.{u}) ⊗ B).obj d) :) |>.symm
        · rw [g₁ d _ y hi]
          exact (congrArg (fun z => Gb.app d ((o, y.1.1), z)) hi).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app b₁ d)
              ((o, y.1.1) : ((Δ[0] : SSet.{u}) ⊗ B).obj d) :) |>.symm
      · rw [gA d _ y hy]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG d) (((o, ⟨y.1.1, hy⟩), y.1.2) :
              (((Δ[0] : SSet.{u}) ⊗ (A : SSet.{u})) ⊗ Δ[1]).obj d) :))
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      obtain ⟨s, y⟩ := x
      change t'.app d (g.app d (s, y)) = V.app d ((s, y.1.1), y.1.2)
      rcases hcases d y with ⟨i, hi⟩ | hy
      · fin_cases i
        · rw [g₀ d _ y hi]
          exact ((congrArg (fun z => V.app d ((s, y.1.1), z)) hi).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app
              (v₀.trans (congrArg (fst _ _ ≫ ·) hT)) d)
                ((s, y.1.1) : ((Δ[1] : SSet.{u}) ⊗ B).obj d) :)).symm
        · rw [g₁ d _ y hi]
          exact ((congrArg (fun z => V.app d ((s, y.1.1), z)) hi).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app v₁ d)
              ((s, y.1.1) : ((Δ[1] : SSet.{u}) ⊗ B).obj d) :)).symm
      · rw [gA d _ y hy]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hVA d)
          (((s, ⟨y.1.1, hy⟩), y.1.2) :
            (((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})) ⊗ Δ[1]).obj d) :).symm)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
      refine (congrArg (t'.app d)
        (hwapp d y (SSet.stdSimplex.isTerminalObj₀.from _ |>.app d y))).trans
        ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hV d)
        (((SSet.stdSimplex.isTerminalObj₀.from _ |>.app d y, y.1), y.2) :
          (((Δ[0] : SSet.{u}) ⊗ B) ⊗ Δ[1]).obj d) :).symm)
    fun n z _ hzU => by
      let z₀ : (U : SSet.{u}) _⦋0⦌ :=
        ⟨(B ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op z, hA _⟩
      have hz : z₀.1.2 = endSimplex (op ⦋0⦌) 0 := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        change z.2 0 = (0 : Fin 2)
        by_contra h
        refine hzU ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
        refine fun hr => absurd ?_ h
        obtain ⟨j, hj⟩ := hr 0
        exact le_antisymm ((stdSimplex.monotone_apply z.2 (Fin.zero_le j)).trans hj.le)
          (Fin.zero_le _)
      refine (congrArg (IsCoCartesianEdge t') ?_).mpr hτ
      refine congrArg SSet.yonedaEquiv ?_
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
      refine g₀ d s ((SSet.const z₀ : (Δ[1] : SSet.{u}) ⟶ _).app d s) ?_
      exact (congrArg ((Δ[1] : SSet.{u}).map _) hz).trans (map_endSimplex _ 0)
  have hval : ∀ d s (y : (U : SSet.{u}).obj d), l.app d (s, y.1) = g.app d (s, y) := fun d s y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hlU d)
      ((s, y) : ((Δ[1] : SSet.{u}) ⊗ (U : SSet.{u})).obj d) :)
  have hmem : ∀ d (x : B.obj d) (i : Fin 2), (x, endSimplex d i) ∈ U.obj d := fun d x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨altSlice.lift ((α_ (Δ[1] : SSet.{u}) B Δ[1]).hom ≫ l) vb ?_ ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (hval d x.1 ⟨(x.2, endSimplex d 0), hmem d x.2 0⟩).trans (g₀ d _ _ rfl)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (hval d x.1 ⟨(x.2, endSimplex d 1), hmem d x.2 1⟩).trans (g₁ d _ _ rfl)
  · rw [altSlice.comp_lift]
    congr 1
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨⟨s, ⟨x, hx⟩⟩, r⟩ := x
    exact (hval d s ⟨(x, r), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩).trans
      (gA d _ _ hx)
  · rw [cellsMap, altSlice.lift_restrictTo]
    congr 1
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨⟨o, x⟩, r⟩ := x
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ d)
      ((x, r) : (B ⊗ Δ[1] : SSet.{u}).obj d) :).trans (hwapp d _ o))
    rfl

/-- **Restriction to the start is a trivial fibration onto the arrows that factor.** -/
theorem trivialFibrations_fromPreimage_cellsMap [Quasicategory D] [Epi (baseChain t τ).hom]
    (hτ : IsCoCartesianEdge t (SSet.yonedaEquiv τ))
    (L : (cells (𝟙 D) (vertexMap 0 ≫ τ)).Subcomplex)
    (hL : ∀ c ∈ L.obj (op ⦋0⦌), Factors (baseChain t τ) (ArrowLabels.chain t c)) :
    trivialFibrations (L.fromPreimage (cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) (τ := τ) rfl)) := by
  intro Z B i hi
  have : Mono i := hi
  let A := Subcomplex.range i
  suffices HasLiftingProperty A.ι
      (L.fromPreimage (cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) (τ := τ) rfl)) from
    HasLiftingProperty.of_arrow_iso_left (Arrow.isoMk' i A.ι (asIso (Subcomplex.toRange i))
      (Iso.refl _) ((Category.comp_id _).symm.trans
        (congrArg (· ≫ 𝟙 _) (Subcomplex.toRange_ι i).symm))).symm _
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨l, hlA, hl⟩ := exists_lift_cells hτ A (a ≫ Subcomplex.ι _) (b ≫ L.ι)
    (by rw [Category.assoc, ← Subcomplex.fromPreimage_ι, reassoc_of% sq.w])
    fun x => hL _ (b.app _ x).2
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l ?_, ?_, ?_⟩
  · rintro d _ ⟨y, rfl⟩
    have hy := ConcreteCategory.congr_hom (NatTrans.congr_app hl d) y
    exact (congrArg (· ∈ L.obj d) hy).mpr (b.app d y).2
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
    exact (congrArg (A.ι ≫ ·) (Subcomplex.lift_ι _ _)).trans hlA
  · rw [← cancel_mono L.ι, Category.assoc, Subcomplex.fromPreimage_ι]
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (Subcomplex.lift_ι l _)).trans hl

end FieldTheoryResults.DefectTriple.InertSlices

end
