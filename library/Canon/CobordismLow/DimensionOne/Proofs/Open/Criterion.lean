import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Groupoid
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Maps to nerves of groupoids that contract spheres in two steps

A map from a Kan complex to the nerve of a groupoid is a weak equivalence when it is essentially
surjective on vertices and every sphere can be moved by one homotopy to a sphere which, by a
second homotopy, contracts to a vertex so that the arrows traced by the vertices commute with any
filling in the groupoid.

## Main results

* `CobordismLow.DimensionOne.nerve_cylinder_hom_ext`: homotopies into a nerve are fixed by their
  ends and the edges traced by vertices.
* `CobordismLow.DimensionOne.isWeakEquivalence_toNerve_of_contractions`: the criterion.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.modelCategoryQuillen HomotopicalAlgebra

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace CobordismLow.DimensionOne

variable {C : Type} [Category.{0} C]

/-- The edge that a vertex traces in a cylinder. -/
def traceEdge {K : SSet.{0}} (v : K _⦋0⦌) : (K ⊗ Δ[1]) _⦋1⦌ :=
  (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v,
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- Homotopies into a nerve are fixed by their two ends and the edges traced by vertices. -/
theorem nerve_cylinder_hom_ext {K : SSet.{0}} {h₁ h₂ : K ⊗ Δ[1] ⟶ nerve C}
    (h0 : SSet.ι₀ ≫ h₁ = SSet.ι₀ ≫ h₂) (h1 : SSet.ι₁ ≫ h₁ = SSet.ι₁ ≫ h₂)
    (hv : ∀ v, h₁.app _ (traceEdge v) = h₂.app _ (traceEdge v)) : h₁ = h₂ := by
  refine SSet.nerve_hom_ext_of_edges fun z ↦ ?_
  obtain ⟨e, b⟩ := z
  have H0 := congrArg (fun t ↦ t.app (op ⦋1⦌) e) h0
  have H1 := congrArg (fun t ↦ t.app (op ⦋1⦌) e) h1
  obtain ⟨a, c, hac, rfl⟩ : ∃ a c : Fin 2, ∃ hac : a ≤ c,
      b = SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a c hac) :=
    ⟨b 0, b 1, (SSet.stdSimplex.objEquiv b).toOrderHom.monotone (by decide),
      SSet.stdSimplex.objEquiv.injective (by
        rw [Equiv.apply_symm_apply]
        ext i
        fin_cases i <;> rfl)⟩
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hac ⊢
  · rw [show (e, SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 0 hac)) =
      SSet.ι₀.app (op ⦋1⦌) e from
      Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))]
    exact H0
  · -- the prism over an edge is filled by the 2-simplex through its first end and a traced edge
    let w : (K ⊗ Δ[1]) _⦋2⦌ := (K.map (SimplexCategory.σ (1 : Fin 2)).op e,
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 2)))
    have hw01 : (K ⊗ Δ[1]).map (SimplexCategory.δ (2 : Fin 3)).op w = SSet.ι₀.app _ e := by
      refine Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      change K.map _ (K.map _ e) = e
      rw [← CategoryTheory.comp_apply, ← K.map_comp, ← op_comp,
        show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
          ext i; fin_cases i <;> rfl, op_id, K.map_id]
      rfl
    have hw12 : (K ⊗ Δ[1]).map (SimplexCategory.δ (0 : Fin 3)).op w =
        traceEdge (K.map (SimplexCategory.δ (0 : Fin 2)).op e) := by
      refine Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      change K.map _ (K.map _ e) = K.map _ (K.map _ e)
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← K.map_comp, ← K.map_comp,
        ← op_comp, ← op_comp]
      rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) by
          ext i; fin_cases i <;> rfl]
    have hw02 : (K ⊗ Δ[1]).map (SimplexCategory.δ (1 : Fin 3)).op w =
        (e, SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 1 hac)) := by
      refine Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))
      change K.map _ (K.map _ e) = e
      rw [← CategoryTheory.comp_apply, ← K.map_comp, ← op_comp,
        show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
          ext i; fin_cases i <;> rfl, op_id, K.map_id]
      rfl
    have key : h₁.app _ w = h₂.app _ w := by
      refine ComposableArrows.ext₂_of_arrow ?_ ?_
      · have := congrArg (fun F : ComposableArrows C 1 ↦ Arrow.mk F.hom)
          ((NatTrans.naturality_apply h₁ (SimplexCategory.δ (2 : Fin 3)).op w).symm.trans
            ((congrArg (h₁.app _) hw01).trans (H0.trans ((congrArg (h₂.app _) hw01).symm.trans
              (NatTrans.naturality_apply h₂ _ w)))))
        exact this
      · have := congrArg (fun F : ComposableArrows C 1 ↦ Arrow.mk F.hom)
          ((NatTrans.naturality_apply h₁ (SimplexCategory.δ (0 : Fin 3)).op w).symm.trans
            ((congrArg (h₁.app _) hw12).trans ((hv _).trans ((congrArg (h₂.app _) hw12).symm.trans
              (NatTrans.naturality_apply h₂ _ w)))))
        exact this
    rw [← hw02, NatTrans.naturality_apply, NatTrans.naturality_apply, key]
  · exact absurd hac (by decide)
  · rw [show (e, SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 1 1 hac)) =
      SSet.ι₁.app (op ⦋1⦌) e from
      Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i <;> rfl))]
    exact H1

/-- The vertices of a simplex of a nerve form the functor it is. -/
abbrev simplexFunctor {l : ℕ} (τ : Δ[l] ⟶ nerve C) : ComposableArrows C l :=
  SSet.yonedaEquiv τ

/-- The homotopy into a nerve from a simplex to a vertex given by arrows from its vertices which
commute with it. -/
def coneHomotopy {l : ℕ} (F : ComposableArrows C l) (y : C) (η : ∀ v, F.obj v ⟶ y)
    (hη : ∀ v v' (h : v ≤ v'), F.map (homOfLE h) ≫ η v' = η v) :
    (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ nerve C where
  app m := ↾fun z ↦
    ((SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor.prod'
      (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone.functor) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ (X₀ := F) (X₁ := (Functor.const _).obj y)
        { app := η, naturality := fun v v' f ↦ by
            rw [Subsingleton.elim f (homOfLE (leOfHom f))]
            simpa using hη v v' (leOfHom f) })
  naturality _ _ _ := rfl

/-- A cone homotopy starts at its simplex. -/
theorem ι₀_coneHomotopy {l : ℕ} (τ : Δ[l] ⟶ nerve C) (y : C)
    (η : ∀ v, (simplexFunctor τ).obj v ⟶ y)
    (hη : ∀ v v' (h : v ≤ v'), (simplexFunctor τ).map (homOfLE h) ≫ η v' = η v) :
    SSet.ι₀ ≫ coneHomotopy _ y η hη = τ := by
  refine SSet.yonedaEquiv.injective (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_)
  change _ ≫ _ = eqToHom rfl ≫ _ ≫ eqToHom rfl
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A cone homotopy ends at its vertex. -/
theorem ι₁_coneHomotopy {l : ℕ} (F : ComposableArrows C l) (y : (nerve C) _⦋0⦌)
    (η : ∀ v, F.obj v ⟶ y.obj 0) (hη : ∀ v v' (h : v ≤ v'), F.map (homOfLE h) ≫ η v' = η v) :
    SSet.ι₁ ≫ coneHomotopy _ _ η hη = SSet.const y := by
  refine SSet.yonedaEquiv.injective (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_)
  change _ ≫ 𝟙 _ = eqToHom rfl ≫ y.map (𝟙 _) ≫ eqToHom rfl
  simp only [eqToHom_refl]
  exact (Category.id_comp _).trans
    ((Category.id_comp _).trans ((Category.comp_id _).trans (y.map_id _))).symm

/-- In a cone homotopy a vertex traces its arrow. -/
theorem coneHomotopy_traceEdge {l : ℕ} (F : ComposableArrows C l) (y : C)
    (η : ∀ v, F.obj v ⟶ y) (hη : ∀ v v' (h : v ≤ v'), F.map (homOfLE h) ≫ η v' = η v)
    (v : (Δ[l] : SSet.{0}) _⦋0⦌) :
    (coneHomotopy F y η hη).app _ (traceEdge v) = ComposableArrows.mk₁ (η (v 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change _ ≫ _ = eqToHom rfl ≫ _ ≫ eqToHom rfl
  simp only [eqToHom_refl]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A vertex of the boundary of a simplex of positive dimension. -/
def boundaryVertex {l : ℕ} (hl : 1 ≤ l) (v : Fin (l + 1)) : (∂Δ[l] : SSet.{0}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm v, by
    rw [SSet.boundary_obj_eq_univ 0 l (by omega)]
    trivial⟩

/-- The traced edge of a vertex starts at the vertex under the start of the homotopy. -/
theorem traceEdge_obj_zero {K : SSet.{0}} (h : K ⊗ Δ[1] ⟶ nerve C) (z : K _⦋0⦌) :
    (h.app _ (traceEdge z)).obj 0 = ((SSet.ι₀ ≫ h).app _ z).obj 0 := by
  have e : (SSet.ι₀ ≫ h).app _ z =
      (nerve C).map (SimplexCategory.δ (1 : Fin 2)).op (h.app _ (traceEdge z)) := by
    rw [← NatTrans.naturality_apply]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · change z = K.map _ (K.map _ _)
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
        show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from
          Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
      rfl
    · exact SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
  exact (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) e).symm

/-- The traced edge of a vertex ends at the vertex under the end of the homotopy. -/
theorem traceEdge_obj_one {K : SSet.{0}} (h : K ⊗ Δ[1] ⟶ nerve C) (z : K _⦋0⦌) :
    (h.app _ (traceEdge z)).obj 1 = ((SSet.ι₁ ≫ h).app _ z).obj 0 := by
  have e : (SSet.ι₁ ≫ h).app _ z =
      (nerve C).map (SimplexCategory.δ (0 : Fin 2)).op (h.app _ (traceEdge z)) := by
    rw [← NatTrans.naturality_apply]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · change z = K.map _ (K.map _ _)
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
        show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from
          Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
      rfl
    · exact SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
  exact (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) e).symm

/-- A vertex of a nerve isomorphic to the image of a point under a fibration lifts through it. -/
theorem exists_lift_point {Z : SSet.{0}} (p : Z ⟶ nerve C) [Fibration p]
    (τ₀ : Δ[0] ⟶ nerve C) {x : Z _⦋0⦌} (e : (simplexFunctor τ₀).obj 0 ≅ (p.app _ x).obj 0) :
    ∃ L : Δ[0] ⟶ Z, L ≫ p = τ₀ := by
  let η : ∀ v, (simplexFunctor τ₀).obj v ⟶ (p.app _ x).obj 0 := fun v ↦
    eqToHom (congrArg _ (Subsingleton.elim (α := Fin 1) v 0)) ≫ e.hom
  have hη : ∀ v v' (h : v ≤ v'), (simplexFunctor τ₀).map (homOfLE h) ≫ η v' = η v := by
    intro v v' h
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
    obtain rfl : v' = 0 := Subsingleton.elim (α := Fin 1) v' 0
    simp
  have empty : ∀ {m : SimplexCategoryᵒᵖ} (z : (∂Δ[0] : SSet.{0}).obj m), False :=
    fun z ↦ by simpa [SSet.boundary_zero] using z.2
  let S : (∂Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ Z :=
    { app := fun _ ↦ ↾fun z ↦ (empty z.1).elim
      naturality := fun _ _ _ ↦ by ext z; exact (empty z.1).elim }
  obtain ⟨L, -, hL'⟩ := Canon.exists_lift_start p ∂Δ[0].ι S (coneHomotopy _ _ η hη)
    (SSet.hom_ext fun m ↦ by ext z; exact (empty z.1).elim) (SSet.const x)
    (SSet.hom_ext fun m ↦ by ext z; exact (empty z).elim) (by
      rw [SSet.const_comp, ι₁_coneHomotopy])
  exact ⟨L, hL'.trans (ι₀_coneHomotopy _ _ _ _)⟩

/-- A map from a Kan complex to the nerve of a groupoid is a weak equivalence when every object
is isomorphic to the image of a vertex and every sphere that bounds in the nerve is moved by a
homotopy to one which, for every filling of its image, contracts to a vertex by a homotopy whose
traced arrows commute with the filling. -/
theorem isWeakEquivalence_toNerve_of_contractions [IsGroupoid C] {X : SSet.{0}}
    [SSet.KanComplex X] (f : X ⟶ nerve C)
    (hobj : ∀ c : C, ∃ x : X _⦋0⦌, Nonempty (c ≅ (f.app _ x).obj 0))
    (hsphere : ∀ l : ℕ, ∀ hl : 1 ≤ l, ∀ (σ : (∂Δ[l] : SSet.{0}) ⟶ X) (τ : Δ[l] ⟶ nerve C),
      σ ≫ f = ∂Δ[l].ι ≫ τ →
      ∃ (σ' : (∂Δ[l] : SSet.{0}) ⟶ X) (S₁ : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ X),
        SSet.ι₀ ≫ S₁ = σ ∧ SSet.ι₁ ≫ S₁ = σ' ∧
        ∀ τ' : Δ[l] ⟶ nerve C, σ' ≫ f = ∂Δ[l].ι ≫ τ' →
          ∃ (x : X _⦋0⦌) (S₂ : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ X),
            SSet.ι₀ ≫ S₂ = σ' ∧ SSet.ι₁ ≫ S₂ = SSet.const x ∧
            ∀ η : ∀ v, (simplexFunctor τ').obj v ⟶ (f.app _ x).obj 0,
              (∀ v, (S₂ ≫ f).app _ (traceEdge (boundaryVertex hl v)) =
                ComposableArrows.mk₁ (η v)) →
              ∀ v v' (h : v ≤ v'), (simplexFunctor τ').map (homOfLE h) ≫ η v' = η v) :
    HigherCat.IsWeakEquivalence f := by
  rw [← HigherCat.Bridge.isWeakEquivalence_iff]
  have : SSet.KanComplex (nerve C) := Canon.kanComplex_nerve C
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  rw [← d.fac]
  refine (Canon.IsWeakEquivalence.of_anodyne d.hi).comp (Canon.IsWeakEquivalence.of_rlp ?_)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} w ↦ ?_⟩
  obtain ⟨r, H, -, H₀, H₁, -⟩ := Canon.exists_deformation_retraction_of_anodyne d.hi
  obtain ⟨T₀, hT₀, hT₀'⟩ := Canon.exists_homotopy_extension ∂Δ[l].ι τ (σ ▷ _ ≫ H ≫ d.p) (by
    rw [SSet.ι₀_comp_assoc, reassoc_of% H₀, w.w])
  have hτ : (σ ≫ r) ≫ f = ∂Δ[l].ι ≫ SSet.ι₁ ≫ T₀ := by
    rw [← SSet.ι₁_comp_assoc, hT₀', SSet.ι₁_comp_assoc, reassoc_of% H₁, Category.assoc, d.fac]
  -- it is enough to fill the retracted sphere
  suffices ∃ L : Δ[l] ⟶ d.Z, ∂Δ[l].ι ≫ L = (σ ≫ r) ≫ d.i ∧ L ≫ d.p = SSet.ι₁ ≫ T₀ by
    obtain ⟨L, hL, hL'⟩ := this
    obtain ⟨L₀, hL₀, hL₀'⟩ := Canon.exists_lift_start d.p ∂Δ[l].ι (σ ▷ _ ≫ H) T₀
      (by rw [hT₀', Category.assoc]) L (by
        rw [hL, SSet.ι₁_comp_assoc, H₁, Category.assoc]) hL'
    exact CommSq.HasLift.mk' ⟨L₀, by rw [hL₀, SSet.ι₀_comp_assoc, H₀, Category.comp_id],
      hL₀'.trans hT₀⟩
  set τ₀ : Δ[l] ⟶ nerve C := SSet.ι₁ ≫ T₀
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨x, ⟨e⟩⟩ := hobj ((simplexFunctor τ₀).obj 0)
    obtain ⟨L, hL⟩ := exists_lift_point d.p τ₀ (x := d.i.app _ x) (e ≪≫ eqToIso
      (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app d.fac _) x)).symm)
    exact ⟨L, SSet.hom_ext fun m ↦ by ext z; simpa [SSet.boundary_zero] using z.2, hL⟩
  obtain ⟨σ', S₁, hS₁, hS₁', hS⟩ := hsphere l hl (σ ≫ r) τ₀ hτ
  obtain ⟨T₁, hT₁, hT₁'⟩ := Canon.exists_homotopy_extension ∂Δ[l].ι τ₀ (S₁ ≫ f)
    (by rw [← hτ, reassoc_of% hS₁, Category.assoc])
  set τ₁ : Δ[l] ⟶ nerve C := SSet.ι₁ ≫ T₁
  have hτ₁ : σ' ≫ f = ∂Δ[l].ι ≫ τ₁ := by
    rw [← SSet.ι₁_comp_assoc, hT₁', reassoc_of% hS₁']
  obtain ⟨x, S₂, hS₂, hS₂', hcomm⟩ := hS τ₁ hτ₁
  let edge : ∀ v, ComposableArrows C 1 := fun v ↦
    (S₂ ≫ f).app _ (traceEdge (boundaryVertex hl v))
  have h0 : ∀ v, (edge v).obj 0 = (simplexFunctor τ₁).obj v := fun v ↦ by
    refine (traceEdge_obj_zero _ _).trans ?_
    rw [reassoc_of% hS₂, hτ₁]
    have := NatTrans.naturality_apply τ₁ (SimplexCategory.const ⦋0⦌ ⦋l⦌ v).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋l⦌))
    exact congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) this
  have h1 : ∀ v, (edge v).obj 1 = (f.app _ x).obj 0 := fun v ↦ by
    refine (traceEdge_obj_one _ _).trans ?_
    rw [reassoc_of% hS₂', SSet.const_comp]
    rfl
  let η : ∀ v, (simplexFunctor τ₁).obj v ⟶ (f.app _ x).obj 0 := fun v ↦
    eqToHom (h0 v).symm ≫ (edge v).hom ≫ eqToHom (h1 v)
  have hedge : ∀ v, edge v = ComposableArrows.mk₁ (η v) := fun v ↦
    ComposableArrows.ext₁ (h0 v) (h1 v) (by
      change (edge v).hom = eqToHom (h0 v) ≫
        (eqToHom (h0 v).symm ≫ (edge v).hom ≫ eqToHom (h1 v)) ≫ eqToHom (h1 v).symm
      simp)
  have hη := hcomm η hedge
  obtain ⟨L₁, hL₁, hL₁'⟩ := Canon.exists_lift_start d.p ∂Δ[l].ι (S₂ ≫ d.i)
    (coneHomotopy _ _ η hη) (by
      refine nerve_cylinder_hom_ext ?_ ?_ fun v ↦ ?_
      · rw [SSet.ι₀_comp_assoc, ι₀_coneHomotopy]
        simp only [Category.assoc, d.fac]
        rw [reassoc_of% hS₂, hτ₁]
      · rw [SSet.ι₁_comp_assoc, ι₁_coneHomotopy, SSet.comp_const]
        simp only [Category.assoc, d.fac]
        rw [reassoc_of% hS₂', SSet.const_comp]
      · obtain ⟨i, rfl⟩ : ∃ i, boundaryVertex hl i = v :=
          ⟨SSet.stdSimplex.obj₀Equiv v.1, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
        simp only [Category.assoc, d.fac]
        refine Eq.trans ?_ (hedge i).symm
        exact coneHomotopy_traceEdge _ _ η hη (SSet.stdSimplex.obj₀Equiv.symm i))
    (SSet.const x ≫ d.i) (by rw [reassoc_of% hS₂', ← Category.assoc, SSet.comp_const]) (by
      rw [Category.assoc, d.fac, SSet.const_comp, ι₁_coneHomotopy])
  rw [ι₀_coneHomotopy] at hL₁'
  obtain ⟨L, hL, hL'⟩ := Canon.exists_lift_start d.p ∂Δ[l].ι (S₁ ≫ d.i) T₁
    (by rw [hT₁']; simp only [Category.assoc, d.fac]) L₁
    (by rw [hL₁, reassoc_of% hS₂, reassoc_of% hS₁']) hL₁'
  exact ⟨L, by rw [hL, reassoc_of% hS₁, Category.assoc], hL'.trans hT₁⟩

end CobordismLow.DimensionOne
