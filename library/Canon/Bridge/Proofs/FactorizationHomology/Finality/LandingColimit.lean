import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingChains
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace

/-!
# Colimits over slices landing in a diagram of arrows

Let a simplicial set index arrows to a vertex `y` of a coherent nerve which cancel and grow along
its edges.  The simplices of a full part of the slice landing in the images of the arrows contract
onto the arrows, so a cylinder on that part is a colimit after restriction to the mapping simplex
of the landing parts exactly when it is one after restriction to the index.

## Main definitions

* `SSet.coneSlice.arrowsMap`, `SSet.coneSlice.landingFamily`, `SSet.coneSlice.contraction`

## Main results

* `SSet.coneSlice.isColimitCylinder_arrowsMap_iff`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve Limits
open CartesianMonoidalCategory (fst snd)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' : SimplexCategoryᵒᵖ}
  {y : (SimplicialNerve C) _⦋0⦌} {T : SSet.{max w v}} (G : T _⦋0⦌ → Arrow (point y))

/-- The arrows at the vertices of a simplex of the index. -/
abbrev arrowsAt (t : T.obj m) (a : Fin (m.unop.len + 1)) : Arrow (point y) :=
  G (T.map (SimplexCategory.const ⦋0⦌ m.unop a).op t)

/-- The arrows grow along the edges of the index. -/
def IsGrowing : Prop :=
  ∀ (e : T _⦋1⦌) (L : SimplexCategoryᵒᵖ),
    constSimplex (G (T.δ 1 e)).hom L ∈ (factorPart (G (T.δ 0 e)) _).obj L

theorem arrowsAt_map (g : m ⟶ m') (t : T.obj m) :
    arrowsAt G (T.map g t) = fun a ↦ arrowsAt G t (g.unop.toOrderHom a) := by
  funext a
  show G _ = G _
  rw [← Functor.map_comp_apply]
  rfl

variable {G}

theorem IsGrowing.isArrowChain (hG : IsGrowing G) (t : T.obj m) :
    IsArrowChain (arrowsAt G t) := fun a b hab L ↦ by
  have h := hG (T.map (SimplexCategory.mkOfLe a b hab).op t) L
  have e : ∀ (i : Fin 2) (c : Fin (m.unop.len + 1)),
      (SimplexCategory.mkOfLe a b hab).toOrderHom ((SimplexCategory.δ i).toOrderHom 0) = c →
      T.δ i (T.map (SimplexCategory.mkOfLe a b hab).op t) =
        T.map (SimplexCategory.const ⦋0⦌ m.unop c).op t := fun i c hc ↦ by
    show T.map (SimplexCategory.δ i).op (T.map (SimplexCategory.mkOfLe a b hab).op t) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun f ↦ T.map (Quiver.Hom.op f) t) ?_
    ext j : 3
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hc
  rwa [e 1 a rfl, e 0 b rfl] at h

theorem chainContract_congr {G₁ G₂ : Fin (m.unop.len + 1) → Arrow (point y)}
    {σ₁ σ₂ : (overVertex y).obj m} {e₁ e₂ : (Δ[1] : SSet.{max w v}).obj m} (eG : G₁ = G₂)
    (eσ : σ₁ = σ₂) (ee : e₁ = e₂) (hG₁ : IsArrowChain G₁) (h₁ : FactorsChain G₁ σ₁ e₁) :
    chainContract G₁ σ₁ e₁ hG₁ h₁ = chainContract G₂ σ₂ e₂ (eG ▸ hG₁)
      (eG ▸ eσ ▸ ee ▸ h₁) := by
  subst eG eσ ee
  rfl

theorem map_arrowChain (g : m ⟶ m') {G₁ : Fin (m.unop.len + 1) → Arrow (point y)}
    (hG₁ : IsArrowChain G₁) {G₂ : Fin (m'.unop.len + 1) → Arrow (point y)}
    (hG₂ : IsArrowChain G₂) (eG : G₂ = fun a ↦ G₁ (g.unop.toOrderHom a)) :
    (overVertex y).map g (arrowChain G₁ hG₁) = arrowChain G₂ hG₂ := by
  subst eG
  refine (map_chainContract g hG₁ (factorsChain_oneTime G₁ _)
    (fun a b L p ht ↦ absurd ht (by
      show ¬((stdSimplex.objEquiv (oneTime.{max w v} m)).toOrderHom (g.unop.toOrderHom a) = 0)
      simp [oneTime]))).trans ?_
  exact chainContract_one hG₂ _ _ (factorsChain_oneTime _ _) fun a ↦ by
    show (stdSimplex.objEquiv (oneTime.{max w v} m)).toOrderHom (g.unop.toOrderHom a) = 1
    simp [oneTime]

variable {Q : (SimplicialNerve C) _⦋0⦌ → Prop} (hG : IsGrowing G)
  (hQ : ∀ t z, point z = (G t).obj → Q z)

/-- The arrows of the index, as simplices of the part of the slice. -/
def arrowsMap : T ⟶ (overVertex.fullSlice y Q : SSet.{max w v}) where
  app m := ↾fun t ↦ ⟨arrowChain (arrowsAt G t) (hG.isArrowChain t),
    chainContract_mem_fullSlice (hG.isArrowChain t) _ (fun _ z hz ↦ hQ _ z hz)
      fun a ha ↦ absurd ha (by simp [oneTime])⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext
    (map_arrowChain g (hG.isArrowChain t) (hG.isArrowChain _) (arrowsAt_map G g t)).symm

variable (G Q) in
/-- The parts of the slice landing in the images of the arrows. -/
def landingFamily (t : T _⦋0⦌) : (overVertex.fullSlice y Q : SSet.{max w v}).Subcomplex :=
  (landing (factorPart (G t))).preimage (overVertex.fullSlice y Q).ι

theorem factorsChain_of_mem
    (p : (mappingSimplex (landingFamily G Q) : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) : FactorsChain (arrowsAt G p.1.1) p.1.2.1 e :=
  fun a b L r _ _ ↦ p.2 b a L r

/-- The contraction of the landing simplices onto the arrows. -/
def contraction : (mappingSimplex (landingFamily G Q) : SSet.{max w v}) ⊗ Δ[1] ⟶
    (overVertex.fullSlice y Q : SSet.{max w v}) where
  app m := ↾fun z ↦ ⟨chainContract (arrowsAt G z.1.1.1) z.1.1.2.1 z.2
      (hG.isArrowChain _) (factorsChain_of_mem z.1 z.2),
    chainContract_mem_fullSlice (hG.isArrowChain _) _ (fun _ z hz ↦ hQ _ z hz)
      fun a _ ↦ z.1.1.2.2 a⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    refine Eq.trans ?_ (map_chainContract g (hG.isArrowChain z.1.1.1)
      (factorsChain_of_mem z.1 z.2) fun a b L p ht hb ↦ ?_).symm
    · exact chainContract_congr (arrowsAt_map G g z.1.1.1) rfl rfl (hG.isArrowChain _)
        (factorsChain_of_mem ((mappingSimplex (landingFamily G Q) : SSet.{max w v}).map g z.1)
          ((Δ[1] : SSet.{max w v}).map g z.2))
    · have h := factorsChain_of_mem
        ((mappingSimplex (landingFamily G Q) : SSet.{max w v}).map g z.1)
        ((Δ[1] : SSet.{max w v}).map g z.2) a b L p ht hb
      exact (congrArg (fun G' : Fin (m'.unop.len + 1) → Arrow (point y) ↦
        _ ∈ (factorPart (G' b) _).obj L) (arrowsAt_map G g z.1.1.1)).mp h

theorem ι₀_contraction : ι₀ ≫ contraction hG hQ =
    (mappingSimplex (landingFamily G Q)).ι ≫ snd T _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext
    (chainContract_zero (hG.isArrowChain _) (factorsChain_of_mem _ _) fun _ ↦ rfl)

theorem contraction_app_one (p : (mappingSimplex (landingFamily G Q) : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1) :
    (contraction hG hQ).app m (p, e) = (arrowsMap hG hQ).app m p.1.1 :=
  Subtype.ext (chainContract_one (hG.isArrowChain _) _ (factorsChain_of_mem p e)
    (factorsChain_oneTime _ _) he)

theorem contraction_app_val (p : (mappingSimplex (landingFamily G Q) : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) :
    ((contraction hG hQ).app m (p, e)).1 = chainContract (arrowsAt G p.1.1) p.1.2.1 e
      (hG.isArrowChain _) (factorsChain_of_mem p e) := rfl

theorem arrowsMap_app_val (t : T.obj m) :
    ((arrowsMap hG hQ).app m t).1 = arrowChain (arrowsAt G t) (hG.isArrowChain t) := rfl

theorem arrowsMap_mem_landingFamily (t : T _⦋0⦌) :
    (arrowsMap hG hQ).app _ t ∈ (landingFamily G Q t).obj _ :=
  chainContract_mem_landing (hG.isArrowChain t) (factorsChain_oneTime _ _)
    (fun _ _ _ ha ↦ absurd ha (by simp [oneTime])) fun a _ L ↦ by
      rw [show arrowsAt G t a = G t from by
        show G _ = G t
        rw [Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (SimplexCategory.const _ _ a) (𝟙 _), op_id,
          T.map_id_apply]]
      exact ⟨sId _ L, sId_comp _⟩

/-- The triangle of the contraction and the interval. -/
def contractionTriangle : (mappingSimplex (landingFamily G Q) : SSet.{max w v}) ⊗ Δ[2] ⟶
    (overVertex.fullSlice y Q : SSet.{max w v}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (_ ◁ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ contraction hG hQ)
    (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

theorem δ_two_contractionTriangle :
    (mappingSimplex (landingFamily G Q) : SSet.{max w v}) ◁ stdSimplex.δ 2 ≫
      contractionTriangle hG hQ = contraction hG hQ ≫ ι₀ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, e⟩ ↦ Prod.ext
    (congrArg (fun s ↦ (contraction hG hQ).app m (p, s)) ?_) ?_
  · refine stdSimplex.objEquiv.injective ?_
    ext a : 3
    show (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
      ((stdSimplex.objEquiv e).toOrderHom a)) = (stdSimplex.objEquiv e).toOrderHom a
    generalize (stdSimplex.objEquiv e).toOrderHom a = b
    fin_cases b <;> rfl
  · refine stdSimplex.objEquiv.injective ?_
    ext a : 3
    show (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
      ((stdSimplex.objEquiv e).toOrderHom a)) = 0
    generalize (stdSimplex.objEquiv e).toOrderHom a = b
    fin_cases b <;> rfl

theorem δ_zero_contractionTriangle :
    (mappingSimplex (landingFamily G Q) : SSet.{max w v}) ◁ stdSimplex.δ 0 ≫
      contractionTriangle hG hQ = ((mappingSimplex (landingFamily G Q)).ι ≫ fst T _) ▷ Δ[1] ≫
        arrowsMap hG hQ ▷ Δ[1] := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, e⟩ ↦ Prod.ext ?_ ?_
  · refine contraction_app_one hG hQ p _ fun a ↦ ?_
    show (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
      ((stdSimplex.objEquiv e).toOrderHom a)) = 1
    generalize (stdSimplex.objEquiv e).toOrderHom a = b
    fin_cases b <;> rfl
  · refine stdSimplex.objEquiv.injective ?_
    ext a : 3
    show (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
      ((stdSimplex.objEquiv e).toOrderHom a)) = (stdSimplex.objEquiv e).toOrderHom a
    generalize (stdSimplex.objEquiv e).toOrderHom a = b
    fin_cases b <;> rfl

theorem δ_one_contractionTriangle :
    (mappingSimplex (landingFamily G Q) : SSet.{max w v}) ◁ stdSimplex.δ 1 ≫
      contractionTriangle hG hQ = CartesianMonoidalCategory.lift (contraction hG hQ) (snd _ _) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨p, e⟩ ↦ Prod.ext
    (congrArg (fun s ↦ (contraction hG hQ).app m (p, s)) ?_) ?_
  · refine stdSimplex.objEquiv.injective ?_
    ext a : 3
    show (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom
      ((stdSimplex.objEquiv e).toOrderHom a)) = (stdSimplex.objEquiv e).toOrderHom a
    generalize (stdSimplex.objEquiv e).toOrderHom a = b
    fin_cases b <;> rfl
  · refine stdSimplex.objEquiv.injective ?_
    ext a : 3
    show (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom
      ((stdSimplex.objEquiv e).toOrderHom a)) = (stdSimplex.objEquiv e).toOrderHom a
    generalize (stdSimplex.objEquiv e).toOrderHom a = b
    fin_cases b <;> rfl

variable {Y : SSet.{max w v}} [Quasicategory Y]

/-- A constant cylinder on a point is a colimit cylinder. -/
theorem isColimitCylinder_const_of_isTerminal.{u} {P Y : SSet.{u}} [Quasicategory Y]
    (hP : Limits.IsTerminal P) (k : P _⦋0⦌) (z : Y _⦋0⦌) :
    IsColimitCylinder (const z : P ⊗ Δ[1] ⟶ Y) z := by
  refine ⟨const z, Homotopy.ofCylinder (const z) (comp_const _ _) (comp_const _ _), rfl,
    isColimitCocone_ofHomotopy_of_isTerminal hP _ k ?_⟩
  refine isEquivalenceEdge_of_edge_eq (e := Edge.id z) ?_ ⟨Edge.InvStruct.invStructId _⟩
  rw [Edge.id_edge]
  exact congrArg (fun g ↦ Y.map g z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Over one member the values at the landing simplices have the value at the arrow as colimit. -/
theorem isColimitCylinder_landingFamily (t : T _⦋0⦌)
    {κ : (overVertex.fullSlice y Q : SSet.{max w v}) ⟶ Y} :
    IsColimitCylinder (mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫ contraction hG hQ ≫ κ)
      ((arrowsMap hG hQ ≫ κ).app _ t) := by
  have hone : ∀ {m : SimplexCategoryᵒᵖ}
      (p : (mappingSimplex (landingFamily G Q) : SSet.{max w v}).obj m)
      (e : (Δ[1] : SSet.{max w v}).obj m), (∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1) →
      (contraction hG hQ).app m (p, e) = (arrowsMap hG hQ).app m p.1.1 := fun {_} p e he ↦
    contraction_app_one hG hQ p e he
  have hval : ∀ {m : SimplexCategoryᵒᵖ}
      (p : (mappingSimplex (landingFamily G Q) : SSet.{max w v}).obj m)
      (e : (Δ[1] : SSet.{max w v}).obj m), ((contraction hG hQ).app m (p, e)).1 =
      chainContract (arrowsAt G p.1.1) p.1.2.1 e (hG.isArrowChain _) (factorsChain_of_mem p e) :=
    fun {_} p e ↦ contraction_app_val hG hQ p e
  have hι₀ := ι₀_contraction hG hQ
  have hA : ∀ {m : SimplexCategoryᵒᵖ} (t : T.obj m),
      ((arrowsMap hG hQ).app m t).1 = arrowChain (arrowsAt G t) (hG.isArrowChain t) :=
    fun {_} t ↦ arrowsMap_app_val hG hQ t
  have hmem := arrowsMap_mem_landingFamily hG hQ t
  generalize contraction hG hQ = K at hone hval hι₀ ⊢
  generalize arrowsMap hG hQ = A at hone hA hmem ⊢
  let W : SSet.{max w v} := landingFamily G Q t
  let cst : ∀ m : SimplexCategoryᵒᵖ, T.obj m := fun m ↦
    T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t
  have hcst : ∀ (m : SimplexCategoryᵒᵖ) (b : Fin (m.unop.len + 1)),
      arrowsAt G (cst m) b = G t := fun m b ↦ by
    show G _ = G t
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, T.map_id_apply]
  let H : W ⊗ Δ[1] ⟶ W := Subcomplex.lift
    (mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫ K) (by
      rintro m - ⟨⟨σ, e⟩, rfl⟩
      show (K.app m ((mappingSimplex.fibre (landingFamily G Q) t).app m σ, e)).1 ∈
        (landing (factorPart (G t))).obj m
      rw [hval]
      refine chainContract_mem_landing (hG.isArrowChain _)
        (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m σ) e)
        (fun a L p _ ↦ σ.2 a L p) fun a _ L ↦ ?_
      show constSimplex (arrowsAt G (cst m) a).hom L ∈
        (factorPart (G t) (arrowsAt G (cst m) a).obj).obj L
      rw [hcst m a]
      exact ⟨sId _ L, sId_comp _⟩)
  let k₀ : W _⦋0⦌ := ⟨A.app _ t, hmem⟩
  let k : (Δ[0] : SSet.{max w v}) ⟶ W := yonedaEquiv.symm k₀
  have hk : ∀ {m : SimplexCategoryᵒᵖ} (z : (Δ[0] : SSet.{max w v}).obj m),
      (k.app m z).1 = A.app m (cst m) := fun {m} z ↦ by
    rw [eq_of_stdSimplex_zero z (stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))]
    refine (congrArg Subtype.val (yonedaEquiv_symm_app_objEquiv_symm k₀ _)).trans ?_
    exact (NatTrans.naturality_apply A _ _).symm
  have hr : rightAnodyne (Subcomplex.range k).ι := by
    refine rightAnodyne_of_deformation _ H ?_ ?_
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hι₀ m) _
    · rintro m ⟨σ, e⟩ hz
      obtain ⟨-, he⟩ | ⟨⟨z, hz⟩, -⟩ := hz
      · refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), Subtype.ext ?_⟩
        refine (hk _).trans (hone
          ((mappingSimplex.fibre (landingFamily G Q) t).app m σ) e fun i ↦ ?_).symm
        by_contra hne
        refine he (Set.eq_univ_of_forall fun j ↦ ?_)
        fin_cases j
        · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
        · exact Or.inr rfl
      · refine ⟨z, Subtype.ext ?_⟩
        subst hz
        refine (hk z).trans ?_
        have e₁ : (k.app m z).1.1 = arrowChain (arrowsAt G (cst m)) (hG.isArrowChain _) :=
          (congrArg Subtype.val (hk z)).trans (hA _)
        refine Subtype.ext (Eq.symm ?_)
        refine (hval _ e).trans ?_
        rw [hA]
        exact (chainContract_congr rfl e₁ rfl (hG.isArrowChain _)
          (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m (k.app m z))
            e)).trans (chainContract_arrowChain (hG.isArrowChain _) _)
  have : Mono k := stdSimplex.isTerminalObj₀.mono_from _
  have h₁ : ι₁ ≫ mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫ K ≫ κ =
      const ((A ≫ κ).app _ t) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (congrArg (κ.app m) (hone
      ((mappingSimplex.fibre (landingFamily G Q) t).app m σ)
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1))
      fun a ↦ by rw [Equiv.apply_symm_apply]; rfl)).trans ?_
    exact NatTrans.naturality_apply (A ≫ κ) _ t
  rw [← IsColimitCylinder.precomp_iff_rightAnodyne h₁ (Subcomplex.range k).ι hr]
  have hP : Limits.IsTerminal (Subcomplex.range k : SSet.{max w v}) :=
    Limits.IsTerminal.ofIso stdSimplex.isTerminalObj₀ (asIso (Subcomplex.toRange k))
  suffices e : (Subcomplex.range k).ι ▷ Δ[1] ≫ mappingSimplex.fibre (landingFamily G Q) t ▷ Δ[1] ≫
      K ≫ κ = const ((A ≫ κ).app _ t) by
    rw [e]
    exact isColimitCylinder_const_of_isTerminal hP
      ((Subcomplex.toRange k).app _ (stdSimplex.objEquiv.symm (𝟙 _))) _
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, z, rfl⟩, e⟩ ↦ ?_
  refine (congrArg (κ.app m) ?_).trans (NatTrans.naturality_apply (A ≫ κ) _ t)
  have e₁ : (k.app m z).1.1 = arrowChain (arrowsAt G (cst m)) (hG.isArrowChain _) :=
    (congrArg Subtype.val (hk z)).trans (hA _)
  refine Subtype.ext ((hval _ e).trans ?_)
  refine Eq.trans ?_ (hA (cst m)).symm
  exact (chainContract_congr rfl e₁ rfl (hG.isArrowChain _)
    (factorsChain_of_mem ((mappingSimplex.fibre (landingFamily G Q) t).app m (k.app m z))
      e)).trans (chainContract_arrowChain (hG.isArrowChain _) _)

include hG in
theorem landingFamily_mono (e : T _⦋1⦌) :
    landingFamily G Q (T.δ 1 e) ≤ landingFamily G Q (T.δ 0 e) := fun m σ hσ a L p ↦ by
  obtain ⟨f, hf⟩ := hσ a L p
  obtain ⟨g, hg⟩ := hG e L
  exact ⟨sComp f g, ((sComp_assoc _ _ _).trans (congrArg (sComp f) hg)).trans hf⟩

/-- A cylinder on the part of the slice is a colimit on the arrows exactly when it is one on the
mapping simplex of the parts landing in them. -/
theorem isColimitCylinder_arrowsMap_iff
    {k : (overVertex.fullSlice y Q : SSet.{max w v}) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (arrowsMap hG hQ ▷ Δ[1] ≫ k) z ↔
      IsColimitCylinder
        (((mappingSimplex (landingFamily G Q)).ι ≫ snd T _) ▷ Δ[1] ≫ k) z := by
  have hι₀ := ι₀_contraction hG hQ
  have htri2 := δ_two_contractionTriangle hG hQ
  have htri0 := δ_zero_contractionTriangle hG hQ
  have htri1 := δ_one_contractionTriangle hG hQ
  have hfam := fun t (κ : (overVertex.fullSlice y Q : SSet.{max w v}) ⟶ Y) ↦
    isColimitCylinder_landingFamily (κ := κ) hG hQ t
  generalize contractionTriangle hG hQ = J at htri2 htri0 htri1
  generalize contraction hG hQ = H at hι₀ htri2 htri1 hfam
  let S : SSet.{max w v} := mappingSimplex (landingFamily G Q)
  refine (isColimitCylinder_mappingSimplex_iff (landingFamily_mono hG) (H ≫ ι₀ ≫ k)
    (fun t ↦ hfam t _) (arrowsMap hG hQ ▷ Δ[1] ≫ k)
    (ι₀_comp_assoc _ _) (by rw [ι₁_comp_assoc, hk, comp_const])
    (J ≫ k)
    (by rw [← Category.assoc, htri2, Category.assoc])
    (by rw [← Category.assoc, htri0, Category.assoc])).trans ?_
  rw [← Category.assoc, htri1]
  let P : (S ⊗ Δ[1]) ⊗ Δ[1] ⟶ (overVertex.fullSlice y Q : SSet.{max w v}) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ Canon.intervalMin) ≫ H)
      (fst _ _ ≫ snd _ _)
  let L : Homotopy (((mappingSimplex (landingFamily G Q)).ι ≫ snd T _) ▷ Δ[1] ≫ k)
      (CartesianMonoidalCategory.lift H (snd _ _) ≫ k) := Homotopy.ofCylinder (P ≫ k)
    (by
      rw [← Category.assoc]
      refine congrArg (· ≫ k) (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦
        Prod.ext (Eq.trans (congrArg (fun s ↦ H.app m (x, s)) ?_)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hι₀ m) x)) rfl)
      exact stdSimplex.ext _ _ fun i ↦ min_eq_right (Fin.zero_le _))
    (by
      rw [← Category.assoc]
      refine congrArg (· ≫ k) (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦
        Prod.ext (congrArg (fun s ↦ H.app m (x, s)) ?_) rfl)
      exact stdSimplex.ext _ _ fun i ↦ min_eq_left (Fin.le_last _))
  have hconst : ∀ {m : SimplexCategoryᵒᵖ} (x : (overVertex.fullSlice y Q : SSet.{max w v}).obj m)
      (e : (Δ[1] : SSet.{max w v}).obj m), (∀ i, stdSimplex.asOrderHom e i = 1) →
      k.app m (x, e) = Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op z := fun {m} x e he ↦ by
    refine (congrArg (fun s ↦ k.app m (x, s)) (stdSimplex.ext _ _ fun i ↦ ?_)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hk m) x)
    exact he i
  have hend : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm (Edge.id z).edge := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
    refine (hconst _ _ fun i ↦ rfl).trans ?_
    rw [Edge.id_edge]
    refine Eq.trans ?_ (Y.map_comp_apply (SimplexCategory.σ (0 : Fin 1)).op
      (stdSimplex.objEquiv e).op z)
    exact congrArg (fun g ↦ Y.map (Quiver.Hom.op g) z) (Subsingleton.elim _ _)
  have hL : L.IsInvertible := by
    rintro ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine isEquivalenceEdge_of_edge_eq
        (e := Edge.id ((((mappingSimplex (landingFamily G Q)).ι ≫ snd T _) ▷ Δ[1] ≫ k).app _
          (x, stdSimplex.obj₀Equiv.symm 0))) ?_ ⟨Edge.InvStruct.invStructId _⟩
      rw [Edge.id_edge]
      refine (NatTrans.naturality_apply
        (((mappingSimplex (landingFamily G Q)).ι ≫ snd T _) ▷ Δ[1] ≫ k) _ _).symm.trans ?_
      refine congrArg (k.app _) (Prod.ext ?_ (stdSimplex.ext _ _ fun i ↦ rfl))
      refine ((ConcreteCategory.congr_hom
        (NatTrans.congr_app hι₀ _) _).symm.trans
        (congrArg (fun s ↦ H.app _ (_, s)) (stdSimplex.ext _ _ fun i ↦ ?_)))
      exact (min_eq_left (Fin.zero_le _)).symm
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.id z) ?_ ⟨Edge.InvStruct.invStructId _⟩
      rw [Edge.id_edge]
      refine Eq.trans ?_ (hconst _ _ fun i ↦ rfl).symm
      exact congrArg (fun g ↦ Y.map (Quiver.Hom.op g) z) (Subsingleton.elim _ _)
  exact (IsColimitCylinder.iff_of_homotopy L hL (Edge.id z) ⟨Edge.InvStruct.invStructId _⟩
    hend).symm

end SSet.coneSlice

end
