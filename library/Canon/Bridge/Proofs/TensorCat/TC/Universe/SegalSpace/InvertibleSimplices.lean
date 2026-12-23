import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Homotopic
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace

/-!
# Simplices with invertible edges in a complete Segal space

A family of points of a level of a complete Segal space all whose edges are invertible is
homotopic to the family of degenerate simplices on any of its vertices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon

variable {A B X Y Z : SSet.{u}}

/-- A map whose points lie in chosen components, as a map into their union. -/
def componentsLift (S : Set (SSet.π₀ X)) (u : A ⟶ X)
    (hu : ∀ x, SSet.π₀.mk (u.app (op ⦋0⦌) x) ∈ S) : A ⟶ (componentsSubcomplex X S : SSet) :=
  SSet.Subcomplex.lift u (by
    rintro l _ ⟨x, rfl⟩ i
    rw [← NatTrans.naturality_apply]
    exact hu _)

@[reassoc (attr := simp)]
theorem componentsLift_ι (S : Set (SSet.π₀ X)) (u : A ⟶ X)
    (hu : ∀ x, SSet.π₀.mk (u.app (op ⦋0⦌) x) ∈ S) :
    componentsLift S u hu ≫ (componentsSubcomplex X S).ι = u :=
  rfl

/-- The points of a union of components lie in the chosen components. -/
theorem π₀_mk_mem_of_componentsSubcomplex (S : Set (SSet.π₀ X))
    (x : (componentsSubcomplex X S : SSet) _⦋0⦌) :
    SSet.π₀.mk ((componentsSubcomplex X S).ι.app _ x) ∈ S := by
  have e : (X.map (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop 0).op) x.1 = x.1 := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop 0) (𝟙 _)]
    exact ConcreteCategory.congr_hom (X.map_id (op ⦋0⦌)) x.1
  exact Eq.mp (congrArg (fun y ↦ SSet.π₀.mk y ∈ S) e) (x.2 0)

/-- A homotopy stays in the component where it starts. -/
theorem π₀_mk_homotopy (H : A ⊗ Δ[1] ⟶ X) (x : (A ⊗ Δ[1] : SSet) _⦋0⦌) :
    SSet.π₀.mk (H.app _ x) = SSet.π₀.mk ((SSet.ι₀ ≫ H).app _ x.1) := by
  obtain ⟨a, t⟩ := x
  let s : (A ⊗ Δ[1] : SSet) _⦋1⦌ :=
    (A.map (SimplexCategory.σ 0).op a, SSet.stdSimplex.objMk₁ 1)
  have key : ∀ i, SSet.π₀.mk ((A ⊗ Δ[1] : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s) =
      SSet.π₀.mk ((A ⊗ Δ[1] : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op s) :=
    fun i ↦ π₀_mk_vertex s _
  have pt : ∀ i, (A ⊗ Δ[1] : SSet).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s =
      (a, SSet.stdSimplex.obj₀Equiv.symm i) := fun i ↦ by
    refine Prod.ext ?_ (SSet.stdSimplex.obj₀Equiv.injective ?_)
    · change A.map _ (A.map _ a) = a
      rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ SimplexCategory.σ 0) (𝟙 _)]
      simp
    · fin_cases i <;> rfl
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  exact congrArg (SSet.mapπ₀ H) ((congrArg SSet.π₀.mk (pt i)).symm.trans
    ((key i).trans (congrArg SSet.π₀.mk (pt 0))))

/-- The map into a homotopy fibre product given by two maps and a family of paths. -/
noncomputable def toFiberProduct [SSet.KanComplex Z] {f : X ⟶ Z} {g : Y ⟶ Z} (x : B ⟶ X) (y : B ⟶ Y)
    (γ : B ⊗ Δ[1] ⟶ Z) (h₀ : SSet.ι₀ ≫ γ = x ≫ f) (h₁ : SSet.ι₁ ≫ γ = y ≫ g) :
    B ⟶ homotopyFiberProduct f g where
  app l := ↾fun b ↦
    { fst := x.app l b
      snd := y.app l b
      path := SSet.yonedaEquiv.symm b ▷ Δ[1] ≫ γ
      path_zero := by
        rw [SSet.ι₀_comp_assoc, h₀, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp]
      path_one := by
        rw [SSet.ι₁_comp_assoc, h₁, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp] }
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun b ↦ HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · exact NatTrans.naturality_apply x a b
    · exact NatTrans.naturality_apply y a b
    · change SSet.yonedaEquiv.symm (B.map a b) ▷ Δ[1] ≫ γ =
        SSet.stdSimplex.map a.unop ▷ Δ[1] ≫ SSet.yonedaEquiv.symm b ▷ Δ[1] ≫ γ
      rw [← comp_whiskerRight_assoc]
      exact congrArg (· ▷ Δ[1] ≫ γ) (SSet.yonedaEquiv_symm_naturality_left a.unop b).symm

variable [SSet.KanComplex Z] {f : X ⟶ Z} {g : Y ⟶ Z}

theorem comp_toFiberProduct {B' : SSet.{u}} (h : B' ⟶ B) (x : B ⟶ X) (y : B ⟶ Y)
    (γ : B ⊗ Δ[1] ⟶ Z) (h₀ : SSet.ι₀ ≫ γ = x ≫ f) (h₁ : SSet.ι₁ ≫ γ = y ≫ g) :
    h ≫ toFiberProduct x y γ h₀ h₁ = toFiberProduct (h ≫ x) (h ≫ y) (h ▷ Δ[1] ≫ γ)
      (by rw [SSet.ι₀_comp_assoc, h₀, Category.assoc])
      (by rw [SSet.ι₁_comp_assoc, h₁, Category.assoc]) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
  refine HomotopyFiberProductSimplex.ext rfl rfl ?_
  change SSet.yonedaEquiv.symm (h.app l b) ▷ Δ[1] ≫ γ =
    SSet.yonedaEquiv.symm b ▷ Δ[1] ≫ h ▷ Δ[1] ≫ γ
  rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp]

theorem toFiberProduct_congr {x x' : B ⟶ X} {y y' : B ⟶ Y} {γ γ' : B ⊗ Δ[1] ⟶ Z}
    {h₀ : SSet.ι₀ ≫ γ = x ≫ f} {h₁ : SSet.ι₁ ≫ γ = y ≫ g} {h₀' : SSet.ι₀ ≫ γ' = x' ≫ f}
    {h₁' : SSet.ι₁ ≫ γ' = y' ≫ g} (hx : x = x') (hy : y = y') (hγ : γ = γ') :
    toFiberProduct x y γ h₀ h₁ = toFiberProduct x' y' γ' h₀' h₁' := by
  subst hx hy hγ
  rfl

/-- A family of squares `(b, s, t) ↦ β (b, m (s, t))`. -/
noncomputable def intervalSquare (m : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1]) (β : A ⊗ Δ[1] ⟶ Z) :
    (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z :=
  (α_ A Δ[1] Δ[1]).hom ≫ A ◁ m ≫ β

/-- Over a common map to the base, the second component may be replaced by the degenerate
one when it is homotopic to it. -/
theorem isHomotopic_toFiberProduct_snd [SSet.KanComplex Y] (q : Z ⟶ Y) (hq : q ≫ g = 𝟙 Z)
    {x : A ⟶ X} {y : A ⟶ Y} {w : A ⟶ Z} (hx : x ≫ f = w) (hy : y ≫ g = w)
    (hyq : IsHomotopic y (w ≫ q)) :
    IsHomotopic (toFiberProduct (f := f) (g := g) x y (fst _ _ ≫ w) (by simp [hx]) (by simp [hy]))
      (toFiberProduct (f := f) (g := g) x (w ≫ q) (fst _ _ ≫ w) (by simp [hx])
        (by simp [hq])) := by
  obtain ⟨H, hH₀, hH₁⟩ := hyq.exists_homotopy
  let β := H ≫ g
  have hβ₀ : SSet.ι₀ ≫ β = w := by rw [← Category.assoc, hH₀, hy]
  have hβ₁ : SSet.ι₁ ≫ β = w := by rw [← Category.assoc, hH₁, Category.assoc, hq, Category.comp_id]
  have e₀ : SSet.ι₀ ≫ intervalSquare intervalMin β = fst _ _ ≫ w := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hβ₀ l) b.1)
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ inf_bot_eq _)))
  have e₁ : SSet.ι₁ ≫ intervalSquare intervalMin β = β := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ inf_top_eq _)))
  have s₀ : (SSet.ι₀ : A ⟶ _) ▷ Δ[1] ≫ intervalSquare intervalMin β = fst _ _ ≫ w := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hβ₀ l) b.1)
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ bot_inf_eq _)))
  have s₁ : (SSet.ι₁ : A ⟶ _) ▷ Δ[1] ≫ intervalSquare intervalMin β = β := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ top_inf_eq _)))
  let G (y' : A ⊗ Δ[1] ⟶ Y) (hy' : y' ≫ g = β) :=
    toFiberProduct (f := f) (g := g) (fst A Δ[1] ≫ x) y' (intervalSquare intervalMin β)
      (by rw [e₀, Category.assoc, hx]) (by rw [e₁, hy'])
  let M : A ⟶ homotopyFiberProduct f g := toFiberProduct x (w ≫ q) β (by rw [hβ₀, hx])
    (by rw [hβ₁, Category.assoc, hq, Category.comp_id])
  have hy₂ : (β ≫ q) ≫ g = β := by rw [Category.assoc, hq, Category.comp_id]
  refine IsHomotopic.trans (v := M) (IsHomotopic.of_homotopy (G H rfl) ?_ ?_)
    (IsHomotopic.of_homotopy (G (β ≫ q) hy₂) ?_ ?_).symm
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans (toFiberProduct_congr (by simp) hH₀ s₀)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans (toFiberProduct_congr (by simp) hH₁ s₁)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans
      (toFiberProduct_congr (by simp) (by rw [← Category.assoc, hβ₀]) s₀)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans
      (toFiberProduct_congr (by simp) (by rw [← Category.assoc, hβ₁]) s₁)

/-- Over a common map to the base, the first component may be replaced by the degenerate
one when it is homotopic to it. -/
theorem isHomotopic_toFiberProduct_fst [SSet.KanComplex X] (q : Z ⟶ X) (hq : q ≫ f = 𝟙 Z)
    {x : A ⟶ X} {y : A ⟶ Y} {w : A ⟶ Z} (hx : x ≫ f = w) (hy : y ≫ g = w)
    (hxq : IsHomotopic (w ≫ q) x) :
    IsHomotopic (toFiberProduct (f := f) (g := g) (w ≫ q) y (fst _ _ ≫ w) (by simp [hq])
        (by simp [hy]))
      (toFiberProduct (f := f) (g := g) x y (fst _ _ ≫ w) (by simp [hx]) (by simp [hy])) := by
  obtain ⟨H, hH₀, hH₁⟩ := hxq.exists_homotopy
  let β := H ≫ f
  have hβ₀ : SSet.ι₀ ≫ β = w := by rw [← Category.assoc, hH₀, Category.assoc, hq, Category.comp_id]
  have hβ₁ : SSet.ι₁ ≫ β = w := by rw [← Category.assoc, hH₁, hx]
  have e₀ : SSet.ι₀ ≫ intervalSquare intervalMax β = β := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ sup_bot_eq _)))
  have e₁ : SSet.ι₁ ≫ intervalSquare intervalMax β = fst _ _ ≫ w := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hβ₁ l) b.1)
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ sup_top_eq _)))
  have s₁ : (SSet.ι₁ : A ⟶ _) ▷ Δ[1] ≫ intervalSquare intervalMax β = fst _ _ ≫ w := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hβ₁ l) b.1)
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ top_sup_eq _)))
  let G (x' : A ⊗ Δ[1] ⟶ X) (hx' : x' ≫ f = β) :=
    toFiberProduct (f := f) (g := g) x' (fst A Δ[1] ≫ y) (intervalSquare intervalMax β)
      (by rw [e₀, hx']) (by rw [e₁, Category.assoc, hy])
  have s₀ : (SSet.ι₀ : A ⟶ _) ▷ Δ[1] ≫ intervalSquare intervalMax β = β := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine congrArg (β.app l) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ bot_sup_eq _)))
  let M : A ⟶ homotopyFiberProduct f g := toFiberProduct (w ≫ q) y β
    (by rw [hβ₀, Category.assoc, hq, Category.comp_id]) (by rw [hβ₁, hy])
  have hx₂ : (β ≫ q) ≫ f = β := by rw [Category.assoc, hq, Category.comp_id]
  refine IsHomotopic.trans (v := M) (IsHomotopic.of_homotopy (G (β ≫ q) hx₂) ?_ ?_).symm
    (IsHomotopic.of_homotopy (G H rfl) ?_ ?_)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans
      (toFiberProduct_congr (by rw [← Category.assoc, hβ₀]) (by simp) s₀)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans
      (toFiberProduct_congr (by rw [← Category.assoc, hβ₁]) (by simp) s₁)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans (toFiberProduct_congr hH₀ (by simp) s₀)
  · exact (comp_toFiberProduct _ _ _ _ _ _).trans (toFiberProduct_congr hH₁ (by simp) s₁)

namespace SimplicialSpace

variable (X : SimplicialSpace.{u})

/-- The components of the space of morphisms which contain an invertible edge. -/
def invertibleClasses : Set (SSet.π₀ (X _⦋1⦌)) :=
  {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f}

/-- The components of a level all whose edges are invertible. -/
def invertibleSimplices (a : SimplexCategory) : Set (SSet.π₀ (X.obj (op a))) :=
  {c | ∀ e : ⦋1⦌ ⟶ a, SSet.mapπ₀ (X.map e.op) c ∈ X.invertibleClasses}

theorem mapπ₀_mem_invertibleSimplices {a b : SimplexCategory} (h : a ⟶ b)
    {c : SSet.π₀ (X.obj (op b))} (hc : c ∈ X.invertibleSimplices b) :
    SSet.mapπ₀ (X.map h.op) c ∈ X.invertibleSimplices a := fun e ↦ by
  rw [← SSet.mapπ₀_comp_apply, ← X.map_comp]
  exact hc (e ≫ h)

/-- The inclusion of the degenerate simplices. -/
abbrev degeneracy (a : SimplexCategory) : X _⦋0⦌ ⟶ X.obj (op a) :=
  X.map (SimplexCategory.const a ⦋0⦌ 0).op

/-- The vertex with the given index. -/
abbrev vertex (a : SimplexCategory) (i : Fin (a.len + 1)) : X.obj (op a) ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ a i).op

theorem degeneracy_vertex (a : SimplexCategory) (i : Fin (a.len + 1)) :
    X.degeneracy a ≫ X.vertex a i = 𝟙 _ := by
  rw [← X.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, X.map_id]

variable {X}

/-- In a complete Segal space the invertible edges are homotopic to identities. -/
theorem IsCompleteSegalSpace.isHomotopic_invertibleEdges (h : X.IsCompleteSegalSpace)
    (i : Fin 2) : IsHomotopic X.invertibleEdges.ι
      (X.invertibleEdges.ι ≫ X.vertex ⦋1⦌ i ≫ X.degeneracy ⦋1⦌) := by
  have : SSet.KanComplex (X _⦋1⦌) := h.isKan (op ⦋1⦌)
  refine (h.complete _ this).1 ?_
  rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
  refine congrArg (fun w ↦ SSet.π₀.mk (ihomVertex w)) ?_
  have e : X.toInvertibleEdges ≫ X.invertibleEdges.ι = X.degeneracy ⦋1⦌ := by
    refine (SSet.Subcomplex.lift_ι _ _).trans ?_
    exact congrArg (fun e : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map e.op) (Subsingleton.elim _ _)
  rw [reassoc_of% e, ← Category.assoc (X.degeneracy _), X.degeneracy_vertex, Category.id_comp, e]

/-- In a complete Segal space a family of simplices with invertible edges is homotopic to the
family of degenerate simplices on each of its vertices. -/
theorem IsCompleteSegalSpace.isHomotopic_degenerate (h : X.IsCompleteSegalSpace) (k : ℕ)
    {A : SSet.{u}} (u : A ⟶ X _⦋k + 1⦌)
    (hu : ∀ x, SSet.π₀.mk (u.app (op ⦋0⦌) x) ∈ X.invertibleSimplices ⦋k + 1⦌)
    (i : Fin (k + 1 + 1)) :
    IsHomotopic u (u ≫ X.vertex ⦋k + 1⦌ i ≫ X.degeneracy ⦋k + 1⦌) := by
  induction k generalizing A with
  | zero =>
    let u' : A ⟶ (X.invertibleEdges : SSet) := componentsLift X.invertibleClasses u fun x ↦ by
      have := hu x (𝟙 _)
      rwa [op_id, X.map_id, SSet.mapπ₀_id_apply] at this
    exact (h.isHomotopic_invertibleEdges i).precomp u'
  | succ k ih =>
    revert u hu i
    rw [show k + 1 + 1 = 1 + (k + 1) by omega]
    intro u hu i
    let a : SimplexCategory := ⦋1 + (k + 1)⦌
    have : SSet.KanComplex (X _⦋1⦌) := h.isKan (op ⦋1⦌)
    have : SSet.KanComplex (X _⦋k + 1⦌) := h.isKan (op ⦋k + 1⦌)
    have hK : SSet.KanComplex (X.obj (op a)) := h.isKan _
    have : SSet.KanComplex (X _⦋0⦌) := h.isKan (op ⦋0⦌)
    let f := X.vertex ⦋1⦌ (Fin.last 1)
    let g := X.vertex ⦋k + 1⦌ 0
    let σ : X.obj (op a) ⟶ homotopyFiberProduct f g :=
      homotopyFiberProduct.lift (X.map (frontIncl 1 (k + 1)).op) (X.map (backIncl 1 (k + 1)).op)
        (X.map_frontIncl_last 1 (k + 1))
    have hσ : IsWeakEquivalence σ := h.segal 1 (k + 1)
    obtain ⟨c, hc⟩ := (hσ _ hK).2 (SSet.π₀.mk (ihomVertex (𝟙 _)))
    obtain ⟨v, rfl⟩ := c.mk_surjective
    obtain ⟨r, rfl⟩ := ihomVertex_surjective v
    have hr : IsHomotopic (σ ≫ r) (𝟙 _) := by rwa [mapπ₀_pre_ihomVertex] at hc
    let x := u ≫ X.map (frontIncl 1 (k + 1)).op
    let y := u ≫ X.map (backIncl 1 (k + 1)).op
    let w := x ≫ f
    have hy : y ≫ g = w := by
      simp only [x, y, w, f, g, Category.assoc]
      exact congrArg (u ≫ ·) (X.map_frontIncl_last 1 (k + 1)).symm
    have hy' : IsHomotopic y (w ≫ X.degeneracy _) := by
      rw [← hy, Category.assoc]
      exact ih y (fun z ↦ by
        have := X.mapπ₀_mem_invertibleSimplices (backIncl 1 (k + 1)) (hu z)
        rwa [SSet.mapπ₀_mk] at this) 0
    have hx' : IsHomotopic (w ≫ X.degeneracy _) x := by
      let x' : A ⟶ (X.invertibleEdges : SSet) := componentsLift X.invertibleClasses x fun z ↦ by
        have := hu z (frontIncl 1 (k + 1))
        rwa [SSet.mapπ₀_mk] at this
      have hι := h.isHomotopic_invertibleEdges (Fin.last 1)
      exact (hι.precomp x').symm
    have hT : u ≫ σ = toFiberProduct (f := f) (g := g) x y (fst _ _ ≫ w) (by simp [w])
        (by simp [hy]) := by
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
      refine HomotopyFiberProductSimplex.ext rfl rfl ?_
      change fst _ _ ≫ SSet.yonedaEquiv.symm (_) = SSet.yonedaEquiv.symm b ▷ Δ[1] ≫ fst _ _ ≫ w
      rw [whiskerRight_fst_assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    have hT' : (w ≫ X.degeneracy a) ≫ σ = toFiberProduct (f := f) (g := g)
        (w ≫ X.degeneracy _) (w ≫ X.degeneracy _) (fst _ _ ≫ w)
        (by simp [f, X.degeneracy_vertex]) (by simp [g, X.degeneracy_vertex]) := by
      have hd : ∀ {b : SimplexCategory} (e : b ⟶ a), X.degeneracy a ≫ X.map e.op = X.degeneracy b :=
        fun e ↦ by
          rw [← X.map_comp, ← op_comp]
          exact congrArg (fun e ↦ X.map (Quiver.Hom.op e)) (Subsingleton.elim _ _)
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
      refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (hd (frontIncl 1 (k + 1))) l) (w.app l b)
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (hd (backIncl 1 (k + 1))) l) (w.app l b)
      change fst _ _ ≫ SSet.yonedaEquiv.symm (((X.degeneracy a ≫ X.map (frontIncl 1 (k + 1)).op) ≫
        f).app l (w.app l b)) = SSet.yonedaEquiv.symm b ▷ Δ[1] ≫ fst _ _ ≫ w
      rw [hd, X.degeneracy_vertex, whiskerRight_fst_assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    have hmid : IsHomotopic (u ≫ σ) ((w ≫ X.degeneracy a) ≫ σ) := by
      rw [hT, hT']
      exact (isHomotopic_toFiberProduct_snd (X.degeneracy _) (X.degeneracy_vertex _ _) rfl hy
        hy').trans (isHomotopic_toFiberProduct_fst (X.degeneracy _) (X.degeneracy_vertex _ _) rfl
          ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (X.degeneracy_vertex _ _)).trans
            (Category.comp_id _))) hx').symm
    have hmain : IsHomotopic u (w ≫ X.degeneracy a) := by
      refine ((IsHomotopic.of_eq (Category.comp_id u).symm).trans (hr.precomp u).symm).trans ?_
      refine (IsHomotopic.of_eq (Category.assoc _ _ _).symm).trans ((hmid.postcomp r).trans ?_)
      exact (IsHomotopic.of_eq (Category.assoc _ _ _)).trans
        ((hr.precomp _).trans (IsHomotopic.of_eq (Category.comp_id _)))
    refine hmain.trans ?_
    have hv := hmain.postcomp (X.vertex a i ≫ X.degeneracy a)
    rw [Category.assoc, ← Category.assoc (X.degeneracy a), X.degeneracy_vertex,
      Category.id_comp] at hv
    exact hv.symm

end SimplicialSpace

end Canon
