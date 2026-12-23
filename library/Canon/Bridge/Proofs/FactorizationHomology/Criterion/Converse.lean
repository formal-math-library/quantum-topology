/-
Universal cocones from colimit cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Lifting
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Fan

/-!
# The cocone of a colimit cocone is universal

The converse of `FactorizationHomology.Bridge.isColimitCocone_of_isUniversal`: fillers of the
boundaries of `Δ[1]`, `Δ[2]` and `Δ[3]` in the slice give the factorisations, the isomorphisms
and their uniqueness.

* `FactorizationHomology.Bridge.isUniversal_of_isColimitCocone`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

variable {k : Type w} [CommRing k] {K : SSet.{w + 2}} {P : CellMap k K} {E E' : PrOp.Fam.{w} k}

/-- The components of an isomorphism from the equation of a triangle with an identity side. -/
theorem cellApp_eq_of_triangle {X : PrOp.Fam.{w} k} {L : X ⟶ E} {f g : E ⟶ E'}
    {c : g ⟶ f ≫ 𝟙 E'} {m : L ≫ f ⟶ L ≫ g}
    (h : PrOp.Fam.whiskerLeft L c ≫ PrOp.Fam.whiskerRight m (𝟙 E') ≫
      eqToHom (Category.comp_id (L ≫ g)) = 𝟙 (L ≫ g)) (x : X.total) :
    cellApp (Groupoid.inv (c ≫ eqToHom (Category.comp_id f))) ((Hom.functor L).obj x) =
      cellApp m x := by
  have hx := congrArg (cellApp · x) h
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_id] at hx
  rw [cellApp_eqToHom] at hx
  have hx' : cellApp (c ≫ eqToHom (Category.comp_id f)) ((Hom.functor L).obj x) ≫ cellApp m x =
      𝟙 _ := by
    refine Eq.trans ?_ hx
    rw [cellApp_comp, cellApp_eqToHom]
    exact (Category.assoc _ _ _).trans
      (congrArg (cellApp c _ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hx'.symm).trans
    (Category.assoc _ _ _).symm)).trans
      ((congrArg (· ≫ _) (inv_hom_comp_cellApp _ _)).trans (Category.id_comp _))

/-- Families of cocones that start at `G` extend from the boundaries of simplices. -/
def EdgeCocone.Extends (G : EdgeCocone P E) : Prop :=
  ∀ {n : ℕ} {V : CellMap k (∂Δ[n + 1] : SSet.{w + 2})}, V.IsUnary →
    ∀ D : CoconeFamily P V, V.obj (boundaryVertex n 0) = E →
    (∀ a, (D.cone (boundaryVertex n 0)).leg a ≍ G.leg a) →
    (∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      (D.cone (boundaryVertex n 0)).cell e ≍ G.cell e) →
    ∃ V' : CellMap k (Δ[n + 1] : SSet.{w + 2}), V'.IsUnary ∧ V'.comap (∂Δ[n + 1]).ι = V ∧
      ∃ D' : CoconeFamily P V', D'.comap (∂Δ[n + 1]).ι ≍ D

variable {G : EdgeCocone P E}

theorem EdgeCocone.Extends.exists_hom (hG : G.Extends)
    {V : CellMap k (∂Δ[0 + 1] : SSet.{w + 2})} (hV : V.IsUnary) (D : CoconeFamily P V)
    (hv : V.obj (boundaryVertex 0 0) = E)
    (hl : ∀ a, (D.cone (boundaryVertex 0 0)).leg a ≍ G.leg a)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      (D.cone (boundaryVertex 0 0)).cell e ≍ G.cell e) :
    ∃ (f : V.obj (boundaryPt le_rfl 0) ⟶ V.obj (boundaryPt le_rfl 1)) (hf : IsUnaryHom f),
      Nonempty ((D.cone (boundaryPt le_rfl 0)).postcomp f hf ⟶
        D.cone (boundaryPt le_rfl 1)) := by
  obtain ⟨V', hV', rfl, D', hD⟩ := hG hV D hv hl hc
  obtain rfl := eq_of_heq hD
  exact ⟨V'.map (simplexEdge (show (0 : Fin 2) ≤ 1 by decide)), hV'.index_map _,
    ⟨D'.nuHom hV' (simplexEdge (show (0 : Fin 2) ≤ 1 by decide))⟩⟩

theorem EdgeCocone.Extends.exists_triangle (hG : G.Extends)
    {V : CellMap k (∂Δ[1 + 1] : SSet.{w + 2})} (hV : V.IsUnary) (D : CoconeFamily P V)
    (hv : V.obj (boundaryVertex 1 0) = E)
    (hl : ∀ a, (D.cone (boundaryVertex 1 0)).leg a ≍ G.leg a)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      (D.cone (boundaryVertex 1 0)).cell e ≍ G.cell e) :
    let e₀₁ := boundaryEdge.{w} (n := 1 + 1) le_rfl (show (0 : Fin 3) ≤ 1 by decide)
    let e₁₂ := boundaryEdge.{w} (n := 1 + 1) le_rfl (show (1 : Fin 3) ≤ 2 by decide)
    let e₀₂ := boundaryEdge.{w} (n := 1 + 1) le_rfl (show (0 : Fin 3) ≤ 2 by decide)
    ∃ γ : V.map e₀₂ ⟶ V.map e₀₁ ≫ V.map e₁₂, ∀ a,
      PrOp.Fam.whiskerLeft ((D.cone _).leg a) γ ≫
        PrOp.Fam.whiskerRight (D.nu e₀₁ a) (V.map e₁₂) ≫ D.nu e₁₂ a = D.nu e₀₂ a := by
  obtain ⟨V', hV', rfl, D', hD⟩ := hG hV D hv hl hc
  obtain rfl := eq_of_heq hD
  exact ⟨V'.cell (simplexTri (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)),
    fun a => D'.comp_nu
      (simplexTri (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)) a⟩

theorem EdgeCocone.Extends.cocycle (hG : G.Extends)
    {V : CellMap k (∂Δ[2 + 1] : SSet.{w + 2})} (hV : V.IsUnary) (D : CoconeFamily P V)
    (hv : V.obj (boundaryVertex 2 0) = E)
    (hl : ∀ a, (D.cone (boundaryVertex 2 0)).leg a ≍ G.leg a)
    (hc : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
      (D.cone (boundaryVertex 2 0)).cell e ≍ G.cell e)
    {i₀ i₁ i₂ i₃ : Fin 4} (l₁ : i₀ ≤ i₁) (l₂ : i₁ ≤ i₂) (l₃ : i₂ ≤ i₃)
    (hn : 2 ≤ 2 + 1) (hm : 2 < 2 + 1)
    (y : (V.obj (boundaryPt (n := 2 + 1) (le_trans one_le_two hn) i₀)).total) :
    cellApp (V.cell (boundaryTri hn (l₁.trans l₂) l₃ (mem_boundary_of_lt hm _))) y ≫
        (Hom.functor (V.map (boundaryEdge hn l₃))).map
          (cellApp (V.cell (boundaryTri hn l₁ l₂ (mem_boundary_of_lt hm _))) y) =
      cellApp (V.cell (boundaryTri hn l₁ (l₂.trans l₃) (mem_boundary_of_lt hm _))) y ≫
        cellApp (V.cell (boundaryTri hn l₂ l₃ (mem_boundary_of_lt hm _)))
          ((Hom.functor (V.map (boundaryEdge hn l₁))).obj y) := by
  obtain ⟨V', hV', rfl, D', hD⟩ := hG hV D hv hl hc
  exact V'.cocycle (simplexTri l₁ l₂) (simplexTri l₂ l₃) (simplexTri (l₁.trans l₂) l₃)
    (simplexTri l₁ (l₂.trans l₃)) (simplexTet l₁ l₂ l₃)
    (SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
    (SSet.stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl) y

/-! ### Two vertices -/

theorem boundaryPos_eq_of_edge {a b : (∂Δ[0 + 1] : SSet.{w + 2}) _⦋0⦌} (e : SSet.Edge a b) :
    boundaryPos a = boundaryPos b := by
  by_contra hne
  refine e.edge.2 fun q => ?_
  have h₀ : e.edge.1 0 = boundaryPos a := congrArg boundaryPos e.src_eq
  have h₁ : e.edge.1 1 = boundaryPos b := congrArg boundaryPos e.tgt_eq
  rcases (show q = boundaryPos a ∨ q = boundaryPos b by omega) with rfl | rfl
  exacts [⟨0, h₀⟩, ⟨1, h₁⟩]

theorem eqToHom_cocycle {Y₀ Y₁ Y₂ Y₃ : PrOp.Fam.{w} k} (p₀₁ : Y₀ = Y₁) (p₁₂ : Y₁ = Y₂)
    (p₂₃ : Y₂ = Y₃) (p₀₂ : Y₀ = Y₂) (p₁₃ : Y₁ = Y₃) (p₀₃ : Y₀ = Y₃)
    (c₁ : eqToHom p₀₃ = eqToHom p₀₂ ≫ eqToHom p₂₃) (c₃ : eqToHom p₀₂ = eqToHom p₀₁ ≫ eqToHom p₁₂)
    (c₂ : eqToHom p₀₃ = eqToHom p₀₁ ≫ eqToHom p₁₃) (c₀ : eqToHom p₁₃ = eqToHom p₁₂ ≫ eqToHom p₂₃)
    (y : Y₀.total) :
    cellApp (eqToHom c₁) y ≫ (Hom.functor (eqToHom p₂₃)).map (cellApp (eqToHom c₃) y) =
      cellApp (eqToHom c₂) y ≫ cellApp (eqToHom c₀) ((Hom.functor (eqToHom p₀₁)).obj y) := by
  subst p₀₁ p₁₂ p₂₃
  exact (congrArg (cellApp (eqToHom c₁) y ≫ ·) ((Hom.functor (𝟙 Y₀)).map_id y)).trans rfl

theorem eqToHom_comp_nu {X Z₀ Z₁ Z₂ : PrOp.Fam.{w} k} (p₀₁ : Z₀ = Z₁) (p₁₂ : Z₁ = Z₂)
    (p₀₂ : Z₀ = Z₂) (c : eqToHom p₀₂ = eqToHom p₀₁ ≫ eqToHom p₁₂) {L₀ : X ⟶ Z₀} {L₁ : X ⟶ Z₁}
    {L₂ : X ⟶ Z₂} (e₀₁ : L₀ ≫ eqToHom p₀₁ = L₁) (e₁₂ : L₁ ≫ eqToHom p₁₂ = L₂)
    (e₀₂ : L₀ ≫ eqToHom p₀₂ = L₂) :
    PrOp.Fam.whiskerLeft L₀ (eqToHom c) ≫
      PrOp.Fam.whiskerRight (eqToHom e₀₁) (eqToHom p₁₂) ≫ eqToHom e₁₂ = eqToHom e₀₂ := by
  rw [whiskerLeft_eqToHom, whiskerRight_eqToHom]
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

theorem compatible_aux {X : PrOp.Fam.{w} k} {L : X ⟶ E} {g : E ⟶ E'} (c : g ⟶ g)
    (hc : ∀ x, cellApp c ((Hom.functor L).obj x) = 𝟙 _) :
    PrOp.Fam.whiskerLeft L (c ≫ eqToHom (Category.comp_id g).symm) ≫
      PrOp.Fam.whiskerRight (𝟙 (L ≫ g)) (𝟙 E') ≫ eqToHom (Category.comp_id (L ≫ g)) =
        𝟙 (L ≫ g) := by
  refine cell_ext fun x => ?_
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_id, cellApp_eqToHom,
    CategoryTheory.Functor.map_id, hc]
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    ((Category.comp_id _).trans ((Category.id_comp _).trans (eqToHom_refl _ _)))

theorem cocycle_aux {g : E ⟶ E'} (δ : g ⟶ g) (y : E.total)
    (h : cellApp (𝟙 g ≫ eqToHom (Category.comp_id g).symm) y ≫
        (Hom.functor (𝟙 E')).map (cellApp (δ ≫ eqToHom (Category.comp_id g).symm) y) =
      cellApp (𝟙 g ≫ eqToHom (Category.comp_id g).symm) y ≫
        cellApp (eqToHom (Category.id_comp (𝟙 E')).symm) ((Hom.functor g).obj y)) :
    cellApp δ y = 𝟙 _ := by
  have hn : cellApp δ y ≫ eqToHom (congrArg (fun f : E ⟶ E' => (Hom.functor f).obj y)
      (Category.comp_id g).symm) = eqToHom (congrArg (fun f : E ⟶ E' => (Hom.functor f).obj y)
      (Category.comp_id g).symm) := by
    have : IsIso (cellApp (𝟙 g ≫ eqToHom (Category.comp_id g).symm) y) :=
      Iso.isIso_hom ((𝟙 g ≫ eqToHom (Category.comp_id g).symm).1.app y)
    refine ((cancel_epi (cellApp (𝟙 g ≫ eqToHom (Category.comp_id g).symm) y)).1 ?_)
    simp only [cellApp_comp, cellApp_id, cellApp_eqToHom] at h ⊢
    exact h
  exact (Category.comp_id _).symm.trans hn

/-- The data of two families on the two vertices. -/
@[implicit_reducible] def twoPoints (X : Fin 2 → PrOp.Fam.{w} k) :
    CellMap k (∂Δ[0 + 1] : SSet.{w + 2}) where
  obj v := X (boundaryPos v)
  map e := eqToHom (congrArg X (boundaryPos_eq_of_edge e))
  cell _ := eqToHom (eqToHom_trans _ _).symm
  map_id _ := eqToHom_refl _ _
  cell_idComp _ := rfl
  cell_compId _ := rfl
  cocycle _ _ _ _ _ _ _ _ _ x := eqToHom_cocycle _ _ _ _ _ _ _ _ _ _ x

theorem twoPoints_comm_aux {X : Fin 2 → PrOp.Fam.{w} k} (C : ∀ i, EdgeCocone P (X i)) {i j : Fin 2}
    (h : i = j) {a b : K _⦋0⦌} (e : SSet.Edge a b) (x : (P.obj a).total)
    (ea : (C i).leg a ≫ eqToHom (congrArg X h) = (C j).leg a)
    (eb : (C i).leg b ≫ eqToHom (congrArg X h) = (C j).leg b) :
    cellApp (eqToHom ea) x ≫ cellApp ((C j).cell e) x =
      (Hom.functor (eqToHom (congrArg X h))).map (cellApp ((C i).cell e) x) ≫
        cellApp (eqToHom eb) ((Hom.functor (P.map e)).obj x) := by
  subst h
  exact CoconeFamily.comm_self_aux rfl ea eb _ x

/-- Two cocones as a family on the two vertices. -/
def twoPointsFamily {X : Fin 2 → PrOp.Fam.{w} k} (C : ∀ i, EdgeCocone P (X i)) :
    CoconeFamily P (twoPoints X) where
  cone v := C (boundaryPos v)
  nu {v v'} f a := eqToHom (by
    have key : ∀ {i j : Fin 2} (h : i = j),
        (C i).leg a ≫ eqToHom (congrArg X h) = (C j).leg a := by
      intro i j h
      subst h
      exact Category.comp_id _
    exact key (boundaryPos_eq_of_edge f))
  comm f _ _ e x := twoPoints_comm_aux C (boundaryPos_eq_of_edge f) e x _ _
  comp_nu s a := eqToHom_comp_nu _ _ _ (eqToHom_trans _ _).symm _ _ _

theorem EdgeCocone.Extends.exists_fac (hG : G.Extends) (hE : E.1 = 1) (hE' : E'.1 = 1)
    (G' : EdgeCocone P E') :
    ∃ (f : E ⟶ E') (hf : IsUnaryHom f), Nonempty (G.postcomp f hf ⟶ G') := by
  let X : Fin 2 → PrOp.Fam.{w} k := Fin.cases E fun _ => E'
  let C : ∀ i, EdgeCocone P (X i) := Fin.cases G fun _ => G'
  have hX : ∀ i, (X i).1 = 1 := Fin.cases hE fun _ => hE'
  exact hG.exists_hom (V := twoPoints X) ⟨fun _ => hX _, fun {a b} e i => by
    have key : ∀ {Y Z : PrOp.Fam.{w} k} (h : Y = Z), IsUnaryHom (eqToHom h) := by
      intro Y Z h
      subst h
      exact isUnaryHom_id Y
    exact key (congrArg X (boundaryPos_eq_of_edge e)) i⟩
    (twoPointsFamily C) rfl (fun a => heq_of_eq (rfl : (C 0).leg a = G.leg a))
    fun e => heq_of_eq (rfl : (C 0).cell e = G.cell e)

theorem EdgeCocone.Extends.exists_cell (hG : G.Extends) (hE : E.1 = 1) (hE' : E'.1 = 1)
    {f g : E ⟶ E'} {hf : IsUnaryHom f} {hg : IsUnaryHom g}
    (m : G.postcomp f hf ⟶ G.postcomp g hg) :
    ∃ γ : f ⟶ g, ∀ a x, cellApp γ ((Hom.functor (G.leg a)).obj x) = cellApp (m.app a) x := by
  let S : Fan E E' 2 :=
    { f := ![f, g]
      isUnary := fun j => by fin_cases j <;> assumption
      c := fun {j l} _ hjl => eqToHom
        (((Category.comp_id _).trans (congrArg ![f, g] (hjl.resolve_right (by decide)))).symm)
      c_self := fun _ => rfl }
  let θ : ∀ j, G.postcomp (S.f j) (S.isUnary j) ⟶ G.postcomp g hg :=
    Fin.cases m fun j => Fin.cases (𝟙 (G.postcomp g hg)) (fun i => i.elim0) j
  obtain ⟨γ, hγ⟩ := hG.exists_triangle (S.isUnary_boundary (by decide) hE hE')
    (S.family θ (by decide) fun hn => absurd hn (by decide)) rfl (fun _ => HEq.rfl)
    fun _ => HEq.rfl
  exact ⟨Groupoid.inv (γ ≫ eqToHom (Category.comp_id f)),
    fun a x => cellApp_eq_of_triangle (hγ a) x⟩

/-- The fan of an automorphism on three vertices. -/
def Fan.twist {g : E ⟶ E'} (hg : IsUnaryHom g) (δ : g ⟶ g) : Fan E E' 3 where
  f _ := g
  isUnary _ := hg
  c {j l} _ _ := (if j = 0 ∧ l = 1 then δ else 𝟙 g) ≫ eqToHom (Category.comp_id g).symm
  c_self j := by
    rw [if_neg (by rintro ⟨rfl, h⟩; exact absurd h (by decide)), Category.id_comp]

theorem Fan.isCompatible_twist {g : E ⟶ E'} (hg : IsUnaryHom g) (δ : g ⟶ g)
    (hδ : ∀ a x, cellApp δ ((Hom.functor (G.leg a)).obj x) = 𝟙 _) :
    (Fan.twist hg δ).IsCompatible (G := G) (G' := G.postcomp g hg)
      fun _ => 𝟙 (G.postcomp g hg) := by
  intro _ j l _ a
  change PrOp.Fam.whiskerLeft (G.leg a)
      ((if j = 0 ∧ l = 1 then δ else 𝟙 g) ≫ eqToHom (Category.comp_id g).symm) ≫
      PrOp.Fam.whiskerRight (𝟙 (G.leg a ≫ g)) (𝟙 E') ≫
        eqToHom (Category.comp_id (G.leg a ≫ g)) = 𝟙 (G.leg a ≫ g)
  refine compatible_aux _ fun x => ?_
  split_ifs
  · exact hδ a x
  · exact cellApp_id _ _

theorem EdgeCocone.Extends.eq_id_of_app_leg (hG : G.Extends) (hE : E.1 = 1) (hE' : E'.1 = 1)
    {g : E ⟶ E'} (hg : IsUnaryHom g) (δ : g ⟶ g)
    (hδ : ∀ a x, cellApp δ ((Hom.functor (G.leg a)).obj x) = 𝟙 _) (y : E.total) :
    cellApp δ y = 𝟙 _ := by
  refine cocycle_aux δ y ?_
  exact hG.cocycle ((Fan.twist hg δ).isUnary_boundary (by decide) hE hE')
    ((Fan.twist hg δ).family (fun _ => 𝟙 (G.postcomp g hg)) (by decide)
      (Fan.isCompatible_twist hg δ hδ))
    rfl (fun a => heq_of_eq (rfl : G.leg a = G.leg a))
    (fun e => heq_of_eq (rfl : G.cell e = G.cell e))
    (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) y

theorem EdgeCocone.Extends.eq_of_app_leg (hG : G.Extends) (hE : E.1 = 1) (hE' : E'.1 = 1)
    {f g : E ⟶ E'} (hg : IsUnaryHom g) (γ γ' : f ⟶ g)
    (h : ∀ a x, cellApp γ ((Hom.functor (G.leg a)).obj x) =
      cellApp γ' ((Hom.functor (G.leg a)).obj x)) : γ = γ' := by
  have hδ : Groupoid.inv γ ≫ γ' = 𝟙 g := cell_ext fun y =>
    (hG.eq_id_of_app_leg hE hE' hg _ (fun a x => by
      rw [cellApp_comp, ← h a x, inv_hom_comp_cellApp]) y).trans (cellApp_id _ _).symm
  calc γ = γ ≫ Groupoid.inv γ ≫ γ' := by rw [hδ, Category.comp_id]
    _ = γ' := by rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]

theorem EdgeCocone.Extends.isUniversal (hG : G.Extends) (hE : E.1 = 1) : G.IsUniversal :=
  ⟨fun hE' G' => hG.exists_fac hE hE' G', fun hE' _ _ _ _ m => hG.exists_cell hE hE' m,
    fun hE' _ _ hg γ γ' h => hG.eq_of_app_leg hE hE' hg γ γ' h⟩

/-! ### Colimit cocones -/

variable (h : K ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
  {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌}
  (h₁ : (ofHom (h ≫ (underlying (PrOp.proj k)).ι)).comap (endAt K 1) = constData K E)

theorem extends_of_isColimitCocone (hE : (ofHom (underlying (PrOp.proj k)).ι).obj x = E)
    (hx : IsColimitCocone h x) :
    ((ofHom (h ≫ (underlying (PrOp.proj k)).ι)).cocone (isUnary_ofHom_ι h) h₁).Extends :=
  fun hV D hv hl hc => exists_extension_of_isColimitCocone h h₁ hE hx hV D hv hl hc

/-- The cocone of a colimit cocone is universal. -/
theorem isUniversal_of_isColimitCocone (hE : (ofHom (underlying (PrOp.proj k)).ι).obj x = E)
    (hx : IsColimitCocone h x) :
    ((ofHom (h ≫ (underlying (PrOp.proj k)).ι)).cocone (isUnary_ofHom_ι h) h₁).IsUniversal :=
  EdgeCocone.Extends.isUniversal (extends_of_isColimitCocone h h₁ hE hx)
    (hE ▸ ((CategoryTheory.Category.id_comp (underlying (PrOp.proj.{w} k)).ι) ▸
      isUnary_ofHom_ι (𝟙 (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))).card_obj x)

end FactorizationHomology.Bridge

end
