import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurvePaths
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Maps of spaces from systems of lines and homotopies between them

A system of lines with a fold that carries composite algebras to composite algebras gives a map of
the spaces of composite algebras, in all degrees. Two systems joined by a natural transformation
which carries every cell kept by the second fold onto a single cell and the second fold to the
first give homotopic maps.

## Main definitions

* `Canon.Planar.systemMap`: the map of a system of lines.
* `Canon.Planar.systemHomotopy`: the homotopy of a natural transformation.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p p' : SegalGamma}
  {v v' : MultiSimplex (m + 1)} {q q' : SimplexCategory}
  {Φ₀ Φ₁ : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ ⥤
    (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ}
  (θ₀ : Φ₀ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m)
  (θ₁ : Φ₁ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m)
  (rl : v' (Fin.last m) ⟶ v (Fin.last m))

/-- A family carried along a system of lines. -/
def systemFamily (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    NerveSection (moritaProjection v' q) ((S.gridDiagram m).obj p') :=
  pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
    (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
    (G := (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
    s Φ₀ (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _) θ₀

/-- Carrying along a system of lines commutes with maps of the parameters. -/
theorem systemFamily_transport (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p))
    (c : q' ⟶ q) :
    (systemFamily θ₀ rl s).transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v') c =
      systemFamily θ₀ rl (s.transport ((S.gridDiagram m).map (𝟙 p)) (𝟙 v) c) := by
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
  refine (NerveSection.app_transport_id (K := S.gridDiagram m) _ _ (σ, w, w₀)).trans ?_
  exact congrArg ((S.diagram.map _).app d) (NerveSection.app_transport_id (K := S.gridDiagram m)
    s c (m := d) ((nerveMap Φ₀).app d σ, (SSet.stdSimplex.map rl).app d w, w₀)).symm

/-- At a vertex of the parameters it is the family of the value there. -/
theorem atVertex_systemFamily (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p))
    (i : Fin ((v' (Fin.last m)).len + 1)) (r : Fin (q.len + 1)) :
    (systemFamily θ₀ rl s).atVertex i r = (systemFamily θ₀ rl
      (s.transport ((S.gridDiagram m).map (𝟙 p)) (𝟙 v)
        (SimplexCategory.const ⦋0⦌ q r))).atVertex i 0 := by
  rw [← systemFamily_transport, CategoryTheory.Functor.map_id, IsMoritaFamily.atVertex_transport,
    NerveSection.transport_id]
  rfl

/-- A system of lines carries cells to cells. -/
abbrev CarriesCells (S : SymmetricMonoidalQuasicategory.{u}) : Prop :=
  ∀ x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌,
    IsMoritaFamily (S.gridDiagram m) (systemFamily θ₀ rl x.1)

variable {θ₀ θ₁ rl} (h₀ : CarriesCells θ₀ rl S) (h₁ : CarriesCells θ₁ rl S)

include h₀ in
/-- A system of lines which carries cells to cells carries families to families. -/
theorem isMoritaFamily_systemFamily
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p))
    (hs : IsMoritaFamily (S.gridDiagram m) s) :
    IsMoritaFamily (S.gridDiagram m) (systemFamily θ₀ rl s) := by
  have hat : ∀ r, IsMoritaFamily (S.gridDiagram m) (systemFamily θ₀ rl
      (s.transport ((S.gridDiagram m).map (𝟙 p)) (𝟙 v) (SimplexCategory.const ⦋0⦌ q r))) :=
    fun r ↦ h₀ ⟨_, hs.transport (𝟙 p) (𝟙 v) (SimplexCategory.const ⦋0⦌ q r)⟩
  refine ⟨fun i r ↦ ?_, fun e ↦ ?_, fun p'' f w g i r ↦ ?_⟩
  · rw [atVertex_systemFamily]
    exact (hat r).1 i 0
  · rintro ⟨b, hb⟩ ⟨b', hb'⟩
    refine SSet.isEquivalenceEdge_mk'_app (hs.2.1
      ((nerveMap Φ₀).app _ e.1, (SSet.stdSimplex.map rl).app _ e.2.1, e.2.2) ?_ ?_) _
    · exact ⟨(nerveMap Φ₀).app _ b, (congrArg _ hb).trans (NatTrans.naturality_apply _ _ _)⟩
    · exact ⟨(SSet.stdSimplex.map rl).app _ b',
        (congrArg _ hb').trans (NatTrans.naturality_apply _ _ _)⟩
  · have h := (hat r).2.2 f g i 0
    rw [← systemFamily_transport, NerveSection.transport_transport,
      ← CategoryTheory.Functor.map_comp, Category.id_comp, Category.comp_id,
      Category.id_comp] at h
    rw [IsMoritaFamily.atVertex_transport] at h
    exact h

/-- The map of spaces of a system of lines. -/
def systemMap : (S.moritaGamma m).obj (p, op v) ⟶ (S.moritaGamma m).obj (p', op v') where
  app _ := ↾fun s ↦ ⟨systemFamily θ₀ rl s.1, isMoritaFamily_systemFamily h₀ s.1 s.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (systemFamily_transport θ₀ rl s.1 g.unop).symm

@[simp]
theorem systemMap_app {d : SimplexCategoryᵒᵖ} (s : ((S.moritaGamma m).obj (p, op v)).obj d) :
    ((systemMap h₀).app d s).1 = systemFamily θ₀ rl s.1 :=
  rfl

variable (θ₀ θ₁ rl)
variable (α : Φ₀ ⟶ Φ₁)
  (h : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀)

/-- The chains with the parameters of a homotopy as chains with a vertex of an arrow. -/
def prismDomain (v' : MultiSimplex (m + 1)) (c : q ⟶ ⦋1⦌) :
    moritaDomain v' q ⟶ nerve ((Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ × Fin 2) ⊗
      (SSet.stdSimplex.obj (v' (Fin.last m)) ⊗ SSet.stdSimplex.obj q : SSet.{0}) :=
  lift
    { app := fun d ↦ ↾fun y : (moritaDomain v' q).obj d ↦
        (y.1).prod' ((SSet.stdSimplex.asOrderHom
          ((SSet.stdSimplex.map c).app d y.2.2)).monotone.functor) }
    (snd _ _)

/-- The family over the chains with a vertex of an arrow. -/
def prismFamily (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :=
  pushFamily (K := levelIndex p m) (K' := levelIndex p' m) (F := S.diagram)
    (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op)
    (G := CategoryTheory.Prod.fst _ (Fin 2) ⋙
      (Over.forget ((MultiSimplex.firstIndices m).obj v')).op)
    s (joinFunctor α) (SSet.stdSimplex.map rl ⊗ₘ 𝟙 _) (joinFold α θ₀ θ₁ h)

/-- The family of the homotopy at given parameters. -/
def homotopyFamily (c : q ⟶ ⦋1⦌)
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    NerveSection (moritaProjection v' q) ((S.gridDiagram m).obj p') :=
  (prismFamily θ₀ θ₁ rl α h s).pullback (prismDomain v' c)

/-- The families of the homotopy commute with maps of the parameters. -/
theorem homotopyFamily_transport (c : q ⟶ ⦋1⦌)
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) (g : q' ⟶ q) :
    (homotopyFamily θ₀ θ₁ rl α h c s).transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v') g =
      homotopyFamily θ₀ θ₁ rl α h (g ≫ c)
        (s.transport ((S.gridDiagram m).map (𝟙 p)) (𝟙 v) g) := by
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
  refine (NerveSection.app_transport_id (K := S.gridDiagram m) _ _ (σ, w, w₀)).trans ?_
  exact congrArg ((S.diagram.map _).app d) (NerveSection.app_transport_id (K := S.gridDiagram m)
    s g (m := d) ((nerveMap (joinFunctor α)).app d ((σ : ComposableArrows _ d.unop.len).prod'
      (SSet.stdSimplex.asOrderHom
        ((SSet.stdSimplex.map (g ≫ c)).app d w₀)).monotone.functor),
      (SSet.stdSimplex.map rl).app d w, w₀)).symm

/-- At a constant parameter the family of the homotopy is that of the system at its vertex. -/
theorem homotopyFamily_const
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    homotopyFamily θ₀ θ₁ rl α h (SimplexCategory.const q ⦋1⦌ 0) s = systemFamily θ₀ rl s ∧
      homotopyFamily θ₀ θ₁ rl α h (SimplexCategory.const q ⦋1⦌ 1) s = systemFamily θ₁ rl s := by
  constructor
  all_goals
    refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
    refine congrArg ((S.diagram.map _).app d) (eq_of_heq (NerveSection.app_heq s
      (Prod.ext ?_ rfl)))
    exact congrArg
      (fun F : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ ⥤ _ ↦
        (σ : ComposableArrows _ d.unop.len) ⋙ F) (sectLeft_comp_joinFunctor α _)

/-- Every kept cell of the second fold lies over a single cell. -/
abbrev KeepsCells : Prop :=
  ∀ z (c : Fin p.card) (j : MultiSimplex.Cell (Φ₁.obj z).unop.left),
    (θ₁.app z).toFun (finProdFinEquiv (c, finPiFinEquiv j)) ≠ none → ∀ i,
      (((α.app z).unop.left i).toOrderHom (j i).succ : ℕ) =
        ((α.app z).unop.left i).toOrderHom (j i).castSucc + 1

/-- The chain from an object through a vertex of an arrow, with parameters on a triangle. -/
def prismTriangle (a : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ)
    (b : (SSet.stdSimplex.obj (v' (Fin.last m)) : SSet.{0}) _⦋0⦌) (f : Fin 2 →o Fin (q.len + 1)) :
    nerve (Fin 3) ⟶ nerve ((Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ × Fin 2) ⊗
      (SSet.stdSimplex.obj (v' (Fin.last m)) ⊗ SSet.stdSimplex.obj q : SSet.{0}) :=
  lift (nerveMap (((Functor.const _).obj a).prod'
      (show Monotone (![0, 0, 1] : Fin 3 → Fin 2) by decide).functor))
    (lift (SSet.const b)
      { app := fun d ↦ ↾fun σ : (nerve (Fin 3)).obj d ↦ SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk (f.comp (OrderHom.comp
            ⟨![0, 1, 1], by decide⟩ ⟨(σ : ComposableArrows (Fin 3) d.unop.len).obj,
              fun _ _ l ↦ leOfHom ((σ : ComposableArrows (Fin 3) d.unop.len).map (homOfLE l))⟩))) })

variable {θ₀ θ₁ rl α h}

/-- An edge over one chain and one vertex of the parameters goes to an equivalence. -/
theorem isEquivalenceEdge_prismFamily_degenerate
    {s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)}
    (hs : IsMoritaFamily (S.gridDiagram m) s)
    (z : (nerve ((Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ × Fin 2)) _⦋0⦌)
    (b : (SSet.stdSimplex.obj (v' (Fin.last m)) : SSet.{0}) _⦋0⦌)
    (w₀ : (SSet.stdSimplex.obj q : SSet.{0}) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((prismFamily θ₀ θ₁ rl α h s).app (m := op ⦋1⦌)
      ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z,
        (SSet.stdSimplex.obj _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b, w₀))) :=
  SSet.isEquivalenceEdge_mk'_app (hs.2.1
    ((nerveMap (joinFunctor α)).app _ ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z),
      (SSet.stdSimplex.map rl).app _
        ((SSet.stdSimplex.obj _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b), w₀)
    ⟨_, NatTrans.naturality_apply _ _ _⟩ ⟨_, NatTrans.naturality_apply _ _ _⟩) _

variable (hk : KeepsCells θ₁ α)

theorem prod_eqToHom_fst {C D : Type} [SmallCategory C] [SmallCategory D] {x y : C × D}
    (e : x = y) : (eqToHom e).1 = eqToHom (congrArg Prod.fst e) := by
  subst e
  rfl

include hk in
/-- An edge across the arrow over one chain goes to an equivalence: it is the composite of an
edge of the first system and the arrow of the transformation. -/
theorem isEquivalenceEdge_prismFamily_across
    {s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)}
    (hs : IsMoritaFamily (S.gridDiagram m) s)
    (a : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ)
    (b : Fin ((v' (Fin.last m)).len + 1)) (f : Fin 2 →o Fin (q.len + 1)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((prismFamily θ₀ θ₁ rl α h s).app
      ((prismTriangle a (SSet.stdSimplex.obj₀Equiv.symm b) f).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 2 by decide)))))) := by
  let F₃ : Fin 3 ⥤ (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ × Fin 2 :=
    ((Functor.const _).obj a).prod'
      (show Monotone (![0, 0, 1] : Fin 3 → Fin 2) by decide).functor
  let t : NerveSection (nerveMap (F₃ ⋙ CategoryTheory.Prod.fst _ (Fin 2) ⋙
      (Over.forget ((MultiSimplex.firstIndices m).obj v')).op))
        ((S.gridDiagram m).obj p') :=
    (prismFamily θ₀ θ₁ rl α h s).pullback (prismTriangle a (SSet.stdSimplex.obj₀Equiv.symm b) f)
  let u : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  let w : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  -- the arrow of the transformation at the far vertex
  have hg : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue w)) := by
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ (isEquivalenceEdge_map_arrowValue
      (s.atVertex (rl.toOrderHom b) (f 1)) (hs.1 _ _) (α.app a) (θ₁.app a)
      (fun c j hc i ↦ hk a c j hc i))
    symm
    refine congrArg ((S.diagram.map _).app (op ⦋1⦌)) (eq_of_heq (NerveSection.app_heq s
      (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      show (joinFunctor α).map _ = _
      rw [joinFunctor_map]
      exact (congrArg (_ ≫ ·) (Φ₁.map_id a)).trans (Category.comp_id _)
    · rfl
    · exact SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl
  -- the first system along the parameters
  have hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue u)) := by
    show SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((prismFamily θ₀ θ₁ rl α h s).app
      ((prismTriangle a _ f).app (op ⦋1⦌) _)))
    refine NerveSection.isEquivalenceEdge_app_congr ?_
      (isEquivalenceEdge_prismFamily_degenerate hs (ComposableArrows.mk₀ (a, 0))
        (SSet.stdSimplex.obj₀Equiv.symm b) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f)))
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine ComposableArrows.ext₁ rfl rfl (Prod.ext ?_ (Subsingleton.elim _ _))
      simp
      rfl
    · exact SSet.stdSimplex.ext _ _ fun l ↦ rfl
    · exact SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl
  exact (NerveSection.isEquivalenceEdge_comp_iff_of_right (F := (S.gridDiagram m).obj p')
    (fun _ ↦ S.isQuasicategory _) t u w hg).1 (SSet.isEquivalenceEdge_mk'_app hf _)

include h₀ h₁ hk in
/-- The families of the homotopy are families of composite algebras. -/
theorem isMoritaFamily_homotopyFamily (c : q ⟶ ⦋1⦌)
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p))
    (hs : IsMoritaFamily (S.gridDiagram m) s) :
    IsMoritaFamily (S.gridDiagram m) (homotopyFamily θ₀ θ₁ rl α h c s) := by
  have hat : ∀ r, IsMoritaFamily (S.gridDiagram m)
      ((homotopyFamily θ₀ θ₁ rl α h c s).transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
        (SimplexCategory.const ⦋0⦌ q r)) := fun r ↦ by
    rw [homotopyFamily_transport]
    have hx := hs.transport (𝟙 p) (𝟙 v) (SimplexCategory.const ⦋0⦌ q r)
    obtain hr | hr : SimplexCategory.const ⦋0⦌ q r ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ∨
        SimplexCategory.const ⦋0⦌ q r ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      generalize SimplexCategory.const ⦋0⦌ q r ≫ c = t
      obtain ⟨i, rfl⟩ : ∃ i, t = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
        ⟨t.toOrderHom 0, SimplexCategory.eq_const_of_zero t⟩
      match i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    · rw [hr, (homotopyFamily_const θ₀ θ₁ rl α h _).1]
      exact isMoritaFamily_systemFamily h₀ _ hx
    · rw [hr, (homotopyFamily_const θ₀ θ₁ rl α h _).2]
      exact isMoritaFamily_systemFamily h₁ _ hx
  have hv : ∀ i r, (homotopyFamily θ₀ θ₁ rl α h c s).atVertex i r =
      ((homotopyFamily θ₀ θ₁ rl α h c s).transport ((S.gridDiagram m).map (𝟙 p')) (𝟙 v')
        (SimplexCategory.const ⦋0⦌ q r)).atVertex i 0 := fun i r ↦ by
    rw [CategoryTheory.Functor.map_id, IsMoritaFamily.atVertex_transport,
      NerveSection.transport_id]
    rfl
  refine ⟨fun i r ↦ ?_, fun e ↦ ?_, fun p'' f w g i r ↦ ?_⟩
  · rw [hv]
    exact (hat r).1 i 0
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨σ, w, w₀⟩ := e
    dsimp only at ha hb
    subst ha hb
    let f := SSet.stdSimplex.asOrderHom w₀
    let o := SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.map c).app (op ⦋1⦌) w₀)
    let a' : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ :=
      (a : ComposableArrows (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ 0).left
    by_cases ho : o 0 = o 1
    · -- a constant vertex of the arrow: the edge of one of the systems
      show SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((prismFamily θ₀ θ₁ rl α h s).app
        ((prismDomain v' c).app (op ⦋1⦌) _)))
      refine NerveSection.isEquivalenceEdge_app_congr ?_
        (isEquivalenceEdge_prismFamily_degenerate hs (ComposableArrows.mk₀ (a', o 0)) b w₀)
      refine Prod.ext ?_ rfl
      refine ComposableArrows.ext₁ rfl (Prod.ext rfl ho) ?_
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (prod_eqToHom_fst _).symm (congrArg₂ (· ≫ ·)
        (show 𝟙 a' = _ from ((a : ComposableArrows _ 0).map_id 0).symm) (prod_eqToHom_fst _).symm))
      show 𝟙 a' = 𝟙 a' ≫ 𝟙 a' ≫ 𝟙 a'
      simp
    · -- an edge across the arrow: the composite of an edge of the first system and an arrow
      have hoo : o 0 = 0 ∧ o 1 = 1 := by
        have := o.monotone (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
        obtain ⟨a₀, ha₀⟩ : ∃ a₀, o 0 = a₀ := ⟨_, rfl⟩
        obtain ⟨b₀, hb₀⟩ : ∃ b₀, o 1 = b₀ := ⟨_, rfl⟩
        rw [ha₀, hb₀] at this ho ⊢
        fin_cases a₀ <;> fin_cases b₀ <;> simp_all
      obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
      show SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((prismFamily θ₀ θ₁ rl α h s).app
        ((prismDomain v' c).app (op ⦋1⦌) _)))
      refine NerveSection.isEquivalenceEdge_app_congr ?_
        (isEquivalenceEdge_prismFamily_across hk hs a' b f)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · refine ComposableArrows.ext₁ (Prod.ext rfl hoo.1.symm) (Prod.ext rfl hoo.2.symm) ?_
        refine Prod.ext ?_ (Subsingleton.elim _ _)
        refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (prod_eqToHom_fst _).symm (congrArg₂ (· ≫ ·)
          (show 𝟙 a' = _ from ((a : ComposableArrows _ 0).map_id 0).symm) (prod_eqToHom_fst _).symm))
        show 𝟙 a' = 𝟙 a' ≫ 𝟙 a' ≫ 𝟙 a'
        simp
      · exact SSet.stdSimplex.ext _ _ fun l ↦ rfl
      · exact SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl
  · have hz := (hat r).2.2 f g i 0
    rw [NerveSection.transport_transport, ← CategoryTheory.Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.id_comp] at hz
    rw [IsMoritaFamily.atVertex_transport] at hz
    exact hz

/-- **Systems of lines joined by a natural transformation give homotopic maps.** -/
def systemHomotopy (α : Φ₀ ⟶ Φ₁)
    (h : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀)
    (hk : KeepsCells θ₁ α) : SSet.Homotopy (systemMap h₀) (systemMap h₁) where
  h :=
    { app := fun d ↦ ↾fun x ↦ ⟨homotopyFamily θ₀ θ₁ rl α h (SSet.stdSimplex.objEquiv x.2) x.1.1,
        isMoritaFamily_homotopyFamily h₀ h₁ hk _ x.1.1 x.1.2⟩
      naturality := fun d d' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (homotopyFamily_transport θ₀ θ₁ rl α h _ x.1.1 g.unop).symm }
  h₀ := by
    ext d x
    exact Subtype.ext (homotopyFamily_const θ₀ θ₁ rl α h x.1).1
  h₁ := by
    ext d x
    exact Subtype.ext (homotopyFamily_const θ₀ θ₁ rl α h x.1).2
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end Canon.Planar
