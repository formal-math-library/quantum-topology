import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.MapSpace
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Homotopy classes of maps into mapping spaces

Let `X` be a quasicategory with objects `x` and `y` and let `K` be a simplicial set. A map
`K ⟶ X(x, y)` is a homotopy between the constant maps at `x` and at `y`, so it has a class in
the homotopy category of `Fun(K, X)`. This gives a bijection between the homotopy classes of such
maps and the morphisms from one constant map to the other.

## Main definitions

* `CobordismGeneral.Localisation.mapSpaceClassEquiv`.

## Main results

* `CobordismGeneral.Localisation.homMk_eq_of_square`: a square with constant sides has two equal
  classes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet HigherCat SSet.KanHomotopy

namespace CobordismGeneral.Localisation

variable {X E K : SSet.{u}}

/-- The simplex of the interval with the given increasing list of vertices, Mathlib's
`SSet.stdSimplex.objMk` with the monotonicity as a separate argument. -/
abbrev intervalSimplex {m : ℕ} (v : Fin (m + 1) → Fin 2) (hv : Monotone v) :
    (Δ[1] : SSet.{u}) _⦋m⦌ :=
  stdSimplex.objMk ⟨v, hv⟩

/-- Two edges that are opposite sides of a square whose other sides are constant have one class
in the homotopy category. -/
theorem homMk_eq_of_square {x y : E _⦋0⦌} (Q : Δ[1] ⊗ Δ[1] ⟶ E) (e e' : Edge x y)
    (h₀ : yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Q) = e.edge)
    (h₁ : yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Q) = e'.edge)
    (hx : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Q = SSet.const x)
    (hy : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Q = SSet.const y) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have hs : ∀ (i : Fin 3) (v w : Fin 3 → Fin 2) (hv : Monotone v) (hw : Monotone w)
      (v' w' : Fin 2 → Fin 2) (hv' : Monotone v') (hw' : Monotone w'),
      v ∘ i.succAbove = v' → w ∘ i.succAbove = w' →
      E.δ i (Q.app _ (intervalSimplex v hv, intervalSimplex w hw)) =
        Q.app _ (intervalSimplex v' hv', intervalSimplex w' hw') := by
    intro i v w hv hw v' w' hv' hw' h h'
    subst h h'
    exact (NatTrans.naturality_apply Q (SimplexCategory.δ i).op _).symm
  have hc : ∀ i : Fin 2, yonedaEquiv
      (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ (Δ[1] : SSet.{u})) =
        intervalSimplex (fun _ => i) monotone_const := by
    intro i
    rw [yonedaEquiv_const_one]
    ext j
    fin_cases j <;> rfl
  have hb : Q.app _ (intervalSimplex id monotone_id, intervalSimplex (fun _ => 0) monotone_const) =
      e.edge := by
    rw [← h₀, yonedaEquiv_comp, ← hc]
    rfl
  have ht : Q.app _ (intervalSimplex id monotone_id, intervalSimplex (fun _ => 1) monotone_const) =
      e'.edge := by
    rw [← h₁, yonedaEquiv_comp, ← hc]
    rfl
  have hl : Q.app _ (intervalSimplex (fun _ => 0) monotone_const, intervalSimplex id monotone_id) =
      (Edge.id x).edge := by
    rw [Edge.id_edge, ← yonedaEquiv_const_one, ← hx, yonedaEquiv_comp, ← hc]
    rfl
  have hr : Q.app _ (intervalSimplex (fun _ => 1) monotone_const, intervalSimplex id monotone_id) =
      (Edge.id y).edge := by
    rw [Edge.id_edge, ← yonedaEquiv_const_one, ← hy, yonedaEquiv_comp, ← hc]
    rfl
  let d : Edge x y := Edge.mk
    (Q.app _ (intervalSimplex id monotone_id, intervalSimplex id monotone_id))
    (by
      have h := congrArg (E.δ 1) hb
      rw [e.src_eq] at h
      rw [← h]
      refine (NatTrans.naturality_apply Q (SimplexCategory.δ 1).op _).symm.trans
        (Eq.trans (congrArg _ (Prod.ext ?_ ?_))
          (NatTrans.naturality_apply Q (SimplexCategory.δ 1).op _)) <;>
        ext j <;> fin_cases j <;> rfl)
    (by
      have h := congrArg (E.δ 0) ht
      rw [e'.tgt_eq] at h
      rw [← h]
      refine (NatTrans.naturality_apply Q (SimplexCategory.δ 0).op _).symm.trans
        (Eq.trans (congrArg _ (Prod.ext ?_ ?_))
          (NatTrans.naturality_apply Q (SimplexCategory.δ 0).op _)) <;>
        ext j <;> fin_cases j <;> rfl)
  have τ₁ : Edge.CompStruct e (Edge.id y) d := Edge.CompStruct.mk
    (Q.app _ (intervalSimplex ![0, 1, 1] (by decide), intervalSimplex ![0, 0, 1] (by decide)))
    ((hs 2 _ _ _ _ _ _ _ _ (by decide) (by decide)).trans hb)
    ((hs 0 _ _ _ _ _ _ _ _ (by decide) (by decide)).trans hr)
    (hs 1 _ _ _ _ _ _ _ _ (by decide) (by decide))
  have τ₂ : Edge.CompStruct (Edge.id x) e' d := Edge.CompStruct.mk
    (Q.app _ (intervalSimplex ![0, 0, 1] (by decide), intervalSimplex ![0, 1, 1] (by decide)))
    ((hs 2 _ _ _ _ _ _ _ _ (by decide) (by decide)).trans hl)
    ((hs 0 _ _ _ _ _ _ _ _ (by decide) (by decide)).trans ht)
    (hs 1 _ _ _ _ _ _ _ _ (by decide) (by decide))
  have e₁ := Truncated.HomotopyCategory.homMk_comp_homMk τ₁.toTruncated
  have e₂ := Truncated.HomotopyCategory.homMk_comp_homMk τ₂.toTruncated
  have iy : Truncated.HomotopyCategory.homMk (Edge.id y).toTruncated = 𝟙 _ :=
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj E) y
  have ix : Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 _ :=
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj E) x
  rw [iy, Category.comp_id] at e₁
  rw [ix, Category.id_comp] at e₂
  exact e₁.trans e₂.symm

variable {x y : X _⦋0⦌}

/-- The homotopy between constant maps of a map into a mapping space. -/
noncomputable def pathOfMap (g : K ⟶ X.mapSpace x y) :
    SSet.Homotopy (SSet.const x : K ⟶ X) (SSet.const y) where
  h := (β_ K Δ[1]).hom ≫ mapSpace.arrows g
  h₀ := by
    rw [← mapSpace.lift_const_zero_comp_arrows g]
    ext n a
    rfl
  h₁ := by
    rw [← mapSpace.lift_const_one_comp_arrows g]
    ext n a
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The morphism between constant maps given by a map into a mapping space. -/
noncomputable def classOfMap (g : K ⟶ X.mapSpace x y) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj X))
        (funVertex (SSet.const x : K ⟶ X)) ⟶
      Truncated.HomotopyCategory.mk (funVertex (SSet.const y : K ⟶ X)) :=
  Truncated.HomotopyCategory.homMk (homotopyEdge (pathOfMap g)).toTruncated

/-- Homotopic maps into a mapping space have one class. -/
theorem classOfMap_eq_of_homotopy {g g' : K ⟶ X.mapSpace x y} (H : SSet.Homotopy g g') :
    classOfMap g = classOfMap g' := by
  refine homMk_eq_of_square (curry ((α_ K Δ[1] Δ[1]).inv ≫ (β_ K Δ[1]).hom ▷ Δ[1] ≫
    (α_ Δ[1] K Δ[1]).hom ≫ mapSpace.arrows H.h)) _ _ ?_ ?_ ?_ ?_
  · rw [← curry_natural_left]
    refine congrArg (fun t => yonedaEquiv (curry t)) ?_
    change _ = (β_ K Δ[1]).hom ≫ mapSpace.arrows g
    refine Eq.trans ?_ (congrArg (fun t => (β_ K Δ[1]).hom ≫ mapSpace.arrows t) H.h₀)
    rw [mapSpace.arrows_comp]
    ext n a
    rfl
  · rw [← curry_natural_left]
    refine congrArg (fun t => yonedaEquiv (curry t)) ?_
    change _ = (β_ K Δ[1]).hom ≫ mapSpace.arrows g'
    refine Eq.trans ?_ (congrArg (fun t => (β_ K Δ[1]).hom ≫ mapSpace.arrows t) H.h₁)
    rw [mapSpace.arrows_comp]
    ext n a
    rfl
  · rw [← curry_natural_left, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) (funVertex _),
      ← SSet.yonedaEquiv_symm_zero, funVertex, Equiv.symm_apply_apply, ← curry_natural_left,
      whiskerLeft_fst_assoc, SSet.comp_const]
    refine congrArg curry ?_
    rw [← mapSpace.lift_const_zero_comp_arrows H.h]
    ext n a
    rfl
  · rw [← curry_natural_left, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) (funVertex _),
      ← SSet.yonedaEquiv_symm_zero, funVertex, Equiv.symm_apply_apply, ← curry_natural_left,
      whiskerLeft_fst_assoc, SSet.comp_const]
    refine congrArg curry ?_
    rw [← mapSpace.lift_const_one_comp_arrows H.h]
    ext n a
    rfl

/-- The collapse of a square onto a triangle that squeezes its first side. -/
def collapseSquare : Δ[1] ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) where
  app _ := ↾fun a => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if stdSimplex.asOrderHom a.1 i = 0 then 0 else (stdSimplex.asOrderHom a.2 i).succ,
      fun i j h => by
        have h₁ := (stdSimplex.asOrderHom a.1).monotone h
        have h₂ := (stdSimplex.asOrderHom a.2).monotone h
        dsimp only
        split_ifs with hi hj
        · exact le_rfl
        · exact Fin.zero_le _
        · rename_i hi hj
          exact absurd (Fin.le_zero_iff.1 (hj ▸ h₁)) hi
        · exact Fin.succ_le_succ_iff.2 h₂⟩)
  naturality _ _ _ := rfl

/-- The class of a homotopy of constant maps, read back, is the homotopy. -/
theorem uncurry_homotopyEdge_pathOfMap (g : K ⟶ X.mapSpace x y) :
    uncurry (yonedaEquiv.symm (homotopyEdge (pathOfMap g)).edge) = (pathOfMap g).h := by
  simp [homotopyEdge]

/-- A side of a triangle of maps, read on the square that collapses onto it. -/
theorem whiskerLeft_comp_uncurry_collapseSquare (c : ((ihom K).obj X) _⦋2⦌)
    (p : Δ[1] ⟶ Δ[1] ⊗ Δ[1])
    (s : Fin 3) (e : ((ihom K).obj X) _⦋1⦌)
    (hp : yonedaEquiv (p ≫ collapseSquare.{u}) = yonedaEquiv (stdSimplex.δ s))
    (he : ((ihom K).obj X).δ s c = e) :
    K ◁ p ≫ uncurry (collapseSquare ≫ yonedaEquiv.symm c) = uncurry (yonedaEquiv.symm e) := by
  rw [← uncurry_natural_left, ← Category.assoc, yonedaEquiv.injective hp]
  refine congrArg uncurry ?_
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, he]

/-- The first vertex of a triangle is the source of its side opposite to the last vertex. -/
theorem yonedaEquiv_symm_app_zero {M : SSet.{u}} {a b : M _⦋0⦌} {e : Edge a b} (c : M _⦋2⦌)
    (h₂ : M.δ 2 c = e.edge) :
    (yonedaEquiv.symm c : Δ[2] ⟶ M).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  have := congrArg (M.δ 1) h₂
  rw [Edge.src_eq] at this
  rw [← this]
  refine Eq.trans (congrArg (fun f => M.map f c) ?_)
    (ConcreteCategory.congr_hom (M.map_comp (SimplexCategory.δ 2).op (SimplexCategory.δ 1).op) _)
  exact Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl)

/-- Maps into a mapping space of a quasicategory with one class are homotopic. -/
theorem exists_homotopy_of_classOfMap_eq [Quasicategory X] {g g' : K ⟶ X.mapSpace x y}
    (h : classOfMap g = classOfMap g') : Nonempty (SSet.Homotopy g g') := by
  obtain ⟨τ⟩ := InfinityCat.homotopicL_of_homMk_eq h
  let σ : Δ[2] ⟶ (ihom K).obj X := yonedaEquiv.symm (Edge.CompStruct.ofTruncated τ).simplex
  let T : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ X := (α_ Δ[1] K Δ[1]).inv ≫ (β_ Δ[1] K).hom ▷ Δ[1] ≫
    (α_ K Δ[1] Δ[1]).hom ≫ uncurry (collapseSquare ≫ σ)
  refine ⟨{
    h := mapSpace.ofArrows T ?_ ?_
    h₀ := mapSpace.hom_ext ?_
    h₁ := mapSpace.hom_ext ?_
    rel := by
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx }⟩
  · have e₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
        collapseSquare = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_
      apply stdSimplex.objEquiv.injective
      ext i
      rfl
    have hσ : (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) = funVertex (SSet.const x : K ⟶ X) :=
      yonedaEquiv_symm_app_zero _ (Edge.CompStruct.ofTruncated τ).d₂
    calc lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ T
        = K ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫
            uncurry (collapseSquare ≫ σ) := by
          ext n a
          rfl
      _ = SSet.const x := by
          rw [← uncurry_natural_left, reassoc_of% e₀, SSet.const_comp, hσ,
            ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) (funVertex _),
            ← SSet.yonedaEquiv_symm_zero, funVertex, Equiv.symm_apply_apply,
            ← curry_natural_left, uncurry_curry, whiskerLeft_fst_assoc, SSet.comp_const]
  · have e₁ : yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        collapseSquare) = yonedaEquiv (stdSimplex.δ 0) := by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    calc lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ T
        = K ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)) ≫
            uncurry (collapseSquare ≫ σ) := by
          ext n a
          rfl
      _ = SSet.const y := by
          rw [whiskerLeft_comp_uncurry_collapseSquare _ _ 0 _ e₁ (Edge.CompStruct.ofTruncated τ).d₀]
          change uncurry (yonedaEquiv.symm (((ihom K).obj X).σ 0 (funVertex _))) = _
          rw [← yonedaEquiv_const_one, Equiv.symm_apply_apply,
            ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) (funVertex _),
            ← SSet.yonedaEquiv_symm_zero, funVertex, Equiv.symm_apply_apply,
            ← curry_natural_left, uncurry_curry, whiskerLeft_fst_assoc, SSet.comp_const]
  · have e₂ : yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ collapseSquare) =
          yonedaEquiv (stdSimplex.δ 2) := by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    have := whiskerLeft_comp_uncurry_collapseSquare _ _ 2 _ e₂ (Edge.CompStruct.ofTruncated τ).d₂
    rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    calc Δ[1] ◁ SSet.ι₀ ≫ T
        = (β_ Δ[1] K).hom ≫ K ◁ (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
            uncurry (collapseSquare ≫ σ) := by
          ext n a
          rfl
      _ = mapSpace.arrows g := by
          rw [this]
          exact (congrArg (_ ≫ ·) (uncurry_homotopyEdge_pathOfMap _)).trans
            (SymmetricCategory.symmetry_assoc _ _ _)
  · have e₃ : yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ collapseSquare) =
          yonedaEquiv (stdSimplex.δ 1) := by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl
    have := whiskerLeft_comp_uncurry_collapseSquare _ _ 1 _ e₃ (Edge.CompStruct.ofTruncated τ).d₁
    rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows]
    calc Δ[1] ◁ SSet.ι₁ ≫ T
        = (β_ Δ[1] K).hom ≫ K ◁ (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
            uncurry (collapseSquare ≫ σ) := by
          ext n a
          rfl
      _ = mapSpace.arrows g' := by
          rw [this]
          exact (congrArg (_ ≫ ·) (uncurry_homotopyEdge_pathOfMap _)).trans
            (SymmetricCategory.symmetry_assoc _ _ _)

/-- Every morphism between constant maps is the class of a map into the mapping space. -/
theorem exists_classOfMap_eq [Quasicategory X]
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj X))
        (funVertex (SSet.const x : K ⟶ X)) ⟶
      Truncated.HomotopyCategory.mk (funVertex (SSet.const y : K ⟶ X))) :
    ∃ g : K ⟶ X.mapSpace x y, classOfMap g = m := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  let H := homotopyOfFunEdge e
  refine ⟨mapSpace.ofArrows ((β_ Δ[1] K).hom ≫ H.h) ?_ ?_, ?_⟩
  · refine Eq.trans ?_ H.h₀
    ext n a
    rfl
  · refine Eq.trans ?_ H.h₁
    ext n a
    rfl
  · refine congrArg (fun t => Truncated.HomotopyCategory.homMk t) ?_
    refine congrArg Edge.toTruncated (Edge.ext ?_)
    change yonedaEquiv (curry ((β_ K Δ[1]).hom ≫ mapSpace.arrows _)) = e.edge
    rw [mapSpace.arrows_ofArrows, SymmetricCategory.symmetry_assoc]
    simp [H, homotopyOfFunEdge]

/-- Homotopy classes of maps into a mapping space of a quasicategory are the morphisms between
constant maps in the homotopy category of the function complex. -/
noncomputable def mapSpaceClassEquiv (K : SSet.{u}) [Quasicategory X] (x y : X _⦋0⦌) :
    HomotopyClass K (X.mapSpace x y) ≃
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj X))
        (funVertex (SSet.const x : K ⟶ X)) ⟶
      Truncated.HomotopyCategory.mk (funVertex (SSet.const y : K ⟶ X))) :=
  Equiv.ofBijective (Quot.lift classOfMap fun _ _ ⟨H⟩ => classOfMap_eq_of_homotopy H)
    ⟨fun c c' h => by
      obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
      obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
      obtain ⟨H⟩ := exists_homotopy_of_classOfMap_eq h
      exact HomotopyClass.mk_eq_of_homotopy H,
    fun m => by
      obtain ⟨g, hg⟩ := exists_classOfMap_eq m
      exact ⟨HomotopyClass.mk g, hg⟩⟩

/-- The bijection sends the class of a map to its morphism. -/
theorem mapSpaceClassEquiv_mk [Quasicategory X] (g : K ⟶ X.mapSpace x y) :
    mapSpaceClassEquiv K x y (HomotopyClass.mk g) = classOfMap g :=
  rfl

end CobordismGeneral.Localisation
