import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Fibration
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairTriangles

/-!
# Arrows with a given target differ by isomorphisms

Let `p : L ⟶ T` be a map of Segal spaces whose square at the target end of the arrows is a
homotopy pullback, with `T` complete.  The arrows of `L` into a point, up to paths of their
sources, are those of `T`, and an isomorphism of `T` does not move such a class.  So two arrows
with one target whose images differ by an isomorphism differ by an isomorphism.

## Main results

* `FusionFieldTheory.Colour.bijective_mapπ₀_targetFibre`: the arrows into a point.
* `FusionFieldTheory.Colour.exists_iso_comp_eq`: **they differ by isomorphisms.**
* `FusionFieldTheory.Colour.exists_iso_comp_eq_pinned`: the same for cells of pinned spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Colour

variable {L T : SimplicialObject SSet.{0}} {p : L ⟶ T}

/-- The arrows with a path from their target to a point. -/
abbrev targetFibre (X : SimplicialObject SSet.{0}) (y : (X _⦋0⦌) _⦋0⦌) : SSet.{0} :=
  hoPullback (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (SSet.const y : Δ[0] ⟶ X _⦋0⦌)

/-- Forgetting the source. -/
abbrev forgetSource (X : SimplicialObject SSet.{0}) (x y : (X _⦋0⦌) _⦋0⦌) :
    mapSpace X x y ⟶ targetFibre X y :=
  hoPullback.map (𝟙 _) (𝟙 _) (snd _ _) (by rw [lift_snd, Category.id_comp])
    (by rw [lift_snd, Category.id_comp])

/-- The images of the arrows with a path from their target to a point. -/
abbrev targetFibreMap (p : L ⟶ T) (y : (L _⦋0⦌) _⦋0⦌) :
    targetFibre L y ⟶ targetFibre T ((p.app (op ⦋0⦌)).app (op ⦋0⦌) y) :=
  hoPullback.map (p.app (op ⦋1⦌)) (𝟙 _) (p.app (op ⦋0⦌))
    (p.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (by simp [SSet.const_comp])

/-- Forgetting the source commutes with the maps. -/
theorem forgetSource_map (x y : (L _⦋0⦌) _⦋0⦌) :
    mapSpace.map p x y ≫ forgetSource T _ _ = forgetSource L x y ≫ targetFibreMap p y := by
  refine (hoPullback.map_comp ..).trans (Eq.trans ?_ (hoPullback.map_comp ..).symm)
  exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)

/-- **The arrows into a point.** -/
theorem bijective_mapπ₀_targetFibre (hL : IsSegalSpace L) (hT : IsSegalSpace T)
    (h : IsHomotopyPullback (L.δ (n := 0) 0) (p.app (op ⦋1⦌)) (p.app (op ⦋0⦌))
      (T.δ (n := 0) 0)) (y : (L _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (targetFibreMap p y)) := by
  have := hL.1 0; have := hL.1 1; have := hT.1 0; have := hT.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hd : ∀ X : SimplicialObject SSet.{0},
      X.δ (n := 0) 0 = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := fun X =>
    congrArg (fun θ => X.map (Quiver.Hom.op θ)) (by decide)
  have h' := (isHomotopyPullback_flip_iff _ _ _ _).1 h
  rw [hd L, hd T] at h'
  let a := L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  let b := T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  let q := p.app (op ⦋0⦌)
  have hb : (SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ q =
      SSet.const ((p.app (op ⦋0⦌)).app (op ⦋0⦌) y) := SSet.const_comp _ _
  have : SSet.KanComplex (L _⦋0⦌) := hL.1 0
  have := kanComplex_hoPullback a (𝟙 (L _⦋0⦌))
  have := kanComplex_hoPullback b q
  have := kanComplex_hoPullback a ((SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ 𝟙 _)
  have := kanComplex_hoPullback b ((SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ q)
  have sL := isHomotopyPullback_hoPullback_map_snd a (𝟙 (L _⦋0⦌))
    (SSet.const y : Δ[0] ⟶ L _⦋0⦌)
  have sT := isHomotopyPullback_hoPullback_map_snd b q (SSet.const y : Δ[0] ⟶ L _⦋0⦌)
  let m : hoPullback a (𝟙 (L _⦋0⦌)) ⟶ hoPullback b q :=
    hoPullback.map (p.app (op ⦋1⦌)) (𝟙 _) q (p.naturality _) (by simp)
  have hm : IsWeakEquivalence m := by
    refine (isWeakEquivalence_hoPullback_lift_id a).of_comp_left ?_
    have e : hoPullback.lift (show 𝟙 _ ≫ a = a ≫ 𝟙 _ by simp) ≫ m = hoPullback.lift h'.w :=
      hoPullback.hom_ext
        (by rw [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc, Category.id_comp,
          hoPullback.lift_fst])
        (by rw [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc, Category.comp_id,
          hoPullback.lift_snd])
        (by rw [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc,
          hoPullback.lift_path]
            simp [a, q, pathSpace.const_map])
    rw [e]
    exact h'.isWeakEquivalence_lift
  let n : hoPullback a ((SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ 𝟙 _) ⟶
      hoPullback b ((SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ q) :=
    hoPullback.map (p.app (op ⦋1⦌)) (𝟙 _) q (p.naturality _) (by simp)
  have hn : IsWeakEquivalence n := by
    refine IsWeakEquivalence.of_comp_right sT.isWeakEquivalence_lift ?_
    have hk := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (f := hoPullback.snd a (𝟙 _)) (g := (SSet.const y : Δ[0] ⟶ L _⦋0⦌))
      (f' := hoPullback.snd b q) (g' := (SSet.const y : Δ[0] ⟶ L _⦋0⦌)) hm
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) (by simp [m]) (by simp)
    convert sL.isWeakEquivalence_lift.comp hk using 1
    exact hoPullback.hom_ext (by simp [n, m, hoPullback.map_comp]) (by simp [n])
      (by simp [n, m])
  have key : ∀ (g : Δ[0] ⟶ L _⦋0⦌) (g' : Δ[0] ⟶ T _⦋0⦌)
      (_ : g = (SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ 𝟙 _)
      (_ : g' = (SSet.const y : Δ[0] ⟶ L _⦋0⦌) ≫ q) (w),
      IsWeakEquivalence (hoPullback.map (f := a) (g := g) (f' := b) (g' := g')
        (p.app (op ⦋1⦌)) (𝟙 _) q (p.naturality _) w) := by
    rintro _ _ rfl rfl w
    exact hn
  exact (key _ _ (Category.comp_id _).symm hb.symm _).bijective_mapπ₀

/-- A composite with an isomorphism of a complete Segal space keeps the class of the target. -/
theorem mapπ₀_forgetSource_eq_of_iso {X : SimplicialObject SSet.{0}} {hX : IsSegalSpace X}
    (hc : IsCompleteSegalSpace X) {x x' y : HoPoint hX} (j : x ⟶ x') [IsIso j] (w : x' ⟶ y)
    (w' : x ⟶ y) (hw : j ≫ w = w') :
    SSet.mapπ₀ (forgetSource X x'.point y.point) w =
      SSet.mapπ₀ (forgetSource X x.point y.point) w' := by
  have := hX.1 0; have := hX.1 1; have := hX.1 2
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  obtain ⟨u, hs, ht, hu⟩ := isPath_of_isIso hc j
  obtain ⟨P, hP₀, hP₁, hP⟩ := exists_pathArrow_eq u
  have hP₀' := hP₀.trans (congrArg SSet.const hs)
  have hP₁' := hP₁.trans (congrArg SSet.const ht)
  have hQ : ∀ i, intervalVertex i ≫ (SSet.const y.point : Δ[1] ⟶ X _⦋0⦌) = SSet.const y.point :=
    fun i => SSet.comp_const _ _
  have hid : HoPoint.arrow (𝟙 y) =
      (pathArrow (SSet.const y.point : Δ[1] ⟶ X _⦋0⦌)).map (constMap X) := by
    rw [pathArrow_const]
    exact (HoPoint.arrow_id y).trans (Eq.trans
      (congrArg HoArrow.id (constMap_app_zero_apply X y.point).symm)
        (HoArrow.map_id_arrow (constMap X) y.point).symm)
  let g : x' ⟶ y := mapSpace.pathEquiv X P (SSet.const y.point) hP₀' hP₁' (hQ 0) (hQ 1) w'
  have hg : j ≫ g = w' := (HoPoint.comp_pathEquiv_eq P _ hP₀' hP₁' (hQ 0) (hQ 1) w'
    (hu.symm.trans (congrArg (HoArrow.map _) hP.symm)) hid rfl).trans (Category.comp_id _)
  have e : g = w := (cancel_epi j).1 (hg.trans hw.symm)
  have := congrArg (SSet.mapπ₀ (hoPullback.map (f' := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
      (g' := (SSet.const y.point : Δ[0] ⟶ X _⦋0⦌)) (𝟙 _)
      (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (snd (X _⦋0⦌) (X _⦋0⦌))
      (by rw [lift_snd, Category.id_comp]) (by simp [SSet.comp_const])))
    ((hoPullback.pathEquiv_eq_iff _ _ _ _ _ _).1 (show mapSpace.pathEquiv X P (SSet.const y.point)
      hP₀' hP₁' (hQ 0) (hQ 1) w' = w from e))
  replace := ((SSet.mapπ₀_comp_apply ..).trans this).trans (SSet.mapπ₀_comp_apply ..).symm
  refine Eq.trans ?_ (this.symm.trans ?_)
  · exact congrArg (fun φ => SSet.mapπ₀ φ w) ((hoPullback.map_congr _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)).trans (hoPullback.map_comp ..).symm)
  · exact congrArg (fun φ => SSet.mapπ₀ φ w') ((hoPullback.map_comp ..).trans
      (hoPullback.map_congr _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)))

/-- Forgetting the source of an arrow with paths. -/
theorem pathPoint_forgetSource {X : SimplicialObject SSet.{0}} {x y : (X _⦋0⦌) _⦋0⦌}
    (a : (X _⦋1⦌) _⦋0⦌) (r q : Δ[1] ⟶ X _⦋0⦌) (h₀ h₁ h₀' h₁') :
    mapSpace.pathPoint X (x := x) (y := y) a r q h₀ h₁ h₀' h₁' ≫ forgetSource X x y =
      hoPullback.mk (SSet.const a) (𝟙 Δ[0]) (pathSpace.ofHom q)
        (by rw [pathSpace.ofHom_ev, SSet.const_comp, h₀'])
        (by rw [pathSpace.ofHom_ev, Category.id_comp, h₁']) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hoPullback.map_fst ..))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hoPullback.mk_fst ..))).trans
      ((Category.comp_id _).trans (hoPullback.mk_fst ..).symm)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hoPullback.map_path ..))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hoPullback.mk_path ..))).trans
      ((pathSpace.ofHom_map _ _).trans ((congrArg pathSpace.ofHom (lift_snd r q)).trans
        (hoPullback.mk_path ..).symm))

/-- **Arrows with one target and isomorphic images differ by isomorphisms.** -/
theorem exists_iso_comp_eq {hL : IsSegalSpace L} (hT : IsCompleteSegalSpace T)
    (h : IsHomotopyPullback (L.δ (n := 0) 0) (p.app (op ⦋1⦌)) (p.app (op ⦋0⦌))
      (T.δ (n := 0) 0)) {x₁ x₂ y : HoPoint hL} (v₁ : x₁ ⟶ y) (v₂ : x₂ ⟶ y)
    {j : (HoPoint.map (hZ' := hT.1) p).obj x₁ ⟶ (HoPoint.map p).obj x₂} (hji : IsIso j)
    (hj : j ≫ (HoPoint.map p).map v₂ = (HoPoint.map p).map v₁) :
    ∃ c : x₁ ≅ x₂, c.hom ≫ v₂ = v₁ := by
  have := hL.1 0; have := hL.1 1; have := hT.1.1 0; have := hT.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (targetFibre L y.point) := kanComplex_hoPullback _ _
  -- the classes of the two arrows at their target agree
  have e : SSet.mapπ₀ (forgetSource L x₁.point y.point) v₁ =
      SSet.mapπ₀ (forgetSource L x₂.point y.point) v₂ := by
    refine (bijective_mapπ₀_targetFibre hL hT.1 h y.point).1 ?_
    refine (SSet.mapπ₀_comp_apply ..).symm.trans ((congrArg (fun φ => SSet.mapπ₀ φ v₁)
      (forgetSource_map (p := p) x₁.point y.point).symm).trans ?_)
    refine Eq.trans ?_ (((congrArg (fun φ => SSet.mapπ₀ φ v₂)
      (forgetSource_map (p := p) x₂.point y.point)).trans (SSet.mapπ₀_comp_apply ..)))
    exact (SSet.mapπ₀_comp_apply ..).trans ((mapπ₀_forgetSource_eq_of_iso hT j _ _ hj).symm.trans
      (SSet.mapπ₀_comp_apply ..).symm)
  obtain ⟨k₁, rfl⟩ := SSet.π₀.mk_surjective v₁
  obtain ⟨k₂, rfl⟩ := SSet.π₀.mk_surjective v₂
  obtain ⟨a₁, r₁, q₁, hr₁, hr₁', hq₁, hq₁', hk₁⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm k₁)
  obtain rfl : k₁ = SSet.yonedaEquiv (mapSpace.pathPoint L a₁ r₁ q₁ hr₁ hr₁' hq₁ hq₁') :=
    SSet.yonedaEquiv.symm_apply_eq.1 hk₁
  obtain ⟨a₂, r₂, q₂, hr₂, hr₂', hq₂, hq₂', hk₂⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm k₂)
  obtain rfl : k₂ = SSet.yonedaEquiv (mapSpace.pathPoint L a₂ r₂ q₂ hr₂ hr₂' hq₂ hq₂') :=
    SSet.yonedaEquiv.symm_apply_eq.1 hk₂
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    pathPoint_forgetSource, pathPoint_forgetSource] at e
  -- a path between them gives the two squares
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq _ e
  let E : Δ[1] ⟶ targetFibre L y.point := SSet.yonedaEquiv.symm ed.edge
  obtain ⟨A, hA⟩ : ∃ A : Δ[1] ⟶ L _⦋1⦌, A = E ≫ hoPullback.fst _ _ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, MonoidalClosed.curry H = E ≫ hoPullback.path _ _ :=
    ⟨_, MonoidalClosed.curry_uncurry _⟩
  have hE₀ := (intervalVertex_zero_comp_edge ed).trans (eq_const_yonedaEquiv _).symm
  have hE₁ := (intervalVertex_one_comp_edge ed).trans (eq_const_yonedaEquiv _).symm
  have hA₀ : intervalVertex 0 ≫ A = SSet.const a₁ := by
    rw [hA, reassoc_of% hE₀, hoPullback.mk_fst]
  have hA₁ : intervalVertex 1 ≫ A = SSet.const a₂ := by
    rw [hA, reassoc_of% hE₁, hoPullback.mk_fst]
  let c₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let c₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have H₀ : lift (SSet.const c₀) (𝟙 _) ≫ H =
      A ≫ L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [← curry_comp_ev, hH, Category.assoc, ← hoPullback.condition₀, hA, Category.assoc]
  have H₁ : lift (SSet.const c₁) (𝟙 _) ≫ H = SSet.const y.point := by
    rw [← curry_comp_ev, hH, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.comp_const]
  have Hq₁ : lift (𝟙 _) (SSet.const c₀) ≫ H = q₁ := CosliceTwo.ofHom_injective (by
    rw [← intervalVertex_comp_curry_ofHom, hH, reassoc_of% hE₀, hoPullback.mk_path])
  have Hq₂ : lift (𝟙 _) (SSet.const c₁) ≫ H = q₂ := CosliceTwo.ofHom_injective (by
    rw [← intervalVertex_comp_curry_ofHom, hH, reassoc_of% hE₁, hoPullback.mk_path])
  let γ := A ≫ L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  have hγ₀ : intervalVertex 0 ≫ γ = SSet.const (edgeSource L a₁) := by
    rw [reassoc_of% hA₀, SSet.const_comp]
  have hγ₁ : intervalVertex 1 ≫ γ = SSet.const (edgeSource L a₂) := by
    rw [reassoc_of% hA₁, SSet.const_comp]
  let z : HoPoint hL := ⟨edgeSource L a₂⟩
  obtain ⟨i₁, hi₁⟩ := CosliceTwo.comp_pathPoint_source hL (x := x₁) (x' := z) (y := y) a₁ r₁ γ q₁
    hr₁ hr₁' hγ₀ hγ₁ hq₁ hq₁'
  obtain ⟨i₂, hi₂⟩ := CosliceTwo.comp_pathPoint_source hL (x := x₂) (x' := z) (y := y) a₂ r₂
    (SSet.const z.point) q₂ hr₂ hr₂' (SSet.comp_const _ _) (SSet.comp_const _ _) hq₂ hq₂'
  refine ⟨i₁ ≪≫ i₂.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hi₂, Iso.inv_hom_id_assoc, ← hi₁]
  refine congrArg (i₁.hom ≫ ·) (Eq.symm ?_)
  refine CosliceTwo.π₀_mk_pathPoint_eq_of_squares A hA₀ hA₁ (intervalMax ≫ γ) H _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
  · rw [reassoc_of% lift_const_zero_id_intervalMax]
  · exact H₀
  · rw [reassoc_of% lift_const_one_id_intervalMax, ← SSet.comp_const
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) c₁, Category.assoc, hγ₁,
      SSet.comp_const]
  · exact H₁
  · rw [reassoc_of% lift_id_const_zero_intervalMax]
  · exact Hq₁
  · rw [reassoc_of% lift_id_const_one_intervalMax, ← SSet.comp_const
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) c₁, Category.assoc, hγ₁,
      SSet.comp_const]
  · exact Hq₂

section Pinned

variable {Y Y₁ : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y₁)
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (h₁ : IsHomotopyPullback ((Y _⦋1⦌).δ (n := 0) 0) ((φ.app (op ⦋1⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁ _⦋1⦌).δ (n := 0) 0))
  (h₀ : IsHomotopyPullback ((Y _⦋0⦌).δ (n := 0) 0) ((φ.app (op ⦋0⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁ _⦋0⦌).δ (n := 0) 0))
  (hk₁ : ∀ a, IsCompleteSegalSpace (Y₁.obj a))

include h₁ h₀ hk₁ in
/-- **Cells with one target and isomorphic images differ by isomorphisms.** -/
theorem exists_iso_comp_eq_pinned {x y : MarkedBicat (isMarked_pinned hr hc)} {s t f : x ⟶ y}
    (σ : s ⟶ f) (τ : t ⟶ f)
    (j : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map s ≅
      (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map t)
    (hj : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map₂ σ =
      j.hom ≫ (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map₂ τ) :
    ∃ c : s ≅ t, c.hom ≫ τ = σ := by
  let h := isMarked_pinned hr hc
  let h' := isMarked_pinned hr₁ hc₁
  have : IsIso (C := HoPoint (h'.isPinned.segal 1))
      (X := MarkedArr.point ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map s))
      (Y := MarkedArr.point ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map t)) j.hom :=
    ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩
  obtain ⟨c, hc'⟩ := exists_iso_comp_eq (hL := h.isPinned.segal 1)
    (isCompleteSegalSpace_pinned_row hk₁ (op ⦋1⦌))
    (CosliceTwo.isHomotopyPullback_pinnedMap_δ_zero φ hr hr₁ h₁ h₀) σ τ this hj.symm
  exact ⟨isoOfCell c, hc'⟩

end Pinned

end FusionFieldTheory.Colour
