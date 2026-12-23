import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedSections
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.SSet.ArrowTriangle
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Contraction
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.SectionMaps

/-!
# Maps of quasi-coherent sheaves detected at some dg points

Maps between two quasi-coherent sheaves on a prestack are sections of the left fibration of the
arrows between their modules at the dg points.  Let some dg points detect sections.  If the arrows
at these points are contractible, there is at most one map; if they are discrete, maps are
determined by their values at a dg point with edges to all others.

## Main results

* `DerivedGeometry.nonempty_fibre_sheafArrows_iso`: the arrows at a dg point are maps of modules;
* `DerivedGeometry.subsingleton_hom_of_detectsSections`: contractible arrows;
* `DerivedGeometry.hom_ext_of_detectsSections`: discrete arrows.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat hiding const_app_vertex
open SatakeTheory SatakeTheory.Tori

noncomputable section

namespace DerivedGeometry

section Values

variable {K B E T N : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}
  {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} {y : K _⦋0⦌}

open sectionsAt

/-- Maps of sections with the same value at a vertex are joined there. -/
theorem isVerticallyJoined_of_value [Quasicategory N] {j : N ⟶ E} {z : B _⦋0⦌}
    (hj : j ≫ q = SSet.const z) {ev : (sectionsAt q G t : SSet.{u}) ⟶ N}
    (hev : ev ≫ j = lift (SSet.const y) (𝟙 _) ≫ family q G t) {e e' : Edge a b}
    {m m' : K ⟶ sectionArrows q (value q G t a) (value q G t b)} (hm : IsSectionOf m e)
    (hm' : IsSectionOf m' e')
    (h : Truncated.HomotopyCategory.homMk (e.map ev).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map ev).toTruncated) :
    IsVerticallyJoined (sectionArrows.proj q (value q G t a) (value q G t b)) (m.app _ y)
      (m'.app _ y) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map ev) (Edge.id _) (e'.map ev)).2 (by
    rw [h]
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  have hval {L : SSet.{u}} (c : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
      (SSet.const y : L ⟶ K) ≫ value q G t c = SSet.const (ev.app _ c) ≫ j := by
    rw [const_comp, const_comp, ← NatTrans.comp_app_apply, hev]
    exact congrArg (fun x => SSet.const ((family q G t).app _ x))
      (Prod.ext (const_app_vertex y c).symm (const_app_vertex c y))
  have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[2]) ≫
      yonedaEquiv.symm s.simplex = SSet.const (ev.app _ a) := by
    have h' : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ (Δ[2] : SSet.{u})) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ 2 :=
      (const_comp _ _).symm ▸ congrArg SSet.const (SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i; rfl)
    rw [h', Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂, const_comp,
      yonedaEquiv_symm_app_vertex_zero, (e.map ev).src_eq]
  have h₁ : (yonedaEquiv.symm (Edge.id (ev.app _ b)).edge : Δ[1] ⟶ N) = SSet.const (ev.app _ b) :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (InfinityCat.const_app_edge _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)
  have hq : (SSet.const y : Δ[1] ⟶ K) ≫ value q G t a ≫ q = SSet.const z := by
    rw [← Category.assoc, hval, Category.assoc, hj, comp_const]
  obtain ⟨H, hH, hHa⟩ := sectionArrows.exists_lift (q := q) (a := value q G t a)
    (b := value q G t b) (SSet.const y : Δ[1] ⟶ K)
    (ArrowVertex.squareToTriangle ≫ yonedaEquiv.symm s.simplex ≫ j)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ArrowVertex.lift_const_zero_id_squareToTriangle).trans (by
        rw [reassoc_of% h₀, hval])))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ArrowVertex.lift_const_one_id_squareToTriangle).trans (by
        rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, hval, h₁])))
    (by
      rw [Category.assoc, Category.assoc, hj, hq]
      simp only [comp_const])
  have hend (i : Fin 2) (k : Fin 3) {n : K ⟶ sectionArrows q (value q G t a) (value q G t b)}
      {d : Edge a b} (hn : IsSectionOf n d) (hd : N.δ k s.simplex = (d.map ev).edge)
      (hk : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        ArrowVertex.squareToTriangle.{u} = stdSimplex.δ k) :
      H.app _ (stdSimplex.obj₀Equiv.symm i) = n.app _ y := by
    have key : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ H = SSet.const y ≫ n := by
      refine sectionArrows.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hH, hn.1, Category.comp_id, comp_const]
      · have hw {L : SSet.{u}} (x : L _⦋0⦌) : Δ[1] ◁ (SSet.const x : Δ[0] ⟶ L) =
            fst _ _ ≫ lift (𝟙 Δ[1]) (SSet.const x) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
        have hs : (yonedaEquiv.symm (d.map ev).edge : Δ[1] ⟶ N) = yonedaEquiv.symm d.edge ≫ ev :=
          (yonedaEquiv_symm_comp _ _).symm
        rw [sectionArrows.arrow_comp, sectionArrows.arrow_comp, hHa, hn.2, hw, hw, Category.assoc,
          Category.assoc, reassoc_of% hk, ← Category.assoc (stdSimplex.δ k),
          stdSimplex.δ_comp_yonedaEquiv_symm, hd, hs, Category.assoc, hev]
        refine congrArg (fst _ _ ≫ ·) ?_
        simp only [← Category.assoc]
        refine congrArg (· ≫ sectionFamily q G) (congrArg (· ≫ K ◁ (sectionsAt q G t).ι) ?_)
        apply CartesianMonoidalCategory.hom_ext <;> simp [comp_const]
    rw [const_comp, const_comp] at key
    simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv key
  refine ⟨(edgeOfHom H).ofEq (hend 0 2 hm s.d₂ ArrowVertex.lift_id_const_zero_squareToTriangle)
    (hend 1 1 hm' s.d₁ ArrowVertex.lift_id_const_one_squareToTriangle), ?_⟩
  refine (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv hH).trans
    ((InfinityCat.const_app_edge y (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).trans
      (congrArg (K.σ 0) ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm.1 (op ⦋0⦌)) y).symm

end Values

open Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {P : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)} {F M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The arrows between two sheaves at a dg point are the maps of their modules there. -/
theorem nonempty_fibre_sheafArrows_iso {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    Nonempty ((fibre (sheafArrows F M).hom y : SSet.{u + 1}) ≅ SSet.mapSpace (moduleCategory R)
      ((sectionPointValue rfl hy).app _ F) ((sectionPointValue rfl hy).app _ M)) := by
  obtain ⟨κ, hκ, -⟩ := exists_mapSpace_iso rfl (M := F) (N := M) hy
  exact ⟨(isPullback_fibre_const (sheafArrows F M).hom y).isoPullback ≪≫ (asIso κ).symm⟩

/-- **Maps of sheaves between which the arrows are contractible at dg points that detect
sections**: there is at most one. -/
theorem subsingleton_hom_of_detectsSections (hP : DetectsSections P)
    (h : ∀ y ∈ P, SSet.trivialFibrations
      (toUnit (fibre (sheafArrows F M).hom y : SSet.{u + 1}))) :
    Subsingleton (hoObj F ⟶ hoObj M) := by
  have := quasicategory_qcoh Y
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
    (NFin.pt 1) : SSet.{u + 1}) := this
  refine ⟨fun f g => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨m, hm⟩ := sectionsAt.exists_section e
  obtain ⟨m', hm'⟩ := sectionsAt.exists_section e'
  obtain ⟨H, hH, h₀, h₁⟩ := (hP _ (leftFibrations_sheafArrows F M) h).exists_homotopy hm.1 hm'.1
  exact sectionsAt.homMk_eq_of_homotopy hm hm' H (hH.trans (Category.comp_id _)) h₀ h₁

/-- Maps of sheaves with the same value at a dg point are joined there. -/
theorem isVerticallyJoined_of_underlyingEvaluation {y₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {e e' : Edge F M} {m m' : (dgPoints Y : SSet.{u + 1}) ⟶ (sheafArrows F M).left}
    (hm : sectionsAt.IsSectionOf m e) (hm' : sectionsAt.IsSectionOf m' e')
    (h : Truncated.HomotopyCategory.homMk (e.map (underlyingEvaluation Y y₀)).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map (underlyingEvaluation Y y₀)).toTruncated) :
    IsVerticallyJoined (sheafArrows F M).hom (m.app _ y₀) (m'.app _ y₀) := by
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y₀)) : SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y₀)
    rw [← hR]
    exact quasicategory_moduleCategory R
  have hj : ((underlying (modProj ((dgPoints.algebra Y).app _ y₀))).ι ≫ (Mod _).ι) ≫
      moduleFamilyProj k = SSet.const ((dgPoints.algebra Y).app _ y₀, NFin.pt 1) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, moduleFamilyProj, lift_fst, Category.assoc]
      exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
    · rw [Category.assoc, moduleFamilyProj, lift_snd, Category.assoc]
      exact fibre_ι_comp _ _
  refine isVerticallyJoined_of_value (z := ((dgPoints.algebra Y).app _ y₀, NFin.pt 1)) hj ?_ hm hm'
    h
  refine ((Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg ((QCoh Y).ι ≫ ·) (Subcomplex.lift_ι _ _)))).trans ?_
  ext d x
  rfl

/-- **Maps of sheaves between which the arrows are discrete at dg points that detect sections**:
they are determined by their values at a dg point with edges to all others. -/
theorem hom_ext_of_detectsSections (hP : DetectsSections P)
    (h : ∀ y ∈ P, ∀ (n : ℕ)
      (u : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ (fibre (sheafArrows F M).hom y : SSet.{u + 1})),
      ∃ t : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ t = u)
    {y₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy₀ : ∀ y, Nonempty (Edge y₀ y))
    {f g : hoObj F ⟶ hoObj M}
    (hfg : (hoFunctor.map (underlyingEvaluation Y y₀)).toFunctor.map f =
      (hoFunctor.map (underlyingEvaluation Y y₀)).toFunctor.map g) : f = g := by
  have := quasicategory_qcoh Y
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
    (NFin.pt 1) : SSet.{u + 1}) := this
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨m, hm⟩ := sectionsAt.exists_section e
  obtain ⟨m', hm'⟩ := sectionsAt.exists_section e'
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_detectsSections (leftFibrations_sheafArrows F M) hP h
    hm.1 hm'.1 hy₀ (isVerticallyJoined_of_underlyingEvaluation hm' hm
      ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans
        (hfg.symm.trans (Truncated.mapHomotopyCategory_homMk _ _))))
  exact sectionsAt.homMk_eq_of_homotopy hm hm' H hH h₀ h₁

end DerivedGeometry
