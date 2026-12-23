import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Kernel
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathArrow
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells

/-!
# Lifting isomorphisms to homotopy fibres

Let a Segal space be the levelwise homotopy fibre of a map of Segal spaces over a point, the
target being complete.  An invertible arrow from the image of a point to the base point moves the
point into the fibre along an invertible arrow over it: the invertible arrow comes from a path,
and the point with that path is a point of the homotopy fibre.

## Main results

* `CobordismGeneral.Values.exists_lift_of_isIso`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (isPath_of_isIso)

noncomputable section

namespace CobordismGeneral.Values

variable {M E A : SimplicialObject SSet.{u}} {j : M ⟶ E} {p : E ⟶ A} {u : terminalSpace ⟶ A}

/-- A path between the image of a point and the base point is a point of the homotopy fibre over
the point. -/
theorem exists_hoPullbackFunctor_point {x : (E _⦋0⦌) _⦋0⦌} {z : (A _⦋0⦌) _⦋0⦌}
    (π : (pathSpace (A _⦋0⦌)) _⦋0⦌)
    (hπ₀ : (pathSpace.ev (A _⦋0⦌) 0).app (op ⦋0⦌) π = (p.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (hπ₁ : (pathSpace.ev (A _⦋0⦌) 1).app (op ⦋0⦌) π = z) (hu : u.app (op ⦋0⦌) = SSet.const z) :
    ∃ w : ((hoPullbackFunctor p u) _⦋0⦌) _⦋0⦌,
      ((hoPullbackFunctor.fst p u).app (op ⦋0⦌)).app (op ⦋0⦌) w = x ∧
        ((pathProj p u).app (op ⦋0⦌)).app (op ⦋0⦌) w = π :=
  ⟨SSet.yonedaEquiv (hoPullback.mk (f := p.app (op ⦋0⦌)) (g := u.app (op ⦋0⦌))
      (SSet.const x) (𝟙 Δ[0]) (SSet.const π)
      (by rw [SSet.const_comp, SSet.const_comp, hπ₀])
      (by rw [Category.id_comp, SSet.const_comp, hπ₁, hu])),
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _)),
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_path _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))⟩

/-- The second end of the paths of an arrow of the homotopy fibre over a point is the identity of
that point. -/
theorem map_pathProj_ev_one {hW : IsSegalSpace (hoPullbackFunctor p u)} {v v' : HoPoint hW}
    (i : v ⟶ v') {z : (A _⦋0⦌) _⦋0⦌} (hz : ∀ t, (u.app (op ⦋0⦌)).app (op ⦋0⦌) t = z) :
    ((HoPoint.arrow i).map (pathProj p u)).map (pathEv A 1) = HoArrow.id z := by
  have hev₁ : pathProj p u ≫ pathEv A 1 = hoPullbackFunctor.snd p u ≫ u :=
    NatTrans.ext (funext fun n => (hoPullback.condition₁ _ _).symm)
  rw [HoArrow.map_map, hev₁, ← HoArrow.map_map,
    subsingleton_terminalSpace_arrow.elim ((HoPoint.arrow i).map (hoPullbackFunctor.snd p u))
      (HoArrow.id (((hoPullbackFunctor.snd p u).app (op ⦋0⦌)).app (op ⦋0⦌) v.point)),
    HoArrow.map_id_arrow]
  exact congrArg HoArrow.id (hz _)

/-- **Lifting of isomorphisms.**  An invertible arrow from the image of a point to the base point
is the image of an invertible arrow to a point of the fibre. -/
theorem exists_lift_of_isIso (h : IsFibreOver j p u) (hA : IsCompleteSegalSpace A)
    (G : HoPoint h.segal_total) {q : HoPoint h.segal_base}
    (hq : ∀ t, (u.app (op ⦋0⦌)).app (op ⦋0⦌) t = q.point)
    (f : (HoPoint.map (hZ' := h.segal_base) p).obj G ⟶ q) [IsIso f] :
    ∃ (y : (M _⦋0⦌) _⦋0⦌) (φ : G ⟶ ⟨(j.app (op ⦋0⦌)).app (op ⦋0⦌) y⟩),
      IsIso φ ∧ (HoPoint.arrow φ).map p = HoPoint.arrow f := by
  have hE := h.segal_total.kanComplex_obj
  have hK := h.segal_base.kanComplex_obj
  have hM := h.segal_fibre.kanComplex_obj
  have : SSet.KanComplex (A _⦋0⦌) := hK _
  have hpt : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  -- the path of the arrow, as a point of the homotopy fibre
  obtain ⟨⟨a, b, e⟩, ha, hb, hg⟩ := isPath_of_isIso hA f
  change a = _ at ha
  change b = _ at hb
  subst ha hb
  obtain ⟨w₀, hw₀, hw₁, hw₂⟩ := exists_arrow_pathSpace (K := A _⦋0⦌) e
  have hu : u.app (op ⦋0⦌) = SSet.const q.point := by
    refine (eq_const_yonedaEquiv _).trans (congrArg SSet.const ?_)
    exact hq _
  let π : (pathSpace (A _⦋0⦌)) _⦋0⦌ := w₀.tgt
  have hπ₀ : (pathSpace.ev (A _⦋0⦌) 0).app (op ⦋0⦌) π =
      (p.app (op ⦋0⦌)).app (op ⦋0⦌) G.point := congrArg HoArrow.tgt hw₁
  have hπ₁ : (pathSpace.ev (A _⦋0⦌) 1).app (op ⦋0⦌) π = q.point := congrArg HoArrow.tgt hw₂
  obtain ⟨w, hwf, hwp⟩ := exists_hoPullbackFunctor_point (p := p) (u := u)
    (x := G.point) (z := q.point) π hπ₀ hπ₁ hu
  -- a point of the fibre in its path component
  have : ∀ n, SSet.KanComplex (terminalSpace.{u}.obj n) := fun _ => hpt
  let L := hoPullbackFunctor.lift h.w
  have hL : IsWeakEquivalence (L.app (op ⦋0⦌)) :=
    (h.isHomotopyPullback _).isWeakEquivalence_lift
  obtain ⟨c, hc⟩ := hL.bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨y, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have hW : IsSegalSpace (hoPullbackFunctor p u) :=
    isSegalSpace_hoPullbackFunctor p u h.segal_total h.segal_base (isSegalSpace_const _)
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hW) (p := ⟨w⟩)
    (q := ⟨(L.app (op ⦋0⦌)).app (op ⦋0⦌) y⟩) hc.symm
  have hLf : ((hoPullbackFunctor.fst p u).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((L.app (op ⦋0⦌)).app (op ⦋0⦌) y) = (j.app (op ⦋0⦌)).app (op ⦋0⦌) y :=
    congrArg (fun k => k.app (op ⦋0⦌) y) (hoPullback.lift_fst (h.isHomotopyPullback (op ⦋0⦌)).w)
  have hLp : ((pathProj p u).app (op ⦋0⦌)).app (op ⦋0⦌) ((L.app (op ⦋0⦌)).app (op ⦋0⦌) y) =
      ((pathConst A).app (op ⦋0⦌)).app (op ⦋0⦌) q.point := by
    refine (congrArg (fun k => k.app (op ⦋0⦌) y)
      (hoPullback.lift_path (h.isHomotopyPullback (op ⦋0⦌)).w)).trans ?_
    refine congrArg ((pathSpace.const (A _⦋0⦌)).app (op ⦋0⦌)) ?_
    exact (congrArg (fun k => k.app (op ⦋0⦌) y) (h.isHomotopyPullback (op ⦋0⦌)).w).trans (hq _)
  obtain ⟨φ, hφ⟩ := HoPoint.exists_arrow_eq (hZ := h.segal_total)
    ((HoPoint.arrow i.hom).map (hoPullbackFunctor.fst p u)) (p := G)
    (q := ⟨(j.app (op ⦋0⦌)).app (op ⦋0⦌) y⟩) hwf hLf
  refine ⟨y, φ, (HoPoint.isIso_iff φ).2
    (hφ ▸ ((HoPoint.isIso_iff i.hom).1 i.isIso_hom).map _), ?_⟩
  -- comparison of the two arrows through the paths
  have hP : ∀ n, SSet.KanComplex ((A ⋙ ihom (Δ[1] : SSet.{u})).obj n) := fun n => by
    have := hK n
    exact kanComplex_pathSpace (A.obj n)
  have hev : ∀ i, pathConst A ≫ pathEv A i = 𝟙 A := fun i =>
    NatTrans.ext (funext fun n => pathSpace.const_ev _ i)
  have hev₀ : pathProj p u ≫ pathEv A 0 = hoPullbackFunctor.fst p u ≫ p :=
    NatTrans.ext (funext fun n => (hoPullback.condition₀ _ _).symm)
  let S := (w₀.map (constMap (A ⋙ ihom (Δ[1] : SSet.{u}))))
  let T := (HoPoint.arrow i.hom).map (pathProj p u)
  have hS : ∀ k : Fin 2, S.map (pathEv A k) =
      (w₀.map (constSpaceMap (pathSpace.ev (A _⦋0⦌) k))).map (constMap A) := fun k => by
    rw [HoArrow.map_map, HoArrow.map_map, ← constMap_naturality]
    rfl
  have hS₀ : S.map (pathEv A 0) = HoArrow.id ((p.app (op ⦋0⦌)).app (op ⦋0⦌) G.point) := by
    rw [hS, hw₁, HoArrow.map_id_arrow, constMap_app_zero_apply]
    rfl
  have hS₁ : S.map (pathEv A 1) = HoPoint.arrow f := by rw [hS, hw₂, hg]
  have hT₁ : T.map (pathEv A 1) = HoArrow.id q.point :=
    map_pathProj_ev_one i.hom hq
  have hT₀ : T.map (pathEv A 0) = (HoPoint.arrow φ).map p := by
    rw [HoArrow.map_map, hev₀, ← HoArrow.map_map, hφ]
  have hV : ∀ k, ((HoPoint.arrow f).map (pathConst A)).map (pathEv A k) = HoPoint.arrow f :=
    fun k => by rw [HoArrow.map_map, hev, HoPoint.map_id_arrow_eq]
  have key : HoArrow.IsComposite S T ((HoPoint.arrow f).map (pathConst A)) := by
    refine HoArrow.IsComposite.of_map (pathEv A 1) hP hK
      (fun n => by have := hK n; exact isWeakEquivalence_pathSpace_ev _ 1) ?_ ?_ ?_ ?_
    · exact (constMap_app_zero_apply _ _).trans hwp.symm
    · exact hw₀.symm.trans (constMap_app_zero_apply (A ⋙ ihom (Δ[1] : SSet.{u})) w₀.src).symm
    · exact hLp.symm
    · rw [hS₁, hT₁, hV]
      exact h.segal_base.composite_id (HoPoint.arrow f)
  have := key.map (pathEv A 0)
  rw [hS₀, hT₀, hV] at this
  refine h.segal_base.composite_unique ?_ this
  have e := h.segal_base.id_composite ((HoPoint.arrow φ).map p)
  rwa [HoArrow.src_map] at e

end CobordismGeneral.Values
