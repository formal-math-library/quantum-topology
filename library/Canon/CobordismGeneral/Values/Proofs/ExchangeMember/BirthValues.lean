import Canon.CobordismGeneral.Values.Proofs.CapGood.Plane
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarPoints
import Canon.CobordismGeneral.Values.Proofs.LowerUnits.ExchangeBirth

/-!
# Values of the rows of births in the plane

A planar model at a level of the last three directions at last index zero has as value, read in
the plane, the value of the theory on its simplex of bordisms.  So where its intervals and its
function are those of the row of a birth of the exchange on a face of the corner, its value is
that of the corner of the birth on that face, and this corner carries a unit.

## Main results

* `CobordismGeneral.Values.planeIso_planarValue`: the values read in the plane.
* `CobordismGeneral.Values.map_eqToHom_planarMembers`: models at equal indices.
* `CobordismGeneral.Values.planeIso_planarValue_eq_birthCorner`: **values of the rows of births.**
* `CobordismGeneral.Values.isUnitCorner_birthCorner`: the corner carries a unit.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange (levelVector levelLens planarValue planarMembers planarFamily
  parameterPoint HasPlanarCriticalPoints isProfileModel_planar levelIndex_eq tripleVec)

noncomputable section

namespace CobordismGeneral.Values

/-- The levels at last index zero have the indices of the plane. -/
theorem levelVector_eq_planeIndex (j : ℕ) (a b : SimplexCategory) :
    levelVector j a b ⦋0⦌ = (planeIndex j).obj ((cellIndexFunctor 1 2).obj (a, b)) := by
  induction j with
  | zero => exact planeLevel_eq a b
  | succ j ih => exact congrArg (consIndex (.mk 1) (j + 3)).obj ih

/-- An index of the plane, as an index of the diagram read in the last three directions. -/
theorem levelPlaneIndex_eq (j : ℕ) (a b : ℕ) :
    Local.Index.mk 1 (levelVector j ⦋a⦌ ⦋b⦌ ⦋0⦌) =
      (Slices.appendLast 2 ⋙ lastThree j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)) :=
  (levelIndex_eq j _).trans
    (congrArg (fun k ↦ (lastThree j).obj (Local.Index.mk 1 k)) (planeLevel_eq ⦋a⦌ ⦋b⦌))

/-- The identification of the plane changes indices. -/
theorem planeIso_hom_app (Z : Local.Diagram 3) (a b : SimplexCategory) :
    ((planeIso Z).hom.app (op a)).app (op b) =
      Z.map (eqToHom (congrArg (Local.Index.mk 1) (planeLevel_eq a b))) := by
  have h : ∀ {x y : Fin 3 → SimplexCategory} (e : x = y),
      (Prod.mkHom (CategoryStruct.id (obj := HigherCat.SegalGamma) (1 : ℕ))
          (eqToHom e.symm).op : Local.Index.mk 1 x ⟶ Local.Index.mk 1 y) =
        (eqToHom (congrArg (Local.Index.mk 1) e) :
          Local.Index.mk 1 x ⟶ Local.Index.mk 1 y) := fun e ↦ by
    subst e
    rfl
  exact congrArg Z.map (h (planeLevel_eq a b))

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {a b : ℕ}
  {D : MovingGrid P (levelLens j ⦋a⦌ ⦋b⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))}
  {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- **The value of a planar model at last index zero**, read in the plane. -/
theorem planeIso_planarValue (h : IsPlanarModel D q B) (hQ : HasPlanarCriticalPoints h tag Q)
    (p : P) :
    imageAt (planeIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p ≫ planarValue y h hQ)) =
      (y.app ((Slices.appendLast 2 ⋙ lastThree j).obj
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)))).app (op ⦋0⦌)
        (((criticalSub Q).toDiagram.map (eqToHom (levelPlaneIndex_eq j a b))).app (op ⦋0⦌)
          ((planarMembers (k := levelVector j ⦋a⦌ ⦋b⦌ ⦋0⦌) h tag hQ).app (op ⦋0⦌)
            (SSet.yonedaEquiv (parameterPoint p)))) := by
  have key : ∀ {d d' : Local.Index (j + 3)} {d₀ d₁ : Local.Index 3} (e₁ : d = (lastThree j).obj d₀)
      (e₂ : d₀ = d₁) (e₃ : (lastThree j).obj d₁ = d') (e₄ : d = d'),
      ((y.app d ≫ Z.map (eqToHom e₁)) ≫ Z.map ((lastThree j).map (eqToHom e₂))) ≫
          Z.map (eqToHom e₃) = (criticalSub Q).toDiagram.map (eqToHom e₄) ≫ y.app d' := by
    intro d d' d₀ d₁ e₁ e₂ e₃ e₄
    subst e₂ e₃ e₁
    simp
  refine (congrArg (fun t => (t.app (op ⦋0⦌)) (SSet.yonedaEquiv (parameterPoint p ≫
    planarValue y h hQ))) (planeIso_hom_app (lastThree j ⋙ Z) ⦋a⦌ ⦋b⦌)).trans ?_
  refine (congrArg (((lastThree j ⋙ Z).map _).app (op ⦋0⦌))
    (SSet.yonedaEquiv_comp _ _)).trans ?_
  have := congrArg (fun t => t.app (op ⦋0⦌)
      ((planarMembers (k := levelVector j ⦋a⦌ ⦋b⦌ ⦋0⦌) h tag hQ).app (op ⦋0⦌)
        (SSet.yonedaEquiv (parameterPoint p))))
    (key (levelIndex_eq j (tripleVec ⦋a⦌ ⦋b⦌ ⦋0⦌))
      (congrArg (Local.Index.mk 1) (planeLevel_eq ⦋a⦌ ⦋b⦌)) rfl (levelPlaneIndex_eq j a b))
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at this
  exact this

/-- **Models at equal indices have equal simplices** when their intervals, functions, vectors and
labels agree. -/
theorem map_eqToHom_planarMembers {k k' : Fin (j + 3) → SimplexCategory} (e : k' = k)
    {D : MovingGrid P fun r ↦ (k' r).len} {h : IsPlanarModel D q B}
    {hQ : ∀ {l : SimplexCategory} (g : C(Canon.TopologicalSimplex l.len, P)),
      HasCriticalPointsIn Q (planarFamily (k := k') h tag g)} (p : P)
    {D₀ : MovingGrid PUnit.{1} fun r ↦ (k r).len} {q₀ : Coord 2 × PUnit.{1} → ℝ}
    {B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))} {o : Option (Fin 1)}
    (h₀ : IsProfileModel D₀ (timedRows B₀) (planeProfile q₀) (modelForm B₀ c)
      (standardFrame (j + 2) PUnit.{1}) o)
    (tag₀ : C(Coord (j + 3) × PUnit.{1}, Fin (j + 3) → Coord (j + 3))) (ho : o = some 0)
    (hD : ∀ r (i : Fin ((k r).len + 1)) (i' : Fin ((k' r).len + 1)), (i' : ℕ) = i →
      D.lo r i' p = D₀.lo r i ⟨⟩ ∧ D.hi r i' p = D₀.hi r i ⟨⟩)
    (hq : ∀ z, q (z, p) = q₀ (z, ⟨⟩)) (hB : B p = B₀ ⟨⟩)
    (htag : ∀ u, tag (u, p) = tag₀ (u, ⟨⟩))
    (x : ((criticalSub Q).toDiagram.obj (Local.Index.mk 1 k)) _⦋0⦌)
    (hx : x.1 = h₀.family tag₀.continuous.continuousOn (ContinuousMap.const _ ⟨⟩)) :
    ((criticalSub Q).toDiagram.map (eqToHom (congrArg (Local.Index.mk 1) e))).app (op ⦋0⦌)
        ((planarMembers (k := k') h tag hQ).app (op ⦋0⦌) (SSet.yonedaEquiv (parameterPoint p))) =
      x := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  refine Subtype.ext (Eq.trans ?_ hx.symm)
  have hs : ∀ u, (Sites.singReading P).read (L := op ⦋0⦌)
      ((TopCat.toSSetObj₀Equiv (X := TopCat.of P)).symm p) u = p := fun u ↦
    (congrArg _ (Subsingleton.elim u default)).trans
      ((TopCat.toSSetObj₀Equiv_apply _).symm.trans (Equiv.apply_symm_apply _ p))
  rw [parameterPoint, Equiv.apply_symm_apply]
  change planarFamily (k := k') h tag ((Sites.singReading P).read (L := op ⦋0⦌)
    ((TopCat.toSSetObj₀Equiv (X := TopCat.of P)).symm p)) = _
  refine (isProfileModel_planar (k := k') h).family_congr _ _ h₀ _ _ ho.symm
    (funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦ ?_)
      (funext fun i ↦ funext fun s ↦ ?_)) (fun u s ↦ funext fun r ↦ ?_) fun u s _ ↦ ⟨rfl, ?_⟩
  · exact (congrArg (fun t ↦ D.lo r i t) (hs s)).trans (hD r i i rfl).1
  · exact (congrArg (fun t ↦ D.hi r i t) (hs s)).trans (hD r i i rfl).2
  · cases r using Fin.lastCases with
    | last => simp only [profileTimes_last, planeProfile, timedRows_apply, modelForm_apply, hs,
        ContinuousMap.const_apply, hB, hq]
    | cast r => simp only [profileTimes_castSucc, timedRows_apply, hs, ContinuousMap.const_apply,
        hB]
  · exact ((congrArg (fun t ↦ tag (u, t)) (hs s)).trans (htag u)).symm

/-- The cells of a configuration carry its label. -/
theorem colour_pairFace (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    colour (k := Local.pairIndex) (pairFace α β :
      Local.Index.mk 1 Local.pairIndex ⟶ Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)) =
        some (0 : Fin 1) := by
  have h : (0 : Fin 1) ∈ (Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))
      (pairFace α β)).2 :=
    Local.mem_labels.2 (fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e)
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ((isSome_colour_iff _).2 h)
  exact ho.trans (congrArg some (Subsingleton.elim (α := Fin 1) o 0))

variable {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex} (hb : IsBirthEnd ε θ) (hc : c ≤ j + 1)

/-- **Values of the rows of births.** A planar model whose intervals, function and label at a point
are those of the row of a birth on a face of the corner has the value of its corner there. -/
theorem planeIso_planarValue_eq_birthCorner (h : IsPlanarModel D q B)
    (hQ : HasPlanarCriticalPoints h tag Q) (p : P) (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (hs : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)) (pairFace α β) ∈
      Local.pairCorner)
    (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3))) (htag : ∀ u, tag (u, p) = tag₀ u)
    (hq : ∀ z, q (z, p) = exchangeProfile (ContinuousMap.const PUnit.{1} ε) (z, ⟨⟩))
    (hD : ∀ r (i : Fin (((planeIndex j).obj ((cellIndexFunctor 1 2).obj (⦋a⦌, ⦋b⦌)) r).len + 1))
        (i' : Fin (levelLens j ⦋a⦌ ⦋b⦌ ⦋0⦌ r + 1)), (i' : ℕ) = i →
      D.lo r i' p = (planeFace (exchangeBirthGrid j hb.abs_eq.le θ)
          (pairFace α β : Local.Index.mk 1 Local.pairIndex ⟶
            Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)).2.unop).lo r i ⟨⟩ ∧
        D.hi r i' p = (planeFace (exchangeBirthGrid j hb.abs_eq.le θ)
          (pairFace α β : Local.Index.mk 1 Local.pairIndex ⟶
            Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)).2.unop).hi r i ⟨⟩) :
    imageAt (planeIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p ≫ planarValue y h hQ)) =
      cellValue ((Canon.mapSpace.precomp
          (birthCorner (B p) tag₀ hc Q hb ≫ eqToHom (planeReading_comp_eq _))
          (truncatedTwo j Z)).app (op ⦋0⦌)
        (Canon.mapSpace.ofHom (Functor.whiskerLeft (Slices.appendLast 2)
          (Functor.whiskerLeft (lastThree j) y)))) α β hs := by
  have happ : ∀ {F G : Local.Index 2 ⥤ Local.Index (j + 3)} (_ : F = G)
      (e : F ⋙ (criticalSub Q).toDiagram = G ⋙ (criticalSub Q).toDiagram) (d : Local.Index 2)
      (hd : F.obj d = G.obj d),
      (eqToHom e).app d = (criticalSub Q).toDiagram.map (eqToHom hd) := by
    intro F G hFG e d hd
    subst hFG
    simp
  have hmap : ∀ {d d' d'' : Local.Index (j + 3)} (e₁ : d = d') (e₂ : d' = d'') (e : d = d'')
      (u : ((criticalSub Q).toDiagram.obj d) _⦋0⦌),
      ((criticalSub Q).toDiagram.map (eqToHom e)).app (op ⦋0⦌) u =
        ((criticalSub Q).toDiagram.map (eqToHom e₂)).app (op ⦋0⦌)
          (((criticalSub Q).toDiagram.map (eqToHom e₁)).app (op ⦋0⦌) u) := by
    intro d d' d'' e₁ e₂ e u
    subst e₁ e₂
    simp
  rw [planeIso_planarValue, cellValue, Canon.mapSpace.precomp_ofHom]
  refine congrArg ((y.app _).app (op ⦋0⦌)) ?_
  change _ = ((eqToHom (planeReading_comp_eq (criticalSub Q).toDiagram)).app _).app (op ⦋0⦌)
    (((birthCorner (B p) tag₀ hc Q hb).app _).app (op ⦋0⦌) ⟨pairFace α β, hs⟩)
  rw [happ (appendLast_comp_lastThree j).symm _
    (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))
    (Functor.congr_obj (appendLast_comp_lastThree j).symm _)]
  rw [hmap (congrArg (Local.Index.mk 1) (levelVector_eq_planeIndex j ⦋a⦌ ⦋b⦌))
    (Functor.congr_obj (appendLast_comp_lastThree j).symm
      (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)))]
  refine congrArg (((criticalSub Q).toDiagram.map _).app (op ⦋0⦌)) ?_
  exact map_eqToHom_planarMembers (levelVector_eq_planeIndex j ⦋a⦌ ⦋b⦌) p
    (isProfileModel_planeFace (isSmoothAlongFibres_exchangeProfile _) hc
      (fun ho ↦ isRegularModel_birthStart hb hb.abs_eq.le hc (ContinuousMap.const _ (B p))
        (pairFace α β) hs ho))
    (tag₀.comp ⟨Prod.fst, continuous_fst⟩) (colour_pairFace α β) hD hq rfl htag _ rfl

/-- **The corner of the row of a birth carries a unit** in a target with adjoints. -/
theorem isUnitCorner_birthCorner (B₀ : FramingSpace (c + 2) (j + 3))
    (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3)))
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (φ : (criticalSub Q).toDiagram ⟶ Local.model C) :
    IsUnitCorner ((Canon.mapSpace.precomp
        (birthCorner B₀ tag₀ hc Q hb ≫ eqToHom (planeReading_comp_eq _))
        (truncatedTwo j (Local.model C))).app (op ⦋0⦌)
        (Canon.mapSpace.ofHom (Functor.whiskerLeft (Slices.appendLast 2)
          (Functor.whiskerLeft (lastThree j) φ))))
      (isSymmetricMonoidalComplete_truncatedTwo_model hC) := by
  obtain ⟨o, ho, hu⟩ := π₀_mk_mem_unitCorners_birthCorner B₀ tag₀ hc Q hb hC hA φ
  exact hu.of_π₀_eq (isInjectivelyFibrant_truncatedTwo
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))) ho

end CobordismGeneral.Values

end
