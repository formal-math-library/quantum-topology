import Canon.CobordismProgram.Wall.Proofs.Relative.Hyperplane
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseStep
import Canon.CobordismProgram.Wall.Proofs.Relative.Reading

/-!
# The steps of Morse points on the wall attach their cells

A new point of the step along the wall is a Morse point of the index on the wall.  In a class in
which the Hessian splits off the last vector there its rows are framings of the wall, so they give
a reading of the new families.  When the new families of each slot are read by
weak equivalences, families of the class at the cell whose Morse points on the wall have the
parameters as rows, up to a weak equivalence, attach the cell to reach the middle of the step up
to a local map.

## Main definitions

* `CobordismProgram.Relative.wallMiddle n k C`: the middle of the step in the class.
* `CobordismProgram.Relative.wallMorseReading`: the rows at the new points.

## Main results

* `CobordismProgram.Relative.exists_attached_wallMiddle`: the cell attaches the middle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub boundary part corep IsLocal)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral (CriticalData labelType IsCriticalIn IsFrameChart criticalData
  isPointProperty_isCriticalIn)
open CobordismGeneral.Generation (IsNewPoint IsMorseStepData Coord
  cubeIndex slotMap cellFamily family linearIndependent_framingRows_ofJet
  isOpenCondition_isInFiltration isOpenCondition_isBeforeBirths isOpenCondition_morseStep
  isRegular_criticalData readAt_eq app_eq_map)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Relative

variable {n k : ℕ} {C : Sub (fieldBord (labelType (n + 1)))}

/-- Before the step of index `k`: the data of the class on the wall are in the filtration. -/
abbrev wallOld (n k : ℕ) (C : Sub (fieldBord (labelType (n + 1)))) :
    Sub (fieldBord (labelType (n + 1))) :=
  Sub.inter (wallCriticalSub (isOpenCondition_isInFiltration (n := n) k)) C

/-- The middle of the step of index `k`: births of index `k - 1` are not yet allowed. -/
abbrev wallMiddle (n k : ℕ) (C : Sub (fieldBord (labelType (n + 1)))) :
    Sub (fieldBord (labelType (n + 1))) :=
  Sub.inter (wallCriticalSub (isOpenCondition_isBeforeBirths (n := n) k)) C

/-- The step lies in its middle. -/
theorem wallMorseStep_le_wallMiddle : wallMorseStep n k C ≤ wallMiddle n k C :=
  fun _ _ z h ↦ ⟨wallCriticalSub_mono _ _ (fun _ hJ ↦ hJ.1) z (wallMorseSub_le z h.1), h.2⟩

/-- What comes before the step lies in its middle. -/
theorem wallOld_le_wallMiddle : wallOld n k C ≤ wallMiddle n k C :=
  fun _ _ z h ↦ ⟨wallCriticalSub_mono _ _ (fun _ ⟨_, e, hJ⟩ ↦ e ▸ hJ.isBeforeBirths) z h.1, h.2⟩

/-- A point without old data on the wall is a centre. -/
theorem newPointsAreCentres_atWall (Q : CriticalData (n + 1) → Prop) :
    NewPointsAreCentres (atWall (IsCriticalIn Q)) :=
  fun _ _ h ↦ CobordismGeneral.Generation.isCentre_of_not_isCriticalIn (not_forall.1 h).2

variable (hk : k ≤ n + 1) (hC : KeepsCentresOnWall C) (hsplit : HasWallSplit C)

include hsplit in
/-- The data at the new points of the step are Morse of its index, with rows in the hyperplane. -/
theorem isCriticalIn_isMorse_of_wallNew {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (p : (family z).total)
    (hz : (Sub.union (wallMorseStep n k C) (Tower.pointSub (isPointProperty_atWall
      (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k))))).Mem z)
    (hp : IsNewPoint (atWall (IsCriticalIn (CriticalData.IsInFiltration k))) L z p.1) :
    IsCriticalIn (IsWallMorse k)
      (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p := by
  obtain ⟨h0, h₀⟩ := not_forall.1 hp.2
  have hW : (wallMorseStep n k C).Mem z := hz.resolve_right fun h ↦ hp.2 (h p)
  have h := (CobordismGeneral.Generation.isCriticalIn_and_not_of_not
    (isOpenCondition_isInFiltration k).isKernelDetermined (Q := fun J ↦ J.IsBeforeBirths k)
    (σ := z) (p := p) (fun c hc hcrit ↦ (wallMorseSub_le z hW.1 p h0 c hc hcrit).1) h₀).2
  intro c hc hcrit
  have hm := CriticalData.IsBeforeBirths.isMorse_of_not (h c hc hcrit).1 (h c hc hcrit).2
  exact ⟨hm, (hsplit hW.2 p h0 c hc hcrit).framingRows_last
    (isRegular_criticalData hc.contDiffAt_snd _) hm⟩

/-- The rows at the new points of the step along the wall. -/
abbrev wallMorseReading (d : Index (n + 1)) :
    (Sub.newPart (W := Sub.union (wallMorseStep n k C) (Tower.pointSub (isPointProperty_atWall
      (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)))))
      (isCentredStepIn_wallMorseStep hk hC).step.mem_of_simplicial d : SSet.{0}) ⟶
        TopCat.toSSet.obj (TopCat.of (WallFramingSpace k n)) :=
  stepReading (isCentredStepIn_wallMorseStep hk hC).step (newPointsAreCentres_atWall _)
    (isReadable_wallRows k) (isCriticalIn_isMorse_of_wallNew hsplit)
    (fun z h ↦ ⟨linearIndependent_framingRows_ofJet z h.1, h.2⟩) d

variable {S : SSet.{0}}
  (φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ fieldBord (labelType (n + 1)))
  (R : DimensionOne.SimplexReading S (WallFramingSpace k n))
  (hread : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l) (s : Canon.TopologicalSimplex l.unop.len),
    ∃ (p : (cellFamily φ u).family.total) (c : Coord (n + 1) → Bordism.Ambient (n + 1)),
      p.1.2 = s ∧ p.1.1.1 0 = 0 ∧
        IsFrameChart (fibre (cellFamily φ u).family.total p.1.2) p.1.1
          (value (cellFamily φ u) p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
        (criticalData c (value (cellFamily φ u) p).2).IsMorse k ∧
        (criticalData c (value (cellFamily φ u) p).2).framingRows k = (R.read u s).1)

include hread in
/-- A family at the cell with a Morse point of the index on the wall is not old. -/
theorem not_mem_wallOld_cell (l : SimplexCategoryᵒᵖ) (u : S.obj l) :
    ¬ (Tower.pointSub (isPointProperty_atWall (isPointProperty_isCriticalIn
      (isOpenCondition_isInFiltration (n := n) k)))).Mem
      ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u)) := by
  obtain ⟨p, c, -, h0, hc, hcrit, hm, -⟩ := hread l u (stdSimplex.vertex 0)
  exact fun h ↦ hm.not_isInFiltration (isRegular_criticalData hc.contDiffAt_snd _) le_rfl
    (h p h0 c hc hcrit)

variable (hφ : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
  (z : ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l),
    (wallMorseStep n k C).Mem ((φ.app d).app l z))

include hread in
/-- The rows at the cell are those of the parameters. -/
theorem cellNew_comp_wallMorseReading :
    (isCentredStepIn_wallMorseStep hk hC).cellNew φ hφ (not_mem_wallOld_cell φ R hread) ≫
        wallMorseReading hk hC hsplit _ =
      Sites.readingMap R := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦
    congrArg ((TopCat.of (WallFramingSpace k n)).toSSetObjEquiv l).symm
      (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  obtain ⟨p, c, rfl, h0, hc, hcrit, hm, hrows⟩ := hread l u s
  have hnew : IsNewPoint (atWall (IsCriticalIn (CriticalData.IsInFiltration k))) l
      ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u)) p.1 :=
    ⟨p.2, fun hold ↦ hm.not_isInFiltration (isRegular_criticalData hc.contDiffAt_snd _) le_rfl
      (hold h0 c hc hcrit)⟩
  refine (read_stepValues _ _ _ _ _
    (((isCentredStepIn_wallMorseStep hk hC).cellNew φ hφ (not_mem_wallOld_cell φ R hread)).app l u)
    p hnew).trans ?_
  exact (readAt_eq (isReadable_wallRows k) hc hcrit).trans hrows

include hread hφ in
/-- **The middle of the step along the wall is attached by the cell**, for a map of the cell into
the middle whose families lie in the step, when the slots are read by weak equivalences and the
step includes locally in the middle. -/
theorem exists_attached_wallMiddle (hR : Canon.IsWeakEquivalence (Sites.readingMap R))
    (hslot : ∀ (d : Index (n + 1))
      (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart (isCentredStepIn_wallMorseStep hk hC).step.mem_of_simplicial
            (slotMap ((isCentredStepIn_wallMorseStep hk hC).step.isSiteMarking d)) t).ι ≫
          wallMorseReading hk hC hsplit d))
    (hloc : IsLocal (Sub.homOfLE (wallMorseStep_le_wallMiddle (n := n) (k := k) (C := C))))
    (Φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ (wallMiddle n k C).toDiagram)
    (hΦ : Φ ≫ (wallMiddle n k C).ι = φ) :
    ∃ (P : Local.Diagram (n + 1))
      (w₀ : (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⋙ tensorRight S ⟶
        (wallOld n k C).toDiagram)
      (a : (wallOld n k C).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ P)
      (e : P ⟶ (wallMiddle n k C).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι (tensorRight S))
          a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE wallOld_le_wallMiddle ∧ c ≫ e = Φ := by
  obtain ⟨P, a, c, e, hP, he, hae, hce⟩ :=
    (isCentredStepIn_wallMorseStep hk hC).exists_attached_of_reading φ hφ
      (not_mem_wallOld_cell φ R hread) (fun d ↦ wallMorseReading hk hC hsplit d)
      (fun {_ _} g {_} z hz ↦ stepReading_map _ (newPointsAreCentres_atWall _)
        (isReadable_wallRows k) (isCriticalIn_isMorse_of_wallNew hsplit)
        (fun z h ↦ ⟨linearIndependent_framingRows_ofJet z h.1, h.2⟩) g z hz)
      ((cellNew_comp_wallMorseReading hk hC hsplit φ R hread hφ).symm ▸ hR) hslot
  exact CobordismGeneral.Generation.exists_attached_trans_of_isLocal hloc (Sub.lift_ι _ _ hφ) hΦ
    ⟨P, a, c, e, hP, he, hae, hce⟩

end CobordismProgram.Relative
