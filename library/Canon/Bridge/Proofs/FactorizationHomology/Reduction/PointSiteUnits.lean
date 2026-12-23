/-
No disc before and after a disc attached at the marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachFirstTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PointStrips
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnitSelections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading
import Canon.FactorizationHomology.Coefficient

/-!
# The two unit triangles at the marked point

At the marked plane a disc and no disc, in either order, attached in turn move straight to their
product attached and the product straight to the disc; the composite is homotopic to the isotopy
of the unit, all stages being strips beyond the pushed plane.

* `FactorizationHomology.Bridge.pointLastNone`, `pointFirstNone`: the data at the marked point.
* `pointLastNone_homotopic`, `pointFirstNone_homotopic`: the homotopies.
* `pointLastNone_triangle`, `pointFirstNone_triangle`: the coherences.
* `halfPath_eq`: the isotopy of the disc is the unit isotopy, backwards.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor IncreasingMap

/-- The isotopy of a half plane is the unit isotopy of planes, backwards. -/
theorem halfPath_eq (a : IncreasingMap) (t : I) :
    halfMovePath.{w} a t =
      unmarkedFamilies.map (Disk2Op.unitIsotopy a (unitInterval.symm t)).toHom :=
  markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- An empty plane after a disc, beside the marked plane, then two strips. -/
theorem addLastHom_dotStrips (β a₁ a₂ : IncreasingMap) (hβ h₁ h₂ h h') (hs : IsStripBeyond β a₁) :
    addLastHom markedPlane.{w + 1} MarkedPointSurface.plane ≫ dotStrips β a₁ a₂ hβ h₁ h₂ h h' =
      endStrip β a₁ hs :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

/-- An empty plane before a disc, beside the marked plane, then two strips. -/
theorem addMiddleHom_dotStrips (β a₁ a₂ : IncreasingMap) (hβ h₁ h₂ h h')
    (hs : IsStripBeyond β a₂) :
    addMiddleHom markedPlane.{w + 1} MarkedPointSurface.plane ≫ dotStrips β a₁ a₂ hβ h₁ h₂ h h' =
      endStrip β a₂ hs :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

theorem isStripBeyond_comp (m : IncreasingMap) (hm : m 0 = 0) :
    IsStripBeyond (IncreasingMap.squeeze.comp m) (beyond.comp m) where
  map_zero := by simp [squeeze_of_nonpos, hm]
  pos x := by
    have h : m 0 < m (beyond x) := m.strictMono (zero_lt_two.trans (two_lt_beyond x))
    rwa [hm] at h
  lt x y := m.strictMono (squeeze_lt_beyond x y)

theorem isStripBeyond_before (m n : IncreasingMap) (hm : m 0 = 0) :
    IsStripBeyond (m.comp IncreasingMap.squeeze) (n.comp beyond) where
  map_zero := by simp [squeeze_of_nonpos, hm]
  pos x := zero_lt_two.trans (two_lt_beyond (n x))
  lt x y := squeeze_lt_beyond (m x) (n y)

/-- A map of planes beside the marked plane, then attached. -/
theorem besidePlane_dotHom (m : IncreasingMap) :
    besidePlane markedPlane.{w + 1}
        (unmarkedFunctor.map (planeProd m IncreasingMap.id)) ≫ dotHom =
      endStrip (IncreasingMap.id.comp IncreasingMap.squeeze) (m.comp beyond)
        (isStripBeyond_before IncreasingMap.id m rfl) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · refine comp_apply_inr _ _ rfl rfl ((Category.id_comp _).trans (Subtype.ext ?_))
    exact congrArg (planeProd · IncreasingMap.id) (IncreasingMap.id_comp _).symm
  · refine comp_apply_inr _ _ rfl rfl (Subtype.ext ?_)
    refine (congrArg (_ ≫ ·) attachSector_incl).trans ?_
    exact (planeProd_comp m IncreasingMap.id beyond IncreasingMap.id).trans
      (stripIn_val (m.comp beyond)
        fun x => ((isStripBeyond_before IncreasingMap.id m rfl).pos x).ne').symm

/-- A disc attached, then the marked plane pushed. -/
theorem dotHom_endHom (m : IncreasingMap) (hm : m 0 = 0) :
    dotHom.{w + 1} ≫ endHom m hm =
      endStrip (IncreasingMap.squeeze.comp m) (beyond.comp m) (isStripBeyond_comp m hm) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact comp_apply_inr _ _ rfl rfl
      (Subtype.ext (stripEnd_comp _ _ (squeeze_of_nonpos le_rfl) hm))
  · refine comp_apply_inr _ _ rfl rfl (Subtype.ext ?_)
    refine (congrArg (· ≫ _) attachSector_incl).trans ?_
    exact (planeProd_comp beyond IncreasingMap.id m IncreasingMap.id).trans
      (stripIn_val (beyond.comp m) fun x => ((isStripBeyond_comp m hm).pos x).ne').symm

/-- The pushed marked plane beside a disc. -/
abbrev pushBeside (m : IncreasingMap) (hm : m 0 = 0) :
    markedPair markedPlane.{w + 1} MarkedPointSurface.plane ⟶
      markedPair markedPlane MarkedPointSurface.plane :=
  pairMap (stripEnd m hm) (𝟙 _) (hits_stripEnd m hm) (hits_id _)

theorem pushBeside_dotHom (m : IncreasingMap) (hm : m 0 = 0) :
    pushBeside.{w} m hm ≫ dotHom =
      endStrip (m.comp IncreasingMap.squeeze) (IncreasingMap.id.comp beyond)
        (isStripBeyond_before m _ hm) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact comp_apply_inr _ _ rfl rfl
      (Subtype.ext (stripEnd_comp _ _ hm (squeeze_of_nonpos le_rfl)))
  · refine comp_apply_inr _ _ rfl rfl ((Category.id_comp _).trans (Subtype.ext ?_))
    exact attachSector_incl.trans (stripIn_val _ beyond_ne_zero).symm

/-- The marked plane pushed straight to itself beside a disc. -/
def pushBesidePath : Path (pushBeside.{w} IncreasingMap.squeeze (squeeze_of_nonpos le_rfl))
    (𝟙 (markedPair markedPlane MarkedPointSurface.plane)) where
  toFun t := pushBeside (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
    (mix_squeeze_id_zero t)
  continuous_toFun := continuous_pairMap _ (fun _ : I => 𝟙 MarkedPointSurface.plane)
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).subtype_mk _) continuous_const
    _ _
  source' := pairMap_congr (Subtype.ext (congrArg (planeProd · _) (mix_zero _ _))) rfl _ _ _ _
  target' := (pairMap_congr (Subtype.ext ((congrArg (planeProd · _) (mix_one _ _)).trans
    planeProd_id)) rfl _ _ (hits_id _) (hits_id _)).trans (pairMap_id _ _)

theorem addMiddleHom_markedDotBeside :
    addMiddleHom markedPlane.{w + 1} MarkedPointSurface.plane ≫ markedDotBeside =
      pushBeside IncreasingMap.squeeze (squeeze_of_nonpos le_rfl) :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

section

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

/-- A disc and then no disc, at the marked point. -/
def pointLastNone : (pointSite h hG).LastNoneData where
  forget := dropMembers (markedOne MarkedPointSurface.plane)
  addOne := addEmpty MarkedPointSurface.plane (Surface.plane false)
  addOne_fst := addEmpty_inertTo_zero _ _
  addOne_snd := addEmpty_inertTo_one _ _
  unitDiscPath := (halfMovePath negExp).cast addEmpty_planesMulHom rfl
  addLast := addLastHom markedPlane MarkedPointSurface.plane
  addLast_fst := addLastHom_keepFirstTwo _ _
  addLast_snd := addLastHom_inertTo_two _
  multipliedUnit := (besideHalfPath markedPlane negExp).cast (addLastHom_besideMulHom _) rfl
  multipliedUnit_fst t := besideHalfPath_inertTo_zero markedPlane negExp t
  multipliedUnit_snd t := besideHalfPath_inertTo_one markedPlane negExp t

/-- No disc and then a disc, at the marked point. -/
def pointFirstNone : (pointSite h hG).FirstNoneData where
  forget := dropMembers (markedOne MarkedPointSurface.plane)
  addOne := addEmptyBefore MarkedPointSurface.plane
  addOne_fst := addEmptyBefore_inertTo_zero _
  addOne_snd := addEmptyBefore_inertTo_one _
  unitDiscPath := (halfMovePath IncreasingMap.exp).cast addEmptyBefore_planesMulHom rfl
  addMiddle := addMiddleHom markedPlane MarkedPointSurface.plane
  addMiddle_fst := addMiddleHom_keepFirstTwo _ _
  addMiddle_snd := addMiddleHom_inertTo_two _ _
  multipliedUnit :=
    (besideHalfPath markedPlane IncreasingMap.exp).cast (addMiddleHom_besideMulHom _) rfl
  multipliedUnit_fst t := besideHalfPath_inertTo_zero markedPlane IncreasingMap.exp t
  multipliedUnit_snd t := besideHalfPath_inertTo_one markedPlane IncreasingMap.exp t
  attachedUnit := pushBesidePath.cast addMiddleHom_markedDotBeside rfl
  attachedUnit_fst t := (comp_inertTo_pairMap
    (stripEnd (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) (mix_squeeze_id_zero t))
    (𝟙 MarkedPointSurface.plane) (hits_stripEnd _ _) (hits_id _)).1
  attachedUnit_snd t := (comp_inertTo_pairMap
    (stripEnd (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) (mix_squeeze_id_zero t))
    (𝟙 MarkedPointSurface.plane) (hits_stripEnd _ _) (hits_id _)).2.trans
      ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨MarkedPointSurface.plane⟩)).trans
        (Category.comp_id _))

theorem pointLastNone_unitDiscPath (t : I) :
    (pointLastNone h hG).unitDiscPath t =
      unmarkedFamilies.map (Disk2Op.unitIsotopy negExp (unitInterval.symm t)).toHom :=
  halfPath_eq negExp t

theorem pointFirstNone_unitDiscPath (t : I) :
    (pointFirstNone h hG).unitDiscPath t =
      unmarkedFamilies.map (Disk2Op.unitIsotopy IncreasingMap.exp (unitInterval.symm t)).toHom :=
  halfPath_eq IncreasingMap.exp t

/-- The two isotopies from a disc and no disc to the disc attached are homotopic. -/
theorem pointLastNone_homotopic :
    (pointLastNone h hG).leftPath.Homotopic (pointLastNone h hG).rightPath := by
  let m : I → IncreasingMap := fun t => IncreasingMap.mix (unitInterval.symm t) .id negExp
  let n : I → IncreasingMap := fun t => IncreasingMap.mix t IncreasingMap.squeeze .id
  refine homotopic_of_endStrip _ _ _ (fun _ => IncreasingMap.id.comp IncreasingMap.squeeze)
    (fun t => (m t).comp beyond) (fun t => IncreasingMap.squeeze.comp (n t))
    (fun t => beyond.comp (n t)) (fun t => isStripBeyond_before _ (m t) rfl)
    (fun t => isStripBeyond_comp (n t) (mix_squeeze_id_zero t))
    (IncreasingMap.squeeze.contDiff.continuous.comp continuous_snd) ?_ ?_ ?_ (fun t => ?_)
    (fun t => besidePlane_dotHom (m t)) (fun t => dotHom_endHom (n t) (mix_squeeze_id_zero t))
    ?_ ?_
  · exact beyond.contDiff.continuous.comp ((continuous_mix _ _).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  · exact (continuous_mix _ _).comp (continuous_fst.prodMk
      (IncreasingMap.squeeze.contDiff.continuous.comp continuous_snd))
  · exact (continuous_mix _ _).comp (continuous_fst.prodMk
      (beyond.contDiff.continuous.comp continuous_snd))
  · refine (addLastHom_dotStrips _ _ _ _ _ _ (fun x y => (assocOrder_lt t x y).1)
      (fun x y => (assocOrder_lt t x y).2)
      ((isStripBeyond_comp IncreasingMap.squeeze (squeeze_of_nonpos le_rfl)).mix
        (isStripBeyond_before IncreasingMap.id negExp rfl) t)).trans (endStrip_congr ?_ ?_ _ _)
    · simp [n, mix_zero, IncreasingMap.id_comp]
    · simp [n, m, mix_zero, mix_one]
  · simp [n, mix_one]; rfl
  · simp [n, m, mix_one, mix_zero]; rfl

/-- The two isotopies from no disc and a disc to the disc attached are homotopic. -/
theorem pointFirstNone_homotopic :
    (pointFirstNone h hG).leftPath.Homotopic (pointFirstNone h hG).rightPath := by
  let m : I → IncreasingMap := fun t =>
    IncreasingMap.mix (unitInterval.symm t) .id IncreasingMap.exp
  let n : I → IncreasingMap := fun t => IncreasingMap.mix t IncreasingMap.squeeze .id
  refine homotopic_of_endStrip _ _ _ (fun _ => IncreasingMap.id.comp IncreasingMap.squeeze)
    (fun t => (m t).comp beyond) (fun t => (n t).comp IncreasingMap.squeeze)
    (fun _ => IncreasingMap.id.comp beyond) (fun t => isStripBeyond_before _ (m t) rfl)
    (fun t => isStripBeyond_before (n t) _ (mix_squeeze_id_zero t))
    (IncreasingMap.squeeze.contDiff.continuous.comp continuous_snd) ?_ ?_
    (beyond.contDiff.continuous.comp continuous_snd) (fun t => ?_)
    (fun t => besidePlane_dotHom (m t)) (fun t => pushBeside_dotHom (n t) (mix_squeeze_id_zero t))
    ?_ ?_
  · exact beyond.contDiff.continuous.comp ((continuous_mix _ _).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  · exact IncreasingMap.squeeze.contDiff.continuous.comp (continuous_mix _ _)
  · refine (addMiddleHom_dotStrips _ _ _ _ _ _ (fun x y => (assocOrder_lt t x y).1)
      (fun x y => (assocOrder_lt t x y).2)
      ((isStripBeyond_before IncreasingMap.squeeze IncreasingMap.id
        (squeeze_of_nonpos le_rfl)).mix
        (isStripBeyond_before IncreasingMap.id IncreasingMap.exp rfl) t)).trans
          (endStrip_congr ?_ ?_ _ _)
    · simp [n, mix_zero, IncreasingMap.id_comp]
    · simp [m, mix_one]; rfl
  · simp [n, mix_one]
  · simp [m, mix_zero]

/-- A disc and then no disc attached at the marked point agree with the disc attached. -/
theorem pointLastNone_triangle (x : (markedReading 𝔾).obj (pointSite h hG).base)
    (a : (markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc) :
    ((pointSite h hG).assoc x a (planeOperations h hG planesBraidPath).one).hom ≫
        ((pointSite h hG).act.map ((pointLastNone h hG).unitDisc a).hom).app x =
      ((pointSite h hG).unit (((pointSite h hG).act.obj a).obj x)).hom :=
  (pointLastNone h hG).triangle x a (pointLastNone_homotopic h hG)

/-- No disc and then a disc attached at the marked point agree with the disc attached. -/
theorem pointFirstNone_triangle (x : (markedReading 𝔾).obj (pointSite h hG).base)
    (b : (markedReading 𝔾).obj (planeOperations h hG planesBraidPath).disc) :
    ((pointSite h hG).assoc x (planeOperations h hG planesBraidPath).one b).hom ≫
        ((pointSite h hG).act.map ((pointFirstNone h hG).unitDisc b).hom).app x =
      ((pointSite h hG).act.obj b).map ((pointSite h hG).unit x).hom :=
  (pointFirstNone h hG).triangle x b (pointFirstNone_homotopic h hG)

end

end FactorizationHomology.Bridge

end
