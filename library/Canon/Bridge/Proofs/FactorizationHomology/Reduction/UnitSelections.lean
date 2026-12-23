/-
Morphisms that add an empty plane between or after the members of a pair.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSites

/-!
# An empty plane added to a pair

The covering morphisms that add an empty plane before a surface, and between or after the members
of a pair, with their composites with the morphisms to the members and with the product of planes.

* `FactorizationHomology.Bridge.addEmptyBefore`, `addLastHom`, `addMiddleHom`.
* `halfMove`, `halfMovePath`: a half plane moved straight to the plane.
-/

universe u w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

variable {A B C D : MarkedPointSurface.{w + 1}}

theorem comp_apply_inr {X Y Z : coveringClass.{w + 1}.Wide} (F : X ⟶ Y) (G : Y ⟶ Z)
    {i : Fin X.fam.1} {j : Fin Y.fam.1} {m : Fin Z.fam.1} {f : X.fam.2 i ⟶ Y.fam.2 j}
    {g : Y.fam.2 j ⟶ Z.fam.2 m} {k : X.fam.2 i ⟶ Z.fam.2 m} (hF : F.1.1 i = Sum.inr ⟨j, f⟩)
    (hG : G.1.1 j = Sum.inr ⟨m, g⟩) (hk : f ≫ g = k) : (F ≫ G).1.1 i = Sum.inr ⟨m, k⟩ := by
  subst hk
  show Fam.compComponent (F.1.1 i) G.1.1 = _
  rw [hF]
  exact Fam.compComponent_inr_of_eq_inr f hG

theorem comp_apply_inl {X Y Z : coveringClass.{w + 1}.Wide} (F : X ⟶ Y) (G : Y ⟶ Z)
    {i : Fin X.fam.1} {j : Fin Y.fam.1} {f : X.fam.2 i ⟶ Y.fam.2 j}
    (hF : F.1.1 i = Sum.inr ⟨j, f⟩) (hG : G.1.1 j = Sum.inl PUnit.unit) :
    (F ≫ G).1.1 i = Sum.inl PUnit.unit := by
  show Fam.compComponent (F.1.1 i) G.1.1 = _
  rw [hF]
  exact Fam.compComponent_inr_of_eq_inl f hG

/-- A map of planes, as a morphism of one-member families. -/
abbrev planeOne (f : plane.{w + 1} ⟶ plane) : markedOne plane.{w + 1} ⟶ markedOne plane :=
  coveredSingle.map (X := ⟨plane⟩) (Y := ⟨plane⟩) ⟨f, hits_unmarked f⟩

/-- A map of planes beside a surface. -/
abbrev besidePlane (A : MarkedPointSurface.{w + 1}) (f : plane.{w + 1} ⟶ plane) :
    markedPair A plane ⟶ markedPair A plane :=
  pairMap (𝟙 A) f (hits_id A) (hits_unmarked f)

/-- An empty plane before a surface. -/
def addEmptyBefore (A : MarkedPointSurface.{w + 1}) :
    markedOne A ⟶ markedPair plane A :=
  ⟨Fam.Hom.ofIndexed (X := (markedOne A).fam) (Y := (markedPair plane A).fam)
      (fun _ => (1 : Fin 2)) (fun _ => 𝟙 A) (fun _ => injective_markedForget_map _)
      fun _ _ h => absurd h Mfld2Op.fin_one_not_lt,
    fun j q hq => by
      fin_cases j
      · exact absurd hq (Finset.notMem_empty _)
      · exact ⟨(0 : Fin 1), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩⟩

theorem addEmptyBefore_inertTo_zero (A : MarkedPointSurface.{w + 1}) :
    addEmptyBefore A ≫ inertTo (markedPair plane A) (0 : Fin 2) =
      dropMembers (markedOne A) ≫ emptyTo (Surface.plane false) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem addEmptyBefore_inertTo_one (A : MarkedPointSurface.{w + 1}) :
    addEmptyBefore A ≫ inertTo (markedPair plane A) (1 : Fin 2) = 𝟙 (markedOne A) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_member_self _

/-- The components of adding an empty plane after a pair. -/
def addLastPart :
    ∀ i : Fin 2, (markedPair A B).fam.2 i ⟶
      (markedTriple A B plane).fam.2 ((![0, 1] : Fin 2 → Fin 3) i)
  | 0 => 𝟙 A
  | 1 => 𝟙 B

/-- An empty plane after a pair. -/
def addLastHom (A B : MarkedPointSurface.{w + 1}) : markedPair A B ⟶ markedTriple A B plane :=
  ⟨Fam.Hom.ofIndexed (X := (markedPair A B).fam) (Y := (markedTriple A B plane).fam) ![0, 1]
      addLastPart (fun _ => injective_markedForget_map _) fun i i' h _ _ => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := Disk2Op.fin_two_lt h
        exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 3) ≠ 1 by decide) _ _,
    fun j q hq => by
      fin_cases j
      · exact ⟨(0 : Fin 2), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩
      · exact ⟨(1 : Fin 2), 𝟙 B, rfl, q, MarkedPointSurface.forget.map_id_apply B q⟩
      · exact absurd hq (Finset.notMem_empty _)⟩

/-- The components of adding an empty plane between the members of a pair. -/
def addMiddlePart :
    ∀ i : Fin 2, (markedPair A B).fam.2 i ⟶
      (markedTriple A plane B).fam.2 ((![0, 2] : Fin 2 → Fin 3) i)
  | 0 => 𝟙 A
  | 1 => 𝟙 B

/-- An empty plane between the members of a pair. -/
def addMiddleHom (A B : MarkedPointSurface.{w + 1}) : markedPair A B ⟶ markedTriple A plane B :=
  ⟨Fam.Hom.ofIndexed (X := (markedPair A B).fam) (Y := (markedTriple A plane B).fam) ![0, 2]
      addMiddlePart (fun _ => injective_markedForget_map _) fun i i' h _ _ => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := Disk2Op.fin_two_lt h
        exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 3) ≠ 2 by decide) _ _,
    fun j q hq => by
      fin_cases j
      · exact ⟨(0 : Fin 2), 𝟙 A, rfl, q, MarkedPointSurface.forget.map_id_apply A q⟩
      · exact absurd hq (Finset.notMem_empty _)
      · exact ⟨(1 : Fin 2), 𝟙 B, rfl, q, MarkedPointSurface.forget.map_id_apply B q⟩⟩

theorem addLastHom_keepFirstTwo (A B : MarkedPointSurface.{w + 1}) :
    addLastHom A B ≫ keepFirstTwo A B plane = 𝟙 (markedPair A B) :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

theorem addLastHom_inertTo_two (A : MarkedPointSurface.{w + 1}) :
    addLastHom A plane ≫ inertTo (markedTriple A plane plane) (2 : Fin 3) =
      inertTo (markedPair A plane) (1 : Fin 2) ≫ addEmpty plane (Surface.plane false) ≫
        inertTo (markedPair plane plane) (1 : Fin 2) := by
  refine Eq.trans ?_ ((congrArg (inertTo (markedPair A plane) (1 : Fin 2) ≫ ·)
    (addEmpty_inertTo_one plane (Surface.plane false))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ emptyTo (Surface.plane false))
          (noMembers_hom_ext _ (dropMembers (markedPair A plane)))))).symm
  refine markedHom_ext fun i => ?_
  rw [comp_inertTo_apply]
  fin_cases i
  · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
  · exact comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _

theorem addMiddleHom_keepFirstTwo (A B : MarkedPointSurface.{w + 1}) :
    addMiddleHom A B ≫ keepFirstTwo A plane B =
      inertTo (markedPair A B) (0 : Fin 2) ≫ addEmpty A (Surface.plane false) := by
  refine markedHom_ext fun i => ?_
  show _ = Fam.compComponent ((inertTo (markedPair A B) (0 : Fin 2)).1.1 i) _
  rw [inertTo_val]
  fin_cases i
  · refine Eq.trans ?_ (congrArg (Fam.compComponent · _)
      (Fam.memberHom_apply_self (markedPair A B).fam (0 : Fin 2))).symm
    exact comp_apply_inr _ _ rfl rfl rfl
  · refine Eq.trans ?_ (congrArg (Fam.compComponent · _)
      (Fam.memberHom_apply_of_ne (markedPair A B).fam (show (1 : Fin 2) ≠ 0 by decide))).symm
    exact comp_apply_inl _ _ rfl rfl

theorem addMiddleHom_inertTo_two (A B : MarkedPointSurface.{w + 1}) :
    addMiddleHom A B ≫ inertTo (markedTriple A plane B) (2 : Fin 3) =
      inertTo (markedPair A B) (1 : Fin 2) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
    · exact comp_member_self _

/-- A half plane moved straight to the plane. -/
abbrev halfMove (a : IncreasingMap) (t : I) : plane.{w + 1} ⟶ plane :=
  unmarkedFunctor.map (Surface.planeProd
    (IncreasingMap.mix (unitInterval.symm t) IncreasingMap.id a) IncreasingMap.id)

theorem halfMove_zero (a : IncreasingMap) :
    halfMove.{w} a 0 = unmarkedFunctor.map (Surface.planeProd a IncreasingMap.id) := by
  rw [halfMove, unitInterval.symm_zero, IncreasingMap.mix_one]

theorem halfMove_one (a : IncreasingMap) : halfMove.{w} a 1 = 𝟙 plane := by
  rw [halfMove, unitInterval.symm_one, IncreasingMap.mix_zero, Surface.planeProd_id]
  exact unmarkedFunctor.map_id _

theorem continuous_halfMove (a : IncreasingMap) : Continuous (halfMove.{w} a) :=
  (continuous_unmarkedFunctor_map _ _).comp (Surface.continuous_planeProd _ _
    ((IncreasingMap.continuous_mix _ _).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)) continuous_snd)

/-- A half plane moved to the plane, as an isotopy of one-member families. -/
def halfMovePath (a : IncreasingMap) :
    Path (planeOne.{w} (unmarkedFunctor.map (Surface.planeProd a IncreasingMap.id)))
      (𝟙 (markedOne plane)) where
  toFun t := planeOne (halfMove a t)
  continuous_toFun := (continuous_coveredSingle_map _ _).comp
    (continuous_induced_rng.2 (continuous_halfMove a))
  source' := congrArg coveredSingle.map (Subtype.ext (halfMove_zero a))
  target' := (congrArg coveredSingle.map (Subtype.ext (halfMove_one a))).trans
    (coveredSingle.map_id ⟨plane⟩)

theorem addEmpty_planesMulHom :
    addEmpty plane.{w + 1} (Surface.plane false) ≫ planesMulHom =
      planeOne leftHalf :=
  markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

theorem addEmptyBefore_planesMulHom :
    addEmptyBefore plane.{w + 1} ≫ planesMulHom =
      planeOne rightHalf :=
  markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

theorem addLastHom_besideMulHom (A : MarkedPointSurface.{w + 1}) :
    addLastHom A plane ≫ besideMulHom A = besidePlane A leftHalf :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

theorem addMiddleHom_besideMulHom (A : MarkedPointSurface.{w + 1}) :
    addMiddleHom A plane ≫ besideMulHom A = besidePlane A rightHalf :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)
    · exact comp_apply_inr _ _ rfl rfl (Category.id_comp _)

/-- A half plane moved to the plane beside a surface. -/
def besideHalfPath (A : MarkedPointSurface.{w + 1}) (a : IncreasingMap) :
    Path (besidePlane A (unmarkedFunctor.map (Surface.planeProd a IncreasingMap.id)))
      (𝟙 (markedPair A plane)) where
  toFun t := besidePlane A (halfMove a t)
  continuous_toFun := continuous_pairMap (fun _ : I => 𝟙 A) _ continuous_const
    (continuous_halfMove a) _ _
  source' := pairMap_congr rfl (halfMove_zero a) _ _ _ _
  target' := (pairMap_congr rfl (halfMove_one a) _ _ _ (hits_id _)).trans (pairMap_id A plane)

theorem besideHalfPath_inertTo_zero (A : MarkedPointSurface.{w + 1}) (a : IncreasingMap) (t : I) :
    besideHalfPath A a t ≫ inertTo (markedPair A plane) (0 : Fin 2) =
      inertTo (markedPair A plane) (0 : Fin 2) :=
  (comp_inertTo_pairMap (𝟙 A) (halfMove a t) (hits_id A) (hits_unmarked _)).1.trans
    ((congrArg (_ ≫ ·) (coveredSingle.map_id ⟨A⟩)).trans (Category.comp_id _))

theorem besideHalfPath_inertTo_one (A : MarkedPointSurface.{w + 1}) (a : IncreasingMap) (t : I) :
    besideHalfPath A a t ≫ inertTo (markedPair A plane) (1 : Fin 2) =
      inertTo (markedPair A plane) (1 : Fin 2) ≫ halfMovePath a t :=
  (comp_inertTo_pairMap (𝟙 A) (halfMove a t) (hits_id A) (hits_unmarked _)).2

end FactorizationHomology.Bridge

end
