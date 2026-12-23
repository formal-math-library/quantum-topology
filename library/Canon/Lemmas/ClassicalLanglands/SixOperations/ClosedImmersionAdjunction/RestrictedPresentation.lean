import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTopDegree

/-!
# Presentations and regular sequences on an open

A presentation of a bimodule by commuting sections, regular on the right, restricts to an open
`D`, and the germs of a restricted module form a regular sequence under the restricted sections
where those of the module do. This lets presentations with a number of sections constant only on
the parts of a disjoint cover be used part by part.

## Main results

* `SheafRightQuotient.IsPresentedBy.restrictOpen`.
* `SheafRightQuotient.isLocallyRightRegular_restrictElts`.
* `SheafRightQuotient.isStalkRegular_restrictModules`,
  `SheafRightQuotient.isStalkCoregular_restrictModules`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient
open DerivedTensor (stalkDesc stalkDesc_germ moduleGerm)

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (D : Opens X)
  {U : Opens X} {d : ℕ} (a : Fin d → R.obj.obj (op U))

/-- The trace of `U` on `D`. -/
abbrev traceOpen (U : Opens X) : Opens ((Opens.toTopCat X).obj D) :=
  (Opens.map D.inclusion').obj U

/-- The restrictions of sections to an open. -/
abbrev restrictElts : Fin d → (restrictSheafRing D R).obj.obj (op (traceOpen D U)) :=
  resElts R a (openImage_obj_map_le D U)

theorem commute_restrictElts (hc : ∀ i i', Commute (a i) (a i')) (i i' : Fin d) :
    Commute (restrictElts D a i) (restrictElts D a i') :=
  (hc i i').map (resRing R (openImage_obj_map_le D U))

/-- Restricting further is restricting in `X`. -/
theorem resElts_restrictElts {W : Opens ((Opens.toTopCat X).obj D)} (hW : W ≤ traceOpen D U) :
    resElts (restrictSheafRing D R) (restrictElts D a) hW =
      resElts R a ((openImage_le_iff D).2 hW) :=
  funext fun l => resRing_resRing R (openImage_obj_map_le D U) ((openImage D).map (homOfLE hW)).le
    (a l)

/-- An open of `X` inside the image of one of `D` is the image of one. -/
theorem exists_trace_eq {W : Opens ((Opens.toTopCat X).obj D)} {W' : Opens X}
    (h : W' ≤ (openImage D).obj W) :
    (openImage D).obj (traceOpen D W') = W' ∧ traceOpen D W' ≤ W := by
  refine ⟨le_antisymm (openImage_obj_map_le D W') fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, -, rfl⟩ := h hy
    exact ⟨z, hy, rfl⟩
  · obtain ⟨z, hz, hzy⟩ := h hy
    exact D.isOpenEmbedding.injective hzy ▸ hz

/-- Membership in the left ideals is kept by restriction. -/
theorem resRing_mem_leftIdeal {V W : Opens X} (hV : V ≤ U) (h : W ≤ V) {j : ℕ}
    {r : R.obj.obj (op V)} (hr : r ∈ leftIdeal (resElts R a hV) j) :
    resRing R h r ∈ leftIdeal (resElts R a (h.trans hV)) j :=
  leftIdeal_le_comap R a j hV h hr

/-- Regularity on the right restricts. -/
theorem isLocallyRightRegular_restrictElts (h : IsLocallyRightRegular R a) :
    IsLocallyRightRegular (restrictSheafRing D R) (restrictElts D a) := fun i V hV r hr y hy => by
  rw [resElts_restrictElts D a hV] at hr
  obtain ⟨W, hWV, hyW, hW⟩ := h i ((openImage_le_iff D).2 hV) r hr y.1 ⟨y, hy, rfl⟩
  obtain ⟨e, hle⟩ := exists_trace_eq D hWV
  refine ⟨traceOpen D W, hle, hyW, ?_⟩
  rw [resElts_restrictElts D a (hle.trans hV)]
  have key : ∀ (W' : Opens X) (_ : W' = W) (h' : W' ≤ (openImage D).obj V),
      resRing R h' r ∈ leftIdeal (resElts R a (h'.trans ((openImage_le_iff D).2 hV))) i := by
    rintro _ rfl _
    exact hW
  exact key _ e ((openImage D).map (homOfLE hle)).le

variable {a} {T : RelativeBimodule (𝟙 X) R.obj R'.obj} {e : T.carrier.obj (op U)}

/-- A presentation restricts. -/
theorem IsPresentedBy.restrictOpen (hT : IsPresentedBy T e a) :
    IsPresentedBy (T.restrictSheafOpen (id_comp_inclusion' D))
      (T.res (homOfLE (openImage_obj_map_le D U)) e) (restrictElts D a) where
  killed l :=
    (bimoduleRes_smul (T := T) (openImage_obj_map_le D U) (a l) e).symm.trans
      ((congrArg _ (hT.killed l)).trans (map_zero _))
  generates {W} hW t y hy := by
    let t' : T.carrier.obj (op ((openImage D).obj W)) := t
    obtain ⟨W', h, hyW', r, hr⟩ :=
      hT.generates ((openImage_le_iff D).2 hW) t' y.1 ⟨y, hy, rfl⟩
    obtain ⟨-, hle⟩ := exists_trace_eq D h
    refine ⟨traceOpen D W', hle, hyW', resRing R (openImage_obj_map_le D W') r, ?_⟩
    have hr' := congrArg (T.res (homOfLE (openImage_obj_map_le D W'))) hr
    rw [bimoduleRes_smul, bimoduleRes_res, bimoduleRes_res] at hr'
    refine Eq.trans ?_ hr'
    exact congrArg (fun z : T.carrier.obj (op ((openImage D).obj (traceOpen D W'))) =>
        resRing R (openImage_obj_map_le D W') r • z)
      (bimoduleRes_res (openImage_obj_map_le D U)
        ((openImage D).map (homOfLE (hle.trans hW))).le e)
  relations {W} hW r hr y hy := by
    let r' : R.obj.obj (op ((openImage D).obj W)) := r
    have hr' : r' • T.res (homOfLE ((openImage_le_iff D).2 hW)) e = 0 :=
      (congrArg (r' • ·) (bimoduleRes_res (openImage_obj_map_le D U)
        ((openImage D).map (homOfLE hW)).le e).symm).trans hr
    obtain ⟨W', h, hyW', hr''⟩ := hT.relations ((openImage_le_iff D).2 hW) r' hr' y.1 ⟨y, hy, rfl⟩
    obtain ⟨-, hle⟩ := exists_trace_eq D h
    refine ⟨traceOpen D W', hle, hyW', ?_⟩
    have hmem := resRing_mem_leftIdeal a (h.trans ((openImage_le_iff D).2 hW))
      (openImage_obj_map_le D W') hr''
    rw [resRing_resRing] at hmem
    rw [resElts_restrictElts D a (hle.trans hW)]
    exact hmem

section Stalk

variable (N : SheafOfModules.{u} R) (y : (Opens.toTopCat X).obj D)

/-- A germ on `D` as one in `X`. -/
def restrictStalkHom : (stalkAb (restrictSheafRing D R) y).obj ((restrictModules D R).obj N) →+
    (stalkAb R y.1).obj N :=
  stalkDesc (P := ((restrictModules D R).obj N).val.presheaf)
    (fun W hy => stalkGerm N ((openImage D).obj W) y.1 ⟨y, hy, rfl⟩)
    fun _ _ _ hy' h s => TopCat.Presheaf.germ_res_apply N.val.presheaf
      ((openImage D).map (homOfLE h)) y.1 ⟨y, hy', rfl⟩ s

theorem restrictStalkHom_germ {W : Opens ((Opens.toTopCat X).obj D)} (hy : y ∈ W)
    (s : N.val.obj (op ((openImage D).obj W))) :
    restrictStalkHom D N y (stalkGerm ((restrictModules D R).obj N) W y hy s) =
      stalkGerm N ((openImage D).obj W) y.1 ⟨y, hy, rfl⟩ s :=
  stalkDesc_germ (P := ((restrictModules D R).obj N).val.presheaf) _ _ W hy s

theorem bijective_restrictStalkHom : Function.Bijective (restrictStalkHom D N y) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨W, hy, s, rfl⟩ := exists_stalkGerm_eq t
    rw [restrictStalkHom_germ D N y hy s] at ht
    have hmem : y.1 ∈ (openImage D).obj W := ⟨y, hy, rfl⟩
    obtain ⟨W', hyW', i, j, h⟩ := TopCat.Presheaf.germ_eq N.val.presheaf y.1 hmem hmem s 0
      (ht.trans (map_zero _).symm)
    obtain ⟨he, hle⟩ := exists_trace_eq D i.le
    refine (TopCat.Presheaf.germ_res_apply ((restrictModules D R).obj N).val.presheaf
      (homOfLE hle) y hyW' s).symm.trans ?_
    refine (congrArg _ ?_).trans (map_zero _)
    change N.val.presheaf.map _ s = 0
    have h' := congrArg (N.val.presheaf.map (homOfLE (openImage_obj_map_le D W')).op) h
    rw [map_zero, map_zero] at h'
    exact (ConcreteCategory.congr_hom (congrArg N.val.presheaf.map (Subsingleton.elim _ _)) s).trans
      ((ConcreteCategory.congr_hom (N.val.presheaf.map_comp i.op
        (homOfLE (openImage_obj_map_le D W')).op) s).trans h')
  · obtain ⟨W, hy, s, rfl⟩ := exists_stalkGerm_eq t
    exact ⟨stalkGerm ((restrictModules D R).obj N) (traceOpen D W) y hy
      (N.val.presheaf.map (homOfLE (openImage_obj_map_le D W)).op s),
      (restrictStalkHom_germ D N y _ _).trans
        (TopCat.Presheaf.germ_res_apply N.val.presheaf _ y.1 _ s)⟩

variable {y} (hy : y.1 ∈ U)

theorem restrictStalkHom_stalkSMul (l : Fin d)
    (t : (stalkAb (restrictSheafRing D R) y).obj ((restrictModules D R).obj N)) :
    restrictStalkHom D N y (stalkSMul (restrictSheafRing D R) (restrictElts D a)
        (show y ∈ traceOpen D U from hy) ((restrictModules D R).obj N) l t) =
      stalkSMul R a hy N l (restrictStalkHom D N y t) := by
  obtain ⟨W, hW, hyW, s, rfl⟩ := exists_germ_le (restrictSheafRing D R)
    (show y ∈ traceOpen D U from hy) _ t
  let s' : N.val.obj (op ((openImage D).obj W)) := s
  refine (congrArg _ (stalkSMul_germ (restrictSheafRing D R) _ _ _ l hW hyW s)).trans ?_
  refine (restrictStalkHom_germ D N y hyW _).trans ?_
  refine Eq.trans ?_ ((congrArg _ (restrictStalkHom_germ D N y hyW s)).trans
    (stalkSMul_germ R a hy N l ((openImage_le_iff D).2 hW) _ s')).symm
  exact congrArg _ (congrArg (fun r : R.obj.obj (op ((openImage D).obj W)) => r • s')
    (congrFun (resElts_restrictElts D a hW) l))

theorem map_iSup_range_restrictElts (j : ℕ) :
    (⨆ l : {l : Fin d // l.1 < j}, (stalkSMul (restrictSheafRing D R) (restrictElts D a)
        (show y ∈ traceOpen D U from hy) ((restrictModules D R).obj N) l).range).map
        (restrictStalkHom D N y) =
      ⨆ l : {l : Fin d // l.1 < j}, (stalkSMul R a hy N l).range := by
  rw [AddSubgroup.map_iSup]
  refine iSup_congr fun l => ?_
  rw [AddMonoidHom.map_range]
  ext m
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨restrictStalkHom D N y t, (restrictStalkHom_stalkSMul (a := a) D N hy l.1 t).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := (bijective_restrictStalkHom D N y).2 t
    exact ⟨t, restrictStalkHom_stalkSMul (a := a) D N hy l.1 t⟩

/-- Regularity on a stalk restricts. -/
theorem isStalkRegular_restrictModules (h : IsStalkRegular R a hy N) :
    IsStalkRegular (restrictSheafRing D R) (restrictElts D a)
      (show y ∈ traceOpen D U from hy) ((restrictModules D R).obj N) := fun i t ht => by
  have h' := h i (restrictStalkHom D N y t) (by
    rw [← restrictStalkHom_stalkSMul D N hy i t, ← map_iSup_range_restrictElts D N hy]
    exact ⟨_, ht, rfl⟩)
  rw [← map_iSup_range_restrictElts D N hy] at h'
  obtain ⟨s, hs, hst⟩ := h'
  exact (bijective_restrictStalkHom D N y).1 hst ▸ hs

/-- Killed germs correspond. -/
theorem restrictStalkHom_mem_killedStalk {j : ℕ}
    (t : (stalkAb (restrictSheafRing D R) y).obj ((restrictModules D R).obj N)) :
    restrictStalkHom D N y t ∈ killedStalk R a hy N j ↔
      t ∈ killedStalk (restrictSheafRing D R) (restrictElts D a)
        (show y ∈ traceOpen D U from hy) ((restrictModules D R).obj N) j := by
  rw [mem_killedStalk, mem_killedStalk]
  refine forall₂_congr fun l _ => ?_
  rw [← restrictStalkHom_stalkSMul D N hy l t]
  exact ⟨fun h => (bijective_restrictStalkHom D N y).1 (h.trans (map_zero _).symm),
    fun h => (congrArg _ h).trans (map_zero _)⟩

/-- Coregularity on a stalk restricts. -/
theorem isStalkCoregular_restrictModules (h : IsStalkCoregular R a hy N) :
    IsStalkCoregular (restrictSheafRing D R) (restrictElts D a)
      (show y ∈ traceOpen D U from hy) ((restrictModules D R).obj N) := fun i t ht => by
  obtain ⟨s, hs, hst⟩ := h i _ ((restrictStalkHom_mem_killedStalk D N hy t).2 ht)
  obtain ⟨s, rfl⟩ := (bijective_restrictStalkHom D N y).2 s
  exact ⟨s, (restrictStalkHom_mem_killedStalk D N hy s).1 hs, (bijective_restrictStalkHom D N y).1
    ((restrictStalkHom_stalkSMul D N hy i s).trans hst)⟩

end Stalk

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
