/-
Discs attached beside a further member of a family of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueLayers
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GluePaths

/-!
# Attachments beside a further member

The gluings at the puncture and at the marked point of a surface of the punctured plane are put
beside a third member of a family, continuously in their data, and the isotopies from the glued to
the attached discs with them.

* `FactorizationHomology.Bridge.discBeside`: an embedding between two other members.
* `outBeside`, `inBeside`: the two sides of gluing with a further member.
* `insBeside`, `dotBeside`: the attachments; `insBesidePath`, `dotBesidePath`: the isotopies.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

variable {A B C A' B' C' : MarkedPointSurface.{u}} {D D' : Surface.{u} false}
  {T : Type*} [TopologicalSpace T]

theorem continuous_joinFirst (f : T → (A ⟶ A')) (g : T → (B ⟶ A')) (h : T → (C ⟶ C'))
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (f t)))
      (range (MarkedPointSurface.forget.map (g t))))
    (hc₁ : ∀ t, ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map (f t)) ∨
      q ∈ range (MarkedPointSurface.forget.map (g t)))
    (hc₂ : ∀ t, ∀ q ∈ C'.marks, q ∈ range (MarkedPointSurface.forget.map (h t))) :
    Continuous fun t => joinFirst (f t) (g t) (h t) (hd t) (hc₁ t) (hc₂ t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedTriple A B C).fam)
    (Y := (markedPair A' C').fam) ![0, 0, 1] (fun t => joinFirstComponent (f t) (g t) (h t))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Fam.sigma_mk_ne ((hd t).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩),
      Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
      Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _]
  · fin_cases i
    exacts [hf, hg, hh]

theorem continuous_joinLast (f : T → (A ⟶ A')) (g : T → (B ⟶ B')) (h : T → (C ⟶ B'))
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ t, Disjoint (range (MarkedPointSurface.forget.map (g t)))
      (range (MarkedPointSurface.forget.map (h t))))
    (hc₁ : ∀ t, ∀ q ∈ A'.marks, q ∈ range (MarkedPointSurface.forget.map (f t)))
    (hc₂ : ∀ t, ∀ q ∈ B'.marks, q ∈ range (MarkedPointSurface.forget.map (g t)) ∨
      q ∈ range (MarkedPointSurface.forget.map (h t))) :
    Continuous fun t => joinLast (f t) (g t) (h t) (hd t) (hc₁ t) (hc₂ t) := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedTriple A B C).fam)
    (Y := (markedPair A' B').fam) ![0, 1, 1] (fun t => joinLastComponent (f t) (g t) (h t))
    (fun _ _ => injective_markedForget_map _) (fun t i i' hii' x x' => ?_) fun i => ?_
  · rcases fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
      Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _,
      Fam.sigma_mk_ne ((hd t).ne_of_mem ⟨x, rfl⟩ ⟨x', rfl⟩)]
  · fin_cases i
    exacts [hf, hg, hh]

theorem pairInr_congr {i : Fin 3} {j : Fin 2}
    {f g : (markedTriple A B C).fam.2 i ⟶ (markedPair A' B').fam.2 j} (h : f.1 = g.1) :
    (Sum.inr ⟨j, f⟩ : Fam.Component (markedTriple A B C).fam (markedPair A' B').fam i) =
      Sum.inr ⟨j, g⟩ :=
  congrArg (fun f => (Sum.inr ⟨j, f⟩ :
    Fam.Component (markedTriple A B C).fam (markedPair A' B').fam i)) (Subtype.ext h)

/-- The components of an embedding between two members that stay. -/
def markedDiscBesideComponent (g : D ⟶ D') :
    ∀ i : Fin 3, (markedTriple A (unmarked D) C).fam.2 i ⟶
      (markedTriple A (unmarked D') C).fam.2 i
  | 0 => 𝟙 A
  | 1 => unmarkedFunctor.map g
  | 2 => 𝟙 C

/-- An embedding of surfaces without marks between two members that stay. -/
def discBeside (A C : MarkedPointSurface.{u}) (g : D ⟶ D') :
    markedTriple A (unmarked D) C ⟶ markedTriple A (unmarked D') C :=
  ⟨Fam.Hom.ofIndexed (X := (markedTriple A (unmarked D) C).fam)
      (Y := (markedTriple A (unmarked D') C).fam) id (markedDiscBesideComponent g)
      (fun _ => injective_markedForget_map _)
      fun _ _ hii' _ _ => Fam.sigma_mk_ne_of_fst hii'.ne _ _,
    fun j q hq => by
      fin_cases j
      exacts [⟨(0 : Fin 3), 𝟙 A, rfl, hits_id A q hq⟩, absurd hq (Finset.notMem_empty _),
        ⟨(2 : Fin 3), 𝟙 C, rfl, hits_id C q hq⟩]⟩

theorem continuous_discBeside (A C : MarkedPointSurface.{u}) :
    Continuous fun g : D ⟶ D' => discBeside A C g := by
  refine continuous_induced_rng.2 ?_
  refine Fam.Hom.continuous_ofIndexed (X := (markedTriple A (unmarked D) C).fam)
    (Y := (markedTriple A (unmarked D') C).fam) id (fun g => markedDiscBesideComponent g)
    (fun _ _ => injective_markedForget_map _)
    (fun _ _ _ hii' _ _ => Fam.sigma_mk_ne_of_fst hii'.ne _ _) fun i => ?_
  fin_cases i
  exacts [continuous_const, continuous_unmarkedFunctor_map _ _, continuous_const]

/-! ### Beside the marked point -/

/-- The marked plane and a separated surface of the punctured plane, after a member that stays. -/
def inBeside (A : MarkedPointSurface.{u}) (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g : D ⟶ puncturedPlane) (h : InSeparated f g) :
    markedTriple A (unmarked D) markedPlane ⟶ markedPair A markedPlane :=
  joinLast (𝟙 A) (discIn g) (markedEnd f hf0) (disjoint_markedEnd_discIn hf0 h).symm (hits_id A)
    fun _ hq => Or.inr ⟨ModelDisk.ofPlane 0, hf0.trans (Finset.mem_singleton.1 hq).symm⟩

theorem inBeside_congr {f f' : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    {g g' : D ⟶ puncturedPlane} (hf : f = f') (hg : g = g') (hf0 h hf0' h') :
    inBeside A f hf0 g h = inBeside A f' hf0' g' h' := by
  subst hf hg
  rfl

theorem continuous_inBeside (f : T → (Surface.plane.{u} false ⟶ Surface.plane.{u} false))
    (hfc : Continuous f)
    (hf0 : ∀ t, Hom.toContinuousMap (f t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g : T → (D ⟶ puncturedPlane)) (hgc : Continuous g) (h : ∀ t, InSeparated (f t) (g t)) :
    Continuous fun t => inBeside A (f t) (hf0 t) (g t) (h t) :=
  continuous_joinLast _ _ _ continuous_const
    (((Surface.continuous_comp false _ _ _).comp (hgc.prodMk continuous_const)).subtype_mk _)
    (hfc.subtype_mk _) _ _ _

theorem inSeparated_glueDiscIn (g : D ⟶ puncturedPlane.{u}) :
    InSeparated (planeRadial innerRadial extendsToOrigin_innerRadial)
      (g ≫ radialPunctured IncreasingMap.squeeze) := fun z x => by
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
  exact inSeparated_glueIn z _

/-- A surface of the punctured plane glued to the shrunk marked plane, after a member that
stays. -/
theorem discBeside_glueInBesideSurface (S' : Surface.{u} false) (g : D ⟶ puncturedPlane.{u}) :
    discBeside (unmarked S') markedPlane g ≫ glueInBesideSurface S' =
      inBeside (unmarked S') (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) (g ≫ radialPunctured IncreasingMap.squeeze)
        (inSeparated_glueDiscIn g) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact pairInr_congr (Category.id_comp _)
  · exact pairInr_congr (Category.assoc _ _ _).symm
  · exact pairInr_congr (Category.id_comp _)

/-- The disc attached at the end of the marked plane, after a member that stays. -/
def dotBeside (A : MarkedPointSurface.{u}) :
    markedTriple A (unmarked (Surface.plane.{u} false)) markedPlane ⟶ markedPair A markedPlane :=
  inBeside A (planeProd IncreasingMap.squeeze IncreasingMap.id)
    (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl) attachSector
    inSeparated_attachSector

/-- The first stage of the isotopy at the marked point, after a member that stays. -/
def dotPushBeside (A : MarkedPointSurface.{u}) : Path (dotBeside A) (inBeside A
    (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)) where
  toFun t := inBeside A (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial (IncreasingMap.mix t IncreasingMap.id innerRadial)
        (extendsToOrigin_id.mix extendsToOrigin_innerRadial t))
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze))
    (inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
      fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)
  continuous_toFun := continuous_inBeside _ ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_planeRadial_mix _ continuous_id _ _ extendsToOrigin_id
        extendsToOrigin_innerRadial))) _ _
    ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_radialPunctured _ (continuous_mix _ _)))) _
  source' := inBeside_congr (by simp [IncreasingMap.mix_zero, planeRadial_id])
    (by simp [IncreasingMap.mix_zero, radialPunctured_id]) _ _ _ _
  target' :=
    inBeside_congr (by simp [IncreasingMap.mix_one]) (by simp [IncreasingMap.mix_one]) _ _ _ _

/-- The second stage of the isotopy at the marked point, after a member that stays. -/
def dotSpreadBeside (A : MarkedPointSurface.{u}) : Path (inBeside A
    (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _))
    (inBeside A (planeRadial innerRadial extendsToOrigin_innerRadial)
      (toContinuousMap_planeRadial_zero _) (attachSector ≫ radialPunctured IncreasingMap.squeeze)
      (inSeparated_glueDiscIn attachSector)) where
  toFun t := inBeside A
    (planeProd (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (mix_squeeze_id_zero t) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  continuous_toFun := continuous_inBeside _ ((Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).prodMk
      continuous_const)) _ _ continuous_const _
  source' := inBeside_congr (by simp [IncreasingMap.mix_zero]) rfl _ _ _ _
  target' := inBeside_congr (by simp [IncreasingMap.mix_one, planeProd_id]) rfl _ _ _ _

/-- The isotopy from the glued disc east of the marked point to the attached one, after the
punctured surface. -/
def dotBesidePath (S' : Surface.{u} false) :
    Path (discBeside (unmarked S') markedPlane attachSector ≫ glueInBesideSurface S')
      (dotBeside (unmarked S')) :=
  (((dotPushBeside _).trans (dotSpreadBeside _)).symm).cast
    (discBeside_glueInBesideSurface S' attachSector) rfl

/-! ### Beside the puncture -/

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The pushed punctured surface and a separated surface of the punctured plane in it, before a
member that stays. -/
def outBeside (C : MarkedPointSurface.{u}) (d : RadialDepth) (g : D ⟶ puncturedPlane.{u})
    (h : OutSeparated d g) :
    markedTriple (unmarked S') (unmarked D) C ⟶ markedPair (unmarked S') C :=
  joinFirst (unmarkedFunctor.map (radialPush hr d)) (unmarkedFunctor.map (g ≫ punctureChart hr))
    (𝟙 C) (disjoint_radialPush_chart hr h) (fun _ hq => absurd hq (Finset.notMem_empty _))
    (hits_id C)

theorem outBeside_congr {d d' : RadialDepth} {g g' : D ⟶ puncturedPlane.{u}} (hd : d = d')
    (hg : g = g') (h h') : outBeside hr C d g h = outBeside hr C d' g' h' := by
  subst hd hg
  rfl

theorem continuous_outBeside (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (g : T → (D ⟶ puncturedPlane.{u})) (hg : Continuous g) (h : ∀ t, OutSeparated (d t) (g t)) :
    Continuous fun t => outBeside hr C (d t) (g t) (h t) :=
  continuous_joinFirst _ _ _
    ((continuous_unmarkedFunctor_map _ _).comp (continuous_radialPush hr d hd))
    ((continuous_unmarkedFunctor_map _ _).comp
      ((Surface.continuous_comp false _ _ _).comp (hg.prodMk continuous_const)))
    continuous_const _ _ _

/-- A surface of the punctured plane glued to the pushed punctured surface, before the marked
plane. -/
theorem discBeside_glueOutBesideMarked (g : D ⟶ puncturedPlane.{u}) :
    discBeside (unmarked S') markedPlane g ≫ glueOutBesideMarked hr =
      outBeside hr markedPlane (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        (g ≫ radialPunctured innerRadial) (outSeparated_radial _ squeeze_lt_innerRadial g) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact pairInr_congr (Category.id_comp _)
  · exact pairInr_congr (Category.assoc _ _ _).symm
  · exact pairInr_congr (Category.id_comp _)

/-- The disc attached along the collar of the puncture, before a member that stays. -/
def insBeside (C : MarkedPointSurface.{u}) :
    markedTriple (unmarked S') (unmarked (Surface.plane.{u} false)) C ⟶
      markedPair (unmarked S') C :=
  outBeside hr C (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze) westAttach (by
    have h := outSeparated_insPath.{u} 1
    simp only [RadialDepth.mix_one, IncreasingMap.mix_one, radialPunctured_id,
      Category.comp_id] at h
    exact h)

/-- The isotopy from the glued disc of the collar to the attached one, before the marked plane. -/
def insBesidePath : Path (discBeside (unmarked S') markedPlane westAttach ≫ glueOutBesideMarked hr)
    (insBeside hr markedPlane) where
  toFun t := outBeside hr markedPlane _ _ (outSeparated_insPath t)
  continuous_toFun := continuous_outBeside hr _ (RadialDepth.continuousOn_mix _ _) _
    ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_radialPunctured _ (continuous_mix _ _)))) _
  source' := (outBeside_congr hr (RadialDepth.mix_zero _ _) (by rw [IncreasingMap.mix_zero]) _
    _).trans (discBeside_glueOutBesideMarked hr westAttach).symm
  target' := outBeside_congr hr (RadialDepth.mix_one _ _)
    (by rw [IncreasingMap.mix_one, radialPunctured_id, Category.comp_id]) _ _

end FactorizationHomology.Bridge

end
