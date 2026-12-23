/-
The isomorphisms of empty discs beside a surface with a disc, and the two triangles.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.AssocCells

/-!
# The triangles of attachments

* `unitFirst`, `unitSecond`: an empty disc added beside a surface with a disc.
* `halfFirstCell`, `halfSecondCell`, `squeezeCell`: the values at the isotopies in one member.
* `leftTriangle_app`, `rightTriangle_app`: the two equations with the cell of associativity.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- The surface and a plane. -/
abbrev twoMembers : V.Frame :=
  Frame.two hM Γ.hasValue

/-- The components of `unitFirst`. -/
def unitFirstPart : ∀ j : Fin 3, twoMembers Γ hM ⟶ (threeMembers Γ hM).member j
  | 0 => Reading.proj ι (twoMembers Γ hM) 0
  | 1 => dropAll ι Γ.hasValue (twoMembers Γ hM) ≫ Γ.unit
  | 2 => Reading.proj ι (twoMembers Γ hM) 1

/-- The components of `unitSecond`. -/
def unitSecondPart : ∀ j : Fin 3, twoMembers Γ hM ⟶ (threeMembers Γ hM).member j
  | 0 => Reading.proj ι (twoMembers Γ hM) 0
  | 1 => Reading.proj ι (twoMembers Γ hM) 1
  | 2 => dropAll ι Γ.hasValue (twoMembers Γ hM) ≫ Γ.unit

theorem unitFirstHom_comp_inert (j : Fin 3) :
    unitFirstHom S ≫ (threeMembers Γ hM).inert j = (unitFirstPart Γ ι hM j).hom := by
  fin_cases j
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 0).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 1).symm)

theorem unitSecondHom_comp_inert (j : Fin 3) :
    unitSecondHom S ≫ (threeMembers Γ hM).inert j = (unitSecondPart Γ ι hM j).hom := by
  fin_cases j
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 0).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
        (inertHom_eq_pickHom (twoMembers Γ hM).fam.1 1).symm)
  · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

theorem index_unitFirstPart (i : Fin 2) (j : Fin 3) :
    OperadicNerve.Fam.Hom.index (unitFirstPart Γ ι hM j).hom i =
      if ![some (0 : Fin 3), some 2] i = some j then some 0 else none :=
  (congrArg (fun f => OperadicNerve.Fam.Hom.index f i)
    (unitFirstHom_comp_inert Γ ι hM j)).symm.trans <| by
      refine (congrArg (fun f => OperadicNerve.Fam.Hom.index
        (unitFirstHom S ≫ f) i) (inertHom_eq_pickHom (threeMembers Γ hM).fam.1 j)).trans ?_
      fin_cases i <;> fin_cases j <;> rfl

theorem index_unitSecondPart (i : Fin 2) (j : Fin 3) :
    OperadicNerve.Fam.Hom.index (unitSecondPart Γ ι hM j).hom i =
      if ![some (0 : Fin 3), some 1] i = some j then some 0 else none :=
  (congrArg (fun f => OperadicNerve.Fam.Hom.index f i)
    (unitSecondHom_comp_inert Γ ι hM j)).symm.trans <| by
      refine (congrArg (fun f => OperadicNerve.Fam.Hom.index
        (unitSecondHom S ≫ f) i) (inertHom_eq_pickHom (threeMembers Γ hM).fam.1 j)).trans ?_
      fin_cases i <;> fin_cases j <;> rfl

/-- An empty disc added before the disc. -/
def unitFirst : twoMembers Γ hM ⟶ threeMembers Γ hM :=
  Reading.lift (ι := ι) (unitFirstHom S)
    (tupleCats (X := (twoMembers Γ hM).cats) (Y := (threeMembers Γ hM).cats)
      ![some (0 : Fin 3), some 2] (fun j => (unitFirstPart Γ ι hM j).read)
      fun i j => (Reading.index_read (unitFirstPart Γ ι hM j) i).trans
        (index_unitFirstPart Γ ι hM i j))
    (unitFirstPart Γ ι hM) (unitFirstHom_comp_inert Γ ι hM) fun _ => tupleCats_comp_proj _ _ _ _

theorem unitFirst_proj (j : Fin 3) :
    unitFirst Γ ι hM ≫ Reading.proj ι (threeMembers Γ hM) j = unitFirstPart Γ ι hM j := by
  exact Reading.lift_proj (ι := ι) (G := threeMembers Γ hM) _ _ (unitFirstPart Γ ι hM) _ _ j

/-- An empty disc added after the disc. -/
def unitSecond : twoMembers Γ hM ⟶ threeMembers Γ hM :=
  Reading.lift (ι := ι) (unitSecondHom S)
    (tupleCats (X := (twoMembers Γ hM).cats) (Y := (threeMembers Γ hM).cats)
      ![some (0 : Fin 3), some 1] (fun j => (unitSecondPart Γ ι hM j).read)
      fun i j => (Reading.index_read (unitSecondPart Γ ι hM j) i).trans
        (index_unitSecondPart Γ ι hM i j))
    (unitSecondPart Γ ι hM) (unitSecondHom_comp_inert Γ ι hM)
    fun _ => tupleCats_comp_proj _ _ _ _

theorem unitSecond_proj (j : Fin 3) :
    unitSecond Γ ι hM ≫ Reading.proj ι (threeMembers Γ hM) j = unitSecondPart Γ ι hM j := by
  exact Reading.lift_proj (ι := ι) (G := threeMembers Γ hM) _ _ (unitSecondPart Γ ι hM) _ _ j

theorem unitFirst_forgetTwo :
    unitFirst Γ ι hM ≫ forgetTwo ι Γ.hasValue hM =
      Reading.proj ι (twoMembers Γ hM) 1 ≫ Γ.unitLeft ι := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_0 ι Γ.hasValue hM)).trans
      (unitFirst_proj Γ ι hM 1)).trans
      (((congrArg (_ ≫ ·) (Γ.unitLeft_proj_zero ι)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ Γ.unit) (hom_ext_planesZero ι _ _))).symm
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_1 ι Γ.hasValue hM)).trans
      (unitFirst_proj Γ ι hM 2)).trans
      ((congrArg (_ ≫ ·) (Γ.unitLeft_proj_one ι)).trans (Category.comp_id _)).symm

theorem unitSecond_forgetTwo :
    unitSecond Γ ι hM ≫ forgetTwo ι Γ.hasValue hM =
      Reading.proj ι (twoMembers Γ hM) 1 ≫ Γ.unitRight ι := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_0 ι Γ.hasValue hM)).trans
      (unitSecond_proj Γ ι hM 1)).trans
      ((congrArg (_ ≫ ·) (Γ.unitRight_proj_zero ι)).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) (forgetTwo_proj_1 ι Γ.hasValue hM)).trans
      (unitSecond_proj Γ ι hM 2)).trans
      (((congrArg (_ ≫ ·) (Γ.unitRight_proj_one ι)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ Γ.unit) (hom_ext_planesZero ι _ _))).symm

theorem unitFirst_firstTwoMembers :
    unitFirst Γ ι hM ≫ firstTwoMembers ι Γ.hasValue hM =
      Reading.proj ι (twoMembers Γ hM) 0 ≫ attachUnit Γ ι hM := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  fin_cases j
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_0 ι Γ.hasValue hM)).trans
      (unitFirst_proj Γ ι hM 0)).trans
      ((congrArg (_ ≫ ·) (attachUnit_proj_zero Γ ι hM)).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) (firstTwoMembers_proj_1 ι Γ.hasValue hM)).trans
      (unitFirst_proj Γ ι hM 1)).trans
      (((congrArg (_ ≫ ·) (attachUnit_proj_one Γ ι hM)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ Γ.unit) (hom_ext_planesZero ι _ _))).symm

theorem unitSecond_firstTwoMembers :
    unitSecond Γ ι hM ≫ firstTwoMembers ι Γ.hasValue hM = 𝟙 _ := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.id_comp]
  fin_cases j
  · exact (congrArg (_ ≫ ·) (firstTwoMembers_proj_0 ι Γ.hasValue hM)).trans
      (unitSecond_proj Γ ι hM 0)
  · exact (congrArg (_ ≫ ·) (firstTwoMembers_proj_1 ι Γ.hasValue hM)).trans
      (unitSecond_proj Γ ι hM 1)

theorem unitSecond_attachLeft :
    unitSecond Γ ι hM ≫ attachLeft Γ ι hM hc = attach Γ hM hc ≫ attachUnit Γ ι hM := by
  refine Reading.hom_ext (ι := ι) fun j => ?_
  rw [Category.assoc, Category.assoc]
  fin_cases j
  · exact (((congrArg (_ ≫ ·) (attachLeft_proj_zero Γ ι hM hc)).trans
      (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ attach Γ hM hc) (unitSecond_firstTwoMembers Γ ι hM)).trans
        (Category.id_comp _))).trans
      ((congrArg (_ ≫ ·) (attachUnit_proj_zero Γ ι hM)).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) (attachLeft_proj_one Γ ι hM hc)).trans
      (unitSecond_proj Γ ι hM 2)).trans
      (((congrArg (_ ≫ ·) (attachUnit_proj_one Γ ι hM)).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ Γ.unit) (hom_ext_planesZero ι _ _))).symm

open IncreasingMap Mfld2Op Surface in
/-- A plane shrunk beside a surface to the half where a second disc goes, as a path. -/
def halfFirstPath (S : Surface.{w + 1} false) :
    Path (𝟙 (withDisk S)) (unitFirstHom S ≫ Mfld2Op.attachMulHom S) where
  toFun := halfBesideHom S exp
  continuous_toFun := continuous_halfBesideHom S exp
  source' := Subtype.ext (funext fun i => by
    fin_cases i
    · rfl
    · exact sigmaComponent_congr
        ((congrArg (fun a => planeProd a IncreasingMap.id) (mix_zero _ _)).trans planeProd_id))
  target' := Subtype.ext (funext fun i => by
    fin_cases i
    · exact sigmaComponent_congr (Category.id_comp _).symm
    · exact sigmaComponent_congr
        ((congrArg (fun a => planeProd a IncreasingMap.id) (mix_one _ _)).trans
          (Category.id_comp _).symm))

open IncreasingMap Mfld2Op Surface in
/-- A plane shrunk beside a surface to the half where a first disc goes, as a path. -/
def halfSecondPath (S : Surface.{w + 1} false) :
    Path (𝟙 (withDisk S)) (unitSecondHom S ≫ Mfld2Op.attachMulHom S) where
  toFun := halfBesideHom S negExp
  continuous_toFun := continuous_halfBesideHom S negExp
  source' := Subtype.ext (funext fun i => by
    fin_cases i
    · rfl
    · exact sigmaComponent_congr
        ((congrArg (fun a => planeProd a IncreasingMap.id) (mix_zero _ _)).trans planeProd_id))
  target' := Subtype.ext (funext fun i => by
    fin_cases i
    · exact sigmaComponent_congr (Category.id_comp _).symm
    · exact sigmaComponent_congr
        ((congrArg (fun a => planeProd a IncreasingMap.id) (mix_one _ _)).trans
          (Category.id_comp _).symm))

open IncreasingMap Mfld2Op Surface in
/-- A surface squeezed beside a plane, as a path. -/
def squeezePath :
    Path (𝟙 (withDisk S)) (unitFirstHom S ≫ Mfld2Op.attachLeftHom c hc) where
  toFun := squeezeBesideHom c hc
  continuous_toFun := continuous_squeezeBesideHom c hc
  source' := Subtype.ext (funext fun i => by
    fin_cases i
    · exact sigmaComponent_congr ((push_congr c hc (mix_zero _ _)
        (fixesNonpos_id.mix fixesNonpos_squeeze 0) fixesNonpos_id).trans (push_id c hc))
    · rfl)
  target' := Subtype.ext (funext fun i => by
    fin_cases i
    · exact sigmaComponent_congr ((push_congr c hc (mix_one _ _)
        (fixesNonpos_id.mix fixesNonpos_squeeze 1) fixesNonpos_squeeze).trans
          (Category.id_comp _).symm)
    · exact sigmaComponent_congr (Category.id_comp _).symm)

/-- The value at a plane shrunk beside the surface to the second half. -/
def halfFirstCell : (𝟙 (twoMembers Γ hM) : twoMembers Γ hM ⟶ twoMembers Γ hM).read ⟶
    (unitFirst Γ ι hM ≫ attachMul Γ ι hM).read :=
  Reading.cell (𝟙 (twoMembers Γ hM)) (unitFirst Γ ι hM ≫ attachMul Γ ι hM)
    (Path.Homotopic.Quotient.mk (halfFirstPath S))

/-- The value at a plane shrunk beside the surface to the first half. -/
def halfSecondCell : (𝟙 (twoMembers Γ hM) : twoMembers Γ hM ⟶ twoMembers Γ hM).read ⟶
    (unitSecond Γ ι hM ≫ attachMul Γ ι hM).read :=
  Reading.cell (𝟙 (twoMembers Γ hM)) (unitSecond Γ ι hM ≫ attachMul Γ ι hM)
    (Path.Homotopic.Quotient.mk (halfSecondPath S))

/-- The value at the surface squeezed beside a plane. -/
def squeezeCell : (𝟙 (twoMembers Γ hM) : twoMembers Γ hM ⟶ twoMembers Γ hM).read ⟶
    (unitFirst Γ ι hM ≫ attachLeft Γ ι hM hc).read :=
  Reading.cell (𝟙 (twoMembers Γ hM)) (unitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
    (Path.Homotopic.Quotient.mk (squeezePath hc))

theorem whiskerLeft_assocCell₂ (u : twoMembers Γ hM ⟶ threeMembers Γ hM)
    (m : PushData 2 → PushData 1) (hm : Continuous m)
    (hu : ∀ d, u.hom ≫ pushHomTwo c hc d = pushHomOne c hc (m d)) :
    whiskerLeft u.read (assocCell Γ ι hM hc) =
      Reading.pushCell (F := twoMembers Γ hM) (G := Frame.one hM) (Φ := pushHomOne c hc)
        (continuous_pushHomOne c hc) (r := u ≫ mulThenAttach Γ ι hM hc)
        (r' := u ≫ attachTwice Γ ι hM hc) (d := m (PushData.attachMix 0))
        (d' := m (PushData.attachMix 1))
        ((congrArg (u.hom ≫ ·) (Mfld2Op.attachAssocPath c hc).source.symm).trans
          (hu (PushData.attachMix 0)))
        ((congrArg (u.hom ≫ ·) (Mfld2Op.attachAssocPath c hc).target.symm).trans
          (hu (PushData.attachMix 1))) := by
  rw [assocCell, ← Reading.cell_whiskerLeft]
  unfold Reading.pushCell
  exact congrArg (Reading.cell _ _)
    (mk_eq_pushClass _ _ _ (((Path.refl u.hom).prod (Mfld2Op.attachAssocPath c hc)).map _)
      (PushData.attachMixPath.map hm) fun t => hu (PushData.attachMix t))

theorem whiskerRight_pushCell {r r' : twoMembers Γ hM ⟶ twoMembers Γ hM} (p : Path r.hom r'.hom)
    {d d' : PushData 1} (φ : Path d d')
    (hp : ∀ t, p t ≫ Mfld2Op.attachHom c hc = pushHomOne c hc (φ t)) :
    whiskerRight (Reading.cell r r' (Path.Homotopic.Quotient.mk p)) (attach Γ hM hc).read =
      Reading.pushCell (F := twoMembers Γ hM) (G := Frame.one hM) (Φ := pushHomOne c hc)
        (continuous_pushHomOne c hc) (r := r ≫ attach Γ hM hc) (r' := r' ≫ attach Γ hM hc)
        (d := d) (d' := d')
        (((congrArg (· ≫ Mfld2Op.attachHom c hc) p.source.symm).trans (hp 0)).trans
          (congrArg (pushHomOne c hc) φ.source))
        (((congrArg (· ≫ Mfld2Op.attachHom c hc) p.target.symm).trans (hp 1)).trans
          (congrArg (pushHomOne c hc) φ.target)) := by
  rw [← Reading.cell_whiskerRight]
  unfold Reading.pushCell
  exact congrArg (Reading.cell _ _)
    (mk_eq_pushClass _ _ _ ((p.prod (Path.refl (Mfld2Op.attachHom c hc))).map _) φ hp)

/-- The triangle with an empty disc before the disc. -/
theorem leftTriangle_app (x : (twoMembers Γ hM).cats.total)
    (h₁ : (unitFirst Γ ι hM ≫ attachMul Γ ι hM) ≫ attach Γ hM hc =
      unitFirst Γ ι hM ≫ mulThenAttach Γ ι hM hc := Category.assoc _ _ _)
    (h₂ : (unitFirst Γ ι hM ≫ attachLeft Γ ι hM hc) ≫ attach Γ hM hc =
      unitFirst Γ ι hM ≫ attachTwice Γ ι hM hc := Category.assoc _ _ _) :
    cellApp (whiskerRight (halfFirstCell Γ ι hM) (attach Γ hM hc).read) x ≫
        eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₁) ≫
          cellApp (whiskerLeft (unitFirst Γ ι hM).read (assocCell Γ ι hM hc)) x =
      cellApp (whiskerRight (squeezeCell Γ ι hM hc) (attach Γ hM hc).read) x ≫
        eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₂) := by
  rw [whiskerLeft_assocCell₂ Γ ι hM hc (unitFirst Γ ι hM) PushData.dropFirst
      PushData.continuous_dropFirst fun d => unitFirstHom_comp_pushHomTwo c hc d,
    show whiskerRight (halfFirstCell Γ ι hM) (attach Γ hM hc).read = _ from
      whiskerRight_pushCell Γ hM hc (r := 𝟙 _) (r' := unitFirst Γ ι hM ≫ attachMul Γ ι hM)
        (halfFirstPath S) (PushData.halfMixPath IncreasingMap.exp) fun t =>
          halfBesideHom_comp_attachHom c hc _ t,
    show whiskerRight (squeezeCell Γ ι hM hc) (attach Γ hM hc).read = _ from
      whiskerRight_pushCell Γ hM hc (r := 𝟙 _) (r' := unitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
        (squeezePath hc) PushData.squeezeThenAttachPath fun t =>
          squeezeBesideHom_comp_attachHom c hc t]
  refine (Reading.cellApp_pushCell_trans _ h₁ PushData.halfMix_one_exp _ _ _ _ x).trans ?_
  exact (Reading.cellApp_pushCell_congr _ rfl h₂.symm (PushData.squeezeThenAttach_zero _).symm
    PushData.squeezeThenAttach_one.symm _ _ _ _ x).trans (Category.id_comp _)

/-- The triangle with an empty disc after the disc. -/
theorem rightTriangle_app (x : (twoMembers Γ hM).cats.total)
    (h₁ : (unitSecond Γ ι hM ≫ attachMul Γ ι hM) ≫ attach Γ hM hc =
      unitSecond Γ ι hM ≫ mulThenAttach Γ ι hM hc := Category.assoc _ _ _)
    (h₀ : 𝟙 (twoMembers Γ hM) ≫ attach Γ hM hc = attach Γ hM hc ≫ 𝟙 (Frame.one hM) :=
      (Category.id_comp _).trans (Category.comp_id _).symm)
    (h₂ : attach Γ hM hc ≫ attachUnit Γ ι hM ≫ attach Γ hM hc =
      unitSecond Γ ι hM ≫ attachTwice Γ ι hM hc :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ attach Γ hM hc) (unitSecond_attachLeft Γ ι hM hc).symm)).trans
            (Category.assoc _ _ _)) :
    cellApp (whiskerRight (halfSecondCell Γ ι hM) (attach Γ hM hc).read) x ≫
        eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₁) ≫
          cellApp (whiskerLeft (unitSecond Γ ι hM).read (assocCell Γ ι hM hc)) x =
      eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₀) ≫
        cellApp (whiskerLeft (attach Γ hM hc).read (unitCell Γ ι hM hc)) x ≫
          eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₂) := by
  rw [whiskerLeft_assocCell₂ Γ ι hM hc (unitSecond Γ ι hM) PushData.dropSecond
      PushData.continuous_dropSecond fun d => unitSecondHom_comp_pushHomTwo c hc d,
    show whiskerRight (halfSecondCell Γ ι hM) (attach Γ hM hc).read = _ from
      whiskerRight_pushCell Γ hM hc (r := 𝟙 _) (r' := unitSecond Γ ι hM ≫ attachMul Γ ι hM)
        (halfSecondPath S) (PushData.halfMixPath IncreasingMap.negExp) fun t =>
          halfBesideHom_comp_attachHom c hc _ t]
  refine (Reading.cellApp_pushCell_trans _ h₁ PushData.halfMix_one_negExp _ _ _ _ x).trans ?_
  have e : whiskerLeft (attach Γ hM hc).read (unitCell Γ ι hM hc) =
      Reading.pushCell (F := twoMembers Γ hM) (G := Frame.one hM) (Φ := pushHomOne c hc)
        (continuous_pushHomOne c hc) (r := attach Γ hM hc ≫ 𝟙 (Frame.one hM))
        (r' := attach Γ hM hc ≫ attachUnit Γ ι hM ≫ attach Γ hM hc)
        (d := PushData.attachThenSqueeze 0) (d' := PushData.attachThenSqueeze 1)
        ((congrArg (Mfld2Op.attachHom c hc ≫ ·) (Mfld2Op.attachUnitPath c hc).source.symm).trans
          (attachHom_comp_attachUnitPath c hc 0))
        ((congrArg (Mfld2Op.attachHom c hc ≫ ·) (Mfld2Op.attachUnitPath c hc).target.symm).trans
          (attachHom_comp_attachUnitPath c hc 1)) := by
    rw [unitCell, ← Reading.cell_whiskerLeft]
    unfold Reading.pushCell
    exact congrArg (Reading.cell _ _)
      (mk_eq_pushClass _ _ _
        (((Path.refl (Mfld2Op.attachHom c hc)).prod (Mfld2Op.attachUnitPath c hc)).map _)
        PushData.attachThenSqueezePath fun t => attachHom_comp_attachUnitPath c hc t)
  rw [e]
  exact Reading.cellApp_pushCell_congr _ h₀ h₂.symm (PushData.attachThenSqueeze_zero _).symm
    PushData.attachThenSqueeze_one.symm _ _ _ _ x

end FamPseudo

end FactorizationHomology.Bridge

end
