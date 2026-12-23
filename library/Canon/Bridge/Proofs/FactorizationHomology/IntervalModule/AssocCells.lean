/-
The isomorphisms that the isotopies of attachments give, and their pentagon.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PushUnits
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Words

/-!
# The pentagon of attachments

* `assocCell`, `unitCell`: the values at the isotopies of associativity and unit of attachments.
* `mulBesideCell`, `attachBesideCell`: the values at the isotopies in one member.
* `pentagon_app`: the equation among the five sides of the pentagon.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

namespace Reading

variable {F G : V.Frame}

variable {n : ℕ} {Φ : PushData n → (F.fam.1 ⟶ G.fam.1)} (hΦ : Continuous Φ)

/-- The cell between two readings of pushes. -/
def pushCell {r r' : F ⟶ G} {d d' : PushData n} (hf : r.hom = Φ d) (hg : r'.hom = Φ d') :
    r.read ⟶ r'.read :=
  cell r r' (pushClass hΦ hf hg)

theorem cellApp_pushCell_trans {r r' s s' : F ⟶ G} {d d₁ d₂ d' : PushData n} (e : r' = s)
    (ed : d₁ = d₂) (hr : r.hom = Φ d) (hr' : r'.hom = Φ d₁) (hs : s.hom = Φ d₂)
    (hs' : s'.hom = Φ d') (x : F.cats.total) :
    cellApp (pushCell hΦ hr hr') x ≫
        eqToHom (congrArg (fun u : F ⟶ G => (Hom.functor u.read).obj x) e) ≫
          cellApp (pushCell hΦ hs hs') x =
      cellApp (pushCell hΦ hr hs') x := by
  subst e ed
  rw [pushCell, pushCell, pushCell, ← pushClass_trans hΦ hr hr' hs', cell_trans]
  simp

theorem cellApp_pushCell_congr {r r' s s' : F ⟶ G} {d d' e e' : PushData n} (h : r = s)
    (h' : r' = s') (hd : d = e) (hd' : d' = e') (hr : r.hom = Φ d) (hr' : r'.hom = Φ d')
    (hs : s.hom = Φ e) (hs' : s'.hom = Φ e') (x : F.cats.total) :
    cellApp (pushCell hΦ hr hr') x =
      eqToHom (congrArg (fun u : F ⟶ G => (Hom.functor u.read).obj x) h) ≫
        cellApp (pushCell hΦ hs hs') x ≫
          eqToHom (congrArg (fun u : F ⟶ G => (Hom.functor u.read).obj x) h').symm := by
  subst h h' hd hd'
  simp

end Reading

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- Multiplying two discs and attaching. -/
abbrev mulThenAttach : threeMembers Γ hM ⟶ Frame.one hM :=
  attachMul Γ ι hM ≫ attach Γ hM hc

/-- Attaching two discs one after the other. -/
abbrev attachTwice : threeMembers Γ hM ⟶ Frame.one hM :=
  attachLeft Γ ι hM hc ≫ attach Γ hM hc

/-- The value at the isotopy of associativity of attachments. -/
def assocCell : (mulThenAttach Γ ι hM hc).read ⟶ (attachTwice Γ ι hM hc).read :=
  Reading.cell (mulThenAttach Γ ι hM hc) (attachTwice Γ ι hM hc)
    (Path.Homotopic.Quotient.mk (Mfld2Op.attachAssocPath c hc))

/-- The value at the isotopy of the unit of attachments. -/
def unitCell : (𝟙 (Frame.one hM) : Frame.one hM ⟶ Frame.one hM).read ⟶
    (attachUnit Γ ι hM ≫ attach Γ hM hc).read :=
  Reading.cell (𝟙 (Frame.one hM)) (attachUnit Γ ι hM ≫ attach Γ hM hc)
    (Path.Homotopic.Quotient.mk (Mfld2Op.attachUnitPath c hc))

open IncreasingMap Mfld2Op Surface in
/-- The multiplication of three discs beside a surface, as a path. -/
def mulBesidePath (S : Surface.{w + 1} false) :
    Path (splitFirstHom S ≫ Mfld2Op.attachMulHom S) (splitSecondHom S ≫ Mfld2Op.attachMulHom S)
    where
  toFun := mulBesideHom S
  continuous_toFun := continuous_mulBesideHom S
  source' := Subtype.ext (funext fun i => by
      fin_cases i
      · exact sigmaComponent_congr (Category.id_comp _).symm
      · exact sigmaComponent_congr
          (congrArg (fun a => planeProd a IncreasingMap.id) (mix_zero _ _))
      · exact sigmaComponent_congr
          (congrArg (fun a => planeProd a IncreasingMap.id) (mix_zero _ _))
      · exact sigmaComponent_congr
          ((congrArg (fun a => planeProd a IncreasingMap.id) (mix_zero _ _)).trans
            (Category.id_comp _).symm))
  target' := Subtype.ext (funext fun i => by
      fin_cases i
      · exact sigmaComponent_congr (Category.id_comp _).symm
      · exact sigmaComponent_congr
          ((congrArg (fun a => planeProd a IncreasingMap.id) (mix_one _ _)).trans
            (Category.id_comp _).symm)
      · exact sigmaComponent_congr
          (congrArg (fun a => planeProd a IncreasingMap.id) (mix_one _ _))
      · exact sigmaComponent_congr
          (congrArg (fun a => planeProd a IncreasingMap.id) (mix_one _ _)))

open IncreasingMap Mfld2Op Surface in
/-- The attachment of two discs beside a third, as a path. -/
def attachBesidePath :
    Path (splitFirstHom S ≫ Mfld2Op.attachLeftHom c hc)
      (attachFirstHom c hc ≫ Mfld2Op.attachLeftHom c hc) where
  toFun t := attachBesideHom c hc (PushData.attachMix t)
  continuous_toFun := (continuous_attachBesideHom c hc).comp PushData.continuous_attachMix
  source' := Subtype.ext (funext fun i => by
      fin_cases i
      · exact sigmaComponent_congr
          ((push_congr c hc (mix_zero _ _) (fixesNonpos_squeeze.mix
            (fixesNonpos_squeeze.comp fixesNonpos_squeeze) 0) fixesNonpos_squeeze).trans
              (Category.id_comp _).symm)
      · exact sigmaComponent_congr
          ((congrArg (fun a => planeProd a IncreasingMap.id ≫ c) (mix_zero _ _)).trans
            (Category.assoc (planeProd negExp IncreasingMap.id) (planeProd beyond IncreasingMap.id)
              c))
      · exact sigmaComponent_congr
          ((congrArg (fun a => planeProd a IncreasingMap.id ≫ c) (mix_zero _ _)).trans
            (Category.assoc (planeProd exp IncreasingMap.id) (planeProd beyond IncreasingMap.id)
              c))
      · exact sigmaComponent_congr (Category.id_comp _).symm)
  target' := Subtype.ext (funext fun i => by
      fin_cases i
      · exact sigmaComponent_congr
          ((push_congr c hc (mix_one _ _) (fixesNonpos_squeeze.mix
            (fixesNonpos_squeeze.comp fixesNonpos_squeeze) 1)
            (fixesNonpos_squeeze.comp fixesNonpos_squeeze)).trans
              (push_comp c hc squeeze squeeze fixesNonpos_squeeze fixesNonpos_squeeze).symm)
      · exact sigmaComponent_congr
          ((congrArg (fun a => planeProd a IncreasingMap.id ≫ c) (mix_one _ _)).trans
            ((Category.assoc (planeProd beyond IncreasingMap.id)
              (planeProd squeeze IncreasingMap.id) c).trans
              (((Category.assoc _ _ _).trans (congrArg (planeProd beyond IncreasingMap.id ≫ ·)
                (comp_push c hc squeeze fixesNonpos_squeeze))).symm)))
      · exact sigmaComponent_congr
          ((congrArg (fun a => planeProd a IncreasingMap.id ≫ c) (mix_one _ _)).trans
            (Category.id_comp _).symm)
      · exact sigmaComponent_congr (Category.id_comp _).symm)

/-- The value at the multiplication of three discs beside the surface. -/
def mulBesideCell : (splitFirst Γ ι hM ≫ attachMul Γ ι hM).read ⟶
    (splitSecond Γ ι hM ≫ attachMul Γ ι hM).read :=
  Reading.cell (splitFirst Γ ι hM ≫ attachMul Γ ι hM) (splitSecond Γ ι hM ≫ attachMul Γ ι hM)
    (Path.Homotopic.Quotient.mk (mulBesidePath S))

/-- The value at the attachment of two discs beside a third. -/
def attachBesideCell : (splitFirst Γ ι hM ≫ attachLeft Γ ι hM hc).read ⟶
    (attachFirst Γ ι hM hc ≫ attachLeft Γ ι hM hc).read :=
  Reading.cell (splitFirst Γ ι hM ≫ attachLeft Γ ι hM hc)
    (attachFirst Γ ι hM hc ≫ attachLeft Γ ι hM hc)
    (Path.Homotopic.Quotient.mk (attachBesidePath hc))

/-- The sides of the pentagon that multiply or attach beside. -/
theorem whiskerLeft_assocCell (u : fourMembers Γ hM ⟶ threeMembers Γ hM)
    (m : PushData 2 → PushData 3) (hm : Continuous m)
    (hu : ∀ d, u.hom ≫ pushHomTwo c hc d = pushHom₄ c hc (m d)) :
    whiskerLeft u.read (assocCell Γ ι hM hc) =
      Reading.pushCell (F := fourMembers Γ hM) (G := Frame.one hM) (Φ := pushHom₄ c hc)
        (continuous_pushHom₄ c hc) (r := u ≫ mulThenAttach Γ ι hM hc)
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

theorem whiskerRight_mulBesideCell :
    whiskerRight (mulBesideCell Γ ι hM) (attach Γ hM hc).read =
      Reading.pushCell (F := fourMembers Γ hM) (G := Frame.one hM) (Φ := pushHom₄ c hc)
        (continuous_pushHom₄ c hc)
        (r := (splitFirst Γ ι hM ≫ attachMul Γ ι hM) ≫ attach Γ hM hc)
        (r' := (splitSecond Γ ι hM ≫ attachMul Γ ι hM) ≫ attach Γ hM hc)
        (d := PushData.besidePlanes 0) (d' := PushData.besidePlanes 1)
        ((congrArg (· ≫ Mfld2Op.attachHom c hc) (mulBesidePath S).source.symm).trans
          (mulBesideHom_comp_attachHom c hc 0))
        ((congrArg (· ≫ Mfld2Op.attachHom c hc) (mulBesidePath S).target.symm).trans
          (mulBesideHom_comp_attachHom c hc 1)) := by
  rw [mulBesideCell, ← Reading.cell_whiskerRight]
  unfold Reading.pushCell
  exact congrArg (Reading.cell _ _)
    (mk_eq_pushClass _ _ _ (((mulBesidePath S).prod (Path.refl (Mfld2Op.attachHom c hc))).map _)
      PushData.besidePlanesPath fun t => mulBesideHom_comp_attachHom c hc t)

theorem whiskerRight_attachBesideCell :
    whiskerRight (attachBesideCell Γ ι hM hc) (attach Γ hM hc).read =
      Reading.pushCell (F := fourMembers Γ hM) (G := Frame.one hM) (Φ := pushHom₄ c hc)
        (continuous_pushHom₄ c hc)
        (r := (splitFirst Γ ι hM ≫ attachLeft Γ ι hM hc) ≫ attach Γ hM hc)
        (r' := (attachFirst Γ ι hM hc ≫ attachLeft Γ ι hM hc) ≫ attach Γ hM hc)
        (d := (PushData.attachMix 0).attachAfter) (d' := (PushData.attachMix 1).attachAfter)
        ((congrArg (· ≫ Mfld2Op.attachHom c hc) (attachBesidePath hc).source.symm).trans
          (attachBesideHom_comp_attachHom c hc _))
        ((congrArg (· ≫ Mfld2Op.attachHom c hc) (attachBesidePath hc).target.symm).trans
          (attachBesideHom_comp_attachHom c hc _)) := by
  rw [attachBesideCell, ← Reading.cell_whiskerRight]
  unfold Reading.pushCell
  exact congrArg (Reading.cell _ _)
    (mk_eq_pushClass _ _ _
      (((attachBesidePath hc).prod (Path.refl (Mfld2Op.attachHom c hc))).map _)
      (PushData.attachMixPath.map PushData.continuous_attachAfter)
      fun t => attachBesideHom_comp_attachHom c hc (PushData.attachMix t))

/-- The equation of the five sides at an object. -/
theorem pentagon_app (x : (fourMembers Γ hM).cats.total)
    (h₁ : (splitSecond Γ ι hM ≫ attachMul Γ ι hM) ≫ attach Γ hM hc =
      splitSecond Γ ι hM ≫ mulThenAttach Γ ι hM hc :=
        Category.assoc _ _ _)
    (h₂ : splitSecond Γ ι hM ≫ attachTwice Γ ι hM hc =
      attachFirst Γ ι hM hc ≫ mulThenAttach Γ ι hM hc :=
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ attach Γ hM hc) (splitSecond_attachLeft Γ ι hM hc))).trans
            (Category.assoc _ _ _))
    (h₃ : (splitFirst Γ ι hM ≫ attachMul Γ ι hM) ≫ attach Γ hM hc =
      splitFirst Γ ι hM ≫ mulThenAttach Γ ι hM hc :=
        Category.assoc _ _ _)
    (h₄ : splitFirst Γ ι hM ≫ attachTwice Γ ι hM hc =
      (splitFirst Γ ι hM ≫ attachLeft Γ ι hM hc) ≫ attach Γ hM hc :=
        (Category.assoc _ _ _).symm)
    (h₅ : (attachFirst Γ ι hM hc ≫ attachLeft Γ ι hM hc) ≫ attach Γ hM hc =
      attachFirst Γ ι hM hc ≫ attachTwice Γ ι hM hc :=
        Category.assoc _ _ _) :
    cellApp (whiskerRight (mulBesideCell Γ ι hM) (attach Γ hM hc).read) x ≫
        eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₁) ≫
          cellApp (whiskerLeft (splitSecond Γ ι hM).read (assocCell Γ ι hM hc)) x ≫
            eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₂) ≫
              cellApp (whiskerLeft (attachFirst Γ ι hM hc).read (assocCell Γ ι hM hc)) x =
      eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₃) ≫
        cellApp (whiskerLeft (splitFirst Γ ι hM).read (assocCell Γ ι hM hc)) x ≫
          eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₄) ≫
            cellApp (whiskerRight (attachBesideCell Γ ι hM hc) (attach Γ hM hc).read) x ≫
              eqToHom (congrArg (fun u => (Hom.functor u.read).obj x) h₅) := by
  rw [whiskerLeft_assocCell Γ ι hM hc (splitSecond Γ ι hM) PushData.splitSecond
      PushData.continuous_splitSecond fun d => splitSecondHom_comp_pushHomTwo c hc d,
    whiskerLeft_assocCell Γ ι hM hc (splitFirst Γ ι hM) PushData.splitFirst
      PushData.continuous_splitFirst fun d => splitFirstHom_comp_pushHomTwo c hc d,
    whiskerLeft_assocCell Γ ι hM hc (attachFirst Γ ι hM hc) PushData.pushFirst
      PushData.continuous_pushFirst fun d => attachFirstHom_comp_pushHomTwo c hc d,
    whiskerRight_mulBesideCell, whiskerRight_attachBesideCell]
  refine ((congrArg (_ ≫ eqToHom _ ≫ ·) (Reading.cellApp_pushCell_trans _ h₂
    PushData.splitSecond_attachMix_one _ _ _ _ x)).trans (Reading.cellApp_pushCell_trans _ h₁
      PushData.besidePlanes_one _ _ _ _ x)).trans ?_
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _)
    (Reading.cellApp_pushCell_trans _ h₄ PushData.splitFirst_attachMix_one _ _ _ _ x).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  exact Reading.cellApp_pushCell_congr _ h₃ h₅.symm PushData.splitFirst_attachMix_zero.symm
    PushData.attachAfter_attachMix_one.symm _ _ _ _ x

end FamPseudo

end FactorizationHomology.Bridge

end
