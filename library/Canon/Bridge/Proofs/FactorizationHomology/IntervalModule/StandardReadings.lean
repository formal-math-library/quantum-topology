/-
The readings of the standard morphisms beside a surface that are not attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Attach
import Canon.FactorizationHomology.MarkedSurface

/-!
# Standard readings beside a surface

* `Reading.ofEq`: a reading at an equal morphism of families.
* `emptyFrame`, `drop`, `point`, `pointObj`: the empty family, its morphism to a surface and the
  object this gives.
* `PlaneMul.swap`: the exchange of two planes.
* `member`, `forget`: the projection to the disc and the forgetting of the surface.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

/-- A reading at an equal morphism of families. -/
def Reading.ofEq {F G : V.Frame} (r : F ⟶ G) {f : F.fam.1 ⟶ G.fam.1} (h : f = r.hom) : F ⟶ G :=
  ⟨f, r.read, eqToHom (congrArg (fun t => (Frame.val F G).obj ⟨t⟩) h) ≫ r.iso⟩

theorem Reading.ofEq_eq {F G : V.Frame} (r : F ⟶ G) {f : F.fam.1 ⟶ G.fam.1} (h : f = r.hom) :
    Reading.ofEq r h = r := by
  subst h
  exact congrArg (Reading.mk r.hom r.read) (Category.id_comp r.iso)

variable (V) in
/-- The frame of the empty family. -/
abbrev emptyFrame : V.Frame :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

variable (ι : V.InertIso)

/-- The morphism to the empty family. -/
def drop (F : V.Frame) : F ⟶ emptyFrame V :=
  selection ι F (emptyFrame V) (fun _ => none) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ _ j => j.elim0) (fun j => j.elim0) fun j => j.elim0

/-- The morphism from the empty family to a surface, at its value. -/
def rawPoint {T : Surface.{w + 1} false} {N : Pr.{w, w, w+1} k} (h : V.HasValue T N) :
    emptyFrame V ⟶ Frame.one h :=
  ⟨OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ T),
    Hom.ofObj (Hom.toObj ((Frame.val (emptyFrame V) (Frame.one h)).obj
      ⟨OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ T)⟩)),
    eqToHom (Hom.ofObj_toObj _).symm⟩

variable {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A)

theorem planesZero_eq_empty : Frame.planesZero Γ.hasValue = emptyFrame V := by
  have h₁ : (fun _ : Fin 0 => Surface.plane.{w + 1} false) = fun i => i.elim0 :=
    funext fun i => i.elim0
  have h₂ : (![] : Fin 0 → Pr.{w, w, w+1} k) = fun i => i.elim0 := funext fun i => i.elim0
  simp only [Frame.planesZero, emptyFrame, Frame.mk.injEq, heq_eq_eq, true_and]
  exact ⟨h₁, h₂⟩

/-- The unit of planes from the empty family. -/
def planePoint : emptyFrame V ⟶ Frame.one Γ.hasValue :=
  eqToHom (planesZero_eq_empty Γ).symm ≫ Γ.unit

open Classical in
/-- The morphism from the empty family to a surface, at the unit object for the plane. -/
def point {T : Surface.{w + 1} false} {N : Pr.{w, w, w+1} k} (h : V.HasValue T N) :
    emptyFrame V ⟶ Frame.one h :=
  if e : Surface.plane.{w + 1} false = T then
    Reading.ofEq (planePoint Γ ≫ castOne Γ.hasValue h e
      (Γ.hasValue.value_eq.symm.trans ((by subst e; rfl : V.value _ Γ.hasValue.mem =
        V.value T h.mem).trans h.value_eq)))
      (f := OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ T))
      (OperadicNerve.Fam.Hom.eq_ofEmpty _).symm
  else rawPoint h

theorem point_plane : point Γ Γ.hasValue = planePoint Γ := by
  rw [point, dif_pos rfl, Reading.ofEq_eq]
  exact Category.comp_id _

theorem hom_point {T : Surface.{w + 1} false} {N : Pr.{w, w, w+1} k} (h : V.HasValue T N) :
    (point Γ h).hom = OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ T) :=
  OperadicNerve.Fam.Hom.eq_ofEmpty _

variable {S : Surface.{w + 1} false} (hM : V.HasValue S M)

/-- The object of the empty surface. -/
def pointObj : M.carrier :=
  Hom.toObj (point Γ hM).read

theorem read_point : (point Γ hM).read = Hom.ofObj (pointObj Γ hM) :=
  (Hom.ofObj_toObj _).symm

/-- The exchange of two planes. -/
def PlaneMul.swap : Frame.planesTwo Γ.hasValue ⟶ Frame.planesTwo Γ.hasValue :=
  Reading.lift (ι := ι) Disk2Op.swapMap.toHom (Hom.swap A A)
    (fun l => match l with
      | 0 => Reading.proj ι (Frame.planesTwo Γ.hasValue) 1
      | 1 => Reading.proj ι (Frame.planesTwo Γ.hasValue) 0)
    (fun l => by
      fin_cases l
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by
            fin_cases i <;> first
              | rfl
              | exact sigmaComponent_congr Surface.planeProd_id)).trans
            (inertHom_eq_pickHom (Frame.planesTwo Γ.hasValue).fam.1 1).symm)
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by
            fin_cases i <;> first
              | rfl
              | exact sigmaComponent_congr Surface.planeProd_id)).trans
            (inertHom_eq_pickHom (Frame.planesTwo Γ.hasValue).fam.1 0).symm))
    (fun l => by
      fin_cases l
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.planesTwo Γ.hasValue).cats 1 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.planesTwo Γ.hasValue).cats 0 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl)

theorem memberHom_eq :
    OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1 =
      (Frame.two hM Γ.hasValue).inert 1 :=
  Eq.trans (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
    (inertHom_eq_pickHom (Mfld2Op.withDisk S) 1).symm

/-- The projection to the disc. -/
def member : Frame.two hM Γ.hasValue ⟶ Frame.one Γ.hasValue :=
  Reading.ofEq (Reading.proj ι (Frame.two hM Γ.hasValue) 1) (memberHom_eq Γ hM)

theorem member_eq : member ι Γ hM = Reading.proj ι (Frame.two hM Γ.hasValue) 1 :=
  Reading.ofEq_eq _ _

/-- The surface beside two discs forgotten. -/
def forget : Frame.three hM Γ.hasValue Γ.hasValue ⟶ Frame.planesTwo Γ.hasValue :=
  Reading.lift (ι := ι) (Mfld2Op.forgetFirstHom S) (Hom.tripleSndThd M A A)
    (fun l => match l with
      | 0 => Reading.proj ι (Frame.three hM Γ.hasValue Γ.hasValue) 1
      | 1 => Reading.proj ι (Frame.three hM Γ.hasValue Γ.hasValue) 2)
    (fun l => by
      fin_cases l
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
            (inertHom_eq_pickHom (Frame.three hM Γ.hasValue Γ.hasValue).fam.1 1).symm)
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
            (inertHom_eq_pickHom (Frame.three hM Γ.hasValue Γ.hasValue).fam.1 2).symm))
    (fun l => by
      fin_cases l
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.three hM Γ.hasValue Γ.hasValue).cats 1 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.three hM Γ.hasValue Γ.hasValue).cats 2 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl)

theorem forget_eq : forget ι Γ hM = forgetTwo ι Γ.hasValue hM :=
  Reading.hom_ext (ι := ι) fun l => by
    fin_cases l
    · exact (Reading.lift_proj _ _ _ _ _ 0).trans (forgetTwo_proj_0 ι Γ.hasValue hM).symm
    · exact (Reading.lift_proj _ _ _ _ _ 1).trans (forgetTwo_proj_1 ι Γ.hasValue hM).symm

theorem attachMul_comp_member :
    attachMul Γ ι hM ≫ member ι Γ hM = forget ι Γ hM ≫ Γ.mul := by
  rw [member_eq, forget_eq]
  exact attachMul_proj_one Γ ι hM

end FamPseudo

end FactorizationHomology.Bridge

end
