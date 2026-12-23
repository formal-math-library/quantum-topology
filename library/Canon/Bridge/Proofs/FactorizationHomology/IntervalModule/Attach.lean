/-
The attachment of discs along a collar, read as a functor of two variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.Multiplication
import Canon.FactorizationHomology.CollarCells

/-!
# Readings of the attachment along a collar

* `actFunctor`: the functor of two variables given by the value at the attaching morphism.
* `attach`, `attachMul`, `attachLeft`, `attachUnit`: the readings of the morphisms of a collar.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- A morphism to a one-member family from two is isomorphic to the one defined by its functor
of two variables. -/
def ofToBifunctorIso {k : Type w} [CommRing k] {X Y D : Pr.{w, w, w+1} k}
    (f : PrOp.Fam.pair X Y ⟶ PrOp.Fam.single D) (hf : ∀ i, PrOp.Fam.Hom.index f i = some 0)
    (hT : IsCocontinuousMultilinear k (uncurry₂ (Hom.toBifunctor f))) :
    f ⟶ Hom.ofMulti (uncurry₂ (Hom.toBifunctor f)) hT :=
  Hom.homOfMultiIso (funext fun o => by
      rcases o with _ | i
      · exact f.2.1
      · exact hf i)
    (NatIso.ofComponents
      (fun x => (Hom.multi f).mapIso (eqToIso (funext fun i => by fin_cases i <;> rfl :
        x = (pairFunctor X Y).obj (x 0, x 1))))
      fun {x y} u => by
        obtain ⟨a, ha⟩ : ∃ a : X.carrier × Y.carrier, (pairFunctor X Y).obj a = x :=
          ⟨(x 0, x 1), funext fun i => by fin_cases i <;> rfl⟩
        subst ha
        obtain ⟨b, hb⟩ : ∃ b : X.carrier × Y.carrier, (pairFunctor X Y).obj b = y :=
          ⟨(y 0, y 1), funext fun i => by fin_cases i <;> rfl⟩
        subst hb
        change (Hom.multi f).map u ≫ (Hom.multi f).map (𝟙 _) =
          (Hom.multi f).map (𝟙 _) ≫ ((Hom.multi f).map ((pairFunctor X Y).map
              ((u 0, 𝟙 _) : (a.1, a.2) ⟶ (b.1, a.2))) ≫
            (Hom.multi f).map ((pairFunctor X Y).map
              ((𝟙 _, u 1) : (b.1, a.2) ⟶ (b.1, b.2))))
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        refine congrArg (Hom.multi f).map (funext fun i => ?_)
        fin_cases i
        · change u 0 ≫ 𝟙 _ = 𝟙 _ ≫ u 0 ≫ 𝟙 _
          simp
        · change u 1 ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ u 1
          simp)

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- The value at the attaching morphism. -/
abbrev attachVal : (Frame.two hM Γ.hasValue).cats ⟶ (Frame.one hM).cats :=
  (Frame.val (Frame.two hM Γ.hasValue) (Frame.one hM)).obj ⟨Mfld2Op.attachHom c hc⟩

theorem index_attachVal (i : Fin 2) :
    PrOp.Fam.Hom.index (attachVal Γ hM hc) i = some 0 :=
  congrFun (Frame.index_val (F := Frame.two hM Γ.hasValue) (G := Frame.one hM)
    (Mfld2Op.attachHom c hc)) i

/-- The functor of two variables of the attachment. -/
def actFunctor : M.carrier ⥤ A.carrier ⥤ M.carrier :=
  Hom.toBifunctor (attachVal Γ hM hc)

theorem cocontinuous_actFunctor :
    IsCocontinuousMultilinear k (uncurry₂ (actFunctor Γ hM hc)) :=
  isCocontinuousMultilinear_uncurry₂ _
    (Hom.additive_linear_preservesColimits_toBifunctor _ (index_attachVal Γ hM hc)).2
    (Hom.additive_linear_preservesColimits_toBifunctor _ (index_attachVal Γ hM hc)).1

/-- The attachment, read as the functor of two variables. -/
def attach : Frame.two hM Γ.hasValue ⟶ Frame.one hM :=
  ⟨Mfld2Op.attachHom c hc,
    Hom.ofMulti (uncurry₂ (actFunctor Γ hM hc)) (cocontinuous_actFunctor Γ hM hc),
    ofToBifunctorIso _ (index_attachVal Γ hM hc) _⟩

/-- The multiplication of two discs beside the surface. -/
def attachMul : Frame.three hM Γ.hasValue Γ.hasValue ⟶ Frame.two hM Γ.hasValue :=
  Reading.lift (ι := ι) (Mfld2Op.attachMulHom S)
    (Hom.pairOfRight (curriedTensor A.carrier) Γ.cocont)
    (fun l => match l with
      | 0 => Reading.proj ι (Frame.three hM Γ.hasValue Γ.hasValue) 0
      | 1 => forgetTwo ι Γ.hasValue hM ≫ Γ.mul)
    (fun l => by
      fin_cases l
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
            (inertHom_eq_pickHom (Frame.three hM Γ.hasValue Γ.hasValue).fam.1 0).symm)
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by fin_cases i <;> rfl)))
    (fun l => by
      fin_cases l
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.three hM Γ.hasValue Γ.hasValue).cats 0 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i <;> rfl)) (Functor.pi_ext _ _ fun _ => rfl))

theorem attachMul_proj_zero :
    attachMul Γ ι hM ≫ Reading.proj ι (Frame.two hM Γ.hasValue) 0 =
      Reading.proj ι (Frame.three hM Γ.hasValue Γ.hasValue) 0 :=
  Reading.lift_proj _ _ _ _ _ 0

theorem attachMul_proj_one :
    attachMul Γ ι hM ≫ Reading.proj ι (Frame.two hM Γ.hasValue) 1 =
      forgetTwo ι Γ.hasValue hM ≫ Γ.mul :=
  Reading.lift_proj _ _ _ _ _ 1

/-- The attachment of the first of two discs. -/
def attachLeft : Frame.three hM Γ.hasValue Γ.hasValue ⟶ Frame.two hM Γ.hasValue :=
  Reading.lift (ι := ι) (Mfld2Op.attachLeftHom c hc)
    (Hom.pairOfLeft (actFunctor Γ hM hc) (cocontinuous_actFunctor Γ hM hc))
    (fun l => match l with
      | 0 => firstTwoMembers ι Γ.hasValue hM ≫ attach Γ hM hc
      | 1 => Reading.proj ι (Frame.three hM Γ.hasValue Γ.hasValue) 2)
    (fun l => by
      fin_cases l
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          ((Subtype.ext (funext fun i => by fin_cases i <;> rfl)).trans
            (inertHom_eq_pickHom (Frame.three hM Γ.hasValue Γ.hasValue).fam.1 2).symm))
    (fun l => by
      fin_cases l
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i <;> rfl)) (Functor.pi_ext _ _ fun _ => rfl)
      · refine Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (Eq.trans ?_ (Hom.index_proj (Frame.three hM Γ.hasValue Γ.hasValue).cats 2 i).symm))
          (Functor.pi_ext _ _ fun _ => rfl)
        fin_cases i <;> rfl)

theorem attachLeft_proj_zero :
    attachLeft Γ ι hM hc ≫ Reading.proj ι (Frame.two hM Γ.hasValue) 0 =
      firstTwoMembers ι Γ.hasValue hM ≫ attach Γ hM hc :=
  Reading.lift_proj _ _ _ _ _ 0

theorem attachLeft_proj_one :
    attachLeft Γ ι hM hc ≫ Reading.proj ι (Frame.two hM Γ.hasValue) 1 =
      Reading.proj ι (Frame.three hM Γ.hasValue Γ.hasValue) 2 :=
  Reading.lift_proj _ _ _ _ _ 1

/-- The empty disc added beside the surface. -/
def attachUnit : Frame.one hM ⟶ Frame.two hM Γ.hasValue :=
  Reading.lift (ι := ι) (Mfld2Op.besideDiskHom S) (Hom.pairInl (𝟙_ A.carrier))
    (fun l => match l with
      | 0 => 𝟙 (Frame.one hM)
      | 1 => dropAll ι Γ.hasValue _ ≫ Γ.unit)
    (fun l => by
      fin_cases l <;>
      · exact (congrArg (_ ≫ ·) (inertHom_eq_pickHom _ _)).trans
          (Subtype.ext (funext fun i => by fin_cases i; rfl)))
    (fun l => by
      fin_cases l <;>
      · exact Hom.ext' (funext fun i => (index_comp_proj _ _ i).trans
          (by fin_cases i; rfl)) (Functor.pi_ext _ _ fun j => by fin_cases j; rfl))

theorem attachUnit_proj_zero :
    attachUnit Γ ι hM ≫ Reading.proj ι (Frame.two hM Γ.hasValue) 0 = 𝟙 _ :=
  Reading.lift_proj _ _ _ _ _ 0

theorem attachUnit_proj_one :
    attachUnit Γ ι hM ≫ Reading.proj ι (Frame.two hM Γ.hasValue) 1 =
      dropAll ι Γ.hasValue _ ≫ Γ.unit :=
  Reading.lift_proj _ _ _ _ _ 1

end FamPseudo

end FactorizationHomology.Bridge

end
