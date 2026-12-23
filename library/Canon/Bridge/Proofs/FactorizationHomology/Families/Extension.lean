/-
Coherent data on all families of surfaces from data on families of unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FamilyUniversal

/-!
# The extension to all families of surfaces

* `FamPseudo.extValue`, `FamPseudo.extPick`: values at all surfaces, those of the data at the
  unions of planes, with the cocones at all families through which multilinear cocones factor.
* `FamPseudo.extension`: the coherent data on all families of surfaces.
* `FamPseudo.extension_toMap`: on families of unions of planes it is the map of the data.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface Canon.PresentableLinearCategory

namespace FamPseudoOn

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop} {V : FamPseudoOn k Q P} {Large : C → Prop} {X : Q.Wide}

/-- Values at a family along equal categories. -/
def Pick.castValue {v v' : Fin X.fam.1 → Pr.{w, w, w + 1} k} (e : v = v')
    (p : V.Pick Large X v) : V.Pick Large X v' :=
  e ▸ p

theorem sigma_castValue {v v' : Fin X.fam.1 → Pr.{w, w, w + 1} k} (e : v = v')
    (p : V.Pick Large X v) : (⟨X, v', p.castValue e⟩ : PickIndex V Large) = ⟨X, v, p⟩ := by
  subst e
  rfl

end FamPseudoOn

namespace FamPseudo

variable {k : Type w} [CommRing k] (V : DiskPseudo.{w} k)

theorem exists_extMember (M : Surface.{w + 1} false) :
    ∃ m : V.Member M, ∀ hM : M.IsDiskUnion false, m.IsTaut hM := by
  by_cases h : M.IsDiskUnion false
  · obtain ⟨m, hm⟩ := exists_member_of_isDiskUnion (V := V) h
    exact ⟨m, fun _ => hm⟩
  · obtain ⟨m⟩ := exists_member V M
    exact ⟨m, fun hM => absurd hM h⟩

/-- The chosen category with cocone at a surface. -/
def extMember (M : Surface.{w + 1} false) : V.Member M :=
  (exists_extMember V M).choose

/-- The value at a surface. -/
def extValue (M : Surface.{w + 1} false) : Pr.{w, w, w + 1} k :=
  (extMember V M).value

theorem isTaut_extMember {M : Surface.{w + 1} false} (hM : M.IsDiskUnion false) :
    (extMember V M).IsTaut hM :=
  (exists_extMember V M).choose_spec hM

theorem extValue_eq {M : Surface.{w + 1} false} (hM : M.IsDiskUnion false) :
    extValue V M = V.value M hM :=
  (isTaut_extMember V hM).value_eq

variable {V} (hV : V.HasProjections)

open Classical in
/-- The cocone at a family, that of the data when all members are unions of planes. -/
def extPick (X : surfClass.{w}.Wide) :
    V.toOn.Pick IsLargeSurface.{w + 1, w} X fun l => extValue V (X.fam.2 l) :=
  if h : ∀ i, (X.fam.2 i).IsDiskUnion false then
    (FamPseudoOn.Pick.taut V.toOn IsLargeSurface.{w + 1, w} ⟨X, h⟩
      fun i => not_isLargeSurface_of_isDiskUnion (h i)).castValue
        (funext fun i => (extValue_eq V (h i)).symm)
  else (exists_pick hV fun l => extMember V (X.fam.2 l)).choose

theorem pickIndex_extPick (D : surfClass.{w}.In (Surface.IsDiskUnion false)) :
    FamPseudoOn.pickIndex (extValue V) (extPick hV) D.1 =
      FamPseudoOn.tautIndex (V := V.toOn) (Large := IsLargeSurface.{w + 1, w})
        fun i => not_isLargeSurface_of_isDiskUnion (D.2 i) := by
  have h : ∀ i, (D.1.fam.2 i).IsDiskUnion false := D.2
  exact (congrArg (fun p => (⟨D.1, fun l => extValue V (D.1.fam.2 l), p⟩ :
    FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w})) (dif_pos h)).trans
      (FamPseudoOn.sigma_castValue _ _)

/-- The coherent data on all families of surfaces. -/
def extension : FamPseudoOn k surfClass.{w} fun _ => True :=
  FamPseudoOn.assemble (V := V.toOn) isLargeSurface_of_hom (extValue V) (extPick hV)

theorem extension_value {M : Surface.{w + 1} false} (hM : M.IsDiskUnion false) :
    (extension hV).value M trivial = V.value M hM :=
  extValue_eq V hM

/-- On families of unions of planes the extension gives the map of the data. -/
theorem extension_toMap {K : SSet.{w + 2}}
    (j : K ⟶ OperadicNerve (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false))
    (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
      ((OperadicNerve.family (j.app _ v)).2 l).IsDiskUnion false) :
    (extension hV).toMap j (fun _ _ => trivial) (fun _ => trivial) = V.toMap j hj :=
  (FamPseudoOn.assemble_toMap (V := V.toOn) isLargeSurface_of_hom (extValue V) (extPick hV)
    not_isLargeSurface_of_isDiskUnion (pickIndex_extPick hV) j hj fun _ => trivial).trans
      (toOn_toMap V j hj)

end FamPseudo

end FactorizationHomology.Bridge

end
