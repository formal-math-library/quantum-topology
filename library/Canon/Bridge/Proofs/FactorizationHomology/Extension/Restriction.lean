/-
The triangles of prescribed values out of the values of a functor on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.ValuesData

/-!
# Triangles out of objects with the property

* `DiskFunctor.PathCocone.classMove`: the isomorphism of legs of a class of paths.
* `LinearStructure.sideTriangle`: the triangle of a cocone at a factorisation and a class.
* `LinearStructure.tri_linearData_out`: when the chosen values at two objects with the property
  are those of the functor on disks, the triangle of the coherent functors is that of the chosen
  cocone; at three such objects it is the triangle of the functor on disks.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P}

/-- Triangles with equal functors and corresponding isomorphisms are equal. -/
theorem tri_compCell_eq {A B D : Pr.{w, w, w + 1} k} {H H' : A.carrier ⥤ D.carrier}
    {G G' : B.carrier ⥤ D.carrier} {Φ Φ' : A.carrier ⥤ B.carrier}
    (hH : IsCocontinuousLinear H) (hΦ : IsCocontinuousLinear Φ) (hG : IsCocontinuousLinear G)
    (hH' : IsCocontinuousLinear H') (hΦ' : IsCocontinuousLinear Φ')
    (hG' : IsCocontinuousLinear G') (θ : H ≅ Φ ⋙ G) (θ' : H' ≅ Φ' ⋙ G') (eH : H = H')
    (eΦ : Φ = Φ') (eG : G = G')
    (h : θ.hom = eqToHom eH ≫ θ'.hom ≫ eqToHom (congrArg₂ (· ⋙ ·) eΦ eG).symm) :
    (⟨_, _, _, PrTensor.PrOp.Fam.Hom.ofFunctor Φ hΦ, PrTensor.PrOp.Fam.Hom.ofFunctor G hG,
        PrTensor.PrOp.Fam.Hom.ofFunctor H hH, compCell hH hΦ hG θ⟩ : Tri k) =
      ⟨_, _, _, PrTensor.PrOp.Fam.Hom.ofFunctor Φ' hΦ', PrTensor.PrOp.Fam.Hom.ofFunctor G' hG',
        PrTensor.PrOp.Fam.Hom.ofFunctor H' hH', compCell hH' hΦ' hG' θ'⟩ := by
  subst eH eΦ eG
  obtain rfl : θ = θ' := Iso.ext (by simpa using h)
  rfl

theorem sandwich_comp {A : Type*} [Category A] {a a' b b' d d' : A} (m : a' ⟶ b') (n : b' ⟶ d')
    (p : a = a') (q : b' = b) (q' : b = b') (r : d' = d) :
    (eqToHom p ≫ m ≫ eqToHom q) ≫ eqToHom q' ≫ n ≫ eqToHom r =
      eqToHom p ≫ (m ≫ n) ≫ eqToHom r := by
  subst p q r
  simp

namespace DiskFunctor

namespace PathCocone

variable {M : C} {E : Type*} [Category E] (G : F.PathCocone M E)

/-- The isomorphism of legs of a class of paths. -/
def classMove (D : {D : C // P D}) {f g : D.1 ⟶ M} (c : Path.Homotopic.Quotient f g) :
    G.cocone.leg D f ≅ G.cocone.leg D g :=
  Quotient.lift (G.moveIso D) (fun _ _ h => Iso.ext (G.action.move_congr D h)) c

theorem classMove_mk (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g) :
    G.classMove D (Path.Homotopic.Quotient.mk γ) = G.moveIso D γ :=
  rfl

end PathCocone

namespace LinearStructure

variable {L : F.LinearStructure k} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N) {D D' : {D : C // P D}}

theorem classMap_out (hD : ¬ Large D.1) (hF : F.IsStrictId) (j : Index L Large) {f g : D.1 ⟶ j.1}
    (c : Path.Homotopic.Quotient f g) :
    ((extensionData hL).classMap (i := tautIndex (L := L) hD) (j := j) c).hom =
      eqToHom (fn_out hL hD hF j f) ≫ (j.2.col.classMove D c).hom ≫
        eqToHom (fn_out hL hD hF j g).symm := by
  induction c using Quotient.ind with | _ γ =>
  exact pathMap_out hL hD hF j γ

/-- The triangle of a cocone at a factorisation and a class of paths. -/
def sideTriangle {M : C} (p : L.Pick Large M) {f : D.1 ⟶ D'.1} {g : D'.1 ⟶ M} {h : D.1 ⟶ M}
    (c : Path.Homotopic.Quotient h (f ≫ g)) : Tri k :=
  ⟨_, _, _,
    PrTensor.PrOp.Fam.Hom.ofFunctor (C := asPr (L.value D)) (D := asPr (L.value D'))
      ((F.map D D').obj ⟨f⟩) ⟨L.map_additive f, L.map_linear f, L.map_preservesColimits f⟩,
    PrTensor.PrOp.Fam.Hom.ofFunctor (C := asPr (L.value D')) (D := p.value)
      (p.col.cocone.leg D' g)
      ⟨(p.isLinearLeg D' g).additive, (p.isLinearLeg D' g).linear,
        (p.isLinearLeg D' g).preservesColimits⟩,
    PrTensor.PrOp.Fam.Hom.ofFunctor (C := asPr (L.value D)) (D := p.value)
      (p.col.cocone.leg D h)
      ⟨(p.isLinearLeg D h).additive, (p.isLinearLeg D h).linear,
        (p.isLinearLeg D h).preservesColimits⟩,
    compCell (A := asPr (L.value D)) (B := asPr (L.value D')) (D := p.value)
      (H := p.col.cocone.leg D h) (F := (F.map D D').obj ⟨f⟩) (G := p.col.cocone.leg D' g)
      ⟨(p.isLinearLeg D h).additive, (p.isLinearLeg D h).linear,
        (p.isLinearLeg D h).preservesColimits⟩
      ⟨L.map_additive f, L.map_linear f, L.map_preservesColimits f⟩
      ⟨(p.isLinearLeg D' g).additive, (p.isLinearLeg D' g).linear,
        (p.isLinearLeg D' g).preservesColimits⟩
      (p.col.classMove D c ≪≫ p.col.cocone.cell f g (f ≫ g) rfl)⟩

/-- The triangle of values out of two objects with the property is that of the cocone. -/
theorem valuesTriangle_out (hD : ¬ Large D.1) (hD' : ¬ Large D'.1) (hF : F.IsStrictId) {M : C}
    (p : L.Pick Large M) {f : D.1 ⟶ D'.1} {g : D'.1 ⟶ M} {h : D.1 ⟶ M}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    valuesTriangle hL (Pick.taut D hD) (Pick.taut D' hD') p c = sideTriangle p c := by
  refine tri_compCell_eq (A := asPr (L.value D)) (B := asPr (L.value D')) (D := p.value)
    _ _ _ _ _ _ _ _ (fn_out hL hD hF ⟨M, p⟩ h) (fn_out hL hD hF (tautIndex (L := L) hD') f)
    (fn_out hL hD' hF ⟨M, p⟩ g) ?_
  exact (congrArg₂ (· ≫ ·) (classMap_out hL hD hF ⟨M, p⟩ c)
    (mapComp_out hL hD hD' hF ⟨M, p⟩ f g _ rfl)).trans (sandwich_comp _ _ _ _ _ _)

/-- The triangle of coherent functors out of two objects with the property. -/
theorem tri_linearData_out (pick : ∀ M, L.Pick Large M) (hD : ¬ Large D.1) (hD' : ¬ Large D'.1)
    (hF : F.IsStrictId) (hp : pick D.1 = Pick.taut D hD) (hp' : pick D'.1 = Pick.taut D' hD')
    {M : C} {f : D.1 ⟶ D'.1} {g : D'.1 ⟶ M} {h : D.1 ⟶ M}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    (⟨_, _, _,
        PrTensor.PrOp.Fam.Hom.ofFunctor ((linearData hL pick).fn f) ((linearData hL pick).good f),
        PrTensor.PrOp.Fam.Hom.ofFunctor ((linearData hL pick).fn g) ((linearData hL pick).good g),
        PrTensor.PrOp.Fam.Hom.ofFunctor ((linearData hL pick).fn h) ((linearData hL pick).good h),
        compCell ((linearData hL pick).good h) ((linearData hL pick).good f)
          ((linearData hL pick).good g) ((linearData hL pick).triangleIso c)⟩ : Tri k) =
      sideTriangle (pick M) c :=
  ((tri_linearData hL pick c).trans (by rw [hp, hp'])).trans
    (valuesTriangle_out hL hD hD' hF (pick M) c)

end LinearStructure

end DiskFunctor

end FactorizationHomology.Bridge

end
