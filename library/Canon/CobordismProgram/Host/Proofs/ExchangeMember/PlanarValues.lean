import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarValues
import Canon.CobordismProgram.Host.Proofs.Basic

/-!
# Planar models as simplices of bordisms, in a host

A planar model over a space of parameters, with a label at each point, gives a simplex of labelled
bordisms over each singular simplex of the space, naturally. This commutes with maps of indices,
which read the intervals along faces, and with maps of parameters. This is shown here in the classes
of a host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Opens (fieldBord)

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {k k' : Fin (j + 3) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {q : Coord 2 × P → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}

variable {D' : MovingGrid P' fun r ↦ (k r).len} {q' : Coord 2 × P' → ℝ}
  {B' : C(P', FramingSpace (c + 2) (j + 3))}

/-- The family of a planar model over a simplex lies in the class of a host at given data. -/
abbrev IsPlanarMember (Q : ℕ) (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) : Prop :=
  (criticalSub Q).Mem (d := Local.Index.mk 1 k) (l := op a) (planarFamily h tag g)

/-- The family of a level model with critical points in given data is one. -/
theorem isPlanarMember_of_level {Q : ℕ} (h : IsPlanarModel D q B)
    {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} (hB : IsLevelFraming B)
    (htag : IsLevelLabel tag) {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    (hQ : HasCriticalPointsIn (CriticalData.IsInFiltration Q) (planarFamily h tag g)) :
        IsPlanarMember Q h tag g :=
  Host.profile (d := Local.Index.mk 1 k) (l := op a) (o := some (0 : Fin 1))
    (isProfileModel_planar h) hB htag g hQ

/-- **The simplices of a planar model with critical points in given data.** -/
def planarMembers (h : IsPlanarModel D q B)
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) {Q : ℕ}
    (hQ : ∀ {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)),
      IsPlanarMember Q h tag g) :
    TopCat.toSSet.obj (TopCat.of P) ⟶ (criticalSub Q).toDiagram.obj (Local.Index.mk 1 k) where
  app L := ↾fun x ↦ ⟨(planarSimplices h tag).app L x, hQ (a := L.unop) ((Sites.singReading P).read
      x)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (NatTrans.naturality_apply (planarSimplices h tag) f x)

end CobordismProgram.Host
