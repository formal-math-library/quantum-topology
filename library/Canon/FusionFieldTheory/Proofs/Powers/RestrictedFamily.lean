/-
Families of restrictions of a transformation along a pairing.
-/
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Families of restrictions

The family of restrictions of one transformation along a pairing of diagrams with parameters is
the transformation along the pairing, and a family followed by a restriction along a map of
diagrams is the family along that map.

## Main definitions

* `FusionFieldTheory.pairingHom`: a natural pairing as a map out of the product.

## Main results

* `FusionFieldTheory.strictHom_familyTheory_precomp`: restriction along a map of diagrams.
* `FusionFieldTheory.strictHom_familyTheory_restrict`: restriction along a pairing.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F F' G : J ⥤ SSet.{0}} {K S : SSet.{0}}

/-- A family followed by a restriction along a map of diagrams is the family along that map. -/
theorem strictHom_familyTheory_precomp (α : F' ⟶ F) (φ : K ⟶ coherentNat F G) :
    strictHom (familyTheory (φ ≫ coherentNat.precomp α G)) =
      Functor.whiskerRight α (tensorRight K) ≫ strictHom (familyTheory φ) := by
  rw [strictHom_familyTheory, strictHom_familyTheory, Category.assoc,
    Bridge.precomp_coherentNatIso, ← Category.assoc]
  rfl

/-- A natural pairing of a diagram with parameters, as a map out of the product. -/
def pairingHom (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : J) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) :
    F ⋙ tensorRight S ⟶ F' where
  app := ι
  naturality := hι

/-- **Families of restrictions**: the family of the restrictions of a transformation along a
pairing is that transformation along the pairing. -/
theorem strictHom_familyTheory_restrict (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : J) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (Z : coherentNat F' G _⦋0⦌) :
    strictHom (familyTheory (coherentNat.restrict ι hι Z)) = pairingHom ι hι ≫ strictHom Z := by
  rw [strictHom_familyTheory]
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun ⟨x, κ⟩ ↦ Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ SSet.hom_ext fun k ↦
      ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ ↦ ?_)
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  refine congrArg ((Z.1 m σ).app k) (Prod.ext ?_ (Prod.ext rfl ?_))
  · let z : (F.obj d ⊗ S).obj k := ((F.obj d).map θ.op x, S.map θ.op κ)
    have h : (ι σ.left).app k ((F.map a).app k ((F.obj d).map θ.op x), S.map θ.op κ) =
        (F'.map a).app k ((ι d).app k z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hι d σ.left a) k) z
    refine Eq.trans ?_ (h.trans (congrArg ((F'.map a).app k)
      (NatTrans.naturality_apply (ι d) θ.op ((x, κ) : (F.obj d ⊗ S).obj l))))
    exact congrArg (fun u ↦ (ι σ.left).app k
      ((F.map a).app k ((F.obj d).map θ.op x), S.map (Quiver.Hom.op u) κ)) (Category.comp_id θ)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

end FusionFieldTheory
