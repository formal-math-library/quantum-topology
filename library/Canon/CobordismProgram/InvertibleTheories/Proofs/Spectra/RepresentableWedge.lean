import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaMapping

/-!
# Copies of the representable at one and the representable at many

The `m` Segal morphisms `⟨m⟩ → ⟨1⟩` carry `m` copies of the discrete Γ-space of maps out of `⟨1⟩`
to the one of maps out of `⟨m⟩`; on spectra this is the inclusion of a wedge into a product.

## Main definitions

* `CobordismProgram.representableCopies m`: `m` copies of the maps out of `⟨1⟩`.
* `CobordismProgram.segalWedgeMap m`: the map of their spectra to the spectrum of the maps out
  of `⟨m⟩`.
-/

open CategoryTheory Opposite HigherCat

namespace CobordismProgram

/-- `m` copies of the pointed maps out of `⟨1⟩`, as sets. -/
def representableCopiesSets (m : ℕ) : SegalGamma ⥤ Type where
  obj k := Fin m × (@Quiver.Hom SegalGamma _ (1 : ℕ) k)
  map g := ↾fun p => (p.1, p.2 ≫ g)
  map_id _ := ConcreteCategory.hom_ext _ _ fun ⟨β, f⟩ =>
    congrArg (Prod.mk β) (Category.comp_id f)
  map_comp g g' := ConcreteCategory.hom_ext _ _ fun ⟨β, f⟩ =>
    congrArg (Prod.mk β) (Category.assoc f g g').symm

/-- The discrete Γ-space of `m` copies of the pointed maps out of `⟨1⟩`. -/
abbrev representableCopies (m : ℕ) : SegalGamma ⥤ SSet.{0} :=
  representableCopiesSets m ⋙ discrete

/-- Composition with the Segal morphisms, from the copies to the maps out of `⟨m⟩`. -/
def segalWedgeNat (m : ℕ) : representableCopies m ⟶ representableGamma (m : ℕ) :=
  Functor.whiskerRight
    ({ app := fun k => ↾fun p : Fin m × (@Quiver.Hom SegalGamma _ (1 : ℕ) k) =>
         SegalGamma.segalMorphism m p.1 ≫ p.2
       naturality := fun _ _ g => ConcreteCategory.hom_ext _ _
         fun (⟨β, f⟩ : Fin m × (@Quiver.Hom SegalGamma _ (1 : ℕ) _)) =>
         (Category.assoc (SegalGamma.segalMorphism m β) f g).symm } :
      representableCopiesSets m ⟶ coyoneda.obj (op (show SegalGamma from m))) discrete

/-- The inclusion of one copy. -/
def copyNat (m : ℕ) (β : Fin m) : representableGamma (1 : ℕ) ⟶ representableCopies m :=
  Functor.whiskerRight
    ({ app := fun k => ↾fun f : @Quiver.Hom SegalGamma _ (1 : ℕ) k => (β, f)
       naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl } :
      coyoneda.obj (op (show SegalGamma from (1 : ℕ))) ⟶ representableCopiesSets m) discrete

/-- One copy followed by the composition with the Segal morphisms is composition with one. -/
theorem copyNat_segalWedgeNat (m : ℕ) (β : Fin m) :
    copyNat m β ≫ segalWedgeNat m = representableGammaMap (SegalGamma.segalMorphism m β) :=
  rfl

/-- The map of the wedge of copies of the spectrum at one into the spectrum at many. -/
noncomputable def segalWedgeMap (m : ℕ) :
    deloopingSpectrumSSet (representableCopies m) ⟶ representableSpectrum (m : ℕ) :=
  deloopingSpectrumSSet.map (segalWedgeNat m)

end CobordismProgram
