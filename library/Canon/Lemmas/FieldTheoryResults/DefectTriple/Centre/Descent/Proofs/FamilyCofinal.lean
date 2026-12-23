/-
Cofinality from covers by families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.MappingSimplexEnlarge
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SmallFinalOverBase

/-!
# Cofinality from covers by families

Base change along the cocones under an object carries cofinal maps to weak equivalences. So a map
to a right fibration over a quasicategory is cofinal when it carries a family covering its source
to a family covering the target by cofinal maps. A cofinal map of small simplicial sets stays
cofinal in a larger universe.

## Main results

* `SSet.IsCofinal.isWeakEquivalence_baseChange`
* `SSet.mappingSimplex.isCofinal_of_fibreMap`
* `SSet.IsCofinal.uliftFunctor_map`

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

/-- A map which is final by its base changes over a quasicategory is cofinal. -/
theorem isCofinal_of_baseChange {S K E : SSet.{u}} [Quasicategory S] {p : K ⟶ S}
    (hp : IsRightFibration_o p) (v : E ⟶ K) (hv : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl)) :
    IsCofinal v := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over hp v hv
  exact isCofinal_of_factorisation hi ht htq hiq

/-- Base change along the cocones under an object carries cofinal maps to weak equivalences. -/
theorem IsCofinal.isWeakEquivalence_baseChange {A B X K : SSet.{u}} [Quasicategory X]
    {f : A ⟶ B} (hf : IsCofinal f) {F : K ⟶ X} {π : A ⟶ X} {π' : B ⟶ X} (h : f ≫ π' = π) :
    Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex F) f h) := by
  subst h
  obtain ⟨Z, i, q, t, hi, ht, rfl, htq⟩ := hf.exists_factorisation
  let ω := coconeSpace_o.apex F
  have hwi : Canon.IsWeakEquivalence (baseChange.map ω (π := (i ≫ q) ≫ π') (π' := q ≫ π') i
      (Category.assoc _ _ _).symm) :=
    .of_anodyne (anodyneExtensions_of_rightAnodyne
      (coconeSpace_o.rightAnodyne_baseChange_map hi (Category.assoc _ _ _).symm))
  have hwt : Canon.IsWeakEquivalence (baseChange.map ω (π := π') (π' := q ≫ π') t
      (by rw [reassoc_of% htq])) :=
    .of_anodyne (anodyneExtensions_of_rightAnodyne
      (coconeSpace_o.rightAnodyne_baseChange_map ht (by rw [reassoc_of% htq])))
  have hid : baseChange.map ω (π := π') (π' := q ≫ π') t (by rw [reassoc_of% htq]) ≫
      baseChange.map ω (π' := π') q rfl = 𝟙 _ :=
    (baseChange.map_comp_map ω t _ q rfl (𝟙 B) htq (Category.id_comp _)).trans rfl
  have hwq : Canon.IsWeakEquivalence (baseChange.map ω (π := q ≫ π') (π' := π') q rfl) :=
    hwt.comp_iff_right.1 (by
      rw [hid]
      exact Canon.IsWeakEquivalence.of_isIso _)
  have e := baseChange.map_comp_map ω i (Category.assoc i q π').symm q rfl (i ≫ q) rfl rfl
  rw [← e]
  exact hwi.comp hwq

/-- A cofinal map of small simplicial sets is cofinal in a larger universe. -/
theorem IsCofinal.uliftFunctor_map {A B : SSet.{0}} {f : A ⟶ B} (hf : IsCofinal f) :
    IsCofinal (uliftFunctor.{u, 0}.map f) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hf.exists_factorisation
  exact isCofinal_of_factorisation (rightAnodyne_uliftFunctor_map hi)
    (rightAnodyne_uliftFunctor_map ht) (q := uliftFunctor.{u, 0}.map q)
    (by rw [← Functor.map_comp, htq, CategoryTheory.Functor.map_id])
    (by rw [← Functor.map_comp, hiq])

namespace mappingSimplex

variable {T E S : SSet.{u}} {F' : T _⦋0⦌ → E.Subcomplex} {F : T _⦋0⦌ → S.Subcomplex}
  {v : E ⟶ S}

/-- The base change of a member of a family. -/
def baseChangeMemberIso {X W : SSet.{u}} (ω : W ⟶ X) (p : S ⟶ X) (A : S.Subcomplex) :
    (A.preimage ((baseChange.complex ω p).ι ≫ fst S W) : SSet.{u}) ≅
      (baseChange.complex ω (A.ι ≫ p) : SSet.{u}) where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ ⟨(⟨x.1.1.1, x.2⟩, x.1.1.2), x.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ ⟨⟨(x.1.1.1, x.1.2), x.2⟩, x.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }

/-- A map to a right fibration over a quasicategory is cofinal when it carries a family covering
the source to one covering the target by cofinal maps. -/
theorem isCofinal_of_fibreMap {X : SSet.{u}} [Quasicategory X] {p : S ⟶ X}
    (hp : IsRightFibration_o p) (hle : ∀ t, F' t ≤ (F t).preimage v)
    (hF' : ∀ e : T _⦋1⦌, F' (T.δ 1 e) ≤ F' (T.δ 0 e))
    (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hE : IsCofinal ((mappingSimplex F').ι ≫ snd T E))
    (hS : IsCofinal ((mappingSimplex F).ι ≫ snd T S))
    (h : ∀ t, IsCofinal (fibreMap hle t)) : IsCofinal v := by
  refine hE.of_comp (isCofinal_of_baseChange hp _ fun s ↦ ?_)
  let ω := coconeSpace_o.apex s
  let g := baseChange.map ω (π := v ≫ p) (π' := p) v rfl
  let A' := fun t ↦ (F' t).preimage ((baseChange.complex ω (v ≫ p)).ι ≫ fst E _)
  let A := fun t ↦ (F t).preimage ((baseChange.complex ω p).ι ≫ fst S _)
  have hle₁ : ∀ t, A' t ≤ (A t).preimage g := fun t _ x hx ↦ hle t _ hx
  have hmap : Canon.IsWeakEquivalence (map hle₁) := by
    refine isWeakEquivalence_map hle₁ (fun e _ _ hx ↦ hF' e _ hx) (fun e _ _ hx ↦ hF e _ hx)
      fun t ↦ ?_
    have hw : Canon.IsWeakEquivalence (baseChange.map ω (π := (F' t).ι ≫ v ≫ p)
        (π' := (F t).ι ≫ p) (fibreMap hle t) rfl) :=
      (h t).isWeakEquivalence_baseChange _
    have e : fibreMap hle₁ t ≫ (baseChangeMemberIso ω p (F t)).hom =
        (baseChangeMemberIso ω (v ≫ p) (F' t)).hom ≫ baseChange.map ω (π := (F' t).ι ≫ v ≫ p)
          (π' := (F t).ι ≫ p) (fibreMap hle t) rfl := rfl
    refine (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso
      (baseChangeMemberIso ω p (F t)).hom)).1 ?_
    rw [e]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp hw
  have hsnd := hS.isWeakEquivalence_baseChange (F := s) (π := ((mappingSimplex F).ι ≫ snd T S) ≫
    p) (π' := p) rfl
  have e : baseChange.map ω (π := (((mappingSimplex F').ι ≫ snd T E) ≫ v) ≫ p) (π' := p)
      (((mappingSimplex F').ι ≫ snd T E) ≫ v) rfl =
      (baseChangePartIso (mappingSimplex F') ω (v ≫ p)).hom ≫ map hle₁ ≫
        (baseChangePartIso (mappingSimplex F) ω p).inv ≫
          baseChange.map ω (π := ((mappingSimplex F).ι ≫ snd T S) ≫ p) (π' := p)
            ((mappingSimplex F).ι ≫ snd T S) rfl := rfl
  rw [e]
  exact (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)).comp
    (hmap.comp ((@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_inv _)).comp hsnd))

end mappingSimplex

end SSet
