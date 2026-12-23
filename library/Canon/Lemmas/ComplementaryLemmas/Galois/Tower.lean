import Canon.Lemmas.ComplementaryLemmas.Galois.Shear
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.FieldTheory.Normal.Basic

/-!
# Towers of normal extensions

An algebraic extension `Ω` of a field `K` that is the union of a sequence of normal extensions `L n`
gives a tower of spectra over `K` whose limit is the spectrum of `Ω`. Each automorphism of `Ω`
restricts to the steps of the tower, and each coherent sequence of automorphisms of the steps comes
from exactly one automorphism of `Ω`.

## Main results

* `ComplementaryLemmas.Galois.isLimitTowerCone`
* `ComplementaryLemmas.Galois.existsUnique_restrict`, `ComplementaryLemmas.Galois.existsUnique_extend`
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry CommRingCat Function Opposite

namespace ComplementaryLemmas.Galois

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (L : ℕ →o IntermediateField K Ω)

/-- A sequence of intermediate fields, as a sequence of rings. -/
def towerRing : ℕ ⥤ CommRingCat.{u} where
  obj n := .of (L n)
  map f := ofHom (IntermediateField.inclusion (L.monotone f.le)).toRingHom

/-- The inclusions in the big field. -/
def towerCocone : Cocone (towerRing L) where
  pt := .of Ω
  ι := { app := fun n => ofHom (L n).val.toRingHom }

variable {L}

/-- Compatible ring homomorphisms from the intermediate fields agree on common elements. -/
theorem cocone_app_eq (s : Cocone (towerRing L)) {n m : ℕ} {x : Ω} (hn : x ∈ L n) (hm : x ∈ L m) :
    s.ι.app n (⟨x, hn⟩ : L n) = s.ι.app m (⟨x, hm⟩ : L m) := by
  have h : ∀ {n m : ℕ} (_ : n ≤ m) (hn : x ∈ L n) (hm : x ∈ L m),
      s.ι.app n (⟨x, hn⟩ : L n) = s.ι.app m (⟨x, hm⟩ : L m) := fun hnm hn _ =>
    (DFunLike.congr_fun (congrArg Hom.hom (s.w (homOfLE hnm))) (⟨x, hn⟩ : L _)).symm
  exact (le_total n m).elim (fun h' => h h' hn hm) fun h' => (h h' hm hn).symm

/-- If the intermediate fields exhaust the big field, it is their colimit. -/
def isColimitTowerCocone (hL : ∀ x, ∃ n, x ∈ L n) : IsColimit (towerCocone L) := by
  choose N hN using hL
  exact
  { desc := fun s => ofHom
      { toFun := fun x => s.ι.app (N x) (⟨x, hN x⟩ : L (N x))
        map_one' := (s.ι.app (N 1)).hom.map_one
        map_mul' := fun x y => by
          have hx := L.monotone (le_max_left (N x) (N y)) (hN x)
          have hy := L.monotone (le_max_right (N x) (N y)) (hN y)
          rw [cocone_app_eq s (hN x) hx, cocone_app_eq s (hN y) hy,
            cocone_app_eq s (hN (x * y)) (mul_mem hx hy)]
          exact (s.ι.app _).hom.map_mul ⟨x, hx⟩ ⟨y, hy⟩
        map_zero' := (s.ι.app (N 0)).hom.map_zero
        map_add' := fun x y => by
          have hx := L.monotone (le_max_left (N x) (N y)) (hN x)
          have hy := L.monotone (le_max_right (N x) (N y)) (hN y)
          rw [cocone_app_eq s (hN x) hx, cocone_app_eq s (hN y) hy,
            cocone_app_eq s (hN (x + y)) (add_mem hx hy)]
          exact (s.ι.app _).hom.map_add ⟨x, hx⟩ ⟨y, hy⟩ }
    fac := fun s n => CommRingCat.hom_ext (RingHom.ext fun x : L n =>
      cocone_app_eq s (hN x) x.2)
    uniq := fun s f hf => by
      ext x
      exact DFunLike.congr_fun (congrArg Hom.hom (hf (N x))) (⟨x, hN x⟩ : L (N x)) }

variable (L) in
/-- The tower of the spectra of a sequence of intermediate fields. -/
def tower : ℕᵒᵖ ⥤ Over (Spec (.of K)) where
  obj n := Over.mk (specMap K (L n.unop))
  map f := Over.homMk (Spec.map ((towerRing L).map f.unop)) (by
    exact (Spec.map_comp _ _).symm)
  map_id n := Over.OverMorphism.ext (by
    exact ((towerRing L).op ⋙ Scheme.Spec).map_id n)
  map_comp f g := Over.OverMorphism.ext (by
    exact ((towerRing L).op ⋙ Scheme.Spec).map_comp f g)

variable (L) in
/-- The spectrum of the big field over the tower. -/
def towerCone : Cone (tower L) where
  pt := Over.mk (specMap K Ω)
  π :=
    { app := fun n => Over.homMk (Spec.map ((towerCocone L).ι.app n.unop)) (by
        exact (Spec.map_comp _ _).symm)
      naturality := fun n m f => Over.OverMorphism.ext (by
        exact (Scheme.Spec.mapCone (towerCocone L).op).π.naturality f) }

/-- The spectrum of the union of the intermediate fields is the limit of the tower. -/
def isLimitTowerCone (hL : ∀ x, ∃ n, x ∈ L n) : IsLimit (towerCone L) := by
  have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected (C := ℕᵒᵖ)
  refine isLimitOfReflects (Over.forget (Spec (.of K))) ?_
  exact isLimitOfPreserves Scheme.Spec (isColimitTowerCocone hL).op

/-- A coherent family of automorphisms of the steps of a diagram comes from exactly one automorphism
of its limit. -/
theorem existsUnique_extend {J C : Type*} [Category J] [Category C] {D : J ⥤ C} {c : Cone D}
    (hc : IsLimit c) (ψ : ∀ j, Aut (D.obj j))
    (hψ : ∀ {j k} (f : j ⟶ k), D.map f ≫ (ψ k).hom = (ψ j).hom ≫ D.map f) :
    ∃! φ : Aut c.pt, ∀ j, φ.hom ≫ c.π.app j = c.π.app j ≫ (ψ j).hom := by
  let α : D ≅ D := NatIso.ofComponents (fun j => ψ j) fun f => hψ f
  refine ⟨hc.conePointsIsoOfNatIso hc α, fun j => hc.conePointsIsoOfNatIso_hom_comp hc α j,
    fun φ hφ => Iso.ext (hc.hom_ext fun j => ?_)⟩
  rw [hφ j]
  exact (hc.conePointsIsoOfNatIso_hom_comp hc α j).symm

section Restrict

variable {E : Type u} [Field E] [Algebra K E] [Algebra E Ω] [Algebra.IsAlgebraic K Ω]

/-- Automorphisms of spectra commute with the projection exactly when the automorphisms of the
fields commute with the inclusion. -/
theorem comm_iff [Algebra.IsAlgebraic K E] (φ : Aut (Over.mk (specMap K Ω)))
    (ψ : Aut (Over.mk (specMap K E))) :
    φ.hom.left ≫ specMap E Ω = specMap E Ω ≫ ψ.hom.left ↔
      ∀ a : E, autEquiv K Ω φ (algebraMap E Ω a) = algebraMap E Ω (autEquiv K E ψ a) := by
  have h1 : φ.hom.left = Spec.map (ofHom (autEquiv K Ω φ).toRingHom) :=
    (map_algHomOfHom K Ω φ.hom).symm
  have h2 : ψ.hom.left = Spec.map (ofHom (autEquiv K E ψ).toRingHom) :=
    (map_algHomOfHom K E ψ.hom).symm
  rw [h1, h2, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  exact ⟨fun h a => DFunLike.congr_fun (congrArg Hom.hom h) a,
    fun h => CommRingCat.hom_ext (RingHom.ext h)⟩

/-- An automorphism of an algebraic extension restricts to each normal intermediate extension, in
exactly one way. -/
theorem existsUnique_restrict [IsScalarTower K E Ω] [Normal K E]
    (φ : Aut (Over.mk (specMap K Ω))) :
    ∃! ψ : Aut (Over.mk (specMap K E)),
      φ.hom.left ≫ specMap E Ω = specMap E Ω ≫ ψ.hom.left := by
  refine ⟨(autEquiv K E).symm ((autEquiv K Ω φ).restrictNormal E), ?_, fun ψ hψ => ?_⟩
  · refine (comm_iff φ _).2 fun a => ?_
    rw [Equiv.apply_symm_apply]
    exact ((autEquiv K Ω φ).restrictNormal_commutes E a).symm
  · rw [Equiv.eq_symm_apply]
    refine AlgHom.ext fun a => (algebraMap E Ω).injective ?_
    rw [← (comm_iff φ ψ).1 hψ a]
    exact ((autEquiv K Ω φ).restrictNormal_commutes E a).symm

end Restrict

end ComplementaryLemmas.Galois
