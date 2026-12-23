import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Vertical
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# K-flat complexes as the category over one scheme and one point

The category of operators of K-flat complexes over a scheme and the pointed set with one point
other than the base point is the category of K-flat complexes of quasi-coherent sheaves on the
scheme, and the tuples of quasi-isomorphisms in it are the quasi-isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.KFlatTuple.fibreFunctor`: the equivalence.
* `AlgebraicGeometry.Scheme.KFlatTuple.verticalQuasiIso_ofHoms_iff`.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X : P.FullSubcategory}

/-- A tuple of maps of complexes is in the vertical class exactly when it consists of
quasi-isomorphisms. -/
theorem verticalQuasiIso_ofHoms_iff {n : ℕ}
    {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : ∀ i, K i ⟶ L i) :
    verticalQuasiIso P (ofHoms φ) ↔ ∀ i, QuasiIso (φ i).hom := by
  refine ⟨fun h => ?_, fun h => .of_quasiIso _ _ _ _ φ h⟩
  generalize hg : ofHoms φ = g at h
  cases h with
  | of_quasiIso X n K L ψ hψ =>
    obtain rfl := ofHoms_injective hg
    exact hψ

variable (X) in
/-- A K-flat complex as a tuple of one complex over its scheme. -/
def fibreFunctor :
    (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      (proj.{u} (P := P)).Fiber ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}) where
  obj K := ⟨⟨X, 1, fun _ => K⟩, rfl⟩
  map {K L} φ := ⟨ofHoms fun _ => φ,
    isHomLift_ofHoms (K := fun _ : Fin 1 => K) (L := fun _ : Fin 1 => L) fun _ => φ⟩
  map_id K := Subtype.ext (ofHoms_id (K := fun _ : Fin 1 => K))
  map_comp {K L M} φ ψ := Subtype.ext
    (ofHoms_comp (K := fun _ : Fin 1 => K) (L := fun _ : Fin 1 => L) (M := fun _ : Fin 1 => M)
      (fun _ => φ) (fun _ => ψ))

instance faithful_fibreFunctor : (fibreFunctor X).Faithful where
  map_injective {K L} φ ψ h :=
    congrFun (ofHoms_injective (K := fun _ : Fin 1 => K) (L := fun _ : Fin 1 => L)
      (congrArg Subtype.val h)) 0

instance full_fibreFunctor : (fibreFunctor X).Full where
  map_surjective {K L} f := by
    obtain ⟨f, hf⟩ := f
    have e : (proj.{u} (P := P)).map f = 𝟙 _ :=
      (IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1})) f).trans
        ((Category.id_comp _).trans (Category.id_comp _))
    obtain ⟨φ, hφ⟩ := exists_ofHoms_eq f (congrArg (fun t : _ × _ => t.1.unop.hom) e)
      (congrArg Prod.snd e)
    refine ⟨φ 0, Subtype.ext (Eq.trans ?_ hφ)⟩
    exact congrArg ofHoms (funext fun i => by rw [Fin.fin_one_eq_zero i])

instance essSurj_fibreFunctor : (fibreFunctor X).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨X', n, K⟩, h⟩ := a
    obtain rfl : X' = X := congrArg (fun t : _ × _ => t.1.unop) h
    obtain rfl : n = 1 := congrArg (fun t : _ × FinPtd.{u + 1} => t.2.card) h
    refine ⟨K 0, ⟨eqToIso ?_⟩⟩
    exact Subtype.ext (congrArg (KFlatTuple.mk X' 1) (funext fun i => by
      rw [Fin.fin_one_eq_zero i]))

instance isEquivalence_fibreFunctor : (fibreFunctor X).IsEquivalence where

/-- A map of K-flat complexes gives a morphism in the vertical class exactly when it is a
quasi-isomorphism. -/
theorem verticalQuasiIso_fibreFunctor_map_iff
    ⦃K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory⦄ (φ : K ⟶ L) :
    verticalQuasiIso P ((fibreFunctor X).map φ).1 ↔ QuasiIso φ.hom :=
  (verticalQuasiIso_ofHoms_iff (K := fun _ : Fin 1 => K) (L := fun _ : Fin 1 => L)
    fun _ => φ).trans ⟨fun h => h 0, fun h _ => h⟩

end AlgebraicGeometry.Scheme.KFlatTuple
