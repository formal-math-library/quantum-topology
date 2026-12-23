import Canon.Lemmas.DerivedGeometry.Covectors.TangentVectors
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat

/-!
# Vertical derivations of points of a prestack

A derivation of the algebra of a point is vertical if the deformation of the point along it is
isomorphic to the constant one. It extends to fibre products.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.IsVertical`: vertical derivations.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsVertical.exists_extension`: their extensions.
* `DerivedGeometry.ClassicalPrestack.faithfullyFlat_of_coproduct`: fibre products of a chart.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w : X.obj}

/-- A derivation of the algebra of a point is vertical if it is the difference of two morphisms to a
deformation of the point. -/
def IsVertical (D : X.p.obj w →ₗ[k] X.p.obj w) : Prop :=
  ∃ (t : X.obj) (a b : w ⟶ t) (p : t ⟶ w) (E : X.p.obj t →ₗ[k] X.p.obj w),
    E ∈ tangentVectors (X.p.map p).hom ∧ a ≫ p = 𝟙 w ∧ b ≫ p = 𝟙 w ∧
      (∀ r, E ((X.p.map a).hom r) = 0) ∧ ∀ r, E ((X.p.map b).hom r) = D r

/-- **Vertical derivations extend to fibre products**, constant along the other factor. -/
theorem IsVertical.exists_extension {D : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D)
    {w' v : X.obj} {m : w ⟶ v} {n : w' ⟶ v}
    (hv : ∀ {y : X.obj} (f : w ⟶ y) (g : w' ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    ∃ P : Derivation k (X.p.obj v) (X.p.obj v), (∀ r, P ((X.p.map m).hom r) =
      (X.p.map m).hom (D r)) ∧ ∀ r, P ((X.p.map n).hom r) = 0 := by
  obtain ⟨t, a, b, p, E, hE, ha, hb, hEa, hEb⟩ := hD
  let S := X.p.obj v
  let μ := (X.p.map m).hom
  obtain ⟨s, i, e, hi⟩ := X.exists_lift_iso v (S := .of k (DualNumber S))
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k S S))
  have he : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
  obtain ⟨q, hq, hiq⟩ := X.exists_factor i (𝟙 v)
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k S S)) (by
      rw [hi, Category.assoc, reassoc_of% he, CategoryTheory.Functor.map_id]
      rfl)
  have h1 : E 1 = 0 := by simpa using hE 1 1
  let α : X.p.obj t →ₐ[k] DualNumber S :=
    { toFun := fun x => .inl (μ ((X.p.map p).hom x)) + .inr (μ (E x))
      map_one' := by ext <;> simp [h1]
      map_mul' := fun x y => by ext <;> simp [hE x y, mul_comm (μ (E x))]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp
      commutes' := fun x => by
        rw [Algebra.algebraMap_eq_smul_one, E.map_smul, h1]
        ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  have hap (r) : (X.p.map p).hom ((X.p.map a).hom r) = r := by
    have := congrArg X.p.map ha
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom this) r
  obtain ⟨χ, hχ, haχ⟩ := X.exists_factor a (m ≫ i) (CommAlgCat.ofHom α ≫ e.hom) (by
    rw [Functor.map_comp, hi, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ e.hom) (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_))
    change _ = TrivSqZeroExt.inl (μ ((X.p.map p).hom ((X.p.map a).hom r))) +
      TrivSqZeroExt.inr (μ (E ((X.p.map a).hom r)))
    rw [hEa, map_zero, TrivSqZeroExt.inr_zero, add_zero, hap]
    rfl)
  have hχq : χ ≫ q = p ≫ m := X.hom_ext_of_factor a (by
    rw [Functor.map_comp, hχ, hq, Category.assoc, reassoc_of% he, Functor.map_comp]
    ext x
    simp [α, μ]) (by
      rw [← Category.assoc, haχ, Category.assoc, hiq, Category.comp_id, ← Category.assoc, ha,
        Category.id_comp])
  obtain ⟨h, ⟨hm, hn⟩, -⟩ := hv (b ≫ χ) (n ≫ i)
  have hhq : h ≫ q = 𝟙 v := (hv m n).unique
    ⟨by rw [← Category.assoc, hm, Category.assoc, hχq, ← Category.assoc, hb, Category.id_comp],
      by rw [← Category.assoc, hn, Category.assoc, hiq, Category.comp_id]⟩
    ⟨Category.comp_id m, Category.comp_id n⟩
  let β : S →ₐ[k] DualNumber S := (X.p.map h ≫ e.inv).hom
  have hβ (x : S) : (β x).fst = x := by
    have := congrArg X.p.map hhq
    rw [Functor.map_comp, hq, ← Category.assoc, CategoryTheory.Functor.map_id] at this
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom this) x
  have hβm (r) : β (μ r) = α ((X.p.map b).hom r) := by
    have h2 : X.p.map m ≫ X.p.map h ≫ e.inv = X.p.map b ≫ CommAlgCat.ofHom α := by
      rw [← Category.assoc, ← Functor.map_comp, hm, Functor.map_comp, hχ, Category.assoc,
        Category.assoc, he, Category.comp_id]
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h2) r
  have hβn (r) : β ((X.p.map n).hom r) = TrivSqZeroExt.inl ((X.p.map n).hom r) := by
    have h2 : X.p.map n ≫ X.p.map h ≫ e.inv =
        X.p.map n ≫ CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k S S) := by
      rw [← Category.assoc, ← Functor.map_comp, hn, Functor.map_comp, hi, Category.assoc,
        Category.assoc, he, Category.comp_id]
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h2) r
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom S S).restrictScalars k ∘ₗ β.toLinearMap)
    fun x y => ?_, fun r => ?_, fun r => ?_⟩
  · simp [hβ, mul_comm]
  · change (β (μ r)).snd = μ (D r)
    rw [hβm, ← hEb]
    simp [α]
  · change (β ((X.p.map n).hom r)).snd = 0
    rw [hβn, TrivSqZeroExt.snd_inl]

/-- A chart with a smooth fibre product with itself is faithfully flat below it. -/
theorem faithfullyFlat_of_coproduct {v : X.obj} {m n : w ⟶ v}
    (hv : ∀ {y : X.obj} (f : w ⟶ y) (g : w ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hm : (X.p.map m).hom.toRingHom.Smooth) :
    letI := (X.p.map m).hom.toRingHom.toAlgebra
    Module.FaithfullyFlat (X.p.obj w) (X.p.obj v) := by
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have : Algebra.Smooth (X.p.obj w) (X.p.obj v) := hm
  obtain ⟨d, ⟨hd, -⟩, -⟩ := hv (𝟙 w) (𝟙 w)
  have hd' : (X.p.map d).hom.toRingHom.comp (algebraMap (X.p.obj w) (X.p.obj v)) =
      RingHom.id _ := by
    have := congrArg X.p.map hd
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact congrArg (fun f => (CommAlgCat.Hom.hom f).toRingHom) this
  exact .of_comap_surjective fun q => ⟨PrimeSpectrum.comap (X.p.map d).hom.toRingHom q, by
    rw [← PrimeSpectrum.comap_comp_apply, hd', PrimeSpectrum.comap_id]⟩

end DerivedGeometry.ClassicalPrestack

end
