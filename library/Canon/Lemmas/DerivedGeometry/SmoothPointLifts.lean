import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.Flat

/-!
# Points of prestacks over smooth algebras

A point of a prestack in groupoids gives one over the tensor product of its algebra with another
one, and two maps from a point have a common target over the tensor product.  Maps out of a point
lift along thickenings if they do so for a point over which its algebra is smooth.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_tensorPoint`
* `DerivedGeometry.ClassicalPrestack.exists_pushoutPoint`
* `DerivedGeometry.ClassicalPrestack.exists_smooth_lift`
* `DerivedGeometry.ClassicalPrestack.exists_smooth_away`
-/

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- **A point over the tensor product** of its algebra with another one. -/
theorem exists_tensorPoint (a : X.obj) (J : Type u) [CommRing J] [Algebra k J] :
    ∃ (b : X.obj) (n : a ⟶ b) (j : J →ₐ[k] X.p.obj b),
      (∀ {S : CommAlgCat.{u} k} (α : X.p.obj a ⟶ S) (β : J →ₐ[k] S),
        ∃! γ : X.p.obj b ⟶ S, X.p.map n ≫ γ = α ∧ γ.hom.comp j = β) ∧
      (Algebra.Smooth k J → (X.p.map n).hom.toRingHom.Smooth) := by
  obtain ⟨b, n, e, hn⟩ := X.exists_lift_iso a (S := .of k (X.p.obj a ⊗[k] J))
    (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
  refine ⟨b, n, e.hom.hom.comp Algebra.TensorProduct.includeRight, fun {S} α β ↦ ?_, fun hJ ↦ ?_⟩
  · have hl (x y) : Commute (α.hom x) (β y) := .all _ _
    refine ⟨e.inv ≫ CommAlgCat.ofHom (Algebra.TensorProduct.lift α.hom β hl), ⟨?_, ?_⟩, ?_⟩
    · rw [hn, Category.assoc, Iso.hom_inv_id_assoc]
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft α.hom β hl)
    · ext x
      simp
    · rintro γ ⟨rfl, rfl⟩
      rw [Iso.eq_inv_comp]
      refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)
      · refine Eq.trans ?_ (Algebra.TensorProduct.lift_comp_includeLeft _ _ hl).symm
        rw [hn]
        rfl
      · exact (Algebra.TensorProduct.lift_comp_includeRight _ _ hl).symm
  · rw [hn]
    have h : (Algebra.TensorProduct.includeLeft : X.p.obj a →ₐ[k]
        X.p.obj a ⊗[k] J).toRingHom.Smooth := RingHom.smooth_algebraMap.2 inferInstance
    exact h.comp (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

/-- **Two maps from a point have a common target**; smooth coverings change to smooth coverings. -/
theorem exists_pushoutPoint {a b c : X.obj} (m : a ⟶ b) (n : a ⟶ c)
    (h : (X.p.map n).hom.toRingHom.Smooth)
    (h' : Function.Surjective (PrimeSpectrum.comap (X.p.map n).hom.toRingHom)) :
    ∃ (d : X.obj) (l : b ⟶ d) (r : c ⟶ d), m ≫ l = n ≫ r ∧
      (X.p.map l).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap (X.p.map l).hom.toRingHom) := by
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  let _ := (X.p.map n).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj a) (X.p.obj b) :=
    .of_algebraMap_eq fun r ↦ ((X.p.map m).hom.commutes r).symm
  have : IsScalarTower k (X.p.obj a) (X.p.obj c) :=
    .of_algebraMap_eq fun r ↦ ((X.p.map n).hom.commutes r).symm
  have : Algebra.Smooth (X.p.obj a) (X.p.obj c) := h
  have : Module.FaithfullyFlat (X.p.obj a) (X.p.obj c) := .of_comap_surjective h'
  let T := X.p.obj b ⊗[X.p.obj a] X.p.obj c
  obtain ⟨d, l, e, hl⟩ := X.exists_lift_iso b (S := .of k T)
    (CommAlgCat.ofHom ((Algebra.ofId (X.p.obj b) T).restrictScalars k))
  obtain ⟨r, -, hr⟩ := X.exists_factor n (m ≫ l) (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight : X.p.obj c →ₐ[X.p.obj a] T).restrictScalars k) ≫ e.hom)
    (by
      rw [X.p.map_comp, hl, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ e.hom) (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_))
      exact (Algebra.TensorProduct.includeRight (R := X.p.obj a) (A := X.p.obj b)
        (B := X.p.obj c)).commutes x |>.symm)
  have he : Function.Bijective e.hom.hom.toRingHom := (CommAlgCat.algEquivOfIso e).bijective
  have hl' : (X.p.map l).hom.toRingHom = e.hom.hom.toRingHom.comp (algebraMap (X.p.obj b) T) := by
    rw [hl]
    rfl
  refine ⟨d, l, r, hr.symm, ?_, ?_⟩ <;> rw [hl']
  · exact (RingHom.smooth_algebraMap.2 inferInstance).comp (.of_bijective he)
  · exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
      (RingHom.FaithfullyFlat.stableUnderComposition _ _
        (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance) (.of_bijective he))).2

/-- **Maps lift along thickenings** if they do so over a smooth map of algebras. -/
theorem exists_smooth_lift {a b t t₀ : X.obj} {n : a ⟶ b} (hn : (X.p.map n).hom.toRingHom.Smooth)
    (p : t ⟶ t₀) (hp : Function.Surjective (X.p.map p).hom)
    (hp' : ∀ x y, (X.p.map p).hom x = 0 → (X.p.map p).hom y = 0 → x * y = 0) {g : a ⟶ t}
    {f : b ⟶ t₀} (h : g ≫ p = n ≫ f) : ∃ g' : b ⟶ t, n ≫ g' = g ∧ g' ≫ p = f := by
  let _ := (X.p.map n).hom.toRingHom.toAlgebra
  let _ := (X.p.map g).hom.toRingHom.toAlgebra
  let _ := (X.p.map (g ≫ p)).hom.toRingHom.toAlgebra
  have : Algebra.Smooth (X.p.obj a) (X.p.obj b) := hn
  let f' : X.p.obj b →ₐ[X.p.obj a] X.p.obj t₀ := { (X.p.map f).hom.toRingHom with
    commutes' := fun r ↦ by
      have h1 := congrArg (fun m ↦ (X.p.map m).hom r) h
      rw [X.p.map_comp n f] at h1
      exact h1.symm }
  let p' : X.p.obj t →ₐ[X.p.obj a] X.p.obj t₀ := { (X.p.map p).hom.toRingHom with
    commutes' := fun r ↦ congrArg (fun m ↦ m.hom r) (X.p.map_comp g p).symm }
  have hnil : IsNilpotent (RingHom.ker (p' : X.p.obj t →+* X.p.obj t₀)) := ⟨2, by
    rw [pow_two]
    exact le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy ↦ hp' x y hx hy)⟩
  let l := Algebra.FormallySmooth.liftOfSurjective f' p' hp hnil
  obtain ⟨g', hg', hng⟩ := X.exists_factor n g (CommAlgCat.ofHom { l.toRingHom with
    commutes' := fun r ↦ (congrArg l ((X.p.map n).hom.commutes r).symm).trans
      ((l.commutes _).trans ((X.p.map g).hom.commutes r)) })
    (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ (l.commutes x).symm))
  refine ⟨g', hng, X.hom_ext_of_factor n ?_ (by rw [← Category.assoc, hng, h])⟩
  rw [X.p.map_comp, hg']
  exact CommAlgCat.hom_ext (AlgHom.ext fun x ↦
    Algebra.FormallySmooth.liftOfSurjective_apply f' p' hp hnil x)

/-- **Localisation of a point** near a prime. -/
theorem exists_smooth_away (a : X.obj) {U : Set (PrimeSpectrum (X.p.obj a))} (hU : IsOpen U)
    {p : PrimeSpectrum (X.p.obj a)} (hp : p ∈ U) :
    ∃ (b : X.obj) (m : a ⟶ b), (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
      Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ⊆ U := by
  obtain ⟨_, ⟨g, rfl⟩, hg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a (S := .of k (Localization.Away g))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) _))
  have he : Function.Bijective e.hom.hom.toRingHom := (CommAlgCat.algEquivOfIso e).bijective
  have hm' : (X.p.map m).hom.toRingHom =
      e.hom.hom.toRingHom.comp (algebraMap (X.p.obj a) (Localization.Away g)) := by
    rw [hm]
    rfl
  have hr : Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) =
      PrimeSpectrum.basicOpen g := by
    rw [hm', PrimeSpectrum.comap_comp, ← PrimeSpectrum.localization_away_comap_range
      (Localization.Away g) g]
    exact Function.Surjective.range_comp
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 (.of_bijective he)).2 _
  refine ⟨b, m, ?_, hr ▸ hg, hr ▸ hgU⟩
  rw [hm']
  have := Algebra.Etale.of_isLocalizationAway (A := Localization.Away g) g
  exact (RingHom.smooth_algebraMap.2 inferInstance).comp (.of_bijective he)

end DerivedGeometry.ClassicalPrestack

end
