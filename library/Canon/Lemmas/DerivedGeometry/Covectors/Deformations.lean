import Canon.Lemmas.DerivedGeometry.Covectors.Basic

/-!
# Tangent vectors and deformations

A family of tangent vectors at a point of a prestack is a deformation of the point: a point over a
square-zero extension.  A covector has the same value on the tangent vectors and on the coefficients
of the deformation.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_deformation`: the deformation of a family.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k}

/-- The value of a covector on tangent vectors that correspond under a map of points. -/
theorem Covector.toFun_eq {v v' x : Y.obj} (ξ : Covector x) {h : v ⟶ x} {h' : v' ⟶ x} (m : v ⟶ v')
    (hm : m ≫ h' = h) {D : tangentVectors (Y.p.map h).hom} {D' : tangentVectors (Y.p.map h').hom}
    (hD : ∀ a, D'.1 ((Y.p.map m).hom a) = D.1 a) : ξ.toFun h D = ξ.toFun h' D' := by
  subst hm
  rw [← ξ.map_comp m h' D']
  exact congrArg _ (Subtype.ext (LinearMap.ext fun a => (hD a).symm))

/-- **Families of tangent vectors are deformations.** -/
theorem exists_deformation {v x : Y.obj} (h : v ⟶ x) {ι : Type u}
    (D : ι → tangentVectors (Y.p.map h).hom) :
    ∃ (v' : Y.obj) (n : v ⟶ v') (h' : v' ⟶ x)
      (e : Y.p.obj v' ≃ₐ[k] TrivSqZeroExt (Y.p.obj x) (ι → Y.p.obj x)), n ≫ h' = h ∧
        (∀ a, e ((Y.p.map n).hom a) = .inl ((Y.p.map h).hom a) + .inr fun i => (D i).1 a) ∧
          ∀ a, (Y.p.map h').hom a = (e a).fst := by
  let K := Y.p.obj x
  have h1 (i) : (D i).1 1 = 0 := by simpa using (D i).2 1 1
  let φ : Y.p.obj v →ₐ[k] TrivSqZeroExt K (ι → K) :=
    { toFun := fun a => .inl ((Y.p.map h).hom a) + .inr fun i => (D i).1 a
      map_one' := by ext <;> simp [h1]
      map_mul' := fun a b => by ext <;> simp [(D _).2 a b]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp
      commutes' := fun a => by
        have h2 (i) : (D i).1 (algebraMap k (Y.p.obj v) a) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
        ext <;> simp [h2, TrivSqZeroExt.algebraMap_eq_inl']
        rfl }
  obtain ⟨v', n, e, hn⟩ := Y.exists_lift_iso v (CommAlgCat.ofHom φ)
  obtain ⟨h', hh', hc⟩ := Y.exists_factor n h
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K (ι → K))) (by
      rw [hn, Category.assoc, Iso.hom_inv_id_assoc]
      ext a
      change _ = (φ a).fst
      simp [φ])
  let e' : Y.p.obj v' ≃ₐ[k] TrivSqZeroExt K (ι → K) := AlgEquiv.ofAlgHom e.inv.hom e.hom.hom
    (AlgHom.ext fun a => by simp) (AlgHom.ext fun a => by simp)
  refine ⟨v', n, h', e', hc, fun a => ?_, fun a => ?_⟩
  · rw [hn]
    change e.inv.hom (e.hom.hom (φ a)) = _
    simp [φ]
  · rw [hh']
    rfl

variable {v x : Y.obj} {h : v ⟶ x} {ι : Type u}
  {e : Y.p.obj v ≃ₐ[k] TrivSqZeroExt (Y.p.obj x) (ι → Y.p.obj x)}
  (he : ∀ a, (Y.p.map h).hom a = (e a).fst)

include he

theorem surjective_of_eq_fst : Function.Surjective (Y.p.map h).hom := fun c =>
  ⟨e.symm (.inl c), by simp [he]⟩

theorem mul_eq_zero_of_eq_fst {a b : Y.p.obj v} (ha : (Y.p.map h).hom a = 0)
    (hb : (Y.p.map h).hom b = 0) : a * b = 0 := by
  rw [he] at ha hb
  refine e.injective ?_
  rw [map_mul, map_zero]
  ext <;> simp [ha, hb]

/-- The coefficients of a deformation are tangent vectors. -/
theorem exists_tangentVector_eq_snd (i : ι) :
    ∃ D : tangentVectors (Y.p.map h).hom, ∀ a, D.1 a = (e a).snd i :=
  ⟨⟨{ toFun := fun a => (e a).snd i
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }, fun a b => by simp [he]⟩, fun a => rfl⟩

end DerivedGeometry.ClassicalPrestack
