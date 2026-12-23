import Canon.Lemmas.DerivedGeometry.Covectors.Chart
import Canon.Lemmas.DerivedGeometry.Covectors.Pullback

/-!
# Extensions of covectors of prestacks

A covector of a prestack at a point over a field with a smooth chart extends to all points to which
this one maps, compatibly.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.isExtension_of_coordinates`: extensions on a chart.
* `DerivedGeometry.ClassicalPrestack.Covector.exists_extensions`: existence.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w x y : X.obj} {n : ℕ}
  (c : CoordinateSystem k (X.p.obj w) (Fin n))

/-- An extension over the same algebra is the covector itself. -/
theorem IsExtension.eq_of_id {ξ ζ : Covector x} (h : ξ.IsExtension (𝟙 x) ζ) : ζ = ξ := by
  have h1 : ζ.toFun = ξ.toFun := funext fun w => funext fun g => LinearMap.ext fun D => by
    have h2 := h g D ⟨D.1, by rw [Category.comp_id]; exact D.2⟩ fun a => by
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [CategoryTheory.Functor.map_id] at h2
    exact (toFun_congr ζ (Category.comp_id g).symm rfl).trans h2
  cases ζ
  cases ξ
  congr

/-- A covector at a point over a field has the same value on all lifts of a tangent vector with
values in a larger algebra. -/
theorem hasLiftValues (hx : IsField (X.p.obj x)) (ξ : Covector x)
    (hc : ∃ (v : X.obj) (m n : w ⟶ v), ∀ ⦃y : X.obj⦄ (f g : w ⟶ y),
      ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g) (g : w ⟶ x) (m : x ⟶ y) :
    HasLiftValues c (g ≫ m) fun l => (X.p.map m).hom (ξ.coordinates c g l) := by
  obtain ⟨v, i, i', hv⟩ := hc
  intro t p f f' hf hf' E hE
  obtain ⟨u, ⟨rfl, rfl⟩, -⟩ := hv f f'
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hv g g
  have hup : u ≫ p = r ≫ m := (hv (g ≫ m) (g ≫ m)).unique
    ⟨(Category.assoc _ _ _).symm.trans hf, (Category.assoc _ _ _).symm.trans hf'⟩
    ⟨by rw [← Category.assoc, hr], by rw [← Category.assoc, hr']⟩
  let := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj x) (X.p.obj y) :=
    .of_algebraMap_eq fun a => ((X.p.map m).hom.commutes a).symm
  have : Module.Projective (X.p.obj x) (X.p.obj y) := by
    let := hx.toField
    exact Module.Projective.of_free
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (X.p.obj x) _).1 fun φ => ?_)
  have hpu (a) : (X.p.map p).hom ((X.p.map u).hom a) = (X.p.map m).hom ((X.p.map r).hom a) := by
    have := congrArg (fun h => (X.p.map h).hom a) hup
    rwa [Functor.map_comp, Functor.map_comp] at this
  have hsmul (a : X.p.obj x) (b : X.p.obj y) : φ ((X.p.map m).hom a * b) = a * φ b :=
    φ.map_smul a b
  let D : tangentVectors (X.p.map r).hom :=
    ⟨φ.restrictScalars k ∘ₗ E ∘ₗ (X.p.map u).hom.toLinearMap, fun a b => by
      simp [hE _ _, hpu, hsmul]⟩
  have h1 := ξ.toFun_eq_sum c i r D
  rw [ξ.toFun_eq_sum c i' r D, hr, hr'] at h1
  rw [map_sub, map_sum, map_sum, sub_eq_zero]
  simp only [mul_comm _ ((X.p.map m).hom _), hsmul, Functor.map_comp]
  simp only [mul_comm _ (ξ.coordinates c g _)] at h1
  exact h1.symm

/-- A covector extends another one if it does so in coordinates on a chart. -/
theorem isExtension_of_coordinates (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {ξ : Covector x} {ζ : Covector y} (g : w ⟶ x) (m : x ⟶ y)
    (h : ∀ l, ζ.coordinates c (g ≫ m) l = (X.p.map m).hom (ξ.coordinates c g l)) :
    ξ.IsExtension m ζ := by
  intro w' g' D E hE
  obtain ⟨v, i, j, hv⟩ := hc w'
  obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := hv g g'
  obtain ⟨F, hF, hFD⟩ := exists_tangentVector_comp_eq
    (formallySmooth_of_coproduct hw i j fun _ f g => hv f g) (X.p.map t).hom (D := D.1)
      (by rw [← CommAlgCat.hom_comp, ← Functor.map_comp]; exact D.2)
  let F' : tangentVectors (X.p.map (t ≫ m)).hom := ⟨(X.p.map m).hom.toLinearMap ∘ₗ F,
    fun a b => by simp [hF a b]⟩
  have h1 : ξ.toFun (j ≫ t) D = ξ.toFun t ⟨F, hF⟩ :=
    (toFun_congr ξ rfl hFD.symm).trans (ξ.map_comp j t ⟨F, hF⟩)
  have h2 : ζ.toFun ((j ≫ t) ≫ m) E = ζ.toFun (t ≫ m) F' :=
    (toFun_congr ζ (Category.assoc _ _ _) (LinearMap.ext fun a => by
      rw [hE, ← hFD]
      rfl)).trans (ζ.map_comp j (t ≫ m) F')
  rw [h1, h2, ξ.toFun_eq_sum c i, ζ.toFun_eq_sum c i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ← h, Category.assoc]
  rfl

/-- **Covectors at a point over a field extend**, compatibly, to all points to which it maps, if the
point has a smooth chart. -/
theorem exists_extensions (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hx : IsField (X.p.obj x)) (g : w ⟶ x) (ξ : Covector x) :
    ∃ ζ : ∀ ⦃y : X.obj⦄, (x ⟶ y) → Covector y, ζ (𝟙 x) = ξ ∧
      ∀ ⦃y z : X.obj⦄ (m : x ⟶ y) (n : y ⟶ z), (ζ m).IsExtension n (ζ (m ≫ n)) := by
  choose ζ hζ using fun (y : X.obj) (m : x ⟶ y) =>
    (hasLiftValues c hx ξ (hc w) g m).exists_covector hw hc
  refine ⟨fun y m => ζ y m, ?_, fun y z m n => isExtension_of_coordinates c hw hc (g ≫ m) n
    fun l => ?_⟩
  · exact (isExtension_of_coordinates c hw hc g (𝟙 x) fun l => by rw [hζ]).eq_of_id
  · rw [Category.assoc, hζ, hζ, Functor.map_comp]
    rfl

end DerivedGeometry.ClassicalPrestack.Covector
