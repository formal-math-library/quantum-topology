import Canon.Lemmas.DerivedGeometry.Covectors.Basic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis

/-!
# Conditions on covectors that are local for smooth maps

A condition on the covectors of smooth points of a prestack may be compatible with pullback along
smooth maps, as membership in a characteristic variety is. Then a covector of the prestack satisfies
it on one smooth chart if and only if it does on every other one.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.IsSmoothLocal`: compatible with pullback along smooth maps.
* `DerivedGeometry.ClassicalPrestack.HaveSmoothCoproduct`: two charts with a smooth fibre product.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsSmoothLocal.coordinates_iff`: independence of the chart.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- A condition on covectors of smooth points which map to `x`, in coordinates, is local for smooth
maps if it holds for a covector of the target exactly if this is the pullback of one of the source
for which it holds. -/
def IsSmoothLocal {x : X.obj} (P : ∀ ⦃w : X.obj⦄ ⦃n : ℕ⦄,
    CoordinateSystem k (X.p.obj w) (Fin n) → (w ⟶ x) → (Fin n → X.p.obj x) → Prop) : Prop :=
  ∀ ⦃w w' : X.obj⦄ ⦃n n' : ℕ⦄ (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (c' : CoordinateSystem k (X.p.obj w') (Fin n')) (m : w ⟶ w') (g : w' ⟶ x)
    (ζ : Fin n' → X.p.obj x), Algebra.Smooth k (X.p.obj w) →
      (X.p.map m).hom.toRingHom.Smooth → (P c' g ζ ↔ ∃ η : Fin n → X.p.obj x,
        (∀ i, ζ i = ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) * η l) ∧
          P c (m ≫ g) η)

/-- Two charts whose fibre product is smooth over both. -/
def HaveSmoothCoproduct (a b : X.obj) : Prop :=
  ∃ (c : X.obj) (m : a ⟶ c) (n : b ⟶ c),
    (∀ {y : X.obj} (f : a ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧ (X.p.map n).hom.toRingHom.Smooth

/-- The target of a smooth map from a smooth point is smooth. -/
theorem smooth_of_smooth_map {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)] {m : w ⟶ w'}
    (hm : (X.p.map m).hom.toRingHom.Smooth) : Algebra.Smooth k (X.p.obj w') := by
  rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap (X.p.map m).hom]
  exact (RingHom.smooth_algebraMap.2 inferInstance).comp hm

/-- Near a point with values in a field a smooth point has coordinates.  A chart that lifts along
thickenings still does so. -/
theorem exists_coordinates_near {w x : X.obj} [Algebra.Smooth k (X.p.obj w)]
    (hx : IsField (X.p.obj x)) (g : w ⟶ x) :
    ∃ (w' : X.obj) (m : w ⟶ w') (g' : w' ⟶ x) (n : ℕ) (_ : CoordinateSystem k (X.p.obj w') (Fin n)),
      m ≫ g' = g ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        (X.HasInfinitesimalLifting w → X.HasInfinitesimalLifting w') := by
  let R := X.p.obj w
  let := hx.toField
  obtain ⟨s, hs, hc⟩ := SatakeTheory.CoarseFunctor.Presentation.exists_finset_coordinates (k := k)
    (A := R) R
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ s, (X.p.map g).hom f ≠ 0 := by
    by_contra! h
    have h1 : Ideal.span (s : Set R) ≤ RingHom.ker (X.p.map g).hom.toRingHom := Ideal.span_le.2 h
    rw [hs] at h1
    exact one_ne_zero ((map_one (X.p.map g).hom).symm.trans (h1 (x := 1) trivial))
  obtain ⟨⟨n, ⟨c⟩⟩, -⟩ := hc f hf (Localization.Away f)
  obtain ⟨w', m, e, hm⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f)))
  let l : CommAlgCat.of k (Localization.Away f) ⟶ X.p.obj x :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := (X.p.map g).hom)
      (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact (isUnit_iff_ne_zero.2 hf0).pow n))
  obtain ⟨g', -, hg⟩ := X.exists_factor m g (e.inv ≫ l) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  refine ⟨w', m, g', n, (c.nonempty_of_algEquiv (CommAlgCat.algEquivOfIso e)).some, hg, ?_,
    fun h => h.away m f e hm⟩
  have he : (X.p.map m).hom.toRingHom = (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
      (algebraMap R (Localization.Away f)) := by
    rw [hm]
    rfl
  rw [he]
  exact (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)).comp
    (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

namespace IsSmoothLocal

variable {w w' x : X.obj} {P : ∀ ⦃w : X.obj⦄ ⦃n : ℕ⦄,
    CoordinateSystem k (X.p.obj w) (Fin n) → (w ⟶ x) → (Fin n → X.p.obj x) → Prop}
  (hP : IsSmoothLocal P) {n n' : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
  (c' : CoordinateSystem k (X.p.obj w') (Fin n')) (ξ : Covector x)

include hP

/-- A covector satisfies the condition on the source of a smooth map if and only if it does on the
target. -/
theorem coordinates_comp_iff [Algebra.Smooth k (X.p.obj w)] (m : w ⟶ w') (g : w' ⟶ x)
    (hm : (X.p.map m).hom.toRingHom.Smooth) :
    P c' g (ξ.coordinates c' g) ↔ P c (m ≫ g) (ξ.coordinates c (m ≫ g)) := by
  rw [hP c c' m g _ inferInstance hm]
  refine ⟨fun ⟨η, h, hη⟩ => ?_, fun h => ⟨_, ξ.coordinates_comp c c' m g, h⟩⟩
  rwa [eq_of_jacobian c c' hm.formallySmooth fun i => (ξ.coordinates_comp c c' m g i).symm.trans
    (h i)]

/-- **Independence of the chart**. -/
theorem coordinates_iff [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj w')]
    (hx : IsField (X.p.obj x)) (h : HaveSmoothCoproduct w w') (g : w ⟶ x) (g' : w' ⟶ x) :
    P c g (ξ.coordinates c g) ↔ P c' g' (ξ.coordinates c' g') := by
  obtain ⟨v, m, m', hv, hm, hm'⟩ := h
  obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := hv g g'
  have : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hm
  obtain ⟨v', j, t', d, e, rfl, hj, -⟩ := exists_coordinates_near hx t
  simp only [← Category.assoc]
  rw [← hP.coordinates_comp_iff c e ξ _ _ (by rw [Functor.map_comp]; exact hm.comp hj),
    ← hP.coordinates_comp_iff c' e ξ _ _ (by rw [Functor.map_comp]; exact hm'.comp hj)]

end IsSmoothLocal

end DerivedGeometry.ClassicalPrestack
