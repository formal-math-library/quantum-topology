import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Natural dualities on retracts, shifts and full subcategories

A natural duality of `A` and `B` is a natural bijection between the maps `A ⟶ M` and the
functionals on the maps `M ⟶ B`. It passes to retracts `a` of `A` and `b` of `B` when maps between
the retract on one side and the whole object on the other factor through the retract, to shifts
of the two objects, and from a full subcategory to the ambient category.

## Main results

* `CategoryTheory.HasNatDuality`
* `CategoryTheory.HasNatDuality.of_retract`
* `CategoryTheory.HasNatDuality.of_shift`
* `CategoryTheory.HasNatDuality.of_fullSubcategory`
-/

noncomputable section

universe v u t

namespace CategoryTheory

variable {k : Type t} [CommRing k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  (P : ObjectProperty D) {A B : D}

/-- The maps `A ⟶ M` are, naturally in `M` with `P M`, the functionals on the maps `M ⟶ B`. -/
def HasNatDuality (k : Type t) [CommRing k] [Linear k D] (A B : D) : Prop :=
  ∃ Φ : ∀ M, (A ⟶ M) → Module.Dual k (M ⟶ B), (∀ M, P M → Function.Bijective (Φ M)) ∧
    ∀ ⦃M M'⦄, P M → P M' → ∀ (x : A ⟶ M) (f : M ⟶ M') (y : M' ⟶ B),
      Φ M' (x ≫ f) y = Φ M x (f ≫ y)

namespace HasNatDuality

variable {P}

/-- A natural duality of `A` and `B` restricts to retracts through which all maps from the one
to the other object factor. -/
theorem of_retract (hA : P A) (h : HasNatDuality P k A B)
    {a b : D} (i : a ⟶ A) (p : A ⟶ a) (hi : i ≫ p = 𝟙 a) (j : b ⟶ B) (q : B ⟶ b)
    (hj : j ≫ q = 𝟙 b) (hl : ∀ z : a ⟶ B, z ≫ q ≫ j = z) (hr : ∀ z : A ⟶ b, p ≫ i ≫ z = z) :
    HasNatDuality P k a b := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  have key : ∀ {M} (_ : P M) (x : A ⟶ M) (y : M ⟶ B), Φ M x y = Φ A (𝟙 A) (x ≫ y) :=
    fun hM x y => (congrArg (fun z => Φ _ z y) (Category.id_comp x).symm).trans
      (hnat hA hM (𝟙 A) x y)
  refine ⟨fun M x => (Φ M (p ≫ x)).comp (Linear.rightComp k M j), fun M hM => ⟨fun x x' h => ?_,
    fun l => ?_⟩, fun M M' hM hM' x f y => ?_⟩
  · have h' : Φ M (p ≫ x) = Φ M (p ≫ x') := LinearMap.ext fun y => by
      have e : ∀ w : a ⟶ M, Φ M (p ≫ w) y = Φ M (p ≫ w) ((y ≫ q) ≫ j) := fun w => by
        rw [key hM _ y, key hM _ ((y ≫ q) ≫ j)]
        simp only [Category.assoc]
        rw [← Category.assoc w y (q ≫ j), hl (w ≫ y)]
      rw [e x, e x']
      exact LinearMap.congr_fun h (y ≫ q)
    simpa [reassoc_of% hi] using congrArg (i ≫ ·) ((hbij M hM).1 h')
  · obtain ⟨x, hx⟩ := (hbij M hM).2 (l.comp (Linear.rightComp k M q))
    refine ⟨i ≫ x, LinearMap.ext fun y => ?_⟩
    have e : Φ M x (y ≫ j) = l y := by simp [hx, hj]
    rw [← e, key hM x (y ≫ j)]
    change Φ M (p ≫ i ≫ x) (y ≫ j) = _
    rw [key hM _ (y ≫ j)]
    simp only [Category.assoc]
    exact congrArg _ (by simpa using congrArg (· ≫ j) (hr (x ≫ y)))
  · change Φ M' (p ≫ x ≫ f) (y ≫ j) = Φ M (p ≫ x) ((f ≫ y) ≫ j)
    rw [← Category.assoc p x f, hnat hM hM' (p ≫ x) f, Category.assoc]

/-- A natural duality transfers along isomorphisms of the two objects. -/
theorem of_iso {a b : D} (e : a ≅ A) (e' : b ≅ B) (h : HasNatDuality P k A B) :
    HasNatDuality P k a b := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  let β : ∀ M, (M ⟶ b) ≃ₗ[k] (M ⟶ B) := fun M => Linear.homCongr k (Iso.refl M) e'
  refine ⟨fun M x => (Φ M (e.inv ≫ x)).comp (β M).toLinearMap,
    fun M hM => (β M).dualMap.bijective.comp ((hbij M hM).comp
      ((Iso.homFromEquiv e).bijective)), fun M M' hM hM' x f y => ?_⟩
  change Φ M' (e.inv ≫ x ≫ f) (β M' y) = Φ M (e.inv ≫ x) (β M (f ≫ y))
  rw [← Category.assoc, hnat hM hM']
  simp [β, Linear.homCongr]

/-- A natural duality on a full subcategory is one on the ambient category. -/
theorem of_fullSubcategory {A B : P.FullSubcategory}
    (Φ : ∀ M, (A ⟶ M) → Module.Dual k (M ⟶ B)) (hbij : ∀ M, Function.Bijective (Φ M))
    (hnat : ∀ ⦃M M'⦄ (x : A ⟶ M) (f : M ⟶ M') (y : M' ⟶ B), Φ M' (x ≫ f) y = Φ M x (f ≫ y)) :
    HasNatDuality P k A.obj B.obj := by
  classical
  let β : ∀ M (h : P M), (M ⟶ B.obj) ≃ₗ[k] ((⟨M, h⟩ : P.FullSubcategory) ⟶ B) := fun M h =>
    { toFun := fun y => ObjectProperty.homMk y
      invFun := fun y => y.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨fun M x => if h : P M then
      (Φ ⟨M, h⟩ (ObjectProperty.homMk x)).comp (β M h).toLinearMap else 0,
    fun M hM => ?_, fun M M' hM hM' x f y => ?_⟩
  · simp only [dif_pos hM]
    exact (β M hM).dualMap.bijective.comp ((hbij ⟨M, hM⟩).comp
      ⟨fun _ _ h => congrArg (fun g => g.hom) h, fun g => ⟨g.hom, rfl⟩⟩)
  · simp only [dif_pos hM, dif_pos hM']
    exact hnat (M := ⟨M, hM⟩) (M' := ⟨M', hM'⟩) (ObjectProperty.homMk x) (ObjectProperty.homMk f)
      (ObjectProperty.homMk y)

variable [HasShift D ℤ]

/-- A natural duality of `a` and `b` gives one of any two objects shifted to them. -/
theorem of_shift [P.IsStableUnderShift ℤ] (s : ℤ)
    [(shiftFunctor D s).Additive] [(shiftFunctor D s).Linear k] {a b a' b' : D}
    (e : a'⟦s⟧ ≅ a) (e' : b'⟦s⟧ ≅ b) (h : HasNatDuality P k a b) :
    HasNatDuality P k a' b' := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  let S := shiftFunctor D s
  have hS : S.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful S
  have hP : ∀ {M}, P M → P (M⟦s⟧) := fun hM => P.le_shift s _ hM
  let β : ∀ M, (M ⟶ b') ≃ₗ[k] (M⟦s⟧ ⟶ b) := fun M =>
    { toEquiv := hS.homEquiv.trans ((Iso.refl _).homCongr e')
      map_add' := fun y y' => by simp [S]
      map_smul' := fun r y => by simp [S] }
  refine ⟨fun M x => (Φ (M⟦s⟧) (e.inv ≫ S.map x)).comp (β M).toLinearMap,
    fun M hM => ?_, fun M M' hM hM' x f y => ?_⟩
  · convert (β M).dualMap.bijective.comp ((hbij _ (hP hM)).comp
      (hS.homEquiv.trans (e.homCongr (Iso.refl (M⟦s⟧)))).bijective) using 1
    funext x
    refine LinearMap.ext fun y => ?_
    simp [S]
  · change Φ _ (e.inv ≫ S.map (x ≫ f)) (β M' y) = Φ _ (e.inv ≫ S.map x) (β M (f ≫ y))
    rw [Functor.map_comp, ← Category.assoc, hnat (hP hM) (hP hM')]
    simp [β, S]

end HasNatDuality

end CategoryTheory
