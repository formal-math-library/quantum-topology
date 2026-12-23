/-
The cells of a slab with two circles as images of pairs of cells at the circles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabSpan
import Canon.FusionFieldTheory.Proofs.Boundary.IdempotentSplitting
import Canon.Lemmas.FusionFieldTheory.Boundary.IdempotentSpan
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.FusionFieldTheory.FunctorAdditive
import Mathlib.RepresentationTheory.Maschke

/-!
# The cells of two circles as images of pairs

Let a functor `W` of pairs of labels at a circle give labels at two circles, commute with
composition and take the labels of a pair to the functor they induce. Then it takes a pair `(x, y)`
to the slab `P x ≫ y`, is additive in each of the two, multiplies scalars in each by one function
and its images of the pairs of loops at two circles span the endomorphisms of their slab.

* `FusionFieldTheory.Handles.nonempty_pairObj_iso`: its values.
* `FusionFieldTheory.Handles.additive_pairLeft`, `additive_pairRight`: **it is additive.**
* `FusionFieldTheory.Handles.pairHom_eq_sum`: **the endomorphisms are spanned by pairs of loops.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w

noncomputable section

namespace FusionFieldTheory.Handles

open TensorCat.FinTensorCat (vect)

variable {k : Type w} [Field k]

/-- The endomorphisms of the unit have finite biproducts. -/
theorem hasFiniteBiproducts_regularHom :
    HasFiniteBiproducts (regular (vect k) ⟶ regular (vect k)) := by
  have := isEquivalence_evalUnit_vect (k := k) (regular (vect k))
  have : HasFiniteProducts (FinBimodCat.regular (vect k)).carrier :=
    inferInstanceAs (HasFiniteProducts (FGModuleCat.{w} k))
  have : HasFiniteProducts (regular (vect k) ⟶ regular (vect k)) :=
    ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence (evalUnit (regular (vect k)))⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- A functor to the unit has a sum with itself: its composite with two copies of the unit. -/
theorem hasBinaryBiproduct_self {M : FinBimodCat k (vect k) (vect k)} (b : M ⟶ regular (vect k)) :
    HasBinaryBiproduct b b := by
  have := hasFiniteBiproducts_regularHom (k := k)
  have : HasBinaryBiproducts (regular (vect k) ⟶ regular (vect k)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  let o := 𝟙 (regular (vect k))
  have h : ∀ (u : o ⟶ o ⊞ o) (v : o ⊞ o ⟶ o),
      ((ρ_ b).inv ≫ b ◁ u) ≫ (b ◁ v ≫ (ρ_ b).hom) = (ρ_ b).inv ≫ b ◁ (u ≫ v) ≫ (ρ_ b).hom := by
    intro u v
    rw [whiskerLeft_comp]
    simp only [Category.assoc]
  have h1 : ∀ {f : o ⟶ o}, f = 𝟙 o → (ρ_ b).inv ≫ b ◁ f ≫ (ρ_ b).hom = 𝟙 b := by
    rintro f rfl
    rw [whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have h0 : ∀ {f : o ⟶ o}, f = 0 → (ρ_ b).inv ≫ b ◁ f ≫ (ρ_ b).hom = 0 := by
    rintro f rfl
    rw [show b ◁ (0 : o ⟶ o) = 0 from (precomp (regular (vect k)) b).map_zero _ _, zero_comp,
      comp_zero]
  let c : BinaryBicone b b :=
    { pt := b ≫ (o ⊞ o)
      fst := b ◁ biprod.fst ≫ (ρ_ b).hom
      snd := b ◁ biprod.snd ≫ (ρ_ b).hom
      inl := (ρ_ b).inv ≫ b ◁ biprod.inl
      inr := (ρ_ b).inv ≫ b ◁ biprod.inr
      inl_fst := (h _ _).trans (h1 biprod.inl_fst)
      inl_snd := (h _ _).trans (h0 biprod.inl_snd)
      inr_fst := (h _ _).trans (h0 biprod.inr_fst)
      inr_snd := (h _ _).trans (h1 biprod.inr_snd) }
  refine HasBinaryBiproduct.mk ⟨c, isBinaryBilimitOfTotal c ?_⟩
  change (b ◁ biprod.fst ≫ (ρ_ b).hom) ≫ (ρ_ b).inv ≫ b ◁ biprod.inl +
    (b ◁ biprod.snd ≫ (ρ_ b).hom) ≫ (ρ_ b).inv ≫ b ◁ biprod.inr = 𝟙 _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp]
  exact ((precomp (regular (vect k)) b).map_add).symm.trans
    ((congrArg (b ◁ ·) biprod.total).trans (whiskerLeft_id _ _))

/-- If there is a functor to the unit, there is the zero one. -/
theorem hasZeroObject_hom {M : FinBimodCat k (vect k) (vect k)} (b : M ⟶ regular (vect k)) :
    HasZeroObject (M ⟶ regular (vect k)) := by
  have := hasFiniteBiproducts_regularHom (k := k)
  exact IsZero.hasZeroObject ((precomp (regular (vect k)) b).map_isZero (isZero_zero _))
variable {Q Q₂ : FinBimodCat k (vect k) (vect k)}
  (W : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
  (P : (Q ⟶ regular (vect k)) → (Q₂ ⟶ Q)) (c : Composite Q Q Q₂)
  (hP : ∀ x, c.IsInduced (Composite.leftUnit Q) x (𝟙 Q) (P x))
  (hW : ∀ (x y : Q ⟶ regular (vect k)) (R : Q₂ ⟶ regular (vect k)),
    c.IsInduced (Composite.leftUnit (regular (vect k))) x y R → Nonempty (W.obj (x, y) ≅ R))

include hP hW

/-- The value at a pair is the slab of the pair. -/
theorem nonempty_pairObj_iso (x y : Q ⟶ regular (vect k)) :
    Nonempty (W.obj (x, y) ≅ P x ≫ y) := by
  obtain ⟨i⟩ := hW _ _ _ (IsInducedFunctor.comp (hP x) (isInducedFunctor_ofLeftAction
    Q.leftAction_bilinear (regular (vect k)).leftAction_bilinear y))
  exact ⟨W.mapIso (Iso.prod (ρ_ x).symm (λ_ y).symm) ≪≫ i⟩

variable (W₀ : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k)) ⥤
    (regular (vect k) ⟶ regular (vect k)))
  (ι : ∀ a u, W.obj a ≫ W₀.obj u ≅ W.obj (a.1 ≫ u.1, a.2 ≫ u.2))
  (hι : ∀ {a a'} (φ : a ⟶ a') {u u'} (ψ : u ⟶ u'),
    (W.map φ ▷ W₀.obj u ≫ W.obj a' ◁ W₀.map ψ) ≫ (ι a' u').hom =
      (ι a u).hom ≫ W.map (Prod.mkHom (φ.1 ▷ u.1 ≫ a'.1 ◁ ψ.1) (φ.2 ▷ u.2 ≫ a'.2 ◁ ψ.2)))
  (hW₀ : ∀ φ : W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) ⟶
    W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))), ∃ a : k, φ = a • 𝟙 _)

omit hP hW in
include hι hW₀ in
/-- With one of the two fixed it multiplies scalars by one function. -/
theorem exists_pairMap_smul (x y : Q ⟶ regular (vect k)) :
    ∃ σ σ' : k → k,
      (∀ {a a' : Q ⟶ regular (vect k)} (r : k) (φ : a ⟶ a'),
        W.map (Prod.mkHom (r • φ) (𝟙 y)) = σ r • W.map (Prod.mkHom φ (𝟙 y))) ∧
      ∀ {a a' : Q ⟶ regular (vect k)} (r : k) (φ : a ⟶ a'),
        W.map (Prod.mkHom (𝟙 x) (r • φ)) = σ' r • W.map (Prod.mkHom (𝟙 x) φ) := by
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  obtain ⟨σ, hσ⟩ := exists_map_smul_eq (k := k) (CategoryTheory.Prod.sectL _ y ⋙ W)
    (CategoryTheory.Prod.sectL _ (𝟙 o) ⋙ W₀)
    (fun b u => ι (b, y) (u, 𝟙 o) ≪≫ W.mapIso (Iso.prod (Iso.refl _) (ρ_ y)))
    (fun b u u' φ => by
      have h := hι (𝟙 (b, y)) (Prod.mkHom φ (𝟙 (𝟙 o)) : (u, 𝟙 o) ⟶ (u', 𝟙 o))
      simp only [W.map_id, id_whiskerRight, Category.id_comp] at h
      change W.obj (b, y) ◁ W₀.map (Prod.mkHom φ (𝟙 (𝟙 o))) ≫ (ι (b, y) (u', 𝟙 o)).hom ≫ _ =
        ((ι (b, y) (u, 𝟙 o)).hom ≫ _) ≫ W.map (Prod.mkHom (b ◁ φ) (𝟙 y))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
      refine (W.map_comp _ _).symm.trans ((congrArg W.map (Prod.ext ?_ ?_)).trans (W.map_comp _ _))
      · change (𝟙 b ▷ u ≫ b ◁ φ) ≫ 𝟙 _ = 𝟙 _ ≫ b ◁ φ
        simp
      · change (𝟙 y ▷ 𝟙 o ≫ y ◁ 𝟙 (𝟙 o)) ≫ (ρ_ y).hom = (ρ_ y).hom ≫ 𝟙 y
        simp)
    hW₀
  obtain ⟨σ', hσ'⟩ := exists_map_smul_eq (k := k) (CategoryTheory.Prod.sectR x _ ⋙ W)
    (CategoryTheory.Prod.sectR (𝟙 o) _ ⋙ W₀)
    (fun b u => ι (x, b) (𝟙 o, u) ≪≫ W.mapIso (Iso.prod (ρ_ x) (Iso.refl _)))
    (fun b u u' φ => by
      have h := hι (𝟙 (x, b)) (Prod.mkHom (𝟙 (𝟙 o)) φ : (𝟙 o, u) ⟶ (𝟙 o, u'))
      simp only [W.map_id, id_whiskerRight, Category.id_comp] at h
      change W.obj (x, b) ◁ W₀.map (Prod.mkHom (𝟙 (𝟙 o)) φ) ≫ (ι (x, b) (𝟙 o, u')).hom ≫ _ =
        ((ι (x, b) (𝟙 o, u)).hom ≫ _) ≫ W.map (Prod.mkHom (𝟙 x) (b ◁ φ))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
      refine (W.map_comp _ _).symm.trans ((congrArg W.map (Prod.ext ?_ ?_)).trans (W.map_comp _ _))
      · change (𝟙 x ▷ 𝟙 o ≫ x ◁ 𝟙 (𝟙 o)) ≫ (ρ_ x).hom = (ρ_ x).hom ≫ 𝟙 x
        simp
      · change (𝟙 b ▷ u ≫ b ◁ φ) ≫ 𝟙 _ = 𝟙 _ ≫ b ◁ φ
        simp)
    hW₀
  exact ⟨σ, σ', hσ, hσ'⟩

variable [IsAlgClosed k] [IsSemisimple Q.carrier]

/-- The endomorphisms of a value at a pair are finite-dimensional. -/
theorem finiteDimensional_pairHom (x y : Q ⟶ regular (vect k)) :
    FiniteDimensional k (W.obj (x, y) ⟶ W.obj (x, y)) := by
  obtain ⟨i⟩ := nonempty_pairObj_iso W P c hP hW x y
  obtain ⟨e⟩ := nonempty_slabHom_linearEquiv P c hP x x y y
  have := Dualizable.finite_hom (M := Q) x x
  have := Dualizable.finite_hom (M := Q) y y
  exact (Linear.homCongr k i i ≪≫ₗ e).symm.finiteDimensional

/-- With the second fixed it is additive. -/
theorem additive_pairLeft (y : Q ⟶ regular (vect k)) :
    (CategoryTheory.Prod.sectL _ y ⋙ W).Additive := by
  have := hasZeroObject_hom y
  have : ∀ X : Q ⟶ regular (vect k), FiniteDimensional k
      ((CategoryTheory.Prod.sectL _ y ⋙ W).obj X ⟶ (CategoryTheory.Prod.sectL _ y ⋙ W).obj X) :=
    fun X => finiteDimensional_pairHom W P c hP hW X y
  have := fun b : Q ⟶ regular (vect k) => hasBinaryBiproduct_self b
  have := fun b : Q₂ ⟶ regular (vect k) => hasBinaryBiproduct_self b
  obtain ⟨R, hR⟩ : ∃ R : Q₂ ⟶ Q, c.IsInduced (Composite.rightUnit Q) (𝟙 Q) y R :=
    c.isRelativeDeligneProduct.exists_isInducedFunctor Q.isFiniteAbelian.abelian
      c.isBimoduleBalanced (Composite.rightUnit Q).isBimoduleBalanced Q₂.leftAction_bilinear.1
      Q₂.rightAction_bilinear.1 Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 (𝟙 Q) y
  refine Functor.additive_of_nonempty_iso_obj k _ (precomp (regular (vect k)) R) fun x => ?_
  obtain ⟨i⟩ := hW _ _ _ (IsInducedFunctor.comp hR (isInducedFunctor_ofRightAction
    Q.rightAction_bilinear (regular (vect k)).rightAction_bilinear x))
  exact ⟨W.mapIso (Iso.prod (λ_ x).symm (ρ_ y).symm) ≪≫ i⟩

/-- With the first fixed it is additive. -/
theorem additive_pairRight (x : Q ⟶ regular (vect k)) :
    (CategoryTheory.Prod.sectR x _ ⋙ W).Additive :=
  have := hasZeroObject_hom x
  have : ∀ Y : Q ⟶ regular (vect k), FiniteDimensional k
      ((CategoryTheory.Prod.sectR x _ ⋙ W).obj Y ⟶ (CategoryTheory.Prod.sectR x _ ⋙ W).obj Y) :=
    fun Y => finiteDimensional_pairHom W P c hP hW x Y
  have := fun b : Q ⟶ regular (vect k) => hasBinaryBiproduct_self b
  have := fun b : Q₂ ⟶ regular (vect k) => hasBinaryBiproduct_self b
  Functor.additive_of_nonempty_iso_obj k _ (precomp (regular (vect k)) (P x)) fun y =>
    nonempty_pairObj_iso W P c hP hW x y

/-- The endomorphisms of the value at a pair are spanned by the images of pairs. -/
theorem span_range_pairMap (x y : Q ⟶ regular (vect k))
    [FiniteDimensional k (End x)] [IsSemisimpleRing (End x)] [FiniteDimensional k (End y)]
    [IsSemisimpleRing (End y)] :
    Submodule.span k (Set.range fun p : (x ⟶ x) × (y ⟶ y) =>
      (W.map (Prod.mkHom p.1 p.2) : W.obj (x, y) ⟶ W.obj (x, y))) = ⊤ := by
  obtain ⟨i⟩ := nonempty_pairObj_iso W P c hP hW x y
  obtain ⟨e⟩ := nonempty_slabHom_linearEquiv P c hP x x y y
  have : FiniteDimensional k (x ⟶ x) := ‹FiniteDimensional k (End x)›
  have : FiniteDimensional k (y ⟶ y) := ‹FiniteDimensional k (End y)›
  let e' := Linear.homCongr k i i ≪≫ₗ e
  have : FiniteDimensional k (End (W.obj (x, y))) := finiteDimensional_pairHom W P c hP hW x y
  have zero : ∀ (φ : x ⟶ x) (θ : y ⟶ y), φ = 0 ∨ θ = 0 → W.map (Prod.mkHom φ θ) = 0 := by
    rintro φ θ (rfl | rfl)
    · have := additive_pairLeft W P c hP hW y
      rw [show Prod.mkHom (0 : x ⟶ x) θ = Prod.mkHom 0 (𝟙 y) ≫ Prod.mkHom (𝟙 x) θ from
        Prod.ext (by simp) (by simp), W.map_comp]
      exact (congrArg (· ≫ _) ((CategoryTheory.Prod.sectL _ y ⋙ W).map_zero x x)).trans zero_comp
    · have := additive_pairRight W P c hP hW x
      rw [show Prod.mkHom φ (0 : y ⟶ y) = Prod.mkHom φ (𝟙 y) ≫ Prod.mkHom (𝟙 x) 0 from
        Prod.ext (by simp) (by simp), W.map_comp]
      exact (congrArg (_ ≫ ·) ((CategoryTheory.Prod.sectR x _ ⋙ W).map_zero y y)).trans comp_zero
  refine Boundary.span_range_eq_top_of_idempotents (E := End x) (E' := End y)
    (R := End (W.obj (x, y))) (fun φ θ => W.map (Prod.mkHom φ θ)) (fun θ => zero _ _ (.inl rfl))
    (fun φ => zero _ _ (.inr rfl))
    (fun _ _ _ _ => ((W.map_comp _ _).symm : _)) (fun φ θ hφ hθ hφ₀ hθ₀ h0 => ?_)
    (le_of_eq (e'.finrank_eq.trans (Module.finrank_tensorProduct ..)))
  obtain ⟨K, a, q, haq, hqa⟩ := Boundary.exists_splitting_of_idempotent x φ hφ
  obtain ⟨K', a', q', haq', hqa'⟩ := Boundary.exists_splitting_of_idempotent y θ hθ
  have hid : 𝟙 (W.obj (K, K')) = 0 := by
    have h1 : W.map (Prod.mkHom a a') ≫ W.map (Prod.mkHom φ θ) ≫ W.map (Prod.mkHom q q') = 0 := by
      rw [show W.map (Prod.mkHom φ θ) = 0 from h0, zero_comp, comp_zero]
    rw [← W.map_comp, ← W.map_comp] at h1
    rwa [show Prod.mkHom a a' ≫ Prod.mkHom φ θ ≫ Prod.mkHom q q' = 𝟙 (K, K') from Prod.ext
      (show a ≫ φ ≫ q = 𝟙 K by rw [← hqa, Category.assoc, haq, Category.comp_id, haq])
      (show a' ≫ θ ≫ q' = 𝟙 K' by rw [← hqa', Category.assoc, haq', Category.comp_id, haq']),
      W.map_id] at h1
  obtain ⟨j⟩ := nonempty_pairObj_iso W P c hP hW K K'
  have hid' : 𝟙 (P K ≫ K') = 0 := by
    rw [← j.inv_hom_id, ← Category.id_comp j.hom, hid, zero_comp, comp_zero]
  obtain ⟨f⟩ := nonempty_slabHom_linearEquiv P c hP K K K' K'
  have hsub : ∀ z : TensorProduct k (K ⟶ K) (K' ⟶ K'), z = 0 := fun z => f.symm.injective <| by
    rw [← Category.comp_id (f.symm z), hid', comp_zero, map_zero]
  refine (Module.forall_dual_apply_eq_zero_iff k (𝟙 K)).not.2 (fun h => hφ₀ ?_) fun g => ?_
  · rw [← hqa, ← Category.id_comp a, h, zero_comp, comp_zero]
  · by_contra hg
    refine hθ₀ ?_
    have h := congrArg (fun z => TensorProduct.lid k _ (TensorProduct.map g LinearMap.id z))
      (hsub (TensorProduct.tmul k (𝟙 K) (𝟙 K')))
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.lid_tmul,
      map_zero, smul_eq_zero, hg, false_or] at h
    rw [← hqa', ← Category.id_comp a', h, zero_comp, comp_zero]

omit hP hW [IsAlgClosed k] [IsSemisimple Q.carrier] in
/-- An algebra spanned by the images of a finite group of order invertible is semisimple. -/
theorem isSemisimpleRing_of_loops {G : Type*} [Group G] [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) {z : Q ⟶ regular (vect k)} {C : G → (z ⟶ z)}
    (hC : ∀ g h, C g ≫ C h = C (g * h)) (hC₁ : C 1 = 𝟙 z)
    (hspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • C g) :
    IsSemisimpleRing (End z) ∧ FiniteDimensional k (End z) := by
  classical
  have : NeZero (Nat.card G : k) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  let ρ : G →* End z :=
    { toFun := fun g => C g⁻¹
      map_one' := by rw [inv_one, hC₁]; rfl
      map_mul' := fun g h => by rw [mul_inv_rev]; exact (hC _ _).symm }
  let L := MonoidAlgebra.lift k (End z) G ρ
  have hL : Function.Surjective L := fun φ => by
    obtain ⟨a, rfl⟩ := hspan φ
    refine ⟨∑ g, MonoidAlgebra.single g⁻¹ (a g), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun g _ =>
      (MonoidAlgebra.lift_single ..).trans (congrArg (a g • C ·) (inv_inv g))
  exact ⟨L.toRingHom.isSemisimpleRing_of_surjective hL,
    Module.Finite.of_surjective L.toLinearMap hL⟩

variable {G : Type*} [Group G] [Fintype G] {x y : Q ⟶ regular (vect k)}
  {A : G → (x ⟶ x)} {B : G → (y ⟶ y)}
  (hA : ∀ g h, A g ≫ A h = A (g * h)) (hA₁ : A 1 = 𝟙 x)
  (hAspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • A g)
  (hB : ∀ g h, B g ≫ B h = B (g * h)) (hB₁ : B 1 = 𝟙 y)
  (hBspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • B g) (hcard : (Fintype.card G : k) ≠ 0)

include hι hW₀ hA hA₁ hAspan hB hB₁ hBspan hcard

/-- **The endomorphisms are spanned by pairs of loops.** -/
theorem pairHom_eq_sum (f : W.obj (x, y) ⟶ W.obj (x, y)) :
    ∃ a : G → G → k, f = ∑ g, ∑ h, a g h • W.map (Prod.mkHom (A g) (B h)) := by
  classical
  obtain ⟨_, _⟩ := isSemisimpleRing_of_loops hcard hA hA₁ hAspan
  obtain ⟨_, _⟩ := isSemisimpleRing_of_loops hcard hB hB₁ hBspan
  obtain ⟨σ, σ', hσ, hσ'⟩ := exists_pairMap_smul W W₀ ι hι hW₀ x y
  have := additive_pairLeft W P c hP hW y
  have := additive_pairRight W P c hP hW x
  have hf : f ∈ Submodule.span k
      (Set.range fun p : G × G => W.map (Prod.mkHom (A p.1) (B p.2))) := by
    refine Submodule.span_le.2 ?_ ((span_range_pairMap W P c hP hW x y).ge Submodule.mem_top)
    rintro _ ⟨⟨φ, θ⟩, rfl⟩
    obtain ⟨a, rfl⟩ := hAspan φ
    obtain ⟨b, rfl⟩ := hBspan θ
    have hl : W.map (Prod.mkHom (∑ g, a g • A g) (𝟙 y)) =
        ∑ g, σ (a g) • W.map (Prod.mkHom (A g) (𝟙 y)) :=
      ((CategoryTheory.Prod.sectL _ y ⋙ W).map_sum _ _).trans
        (Finset.sum_congr rfl fun g _ => hσ _ _)
    have hr : W.map (Prod.mkHom (𝟙 x) (∑ h, b h • B h)) =
        ∑ h, σ' (b h) • W.map (Prod.mkHom (𝟙 x) (B h)) :=
      ((CategoryTheory.Prod.sectR x _ ⋙ W).map_sum _ _).trans
        (Finset.sum_congr rfl fun h _ => hσ' _ _)
    change W.map _ ∈ _
    rw [show Prod.mkHom (∑ g, a g • A g) (∑ h, b h • B h) =
        Prod.mkHom (∑ g, a g • A g) (𝟙 y) ≫ Prod.mkHom (𝟙 x) (∑ h, b h • B h) from
      Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm, W.map_comp, hl, hr]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
    refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h, g), ?_⟩))
    exact (congrArg W.map
      (Prod.ext (Category.comp_id (A h)).symm (Category.id_comp (B g)).symm)).trans
      (W.map_comp (Prod.mkHom (A h) (𝟙 y)) (Prod.mkHom (𝟙 x) (B g)))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  exact ⟨fun g h => a (g, h), ha.symm.trans (Fintype.sum_prod_type _)⟩

/-- The morphisms to a pair whose first label is a retract, fixed up to scalars by the loops, are
combinations of the loops at the second circle followed by the retraction. -/
theorem pairHom_eq_sum_comp {t : Q ⟶ regular (vect k)} {i : t ⟶ x} {r : x ⟶ t}
    (hir : i ≫ r = 𝟙 t) (χ : G → k) (hχ : ∀ g, A g ≫ r = χ g • r)
    (f : W.obj (x, y) ⟶ W.obj (t, y)) :
    ∃ a : G → k,
      f = ∑ h, a h • (W.map (Prod.mkHom (A 1) (B h)) ≫ W.map (Prod.mkHom r (𝟙 y))) := by
  obtain ⟨σ, -, hσ, -⟩ := exists_pairMap_smul W W₀ ι hι hW₀ x y
  obtain ⟨a, ha⟩ := pairHom_eq_sum W P c hP hW W₀ ι hι hW₀ hA hA₁ hAspan hB hB₁ hBspan hcard
    (f ≫ W.map (Prod.mkHom i (𝟙 y)))
  have hg : ∀ g h, W.map (Prod.mkHom (A g) (B h)) ≫ W.map (Prod.mkHom r (𝟙 y)) =
      σ (χ g) • (W.map (Prod.mkHom (A 1) (B h)) ≫ W.map (Prod.mkHom r (𝟙 y))) := fun g h => by
    have e : Prod.mkHom (A g) (B h) ≫ Prod.mkHom r (𝟙 y) =
        Prod.mkHom (A 1) (B h) ≫ Prod.mkHom (χ g • r) (𝟙 y) :=
      Prod.ext (by change A g ≫ r = A 1 ≫ (χ g • r); rw [hχ, hA₁, Category.id_comp]) rfl
    rw [← W.map_comp, e, W.map_comp, hσ, Linear.comp_smul]
  have hid : W.map (Prod.mkHom i (𝟙 y)) ≫ W.map (Prod.mkHom r (𝟙 y)) = 𝟙 (W.obj (t, y)) :=
    (W.map_comp _ _).symm.trans ((congrArg W.map (Prod.ext hir (Category.id_comp _))).trans
      (W.map_id _))
  refine ⟨fun h => ∑ g, a g h * σ (χ g), ?_⟩
  calc f = (f ≫ W.map (Prod.mkHom i (𝟙 y))) ≫ W.map (Prod.mkHom r (𝟙 y)) := by
        rw [Category.assoc, hid, Category.comp_id]
    _ = _ := by
        rw [ha, Preadditive.sum_comp]
        exact (Finset.sum_congr rfl fun g _ => (Preadditive.sum_comp ..).trans
          (Finset.sum_congr rfl fun h _ => (Linear.smul_comp ..).trans
            ((congrArg (a g h • ·) (hg g h)).trans (smul_smul _ _ _)))).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun h _ => (Finset.sum_smul ..).symm))

end FusionFieldTheory.Handles
