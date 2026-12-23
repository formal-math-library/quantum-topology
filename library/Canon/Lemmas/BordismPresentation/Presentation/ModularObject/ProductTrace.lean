/-
Traces on Deligne products and on the unit category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Trace
import Canon.Lemmas.DelignePseudomonoid.Extension
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.Semisimple.FullImage

/-!
# Traces on Deligne products and on the unit category

* `LinearTrace.exists_product`: traces on `C` and `D` have a product on `C ⊠ D`, with value
  `t f * t' g` at `f ⊠ g`.
* `LinearTrace.exists_unit`: the unit category has the trace with value `1` on its generator.
* `LinearTrace.tr_id_unit`: this trace counts the morphisms from the generator.
* `LinearTrace.tr_app_pure_eq_sum`: the trace of a natural endomorphism of the identity of
  `C ⊠ D` is the sum of its traces on the products of simple objects, with multiplicities.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Semisimple Module
open scoped CategoryTheory.Prod TensorProduct

namespace BordismPresentation

namespace LinearTrace

open FinSemisimpleLinCat

variable {k : Type w} [Field k] {C D : FinSemisimpleLinCat.{w, v, u} k}

section Product

variable {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)} (B : DeligneBox S)
  (t : LinearTrace k C) (t' : LinearTrace k D)

/-- An element of a tensor product of morphism spaces which pairs to zero with all products of
morphisms in the other direction is zero. -/
theorem tensor_eq_zero {x x' : C} {y y' : D} (τ : (x' ⟶ x) ⊗[k] (y' ⟶ y))
    (h : ∀ (f : x ⟶ x') (g : y ⟶ y'),
      TensorProduct.lift (LinearMap.mk₂ k (fun a b => t.tr x (f ≫ a) * t'.tr y (g ≫ b))
        (fun a a' b => by simp [add_mul]) (fun c a b => by simp [mul_assoc])
        (fun a b b' => by simp [mul_add]) (fun c a b => by simp [mul_left_comm])) τ = 0) :
    τ = 0 := by
  classical
  have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := C.carrier)
  have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := D.carrier)
  let ℬ := Module.finBasis k (y' ⟶ y)
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right ℬ τ
  suffices hc : c = 0 by simp [hc]
  ext i
  refine t.eq_zero (c i) fun f => ?_
  obtain ⟨g, hg, -⟩ := t'.existsUnique_rep (x := y') (y := y) (ℬ.coord i)
  have h1 := h f g
  simp only [Finsupp.sum, map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h1
  rw [Finset.sum_eq_single i] at h1
  · rwa [t'.comm g, hg, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, mul_one] at h1
  · intro j _ hj
    rw [t'.comm g, hg, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg hj,
      mul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, Limits.comp_zero, map_zero, zero_mul]

/-- Two traces have a product on the Deligne product. -/
theorem exists_product :
    ∃ T : LinearTrace k (S.tensorObj C D), ∀ {x : C} {y : D} (f : x ⟶ x) (g : y ⟶ y),
      T.tr (B.pure x y) (B.pureHom f g) = t.tr x f * t'.tr y g := by
  choose e he using fun (X X' : C) (Y Y' : D) =>
    (B.isDeligneProduct C D).exists_homEquiv X X' Y Y'
  let φ : ∀ p : C × D, (B.pure p.1 p.2 ⟶ B.pure p.1 p.2) →ₗ[k] k := fun p =>
    (TensorProduct.lift (LinearMap.mk₂ k (fun a b => t.tr p.1 a * t'.tr p.2 b)
      (fun a a' b => by simp [add_mul]) (fun c a b => by simp [mul_assoc])
      (fun a b b' => by simp [mul_add]) (fun c a b => by simp [mul_left_comm]))).comp
      (e p.1 p.1 p.2 p.2).symm.toLinearMap
  have hφ : ∀ (p : C × D) (f : p.1 ⟶ p.1) (g : p.2 ⟶ p.2),
      φ p (B.pureHom f g) = t.tr p.1 f * t'.tr p.2 g := fun p f g => by
    have h : (e p.1 p.1 p.2 p.2).symm (B.pureHom f g) = f ⊗ₜ[k] g :=
      (LinearEquiv.symm_apply_eq _).2 (he _ _ _ _ f g).symm
    simp [φ, h]
  have hmul : ∀ (p q : C × D) (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) (f' : q.1 ⟶ p.1) (g' : q.2 ⟶ p.2),
      φ p (B.pureHom f g ≫ B.pureHom f' g') = t.tr p.1 (f ≫ f') * t'.tr p.2 (g ≫ g') := by
    intro p q f g f' g'
    rw [← B.pureHom_comp, hφ]
  obtain ⟨T, hT⟩ := exists_of_generates (G := fun p : C × D => B.pure p.1 p.2)
    B.generates_pure φ (fun p q a b => by
      induction a using B.pure_induction with
      | zero => simp
      | pure f g =>
        induction b using B.pure_induction with
        | zero => simp
        | pure f' g' => rw [hmul, hmul, t.comm, t'.comm]
        | add φ ψ hφ hψ =>
          simp only [Preadditive.comp_add, Preadditive.add_comp, map_add, hφ, hψ]
      | add φ ψ hφ hψ =>
        simp only [Preadditive.comp_add, Preadditive.add_comp, map_add, hφ, hψ])
    (fun p q b hb => by
      obtain ⟨τ, rfl⟩ := (e q.1 p.1 q.2 p.2).surjective b
      rw [tensor_eq_zero t t' τ fun f g => ?_, map_zero]
      refine Eq.trans ?_ (hb (B.pureHom f g))
      clear hb
      induction τ using TensorProduct.induction_on with
      | zero => simp
      | tmul a c =>
        rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, he]
        exact (hmul p q f g a c).symm
      | add a c ha hc => simp only [map_add, Preadditive.comp_add, ha, hc])
  exact ⟨T, fun {x y} f g => (hT (x, y) _).trans (hφ (x, y) f g)⟩

variable {I J : Type*} {X : I → C} {Y : J → D}

/-- The products of the members of two Hom-orthogonal families form a Hom-orthogonal family. -/
theorem homOrthogonal_pure (oX : HomOrthogonal X) (oY : HomOrthogonal Y) :
    HomOrthogonal fun p : I × J => B.pure (X p.1) (Y p.2) := fun a b hab =>
  subsingleton_of_forall_eq 0 fun φ => by
    induction φ using B.pure_induction with
    | zero => rfl
    | pure f g =>
      by_cases h1 : a.1 = b.1
      · rw [oY.eq_zero (fun h2 => hab (Prod.ext h1 h2)) g]
        obtain ⟨e, he⟩ := (B.isDeligneProduct C D).exists_homEquiv (X a.1) (X b.1) (Y a.2) (Y b.2)
        exact (he f 0).symm.trans (by rw [TensorProduct.tmul_zero, map_zero])
      · rw [oX.eq_zero h1 f, B.pureHom_zero_left]
    | add φ ψ hφ hψ => rw [hφ, hψ, add_zero]

/-- A product of two objects with scalar endomorphisms has scalar endomorphisms. -/
theorem exists_eq_smul_id_pure {x : C} {y : D} (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (hy : ∀ g : y ⟶ y, ∃ c : k, g = c • 𝟙 y) (φ : B.pure x y ⟶ B.pure x y) :
    ∃ c : k, φ = c • 𝟙 (B.pure x y) := by
  induction φ using B.pure_induction with
  | zero => exact ⟨0, (zero_smul k _).symm⟩
  | pure f g =>
    obtain ⟨c, rfl⟩ := hx f
    obtain ⟨d, rfl⟩ := hy g
    obtain ⟨e, he⟩ := (B.isDeligneProduct C D).exists_homEquiv x x y y
    refine ⟨c * d, ?_⟩
    refine (he _ _).symm.trans ?_
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, he, smul_smul,
      mul_comm]
    exact congrArg _ (B.pureHom_id _ _)
  | add φ ψ hφ hψ =>
    obtain ⟨c, rfl⟩ := hφ
    obtain ⟨d, rfl⟩ := hψ
    exact ⟨c + d, (add_smul c d _).symm⟩

variable [Fintype I] [Fintype J]

/-- The trace of a natural endomorphism on an object of a Deligne product is the sum of its
traces on the products of the members of two families of simple objects, with multiplicities. -/
theorem tr_app_pure_eq_sum (T : LinearTrace k (S.tensorObj C D))
    (hT : ∀ {x : C} {y : D} (f : x ⟶ x) (g : y ⟶ y),
      T.tr (B.pure x y) (B.pureHom f g) = t.tr x f * t'.tr y g)
    (oX : HomOrthogonal X) (oY : HomOrthogonal Y)
    (sX : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (sY : ∀ j (g : Y j ⟶ Y j), ∃ c : k, g = c • 𝟙 (Y j))
    (dX : ∀ x, Nonempty (Decomposition X x)) (dY : ∀ y, Nonempty (Decomposition Y y))
    (wX : ∀ i, t.tr _ (𝟙 (X i)) ≠ 0) (wY : ∀ j, t'.tr _ (𝟙 (Y j)) ≠ 0)
    (E : ∀ Z : S.tensorObj C D, Z ⟶ Z)
    (hE : ∀ (Z Z' : S.tensorObj C D) (f : Z ⟶ Z'), f ≫ E Z' = E Z ≫ f)
    (Z : S.tensorObj C D) :
    T.tr Z (E Z) = ∑ p : I × J,
      T.tr _ (E (B.pure (X p.1) (Y p.2))) * (finrank k (B.pure (X p.1) (Y p.2) ⟶ Z) : k) := by
  classical
  let P : I × J → S.tensorObj C D := fun p => B.pure (X p.1) (Y p.2)
  have o : HomOrthogonal P := homOrthogonal_pure B oX oY
  have sP : ∀ a (φ : P a ⟶ P a), ∃ c : k, φ = c • 𝟙 (P a) := fun a φ =>
    exists_eq_smul_id_pure B (sX a.1) (sY a.2) φ
  have h0 : ∀ a, 𝟙 (P a) ≠ 0 := fun a h => mul_ne_zero (wX a.1) (wY a.2) (by
    rw [← hT, B.pureHom_id, h, map_zero])
  have hgenX : GeneratesSummands X := fun x => by
    obtain ⟨d⟩ := dX x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  have hgenY : GeneratesSummands Y := fun y => by
    obtain ⟨d⟩ := dY y
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  obtain ⟨n, j, p, s, hps⟩ := B.generates_pure_of hgenX hgenY Z
  obtain ⟨dZ⟩ := Decomposition.nonempty_of_sum_comp_eq_id o sP j p s hps
  have h := dZ.trace_comp_eq_sum_trace_rightComp o sP h0 T.tr (fun _ _ => T.comm) E hE (𝟙 Z)
  rw [Category.comp_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hid : Linear.rightComp k (P a) (𝟙 Z) = LinearMap.id := by
    ext f
    simp
  have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := (S.tensorObj C D).carrier)
  rw [hid, LinearMap.trace_id]

end Product

section Unit

variable (V : DeligneSymMonBicat.{w, v, u} k)

/-- The unit category has the trace with value one on its generator. -/
theorem exists_unit :
    ∃ T : LinearTrace k V.monoidal.tensorUnit.unit,
      ∀ a : k, T.tr V.unitObj (a • 𝟙 V.unitObj) = a := by
  let e : k ≃ₗ[k] (V.unitObj ⟶ V.unitObj) := LinearEquiv.ofBijective
    ((LinearMap.id : k →ₗ[k] k).smulRight (𝟙 V.unitObj)) V.unitObj_scalar
  obtain ⟨T, hT⟩ := exists_of_generates (G := fun _ : PUnit.{1} => V.unitObj)
    V.generates_unitObj (fun _ => e.symm.toLinearMap)
    (fun _ _ f g => by
      obtain ⟨a, rfl⟩ := e.surjective f
      obtain ⟨b, rfl⟩ := e.surjective g
      rw [show e a = a • 𝟙 V.unitObj from rfl, show e b = b • 𝟙 V.unitObj from rfl]
      simp [smul_smul, mul_comm])
    (fun _ _ g hg => by
      have h := hg (𝟙 _)
      rw [Category.id_comp] at h
      exact e.symm.map_eq_zero_iff.1 h)
  exact ⟨T, fun a => (hT PUnit.unit _).trans (e.symm_apply_apply a)⟩

/-- The trace of an identity of the unit category counts the morphisms from the generator. -/
theorem tr_id_unit (T : LinearTrace k V.monoidal.tensorUnit.unit)
    (hT : ∀ a : k, T.tr V.unitObj (a • 𝟙 V.unitObj) = a) (Z : V.monoidal.tensorUnit.unit) :
    T.tr Z (𝟙 Z) = (finrank k (V.unitObj ⟶ Z) : k) := by
  have o : HomOrthogonal fun _ : PUnit.{1} => V.unitObj :=
    fun a b h => absurd (Subsingleton.elim a b) h
  have h0 : 𝟙 V.unitObj ≠ 0 := fun h => by
    have := hT 1
    rw [h, smul_zero, map_zero] at this
    exact zero_ne_one this
  obtain ⟨n, j, p, s, hps⟩ := V.generates_unitObj Z
  obtain ⟨dZ⟩ := Decomposition.nonempty_of_sum_comp_eq_id (k := k) o
    (fun _ => V.exists_eq_smul) j p s hps
  have h := dZ.trace_eq_sum_trace_rightComp o (fun _ => V.exists_eq_smul) (fun _ => h0) T.tr
    (fun _ _ => T.comm) (𝟙 Z)
  have hid : Linear.rightComp k V.unitObj (𝟙 Z) = LinearMap.id := by
    ext f
    simp
  have h1 := hT 1
  rw [one_smul] at h1
  have := Linear.HomFinite.finiteDimensional_hom (k := k)
    (C := V.monoidal.tensorUnit.unit.carrier)
  rw [h, Fintype.sum_unique, h1, one_mul, hid, LinearMap.trace_id]

end Unit

end LinearTrace

end BordismPresentation
