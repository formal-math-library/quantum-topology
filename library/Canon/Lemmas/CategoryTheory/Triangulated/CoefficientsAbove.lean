import Canon.Lemmas.CategoryTheory.Triangulated.UniversalCoefficients
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Universal coefficients, degree by degree

The values of an exact functor at a generator determine its values at other objects.  In the degrees
from `n` on this needs flatness above `n` only, if there are no values in high degrees.  It needs no
flatness of the values at an object which is flat itself.

## Main results

* `CategoryTheory.Triangulated.bijective_valueMap_of_flat`
* `CategoryTheory.Triangulated.bijective_valueMap_of_flat_mapsFrom`
-/

universe w v u v' u'

/-- The kernel of a surjective map between flat modules is flat. -/
theorem Module.Flat.of_exact {R K P M : Type*} [CommRing R] [AddCommGroup K] [Module R K]
    [AddCommGroup P] [Module R P] [Module.Flat R P] [AddCommGroup M] [Module R M] [Module.Flat R M]
    {f : K →ₗ[R] P} {g : P →ₗ[R] M} (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : Function.Exact f g) : Module.Flat R K := by
  refine iff_rTensor_preserves_injective_linearMap.2 fun N N' _ _ _ _ i hi =>
    .of_comp (f := f.lTensor N') ?_
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  exact (rTensor_preserves_injective_linearMap i hi).comp
    (g.lTensor_injective_of_exact_of_flat hg f hf h N)

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick TensorProduct Opposite

/-- The exact sequence of the maps from an object to a triangle. -/
theorem exists_boundary {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (A : C)
    {i j : ℤ} (hi : i + 1 = j) : ∃ d : (A ⟶ Z⟦i⟧) →+ (A ⟶ X⟦j⟧),
      (∀ b : A ⟶ Y⟦i⟧, b ≫ g⟦i⟧' = 0 ↔ ∃ a, a ≫ f⟦i⟧' = b) ∧
        (∀ c, d c = 0 ↔ ∃ b, b ≫ g⟦i⟧' = c) ∧ ∀ b, b ≫ f⟦j⟧' = 0 ↔ ∃ c, d c = b :=
  let F := preadditiveCoyoneda.obj (op A)
  ⟨(F.homologySequenceδ (Triangle.mk f g h) i j hi).hom,
    (ShortComplex.ab_exact_iff_function_exact _).1 (F.homologySequence_exact₂ _ hT i),
    (ShortComplex.ab_exact_iff_function_exact _).1 (F.homologySequence_exact₃ _ hT i j hi),
    (ShortComplex.ab_exact_iff_function_exact _).1 (F.homologySequence_exact₁ _ hT i j hi)⟩

section Kernel

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C] {O K P M : C}
  {f : K ⟶ P} {q : P ⟶ M} {δ : M ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk f q δ ∈ distTriang C)
  (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧))

include hT hM

/-- The kernel of a cover sees maps from `O` in degree zero only. -/
theorem subsingleton_hom_kernel (hP : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ P⟦i⟧))
    (hq : ∀ a : O ⟶ M, ∃ b, b ≫ q = a) {i : ℤ} (hi : i ≠ 0) : Subsingleton (O ⟶ K⟦i⟧) := by
  refine subsingleton_of_forall_eq 0 fun b => ?_
  obtain ⟨d, -, h₁, h₂⟩ := exists_boundary hT O (sub_add_cancel i 1)
  have := hP i hi
  obtain ⟨c, rfl⟩ := (h₂ b).1 (Subsingleton.elim _ _)
  refine (h₁ c).2 ?_
  by_cases hi' : i = 1
  · subst hi'
    let e := shiftFunctorZero' C (1 - 1 : ℤ) (sub_self 1)
    obtain ⟨b, hb⟩ := hq (c ≫ e.hom.app M)
    refine ⟨b ≫ e.inv.app _, (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (e.inv.naturality q).symm).trans ((Category.assoc _ _ _).symm.trans ?_))⟩
    exact (congrArg (· ≫ e.inv.app M) hb).trans (by simp)
  · have := hM (i - 1) (sub_ne_zero.2 hi')
    exact ⟨0, Subsingleton.elim _ _⟩

/-- Maps from `O` to the kernel of a cover are determined by their composites with the cover. -/
theorem eq_of_comp_kernel {a b : O ⟶ K} (h : a ≫ f = b ≫ f) : a = b := by
  have : Subsingleton (O ⟶ (Triangle.mk f q δ).invRotate.obj₁) := hM (-1) (by decide)
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (a - b)
    ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 h))
  exact sub_eq_zero.1 (hc.trans ((congrArg (· ≫ _) (Subsingleton.elim c 0)).trans zero_comp))

end Kernel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] {R : Type*} [CommRing R] {O : C} [HasCoproducts.{w} C]
  (hO : factorsFiniteSums.{w} C O) (hO₀ : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ O⟦i⟧))

include hO hO₀

/-- Coproducts of copies of `O` see maps from `O` in degree zero only. -/
theorem subsingleton_hom_sigma (J : Type w) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (O ⟶ (∐ fun _ : J => O)⟦i⟧) := by
  have := hO₀ i hi
  refine subsingleton_of_forall_eq 0 fun b => ?_
  obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict (shiftFunctor C i) (fun _ : J => O) hO b
  rw [← hs, sigmaRestrict, Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Functor.map_comp, ← Category.assoc, Subsingleton.elim (b ≫ _) 0, zero_comp]

omit hO₀ [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- The maps to a coproduct of copies of `O` form a free module. -/
theorem flat_mapsFrom_sigma {σ : R →+* End O} (hσ : Function.Bijective σ) (J : Type w) :
    Module.Flat R (MapsFrom σ (∐ fun _ : J => O)) := by
  classical
  let ι (j : J) : MapsFrom σ (∐ fun _ : J => O) := Sigma.ι (fun _ : J => O) j
  let φ := Finsupp.linearCombination R ι
  have h (j : J) (x : J →₀ R) : MapsFrom.map σ (sigmaProj _ j) (φ x) = σ (x j) := by
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero, Finsupp.zero_apply, map_zero]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, Finsupp.add_apply, map_add]
      rfl
    | single i r =>
      rw [Finsupp.linearCombination_single, map_smul]
      by_cases hij : i = j
      · subst hij
        rw [Finsupp.single_eq_same]
        exact (congrArg (σ r ≫ ·) (ι_sigmaProj_self _ i)).trans (Category.comp_id _)
      · rw [Finsupp.single_eq_of_ne' hij, map_zero]
        exact (congrArg (σ r ≫ ·) (ι_sigmaProj_of_ne _ hij)).trans comp_zero
  refine .of_linearEquiv (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx =>
    Finsupp.ext fun j => hσ.1 ?_, fun b => ?_⟩).symm
  · rw [← h, hx, map_zero, Finsupp.zero_apply, map_zero]
    rfl
  · obtain ⟨s, hs⟩ := hO _ (b : O ⟶ _)
    choose r hr using fun j => hσ.2 ((b : O ⟶ _) ≫ sigmaProj _ j)
    refine ⟨∑ j ∈ s, Finsupp.single j (r j), ?_⟩
    rw [map_sum]
    have h' (j : J) : φ (Finsupp.single j (r j)) =
        (b : O ⟶ _) ≫ sigmaProj (fun _ : J => O) j ≫ Sigma.ι (fun _ : J => O) j :=
      (Finsupp.linearCombination_single R (r j) j).trans
        ((congrArg (· ≫ Sigma.ι (fun _ : J => O) j) (hr j)).trans (Category.assoc _ _ _))
    exact (Finset.sum_congr rfl fun j _ => h' j).trans ((Preadditive.comp_sum _ _ _).symm.trans hs)

variable [HasZeroObject C] [Pretriangulated C]

/-- **Free covers.** -/
theorem exists_free_cover [LocallySmall.{w} C] {M : C}
    (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) :
    ∃ (J : Type w) (K : C) (f : K ⟶ ∐ fun _ : J => O) (q : (∐ fun _ : J => O) ⟶ M)
      (δ : M ⟶ K⟦(1 : ℤ)⟧), Triangle.mk f q δ ∈ distTriang C ∧
        (∀ a : O ⟶ M, ∃ b, b ≫ q = a) ∧ ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ K⟦i⟧) := by
  let J := Shrink.{w} (O ⟶ M)
  let q : (∐ fun _ : J => O) ⟶ M := Sigma.desc fun j => (equivShrink _).symm j
  have hq (a : O ⟶ M) : ∃ b, b ≫ q = a :=
    ⟨Sigma.ι (fun _ : J => O) (equivShrink _ a), (Sigma.ι_desc _ _).trans (by simp)⟩
  obtain ⟨K, f, δ, hT⟩ := distinguished_cocone_triangle₁ q
  exact ⟨J, K, f, q, δ, hT, hq, fun i hi =>
    subsingleton_hom_kernel hT hM (fun i hi => subsingleton_hom_sigma hO hO₀ J hi) hq hi⟩

variable {σ : R →+* End O} (hσ : Function.Bijective σ) {V : ℤ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)] {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {Φ : C ⥤ D} [Φ.Additive] [Φ.CommShift ℤ] {y : D}
  {val : ∀ i, V i →+ (y ⟶ (Φ.obj O)⟦i⟧)}
  {hval : ∀ i r a, val i (r • a) = val i a ≫ (Φ.map (σ r))⟦i⟧' }
  (hv : ∀ i, Function.Bijective (val i)) [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]
  (hy : factorsFiniteSums.{w} D y)

include hσ hv hy

omit [HasZeroObject C] [Pretriangulated C] in
/-- The values at free objects. -/
theorem bijective_valueMap_sigma (J : Type w) (i : ℤ) :
    Function.Bijective (valueMap Φ hval i (∐ fun _ : J => O)) := by
  have : (tensorMaps σ V).Additive := by
    refine ⟨fun {M N f g} => ?_⟩
    have h (i : ℤ) : (MapsFrom.map σ ((f + g)⟦-i⟧' )).lTensor (V i) =
        (MapsFrom.map σ (f⟦-i⟧' )).lTensor (V i) + (MapsFrom.map σ (g⟦-i⟧' )).lTensor (V i) := by
      rw [← LinearMap.lTensor_add]
      congr 1
      ext b
      exact (congrArg (b ≫ ·) (Functor.map_add _)).trans (Preadditive.comp_add _ _ _ _ _ _)
    ext x
    exact DFinsupp.ext fun i => LinearMap.congr_fun (h i)
      ((show DirectSum ℤ fun i => V i ⊗[R] MapsFrom σ (M⟦-i⟧) from x) i)
  have := isClosedUnderColimitsOfShape_bijectiveAtShifts (totalValue_map Φ hval)
    (isFinitary_tensorMaps σ V hO) (isFinitary_comp_coyoneda Φ hy) J
  have h : bijectiveAtShifts (totalValue Φ hval) O := fun n =>
    (bijective_totalValue_iff Φ hval hO₀ n).2 (bijective_valueMap_self Φ hval hσ (hv n))
  exact (bijective_totalValue_iff Φ hval (fun i hi => subsingleton_hom_sigma hO hO₀ J hi) i).1
    (ObjectProperty.prop_colimit _ (Discrete.functor fun _ : J => O) (fun _ => h) i)

variable [LocallySmall.{w} C] [HasZeroObject D] [Pretriangulated D] [Φ.IsTriangulated]

/-- Values of one degree are tensor products if those of the next one are, on a class of objects for
which the tensor products with the kernels of free covers are exact. -/
theorem bijective_valueMap_of_succ {i j : ℤ} (hi : i + 1 = j) {Q : ObjectProperty C}
    (hQ : ∀ {J : Type w} {K M : C} {f : K ⟶ ∐ fun _ : J => O} {q : (∐ fun _ : J => O) ⟶ M}
      {δ : M ⟶ K⟦(1 : ℤ)⟧}, Triangle.mk f q δ ∈ distTriang C →
        (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) → (∀ a : O ⟶ M, ∃ b, b ≫ q = a) → Q M →
          Q K ∧ Function.Injective ((MapsFrom.map σ f).lTensor (V j)))
    (h : ∀ M : C, (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) → Q M →
      Function.Bijective (valueMap Φ hval j M)) {M : C}
    (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) (hM' : Q M) :
    Function.Bijective (valueMap Φ hval i M) := by
  have hP (J : Type w) := bijective_valueMap_sigma hO hO₀ hσ hv hy (hval := hval) J
  have hsurj {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) (hM' : Q M) :
      Function.Surjective (valueMap Φ hval i M) := fun c => by
    obtain ⟨J, K, f, q, δ, hT, hq, hK⟩ := exists_free_cover hO hO₀ hM
    obtain ⟨hK', hf⟩ := hQ hT hM hq hM'
    obtain ⟨d, -, h₁, h₂⟩ := exists_boundary (Φ.map_distinguished _ hT) y hi
    obtain ⟨x, hx⟩ := (h K hK hK').2 (d c)
    have hx₀ : x = 0 := hf <| (hP J j).1 <| by
      rw [valueMap_lTensor, hx, map_zero, map_zero]
      exact (h₂ _).2 ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := (h₁ c).1 (hx.symm.trans ((congrArg _ hx₀).trans (map_zero _)))
    obtain ⟨z, rfl⟩ := (hP J i).2 b
    exact ⟨_, valueMap_lTensor Φ hval i q z⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, hsurj hM hM'⟩
  obtain ⟨J, K, f, q, δ, hT, hq, hK⟩ := exists_free_cover hO hO₀ hM
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective (V i) (g := MapsFrom.map σ q) hq x
  obtain ⟨-, h₁, -, -⟩ := exists_boundary (Φ.map_distinguished _ hT) y hi
  rw [valueMap_lTensor] at hx
  obtain ⟨a, ha⟩ := (h₁ _).1 hx
  obtain ⟨t, rfl⟩ := hsurj hK (hQ hT hM hq hM').1 a
  obtain rfl := (hP J i).1 ((valueMap_lTensor Φ hval i f t).trans ha)
  have h0 : MapsFrom.map σ q ∘ₗ MapsFrom.map σ f = 0 := LinearMap.ext fun b =>
    (Category.assoc _ _ _).trans ((congrArg ((b : O ⟶ K) ≫ ·)
      (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

/-- Descending induction on the degrees. -/
private theorem bijective_valueMap_of_class {m n : ℤ} (hm : ∀ M : C,
      (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) → ∀ i > m, Subsingleton (y ⟶ (Φ.obj M)⟦i⟧))
    {Q : ObjectProperty C} (hQ : ∀ j > n, ∀ {J : Type w} {K M : C} {f : K ⟶ ∐ fun _ : J => O}
      {q : (∐ fun _ : J => O) ⟶ M} {δ : M ⟶ K⟦(1 : ℤ)⟧}, Triangle.mk f q δ ∈ distTriang C →
        (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) → (∀ a : O ⟶ M, ∃ b, b ≫ q = a) → Q M →
          Q K ∧ Function.Injective ((MapsFrom.map σ f).lTensor (V j)))
    {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) (hM' : Q M) {i : ℤ} (hi : n ≤ i) :
    Function.Bijective (valueMap Φ hval i M) := by
  have key (j : ℕ) : ∀ i ≥ n, m < i + j → ∀ M : C, (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) →
      Q M → Function.Bijective (valueMap Φ hval i M) := by
    induction j with
    | zero =>
      intro i _ hi M hM _
      have hi : i > m := by simpa using hi
      have := hm M hM i hi
      have := hm O hO₀ i hi
      have := (hv i).1.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    | succ j ih =>
      intro i hi hj M hM hM'
      exact bijective_valueMap_of_succ hO hO₀ hσ hv hy rfl (hQ (i + 1) (by omega))
        (ih (i + 1) (by omega) (by push_cast at hj; omega)) hM hM'
  exact key (m + 1 - i).toNat i hi (by omega) M hM hM'

/-- **Universal coefficients, degree by degree.** -/
theorem bijective_valueMap_of_flat {m n : ℤ} (hm : ∀ M : C,
      (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) → ∀ i > m, Subsingleton (y ⟶ (Φ.obj M)⟦i⟧))
    (hn : ∀ i > n, Module.Flat R (V i)) {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧))
    {i : ℤ} (hi : n ≤ i) : Function.Bijective (valueMap Φ hval i M) := by
  refine bijective_valueMap_of_class hO hO₀ hσ hv hy hm (Q := ⊤) (fun j hj _ _ _ f _ _ hT hM _ _ =>
    ⟨trivial, ?_⟩) hM trivial hi
  have := hn j hj
  exact Module.Flat.lTensor_preserves_injective_linearMap _ fun _ _ => eq_of_comp_kernel hT hM

/-- **Universal coefficients for flat modules.** -/
theorem bijective_valueMap_of_flat_mapsFrom {m : ℤ} (hm : ∀ M : C,
      (∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) → ∀ i > m, Subsingleton (y ⟶ (Φ.obj M)⟦i⟧))
    {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) [Module.Flat R (MapsFrom σ M)]
    (i : ℤ) : Function.Bijective (valueMap Φ hval i M) := by
  refine bijective_valueMap_of_class hO hO₀ hσ hv hy hm (Q := fun M => Module.Flat R (MapsFrom σ M))
    (fun j hj J K M f q δ hT hM hq hM' => ?_) hM inferInstance le_rfl
  have := flat_mapsFrom_sigma hO hσ J
  have hf : Function.Injective (MapsFrom.map σ f) := fun _ _ => eq_of_comp_kernel hT hM
  have hfq : Function.Exact (MapsFrom.map σ f) (MapsFrom.map σ q) := fun b =>
    ⟨fun hb => (Triangle.coyoneda_exact₂ _ hT (b : O ⟶ _) hb).imp fun _ h => h.symm, by
      rintro ⟨a, rfl⟩
      exact (Category.assoc _ _ _).trans ((congrArg ((a : O ⟶ K) ≫ ·)
        (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)⟩
  have hq' : Function.Surjective (MapsFrom.map σ q) := hq
  exact ⟨.of_exact hf hq' hfq, LinearMap.lTensor_injective_of_exact_of_flat _ hq' _ hf hfq _⟩

end CategoryTheory.Triangulated
