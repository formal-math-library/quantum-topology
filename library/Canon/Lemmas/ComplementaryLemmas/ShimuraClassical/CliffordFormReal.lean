import Canon.Lemmas.ComplementaryLemmas.Clifford.Descent
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.CliffordForm
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.CliffordPlaces
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.PlaceAlgebra

/-!
# Real points of the special Clifford group of a form of the even Clifford algebra

Let `L = F(√a)` be a quadratic extension of a totally real number field `F` with a real embedding at
every real place of `F`, and let the `F`-algebra `E` be the form of the even Clifford algebra of a
quadratic form over `L` that belongs to a semilinear map `j` with `j² = -1`. Then `E ⊗ ℝ` is the
product of the even Clifford algebras of the real forms, and the real points of the special Clifford
group of `E` are the products of even elements of the Lipschitz groups.
-/

open TensorProduct Module ShimuraDatum ComplementaryLemmas.Clifford CliffordAlgebra QuadraticMap
  QuadraticAlgebra

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {a : F}
  [Fact (∀ r, r ^ 2 ≠ a + 0 * r)] {V : Type} [AddCommGroup V]
  [Module F V] [Module (QuadraticAlgebra F a 0) V] [IsScalarTower F (QuadraticAlgebra F a 0) V]
  {Q : QuadraticForm (QuadraticAlgebra F a 0) V} {j : V →ₛₗ[starRingEnd (QuadraticAlgebra F a 0)] V}
  (hj : ∀ x, Q (j x) = starRingEnd _ (Q x)) (hjj : ∀ x, j (j x) = -x)
  {E : Subalgebra F (CliffordAlgebra Q)} (hE : ∀ x ∈ E, semilinearMap j hj x = x)
  (hE0 : ∀ x ∈ E, involute x = x)
  (hE1 : ∀ x y, ι Q x * ι Q y + ι Q (j x) * ι Q (j y) ∈ E)
  {τ : (F →+* ℝ) → QuadraticAlgebra F a 0 →+* ℝ} (hτ : ∀ v x, τ v (algebraMap F _ x) = v x)
  {W : (F →+* ℝ) → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℝ (W v)]
  {P : ∀ v, QuadraticForm ℝ (W v)} (f : ∀ v, V →ₛₗ[τ v] W v) (hf : ∀ v x, P v (f v x) = τ v (Q x))

variable (E) in
/-- The homomorphism `E ⊗_F (F ⊗ ℝ) → ∏ᵥ C(Pᵥ)`. -/
def formPlaces : E ⊗[F] (F ⊗[ℚ] ℝ) →+* ∀ v, CliffordAlgebra (P v) :=
  placesHom (fun v => (semilinearMap (f v) (hf v)).comp E.val.toRingHom) fun v c => by
    change semilinearMap (f v) (hf v) (algebraMap F (CliffordAlgebra Q) c) = _
    rw [IsScalarTower.algebraMap_apply F (QuadraticAlgebra F a 0), semilinearMap_algebraMap, hτ]

/-- The homomorphism `C(Q) ⊗_F (F ⊗ ℝ) → ∏ᵥ C(Pᵥ) × C(Pᵥ)`. -/
def fullPlaces : CliffordAlgebra Q ⊗[F] (F ⊗[ℚ] ℝ) →+*
    ∀ v, CliffordAlgebra (P v) × CliffordAlgebra (P v) :=
  placesHom (fun v => (semilinearMap (f v) (hf v)).prod
    ((semilinearMap (f v) (hf v)).comp (semilinearMap j hj))) fun v c => by
    have h : starRingEnd (QuadraticAlgebra F a 0) (algebraMap F _ c) = algebraMap F _ c := by
      ext <;> simp [starRingEnd_apply]
    rw [IsScalarTower.algebraMap_apply F (QuadraticAlgebra F a 0)]
    refine Prod.ext ?_ ?_
    · change semilinearMap (f v) (hf v) (algebraMap _ _ _) = algebraMap ℝ _ (v c)
      rw [semilinearMap_algebraMap, hτ]
    · change semilinearMap (f v) (hf v) (semilinearMap j hj (algebraMap _ _ _)) =
        algebraMap ℝ _ (v c)
      rw [semilinearMap_algebraMap, h, semilinearMap_algebraMap, hτ]

include hE in
/-- On `E` both components of `fullPlaces` are `formPlaces`. -/
theorem fullPlaces_map_val (x : E ⊗[F] (F ⊗[ℚ] ℝ)) (v : F →+* ℝ) :
    fullPlaces hj hτ f hf (Algebra.TensorProduct.map E.val (AlgHom.id F _) x) v =
      (formPlaces E hτ f hf x v, formPlaces E hτ f hf x v) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]; rfl
  | tmul x t =>
    rw [Algebra.TensorProduct.map_tmul, fullPlaces, formPlaces, placesHom_tmul, placesHom_tmul]
    refine Prod.ext rfl ?_
    change _ • semilinearMap (f v) (hf v) (semilinearMap j hj x) = _
    rw [hE x x.2]
    rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]; rfl

variable {n : Type*} (b : Basis n (QuadraticAlgebra F a 0) V) (c : ∀ v, Basis n ℝ (W v))
  (hbc : ∀ v i, c v i = f v (b i))

include hE hbc in
/-- `E ⊗ ℝ` embeds in the product of the Clifford algebras of the real forms. -/
theorem injective_formPlaces : Function.Injective (formPlaces E hτ f hf) := by
  refine injective_placesHom _ _ (Basis.ofVectorSpace F E) fun v => ?_
  refine linearIndependent_semilinearMap (f v) (hf v) b (c v) (hbc v) ?_
  refine linearIndependent_of_fixed hj ?_ fun i => hE _ (Subtype.mem _)
  exact (Basis.ofVectorSpace F E).linearIndependent.map' E.val.toLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)

include hbc in
omit [NumberField F] [NumberField.IsTotallyReal F] [Module F V]
  [IsScalarTower F (QuadraticAlgebra F a 0) V] in
/-- The vectors `fᵥ(x)` span the real space at `v`. -/
theorem span_range_eq_top (v : F →+* ℝ) : Submodule.span ℝ (Set.range (f v)) = ⊤ := by
  rw [eq_top_iff, ← (c v).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨b i, (hbc v i).symm⟩

include hE0 hE1 hbc in
/-- The image of `E ⊗ ℝ` is the product of the even Clifford algebras of the real forms. -/
theorem exists_formPlaces_eq_iff (y : ∀ v, CliffordAlgebra (P v)) :
    (∃ x, formPlaces E hτ f hf x = y) ↔ ∀ v, y v ∈ CliffordAlgebra.even (P v) := by
  have key := fun v => mem_span_iff_mem_even (f v) (hf v) (span_range_eq_top f b c hbc v) hE0 hE1
  constructor
  · rintro ⟨x, rfl⟩ v
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x t =>
      rw [formPlaces, placesHom_tmul]
      exact Subalgebra.smul_mem _ ((key v _).1 (Submodule.subset_span ⟨x, rfl⟩)) _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · intro hy
    obtain ⟨x, -, hx⟩ := exists_placesHom_eq
      (fun v => (semilinearMap (f v) (hf v)).comp E.val.toRingHom) _ (LinearMap.id : E →ₗ[F] E) y
      fun v => (key v (y v)).2 (hy v)
    exact ⟨x, hx⟩

include hjj in
omit [NumberField F] [NumberField.IsTotallyReal F] [Module F V]
  [IsScalarTower F (QuadraticAlgebra F a 0) V] in
/-- The square of the conjugation is the grading involution. -/
theorem semilinearMap_semilinearMap (x : CliffordAlgebra Q) :
    semilinearMap j hj (semilinearMap j hj x) = involute x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [semilinearMap_algebraMap, semilinearMap_algebraMap, AlgHom.commutes, starRingEnd_self_apply]
  | ι x => rw [semilinearMap_ι, semilinearMap_ι, hjj, map_neg, involute_ι]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

include hjj hbc in
/-- `C(Q) ⊗_F (F ⊗ ℝ)` embeds in the product of two copies of the Clifford algebras of the real
forms. -/
theorem injective_fullPlaces [Finite n] : Function.Injective (fullPlaces hj hτ f hf) := by
  have := charZero_of_injective_algebraMap (algebraMap F (QuadraticAlgebra F a 0)).injective
  have := Module.Finite.of_basis b
  let l := cliffordBasis Q
  refine injective_placesHom _ _ ((QuadraticAlgebra.basis a 0).smulTower l) fun v => ?_
  have h1 : LinearIndependent ℝ fun i => semilinearMap (f v) (hf v) (l i) :=
    linearIndependent_semilinearMap (f v) (hf v) b (c v) (hbc v) l.linearIndependent
  have h2 : LinearIndependent ℝ fun i =>
      semilinearMap (f v) (hf v) (semilinearMap j hj (l i)) := by
    refine linearIndependent_semilinearMap (f v) (hf v) b (c v) (hbc v) ?_
    refine l.linearIndependent.map_of_injective_injectiveₛ (starRingEnd (QuadraticAlgebra F a 0))
      (semilinearMap j hj).toAddMonoidHom (starRingEnd (QuadraticAlgebra F a 0)).injective
      (fun x y h => ?_) fun r m => ?_
    · have h := congrArg (semilinearMap j hj) h
      change semilinearMap j hj (semilinearMap j hj x) = semilinearMap j hj (semilinearMap j hj y)
        at h
      rw [semilinearMap_semilinearMap hj hjj, semilinearMap_semilinearMap hj hjj] at h
      exact involute_involutive.injective h
    · change semilinearMap j hj _ = _ • semilinearMap j hj m
      rw [semilinearMap_smul, starRingEnd_self_apply]
  rw [Fintype.linearIndependent_iff] at h1 h2 ⊢
  intro g hg
  have h0 : QuadraticAlgebra.basis a 0 0 = 1 := by
    rw [Basis.apply_eq_iff]
    ext i
    fin_cases i <;> simp
  have hω : QuadraticAlgebra.basis a 0 1 = ω := by
    rw [Basis.apply_eq_iff]
    ext i
    fin_cases i <;> simp
  have hω' : starRingEnd (QuadraticAlgebra F a 0) ω = -ω := by
    ext <;> simp [starRingEnd_apply]
  rw [Fintype.sum_prod_type_right] at hg
  simp only [Fin.sum_univ_two, Basis.smulTower_apply, h0, hω, one_smul] at hg
  have h3 : ∀ i, g (0, i) + g (1, i) * τ v ω = 0 := h1 _ (by
    have h := congrArg Prod.fst hg
    rw [Prod.fst_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    change _ = g (0, i) • semilinearMap (f v) (hf v) (l i) + g (1, i) •
      semilinearMap (f v) (hf v) (ω • l i)
    rw [semilinearMap_smul, add_smul, mul_smul])
  have h4 : ∀ i, g (0, i) - g (1, i) * τ v ω = 0 := h2 _ (by
    have h := congrArg Prod.snd hg
    rw [Prod.snd_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    change _ = g (0, i) • semilinearMap (f v) (hf v) (semilinearMap j hj (l i)) + g (1, i) •
      semilinearMap (f v) (hf v) (semilinearMap j hj (ω • l i))
    rw [semilinearMap_smul j, semilinearMap_smul (f v), hω', map_neg, sub_smul, mul_smul, neg_smul,
      smul_neg, sub_eq_add_neg])
  have h5 : ∀ k, g (1, k) = 0 := fun k => by
    have h := sub_eq_zero.2 ((h3 k).trans (h4 k).symm)
    rw [add_sub_sub_cancel, ← two_mul] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left two_ne_zero)).resolve_right
      ((map_ne_zero (τ v)).2 omega_ne_zero)
  have h6 : ∀ k, g (0, k) = 0 := fun k => by simpa [h5 k] using h3 k
  rintro ⟨i, k⟩
  fin_cases i
  exacts [h6 k, h5 k]

include hjj hbc in
omit [NumberField F] [NumberField.IsTotallyReal F] [Module F V]
  [IsScalarTower F (QuadraticAlgebra F a 0) V] in
/-- The pairs of vectors are the real span of the images of the vectors of `V`. -/
theorem mem_span_prod_iff (v : F →+* ℝ) (y : CliffordAlgebra (P v) × CliffordAlgebra (P v)) :
    y ∈ Submodule.span ℝ (Set.range fun m => (semilinearMap (f v) (hf v)).prod
      ((semilinearMap (f v) (hf v)).comp (semilinearMap j hj)) (ι Q m)) ↔
      y ∈ (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) ×ˢ
        (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) := by
  set S := Submodule.span ℝ (Set.range fun m => (semilinearMap (f v) (hf v)).prod
    ((semilinearMap (f v) (hf v)).comp (semilinearMap j hj)) (ι Q m)) with hS
  have h0 : ∀ m, (ι (P v) (f v m), ι (P v) (f v (j m))) ∈ S := fun m =>
    Submodule.subset_span ⟨m, Prod.ext (semilinearMap_ι _ _ _) (by
      change semilinearMap (f v) (hf v) (semilinearMap j hj (ι Q m)) = _
      rw [semilinearMap_ι, semilinearMap_ι])⟩
  have h1 : ∀ m, (ι (P v) (f v m), (0 : CliffordAlgebra (P v))) ∈ S := fun m => by
    have hω : 2 * τ v ω ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero (τ v)).2 omega_ne_zero)
    have h3 : starRingEnd (QuadraticAlgebra F a 0) ω = -ω := by
      ext <;> simp [starRingEnd_apply]
    rw [← inv_smul_smul₀ hω (ι (P v) (f v m), (0 : CliffordAlgebra (P v)))]
    refine S.smul_mem _ ?_
    convert add_mem (S.smul_mem (τ v ω) (h0 m)) (h0 ((ω : QuadraticAlgebra F a 0) • m)) using 1
    simp only [map_smulₛₗ, h3, map_neg, neg_smul, RingHom.id_apply, Prod.smul_mk, Prod.mk_add_mk,
      smul_zero, add_neg_cancel, two_mul, add_smul, add_zero]
  have h2 : ∀ m, ((0 : CliffordAlgebra (P v)), ι (P v) (f v m)) ∈ S := fun m => by
    have h := sub_mem (h0 (-j m)) (h1 (-j m))
    rwa [Prod.mk_sub_mk, sub_self, sub_zero, map_neg j, hjj, neg_neg] at h
  have h3 : ∀ w, (ι (P v) w, (0 : CliffordAlgebra (P v))) ∈ S ∧
      ((0 : CliffordAlgebra (P v)), ι (P v) w) ∈ S := fun w => by
    have hw : w ∈ Submodule.span ℝ (Set.range (f v)) :=
      span_range_eq_top f b c hbc v ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, rfl⟩ := h
      exact ⟨h1 m, h2 m⟩
    | zero => rw [map_zero]; exact ⟨zero_mem _, zero_mem _⟩
    | add x y _ _ hx hy =>
      have h := And.intro (add_mem hx.1 hy.1) (add_mem hx.2 hy.2)
      rwa [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, ← map_add] at h
    | smul t x _ hx =>
      have h := And.intro (S.smul_mem t hx.1) (S.smul_mem t hx.2)
      rwa [Prod.smul_mk, Prod.smul_mk, smul_zero, ← map_smul] at h
  constructor
  · intro h
    have hle : S ≤ (LinearMap.range (ι (P v))).prod (LinearMap.range (ι (P v))) := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      refine ⟨⟨f v m, (semilinearMap_ι _ _ _).symm⟩, f v (j m), ?_⟩
      change _ = semilinearMap (f v) (hf v) (semilinearMap j hj (ι Q m))
      rw [semilinearMap_ι, semilinearMap_ι]
    exact hle h
  · rintro ⟨⟨w, hw⟩, w', hw'⟩
    have h := add_mem (h3 w).1 (h3 w').2
    rwa [hw, hw', Prod.mk_add_mk, add_zero, zero_add] at h

include hjj hbc in
/-- The vectors over `F ⊗ ℝ` are the elements whose two components at every place are vectors. -/
theorem mem_tensorVectors_form_iff [Finite n] (x : CliffordAlgebra Q ⊗[F] (F ⊗[ℚ] ℝ)) :
    x ∈ tensorVectors F Q (F ⊗[ℚ] ℝ) ↔ ∀ v, fullPlaces hj hτ f hf x v ∈
      (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) ×ˢ
        (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) :=
  (mem_range_rTensor_iff _ _ (injective_fullPlaces hj hjj hτ f hf b c hbc)
    ((ι Q).restrictScalars F) x).trans
    (forall_congr' fun v => mem_span_prod_iff hj hjj f hf b c hbc v _)

include hjj hbc in
/-- Every family of pairs of real vectors comes from a vector over `F ⊗ ℝ`. -/
theorem exists_fullPlaces_eq (y : ∀ v, CliffordAlgebra (P v) × CliffordAlgebra (P v))
    (hy : ∀ v, y v ∈ (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) ×ˢ
      (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v)))) :
    ∃ x ∈ tensorVectors F Q (F ⊗[ℚ] ℝ), fullPlaces hj hτ f hf x = y :=
  exists_placesHom_eq _ _ ((ι Q).restrictScalars F) y
    fun v => (mem_span_prod_iff hj hjj f hf b c hbc v _).2 (hy v)

include hj hjj hE hE0 hE1 hbc in
/-- The real points of the special Clifford group of `E` are the elements whose components lie in
the Lipschitz groups of the real forms. -/
theorem mem_formPoints_real_iff [Nonempty n] [Finite n]
    (hP : ∀ v, (associated (R := ℝ) (P v)).SeparatingLeft) (x : E ⊗[F] (F ⊗[ℚ] ℝ)) :
    x ∈ formPoints E (F ⊗[ℚ] ℝ) ↔ ∀ v, ∃ u ∈ lipschitzGroup (P v),
      (u : CliffordAlgebra (P v)) = formPlaces E hτ f hf x v := by
  have he : ∀ v, formPlaces E hτ f hf x v ∈ CliffordAlgebra.even (P v) :=
    (exists_formPlaces_eq_iff hE0 hE1 hτ f hf b c hbc _).1 ⟨x, rfl⟩
  have hu : IsUnit x ↔ ∀ v, IsUnit (formPlaces E hτ f hf x v) := by
    refine ⟨fun h v => Pi.isUnit_iff.1 (h.map (formPlaces E hτ f hf)) v, fun h => ?_⟩
    choose u hu using h
    obtain ⟨y, hy⟩ := (exists_formPlaces_eq_iff hE0 hE1 hτ f hf b c hbc
      fun v => ((u v)⁻¹ : (CliffordAlgebra (P v))ˣ)).2 fun v => by
        have h := he v
        rw [← hu, mem_even_iff] at h
        refine mem_even_iff.2 (Units.eq_inv_of_mul_eq_one_right ?_)
        rw [← h, ← map_mul, Units.inv_mul, map_one]
    have h1 : x * y = 1 := injective_formPlaces hj hE hτ f hf b c hbc (by
      rw [map_mul, hy, map_one]
      exact funext fun v => by rw [Pi.mul_apply, ← hu, Units.mul_inv]; rfl)
    have h2 : y * x = 1 := injective_formPlaces hj hE hτ f hf b c hbc (by
      rw [map_mul, hy, map_one]
      exact funext fun v => by rw [Pi.mul_apply, ← hu, Units.inv_mul]; rfl)
    exact ⟨⟨x, y, h1, h2⟩, rfl⟩
  have hn := normalizes_iff_forall (injective_fullPlaces hj hjj hτ f hf b c hbc)
    (V := (tensorVectors F Q (F ⊗[ℚ] ℝ) : Set (CliffordAlgebra Q ⊗[F] (F ⊗[ℚ] ℝ))))
    (V' := fun v => (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) ×ˢ
      (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))))
    (fun v => ⟨zero_mem (LinearMap.range (ι (P v))), zero_mem (LinearMap.range (ι (P v)))⟩)
    (mem_tensorVectors_form_iff hj hjj hτ f hf b c hbc)
    (fun y hy => (exists_fullPlaces_eq hj hjj hτ f hf b c hbc y hy).imp fun _ h => h.2)
    (Algebra.TensorProduct.map E.val (AlgHom.id F _) x)
  have h0 : ∀ v, (0 : CliffordAlgebra (P v)) ∈
    (LinearMap.range (ι (P v)) : Set (CliffordAlgebra (P v))) := fun v => zero_mem _
  refine (and_congr hu hn).trans (forall_and.symm.trans (forall_congr' fun v => ?_))
  have := Module.Finite.of_basis (c v)
  have : Nontrivial (W v) := ⟨c v (Classical.arbitrary n), 0, (c v).ne_zero _⟩
  rw [exists_lipschitzGroup_iff (hP v) (he v), fullPlaces_map_val hj hE hτ f hf,
    normalizes_prod_iff (h0 v) (h0 v), and_self]

include hj hjj hE hE0 hE1 hbc in
/-- For vectors `xᵥ`, `yᵥ` with `(xᵥ yᵥ)² = -1` at the real places: there is a homomorphism
`h : 𝕊 → G_ℝ` into the special Clifford group of `E` with components `h(a + b i) = a + b xᵥ yᵥ` at
the places of `S`, and `1` at the other places. -/
theorem exists_formHom_real [Finite n] (S : (F →+* ℝ) → Bool) (x y : ∀ v, W v)
    (hxy : ∀ v, ι (P v) (x v) * ι (P v) (y v) * (ι (P v) (x v) * ι (P v) (y v)) = -1) :
    ∃ h : DeligneHom (formGroup E), ∀ (z : ℂˣ) (v : F →+* ℝ),
      formPlaces E hτ f hf (formGroupPoints E (.of ℚ ℝ) (h.toFun z)) v =
        if S v then algebraMap ℝ _ (z : ℂ).re + (z : ℂ).im • (ι (P v) (x v) * ι (P v) (y v))
        else 1 := by
  have hinj := injective_formPlaces hj hE hτ f hf b c hbc
  obtain ⟨u, hu, hu'⟩ := exists_fullPlaces_eq hj hjj hτ f hf b c hbc
    (fun v => (ι (P v) (x v), ι (P v) (x v))) fun v => ⟨⟨x v, rfl⟩, x v, rfl⟩
  obtain ⟨w, hw, hw'⟩ := exists_fullPlaces_eq hj hjj hτ f hf b c hbc
    (fun v => (ι (P v) (y v), ι (P v) (y v))) fun v => ⟨⟨y v, rfl⟩, y v, rfl⟩
  obtain ⟨J, hJ⟩ := (exists_formPlaces_eq_iff hE0 hE1 hτ f hf b c hbc
    fun v => ι (P v) (x v) * ι (P v) (y v)).2 fun v => ι_mul_ι_mem_evenOdd_zero _ _ _
  have hJu : Algebra.TensorProduct.map E.val (AlgHom.id F _) J = u * w :=
    injective_fullPlaces hj hjj hτ f hf b c hbc (funext fun v => by
      rw [fullPlaces_map_val hj hE hτ f hf, hJ, map_mul, hu', hw']
      rfl)
  have hJJ : J * J = -1 := hinj (by
    rw [map_mul, hJ, map_neg, map_one]
    exact funext hxy)
  let e := (realPlaces F ℝ).symm fun v => if S v then 1 else 0
  have he : e * e = e := by
    rw [← map_mul]
    congr 1
    funext v
    simp
  obtain ⟨h, hh⟩ := exists_formHom hu hw hJu hJJ he
  refine ⟨h, fun z v => ?_⟩
  have h1 : ∀ t, formPlaces E hτ f hf (1 ⊗ₜ t) v = algebraMap ℝ _ (realPlaces F ℝ t v) := by
    intro t
    rw [formPlaces, placesHom_tmul, map_one, Algebra.algebraMap_eq_smul_one]
  have h2 : realPlaces F ℝ e v = if S v then 1 else 0 := by rw [AlgEquiv.apply_symm_apply]
  have h3 : ∀ r : ℝ, realPlaces F ℝ (1 ⊗ₜ r) v = r := fun r => by simp
  rw [hh, map_add, map_mul, map_add, map_mul, hJ, map_sub, map_one]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, h1, h2, h3]
  split_ifs with hS
  · rw [map_one, mul_one, sub_self, add_zero, ← Algebra.commutes, ← Algebra.smul_def]
  · rw [map_zero, mul_zero, zero_add, sub_zero]

end ComplementaryLemmas.ShimuraClassical
