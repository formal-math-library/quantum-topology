import Canon.AlgebraicGeometry.Hitchin.Cameral
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Complex.Basic

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CameralSanity

variable {C : Scheme.{u}} {W : Type*} [Group W]

/-- The action of `w` restricts to the identity on `X^w`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
lemma fixedLocusι_comp (X : Action (Over C) W) (w : W) :
    fixedLocusι X w ≫ Over.Hom.left (X.ρ w) = fixedLocusι X w := by
  have hc := pullback.condition (f := pullback.diagonal X.V.hom)
    (g := pullback.lift (𝟙 X.V.left) (Over.Hom.left (X.ρ w))
      (by rw [Category.id_comp]; exact (Over.w (X.ρ w)).symm))
  have h1 := hc =≫ pullback.fst X.V.hom X.V.hom
  have h2 := hc =≫ pullback.snd X.V.hom X.V.hom
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst,
    pullback.lift_snd, Category.comp_id] at h1 h2
  exact h2.symm.trans h1

/-- Every point lies on `X^1`: the identity is in every inertia group.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem one_mem_inertia (X : Action (Over C) W) (x : X.V.left) : (1 : W) ∈ inertia X x := by
  have h1 : Over.Hom.left (X.ρ 1) = 𝟙 X.V.left := by rw [map_one]; rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : X.V.left ⟶ fixedLocus X 1, σ ≫ fixedLocusι X 1 = 𝟙 _ :=
    ⟨pullback.lift (𝟙 _) (𝟙 _) (by
      apply pullback.hom_ext <;>
        simp only [Category.id_comp, pullback.diagonal_fst, pullback.lift_fst,
          pullback.diagonal_snd, pullback.lift_snd, h1]), pullback.lift_snd _ _ _⟩
  refine ⟨σ x, ?_⟩
  show fixedLocusι X 1 (σ x) = x
  rw [← Scheme.Hom.comp_apply, hσ]
  rfl

/-- An element of the inertia group of `x` fixes `x`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem inertia_fixes (X : Action (Over C) W) (x : X.V.left) (w : W) (hw : w ∈ inertia X x) :
    Over.Hom.left (X.ρ w) x = x := by
  obtain ⟨y, rfl⟩ := hw
  rw [← Scheme.Hom.comp_apply, fixedLocusι_comp]

/-- The reflection `s_α` fixes the subdivisor `D^α` pointwise.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem ramificationComponent_fixed (X : Action (Over C) W) {ι : Type*} (s : ι → W) (i : ι) :
    (ramificationComponent X s i).hom ≫ Over.Hom.left (X.ρ (s i)) =
      (ramificationComponent X s i).hom :=
  fixedLocusι_comp X (s i)

/-- No reflection lies in the inertia group of a point of `C̃⁰`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem reflection_not_mem_inertia_of_unramified (X : Action (Over C) W) {ι : Type*}
    (s : ι → W) (x : X.V.left) (hx : x ∈ unramifiedLocus X s) (i : ι) : s i ∉ inertia X x :=
  fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩)

/-- The summand `D^α → D` of the ramification divisor, followed by `D → X`, is `X^{s_α} → X`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem ι_ramificationDivisor (X : Action (Over C) W) {ι : Type*} [Small.{u} ι] (s : ι → W)
    (i : ι) : Sigma.ι (fun i => fixedLocus X (s i)) i ≫ (ramificationDivisor X s).hom =
      (ramificationComponent X s i).hom :=
  Sigma.ι_desc _ _

/-- The image of the ramification divisor `D → X` is its support `⋃_α X^{s_α}`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem range_ramificationDivisor (X : Action (Over C) W) {ι : Type*} [Small.{u} ι]
    (s : ι → W) : Set.range (ramificationDivisor X s).hom = cameralRamificationLocus X s := by
  ext x
  simp only [cameralRamificationLocus, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, z, rfl⟩ := (sigmaOpenCover fun i => fixedLocus X (s i)).exists_eq y
    exact ⟨i, z, (congrArg (fun f => f z) (ι_ramificationDivisor X s i)).symm.trans
      (Scheme.Hom.comp_apply _ _ z)⟩
  · rintro ⟨i, y, rfl⟩
    exact ⟨Sigma.ι (fun i => fixedLocus X (s i)) i y, (Scheme.Hom.comp_apply _ _ y).symm.trans
      (congrArg (fun f => f y) (ι_ramificationDivisor X s i))⟩

/-- Under simple Galois ramification the fixed loci of two distinct reflections are disjoint:
the summands `D^α`, `D^β` of `D` have disjoint images in `X`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem disjoint_range_fixedLocusι_of_simple (X : Action (Over C) W) {ι : Type*} (s : ι → W)
    (h : HasSimpleGaloisRamification X s) {i j : ι} (hi : s i ≠ 1) (hj : s j ≠ 1)
    (hij : s i ≠ s j) :
    Disjoint (Set.range (fixedLocusι X (s i))) (Set.range (fixedLocusι X (s j))) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rcases (h.2.1 x (s i) hx hi).2 (s j) hx' with h1 | h1
  exacts [hj h1, hij h1.symm]

/-- Empty root system: the ramification divisor `D` is the empty scheme.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem isEmpty_ramificationDivisor_pEmpty (X : Action (Over C) W) (s : PEmpty → W) :
    IsEmpty (ramificationDivisor X s).left :=
  ⟨fun y => by
    obtain ⟨i, -, -⟩ := (sigmaOpenCover fun i => fixedLocus X (s i)).exists_eq y
    exact i.elim⟩

/-- Trivial Weyl group, no roots: simple Galois ramification is reducedness.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem simple_iff_isReduced_of_trivial [Subsingleton W] (X : Action (Over C) W)
    (s : Empty → W) : HasSimpleGaloisRamification X s ↔ IsReduced X.V.left :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ w _ hw => absurd (Subsingleton.elim w 1) hw,
    fun i => i.elim⟩⟩

/-- Two distinct non-trivial elements in one inertia group rule out simple ramification.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem not_simple_of_two_in_inertia (X : Action (Over C) W) {ι : Type*} (s : ι → W)
    (x : X.V.left) (w w' : W) (hw : w ∈ inertia X x) (hw' : w' ∈ inertia X x) (h1 : w ≠ 1)
    (h1' : w' ≠ 1) (hne : w ≠ w') : ¬ HasSimpleGaloisRamification X s := by
  intro h
  rcases (h.2.1 x w hw h1).2 w' hw' with h | h
  exacts [h1' h, hne h.symm]

/-- A non-trivial non-reflection in an inertia group rules out simple ramification.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem not_simple_of_nonreflection (X : Action (Over C) W) {ι : Type*} (s : ι → W)
    (x : X.V.left) (w : W) (hw : w ∈ inertia X x) (h1 : w ≠ 1) (hs : ∀ i, w ≠ s i) :
    ¬ HasSimpleGaloisRamification X s := fun h =>
  let ⟨i, hi⟩ := (h.2.1 x w hw h1).1
  hs i hi

/-- Under simple ramification each `D^α` is reduced (ramification index one).
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem isReduced_fixedLocus_of_simple (X : Action (Over C) W) {ι : Type*} (s : ι → W)
    (h : HasSimpleGaloisRamification X s) (i : ι) : IsReduced (fixedLocus X (s i)) :=
  h.2.2 i

section ZModTwo

open Polynomial

variable (R : Type u) [CommRing R] (B : Type u) [CommRing B] [Algebra R B]

/-- `a ∈ ℤ/2` acting on `B` through an `R`-algebra map `φ`: `0 ↦ id`, `1 ↦ φ`. -/
def z2Act (φ : B →ₐ[R] B) (a : ZMod 2) : B →ₐ[R] B :=
  if a = 0 then AlgHom.id R B else φ

lemma z2Act_add (φ : B →ₐ[R] B) (hφ : φ.comp φ = AlgHom.id R B) (a b : ZMod 2) :
    z2Act R B φ (a + b) = (z2Act R B φ a).comp (z2Act R B φ b) := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp only [z2Act, h11, ↓reduceIte, one_ne_zero, hφ, add_zero, zero_add, AlgHom.comp_id,
      AlgHom.id_comp]

/-- `Spec B` as a scheme over `Spec R`. -/
def z2V : Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))

variable {R B}

/-- The automorphism of `Spec B` over `Spec R` induced by an `R`-algebra map. -/
def z2Spec (φ : B →ₐ[R] B) : z2V R B ⟶ z2V R B :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    simp only [z2V, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap)

lemma z2Spec_comp (φ ψ : B →ₐ[R] B) : z2Spec (φ.comp ψ) = z2Spec φ ≫ z2Spec ψ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (φ.comp ψ).toRingHom) =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma z2Spec_id : z2Spec (AlgHom.id R B) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (RingHom.id B)) = 𝟙 (Spec (CommRingCat.of B))
  rw [CommRingCat.ofHom_id, Spec.map_id]

variable (R B)

/-- The `ℤ/2`-scheme `Spec B` over `Spec R`, the generator acting by an involution `φ`. -/
def z2Scheme (φ : B →ₐ[R] B) (hφ : φ.comp φ = AlgHom.id R B) :
    Action (Over (Spec (CommRingCat.of R))) (Multiplicative (ZMod 2)) where
  V := z2V R B
  ρ :=
    { toFun := fun g => z2Spec (z2Act R B φ (Multiplicative.toAdd g))
      map_one' := by simp only [z2Act, toAdd_one, ↓reduceIte, z2Spec_id, End.one_def]
      map_mul' := fun g h => by
        rw [End.mul_def, toAdd_mul, add_comm, z2Act_add R B φ hφ, z2Spec_comp] }

lemma z2Scheme_ρ_left (φ : B →ₐ[R] B) (hφ : φ.comp φ = AlgHom.id R B) :
    Over.Hom.left ((z2Scheme R B φ hφ).ρ (Multiplicative.ofAdd 1)) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  change Over.Hom.left (z2Spec (z2Act R B φ 1)) = _
  rw [z2Act, if_neg (by decide)]
  rfl

variable (q : R)

/-- The coordinate ring `R[y]/(y² - q)` of the double cover `y² = q`. -/
abbrev SqAlg : Type u := AdjoinRoot (X ^ 2 - Polynomial.C q : R[X])

lemma root_sq :
    AdjoinRoot.root (X ^ 2 - Polynomial.C q : R[X]) ^ 2 = algebraMap R (SqAlg R q) q := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - Polynomial.C q : R[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

/-- The involution `y ↦ -y` of `R[y]/(y² - q)`. -/
def sqNeg : SqAlg R q →ₐ[R] SqAlg R q :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R (SqAlg R q)) (-AdjoinRoot.root _) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, root_sq, Algebra.ofId_apply,
      AlgHom.coe_toRingHom, sub_self])

lemma sqNeg_root : sqNeg R q (AdjoinRoot.root _) = -AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma sqNeg_comp : (sqNeg R q).comp (sqNeg R q) = AlgHom.id R (SqAlg R q) :=
  AdjoinRoot.algHom_ext (by
    simp only [AlgHom.coe_comp, Function.comp_apply, sqNeg_root, map_neg, neg_neg,
      AlgHom.coe_id, id_eq])

/-- The double cover `y² = q` of `Spec R` as a `ℤ/2`-scheme, `ℤ/2` acting by `y ↦ -y`: the
`PGL(2)` cameral cover of `q`.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
def sqCover : Action (Over (Spec (CommRingCat.of R))) (Multiplicative (ZMod 2)) :=
  z2Scheme R (SqAlg R q) (sqNeg R q) (sqNeg_comp R q)

/-- If `2 ≠ 0` in `R`, the generator of `ℤ/2` acts non-trivially on the cover `y² = q`.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem sqCover_ρ_ne_one (h2 : (2 : R) ≠ 0) :
    (sqCover R q).ρ (Multiplicative.ofAdd 1) ≠ 𝟙 _ := by
  intro h
  have h' := congrArg Over.Hom.left h
  rw [sqCover, z2Scheme_ρ_left] at h'
  rw [Over.id_left] at h'
  change _ = 𝟙 (Spec (CommRingCat.of (SqAlg R q))) at h'
  rw [← Spec.map_id, Spec.map_inj] at h'
  have hr : sqNeg R q (AdjoinRoot.root _) = AdjoinRoot.root _ :=
    congrArg (fun f => f.hom (AdjoinRoot.root (X ^ 2 - Polynomial.C q : R[X]))) h'
  rw [sqNeg_root] at hr
  have h2r : AdjoinRoot.mk (X ^ 2 - Polynomial.C q : R[X]) (Polynomial.C 2 * X) = 0 := by
    rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_ofNat]
    linear_combination -hr
  have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  refine (monic_X_pow_sub_C q two_ne_zero).not_dvd_of_natDegree_lt ?_ ?_
    (AdjoinRoot.mk_eq_zero.1 h2r)
  · simpa only [ne_eq, isRegular_X, IsRegular.right, IsRightRegular.mul_right_eq_zero_iff,
      C_eq_zero] using h2
  · rw [natDegree_C_mul_X _ h2, natDegree_sub_C, natDegree_X_pow]
    omega

/-- The source's `b = 0` for `PGL(2)`: over a nonzero ring `R` the double cover `y² = 0` is
not simply ramified (it is not reduced), whatever the roots.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem not_simple_sqCover_zero [Nontrivial R] {ι : Type*} (s : ι → Multiplicative (ZMod 2)) :
    ¬ HasSimpleGaloisRamification (sqCover R 0) s := by
  intro h
  have hred : _root_.IsReduced (SqAlg R 0) :=
    (affine_isReduced_iff (CommRingCat.of (SqAlg R 0))).1 h.1
  have hnil : IsNilpotent (AdjoinRoot.root (X ^ 2 - Polynomial.C 0 : R[X])) :=
    ⟨2, (root_sq R 0).trans (map_zero _)⟩
  have h0 := AdjoinRoot.mk_eq_zero.1 (hnil.eq_zero (R := SqAlg R 0))
  refine (monic_X_pow_sub_C (0 : R) two_ne_zero).not_dvd_of_natDegree_lt X_ne_zero ?_ h0
  rw [natDegree_X, natDegree_sub_C, natDegree_X_pow]
  omega

/-- The swap `(a, b) ↦ (b, a)` of `R × R`. -/
def prodSwap : (R × R) →ₐ[R] (R × R) := (AlgHom.snd R R R).prod (AlgHom.fst R R R)

lemma prodSwap_comp : (prodSwap R).comp (prodSwap R) = AlgHom.id R (R × R) := by
  ext <;> rfl

/-- `C ⨿ C = Spec (R × R)` over `C = Spec R`, `ℤ/2` swapping the two copies.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
def swapCover : Action (Over (Spec (CommRingCat.of R))) (Multiplicative (ZMod 2)) :=
  z2Scheme R (R × R) (prodSwap R) (prodSwap_comp R)

lemma spec_prodSwap_apply_ne (x : Spec (CommRingCat.of (R × R))) :
    Spec.map (CommRingCat.ofHom (prodSwap R).toRingHom) x ≠ x := by
  rw [Spec.map_apply]
  intro hx
  have hmem : ∀ a : R × R, prodSwap R a ∈ x.asIdeal ↔ a ∈ x.asIdeal := fun a => by
    exact Iff.of_eq (congrArg (fun y : PrimeSpectrum (R × R) => a ∈ y.asIdeal) hx)
  have he : ((1, 0) : R × R) * (0, 1) ∈ x.asIdeal := by
    convert x.asIdeal.zero_mem using 1
    ext
    · simp only [Prod.mk_mul_mk, mul_zero, mul_one, Prod.fst_zero]
    · simp only [Prod.mk_mul_mk, mul_zero, mul_one, Prod.snd_zero]
  have h10 : ((1, 0) : R × R) ∈ x.asIdeal ∧ ((0, 1) : R × R) ∈ x.asIdeal := by
    rcases x.isPrime.mem_or_mem he with h | h
    · exact ⟨h, (hmem (1, 0)).2 h⟩
    · exact ⟨(hmem (0, 1)).2 h, h⟩
  apply x.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  convert x.asIdeal.add_mem h10.1 h10.2 using 1
  ext
  · simp only [Prod.fst_one, Prod.mk_add_mk, add_zero, zero_add]
  · simp only [Prod.snd_one, Prod.mk_add_mk, add_zero, zero_add]

/-- The swap moves every point of `C ⨿ C`: the action is free (and non-trivial).
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem swapCover_ρ_apply_ne (x : (swapCover R).V.left) :
    Over.Hom.left ((swapCover R).ρ (Multiplicative.ofAdd 1)) x ≠ x := by
  have e := z2Scheme_ρ_left R (R × R) (prodSwap R) (prodSwap_comp R)
  change Over.Hom.left ((z2Scheme R (R × R) (prodSwap R) (prodSwap_comp R)).ρ
    (Multiplicative.ofAdd 1)) x ≠ x
  rw [e]
  exact spec_prodSwap_apply_ne R x

/-- The swap on `C ⨿ C` over a reduced affine `C` has simple Galois ramification (with the
generator as the one reflection): every inertia group is trivial and `X^s` is empty.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem simple_swapCover [_root_.IsReduced R] :
    HasSimpleGaloisRamification (swapCover R) fun _ : Unit => Multiplicative.ofAdd 1 := by
  have hw : ∀ w : Multiplicative (ZMod 2), w ≠ 1 → w = Multiplicative.ofAdd 1 := by decide
  have hfix : ∀ x w, w ∈ inertia (swapCover R) x → w ≠ 1 → False := fun x w hx h1 =>
    swapCover_ρ_apply_ne R x (hw w h1 ▸ inertia_fixes _ x w hx)
  refine ⟨(affine_isReduced_iff (CommRingCat.of (R × R))).2 inferInstance,
    fun x w hx h1 => (hfix x w hx h1).elim, fun _ => ?_⟩
  have : IsEmpty (fixedLocus (swapCover R) (Multiplicative.ofAdd 1)) :=
    ⟨fun y => hfix _ _ ⟨y, rfl⟩ (by decide)⟩
  exact @isReduced_of_isReduced_stalk _ fun y => isEmptyElim y

end ZModTwo

section ZModTwoFixed

open Polynomial TensorProduct

variable (R : Type u) [CommRing R] {B : Type u} [CommRing B] [Algebra R B]

/-- The ideal of `B` generated by the `b - φ b`. -/
def fixIdeal (φ : B →ₐ[R] B) : Ideal B := Ideal.span (Set.range fun b => b - φ b)

variable {R}

/-- Each `b - φ b` lies in the ideal `(b - φ b)`. -/
lemma sub_mem_fixIdeal (φ : B →ₐ[R] B) (b : B) : b - φ b ∈ fixIdeal R φ :=
  Ideal.subset_span ⟨b, rfl⟩

/-- `B ⧸ (b - φ b)` is the pushout of the multiplication `b ⊗ b' ↦ b b'` and of
`b ⊗ b' ↦ b φ(b')`. -/
lemma isPushout_fixIdeal (φ : B →ₐ[R] B) :
    IsPushout (CommRingCat.ofHom (Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk (fixIdeal R φ)))
      (CommRingCat.ofHom (Ideal.Quotient.mk (fixIdeal R φ))) := by
  have hw : ∀ {T : CommRingCat} (f g : CommRingCat.of B ⟶ T),
      CommRingCat.ofHom (Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).toRingHom ≫ f =
        CommRingCat.ofHom (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom ≫ g →
      (∀ b, f.hom b = g.hom b) ∧ ∀ b, f.hom b = g.hom (φ b) := by
    intro T f g h
    have h' := fun t => congrArg (fun k => k.hom t) h
    refine ⟨fun b => ?_, fun b => ?_⟩
    · simpa only [AlgHom.toRingHom_eq_coe, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom,
        RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_one,
        Algebra.TensorProduct.productMap_apply_tmul,
        AlgHom.coe_id, id_eq, map_one] using h' (b ⊗ₜ 1)
    · simpa only [AlgHom.toRingHom_eq_coe, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom,
        RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, one_mul,
        Algebra.TensorProduct.productMap_apply_tmul,
        AlgHom.coe_id, id_eq] using h' (1 ⊗ₜ b)
  have hker : ∀ {T : CommRingCat} (f g : CommRingCat.of B ⟶ T),
      CommRingCat.ofHom (Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).toRingHom ≫ f =
        CommRingCat.ofHom (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom ≫ g →
      ∀ a ∈ fixIdeal R φ, f.hom a = 0 := by
    intro T f g h a ha
    refine (Ideal.span_le (I := RingHom.ker f.hom)).2 ?_ ha
    rintro _ ⟨b, rfl⟩
    have := hw f g h
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, this.2 b, ← this.1 (φ b), sub_self]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift _ s.inl.hom (hker _ _ s.condition)))
    (fun s => ?_) (fun s => ?_) (fun s m h1 _ => ?_))
  · refine CommRingCat.hom_ext (RingHom.ext fun t => ?_)
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
    | tmul a b =>
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        AlgHom.coe_id, id_eq, map_mul]
      rw [Ideal.Quotient.eq.2 (sub_mem_fixIdeal φ b)]
    | add x y hx hy => simp only [map_add, hx, hy]
  · ext b
    simp only [AlgHom.toRingHom_eq_coe, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom,
      RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.lift_mk]
  · ext b
    simp only [AlgHom.toRingHom_eq_coe, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom,
      RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.lift_mk, (hw _ _ s.condition).1 b]
  · ext b
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply,
      ConcreteCategory.hom_ofHom, Ideal.Quotient.lift_mk, CommRingCat.hom_comp] using
      congrArg (fun k => k.hom b) h1

variable (R B) in
/-- The map `(𝟙, φ) : Spec B → Spec B ×_{Spec R} Spec B` is `Spec` of `b ⊗ b' ↦ b φ(b')`. -/
lemma lift_z2Scheme (φ : B →ₐ[R] B) (hφ : φ.comp φ = AlgHom.id R B) :
    pullback.lift (𝟙 (z2Scheme R B φ hφ).V.left)
        (Over.Hom.left ((z2Scheme R B φ hφ).ρ (Multiplicative.ofAdd 1)))
        ((Category.id_comp _).trans (Over.w _).symm) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom) ≫
        (pullbackSpecIso R B B).inv := by
  have e := z2Scheme_ρ_left R B φ hφ
  apply pullback.hom_ext
  · erw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    change 𝟙 (Spec (CommRingCat.of B)) = _
    rw [← Spec.map_id]
    congr 1
    ext b
    simp only [CommRingCat.hom_id, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
      CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_id, id_eq, map_one, mul_one]
  · erw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, e]
    congr 1
    ext b
    simp only [AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, RingHom.coe_coe,
      CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.productMap_apply_tmul,
      AlgHom.coe_id, id_eq, one_mul]

variable (R B) in
/-- The square `Spec (B ⧸ (b - φ b)) ⇉ Spec B ⇉ Spec (B ⊗[R] B)`, of the diagonal and of
`Spec` of `b ⊗ b' ↦ b φ(b')`, is a pull-back. -/
lemma isPullback_spec_fixIdeal (φ : B →ₐ[R] B) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fixIdeal R φ))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fixIdeal R φ))))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).toRingHom) ≫
        (pullbackSpecIso R B B).inv)
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.productMap (AlgHom.id R B) φ).toRingHom) ≫
        (pullbackSpecIso R B B).inv) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_fixIdeal φ)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (pullbackSpecIso R B B).symm
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp])

variable (R B) in
/-- The fixed locus of the generator on the `ℤ/2`-scheme `Spec B` is `Spec (B ⧸ (b - φ b))`. -/
def fixedLocusZ2SchemeIso (φ : B →ₐ[R] B) (hφ : φ.comp φ = AlgHom.id R B) :
    Spec (CommRingCat.of (B ⧸ fixIdeal R φ)) ≅
      fixedLocus (z2Scheme R B φ hφ) (Multiplicative.ofAdd 1) :=
  (isPullback_spec_fixIdeal R B φ).isoPullback ≪≫
    pullback.congrHom (diagonal_SpecMap R B).symm (lift_z2Scheme R B φ hφ).symm

/-- `X^s` for the `ℤ/2`-scheme `Spec B` is `Spec (B ⧸ (b - φ b))` over `X`: under the
isomorphism, `X^s → X` is `Spec` of the quotient map `B → B ⧸ (b - φ b)`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
lemma fixedLocusZ2SchemeIso_hom_ι (φ : B →ₐ[R] B) (hφ : φ.comp φ = AlgHom.id R B) :
    (fixedLocusZ2SchemeIso R B φ hφ).hom ≫ fixedLocusι _ _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (fixIdeal R φ))) := by
  erw [fixedLocusZ2SchemeIso, Iso.trans_hom, Category.assoc, pullback.congrHom_hom,
    pullback.lift_snd, Category.comp_id]
  exact IsPullback.isoPullback_hom_snd _

variable (R) (q : R)

/-- `y ↦ 0` on `R[y]/(y² - q)`, with values in `R ⧸ (q)`. -/
def sqEvZero : SqAlg R q →ₐ[R] R ⧸ Ideal.span {q} :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) 0 (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, zero_pow two_ne_zero, zero_sub, neg_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self q))

/-- `y ↦ 0` is invariant under `y ↦ -y`. -/
lemma sqEvZero_comp_sqNeg : (sqEvZero R q).comp (sqNeg R q) = sqEvZero R q :=
  AdjoinRoot.algHom_ext (by
    simp only [sqEvZero, AlgHom.coe_comp, Function.comp_apply, sqNeg_root, map_neg,
      AdjoinRoot.liftAlgHom_root, neg_zero])

/-- For a non-unit `q`, the reflection `y ↦ -y` of the double cover `y² = q` of `Spec R` has a
non-empty fixed locus: the section `y = 0` over `Spec (R ⧸ (q))` lies on `X^s`.
Catalogue: rt-con-ramification-divisor-cameral-cover-labeled-roots. -/
theorem nonempty_fixedLocus_sqCover (hq : ¬ IsUnit q) :
    Nonempty (fixedLocus (sqCover R q) (Multiplicative.ofAdd 1)) := by
  let σ : Spec (CommRingCat.of (R ⧸ Ideal.span {q})) ⟶ (sqCover R q).V.left :=
    Spec.map (CommRingCat.ofHom (sqEvZero R q).toRingHom)
  have hσ : σ ≫ Over.Hom.left ((sqCover R q).ρ (Multiplicative.ofAdd 1)) = σ := by
    erw [z2Scheme_ρ_left R (SqAlg R q) (sqNeg R q) (sqNeg_comp R q), ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    exact congrArg AlgHom.toRingHom (sqEvZero_comp_sqNeg R q)
  have : Nontrivial (R ⧸ Ideal.span {q}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rwa [ne_eq, Ideal.span_singleton_eq_top])
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (R ⧸ Ideal.span {q}))) := inferInstance
  exact ⟨pullback.lift σ σ (by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
        pullback.lift_fst, pullback.lift_snd, Category.comp_id, hσ]) x⟩

/-- Tangential ramification: over `ℂ[z]` the double cover `y² = z²` (`X` reduced, two lines
crossing at `z = 0`) is not simply ramified. Its fixed locus `Spec ℂ[z][y]/(y² - z², 2y)` is
`Spec ℂ[z]/(z²)`, not reduced: the ramification index is two. Only clause (iii) decides it.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem not_simple_sqCover_X_sq :
    ¬ HasSimpleGaloisRamification (sqCover ℂ[X] (X ^ 2))
      (fun _ : Unit => Multiplicative.ofAdd 1) := by
  intro h
  let B := SqAlg ℂ[X] (X ^ 2)
  let I := fixIdeal ℂ[X] (sqNeg ℂ[X] (X ^ 2))
  have hred : IsReduced (Spec (CommRingCat.of (B ⧸ I))) :=
    @isReduced_of_isOpenImmersion _ _
      (fixedLocusZ2SchemeIso ℂ[X] B (sqNeg ℂ[X] (X ^ 2)) (sqNeg_comp _ _)).hom _ (h.2.2 ())
  have hred' : _root_.IsReduced (B ⧸ I) := (affine_isReduced_iff _).1 hred
  let y : B := AdjoinRoot.root _
  let z : B := algebraMap ℂ[X] B X
  have h2y : 2 * y ∈ I := by
    have := sub_mem_fixIdeal (sqNeg ℂ[X] (X ^ 2)) y
    rwa [sqNeg_root, sub_neg_eq_add, ← two_mul] at this
  have hz : 2 * z ∈ I := by
    have hsq : (2 * z) ^ 2 = y * (2 * (2 * y)) := by
      have := root_sq ℂ[X] (X ^ 2)
      simp only [map_pow] at this
      change (2 * z) ^ 2 = y * (2 * (2 * y))
      linear_combination (-4 : B) * this
    have hn : IsNilpotent (Ideal.Quotient.mk I (2 * z)) :=
      ⟨2, by rw [← map_pow, hsq, Ideal.Quotient.eq_zero_iff_mem]
             exact I.mul_mem_left _ (I.mul_mem_left _ h2y)⟩
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hn.eq_zero)
  have hker : I ≤ RingHom.ker (sqEvZero ℂ[X] (X ^ 2)).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    have := congrArg (fun f => f b) (sqEvZero_comp_sqNeg ℂ[X] (X ^ 2))
    simp only [AlgHom.comp_apply] at this
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_sub, this, sub_self]
  have h0 := hker hz
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_ofNat,
    AlgHom.commutes, Ideal.Quotient.algebraMap_eq, ← map_ofNat (Ideal.Quotient.mk _) 2,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨g, hg⟩ := h0
  have h2 : (2 : ℂ[X]) = X * g := mul_left_cancel₀ (X_ne_zero (R := ℂ)) (by
    rw [mul_comm X 2, hg]; ring)
  have := congrArg (eval 0) h2
  simp only [eval_ofNat, eval_mul, eval_X, zero_mul, OfNat.ofNat_ne_zero] at this

end ZModTwoFixed

section SqCoverX

open Polynomial

/-- The coordinate ring `ℂ[z][y]/(y² - z)` of the double cover `y² = z`. -/
abbrev SqAlgX := SqAlg ℂ[X] X

/-- `y ↦ Y`, `z ↦ Y²`: `ℂ[z][y]/(y² - z) → ℂ[Y]`. -/
def toPoly : SqAlgX →+* ℂ[X] :=
  AdjoinRoot.lift (Polynomial.aeval (X ^ 2 : ℂ[X])).toRingHom X (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X, sub_self])

/-- `Y ↦ y`: `ℂ[Y] → ℂ[z][y]/(y² - z)`. -/
def ofPoly : ℂ[X] →+* SqAlgX := Polynomial.eval₂RingHom (algebraMap ℂ SqAlgX) (AdjoinRoot.root _)

/-- `ofPoly` is a left inverse of `toPoly`: `ℂ[z][y]/(y² - z) ≅ ℂ[y]`. -/
lemma ofPoly_toPoly : ofPoly.comp toPoly = RingHom.id SqAlgX := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro c
      simp only [toPoly, ofPoly, RingHom.comp_apply, AdjoinRoot.lift_of, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, coe_eval₂RingHom, eval₂_C, RingHomCompTriple.comp_apply]
      rfl
    · simp only [toPoly, ofPoly, RingHom.comp_apply, AdjoinRoot.lift_of, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, coe_eval₂RingHom, eval₂_X_pow, RingHomCompTriple.comp_apply]
      rw [root_sq ℂ[X] X, AdjoinRoot.algebraMap_eq]
  · simp only [toPoly, ofPoly, RingHom.comp_apply, AdjoinRoot.lift_root, coe_eval₂RingHom,
      eval₂_X, RingHom.id_apply]

/-- `ℂ[z][y]/(y² - z)` is reduced: `toPoly` embeds it in the domain `ℂ[Y]`. -/
lemma isReduced_B : _root_.IsReduced SqAlgX :=
  isReduced_of_injective toPoly (Function.LeftInverse.injective (g := ofPoly)
    fun b => congrArg (fun f => f b) ofPoly_toPoly)

/-- A ring receiving a surjection from a field is reduced. -/
lemma isReduced_of_surjective_field {K S : Type*} [Field K] [CommRing S] (f : K →+* S)
    (hf : Function.Surjective f) : _root_.IsReduced S := by
  refine ⟨fun a ⟨n, hn⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := hf a
  by_cases hc : c = 0
  · rw [hc, map_zero]
  · have hu : IsUnit (f c) := (IsUnit.mk0 c hc).map f
    have h1 : (1 : S) = 0 := by
      obtain ⟨u, hu⟩ := hu
      calc (1 : S) = ((u⁻¹ : Sˣ) : S) ^ n * (u : S) ^ n := by
            rw [← mul_pow, Units.inv_mul, one_pow]
        _ = 0 := by rw [hu, hn, mul_zero]
    exact (subsingleton_of_zero_eq_one h1.symm).elim _ _

/-- The ideal `(b - φ b)` of `ℂ[z][y]/(y² - z)` for `φ : y ↦ -y`, cutting out `X^s`. -/
abbrev fixIdealX := fixIdeal ℂ[X] (sqNeg ℂ[X] X)

/-- `y = (y - φ y) / 2` lies in the ideal `(b - φ b)`. -/
lemma root_mem_I : AdjoinRoot.root (X ^ 2 - Polynomial.C X : ℂ[X][X]) ∈ fixIdealX := by
  have h := sub_mem_fixIdeal (sqNeg ℂ[X] X) (AdjoinRoot.root _)
  rw [sqNeg_root, sub_neg_eq_add, ← two_mul] at h
  have h' := fixIdealX.mul_mem_left (algebraMap ℂ SqAlgX (1 / 2)) h
  convert h' using 1
  rw [← mul_assoc, ← map_ofNat (algebraMap ℂ SqAlgX) 2, ← map_mul]
  norm_num

/-- `ℂ → ℂ[z][y]/(y² - z, b - φ b)` is surjective: `y` and `z = y²` vanish there. -/
lemma quot_surj : Function.Surjective (algebraMap ℂ (SqAlgX ⧸ fixIdealX)) := by
  have hz : (Ideal.Quotient.mk fixIdealX) (algebraMap ℂ[X] SqAlgX X) = 0 := by
    rw [← root_sq ℂ[X] X, Ideal.Quotient.eq_zero_iff_mem]
    exact fixIdealX.pow_mem_of_mem root_mem_I 2 two_pos
  have hy : (Ideal.Quotient.mk fixIdealX) (AdjoinRoot.root _) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 root_mem_I
  let e : ℂ[X][X] →+* ℂ := (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
  have key : ((Ideal.Quotient.mk fixIdealX).comp (AdjoinRoot.mk _)) =
      (algebraMap ℂ (SqAlgX ⧸ fixIdealX)).comp e := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro c
        simp only [e, RingHom.comp_apply, coe_evalRingHom, eval_C]
        rfl
      · simp only [e, RingHom.comp_apply, coe_evalRingHom, eval_C, eval_X, map_zero]
        rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hz]
    · simp only [e, RingHom.comp_apply, coe_evalRingHom, eval_X, map_zero]
      rw [AdjoinRoot.mk_X, hy]
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  exact ⟨e p, (congrArg (fun f => f p) key).symm⟩

/-- At a ramified cover, `y² = z` over `ℂ[z]` has simple Galois
ramification (`X ≅ 𝔸¹` is reduced, `X^s = Spec ℂ` is reduced, and `ℤ/2` has one non-trivial
element). A more literal reading of the definition fails here.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem pgl2_test_z :
    HasSimpleGaloisRamification (sqCover ℂ[X] X) (fun _ : Unit => Multiplicative.ofAdd 1) := by
  have hw : ∀ w : Multiplicative (ZMod 2), w ≠ 1 → w = Multiplicative.ofAdd 1 := by decide
  refine ⟨(affine_isReduced_iff (CommRingCat.of SqAlgX)).2 isReduced_B,
    fun x w _ h1 => ⟨⟨(), hw w h1⟩, fun w' _ => ?_⟩, fun _ => ?_⟩
  · by_cases h : w' = 1
    · exact Or.inl h
    · exact Or.inr ((hw w' h).trans (hw w h1).symm)
  · have : _root_.IsReduced (SqAlgX ⧸ fixIdealX) := isReduced_of_surjective_field _ quot_surj
    have hred : IsReduced (Spec (CommRingCat.of (SqAlgX ⧸ fixIdealX))) :=
      (affine_isReduced_iff (CommRingCat.of (SqAlgX ⧸ fixIdealX))).2 this
    let e := fixedLocusZ2SchemeIso ℂ[X] SqAlgX (sqNeg ℂ[X] X) (sqNeg_comp _ _)
    have hoi : IsOpenImmersion e.inv := @IsOpenImmersion.of_isIso _ _ e.inv (Iso.isIso_inv e)
    exact @isReduced_of_isOpenImmersion _ _ e.inv hoi hred

/-- The cover `y² = z` has a point with the reflection in its inertia group. -/
theorem exists_ramified_sqCover_X :
    ∃ x : (sqCover ℂ[X] X).V.left,
      Multiplicative.ofAdd (1 : ZMod 2) ∈ inertia (sqCover ℂ[X] X) x := by
  obtain ⟨y⟩ := nonempty_fixedLocus_sqCover ℂ[X] X Polynomial.not_isUnit_X
  exact ⟨fixedLocusι _ _ y, y, rfl⟩

/-- Clause (ii) alone decides: `y² = z` with no roots listed is not simply ramified. `X` is
reduced and clause (iii) is vacuous, but the reflection in the inertia group at `z = 0` is not
in the (empty) family.
Catalogue: rt-def-simple-galois-ramification-cameral-cover. -/
theorem not_simple_sqCover_X_noRoots (s : Empty → Multiplicative (ZMod 2)) :
    ¬ HasSimpleGaloisRamification (sqCover ℂ[X] X) s := by
  obtain ⟨x, hx⟩ := exists_ramified_sqCover_X
  exact not_simple_of_nonreflection _ s x _ hx (by decide) fun i => i.elim

end SqCoverX

end CameralSanity
