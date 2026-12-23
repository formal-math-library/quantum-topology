import Canon.AlgebraicGeometry.Perverse.SingularSupport.Characteristic
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Microlocal.Sanity
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.AffineSpace
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe w v u

open CategoryTheory Limits AlgebraicGeometry ZeroObject Pretriangulated
open scoped Manifold Topology ContDiff

namespace CharacteristicSanity

open ComplementaryLemmas

section Conic

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The trivial real line bundle over a point. -/
abbrev Line : Type := Bundle.TotalSpace ℝ fun _ : Unit => ℝ

/-- `X₀ ∈ ℚ[X₀]`, homogeneous of degree `1`. -/
noncomputable def X0 : MvPolynomial.homogeneousSubmodule (Fin 1) ℚ 1 :=
  ⟨MvPolynomial.X 0,
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℚ 0)⟩

/-- The origin `(X₀) = ker(ev₀)` of `Spec ℚ[X₀]`. -/
noncomputable def origin : PrimeSpectrum (MvPolynomial (Fin 1) ℚ) :=
  ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 1 → ℚ)), RingHom.ker_isPrime _⟩

/-- The generic point `(0)` of `Spec ℚ[X₀]`. -/
noncomputable def genericPt : PrimeSpectrum (MvPolynomial (Fin 1) ℚ) := ⟨⊥, Ideal.isPrime_bot⟩

/-- The open positive ray `{ξ > 0}` of the line over a point is conic (it is stable under `ℝ_{>0}`,
not under `ℝ_{≥0}` or `ℝˣ`). Catalogue: rt-def-conic-subset. -/
theorem isConic_posRay : Bundle.IsConic {p : Line | 0 < p.snd} := fun p hp t ht => by
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at hp ⊢
  exact mul_pos ht hp

/-- The single covector `{ξ = 1}` is not conic: dilation by `2` leaves it.
Catalogue: rt-def-conic-subset. -/
theorem not_isConic_one : ¬ Bundle.IsConic {p : Line | p.snd = 1} := fun h => by
  have := h ⟨(), 1⟩ (by simp only [Set.mem_ofPred_eq]) 2 two_pos
  norm_num [Set.mem_ofPred_eq] at this

/-- `Y_{X₀} = V((X₀))` in `Spec ℚ[X₀]`. Catalogue:
rt-not-conical-closed-subset-cut-out-homogeneous-element. -/
theorem conicalZeroLocus_X0 :
    PrimeSpectrum.conicalZeroLocus (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) X0 =
      PrimeSpectrum.zeroLocus
        (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)} : Set (MvPolynomial (Fin 1) ℚ)) :=
  (PrimeSpectrum.zeroLocus_span _).symm

/-- The origin `(X₀)` lies on `Y_{X₀}`. Catalogue:
rt-not-conical-closed-subset-cut-out-homogeneous-element. -/
theorem origin_mem_conicalZeroLocus :
    origin ∈ PrimeSpectrum.conicalZeroLocus (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) X0 := by
  simp only [PrimeSpectrum.conicalZeroLocus, X0, Fin.isValue, origin, MvPolynomial.eval_zero,
    PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
    MvPolynomial.constantCoeff_X]

/-- The generic point `(0)` is not on `Y_{X₀}`. Catalogue:
rt-not-conical-closed-subset-cut-out-homogeneous-element. -/
theorem genericPt_not_mem_conicalZeroLocus :
    genericPt ∉
      PrimeSpectrum.conicalZeroLocus (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) X0 := by
  simp only [PrimeSpectrum.conicalZeroLocus, X0, Fin.isValue, genericPt,
    PrimeSpectrum.mem_zeroLocus, Submodule.bot_coe, Set.subset_singleton_iff,
    Set.mem_singleton_iff, forall_eq, MvPolynomial.X_ne_zero, not_false_eq_true]

end Conic

section General

variable {k : Type u} [Field k]

/-- `ᵖHⁿ(F) = (τ^{≥n} τ^{≤n} F)[n]` lies in the heart. -/
theorem heart_perverseCohomology (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))}
    (F : P.Shv Y) (n : ℤ) : (P.tStructure Y).heart
      ((((P.tStructure Y).truncGE n).obj (((P.tStructure Y).truncLE n).obj F))⟦n⟧) :=
  ((P.tStructure Y).mem_heart_iff _).2
    ⟨(P.tStructure Y).isLE_shift _ n n 0 (add_zero n),
      (P.tStructure Y).isGE_shift _ n n 0 (add_zero n)⟩

/-- Dévissage: for `F ∈ D^{≥a}`, `SingSupp(τ^{≤a+k} F)` lies in the union of the singular
supports of `τ^{≥n} τ^{≤n} F`. -/
theorem singSupp_truncLE_subset_iUnion (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))}
    (F : P.Shv Y) (a : ℤ) [(P.tStructure Y).IsGE F a] (k : ℕ) :
    P.singSupp (((P.tStructure Y).truncLE (a + k)).obj F) ⊆
      ⋃ n : ℤ, P.singSupp
        (((P.tStructure Y).truncGE n).obj (((P.tStructure Y).truncLE n).obj F)) := by
  set t := P.tStructure Y
  induction k with
  | zero =>
    intro x hx
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    rw [Nat.cast_zero, add_zero] at hx
    rwa [P.singSupp_eq_of_iso (asIso ((t.truncGEπ a).app ((t.truncLE a).obj F))).symm]
  | succ k ih =>
    intro x hx
    have hm : a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 := by push_cast; ring
    rw [hm] at hx
    have hT := t.triangleLEGE_distinguished (a + k) ((a + k) + 1) rfl
      ((t.truncLE ((a + k) + 1)).obj F)
    rcases P.singSupp_subset_union_of_distinguished _ hT hx with h | h
    · have : IsIso ((t.truncLE (a + k)).map ((t.truncLEι ((a + k) + 1)).app F)) :=
        t.isIso_truncLE_map_truncLEι_app _ _ (by omega) F
      have e := P.singSupp_eq_of_iso (asIso
        ((t.truncLE (a + k)).map ((t.truncLEι ((a + k) + 1)).app F)))
      refine ih ?_
      change x ∈ P.singSupp ((t.truncLE (a + k)).obj ((t.truncLE ((a + k) + 1)).obj F)) at h
      rw [e] at h
      exact h
    · exact Set.mem_iUnion.2 ⟨(a + k) + 1, h⟩

/-- A constructible (compact) perverse `F` is its own `ᵖH⁰`, so `SingSupp(F)` lies in the general
singular support.
Catalogue: rt-def-singular-support-2. -/
theorem singSupp_subset_singSuppGeneral (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))}
    {F : P.Shv Y} (hc : IsHomCoproductCompact F) (hF : (P.tStructure Y).heart F) :
    P.singSupp F ⊆ P.singSuppGeneral F := by
  obtain ⟨h₁, h₂⟩ := ((P.tStructure Y).mem_heart_iff F).1 hF
  have := h₁
  have := h₂
  let e : F ≅ (((P.tStructure Y).truncGE 0).obj (((P.tStructure Y).truncLE 0).obj F))⟦(0 : ℤ)⟧ :=
    (asIso (((P.tStructure Y).truncLEι 0).app F)).symm ≪≫
      asIso (((P.tStructure Y).truncGEπ 0).app (((P.tStructure Y).truncLE 0).obj F)) ≪≫
        (shiftFunctorZero _ ℤ).symm.app _
  intro x hx
  simp only [MicrolocalSheafTheory.singSuppGeneral, Set.mem_iUnion]
  exact ⟨0, F, e.hom, ⟨hc, hF, fun _ _ a b hab => (cancel_mono e.hom).1 hab⟩, hx⟩

/-- For compact (constructible) `F`, `singSuppGeneral F = singSupp F`, under the named
hypotheses on the theory that the characterisation lists: (i) `ᵖHⁿ` of a compact object is
compact (`hH`), (ii) the t-structure is bounded on compact objects (`hb`), (iii) `SingSupp` is
monotone along monomorphisms of the heart (`hmono`). Catalogue: rt-def-singular-support-2. -/
theorem singSuppGeneral_eq_singSupp (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))}
    (hH : ∀ (G : P.Shv Y), IsHomCoproductCompact G → ∀ n : ℤ, IsHomCoproductCompact
      ((((P.tStructure Y).truncGE n).obj (((P.tStructure Y).truncLE n).obj G))⟦n⟧))
    (hb : ∀ (G : P.Shv Y), IsHomCoproductCompact G →
      ∃ a b : ℤ, (P.tStructure Y).IsGE G a ∧ (P.tStructure Y).IsLE G b)
    (hmono : ∀ ⦃G H : P.Shv Y⦄, (P.tStructure Y).heart G → (P.tStructure Y).heart H →
      ∀ i : G ⟶ H, (∀ ⦃T : P.Shv Y⦄, (P.tStructure Y).heart T →
        ∀ a b : T ⟶ G, a ≫ i = b ≫ i → a = b) → P.singSupp G ⊆ P.singSupp H)
    {F : P.Shv Y} (hc : IsHomCoproductCompact F) : P.singSuppGeneral F = P.singSupp F := by
  set t := P.tStructure Y
  refine subset_antisymm ?_ ?_
  · simp only [MicrolocalSheafTheory.singSuppGeneral, Set.iUnion_subset_iff]
    rintro n G i ⟨-, hG, hi⟩
    refine (hmono hG (heart_perverseCohomology P F n) i hi).trans ?_
    rw [P.singSupp_shift]
    exact (P.singSupp_truncGE_subset _ n).trans (P.singSupp_truncLE_subset F n)
  · obtain ⟨a, b, ha, hb'⟩ := hb F hc
    have : t.IsLE F (a + ((b - a).toNat : ℕ)) := t.isLE_of_le F b _ (by omega)
    intro x hx
    have e := P.singSupp_eq_of_iso (asIso ((t.truncLEι (a + ((b - a).toNat : ℕ))).app F))
    have hx' : x ∈ P.singSupp ((t.truncLE (a + ((b - a).toNat : ℕ))).obj F) := by
      rw [e]; exact hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (singSupp_truncLE_subset_iUnion P F a _ hx')
    simp only [MicrolocalSheafTheory.singSuppGeneral, Set.mem_iUnion]
    exact ⟨n, _, 𝟙 _, ⟨hH F hc n, heart_perverseCohomology P F n,
      fun _ _ a b h => by simpa only [Category.comp_id] using h⟩, by rwa [P.singSupp_shift]⟩

/-- The general singular support of a zero object is empty (its `ᵖHⁿ` vanish, so its only subobjects
in the heart are zero). Catalogue: rt-def-singular-support-2. -/
theorem singSuppGeneral_eq_empty_of_isZero (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))} {F : P.Shv Y} (hF : IsZero F) : P.singSuppGeneral F = ∅ := by
  ext x
  simp only [MicrolocalSheafTheory.singSuppGeneral, Set.mem_iUnion, Set.mem_empty_iff_false,
    iff_false, not_exists]
  rintro n G i ⟨-, hG, hm⟩ hx
  have hZ : IsZero ((((P.tStructure Y).truncGE n).obj
      (((P.tStructure Y).truncLE n).obj F))⟦n⟧) :=
    (shiftFunctor _ n).map_isZero (Functor.map_isZero _ (Functor.map_isZero _ hF))
  rw [P.singSupp_eq_empty ((IsZero.iff_id_eq_zero G).2 (hm hG (𝟙 G) 0 (hZ.eq_of_tgt _ _)))] at hx
  exact hx

end General

section Line

variable (k : Type u) [Field k]

attribute [local instance] stalkAlgebra sectionAlgebra

/-- The affine line over `k`. -/
noncomputable abbrev line : Over (Spec (.of k)) :=
  .mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))

instance : IsAffine (line k).left :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin 1) k))))

/-- The polynomials are the functions on the affine line. -/
noncomputable abbrev lineEquiv : MvPolynomial (Fin 1) k ≃ₐ[k] Γ((line k).left, ⊤) :=
  CotangentVector.AffineSpace.sectionsEquiv _

/-- The point of the affine line with coordinate `a`. -/
noncomputable abbrev linePoint (a : k) : RationalPoint (line k) :=
  CotangentVector.AffineSpace.point (lineEquiv k) fun _ => a

/-- The coordinate `x` of the affine line. -/
noncomputable abbrev coordinate : Γ((line k).left, ⊤) := lineEquiv k (.X 0)

variable {k}

/-- Every rational point of the line has a coordinate. -/
theorem exists_linePoint (y : RationalPoint (line k)) : ∃ a, y = linePoint k a := by
  obtain ⟨a, rfl⟩ := (CotangentVector.AffineSpace.point (lineEquiv k)).surjective y
  exact ⟨a 0, congrArg _ (funext fun i => congrArg a (Subsingleton.elim i 0))⟩

/-- `x` has the value `a` at the point with coordinate `a`. -/
theorem value_coordinate (a : k) : (linePoint k a).value (coordinate k) = a :=
  (CotangentVector.AffineSpace.valueHom_point (lineEquiv k) (fun _ => a) (.X 0)).trans
    (MvPolynomial.eval_X _)

/-- `c dx` vanishes at no point of the line, unless `c = 0`. -/
theorem smul_differentialAt_coordinate_eq_zero_iff (y : RationalPoint (line k)) (c : k) :
    c • differentialAt (coordinate k) y trivial = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  refine congrFun (CotangentVector.AffineSpace.eq_zero_of_sum_eq_zero (lineEquiv k) y
    (c := fun _ => c) ?_) 0
  rw [Fin.sum_univ_one]
  exact h

/-- `d(x²) = 2a dx` at the point with coordinate `a`. -/
theorem differentialAt_sq (a : k) :
    differentialAt (coordinate k * coordinate k) (linePoint k a) trivial =
      (2 * a) • differentialAt (coordinate k) (linePoint k a) trivial := by
  have h := CotangentVector.differentialAt_eq_sum (V := ⊤) (y := linePoint k a) (hy := trivial)
    (ι := Fin 1) (b := coordinate k * coordinate k) (a := fun _ => coordinate k)
    (e := fun _ => 2 * coordinate k) (by
      rw [Fin.sum_univ_one, Derivation.leibniz, ← add_smul, two_mul])
  rw [Fin.sum_univ_one] at h
  refine h.trans (congrArg (· • _) ?_)
  rw [RationalPoint.germValue_germ]
  change (linePoint k a).valueHom (2 * coordinate k) = 2 * a
  rw [map_mul, map_ofNat]
  exact congrArg _ (value_coordinate a)

/-- Every function is non-characteristic for `N = ∅`. Catalogue:
rt-def-non-characteristic-function. -/
theorem isNonCharacteristic_empty {Y : Over (Spec (.of k))} (g : Γ(Y.left, ⊤)) :
    MicrolocalSheafTheory.IsNonCharacteristic ∅ g := fun _ h => h

/-- On the affine line the coordinate `x` is non-characteristic for the zero section: `dx` has no
zero. Catalogue: rt-def-non-characteristic-function. -/
theorem isNonCharacteristic_coordinate :
    MicrolocalSheafTheory.IsNonCharacteristic (CotangentVector.zeroSection (line k))
      (coordinate k) := fun y hy =>
  one_ne_zero ((smul_differentialAt_coordinate_eq_zero_iff y (1 : k)).1 ((one_smul k _).trans hy))

/-- On the affine line `x²` is characteristic for the zero section at the point `a` only if `a = 0`:
`d(x²) = 2x dx`. Catalogue: rt-def-non-characteristic-function. -/
theorem isCharacteristicAt_sq_iff (h : (2 : k) ≠ 0) (a : k) :
    MicrolocalSheafTheory.IsCharacteristicAt (CotangentVector.zeroSection (line k))
      (coordinate k * coordinate k) (linePoint k a) ↔ a = 0 := by
  refine (Eq.congr_left (differentialAt_sq a)).trans
    ((smul_differentialAt_coordinate_eq_zero_iff _ _).trans ?_)
  rw [mul_eq_zero, or_iff_right h]

/-- On the affine line `x²` is not non-characteristic for the zero section: one characteristic point
suffices. Catalogue: rt-def-non-characteristic-function. -/
theorem not_isNonCharacteristic_sq (h : (2 : k) ≠ 0) :
    ¬ MicrolocalSheafTheory.IsNonCharacteristic (CotangentVector.zeroSection (line k))
      (coordinate k * coordinate k) :=
  fun H => H _ ((isCharacteristicAt_sq_iff h 0).2 rfl)

/-- An isolated point for `(N, g)` is `N`-characteristic for `g`. Catalogue:
rt-def-isolated-characteristic-point. -/
theorem isCharacteristicAt_of_isIsolatedPoint {Y : Over (Spec (.of k))}
    {N : Set (CotangentVector Y)} {g : Γ(Y.left, ⊤)} {y : RationalPoint Y}
    (h : MicrolocalSheafTheory.IsIsolatedPoint N g y) :
    MicrolocalSheafTheory.IsCharacteristicAt N g y :=
  h.2.1

/-- The origin is isolated for the zero section of the affine line and `x²`. Catalogue:
rt-def-isolated-characteristic-point. -/
theorem isIsolatedPoint_sq (h : (2 : k) ≠ 0) :
    MicrolocalSheafTheory.IsIsolatedPoint (CotangentVector.zeroSection (line k))
      (coordinate k * coordinate k) (linePoint k 0) := by
  refine ⟨?_, (isCharacteristicAt_sq_iff h 0).2 rfl, ⊤, trivial, fun y _ hy hN => ?_⟩
  · change (linePoint k 0).valueHom (coordinate k * coordinate k) = 0
    rw [map_mul]
    exact mul_eq_zero_of_left (value_coordinate 0) _
  · obtain ⟨a, rfl⟩ := exists_linePoint y
    exact hy (congrArg (linePoint k) ((isCharacteristicAt_sq_iff h a).1 hN))

/-- A rational point lies in the open set `{g ≠ 0}` exactly if `g` does not vanish there. -/
theorem image_mem_basicOpen_iff {Y : Over (Spec (.of k))} (y : RationalPoint Y)
    (g : Γ(Y.left, ⊤)) : y.image ∈ Y.left.basicOpen g ↔ y.value g ≠ 0 := by
  rw [← y.germValue_germ, y.germValue_ne_zero_iff]
  exact Y.left.mem_basicOpen g _ trivial

/-- For the function zero no point of the affine line over an infinite field is isolated: every
neighbourhood contains another point, characteristic too. Catalogue:
rt-def-isolated-characteristic-point. -/
theorem not_isIsolatedPoint_zero [Infinite k] (a : k) :
    ¬ MicrolocalSheafTheory.IsIsolatedPoint (CotangentVector.zeroSection (line k)) 0
      (linePoint k a) := by
  rintro ⟨-, -, U, hU, hU'⟩
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg, hgU⟩ :=
    (isBasis_basicOpen (line k).left).exists_subset_of_mem_open hU U.isOpen
  obtain ⟨f, rfl⟩ := (lineEquiv k).surjective g
  have hf : f * (.X 0 - .C a) ≠ 0 := by
    refine mul_ne_zero ?_ fun h => ?_
    · rintro rfl
      exact (image_mem_basicOpen_iff _ _).1 hg
        ((congrArg _ (map_zero (lineEquiv k))).trans (map_zero (linePoint k a).valueHom))
    · have := congrArg (MvPolynomial.eval fun _ => a + 1) h
      simp at this
  obtain ⟨b, hb⟩ : ∃ b : k, MvPolynomial.eval (fun _ => b) (f * (.X 0 - .C a)) ≠ 0 := by
    by_contra! h
    refine hf (MvPolynomial.funext fun b => ?_)
    rw [map_zero, ← h (b 0)]
    exact congrArg (MvPolynomial.eval · _) (funext fun i => congrArg b (Subsingleton.elim i 0))
  rw [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hb
  refine hU' (linePoint k b) (hgU ((image_mem_basicOpen_iff _ _).2 ?_)) (fun h => ?_)
    (differentialAt_zero (U := ⊤) _ trivial)
  · exact (CotangentVector.AffineSpace.valueHom_point (lineEquiv k) _ f).trans_ne
      (left_ne_zero_of_mul hb)
  · have := congrFun ((CotangentVector.AffineSpace.point (lineEquiv k)).injective h) 0
    exact right_ne_zero_of_mul hb (sub_eq_zero.2 this)

end Line

section Lie

/-- The chain rule for translations of a commutative Lie group: `d(a + ·)_y (d(b + ·)_x v) = v`
when `a + b = 0` and `y = b + x`. -/
theorem mfderiv_add_left_mfderiv_add_left {𝕜 E M H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] (I : ModelWithCorners 𝕜 E M)
    [AddCommGroup H] [TopologicalSpace H] [ChartedSpace M H] [LieAddGroup I ∞ H]
    {a b : H} (hab : a + b = 0) {x y : H} (hy : b + x = y) (v : TangentSpace I x) :
    mfderiv I I (a + ·) y (mfderiv I I (b + ·) x v) = v := by
  subst hy
  have hd : ∀ c : H, MDifferentiable I I (c + ·) := fun c =>
    (contMDiff_add_left (I := I) (n := ∞) (a := c)).mdifferentiable
      (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  have hc := DFunLike.congr_fun (mfderiv_comp x (hd a (b + x)) (hd b x)) v
  rw [ContinuousLinearMap.comp_apply] at hc
  refine hc.symm.trans ?_
  rw [show ((a + ·) ∘ (b + ·) : H → H) = id from funext fun z => by
      simp only [Function.comp_apply, ← add_assoc, hab, zero_add, id_eq],
    mfderiv_id]
  rfl

/-- For `H = ℝ`, translations have derivative `1`: `(x, ξ) ↦ (x, ξ)`. Catalogue:
rt-con-trivialization-cotangent-bundle-commutative-group. -/
theorem cotangentTrivialization_real (x : ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :
    LieAddGroup.cotangentTrivialization 𝓘(ℝ, ℝ) (H := ℝ) ⟨x, ξ⟩ = (x, ξ) := by
  have hd : fderiv ℝ (fun y : ℝ => x + y) 0 = ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id (0 : ℝ)).const_add x).fderiv
  simp only [LieAddGroup.cotangentTrivialization, mfderiv_eq_fderiv, hd]
  exact Prod.ext rfl (ContinuousLinearMap.comp_id ξ)

/-- For `H = ℝ`, the trivialization is a bijection `T*ℝ → ℝ × ℝ*`. Catalogue:
rt-con-trivialization-cotangent-bundle-commutative-group. -/
theorem bijective_cotangentTrivialization_real :
    Function.Bijective (LieAddGroup.cotangentTrivialization 𝓘(ℝ, ℝ) (H := ℝ)) := by
  refine ⟨?_, fun z => ⟨⟨z.1, z.2⟩, cotangentTrivialization_real z.1 z.2⟩⟩
  rintro ⟨x, ξ⟩ ⟨x', ξ'⟩ h
  rw [cotangentTrivialization_real, cotangentTrivialization_real] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

/-- For every commutative Lie group `H`, `T*H → H × 𝔥*` is a bijection, with inverse
`(x, η) ↦ η ∘ d(-x + ·)_x`. Catalogue: rt-con-trivialization-cotangent-bundle-commutative-group. -/
theorem bijective_cotangentTrivialization {𝕜 E M H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] (I : ModelWithCorners 𝕜 E M)
    [AddCommGroup H] [TopologicalSpace H] [ChartedSpace M H] [LieAddGroup I ∞ H] :
    Function.Bijective (LieAddGroup.cotangentTrivialization I (H := H)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun q => ⟨q.1, q.2.comp (mfderiv I I (-q.1 + ·) q.1)⟩, ?_, ?_⟩
  · rintro ⟨x, ξ⟩
    change (⟨x, (ξ.comp (mfderiv I I (x + ·) 0)).comp (mfderiv I I (-x + ·) x)⟩ :
      Bundle.TotalSpace (E →L[𝕜] 𝕜) fun x : H => TangentSpace I x →L[𝕜] 𝕜) = ⟨x, ξ⟩
    congr 1
    ext v
    exact congrArg ξ (mfderiv_add_left_mfderiv_add_left I (add_neg_cancel x)
      (neg_add_cancel x) v)
  · rintro ⟨x, η⟩
    refine Prod.ext rfl ?_
    ext v
    exact congrArg η (mfderiv_add_left_mfderiv_add_left I (neg_add_cancel x) (add_zero x) v)

/-- For `H = ℝ`, `Sym(𝔥) → Γ(T*ℝ, 𝒪)` followed by the coercion `C^∞(T*ℝ) → (T*ℝ → ℝ)` is
`SymmetricAlgebra.lift` of `v ↦ ((x, ξ) ↦ ξ v)`: a linear generator `v` goes to the function
`(x, ξ) ↦ ξ(v)`. A sign flip of the trivialization (or of the generator) changes it. Catalogue:
rt-con-trivialization-cotangent-bundle-commutative-group. -/
theorem cotangentSymAlgHom_real :
    ContMDiffMap.coeFnAlgHom.comp (LieAddGroup.cotangentSymAlgHom 𝓘(ℝ, ℝ) (H := ℝ)) =
      SymmetricAlgebra.lift
        { toFun := fun v (p : Bundle.TotalSpace (ℝ →L[ℝ] ℝ)
              fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Bundle.Trivial ℝ ℝ x) => p.snd v
          map_add' := fun v w => funext fun p => map_add p.snd v w
          map_smul' := fun c v => funext fun p => map_smul p.snd c v } := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => funext fun p => ?_)
  obtain ⟨x, ξ⟩ := p
  simp only [LieAddGroup.cotangentSymAlgHom, LinearMap.coe_comp, LinearMap.coe_coe,
    AlgHom.coe_comp, Function.comp_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_mk,
    ContMDiffMap.coeFnAlgHom_apply]
  erw [SymmetricAlgebra.lift_ι_apply]
  change (LieAddGroup.cotangentTrivialization 𝓘(ℝ, ℝ) (H := ℝ) ⟨x, ξ⟩).2 v = ξ v
  rw [cotangentTrivialization_real]
  rfl

/-- For `H = ℝ`, the generator `1 ∈ 𝔥` goes to the `C^∞` function `(x, ξ) ↦ ξ(1)`; at `ξ = id`
its value is `1` (not `0`, not `-1`). Catalogue:
rt-con-trivialization-cotangent-bundle-commutative-group. -/
theorem cotangentSymAlgHom_real_ι_one (x : ℝ) :
    LieAddGroup.cotangentSymAlgHom 𝓘(ℝ, ℝ) (H := ℝ) (SymmetricAlgebra.ι ℝ _ (1 : ℝ))
      ⟨x, ContinuousLinearMap.id ℝ ℝ⟩ = 1 := by
  have h := congrArg (fun f => f (SymmetricAlgebra.ι ℝ _ (1 : ℝ)) ⟨x, ContinuousLinearMap.id ℝ ℝ⟩)
    cotangentSymAlgHom_real
  refine h.trans ?_
  erw [SymmetricAlgebra.lift_ι_apply]
  rfl

end Lie

section Germs

/-- The closed point `(2)` of `Spec ℤ`. -/
def closedTwo : Spec (.of ℤ) := (⟨Ideal.span {2},
  (Ideal.span_singleton_prime two_ne_zero).2
    (Int.prime_iff_natAbs_prime.2 (by norm_num; exact Nat.prime_two))⟩ : PrimeSpectrum ℤ)

/-- The generic point `(0)` of `Spec ℤ`. -/
def etaInt : Spec (.of ℤ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)

/-- The constant formalism on a category `C`: `D(X) = C`, `f^* = f_* = 𝟭`. -/
abbrev constant (C : Type w) [Category.{v} C] : Scheme.PullPushFormalism.{w, v, u} where
  D _ := C
  pull _ := 𝟭 C
  push _ := 𝟭 C
  adj _ := Adjunction.id
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor _).symm

/-- The closed point `(3)` of `Spec ℤ`. -/
def closedThree : Spec (.of ℤ) := (⟨Ideal.span {3},
  (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible).isPrime⟩ :
    PrimeSpectrum ℤ)

/-- The pull–push formalism of subsets: `D(X) = Set X` (a preorder category), `f^*` the
preimage, `f_*` its right adjoint `S ↦ {y | f⁻¹{y} ⊆ S}`. Restriction to a smaller open forgets
the points outside it, so it is not an equivalence. -/
abbrev setFormalism : Scheme.PullPushFormalism.{0, 0, 0} where
  D X := Set X
  pull f := (Set.preimage_kernImage (f := f)).monotone_l.functor
  push f := (Set.preimage_kernImage (f := f)).monotone_u.functor
  adj f := (Set.preimage_kernImage (f := f)).adjunction
  pullId _ := NatIso.ofComponents (fun _ => eqToIso (by
      ext; simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.coe_id,
        Set.preimage_id_eq, Monotone.functor_obj, id_eq, Functor.id_obj]))
    fun _ => Subsingleton.elim _ _
  pullComp _ _ := NatIso.ofComponents (fun _ => eqToIso (by
      ext; simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp,
        Monotone.functor_obj, Set.mem_preimage, Function.comp_apply, Functor.comp_obj]))
    fun _ => Subsingleton.elim _ _

/-- The germ at `y ∈ Y` of `S ⊆ U`, the germ at `y` of the predicate `x ∈ S`. -/
def setGerm {Y : Scheme.{0}} (y : Y) (U : Y.Opens) (S : Set U) : Filter.Germ (𝓝 y) Prop :=
  ((· ∈ Subtype.val '' S) : Y → Prop)

/-- The generic point of `Spec ℤ` specialises to `(2)`: it lies in every open containing `(2)`. -/
theorem etaInt_mem_of_closedTwo_mem {U : Set (Spec (.of ℤ))} (hU : IsOpen U)
    (h : closedTwo ∈ U) : etaInt ∈ U :=
  ((PrimeSpectrum.le_iff_specializes (etaInt : PrimeSpectrum ℤ) closedTwo).1 bot_le).mem_open
    hU h

/-- `(2) ≠ (3)` in `Spec ℤ`. -/
theorem closedTwo_ne_closedThree : closedTwo ≠ closedThree := by
  intro he
  have h2 : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := by
    have := congrArg PrimeSpectrum.asIdeal he
    simp only [closedTwo, closedThree] at this
    rw [← this]; exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at h2
  omega

/-- `(3)` is a closed point of `Spec ℤ`. -/
theorem isClosed_closedThree : IsClosed ({closedThree} : Set (Spec (.of ℤ))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (closedThree : PrimeSpectrum ℤ)).2
    (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible)

/-- For `V ≤ U`, a restriction `S|_V` has the germ of `S` at any `y ∈ V`. -/
theorem setGerm_res {Y : Scheme.{0}} {y : Y} {U V : Y.Opens} (hV : y ∈ V) (h : V ≤ U)
    (S : Set U) : setGerm y U S = setGerm y V (Y.homOfLE h ⁻¹' S) := by
  refine Filter.Germ.coe_eq.2 (Filter.eventually_of_mem (V.isOpen.mem_nhds hV) fun x hx => ?_)
  refine propext ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z.1, hx⟩, ?_, rfl⟩
    have hz' : Y.homOfLE h ⟨z.1, hx⟩ = z := Subtype.ext (Scheme.homOfLE_apply h _)
    change Y.homOfLE h ⟨z.1, hx⟩ ∈ S
    rw [hz']
    exact hz
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Y.homOfLE h z, hz, by simp only [Scheme.homOfLE_apply]⟩

/-- Every `S ⊆ Y` has, on `U = ⊤`, its own germ. -/
theorem setGerm_top {Y : Scheme.{0}} (y : Y) (P : Set Y) :
    setGerm y ⊤ (Subtype.val ⁻¹' P) = ((· ∈ P) : Y → Prop) := by
  simp only [setGerm]
  congr 1
  ext x
  exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩

/-- The germ category at `y` of the formalism of subsets: `C` the germs at `y` of subsets of `Y`
(`Filter.Germ (𝓝 y) Prop`, a preorder), `loc_U(S)` the germ of `S ⊆ U`. Restriction to a
smaller neighbourhood is not an equivalence, and `loc_U` identifies subsets agreeing near `y`. -/
noncomputable def germOfSets (Y : Scheme.{0}) (y : Y) : setFormalism.GermCategory Y y where
  C := Filter.Germ (𝓝 y) Prop
  loc U _ := Monotone.functor (f := setGerm y U) fun _ _ h =>
    Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun _ hx => Set.image_mono h hx)
  locRes {_ _} hV h := NatIso.ofComponents (fun S => eqToIso (setGerm_res hV h S))
    fun _ => Subsingleton.elim _ _
  exists_iso c := by
    induction c using Filter.Germ.inductionOn with
    | h p => exact ⟨⊤, trivial, Subtype.val ⁻¹' {x | p x}, ⟨eqToIso (setGerm_top y _)⟩⟩
  exists_map {U} hU {S T} φ := by
    obtain ⟨W, hWs, hW, hyW⟩ := mem_nhds_iff.1 (Filter.Germ.coe_le.1 (leOfHom φ))
    refine ⟨U ⊓ ⟨W, hW⟩, ⟨hU, hyW⟩, inf_le_left, homOfLE fun z hz => ?_,
      Subsingleton.elim _ _⟩
    obtain ⟨t, ht, htz⟩ := hWs z.2.2 ⟨_, hz, Scheme.homOfLE_apply _ _⟩
    have : t = Y.homOfLE inf_le_left z :=
      Subtype.ext (htz.trans (Scheme.homOfLE_apply _ _).symm)
    change Y.homOfLE inf_le_left z ∈ T
    rw [← this]
    exact ht
  map_eq_map_iff {U} hU {_ _} _ _ :=
    ⟨fun _ => ⟨U, hU, le_rfl, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- Morphisms agreeing on a smaller neighbourhood become equal in the germ category.
Catalogue: rt-con-target-category-c-construction. -/
theorem germ_map_eq_of_pull_map_eq {F : Scheme.PullPushFormalism.{w, v, u}} {Y : Scheme.{u}}
    {y : Y} (G : F.GermCategory Y y) {U V : Y.Opens} (hV : y ∈ V) (h : V ≤ U) {K L : F.D U}
    (a b : K ⟶ L) (hab : (F.pull (Y.homOfLE h)).map a = (F.pull (Y.homOfLE h)).map b) :
    (G.loc U (h hV)).map a = (G.loc U (h hV)).map b :=
  (G.map_eq_map_iff _ a b).2 ⟨V, hV, h, hab⟩

/-- In the model at `(2) ∈ Spec ℤ`, the subset `{(0)}` (the generic point) does not become
zero in `C`: every neighbourhood of `(2)` contains `(0)`, although `(2) ∉ {(0)}` (a germ category
read pointwise at `y` would kill it). Catalogue: rt-con-target-category-c-construction. -/
theorem germOfSets_etaInt_not_zero :
    IsEmpty (((germOfSets _ closedTwo).loc ⊤ trivial).obj (Subtype.val ⁻¹' {etaInt}) ⟶
      ((germOfSets _ closedTwo).loc ⊤ trivial).obj ∅) := by
  refine ⟨fun φ => ?_⟩
  have hle : setGerm closedTwo ⊤ (Subtype.val ⁻¹' {etaInt}) ≤ setGerm closedTwo ⊤ ∅ :=
    φ.down.down
  obtain ⟨W, hWs, hW, hyW⟩ := mem_nhds_iff.1 (Filter.Germ.coe_le.1 hle)
  obtain ⟨_, h, -⟩ := hWs (etaInt_mem_of_closedTwo_mem hW hyW) ⟨⟨etaInt, trivial⟩, rfl, rfl⟩
  exact h

/-- In the model at `(2) ∈ Spec ℤ`, the subset `{(3)}`, which vanishes on the smaller
neighbourhood `Spec ℤ ∖ {(3)}` of `(2)`, becomes isomorphic to `∅` in `C`, while in
`D(Spec ℤ)` it is not: `loc_U` is not conservative, and restriction is not an equivalence.
Catalogue: rt-con-target-category-c-construction. -/
theorem germOfSets_closedThree :
    Nonempty (((germOfSets _ closedTwo).loc ⊤ trivial).obj (Subtype.val ⁻¹' {closedThree}) ≅
      ((germOfSets _ closedTwo).loc ⊤ trivial).obj ∅) ∧
    IsEmpty ((Subtype.val ⁻¹' {closedThree} : setFormalism.D (⊤ : (Spec (.of ℤ)).Opens)) ⟶ ∅) := by
  refine ⟨⟨eqToIso (Filter.Germ.coe_eq.2 (Filter.eventually_of_mem
    (isClosed_closedThree.isOpen_compl.mem_nhds closedTwo_ne_closedThree) fun x hx => ?_))⟩,
    ⟨fun φ => (leOfHom φ (show (⟨closedThree, trivial⟩ : (⊤ : (Spec (.of ℤ)).Opens)) ∈
      Subtype.val ⁻¹' {closedThree} from rfl))⟩⟩
  refine propext ⟨?_, fun ⟨_, h, _⟩ => h.elim⟩
  rintro ⟨z, hz, rfl⟩
  exact (hx hz).elim

/-- For the constant formalism (restriction does nothing) every `loc_U` is faithful.
Catalogue: rt-con-target-category-c-construction. -/
theorem germ_constant_faithful {C : Type w} [Category.{v} C] {Y : Scheme.{u}} {y : Y}
    (G : (constant.{w, v, u} C).GermCategory Y y) {U : Y.Opens} (hU : y ∈ U) {K L : C}
    (a b : K ⟶ L) (h : (G.loc U hU).map a = (G.loc U hU).map b) : a = b := by
  obtain ⟨_, _, _, h'⟩ := (G.map_eq_map_iff hU a b).1 h
  exact h'

end Germs

section Splitting

variable {k : Type u} [Field k] {𝒞 : SheafTheoreticContext.{w, v, u} k} {D : 𝒞.TestPairs}
  {Y : Over (Spec (.of k))}

/-- Restriction to a smaller open set `V ≤ U` kills a sheaf as soon as restriction to `U`
does. -/
theorem isZero_inverseImage_of_le (D : 𝒞.TestPairs) {U V : Y.left.Opens} (h : V ≤ U) {A : 𝒞.Shv Y}
    (hA : IsZero ((D.inverseImage (openInclusion U)).obj A)) :
    IsZero ((D.inverseImage (openInclusion V)).obj A) := by
  let i : Over.mk (V.ι ≫ Y.hom) ⟶ Over.mk (U.ι ≫ Y.hom) := Over.homMk (Y.left.homOfLE h)
  have hi : i ≫ openInclusion U = openInclusion V :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι Y.left h)
  rw [← hi]
  exact ((D.inverseImageComp _ _).app A).isZero_iff.2 (Functor.map_isZero (D.inverseImage i) hA)

variable {N : Set (CotangentVector Y)} {hN : MicrolocalSheafTheory.IsConical N} {g : Γ(Y.left, ⊤)}
  {y : RationalPoint Y} {hyN : MicrolocalSheafTheory.IsIsolatedPoint N g y}
  {hy : IsClosed ({y.image} : Set Y.left)} {F : 𝒞.Shv Y} {hF : 𝒞.singSupp F ⊆ N}

/-- `Φ_g(F) = 0` iff both summands of a splitting vanish. Catalogue:
rt-con-canonical-splitting-vanishing-cycles-isolated-point. -/
theorem splitting_isZero_iff (s : D.VanishingCyclesSplitting hN hyN hy hF) :
    IsZero ((D.vanishingCycles g).obj F) ↔ IsZero s.atPoint ∧ IsZero s.disjoint :=
  s.iso.isZero_iff.trans (biprod_isZero_iff _ _)

/-- Both support conditions together: `Φ_g(F)` vanishes on `Y ∖ ({y} ∪ Z)`, the restriction of
`Φ_{g,y}(F)` being zero off `y` and that of `Φ_{g,y-disj}(F)` zero off `Z`. Catalogue:
rt-con-canonical-splitting-vanishing-cycles-isolated-point. -/
theorem splitting_isZero_inverseImage (s : D.VanishingCyclesSplitting hN hyN hy hF) :
    IsZero ((D.inverseImage (openInclusion
      ⟨({y.image} ∪ s.support)ᶜ, (hy.union s.isClosed_support).isOpen_compl⟩)).obj
        ((D.vanishingCycles g).obj F)) := by
  set V : Y.left.Opens :=
    ⟨({y.image} ∪ s.support)ᶜ, (hy.union s.isClosed_support).isOpen_compl⟩
  have hA := isZero_inverseImage_of_le D (U := ⟨{y.image}ᶜ, hy.isOpen_compl⟩) (V := V)
    (Set.compl_subset_compl.2 Set.subset_union_left) s.isZero_atPoint
  have hB := isZero_inverseImage_of_le D (U := ⟨s.supportᶜ, s.isClosed_support.isOpen_compl⟩)
    (V := V) (Set.compl_subset_compl.2 Set.subset_union_right) s.isZero_disjoint
  refine ((D.inverseImage (openInclusion V)).mapIso s.iso).isZero_iff.2
    ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← CategoryTheory.Functor.map_id, ← biprod.total, CategoryTheory.Functor.map_add,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    hA.eq_of_src ((D.inverseImage (openInclusion V)).map biprod.inl) 0,
    hB.eq_of_src ((D.inverseImage (openInclusion V)).map biprod.inr) 0, comp_zero, comp_zero,
    add_zero]

end Splitting

end CharacteristicSanity
