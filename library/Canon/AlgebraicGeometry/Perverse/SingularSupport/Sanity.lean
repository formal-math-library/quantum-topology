import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Along
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Fiber
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Irreducible
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Unramified
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.ZeroSection
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.DiscreteSupport
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Limits.FinallySmall
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.Types
import Mathlib.Order.WithBot
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum

universe w v u u'

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SingularSupportSanity

open ComplementaryLemmas MicrolocalSheafTheory
open scoped Topology

variable {k : Type u} [Field k]

section ConstantTheory

attribute [local instance] HasDerivedCategory.standard

/-- The closure of a conical set of cotangent vectors is conical. -/
theorem isConical_closure {Y : Over (Spec (.of k))} {N : Set (CotangentVector Y)}
    (hN : MicrolocalSheafTheory.IsConical N) : MicrolocalSheafTheory.IsConical (closure N) :=
  fun _ hv c hc => map_mem_closure
    (f := fun v : CotangentVector Y => CotangentVector.mk v.point (c • v.covector))
    (CotangentVector.continuous_smul c) hv fun v hv => hN v hv c hc

/-- The constant theory of sheaves over `ℚ`: the objects on every scheme are the complexes of
rational vector spaces, all nonzero objects having the closure of the zero section as singular
support. -/
noncomputable def constantTheory : MicrolocalSheafTheory.{1, 1, 0} ℚ where
  Shv _ := DerivedCategory (ModuleCat.{0} ℚ)
  tStructure _ := DerivedCategory.TStructure.t
  singSupp {Y} F := {v | v ∈ closure (CotangentVector.zeroSection Y) ∧ ¬ IsZero F}
  isClosed_singSupp {Y} F _ := by by_cases h : IsZero F <;> simp [h]
  conical_singSupp {Y} F v hv c hc := ⟨isConical_closure
    (fun v (hv : v.covector = 0) c _ => by
      change c • v.covector = 0
      rw [hv, smul_zero]) v hv.1 c hc, hv.2⟩
  singSupp_eq_empty hF := Set.eq_empty_of_forall_notMem fun _ h => h.2 hF
  isZero_of_singSupp_eq_empty :=
    have ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
    absurd (hx ▸ sq_nonneg x) (by norm_num)
  singSupp_eq_of_iso e := Set.ext fun _ => and_congr_right fun _ =>
    not_congr ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩
  singSupp_truncLE_subset _ _ _ h := ⟨h.1, fun hF => h.2 (Functor.map_isZero _ hF)⟩
  singSupp_truncGE_subset _ _ _ h := ⟨h.1, fun hF => h.2 (Functor.map_isZero _ hF)⟩
  singSupp_shift F n := Set.ext fun _ => and_congr_right fun _ => not_congr ⟨fun h =>
    ((shiftFunctor _ (-n)).map_isZero h).of_iso
      ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app F).symm,
    fun h => (shiftFunctor _ n).map_isZero h⟩
  singSupp_subset_union_of_distinguished T hT _ h := Classical.byContradiction fun h' =>
    h.2 (Pretriangulated.Triangle.isZero₂_of_isZero₁₃ T hT
      (not_not.1 fun h₁ => h' (Or.inl ⟨h.1, h₁⟩)) (not_not.1 fun h₃ => h' (Or.inr ⟨h.1, h₃⟩)))

end ConstantTheory

section Skyscraper

open DirectSum

attribute [local instance] HasDerivedCategory.standard

/-- A compact complex of families of vector spaces has finite support. -/
theorem finite_support {X : Type u} (F : DerivedCategory (VectorFamily X))
    (hF : IsHomCoproductCompact F) : (VectorFamily.support F).Finite := by
  classical
  obtain ⟨G, _, ⟨e⟩, hG⟩ := VectorFamily.exists_coproduct F
  obtain ⟨g, hg⟩ := (hF _ G).2 e.hom
  have h (g : ⨁ i, (F ⟶ G i)) : ∃ s : Finset X, ∀ x ∉ s, ∀ n, (VectorFamily.homologyAt x n).map
      (toAddMonoid (fun i => Preadditive.rightComp F (Sigma.ι G i)) g) = 0 := by
    induction g using DirectSum.induction_on with
    | zero => exact ⟨∅, fun x _ n => by rw [map_zero, Functor.map_zero]⟩
    | of i f =>
      refine ⟨{i.down}, fun x hx n => ?_⟩
      rw [toAddMonoid_of]
      refine (Functor.map_comp _ _ _).trans ?_
      rw [(VectorFamily.notMem_support.1 (fun h => hx (by simpa using hG i h)) n).eq_of_tgt
        ((VectorFamily.homologyAt x n).map f) 0, zero_comp]
    | add f g hf hg =>
      obtain ⟨s, hs⟩ := hf
      obtain ⟨t, ht⟩ := hg
      refine ⟨s ∪ t, fun x hx n => ?_⟩
      rw [Finset.notMem_union] at hx
      rw [map_add, Functor.map_add, hs x hx.1, ht x hx.2, add_zero]
  obtain ⟨s, hs⟩ := h g
  refine s.finite_toSet.subset fun x hx => by_contra fun h => VectorFamily.notMem_support.2
    (fun n => ?_) hx
  have h0 := hs x h n
  rw [hg] at h0
  exact (IsZero.iff_id_eq_zero _).2 (by
    rw [← (VectorFamily.homologyAt x n).map_id, ← e.hom_inv_id, Functor.map_comp, h0, zero_comp])

variable (k) in
/-- Sums of skyscraper sheaves at rational points, a theory of sheaves with singular supports: the
singular support of a complex consists of all cotangent vectors at the points of its support.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
noncomputable def skyscraperTheory : MicrolocalSheafTheory.{u + 1, u + 1, u} k where
  Shv Y := DerivedCategory (VectorFamily (RationalPoint Y))
  tStructure _ := DerivedCategory.TStructure.t
  singSupp F := {v | v.point ∈ VectorFamily.support F}
  isClosed_singSupp F hF := by
    have : {v : CotangentVector _ | v.point ∈ VectorFamily.support F} =
        ⋃ y ∈ VectorFamily.support F, {v | v.point = y} := by ext; simp
    exact this ▸ (finite_support F hF).isClosed_biUnion fun y _ => CotangentVector.isClosed_fiber y
  conical_singSupp _ _ hv _ _ := hv
  singSupp_eq_empty hF := by simp [VectorFamily.support_eq_empty_iff.2 hF]
  isZero_of_singSupp_eq_empty hF := VectorFamily.support_eq_empty_iff.1
    (Set.eq_empty_of_forall_notMem fun y hy => (hF.subset (show ⟨y, 0⟩ ∈ _ from hy)).elim)
  singSupp_eq_of_iso e := by simp [VectorFamily.support_eq_of_iso e]
  singSupp_truncLE_subset F n _ hv := VectorFamily.support_truncLE_subset F n hv
  singSupp_truncGE_subset F n _ hv := VectorFamily.support_truncGE_subset F n hv
  singSupp_shift F n := by simp [VectorFamily.support_shift F n]
  singSupp_subset_union_of_distinguished T hT _ hv := VectorFamily.support_subset_union T hT hv

variable {Y : Over (Spec (.of k))}

/-- The sum of the skyscraper sheaves `ℚ` at the points of a set of rational points.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
noncomputable def skyscraperSum (S : Set (RationalPoint Y)) : (skyscraperTheory k).Shv Y :=
  (DerivedCategory.singleFunctor _ 0).obj
    (VectorFamily.part (Discrete.functor fun _ => ModuleCat.of ℚ (ULift ℚ)) S)

/-- The singular support of a sum of skyscraper sheaves consists of all cotangent vectors at the
points of the given set. Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem singSupp_skyscraperSum (S : Set (RationalPoint Y)) :
    (skyscraperTheory k).singSupp (skyscraperSum S) = {v | v.point ∈ S} := by
  ext v
  refine (Set.ext_iff.1 (VectorFamily.support_singleFunctor _) v.point).trans ?_
  refine (VectorFamily.isZero_part_iff _ _ _).not.trans ?_
  have : ¬ IsZero (ModuleCat.of ℚ (ULift.{u} ℚ)) := fun h =>
    not_subsingleton _ (ModuleCat.isZero_of_iff_subsingleton.1 h)
  simpa using fun _ => this

/-- The skyscraper sheaf at `y` is isolated for `(g, y)` exactly if `g(y) = 0`.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isolatedAt_skyscraperSum_iff [Infinite k] [LocallyOfFiniteType Y.hom] (g : Γ(Y.left, ⊤))
    (y : RationalPoint Y) :
    (skyscraperTheory k).isolatedAt g y (skyscraperSum {y}) ↔ y.value g = 0 := by
  rw [MicrolocalSheafTheory.isolatedAt, singSupp_skyscraperSum]
  exact ⟨fun h => (h _ (CotangentVector.isClosed_fiber y) (CotangentVector.isIrreducible_fiber y)
    (fun v hv _ _ => hv) subset_rfl rfl).1,
    fun hg N _ _ _ hN hy => ⟨hg, hy, ⊤, trivial, fun y' _ hy' h => hy' (hN h)⟩⟩

end Skyscraper

/-- A single nonzero cotangent vector is not conical: it has other multiples.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem not_isConical_singleton {Y : Over (Spec (.of k))} {v : CotangentVector Y}
    (hv : v.covector ≠ 0) {c : k} (hc : c ≠ 0) (hc' : c ≠ 1) : ¬ IsConical {v} := fun h => by
  have h1 : c • v.covector = v.covector := eq_of_heq (CotangentVector.mk.inj (h v rfl c hc)).2
  exact hv ((smul_eq_zero.1 ((sub_smul c 1 _).trans (by rw [h1, one_smul, sub_self]))).resolve_left
    (sub_ne_zero.2 hc'))

/-- The point `y` is isolated for the fibre of the cotangent bundle at `y` and a function `g`
exactly if `g(y) = 0`. Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isIsolatedPoint_fiber_iff {Y : Over (Spec (.of k))} (g : Γ(Y.left, ⊤))
    (y : RationalPoint Y) :
    IsIsolatedPoint {v : CotangentVector Y | v.point = y} g y ↔ y.value g = 0 :=
  ⟨fun h => h.1, fun h => ⟨h, rfl, ⊤, trivial, fun _ _ hy h' => hy h'⟩⟩

/-- The points at which `g` is characteristic for a closed set `N ⊆ T*Y` form a closed set.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isClosed_setOf_differential_mem {Y : Over (Spec (.of k))} (g : Γ(Y.left, ⊤))
    {N : Set (CotangentVector Y)} (hN : IsClosed N) :
    IsClosed[RationalPoint.zariskiTopology Y] {y | CotangentVector.differential g y ∈ N} :=
  letI := RationalPoint.zariskiTopology Y
  hN.preimage (CotangentVector.continuous_differential g)

/-- Each `isolatedAt g y` is closed under isomorphisms (a full subcategory cut out by a condition
on `SingSupp`). Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isClosedUnderIsomorphisms_isolatedAt (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))} (g : Γ(Y.left, ⊤)) (y : RationalPoint Y) :
    (P.isolatedAt g y).IsClosedUnderIsomorphisms :=
  ⟨fun e hF N hN hNi hNc hNG hy => hF N hN hNi hNc (hNG.trans (P.singSupp_eq_of_iso e).ge) hy⟩

/-- Each `isolatedAt g y` is closed under the truncations `τ^{≤n}` and `τ^{≥n}` of the t-structure
(compatibility with the t-structure, read as closure under truncation): truncation does not
enlarge `SingSupp`. Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isolatedAt_truncLE_obj_and_truncGE_obj (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))} (g : Γ(Y.left, ⊤)) (y : RationalPoint Y) (n : ℤ) {F : P.Shv Y}
    (hF : P.isolatedAt g y F) :
    P.isolatedAt g y (((P.tStructure Y).truncLE n).obj F) ∧
      P.isolatedAt g y (((P.tStructure Y).truncGE n).obj F) :=
  ⟨fun N hN hNi hNc hNG hy => hF N hN hNi hNc (hNG.trans (P.singSupp_truncLE_subset F n)) hy,
    fun N hN hNi hNc hNG hy => hF N hN hNi hNc (hNG.trans (P.singSupp_truncGE_subset F n)) hy⟩

/-- On a scheme with one rational point `y` and for `g(y) = 0` every sheaf is isolated at `y`: the
whole scheme isolates `y`. Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isolatedAt_of_subsingleton (P : MicrolocalSheafTheory.{w, v, u} k)
    {Y : Over (Spec (.of k))} [Subsingleton (RationalPoint Y)] {g : Γ(Y.left, ⊤)}
    {y : RationalPoint Y} (hg : y.value g = 0) (F : P.Shv Y) : P.isolatedAt g y F :=
  fun _ _ _ _ _ hy => ⟨hg, hy, ⊤, trivial, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

section AffineLine

open CotangentVector

attribute [local instance] sectionAlgebra

variable (k) in
/-- The affine line over `k`. -/
noncomputable abbrev line : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))

instance : IsAffine (line k).left :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin 1) k))))

instance : IrreducibleSpace (line k).left :=
  inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin 1) k)))

instance : Smooth (line k).hom := by
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
  change RingHom.Smooth (algebraMap k (MvPolynomial (Fin 1) k))
  exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩

variable (k) in
/-- The coordinate of the affine line. -/
noncomputable abbrev coordinate : Γ((line k).left, ⊤) :=
  AffineSpace.sectionsEquiv (MvPolynomial (Fin 1) k) (.X 0)

/-- The differential of the coordinate of the affine line vanishes nowhere.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem smul_differential_coordinate_eq_zero_iff (y : RationalPoint (line k)) (c : k) :
    c • (differential (coordinate k) y).covector = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  refine congrFun (AffineSpace.eq_zero_of_sum_eq_zero (AffineSpace.sectionsEquiv _) y
    (c := fun _ => c) ?_) 0
  rw [Finset.univ_unique, Finset.sum_singleton]
  exact h

/-- The differential of the square `x²` of a function is `2x dx`. -/
theorem differentialAt_sq {Y : Over (Spec (.of k))} (x : Γ(Y.left, ⊤)) (y : RationalPoint Y) :
    differentialAt (U := ⊤) (x ^ 2) y trivial =
      (2 * y.value x) • differentialAt (U := ⊤) x y trivial := by
  have h : KaehlerDifferential.D k Γ(Y.left, ⊤) (x ^ 2) =
      ∑ _ : Unit, (2 * x) • KaehlerDifferential.D k Γ(Y.left, ⊤) x := by
    rw [Fintype.sum_unique, Derivation.leibniz_pow]
    simp [mul_smul, two_smul]
  refine (differentialAt_eq_sum (V := ⊤) y trivial (a := fun _ => x) (e := fun _ => 2 * x)
    h).trans ?_
  rw [Fintype.sum_unique, RationalPoint.germValue_germ]
  exact congrArg (· • _) ((map_mul y.valueHom 2 x).trans (by rw [map_ofNat]; rfl))

/-- A sheaf on the affine line with singular support in the zero section is isolated for `x²` at the
point `x = 0`, the only critical point of `x²`.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isolatedAt_sq (P : MicrolocalSheafTheory.{w, v, u} k) {F : P.Shv (line k)}
    (hF : P.singSupp F ⊆ zeroSection (line k)) (h2 : (2 : k) ≠ 0) {y : RationalPoint (line k)}
    (hy : y.value (coordinate k) = 0) : P.isolatedAt (coordinate k ^ 2) y F := by
  have h (y' : RationalPoint (line k))
      (h : differential (coordinate k ^ 2) y' ∈ zeroSection (line k)) : y' = y := by
    have h1 := (differentialAt_sq (coordinate k) y').symm.trans h
    have h' := (mul_eq_zero_iff_left h2).1 ((smul_differential_coordinate_eq_zero_iff y' _).1 h1)
    refine (AffineSpace.point (AffineSpace.sectionsEquiv _)).symm.injective (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact h'.trans hy.symm
  refine fun N _ _ _ hN hyN => ⟨?_, hyN, ⊤, trivial, fun y' _ hy' h' => hy' (h y' (hF (hN h')))⟩
  exact (map_pow y.valueHom (coordinate k) 2).trans
    ((congrArg (· ^ 2) hy).trans (zero_pow two_ne_zero))

/-- The objects of the constant theory on the affine line over `ℚ` are isolated for `x²` at `x = 0`.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem isolatedAt_sq_constantTheory (F : constantTheory.Shv (line ℚ))
    {y : RationalPoint (line ℚ)} (hy : y.value (coordinate ℚ) = 0) :
    constantTheory.isolatedAt (coordinate ℚ ^ 2) y F :=
  isolatedAt_sq constantTheory (fun _ hv => isClosed_zeroSection.closure_subset hv.1)
    two_ne_zero hy

/-- The zero section of the affine line over an infinite field is irreducible. -/
theorem isIrreducible_zeroSection [Infinite k] : IsIrreducible (zeroSection (line k)) := by
  let := RationalPoint.zariskiTopology (line k)
  let ω : CovectorFamily (𝟙 (line k)) := ⟨⊤, fun _ => trivial, 0, Fin.elim0, Fin.elim0⟩
  have h (y : RationalPoint (line k)) :
      (⟨y ≫ 𝟙 _, ω.eval y⟩ : CotangentVector (line k)) = ⟨y, 0⟩ :=
    (congrArg (CotangentVector.mk _) (Fin.sum_univ_zero _)).trans
      (congrArg (fun y => (⟨y, 0⟩ : CotangentVector (line k))) (Category.comp_id y))
  convert (isIrreducible_univ_of_denseRange (AffineSpace.denseRange_image
    (AffineSpace.sectionsEquiv _))).image _ (continuous_eval ω).continuousOn using 1
  refine Set.Subset.antisymm (fun v hv => ⟨v.point, trivial, (h _).trans ?_⟩) ?_
  · exact congrArg (CotangentVector.mk _) (Eq.symm hv)
  · rintro _ ⟨y, -, rfl⟩
    exact (congrArg (· ∈ zeroSection (line k)) (h y)).mpr rfl

/-- On the affine line over an infinite field a sheaf whose singular support contains the zero
section is nowhere isolated for the function `0`: all points are critical.
Catalogue: rt-def-sheaves-isolated-characteristic-points. -/
theorem not_isolatedAt_zero [Infinite k] (P : MicrolocalSheafTheory.{w, v, u} k)
    {F : P.Shv (line k)} (hF : zeroSection (line k) ⊆ P.singSupp F) (y : RationalPoint (line k)) :
    ¬ P.isolatedAt 0 y F := by
  intro h
  have h0 (y : RationalPoint (line k)) : differential 0 y ∈ zeroSection (line k) :=
    differentialAt_zero (U := ⊤) y trivial
  obtain ⟨-, -, U, hU, H⟩ := h _ isClosed_zeroSection isIrreducible_zeroSection
    (fun v (hv : v.covector = 0) c _ => by
      change c • v.covector = 0
      rw [hv, smul_zero]) hF (h0 y)
  let e : MvPolynomial (Fin 1) k ≃ₐ[k] Γ((line k).left, ⊤) := AffineSpace.sectionsEquiv _
  have := (AffineSpace.point e).symm.nontrivial
  obtain ⟨z, hz⟩ := exists_ne y
  have hy := y.isClosed_singleton_image.isOpen_compl
  obtain ⟨_, hx, x, rfl⟩ := dense_iff_inter_open.1 (AffineSpace.denseRange_image e) _
    (U.2.inter hy) (nonempty_preirreducible_inter U.2 hy ⟨_, hU⟩
      ⟨z.image, fun h => hz (RationalPoint.image_injective h)⟩)
  exact H x hx.1 (fun h => hx.2 (congrArg RationalPoint.image h)) (h0 x)

end AffineLine

section QuasiFinite

variable (P : MicrolocalSheafTheory.{w, v, u} k) {Y₁ Y₂ : Over (Spec (.of k))} (f : Y₁ ⟶ Y₂)

/-- Over `Ñ = ∅` (not irreducible, so never a component) exactly the constructible sheaves with
empty singular support qualify. Catalogue:
rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem quasiFiniteOver_empty_iff (F : P.Shv Y₁) (hF : IsHomCoproductCompact F) :
    P.quasiFiniteOver f ∅ F ↔ P.singSupp F = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hm := h (closure {x}) isClosed_closure isIrreducible_singleton.closure
      (closure_minimal (Set.singleton_subset_iff.2 hx) (P.isClosed_singSupp F hF))
      (Set.empty_subset _)
    exact Set.not_nonempty_empty hm.prop.1.nonempty
  · intro h N _ hN hNF
    rw [h] at hNF
    obtain ⟨x, hx⟩ := hN.nonempty
    exact (hNF hx).elim

/-- If `Ñ` is an irreducible component of `(df*)⁻¹(SingSupp F)` and `SingSupp F` is irreducible,
`F` qualifies: the condition is tested on components and passes to smaller `N`.
Catalogue: rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem quasiFiniteOver_of_maximal (F : P.Shv Y₁) (Ñ : Set (CotangentVectorAlong f))
    (hÑ : Maximal (fun s => IsIrreducible s ∧
      s ⊆ CotangentVectorAlong.pullback ⁻¹' P.singSupp F) Ñ) :
    P.quasiFiniteOver f Ñ F := by
  intro N _ _ hNF hÑN
  exact ⟨⟨hÑ.prop.1, hÑN⟩, fun s hs hle =>
    hÑ.2 ⟨hs.1, hs.2.trans (Set.preimage_mono hNF)⟩ hle⟩

/-- For `F` constructible an embedded `Ñ`, strictly inside an irreducible subset of
`(df*)⁻¹(SingSupp F)` with `SingSupp F` irreducible, fails. Catalogue:
rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem not_quasiFiniteOver_of_ssubset (F : P.Shv Y₁) (hF' : IsHomCoproductCompact F)
    (hF : IsIrreducible (P.singSupp F))
    (Ñ S : Set (CotangentVectorAlong f)) (hS : IsIrreducible S)
    (hSF : S ⊆ CotangentVectorAlong.pullback ⁻¹' P.singSupp F) (hÑS : Ñ ⊂ S) :
    ¬ P.quasiFiniteOver f Ñ F := by
  intro h
  have hm := h _ (P.isClosed_singSupp F hF') hF subset_rfl (hÑS.subset.trans hSF)
  exact hÑS.ne (hm.eq_of_subset ⟨hS, hSF⟩ hÑS.subset)

/-- Each `quasiFiniteOver f Ñ` is closed under isomorphisms.
Catalogue: rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem isClosedUnderIsomorphisms_quasiFiniteOver (Ñ : Set (CotangentVectorAlong f)) :
    (P.quasiFiniteOver f Ñ).IsClosedUnderIsomorphisms :=
  ⟨fun e hF N hN hNi hNG hÑ => hF N hN hNi (hNG.trans (P.singSupp_eq_of_iso e).ge) hÑ⟩

end QuasiFinite

section Identity

variable {Y : Over (Spec (.of k))}

/-- For the identity of `Y` and an irreducible `M ⊆ T*Y` exactly those sheaves qualify whose
singular support contains no larger irreducible closed set than `M`.
Catalogue: rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem quasiFiniteOver_id_iff (P : MicrolocalSheafTheory.{w, v, u} k) (F : P.Shv Y)
    {M : Set (CotangentVector Y)} (hM : IsIrreducible M) :
    P.quasiFiniteOver (𝟙 Y) (CotangentVectorAlong.pullback ⁻¹' M) F ↔
      ∀ N, IsClosed N → IsIrreducible N → N ⊆ P.singSupp F → M ⊆ N → N = M := by
  let h := CotangentVectorAlong.homeomorph Y
  have hi {s : Set (CotangentVector Y)} (hs : IsIrreducible s) : IsIrreducible (h ⁻¹' s) :=
    h.symm.image_eq_preimage_symm s ▸ hs.image _ h.symm.continuous.continuousOn
  refine ⟨fun H N hN hNi hNF hMN => ?_, fun H N hN hNi hNF hMN => ?_⟩
  · exact (h.surjective.preimage_subset_preimage_iff.1 ((H N hN hNi hNF
      (Set.preimage_mono hMN)).2 ⟨hi hNi, subset_rfl⟩ (Set.preimage_mono hMN))).antisymm hMN
  · obtain rfl := H N hN hNi hNF (h.surjective.preimage_subset_preimage_iff.1 hMN)
    exact ⟨⟨hi hM, subset_rfl⟩, fun s hs _ => hs.2⟩

/-- For the identity of `Y` the skyscraper sheaf at `y` qualifies for the fibre of the cotangent
bundle at `y`.
Catalogue: rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem quasiFiniteOver_fiber [Infinite k] [LocallyOfFiniteType Y.hom] (y : RationalPoint Y) :
    (skyscraperTheory k).quasiFiniteOver (𝟙 Y)
      (CotangentVectorAlong.pullback ⁻¹' {v | v.point = y}) (skyscraperSum {y}) := by
  rw [quasiFiniteOver_id_iff _ _ (CotangentVector.isIrreducible_fiber y), singSupp_skyscraperSum]
  exact fun N _ _ hN hMN => hN.antisymm hMN

/-- For the identity of `Y` the skyscraper sheaf at `y` does not qualify for a single cotangent
vector at `y` if there are others.
Catalogue: rt-def-sheaves-quasi-finite-fixed-irreducible-component-singular-su. -/
theorem not_quasiFiniteOver_singleton [Infinite k] [LocallyOfFiniteType Y.hom]
    {v w : CotangentVector Y} (hvw : v.point = w.point) (hv : v ≠ w) :
    ¬ (skyscraperTheory k).quasiFiniteOver (𝟙 Y) (CotangentVectorAlong.pullback ⁻¹' {v})
      (skyscraperSum {v.point}) := by
  rw [quasiFiniteOver_id_iff _ _ isIrreducible_singleton, singSupp_skyscraperSum]
  intro h
  have h' := h _ (CotangentVector.isClosed_fiber v.point) (CotangentVector.isIrreducible_fiber _)
    subset_rfl (Set.singleton_subset_iff.2 rfl)
  exact hv (h'.subset hvw.symm).symm

end Identity

/-- Every model `P(E) ⟶ E/𝔾_m` is contractive (covered by the identity).
Catalogue: rt-def-contractive-open-embedding. -/
theorem contractive_incl {C : Type u} [Category.{v} C] (M : ContractiveModels.{u} C)
    (E : M.Bundle) : M.contractive (M.incl E) := by
  refine ⟨M.openEmbedding_incl E, PUnit, fun _ => M.quotient E, fun _ => 𝟙 _, ?_, fun _ =>
    ⟨E, Iso.refl _, 𝟙 _, by simpa using IsPullback.of_id_fst⟩⟩
  have : Sieve.ofArrows (fun _ : PUnit => M.quotient E) (fun _ => 𝟙 _) (𝟙 _) :=
    ⟨_, 𝟙 _, 𝟙 _, Presieve.ofArrows.mk PUnit.unit, Category.id_comp _⟩
  rw [Sieve.id_mem_iff_eq_top.1 this]
  exact M.topology.top_mem _

/-- Stacks are types, one model `some : pt ⟶ pt ⊔ {0}`, trivial topology. -/
def pointModels : ContractiveModels.{0} (Type) where
  openEmbedding := ⊤
  topology := GrothendieckTopology.trivial _
  Bundle := PUnit
  quotient _ := Option PUnit
  projectivization _ := PUnit
  incl _ := TypeCat.ofHom some
  openEmbedding_incl _ := trivial

/-- The identity of `E/𝔾_m` is an open embedding but not contractive: a pullback of an
isomorphism is never `P(E) ⟶ E/𝔾_m`, which misses the zero section.
Catalogue: rt-def-contractive-open-embedding. -/
theorem not_contractive_id : ¬ pointModels.contractive (𝟙 (Option PUnit)) := by
  rintro ⟨-, ι, W, g, hR, hsq⟩
  have h1 : Sieve.ofArrows W g (𝟙 _) := by
    rw [GrothendieckTopology.trivial_covering.1 hR]; trivial
  obtain ⟨_, _, _, ⟨i⟩, -⟩ := h1
  obtain ⟨E, e, a, hP⟩ := hsq i
  obtain ⟨-, -, h3⟩ := (Types.isPullback_iff _ _ _ _).1 hP
  obtain ⟨x, -, hx⟩ := h3 ((e.hom ≫ g i) none) none rfl
  exact Option.some_ne_none _ hx

/-- As `pointModels`, with the jointly surjective topology on types. -/
def pointModelsLocal : ContractiveModels.{0} (Type) :=
  { pointModels with topology := typesGrothendieckTopology }

/-- Two disjoint copies of `P(E) ⟶ E/𝔾_m` form a contractive embedding (locally a model), though
not globally isomorphic to one. Catalogue: rt-def-contractive-open-embedding. -/
theorem contractive_sum :
    pointModelsLocal.contractive (TypeCat.ofHom (Sum.map some some :
      PUnit ⊕ PUnit → Option PUnit ⊕ Option PUnit)) := by
  refine ⟨trivial, Bool, fun _ => Option PUnit,
    fun b => TypeCat.ofHom (if b then Sum.inl else Sum.inr), ?_, fun b => ?_⟩
  · intro x
    rcases x with o | o
    · exact ⟨Option PUnit, TypeCat.ofHom fun _ => o, _, Presieve.ofArrows.mk true, rfl⟩
    · exact ⟨Option PUnit, TypeCat.ofHom fun _ => o, _, Presieve.ofArrows.mk false, rfl⟩
  · refine ⟨PUnit.unit, Iso.refl _,
      TypeCat.ofHom (if b then Sum.inl else Sum.inr), (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · cases b <;> rfl
    · intro x y _
      rfl
    · rintro (⟨⟩ | ⟨⟩) (_ | ⟨⟩) hx <;> cases b <;>
        first | exact ⟨PUnit.unit, rfl, rfl⟩ | cases hx

section Pro

variable {C : Type u} [Category.{v} C]

/-- Every corepresentable `Hom(X, -)` is pro-representable (the constant pro-object `X`).
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem isProRepresentable_coyoneda (X : C) : IsProRepresentable (coyoneda.obj (op X)) :=
  (isIndObject_yoneda (op X)).map
    (NatIso.ofComponents (fun Z => (opEquiv Z.unop (op X)).toIso) (by intros; ext; rfl)).hom

/-- If `ι` has a left adjoint (the Betti situation), it has a pro-left adjoint.
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem hasProLeftAdjoint_of_isRightAdjoint {D : Type u} [Category.{v} D] (ι : C ⥤ D)
    [ι.IsRightAdjoint] : ι.HasProLeftAdjoint := fun d =>
  IsIndObject.map (Functor.isoWhiskerLeft (unopUnop C)
      (((Adjunction.ofIsRightAdjoint ι).compCoyonedaIso).app (op d))).hom
    (isProRepresentable_coyoneda (ι.leftAdjoint.obj d))

/-- On a nilpotent sheaf `F` the pro-spectral projector is the constant pro-object `F`.
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem proNilpotentProjection_obj_of_nilpotent {A : Type u} [Category.{v} A] {Λ : Type u}
    (SS : A → Set Λ) (N : Set Λ)
    (h : (GeometricLanglands.nilpotentSheaves SS N).ι.HasProLeftAdjoint) (F : A) (hF : SS F ⊆ N) :
    Nonempty ((GeometricLanglands.proNilpotentProjection SS N h).obj F ≅
      op ⟨coyoneda.obj (op (⟨F, hF⟩ :
        (GeometricLanglands.nilpotentSheaves SS N).FullSubcategory)),
        isProRepresentable_coyoneda _⟩) :=
  ⟨(ObjectProperty.isoMk _ (NatIso.ofComponents (fun X =>
    ((GeometricLanglands.nilpotentSheaves SS N).fullyFaithfulι.homEquiv).toIso)
      (by intros; ext; exact (GeometricLanglands.nilpotentSheaves SS N).ι.map_comp _ _))).op⟩

/-- The pro-adjunction: `Hom_{Pro C}(proLeftAdjoint ι d, ⸢c⸣) ≃ Hom_D(d, ι c)`, given by
evaluating at `𝟙 c`. Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem exists_proLeftAdjoint_homEquiv {D : Type u'} [Category.{v} D] (ι : C ⥤ D)
    (h : ι.HasProLeftAdjoint) (d : D) (c : C) :
    ∃ e : ((ι.proLeftAdjoint h).obj d ⟶ Pro.yoneda.obj c) ≃ (d ⟶ ι.obj c),
      ∀ f, e f = f.unop.hom.app c (𝟙 c) :=
  ⟨(opEquiv _ _).trans ((ObjectProperty.fullyFaithfulι _).homEquiv.trans coyonedaEquiv),
    fun _ => rfl⟩

/-- If `ι` has a left adjoint `L`, the pro-left adjoint of `ι` at `d` is the constant pro-object
`⸣L d⸣`. Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem nonempty_proLeftAdjoint_obj_iso {D : Type u'} [Category.{v} D] (ι : C ⥤ D)
    [ι.IsRightAdjoint] (h : ι.HasProLeftAdjoint) (d : D) :
    Nonempty ((ι.proLeftAdjoint h).obj d ≅ Pro.yoneda.obj (ι.leftAdjoint.obj d)) :=
  ⟨(ObjectProperty.isoMk _ ((Adjunction.ofIsRightAdjoint ι).compCoyonedaIso.app (op d))).op⟩

/-- The empty functor is not pro-representable: a presentation has a nonempty (cofiltered) index
category, and the corepresentable of an index has no map to the empty functor.
Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem not_isProRepresentable_const_pEmpty :
    ¬ IsProRepresentable ((Functor.const C).obj PEmpty.{v + 1}) := by
  rintro ⟨⟨Q⟩⟩
  have := Q.hI
  obtain ⟨i⟩ := IsFiltered.nonempty (C := Q.I)
  exact PEmpty.elim ((Q.ι.app i).app (op (Q.F.obj i)) (𝟙 _))

/-- The inclusion `ℤ ⥤ WithBot ℤ`. -/
noncomputable def intToWithBot : ℤ ⥤ WithBot ℤ := (WithBot.coe_mono (α := ℤ)).functor

/-- `Hom(d, ι -)` on `ℤ` is pro-representable for every `d ∈ WithBot ℤ`: its category of
elements is the cofiltered poset `{n | d ≤ n}`. -/
theorem isProRepresentable_withBot (d : WithBot ℤ) :
    IsProRepresentable (intToWithBot ⋙ coyoneda.obj (op d)) := by
  let A := unopUnop ℤ ⋙ intToWithBot ⋙ coyoneda.obj (op d)
  have ex : ∃ m : ℤ, d ≤ m := by
    induction d using WithBot.recBotCoe with
    | bot => exact ⟨0, bot_le⟩
    | coe n => exact ⟨n, le_rfl⟩
  let mk : ∀ m : ℤ, d ≤ m → CostructuredArrow yoneda A := fun m hm =>
    CostructuredArrow.mk (yonedaEquiv.symm (homOfLE hm : d ⟶ intToWithBot.obj m) :
      yoneda.obj (op m) ⟶ A)
  have sub : ∀ {X Y : CostructuredArrow yoneda A} (f g : X ⟶ Y), f = g := fun f g =>
    CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have : IsFilteredOrEmpty (CostructuredArrow yoneda A) :=
    { cocone_objs := fun X Y => by
        have hX : d ≤ (X.left.unop : WithBot ℤ) := leOfHom (yonedaEquiv X.hom)
        have hY : d ≤ (Y.left.unop : WithBot ℤ) := leOfHom (yonedaEquiv Y.hom)
        refine ⟨mk (min X.left.unop Y.left.unop) (by rw [WithBot.coe_min]; exact le_min hX hY),
          CostructuredArrow.homMk (homOfLE (min_le_left X.left.unop Y.left.unop)).op ?_,
          CostructuredArrow.homMk (homOfLE (min_le_right X.left.unop Y.left.unop)).op ?_,
          trivial⟩ <;>
        · ext; exact ULift.ext _ _ (Subsingleton.elim _ _)
      cocone_maps := fun X Y f g => ⟨Y, 𝟙 _, by rw [sub f g]⟩ }
  have : Nonempty (CostructuredArrow yoneda A) := ⟨mk ex.choose ex.choose_spec⟩
  have : IsFiltered (CostructuredArrow yoneda A) := {}
  have : EssentiallySmall.{0} (CostructuredArrow yoneda A) :=
    EssentiallySmall.mk' (CategoryTheory.Equivalence.refl (C := CostructuredArrow yoneda A))
  have : FinallySmall.{0} (CostructuredArrow yoneda A) := finallySmall_of_essentiallySmall _
  exact isIndObject_of_isFiltered_of_finallySmall A

/-- `ℤ ⊆ WithBot ℤ` has a pro-left adjoint but no left adjoint: pro-left adjoints are more than
adjoints. Catalogue: rt-con-pro-counterpart-spectral-projector-tale-setting. -/
theorem hasProLeftAdjoint_intToWithBot :
    intToWithBot.HasProLeftAdjoint ∧ ¬ intToWithBot.IsRightAdjoint := by
  refine ⟨isProRepresentable_withBot, fun h => ?_⟩
  have := leOfHom (((Adjunction.ofIsRightAdjoint intToWithBot).homEquiv ⊥
    (intToWithBot.leftAdjoint.obj ⊥ - 1)).symm (homOfLE bot_le))
  omega

end Pro

end SingularSupportSanity
