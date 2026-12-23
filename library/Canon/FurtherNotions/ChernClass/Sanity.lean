/-
Tests for Chern classes.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.VectorBundle
import Canon.Models.FurtherNotions.TautologicalLine
import Canon.FurtherNotions.ChernClass
import Canon.Lemmas.Supplements.ChernClass.Tautological
import Canon.Lemmas.GromovWitten.ChernClass.EulerClass
import Canon.Models.FurtherNotions.OrbibundleRank
import Canon.Lemmas.FurtherNotions.ChernClass.Axioms

/-!
# Tests for Chern classes

* the complex vector bundles of Mathlib are complex vector bundles, and the rank is unique
  (`isComplexOrbibundle_totalSpace`, `isChernClasses_rank_unique`);
* the finite part of the projective bundle is the complement of the divisor at infinity
  (`mk_mem_finitePart_iff`), whose class is unique (`isInfinityClass_unique`);
* the first Chern class of the tautological line bundle over the projective line is minus the class
  of a point, whose integral is one (`exists_isChernClasses_tautologicalLine_iff`);
* a trivial bundle has the Chern class `1`, and so has the zero bundle (`isChernClasses_trivial`,
  `isChernClasses_zero_iff`), and over a compact manifold no other (`isChernClasses_trivial_iff`);
* the Chern classes of a pulled back bundle are the pull-backs (`isChernClasses_pullback`);
* the Chern classes of a sum are the products (`isChernClasses_prod`);
* a complex vector bundle over a compact manifold has exactly one sequence of Chern classes, and the
  last one is the Euler class (`existsUnique_isChernClasses`, `exists_thomCocycle`);
* they are the images of the integral Chern classes, and no other classes are
  (`eq_coefficientMap_of_isChernClass`, `isChernClasses_iff_isChernClass`).
-/

noncomputable section

namespace ChernClassSanity

open AlgebraicTopology GromovWitten ModuliIntersectionData FurtherNotions.ChernClass
  ProjectiveCompletion StableMappingClass
open FurtherNotions.WeightFiltration (coefficientMap)

universe u

variable {V W A B : Type u} [MulAction ℂ V] [MulAction ℂ W]

/-- **The finite part** is the complement of the divisor at infinity: it consists of the lines
`[x : t]` with `t ≠ 0`. -/
theorem mk_mem_finitePart_iff {x : V} {t : ℂ} {h : (0 : ℂ) • x ≠ x ∨ t ≠ 0} :
    ProjectiveCompletion.mk x t h ∈ finitePart V ↔ t ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    let q : ProjectiveCompletion V → Prop := Quot.lift (fun p => p.1.2 ≠ 0) (by
      rintro p q ⟨a, ha, -, h⟩
      simp [← h, ha])
    exact (congrArg q hy).mp (one_ne_zero (α := ℂ))
  · exact fun ht => ⟨t⁻¹ • x, Quot.sound ⟨t, ht, smul_inv_smul₀ ht x, mul_one t⟩⟩

/-- **The tautological line bundle** over the projective line: its first Chern class is minus the
class of the point at infinity, which has the integral one for the complex orientation. -/
theorem exists_isChernClasses_tautologicalLine_iff :
    ∃ (I : ComplexCohomology (ProjectiveCompletion ℂ) →ₗ[ℂ] ℂ)
      (ω : ComplexCohomology (ProjectiveCompletion ℂ)),
      CountsPoint (d := 1) (fun t => .mk (1 : ℂ) (t.1 0) (Or.inl (by simp))) 1 I ∧
        IsInfinityClass ω ∧ I ω = 1 ∧ ∀ c : ℕ → ComplexCohomology (ProjectiveCompletion ℂ),
          IsChernClasses (SubspaceFamily.proj tautologicalLine) 1 c ↔
            c 0 = 1 ∧ c 1 = -ω ∧ ∀ j, 1 < j → c j = 0 :=
  have ⟨ω, hω⟩ := exists_pointClass
  have ⟨I, hI, h⟩ := exists_countsPoint_pointClass hω
  ⟨I, ω, hI, hω, h, fun _ => isChernClasses_tautologicalLine_iff hω⟩

/-- **A trivial bundle** has the Chern class `1`: one of rank `r` with `r` functions that are linear
on the fibres and have common zeros in the zero vectors alone. -/
theorem isChernClasses_trivial {V B : Type} [MulAction ℂ V] [TopologicalSpace V]
    [ContinuousSMul ℂ V] [TopologicalSpace B] {p : C(V, B)} {r : ℕ}
    (hp : IsComplexOrbibundle p r) {f : Fin r → C(V, ℂ)}
    (hf : ∀ i (a : ℂ) x, f i (a • x) = a * f i x)
    (h : ∀ x, (∀ i, f i x = 0) → (0 : ℂ) • x = x) :
    IsChernClasses p r fun j => if j = 0 then 1 else 0 :=
  isChernClasses_of_coordinates hp hf h (if_pos rfl) fun _ => (if_neg ·)

/-- **Additivity.** The Chern classes of a sum of two families of subspaces of vector spaces are the
products.  Over a compact space every complex vector bundle is such a family. -/
theorem isChernClasses_prod {B F F' : Type} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [FiniteDimensional ℂ F'] {E : B → Submodule ℂ F} {E' : B → Submodule ℂ F'} {r s : ℕ}
    {c d : ℕ → ComplexCohomology B} (hc : IsChernClasses (SubspaceFamily.proj E) r c)
    (hd : IsChernClasses (SubspaceFamily.proj E') s d) :
    IsChernClasses (SubspaceFamily.proj fun b => (E b).prod (E' b)) (r + s)
      fun k => ∑ i ∈ Finset.range (k + 1), c i * d (k - i) :=
  SubspaceFamily.isChernClasses_prod hc hd

variable [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B]

/-- **The zero bundle** has the Chern class `1`. -/
theorem isChernClasses_zero_iff {p : C(V, B)} (hp : IsComplexOrbibundle p 0)
    {c : ℕ → ComplexCohomology B} :
    IsChernClasses p 0 c ↔ c 0 = 1 ∧ ∀ j, 0 < j → c j = 0 :=
  (isChernClasses_of_rank_zero hp).trans and_comm

/-- **The rank** of a bundle that has Chern classes is unique. -/
theorem isChernClasses_rank_unique [Nonempty B] {p : C(V, B)} {r s : ℕ}
    {c d : ℕ → ComplexCohomology B} (hc : IsChernClasses p r c) (hd : IsChernClasses p s d) :
    r = s :=
  hc.1.rank_unique hd.1

/-- **Naturality.** The Chern classes of a bundle that is pulled back are the pull-backs of the
Chern classes. -/
theorem isChernClasses_pullback {p : C(V, A)} {q : C(W, B)} (f : C(A, B)) (F : C(V, W))
    (h : ∀ (a : ℂ) x, F (a • x) = a • F x) (h0 : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x)
    (hF : ∀ x, q (F x) = f (p x)) {r : ℕ} (hp : IsComplexOrbibundle p r)
    {c : ℕ → ComplexCohomology B} (hc : IsChernClasses q r c) :
    IsChernClasses p r fun j => ComplexCohomology.pullback f (c j) := by
  obtain ⟨-, hc0, hcr, hcd, π, ζ, hπ, hζ, hs⟩ := hc
  refine ⟨hp, (congrArg _ hc0).trans (map_one _), fun j hj =>
    (congrArg _ (hcr j hj)).trans (map_zero _), fun j => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hcd j
    exact ⟨_, (congrArg _ ha).trans (singularCohomologyRingMap_of _ _ _ a)⟩
  let π' : C(ProjectiveCompletion V, A) :=
    ⟨Quot.lift (fun q => p q.1.1) fun q r ⟨a, _, h, _⟩ => by rw [← h, hp.proj_smul],
      continuous_quot_lift _ (p.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩
  refine ⟨π', ComplexCohomology.pullback (completionMap F h h0) ζ, fun _ _ _ => rfl, ?_, ?_⟩
  · rw [ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map]
    exact isInfinityClass_transport F h h0 hζ
  · have hπ' : π.comp (completionMap F h h0) = f.comp π' := ContinuousMap.ext <| by
      rintro ⟨⟨x, t⟩, ht⟩
      exact (hπ _ _ _).trans (hF x)
    have hcomp (d : ComplexCohomology B) : ComplexCohomology.pullback (completionMap F h h0)
        (ComplexCohomology.pullback π d) =
          ComplexCohomology.pullback π' (ComplexCohomology.pullback f d) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← singularCohomologyRingMap_comp,
        ← singularCohomologyRingMap_comp, hπ']
    have hs' := congrArg (ComplexCohomology.pullback (completionMap F h h0)) hs
    simpa only [map_sum, map_mul, map_pow, map_zero, hcomp] using hs'

/-- **The class of the divisor at infinity** is unique, for a complex vector bundle over an
orbifold. -/
theorem eq_of_isInfinityClass {D m : ℕ} {B : Type} [TopologicalSpace B] [T2Space B]
    {chart : B → Moduli.OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)
    (hw : ∀ i, w i = 1) {ζ ζ' : ComplexCohomology (ProjectiveCompletion E.Total)}
    (hζ : IsInfinityClass ζ) (hζ' : IsInfinityClass ζ') : ζ = ζ' := by
  have := E.t2Space
  have h := (pullback_of_isInfinityClass hζ).trans (pullback_of_isInfinityClass hζ').symm
  obtain ⟨u, rfl, -⟩ := hζ
  obtain ⟨u', rfl, -⟩ := hζ'
  exact congrArg _ ((E.bijective_map_borelToCompletion hw _).1 (DirectSum.of_injective _
    ((singularCohomologyRingMap_of _ _ _ _).symm.trans
      (h.trans (singularCohomologyRingMap_of _ _ _ _)))))

section Bundle

open Bundle

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] [T2Space B] (d : ℕ)
  [ChartedSpace (Fin d → ℂ) B] (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] {r : ℕ} [TopologicalSpace (TotalSpace (Fin r → ℂ) E)]
  [FiberBundle (Fin r → ℂ) E] [VectorBundle ℂ (Fin r → ℂ) E]
  [h : MulAction ℂ (TotalSpace (Fin r → ℂ) E)]

include d in
omit [CompactSpace B] [Nonempty B] in
/-- **The class of the divisor at infinity** is unique. -/
theorem isInfinityClass_unique
    (hE : ∀ (a : ℂ) (x : TotalSpace (Fin r → ℂ) E), a • x = ⟨x.1, a • x.2⟩) (hr : 0 < r)
    {ζ ζ' : ComplexCohomology (ProjectiveCompletion (TotalSpace (Fin r → ℂ) E))}
    (hζ : IsInfinityClass ζ) (hζ' : IsInfinityClass ζ') : ζ = ζ' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hr
  obtain rfl := mulAction_eq d _ E h hE
  exact eq_of_isInfinityClass (orbibundle d (m + 1) E) (fun _ => rfl) hζ hζ'

include d in
/-- **The last Chern class** is the Euler class: the pull-back along the zero section of the Thom
class, which is given by a cocycle on the total space that vanishes on the simplices without zero
vectors and has the value one on the small positive simplices round `0` in each fibre. -/
theorem exists_thomCocycle
    (hE : ∀ (a : ℂ) (x : TotalSpace (Fin r → ℂ) E), a • x = ⟨x.1, a • x.2⟩) (hr : 0 < r)
    {c : ℕ → ComplexCohomology B}
    (hc : IsChernClasses ⟨π (Fin r → ℂ) E, FiberBundle.continuous_proj _ E⟩ r c) :
    ∃ u : singularCocyclesB ℂ (TotalSpace (Fin r → ℂ) E) ℂ (2 * r),
      u.1 ∈ relativeCochains ℂ (TotalSpace (Fin r → ℂ) E) ℂ {x | x.2 ≠ 0} (2 * r) ∧
      (∀ (b : B) (e : (Fin r → ℂ) ≃L[ℂ] E b) (p) (s), IsPositiveSimplexAtZero p →
        IsAffineSimplex (fun v => (⟨b, e v⟩ : TotalSpace (Fin r → ℂ) E)) p s → u.1 s = 1) ∧
      c r = ComplexCohomology.pullback
        ⟨zeroSection (Fin r → ℂ) E, Trivialization.continuous_zeroSection ℂ⟩
          (ComplexCohomology.of _ (Submodule.Quotient.mk u)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hr
  obtain rfl := mulAction_eq d _ E h hE
  let V := orbibundle d (m + 1) E
  have hV : (Set.range V.zero)ᶜ = {x : TotalSpace (Fin (m + 1) → ℂ) E | x.2 ≠ 0} := by
    ext x
    refine not_congr ⟨?_, fun h => ⟨x.1, congrArg (TotalSpace.mk x.1) h.symm⟩⟩
    rintro ⟨b, rfl⟩
    rfl
  refine ⟨⟨V.thomCocycle.1, V.thomCocycle.2.2⟩, hV ▸ V.thomCocycle.2.1,
    fun b e p s hp hs => ?_, ?_⟩
  · let t := trivializationAt (Fin (m + 1) → ℂ) E b
    have ht := mem_baseSet_trivializationAt (Fin (m + 1) → ℂ) E b
    refine V.thomCocycle_apply_eq_one b (e.trans (t.continuousLinearEquivAt ℂ b ht)) hp
      fun w h => (hs w h).trans ?_
    let v := ∑ j, (w.1 j : ℂ) • p j
    have h' : ∀ b' ∈ t.baseSet, ∀ hb : b' = b, (⟨b, e v⟩ : TotalSpace (Fin (m + 1) → ℂ) E) =
        ⟨b', t.symm b' (t.continuousLinearEquivAt ℂ b ht (e v))⟩ := by
      rintro _ hb rfl
      exact congrArg (TotalSpace.mk _) (t.symm_apply_apply_mk hb (e v)).symm
    exact h' _ (manifoldChart_mem _ _ (V.chartAt b).zero_mem) (manifoldChart_zero _ _)
  · refine ((V.isChernClasses_iff_coeff fun _ => rfl).1 hc (m + 1)).trans ?_
    rw [if_pos le_rfl, Nat.sub_self, V.coeff_zero_eulerPolynomial]
    exact (singularCohomologyRingMap_of _ _ _ _).symm

variable {d} {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] [Nonempty B]
  [ChartedSpace (Fin d → ℂ) B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

omit [CompactSpace B] [Nonempty B] [ChartedSpace (Fin d → ℂ) B] in
/-- **The complex vector bundles of Mathlib** are complex vector bundles. -/
theorem isComplexOrbibundle_totalSpace {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩) :
    IsComplexOrbibundle ⟨π F V, FiberBundle.continuous_proj F V⟩ (Module.finrank ℂ F) :=
  .of_vectorBundle hV (.ofFinrankEq (by simp))

include d in
/-- **Existence and uniqueness.** A complex vector bundle over a compact manifold has exactly one
sequence of Chern classes. -/
theorem existsUnique_isChernClasses {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩) :
    ∃! c, IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (Module.finrank ℂ F) c := by
  have h0 := isComplexOrbibundle_totalSpace hV
  rcases h : Module.finrank ℂ F with _ | m
  · rw [h] at h0
    refine ⟨fun j => if j = 0 then 1 else 0, (isChernClasses_zero_iff h0).2
      ⟨if_pos rfl, fun j hj => if_neg hj.ne'⟩, fun c hc => funext fun j => ?_⟩
    obtain ⟨hc0, hc⟩ := (isChernClasses_zero_iff h0).1 hc
    split_ifs with hj
    · rw [hj, hc0]
    · exact hc j (Nat.pos_of_ne_zero hj)
  · have e := fun c => Supplements.ChernClass.isChernClasses_proj_iff (D := d) (c := c)
      (.ofFinrankEq (by simp [h]) : F ≃L[ℂ] (Fin (m + 1) → ℂ)) hV
    exact ⟨_, (e _).2 fun _ => rfl, fun c hc => funext ((e c).1 hc)⟩

include d in
/-- **The Chern classes of positive degree** are the images of the integral Chern classes. -/
theorem eq_coefficientMap_of_isChernClass {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩) {c : ℕ → ComplexCohomology B}
    (hc : IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (Module.finrank ℂ F) c) {i : ℕ}
    (hi : i ≠ 0) {a : singularCohomologyB ℤ B ℤ (2 * i)}
    (ha : ComparisonTheorems.FramingNumber.IsChernClass F V i a) : c i = ComplexCohomology.of (2 * i)
      (coefficientMap B (2 * i) (Int.castRingHom ℂ).toSemilinearMap a) :=
  Supplements.ChernClass.eq_of_isChernClass (D := d) hV hc hi ha

/-- **Grothendieck's definition agrees with that by Euler classes.** A sequence consists of the
Chern classes of a vector bundle exactly if it begins with `1` and goes on with the images of the
integral Chern classes. -/
theorem isChernClasses_iff_isChernClass (D : ℕ) (B : Type) [TopologicalSpace B] [CompactSpace B]
    [T2Space B] [Nonempty B] [ChartedSpace (Fin D → ℂ) B] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩)
    (c : ℕ → ComplexCohomology B) :
    IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (Module.finrank ℂ F) c ↔
      c 0 = 1 ∧ ∀ i ≠ 0, ∀ a, ComparisonTheorems.FramingNumber.IsChernClass F V i a →
        c i = ComplexCohomology.of (2 * i)
          (coefficientMap B (2 * i) (Int.castRingHom ℂ).toSemilinearMap a) :=
  Supplements.ChernClass.isChernClasses_iff_isChernClass D hV

/-- **The Chern classes of a trivial bundle** over a compact manifold are `1, 0, 0, …` and no
others. -/
theorem isChernClasses_trivial_iff (D : ℕ) (B : Type) [TopologicalSpace B] [CompactSpace B]
    [T2Space B] [Nonempty B] [ChartedSpace (Fin D → ℂ) B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [MulAction ℂ (TotalSpace F (Trivial B F))]
    (hs : ∀ (t : ℂ) (x : TotalSpace F (Trivial B F)), t • x = ⟨x.proj, t • x.2⟩)
    (c : ℕ → ComplexCohomology B) :
    IsChernClasses ⟨π F (Trivial B F), FiberBundle.continuous_proj F (Trivial B F)⟩
      (Module.finrank ℂ F) c ↔ c 0 = 1 ∧ ∀ j, 0 < j → c j = 0 := by
  let e := Bundle.Trivial.homeomorphProd B F
  have : ContinuousSMul ℂ (TotalSpace F (Trivial B F)) := ⟨by
    have h : Continuous fun q : ℂ × TotalSpace F (Trivial B F) =>
        e.symm ((e q.2).1, q.1 • (e q.2).2) := by fun_prop
    exact h.congr fun q => (hs q.1 q.2).symm⟩
  let L : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) := .ofFinrankEq (by simp)
  have h := isChernClasses_trivial (r := Module.finrank ℂ F)
    (p := ⟨π F (Trivial B F), FiberBundle.continuous_proj F (Trivial B F)⟩)
    (isComplexOrbibundle_totalSpace hs) (f := fun i => ⟨fun x => L (e x).2 i, by fun_prop⟩)
    (fun i a x => by rw [hs]; exact congrFun (L.map_smul a x.2) i) fun x hx => by
      have h0 : x.2 = 0 := L.map_eq_zero_iff.1 (funext hx)
      rw [hs, h0, smul_zero, ← h0]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [(existsUnique_isChernClasses (d := D) hs).unique hc h]
    exact ⟨if_pos rfl, fun j hj => if_neg hj.ne'⟩
  · convert h with j
    split_ifs with hj
    · rw [hj, hc.1]
    · exact hc.2 j (Nat.pos_of_ne_zero hj)

end Bundle

section TautologicalLine

open OnePoint Set Topology
open ComparisonTheorems.FramingNumber (sphereLine)
open Bundle hiding sphereLine

/-- **The tautological line bundle** over the Riemann sphere: the pairs of a point `x` of the sphere
and a vector on the line in `ℂ²` through `(1, x)`, or through `(0, 1)` for `x = ∞`. -/
def TautologicalLine : Type :=
  {p : OnePoint ℂ × ℂ × ℂ // (∀ x : ℂ, p.1 = x → p.2.2 = x * p.2.1) ∧ (p.1 = ∞ → p.2.1 = 0)}

/-- The multiplication of vectors by numbers. -/
local instance : MulAction ℂ (TotalSpace ℂ sphereLine.Fiber) where
  smul t x := ⟨x.proj, t • x.2⟩
  one_smul x := congrArg (TotalSpace.mk x.proj) (one_smul ℂ x.2)
  mul_smul s t x := congrArg (TotalSpace.mk x.proj) (mul_smul s t x.2)

namespace TautologicalLine

instance : TopologicalSpace TautologicalLine :=
  instTopologicalSpaceSubtype

instance : MulAction ℂ TautologicalLine where
  smul t p := ⟨(p.1.1, t • p.1.2), fun x hx => by simp [p.2.1 x hx, mul_left_comm],
    fun h => by simp [p.2.2 h]⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul ℂ p.1.2))
  mul_smul s t p := Subtype.ext (Prod.ext rfl (mul_smul s t p.1.2))

/-- The projection to the sphere. -/
def proj : C(TautologicalLine, OnePoint ℂ) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The vector over `x` with a given coordinate. -/
def vector (x : OnePoint ℂ) (v : ℂ) : TautologicalLine :=
  ⟨(x, OnePoint.elim x (0, v) fun x => (v, x * v)), fun y hy => by cases hy; rfl,
    fun hx => by cases hx; rfl⟩

/-- A vector by its coordinate in the atlas of two charts. -/
def toTotalSpace : C(TautologicalLine, TotalSpace ℂ sphereLine.Fiber) where
  toFun p := ⟨p.1.1, OnePoint.elim p.1.1 p.1.2.2 fun _ => p.1.2.1⟩
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => (FiberBundle.continuousAt_totalSpace ℂ _).2
      ⟨proj.continuous.continuousAt, ?_⟩
    obtain ⟨⟨x, v, w⟩, hp⟩ := p
    induction x using OnePoint.rec with
    | infty =>
      refine ContinuousAt.congr (f := fun q : TautologicalLine => q.1.2.2) (by fun_prop)
        (.of_forall fun ⟨⟨y, v, w⟩, hq⟩ => ?_)
      induction y using OnePoint.rec with
      | infty => exact (one_mul w).symm
      | coe y => exact hq.1 y rfl
    | coe x =>
      refine ContinuousAt.congr (f := fun q : TautologicalLine => q.1.2.1) (by fun_prop)
        (Filter.eventually_of_mem
          ((isOpen_range_coe.preimage proj.continuous).mem_nhds ⟨x, rfl⟩) ?_)
      rintro ⟨⟨_, v, w⟩, hq⟩ ⟨y, rfl⟩
      exact (one_mul v).symm

/-- The vector over a point with a given coordinate. -/
def ofTotalSpace : C(TotalSpace ℂ sphereLine.Fiber, TautologicalLine) where
  toFun p := vector p.proj p.2
  continuous_toFun := by
    refine ((FiberBundle.continuous_proj ℂ sphereLine.Fiber).prodMk
      (continuous_iff_continuousAt.2 fun p => ?_)).subtype_mk _
    have h := ((trivializationAt ℂ sphereLine.Fiber p.proj).continuousAt
      FiberBundle.mem_trivializationAt_proj_source).snd
    obtain ⟨x, v⟩ := p
    induction x using OnePoint.rec with
    | infty =>
      have h1 := (continuousOn_sphereInvCoord.continuousAt
        ((isOpen_sphereBaseSet 1).mem_nhds (infty_ne_coe 0))).comp (x := ⟨∞, v⟩)
          (FiberBundle.continuous_proj ℂ sphereLine.Fiber).continuousAt
      refine ((h1.mul h).prodMk h).congr (Filter.eventually_of_mem
        (((isOpen_sphereBaseSet 1).preimage (FiberBundle.continuous_proj ℂ _)).mem_nhds
          (infty_ne_coe 0)) ?_)
      rintro ⟨y, v⟩ hy
      induction y using OnePoint.rec with
      | infty => exact Prod.ext (zero_mul _) (one_mul (M := ℂ) v)
      | coe y =>
        have hy0 : y ≠ 0 := fun h => hy (h ▸ rfl)
        exact Prod.ext (inv_mul_cancel_left₀ hy0 v) rfl
    | coe x =>
      have h1 := ((isOpenEmbedding_coe.continuousAt_iff (g := sphereCoord) (x := x)).1
        continuousAt_id).comp (x := ⟨x, v⟩)
          (FiberBundle.continuous_proj ℂ sphereLine.Fiber).continuousAt
      refine (h.prodMk (h1.mul h)).congr (Filter.eventually_of_mem
        ((isOpen_range_coe.preimage (FiberBundle.continuous_proj ℂ _)).mem_nhds ⟨x, rfl⟩) ?_)
      rintro ⟨_, v⟩ ⟨y, rfl⟩
      exact Prod.ext (one_mul (M := ℂ) v) (congrArg (y * ·) (one_mul (M := ℂ) v))

theorem toTotalSpace_ofTotalSpace (p : TotalSpace ℂ sphereLine.Fiber) :
    toTotalSpace (ofTotalSpace p) = p := by
  obtain ⟨x, v⟩ := p
  induction x using OnePoint.rec <;> rfl

theorem ofTotalSpace_toTotalSpace (p : TautologicalLine) : ofTotalSpace (toTotalSpace p) = p := by
  obtain ⟨⟨x, v, w⟩, hp⟩ := p
  induction x using OnePoint.rec with
  | infty => exact Subtype.ext (congrArg (fun v => (∞, v, w)) (hp.2 rfl).symm)
  | coe x => exact Subtype.ext (congrArg (fun w => ((x : OnePoint ℂ), v, w)) (hp.1 x rfl).symm)

theorem toTotalSpace_smul (t : ℂ) (p : TautologicalLine) :
    toTotalSpace (t • p) = t • toTotalSpace p := by
  obtain ⟨⟨x, v, w⟩, hp⟩ := p
  induction x using OnePoint.rec <;> rfl

/-- The bundle has the same Chern classes in the atlas of two charts. -/
theorem isChernClasses_proj_iff {c : ℕ → ComplexCohomology (OnePoint ℂ)} :
    IsChernClasses proj 1 c ↔ IsChernClasses
      ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ sphereLine.Fiber⟩ 1 c := by
  have hsmul (t : ℂ) (x : TotalSpace ℂ sphereLine.Fiber) :
      ofTotalSpace (t • x) = t • ofTotalSpace x := by
    rw [← toTotalSpace_ofTotalSpace x, ← toTotalSpace_smul, ofTotalSpace_toTotalSpace,
      toTotalSpace_ofTotalSpace]
  have hid : (fun j => ComplexCohomology.pullback (.id _) (c j)) = c := funext fun j =>
    congrArg (fun f : _ →ₐ[ℂ] _ => f (c j)) (singularCohomologyRingMap_id ..)
  have hp : IsComplexOrbibundle ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ _⟩ 1 :=
    .of_vectorBundle (fun _ _ => rfl) (.ofFinrankEq (by simp))
  constructor <;> intro h
  · refine hid ▸ isChernClasses_pullback (.id (OnePoint ℂ)) ofTotalSpace hsmul (fun x hx => ?_)
      (fun _ => rfl) hp h
    rw [← hsmul] at hx
    simpa only [toTotalSpace_ofTotalSpace] using congrArg toTotalSpace hx
  · refine hid ▸ isChernClasses_pullback (.id (OnePoint ℂ)) toTotalSpace toTotalSpace_smul
      (fun x hx => ?_) (fun _ => rfl) (hp.of_homeomorph (.refl _) ⟨⟨toTotalSpace, ofTotalSpace,
        ofTotalSpace_toTotalSpace, toTotalSpace_ofTotalSpace⟩, toTotalSpace.continuous,
        ofTotalSpace.continuous⟩ toTotalSpace_smul fun _ => rfl) h
    rw [← toTotalSpace_smul] at hx
    simpa only [ofTotalSpace_toTotalSpace] using congrArg ofTotalSpace hx

end TautologicalLine

open TautologicalLine

/-- **The tautological line bundle** has Chern classes, and only one sequence of them. -/
theorem existsUnique_tautologicalLine : ∃! c, IsChernClasses TautologicalLine.proj 1 c := by
  let _ := Supplements.ChernClass.sphereCharts
  have h := existsUnique_isChernClasses (d := 1) (F := ℂ) (V := sphereLine.Fiber)
    fun _ _ => rfl
  rw [Module.finrank_self] at h
  simpa only [isChernClasses_proj_iff] using h

/-- **The first Chern class of the tautological line bundle** is minus the class of a point: it has
the value `-1` for an integral that counts the point `0`, and there is such an integral. -/
theorem integral_tautologicalLine {c : ℕ → ComplexCohomology (OnePoint ℂ)}
    (hc : IsChernClasses TautologicalLine.proj 1 c) :
    let φ (t : Metric.ball (0 : Fin 1 → ℂ) 1) : OnePoint ℂ := (t.1 0 : ℂ)
    (∃ I, CountsPoint φ 1 I) ∧ ∀ I, CountsPoint φ 1 I → I (c 1) = -1 :=
  ⟨Supplements.ChernClass.exists_countsPoint, fun _ hI =>
    Supplements.ChernClass.integral_sphereLine (fun _ _ => rfl) (isChernClasses_proj_iff.1 hc) hI⟩

end TautologicalLine

end ChernClassSanity

end
