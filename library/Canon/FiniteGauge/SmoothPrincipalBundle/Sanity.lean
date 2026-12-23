/-
Tests for principal bundles with finite structure group over smooth manifolds.
-/
import Canon.FiniteGauge.SmoothPrincipalBundle
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.FiniteGauge.SmoothBundleExamples
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Module.PUnit
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Tests for `FiniteGauge.IsSmoothPrincipalBundle`

* General properties: the projection is the quotient by a free, properly discontinuous action
  (Mathlib's `IsQuotientCoveringMap`), so a covering map; it identifies the orbit space with the
  base; the group acts simply transitively on each fibre, which has as many points as the group;
  each group element acts by a diffeomorphism, and these diffeomorphisms exchange any two points
  of a fibre, so the covering is regular.
* For the trivial group the bundles are the diffeomorphisms onto the base.
* Comparison with `FiniteGauge.PrincipalBundleB`, the topological principal bundles: a smooth
  bundle is one, and a topological bundle whose total space is a manifold is smooth exactly when
  its projection is a local diffeomorphism.
* Examples: the trivial bundle `M × Γ` over any manifold `M`; the orbit projection of a free
  action of a finite group by smooth maps on a Hausdorff, locally compact manifold; the sphere
  over real projective space, which has no continuous section when its dimension is positive.
* Non-examples: an action that is not free; a projection that is not onto; fibres that are
  larger or smaller than the orbits; a smooth bijection that is not a local diffeomorphism; a
  free action with the right orbits whose elements do not act continuously; a projection that is
  injective although the group is not trivial.
-/

namespace FiniteGauge

universe u v

namespace IsSmoothPrincipalBundle

open scoped Manifold ContDiff
open MulOpposite Topology

/-- The opposite of a finite group is finite. -/
local instance finite_mulOpposite {Γ : Type*} [Finite Γ] : Finite Γᵐᵒᵖ :=
  Finite.of_equiv Γ opEquiv

section General

variable {Γ : Type*} [Group Γ] [Finite Γ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  [MulAction Γᵐᵒᵖ P] {π : P → M}

/-- The projection of a principal bundle is the quotient by a free, properly discontinuous
action, in the sense of Mathlib: every point of the total space has a neighbourhood that meets
none of its translates by elements other than `1`. -/
theorem isQuotientCoveringMap (h : IsSmoothPrincipalBundle Γ I I' π) :
    IsQuotientCoveringMap π Γᵐᵒᵖ where
  toIsQuotientMap := h.isLocalDiffeomorph.isOpenMap.isQuotientMap
    h.isLocalDiffeomorph.contMDiff.continuous h.surjective
  continuous_const_smul := fun g => (h.contMDiff_smul g).continuous
  apply_eq_iff_mem_orbit := h.apply_eq_iff_mem_orbit _ _
  disjoint := fun e => by
    obtain ⟨Φ, hΦ, hΦeq⟩ := h.isLocalDiffeomorph e
    refine ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun g hg => ?_⟩
    obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hg
    have h1 : π (g • x) = π x := (h.apply_eq_iff_mem_orbit _ _).mpr ⟨g, rfl⟩
    have h2 : g • x = x := Φ.injOn hy hx (by rw [← hΦeq hy, ← hΦeq hx, h1])
    exact h.eq_one_of_smul_eq g x h2

/-- The projection of a principal bundle is a covering map. -/
theorem isCoveringMap (h : IsSmoothPrincipalBundle Γ I I' π) : IsCoveringMap π :=
  h.isQuotientCoveringMap.isCoveringMap

/-- The projection of a principal bundle is smooth. -/
theorem contMDiff (h : IsSmoothPrincipalBundle Γ I I' π) : ContMDiff I' I ∞ π :=
  h.isLocalDiffeomorph.contMDiff

/-- The projection is constant on the orbits of the group. -/
theorem apply_smul (h : IsSmoothPrincipalBundle Γ I I' π) (g : Γᵐᵒᵖ) (p : P) :
    π (g • p) = π p :=
  (h.apply_eq_iff_mem_orbit _ _).mpr ⟨g, rfl⟩

/-- The group acts simply transitively on each fibre. -/
theorem existsUnique_smul_eq (h : IsSmoothPrincipalBundle Γ I I' π) {p q : P}
    (hpq : π p = π q) : ∃! g : Γᵐᵒᵖ, g • p = q := by
  obtain ⟨g, hg⟩ := (h.apply_eq_iff_mem_orbit _ _).mp hpq.symm
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have h1 : (g⁻¹ * g') • p = p := by rw [mul_smul, hg', ← hg, inv_smul_smul]
  exact (inv_mul_eq_one.mp (h.eq_one_of_smul_eq _ _ h1)).symm

/-- Every fibre of a principal `Γ`-bundle has as many points as `Γ`: the covering is finite,
with as many sheets as the group has elements. -/
theorem card_fiber (h : IsSmoothPrincipalBundle Γ I I' π) (x : M) :
    Nat.card (π ⁻¹' {x}) = Nat.card Γ := by
  obtain ⟨p, hp⟩ := h.surjective x
  exact (Nat.card_congr (h.isQuotientCoveringMap.fiberEquivGroup ⟨p, hp⟩)).trans
    (Nat.card_congr opEquiv.symm)

/-- Each element of the group acts on the total space by a diffeomorphism. -/
theorem exists_diffeomorph_eq_smul (h : IsSmoothPrincipalBundle Γ I I' π) (g : Γᵐᵒᵖ) :
    ∃ φ : P ≃ₘ^∞⟮I', I'⟯ P, ∀ p, φ p = g • p :=
  ⟨{ toEquiv := MulAction.toPerm g
     contMDiff_toFun := h.contMDiff_smul g
     contMDiff_invFun := h.contMDiff_smul g⁻¹ }, fun _ => rfl⟩

/-- The covering is regular: any two points of one fibre are exchanged by a diffeomorphism of
the total space over the base. -/
theorem exists_diffeomorph_apply_eq (h : IsSmoothPrincipalBundle Γ I I' π) {p q : P}
    (hpq : π p = π q) : ∃ φ : P ≃ₘ^∞⟮I', I'⟯ P, (∀ e, π (φ e) = π e) ∧ φ p = q := by
  obtain ⟨g, hg, -⟩ := h.existsUnique_smul_eq hpq
  obtain ⟨φ, hφ⟩ := h.exists_diffeomorph_eq_smul g
  exact ⟨φ, fun e => by rw [hφ, h.apply_smul], by rw [hφ, hg]⟩

/-- The projection identifies the orbit space of the total space with the base. -/
theorem exists_homeomorph_orbitRelQuotient (h : IsSmoothPrincipalBundle Γ I I' π) :
    ∃ e : MulAction.orbitRel.Quotient Γᵐᵒᵖ P ≃ₜ M,
      ∀ p : P, e (Quotient.mk (MulAction.orbitRel Γᵐᵒᵖ P) p) = π p := by
  have key : ∀ s : Setoid P, s = Setoid.ker π →
      ∃ e : Quotient s ≃ₜ M, ∀ p : P, e (Quotient.mk s p) = π p := by
    rintro s rfl
    exact ⟨(IsQuotientMap.homeomorph (f := (⟨π, h.contMDiff.continuous⟩ : C(P, M)))
      h.isQuotientCoveringMap.toIsQuotientMap), fun p => rfl⟩
  refine key _ (Setoid.ext fun p q => ?_)
  rw [MulAction.orbitRel_apply, Setoid.ker_def]
  exact ((h.apply_eq_iff_mem_orbit p q).symm)

/-- Non-example: over a non-empty base and for a non-trivial group, the projection of a
principal bundle is never injective. So a diffeomorphism onto the base, with any action of a
non-trivial group, is not a principal bundle. -/
theorem not_injective [Nontrivial Γ] [Nonempty M] (h : IsSmoothPrincipalBundle Γ I I' π) :
    ¬ Function.Injective π := by
  intro hinj
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : Nat.card (π ⁻¹' {x}) ≤ 1 := by
    have : Subsingleton (π ⁻¹' {x}) := ⟨fun a b => Subtype.ext (hinj (a.2.trans b.2.symm))⟩
    exact Finite.card_le_one_iff_subsingleton.mpr this
  rw [h.card_fiber x] at h1
  exact absurd h1 (not_le.mpr Finite.one_lt_card)

/-- For the trivial group, the principal bundles are the bijective local diffeomorphisms onto
the base. -/
theorem iff_bijective_of_subsingleton [Subsingleton Γ] :
    IsSmoothPrincipalBundle Γ I I' π ↔ Function.Bijective π ∧ IsLocalDiffeomorph I' I ∞ π := by
  have hone : ∀ g : Γᵐᵒᵖ, g = 1 := fun g => unop_injective (Subsingleton.elim _ _)
  constructor
  · intro h
    refine ⟨⟨fun p q hpq => ?_, h.surjective⟩, h.isLocalDiffeomorph⟩
    obtain ⟨g, hg⟩ := (h.apply_eq_iff_mem_orbit _ _).mp hpq
    change g • q = p at hg
    rw [← hg, hone g, one_smul]
  · rintro ⟨hbij, hloc⟩
    refine ⟨fun g => ?_, fun g _ _ => hone g, hbij.2, hloc, fun p q => ⟨fun hpq => ?_, ?_⟩⟩
    · have : (fun p : P => g • p) = id := funext fun p => by rw [hone g, one_smul, id]
      rw [this]
      exact contMDiff_id
    · exact ⟨1, (one_smul _ q).trans (hbij.1 hpq).symm⟩
    · rintro ⟨g, rfl⟩
      change π (g • q) = π q
      rw [hone g, one_smul]

end General

section Topological

variable {Γ : Type v} [Group Γ] [Finite Γ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Forgetting the smooth structures: a smooth principal bundle gives a topological principal
bundle `FiniteGauge.PrincipalBundleB` with the same total space, action and projection. -/
def toPrincipalBundleB {P : Type (max u v)} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold I' ∞ P] [MulAction Γᵐᵒᵖ P] {π : P → M} (h : IsSmoothPrincipalBundle Γ I I' π) :
    PrincipalBundleB Γ M where
  TotalSpace := P
  proj := π
  isQuotientCoveringMap := h.isQuotientCoveringMap

/-- The topological bundle under a smooth bundle has the same projection. -/
theorem toPrincipalBundleB_proj {P : Type (max u v)} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold I' ∞ P] [MulAction Γᵐᵒᵖ P] {π : P → M} (h : IsSmoothPrincipalBundle Γ I I' π) :
    h.toPrincipalBundleB.proj = π :=
  rfl

/-- A topological principal bundle over a manifold whose total space is a manifold is a smooth
principal bundle exactly when its projection is a local diffeomorphism: the group then acts by
smooth maps, each of them being near any point the projection followed by a local inverse of
the projection. -/
theorem _root_.FiniteGauge.PrincipalBundleB.isSmoothPrincipalBundle_iff (B : PrincipalBundleB Γ M)
    [ChartedSpace H' B.TotalSpace] [IsManifold I' ∞ B.TotalSpace] :
    IsSmoothPrincipalBundle Γ I I' B.proj ↔ IsLocalDiffeomorph I' I ∞ B.proj := by
  refine ⟨fun h => h.isLocalDiffeomorph, fun hloc => ?_⟩
  have hB := B.isQuotientCoveringMap
  have hcont := hB.toContinuousConstSMul
  refine ⟨fun g p => ?_, fun g p hg => hB.eq_one_of_smul_eq hg, hB.surjective, hloc,
    fun p q => hB.apply_eq_iff_mem_orbit⟩
  obtain ⟨Φ, hΦ, hΦeq⟩ := hloc (g • p)
  have hnear : ∀ᶠ e in 𝓝 p, g • e ∈ Φ.source :=
    (continuous_const_smul g).continuousAt (Φ.open_source.mem_nhds hΦ)
  have hproj : ∀ e, g • e ∈ Φ.source → Φ (g • e) = B.proj e := fun e he =>
    (hΦeq he).symm.trans (hB.map_smul g)
  have heq : (fun e : B.TotalSpace => g • e) =ᶠ[𝓝 p] fun e => Φ.symm (B.proj e) := by
    filter_upwards [hnear] with e he
    rw [← hproj e he]
    exact (Φ.left_inv he).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have h2 : ContMDiffAt I I' ∞ Φ.symm (B.proj p) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hproj p hΦ ▸ Φ.map_source hΦ))
  exact h2.comp p (hloc.contMDiff p)

end Topological

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

attribute [local instance] ChartedSpace.ofDiscreteTopology IsManifold.of_discreteTopology
  IsQuotientCoveringMap.prodRightMulAction

/-- Example: the trivial bundle. Over any manifold `M` and for any finite group `Γ`, regarded as
a discrete manifold of dimension zero, the first projection of `M × Γ` is a principal bundle for
the action of `Γ` by right multiplication on the second factor. -/
theorem fst_prod (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (Γ : Type*) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] :
    IsSmoothPrincipalBundle Γ I (I.prod 𝓘(ℝ, PUnit.{1})) (Prod.fst : M × Γ → M) where
  contMDiff_smul := fun g => contMDiff_fst.prodMk
    ((contMDiff_of_discreteTopology (f := fun h : Γ => h * g.unop)).comp contMDiff_snd)
  eq_one_of_smul_eq := fun g p hg => by
    have h2 : p.2 * g.unop = p.2 := congrArg Prod.snd hg
    exact unop_injective (mul_eq_left.mp h2)
  surjective := fun x => ⟨(x, 1), rfl⟩
  isLocalDiffeomorph := isLocalDiffeomorph_fst_of_discreteTopology I 𝓘(ℝ, PUnit.{1}) ∞
  apply_eq_iff_mem_orbit := fun p q => by
    constructor
    · intro hpq
      refine ⟨op (q.2⁻¹ * p.2), Prod.ext hpq.symm ?_⟩
      change q.2 * (q.2⁻¹ * p.2) = p.2
      rw [mul_inv_cancel_left]
    · rintro ⟨g, rfl⟩
      rfl

/-- In the trivial bundle the group acts by right multiplication on the second factor. -/
theorem smul_prod (M : Type*) (Γ : Type*) [Group Γ] (g : Γ) (p : M × Γ) :
    op g • p = (p.1, p.2 * g) :=
  rfl

end Examples

section Quotient

variable {Γ : Type*} [Group Γ] [Finite Γ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (P : Type*) [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [MulAction Γᵐᵒᵖ P]

/-- Example, the source's form of the notion: when a finite group acts freely from the right by
smooth maps on a Hausdorff, locally compact manifold `P`, the orbit space is a smooth manifold
and the orbit projection is a principal bundle over it. -/
theorem quotientMk [T2Space P] [LocallyCompactSpace P] [ContinuousConstSMul Γᵐᵒᵖ P]
    [IsCancelSMul Γᵐᵒᵖ P] (hsmul : ∀ g : Γᵐᵒᵖ, ContMDiff I I ∞ fun p : P => g • p) :
    ∃ _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γᵐᵒᵖ P),
      IsSmoothPrincipalBundle Γ I I
        (Quotient.mk (MulAction.orbitRel Γᵐᵒᵖ P) : P → MulAction.orbitRel.Quotient Γᵐᵒᵖ P) :=
  ⟨MulAction.isManifold_orbitRelQuotient hsmul,
    @IsSmoothPrincipalBundle.mk Γ _ _ E _ _ H _ I E _ _ H _ I _ _ _
      (MulAction.isManifold_orbitRelQuotient hsmul) P _ _ _ _ _ hsmul
      (fun g p hg => IsCancelSMul.right_cancel g 1 p (by rw [hg, one_smul]))
      Quotient.mk_surjective (MulAction.isLocalDiffeomorph_quotientMk hsmul)
      (fun _ _ => Quotient.eq'')⟩

/-- Example: the sphere of dimension `n` over real projective space. The group with two elements
acts on the sphere through the antipodal map; the orbit space is a smooth manifold and the orbit
projection is a principal bundle. -/
theorem antipodalSphere (n : ℕ) :
    ∃ _ : IsManifold (𝓡 n) ∞
        (MulAction.orbitRel.Quotient (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n)),
      IsSmoothPrincipalBundle (Multiplicative (ZMod 2)) (𝓡 n) (𝓡 n)
        (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n))) :=
  quotientMk (𝓡 n) (AntipodalSphere n) (AntipodalSphere.contMDiff_smul n)

/-- In this bundle a point of the sphere and its antipode have the same image. -/
theorem antipodalSphere_mk_antipode (n : ℕ) (x : AntipodalSphere n) :
    Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n))
        (AntipodalSphere.antipode n x) =
      Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n)) x :=
  Quotient.sound ⟨op (Multiplicative.ofAdd 1), AntipodalSphere.generator_smul n x⟩

end Quotient

section Section

variable {Γ : Type*} [Group Γ] [Finite Γ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  [MulAction Γᵐᵒᵖ P] {π : P → M}

/-- A principal bundle for a non-trivial group whose total space is connected and Hausdorff has
no continuous section; in particular it is not the trivial bundle, whose projection has the
section `x ↦ (x, 1)`. -/
theorem not_exists_continuous_section [Nontrivial Γ] [T2Space P] [ConnectedSpace P]
    (h : IsSmoothPrincipalBundle Γ I I' π) :
    ¬ ∃ s : M → P, Continuous s ∧ ∀ x, π (s x) = x := by
  rintro ⟨s, hs, hsx⟩
  have hπ : Continuous π := h.contMDiff.continuous
  have hclosed : ∀ g : Γᵐᵒᵖ, IsClosed {p : P | g • s (π p) = p} := fun g =>
    isClosed_eq ((h.contMDiff_smul g).continuous.comp (hs.comp hπ)) continuous_id
  have hcover : ∀ p : P, ∃ g : Γᵐᵒᵖ, g • s (π p) = p := fun p =>
    (h.apply_eq_iff_mem_orbit p (s (π p))).mp (hsx (π p)).symm
  have hcompl : {p : P | (1 : Γᵐᵒᵖ) • s (π p) = p}ᶜ =
      ⋃ g ∈ {g : Γᵐᵒᵖ | g ≠ 1}, {p : P | g • s (π p) = p} := by
    ext p
    rw [Set.mem_iUnion₂]
    constructor
    · intro hp
      obtain ⟨g, hg⟩ := hcover p
      exact ⟨g, fun h1 => hp (h1 ▸ hg), hg⟩
    · rintro ⟨g, hg1, hg⟩ hp
      have hg' : g • s (π p) = p := hg
      have hp' : (1 : Γᵐᵒᵖ) • s (π p) = p := hp
      exact hg1 (h.eq_one_of_smul_eq g (s (π p)) (hg'.trans (hp'.symm.trans (one_smul _ _))))
  have hopen : IsOpen {p : P | (1 : Γᵐᵒᵖ) • s (π p) = p} := by
    rw [← isClosed_compl_iff, hcompl]
    exact (Set.toFinite _).isClosed_biUnion fun g _ => hclosed g
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  have huniv : {p : P | (1 : Γᵐᵒᵖ) • s (π p) = p} = Set.univ :=
    (isClopen_iff.mp ⟨hclosed 1, hopen⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨s (π p₀), by
        change (1 : Γᵐᵒᵖ) • s (π (s (π p₀))) = s (π p₀)
        rw [hsx, one_smul]⟩)
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have hmem : op g • s (π p₀) ∈ {p : P | (1 : Γᵐᵒᵖ) • s (π p) = p} := huniv ▸ Set.mem_univ _
  have h2 : s (π p₀) = op g • s (π p₀) := by
    have h3 : (1 : Γᵐᵒᵖ) • s (π (op g • s (π p₀))) = op g • s (π p₀) := hmem
    rwa [one_smul, h.apply_smul, hsx] at h3
  exact hg (op_injective (h.eq_one_of_smul_eq (op g) _ h2.symm))

/-- The sphere of positive dimension over real projective space is not a trivial bundle: its
projection has no continuous section. -/
theorem antipodalSphere_not_exists_continuous_section (n : ℕ) :
    ¬ ∃ s : MulAction.orbitRel.Quotient (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere (n + 1)) →
        AntipodalSphere (n + 1),
      Continuous s ∧ ∀ x, Quotient.mk _ (s x) = x := by
  obtain ⟨_, h⟩ := antipodalSphere (n + 1)
  exact h.not_exists_continuous_section

end Section

section NonExamples

attribute [local instance] ChartedSpace.ofDiscreteTopology IsManifold.of_discreteTopology

/-- Non-example: the group with two elements acting trivially on a point, over a point. The
action is not free. -/
theorem not_isSmoothPrincipalBundle_id_punit :
    ¬ IsSmoothPrincipalBundle (Multiplicative (ZMod 2)) 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1})
      (id : PUnit.{1} → PUnit.{1}) := by
  intro h
  have h1 := h.eq_one_of_smul_eq (op (Multiplicative.ofAdd (1 : ZMod 2))) PUnit.unit rfl
  exact absurd (congrArg (fun g => Multiplicative.toAdd (unop g)) h1) (by decide)

/-- Non-example: the inclusion of a point into a space with two points, for the trivial group.
The projection is not onto. -/
theorem not_isSmoothPrincipalBundle_inl :
    ¬ IsSmoothPrincipalBundle Unit 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1})
      (Sum.inl : PUnit.{1} → PUnit.{1} ⊕ PUnit.{1}) := by
  intro h
  obtain ⟨p, hp⟩ := h.surjective (Sum.inr PUnit.unit)
  exact Sum.inl_ne_inr hp

/-- Non-example: the map of a space with two points onto a point, for the trivial group. The
fibre is larger than an orbit. -/
theorem not_isSmoothPrincipalBundle_const :
    ¬ IsSmoothPrincipalBundle Unit 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1})
      (fun _ : PUnit.{1} ⊕ PUnit.{1} => PUnit.unit.{1}) := by
  intro h
  obtain ⟨g, hg⟩ := (h.apply_eq_iff_mem_orbit (Sum.inl PUnit.unit) (Sum.inr PUnit.unit)).mp rfl
  exact Sum.inr_ne_inl hg

/-- Non-example: the identity map of the group with two elements, acting on itself by right
translations. The orbit is larger than a fibre. -/
theorem not_isSmoothPrincipalBundle_id_group :
    ¬ IsSmoothPrincipalBundle (Multiplicative (ZMod 2)) 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1})
      (id : Multiplicative (ZMod 2) → Multiplicative (ZMod 2)) := by
  intro h
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) = (1 : Multiplicative (ZMod 2)) :=
    (h.apply_eq_iff_mem_orbit _ _).mpr ⟨op (Multiplicative.ofAdd (1 : ZMod 2)), one_mul _⟩
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Non-example: the group with two elements exchanging two points and fixing a third one, over
a space with two points. No group element other than `1` acts trivially, and the fibres are the
orbits, but the action is not free. -/
theorem not_isSmoothPrincipalBundle_sum_map :
    ¬ IsSmoothPrincipalBundle (Multiplicative (ZMod 2)) 𝓘(ℝ, PUnit.{1}) 𝓘(ℝ, PUnit.{1})
      (Sum.map (fun _ : Multiplicative (ZMod 2) => PUnit.unit.{1}) id :
        Multiplicative (ZMod 2) ⊕ PUnit.{1} → PUnit.{1} ⊕ PUnit.{1}) := by
  intro h
  have h1 := h.eq_one_of_smul_eq (op (Multiplicative.ofAdd (1 : ZMod 2)))
    (Sum.inr PUnit.unit) rfl
  exact absurd (congrArg (fun g => Multiplicative.toAdd (unop g)) h1) (by decide)

/-- Non-example: the identity map from the real line with the discrete topology to the real
line, for the trivial group. It is smooth, bijective, and its fibres are the orbits, but it is
not a local diffeomorphism, since it is not open. -/
theorem not_isSmoothPrincipalBundle_discreteLine :
    ¬ IsSmoothPrincipalBundle Unit 𝓘(ℝ, ℝ) 𝓘(ℝ, PUnit.{1}) DiscreteLine.toReal := fun h =>
  DiscreteLine.not_isOpenMap_toReal h.isLocalDiffeomorph.isOpenMap

/-- Non-example: three copies of the real line over the line, the group with three elements
permuting the copies cyclically in one direction over the negative numbers and in the other
direction elsewhere. The action is free, the projection is a surjective local diffeomorphism
and its fibres are the orbits, but the generator does not act continuously. -/
theorem not_isSmoothPrincipalBundle_twistedLine :
    ¬ IsSmoothPrincipalBundle (Multiplicative (ZMod 3)) 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PUnit.{1})) TwistedLine.proj := fun h =>
  TwistedLine.not_continuous_smul (h.contMDiff_smul _).continuous

end NonExamples

end IsSmoothPrincipalBundle

end FiniteGauge
