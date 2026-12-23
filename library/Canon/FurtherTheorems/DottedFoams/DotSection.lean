/-
Sections of the real line bundles of the dots of a foam, and the cut-down moduli spaces.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebConnection

/-!
# Cutting down moduli spaces of instantons at dots

A dot `δ` on a facet of a singular surface gives a real line bundle on the space of marked bifold
connections: over a connection lie the two ways to lift its bundle to `SU(2)` on a ball around `δ`
less the surface, and the line bundle is the one of this double cover.  A section of it is a real
function of connections with such a lift that changes sign when the lift is exchanged for the
other.  The sections used are read on small regions away from the singular surface, one region for
each dot and any two of them disjoint.  The entry of the map of chains of a cobordism with `n` dots
from `x` to `y` is the number modulo two of the instantons of index `n` from `x` to `y` at which
all `n` sections vanish.

## Main definitions

* `DotSection`: sections of the line bundle of a dot.
* `DotCut`: transverse sections for the dots of a cobordism, with `DotCut.chainMap` and
  `DotCut.InducesMap`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

/-- The open set `B` is a ball around the point `δ` of the facet, which `S` cuts in a flat disc
through the centre. -/
def IsDotBall (S : Set M) (δ : M) (B : Set M) : Prop :=
  IsOpen B ∧ ∃ h : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥B,
    (h ⟨0, Metric.mem_ball_self one_pos⟩ : M) = δ ∧ ∀ z, (h z : M) ∈ S ↔ z.1 2 = 0 ∧ z.1 3 = 0

section Section

variable {A : BifoldAtlas 4 I M S}

variable (A) in
/-- A lift over `R` is determined by its restriction to `X`: two lifts of a bundle over `R` agree
if they agree over `X ∩ R`.  Two lifts differ by a class in `H¹(R; ZMod 2)`, so this says that
restriction from `H¹(R; ZMod 2)` to `H¹(X ∩ R; ZMod 2)` is injective. -/
def DeterminesLifts (X R : Set M) : Prop :=
  ∀ (P : BifoldBundle A) (L L' : SpinLift P R),
    L.IsCompatible L' (X ∩ R) (fun _ _ => 1) → L.IsCompatible L' R fun _ _ => 1

/-- Over the open set `X` the rotations `τ` of the frames carry the marked connection `c` to the
marked connection `c'`. -/
def IsIsoOver (X : Set M) (c c' : MarkedConnection A U w) (τ : FrameZeroForm A) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i ∩ A.chart i ⁻¹' X)) ∧
    (∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ X → IsRotation (τ i x) ∧
      ∀ μ, c'.form i x μ * τ i x = τ i x * c.form i x μ - pderiv μ (τ i) x) ∧
    (∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      A.chart i x ∈ X →
        c'.bundle.transition i j x y * τ i x = τ j y * c.bundle.transition i j x y) ∧
    c.spin.IsCompatible c'.spin (X ∩ (U \ (S ∪ w))) τ

/-- The marked connection `c` with its form replaced by `B`. -/
def withForm (c : MarkedConnection A U w) (B : FrameOneForm A) (hB : c.bundle.IsConnection B) :
    MarkedConnection A U w :=
  { c with form := B, isConnection := hB }

/-- A **section of the real line bundle of the dot `δ`** over the space of marked connections.  The
line bundle belongs to the double cover by the connections with a second marking, a lift to `SU(2)`
on a ball around `δ` less the singular surface: its sections are the real functions on the double
cover that change sign when the second marking is exchanged for the other one.  The section is
pulled back from the connections over the `region`, an open set away from the singular surface:
it has equal values at connections which are isomorphic there.

See more: kronheimer-mrowka-tait-colorings-instanton p.25
Convention: the region has compact closure off the singular surface, as a regular neighbourhood of loops has; injectivity on `H¹` is said with lifts; a section is smooth when it is smooth along smooth families. -/
structure DotSection (A : BifoldAtlas 4 I M S) (U w : Set M) (δ : M) where
  /-- The ball around the dot. -/
  ball : Set M
  /-- It is a ball, cut by the facet in a disc. -/
  isDotBall : IsDotBall S δ ball
  /-- The region on which the section is read. -/
  region : Set M
  /-- The region is open. -/
  isOpen_region : IsOpen region
  /-- The region is connected. -/
  isConnected_region : IsConnected region
  /-- Its closure is compact. -/
  isCompact_closure : IsCompact (closure region)
  /-- Its closure avoids the singular surface. -/
  disjoint_closure : Disjoint (closure region) S
  /-- Markings of the marked region are determined over the region. -/
  determines_marking : DeterminesLifts A region (U \ (S ∪ w))
  /-- Markings of the ball are determined over the region. -/
  determines_ball : DeterminesLifts A region (ball \ S)
  /-- The value at a marked connection with a second marking. -/
  value : ∀ c : MarkedConnection A U w, SpinLift c.bundle (ball \ S) → ℝ
  /-- It changes sign when the second marking is exchanged for the other. -/
  value_neg : ∀ (c : MarkedConnection A U w) (N N' : SpinLift c.bundle (ball \ S)),
    ¬ N.IsCompatible N' (ball \ S) (fun _ _ => 1) → value c N' = -value c N
  /-- It is pulled back from the region. -/
  value_eq : ∀ (c c' : MarkedConnection A U w) (τ : FrameZeroForm A)
    (N : SpinLift c.bundle (ball \ S)) (N' : SpinLift c'.bundle (ball \ S)),
    IsIsoOver region c c' τ → N.IsCompatible N' (region ∩ (ball \ S)) τ → value c N = value c' N'
  /-- It is smooth. -/
  contDiff_value : ∀ (c : MarkedConnection A U w) (N : SpinLift c.bundle (ball \ S)) (k : ℕ)
    (B : Coord k → FrameOneForm A) (hB : ∀ t, c.bundle.IsConnection (B t)),
    (∀ i μ, ContDiffOn ℝ ∞ (fun p : Coord k × Coord 4 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) →
      ContDiff ℝ ∞ fun t => value (withForm c (B t) (hB t)) N

/-- The connection `c` is a zero of the section. -/
def DotSection.Vanishes {δ : M} (s : DotSection A U w δ) (c : MarkedConnection A U w) : Prop :=
  ∃ N, s.value c N = 0

end Section

/-! ### Cutting down the moduli spaces of a cobordism -/

variable {S' U' w' : Set M} {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'}
  {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'}
  {π₁ : Perturbation A₃' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type}

/-- At the instanton `T`, a common zero of the sections `s i` for `i` in `J`, the moduli space is
regular and these sections are transverse: the derivatives of the sections along the solutions of
the linearised equation take all values. -/
def IsTransverseAt (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄) {δ : ι → ℝ × M}
    (s : ∀ i, DotSection X.atlas U₄ w₄ (δ i)) (J : Set ι) (T : X.Triple) : Prop :=
  X.IsRegular T ∧ ∃ N : ∀ i, SpinLift T.1.bundle ((s i).ball \ S₄), ∀ v : ι → ℝ,
    ∃ (u : FrameOneForm X.atlas) (hu : u ∈ X.variations T), X.SolvesLinearized T u 0 ∧
      ∀ i ∈ J, HasDerivAt (fun r : ℝ => (s i).value (withForm T.1 (T.1.form + r • u)
        (GaugeAnalysis.isConnection_add T.1.isConnection (GaugeAnalysis.isOneForm_smul r hu.1))) (N i))
          (v i) 0

/-- Sections of the line bundles of the dots `δ i` on the cobordism `X` that cut down its moduli
spaces: each is read on its own region inside the compact part, the regions have disjoint closures,
and the spaces of instantons at which some of the sections vanish are cut out transversely as long
as their expected dimension is at most one.

See more: kronheimer-mrowka-tait-colorings-instanton p.25
Convention: the page asks transversality of all intersections; only those of expected dimension at most one are used for the map of chains and its being a chain map, as for dotless cobordisms. -/
structure DotCut [Finite ι] (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄) (δ : ι → ℝ × M) where
  /-- The sections. -/
  dotSection : ∀ i, DotSection X.atlas U₄ w₄ (δ i)
  /-- The regions lie inside the compact part. -/
  region_inner : ∀ i, ∀ p ∈ closure (dotSection i).region, 0 < p.1 ∧ p.1 < 1
  /-- The regions of different dots are disjoint. -/
  disjoint_region : Pairwise fun i j =>
    Disjoint (closure (dotSection i).region) (closure (dotSection j).region)
  /-- Intersections of expected dimension at most one are transverse. -/
  isTransverseAt : ∀ T : X.Triple, X.IsInstanton T → ∀ J : Set ι,
    (∀ i ∈ J, (dotSection i).Vanishes T.1) →
      RegularUpTo J.ncard.succ (X.HasIndex T) (IsTransverseAt X dotSection J T)

namespace DotCut

variable {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  [Finite ι] {δ : ι → ℝ × M} (D : DotCut X δ)

/-- The instantons from the class `x` to the class `y` whose index is the number of dots and at
which all sections vanish. -/
def CutInstanton (x : a.CriticalClass) (y : b.CriticalClass) : Type _ :=
  {T : X.Triple // ∃ h : X.IsInstanton T, X.HasIndex T (Nat.card ι) ∧
    (∀ i, (D.dotSection i).Vanishes T.1) ∧
      Quot.mk _ ⟨T.2.1, h.1⟩ = x ∧ Quot.mk _ ⟨T.2.2, h.2.1⟩ = y}

/-- The moduli space from `x` to `y` cut down at all dots: the instantons above up to isomorphism
of marked connections. -/
def CutModuliSpace (x : a.CriticalClass) (y : b.CriticalClass) : Type _ :=
  Quot fun T T' : D.CutInstanton x y => ∃ τ, T.1.1.IsIso T'.1.1 τ

/-- The map of chains of a cobordism with dots: its entry from `x` to `y` is the number modulo two
of the points of the moduli space cut down at all dots.

See more: kronheimer-mrowka-tait-colorings-instanton p.25
Convention: as for cobordisms without dots an infinite count is zero, and so is the image of a generator with infinitely many non-zero entries; good data on a compact bifold cobordism meet neither default. -/
def chainMap : a.Chain →ₗ[ZMod 2] b.Chain :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y, Finsupp.single y ((Nat.card (D.CutModuliSpace x y) : ℕ) : ZMod 2)

/-- The linear map `f` is the **map on homology** of the cobordism with dots: it takes the class of
a cycle to the class of the image of the cycle under the map of chains.

See more: kronheimer-mrowka-tait-colorings-instanton p.25 -/
def InducesMap (f : a.homology →ₗ[ZMod 2] b.homology) : Prop :=
  ∀ x y, f x = y ↔ ∃ (z : a.cycles) (z' : b.cycles), D.chainMap z = z' ∧
    Submodule.Quotient.mk z = x ∧ Submodule.Quotient.mk z' = y

end DotCut

end FurtherTheorems.DottedFoams
