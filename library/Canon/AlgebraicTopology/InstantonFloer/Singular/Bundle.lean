import Canon.Topology.Covering.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Double covers of a surface and singular connections

Let `p : E → S` be a double cover of a subset `S` of a space `X`. The file defines the local model
of a connection that is singular along a surface, the space in which `S` is replaced by `E`, which
need not be a Hausdorff space, and the space in which a tubular neighbourhood of `S` is replaced by
its pullback to `E`.
-/

open AlgebraicTopology CategoryTheory
open scoped ContDiff

/-- The derivative of the polar angle at `z = x + i y`: it takes the vector `v` to
`(x Im v - y Re v) / |z|²`. At `z = 0` it is zero. -/
noncomputable def Complex.angularForm (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (z.re / Complex.normSq z) • Complex.imCLM - (z.im / Complex.normSq z) • Complex.reCLM

namespace InstantonFloer

/-- The diagonal matrix with the entries `i` and `-i`. -/
def diagI : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]

/-- The form `α dθ` on `ℂ × ℂ` with values in the multiples of `diag (i, -i)`, where `θ` is the
polar angle of the second coordinate. -/
noncomputable def localModelConnection (α : ℝ) (q : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ((Complex.angularForm q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (α • diagI)

/-- Where the second coordinate is not zero, the form `A` on `ℂ × ℂ` is `(a + dθ / 4) diag (i, -i)`,
for the polar angle `θ` of the second coordinate and a real form `a` that is smooth on all of
`ℂ × ℂ`. -/
def IsModelSingularConnection (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ a : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ a ∧
    ∀ q : ℂ × ℂ, q.2 ≠ 0 → A q = (a q).smulRight diagI + localModelConnection (1 / 4) q

/-- The singular homology of `Y` in degree `n` with coefficients in `R`. -/
noncomputable abbrev homologyOf (R : Type) [CommRing R] (n : ℕ) (Y : TopCat.{0}) : ModuleCat R :=
  ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj Y

end InstantonFloer

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- The space `X` with the points of `E` in place of those of `S`, for a map `p` from `E` to `S`.
Its points are the points of `X` outside `S` and all points of `E`. -/
structure NonHausdorffDouble (S : Set X) (p : E → S) where
  /-- The point, as one of `X` or of `E`. -/
  toSum : X ⊕ E
  not_mem : ∀ x, toSum = Sum.inl x → x ∉ S

namespace NonHausdorffDouble

variable {S : Set X} {p : E → S}

instance : TopologicalSpace (NonHausdorffDouble S p) := .generateFrom
  {O | ∃ U V, IsOpen U ∧ IsOpen V ∧ p '' V = Subtype.val ⁻¹' U ∧
    O = {q | Sum.elim (· ∈ U) (· ∈ V) q.toSum}}

/-- The map to `X` that is `p` on `E`. -/
def proj (q : NonHausdorffDouble S p) : X := Sum.elim id (fun e => (p e : X)) q.toSum

/-- The map from `X` that is `s` on `S` and takes each other point to itself. -/
noncomputable def ofSection (s : S → E) (x : X) : NonHausdorffDouble S p := by
  classical
  exact if h : x ∈ S then ⟨Sum.inr (s ⟨x, h⟩), fun _ hy => absurd hy Sum.inr_ne_inl⟩
    else ⟨Sum.inl x, fun _ hy => Sum.inl_injective hy ▸ h⟩

theorem continuous_ofSection {s : S → E} (hS : IsClosed S) (hsc : Continuous s)
    (hps : ∀ b, p (s b) = b) : Continuous (ofSection (p := p) s) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  obtain ⟨W, hW, hWs⟩ := isOpen_induced_iff.1 (hV.preimage hsc)
  suffices h : ofSection (p := p) s ⁻¹' {q | Sum.elim (· ∈ U) (· ∈ V) q.toSum} =
      (U ∩ Sᶜ) ∪ (U ∩ W) from h ▸ (hU.inter hS.isOpen_compl).union (hU.inter hW)
  ext x
  by_cases hx : x ∈ S
  · have key : s ⟨x, hx⟩ ∈ V ↔ x ∈ W := by
      rw [← Set.mem_preimage (f := s), ← hWs]; rfl
    have hxU : s ⟨x, hx⟩ ∈ V → x ∈ U := fun h => by
      have : (⟨x, hx⟩ : S) ∈ Subtype.val ⁻¹' U := hpV ▸ ⟨_, h, hps _⟩
      exact this
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ofSection, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, hx, not_true_eq_false, and_false, false_or]
    exact ⟨fun h => ⟨hxU h, key.1 h⟩, fun h => key.2 h.2⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, ofSection, Set.mem_union,
      Set.mem_inter_iff, Set.mem_compl_iff, hx, not_false_eq_true, and_true, dite_false,
      Sum.elim_inl]
    exact ⟨Or.inl, fun h => h.elim id And.left⟩

/-- The image of a homology class of `X` in degree four under the map that a continuous section `s`
of `p` gives. -/
noncomputable def plusFundamentalClass {s : S → E} (hS : IsClosed S) (hsc : Continuous s)
    (hps : ∀ b, p (s b) = b) (fX : InstantonFloer.homologyOf ℤ 4 (TopCat.of X)) :
    InstantonFloer.homologyOf ℤ 4 (TopCat.of (NonHausdorffDouble S p)) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom ⟨_, continuous_ofSection hS hsc hps⟩)).hom fX

end NonHausdorffDouble

namespace InstantonFloer

/-- A **closed tubular neighbourhood** of a subset `S` of codimension two: a closed neighbourhood of
`S` in `X` that is a disc bundle over `S`, with a retraction to `S` as its projection.  Near each
point of `S` it is the product of an open part of `S` with the closed unit disc of `ℂ`, in which `S`
is the zero section and the interior of the neighbourhood consists of the open discs.  It lies in an
open set that is a bundle of planes over `S`, as the part at distance at most one from `S`.

Convention: the disc bundle is topological; `S` may be any subset of a space that has one. -/
structure TubularNbhd (S : Set X) where
  /-- The neighbourhood. -/
  carrier : Set X
  isClosed_carrier : IsClosed carrier
  subset_interior : S ⊆ interior carrier
  /-- The projection of the disc bundle. -/
  retract : carrier → S
  continuous_retract : Continuous retract
  retract_coe : ∀ x : S, retract ⟨x, interior_subset (subset_interior x.2)⟩ = x
  isDiscBundle : ∀ x : S, ∃ e : Bundle.Trivialization (Metric.closedBall (0 : ℂ) 1) retract,
    x ∈ e.baseSet ∧ ∀ y ∈ e.source, ((y : X) ∈ S ↔ ((e y).2 : ℂ) = 0) ∧
      ((y : X) ∈ interior carrier ↔ ‖((e y).2 : ℂ)‖ < 1)
  /-- The neighbourhood is the closed unit disc bundle of a plane bundle on an open set `T`, whose
  projection extends the retraction. -/
  exists_planeBundle : ∃ (T : Set X) (π : T → S) (h : carrier ⊆ T), IsOpen T ∧
    (∀ y : carrier, π ⟨y, h y.2⟩ = retract y) ∧
    ∀ x : S, ∃ e : Bundle.Trivialization ℂ π, x ∈ e.baseSet ∧ ∀ y ∈ e.source,
      ((y : X) ∈ S ↔ (e y).2 = 0) ∧ ((y : X) ∈ carrier ↔ ‖(e y).2‖ ≤ 1)

variable {S : Set X} (N : TubularNbhd S) (p : E → S)

/-- The pullback to `E` of the tubular neighbourhood `N`, a disc bundle over `S`. -/
abbrev DiskPullback := {q : E × N.carrier // p q.1 = N.retract q.2}

/-- A point of the pullback of `N` is related to its image in `X` if that lies outside the interior
of `N`. -/
def HausdorffDouble.Rel :
    DiskPullback N p ⊕ ↥(interior N.carrier)ᶜ → DiskPullback N p ⊕ ↥(interior N.carrier)ᶜ → Prop
  | .inl n, .inr x => (n.1.2 : X) = x
  | _, _ => False

/-- The space `X` with the pullback to `E` in place of the tubular neighbourhood `N` of `S`: the
pullback and the complement of the interior of `N`, glued along the map from the boundary of the
pullback to that of `N`. -/
abbrev HausdorffDouble := Quot (HausdorffDouble.Rel N p)

/-- A continuous section of `p` over an open and closed subset of `S` such that `p` has no
continuous section over the connected component of any other point. -/
structure CoverTrivialization where
  /-- The open and closed subset. -/
  domain : Set S
  isClopen_domain : IsClopen domain
  /-- The section. -/
  sec : domain → E
  continuous_sec : Continuous sec
  sec_spec : ∀ b, p (sec b) = b
  nontrivial_off : ∀ x ∉ domain,
    ¬ ∃ σ : connectedComponent x → E, Continuous σ ∧ ∀ b, p (σ b) = b

namespace HausdorffDouble

variable {N p}

/-- The map to `X`. -/
def proj : HausdorffDouble N p → X :=
  Quot.lift (Sum.elim (fun n => (n.1.2 : X)) (fun x => (x : X))) <| by
    rintro (n | x) (m | y) h <;> simp only [Rel] at h
    exact h

/-- The points over the tubular neighbourhood `N`. -/
def sphereBundle : Set (HausdorffDouble N p) := proj ⁻¹' N.carrier

/-- The map that a map `τ` of `E` over `S` induces: it is `τ` on the first factor of the pullback
and fixes the points over the complement of `N`. -/
def involution (τ : E → E) (hτ : ∀ e, p (τ e) = p e) :
    HausdorffDouble N p → HausdorffDouble N p :=
  Quot.lift (Sum.elim (fun n => Quot.mk _ (.inl ⟨(τ n.1.1, n.1.2), (hτ _).trans n.2⟩))
    (fun x => Quot.mk _ (.inr x))) <| by
    rintro (n | x) (m | y) h <;> simp only [Rel] at h
    exact Quot.sound h

theorem continuous_proj : Continuous (proj : HausdorffDouble N p → X) :=
  continuous_quot_lift _ <| continuous_sumElim.2
    ⟨continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val),
      continuous_subtype_val⟩

theorem continuous_involution (τ : E → E) (hτ : ∀ e, p (τ e) = p e) (hτc : Continuous τ) :
    Continuous (involution (N := N) τ hτ) :=
  continuous_quot_lift _ <| continuous_sumElim.2
    ⟨continuous_quot_mk.comp (continuous_inl.comp (Continuous.subtype_mk
      ((hτc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _)),
      continuous_quot_mk.comp continuous_inr⟩

/-- The points over the interior of `N` that lie in the sheet of the section `t`. -/
def distinguishedSheet (t : CoverTrivialization p) : Set (HausdorffDouble N p) :=
  {q | ∃ (y : N.carrier) (h : N.retract y ∈ t.domain), (y : X) ∈ interior N.carrier ∧
    q = Quot.mk _ (.inl ⟨(t.sec ⟨N.retract y, h⟩, y), t.sec_spec _⟩)}

/-- The points over `N` that lie in the sheet of the section `t`. -/
def closedDistinguishedSheet (t : CoverTrivialization p) : Set (HausdorffDouble N p) :=
  {q | ∃ (y : N.carrier) (h : N.retract y ∈ t.domain),
    q = Quot.mk _ (.inl ⟨(t.sec ⟨N.retract y, h⟩, y), t.sec_spec _⟩)}

/-- The set `K` lies over the complement of `N`. -/
def IsInstantonSet (K : Set (HausdorffDouble N p)) : Prop := K ⊆ proj ⁻¹' N.carrierᶜ

/-- The set `K` lies over `N` in the sheet of the section `t`. -/
def IsAntiMonopoleSet (t : CoverTrivialization p) (K : Set (HausdorffDouble N p)) : Prop :=
  K ⊆ closedDistinguishedSheet t

/-- The set `K` lies over `N`, and no point of it over the interior of `N` lies in the sheet of the
section `t`. -/
def IsMonopoleSet (t : CoverTrivialization p) (K : Set (HausdorffDouble N p)) : Prop :=
  K ⊆ sphereBundle ∧ Disjoint K (distinguishedSheet t)

end HausdorffDouble

/-- The rational homology class `c` in degree four is invariant under the map that `τ` induces, and
its image in `X` is `fX`. -/
noncomputable def IsInvariantFundamentalClass (_hp : IsDoubleCover p) (τ : E → E)
    (hτ : ∀ e, p (τ e) = p e)
    (hτc : Continuous τ) (_hτf : ∀ e, τ e ≠ e) (fX : homologyOf ℚ 4 (TopCat.of X))
    (c : homologyOf ℚ 4 (TopCat.of (HausdorffDouble N p))) : Prop :=
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) 4).obj (ModuleCat.of ℚ ℚ)
  (F.map (TopCat.ofHom ⟨_, HausdorffDouble.continuous_involution τ hτ hτc⟩)).hom c = c ∧
    (F.map (TopCat.ofHom ⟨_, HausdorffDouble.continuous_proj⟩)).hom c = fX

end InstantonFloer
