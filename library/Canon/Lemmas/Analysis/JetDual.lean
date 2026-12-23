/-
The Banach space of forms bounded by one jet, and liftings with bounds.
-/
import Canon.Lemmas.Analysis.BanachCover
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Liftings with bounds for forms of finite order

The linear forms bounded by the derivatives up to order `N` on a compact set are the dual of the
space of these jets, a Banach space.  If every form with some vanishing conditions lifts to a
form of some order on some compact set out of countably many, then by Baire's theorem one order
and one compact set serve all of them, with a bound.

## Main results

* `JetBoundedForm.exists_dual_eq`: bounded forms are continuous forms on jets.
* `JetBoundedForm.exists_bounded_lift`: liftings with bounds.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace JetBoundedForm

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

variable (X V) in
/-- The continuous arrays of derivatives up to order `N` on the set `L`. -/
def JetSpace (L : Set X) (N : ℕ) : Type _ :=
  (i : Fin (N + 1)) → C(L, X [×(i : ℕ)]→L[ℝ] V)

/-- The arrays form a normed group under the supremum norm. -/
instance (L : Set X) (N : ℕ) [CompactSpace L] : NormedAddCommGroup (JetSpace X V L N) :=
  inferInstanceAs (NormedAddCommGroup ((i : Fin (N + 1)) → C(L, X [×(i : ℕ)]→L[ℝ] V)))

/-- The arrays form a normed space under the supremum norm. -/
instance (L : Set X) (N : ℕ) [CompactSpace L] : NormedSpace ℝ (JetSpace X V L N) :=
  inferInstanceAs (NormedSpace ℝ ((i : Fin (N + 1)) → C(L, X [×(i : ℕ)]→L[ℝ] V)))

variable (X V) in
/-- The smooth maps. -/
def smoothMaps : Submodule ℝ (X → V) where
  carrier := {g | ContDiff ℝ ∞ g}
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.add hg
  zero_mem' := show ContDiff ℝ ∞ (fun _ : X => (0 : V)) from contDiff_const
  smul_mem' c f (hf : ContDiff ℝ ∞ f) := hf.const_smul c

/-- The jets up to order `N` on the set `L` of a smooth map, as continuous maps. -/
def jet (L : Set X) (N : ℕ) [CompactSpace L] : smoothMaps X V →ₗ[ℝ] JetSpace X V L N where
  toFun g i := ⟨fun x => iteratedFDeriv ℝ i g.1 x,
    ((show ContDiff ℝ ∞ g.1 from g.2).continuous_iteratedFDeriv (m := (i : ℕ))
      (WithTop.coe_le_coe.2 le_top)).comp
      continuous_subtype_val⟩
  map_add' g g' := funext fun i => ContinuousMap.ext fun _ => iteratedFDeriv_add_apply
    ((show ContDiff ℝ ∞ g.1 from g.2).of_le (m := ((i : ℕ) : ℕ))
      (WithTop.coe_le_coe.2 le_top)).contDiffAt
    ((show ContDiff ℝ ∞ g'.1 from g'.2).of_le (m := ((i : ℕ) : ℕ))
      (WithTop.coe_le_coe.2 le_top)).contDiffAt
  map_smul' _ g := funext fun i => ContinuousMap.ext fun _ => iteratedFDeriv_const_smul_apply
    ((show ContDiff ℝ ∞ g.1 from g.2).of_le (m := ((i : ℕ) : ℕ))
      (WithTop.coe_le_coe.2 le_top)).contDiffAt

variable {L : Set X} {N : ℕ} [CompactSpace L]

/-- The norm of a jet is bounded exactly as the derivatives are. -/
theorem norm_jet_le_iff {g : smoothMaps X V} {c : ℝ} (hc : 0 ≤ c) :
    ‖jet L N g‖ ≤ c ↔ ∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg
    (x := fun i => (jet L N g : (i : Fin (N + 1)) → _) i) hc).trans ?_
  simp only [ContinuousMap.norm_le _ hc]
  exact ⟨fun h i hi x hx => h ⟨i, Nat.lt_succ_of_le hi⟩ ⟨x, hx⟩,
    fun h i x => h i (Nat.le_of_lt_succ i.2) x x.2⟩

/-- The jets that occur. -/
abbrev jetRange (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Set X) (N : ℕ) [CompactSpace L] : Submodule ℝ (JetSpace X V L N) :=
  LinearMap.range (jet (X := X) (V := V) L N)

/-- The continuous forms on the jets that occur. -/
abbrev dual (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Set X) (N : ℕ) [CompactSpace L] : Type _ :=
  StrongDual ℝ (jetRange X V L N)

/-- The form on smooth maps of a form on jets. -/
def value (φ : dual X V L N) (g : smoothMaps X V) : ℝ := φ ((jet L N).rangeRestrict g)

/-- The evaluation at a smooth map as a continuous linear form on the forms on jets. -/
def evalAt (g : smoothMaps X V) : dual X V L N →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ ((jet L N).rangeRestrict g)

/-- The evaluation takes the value. -/
theorem evalAt_apply (g : smoothMaps X V) (φ : dual X V L N) : evalAt g φ = value φ g := rfl

/-- The value is bounded by the norm and the jet. -/
theorem abs_value_le (φ : dual X V L N) (g : smoothMaps X V) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) : |value φ g| ≤ ‖φ‖ * c :=
  (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_jet_le_iff hc).2 hb) (norm_nonneg φ))

/-- **A bounded linear form is a continuous form on jets**, of norm at most the bound. -/
theorem exists_dual_eq {F : smoothMaps X V →ₗ[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ (g : smoothMaps X V) (c : ℝ), 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → |F g| ≤ K * c) :
    ∃ φ : dual X V L N, ‖φ‖ ≤ K ∧ ∀ g, value φ g = F g := by
  have hker : LinearMap.ker (jet (V := V) L N).rangeRestrict ≤ LinearMap.ker F := fun g hg => by
    rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker] at hg
    have h := hbd g 0 le_rfl ((norm_jet_le_iff le_rfl).1 (by rw [hg, norm_zero]))
    rw [mul_zero, abs_nonpos_iff] at h
    exact h
  let f : LinearMap.range (jet (X := X) (V := V) L N) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker (jet (V := V) L N).rangeRestrict).liftQ F hker).comp
      ((jet (V := V) L N).rangeRestrict.quotKerEquivOfSurjective
        (jet (V := V) L N).surjective_rangeRestrict).symm.toLinearMap
  have hf : ∀ g, f ((jet L N).rangeRestrict g) = F g := fun g => by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have hb : ∀ y, ‖f y‖ ≤ K * ‖y‖ := fun y => by
    obtain ⟨g, rfl⟩ := (jet (V := V) L N).surjective_rangeRestrict y
    rw [hf]
    exact hbd g _ (norm_nonneg _) ((norm_jet_le_iff (norm_nonneg _)).1 le_rfl)
  exact ⟨f.mkContinuous K hb, f.mkContinuous_norm_le hK hb, fun g => hf g⟩

set_option maxSynthPendingDepth 3 in
omit [CompactSpace L] in
/-- **Liftings with bounds.**  Suppose that every form of order `N` on `L` that kills the maps in
`S` has, for some `j`, a lifting `h` of order `M j` on `L' j` that kills the maps in `S' j` and
with `F g = h (P g)` on the maps in `S'' j`.  Then one `j` serves all such forms and the bound of
the lifting is a multiple of that of the form. -/
theorem exists_bounded_lift (hL : IsCompact L) {κ : Type*} [Countable κ] {L' : κ → Set X}
    (hL' : ∀ j, IsCompact (L' j)) {M : κ → ℕ} (P : smoothMaps X V → smoothMaps X V)
    (S : Set (smoothMaps X V)) (S' S'' : κ → Set (smoothMaps X V))
    (h : ∀ (F : smoothMaps X V →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K →
      (∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → |F g| ≤ K * c) →
      (∀ g ∈ S, F g = 0) →
      ∃ (j : κ) (H : smoothMaps X V →ₗ[ℝ] ℝ) (K' : ℝ), 0 ≤ K' ∧
        (∀ g c, 0 ≤ c → (∀ i ≤ M j, ∀ x ∈ L' j, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
          |H g| ≤ K' * c) ∧
        (∀ g ∈ S' j, H g = 0) ∧ ∀ g ∈ S'' j, F g = H (P g)) :
    ∃ (j : κ) (C : ℝ), 0 ≤ C ∧ ∀ (F : smoothMaps X V →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K →
      (∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → |F g| ≤ K * c) →
      (∀ g ∈ S, F g = 0) →
      ∃ H : smoothMaps X V →ₗ[ℝ] ℝ,
        (∀ g c, 0 ≤ c → (∀ i ≤ M j, ∀ x ∈ L' j, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
          |H g| ≤ C * K * c) ∧
        (∀ g ∈ S' j, H g = 0) ∧ ∀ g ∈ S'' j, F g = H (P g) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have : ∀ j, CompactSpace (L' j) := fun j => isCompact_iff_compactSpace.1 (hL' j)
  let Z : Submodule ℝ (dual X V L N) := ⨅ g ∈ S, LinearMap.ker (evalAt g).toLinearMap
  let W : ∀ j, Submodule ℝ (dual X V L N × dual X V (L' j) (M j)) := fun j =>
    ((⨅ g ∈ S, LinearMap.ker
        ((evalAt g).comp (ContinuousLinearMap.fst ℝ _ _)).toLinearMap) ⊓
      ⨅ g ∈ S' j, LinearMap.ker
        ((evalAt g).comp (ContinuousLinearMap.snd ℝ _ _)).toLinearMap) ⊓
      ⨅ g ∈ S'' j, LinearMap.ker ((evalAt g).comp (ContinuousLinearMap.fst ℝ _ _) -
        (evalAt (P g)).comp (ContinuousLinearMap.snd ℝ _ _)).toLinearMap
  have hZ : ∀ φ, φ ∈ Z ↔ ∀ g ∈ S, value φ g = 0 := fun φ => by simp [Z, evalAt_apply]
  have hW : ∀ j p, p ∈ W j ↔ ((∀ g ∈ S, value p.1 g = 0) ∧ ∀ g ∈ S' j, value p.2 g = 0) ∧
      ∀ g ∈ S'' j, value p.1 g = value p.2 (P g) := fun j p => by
    simp [W, evalAt_apply, sub_eq_zero]
  have : CompleteSpace Z := by
    refine IsClosed.completeSpace_coe (hs := ?_)
    simp only [Z, Submodule.coe_iInf]
    exact isClosed_biInter fun g _ => (evalAt g).isClosed_ker
  have : ∀ j, CompleteSpace (W j) := fun j => by
    refine IsClosed.completeSpace_coe (hs := ?_)
    simp only [W, Submodule.coe_inf, Submodule.coe_iInf]
    exact ((isClosed_biInter fun g _ => ContinuousLinearMap.isClosed_ker _).inter
      (isClosed_biInter fun g _ => ContinuousLinearMap.isClosed_ker _)).inter
        (isClosed_biInter fun g _ => ContinuousLinearMap.isClosed_ker _)
  let π : ∀ j, W j →L[ℝ] Z := fun j =>
    ((ContinuousLinearMap.fst ℝ (dual X V L N) (dual X V (L' j) (M j))).comp
      (W j).subtypeL).codRestrict Z fun p => (hZ _).2 ((hW j p.1).1 p.2).1.1
  obtain ⟨j, C, hC, hlift⟩ := BanachCover.exists_preimage_norm_le (W := fun j => W j) (Z := Z)
      π fun φ => by
    let F : smoothMaps X V →ₗ[ℝ] ℝ :=
      φ.1.toLinearMap.comp (jet (V := V) L N).rangeRestrict
    obtain ⟨j, H, K', hK', hHb, hH', hH''⟩ := h F ‖φ.1‖ (norm_nonneg _)
      (fun g c hc hb => abs_value_le φ.1 g hc hb) ((hZ _).1 φ.2)
    obtain ⟨ψ, -, hψ⟩ := exists_dual_eq hK' hHb
    exact ⟨j, ⟨(φ.1, ψ), (hW j _).2 ⟨⟨(hZ _).1 φ.2, fun g hg => (hψ g).trans (hH' g hg)⟩,
      fun g hg => (hH'' g hg).trans (hψ _).symm⟩⟩, Subtype.ext rfl⟩
  refine ⟨j, C, hC, fun F K hK hb hS => ?_⟩
  obtain ⟨φ, hφ, hφe⟩ := exists_dual_eq hK hb
  obtain ⟨w, hw, hwn⟩ := hlift ⟨φ, (hZ _).2 fun g hg => (hφe g).trans (hS g hg)⟩
  obtain ⟨⟨-, h'⟩, h''⟩ := (hW j w.1).1 w.2
  have hw1 : w.1.1 = φ := congrArg Subtype.val hw
  refine ⟨w.1.2.toLinearMap.comp (jet (V := V) (L' j) (M j)).rangeRestrict,
    fun g c hc hgb => (abs_value_le w.1.2 g hc hgb).trans (mul_le_mul_of_nonneg_right
      (((norm_snd_le w.1).trans hwn).trans (mul_le_mul_of_nonneg_left hφ hC)) hc),
    h', fun g hg => ?_⟩
  rw [← hφe, ← hw1]
  exact h'' g hg

end JetBoundedForm
