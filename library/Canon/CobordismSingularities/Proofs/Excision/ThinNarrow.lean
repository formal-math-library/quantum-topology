import Canon.CobordismLow.Structured.Proofs.Tower.Boxes
import Canon.CobordismSingularities.Proofs.Excision.Existence
import Mathlib.Topology.Separation.Lemmas

/-!
# Members thin in their features are linked thin

Let the points of a member have features so that linked points over one time have equal features
and so that over each time the features are countably many.  If for each point the points over its
time with its feature lie in one allowed open set, then every fibre over the times has a linked
colouring by allowed sets, whatever the dimension of the fibre: along a collar the fibre contains
products with the link and a radial interval, each of which has one feature.  Generic moves of
features give countably many features and thin critical values, so their members are linked thin.

## Main results

* `CobordismSingularities.Excision.exists_colouring_of_feature`: colourings through features.
* `CobordismSingularities.Excision.isLinkedThin_of_features`: the criterion.
-/

open Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CategoryTheory Simplicial Opposite
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

/-- **Colourings through features.** A compact set with a continuous feature taking totally
disconnected values has a locally constant colouring by open sets, giving equal features equal
colours, as soon as each class of points with one feature lies in one of these sets. -/
theorem exists_colouring_of_feature {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [T2Space E] {F : Set X} (hF : IsCompact F) {φ : X → E} (hφ : ContinuousOn φ F)
    (hφF : IsTotallyDisconnected (φ '' F)) {P : Set X → Prop}
    (hcover : ∀ x ∈ F, ∃ W, IsOpen W ∧ P W ∧ ∀ x' ∈ F, φ x' = φ x → x' ∈ W) :
    ∃ (N : ℕ) (c : F → Fin N) (W : Fin N → Set X), IsLocallyConstant c ∧ (∀ j, IsOpen (W j)) ∧
      (∀ x : F, x.1 ∈ W (c x) ∧ P (W (c x))) ∧ ∀ x x' : F, φ x = φ x' → c x = c x' := by
  classical
  choose W hW hPW hWmem using hcover
  -- the features whose whole class lies in one of the sets form an open set of features
  let V : F → Set E := fun x ↦ (φ '' (F \ W x.1 x.2))ᶜ
  have hV : ∀ x, IsOpen (V x) := fun x ↦ by
    have hcl : IsCompact (F \ W x.1 x.2) := hF.diff (hW _ _)
    exact (hcl.image_of_continuousOn (hφ.mono sdiff_subset)).isClosed.isOpen_compl
  have hcov : φ '' F ⊆ ⋃ x, V x := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    rintro ⟨x', hx', he⟩
    exact hx'.2 (hWmem x hx x' hx'.1 he)
  obtain ⟨col, hcol, hcolV⟩ :=
    CobordismLow.Tower.exists_colouring_fibre (hF.image_of_continuousOn hφ) hφF hV hcov
  have : CompactSpace ↥(φ '' F) := isCompact_iff_compactSpace.1 (hF.image_of_continuousOn hφ)
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (h := hcol.range_finite.to_subtype)
  let col' : ↥(φ '' F) → range col := rangeFactorization col
  have hcol' : IsLocallyConstant col' := (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
    (hcol.eventually_eq z).mono fun w hw ↦ Subtype.ext hw
  let π : F → ↥(φ '' F) := fun x ↦ ⟨φ x, mem_image_of_mem φ x.2⟩
  have hπ : Continuous π := hφ.domRestrict.subtype_mk _
  refine ⟨N, fun x ↦ e (col' (π x)), fun j ↦ W (e.symm j).1.1 (e.symm j).1.2,
    (hcol'.comp_continuous hπ).comp e, fun j ↦ hW _ _, fun x ↦ ?_,
    fun x x' h ↦ congrArg (fun z ↦ e (col' z)) (Subtype.ext h)⟩
  refine ⟨?_, hPW _ _⟩
  have key : ∀ z : range col, z = col' (π x) → x.1 ∈ W z.1.1 z.1.2 := by
    rintro _ rfl
    by_contra h
    exact hcolV (π x) ⟨x.1, ⟨x.2, h⟩, rfl⟩
  exact key _ (e.symm_apply_apply _)

open CobordismLow.Tower (PartProperty trimGrid halfScale)

variable {n : ℕ} {D : FieldType n}

/-- The points of a member at a single parameter over its box trimmed by one half. -/
abbrev halfMember {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) :
    Set (Ambient n) :=
  CobordismLow.Generic.memberOver y.family (stdSimplex.vertex 0)
    (fun j ↦ (trimGrid (halfScale 0) y.family.intervals j).lo 0 (stdSimplex.vertex 0))
    (fun j ↦ (trimGrid (halfScale 0) y.family.intervals j).hi (Fin.last _) (stdSimplex.vertex 0))

/-- The points of a member over the box trimmed by one half form a compact set. -/
theorem isCompact_halfMember {m : ℕ} {k : Fin n → ℕ}
    (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) : IsCompact (halfMember y) :=
  have : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  CobordismLow.Tower.isCompact_memberOver (a := ⦋0⦌) y.family _ (halfScale 0) fun _ ↦
    show (1 / 2 : ℝ) < 1 by norm_num

/-- The values of a member at linked points over one time, with their ambient coordinates, agree
in the feature. -/
def RespectsLinkage {m : ℕ} {k : Fin n → ℕ} {E : Type*} (R : Linkage D)
    (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) (φ : Ambient n → E) : Prop :=
  ∀ (e e' : Ambient n) (he : e ∈ halfMember y) (he' : e' ∈ halfMember y), e.2 = e'.2 →
    ((e, value y ⟨(e, stdSimplex.vertex 0), he.1⟩),
      (e', value y ⟨(e', stdSimplex.vertex 0), he'.1⟩)) ∈ R → φ e = φ e'

/-- For each point of a member the points over its time with the same feature lie in one allowed
open set. -/
def HasAllowedClasses {m : ℕ} {k : Fin n → ℕ} {E : Type*} (G : PartProperty D)
    (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) (φ : Ambient n → E) : Prop :=
  ∀ e ∈ halfMember y, ∃ W : Set (Point n 0), IsOpen W ∧ G y W ∧
    ∀ e' ∈ halfMember y, e'.2 = e.2 → φ e' = φ e → (e', stdSimplex.vertex 0) ∈ W

variable {G : PartProperty D} {R : Linkage D}

/-- **Linked thinness from features.** A member with thin critical values on lines is linked thin
when it has a feature which takes equal values at linked points, takes countably many values over
each time, and has its classes in allowed open sets. -/
theorem isLinkedThin_of_features {d : CobordismLow.Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) {E : Type*} [MetricSpace E] {φ : Ambient n → E}
    (hcrit : ∀ (i : Fin n) (v : Fin n → ℝ), interior ((fun e : Ambient n ↦ e.2 i) ''
      {e | e ∈ halfMember (y : StructuredFamily (fieldStructure D) _ _ _) ∧
        (∀ j, i < j → e.2 j = v j) ∧ ¬SurjectsOntoTimesFrom (verticalTangent
          (StructuredFamily.family (y : StructuredFamily (fieldStructure D) _ _ _)).total
          (e, stdSimplex.vertex 0)) i}) = ∅)
    (hφ : ContinuousOn φ (halfMember (y : StructuredFamily (fieldStructure D) _ _ _)))
    (hcount : ∀ v : Fin n → ℝ, (φ ''
      {e | e ∈ halfMember (y : StructuredFamily (fieldStructure D) _ _ _) ∧ e.2 = v}).Countable)
    (hR : RespectsLinkage R (y : StructuredFamily (fieldStructure D) _ _ _) φ)
    (hG : HasAllowedClasses G (y : StructuredFamily (fieldStructure D) _ _ _) φ) :
    IsLinkedThin G R y := by
  refine ⟨hcrit, fun v ↦ ?_⟩
  let ys : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let F : Set (Ambient n) := {e | e ∈ halfMember ys ∧ e.2 = v}
  have hF : IsCompact F :=
    (isCompact_halfMember ys).inter_right (isClosed_singleton.preimage continuous_snd)
  obtain ⟨N, c, W, hc, hW, hcW, heq⟩ := exists_colouring_of_feature hF
    (hφ.mono fun _ h ↦ h.1) (hcount v).isTotallyDisconnected
    (P := fun W ↦ ∃ W' : Set (Point n 0), IsOpen W' ∧ G ys W' ∧ ∀ e ∈ W, (e, s₀) ∈ W')
    fun e he ↦ by
      obtain ⟨W, hW, hGW, hsub⟩ := hG e he.1
      exact ⟨(fun e' ↦ ((e', s₀) : Point n 0)) ⁻¹' W,
        hW.preimage (continuous_id.prodMk continuous_const), ⟨W, hW, hGW, fun _ h ↦ h⟩,
        fun e' he' h ↦ hsub e' he'.1 (he'.2.trans he.2.symm) h⟩
  classical
  let W' : Fin N → Set (Point n 0) := fun j ↦
    if h : ∃ x : F, c x = j then (hcW h.choose).2.choose else ∅
  refine ⟨N, c, W', hc, fun j ↦ ?_, fun e ↦ ?_,
    fun e e' h ↦ heq e e' (hR e.1 e'.1 e.2.1 e'.2.1 (e.2.2.trans e'.2.2.symm) h)⟩
  · simp only [W']
    split_ifs with h
    exacts [(hcW h.choose).2.choose_spec.1, isOpen_empty]
  · have h : ∃ x : F, c x = c e := ⟨e, rfl⟩
    simp only [W']
    rw [dif_pos h]
    obtain ⟨-, hGW, hsub⟩ := (hcW h.choose).2.choose_spec
    refine ⟨hsub e.1 ?_, hGW⟩
    rw [h.choose_spec]
    exact (hcW e).1

end CobordismSingularities.Excision
