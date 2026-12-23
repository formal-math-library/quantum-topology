import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators
import Canon.Lemmas.Bordism.ColouredUnitSquareArcs
import Canon.Lemmas.Bordism.OpenClosedStrip
import Canon.Lemmas.Bordism.StripMorseExamples
import Canon.Lemmas.Manifold.ConeCriticalExtremum
import Canon.Lemmas.Bordism.ClosedCylinder
import Canon.Lemmas.Bordism.ClosedTorus
import Canon.Lemmas.Bordism.WindowAnnulus
import Canon.Lemmas.Bordism.WindowAnnulusClass
import Canon.Lemmas.Bordism.WindowedCap
import Canon.Lemmas.Bordism.OpenClosedComulDisc
import Canon.Lemmas.Bordism.OpenClosedHexagonDisc
import Canon.Lemmas.Bordism.StripCrossing
import Canon.Lemmas.Brouwer.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Set Topology Manifold
open scoped ContDiff

universe u v

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace OpenClosedGeneratorsSanity

/-- The empty space, charted on `ℝ²₊`. -/
local instance : ChartedSpace (EuclideanQuadrant 2) Empty := ChartedSpace.empty _ _

/-- The empty `⟨2⟩`-structure on the empty space. -/
def emptyFaces : ChartedSpace.JanichStructure (m := 2) Empty 2 :=
  ChartedSpace.JanichStructure.ofNotSubsetInter
    (face := fun _ => ∅)
    (encard_connectedFaces := fun x => x.elim)
    (isFace := fun _ => ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩)
    (iUnion_face := by ext x; exact x.elim)
    (not_subset_inter := fun _ _ _ _ hF => by obtain ⟨x, -⟩ := hF; exact x.elim)

/-- The empty `⟨2⟩`-surface. -/
def emptySurface : JanichSurface.{0} where
  carrier := Empty
  faces := emptyFaces

/-- The empty `S`-coloured open-closed cobordism. -/
def emptyCobordism (S : Type*) : OpenClosedCobordism.{0} S where
  toJanichSurface := emptySurface
  compactSpace := inferInstanceAs (CompactSpace Empty)
  orientation := ⟨fun x => x.elim, fun x => x.elim⟩
  colouring c := Empty.elim (ConnectedComponents.surjective_coe c).choose.1

/-- The empty object `()` of `2Cob^ext(S)`. -/
def emptyObject (S : Type*) : OpenClosedObject S :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩

/-- The black boundary of `() → ()` is empty. -/
instance (S : Type*) : IsEmpty ((emptyObject S).blackBoundary (emptyObject S)) :=
  ⟨fun ⟨_, hq⟩ => by
    rcases hq with hq | hq <;>
      · obtain ⟨-, ⟨j, rfl⟩, -⟩ := hq
        exact j.elim0⟩

/-- The empty cobordism as a representative of a morphism `() → ()`. -/
def emptyHomRep (S : Type*) : OpenClosedObject.HomRep.{0} (emptyObject S) (emptyObject S) where
  cob := emptyCobordism S
  chart := isEmptyElim
  isBoundaryChart := ⟨empty_subset _, by
      convert isClopen_empty
      ext x
      exact (x.1 : Empty).elim,
    by ext x; exact x.elim, ⟨fun x => x.elim, fun x => x.elim, isEmptyElim⟩, isEmptyElim⟩
  equips_source j := j.elim0
  equips_target j := j.elim0

/-- The open intervals of a morphism are finitely many. -/
instance {S : Type*} (x y : OpenClosedObject S) : Fintype (x.openIntervals y) := by
  unfold OpenClosedObject.openIntervals; infer_instance

/-- The open intervals have decidable equality. -/
instance {S : Type*} (x y : OpenClosedObject S) : DecidableEq (x.openIntervals y) := by
  unfold OpenClosedObject.openIntervals; infer_instance

/-- A relation on `Fin n` that only goes up is well founded. -/
theorem wellFounded_of_lt {n : ℕ} (r : Fin n → Fin n → Prop) (h : ∀ u v, r u v → v < u) :
    WellFounded r :=
  Subrelation.wf (fun {u v} huv => show n - (u : ℕ) < n - v by have := h u v huv; omega)
    (measure fun u : Fin n => n - (u : ℕ)).wf

/-- `μ_C` (occurrence 0) over two `Δ_C` (1, 2), each over an `η_C` (3, 4). -/
abbrev treeDecomposition : GeneratorDecomposition where
  Occ := Fin 5
  gen := ![.basic .mulClosed, .basic .comulClosed, .basic .comulClosed, .basic .unitClosed,
    .basic .unitClosed]
  input v i := if v = 0 then some ⟨⟨(1 + i.val) % 5, Nat.mod_lt _ (by decide)⟩, ⟨0, by
      have : ∀ u : Fin 5, 0 < (![DecompositionGenerator.basic .mulClosed, .basic .comulClosed,
        .basic .comulClosed, .basic .unitClosed, .basic .unitClosed] u).targetSeq.length := by
        decide
      exact this _⟩⟩
    else if (v : ℕ) ≤ 2 then some ⟨⟨(v.val + 2) % 5, Nat.mod_lt _ (by decide)⟩, ⟨0, by
      have : ∀ u : Fin 5, 0 < (![DecompositionGenerator.basic .mulClosed, .basic .comulClosed,
        .basic .comulClosed, .basic .unitClosed, .basic .unitClosed] u).targetSeq.length := by
        decide
      exact this _⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)
  reduced := by decide

end OpenClosedGeneratorsSanity

open OpenClosedGeneratorsSanity

/-- Degenerate: the empty cobordism has genus `0`. -/
theorem OpenClosedCobordism.genus_empty (S : Type*) : (emptyCobordism S).genus = 0 := by
  have : {n | ∃ c : Fin n → Circle → (emptyCobordism S).carrier,
      IsNonseparatingCurveSystem ((𝓠 2).boundary (emptyCobordism S).carrier) c} = {0} := by
    ext n
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨c, -⟩
      cases n with
      | zero => rfl
      | succ n => exact (c 0 1 : Empty).elim
    · rintro rfl
      refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun x => (x : Empty).elim⟩
      intro i
      exact i.elim0
  unfold OpenClosedCobordism.genus
  rw [this, csSup_singleton]

/-- Non-instance: the unit circle separates `ℂ` (`0` and `2` lie in different components of the
complement), so it is not a non-separating curve system. -/
theorem not_isNonseparatingCurveSystem_unitCircle :
    ¬ IsNonseparatingCurveSystem (∅ : Set ℂ) ![((↑) : Circle → ℂ)] := by
  rintro ⟨-, -, -, h⟩
  have hU : ∀ z : ℂ, z ∉ ⋃ i, range (![((↑) : Circle → ℂ)] i) ↔ ‖z‖ ≠ 1 := by
    intro z
    simp only [mem_iUnion, not_exists]
    constructor
    · intro hz h1
      exact hz 0 ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    · rintro hz i ⟨w, rfl⟩
      apply hz
      rw [Fin.fin_one_eq_zero i]
      exact Circle.norm_coe w
  have h0 := (hU 0).2 (by simp)
  have h2 := (hU 2).2 (by norm_num)
  have h02 := h 0 h0 2 h2 (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have hsub : connectedComponentIn (⋃ i, range (![((↑) : Circle → ℂ)] i))ᶜ 0 ⊆
      Metric.ball 0 1 := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union Metric.isOpen_ball
      (isOpen_lt continuous_const continuous_norm : IsOpen {z : ℂ | 1 < ‖z‖}) ?_ ?_
      ⟨0, mem_connectedComponentIn h0, by simp⟩
    · rw [Set.disjoint_left]
      intro z hz hz'
      simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq] at hz hz'
      linarith
    · intro z hz
      rcases lt_or_gt_of_ne ((hU z).1 (connectedComponentIn_subset _ _ hz)) with hz' | hz'
      · left
        simpa using hz'
      · right
        exact hz'
  have := hsub h02
  simp only [Metric.mem_ball, dist_zero_right] at this
  norm_num at this

/-- Non-instance: a boundary circle of the annulus `S¹ × [0, 1]` does not count (its complement is
connected, but it is not interior). -/
theorem not_isNonseparatingCurveSystem_annulusBoundary :
    ¬ IsNonseparatingCurveSystem {p : Circle × unitInterval | p.2 = 0 ∨ p.2 = 1}
      ![fun z => (z, 0)] := by
  rintro ⟨-, hB, -⟩
  exact hB 0 (mem_range_self 1) (Or.inl rfl)

/-- Degenerate: the empty cobordism has window number `0` in every colour. -/
theorem OpenClosedCobordism.windowNumber_empty (S : Type*) (s : S) :
    (emptyCobordism S).windowNumber s = 0 := by
  have : IsEmpty (ConnectedComponents ((emptyCobordism S).faces.face 1)) :=
    ⟨fun c => Empty.elim (ConnectedComponents.surjective_coe c).choose.1⟩
  rw [OpenClosedCobordism.windowNumber, Set.eq_empty_of_isEmpty
    {c : ConnectedComponents ((emptyCobordism S).faces.face 1) | _}, Set.ncard_empty]

/-- A colour not used by `γ` has no windows. -/
theorem OpenClosedCobordism.windowNumber_eq_zero_of_notMem_range {S : Type v}
    (C : OpenClosedCobordism.{u} S) {s : S} (hs : s ∉ range C.colouring) :
    C.windowNumber s = 0 := by
  rw [OpenClosedCobordism.windowNumber, ← Set.ncard_empty (ConnectedComponents (C.faces.face 1))]
  congr 1
  ext c
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun hc => hs ⟨c, hc.1⟩

/-- Coloured boundary components that are not circles (arcs) are not windows. -/
theorem OpenClosedCobordism.windowNumber_eq_zero_of_isEmpty_homeomorph {S : Type v}
    (C : OpenClosedCobordism.{u} S) (s : S)
    (h : ∀ x : C.faces.face 1, IsEmpty (connectedComponent x ≃ₜ Circle)) :
    C.windowNumber s = 0 := by
  rw [OpenClosedCobordism.windowNumber, ← Set.ncard_empty (ConnectedComponents (C.faces.face 1))]
  congr 1
  ext c
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨-, x, -, ⟨e⟩⟩
  exact (h x).false e

/-- The source's clause: `(f, γ)` equips interval `i` with the colours `(γ∂ i, γ∂ (σ⁻¹ i))` (the
end of `i` coloured `γ∂ i`, its start `γ∂ (σ⁻¹ i)`). -/
theorem OpenClosedObject.HomRep.IsOpenBoundaryPermutation.equips {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y}
    {σ : Equiv.Perm (x.openIntervals y)} {γ : x.openIntervals y → S}
    (hP : P.IsOpenBoundaryPermutation σ γ) (i : x.openIntervals y) :
    (∃ a : P.cob.faces.face 1, (∃ h, P.chart ⟨x.intervalPoint i.1 1, h⟩ = a) ∧
      P.cob.colouring (.mk a) = γ i) ∧
    ∃ b : P.cob.faces.face 1, (∃ h, P.chart ⟨x.intervalPoint i.1 0, h⟩ = b) ∧
      P.cob.colouring (.mk b) = γ (σ.symm i) := by
  obtain ⟨a, -, ha, -, -, -, hγ⟩ := hP i
  obtain ⟨a', b, -, hb, hab, -, hγ'⟩ := hP (σ.symm i)
  simp only [Equiv.apply_symm_apply] at hb
  refine ⟨⟨a, ha, hγ⟩, b, hb, ?_⟩
  rw [← hab]
  exact hγ'

/-- The colouring `γ∂` is determined by the representative. -/
theorem OpenClosedObject.HomRep.IsOpenBoundaryPermutation.colour_unique {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y}
    {σ σ' : Equiv.Perm (x.openIntervals y)} {γ γ' : x.openIntervals y → S}
    (h : P.IsOpenBoundaryPermutation σ γ) (h' : P.IsOpenBoundaryPermutation σ' γ') : γ = γ' := by
  funext i
  obtain ⟨a, -, ⟨ha, hax⟩, -, -, -, hγ⟩ := h i
  obtain ⟨a', -, ⟨ha', hax'⟩, -, -, -, hγ'⟩ := h' i
  have : a = a' := Subtype.ext (hax.symm.trans hax')
  rw [← hγ, ← hγ', this]

/-- The open boundary permutation is the same for equivalent representatives: an equivalence
carries the coloured boundary to the coloured boundary, component to component, with its
colours. -/
theorem OpenClosedObject.HomRep.isOpenBoundaryPermutation_congr {S : Type v}
    {x y : OpenClosedObject S} {P Q : OpenClosedObject.HomRep.{u} x y}
    (h : P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart)
    (σ : Equiv.Perm (x.openIntervals y)) (γ : x.openIntervals y → S) :
    P.IsOpenBoundaryPermutation σ γ ↔ Q.IsOpenBoundaryPermutation σ γ := by
  obtain ⟨e, -, hchart, hcol⟩ := h
  have hface : ∀ p : P.cob.carrier,
      e.toDiffeomorph p ∈ Q.cob.faces.face 1 ↔ p ∈ P.cob.faces.face 1 := fun p => by
    rw [← e.image_face 1]
    exact e.toDiffeomorph.injective.mem_set_image
  have hQ : ∀ q, Q.chart q = e.toDiffeomorph (P.chart q) := fun q => (congrFun hchart q).symm
  have hφ : Continuous fun a : P.cob.faces.face 1 =>
      (⟨e.toDiffeomorph a, (hface a).2 a.2⟩ : Q.cob.faces.face 1) :=
    (e.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  have hψ : Continuous fun c : Q.cob.faces.face 1 =>
      (⟨e.toDiffeomorph.symm c, (hface _).1 (by
        rw [e.toDiffeomorph.apply_symm_apply]
        exact c.2)⟩ : P.cob.faces.face 1) :=
    (e.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hface0 : ∀ p : P.cob.carrier,
      e.toDiffeomorph p ∈ Q.cob.faces.face 0 ↔ p ∈ P.cob.faces.face 0 := fun p => by
    rw [← e.image_face 0]
    exact e.toDiffeomorph.injective.mem_set_image
  let back : Q.cob.faces.face 1 → P.cob.faces.face 1 := fun c =>
    ⟨e.toDiffeomorph.symm c, (hface _).1 (by
      rw [e.toDiffeomorph.apply_symm_apply]
      exact c.2)⟩
  let fwd : P.cob.faces.face 1 → Q.cob.faces.face 1 := fun a =>
    ⟨e.toDiffeomorph a, (hface a).2 a.2⟩
  have hbf : ∀ a, back (fwd a) = a := fun a =>
    Subtype.ext (e.toDiffeomorph.symm_apply_apply _)
  have hfb : ∀ c, fwd (back c) = c := fun c =>
    Subtype.ext (e.toDiffeomorph.apply_symm_apply _)
  constructor
  · intro hP i
    obtain ⟨a, b, ⟨ha1, ha⟩, ⟨hb1, hb⟩, hab, honly, hγ⟩ := hP i
    exact ⟨⟨e.toDiffeomorph a, (hface a).2 a.2⟩, ⟨e.toDiffeomorph b, (hface b).2 b.2⟩,
      ⟨ha1, (hQ _).trans (congrArg e.toDiffeomorph ha)⟩,
      ⟨hb1, (hQ _).trans (congrArg e.toDiffeomorph hb)⟩,
      congrArg hφ.connectedComponentsMap hab, fun c hc0 hc => by
        have hb0 : (back c : P.cob.carrier) ∈ P.cob.faces.face 0 := (hface0 _).1 (by
          show ((fwd (back c) : Q.cob.faces.face 1) : Q.cob.carrier) ∈ _
          rw [hfb]
          exact hc0)
        have hm : ConnectedComponents.mk (back c) = ConnectedComponents.mk a := by
          rw [← hbf a]
          exact congrArg hψ.connectedComponentsMap hc
        rcases honly _ hb0 hm with h | h
        · exact Or.inl ((hfb c).symm.trans (congrArg fwd h))
        · exact Or.inr ((hfb c).symm.trans (congrArg fwd h)),
      (hcol a _ rfl).trans hγ⟩
  · intro hP i
    obtain ⟨a, b, ⟨ha1, ha⟩, ⟨hb1, hb⟩, hab, honly, hγ⟩ := hP i
    have ha' : P.chart ⟨x.intervalPoint i.1 1, ha1⟩ ∈ P.cob.faces.face 1 :=
      (hface _).1 (by
        rw [← hQ, ha]
        exact a.2)
    have hb' : P.chart ⟨x.intervalPoint (σ i).1 0, hb1⟩ ∈ P.cob.faces.face 1 :=
      (hface _).1 (by
        rw [← hQ, hb]
        exact b.2)
    have ea : (⟨e.toDiffeomorph.symm a, (hface _).1 (by
        rw [e.toDiffeomorph.apply_symm_apply]
        exact a.2)⟩ : P.cob.faces.face 1) = ⟨_, ha'⟩ :=
      Subtype.ext ((congrArg e.toDiffeomorph.symm (ha.symm.trans (hQ _))).trans
        (e.toDiffeomorph.symm_apply_apply _))
    have eb : (⟨e.toDiffeomorph.symm b, (hface _).1 (by
        rw [e.toDiffeomorph.apply_symm_apply]
        exact b.2)⟩ : P.cob.faces.face 1) = ⟨_, hb'⟩ :=
      Subtype.ext ((congrArg e.toDiffeomorph.symm (hb.symm.trans (hQ _))).trans
        (e.toDiffeomorph.symm_apply_apply _))
    refine ⟨⟨_, ha'⟩, ⟨_, hb'⟩, ⟨ha1, rfl⟩, ⟨hb1, rfl⟩, ?_, fun c hc0 hc => ?_, ?_⟩
    · rw [← ea, ← eb]
      exact congrArg hψ.connectedComponentsMap hab
    · rw [← ea] at hc ⊢
      rw [← eb]
      have hm : ConnectedComponents.mk (fwd c) = ConnectedComponents.mk a := by
        rw [← hfb a]
        exact congrArg hφ.connectedComponentsMap hc
      rcases honly (fwd c) ((hface0 _).2 hc0) hm with h | h
      · exact Or.inl ((hbf c).symm.trans (congrArg back h))
      · exact Or.inr ((hbf c).symm.trans (congrArg back h))
    · rw [← hγ]
      exact (hcol ⟨_, ha'⟩ a (ha.symm.trans (hQ _))).symm

/-- The open boundary permutation of a morphism may be read off any of its representatives: the
existential over representatives does not depend on the one chosen. -/
theorem OpenClosedObject.Hom.isOpenBoundaryPermutation_mk_iff {S : Type v}
    {x y : OpenClosedObject S} (P : OpenClosedObject.HomRep.{u} x y)
    (σ : Equiv.Perm (x.openIntervals y)) (γ : x.openIntervals y → S) :
    OpenClosedObject.Hom.IsOpenBoundaryPermutation (Quot.mk _ P) σ γ ↔
      P.IsOpenBoundaryPermutation σ γ := by
  refine ⟨?_, fun h => ⟨P, rfl, h⟩⟩
  rintro ⟨Q, hQ, h⟩
  have key : ∀ Q P : OpenClosedObject.HomRep.{u} x y,
      Relation.EqvGen (fun P Q : OpenClosedObject.HomRep.{u} x y =>
        P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) Q P →
      (Q.IsOpenBoundaryPermutation σ γ ↔ P.IsOpenBoundaryPermutation σ γ) := by
    intro Q P hr
    induction hr with
    | rel _ _ hr => exact OpenClosedObject.HomRep.isOpenBoundaryPermutation_congr hr σ γ
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key Q P (Quot.eq.1 hQ)).1 h

/-- A special Morse function is `1` on the target `C_m⃗`. -/
theorem OpenClosedObject.HomRep.IsSpecialMorseFunction.eq_one_of_mem_target {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y} {f : P.cob.carrier → ℝ}
    (hf : P.IsSpecialMorseFunction f) (q : x.blackBoundary y)
    (hq : (q : ℝ²) ∈ stdOneManifold x.length y.seq) : f (P.chart q) = 1 :=
  (hf.2.2.2.1 _).2 ⟨q, hq, rfl⟩

/-- A special Morse function has non-zero differential on the black boundary. -/
theorem OpenClosedObject.HomRep.IsSpecialMorseFunction.mfderiv_ne_zero {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y} {f : P.cob.carrier → ℝ}
    (hf : P.IsSpecialMorseFunction f) (q : x.blackBoundary y) :
    mfderiv (𝓠 2) 𝓘(ℝ, ℝ) f (P.chart q) ≠ 0 := by
  intro h0
  apply hf.2.2.2.2.1 q
  intro hs
  obtain ⟨w, hw⟩ := hs (1 : ℝ)
  rw [h0] at hw
  have h01 : (0 : ℝ) = 1 := hw
  norm_num at h01

/-- Every point of the black boundary is a critical point of a special Morse function in the
sense of the inward tangent cone: the function is least on the source and greatest on the
target. On `C_n⃗` and `C_m⃗` the definition therefore asks for a surjective derivative. -/
theorem OpenClosedObject.HomRep.IsSpecialMorseFunction.isConeCriticalPoint_chart {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y} {f : P.cob.carrier → ℝ}
    (hf : P.IsSpecialMorseFunction f) (q : x.blackBoundary y) :
    IsConeCriticalPoint (𝓠 2) f (P.chart q) := by
  have hmd : MDifferentiableAt (𝓠 2) 𝓘(ℝ, ℝ) f (P.chart q) :=
    hf.1.mdifferentiableAt (by simp)
  rcases q.2 with hq | hq
  · have h0 : f (P.chart q) = 0 := (hf.2.2.1 _).2 ⟨q, hq, rfl⟩
    exact Manifold.isConeCriticalPoint_of_forall_le _ hmd fun p => h0 ▸ (hf.2.1 p).1
  · have h1 : f (P.chart q) = 1 := (hf.2.2.2.1 _).2 ⟨q, hq, rfl⟩
    exact Manifold.isConeCriticalPoint_of_forall_ge _ hmd fun p => h1 ▸ (hf.2.1 p).2

/-- The first piece of `T_{(a,0)}(C_n⃗)` passes through `(a + 5/4, 0)`. -/
theorem stdOneManifold_mem_first (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (hk : 0 < k) :
    !₂[(a : ℝ) + 5 / 4, 0] ∈ stdOneManifold a n := by
  simp only [stdOneManifold, mem_iUnion]
  refine ⟨⟨0, hk⟩, ?_⟩
  split_ifs
  · norm_num
  · norm_num
    constructor <;> linarith

/-- Non-instance: with non-empty source and target, no constant function is special Morse. -/
theorem OpenClosedObject.HomRep.not_isSpecialMorseFunction_const {S : Type v}
    {x y : OpenClosedObject S} (P : OpenClosedObject.HomRep.{u} x y) (hx : 0 < x.length)
    (hy : 0 < y.length) (c : ℝ) : ¬ P.IsSpecialMorseFunction fun _ => c := by
  rintro ⟨-, -, h0, h1, -⟩
  have hs := stdOneManifold_mem_first 0 x.seq hx
  have ht := stdOneManifold_mem_first x.length y.seq hy
  have e0 : c = 0 := (h0 (P.chart ⟨_, Or.inl hs⟩)).2 ⟨⟨_, Or.inl hs⟩, hs, rfl⟩
  have e1 : c = 1 := (h1 (P.chart ⟨_, Or.inr ht⟩)).2 ⟨⟨_, Or.inr ht⟩, ht, rfl⟩
  rw [e0] at e1
  exact zero_ne_one e1

/-- The ten generators have pairwise distinct types `n⃗ → m⃗` (so Proposition 3.8 can name each by
its type). -/
theorem OpenClosedGenerator.seq_injective :
    Function.Injective fun g : OpenClosedGenerator => (g.sourceSeq, g.targetSeq) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The generators come in reversed pairs (`μ`/`Δ`, `η`/`ε`, `ı`/`ı*`). -/
theorem OpenClosedGenerator.exists_reverse (g : OpenClosedGenerator) :
    ∃ g' : OpenClosedGenerator, g'.sourceSeq = g.targetSeq ∧ g'.targetSeq = g.sourceSeq := by
  cases g
  exacts [⟨.comulClosed, rfl, rfl⟩, ⟨.mulClosed, rfl, rfl⟩, ⟨.counitClosed, rfl, rfl⟩,
    ⟨.unitClosed, rfl, rfl⟩, ⟨.comulOpen, rfl, rfl⟩, ⟨.mulOpen, rfl, rfl⟩,
    ⟨.counitOpen, rfl, rfl⟩, ⟨.unitOpen, rfl, rfl⟩, ⟨.cozipper, rfl, rfl⟩, ⟨.zipper, rfl, rfl⟩]

/-- `σ_{μ_A} = (0 2 1)`: in the planar `μ_A` the end of the left source interval `0` runs to the
start of the target `2`, the end of `2` to the start of the right source interval `1`, and the end
of `1` to the start of `0`. -/
theorem OpenClosedGenerator.openBoundaryPerm_mulOpen :
    ∀ i, ((OpenClosedGenerator.mulOpen.openBoundaryPerm i).1 : ℕ) = ((i.1 : ℕ) + 2) % 3 := by
  decide

/-- `σ_{Δ_A} = (0 1 2)`: source `0` to the left target `1`, `1` to the right target `2`, `2` back
to `0`. -/
theorem OpenClosedGenerator.openBoundaryPerm_comulOpen :
    ∀ i, ((OpenClosedGenerator.comulOpen.openBoundaryPerm i).1 : ℕ) = ((i.1 : ℕ) + 1) % 3 := by
  decide

/-- Non-instance: `μ_A ∘ σ` (the two source intervals swapped) has a different open boundary
permutation from `μ_A` (`A` is not commutative), so `IsRealisedBy` separates them. -/
theorem OpenClosedGenerator.openBoundaryPerm_mulOpen_ne_swap :
    let τ : Equiv.Perm ((OpenClosedObject.ofSeq mulOpen.sourceSeq.get).openIntervals
      (OpenClosedObject.ofSeq mulOpen.targetSeq.get)) :=
      Equiv.Perm.subtypePerm (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) (by decide)
    τ * OpenClosedGenerator.mulOpen.openBoundaryPerm * τ ≠
      OpenClosedGenerator.mulOpen.openBoundaryPerm := by
  decide

/-- Each model surface contains a point. -/
theorem OpenClosedGenerator.shape_nonempty (g : OpenClosedGenerator) : g.shape.Nonempty := by
  cases g
  case zipper => exact ⟨2, by norm_num [OpenClosedGenerator.shape]⟩
  case cozipper => exact ⟨2, by norm_num [OpenClosedGenerator.shape]⟩
  all_goals exact ⟨0, by norm_num [OpenClosedGenerator.shape]⟩

/-- A realiser of `g` has a non-empty representative. -/
theorem OpenClosedGenerator.IsRealisedBy.exists_nonempty {g : OpenClosedGenerator}
    {f : OpenClosedObject.Hom.{u} (OpenClosedObject.ofSeq g.sourceSeq.get)
      (OpenClosedObject.ofSeq g.targetSeq.get)} (h : g.IsRealisedBy f) :
    ∃ P : OpenClosedObject.HomRep.{u} _ _, Quot.mk _ P = f ∧ Nonempty P.cob.carrier := by
  obtain ⟨P, hP, ⟨e⟩, -⟩ := h
  exact ⟨P, hP, ⟨e.symm ⟨_, g.shape_nonempty.some_mem⟩⟩⟩

/-- A realiser of `μ_A` joins the end of the left source interval (position `0`) to the start of
the target interval (position `2`) by an arc of `∂₁`, as in the picture (3.25). -/
theorem OpenClosedGenerator.IsRealisedBy.mulOpen_arc
    {f : OpenClosedObject.Hom.{u} (OpenClosedObject.ofSeq mulOpen.sourceSeq.get)
      (OpenClosedObject.ofSeq mulOpen.targetSeq.get)}
    (h : mulOpen.IsRealisedBy f) :
    ∃ P : OpenClosedObject.HomRep.{u} _ _, Quot.mk _ P = f ∧ ∃ a b : P.cob.faces.face 1,
      (∃ hq, P.chart ⟨(OpenClosedObject.ofSeq mulOpen.sourceSeq.get).intervalPoint 0 1, hq⟩ = a) ∧
      (∃ hq, P.chart ⟨(OpenClosedObject.ofSeq mulOpen.sourceSeq.get).intervalPoint 2 0, hq⟩ = b) ∧
      ConnectedComponents.mk a = ConnectedComponents.mk b := by
  obtain ⟨P, hP, -, hσ⟩ := h
  obtain ⟨a, b, ha, hb, hab, -⟩ := hσ ⟨⟨0, by decide⟩, by decide⟩
  exact ⟨P, hP, a, b, ha, hb, hab⟩

namespace GeneratorDecomposition

/-- The recursion defining the height. -/
theorem height_eq (D : GeneratorDecomposition) (v : D.Occ) :
    D.height v = if (D.below v).Nonempty then 1 + ∑ u ∈ D.below v, D.height u else 0 := by
  rw [height, WellFounded.fix_eq]
  simp only [Finset.sum_attach]

/-- A generator glued to nothing below (its source the arbitrary `X`) has height `0`. -/
theorem height_eq_zero_of_input_eq_none (D : GeneratorDecomposition) (v : D.Occ)
    (h : ∀ i, D.input v i = none) : D.height v = 0 := by
  have : D.below v = ∅ := by
    ext u
    simp [below, h]
  rw [height_eq, this]
  simp

/-- Two branches: `h(μ) = h(Y) + h(Z) + 1 = 3` (each `Δ` has height `1`), not `1 + max = 2`. -/
theorem treeDecomposition_height : treeDecomposition.height (0 : Fin 5) = 3 := by
  have h3 : treeDecomposition.height (3 : Fin 5) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have h4 : treeDecomposition.height (4 : Fin 5) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have b0 : treeDecomposition.below (0 : Fin 5) = ({1, 2} : Finset (Fin 5)) := by decide
  have b1 : treeDecomposition.below (1 : Fin 5) = ({3} : Finset (Fin 5)) := by decide
  have b2 : treeDecomposition.below (2 : Fin 5) = ({4} : Finset (Fin 5)) := by decide
  have h1 : treeDecomposition.height (1 : Fin 5) = 1 := by rw [height_eq, b1]; simp [h3]
  have h2 : treeDecomposition.height (2 : Fin 5) = 1 := by rw [height_eq, b2]; simp [h4]
  rw [height_eq, b0]
  simp [h1, h2]

end GeneratorDecomposition

/-- For `(1) → (1)`: the target interval (centre `(2, 0)` in `C_n⃗* ⊔ C_n⃗'`) sits at height `1`
directly above the source interval (centre `(1, 0)`), which stays on the bottom edge. -/
theorem OpenClosedObject.stripPosition_ofSeq :
    (OpenClosedObject.ofSeq ![(1 : Fin 2)]).stripPosition !₂[2, 0] = !₂[1, 1] ∧
      (OpenClosedObject.ofSeq ![(1 : Fin 2)]).stripPosition !₂[1, 0] = !₂[1, 0] := by
  constructor
  · rw [OpenClosedObject.stripPosition,
      if_neg fun h : (!₂[2, 0] : ℝ²) ∈ stdOneManifold 0
          (OpenClosedObject.ofSeq ![(1 : Fin 2)]).seq => by
        have := ((OpenClosedStrip.mem_stdOneManifold_interval 0 _).1 h).2.2
        norm_num at this]
    ext i
    fin_cases i <;> norm_num [OpenClosedObject.ofSeq]
  · rw [OpenClosedObject.stripPosition,
      if_pos (show (!₂[1, 0] : ℝ²) ∈ stdOneManifold 0
          (OpenClosedObject.ofSeq ![(1 : Fin 2)]).seq from
        (OpenClosedStrip.mem_stdOneManifold_interval 0 _).2 (by norm_num))]

/-- No two points of the black boundary have the same place. -/
theorem OpenClosedObject.injOn_stripPosition {S : Type*} (x y : OpenClosedObject S) :
    InjOn x.stripPosition (x.blackBoundary y) := by
  have hb {a k : ℕ} {n : Fin k → Fin 2} {p : ℝ²} (hp : p ∈ stdOneManifold a n) :
      -(1 / 4) ≤ p 1 ∧ p 1 ≤ 1 / 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    split_ifs at hj
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hj
    · rw [hj.1]
      norm_num
  intro p hp q hq h
  have hp1 := hp.elim hb hb
  have hq1 := hq.elim hb hb
  by_cases ep : p ∈ stdOneManifold 0 x.seq <;> by_cases eq : q ∈ stdOneManifold 0 x.seq <;>
    simp only [stripPosition, ep, eq, if_true, if_false] at h
  · exact h
  · have h1 : p 1 = q 1 + 1 := congrArg (· 1) h
    linarith
  · have h1 : p 1 + 1 = q 1 := congrArg (· 1) h
    linarith
  · have h0 : p 0 - x.length = q 0 - x.length := congrArg (· 0) h
    have h1 : p 1 + 1 = q 1 + 1 := congrArg (· 1) h
    ext i
    fin_cases i
    · exact sub_left_injective h0
    · exact add_left_injective 1 h1

/-- Degenerate: the empty cobordism `() → ()` is both purely open and purely closed. -/
theorem OpenClosedObject.Hom.isPurelyOpen_isPurelyClosed_empty (S : Type*) :
    OpenClosedObject.IsPurelyOpen
        (Quot.mk _ (emptyHomRep S) : OpenClosedObject.Hom.{0} (emptyObject S) (emptyObject S)) ∧
      OpenClosedObject.IsPurelyClosed
        (Quot.mk _ (emptyHomRep S) : OpenClosedObject.Hom.{0} (emptyObject S) (emptyObject S)) :=
  ⟨⟨fun j => j.elim0, fun j => j.elim0, _, rfl, fun p => (p : Empty).elim⟩,
    ⟨fun j => j.elim0, fun j => j.elim0, _, rfl, ⟨fun p => (p.1 : Empty).elim⟩⟩⟩

/-- Non-instance: a representative with a point of `∂₁` is not purely closed. -/
theorem OpenClosedObject.HomRep.not_isPurelyClosed_of_nonempty {S : Type v}
    {x y : OpenClosedObject S} (P : OpenClosedObject.HomRep.{u} x y)
    (h : (P.cob.faces.face 1).Nonempty) : ¬ P.IsPurelyClosed :=
  fun hP => IsEmpty.false (self := hP) ⟨_, h.some_mem⟩

/-- A purely closed representative has no windows: the window cylinder `ı* ∘ ı` and the window disc
`ε_A ∘ η_A` are not in `2Cob^closed`. -/
theorem OpenClosedObject.HomRep.IsPurelyClosed.windowNumber_eq_zero {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y} (hP : P.IsPurelyClosed)
    (s : S) : P.cob.windowNumber s = 0 := by
  have : IsEmpty (ConnectedComponents (P.cob.faces.face 1)) :=
    ⟨fun c => IsEmpty.false (self := hP) (ConnectedComponents.surjective_coe c).choose⟩
  rw [OpenClosedCobordism.windowNumber, Set.eq_empty_of_isEmpty
    {c : ConnectedComponents (P.cob.faces.face 1) | _}, Set.ncard_empty]

/-- A purely closed morphism lies between purely closed objects (the ends of an interval of `∂₀`
lie on `∂₁`). -/
theorem OpenClosedObject.HomRep.IsPurelyClosed.isPurelyClosed_source_target {S : Type v}
    {x y : OpenClosedObject S} {P : OpenClosedObject.HomRep.{u} x y} (hP : P.IsPurelyClosed) :
    (∀ j, x.seq j = 0) ∧ (∀ j, y.seq j = 0) := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_contra hj <;>
    [obtain ⟨-, -, -, -, φ, ⟨h₁, -⟩, -⟩ := P.equips_source j (by omega);
     obtain ⟨-, -, -, -, φ, ⟨h₁, -⟩, -⟩ := P.equips_target j (by omega)] <;>
    exact IsEmpty.false (self := hP) ⟨_, h₁⟩

/-- Non-instance: a non-empty representative with empty `∂₁` (a closed surface, e.g. the sphere
`() → ()`) is not purely open. -/
theorem OpenClosedObject.HomRep.not_isPurelyOpen_of_isEmpty {S : Type v}
    {x y : OpenClosedObject S} (P : OpenClosedObject.HomRep.{u} x y) [Nonempty P.cob.carrier]
    (h : IsEmpty (P.cob.faces.face 1)) : ¬ P.IsPurelyOpen := by
  intro hP
  obtain ⟨q, -, hq⟩ := hP (Classical.arbitrary _)
  exact h.false ⟨q, hq⟩

/-- `2Cob^planar ⊆ 2Cob^open`: every planar morphism is purely open. -/
theorem OpenClosedObject.Hom.IsPlanar.isPurelyOpen {S : Type v} {x y : OpenClosedObject S}
    {f : OpenClosedObject.Hom.{u} x y} (h : f.IsPlanar) : OpenClosedObject.IsPurelyOpen f :=
  let ⟨hx, hy, P, hP, ho, _⟩ := h
  ⟨hx, hy, P, hP, ho⟩

namespace OpenClosedGeneratorsSanity

/-- The empty morphism `() → ()`, the class of the empty cobordism. -/
def emptyHom : OpenClosedObject.Hom.{0} (emptyObject Unit) (emptyObject Unit) :=
  Quot.mk _ (emptyHomRep Unit)

/-- A cobordism with empty carrier has genus `0` (the value coincides with the fallback `0`; no
surface with a handle is constructible in this library).
Catalogue: qt-def-genus-of-a-cobordism. -/
theorem genus_eq_zero_of_isEmpty {S : Type v} (C : OpenClosedCobordism.{u} S)
    [IsEmpty C.carrier] : OpenClosedCobordism.genus C = 0 := by
  have : {n | ∃ c : Fin n → Circle → C.carrier,
      IsNonseparatingCurveSystem ((𝓠 2).boundary C.carrier) c} = {0} := by
    ext n
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨c, -⟩
      cases n with
      | zero => rfl
      | succ n => exact isEmptyElim (c 0 1)
    · rintro rfl
      refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun x => isEmptyElim x⟩
      intro i
      exact i.elim0
  unfold OpenClosedCobordism.genus
  rw [this, csSup_singleton]

/-- Hypothesis on the input: a morphism all of whose representatives have empty carrier has genus
`0` (the value coincides with the fallback `0`).
Catalogue: qt-def-genus-of-a-cobordism. -/
theorem hom_genus_eq_zero_of_forall_isEmpty {S : Type v} {x y : OpenClosedObject S}
    (f : OpenClosedObject.Hom.{u} x y)
    (h : ∀ P : OpenClosedObject.HomRep.{u} x y, Quot.mk _ P = f → IsEmpty P.cob.carrier) :
    OpenClosedObject.Hom.genus f = 0 := by
  have : {g | ∃ P : OpenClosedObject.HomRep.{u} x y, Quot.mk _ P = f ∧ P.cob.genus = g} =
      {0} := by
    ext g
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩
      have := h P hP
      exact genus_eq_zero_of_isEmpty _
    · rintro rfl
      obtain ⟨P, hP⟩ := Quot.exists_rep f
      have := h P hP
      exact ⟨P, hP, genus_eq_zero_of_isEmpty _⟩
  unfold OpenClosedObject.Hom.genus
  rw [this, csSup_singleton]

/-- Test (hypothesis on the input): if the coloured boundary `∂₁C` is one circle, coloured `s`,
then `ω(C)(s) = 1`, not the fallback `0` (of an empty set or of an infinite count).
Catalogue: qt-def-window-number. -/
theorem windowNumber_test_of_circle {S : Type v} (C : OpenClosedCobordism.{u} S) (s : S)
    (e : C.faces.face 1 ≃ₜ Circle) (hγ : ∀ c, C.colouring c = s) :
    OpenClosedCobordism.windowNumber C s = 1 := by
  have : ConnectedSpace (C.faces.face 1) := e.symm.surjective.connectedSpace e.symm.continuous
  have hset : {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)} = univ := by
    refine eq_univ_of_forall fun c => ⟨hγ c, ?_⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨x, rfl, ⟨(Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
      ((Homeomorph.Set.univ _).trans e)⟩⟩
  rw [OpenClosedCobordism.windowNumber, hset, Set.ncard_univ, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨ConnectedComponents.mk (e.symm 1)⟩⟩

/-- Test (hypothesis on the input): if every representative of `f` has `∂₁` one circle coloured
`s`, then `ω(f)(s) = 1`, not the fallback `0`.
Catalogue: qt-def-window-number. -/
theorem hom_windowNumber_test_of_circle {S : Type v} {x y : OpenClosedObject S}
    (f : OpenClosedObject.Hom.{u} x y) (s : S)
    (h : ∀ P : OpenClosedObject.HomRep.{u} x y, Quot.mk _ P = f →
      Nonempty (P.cob.faces.face 1 ≃ₜ Circle) ∧ ∀ c, P.cob.colouring c = s) :
    OpenClosedObject.Hom.windowNumber f s = 1 := by
  have : {k | ∃ P : OpenClosedObject.HomRep.{u} x y, Quot.mk _ P = f ∧
      P.cob.windowNumber s = k} = {1} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨⟨e⟩, hγ⟩ := h P hP
      exact windowNumber_test_of_circle _ s e hγ
    · rintro rfl
      obtain ⟨P, hP⟩ := Quot.exists_rep f
      obtain ⟨⟨e⟩, hγ⟩ := h P hP
      exact ⟨P, hP, windowNumber_test_of_circle _ s e hγ⟩
  unfold OpenClosedObject.Hom.windowNumber
  rw [this, csSup_singleton]

/-- For `(1) → ·` the source interval at position `0` ends (time `1`) at `(3/4, 0)` and the
target position `1` starts (time `0`) at `(7/4, 0)`, not at the fallback `0`.
Catalogue: qt-def-open-boundary-permutation. -/
theorem intervalPoint_test :
    OpenClosedObject.intervalPoint (OpenClosedObject.ofSeq ![(1 : Fin 2)]) 0 1 = !₂[3 / 4, 0] ∧
      OpenClosedObject.intervalPoint (OpenClosedObject.ofSeq ![(1 : Fin 2)]) 1 0 =
        !₂[7 / 4, 0] := by
  constructor
  · rw [OpenClosedObject.intervalPoint, if_pos (by simp [OpenClosedObject.ofSeq])]
    ext i
    fin_cases i <;> norm_num
  · rw [OpenClosedObject.intervalPoint, if_neg (by simp [OpenClosedObject.ofSeq])]
    ext i
    fin_cases i <;> norm_num

/-- Test, one direction: on the empty representative `() → ()` (no intervals) every `(σ, γ∂)` is
the open boundary permutation, so the predicate is not always false (always true is not excluded).
Catalogue: qt-def-open-boundary-permutation. -/
theorem isOpenBoundaryPermutation_emptyHomRep
    (σ : Equiv.Perm ((emptyObject Unit).openIntervals (emptyObject Unit)))
    (γ : (emptyObject Unit).openIntervals (emptyObject Unit) → Unit) :
    OpenClosedObject.HomRep.IsOpenBoundaryPermutation (emptyHomRep Unit) σ γ :=
  fun i => i.1.elim0

/-- Test, one direction: the empty morphism `() → ()` has every `(σ, γ∂)` as open boundary
permutation, so the predicate is not always false (always true is not excluded).
Catalogue: qt-def-open-boundary-permutation. -/
theorem hom_isOpenBoundaryPermutation_emptyHom
    (σ : Equiv.Perm ((emptyObject Unit).openIntervals (emptyObject Unit)))
    (γ : (emptyObject Unit).openIntervals (emptyObject Unit) → Unit) :
    OpenClosedObject.Hom.IsOpenBoundaryPermutation emptyHom σ γ :=
  ⟨_, rfl, isOpenBoundaryPermutation_emptyHomRep σ γ⟩

/-- Test, one direction: the empty morphism `() → ()` is planar (the empty embedding), so
`Hom.IsPlanar` is not always false (always true is not excluded).
Catalogue: qt-def-open-closed-and-planar-open-cobordism-subcategories. -/
theorem hom_isPlanar_emptyHom : OpenClosedObject.Hom.IsPlanar emptyHom :=
  ⟨fun j => j.elim0, fun j => j.elim0, _, rfl, fun p => (p : Empty).elim, fun p => (p : Empty).elim,
    (IsOpenEmbedding.of_isEmpty (X := Empty) _).isEmbedding, fun p => (p : Empty).elim,
    isEmptyElim⟩

end OpenClosedGeneratorsSanity

namespace OpenClosedGeneratorsSanity

/-- The closed handle (occurrence 0), one letter, glued over an `η_C` (1). -/
abbrev closedHandleOverUnit : GeneratorDecomposition where
  Occ := Fin 2
  gen := ![.closedHandle, .basic .unitClosed]
  input v _ := if v = 0 then some ⟨1, ⟨0, Nat.one_pos⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)
  reduced := by decide

/-- The open handle (occurrence 0), one letter, glued over an `η_A` (1). -/
abbrev openHandleOverUnit : GeneratorDecomposition where
  Occ := Fin 2
  gen := ![.openHandle, .basic .unitOpen]
  input v _ := if v = 0 then some ⟨1, ⟨0, Nat.one_pos⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)
  reduced := by decide

end OpenClosedGeneratorsSanity

namespace GeneratorDecomposition

/-- The closed handle over `η_C` has height `1 + h(η_C) = 1`: the handle is one letter. A handle
spelled out as `μ_C` on both outputs of one `Δ_C` would have height `2`, but such a spelled-out
handle is not `reduced`.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem closedHandleOverUnit_height : closedHandleOverUnit.height (0 : Fin 2) = 1 := by
  have h1 : closedHandleOverUnit.height (1 : Fin 2) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have b0 : closedHandleOverUnit.below (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [height_eq, b0]
  simp [h1]

/-- The open handle over `η_A` has height `1 + h(η_A) = 1`.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem openHandleOverUnit_height : openHandleOverUnit.height (0 : Fin 2) = 1 := by
  have h1 : openHandleOverUnit.height (1 : Fin 2) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have b0 : openHandleOverUnit.below (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [height_eq, b0]
  simp [h1]

/-- A designated composite counts one level: a closed handle glued over one `Y` has height
`1 + h(Y)` (Definition 3.21, third bullet), not the `2 + h(Y)` of the spelled-out `μ_C ∘ Δ_C`.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem height_closedHandle_eq (D : GeneratorDecomposition) (v u : D.Occ)
    (_hv : D.gen v = .closedHandle) (hb : D.below v = {u}) : D.height v = 1 + D.height u := by
  rw [height_eq, hb]
  simp

/-- Non-instance: no decomposition spells the closed handle out, a `μ_C` all of whose inputs
come from one `Δ_C` (the written-out handle over `η_C` is shut out; the letter stands for it).
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem not_writtenOut_closedHandle (D : GeneratorDecomposition) (u v : D.Occ)
    (hu : D.gen u = .basic .comulClosed) (hv : D.gen v = .basic .mulClosed) :
    ¬ ∀ i, (D.input v i).map Sigma.fst = some u :=
  (D.reduced u v).1 hu hv

end GeneratorDecomposition

namespace OpenClosedGeneratorsSanity

/-- The composite `ı* ∘ ı` (occurrence 0), one letter, glued over an `η_C` (1). -/
abbrev zipperCozipperOverClosedUnit : GeneratorDecomposition where
  Occ := Fin 2
  gen := ![.zipperCozipper, .basic .unitClosed]
  input v _ := if v = 0 then some ⟨1, ⟨0, Nat.one_pos⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)
  reduced := by decide

/-- `ı` (occurrence 0) on the output of an `ı*` (1), glued over an `η_A` (2): the composite
`ı ∘ ı* : (1) → (1)` spelled out, which is no designated letter. -/
abbrev writtenOutCozipperZipper : GeneratorDecomposition where
  Occ := Fin 3
  gen := ![.basic .zipper, .basic .cozipper, .basic .unitOpen]
  input v _ := if v = 0 then some ⟨1, ⟨0, Nat.one_pos⟩⟩
    else if v = 1 then some ⟨2, ⟨0, Nat.one_pos⟩⟩ else none
  input_seq := by decide
  input_inj := by decide
  wf := wellFounded_of_lt _ (by decide)
  reduced := by decide

end OpenClosedGeneratorsSanity

/-- Five letters have one input, a circle (`Δ_C`, `ε_C`, `ı`, the closed handle and `ı* ∘ ı`);
the ten generators alone give three.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem DecompositionGenerator.card_sourceSeq_closed :
    (Finset.univ.filter fun g : DecompositionGenerator => g.sourceSeq = [0]).card = 5 := by
  decide

/-- Four letters have one input, an interval (`Δ_A`, `ε_A`, `ı*` and the open handle); the ten
generators alone give three.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem DecompositionGenerator.card_sourceSeq_open :
    (Finset.univ.filter fun g : DecompositionGenerator => g.sourceSeq = [1]).card = 4 := by
  decide

/-- The alphabet of a decomposition has thirteen letters: the ten generators, the closed handle,
the open handle and `ı* ∘ ı`. -/
theorem DecompositionGenerator.card_eq_thirteen : Fintype.card DecompositionGenerator = 13 := by
  decide

/-- Of the letters that are not generators, two go from the circle to the circle (the closed
handle and `ı* ∘ ı`) and one goes from the interval to the interval (the open handle). -/
theorem DecompositionGenerator.card_composites :
    (Finset.univ.filter fun g : DecompositionGenerator =>
      (∀ b, g ≠ DecompositionGenerator.basic b) ∧ g.sourceSeq = [0] ∧ g.targetSeq = [0]).card = 2 ∧
    (Finset.univ.filter fun g : DecompositionGenerator =>
      (∀ b, g ≠ DecompositionGenerator.basic b) ∧ g.sourceSeq = [1] ∧ g.targetSeq = [1]).card = 1 :=
  by decide

namespace GeneratorDecomposition

/-- The composite `ı* ∘ ı` over `η_C` has height `1 + h(η_C) = 1`. The composite over `η_A`
would be ill-typed: the composite takes a circle, and `η_A` gives an interval.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem zipperCozipperOverClosedUnit_height :
    zipperCozipperOverClosedUnit.height (0 : Fin 2) = 1 := by
  have h1 : zipperCozipperOverClosedUnit.height (1 : Fin 2) = 0 :=
    height_eq_zero_of_input_eq_none _ _ fun i => i.elim0
  have b0 : zipperCozipperOverClosedUnit.below (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [height_eq, b0]
  simp [h1]

/-- Non-instance: no decomposition spells the composite `ı* ∘ ı` out, an `ı*` whose input comes
from an `ı` (the letter stands for it).
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem not_writtenOut_zipperCozipper (D : GeneratorDecomposition) (u v : D.Occ)
    (hu : D.gen u = .basic .zipper) (hv : D.gen v = .basic .cozipper) :
    ¬ ∀ i, (D.input v i).map Sigma.fst = some u :=
  (D.reduced u v).2.2 hu hv

/-- Instance: an `ı` may take its input from an `ı*`, as `ı ∘ ı* : (1) → (1)` is no designated
composite.
Catalogue: qt-def-height-of-a-generator-in-a-cobordism-decomposition. -/
theorem exists_writtenOut_cozipperZipper :
    ∃ (D : GeneratorDecomposition) (u v : D.Occ), D.gen u = .basic .cozipper ∧
      D.gen v = .basic .zipper ∧ ∀ i, (D.input v i).map Sigma.fst = some u :=
  ⟨writtenOutCozipperZipper, 1, 0, rfl, rfl, by decide⟩

end GeneratorDecomposition

namespace OpenClosedGenerator

/-- The zipper goes from the closed object `C` to the open object `A`, the cozipper back: these are
the only generators joining the two sectors. -/
theorem zipper_cozipper_type :
    zipper.sourceSeq = [0] ∧ zipper.targetSeq = [1] ∧
      cozipper.sourceSeq = [1] ∧ cozipper.targetSeq = [0] ∧
      ∀ g : OpenClosedGenerator, g ≠ zipper → g ≠ cozipper →
        (∀ a ∈ g.sourceSeq ++ g.targetSeq, a = 0) ∨ (∀ a ∈ g.sourceSeq ++ g.targetSeq, a = 1) := by
  decide

/-- Four generators lie in the closed sector (all their boundary objects are circles) and four in
the open sector (all are intervals). -/
theorem card_closed_open :
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      ∀ a ∈ g.sourceSeq ++ g.targetSeq, a = 0).card = 4 ∧
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      ∀ a ∈ g.sourceSeq ++ g.targetSeq, a = 1).card = 4 := by
  decide

/-- Which generators are closed: the four generators all of whose boundary objects are circles
are `μ_C`, `Δ_C`, `η_C` and `ε_C`, and the four all of whose boundary objects are intervals are
`μ_A`, `Δ_A`, `η_A` and `ε_A`. -/
theorem closed_sector_open_sector :
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      ∀ a ∈ g.sourceSeq ++ g.targetSeq, a = 0) =
        {mulClosed, comulClosed, unitClosed, counitClosed} ∧
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      ∀ a ∈ g.sourceSeq ++ g.targetSeq, a = 1) =
        {mulOpen, comulOpen, unitOpen, counitOpen} := by
  decide

/-- The arities: the two multiplications have two inputs and one output, the two
comultiplications one input and two outputs, the units no input, the counits no output, and the
zipper and cozipper one of each. -/
theorem arities :
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      g.sourceSeq.length = 2 ∧ g.targetSeq.length = 1) = {mulClosed, mulOpen} ∧
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      g.sourceSeq.length = 1 ∧ g.targetSeq.length = 2) = {comulClosed, comulOpen} ∧
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      g.sourceSeq.length = 0 ∧ g.targetSeq.length = 1) = {unitClosed, unitOpen} ∧
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      g.sourceSeq.length = 1 ∧ g.targetSeq.length = 0) = {counitClosed, counitOpen} ∧
    (Finset.univ.filter fun g : OpenClosedGenerator =>
      g.sourceSeq.length = 1 ∧ g.targetSeq.length = 1) = {zipper, cozipper} := by
  decide

/-- There are ten generators. -/
theorem card_eq_ten : Fintype.card OpenClosedGenerator = 10 := by
  decide

/-- The closed multiplication has no open boundary interval, the open multiplication three, and
the zipper one: its target. -/
theorem card_openIntervals :
    Fintype.card ((OpenClosedObject.ofSeq mulClosed.sourceSeq.get).openIntervals
      (OpenClosedObject.ofSeq mulClosed.targetSeq.get)) = 0 ∧
    Fintype.card ((OpenClosedObject.ofSeq mulOpen.sourceSeq.get).openIntervals
      (OpenClosedObject.ofSeq mulOpen.targetSeq.get)) = 3 ∧
    Fintype.card ((OpenClosedObject.ofSeq zipper.sourceSeq.get).openIntervals
      (OpenClosedObject.ofSeq zipper.targetSeq.get)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl


/-- The black boundary of the generators in the plane: the source of the closed multiplication is
two circles of radius `1/4`, around `(1, 0)` and `(2, 0)` - the points `(1, 1/4)` and `(2, 1/4)`
lie on it and the centre `(1, 0)` does not; the source of the open multiplication is two
segments of the axis - it has the midpoints `(1, 0)` and `(2, 0)` and not the point
`(1, 1/4)`. -/
theorem source_mulClosed_mulOpen :
    !₂[(1 : ℝ), 1 / 4] ∈ stdOneManifold 0 mulClosed.sourceSeq.get ∧
      !₂[(2 : ℝ), 1 / 4] ∈ stdOneManifold 0 mulClosed.sourceSeq.get ∧
      !₂[(1 : ℝ), 0] ∉ stdOneManifold 0 mulClosed.sourceSeq.get ∧
      !₂[(1 : ℝ), 0] ∈ stdOneManifold 0 mulOpen.sourceSeq.get ∧
      !₂[(2 : ℝ), 0] ∈ stdOneManifold 0 mulOpen.sourceSeq.get ∧
      !₂[(1 : ℝ), 1 / 4] ∉ stdOneManifold 0 mulOpen.sourceSeq.get := by
  have key : ∀ (l : List (Fin 2)) (p : ℝ²), p ∈ stdOneManifold 0 l.get ↔
      ∃ j : ℕ, ∃ h : j < l.length,
        if l.get ⟨j, h⟩ = 0 then (p 0 - ((j : ℝ) + 1)) ^ 2 + p 1 ^ 2 = (1 / 4) ^ 2
        else p 1 = 0 ∧ p 0 ∈ Icc (((j : ℝ) + 1) - 1 / 4) ((j : ℝ) + 1 + 1 / 4) := by
    intro l p
    simp only [stdOneManifold, mem_iUnion, Nat.cast_zero, zero_add]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j.1, j.2, ?_⟩
      split_ifs at hj ⊢ with h0 <;> exact hj
    · rintro ⟨j, h, hj⟩
      refine ⟨⟨j, h⟩, ?_⟩
      split_ifs at hj ⊢ with h0 <;> exact hj
  simp only [key]
  refine ⟨⟨0, by decide, ?_⟩, ⟨1, by decide, ?_⟩, ?_, ⟨0, by decide, ?_⟩, ⟨1, by decide, ?_⟩, ?_⟩
  · rw [if_pos (by decide)]; norm_num
  · rw [if_pos (by decide)]; norm_num
  · rintro ⟨j, h, hj⟩
    have h2 : j < 2 := h
    interval_cases j <;> split_ifs at hj with h0
    · norm_num at hj
    · exact h0 rfl
    · norm_num at hj
    · exact h0 rfl
  · rw [if_neg (by decide)]; norm_num
  · rw [if_neg (by decide)]; norm_num
  · rintro ⟨j, h, hj⟩
    have h2 : j < 2 := h
    interval_cases j <;> split_ifs at hj with h0
    · exact (by decide : ¬ (1 : Fin 2) = 0) h0
    · norm_num at hj
    · exact (by decide : ¬ (1 : Fin 2) = 0) h0
    · norm_num at hj

end OpenClosedGenerator

namespace OpenClosedStrip

open SquareTwoBordism ColouredUnitSquare

variable {S : Type}

/-- Example: on the identity strip (the unit square from one open string to one open string)
the height `t` is a special Morse function. It has no critical point at all. -/
theorem isSpecialMorseFunction_height (l r : S) :
    (strip l r).IsSpecialMorseFunction fun x : Sq => (tc x : ℝ) := by
  have hg : ContDiff ℝ ∞ fun s : ℝ => s := contDiff_id
  have hd : ∀ x : Sq, HasDerivAt (fun s : ℝ => s) 1 (tc x) := fun x => hasDerivAt_id _
  refine ⟨contMDiff_tc, fun (p : Sq) => (tc p).2, fun (p : Sq) => ?_, fun (p : Sq) => ?_,
    fun q => ?_, fun (p : Sq) hp hc => ?_, fun (p : Sq) hp => ?_⟩
  · exact (show (tc p : ℝ) = 0 ↔ tc p = 0 from
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩).trans
      (exists_source_strip_chart_iff l r p).symm
  · exact (show (tc p : ℝ) = 1 ↔ tc p = 1 from
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩).trans
      (exists_target_strip_chart_iff l r p).symm
  · exact fun h => one_ne_zero ((mem_criticalSet_comp_tc_iff hg (stripMap q.1) (hd _)).1 h)
  · obtain ⟨h0, h1⟩ := (notMem_range_strip_chart_iff l r p).1 hp
    exact absurd hc (not_isConeCriticalPoint_comp_tc hg p (hd p) one_ne_zero h0 h1)
  · obtain ⟨h0, h1⟩ := (notMem_range_strip_chart_iff l r p).1 hp.1
    exact absurd hp.2 (not_isConeCriticalPoint_comp_tc hg p (hd p) one_ne_zero h0 h1)

/-- Non-example: the reversed height `1 - t` is not a special Morse function on the identity
strip. It is `1` on the source and `0` on the target. -/
theorem not_isSpecialMorseFunction_one_sub_height (l r : S) :
    ¬(strip l r).IsSpecialMorseFunction fun x : Sq => 1 - (tc x : ℝ) := by
  rintro ⟨-, -, h0, -⟩
  have h := (h0 (pt 0 0)).2 ((exists_source_strip_chart_iff l r (pt 0 0)).2 rfl)
  have h' : (1 : ℝ) - ((0 : unitInterval) : ℝ) = 0 := h
  norm_num at h'

/-- Non-example: the squared height `t²` is not a special Morse function on the identity
strip, although it is smooth, has its values in `[0, 1]`, vanishes exactly on the source and is
`1` exactly on the target: its differential vanishes along the source. -/
theorem not_isSpecialMorseFunction_height_sq (l r : S) :
    ¬(strip l r).IsSpecialMorseFunction fun x : Sq => (tc x : ℝ) ^ 2 := by
  rintro ⟨-, -, -, -, hcrit, -⟩
  obtain ⟨q, -, hq⟩ := (exists_source_strip_chart_iff l r (pt 0 0)).2 rfl
  have hd : HasDerivAt (fun s : ℝ => s ^ 2) 0 (tc (pt 0 0)) := by
    have h := hasDerivAt_pow 2 ((tc (pt 0 0) : unitInterval) : ℝ)
    have e : ((tc (pt 0 0) : unitInterval) : ℝ) = 0 := rfl
    rw [e] at h ⊢
    simpa using h
  have hc : pt 0 0 ∈ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) (fun x : Sq => (tc x : ℝ) ^ 2) :=
    (mem_criticalSet_comp_tc_iff (contDiff_id.pow 2) (pt 0 0) hd).2 rfl
  exact hcrit q (hq ▸ hc)

/-- On the identity strip a special Morse function vanishes on the bottom edge, is `1` on the
top edge, and lies strictly between `0` and `1` elsewhere. -/
theorem IsSpecialMorseFunction.strip_values {l r : S} {f : Sq → ℝ}
    (hf : (strip l r).IsSpecialMorseFunction f) (x : Sq) :
    (f x = 0 ↔ tc x = 0) ∧ (f x = 1 ↔ tc x = 1) ∧ f x ∈ Icc (0 : ℝ) 1 :=
  ⟨(hf.2.2.1 x).trans (exists_source_strip_chart_iff l r x),
    (hf.2.2.2.1 x).trans (exists_target_strip_chart_iff l r x), hf.2.1 x⟩

/-- The function `foldFun` on the unit square is `t (6 t² - 9 t + 4) + 3 s t³ (1 - t)`. -/
theorem foldFun_apply (x : Sq) :
    foldFun x = (tc x : ℝ) * (6 * (tc x : ℝ) ^ 2 - 9 * (tc x : ℝ) + 4) +
      3 * (sc x : ℝ) * (tc x : ℝ) ^ 3 * (1 - (tc x : ℝ)) := rfl

/-- Example: on the identity strip the function `t (6 t² - 9 t + 4) + 3 s t³ (1 - t)` is a
special Morse function. It has two critical points, on the left coloured edge. -/
theorem isSpecialMorseFunction_foldFun (l r : S) :
    (strip l r).IsSpecialMorseFunction foldFun :=
  fold_clauses l r

/-- Off the black boundary of the identity strip the critical points of
`t (6 t² - 9 t + 4) + 3 s t³ (1 - t)` are exactly `(0, 1/3)` and `(0, 2/3)`. -/
theorem foldFun_isConeCriticalPoint_iff (l r : S) (p : Sq) (hp : p ∉ range (strip l r).chart) :
    IsConeCriticalPoint (𝓠 2) foldFun p ↔
      (sc p : ℝ) = 0 ∧ ((tc p : ℝ) = 1 / 3 ∨ (tc p : ℝ) = 2 / 3) :=
  fold_critical_iff l r hp

/-- The critical points `(0, 1/3)` and `(0, 2/3)` of `t (6 t² - 9 t + 4) + 3 s t³ (1 - t)` on
the identity strip are non-degenerate, with the distinct critical values `5/9` and `4/9`; the
derivative of the function is surjective at both, they are critical for the inward tangent
cone only. -/
theorem foldFun_critical_points (l r : S) :
    ∃ p q : Sq, (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 3 ∧ (sc q : ℝ) = 0 ∧ (tc q : ℝ) = 2 / 3 ∧
      p ∉ range (strip l r).chart ∧ q ∉ range (strip l r).chart ∧
      HasNondegenerateKernelHessianAt (𝓠 2) foldFun p ∧
      HasNondegenerateKernelHessianAt (𝓠 2) foldFun q ∧
      p ∉ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) foldFun ∧ q ∉ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) foldFun ∧
      foldFun p = 5 / 9 ∧ foldFun q = 4 / 9 :=
  fold_two_critical_points l r

/-- The function `flatFun` on the unit square is
`1/2 + 4 (t - 1/2)³ + s² t (1 - t) (t - 1/2)`. -/
theorem flatFun_apply (x : Sq) :
    flatFun x = 1 / 2 + 4 * ((tc x : ℝ) - 1 / 2) ^ 3 +
      (sc x : ℝ) ^ 2 * (tc x : ℝ) * (1 - (tc x : ℝ)) * ((tc x : ℝ) - 1 / 2) := rfl

/-- On the identity strip the function `1/2 + 4 (t - 1/2)³ + s² t (1 - t) (t - 1/2)` meets
every clause of a special Morse function other than the non-degeneracy of the critical points:
it is smooth with values in `[0, 1]`, vanishes exactly on the source, is `1` exactly on the
target, has no critical point on the black boundary, and is injective on its critical points
off the black boundary. -/
theorem flatFun_clauses_but_nondegeneracy (l r : S) :
    ContMDiff (𝓠 2) 𝓘(ℝ, ℝ) ∞ flatFun ∧ (∀ p, flatFun p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, flatFun p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : ℝ²) ∈ stdOneManifold 0 (stringObject l r).seq ∧ (strip l r).chart q = p) ∧
      (∀ p, flatFun p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : ℝ²) ∈ stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ q, (strip l r).chart q ∉ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) flatFun) ∧
      InjOn flatFun {p | p ∉ range (strip l r).chart ∧ IsConeCriticalPoint (𝓠 2) flatFun p} :=
  flat_clauses l r

/-- The point `(0, 1/2)` of the identity strip, off the black boundary, is a critical point of
`1/2 + 4 (t - 1/2)³ + s² t (1 - t) (t - 1/2)` and a degenerate one: the derivative and the
Hessian of the function vanish there. -/
theorem flatFun_degenerate_critical_point (l r : S) :
    ∃ p : Sq, (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 2 ∧ p ∉ range (strip l r).chart ∧
      IsConeCriticalPoint (𝓠 2) flatFun p ∧ ¬HasNondegenerateKernelHessianAt (𝓠 2) flatFun p :=
  flat_degenerate l r

/-- Non-example: `1/2 + 4 (t - 1/2)³ + s² t (1 - t) (t - 1/2)` is not a special Morse function
on the identity strip. Its critical point `(0, 1/2)` is degenerate. -/
theorem not_isSpecialMorseFunction_flatFun (l r : S) :
    ¬(strip l r).IsSpecialMorseFunction flatFun := by
  intro h
  obtain ⟨p, -, -, hp, hc, hn⟩ := flat_degenerate l r
  exact hn (h.2.2.2.2.2.1 p hp hc)

/-- The function `twinFun` on the unit square is `t + 2 (1 - 2 s)² t (1 - t) (1 - 2 t)`. -/
theorem twinFun_apply (x : Sq) :
    twinFun x = (tc x : ℝ) + 2 * (1 - 2 * (sc x : ℝ)) ^ 2 *
      ((tc x : ℝ) * (1 - (tc x : ℝ)) * (1 - 2 * (tc x : ℝ))) := rfl

/-- On the identity strip the function `t + 2 (1 - 2 s)² t (1 - t) (1 - 2 t)` meets every
clause of a special Morse function other than the distinct critical values: it is smooth with
values in `[0, 1]`, vanishes exactly on the source, is `1` exactly on the target, has no
critical point on the black boundary, and all its critical points off the black boundary are
non-degenerate. -/
theorem twinFun_clauses_but_distinct_values (l r : S) :
    ContMDiff (𝓠 2) 𝓘(ℝ, ℝ) ∞ twinFun ∧ (∀ p, twinFun p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, twinFun p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : ℝ²) ∈ stdOneManifold 0 (stringObject l r).seq ∧ (strip l r).chart q = p) ∧
      (∀ p, twinFun p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : ℝ²) ∈ stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ q, (strip l r).chart q ∉ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) twinFun) ∧
      ∀ p ∉ range (strip l r).chart, IsConeCriticalPoint (𝓠 2) twinFun p →
        HasNondegenerateKernelHessianAt (𝓠 2) twinFun p :=
  twin_clauses l r

/-- The points `(0, 1/2)` and `(1, 1/2)` of the identity strip, off the black boundary, are
two non-degenerate critical points of `t + 2 (1 - 2 s)² t (1 - t) (1 - 2 t)` with the same
critical value `1/2`. -/
theorem twinFun_critical_points_same_value (l r : S) :
    ∃ p q : Sq, (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 2 ∧ (sc q : ℝ) = 1 ∧ (tc q : ℝ) = 1 / 2 ∧
      p ∉ range (strip l r).chart ∧ q ∉ range (strip l r).chart ∧
      HasNondegenerateKernelHessianAt (𝓠 2) twinFun p ∧
      HasNondegenerateKernelHessianAt (𝓠 2) twinFun q ∧
      twinFun p = 1 / 2 ∧ twinFun q = 1 / 2 :=
  twin_same_value l r

/-- Non-example: `t + 2 (1 - 2 s)² t (1 - t) (1 - 2 t)` is not a special Morse function on the
identity strip. Its two critical points `(0, 1/2)` and `(1, 1/2)` have the same value. -/
theorem not_isSpecialMorseFunction_twinFun (l r : S) :
    ¬(strip l r).IsSpecialMorseFunction twinFun :=
  fun h => twin_not_injOn l r h.2.2.2.2.2.2

/-- Non-example with a surjective derivative everywhere: `1/2 + 4 (t - 1/2)³ + s t³ (1 - t) / 2`
is not a special Morse function on the identity strip. At `(0, 1/2)` the derivative is not zero but
takes one sign on the tangent cone, and the critical point is degenerate. -/
theorem not_isSpecialMorseFunction_edgeFun (l r : S) :
    (∀ p, p ∉ criticalSet (𝓠 2) 𝓘(ℝ, ℝ) edgeFun) ∧ ¬(strip l r).IsSpecialMorseFunction edgeFun := by
  refine ⟨(edge_clauses l r).2.2.2.2.1, fun h => ?_⟩
  obtain ⟨p, hp, hc, hn⟩ := edge_degenerate l r
  exact hn (h.2.2.2.2.2.1 p hp hc)

/-- The source interval of a morphism from one open string to one open string. -/
def sourceInterval (l r : S) : (stringObject l r).openIntervals (stringObject l r) :=
  ⟨(0 : Fin 2), rfl⟩

/-- The target interval of a morphism from one open string to one open string. -/
def targetInterval (l r : S) : (stringObject l r).openIntervals (stringObject l r) :=
  ⟨(1 : Fin 2), rfl⟩

/-- The end points of the two intervals of the identity strip. -/
theorem intervalPoint_stringObject (l r : S) :
    (stringObject l r).intervalPoint 0 1 = !₂[3 / 4, 0] ∧
      (stringObject l r).intervalPoint 0 0 = !₂[5 / 4, 0] ∧
      (stringObject l r).intervalPoint 1 1 = !₂[9 / 4, 0] ∧
      (stringObject l r).intervalPoint 1 0 = !₂[7 / 4, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [OpenClosedObject.intervalPoint, stringObject] <;> norm_num

/-- The chart of the identity strip at the end points of its two intervals: the source interval
runs along the bottom edge from `(1, 0)` to `(0, 0)`, the target interval along the top edge
from `(0, 1)` to `(1, 1)`. -/
theorem strip_chart_intervalPoint (l r : S) :
    (∀ h, (strip l r).chart ⟨(stringObject l r).intervalPoint 0 0, h⟩ = pt 1 0) ∧
      (∀ h, (strip l r).chart ⟨(stringObject l r).intervalPoint 0 1, h⟩ = pt 0 0) ∧
      (∀ h, (strip l r).chart ⟨(stringObject l r).intervalPoint 1 0, h⟩ = pt 0 1) ∧
      (∀ h, (strip l r).chart ⟨(stringObject l r).intervalPoint 1 1, h⟩ = pt 1 1) := by
  obtain ⟨e1, e2, e3, e4⟩ := intervalPoint_stringObject l r
  exact ⟨fun h => strip_chart_mk_of_lt l r h e2 (by norm_num) (by norm_num),
    fun h => strip_chart_mk_of_lt l r h e1 (by norm_num) (by norm_num),
    fun h => strip_chart_mk_of_gt l r h e4 (by norm_num) (by norm_num),
    fun h => strip_chart_mk_of_gt l r h e3 (by norm_num) (by norm_num)⟩

/-- The end points of the two intervals of the identity strip lie in its black boundary. -/
theorem intervalPoint_mem_blackBoundary (l r : S) :
    (stringObject l r).intervalPoint 0 0 ∈
        (stringObject l r).blackBoundary (stringObject l r) ∧
      (stringObject l r).intervalPoint 0 1 ∈
        (stringObject l r).blackBoundary (stringObject l r) ∧
      (stringObject l r).intervalPoint 1 0 ∈
        (stringObject l r).blackBoundary (stringObject l r) ∧
      (stringObject l r).intervalPoint 1 1 ∈
        (stringObject l r).blackBoundary (stringObject l r) := by
  obtain ⟨e1, e2, e3, e4⟩ := intervalPoint_stringObject l r
  rw [e1, e2, e3, e4]
  simp only [mem_blackBoundary_iff]
  norm_num

/-- The start of an interval of the identity strip lies on the right edge for the source
interval and on the left edge for the target interval. -/
theorem sc_strip_chart_start (l r : S) (k : (stringObject l r).openIntervals (stringObject l r))
    (h : (stringObject l r).intervalPoint k.1 0 ∈
      (stringObject l r).blackBoundary (stringObject l r)) :
    sc ((strip l r).chart ⟨(stringObject l r).intervalPoint k.1 0, h⟩) =
      if (k.1 : ℕ) = 0 then 1 else 0 := by
  obtain ⟨c00, -, c10, -⟩ := strip_chart_intervalPoint l r
  obtain ⟨k, hk⟩ := k
  fin_cases k
  · exact congrArg sc (c00 h)
  · exact congrArg sc (c10 h)

/-- The end of an interval of the identity strip lies on the left edge for the source interval
and on the right edge for the target interval. -/
theorem sc_strip_chart_end (l r : S) (k : (stringObject l r).openIntervals (stringObject l r))
    (h : (stringObject l r).intervalPoint k.1 1 ∈
      (stringObject l r).blackBoundary (stringObject l r)) :
    sc ((strip l r).chart ⟨(stringObject l r).intervalPoint k.1 1, h⟩) =
      if (k.1 : ℕ) = 0 then 0 else 1 := by
  obtain ⟨-, c01, -, c11⟩ := strip_chart_intervalPoint l r
  obtain ⟨k, hk⟩ := k
  fin_cases k
  · exact congrArg sc (c01 h)
  · exact congrArg sc (c11 h)

/-- The source and the target interval are the only intervals of the identity strip. -/
theorem eq_sourceInterval_or_eq_targetInterval (l r : S)
    (k : (stringObject l r).openIntervals (stringObject l r)) :
    k = sourceInterval l r ∨ k = targetInterval l r := by
  obtain ⟨k, hk⟩ := k
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The source and the target interval of the identity strip are different. -/
theorem sourceInterval_ne_targetInterval (l r : S) : sourceInterval l r ≠ targetInterval l r :=
  fun h => absurd (congrArg (fun k => (k.1 : ℕ)) h) zero_ne_one

/-- Example with values: on the identity strip, coloured `l` on its left edge and `r` on its
right edge, the open boundary permutation exchanges the source and the target interval (the one
boundary circle passes through both), and `γ∂` gives the source interval the colour `l` and the
target interval the colour `r`. -/
theorem isOpenBoundaryPermutation_strip_iff (l r : S)
    (σ : Equiv.Perm ((stringObject l r).openIntervals (stringObject l r)))
    (γ : (stringObject l r).openIntervals (stringObject l r) → S) :
    (strip l r).IsOpenBoundaryPermutation σ γ ↔
      σ (sourceInterval l r) = targetInterval l r ∧
        σ (targetInterval l r) = sourceInterval l r ∧
        γ (sourceInterval l r) = l ∧ γ (targetInterval l r) = r := by
  constructor
  · intro h
    obtain ⟨a, b, ⟨ha1, ha⟩, ⟨hb1, hb⟩, hab, -, hγ⟩ := h (sourceInterval l r)
    obtain ⟨a', b', ⟨ha1', ha'⟩, ⟨hb1', hb'⟩, hab', -, hγ'⟩ := h (targetInterval l r)
    have hsa : sc a.1 = 0 := by
      rw [← ha, sc_strip_chart_end]
      rfl
    have hsa' : sc a'.1 = 1 := by
      rw [← ha', sc_strip_chart_end]
      rfl
    have hsb := sc_strip_chart_start l r _ hb1
    have hsb' := sc_strip_chart_start l r _ hb1'
    rw [hb] at hsb
    rw [hb'] at hsb'
    refine ⟨?_, ?_, hγ.symm.trans (colouring_of_sc_eq_zero l r a hsa),
      hγ'.symm.trans (colouring_of_sc_eq_one l r a' hsa')⟩
    · rcases eq_sourceInterval_or_eq_targetInterval l r (σ (sourceInterval l r)) with h0 | h1
      · rw [h0] at hsb
        exact absurd hab (mk_ne_mk_of_sc a b hsa (hsb.trans (if_pos rfl)))
      · exact h1
    · rcases eq_sourceInterval_or_eq_targetInterval l r (σ (targetInterval l r)) with h0 | h1
      · exact h0
      · rw [h1] at hsb'
        exact absurd hab'.symm (mk_ne_mk_of_sc b' a' (hsb'.trans (if_neg one_ne_zero)) hsa')
  · obtain ⟨c00, c01, c10, c11⟩ := strip_chart_intervalPoint l r
    obtain ⟨m00, m01, m10, m11⟩ := intervalPoint_mem_blackBoundary l r
    rintro ⟨h1, h2, h3, h4⟩ i
    rcases eq_sourceInterval_or_eq_targetInterval l r i with hi | hi
    · rw [hi, h1]
      exact ⟨⟨pt 0 0, Or.inl rfl⟩, ⟨pt 0 1, Or.inl rfl⟩, ⟨m01, c01 m01⟩, ⟨m10, c10 m10⟩,
        mk_eq_mk_of_sc_eq_zero _ _ rfl rfl, fun c hc0 hc =>
          eq_or_eq_of_mk_eq _ _ c hc0 hc rfl (Or.inl ⟨rfl, rfl⟩), (colouring_of_sc_eq_zero l r _ rfl).trans h3.symm⟩
    · rw [hi, h2]
      exact ⟨⟨pt 1 1, Or.inr rfl⟩, ⟨pt 1 0, Or.inr rfl⟩, ⟨m11, c11 m11⟩, ⟨m00, c00 m00⟩,
        mk_eq_mk_of_sc_eq_one _ _ rfl rfl, fun c hc0 hc =>
          eq_or_eq_of_mk_eq _ _ c hc0 hc rfl (Or.inr ⟨rfl, rfl⟩), (colouring_of_sc_eq_one l r _ rfl).trans h4.symm⟩

/-- The same values for the morphism that the identity strip represents: they do not depend on
the representative. -/
theorem hom_isOpenBoundaryPermutation_strip_iff (l r : S)
    (σ : Equiv.Perm ((stringObject l r).openIntervals (stringObject l r)))
    (γ : (stringObject l r).openIntervals (stringObject l r) → S) :
    OpenClosedObject.Hom.IsOpenBoundaryPermutation (Quot.mk _ (strip l r)) σ γ ↔
      σ (sourceInterval l r) = targetInterval l r ∧
        σ (targetInterval l r) = sourceInterval l r ∧
        γ (sourceInterval l r) = l ∧ γ (targetInterval l r) = r :=
  (OpenClosedObject.Hom.isOpenBoundaryPermutation_mk_iff _ σ γ).trans
    (isOpenBoundaryPermutation_strip_iff l r σ γ)

/-- Non-instance: the identity permutation is not the open boundary permutation of the identity
strip, whatever the colours. -/
theorem not_isOpenBoundaryPermutation_strip_refl (l r : S)
    (γ : (stringObject l r).openIntervals (stringObject l r) → S) :
    ¬(strip l r).IsOpenBoundaryPermutation (Equiv.refl _) γ := fun h =>
  sourceInterval_ne_targetInterval l r ((isOpenBoundaryPermutation_strip_iff l r _ γ).1 h).1

/-- On the identity strip the permutation `σ` is determined, as `γ∂` always is. -/
theorem isOpenBoundaryPermutation_strip_perm_unique (l r : S)
    {σ σ' : Equiv.Perm ((stringObject l r).openIntervals (stringObject l r))}
    {γ γ' : (stringObject l r).openIntervals (stringObject l r) → S}
    (h : (strip l r).IsOpenBoundaryPermutation σ γ)
    (h' : (strip l r).IsOpenBoundaryPermutation σ' γ') : σ = σ' := by
  obtain ⟨h1, h2, -, -⟩ := (isOpenBoundaryPermutation_strip_iff l r σ γ).1 h
  obtain ⟨h1', h2', -, -⟩ := (isOpenBoundaryPermutation_strip_iff l r σ' γ').1 h'
  refine Equiv.ext fun k => ?_
  rcases eq_sourceInterval_or_eq_targetInterval l r k with hk | hk
  · rw [hk, h1, h1']
  · rw [hk, h2, h2']

end OpenClosedStrip

/-- The window number is the same for equivalent cobordisms: an equivalence carries the coloured
boundary to the coloured boundary, component to component and circle to circle, with its
colours. -/
theorem OpenClosedCobordism.windowNumber_eq_of_equivalent {S : Type v}
    {C D : OpenClosedCobordism.{u} S} {B : Set ℝ²} {Φ : B → C.carrier} {Ψ : B → D.carrier}
    (h : C.Equivalent D B Φ Ψ) (s : S) : C.windowNumber s = D.windowNumber s := by
  obtain ⟨e, -, -, hcol⟩ := h
  let φ : C.faces.face 1 ≃ₜ D.faces.face 1 :=
    (e.toDiffeomorph.toHomeomorph.image (C.faces.face 1)).trans
      (Homeomorph.setCongr (e.image_face 1))
  have himg : ∀ x : C.faces.face 1, φ '' connectedComponent x = connectedComponent (φ x) :=
    fun x => by
      refine (φ.continuous.image_connectedComponent_subset x).antisymm fun y hy => ?_
      have := φ.symm.continuous.image_connectedComponent_subset (φ x) ⟨y, hy, rfl⟩
      rw [φ.symm_apply_apply] at this
      exact ⟨φ.symm y, this, φ.apply_symm_apply y⟩
  have hcirc : ∀ x : C.faces.face 1, Nonempty (connectedComponent x ≃ₜ Circle) ↔
      Nonempty (connectedComponent (φ x) ≃ₜ Circle) := fun x => by
    have k : connectedComponent x ≃ₜ connectedComponent (φ x) :=
      (φ.image (connectedComponent x)).trans (Homeomorph.setCongr (himg x))
    exact ⟨fun ⟨j⟩ => ⟨k.symm.trans j⟩, fun ⟨j⟩ => ⟨k.trans j⟩⟩
  have hcolour : ∀ x : C.faces.face 1,
      D.colouring (.mk (φ x)) = C.colouring (.mk x) := fun x => hcol x (φ x) rfl
  unfold OpenClosedCobordism.windowNumber
  refine Set.ncard_congr (fun c _ => φ.continuous.connectedComponentsMap c) ?_ ?_ ?_
  · rintro c ⟨hc, x, rfl, hx⟩
    exact ⟨(hcolour x).trans hc, φ x, rfl, (hcirc x).1 hx⟩
  · rintro c c' - - hcc
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe c'
    have := congrArg φ.symm.continuous.connectedComponentsMap hcc
    have h1 : φ.symm.continuous.connectedComponentsMap
        (φ.continuous.connectedComponentsMap (ConnectedComponents.mk x)) =
          ConnectedComponents.mk (φ.symm (φ x)) := rfl
    have h2 : φ.symm.continuous.connectedComponentsMap
        (φ.continuous.connectedComponentsMap (ConnectedComponents.mk x')) =
          ConnectedComponents.mk (φ.symm (φ x')) := rfl
    rw [φ.symm_apply_apply] at h1 h2
    exact h1.symm.trans (this.trans h2)
  · rintro d ⟨hd, y, rfl, hy⟩
    refine ⟨.mk (φ.symm y), ⟨?_, φ.symm y, rfl, ?_⟩, ?_⟩
    · rw [← hcolour (φ.symm y), φ.apply_symm_apply]
      exact hd
    · rw [hcirc (φ.symm y), φ.apply_symm_apply]
      exact hy
    · show ConnectedComponents.mk (φ (φ.symm y)) = _
      rw [φ.apply_symm_apply]

/-- The window number of a morphism is that of any of its representatives: the choice of the
representative does not matter. -/
theorem OpenClosedObject.Hom.windowNumber_mk {S : Type v} {x y : OpenClosedObject S}
    (P : OpenClosedObject.HomRep.{u} x y) (s : S) :
    OpenClosedObject.Hom.windowNumber (Quot.mk _ P) s = P.cob.windowNumber s := by
  have key : ∀ Q P : OpenClosedObject.HomRep.{u} x y,
      Relation.EqvGen (fun P Q : OpenClosedObject.HomRep.{u} x y =>
        P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) Q P →
      Q.cob.windowNumber s = P.cob.windowNumber s := by
    intro Q P hr
    induction hr with
    | rel _ _ hr => exact OpenClosedCobordism.windowNumber_eq_of_equivalent hr s
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hset : {k | ∃ Q : OpenClosedObject.HomRep.{u} x y,
      (Quot.mk _ Q : OpenClosedObject.Hom.{u} x y) = Quot.mk _ P ∧
      Q.cob.windowNumber s = k} = {P.cob.windowNumber s} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact key Q P (Quot.eq.1 hQ)
    · rintro rfl
      exact ⟨P, rfl, rfl⟩
  unfold OpenClosedObject.Hom.windowNumber
  rw [hset, csSup_singleton]

namespace WindowAnnulus

open Classical in
/-- The annulus with its boundary circles coloured `a` and `b` has two windows: the window
number of a colour `s` counts those of `a`, `b` that equal `s`. -/
theorem windowNumber_annulus {S : Type} (a b s : S) :
    (annulus a b).windowNumber s = (if a = s then 1 else 0) + (if b = s then 1 else 0) := by
  have h0 : (annulus a b).colouring (.mk (innerPt 0)) = s ∧
      (∃ x : (annulus a b).faces.face 1, ConnectedComponents.mk x = .mk (innerPt 0) ∧
        Nonempty (connectedComponent x ≃ₜ Circle)) ↔ a = s := by
    rw [colouring_innerPt]
    exact and_iff_left ⟨innerPt 0, rfl, ⟨componentHomeomorph _⟩⟩
  have h1 : (annulus a b).colouring (.mk (outerPt 0)) = s ∧
      (∃ x : (annulus a b).faces.face 1, ConnectedComponents.mk x = .mk (outerPt 0) ∧
        Nonempty (connectedComponent x ≃ₜ Circle)) ↔ b = s := by
    rw [colouring_outerPt]
    exact and_iff_left ⟨outerPt 0, rfl, ⟨componentHomeomorph _⟩⟩
  exact ncard_setOf_component _ h0 h1

/-- The example spelled out: the annulus is `ℝ/ℤ × [0, 1]`; its black boundary `∂₀` is empty, its
coloured boundary `∂₁` consists of the two circles `u = 0` and `u = 1`, and these carry the
colours `a` and `b`. With one colour on both circles there are two windows of that colour. -/
theorem annulus_windows {S : Type} (a b : S) :
    (annulus a b).carrier = (UnitAddCircle × unitInterval) ∧
    (annulus a b).faces.face 0 = ∅ ∧
    (annulus a b).faces.face 1 = (univ ×ˢ {0, 1} : Set (UnitAddCircle × unitInterval)) ∧
    (∀ (z : UnitAddCircle)
      (h : ((z, 0) : UnitAddCircle × unitInterval) ∈ (annulus a b).faces.face 1),
      (annulus a b).colouring (.mk ⟨(z, 0), h⟩) = a) ∧
    (∀ (z : UnitAddCircle)
      (h : ((z, 1) : UnitAddCircle × unitInterval) ∈ (annulus a b).faces.face 1),
      (annulus a b).colouring (.mk ⟨(z, 1), h⟩) = b) ∧
    (annulus a a).windowNumber a = 2 := by
  refine ⟨rfl, rfl, ?_, fun z h => colouring_innerPt a b z, fun z h => colouring_outerPt a b z,
    ?_⟩
  · ext p
    constructor
    · rintro (h | h)
      · exact ⟨mem_univ _, Or.inl h⟩
      · exact ⟨mem_univ _, Or.inr h⟩
    · rintro ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr h
  · classical
    rw [windowNumber_annulus]
    simp

/-- Two windows of different colours: each colour has window number `1`. -/
theorem windowNumber_annulus_true_false :
    (annulus true false).windowNumber true = 1 ∧ (annulus true false).windowNumber false = 1 := by
  constructor <;> rw [windowNumber_annulus] <;> simp

/-- Two windows of one colour: that colour has window number `2`, the other colour `0`. -/
theorem windowNumber_annulus_true_true :
    (annulus true true).windowNumber true = 2 ∧ (annulus true true).windowNumber false = 0 := by
  constructor <;> rw [windowNumber_annulus] <;> simp

/-- With one colour the window number is a single number: the annulus has `2` windows. -/
theorem windowNumber_annulus_unit : (annulus () ()).windowNumber () = 2 := by
  rw [windowNumber_annulus]
  simp

open Classical in
/-- The window number of the morphism between empty objects that the annulus represents: the
window number of the annulus itself. -/
theorem hom_windowNumber_annulus {S : Type} (a b s : S) (x y : OpenClosedObject S)
    (hx : x.length = 0) (hy : y.length = 0) :
    OpenClosedObject.Hom.windowNumber (Quot.mk _ (annulusHomRep a b x y hx hy)) s =
      (if a = s then 1 else 0) + (if b = s then 1 else 0) :=
  (OpenClosedObject.Hom.windowNumber_mk _ s).trans (windowNumber_annulus a b s)

/-- The annulus with two windows, a morphism between empty objects with no black boundary at
all, is a purely open cobordism: its surface is connected and meets the coloured boundary. It
is not a purely closed one, since it has windows. -/
theorem hom_isPurelyOpen_annulus {S : Type} (a b : S) (x y : OpenClosedObject S)
    (hx : x.length = 0) (hy : y.length = 0) :
    OpenClosedObject.IsPurelyOpen (Quot.mk _ (annulusHomRep a b x y hx hy)) ∧
      ¬ OpenClosedObject.IsPurelyClosed (Quot.mk _ (annulusHomRep a b x y hx hy)) := by
  constructor
  · have hc : PreconnectedSpace Ann :=
      inferInstanceAs (PreconnectedSpace (UnitAddCircle × unitInterval))
    have hu : ∀ p : Ann, (innerPt 0).1 ∈ connectedComponent p := fun p => by
      rw [hc.connectedComponent_eq_univ]
      exact mem_univ _
    exact ⟨fun j => (hx ▸ j).elim0, fun j => (hy ▸ j).elim0, _, rfl,
      fun p => ⟨(innerPt 0).1, hu p, (innerPt 0).2⟩⟩
  · rintro ⟨-, -, P, hP, hc⟩
    classical
    have h0 := OpenClosedObject.HomRep.IsPurelyClosed.windowNumber_eq_zero hc a
    have h1 := OpenClosedObject.Hom.windowNumber_mk P a
    rw [hP, hom_windowNumber_annulus, h0, if_pos rfl] at h1
    omega

end WindowAnnulus

namespace OpenClosedStrip

open SquareTwoBordism ColouredUnitSquare

variable {S : Type}

/-- Non-example: the identity strip has no window, whatever the colours. Its coloured boundary
consists of two arcs, and an arc is not a circle. -/
theorem windowNumber_strip (l r s : S) : (strip l r).cob.windowNumber s = 0 :=
  OpenClosedCobordism.windowNumber_eq_zero_of_isEmpty_homeomorph _ s
    isEmpty_connectedComponent_homeomorph_circle

/-- The identity morphism of an open string has window number `0` in every colour. -/
theorem hom_windowNumber_strip (l r s : S) :
    OpenClosedObject.Hom.windowNumber (Quot.mk _ (strip l r)) s = 0 :=
  (OpenClosedObject.Hom.windowNumber_mk _ s).trans (windowNumber_strip l r s)

/-- One open string is a purely open object. -/
theorem stringObject_isPurelyOpen (l r : S) : ∀ j, (stringObject l r).seq j = 1 := fun j => by
  change Fin 1 at j
  fin_cases j
  rfl

/-- The identity strip is purely open as a representative: the square is connected and meets its
coloured edges. It is not purely closed, since its coloured boundary is not empty. -/
theorem isPurelyOpen_strip (l r : S) :
    (strip l r).IsPurelyOpen ∧ ¬ (strip l r).IsPurelyClosed := by
  have h1 : pt 0 0 ∈ (strip l r).cob.faces.face 1 := Or.inl rfl
  have hc : PreconnectedSpace Sq :=
    inferInstanceAs (PreconnectedSpace (unitInterval × unitInterval))
  have hu : ∀ p : Sq, pt 0 0 ∈ connectedComponent p := fun p => by
    rw [hc.connectedComponent_eq_univ]
    exact mem_univ _
  exact ⟨fun p => ⟨pt 0 0, hu p, h1⟩, fun h => h.false ⟨pt 0 0, h1⟩⟩

/-- The identity morphism of an open string is a purely open cobordism and not a purely closed
one: a morphism of `2Cob^open` that is more than the empty cobordism. -/
theorem hom_isPurelyOpen_strip (l r : S) :
    OpenClosedObject.IsPurelyOpen (Quot.mk _ (strip l r)) ∧
      ¬ OpenClosedObject.IsPurelyClosed (Quot.mk _ (strip l r)) := by
  refine ⟨⟨stringObject_isPurelyOpen l r, stringObject_isPurelyOpen l r, _, rfl,
    (isPurelyOpen_strip l r).1⟩, fun h => ?_⟩
  have h0 := h.1 (0 : Fin 1)
  exact absurd h0 (show (1 : Fin 2) ≠ 0 by decide)

/-- The identity morphism of an open string is planar: `(s, t) ↦ (s / 2 + 3 / 4, t)` embeds the
square into the strip `0 ≤ y ≤ 1` of the plane, with the bottom edge on the source interval
`[3/4, 5/4] × {0}` and the top edge on the same interval at height `1`. -/
theorem hom_isPlanar_strip (l r : S) :
    OpenClosedObject.Hom.IsPlanar (Quot.mk _ (strip l r)) := by
  have hcont : Continuous fun x : Sq =>
      (!₂[(sc x : ℝ) / 2 + 3 / 4, (tc x : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_sc.div_const 2).add continuous_const
    · exact continuous_tc
  have hinj : Function.Injective fun x : Sq =>
      (!₂[(sc x : ℝ) / 2 + 3 / 4, (tc x : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    intro x y h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ext_coord (by linarith) h1
  refine ⟨stringObject_isPurelyOpen l r, stringObject_isPurelyOpen l r, _, rfl,
    (isPurelyOpen_strip l r).1,
    fun x : Sq => !₂[(sc x : ℝ) / 2 + 3 / 4, (tc x : ℝ)],
    (hcont.isClosedEmbedding hinj).isEmbedding, fun p : Sq => (tc p).2, fun q => ?_⟩
  obtain ⟨q, hq⟩ := q
  obtain ⟨hq1, h | h⟩ := (mem_blackBoundary_iff l r q).1 hq
  · have hs := stripMap_source (q := q) ((mem_stdOneManifold_interval 0 q).2
      ⟨hq1, by norm_num; exact h.1, by norm_num; exact h.2⟩)
    rw [OpenClosedObject.stripPosition,
      if_pos (show q ∈ stdOneManifold 0 (stringObject l r).seq from
        (mem_stdOneManifold_interval 0 q).2 ⟨hq1, by norm_num; exact h.1, by norm_num; exact h.2⟩)]
    show (!₂[(sc (stripMap q) : ℝ) / 2 + 3 / 4, (tc (stripMap q) : ℝ)] :
      EuclideanSpace ℝ (Fin 2)) = q
    rw [hs.1, hs.2]
    ext i
    fin_cases i
    · show 2 * (q 0 - 3 / 4) / 2 + 3 / 4 = q 0
      ring
    · exact hq1.symm
  · have hs := stripMap_target (q := q) ((mem_stdOneManifold_interval 1 q).2
      ⟨hq1, by norm_num; linarith [h.1], by norm_num; linarith [h.2]⟩)
    rw [OpenClosedObject.stripPosition,
      if_neg (fun e : q ∈ stdOneManifold 0 (stringObject l r).seq => by
      have := ((mem_stdOneManifold_interval 0 q).1 e).2.2
      norm_num at this
      linarith [h.1])]
    show (!₂[(sc (stripMap q) : ℝ) / 2 + 3 / 4, (tc (stripMap q) : ℝ)] :
      EuclideanSpace ℝ (Fin 2)) = !₂[q 0 - ((stringObject l r).length : ℝ), q 1 + 1]
    rw [hs.1, hs.2]
    ext i
    fin_cases i
    · show 2 * (q 0 - 7 / 4) / 2 + 3 / 4 = q 0 - ((1 : ℕ) : ℝ)
      push_cast
      ring
    · exact (congrArg (· + 1) hq1).trans (zero_add 1) |>.symm

end OpenClosedStrip

namespace OpenClosedObject

variable {S : Type v} {x y : OpenClosedObject S}

/-- Being purely closed does not depend on the representative: an equivalence of cobordisms
carries the coloured boundary onto the coloured boundary. -/
theorem HomRep.isPurelyClosed_congr {P Q : HomRep.{u} x y}
    (h : P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) :
    P.IsPurelyClosed ↔ Q.IsPurelyClosed := by
  obtain ⟨e, -, -, -⟩ := h
  have hface := e.image_face 1
  constructor
  · intro hP
    have h1 : P.cob.faces.face 1 = ∅ := Set.isEmpty_coe_sort.1 hP
    exact Set.isEmpty_coe_sort.2 (by rw [← hface, h1, image_empty])
  · intro hQ
    have h1 : Q.cob.faces.face 1 = ∅ := Set.isEmpty_coe_sort.1 hQ
    exact Set.isEmpty_coe_sort.2 (image_eq_empty.1 (hface.trans h1))

/-- Being purely open does not depend on the representative: an equivalence of cobordisms
carries components onto components and the coloured boundary onto the coloured boundary. -/
theorem HomRep.isPurelyOpen_congr {P Q : HomRep.{u} x y}
    (h : P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) :
    P.IsPurelyOpen ↔ Q.IsPurelyOpen := by
  obtain ⟨e, -, -, -⟩ := h
  have hface := e.image_face 1
  constructor
  · intro hP q
    obtain ⟨a, ha, ha1⟩ := hP (e.toDiffeomorph.symm q)
    refine ⟨e.toDiffeomorph a, ?_, hface ▸ mem_image_of_mem _ ha1⟩
    have := e.toDiffeomorph.continuous.image_connectedComponent_subset
      (e.toDiffeomorph.symm q) (mem_image_of_mem _ ha)
    rwa [e.toDiffeomorph.apply_symm_apply] at this
  · intro hQ p
    obtain ⟨b, hb, hb1⟩ := hQ (e.toDiffeomorph p)
    rw [← hface] at hb1
    obtain ⟨a, ha1, rfl⟩ := hb1
    refine ⟨a, ?_, ha1⟩
    have := e.toDiffeomorph.symm.continuous.image_connectedComponent_subset
      (e.toDiffeomorph p) (mem_image_of_mem _ hb)
    rwa [e.toDiffeomorph.symm_apply_apply, e.toDiffeomorph.symm_apply_apply] at this

/-- A morphism is purely closed exactly when any one of its representatives has no coloured
boundary: the choice of the representative does not matter. -/
theorem Hom.isPurelyClosed_mk_iff (P : HomRep.{u} x y) :
    IsPurelyClosed (Quot.mk _ P) ↔ IsEmpty (P.cob.faces.face 1) := by
  refine ⟨fun ⟨_, _, Q, hQ, hQc⟩ => ?_, fun h => ?_⟩
  swap
  · have ho := HomRep.IsPurelyClosed.isPurelyClosed_source_target (P := P) h
    exact ⟨ho.1, ho.2, P, rfl, h⟩
  have key : ∀ Q P : HomRep.{u} x y,
      Relation.EqvGen (fun P Q : HomRep.{u} x y =>
        P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) Q P →
      (Q.IsPurelyClosed ↔ P.IsPurelyClosed) := by
    intro Q P hr
    induction hr with
    | rel _ _ hr => exact HomRep.isPurelyClosed_congr hr
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key Q P (Quot.eq.1 hQ)).1 hQc

/-- A morphism is purely open exactly when, in any one of its representatives, every component
meets the coloured boundary: the choice of the representative does not matter. -/
theorem Hom.isPurelyOpen_mk_iff (P : HomRep.{u} x y) :
    IsPurelyOpen (Quot.mk _ P) ↔ (∀ j, x.seq j = 1) ∧ (∀ j, y.seq j = 1) ∧
      ∀ p : P.cob.carrier, (connectedComponent p ∩ P.cob.faces.face 1).Nonempty := by
  refine ⟨fun ⟨hx, hy, Q, hQ, hQo⟩ => ⟨hx, hy, ?_⟩, fun ⟨hx, hy, h⟩ => ⟨hx, hy, P, rfl, h⟩⟩
  have key : ∀ Q P : HomRep.{u} x y,
      Relation.EqvGen (fun P Q : HomRep.{u} x y =>
        P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) Q P →
      (Q.IsPurelyOpen ↔ P.IsPurelyOpen) := by
    intro Q P hr
    induction hr with
    | rel _ _ hr => exact HomRep.isPurelyOpen_congr hr
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key Q P (Quot.eq.1 hQ)).1 hQo

end OpenClosedObject

namespace OpenClosedCobordismCategory
open CategoryTheory OpenClosedGeneratorsSanity WindowAnnulus OpenClosedStrip

variable {S : Type v}
/-- `2Cob^closed` is closed under composition: the composite of two purely closed morphisms, in
every category structure `C`, is purely closed. A composite is represented by a gluing of
representatives, and the coloured boundary of a gluing is the union of the coloured boundaries of
the two pieces. -/
theorem isPurelyClosed_comp (C : OpenClosedCobordismCategory.{u, v} S)
    {x y z : OpenClosedObject S} {f : OpenClosedObject.Hom.{u} x y}
    {g : OpenClosedObject.Hom.{u} y z} (hf : OpenClosedObject.IsPurelyClosed f)
    (hg : OpenClosedObject.IsPurelyClosed g) :
    OpenClosedObject.IsPurelyClosed (C.comp f g) := by
  obtain ⟨hx, -, P, hP, hPc⟩ := hf
  obtain ⟨-, hz, Q, hQ, hQc⟩ := hg
  obtain ⟨T, f', g', j, j', -, -, hglue, -, -, hT⟩ := C.exists_isGluing P Q
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hface1, -, -⟩ := hglue
  refine ⟨hx, hz, T, ?_, ?_⟩
  · rw [← hT, hP, hQ]
  · have h1 : P.cob.faces.face 1 = ∅ := Set.isEmpty_coe_sort.1 hPc
    have h2 : Q.cob.faces.face 1 = ∅ := Set.isEmpty_coe_sort.1 hQc
    refine Set.isEmpty_coe_sort.2 ?_
    rw [hface1, h1, h2, Set.image_empty, Set.image_empty, Set.union_empty]

/-- `2Cob^open` is closed under composition: the composite of two purely open morphisms, in every
category structure `C`, is purely open. Every point of a gluing lies in one of the two pieces,
whose component through it reaches the coloured boundary of that piece, a part of the coloured
boundary of the gluing. -/
theorem isPurelyOpen_comp (C : OpenClosedCobordismCategory.{u, v} S)
    {x y z : OpenClosedObject S} {f : OpenClosedObject.Hom.{u} x y}
    {g : OpenClosedObject.Hom.{u} y z} (hf : OpenClosedObject.IsPurelyOpen f)
    (hg : OpenClosedObject.IsPurelyOpen g) :
    OpenClosedObject.IsPurelyOpen (C.comp f g) := by
  obtain ⟨hx, -, P, hP, hPo⟩ := hf
  obtain ⟨-, hz, Q, hQ, hQo⟩ := hg
  obtain ⟨T, f', g', j, j', -, -, hglue, -, -, hT⟩ := C.exists_isGluing P Q
  obtain ⟨-, -, -, hj, -, -, hj', -, -, -, hcov, -, -, -, hface1, -, -⟩ := hglue
  refine ⟨hx, hz, T, ?_, fun p => ?_⟩
  · rw [← hT, hP, hQ]
  · have hp : p ∈ range j ∪ range j' := hcov ▸ mem_univ p
    rcases hp with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · obtain ⟨a, ha, ha1⟩ := hPo m
      exact ⟨j a, hj.continuous.image_connectedComponent_subset m (mem_image_of_mem j ha),
        hface1 ▸ Or.inl (mem_image_of_mem j ha1)⟩
    · obtain ⟨a, ha, ha1⟩ := hQo n
      exact ⟨j' a, hj'.continuous.image_connectedComponent_subset n (mem_image_of_mem j' ha),
        hface1 ▸ Or.inr (mem_image_of_mem j' ha1)⟩

end OpenClosedCobordismCategory

namespace OpenClosedCobordismCategory
open CategoryTheory WindowAnnulus

/-- A morphism of `2Cob^closed` that is more than the empty cobordism: the class of the closed
cylinder, a morphism from one closed string to one closed string, is purely closed, and each of
its representatives is a connected, hence non-empty, surface. -/
theorem purelyClosed_closedCylinder (S : Type) :
    OpenClosedObject.IsPurelyClosed (Quot.mk _ (closedCylinderHomRep S)) ∧
      ∀ P : OpenClosedObject.HomRep.{0} (circleObject S) (circleObject S),
        (Quot.mk _ P : OpenClosedObject.Hom.{0} (circleObject S) (circleObject S)) =
          Quot.mk _ (closedCylinderHomRep S) → ConnectedSpace P.cob.carrier := by
  refine ⟨(OpenClosedObject.Hom.isPurelyClosed_mk_iff _).2
    (Set.isEmpty_coe_sort.2 endFaces_zero_zero_face_one), fun P hP => ?_⟩
  obtain ⟨e⟩ := OpenClosedObject.HomRep.nonempty_homeomorph_of_mk_eq hP
  have : ConnectedSpace (closedCylinderHomRep S).cob.carrier :=
    inferInstanceAs (ConnectedSpace (UnitAddCircle × unitInterval))
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- The class of the closed cylinder is not purely open: no point of it is joined to a coloured
boundary, for there is none. -/
theorem not_isPurelyOpen_closedCylinder (S : Type) :
    ¬ OpenClosedObject.IsPurelyOpen (Quot.mk _ (closedCylinderHomRep S)) := by
  rw [OpenClosedObject.Hom.isPurelyOpen_mk_iff]
  rintro ⟨-, -, h⟩
  obtain ⟨q, -, hq⟩ := h (pt 0 0)
  exact (endFaces_zero_zero_face_one ▸ hq : q ∈ (∅ : Set Ann))

variable {S : Type v}

/-- `2Cob^closed` contains the identities of the objects that it connects, in every category
structure `C`: the identities are units, a composite is represented by a gluing, and the coloured
boundary of a gluing contains the coloured boundary of each piece. -/
theorem isPurelyClosed_id (C : OpenClosedCobordismCategory.{u, v} S)
    {x y : OpenClosedObject S} {f : OpenClosedObject.Hom.{u} x y}
    (hf : OpenClosedObject.IsPurelyClosed f) :
    OpenClosedObject.IsPurelyClosed (C.id x) ∧
      OpenClosedObject.IsPurelyClosed (C.id y) := by
  obtain ⟨hx, hy, Q, hQ, hQc⟩ := hf
  have key : ∀ {a b : OpenClosedObject S} (P : OpenClosedObject.HomRep.{u} a b),
      IsEmpty (P.cob.faces.face 1) → P.cob.faces.face 1 = ∅ :=
    fun _ h => Set.isEmpty_coe_sort.1 h
  constructor
  · obtain ⟨P, hP⟩ := Quot.exists_rep (C.id x)
    obtain ⟨T, f', g', j, j', -, -, hglue, -, -, hT⟩ := C.exists_isGluing P Q
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hface1, -, -⟩ := hglue
    have hTQ : (Quot.mk _ T : OpenClosedObject.Hom.{u} x y) = Quot.mk _ Q := by
      rw [← hT, hP, hQ]
      exact C.id_comp f
    have h1 := key T ((OpenClosedObject.Hom.isPurelyClosed_mk_iff T).1
      ⟨hx, hy, Q, hTQ.symm, hQc⟩)
    rw [hface1] at h1
    exact ⟨hx, hx, P, hP,
      Set.isEmpty_coe_sort.2 (image_eq_empty.1 (union_empty_iff.1 h1).1)⟩
  · obtain ⟨P, hP⟩ := Quot.exists_rep (C.id y)
    obtain ⟨T, f', g', j, j', -, -, hglue, -, -, hT⟩ := C.exists_isGluing Q P
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hface1, -, -⟩ := hglue
    have hTQ : (Quot.mk _ T : OpenClosedObject.Hom.{u} x y) = Quot.mk _ Q := by
      rw [← hT, hP, hQ]
      exact C.comp_id f
    have h1 := key T ((OpenClosedObject.Hom.isPurelyClosed_mk_iff T).1
      ⟨hx, hy, Q, hTQ.symm, hQc⟩)
    rw [hface1] at h1
    exact ⟨hy, hy, P, hP,
      Set.isEmpty_coe_sort.2 (image_eq_empty.1 (union_empty_iff.1 h1).2)⟩

end OpenClosedCobordismCategory

namespace OpenClosedCobordismCategory
open CategoryTheory FlatTorus

/-- A morphism between strings of intervals that is not in `2Cob^open`: the class of the torus, a
closed surface taken as a morphism between objects of length `0`, has a component that no
coloured boundary meets. It is in `2Cob^closed`. -/
theorem not_purelyOpen_torus {S : Type} (x y : OpenClosedObject S) (hx : x.length = 0)
    (hy : y.length = 0) :
    ((∀ j, x.seq j = 1) ∧ (∀ j, y.seq j = 1)) ∧
      ¬ OpenClosedObject.IsPurelyOpen (Quot.mk _ (torusHomRep S x y hx hy)) ∧
      OpenClosedObject.IsPurelyClosed (Quot.mk _ (torusHomRep S x y hx hy)) := by
  refine ⟨⟨fun j => (hx ▸ j).elim0, fun j => (hy ▸ j).elim0⟩, fun h => ?_,
    (OpenClosedObject.Hom.isPurelyClosed_mk_iff _).2 (Set.isEmpty_coe_sort.2 rfl)⟩
  obtain ⟨q, -, hq⟩ := ((OpenClosedObject.Hom.isPurelyOpen_mk_iff _).1 h).2.2 (pt 0 0)
  exact hq

end OpenClosedCobordismCategory

namespace OpenClosedObject

variable {S : Type v} {x y : OpenClosedObject S}

/-- The parametrisation of the black boundary is injective, as it has a smooth left inverse. -/
theorem HomRep.chart_injective (P : HomRep.{u} x y) : Function.Injective P.chart := by
  obtain ⟨-, -, -, ⟨Ψ, -, hΨ⟩, -⟩ := P.isBoundaryChart
  intro p q h
  exact Subtype.ext ((hΨ p).symm.trans ((congrArg Ψ h).trans (hΨ q)))

/-- The end of an interval is not the start of an interval, and intervals with different
positions start at different points. -/
theorem intervalPoint_separated (x : OpenClosedObject S) (i j : ℕ) :
    x.intervalPoint i 0 ≠ x.intervalPoint j 1 ∧
      (x.intervalPoint i 0 = x.intervalPoint j 0 → i = j) := by
  have key : ∀ m n : ℕ, (m : ℝ) + 1 / 2 ≠ n := fun m n h => by
    have : ((2 * m + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun p : ℝ² => p 0) h
    by_cases hi : i < x.length <;> by_cases hj : j < x.length <;>
      simp [intervalPoint, hi, hj] at h0
    · exact key i j (by linarith)
    · have : i = j := by exact_mod_cast (show (i : ℝ) = j by linarith)
      omega
    · have : i = j := by exact_mod_cast (show (i : ℝ) = j by linarith)
      omega
    · exact key j i (by linarith)
  · have h0 := congrArg (fun p : ℝ² => p 0) h
    by_cases hi : i < x.length <;> by_cases hj : j < x.length <;>
      simp [intervalPoint, hi, hj] at h0
    all_goals
      first
        | exact h0
        | exact absurd (by linarith : (i : ℝ) + 1 / 2 = j) (key i j)
        | exact absurd (by linarith : (j : ℝ) + 1 / 2 = i) (key j i)

/-- The open boundary permutation of a cobordism is unique: the arc leaving the end of an
interval meets the black boundary in one further point, and only one interval starts there. -/
theorem HomRep.IsOpenBoundaryPermutation.perm_unique {P : HomRep.{u} x y}
    {σ σ' : Equiv.Perm (x.openIntervals y)} {γ γ' : x.openIntervals y → S}
    (h : P.IsOpenBoundaryPermutation σ γ) (h' : P.IsOpenBoundaryPermutation σ' γ') : σ = σ' := by
  refine Equiv.ext fun i => ?_
  obtain ⟨a, b, ⟨ha, hax⟩, ⟨hb, hbx⟩, -, honly, -⟩ := h i
  obtain ⟨a', b', ⟨ha', hax'⟩, ⟨hb', hbx'⟩, hab', -, -⟩ := h' i
  have haa : a' = a := Subtype.ext (hax'.symm.trans hax)
  have hb0 : b'.1 ∈ P.cob.faces.face 0 := by
    rw [← hbx', ← P.isBoundaryChart.2.2.1]
    exact mem_range_self _
  rcases honly b' hb0 (hab'.symm.trans (congrArg _ haa)) with e | e
  · refine absurd ?_ (x.intervalPoint_separated (σ' i).1 i.1).1
    exact congrArg Subtype.val (P.chart_injective (hbx'.trans ((congrArg Subtype.val e).trans
      hax.symm)))
  · refine Subtype.ext (Fin.ext ((x.intervalPoint_separated (σ' i).1 (σ i).1).2 ?_).symm)
    exact congrArg Subtype.val (P.chart_injective (hbx'.trans ((congrArg Subtype.val e).trans
      hbx.symm)))

/-- The open boundary permutation and its colours are functions of the morphism. -/
theorem Hom.IsOpenBoundaryPermutation.unique {f : Hom.{u} x y}
    {σ σ' : Equiv.Perm (x.openIntervals y)} {γ γ' : x.openIntervals y → S}
    (h : f.IsOpenBoundaryPermutation σ γ) (h' : f.IsOpenBoundaryPermutation σ' γ') :
    σ = σ' ∧ γ = γ' := by
  obtain ⟨P, rfl, hP⟩ := h
  have hP' := (Hom.isOpenBoundaryPermutation_mk_iff P σ' γ').1 h'
  exact ⟨hP.perm_unique hP', hP.colour_unique hP'⟩

end OpenClosedObject

namespace OpenClosedHexagon

open OpenClosedObject OpenClosedGenerator

variable {S : Type}

/-- The interval with a given position on the hexagon. -/
def interval (s : Bool) (a b c : S) (k : Fin 3) :
    (sourceObject s a b c).openIntervals (targetObject a b) :=
  ⟨k, by fin_cases k <;> rfl⟩

/-- The hexagon's intervals are the three positions. -/
theorem interval_surjective (s : Bool) (a b c : S) :
    Function.Surjective (interval s a b c) := fun i => ⟨i.1, Subtype.ext rfl⟩

/-- The cyclic order of the intervals round either hexagon, against the labels for `false`. -/
def cyclicOrder (s : Bool) (a b c : S) :
    Equiv.Perm ((sourceObject s a b c).openIntervals (targetObject a b)) :=
  cond s (Equiv.Perm.subtypePerm (finRotate 3) (fun k => iff_of_true
      (interval s a b c (finRotate 3 k)).2 (interval s a b c k).2))
    (Equiv.Perm.subtypePerm (finRotate 3).symm (fun k => iff_of_true
      (interval s a b c ((finRotate 3).symm k)).2 (interval s a b c k).2))

/-- The values of the cyclic order. -/
theorem cyclicOrder_interval (s : Bool) (a b c : S) (k : Fin 3) :
    @Eq (Fin 3) (cyclicOrder s a b c (interval s a b c k)).1
      (cond s (![1, 2, 0] k) (![2, 0, 1] k)) := by
  cases s
  · show (finRotate 3).symm k = ![2, 0, 1] k
    revert k
    decide
  · show finRotate 3 k = ![1, 2, 0] k
    revert k
    decide

/-- Example with values: round the hexagon whose left source is first the intervals follow one
another as `0 → 2 → 1 → 0`, with the colours `a`, `c`, `b` of the sides after them; with the
right source first they follow as `0 → 1 → 2 → 0`. -/
theorem isOpenBoundaryPermutation_disc (s : Bool) (a b c : S) :
    (disc s a b c).IsOpenBoundaryPermutation (cyclicOrder s a b c)
      fun i => cond s (![c, a, b] i.1) (![a, c, b] i.1) := by
  intro i
  obtain ⟨k, rfl⟩ := interval_surjective s a b c i
  have hend : ∀ j : Fin 3, (sourceObject s a b c).intervalPoint j 1 =
      !₂[((j : ℕ) : ℝ) + cond (decide (j = 2)) (5 / 4) (3 / 4), 0] := fun j => by
    fin_cases j <;> simp [intervalPoint, sourceObject] <;> norm_num
  have hstart : ∀ j : Fin 3, (sourceObject s a b c).intervalPoint j 0 =
      !₂[((j : ℕ) : ℝ) + cond (decide (j ≠ 2)) (5 / 4) (3 / 4), 0] := fun j => by
    fin_cases j <;> simp [intervalPoint, sourceObject]
  have hmem : ∀ (j : Fin 3) (t : Bool),
      (!₂[((j : ℕ) : ℝ) + cond t (5 / 4) (3 / 4), 0] : EuclideanSpace ℝ (Fin 2)) ∈
        threeIntervals := fun j t => by
    refine mem_threeIntervals.2 ⟨rfl, j, ?_, ?_⟩ <;> cases t <;> norm_num
  set n : Fin 3 := (cyclicOrder s a b c (interval s a b c k)).1 with hn
  have hk : (interval s a b c k).1 = k := rfl
  have hp : (sourceObject s a b c).intervalPoint k 1 ∈ threeIntervals := hend k ▸ hmem _ _
  have hq : (sourceObject s a b c).intervalPoint n 0 ∈ threeIntervals := hstart n ▸ hmem _ _
  obtain ⟨ha, -⟩ := end_colour s a b c k (decide (k = 2)) hp (hend k)
  obtain ⟨hb, -⟩ := end_colour s a b c n (decide (n ≠ 2)) hq (hstart n)
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨hp, rfl⟩, ⟨hq, rfl⟩, ?_⟩
  have hpv := val_sidesChart s k (u := ((k : ℕ) : ℝ) + cond (decide (k = 2)) (5 / 4) (3 / 4))
    (by cases decide (k = 2) <;> norm_num) (by cases decide (k = 2) <;> norm_num) (hmem _ _)
  have hqv := val_sidesChart s n (u := ((n : ℕ) : ℝ) + cond (decide (n ≠ 2)) (5 / 4) (3 / 4))
    (by cases decide (n ≠ 2) <;> norm_num) (by cases decide (n ≠ 2) <;> norm_num) (hmem _ _)
  have hpe : sidesChart s ⟨_, hp⟩ = sidesChart s ⟨_, hmem k (decide (k = 2))⟩ :=
    congrArg _ (Subtype.ext (hend k))
  have hqe : sidesChart s ⟨_, hq⟩ = sidesChart s ⟨_, hmem n (decide (n ≠ 2))⟩ :=
    congrArg _ (Subtype.ext (hstart n))
  rw [← hpe] at hpv
  rw [← hqe] at hqv
  have hnk : n = cond s (![1, 2, 0] k) (![2, 0, 1] k) := cyclicOrder_interval s a b c k
  have hia : arcIdx ⟨_, ha⟩ = cond s (![2, 0, 1] k) (![0, 2, 1] k) := by
    simp only [arcIdx, hpv.1, hpv.2]
    cases s <;> fin_cases k <;> simp [shift, slope, height] <;> norm_num
  have hib : arcIdx ⟨_, hb⟩ = cond s (![2, 0, 1] k) (![0, 2, 1] k) := by
    simp only [arcIdx, hqv.1, hqv.2]
    rw [hnk]
    cases s <;> fin_cases k <;> simp [shift, slope, height] <;> norm_num
  refine ⟨(mk_eq_iff _ _).2 (hia.trans hib.symm), fun z hz0 hz => ?_, ?_⟩
  · have hzi : arcIdx z = _ := ((mk_eq_iff _ _).1 hz).trans hia
    have hz1 := side_arcSide z
    rw [hzi] at hz1
    obtain ⟨j, hj, hj0⟩ := mem_face.1 hz0
    have h0 := side_nonneg 0 z.1; have h1 := side_nonneg 1 z.1; have h2 := side_nonneg 2 z.1
    have h3 := side_nonneg 3 z.1; have h4 := side_nonneg 4 z.1; have h5 := side_nonneg 5 z.1
    have hor : (val z.1 0 = val (sidesChart s ⟨_, hp⟩) 0 ∧
          val z.1 1 = val (sidesChart s ⟨_, hp⟩) 1) ∨
        (val z.1 0 = val (sidesChart s ⟨_, hq⟩) 0 ∧
          val z.1 1 = val (sidesChart s ⟨_, hq⟩) 1) := by
      rw [hpv.1, hpv.2, hqv.1, hqv.2, hnk]
      cases s <;> fin_cases k <;> fin_cases j <;>
        simp [arcSide, side, shift, slope, height, coeffX, coeffY, coeffOne]
          at hj hj0 hz1 h0 h1 h2 h3 h4 h5 ⊢ <;>
        first
          | (exact Or.inl ⟨by linarith, by linarith⟩)
          | (exact Or.inr ⟨by linarith, by linarith⟩)
    rcases hor with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · refine Or.inl (Subtype.ext (Subtype.ext ?_))
      ext l; fin_cases l <;> assumption
    · refine Or.inr (Subtype.ext (Subtype.ext ?_))
      ext l; fin_cases l <;> assumption
  · show ![a, b, c] (arcIdx ⟨_, ha⟩) = _
    rw [hia]
    cases s <;> fin_cases k <;> rfl

/-- On the hexagon the predicate holds for exactly that permutation and these colours; in
particular not for the inverse permutation, nor for the colours read at the other ends. -/
theorem isOpenBoundaryPermutation_disc_iff (s : Bool) (a b c : S)
    (σ : Equiv.Perm ((sourceObject s a b c).openIntervals (targetObject a b)))
    (γ : (sourceObject s a b c).openIntervals (targetObject a b) → S) :
    (disc s a b c).IsOpenBoundaryPermutation σ γ ↔
      σ = cyclicOrder s a b c ∧ γ = fun i => cond s (![c, a, b] i.1) (![a, c, b] i.1) := by
  refine ⟨fun h => ⟨h.perm_unique (isOpenBoundaryPermutation_disc s a b c),
    h.colour_unique (isOpenBoundaryPermutation_disc s a b c)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact isOpenBoundaryPermutation_disc s a b c

/-- The values on the hexagon with the left source first: the intervals follow one another as
`0 → 2 → 1 → 0` and the colours after them are `a`, `c`, `b`. -/
theorem isOpenBoundaryPermutation_disc_values (a b c : S)
    (σ : Equiv.Perm ((sourceObject false a b c).openIntervals (targetObject a b)))
    (γ : (sourceObject false a b c).openIntervals (targetObject a b) → S) :
    (disc false a b c).IsOpenBoundaryPermutation σ γ ↔
      σ ⟨(0 : Fin 3), rfl⟩ = ⟨(2 : Fin 3), rfl⟩ ∧ σ ⟨(1 : Fin 3), rfl⟩ = ⟨(0 : Fin 3), rfl⟩ ∧
        σ ⟨(2 : Fin 3), rfl⟩ = ⟨(1 : Fin 3), rfl⟩ ∧ γ ⟨(0 : Fin 3), rfl⟩ = a ∧
        γ ⟨(1 : Fin 3), rfl⟩ = c ∧ γ ⟨(2 : Fin 3), rfl⟩ = b := by
  rw [isOpenBoundaryPermutation_disc_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, g0, g1, g2⟩
    refine ⟨Equiv.ext fun i => ?_, funext fun i => ?_⟩ <;>
      obtain ⟨k, rfl⟩ := interval_surjective false a b c i <;> fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact g0
    · exact g1
    · exact g2

/-- The inverse of the cyclic order is not the open boundary permutation of the hexagon. -/
theorem not_isOpenBoundaryPermutation_disc_symm (s : Bool) (a b c : S)
    (γ : (sourceObject s a b c).openIntervals (targetObject a b) → S) :
    ¬ (disc s a b c).IsOpenBoundaryPermutation (cyclicOrder s a b c).symm γ := by
  intro h
  have e := congrArg (fun σ => ((σ (interval s a b c 0)).1 : ℕ))
    ((isOpenBoundaryPermutation_disc_iff s a b c _ γ).1 h).1
  have e0 : (cyclicOrder s a b c).symm (interval s a b c 0) =
      interval s a b c (cond s 2 1) := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [cyclicOrder_interval]
    cases s <;> rfl
  simp only [e0, cyclicOrder_interval] at e
  cases s <;> simp [interval] at e

/-- The hexagon with the left source first realises the open multiplication. -/
theorem isRealisedBy_mulOpen_unitDisc :
    mulOpen.IsRealisedBy (Quot.mk _ (unitDisc false)) := by
  refine ⟨unitDisc false, rfl, nonempty_homeomorph_disc, fun i => ?_⟩
  obtain ⟨u, v, hu, hv, huv, honly, -⟩ := isOpenBoundaryPermutation_disc false () () () i
  exact ⟨u, v, hu, hv, huv, honly, rfl⟩

/-- Non-example: with the right source first the hexagon does not realise the open
multiplication, and the two discs are different morphisms. -/
theorem not_isRealisedBy_mulOpen_exchanged :
    ¬ mulOpen.IsRealisedBy (Quot.mk _ (unitDisc true)) ∧
      (Quot.mk _ (unitDisc true) : OpenClosedObject.Hom.{0} _ _) ≠ Quot.mk _ (unitDisc false) := by
  have hno : ¬ mulOpen.IsRealisedBy (Quot.mk _ (unitDisc true)) := by
    rintro ⟨P, hP, -, hσ⟩
    have hd : (unitDisc true).IsOpenBoundaryPermutation (cyclicOrder true () () ())
        fun _ => () := fun i => by
      obtain ⟨u, v, hu, hv, huv, honly, -⟩ := isOpenBoundaryPermutation_disc true () () () i
      exact ⟨u, v, hu, hv, huv, honly, rfl⟩
    have e := congrArg (fun σ => ((σ (interval true () () () 0)).1 : ℕ))
      (hd.perm_unique ((Hom.isOpenBoundaryPermutation_mk_iff _ _ _).1 ⟨P, hP, hσ⟩))
    revert e
    decide
  exact ⟨hno, fun e => hno (e ▸ isRealisedBy_mulOpen_unitDisc)⟩

/-- The reversed hexagon realises the open comultiplication: round its boundary the intervals
follow one another as `0 → 1 → 2 → 0`, against the order of the multiplication. -/
theorem isRealisedBy_comulOpen_comulDisc :
    comulOpen.IsRealisedBy (Quot.mk _ comulDisc) := by
  refine ⟨comulDisc, rfl, nonempty_homeomorph_disc, fun i => ?_⟩
  let k : Fin 3 := i.1
  obtain ⟨u, v, ⟨hu, eu⟩, ⟨hv, ev⟩, huv, honly, -⟩ :=
    isOpenBoundaryPermutation_disc false () () () (interval false () () () k)
  have hc := cyclicOrder_interval false () () () k
  revert hv ev
  generalize (cyclicOrder false () () () (interval false () () () k)).1 = n at hc
  subst hc
  intro hv ev
  have hstart : @Eq (Fin 3) (comulOpen.openBoundaryPerm i).1 (k + 1 : Fin 3) :=
    (show finRotate 3 k = k + 1 from finRotate_apply k)
  have e1 : renumber (comulSource.intervalPoint k 1) =
      (sourceObject false () () ()).intervalPoint (![2, 0, 1] k : Fin 3) 0 := by
    have hk := pieceIdx_eq (q := comulSource.intervalPoint k 1) (i := k)
    generalize k = n at hk ⊢
    rw [renumber, hk (by fin_cases n <;> simp [intervalPoint, ofSeq] <;> norm_num)
      (by fin_cases n <;> simp [intervalPoint, ofSeq] <;> norm_num)]
    ext l
    fin_cases n <;> fin_cases l <;>
      simp [intervalPoint, ofSeq, sourceObject, renumberShift] <;> norm_num
  have e2 : renumber (comulSource.intervalPoint (k + 1 : Fin 3) 0) =
      (sourceObject false () () ()).intervalPoint k 1 := by
    have hk := pieceIdx_eq (q := comulSource.intervalPoint (k + 1 : Fin 3) 0) (i := k + 1)
    generalize k = n at hk ⊢
    rw [renumber, hk (by fin_cases n <;> simp [intervalPoint, ofSeq] <;> norm_num)
      (by fin_cases n <;> simp [intervalPoint, ofSeq] <;> norm_num)]
    ext l
    fin_cases n <;> fin_cases l <;>
      simp [intervalPoint, ofSeq, sourceObject, renumberShift] <;> norm_num
  have m1 : comulSource.intervalPoint k 1 ∈ comulSource.blackBoundary comulTarget := by
    rw [comul_blackBoundary, mem_threeIntervals]
    generalize k = n
    refine ⟨by fin_cases n <;> simp [intervalPoint, ofSeq], n, ?_, ?_⟩ <;>
      fin_cases n <;> simp [intervalPoint, ofSeq] <;> norm_num
  have m2 : comulSource.intervalPoint (k + 1 : Fin 3) 0 ∈
      comulSource.blackBoundary comulTarget := by
    rw [comul_blackBoundary, mem_threeIntervals]
    generalize k = n
    refine ⟨by fin_cases n <;> simp [intervalPoint, ofSeq], n + 1, ?_, ?_⟩ <;>
      fin_cases n <;> simp [intervalPoint, ofSeq] <;> norm_num
  refine ⟨v, u, ⟨m1, Eq.trans ?_ ev⟩, ?_, huv.symm,
    fun c hc hcv => (honly c hc (hcv.trans huv.symm)).symm, rfl⟩
  · exact congrArg (sidesChart false) (Subtype.ext e1)
  · rw [hstart]
    refine ⟨m2, Eq.trans ?_ eu⟩
    exact congrArg (sidesChart false) (Subtype.ext e2)

/-- The multiplication is a morphism of the purely open kind, not of the purely closed one. -/
theorem isPurelyOpen_unitDisc (s : Bool) :
    OpenClosedObject.IsPurelyOpen (Quot.mk _ (unitDisc s)) ∧
      ¬ OpenClosedObject.IsPurelyClosed (Quot.mk _ (unitDisc s)) := by
  refine ⟨⟨fun j => by fin_cases j <;> rfl, fun j => by fin_cases j; rfl, _, rfl, fun p => ?_⟩,
    fun h => absurd (h.1 (0 : Fin 2)) (show (1 : Fin 2) ≠ 0 by decide)⟩
  obtain ⟨e⟩ := nonempty_homeomorph_disc
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  have : PreconnectedSpace Hex := by
    refine ⟨?_⟩
    have h := (isPreconnected_univ (α := Metric.closedBall (0 : ℂ) 1)).image e.symm
      e.symm.continuous.continuousOn
    rwa [image_univ, e.symm.surjective.range_eq] at h
  exact ⟨midPt 1, by
    rw [show connectedComponent p = univ from
      PreconnectedSpace.connectedComponent_eq_univ (X := Hex) p]
    exact mem_univ _, mem_face.2 ⟨1, rfl, (midPt_mem_openEdge 1).1⟩⟩

end OpenClosedHexagon

namespace OpenClosedGenerator

/-- A realiser of a generator of disc type is contractible: it has no handle and no window. -/
theorem IsRealisedBy.contractible {g : OpenClosedGenerator}
    (hg : g = mulOpen ∨ g = comulOpen ∨ g = unitOpen ∨ g = counitOpen ∨ g = unitClosed ∨
      g = counitClosed)
    {f : OpenClosedObject.Hom.{u} (OpenClosedObject.ofSeq g.sourceSeq.get)
      (OpenClosedObject.ofSeq g.targetSeq.get)} (h : g.IsRealisedBy f) :
    ∃ P : OpenClosedObject.HomRep.{u} _ _, Quot.mk _ P = f ∧
      ContractibleSpace P.cob.carrier := by
  obtain ⟨P, hP, ⟨e⟩, -⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  refine ⟨P, hP, ?_⟩
  have hs : g.shape = Metric.closedBall (0 : ℂ) 1 := by
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact (e.trans (Homeomorph.setCongr hs)).contractibleSpace

/-- All representatives of a realiser are homeomorphic to the model surface. -/
theorem IsRealisedBy.nonempty_homeomorph {g : OpenClosedGenerator}
    {P : OpenClosedObject.HomRep.{u} (OpenClosedObject.ofSeq g.sourceSeq.get)
      (OpenClosedObject.ofSeq g.targetSeq.get)} (h : g.IsRealisedBy (Quot.mk _ P)) :
    Nonempty (P.cob.carrier ≃ₜ g.shape) := by
  obtain ⟨Q, hQ, he, -⟩ := h
  have key : ∀ Q P : OpenClosedObject.HomRep.{u} _ _,
      Relation.EqvGen (fun P Q : OpenClosedObject.HomRep.{u}
          (OpenClosedObject.ofSeq g.sourceSeq.get) (OpenClosedObject.ofSeq g.targetSeq.get) =>
        P.cob.Equivalent Q.cob _ P.chart Q.chart) Q P →
        Nonempty (P.cob.carrier ≃ₜ Q.cob.carrier) := by
    intro Q P hr
    induction hr with
    | rel A B hr => obtain ⟨k, -⟩ := hr; exact ⟨k.toDiffeomorph.toHomeomorph.symm⟩
    | refl => exact ⟨Homeomorph.refl _⟩
    | symm _ _ _ ih => exact ⟨ih.some.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₂.some.trans ih₁.some⟩
  exact ⟨((key Q P (Quot.eq.1 hQ)).some).trans he.some⟩

/-- A subset of the plane that contains a circle and not its centre is not contractible. -/
theorem not_contractibleSpace_of_sphere_subset {W : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hW : Metric.sphere c r ⊆ W) (hc : c ∉ W) : ¬ ContractibleSpace W := by
  intro h
  let g : C(Metric.sphere (0 : ℂ) 1, W) :=
    ⟨fun v => ⟨c + r • (v : ℂ), hW (by simp [abs_of_pos hr])⟩, by fun_prop⟩
  let ρ : C(W, Metric.sphere (0 : ℂ) 1) :=
    ⟨fun z => ⟨‖(z : ℂ) - c‖⁻¹ • ((z : ℂ) - c), by
      have hz : (z : ℂ) - c ≠ 0 := sub_ne_zero.2 fun e => hc (e ▸ z.2)
      simp [hz]⟩, by
      have hd : Continuous fun z : W => (z : ℂ) - c := continuous_subtype_val.sub continuous_const
      exact ((hd.norm.inv₀ fun z =>
        norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => hc (e ▸ z.2))).smul hd).subtype_mk _⟩
  refine Brouwer.not_nullhomotopic_of_leftInverse g ρ (fun v => Subtype.ext ?_) ?_
  · have hv : ‖(v : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    show ‖c + r • (v : ℂ) - c‖⁻¹ • (c + r • (v : ℂ) - c) = v
    rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  · obtain ⟨p, hp⟩ := id_nullhomotopic W
    exact ⟨p, by simpa using hp.comp (ContinuousMap.Homotopic.refl g)⟩

/-- The generators with holes: no representative of a zipper, a cozipper, a closed multiplication
or a closed comultiplication is contractible, so none of them is a disc. -/
theorem IsRealisedBy.not_contractible {g : OpenClosedGenerator}
    (hg : g = zipper ∨ g = cozipper ∨ g = mulClosed ∨ g = comulClosed)
    {P : OpenClosedObject.HomRep.{u} (OpenClosedObject.ofSeq g.sourceSeq.get)
      (OpenClosedObject.ofSeq g.targetSeq.get)} (h : g.IsRealisedBy (Quot.mk _ P)) :
    ¬ ContractibleSpace P.cob.carrier := by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  intro hP
  have hs : ContractibleSpace g.shape := e.symm.contractibleSpace
  rcases hg with rfl | rfl | rfl | rfl
  iterate 2
    · refine not_contractibleSpace_of_sphere_subset (W := Metric.closedBall (0 : ℂ) 2 \
        Metric.ball 0 1) (c := 0) (r := 2) two_pos (fun z hz => ?_) (fun h => ?_) hs
      · have hz : dist z 0 = 2 := hz
        exact ⟨hz.le, fun h => absurd (hz ▸ (Metric.mem_ball.1 h)) (by norm_num)⟩
      · exact h.2 (Metric.mem_ball_self one_pos)
  iterate 2
    · refine not_contractibleSpace_of_sphere_subset (W := Metric.closedBall (0 : ℂ) 4 \
        (Metric.ball (-2) 1 ∪ Metric.ball 2 1)) (c := 2) (r := 2) two_pos (fun z hz => ?_)
        (fun h => ?_) hs
      · have hz : dist z 2 = 2 := hz
        refine ⟨Metric.mem_closedBall.2 ?_, ?_⟩
        · have := dist_triangle z 2 0
          have h2 : dist (2 : ℂ) 0 = 2 := by simp
          linarith
        · rintro (h | h)
          · have := dist_triangle (2 : ℂ) z (-2)
            have h4 : dist (2 : ℂ) (-2) = 4 := by norm_num [Complex.dist_eq]
            rw [dist_comm] at hz
            linarith [Metric.mem_ball.1 h]
          · linarith [Metric.mem_ball.1 h]
      · exact h.2 (Or.inr (Metric.mem_ball_self one_pos))

/-- The models have their holes: two for the closed multiplication, one for the zipper, none for
the open multiplication. -/
theorem shape_holes :
    (0 : ℂ) ∈ mulClosed.shape ∧ (2 : ℂ) ∉ mulClosed.shape ∧ (-2 : ℂ) ∉ mulClosed.shape ∧
      (4 : ℂ) ∈ mulClosed.shape ∧ (0 : ℂ) ∉ zipper.shape ∧ (2 : ℂ) ∈ zipper.shape ∧
      (0 : ℂ) ∈ mulOpen.shape := by
  norm_num [shape, Complex.dist_eq]

end OpenClosedGenerator

/-! ### A purely open cobordism that is not planar -/

/-- A morphism is planar exactly when any one of its representatives embeds in the strip with
the source and the target in their places. -/
theorem OpenClosedObject.Hom.isPlanar_mk_iff {S : Type v} {x y : OpenClosedObject S}
    (P : OpenClosedObject.HomRep.{u} x y) :
    OpenClosedObject.Hom.IsPlanar (Quot.mk _ P) ↔
      OpenClosedObject.IsPurelyOpen (Quot.mk _ P) ∧ ∃ e : P.cob.carrier → ℝ²,
        IsEmbedding e ∧ (∀ p, e p 1 ∈ Icc (0 : ℝ) 1) ∧
          ∀ q, e (P.chart q) = x.stripPosition q := by
  refine ⟨fun ⟨hx, hy, Q, hQ, ho, hemb⟩ => ⟨⟨hx, hy, Q, hQ, ho⟩, ?_⟩,
    fun ⟨ho, hemb⟩ => ?_⟩
  · let E : OpenClosedObject.HomRep.{u} x y → Prop := fun P => ∃ e : P.cob.carrier → ℝ²,
      IsEmbedding e ∧ (∀ p, e p 1 ∈ Icc (0 : ℝ) 1) ∧ ∀ q, e (P.chart q) = x.stripPosition q
    have key : ∀ Q P : OpenClosedObject.HomRep.{u} x y,
        Relation.EqvGen (fun P Q : OpenClosedObject.HomRep.{u} x y =>
          P.cob.Equivalent Q.cob (x.blackBoundary y) P.chart Q.chart) Q P → (E Q ↔ E P) := by
      intro Q P hr
      induction hr with
      | rel A B hr =>
        obtain ⟨h, -, hc, -⟩ := hr
        constructor
        · rintro ⟨e, he, hs, hq⟩
          refine ⟨e ∘ h.toDiffeomorph.symm,
            he.comp h.toDiffeomorph.symm.toHomeomorph.isEmbedding, fun p => hs _, fun q => ?_⟩
          rw [← hc]
          simp [hq]
        · rintro ⟨e, he, hs, hq⟩
          refine ⟨e ∘ h.toDiffeomorph, he.comp h.toDiffeomorph.toHomeomorph.isEmbedding,
            fun p => hs _, fun q => ?_⟩
          simpa [← hc] using hq q
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key Q P (Quot.eq.1 hQ)).1 hemb
  · obtain ⟨hx, hy, h⟩ := (OpenClosedObject.Hom.isPurelyOpen_mk_iff P).1 ho
    exact ⟨hx, hy, P, rfl, h, hemb⟩

namespace OpenClosedHexagon

/-- The segment from the right end of the first source to the right end of the target of the
exchanged disc, along a coloured side. -/
def rightSide (t : unitInterval) : Hex :=
  mk !₂[3 - (t : ℝ), 1 - t] fun k => by
    have h0 := t.2.1; have h1 := t.2.2
    fin_cases k <;> simp [side, coeffX, coeffY, coeffOne] <;> linarith

/-- The segment from the left end of the second source to the left end of the target of the
exchanged disc, along a coloured side. -/
def leftSide (t : unitInterval) : Hex :=
  mk !₂[(t : ℝ), 1 - t] fun k => by
    have h0 := t.2.1; have h1 := t.2.2
    fin_cases k <;> simp [side, coeffX, coeffY, coeffOne] <;> linarith

/-- Non-example: the multiplication precomposed with the exchange of the factors is purely open
but not planar: two of its coloured sides would have to cross in the strip. -/
theorem not_isPlanar_exchanged :
    OpenClosedObject.IsPurelyOpen (Quot.mk _ (unitDisc true)) ∧
      ¬ OpenClosedObject.Hom.IsPlanar (Quot.mk _ (unitDisc true)) := by
  refine ⟨(isPurelyOpen_unitDisc true).1, fun h => ?_⟩
  obtain ⟨e, he, hs, hq⟩ := ((OpenClosedObject.Hom.isPlanar_mk_iff _).1 h).2
  have hmem : ∀ (i : Fin 3) (u : ℝ), ((i : ℕ) : ℝ) + 3 / 4 ≤ u → u ≤ ((i : ℕ) : ℝ) + 5 / 4 →
      !₂[u, 0] ∈ threeIntervals := fun i u h1 h2 =>
    mem_threeIntervals.2 ⟨rfl, i, by simpa using h1, by simpa using h2⟩
  have pt : ∀ (i : Fin 3) (u : ℝ) (h1 : ((i : ℕ) : ℝ) + 3 / 4 ≤ u)
      (h2 : u ≤ ((i : ℕ) : ℝ) + 5 / 4) (z : Hex),
      val z 0 = 2 * u + shift true i → val z 1 = slope true i * u + height true i →
      e z = OpenClosedObject.stripPosition
        (OpenClosedObject.ofSeq ([1, 1] : List (Fin 2)).get) !₂[u, 0] := fun i u h1 h2 z h3 h4 => by
    obtain ⟨e0, e1⟩ := val_sidesChart true i h1 h2 (hmem i u h1 h2)
    have hz : z = sidesChart true ⟨_, hmem i u h1 h2⟩ := Subtype.ext (by
      ext l
      fin_cases l
      · exact h3.trans e0.symm
      · exact h4.trans e1.symm)
    exact (congrArg e hz).trans (hq ⟨_, hmem i u h1 h2⟩)
  have src : ∀ (i : Fin 2) (u : ℝ), ((i : ℕ) : ℝ) + 3 / 4 ≤ u → u ≤ ((i : ℕ) : ℝ) + 5 / 4 →
      OpenClosedObject.stripPosition (OpenClosedObject.ofSeq ([1, 1] : List (Fin 2)).get)
        !₂[u, 0] = !₂[u, 0] := fun i u h1 h2 => by
    refine if_pos (mem_iUnion.2 ⟨i, ?_⟩)
    rw [if_neg (by fin_cases i <;> simp [OpenClosedObject.ofSeq])]
    exact ⟨by simp, by simp; linarith, by simp; linarith⟩
  have tgt : ∀ u : ℝ, 11 / 4 ≤ u →
      OpenClosedObject.stripPosition (OpenClosedObject.ofSeq ([1, 1] : List (Fin 2)).get)
        !₂[u, 0] = !₂[u - 2, 1] := fun u h1 => by
    have hn : !₂[u, 0] ∉ stdOneManifold 0
        (OpenClosedObject.ofSeq ([1, 1] : List (Fin 2)).get).seq := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have hlt : (j : ℕ) < 2 := j.2
      rw [if_neg (by fin_cases j <;> simp [OpenClosedObject.ofSeq])] at hj
      have hj2 := hj.2.2
      simp at hj2
      have : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hlt
      linarith
    refine (if_neg hn).trans ?_
    simp [OpenClosedObject.ofSeq]
  have hc : ∀ f : unitInterval → Hex, Continuous (fun t => val (f t)) → Continuous f :=
    fun f hf => IsInducing.subtypeVal.continuous_iff.2 hf
  obtain ⟨s, t, hst⟩ := StripCrossing.exists_eq_of_interchanged
    (γ := e ∘ rightSide) (δ := e ∘ leftSide)
    (he.continuous.comp (hc _ (by simp only [rightSide, val, mk]; fun_prop)))
    (he.continuous.comp (hc _ (by simp only [leftSide, val, mk]; fun_prop)))
    (fun _ => hs _) (fun _ => hs _) (a := 5 / 4) (b := 7 / 4) (c := 3 / 4) (d := 5 / 4)
    (by norm_num) (by norm_num)
    ((pt 0 (5 / 4) (by norm_num) (by norm_num) _ (by simp [rightSide, val, mk, shift]; norm_num)
      (by simp [rightSide, val, mk, slope, height]; norm_num)).trans
      (src 0 _ (by norm_num) (by norm_num)))
    ((pt 2 (13 / 4) (by norm_num) (by norm_num) _ (by simp [rightSide, val, mk, shift]; norm_num)
      (by simp [rightSide, val, mk, slope, height])).trans
      ((tgt _ (by norm_num)).trans (by norm_num)))
    ((pt 1 (7 / 4) (by norm_num) (by norm_num) _ (by simp [leftSide, val, mk, shift]; norm_num)
      (by simp [leftSide, val, mk, slope, height]; norm_num)).trans
      (src 1 _ (by norm_num) (by norm_num)))
    ((pt 2 (11 / 4) (by norm_num) (by norm_num) _ (by simp [leftSide, val, mk, shift]; norm_num)
      (by simp [leftSide, val, mk, slope, height])).trans
      ((tgt _ le_rfl).trans (by norm_num)))
  have h0 := congrArg (fun z : Hex => val z 0) (he.injective hst)
  simp [rightSide, leftSide, val, mk] at h0
  linarith [s.2.2, t.2.2]

end OpenClosedHexagon

/-- The three subcategories on examples: the identity of an open string is in the open and the
planar one and not in the closed one; the cylinder is in the closed one only; the exchanged
multiplication is in the open one and not in the planar one. -/
theorem OpenClosedObject.subcategory_examples (S : Type) (l r : S) :
    (OpenClosedObject.IsPurelyOpen (Quot.mk _ (OpenClosedStrip.strip l r)) ∧
      OpenClosedObject.Hom.IsPlanar (Quot.mk _ (OpenClosedStrip.strip l r)) ∧
      ¬ OpenClosedObject.IsPurelyClosed (Quot.mk _ (OpenClosedStrip.strip l r))) ∧
    (OpenClosedObject.IsPurelyClosed (Quot.mk _ (WindowAnnulus.closedCylinderHomRep S)) ∧
      ¬ OpenClosedObject.IsPurelyOpen (Quot.mk _ (WindowAnnulus.closedCylinderHomRep S))) ∧
    OpenClosedObject.IsPurelyOpen (Quot.mk _ (OpenClosedHexagon.unitDisc true)) ∧
      ¬ OpenClosedObject.Hom.IsPlanar (Quot.mk _ (OpenClosedHexagon.unitDisc true)) :=
  ⟨⟨(OpenClosedStrip.hom_isPurelyOpen_strip l r).1, OpenClosedStrip.hom_isPlanar_strip l r,
      (OpenClosedStrip.hom_isPurelyOpen_strip l r).2⟩,
    ⟨(OpenClosedCobordismCategory.purelyClosed_closedCylinder S).1,
      OpenClosedCobordismCategory.not_isPurelyOpen_closedCylinder S⟩,
    OpenClosedHexagon.not_isPlanar_exchanged⟩

namespace WindowAnnulus

/-- A closed string in the source keeps a morphism out of `2Cob^open` although each component of
its cobordism has coloured boundary: the annulus from one closed string to a window. -/
theorem not_isPurelyOpen_windowedCap {S : Type} (a : S) :
    (windowedCap a).IsPurelyOpen ∧
      ¬ OpenClosedObject.IsPurelyOpen (Quot.mk _ (windowedCap a)) := by
  have hc : PreconnectedSpace Ann := inferInstanceAs (PreconnectedSpace (UnitAddCircle × unitInterval))
  refine ⟨fun p => ⟨pt 0 0, ?_, ?_⟩,
    fun h => absurd (show (![0] : Fin 1 → Fin 2) 0 = 1 from h.1 (0 : Fin 1)) (by decide)⟩
  · exact hc.connectedComponent_eq_univ p ▸ mem_univ _
  · show pt (0 : UnitAddCircle) 0 ∈ (lowerCylinder a).faces.face 1
    rw [lowerCylinder_face_one]
    exact rfl

end WindowAnnulus

end
