import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Scan
import Canon.CobordismProgram.Stabilisation.Proofs.LoopInduction
import Canon.CobordismProgram.Theta.Proofs.ValueKind
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The ladder from long manifolds to loops of planes

Scanning along the axes `1, …, q` in turn maps `ψ(q + 1, 1)` to the `q`-fold loops of all closed
submanifolds of `ℝ^(q+1)`, the cube coordinate `i` scanning the axis `q - i`.  It is a weak
equivalence when each single scan is one.  It commutes strictly with adding a last coordinate,
followed on loops by scanning along the new axis, and so does the inclusion of the loops of
planes.

## Main definitions

* `CobordismProgram.Stages.stabilise`: adding a last coordinate to members.
* `CobordismProgram.Stages.scanHom`, `CobordismProgram.Stages.closedHom`: the iterated scan.
* `CobordismProgram.Stages.longStep`, `CobordismProgram.Stages.closedStep`,
  `CobordismProgram.Stages.planeStep`, `CobordismProgram.Stages.inclPlaneLoops`: the maps of the
  ladder.

## Main results

* `CobordismProgram.Stages.isWeakEquivalence_closedHom`
* `CobordismProgram.Stages.longStep_closedHom`
* `CobordismProgram.Stages.planeStep_inclPlaneLoops`
-/

open Set CategoryTheory CobordismProgram.Submanifolds
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Stages

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The kind of values of `θ`-structures on submanifolds of `ℝ^N`. -/
abbrev kind (N : ℕ) : FieldKind (EuclideanSpace ℝ (Fin N)) :=
  thetaKind θ (EuclideanSpace ℝ (Fin N))

/-- The value of a structure in the space with one more coordinate. -/
def stabValue (N : ℕ) (y : (kind θ N).Value) : (kind θ (N + 1)).Value :=
  (y.1, fun m ↦ inclSucc N (y.2 m))

/-- Stabilisation of values is continuous. -/
theorem continuous_stabValue (N : ℕ) : Continuous (stabValue θ N) :=
  continuous_fst.prodMk (continuous_pi fun m ↦
    (inclSucc N).continuous.comp ((continuous_apply m).comp continuous_snd))

/-- Stabilised values are admissible. -/
theorem isAdmissible_stabValue (N : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (y : (kind θ N).Value) (h : (kind θ N).IsAdmissible W y) :
    (kind θ (N + 1)).IsAdmissible (W.map (inclSucc N).toLinearMap) (stabValue θ N y) :=
  isThetaValue_comp h fun a _ b _ hab ↦ by simpa using congrArg (projSucc N) hab

/-- Adding a last coordinate to members. -/
def stabilise (N : ℕ) : Member (kind θ N) → Member (kind θ (N + 1)) :=
  pushMember (inclSucc N) (projSucc N) (stabValue θ N)

/-- The empty member stabilises to itself. -/
theorem stabilise_emptyMember (N : ℕ) :
    stabilise θ N (emptyMember (kind θ N)) = emptyMember (kind θ (N + 1)) :=
  pushMember_emptyMember

variable {N : ℕ}

/-- Stabilisation keeps families. -/
theorem isFamily_stabilise {P : Type*} [TopologicalSpace P] {v : P → Member (kind θ N)}
    (hv : IsFamily (kind θ N) d univ v) :
    IsFamily (kind θ (N + 1)) d univ fun s ↦ stabilise θ N (v s) :=
  hv.pushMember projSucc_inclSucc (continuous_stabValue θ N) (isAdmissible_stabValue θ N)

/-- A plane stays a plane. -/
theorem isPlaneMember_stabilise {μ : Member (kind θ N)} (h : IsPlaneMember (kind θ N) d μ) :
    IsPlaneMember (kind θ (N + 1)) d (stabilise θ N μ) := by
  have hinj : Function.Injective (inclSucc N) := fun a b hab ↦ by
    simpa using congrArg (projSucc N) hab
  rcases h with rfl | ⟨T, a, y, hT, hcar, hval⟩
  · exact .inl (stabilise_emptyMember θ N)
  refine .inr ⟨T.map (inclSucc N).toLinearMap, inclSucc N a, stabValue θ N y,
    (Submodule.equivMapOfInjective _ hinj T).finrank_eq.symm.trans hT, fun e ↦ ?_, fun e he ↦ ?_⟩
  · rw [stabilise, carrier_pushMember projSucc_inclSucc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - a, (hcar x).1 hx, map_sub _ _ _⟩
    · rintro ⟨z, hz, hze⟩
      refine ⟨z + a, (hcar _).2 (by simpa using hz), ?_⟩
      rw [map_add]
      exact eq_sub_iff_add_eq.1 hze
  · obtain ⟨he₁, he₂⟩ := mem_carrier_pushMember.1 he
    rw [stabilise, ← he₁, pushMember_apply_incl projSucc_inclSucc, hval _ he₂]
    rfl

/-- Scanning along the axes `1, …, k` in turn. -/
def scanIter : ∀ (k : ℕ), k < N → Member (kind θ N) → (Fin k → I) → Member (kind θ N)
  | 0, _, μ => fun _ ↦ μ
  | k + 1, h, μ =>
    FamilyClass.suspend (scan (axis ⟨k + 1, h⟩)) (scanIter k (Nat.lt_of_succ_lt h) μ)

/-- Scanning along `k` axes maps long manifolds to `k`-fold loops of manifolds confined from
`k + 1` on. -/
theorem isMember_scanIter : ∀ (k : ℕ) (h : k < N) {P : Type} [TopologicalSpace P]
    (v : P → Member (kind θ N)), (confinedClass (kind θ N) d 1).IsMember v →
      ((confinedClass (kind θ N) d (k + 1)).loops k (emptyMember _)).IsMember
        fun s ↦ scanIter θ k h (v s)
  | 0, _, P, _, v, hv =>
    ⟨(confinedClass (kind θ N) d 1).comp hv ContinuousMap.fst, fun _ _ ht ↦ ht.choose.elim0⟩
  | k + 1, h, P, _, v, hv => by
    obtain ⟨hk, hk'⟩ := isMember_scanIter k (Nat.lt_of_succ_lt h) v hv
    refine ⟨(confinedClass (kind θ N) d (k + 1 + 1)).comp
      (isMember_scan_confined ⟨k + 1, h⟩ hk) (⟨fun p ↦ ((p.1, fun i ↦ p.2 i.succ), p.2 0),
        by fun_prop⟩ : C(P × (Fin (k + 1) → I), (P × (Fin k → I)) × I)), fun x y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := hy
    show scan _ (y 0) (scanIter θ k _ (v x) fun i ↦ y i.succ) = _
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h <;> rw [h]
      exacts [scan_zero _ _, scan_one _ _]
    | succ l => exact (congrArg _ (hk' x _ ⟨l, hi⟩)).trans (scan_emptyMember _ _)

/-- The iterated scan. -/
def scanHom (k : ℕ) (h : k < N) : confinedSpace (kind θ N) d 1 ⟶
    ((confinedClass (kind θ N) d (k + 1)).loops k (emptyMember _)).space :=
  (confinedClass (kind θ N) d 1).pushHom _ (scanIter θ k h) (isMember_scanIter θ k h)

/-- The hypothesis that scanning along each axis from the first on is a weak equivalence. -/
def IsScanWeakEquivalence (N : ℕ) : Prop :=
  ∀ (i : Fin N), 1 ≤ (i : ℕ) → Canon.IsWeakEquivalence
    ((confinedClass (kind θ N) d i).pushHom
      ((confinedClass (kind θ N) d (i + 1)).loop (emptyMember _)) (fun μ u ↦ scan (axis i) u μ)
      fun _ hv ↦ ⟨⟨isMember_scan_confined i hv, fun _ ↦ scan_zero _ _⟩, fun _ ↦ scan_one _ _⟩)

/-- The iterated scan is a weak equivalence when each scan is one. -/
theorem isWeakEquivalence_scanHom (hD : IsScanWeakEquivalence θ N) :
    ∀ (k : ℕ) (h : k < N), Canon.IsWeakEquivalence (scanHom θ k h)
  | 0, _ => by
    have : IsIso (scanHom θ 0 ‹_›) := FamilyClass.isIso_pushHom _
      (fun γ : (Fin 0 → I) → Member (kind θ N) ↦ γ default) _
      (fun {P} _ v hv ↦ (confinedClass (kind θ N) d 1).comp hv.1
        (⟨fun x ↦ (x, default), by fun_prop⟩ : C(P, P × (Fin 0 → I))))
      (fun _ _ _ ↦ rfl) fun v _ x ↦ funext fun t ↦ congrArg (v x) (Subsingleton.elim _ t)
    exact .of_isIso _
  | k + 1, h => by
    have hs := FamilyClass.isWeakEquivalence_suspendHom
      (F := confinedClass (kind θ N) d (k + 1)) (G := confinedClass (kind θ N) d (k + 1 + 1)) k
      (scan (axis ⟨k + 1, h⟩)) (fun _ hv ↦ isMember_scan_confined ⟨k + 1, h⟩ hv)
      (fun _ ↦ scan_zero _ _) (fun _ ↦ scan_one _ _) (fun _ ↦ scan_emptyMember _ _)
      isMember_confinedClass_empty (hD ⟨k + 1, h⟩ (Nat.le_add_left 1 k))
    convert (isWeakEquivalence_scanHom hD k (Nat.lt_of_succ_lt h)).comp hs using 1
    ext L v
    exact Subtype.ext (funext fun _ ↦ rfl)

/-- Scanning commutes with stabilisation. -/
theorem scanIter_stabilise : ∀ (k : ℕ) (h : k < N) (μ : Member (kind θ N)) (y : Fin k → I),
    scanIter θ k (Nat.lt_succ_of_lt h) (stabilise θ N μ) y =
      stabilise θ N (scanIter θ k h μ y)
  | 0, _, _, _ => rfl
  | k + 1, h, μ, y => by
    show scan _ (y 0) (scanIter θ k _ (stabilise θ N μ) fun i ↦ y i.succ) = _
    rw [scanIter_stabilise k (Nat.lt_of_succ_lt h) μ]
    refine Eq.trans ?_ (scan_pushMember projSucc_inclSucc (stabValue θ N)
      (axis ⟨k + 1, h⟩) (y 0) _)
    rw [inclSucc_axis]
    rfl

/-- The `q`-fold loops of all closed submanifolds of `ℝ^(q+1)`. -/
abbrev closedLoops (q : ℕ) : SSet.{0} :=
  ((familyClass (kind θ (q + 1)) d univ).loops q (emptyMember _)).space

/-- The `q`-fold loops of planes of `ℝ^(q+1)`. -/
abbrev planeLoops (q : ℕ) : SSet.{0} :=
  ((planeClass (kind θ (q + 1)) d).loops q (emptyMember _)).space

/-- The iterated scan to loops of closed submanifolds. -/
def closedHom (q : ℕ) : confinedSpace (kind θ (q + 1)) d 1 ⟶ closedLoops θ q :=
  scanHom θ q (Nat.lt_succ_self q) ≫ FamilyClass.loopsHom
    (F := confinedClass (kind θ (q + 1)) d (q + 1)) (G := familyClass (kind θ (q + 1)) d univ)
    q id rfl fun _ hv ↦ hv.1

/-- The iterated scan to loops of closed submanifolds is a weak equivalence. -/
theorem isWeakEquivalence_closedHom (q : ℕ) (hD : IsScanWeakEquivalence θ (q + 1)) :
    Canon.IsWeakEquivalence (closedHom θ q) := by
  have : IsIso (FamilyClass.loopsHom
      (F := confinedClass (kind θ (q + 1)) d (q + 1)) (G := familyClass (kind θ (q + 1)) d univ)
      (e := emptyMember _) (e' := emptyMember _) q id rfl fun _ hv ↦ hv.1) :=
    FamilyClass.isIso_pushHom
      (F := (confinedClass (kind θ (q + 1)) d (q + 1)).loops q (emptyMember _))
      (G := (familyClass (kind θ (q + 1)) d univ).loops q (emptyMember _)) (fun γ ↦ id ∘ γ) id
      (fun _ hv ↦ ⟨hv.1.1, hv.2⟩) (fun _ hv ↦ ⟨⟨hv.1, isConfined_of_le le_rfl _⟩, hv.2⟩)
      (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  exact (isWeakEquivalence_scanHom θ hD q _).comp (.of_isIso _)

/-- Adding a last coordinate to long manifolds. -/
def longStep (q : ℕ) :
    confinedSpace (kind θ (q + 1)) d 1 ⟶ confinedSpace (kind θ (q + 1 + 1)) d 1 :=
  confinedStabilise d 1 (stabValue θ (q + 1)) (continuous_stabValue θ (q + 1))
    (isAdmissible_stabValue θ (q + 1))

/-- Stabilising and scanning along the new axis. -/
def closedStep (q : ℕ) : closedLoops θ q ⟶ closedLoops θ (q + 1) :=
  FamilyClass.suspendHom (F := familyClass (kind θ (q + 1)) d univ)
    (G := familyClass (kind θ (q + 1 + 1)) d univ) q
    (fun u μ ↦ scan (axis (Fin.last (q + 1))) u (stabilise θ (q + 1) μ))
    (fun v hv ↦ isFamily_scan (isFamily_stabilise θ hv) _
      (exists_bound_pushMember_axis_last _ v))
    (fun _ ↦ scan_zero _ _) (fun _ ↦ scan_one _ _)
    fun _ ↦ (congrArg _ (stabilise_emptyMember θ (q + 1))).trans (scan_emptyMember _ _)

/-- Stabilising planes and scanning along the new axis. -/
def planeStep (q : ℕ) : planeLoops θ q ⟶ planeLoops θ (q + 1) :=
  FamilyClass.suspendHom (F := planeClass (kind θ (q + 1)) d)
    (G := planeClass (kind θ (q + 1 + 1)) d) q
    (fun u μ ↦ scan (axis (Fin.last (q + 1))) u (stabilise θ (q + 1) μ))
    (fun v hv ↦ isMember_scan_plane
      ⟨isFamily_stabilise θ hv.1, fun s ↦ isPlaneMember_stabilise θ (hv.2 s)⟩ _
      (exists_bound_pushMember_axis_last _ v))
    (fun _ ↦ scan_zero _ _) (fun _ ↦ scan_one _ _)
    fun _ ↦ (congrArg _ (stabilise_emptyMember θ (q + 1))).trans (scan_emptyMember _ _)

/-- The iterated scans commute with the steps. -/
theorem longStep_closedHom (q : ℕ) :
    longStep θ q ≫ closedHom θ (q + 1) = closedHom θ q ≫ closedStep θ q := by
  ext L v
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  exact congrArg (scan (axis (Fin.last (q + 1))) (y 0))
    (scanIter_stabilise θ q (Nat.lt_succ_self q) (v.1 s) fun i ↦ y i.succ)

/-- The loops of planes among the loops of closed submanifolds. -/
def inclPlaneLoops (q : ℕ) : planeLoops θ q ⟶ closedLoops θ q :=
  FamilyClass.inclHom fun _ hv ↦ ⟨hv.1.1, hv.2⟩

/-- The inclusion of loops of planes commutes with the steps. -/
theorem planeStep_inclPlaneLoops (q : ℕ) :
    planeStep θ q ≫ inclPlaneLoops θ (q + 1) = inclPlaneLoops θ q ≫ closedStep θ q :=
  rfl

end CobordismProgram.Stages
