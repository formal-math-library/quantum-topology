/-
Steps of movies of tangle diagrams placed into larger diagrams.
-/
import Canon.Lemmas.BarNatan.Assembly.Assoc
import Canon.Lemmas.BarNatan.Assembly.Steps
import Canon.Lemmas.BarNatan.Ends.Degree
import Canon.Lemmas.BarNatan.Ends.Relabel

/-!
# Steps of movies of tangle diagrams inside larger diagrams

A planar arc diagram `D` places the two frames of a step of a movie of tangle diagrams into its hole
`0`, next to given tangle diagrams in the other holes.  Up to relabellings the same elementary
string interaction relates the two composite diagrams.  It takes place at the same place, so that
the curves before and after it have the right parts in common, and it has the entries that `D`
induces from those of the given step.

An elementary string interaction in a hole of a diagram in a hole of `D` takes place in a hole of
the diagram obtained by placing the one into the other.  So the records of the composite diagrams
are put together from those in the holes of this diagram, up to relabellings.

## Main definitions and results

* `BarNatan.IsStepEntries`: the entries of a step between two relabellings.
* `BarNatan.OrientedPlanarArcCode.Assembly.isStepEntries_of_isLocalEntries`: a string interaction
  between records put together.
* `BarNatan.OrientedPlanarArcCode.Stage`: entries between two records that a diagram composes.
* `BarNatan.OrientedPlanarArcCode.isStepEntries_tangleActEntry`: steps inside a larger diagram.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

/-- The signs of an identity only depend on the parity. -/
theorem OrientedTangleDiagram.signedUnit_eq {n n' : ℕ} (h : Even (n + n')) {s : List Bool}
    (X : OrientedTangleDiagram s) : X.signedUnit n = X.signedUnit n' := by
  funext a a'
  refine congrArg (· • _) (neg_one_pow_congr ?_)
  rw [Nat.even_mul, Nat.even_mul, Nat.even_add.1 h]

/-- The entries of an identity, with the signs given by `n`, and the relation of equality between
the curves. -/
inductive IsSignedUnit (n : ℕ) {s : List Bool} :
    ∀ {X Y : OrientedTangleDiagram s}, X.Entries Y → (X.Strand → Y.Strand → Prop) → Prop
  | mk (X : OrientedTangleDiagram s) : IsSignedUnit n (X.signedUnit n) Eq

namespace IsSignedUnit

variable {n : ℕ} {s : List Bool} {X Y : OrientedTangleDiagram s}

/-- An identity keeps the record. -/
theorem eq {k : X.Entries Y} {K : X.Strand → Y.Strand → Prop} (h : IsSignedUnit n k K) : X = Y := by
  cases h
  rfl

theorem heq {k : X.Entries Y} {K : X.Strand → Y.Strand → Prop} (h : IsSignedUnit n k K) :
    HEq k (X.signedUnit n) ∧ HEq K (Eq : X.Strand → X.Strand → Prop) := by
  obtain ⟨_⟩ := h
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- The signs give the entries of an identity. -/
theorem eq_signedUnit {k : X.Entries X} {K : X.Strand → X.Strand → Prop}
    (h : IsSignedUnit n k K) : k = X.signedUnit n := eq_of_heq h.heq.1

/-- An identity keeps every curve. -/
theorem eq_eq {k : X.Entries X} {K : X.Strand → X.Strand → Prop} (h : IsSignedUnit n k K) :
    K = Eq := eq_of_heq h.heq.2

end IsSignedUnit

/-- The entries of the string interaction `I`, whose sign is given by `n`. -/
inductive IsLocalEntries (I : Interaction) (n : ℕ) {s : List Bool}
    {X Y : OrientedTangleDiagram s} : X.Entries Y → Prop
  | mk (σ : LocalStep X Y) (hI : ⟨s, X, Y, σ⟩ = I)
    (h : Even (n + (X.numNegative + Y.numNegative))) : IsLocalEntries I n σ.entry

/-- A relabelling, a step for which `Q` holds, and another relabelling together have the entries
`k`, and the common parts of curves that `K` tells. -/
def IsStepEntries {s : List Bool}
    (Q : ∀ {A B : OrientedTangleDiagram s}, TangleStep A B → Prop) {X Y : OrientedTangleDiagram s}
    (K : X.Strand → Y.Strand → Prop) (k : X.Entries Y) : Prop :=
  ∃ (A B : OrientedTangleDiagram s) (ρ : TangleStep X A) (τ : TangleStep A B) (ρ' : TangleStep B Y),
    ρ.interaction = none ∧ Q τ ∧ ρ'.interaction = none ∧
      (∀ u v, (∃ b b', ρ.Common u b ∧ τ.Common b b' ∧ ρ'.Common b' v) ↔ K u v) ∧
      ∀ a a', ∑ b, ∑ b', ρ.entry a b ≫ τ.entry b b' ≫ ρ'.entry b' a' = k a a'

/-- The entries of the relabelling that changes nothing are those of the identity. -/
theorem tangleRelabelEntry_refl_eq_cubeDelta {s : List Bool} (X : OrientedTangleDiagram s) :
    tangleRelabelEntry (X := X) (Equiv.refl _) 0 (Equiv.refl _) =
      cubeDelta fun u => Cob3l.of (X.smoothing u) := by
  funext a a'
  by_cases h : a = a'
  · subst h
    rw [tangleRelabelEntry_refl, cubeDelta_self]
  · rw [tangleRelabelEntry_eq_zero _ _ _ fun h' : a' = a => h h'.symm, cubeDelta_of_ne _ h]

/-- The relabelling that changes nothing is a relabelling. -/
theorem OrientedTangleDiagram.isRelabelling_refl {s : List Bool} (X : OrientedTangleDiagram s) :
    X.IsRelabelling X (Equiv.refl _) 0 (Equiv.refl _) := by
  obtain ⟨π, h, hπ⟩ := (Renaming.refl X).exists_isRelabelling
  obtain rfl : π = Equiv.refl _ := Equiv.ext fun l => (Curves.closed_injective (hπ l)).symm
  exact h

/-- The relabelling that changes nothing keeps every curve. -/
theorem common_relabel_refl {s : List Bool} (X : OrientedTangleDiagram s) :
    (TangleStep.relabel _ _ _ X.isRelabelling_refl).Common = Eq :=
  TangleStep.common_eq (TangleStep.keeps_relabel_iff (OrientedTangleDiagram.Renaming.refl X)
    X.isRelabelling_refl fun _ => rfl)

/-- A relabelling, followed by relabellings that change nothing. -/
theorem isStepEntries_entry {s : List Bool} {X Y : OrientedTangleDiagram s} (ρ : TangleStep X Y)
    (h : ρ.interaction = none) {Q : ∀ {A B : OrientedTangleDiagram s}, TangleStep A B → Prop}
    (hQ : ∀ {A B : OrientedTangleDiagram s} (e r π) (h : A.IsRelabelling B e r π),
      Q (.relabel e r π h)) :
    IsStepEntries Q ρ.Common ρ.entry := by
  let τ : TangleStep Y Y := .relabel _ _ _ Y.isRelabelling_refl
  have hτ : τ.entry = cubeDelta fun u => Cob3l.of (Y.smoothing u) :=
    tangleRelabelEntry_refl_eq_cubeDelta Y
  have hK : τ.Common = Eq := common_relabel_refl Y
  refine ⟨Y, Y, ρ, τ, τ, h, hQ _ _ _ _, rfl, fun u v => ?_, fun a a' => ?_⟩
  · rw [hK]
    simp
  rw [hτ]
  simp_rw [← Preadditive.comp_sum]
  refine (Finset.sum_congr rfl fun b _ => congrArg (ρ.entry a b ≫ ·) (sum_cubeDelta_comp _
    (Finset.mem_univ b) fun u => cubeDelta (fun u => Cob3l.of (Y.smoothing u)) u a')).trans ?_
  exact sum_comp_cubeDelta _ (Finset.mem_univ a') fun u => ρ.entry a u

/-- A record put together by the diagram of some surroundings is the one that they fill. -/
theorem TangleContext.iso_fill {s₀ s : List Bool} {C : TangleContext s₀ s}
    {X : OrientedTangleDiagram s₀} {U : OrientedTangleDiagram s}
    (A : C.arcs.Assembly (withActive X C.piece) U) : (C.fill X).Iso U := by
  obtain ⟨S, -⟩ := (C.arcs.compositeAssembly (withActive X C.piece) (C.region X) (C.seam X)
    (C.isRegionGluing X)).exists_renaming A fun i => .refl _
  obtain ⟨π, ⟨h₁, h₂, h₃, e, h⟩, -⟩ := S.exists_isRelabelling
  exact ⟨_, _, π, e, h₁, h₂, h₃, h⟩

namespace OrientedPlanarArcCode.Assembly

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} {D : OrientedPlanarArcCode (Fin d) ss s}
  {V : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
  {A : D.Assembly V U} {A' : D.Assembly V U'}

/-- Two records put together from the same records are related by a relabelling, whose entries are
composed from the identities in the holes. -/
theorem IsOrdered.exists_step (hA : A.IsOrdered) (hA' : A'.IsOrdered) : ∃ σ : TangleStep U U',
    σ.interaction = none ∧ σ.Common = A.Share A' (fun _ => Eq) ∧
      σ.entry = A.entries A' fun i => cubeDelta fun u => Cob3l.of ((V i).smoothing u) := by
  obtain ⟨e, σ, hi, hk, he, hσ⟩ :=
    A.exists_relabelStep A' fun i => OrientedTangleDiagram.Renaming.refl _
  refine ⟨σ, hi, hk, funext fun a => funext fun a' => ?_⟩
  have h1 : StrictMono e := fun c c' h => by
    obtain ⟨x, rfl⟩ := A.cross.surjective c
    obtain ⟨y, rfl⟩ := A.cross.surjective c'
    rw [he, he]
    exact hA.lt_of_lt hA' h
  have h2 : (fun i => (OrientedTangleDiagram.Renaming.refl (V i)).entry) =
      fun i => cubeDelta fun u => Cob3l.of ((V i).smoothing u) :=
    funext fun i => funext fun b => funext fun b' =>
      OrientedTangleDiagram.Renaming.refl_entry _ _ _
  rw [hσ, cubeInvSign_lift_eq_one e h1, one_smul, h2]

/-- The surroundings that consist of the diagram `D`, whose hole `i₀` is free, and of records in the
other holes. -/
def IsSurroundedBy {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
    (V : ∀ i, OrientedTangleDiagram (ss i)) (i₀ : Fin d) {s₀ : List Bool} (C : TangleContext s₀ s) :
    Prop :=
  ∀ (X : OrientedTangleDiagram s₀) (P : ∀ i, OrientedTangleDiagram (ss i))
    (U : OrientedTangleDiagram s), HEq (P i₀) X → (∀ i, i ≠ i₀ → P i = V i) → D.Assembly P U →
      (C.fill X).Iso U

/-- A string interaction in the first hole, the records in the other holes being kept. -/
theorem isStepEntries_withActive {s₀ : List Bool} {C : TangleContext s₀ s}
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    {A : C.arcs.Assembly (withActive L C.piece) U} {A' : C.arcs.Assembly (withActive L' C.piece) U'}
    (hA : A.IsOrdered) (hA' : A'.IsOrdered)
    {Q : ∀ {A B : OrientedTangleDiagram s}, TangleStep A B → Prop}
    (hQ : ∀ {m m' : ℕ} {J : _ → Fin m} {J' : _ → Fin m'} (ν ν' hJ hJ'),
      Q (.act C.arcs σ C.piece J ν hJ J' ν' hJ')) :
    IsStepEntries Q (A.Share A' (Fin.cases (fun _ _ => False) fun _ => Eq))
      (A.entries A' (activeEntries σ.entry C.piece (L.numNegative + L'.numNegative))) := by
  obtain ⟨m, J, hJ⟩ := C.arcs.exists_isRegionGluing (withActive L C.piece)
  obtain ⟨m', J', hJ'⟩ := C.arcs.exists_isRegionGluing (withActive L' C.piece)
  let ν := (Fintype.equivFin (C.arcs.SeamLoop (withActive L C.piece))).symm
  let ν' := (Fintype.equivFin (C.arcs.SeamLoop (withActive L' C.piece))).symm
  obtain ⟨ρ, hρ, hk, h1⟩ :=
    hA.exists_step (isOrdered_compositeAssembly (withActive L C.piece) J ν hJ)
  obtain ⟨ρ', hρ', hk', h2⟩ :=
    (isOrdered_compositeAssembly (withActive L' C.piece) J' ν' hJ').exists_step hA'
  let τ : TangleStep _ _ := .act C.arcs σ C.piece J ν hJ J' ν' hJ'
  have h3 : τ.entry = _ := C.arcs.tangleActEntry_eq_entries σ.entry C.piece J ν hJ J' ν' hJ'
  refine ⟨_, _, ρ, τ, ρ', hρ, hQ _ _ _ _, hρ', fun u v => ?_, fun a a' => ?_⟩
  · rw [hk, hk', TangleStep.common_eq (TangleStep.keeps_act_iff C.arcs σ C.piece J ν hJ J' ν' hJ')]
    refine Iff.trans ?_
      (exists_share_and_share (C.arcs.compositeAssembly (withActive L C.piece) J ν hJ) _ u v)
    refine exists_congr fun b => Iff.trans ?_ (and_congr_right fun _ => exists_share_and_share'
      (C.arcs.compositeAssembly (withActive L' C.piece) J' ν' hJ') _ b v)
    exact ⟨fun ⟨b', h, h'⟩ => ⟨h, b', h'⟩, fun ⟨h, b', h'⟩ => ⟨b', h, h'⟩⟩
  simp_rw [← Preadditive.comp_sum]
  rw [h1, h2, h3]
  exact (Finset.sum_congr rfl fun b _ => congrArg (A.entries _ _ a b ≫ ·)
    (sum_entries_comp_unit _ b a')).trans (sum_unit_comp_entries _ a a')

/-- **A string interaction between records put together.**  If the records in all holes but the
first are kept, and an elementary string interaction takes place in the first hole, then up to
relabellings this interaction relates the records put together, with the entries composed from those
in the holes. -/
theorem isStepEntries_of_isLocalEntries {I : Interaction} {n d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
    {A : D.Assembly V U} {A' : D.Assembly V' U'} (hA : A.IsOrdered) (hA' : A'.IsOrdered)
    (k : ∀ i, (V i).Entries (V' i)) (K : ∀ i, (V i).Strand → (V' i).Strand → Prop) (i₀ : Fin d)
    (hi : (i₀ : ℕ) = 0) (h0 : IsLocalEntries I n (k i₀)) (h0' : ∀ u v, ¬ K i₀ u v)
    (hk : ∀ i, i ≠ i₀ → IsSignedUnit n (k i) (K i))
    {Q : ∀ {A B : OrientedTangleDiagram s}, TangleStep A B → Prop}
    (hQ : ∀ C : TangleContext I.1 s, IsSurroundedBy D V i₀ C →
      ∀ {m m' : ℕ} {J : _ → Fin m} {J' : _ → Fin m'} (ν ν' hJ hJ'),
        Q (.act C.arcs I.2.2.2 C.piece J ν hJ J' ν' hJ')) :
    IsStepEntries Q (A.Share A' K) (A.entries A' k) := by
  obtain _ | d := d
  · exact i₀.elim0
  obtain rfl : i₀ = 0 := Fin.ext hi
  obtain ⟨s₀, ss, rfl⟩ : ∃ s₀ ss', ss = withActiveString s₀ ss' :=
    ⟨ss 0, fun j => ss j.succ, (Fin.cons_self_tail ss).symm⟩
  obtain ⟨L, T, rfl⟩ : ∃ L T, V = withActive L T :=
    ⟨V 0, fun j => V j.succ, (Fin.cons_self_tail V).symm⟩
  obtain ⟨L', T', rfl⟩ : ∃ L T, V' = withActive L T :=
    ⟨V' 0, fun j => V' j.succ, (Fin.cons_self_tail V').symm⟩
  obtain rfl : T = T' := funext fun j => (hk j.succ (Fin.succ_ne_zero j)).eq
  obtain ⟨σ, hσ, rfl, hn⟩ : ∃ σ : LocalStep L L', k 0 = σ.entry ∧ ⟨s₀, L, L', σ⟩ = I ∧
      Even (n + (L.numNegative + L'.numNegative)) := by
    generalize k 0 = k₀ at h0
    obtain ⟨σ, hκ, hn⟩ := h0
    exact ⟨σ, rfl, hκ, hn⟩
  obtain rfl : k = activeEntries (L := L) (L' := L') σ.entry T (L.numNegative + L'.numNegative) :=
    funext fun i => Fin.cases hσ (fun j => ((hk j.succ (Fin.succ_ne_zero j)).eq_signedUnit).trans
      ((T j).signedUnit_eq hn)) i
  obtain rfl : K = Fin.cases (fun _ _ => False) fun _ => Eq :=
    funext fun i => Fin.cases (funext fun u => funext fun v => eq_false (h0' u v))
      (fun j => (hk j.succ (Fin.succ_ne_zero j)).eq_eq) i
  refine isStepEntries_withActive (C := ⟨d, ss, D, T⟩) σ hA hA' (hQ _ fun X P U h0 hP B => ?_)
  obtain rfl : P = withActive X T := funext fun i => by
    cases i using Fin.cases with
    | zero => exact eq_of_heq h0
    | succ j => exact hP _ (Fin.succ_ne_zero j)
  exact TangleContext.iso_fill B

end OrientedPlanarArcCode.Assembly

namespace OrientedPlanarArcCode

/-- A way to compose entries between two records, and the relation between their curves, from those
between records in the holes of a diagram. -/
structure Stage {s : List Bool} {X Y : OrientedTangleDiagram s} (f : X.Entries Y)
    (F : X.Strand → Y.Strand → Prop) where
  /-- The number of holes. -/
  holes : ℕ
  /-- The ends in the holes. -/
  ends : Fin holes → List Bool
  /-- The diagram. -/
  code : OrientedPlanarArcCode (Fin holes) ends s
  /-- The records in the holes of the first record. -/
  source : ∀ j, OrientedTangleDiagram (ends j)
  /-- The records in the holes of the second record. -/
  target : ∀ j, OrientedTangleDiagram (ends j)
  /-- The first record is put together. -/
  sourceAssembly : code.Assembly source X
  /-- The second record is put together. -/
  targetAssembly : code.Assembly target Y
  isOrdered_source : sourceAssembly.IsOrdered
  isOrdered_target : targetAssembly.IsOrdered
  /-- The entries in the holes. -/
  entries : ∀ j, (source j).Entries (target j)
  entries_eq : sourceAssembly.entries targetAssembly entries = f
  /-- The relations between the curves in the holes. -/
  keeps : ∀ j, (source j).Strand → (target j).Strand → Prop
  keeps_eq : sourceAssembly.Share targetAssembly keeps = F

variable {d : ℕ} {ss : Fin (d + 1) → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
  {U U' : OrientedTangleDiagram s} {A : D.Assembly V U} {A' : D.Assembly V' U'}

/-- **Composing in two stages.**  If the entries in the holes of `D` are themselves composed from
entries in the holes of diagrams, and the first of these comes from an elementary string interaction
and the others from identities, then up to relabellings this interaction relates the records put
together. -/
theorem isStepEntries_of_stages {I : Interaction} (hA : A.IsOrdered) (hA' : A'.IsOrdered) (n : ℕ)
    (k : ∀ i, (V i).Entries (V' i)) (K : ∀ i, (V i).Strand → (V' i).Strand → Prop)
    (S : ∀ i, Stage (k i) (K i)) (j₀ : Fin (S 0).holes) (hj : (j₀ : ℕ) = 0)
    (h0 : IsLocalEntries I n ((S 0).entries j₀)) (h0' : ∀ u v, ¬ (S 0).keeps j₀ u v)
    (hk : ∀ x : Σ i, Fin (S i).holes, x ≠ ⟨0, j₀⟩ →
      IsSignedUnit n ((S x.1).entries x.2) ((S x.1).keeps x.2))
    {Q : ∀ {A B : OrientedTangleDiagram s}, TangleStep A B → Prop}
    (hQ : ∀ C : TangleContext I.1 s, (∀ (X : OrientedTangleDiagram I.1)
        (P : ∀ x : Σ i, Fin (S i).holes, OrientedTangleDiagram ((S x.1).ends x.2))
        (W : ∀ i, OrientedTangleDiagram (ss i)) (U : OrientedTangleDiagram s), HEq (P ⟨0, j₀⟩) X →
        (∀ x, x ≠ ⟨0, j₀⟩ → P x = (S x.1).source x.2) →
        (∀ i, Nonempty ((S i).code.Assembly (fun j => P ⟨i, j⟩) (W i))) → D.Assembly W U →
          (C.fill X).Iso U) →
      ∀ {m m' : ℕ} {J : _ → Fin m} {J' : _ → Fin m'} (ν ν' hJ hJ'),
        Q (.act C.arcs I.2.2.2 C.piece J ν hJ J' ν' hJ')) :
    IsStepEntries Q (A.Share A' K) (A.entries A' k) := by
  let c₀ : Fin (∑ i, (S i).holes) := finSigmaFinEquiv ⟨0, j₀⟩
  have hc : finSigmaFinEquiv.symm c₀ = ⟨0, j₀⟩ := finSigmaFinEquiv.symm_apply_apply _
  have h3 : (c₀ : ℕ) = 0 := by
    rw [finSigmaFinEquiv_apply]
    exact (Nat.zero_add _).trans hj
  have hC := hA.assoc (n := fun i => (S i).holes) (E := fun i => (S i).code)
    (P := fun x => (S x.1).source x.2) fun i => (S i).isOrdered_source
  have hC' := hA'.assoc (n := fun i => (S i).holes) (E := fun i => (S i).code)
    (P := fun x => (S x.1).target x.2) fun i => (S i).isOrdered_target
  have h4 := A.entries_assoc (E := fun i => (S i).code) (P := fun x => (S x.1).source x.2)
    (P' := fun x => (S x.1).target x.2) (fun i => (S i).sourceAssembly) A'
    (fun i => (S i).targetAssembly) finSigmaFinEquiv fun x => (S x.1).entries x.2
  have h5 := A.share_assoc (E := fun i => (S i).code) (P := fun x => (S x.1).source x.2)
    (P' := fun x => (S x.1).target x.2) A' (fun i => (S i).sourceAssembly)
    (fun i => (S i).targetAssembly) finSigmaFinEquiv fun x => (S x.1).keeps x.2
  rw [← congrArg (A.entries A') (funext fun i => (S i).entries_eq), h4,
    ← congrArg (A.Share A') (funext fun i => (S i).keeps_eq), h5]
  refine Assembly.isStepEntries_of_isLocalEntries (n := n) hC hC'
    (fun c => (S (finSigmaFinEquiv.symm c).1).entries (finSigmaFinEquiv.symm c).2)
    (fun c => (S (finSigmaFinEquiv.symm c).1).keeps (finSigmaFinEquiv.symm c).2) c₀ h3
    (by rw [hc]; exact h0) (by rw [hc]; exact h0')
    (fun c h => hk _ fun h' => h ((Equiv.symm_apply_eq _).1 h')) fun C hC => hQ C ?_
  intro X P W U hX hP hW B
  exact hC X (fun c => P (finSigmaFinEquiv.symm c)) U ((congr_arg_heq P hc).trans hX)
    (fun c h => hP _ fun h' => h ((Equiv.symm_apply_eq _).1 h'))
    (B.assoc (E := fun i => (S i).code) (P := P) (fun i => (hW i).some) finSigmaFinEquiv)

/-- An identity, with signs, composed by a radial diagram. -/
theorem entries_radialAssembly (n : ℕ) {s : List Bool}
    (R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (hR : R.toArcDiagram = ArcDiagram.radial s.length) (T : OrientedTangleDiagram s) :
    (R.radialAssembly hR T).entries (R.radialAssembly hR T) (fun _ => T.signedUnit n) =
      T.signedUnit n := by
  funext a a'
  have h1 := (R.radialAssembly hR T).entry_renaming (R.radialAssembly hR T)
    (fun _ => OrientedTangleDiagram.Renaming.refl T) (OrientedTangleDiagram.Renaming.refl T)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (a := a) (a' := a') (b := fun _ => a)
    (b' := fun _ => a') (fun _ => rfl) fun _ => rfl
  rw [OrientedTangleDiagram.Renaming.refl_entry] at h1
  refine (Assembly.entry_zsmul _ _ _ _ (fun _ => (-1 : ℤ) ^ (n * cubeHeight a)) _).trans ?_
  rw [Fin.prod_univ_one]
  exact congrArg _ h1.symm

/-- An identity, with signs, composed by a radial diagram. -/
noncomputable def radialStage (n : ℕ) {s : List Bool} (T : OrientedTangleDiagram s) :
    Stage (T.signedUnit n) Eq where
  holes := 1
  ends _ := s
  code := (exists_radial s).choose
  source _ := T
  target _ := T
  sourceAssembly := radialAssembly _ (exists_radial s).choose_spec T
  targetAssembly := radialAssembly _ (exists_radial s).choose_spec T
  isOrdered_source := isOrdered_radialAssembly _ _ T
  isOrdered_target := isOrdered_radialAssembly _ _ T
  entries _ := T.signedUnit n
  entries_eq := entries_radialAssembly n _ _ T
  keeps _ := Eq
  keeps_eq := share_radialAssembly _ _ T

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀} (f : L.Entries L') (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The entries that a diagram induces from entries in its hole `0`. -/
noncomputable def activeStage {n : ℕ} (hn : Even (n + (L.numNegative + L'.numNegative)))
    (F : L.Strand → L'.Strand → Prop) :
    Stage (D.tangleActEntry f T J ν hJ J' ν' hJ')
      ((D.compositeAssembly (withActive L T) J ν hJ).Share
        (D.compositeAssembly (withActive L' T) J' ν' hJ') (Fin.cases F fun _ => Eq)) where
  holes := d + 1
  ends := withActiveString s₀ ss
  code := D
  source := withActive L T
  target := withActive L' T
  sourceAssembly := D.compositeAssembly (withActive L T) J ν hJ
  targetAssembly := D.compositeAssembly (withActive L' T) J' ν' hJ'
  isOrdered_source := isOrdered_compositeAssembly _ _ _ _
  isOrdered_target := isOrdered_compositeAssembly _ _ _ _
  entries := activeEntries f T n
  entries_eq := (congrArg _ (funext fun i =>
      Fin.cases rfl (fun j => (T j).signedUnit_eq hn) i)).trans
    (D.tangleActEntry_eq_entries f T J ν hJ J' ν' hJ').symm
  keeps := Fin.cases F fun _ => Eq
  keeps_eq := rfl

end Act

section Step

variable {d : ℕ} {s : List Bool} {ss : Fin d → List Bool} {s' : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s ss) s')
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- **Steps of movies can be placed into a larger diagram**: up to relabellings the same step,
performed inside the larger diagram, relates the composite diagrams, and has the entries that `D`
induces. -/
theorem isStepEntries_tangleActEntry : ∀ {X Y : OrientedTangleDiagram s} (t : TangleStep X Y)
    {m : ℕ} (J : D.PieceRegion (withActive X T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive X T))) ≃ D.SeamLoop (withActive X T))
    (hJ : D.IsRegionGluing (withActive X T) J) {m' : ℕ}
    (J' : D.PieceRegion (withActive Y T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive Y T))) ≃ D.SeamLoop (withActive Y T))
    (hJ' : D.IsRegionGluing (withActive Y T) J'),
    IsStepEntries (TangleContext.IsInside ⟨d, ss, D, T⟩ t)
      ((D.compositeAssembly (withActive X T) J ν hJ).Share
        (D.compositeAssembly (withActive Y T) J' ν' hJ') (Fin.cases t.Common fun _ => Eq))
      (D.tangleActEntry t.entry T J ν hJ J' ν' hJ')
  | _, _, .relabel e r π h, _, J, ν, hJ, _, J', ν', hJ' => by
    obtain ⟨σ, hi, hk, hσ⟩ := D.exists_relabelStep T J ν hJ J' ν' hJ' h
    exact (congrArg₂ (IsStepEntries _) hk hσ).mp
      (isStepEntries_entry σ hi fun _ _ _ _ => ⟨rfl, fun hC => nomatch hC⟩)
  | _, _, .act (L := L) (L' := L') D₁ σ T₁ J₁ ν₁ hJ₁ J₁' ν₁' hJ₁', _, J, ν, hJ, _, J', ν', hJ' => by
    let X := D₁.composite (withActive L T₁) J₁ ν₁ hJ₁
    let Y := D₁.composite (withActive L' T₁) J₁' ν₁' hJ₁'
    have hn : Even (X.numNegative + Y.numNegative + (L.numNegative + L'.numNegative)) := by
      have h1 : X.numNegative = _ := numNegative_composite_pieces D₁ T₁ J₁ ν₁ hJ₁
      have h2 : Y.numNegative = _ := numNegative_composite_pieces D₁ T₁ J₁' ν₁' hJ₁'
      exact ⟨L.numNegative + L'.numNegative + ∑ l, (T₁ l).numNegative, by omega⟩
    rw [TangleStep.common_eq (TangleStep.keeps_act_iff D₁ σ T₁ J₁ ν₁ hJ₁ J₁' ν₁' hJ₁')]
    let K : ∀ i, (withActive X T i).Strand → (withActive Y T i).Strand → Prop :=
      Fin.cases ((D₁.compositeAssembly (withActive L T₁) J₁ ν₁ hJ₁).Share
        (D₁.compositeAssembly (withActive L' T₁) J₁' ν₁' hJ₁')
        (Fin.cases (fun _ _ => False) fun _ => Eq)) fun _ => Eq
    let S : ∀ i, Stage (activeEntries (D₁.tangleActEntry σ.entry T₁ J₁ ν₁ hJ₁ J₁' ν₁' hJ₁') T
        (X.numNegative + Y.numNegative) i) (K i) :=
      Fin.cases (D₁.activeStage σ.entry T₁ J₁ ν₁ hJ₁ J₁' ν₁' hJ₁' hn fun _ _ => False)
        fun j => radialStage _ (T j)
    refine (congrArg (IsStepEntries _ _) (D.tangleActEntry_eq_entries _ T J ν hJ J' ν' hJ')).mpr
      (isStepEntries_of_stages (isOrdered_compositeAssembly (withActive X T) J ν hJ)
        (isOrdered_compositeAssembly (withActive Y T) J' ν' hJ') _ _ K S (0 : Fin (_ + 1)) rfl
        (.mk σ rfl hn) (fun _ _ => id) ?_ fun C' hC' _ _ _ _ κ κ' hK hK' => ?_)
    · rintro ⟨i, j⟩ h
      revert j h
      refine Fin.cases (fun j h => ?_) (fun i j _ => .mk (T i)) i
      revert j h
      exact fun j => Fin.cases (fun h => absurd rfl h) (fun j _ => .mk (T₁ j)) j
    · let E : TangleContext s s' := ⟨d, ss, D, T⟩
      let C : TangleContext _ s := ⟨_, _, D₁, T₁⟩
      refine ⟨rfl, fun h h' Z => ?_⟩
      cases h
      cases h'
      refine hC' Z (fun x => Fin.cases
          (motive := fun i => ∀ j : Fin (S i).holes, OrientedTangleDiagram ((S i).ends j))
          (withActive Z T₁) (fun i _ => T i) x.1 x.2)
        (withActive (C.fill Z) T) (E.fill (C.fill Z)) HEq.rfl ?_ ?_
        (D.compositeAssembly (withActive (C.fill Z) T) (E.region _) (E.seam _) (E.isRegionGluing _))
      · rintro ⟨i, j⟩ h
        revert j h
        refine Fin.cases (fun j h => ?_) (fun i j _ => rfl) i
        revert j h
        exact fun j => Fin.cases (fun h => absurd rfl h) (fun j _ => rfl) j
      · exact Fin.cases ⟨D₁.compositeAssembly (withActive Z T₁) (C.region Z) (C.seam Z)
          (C.isRegionGluing Z)⟩ fun i => ⟨radialAssembly _ (exists_radial _).choose_spec (T i)⟩

end Step

end OrientedPlanarArcCode

end BarNatan
