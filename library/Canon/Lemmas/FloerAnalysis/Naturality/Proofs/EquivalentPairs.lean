/-
Admitted pairs of equivalent systems on one placed surface reach one another.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundPairs

/-!
# Equivalent pairs

Two pairs of systems on the surface of a stage, admitted by the flavour and with equivalent
systems, reach one another through wound systems.  With the upper system fixed it is moved off
the witnesses of both pairs to one wound round the lower systems, and back; in general the lower
system is wound round the upper ones in between.

## Main definitions

* `FloerAnalysis.MOV.Stage.AreEquivalent A a b`: equivalence off the basepoint, both ways.

## Main results

* `FloerAnalysis.HasRecordEdges.reaches_of_equivalent`: equivalent admitted pairs.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open HeegaardFloer.CurveFamily MOV Isotopy

namespace MOV.Stage

variable {X : BasedThreeManifold} {A : Stage X.toClosed} {n : ℕ}
  {a b c : Fin n → Circle → A.diagram.Surface}

/-- The two families are equivalent off the basepoint in both directions. -/
def AreEquivalent (A : Stage X.toClosed) (a b : Fin n → Circle → A.diagram.Surface) : Prop :=
  ∀ m, AreEquivalentFamilies (A.diagram.w m) a b ∧ AreEquivalentFamilies (A.diagram.w m) b a

/-- A family is equivalent to itself. -/
theorem AreEquivalent.refl (a : Fin n → Circle → A.diagram.Surface) : A.AreEquivalent a a :=
  fun _ => ⟨.refl, .refl⟩

/-- Equivalence is symmetric. -/
theorem AreEquivalent.symm (h : A.AreEquivalent a b) : A.AreEquivalent b a :=
  fun m => (h m).symm

/-- Equivalence is transitive. -/
theorem AreEquivalent.trans (h : A.AreEquivalent a b) (h' : A.AreEquivalent b c) :
    A.AreEquivalent a c :=
  fun m => ⟨(h m).1.trans (h' m).1, (h' m).2.trans (h m).2⟩

/-- Isotopic systems are equivalent. -/
theorem AreEquivalent.of_isotopy {S : Set A.diagram.Surface} (hS : range A.diagram.w ⊆ S)
    (h : IsSmoothCircleIsotopy S a b) : A.AreEquivalent a b := fun m =>
  have h' := isSmoothCircleIsotopy_mono h (singleton_subset_iff.2 (hS (mem_range_self m)))
  ⟨.single (.inl h'), .single (.inl (isSmoothCircleIsotopy_symm h'))⟩

/-- A third family off the common points of two others makes no triple point with them. -/
theorem inter_eq_empty_of_disjoint
    (h : Disjoint (Manifold3.circleSet a ∩ Manifold3.circleSet b) (Manifold3.circleSet c))
    (i j l : Fin n) : range (a i) ∩ range (b j) ∩ range (c l) = ∅ ∧
      range (a i) ∩ range (c l) ∩ range (b j) = ∅ ∧
      range (c l) ∩ range (a i) ∩ range (b j) = ∅ := by
  have key : ∀ x, x ∈ range (a i) → x ∈ range (b j) → x ∉ range (c l) := fun x ha hb hc =>
    disjoint_left.1 h ⟨mem_iUnion.2 ⟨i, ha⟩, mem_iUnion.2 ⟨j, hb⟩⟩ (mem_iUnion.2 ⟨l, hc⟩)
  simp only [eq_empty_iff_forall_notMem, mem_inter_iff, not_and]
  exact ⟨fun x h' => key x h'.1 h'.2, fun x h' h'' => key x h'.1 h'' h'.2,
    fun x h' h'' => key x h'.2 h'' h'.1⟩

end MOV.Stage

namespace HasRecordEdges

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (H : HasRecordEdges X f s)
  {A : Stage X.toClosed}
include H

/-- Reaching is transitive through a strongly admissible pair. -/
theorem reaches_trans (hw : A.map '' range A.diagram.w = {X.basepoint}) {d : ℕ}
    {a b a' b' a'' b'' : Fin d → Circle → A.diagram.Surface} {g : A.IsSystemPair a b}
    {g' : A.IsSystemPair a' b'} {g'' : A.IsSystemPair a'' b''}
    (hg' : g'.stage.IsStronglyAdmissibleFor X.orientation s)
    (h : g.Reaches f s g') (h' : g'.Reaches f s g'') : g.Reaches f s g'' := by
  intro n n'' hn hn''
  obtain ⟨n', hn', -⟩ := g'.stage.exists_vertex_over hg' hw f H.paths
  exact (h n n' hn hn').trans (h' n' n'' hn' hn'')

variable {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **Admitted pairs with one upper and equivalent lower systems.** -/
theorem reaches_of_equivalent_lower (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint})
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b)
    (hg : g.stage.IsAdmissibleFor X.orientation f s)
    (hg' : g'.stage.IsAdmissibleFor X.orientation f s) (ha : A.AreEquivalent a a') :
    g.Reaches f s g' := by
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hfam := fun {S : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : IsSystem S c) => Stage.isCurveFamily_of_isSystem (A := A) h
  obtain ⟨Q, hQf, hQd, hwit⟩ := g.exists_witness hw hg
  obtain ⟨Q', hQf', hQd', hwit'⟩ := g'.exists_witness hw hg'
  rw [disjoint_union_right] at hQd hQd'
  -- the lower system wound round both
  have hα₂ : ∀ k, IsSystem (range A.diagram.w) (![a, a'] k) := fun k => by
    fin_cases k
    exacts [g.lower, g'.lower]
  obtain ⟨ε, hε, hεiso, -, hεw⟩ := A.exists_isWoundRound hside hw
    (finite_range _) subset_rfl g'.lower hα₂ (P := ∅) finite_empty f s
  have haε : Crosses a ε := hεw.crosses a ⟨0, rfl⟩
  have ha'ε : Crosses a' ε := hεw.crosses a' ⟨1, rfl⟩
  have hεb : A.BoundsIn (closure A.side) ε :=
    g'.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) hεiso
  -- the upper system wound round all, off the witnesses
  have hfin := (finite_range A.diagram.w).union (hQf.union hQf')
  have hb : IsSystem (range A.diagram.w ∪ (Q ∪ Q')) b :=
    ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun i => disjoint_union_right.2
      ⟨g.upper.disjoint_avoid i, disjoint_union_right.2
        ⟨(hQd.2.mono_right (subset_iUnion_of_subset i subset_rfl)).symm,
          (hQd'.2.mono_right (subset_iUnion_of_subset i subset_rfl)).symm⟩⟩,
      g.upper.isPreconnected_compl⟩
  have hα₄ : ∀ k, IsSystem (range A.diagram.w) (![a, a', b, ε] k) := fun k => by
    fin_cases k
    exacts [g.lower, g'.lower, g.upper, hε]
  obtain ⟨β, hβ, hiso, hP, hβw⟩ := A.exists_isWoundRound hside hw hfin subset_union_left hb hα₄
    (P := Manifold3.circleSet a ∩ Manifold3.circleSet b ∪
      Manifold3.circleSet a' ∩ Manifold3.circleSet b ∪
      Manifold3.circleSet a ∩ Manifold3.circleSet ε ∪
      Manifold3.circleSet ε ∩ Manifold3.circleSet a')
    ((((finite_curves_inter (hfam g.lower) (hfam g.upper) g.crosses).union
      (finite_curves_inter (hfam g'.lower) (hfam g'.upper) g'.crosses)).union
      (finite_curves_inter (hfam g.lower) (hfam hε) haε)).union
      (finite_curves_inter (hfam hε) (hfam g'.lower) (crosses_symm ha'ε))) f s
  have hi₀ : (a ∈ range ![a, a', b, ε]) := ⟨0, rfl⟩
  have hi₁ : (a' ∈ range ![a, a', b, ε]) := ⟨1, rfl⟩
  have hi₂ : (b ∈ range ![a, a', b, ε]) := ⟨2, rfl⟩
  have hi₃ : (ε ∈ range ![a, a', b, ε]) := ⟨3, rfl⟩
  simp only [disjoint_union_left] at hP
  obtain ⟨⟨⟨hP₁, hP₂⟩, hP₃⟩, hP₄⟩ := hP
  have hβs : IsSystem (range A.diagram.w) β := hβ.mono subset_union_left
  have hβb : A.BoundsIn A.sideᶜ β :=
    g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hiso
  let g₁ : A.IsSystemPair a β :=
    ⟨rfl, g.lower, hβs, hβw.crosses a hi₀, g.lower_bounds, hβb⟩
  let g₂ : A.IsSystemPair ε β := ⟨rfl, hε, hβs, hβw.crosses ε hi₃, hεb, hβb⟩
  let g₃ : A.IsSystemPair a' β :=
    ⟨rfl, g'.lower, hβs, hβw.crosses a' hi₁, g'.lower_bounds, hβb⟩
  have h₁ : g₁.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hβw.admissible a hi₀).1, fun m => (hβw.strong a hi₀ m).1⟩
  have h₂ : g₂.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hβw.admissible ε hi₃).1, fun m => (hβw.strong ε hi₃ m).1⟩
  have h₃ : g₃.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hβw.admissible a' hi₁).1, fun m => (hβw.strong a' hi₁ m).1⟩
  have hbβ : Crosses b β := hβw.crosses b hi₂
  have hadm := (hβw.admissible b hi₂).1
  have ebβ := Stage.AreEquivalent.of_isotopy subset_union_left hiso
  have eaε := ha.trans (Stage.AreEquivalent.of_isotopy subset_rfl hεiso)
  have eεa' := (Stage.AreEquivalent.of_isotopy subset_rfl hεiso).symm
  -- the four steps
  have s₁ := (H.reaches_upper (m₀ := m₀) hside hw g g₁ hg (h₁.isAdmissibleFor f) hbβ
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP₁ i j l).1) (ebβ m₀).1 (ebβ m₀).2
    (hwit β hβs g₁.crosses hbβ (isSmoothCircleIsotopy_mono hiso
      (union_subset_union_right _ subset_union_left)) hadm)).1
  have s₂ := (H.reaches_lower (m₀ := m₀) hside hw g₁ g₂ (h₁.isAdmissibleFor f)
    (h₂.isAdmissibleFor f) haε
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP₃ i l j).2.1) (eaε m₀).1 (eaε m₀).2
    (hβw.lower_triple a hi₀ ε hi₃ haε (hεw.admissible a ⟨0, rfl⟩).1)).1
  have s₃ := (H.reaches_lower (m₀ := m₀) hside hw g₂ g₃ (h₂.isAdmissibleFor f)
    (h₃.isAdmissibleFor f) (crosses_symm ha'ε)
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP₄ i l j).2.1) (eεa' m₀).1 (eεa' m₀).2
    (hβw.lower_triple ε hi₃ a' hi₁ (crosses_symm ha'ε) (hεw.admissible a' ⟨1, rfl⟩).2)).1
  have s₄ := (H.reaches_upper (m₀ := m₀) hside hw g' g₃ hg' (h₃.isAdmissibleFor f) hbβ
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP₂ i j l).1) (ebβ m₀).1 (ebβ m₀).2
    (hwit' β hβs g₃.crosses hbβ (isSmoothCircleIsotopy_mono hiso
      (union_subset_union_right _ subset_union_right)) hadm)).2
  exact H.reaches_trans hw h₁ s₁
    (H.reaches_trans hw h₂ s₂ (H.reaches_trans hw h₃ s₃ s₄))

/-- **Admitted pairs of equivalent systems on one surface reach one another.** -/
theorem reaches_of_equivalent (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint})
    (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
    (hg : g.stage.IsAdmissibleFor X.orientation f s)
    (hg' : g'.stage.IsAdmissibleFor X.orientation f s)
    (ha : A.AreEquivalent a a') (hb : A.AreEquivalent b b') : g.Reaches f s g' := by
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hfam := fun {S : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : IsSystem S c) => Stage.isCurveFamily_of_isSystem (A := A) h
  have hα₂ : ∀ k, IsSystem (range A.diagram.w) (![b, b'] k) := fun k => by
    fin_cases k
    exacts [g.upper, g'.upper]
  obtain ⟨δ, hδ, hδiso, -, hδw⟩ := A.exists_isWoundRound hside hw
    (finite_range _) subset_rfl g'.upper hα₂ (P := ∅) finite_empty f s
  have hbδ : Crosses b δ := hδw.crosses b ⟨0, rfl⟩
  have hδb' : Crosses δ b' := crosses_symm (hδw.crosses b' ⟨1, rfl⟩)
  have hα₃ : ∀ k, IsSystem (range A.diagram.w) (![b, δ, b'] k) := fun k => by
    fin_cases k
    exacts [g.upper, hδ, g'.upper]
  obtain ⟨α, hα, hiso, hP, hαw⟩ := A.exists_isWoundRound hside hw
    (finite_range _) subset_rfl g.lower hα₃
    (P := Manifold3.circleSet b ∩ Manifold3.circleSet δ ∪
      Manifold3.circleSet δ ∩ Manifold3.circleSet b')
    ((finite_curves_inter (hfam g.upper) (hfam hδ) hbδ).union
      (finite_curves_inter (hfam hδ) (hfam g'.upper) hδb')) f s
  simp only [disjoint_union_left] at hP
  have hi₀ : (b ∈ range ![b, δ, b']) := ⟨0, rfl⟩
  have hi₁ : (δ ∈ range ![b, δ, b']) := ⟨1, rfl⟩
  have hi₂ : (b' ∈ range ![b, δ, b']) := ⟨2, rfl⟩
  have hαb : A.BoundsIn (closure A.side) α :=
    g.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) hiso
  have hδb : A.BoundsIn A.sideᶜ δ :=
    g'.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hδiso
  let g₁ : A.IsSystemPair α b :=
    ⟨rfl, hα, g.upper, crosses_symm (hαw.crosses b hi₀), hαb, g.upper_bounds⟩
  let g₂ : A.IsSystemPair α δ :=
    ⟨rfl, hα, hδ, crosses_symm (hαw.crosses δ hi₁), hαb, hδb⟩
  let g₃ : A.IsSystemPair α b' :=
    ⟨rfl, hα, g'.upper, crosses_symm (hαw.crosses b' hi₂), hαb, g'.upper_bounds⟩
  have h₁ : g₁.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hαw.admissible b hi₀).2, fun m => (hαw.strong b hi₀ m).2⟩
  have h₂ : g₂.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hαw.admissible δ hi₁).2, fun m => (hαw.strong δ hi₁ m).2⟩
  have h₃ : g₃.stage.IsStronglyAdmissibleFor X.orientation s :=
    ⟨hside, (hαw.admissible b' hi₂).2, fun m => (hαw.strong b' hi₂ m).2⟩
  have eaα := Stage.AreEquivalent.of_isotopy subset_rfl hiso
  have eb'δ := Stage.AreEquivalent.of_isotopy subset_rfl hδiso
  have ebδ := hb.trans eb'δ
  have eδb' := eb'δ.symm
  have s₁ := H.reaches_of_equivalent_lower hside hw g g₁ hg (h₁.isAdmissibleFor f) eaα
  have s₂ := (H.reaches_upper (m₀ := m₀) hside hw g₁ g₂ (h₁.isAdmissibleFor f)
    (h₂.isAdmissibleFor f) hbδ
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.1 j l i).2.2) (ebδ m₀).1 (ebδ m₀).2
    (hαw.upper_triple b hi₀ δ hi₁ hbδ (hδw.admissible b ⟨0, rfl⟩).1)).1
  have s₃ := (H.reaches_upper (m₀ := m₀) hside hw g₂ g₃ (h₂.isAdmissibleFor f)
    (h₃.isAdmissibleFor f) hδb'
    (fun i j l => (Stage.inter_eq_empty_of_disjoint hP.2 j l i).2.2) (eδb' m₀).1 (eδb' m₀).2
    (hαw.upper_triple δ hi₁ b' hi₂ hδb' (hδw.admissible b' ⟨1, rfl⟩).2)).1
  have s₄ := H.reaches_of_equivalent_lower hside hw g₃ g' (h₃.isAdmissibleFor f) hg'
    (eaα.symm.trans ha)
  exact H.reaches_trans hw h₁ s₁
    (H.reaches_trans hw h₂ s₂ (H.reaches_trans hw h₃ s₃ s₄))

end HasRecordEdges

end FloerAnalysis

end
