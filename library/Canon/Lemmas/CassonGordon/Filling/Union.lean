/-
The disjoint union of two fillings.
-/
import Canon.Lemmas.CassonGordon.Filling.Basic
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Manifold.Orientation.Sum

/-!
# Disjoint unions of fillings

Fillings of two surfaces which are the parts of a third under orientation preserving local
diffeomorphisms give a filling of the third; an empty surface has the empty filling.

## Main results

* `Knot.CassonGordon.CircleFilling.nonempty_of_isEmpty`.
* `Knot.CassonGordon.CircleFilling.nonempty_of_parts`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon.CircleFilling

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {u : F → Circle}

/-- An empty surface has the empty filling. -/
theorem nonempty_of_isEmpty [IsEmpty F] : Nonempty (CircleFilling oF u) := by
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⊥
  have : IsEmpty V := ⟨fun x => x.2⟩
  exact ⟨{
    space := V
    orientation := Manifold.Orientation.ofIsEmpty
    collar := isEmptyElim
    map := isEmptyElim
    isOpenEmbedding_collar :=
      .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 isEmptyElim)
        (fun a => isEmptyElim a) fun s _ => by
          rw [Set.eq_empty_of_isEmpty s, image_empty]
          exact isOpen_empty
    isLocalDiffeomorph_collar := fun p => isEmptyElim p
    preserves_collar := fun p => isEmptyElim p
    isCompact_core := fun t => by
      rw [Set.eq_empty_of_isEmpty (_ᶜ : Set V)]
      exact isCompact_empty
    isClosed_collar := fun t => by
      exact isClosed_discrete _
    contMDiff_map := fun x => isEmptyElim x
    map_collar := fun p => isEmptyElim p }⟩

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {oA : Manifold.Orientation (𝓡 2) A} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] [IsManifold (𝓡 2) ∞ B]
  {oB : Manifold.Orientation (𝓡 2) B}

/-- **A union of fillings.**  If two surfaces are the two disjoint parts of a third, fillings of
them give a filling of it. -/
theorem nonempty_of_parts {iA : A → F} {iB : B → F}
    (hA : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ iA) (hB : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ iB)
    (hinjA : Injective iA) (hinjB : Injective iB) (hdisj : ∀ a b, iA a ≠ iB b)
    (hcov : ∀ x, (∃ a, iA a = x) ∨ ∃ b, iB b = x)
    (hoA : oA.Preserves oF iA) (hoB : oB.Preserves oF iB)
    (CA : CircleFilling oA fun a => u (iA a)) (CB : CircleFilling oB fun b => u (iB b)) :
    Nonempty (CircleFilling oF u) := by
  classical
  let col : ℝ × F → CA.space ⊕ CB.space := fun p =>
    if h : ∃ a, iA a = p.2 then Sum.inl (CA.collar (p.1, h.choose))
    else Sum.inr (CB.collar (p.1, ((hcov p.2).resolve_left h).choose))
  have hcolA : ∀ t a, col (t, iA a) = Sum.inl (CA.collar (t, a)) := fun t a => by
    have h : ∃ a', iA a' = iA a := ⟨a, rfl⟩
    simp only [col, dif_pos h, hinjA h.choose_spec]
  have hcolB : ∀ t b, col (t, iB b) = Sum.inr (CB.collar (t, b)) := fun t b => by
    have h : ¬ ∃ a, iA a = iB b := fun ⟨a, ha⟩ => hdisj a b ha
    have h' := (hcov (iB b)).resolve_left h
    simp only [col, dif_neg h, hinjB h'.choose_spec]
  have hid : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hdA : ∀ t a, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ col (t, iA a) := fun t a =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := Prod.map id iA) (ψ := col) (w := (t, a))
      ((hid.prodMap hA) (t, a))
      (IsLocalDiffeomorphAt.comp (𝓡 3) _ (CA.isLocalDiffeomorph_collar (t, a))
        (isLocalDiffeomorphAt_inl _))
      (Filter.Eventually.of_forall fun p => hcolA p.1 p.2)
  have hdB : ∀ t b, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ col (t, iB b) := fun t b =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := Prod.map id iB) (ψ := col) (w := (t, b))
      ((hid.prodMap hB) (t, b))
      (IsLocalDiffeomorphAt.comp (𝓡 3) _ (CB.isLocalDiffeomorph_collar (t, b))
        (isLocalDiffeomorphAt_inr _))
      (Filter.Eventually.of_forall fun p => hcolB p.1 p.2)
  have hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ col := by
    rintro ⟨t, x⟩
    rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [hdA t a, hdB t b]
  have hinj : Injective col := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hcov x' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [hcolA, hcolA] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (CA.isOpenEmbedding_collar.injective (Sum.inl_injective h))
      rfl
    · rw [hcolA, hcolB] at h
      exact absurd h Sum.inl_ne_inr
    · rw [hcolB, hcolA] at h
      exact absurd h Sum.inr_ne_inl
    · rw [hcolB, hcolB] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (CB.isOpenEmbedding_collar.injective (Sum.inr_injective h))
      rfl
  have hline : Manifold.lineOrientation.Preserves Manifold.lineOrientation (id : ℝ → ℝ) :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun t =>
      Manifold.Orientation.preservesAt_id _ t
  refine ⟨{
    space := CA.space ⊕ CB.space
    orientation := CA.orientation.sum CB.orientation
    collar := col
    map := Sum.elim CA.map CB.map
    isOpenEmbedding_collar := hd.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
    isLocalDiffeomorph_collar := hd
    preserves_collar := ?_
    isCompact_core := fun t => ?_
    isClosed_collar := fun t => ?_
    contMDiff_map := CA.contMDiff_map.sumElim CB.contMDiff_map
    map_collar := ?_ }⟩
  · rw [Manifold.Orientation.preserves_iff_forall_preservesAt]
    rintro ⟨t, x⟩
    rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hj := Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Manifold.Orientation.Preserves.prodMap hline hoA mdifferentiable_id
          (hA.mdifferentiable (by simp))) (t, a)
      refine hj.of_comp_right ?_ ((hdA t a).mdifferentiableAt (by simp))
        (((hid.prodMap hA) (t, a)).mdifferentiableAt (by simp))
      refine (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        ((Manifold.Orientation.preserves_inl_comp_iff _ CB.orientation _ _).2 CA.preserves_collar)
        (t, a)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      exact (hcolA p.1 p.2).symm
    · have hj := Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Manifold.Orientation.Preserves.prodMap hline hoB mdifferentiable_id
          (hB.mdifferentiable (by simp))) (t, b)
      refine hj.of_comp_right ?_ ((hdB t b).mdifferentiableAt (by simp))
        (((hid.prodMap hB) (t, b)).mdifferentiableAt (by simp))
      refine (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        ((Manifold.Orientation.preserves_inr_comp_iff CA.orientation _ _ _).2 CB.preserves_collar)
        (t, b)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      exact (hcolB p.1 p.2).symm
  · refine (((CA.isCompact_core t).image continuous_inl).union
      ((CB.isCompact_core t).image continuous_inr)).of_isClosed_subset
      ((hd.isLocalHomeomorph.isOpenMap _ (isOpen_Ioi.prod isOpen_univ)).isClosed_compl) ?_
    rintro (y | y) hy
    · refine Or.inl ⟨y, fun ⟨⟨s, a⟩, hs, hsy⟩ => hy ⟨(s, iA a), ⟨hs.1, mem_univ _⟩, ?_⟩, rfl⟩
      rw [hcolA, hsy]
    · refine Or.inr ⟨y, fun ⟨⟨s, b⟩, hs, hsy⟩ => hy ⟨(s, iB b), ⟨hs.1, mem_univ _⟩, ?_⟩, rfl⟩
      rw [hcolB, hsy]
  · rw [isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · convert CA.isClosed_collar t using 1
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨⟨s, x⟩, hs, hsy⟩
        rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨(s, a), ⟨hs.1, mem_univ _⟩, Sum.inl_injective ((hcolA s a).symm.trans hsy)⟩
        · exact absurd ((hcolB s b).symm.trans hsy) Sum.inr_ne_inl
      · rintro y ⟨⟨s, a⟩, hs, rfl⟩
        exact ⟨(s, iA a), ⟨hs.1, mem_univ _⟩, hcolA s a⟩
    · convert CB.isClosed_collar t using 1
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨⟨s, x⟩, hs, hsy⟩
        rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact absurd ((hcolA s a).symm.trans hsy) Sum.inl_ne_inr
        · exact ⟨(s, b), ⟨hs.1, mem_univ _⟩, Sum.inr_injective ((hcolB s b).symm.trans hsy)⟩
      · rintro y ⟨⟨s, b⟩, hs, rfl⟩
        exact ⟨(s, iB b), ⟨hs.1, mem_univ _⟩, hcolB s b⟩
  · rintro ⟨t, x⟩
    rcases hcov x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [hcolA, Sum.elim_inl, CA.map_collar]
    · rw [hcolB, Sum.elim_inr, CB.map_collar]

end Knot.CassonGordon.CircleFilling
