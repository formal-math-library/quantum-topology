/-
Tests for `Canon.Knot.PrimeLink`: connected sums of links and prime links.
-/
import Canon.Knot.PrimeLink
import Canon.Knot.Basic.Sanity
import Canon.Knot.ConnectedSum.Sanity
import Canon.Lemmas.ComplementaryLemmas.ConnectedSumLinking
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Knot.ConnectedSum.Witnesses.CircleGraphs
import Canon.Knot.ConnectedSum.Witnesses.TrefoilSums
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.HopfChainWitness
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.Knot.TrivialLink

namespace Knot

namespace Link

namespace PrimeLinkSanity

open scoped Manifold ContDiff
open Metric CircleGraph

/-! ### Connected sums of links: the relation -/

section Relation

variable {n₁ n₂ n : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- For knots, the relation is the connected sum of knots. -/
theorem isConnectedSum_iff_knot (K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K₁.IsConnectedSum K₂ K ↔ Knot.IsConnectedSum K₁ K₂ K := by
  constructor
  · rintro ⟨l₁, l₂, l, i₁, i₂, i, h₁, h₂, h, hs, -⟩
    have e₁ : i₁ = 0 := Subsingleton.elim _ _
    have e₂ : i₂ = 0 := Subsingleton.elim _ _
    have e : i = 0 := Subsingleton.elim _ _
    subst e₁ e₂ e
    exact ⟨l₁, l₂, l, h₁, h₂, h, hs⟩
  · rintro ⟨l₁, l₂, l, h₁, h₂, h, hs⟩
    refine ⟨l₁, l₂, l, 0, 0, 0, h₁, h₂, h, hs, ?_, ?_, ?_⟩
    · intro j hj
      exact absurd (Subsingleton.elim j 0) hj
    · intro j hj
      exact absurd (Subsingleton.elim j 0) hj
    · intro j hj
      exact absurd (Subsingleton.elim j 0) hj

/-- The relation only depends on the isotopy classes of the three links. -/
theorem isConnectedSum_congr {L₁' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h₁ : L₁.IsotopicB L₁') (h₂ : L₂.IsotopicB L₂') (h : L.IsotopicB L')
    (hs : L₁.IsConnectedSum L₂ L) : L₁'.IsConnectedSum L₂' L' := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, rest⟩ := hs
  exact ⟨l₁, l₂, l, i₁, i₂, i, g₁.trans h₁, g₂.trans h₂, g.trans h, rest⟩

/-- The two summands and the sum have at least one component each. -/
theorem pos_of_isConnectedSum (hs : L₁.IsConnectedSum L₂ L) : 0 < n₁ ∧ 0 < n₂ ∧ 0 < n := by
  obtain ⟨-, -, -, i₁, i₂, i, -⟩ := hs
  exact ⟨i₁.pos, i₂.pos, i.pos⟩

/-- The empty link is not a connected sum, and is not a summand. -/
theorem not_isConnectedSum_empty (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬L₁.IsConnectedSum L₂ L₀ ∧ ¬L₀.IsConnectedSum L₂ L ∧ ¬L₁.IsConnectedSum L₀ L :=
  ⟨fun h => absurd (pos_of_isConnectedSum h).2.2 (lt_irrefl 0),
    fun h => absurd (pos_of_isConnectedSum h).1 (lt_irrefl 0),
    fun h => absurd (pos_of_isConnectedSum h).2.1 (lt_irrefl 0)⟩

/-- A connected sum fuses one component of each summand and keeps all the others: the numbers of
components satisfy `n + 1 = n₁ + n₂`. -/
theorem card_of_isConnectedSum (hs : L₁.IsConnectedSum L₂ L) : n + 1 = n₁ + n₂ := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, -, -, -, -, hl, hr, hall⟩ := hs
  classical
  choose f hf using fun j : {j : Fin n₁ // j ≠ i₁} => (hl j.1 j.2).2
  choose g hg using fun j : {j : Fin n₂ // j ≠ i₂} => (hr j.1 j.2).2
  let φ : {j : Fin n₁ // j ≠ i₁} ⊕ {j : Fin n₂ // j ≠ i₂} → {j : Fin n // j ≠ i} :=
    Sum.elim (fun j => ⟨f j, (hf j).1⟩) (fun j => ⟨g j, (hg j).1⟩)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (a | a) (b | b) hab
      · have e : f a = f b := congrArg Subtype.val hab
        have e' : l₁ a.1 = l₁ b.1 := by rw [← (hf a).2, ← (hf b).2, e]
        exact congrArg Sum.inl (Subtype.ext (l₁.injective (congrFun e' 0)).1)
      · exfalso
        have e : f a = g b := congrArg Subtype.val hab
        have e' : l₁ a.1 = l₂ b.1 := by rw [← (hf a).2, ← (hg b).2, e]
        have h1 := (hl a.1 a.2).1 0
        have h2 := (hr b.1 b.2).1 0
        rw [e'] at h1
        exact lt_asymm h1 h2
      · exfalso
        have e : g a = f b := congrArg Subtype.val hab
        have e' : l₂ a.1 = l₁ b.1 := by rw [← (hg a).2, ← (hf b).2, e]
        have h1 := (hr a.1 a.2).1 0
        have h2 := (hl b.1 b.2).1 0
        rw [e'] at h1
        exact lt_asymm h1 h2
      · have e : g a = g b := congrArg Subtype.val hab
        have e' : l₂ a.1 = l₂ b.1 := by rw [← (hg a).2, ← (hg b).2, e]
        exact congrArg Sum.inr (Subtype.ext (l₂.injective (congrFun e' 0)).1)
    · rintro ⟨j', hj'⟩
      rcases hall j' hj' with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
      · refine ⟨Sum.inl ⟨j, hj⟩, Subtype.ext ?_⟩
        have e' : l (f ⟨j, hj⟩) = l j' := by rw [(hf ⟨j, hj⟩).2, e]
        exact (l.injective (congrFun e' 0)).1
      · refine ⟨Sum.inr ⟨j, hj⟩, Subtype.ext ?_⟩
        have e' : l (g ⟨j, hj⟩) = l j' := by rw [(hg ⟨j, hj⟩).2, e]
        exact (l.injective (congrFun e' 0)).1
  have hcard := Fintype.card_of_bijective hφ
  have c : ∀ (m : ℕ) (k : Fin m), Fintype.card {j : Fin m // j ≠ k} = m - 1 := by
    intro m k
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [Fintype.card_sum, c, c, c] at hcard
  have p₁ := i₁.pos
  have p₂ := i₂.pos
  have p := i.pos
  omega

/-- The relation is symmetric in the two summands: a half turn about the `z`-axis exchanges the
two sides of the plane `x = 0`, and a shift of all parameters by `π` puts the caps back. -/
theorem isConnectedSum_comm (hs : L₁.IsConnectedSum L₂ L) : L₂.IsConnectedSum L₁ L := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hp, hl, hr, hall⟩ := hs
  have c : ∀ {m m' : ℕ} (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m') (j : Fin m) (j' : Fin m'),
      k j = k' j' → k.swapSides j = k'.swapSides j' := by
    intro m m' k k' j j' h
    funext t
    rw [Link.swapSides_apply, Link.swapSides_apply, h]
  have x : ∀ {m : ℕ} (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (j : Fin m) (t : ℝ),
      (k.swapSides j t) 0 = -(k j (t + Real.pi)) 0 := by
    intro m k j t
    rw [Link.swapSides_apply, rotZ_pi]
    rfl
  refine ⟨l₂.swapSides, l₁.swapSides, l.swapSides, i₂, i₁, i,
    l₂.isotopic_swapSides.trans g₂, l₁.isotopic_swapSides.trans g₁,
    l.isotopic_swapSides.trans g, hp.swap, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨h0, j', hj', ej⟩ := hr j hj
    refine ⟨fun t => ?_, j', hj', c _ _ _ _ ej⟩
    rw [x]
    exact neg_neg_of_pos (h0 _)
  · intro j hj
    obtain ⟨h0, j', hj', ej⟩ := hl j hj
    refine ⟨fun t => ?_, j', hj', c _ _ _ _ ej⟩
    rw [x]
    exact neg_pos_of_neg (h0 _)
  · intro j' hj'
    rcases hall j' hj' with ⟨j, hj, ej⟩ | ⟨j, hj, ej⟩
    · exact Or.inr ⟨j, hj, c _ _ _ _ ej⟩
    · exact Or.inl ⟨j, hj, c _ _ _ _ ej⟩

/-- The relation does not depend on the numbering of the components of the sum. -/
theorem isConnectedSum_reindex (hs : L₁.IsConnectedSum L₂ L) (σ : Equiv.Perm (Fin n)) :
    L₁.IsConnectedSum L₂ (L.reindex σ) := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hp, hl, hr, hall⟩ := hs
  have a : ∀ j, l.reindex σ (σ.symm j) = l j := by
    intro j
    show l (σ (σ.symm j)) = l j
    rw [Equiv.apply_symm_apply]
  have b : ∀ j, j ≠ i → σ.symm j ≠ σ.symm i := fun j hj h => hj (σ.symm.injective h)
  refine ⟨l₁, l₂, l.reindex σ, i₁, i₂, σ.symm i, g₁, g₂, g.reindex σ, ?_, ?_, ?_, ?_⟩
  · rw [a]
    exact hp
  · intro j hj
    obtain ⟨h0, j', hj', ej⟩ := hl j hj
    exact ⟨h0, σ.symm j', b j' hj', (a j').trans ej⟩
  · intro j hj
    obtain ⟨h0, j', hj', ej⟩ := hr j hj
    exact ⟨h0, σ.symm j', b j' hj', (a j').trans ej⟩
  · intro j' hj'
    have hσ : σ j' ≠ i := fun h => hj' (by rw [← h, Equiv.symm_apply_apply])
    exact hall (σ j') hσ

/-- The relation respects reversals of components: when some components of the sum are
reversed, the sum is a connected sum of the two summands with suitable components reversed.  When
the fused component is reversed, a half turn about the `x`-axis puts the caps back. -/
theorem isConnectedSum_reorient (hs : L₁.IsConnectedSum L₂ L) (ε : Fin n → Bool) :
    ∃ (ε₁ : Fin n₁ → Bool) (ε₂ : Fin n₂ → Bool),
      (L₁.reorient ε₁).IsConnectedSum (L₂.reorient ε₂) (L.reorient ε) := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hp, hl, hr, hall⟩ := hs
  classical
  choose f hf using fun j : {j : Fin n₁ // j ≠ i₁} => (hl j.1 j.2).2
  choose g' hg using fun j : {j : Fin n₂ // j ≠ i₂} => (hr j.1 j.2).2
  let ε₁ : Fin n₁ → Bool := fun j => if h : j = i₁ then ε i else ε (f ⟨j, h⟩)
  let ε₂ : Fin n₂ → Bool := fun j => if h : j = i₂ then ε i else ε (g' ⟨j, h⟩)
  have e₁ : ε₁ i₁ = ε i := dif_pos rfl
  have e₂ : ε₂ i₂ = ε i := dif_pos rfl
  have d₁ : ∀ j (h : j ≠ i₁), ε₁ j = ε (f ⟨j, h⟩) := fun j h => dif_neg h
  have d₂ : ∀ j (h : j ≠ i₂), ε₂ j = ε (g' ⟨j, h⟩) := fun j h => dif_neg h
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = if ε i = true then Real.pi else 0 := ⟨_, rfl⟩
  refine ⟨ε₁, ε₂, (l₁.reorient ε₁).mapEquiv (rotX θ), (l₂.reorient ε₂).mapEquiv (rotX θ),
    (l.reorient ε).mapEquiv (rotX θ),
    i₁, i₂, i, ((l₁.reorient ε₁).isotopic_mapEquiv_rotX θ).symm.trans (g₁.reorient ε₁),
    ((l₂.reorient ε₂).isotopic_mapEquiv_rotX θ).symm.trans (g₂.reorient ε₂),
    ((l.reorient ε).isotopic_mapEquiv_rotX θ).symm.trans (g.reorient ε), ?_, ?_, ?_, ?_⟩
  · have a₁ : (l₁.reorient ε₁).mapEquiv (rotX θ) i₁ =
        fun t => Knot.rotX θ (l₁ i₁ (flip (ε i) t)) := by
      funext t
      show Knot.rotX θ (l₁ i₁ (flip (ε₁ i₁) t)) = _
      rw [e₁]
    have a₂ : (l₂.reorient ε₂).mapEquiv (rotX θ) i₂ =
        fun t => Knot.rotX θ (l₂ i₂ (flip (ε i) t)) := by
      funext t
      show Knot.rotX θ (l₂ i₂ (flip (ε₂ i₂) t)) = _
      rw [e₂]
    have a : (l.reorient ε).mapEquiv (rotX θ) i =
        fun t => Knot.rotX θ (l i (flip (ε i) t)) := rfl
    rw [a₁, a₂, a]
    cases hε : ε i
    · rw [hε] at hθ
      simp only [Bool.false_eq_true, if_false] at hθ
      subst hθ
      simpa only [rotX_zero, ContinuousLinearEquiv.coe_refl', id_eq, flip_false] using hp
    · rw [hε] at hθ
      simp only [if_true] at hθ
      subst hθ
      exact hp.reverse
  · intro j hj
    refine ⟨fun t => (hl j hj).1 _, f ⟨j, hj⟩, (hf ⟨j, hj⟩).1, ?_⟩
    funext t
    show Knot.rotX θ (l (f ⟨j, hj⟩) (flip (ε (f ⟨j, hj⟩)) t)) =
      Knot.rotX θ (l₁ j (flip (ε₁ j) t))
    rw [d₁ j hj, (hf ⟨j, hj⟩).2]
  · intro j hj
    refine ⟨fun t => (hr j hj).1 _, g' ⟨j, hj⟩, (hg ⟨j, hj⟩).1, ?_⟩
    funext t
    show Knot.rotX θ (l (g' ⟨j, hj⟩) (flip (ε (g' ⟨j, hj⟩)) t)) =
      Knot.rotX θ (l₂ j (flip (ε₂ j) t))
    rw [d₂ j hj, (hg ⟨j, hj⟩).2]
  · intro j' hj'
    rcases hall j' hj' with ⟨j, hj, ej⟩ | ⟨j, hj, ej⟩
    · refine Or.inl ⟨j, hj, ?_⟩
      have e' : l (f ⟨j, hj⟩) = l j' := by rw [(hf ⟨j, hj⟩).2, ej]
      have e'' : f ⟨j, hj⟩ = j' := (l.injective (congrFun e' 0)).1
      funext t
      show Knot.rotX θ (l₁ j (flip (ε₁ j) t)) = Knot.rotX θ (l j' (flip (ε j') t))
      rw [d₁ j hj, e'', ej]
    · refine Or.inr ⟨j, hj, ?_⟩
      have e' : l (g' ⟨j, hj⟩) = l j' := by rw [(hg ⟨j, hj⟩).2, ej]
      have e'' : g' ⟨j, hj⟩ = j' := (l.injective (congrFun e' 0)).1
      funext t
      show Knot.rotX θ (l₂ j (flip (ε₂ j) t)) = Knot.rotX θ (l j' (flip (ε j') t))
      rw [d₂ j hj, e'', ej]

/-- In particular a connected sum of two knots is a knot. -/
theorem card_eq_one_of_isConnectedSum {K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hs : K₁.IsConnectedSum K₂ L) : n = 1 := by
  have := card_of_isConnectedSum hs
  omega

/-- Two trivial links with two components never add up to a link with two components. -/
theorem not_isConnectedSum_unlink_two (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    ¬(unlink 2).IsConnectedSum (unlink 2) L' := fun h => by
  have := card_of_isConnectedSum h
  omega

/-- A sum of two knots is not a link with two components. -/
theorem not_isConnectedSum_knot_knot (K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) : ¬K₁.IsConnectedSum K₂ L' := fun h => by
  have := card_of_isConnectedSum h
  omega

/-- The unit law in capped position: a link one of whose components runs along the right half
of the unit circle, while the rest of the link lies in the half-space `x < 0`, is a connected sum
of itself and the unknot. -/
theorem isConnectedSum_unknot_of_isRightCapped (i : Fin n) (hi : IsRightCapped (L i))
    (hL : ∀ j, j ≠ i → ∀ t, (L j t) 0 < 0) : L.IsConnectedSum unknot L :=
  ⟨L, unknot, L, i, 0, i, IsotopicB.refl _, IsotopicB.refl _, IsotopicB.refl _, hi.isSumPosition,
    fun j hj => ⟨hL j hj, j, hj, rfl⟩, fun j hj => absurd (Subsingleton.elim j 0) hj,
    fun j hj => Or.inl ⟨j, hj, rfl⟩⟩

/-- The unknot is a unit for the connected sum: the sums of a knot `K` and the unknot, in either
order, are exactly the knots isotopic to `K`. -/
theorem isConnectedSum_unknot_iff (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (K.IsConnectedSum unknot K' ↔ K.IsotopicB K') ∧
      (unknot.IsConnectedSum K K' ↔ K.IsotopicB K') :=
  ⟨(isConnectedSum_iff_knot K unknot K').trans isConnectedSum_unknot_right_iff,
    (isConnectedSum_iff_knot unknot K K').trans isConnectedSum_unknot_left_iff⟩

/-- Any two knots have a connected sum. -/
theorem exists_isConnectedSum_knot (K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K₁.IsConnectedSum K₂ K :=
  (Knot.exists_isConnectedSum K₁ K₂).imp fun K h => (isConnectedSum_iff_knot K₁ K₂ K).2 h

/-- The connected sum of two knots is unique up to isotopy: with the existence of a sum, the
relation is, for links with one component, the graph of an operation on isotopy classes. -/
theorem isotopic_of_isConnectedSum_knot {K₁ K₂ K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K₁.IsConnectedSum K₂ K) (h' : K₁.IsConnectedSum K₂ K') : K.IsotopicB K' :=
  ((isConnectedSum_iff_knot _ _ _).1 h).isotopic ((isConnectedSum_iff_knot _ _ _).1 h')

/-- Knottedness is seen by the relation: the left trefoil is not a connected sum of two unknots,
and it has no inverse, as no sum with the left trefoil among the two summands is an unknot. -/
theorem not_isConnectedSum_leftTrefoil (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬unknot.IsConnectedSum unknot leftTrefoil ∧ ¬leftTrefoil.IsConnectedSum K unknot ∧
      ¬K.IsConnectedSum leftTrefoil unknot :=
  ⟨fun h => not_isConnectedSum_unknot_unknot_leftTrefoil ((isConnectedSum_iff_knot _ _ _).1 h),
    fun h => (not_isConnectedSum_leftTrefoil_unknot K).1 ((isConnectedSum_iff_knot _ _ _).1 h),
    fun h => (not_isConnectedSum_leftTrefoil_unknot K).2 ((isConnectedSum_iff_knot _ _ _).1 h)⟩

end Relation

/-! ### The fused component

The component of a connected sum that crosses the plane is made of the two summands: as a knot it
is a connected sum of the two components that were fused.  The tests below read this off knotted
examples, where the connected sum of knots is known. -/

section Fused

/-- The components that are fused form a connected sum of knots: if `L` is a connected sum of
`L₁` and `L₂`, some component of `L`, as a knot, is a connected sum of a component of `L₁` and a
component of `L₂`. -/
theorem exists_isConnectedSum_component {n₁ n₂ n : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hs : L₁.IsConnectedSum L₂ L) :
    ∃ (i₁ : Fin n₁) (i₂ : Fin n₂) (i : Fin n),
      Knot.IsConnectedSum (L₁.component i₁) (L₂.component i₂) (L.component i) := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, hp, -⟩ := hs
  exact ⟨i₁, i₂, i, l₁.component i₁, l₂.component i₂, l.component i, g₁.component i₁,
    g₂.component i₂, g.component i, hp⟩

/-- Every circle of the standard trivial link, as a knot, is isotopic to the round circle. -/
theorem component_unlink_isotopic (m : ℕ) (i : Fin m) :
    ((unlink m).component i).IsotopicB unknot := by
  have e : ((unlink m).component i).translate !₂[-(3 * (i : ℝ)), 0, 0] = unknot := by
    ext j t k
    show (unlinkCurve i t + (!₂[-(3 * (i : ℝ)), 0, 0] : EuclideanSpace ℝ (Fin 3))) k =
      unknotCurve t k
    fin_cases k <;> simp [unlinkCurve, unknotCurve]
  have h := translate_isotopic ((unlink m).component i) !₂[-(3 * (i : ℝ)), 0, 0]
  rw [e] at h
  exact h.symm

/-- **The trefoil is not a summand of a trivial link.**  No trivial link, with any number of
components, is a connected sum of the left trefoil and another link, in either order: the fused
circle would be a trivial knot with a trefoil summand. -/
theorem not_isConnectedSum_leftTrefoil_unlink (n₂ m : ℕ)
    (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂) :
    ¬leftTrefoil.IsConnectedSum L₂ (unlink m) ∧ ¬L₂.IsConnectedSum leftTrefoil (unlink m) := by
  have c : ∀ i : Fin 1, leftTrefoil.component i = leftTrefoil := by
    intro i
    ext j t
    rw [Subsingleton.elim j i]
    rfl
  constructor
  · intro h
    obtain ⟨i₁, i₂, i, hk⟩ := exists_isConnectedSum_component h
    rw [c] at hk
    exact (Knot.not_isConnectedSum_leftTrefoil_unknot _).1
      (hk.congr (IsotopicB.refl _) (IsotopicB.refl _) (component_unlink_isotopic m i))
  · intro h
    obtain ⟨i₁, i₂, i, hk⟩ := exists_isConnectedSum_component h
    rw [c] at hk
    exact (Knot.not_isConnectedSum_leftTrefoil_unknot _).2
      (hk.congr (IsotopicB.refl _) (IsotopicB.refl _) (component_unlink_isotopic m i))

/-- The left trefoil, as a link with one component, is a connected sum of itself and the
unknot: the fused component keeps the knotted part of the first summand. -/
theorem isConnectedSum_leftTrefoil_unknot : leftTrefoil.IsConnectedSum unknot leftTrefoil :=
  (isConnectedSum_iff_knot _ _ _).2 (Knot.isConnectedSum_unknot_right leftTrefoil)

/-- The left trefoil is not a connected sum of two trivial knots: the fused component is made of
the two summands. -/
theorem not_isConnectedSum_unknot_unknot_leftTrefoil :
    ¬unknot.IsConnectedSum unknot leftTrefoil := fun h =>
  Knot.not_isConnectedSum_unknot_unknot_leftTrefoil ((isConnectedSum_iff_knot _ _ _).1 h)

/-- The left trefoil is not a connected sum of itself and itself: a sum of two trefoils is not a
trefoil. -/
theorem not_isConnectedSum_leftTrefoil_self :
    ¬leftTrefoil.IsConnectedSum leftTrefoil leftTrefoil := fun h =>
  ((isConnectedSum_iff_knot _ _ _).1 h).not_isotopic_of_trefoil (Or.inl rfl) (IsotopicB.refl _)

end Fused

/-! ### A worked decomposition: three coplanar circles -/

section Unlink

/-- The translation by three units towards the negative `x`-axis. -/
noncomputable def back : EuclideanSpace ℝ (Fin 3) := !₂[-3, 0, 0]

/-- The middle one of three coplanar circles, moved to the origin, is the flat unit circle. -/
theorem translate_unlink_one {m : ℕ} (j : Fin m) (hj : (j : ℕ) = 1) :
    (unlink m).translate back j = flat := by
  funext t
  show unlinkCurve j t + back = flat t
  ext k
  fin_cases k <;> simp [unlinkCurve, back, flat, hj]

/-- The first circle of the standard trivial link is the flat unit circle. -/
theorem unlink_zero {m : ℕ} (j : Fin m) (hj : (j : ℕ) = 0) : unlink m j = flat := by
  funext t
  show unlinkCurve j t = flat t
  ext k
  fin_cases k <;> simp [unlinkCurve, flat, hj]

/-- The trivial link with three components is a connected sum of two trivial links with two
components each: the plane `x = 0` cuts the middle circle of three coplanar circles in two
points, and leaves one of the other circles on each side. -/
theorem isConnectedSum_unlink_two_unlink_two : (unlink 2).IsConnectedSum (unlink 2) (unlink 3) := by
  refine ⟨(unlink 2).translate back, unlink 2, (unlink 3).translate back, 1, 0, 1,
    translate_isotopic _ _, IsotopicB.refl _, translate_isotopic _ _, ?_, ?_, ?_, ?_⟩
  · rw [translate_unlink_one 1 rfl, translate_unlink_one 1 rfl, unlink_zero 0 rfl]
    exact isSumPosition_flat
  · intro j hj
    have e : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    subst e
    refine ⟨fun t => ?_, 0, by decide, ?_⟩
    · have h := Real.cos_le_one t
      show (unlinkCurve _ t + back) 0 < 0
      simp [unlinkCurve, back]
      linarith
    · rfl
  · intro j hj
    have e : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    subst e
    refine ⟨fun t => ?_, 2, by decide, ?_⟩
    · have h := Real.neg_one_le_cos t
      show 0 < (unlinkCurve _ t) 0
      simp [unlinkCurve]
      linarith
    · funext t
      show unlinkCurve _ t + back = unlinkCurve _ t
      ext k
      fin_cases k <;> simp [unlinkCurve, back]
      ring
  · intro j hj
    fin_cases j
    · exact Or.inl ⟨0, by decide, rfl⟩
    · exact absurd rfl hj
    · refine Or.inr ⟨1, by decide, ?_⟩
      funext t
      show unlinkCurve _ t = unlinkCurve _ t + back
      ext k
      fin_cases k <;> simp [unlinkCurve, back]
      ring

/-- A row of `m + 2` coplanar circles is a connected sum of the first two circles and the last
`m + 1` circles, fused along the second circle: the plane `x = 0` cuts the second circle in two
points, with the first circle on one side and all the later ones on the other.  So every trivial
link with at least two components is a connected sum of two trivial links. -/
theorem isConnectedSum_unlink_two_unlink (m : ℕ) :
    (unlink 2).IsConnectedSum (unlink (m + 1)) (unlink (m + 2)) := by
  have shift : ∀ (j : ℕ) (t : ℝ), unlinkCurve (j + 1) t + back = unlinkCurve j t := by
    intro j t
    ext k
    fin_cases k <;> simp [unlinkCurve, back]
    ring
  refine ⟨(unlink 2).translate back, unlink (m + 1), (unlink (m + 2)).translate back, 1, 0, 1,
    translate_isotopic _ _, IsotopicB.refl _, translate_isotopic _ _, ?_, ?_, ?_, ?_⟩
  · rw [translate_unlink_one 1 rfl, translate_unlink_one 1 rfl, unlink_zero 0 rfl]
    exact isSumPosition_flat
  · intro j hj
    have e : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    subst e
    refine ⟨fun t => ?_, 0, fun h => absurd (congrArg Fin.val h) (by simp), rfl⟩
    have h := Real.cos_le_one t
    show (unlinkCurve _ t + back) 0 < 0
    simp [unlinkCurve, back]
    linarith
  · intro j hj
    have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    refine ⟨fun t => ?_, j.succ, fun h => hj0 ?_, ?_⟩
    · have h := Real.neg_one_le_cos t
      have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
      show 0 < (unlinkCurve _ t) 0
      simp [unlinkCurve]
      linarith
    · have := congrArg Fin.val h
      simpa using this
    · funext t
      show unlinkCurve ((j.succ : Fin (m + 2)) : ℕ) t + back = unlinkCurve (j : ℕ) t
      rw [Fin.val_succ]
      exact shift _ t
  · intro j hj
    rcases Nat.lt_or_ge (j : ℕ) 1 with h0 | h1
    · refine Or.inl ⟨0, by decide, ?_⟩
      have e : j = 0 := Fin.ext (by simpa using h0)
      subst e
      rfl
    · have h2 : 2 ≤ (j : ℕ) := by
        rcases Nat.lt_or_ge (j : ℕ) 2 with h | h
        · exact absurd (Fin.ext (by simp; omega)) hj
        · exact h
      have hlt : (j : ℕ) - 1 < m + 1 := by have := j.isLt; omega
      refine Or.inr ⟨⟨(j : ℕ) - 1, hlt⟩, fun h => ?_, ?_⟩
      · have := congrArg Fin.val h
        simp at this
        omega
      · funext t
        show unlinkCurve ((j : ℕ) - 1) t = unlinkCurve (j : ℕ) t + back
        have e : (j : ℕ) = (j : ℕ) - 1 + 1 := by omega
        rw [e, shift]
        simp

end Unlink

/-- A sum along one component of links with several components.  The chain of three circles, the
unit circle and two small circles around its points `(-1, 0, 0)` and `(1, 0, 0)`, is a connected
sum of two Hopf links: the plane `x = 0` cuts the unit circle and leaves one small circle on each
side. -/
theorem isConnectedSum_hopfLink_hopfLink :
    hopfLink.IsConnectedSum hopfLink HopfChainWitness.chain :=
  isConnectedSum_congr (HopfChainWitness.pair_isotopic_hopfLink _ _ _)
    (HopfChainWitness.pair_isotopic_hopfLink _ _ _) (IsotopicB.refl _)
    HopfChainWitness.chain_isConnectedSum

/-! ### Linking numbers and orientations -/

/-- **Total linking numbers add up.**  In a connected sum the fused component is linked with each
other component as in the summand of that component, and components of different summands are not
linked. -/
theorem totalLinkingNumber_of_isConnectedSum {n₁ n₂ n : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hs : L₁.IsConnectedSum L₂ L) :
    L.totalLinkingNumber = L₁.totalLinkingNumber + L₂.totalLinkingNumber :=
  ComplementaryLemmas.ConnectedSumLinking.totalLinkingNumber_eq_add hs

/-- The summands are oriented links: the Hopf link with one circle reversed has the opposite linking
number, so it is not a connected sum of the Hopf link and a knot. -/
theorem not_isConnectedSum_hopfLink_reorient (ε : Fin 2 → Bool) (hε : ε 0 ≠ ε 1)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬hopfLink.IsConnectedSum K (hopfLink.reorient ε) :=
  ComplementaryLemmas.ConnectedSumLinking.not_isConnectedSum_reorient_hopfLink hε K

/-! ### Prime links -/

section Prime

variable {n : ℕ}

/-- The model of the trivial link with one unit circle is the unknot. -/
theorem unlink_one : unlink 1 = unknot := by
  refine Link.ext fun i t => ?_
  have e : i = 0 := Subsingleton.elim _ _
  subst e
  show unlinkCurve 0 t = unknotCurve t
  rw [unlinkCurve_zero]

/-- Primality through the model `Knot.unlink n` of the trivial link, made of unit circles with
centres `(3 i, 0, 0)`: this model is isotopic to the standard trivial link `Knot.trivialLink n`
of the definition, so either may be used in both clauses. -/
theorem isPrime_iff_unlink (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.IsPrime ↔ ¬(1 ≤ n ∧ n ≤ 2 ∧ L.UnorientedEquivalent (unlink n).toSphere) ∧
      ∀ (n₁ n₂ : ℕ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
        (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂)
        (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        l.toSphere.UnorientedEquivalent L → L₁.IsConnectedSum L₂ l →
          (n₁ = 1 ∧ L₁.UnorientedEquivalent (unlink n₁)) ∨
            (n₂ = 1 ∧ L₂.UnorientedEquivalent (unlink n₂)) := by
  unfold IsPrime
  simp only [unorientedEquivalent_trivialLink_toSphere_iff,
    unorientedEquivalent_trivialLink_iff_unlink]

/-- Primality only depends on the link up to relabelling, reorientation and isotopy. -/
theorem isPrime_congr {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.UnorientedEquivalent L') (hL : L.IsPrime) : L'.IsPrime := by
  refine ⟨fun ht => hL.1 ⟨ht.1, ht.2.1, h.trans ht.2.2⟩, fun n₁ n₂ L₁ L₂ l hl hs => ?_⟩
  exact hL.2 n₁ n₂ L₁ L₂ l (hl.trans h.symm) hs

/-- Isotopic links are prime together. -/
theorem isPrime_iff_of_isotopic {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') : L.IsPrime ↔ L'.IsPrime :=
  ⟨isPrime_congr h.equivalent.unorientedEquivalent,
    isPrime_congr h.symm.equivalent.unorientedEquivalent⟩

/-- Primality does not depend on the numbering of the components. -/
theorem isPrime_reindex_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).IsPrime ↔ L.IsPrime :=
  ⟨isPrime_congr (equivalent_reindex L σ).symm.unorientedEquivalent,
    isPrime_congr (equivalent_reindex L σ).unorientedEquivalent⟩

/-- Primality does not depend on the orientations of the components. -/
theorem isPrime_reorient_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) : (L.reorient ε).IsPrime ↔ L.IsPrime :=
  ⟨isPrime_congr (unorientedEquivalent_reorient L ε).symm,
    isPrime_congr (unorientedEquivalent_reorient L ε)⟩

/-- The empty link is prime: it is not a trivial link with one or two components, and it has no
decomposition, since a connected sum has a component. -/
theorem isPrime_empty (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    L.IsPrime :=
  ⟨fun ht => absurd ht.1 (by norm_num), fun _ _ _ _ _ _ hs =>
    absurd (pos_of_isConnectedSum hs).2.2 (lt_irrefl 0)⟩

/-- The unknot is not prime. -/
theorem not_isPrime_unknot : ¬unknot.toSphere.IsPrime := fun h =>
  ((isPrime_iff_unlink _).1 h).1
    ⟨le_refl 1, by norm_num, by rw [unlink_one]; exact UnorientedEquivalent.refl _⟩

/-- A trivial knot of `ℝ³`, seen in the sphere, is not prime. -/
theorem not_isPrime_of_trivial_knot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.UnorientedEquivalent unknot) : ¬K.toSphere.IsPrime := fun h =>
  not_isPrime_unknot (isPrime_congr
    (hK.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective) h)

/-- The trivial link with two components is not prime. -/
theorem not_isPrime_unlink_two : ¬(unlink 2).toSphere.IsPrime := fun h =>
  ((isPrime_iff_unlink _).1 h).1 ⟨by norm_num, le_refl 2, UnorientedEquivalent.refl _⟩

/-- The trivial link with three components is not prime: it is a sum of two links, neither of
which is an unknot. -/
theorem not_isPrime_unlink_three : ¬(unlink 3).toSphere.IsPrime := fun h => by
  rcases h.2 2 2 (unlink 2) (unlink 2) (unlink 3) (UnorientedEquivalent.refl _)
    isConnectedSum_unlink_two_unlink_two with h' | h'
  · exact absurd h'.1 (by norm_num)
  · exact absurd h'.1 (by norm_num)

/-- No trivial link with a component is prime: with one or two components it is excluded by
name, and with more it is a connected sum of two trivial links with at least two components
each. -/
theorem not_isPrime_unlink (n : ℕ) (hn : 1 ≤ n) : ¬(unlink n).toSphere.IsPrime := fun h => by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · exact ((isPrime_iff_unlink _).1 h).1 ⟨hn, Nat.lt_succ_iff.1 h3, UnorientedEquivalent.refl _⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases h.2 2 (m + 1) (unlink 2) (unlink (m + 1)) (unlink (m + 2)) (UnorientedEquivalent.refl _)
      (isConnectedSum_unlink_two_unlink m) with h' | h'
    · exact absurd h'.1 (by norm_num)
    · have := h'.1
      omega

/-- No standard trivial link with a component is prime: the circles of diameter `1/2` centred at
the lattice points of the first axis, as the definition names them. -/
theorem not_isPrime_trivialLink (n : ℕ) (hn : 1 ≤ n) : ¬(trivialLink n).toSphere.IsPrime :=
  fun h => not_isPrime_unlink n hn
    ((isPrime_iff_of_isotopic (trivialLink_isotopic_unlink n).toSphere).1 h)

/-- A link of the sphere that comes from `ℝ³` is prime exactly when it is not a trivial link with
one or two components and each of its own decompositions in `ℝ³` has an unknot among the two
summands: the other representatives of the link, and the forgotten numbering and orientations,
do not matter. -/
theorem isPrime_toSphere_iff (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    l.toSphere.IsPrime ↔ ¬(1 ≤ n ∧ n ≤ 2 ∧ l.UnorientedEquivalent (unlink n)) ∧
      ∀ (n₁ n₂ : ℕ) (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
        (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂), L₁.IsConnectedSum L₂ l →
          (n₁ = 1 ∧ L₁.UnorientedEquivalent (unlink n₁)) ∨
            (n₂ = 1 ∧ L₂.UnorientedEquivalent (unlink n₂)) := by
  rw [isPrime_iff_unlink]
  constructor
  · intro h
    refine ⟨fun ht => h.1 ⟨ht.1, ht.2.1, unorientedEquivalent_toSphere_iff.2 ht.2.2⟩, ?_⟩
    intro n₁ n₂ L₁ L₂ hs
    exact h.2 n₁ n₂ L₁ L₂ l (UnorientedEquivalent.refl _) hs
  · intro h
    refine ⟨fun ht => h.1 ⟨ht.1, ht.2.1, unorientedEquivalent_toSphere_iff.1 ht.2.2⟩, ?_⟩
    intro n₁ n₂ L₁ L₂ l' hl' hs
    obtain ⟨σ, ε, hiso⟩ := unorientedEquivalent_toSphere_iff.1 hl'
    obtain ⟨ε₁, ε₂, hs'⟩ := isConnectedSum_reorient (isConnectedSum_reindex hs σ) ε
    have hs'' := isConnectedSum_congr (IsotopicB.refl _) (IsotopicB.refl _) hiso hs'
    rcases h.2 n₁ n₂ _ _ hs'' with ⟨e, ht⟩ | ⟨e, ht⟩
    · exact Or.inl ⟨e, (unorientedEquivalent_reorient L₁ ε₁).trans ht⟩
    · exact Or.inr ⟨e, (unorientedEquivalent_reorient L₂ ε₂).trans ht⟩

/-- In a decomposition of a knot both summands are knots. -/
theorem card_eq_one_of_isConnectedSum_knot {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hs : L₁.IsConnectedSum L₂ K) :
    n₁ = 1 ∧ n₂ = 1 := by
  have h := card_of_isConnectedSum hs
  have p := pos_of_isConnectedSum hs
  omega

/-- The unit circle of the plane `z = 0` run backwards is isotopic to itself run forwards: a half
turn about the `x`-axis, reached through the rotations about this axis, reverses it. -/
theorem reverse_unknot_isotopic : unknot.reverse.IsotopicB unknot := by
  apply IsotopicB.symm
  refine isotopic_of_curveFamily unknot unknot.reverse
    (fun u _ t => !₂[Real.cos t, Real.cos (Real.pi * u) * Real.sin t,
      Real.sin (Real.pi * u) * Real.sin t]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _
    rw [contDiff_euclidean]
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.pi * p.1 := contDiff_const.mul contDiff_fst
    intro k
    fin_cases k
    · exact Real.contDiff_cos.comp contDiff_snd
    · exact (Real.contDiff_cos.comp hu).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp hu).mul (Real.contDiff_sin.comp contDiff_snd)
  · intro u _ _ t
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro u _ _ t
    have h : HasDerivAt (fun t : ℝ => (!₂[Real.cos t, Real.cos (Real.pi * u) * Real.sin t,
        Real.sin (Real.pi * u) * Real.sin t] : EuclideanSpace ℝ (Fin 3)))
        (!₂[-Real.sin t, Real.cos (Real.pi * u) * Real.cos t,
          Real.sin (Real.pi * u) * Real.cos t] : EuclideanSpace ℝ (Fin 3)) t := by
      rw [hasDerivAt_euclidean_iff]
      intro k
      fin_cases k
      · exact Real.hasDerivAt_cos t
      · exact (Real.hasDerivAt_sin t).const_mul _
      · exact (Real.hasDerivAt_sin t).const_mul _
    rw [h.deriv]
    intro h0
    have a0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
    have a1 : Real.cos (Real.pi * u) * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
    have a2 : Real.sin (Real.pi * u) * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 2
    have b := Real.sin_sq_add_cos_sq t
    have c := Real.sin_sq_add_cos_sq (Real.pi * u)
    have d : Real.cos t = 0 := by
      have : Real.cos t = (Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2) * Real.cos t := by
        rw [c, one_mul]
      rw [this]
      linear_combination Real.sin (Real.pi * u) * a2 + Real.cos (Real.pi * u) * a1
    have e : Real.sin t = 0 := by linarith
    rw [d, e] at b
    norm_num at b
  · intro u _ j j' s t h
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have a0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
    have a1 : Real.cos (Real.pi * u) * Real.sin s = Real.cos (Real.pi * u) * Real.sin t :=
      congrFun (congrArg WithLp.ofLp h) 1
    have a2 : Real.sin (Real.pi * u) * Real.sin s = Real.sin (Real.pi * u) * Real.sin t :=
      congrFun (congrArg WithLp.ofLp h) 2
    have c := Real.sin_sq_add_cos_sq (Real.pi * u)
    have d : Real.sin s = Real.sin t := by
      have e1 : Real.sin s = (Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2) * Real.sin s := by
        rw [c, one_mul]
      have e2 : Real.sin t = (Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2) * Real.sin t := by
        rw [c, one_mul]
      rw [e1, e2]
      linear_combination Real.sin (Real.pi * u) * a2 + Real.cos (Real.pi * u) * a1
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq a0 d
  · intro j t
    have e : j = 0 := Subsingleton.elim _ _
    subst e
    show _ = unknotCurve t
    simp [unknotCurve]
  · intro j t
    have e : j = 0 := Subsingleton.elim _ _
    subst e
    show _ = unknotCurve (-t)
    simp [unknotCurve]

/-- A knot that is trivial as an unoriented knot is isotopic to the round circle. -/
theorem isotopic_unknot_of_unorientedEquivalent {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.UnorientedEquivalent unknot) : K.IsotopicB unknot := by
  rcases unorientedEquivalent_iff.1 h with h | h
  · exact h
  · have h' := h.reverse
    rw [reverse_reverse] at h'
    exact h'.trans reverse_unknot_isotopic

/-- For knots, trivial as an unoriented knot and isotopic to the round circle are the same. -/
theorem unorientedEquivalent_unknot_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.UnorientedEquivalent unknot ↔ K.IsotopicB unknot :=
  ⟨isotopic_unknot_of_unorientedEquivalent, fun h => h.equivalent.unorientedEquivalent⟩

/-- For knots the two notions of primality are linked: a knot of `ℝ³` is prime as a link of the
sphere exactly when it is knotted and is not a connected sum of two knotted knots, that is, when
it is a nontrivial prime knot in the sense of `Knot.IsPrime`. -/
theorem isPrime_toSphere_knot_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toSphere.IsPrime ↔ ¬K.IsotopicB unknot ∧ Knot.IsPrime K := by
  rw [isPrime_toSphere_iff, unlink_one, unorientedEquivalent_unknot_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ⟨le_refl 1, by norm_num, h⟩, fun K₁ K₂ hs => ?_⟩
    have h := h2 1 1 K₁ K₂ ((isConnectedSum_iff_knot K₁ K₂ K).2 hs)
    rw [unlink_one, unorientedEquivalent_unknot_iff, unorientedEquivalent_unknot_iff] at h
    exact h.imp (fun h => h.2) fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 h.2.2, fun n₁ n₂ L₁ L₂ hs => ?_⟩
    obtain ⟨rfl, rfl⟩ := card_eq_one_of_isConnectedSum_knot hs
    rw [unlink_one, unorientedEquivalent_unknot_iff, unorientedEquivalent_unknot_iff]
    exact (h2 L₁ L₂ ((isConnectedSum_iff_knot L₁ L₂ K).1 hs)).imp (fun h => ⟨rfl, h⟩)
      fun h => ⟨rfl, h⟩

/-- A prime knot is not a connected sum of two knotted knots: if a knot of `ℝ³` is prime as a
link of the sphere and is a connected sum of two knots, one of them is trivial. -/
theorem trivial_of_isPrime_of_isConnectedSum {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toSphere.IsPrime) (hs : Knot.IsConnectedSum K₁ K₂ K) :
    K₁.UnorientedEquivalent unknot ∨ K₂.UnorientedEquivalent unknot := by
  have h := ((isPrime_iff_unlink _).1 hK).2 1 1 K₁ K₂ K (UnorientedEquivalent.refl _)
    ((isConnectedSum_iff_knot K₁ K₂ K).2 hs)
  rw [unlink_one] at h
  exact h.imp (fun h => h.2) fun h => h.2

/-- A knot of `ℝ³` that is a connected sum of two knotted knots is not prime. -/
theorem not_isPrime_of_isConnectedSum {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hs : Knot.IsConnectedSum K₁ K₂ K) (h₁ : ¬K₁.UnorientedEquivalent unknot)
    (h₂ : ¬K₂.UnorientedEquivalent unknot) : ¬K.toSphere.IsPrime := fun hK =>
  (trivial_of_isPrime_of_isConnectedSum hK hs).elim h₁ h₂

/-- **A split link with a knotted component is not prime.**  There is a link with two components,
a left trefoil in the half-space `x ≤ 1` and a round circle in the half-space `x ≥ 2`, that is not
prime: it is a connected sum of the trefoil and the trivial link with two components, and neither
summand is an unknot. -/
theorem exists_split_not_isPrime :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, (L.component 0).IsotopicB leftTrefoil ∧
      (∀ t, (L 0 t) 0 ≤ 1) ∧ (∀ t, 2 ≤ (L 1 t) 0) ∧ ¬L.toSphere.IsPrime := by
  obtain ⟨k, hk, hcap⟩ := exists_isotopic_isRightCapped leftTrefoil
  have hx : ∀ t, (k 0 t) 0 ≤ 1 := by
    intro t
    obtain ⟨c, hc, h1, h2⟩ := hcap
    by_cases ht : c < Real.cos t
    · rw [h1 t ht]
      simpa using Real.cos_le_one t
    · have := h2 t (lt_of_le_of_lt (not_lt.1 ht) hc)
      linarith
  have hy : ∀ t, 2 ≤ (unlink 2 1 t) 0 := by
    intro t
    show 2 ≤ (unlinkCurve (1 : Fin 2) t) 0
    have := Real.neg_one_le_cos t
    simp [unlinkCurve]
    linarith
  let L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
    { toFun := fun i => if (i : ℕ) = 0 then k 0 else unlink 2 1
      contMDiff' := fun i => by
        by_cases hi : (i : ℕ) = 0
        · simpa [hi] using k.contMDiff 0
        · simpa [hi] using (unlink 2).contMDiff 1
      periodic' := fun i => by
        by_cases hi : (i : ℕ) = 0
        · simpa [hi] using k.periodic 0
        · simpa [hi] using (unlink 2).periodic 1
      mfderiv_ne_zero' := fun i t => by
        by_cases hi : (i : ℕ) = 0
        · rw [if_pos hi]
          exact k.mfderiv_ne_zero 0 t
        · rw [if_neg hi]
          exact (unlink 2).mfderiv_ne_zero 1 t
      injective' := fun i j s t h => by
        by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
        · simp only [hi, hj, if_true] at h
          exact ⟨Fin.ext (hi.trans hj.symm), (k.injective h).2⟩
        · simp only [hi, hj, if_true, if_false] at h
          have h1 := hx s
          have h2 := hy t
          rw [h] at h1
          linarith
        · simp only [hi, hj, if_true, if_false] at h
          have h1 := hx t
          have h2 := hy s
          rw [h] at h2
          linarith
        · simp only [hi, hj, if_false] at h
          exact ⟨Fin.ext (by omega), ((unlink 2).injective h).2⟩ }
  have hL0 : L 0 = k 0 := rfl
  have hL1 : L 1 = unlink 2 1 := rfl
  have hs : k.IsConnectedSum (unlink 2) L := by
    refine ⟨k, unlink 2, L, 0, 0, 0, IsotopicB.refl _, IsotopicB.refl _, IsotopicB.refl _, ?_, ?_, ?_,
      ?_⟩
    · rw [hL0, unlink_zero 0 rfl]
      exact hcap.isSumPosition
    · intro j hj
      exact absurd (Subsingleton.elim j 0) hj
    · intro j hj
      have e : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      subst e
      exact ⟨fun t => by linarith [hy t], 1, by decide, hL1⟩
    · intro j hj
      have e : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      subst e
      exact Or.inr ⟨1, by decide, hL1.symm⟩
  refine ⟨L, ?_, fun t => hx t, fun t => hy t, fun h => ?_⟩
  · have e : L.component 0 = k := by
      ext j t
      rw [Subsingleton.elim j 0]
      rfl
    rw [e]
    exact hk
  · rcases ((isPrime_toSphere_iff L).1 h).2 1 2 k (unlink 2) hs with ⟨-, ht⟩ | ⟨e, -⟩
    · rw [unlink_one] at ht
      exact not_isotopic_leftTrefoil_unknot
        (hk.symm.trans (isotopic_unknot_of_unorientedEquivalent ht))
    · exact absurd e (by norm_num)

/-- **The trefoil is a prime link**: it is knotted, and a knot of genus one is no sum of two knotted
knots. -/
theorem isPrime_leftTrefoil : leftTrefoil.toSphere.IsPrime :=
  (isPrime_toSphere_knot_iff _).2
    ⟨not_isotopic_leftTrefoil_unknot, Knot.ConnectedSum.Sanity.isPrime_trefoil.1.1⟩

/-- A link with two components, each an unknot when taken alone, is prime unless it is trivial: a
summand of an unknot is an unknot. -/
theorem isPrime_of_component_isotopic_unknot {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : ∀ i, (L.component i).IsotopicB unknot) (hL : ¬L.UnorientedEquivalent (unlink 2)) :
    L.toSphere.IsPrime := by
  have e (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 1) : K.component i = K := by
    ext j t
    rw [Subsingleton.elim j i]
    rfl
  refine (isPrime_toSphere_iff L).2 ⟨fun h => hL h.2.2, fun n₁ n₂ L₁ L₂ hs => ?_⟩
  obtain ⟨i₁, i₂, i, hk⟩ := exists_isConnectedSum_component hs
  obtain ⟨h₁, h₂⟩ := hk.isotopic_unknot (h i)
  have hc := card_of_isConnectedSum hs
  have hp := pos_of_isConnectedSum hs
  rcases (by omega : n₁ = 1 ∨ n₂ = 1) with rfl | rfl
  · rw [e] at h₁
    exact Or.inl ⟨rfl, by rw [unlink_one]; exact h₁.equivalent.unorientedEquivalent⟩
  · rw [e] at h₂
    exact Or.inr ⟨rfl, by rw [unlink_one]; exact h₂.equivalent.unorientedEquivalent⟩

/-- **The Hopf link is prime**: its two circles are unknots, and they are linked. -/
theorem isPrime_hopfLink : hopfLink.toSphere.IsPrime := by
  refine isPrime_of_component_isotopic_unknot (fun i => ?_) not_unorientedEquivalent_hopfLink_unlink
  fin_cases i
  · exact Link.Sanity.component_hopfLink_zero ▸ IsotopicB.refl _
  · exact Link.Sanity.isotopic_component_hopfLink_one

end Prime

end PrimeLinkSanity

end Link

end Knot
