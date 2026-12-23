import Canon.Lemmas.Checks.ShadedAlgebra.TemperleyLiebMap
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Tight

/-!
# The Temperley–Lieb tangles are the basis of the Temperley–Lieb space

Jones, Morrison and Snyder (p. 14) call a tangle without discs and without closed strings a
Temperley–Lieb tangle and take the space of colour `c` to be the linear span of these tangles. Up to
isotopy they are the basis of the space `ShadedPlanar.TemperleyLiebSpace c`, by their values, which
do not depend on the loop value; their number is a Catalan number.

## Main definitions

* `Checks.ShadedAlgebra.TLTangle c`: the Temperley–Lieb tangles of colour `c`.
* `Checks.ShadedAlgebra.pairing T`: the pairing of the boundary points by the strings of `T`.

## Main results

* `Checks.ShadedAlgebra.act_tlTangle`: the value of a Temperley–Lieb tangle is the basis vector of
  its pairing.
* `Checks.ShadedAlgebra.pairing_eq_iff`, `Checks.ShadedAlgebra.pairing_surjective`: two of them have
  the same pairing exactly when they are isotopic, and every pairing occurs.
* `Checks.ShadedAlgebra.card_tlTangle`: the number of Temperley–Lieb tangles up to isotopy.
* `Checks.ShadedAlgebra.exists_linearEquiv_span`: the Temperley–Lieb space is their linear span.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy TemperleyLiebB

noncomputable section

namespace Checks.ShadedAlgebra

variable {ι : Type} {X : ι → Colour} {a b l : ℕ} {w w' : List (Slice ι)}

/-- A minimum directly below a maximum is a closed string. -/
theorem not_tight_circle (u v : List (Slice ι)) (p : ℕ) :
    ¬ Tight X (u ++ [Slice.min p, Slice.max p] ++ v) := fun h => by
  refine h.of_append_left (u ++ [.min p]) [.max p] (by simp) (fun t => t = p ∨ t = p + 1)
    (col_append.2 ⟨_, col_const _ _ _ _, col_singleton.2 ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩⟩)
    (col_singleton.2 ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩) p (Or.inl rfl)
  all_goals
    simp only [Slice.pos, Slice.inp, Slice.out, FurtherNotions.PlanarIsotopy.inner, eq_iff_iff] at *
    grind

/-- No closed string can be taken away from a list of slices that has none. -/
theorem Sheds.isoIn_of_tight (h : Sheds X a b l w w') (hw : Tight X w) :
    l = 0 ∧ IsoIn X a b w w' := by
  induction h with
  | isoIn h => exact ⟨rfl, h⟩
  | loop _ _ _ => exact absurd hw (not_tight_circle _ _ _)
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨rfl, h₁⟩ := ih₁ hw
    obtain ⟨rfl, h₂⟩ := ih₂ (h₁.tight_iff.1 hw)
    exact ⟨rfl, h₁.trans h₂⟩

/-- The arcs of a tree are drawn without maxima. -/
theorem inp_eq_zero_of_mem_arcs {t : BinaryTree Unit} {g : Slice ι} (hg : g ∈ arcs t) :
    g.inp = 0 := by
  induction t generalizing g with
  | nil => simp [arcs] at hg
  | node _ s t hs ht =>
    simp only [arcs, arc, sh, List.mem_append, List.mem_cons, List.mem_map] at hg
    obtain hg | rfl | ⟨g, hg, rfl⟩ := hg
    · exact hs hg
    · rfl
    · rw [inp_shift, ht hg]

/-- The arcs of a tree have no closed string. -/
theorem tight_arcs (X : ι → Colour) (t : BinaryTree Unit) : Tight X (arcs t) := by
  have h : Tight X (arcs t ++ []) := tight_append (fun _ => inp_eq_zero_of_mem_arcs) nofun
    fun c _ hc t ht => by
      rwa [(hc : c = _)] at ht
  rwa [List.append_nil] at h

/-- A Temperley–Lieb tangle: a tangle without discs and without closed strings. -/
abbrev TLTangle (c : Colour) : Type :=
  {T : Plain c // Tight (Empty.elim : Empty → Colour) T.word}

variable {c : Colour}

/-- The pairing of the boundary points by the strings of a tangle without discs. -/
def pairing (T : Plain c) : Diagram 0 (2 * c.2) :=
  (stackDiagrams nofun 0 T.word _ T.valid (Diagram.id 0, 0)).1

/-- Every Temperley–Lieb tangle is isotopic to the arcs of a tree. -/
theorem exists_isotopic_arcTangle (T : TLTangle c) : ∃ t, Isotopic T.1 (arcTangle c t) := by
  obtain ⟨t, l, h⟩ := exists_sheds_arcTangle T.1
  exact ⟨t, isotopic_iff.2 (h.isoIn_of_tight T.2).2⟩

/-- **The value of a Temperley–Lieb tangle is the basis vector of its pairing,** for every loop
value. -/
theorem act_tlTangle (δ : ℝ) (T : TLTangle c)
    (x : ∀ i, TemperleyLiebSpace ((Empty.elim : Empty → Colour) i)) :
    (temperleyLieb δ).act T.1 x = Finsupp.single (pairing T.1) 1 := by
  set k := (stackDiagrams nofun 0 T.1.word _ T.1.valid (Diagram.id 0, 0)).2 with hk
  have h (δ : ℝ) : (temperleyLieb δ).act T.1 x = Finsupp.single (pairing T.1) ((δ : ℂ) ^ k) :=
    temperleyLieb_act_nofun_eq δ T.1 x rfl
  -- at the loop value zero the tangle has a nonzero value
  obtain ⟨t, ht⟩ := exists_isotopic_arcTangle T
  have h₀ := ((isPlanarStarAlgebra_temperleyLieb 0).1.isotopic ht x).trans
    ((congrArg _ (funext nofun)).trans (arcBasis_apply 0 c t).symm)
  have hk0 : k = 0 := by
    by_contra hk0
    rw [h, Complex.ofReal_zero, zero_pow hk0, Finsupp.single_zero] at h₀
    exact (arcBasis 0 c).ne_zero t h₀.symm
  rw [h, hk0, pow_zero]

/-- The basis vector of the pairing of the arcs of a tree. -/
theorem single_pairing_eq {T : TLTangle c} {t : BinaryTree.treesOfNumNodesEq c.2}
    (h : Isotopic T.1 (arcTangle c t)) :
    (Finsupp.single (pairing T.1) 1 : TemperleyLiebSpace c) = arcBasis 1 c t := by
  rw [arcBasis_apply, ← act_tlTangle 1 T nofun]
  exact (isPlanarStarAlgebra_temperleyLieb 1).1.isotopic h _

/-- **Temperley–Lieb tangles have the same pairing exactly when they are isotopic.** -/
theorem pairing_eq_iff {T T' : TLTangle c} : pairing T.1 = pairing T'.1 ↔ Isotopic T.1 T'.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, ht⟩ := exists_isotopic_arcTangle T
    obtain ⟨t', ht'⟩ := exists_isotopic_arcTangle T'
    have e := (single_pairing_eq ht).symm.trans
      ((congrArg (fun D => Finsupp.single D 1) h).trans (single_pairing_eq ht'))
    obtain rfl := (arcBasis 1 c).injective e
    exact isotopic_iff.2 ((isotopic_iff.1 ht).trans (isotopic_iff.1 ht').symm)
  · have e := (isPlanarStarAlgebra_temperleyLieb 1).1.isotopic h nofun
    rw [act_tlTangle, act_tlTangle] at e
    exact Finsupp.single_left_injective one_ne_zero e

/-- The arcs of a tree, as a Temperley–Lieb tangle. -/
def arcTLTangle (c : Colour) (t : BinaryTree.treesOfNumNodesEq c.2) : TLTangle c :=
  ⟨arcTangle c t, tight_arcs _ _⟩

/-- The pairings are those of the arcs of the trees. -/
theorem bijective_pairing_arcTLTangle (c : Colour) :
    Function.Bijective fun t => pairing (arcTLTangle c t).1 := by
  have hr (t) : Isotopic (arcTLTangle c t).1 (arcTangle c t) := isotopic_iff.2 (IsoIn.refl ..)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun t t' h => ?_, ?_⟩
  · exact (arcBasis 1 c).injective ((single_pairing_eq (hr t)).symm.trans
      ((congrArg (fun D => Finsupp.single D 1) h).trans (single_pairing_eq (hr t'))))
  · rw [card_diagram, if_pos ⟨c.2, by omega⟩, Fintype.card_coe,
      BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    congr 1
    omega

/-- **Every pairing is that of a Temperley–Lieb tangle.** -/
theorem pairing_surjective (D : Diagram 0 (2 * c.2)) : ∃ T : TLTangle c, pairing T.1 = D := by
  obtain ⟨t, ht⟩ := (bijective_pairing_arcTLTangle c).2 D
  exact ⟨_, ht⟩

/-- The Temperley–Lieb tangles up to isotopy are the pairings. -/
def tlTangleEquiv (c : Colour) :
    Quot (fun T T' : TLTangle c => Isotopic T.1 T'.1) ≃ Diagram 0 (2 * c.2) :=
  .ofBijective (Quot.lift (fun T => pairing T.1) fun _ _ h => pairing_eq_iff.2 h) <| by
    refine ⟨fun q q' => ?_, fun D => ?_⟩
    · induction q using Quot.ind
      induction q' using Quot.ind
      exact fun h => Quot.sound (pairing_eq_iff.1 h)
    · obtain ⟨T, hT⟩ := pairing_surjective D
      exact ⟨Quot.mk _ T, hT⟩

/-- **The number of Temperley–Lieb tangles** with `2 n` boundary points, up to isotopy. -/
theorem card_tlTangle (c : Colour) :
    Nat.card (Quot fun T T' : TLTangle c => Isotopic T.1 T'.1) =
      (2 * c.2).choose c.2 / (c.2 + 1) := by
  rw [Nat.card_congr (tlTangleEquiv c), Nat.card_eq_fintype_card, card_diagram,
    if_pos ⟨c.2, by omega⟩, ← Nat.centralBinom_eq_two_mul_choose, ← catalan_eq_centralBinom_div]
  congr 1
  omega

/-- **The Temperley–Lieb space is the linear span of the Temperley–Lieb tangles:** the formal
combinations of these tangles up to isotopy are its elements, by their values. -/
theorem exists_linearEquiv_span (c : Colour) :
    ∃ e : (Quot (fun T T' : TLTangle c => Isotopic T.1 T'.1) →₀ ℂ) ≃ₗ[ℂ] TemperleyLiebSpace c,
      ∀ (δ : ℝ) (T : TLTangle c),
        e (Finsupp.single (Quot.mk _ T) 1) = (temperleyLieb δ).act T.1 nofun := by
  refine ⟨Finsupp.domLCongr (tlTangleEquiv c), fun δ T => ?_⟩
  rw [Finsupp.domLCongr_single, act_tlTangle]
  rfl

end Checks.ShadedAlgebra
