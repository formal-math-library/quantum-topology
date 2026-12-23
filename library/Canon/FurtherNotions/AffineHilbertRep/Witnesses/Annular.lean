import Canon.FurtherNotions.AffineHilbertRep

/-!
# Representations of the annular category as representations of the affine one

## Main definitions

* `FurtherNotions.AffineHilbertRep.ofShadedRep`: a representation of the annular category, read on the
  affine one.
-/

universe u v

namespace FurtherNotions.AffineHilbertRep

open AnnularTL

variable {δ : ℝ}

/-- A Hilbert representation of the annular category as one of the affine category, in which whole
turns act trivially. -/
def ofShadedRep (W : ShadedRep.{u} δ) : AffineHilbertRep.{u} δ where
  space := W.space
  normedAddCommGroup := W.normedAddCommGroup
  innerProductSpace := W.innerProductSpace
  completeSpace := W.completeSpace
  map := W.map
  map_id x := W.map_id x _
  map_comp E D := W.map_comp E D _
  inner_map D v w := W.inner_map D _ v w

/-- The representations of the annular category are those of the affine category in which diagrams
that differ by whole turns act alike. -/
theorem exists_ofShadedRep_eq_iff (V : AffineHilbertRep.{u} δ) :
    (∃ W : ShadedRep.{u} δ, ofShadedRep W = V) ↔ ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y),
      D.1.LooselyEquivalent D'.1 → V.map D = V.map D' := by
  constructor
  · rintro ⟨W, rfl⟩ x y D D' h
    exact W.map_eq_of_looselyEquivalent D D' h
  · intro h
    exact ⟨{ space := V.space
             map := fun D => V.map D
             map_eq_of_looselyEquivalent := fun D D' => h _ _ D D'
             map_id := fun x _ => V.map_id x
             map_comp := fun E D _ => V.map_comp E D
             inner_map := fun D _ v w => V.inner_map D v w }, rfl⟩

/-- Nothing is lost by reading a representation on the affine category. -/
theorem ofShadedRep_injective : Function.Injective (ofShadedRep.{u} (δ := δ)) := by
  rintro ⟨S, m, _, _, _, _⟩ ⟨S', m', _, _, _, _⟩ h
  injection h with h1 h2 h3 h4
  subst h1
  obtain rfl := eq_of_heq h2
  obtain rfl := eq_of_heq h3
  have h5 : @m = @m' := eq_of_heq h4
  subst h5
  rfl

/-- Irreducibility does not depend on the category. -/
theorem isIrreducible_ofShadedRep (W : ShadedRep.{u} δ) :
    (ofShadedRep W).IsIrreducible ↔ W.IsIrreducible :=
  and_congr_right fun _ => ⟨fun h U hU => h U hU.1 hU.2, fun h U hc hU => h U ⟨hc, hU⟩⟩

/-- Unitary equivalence does not depend on the category. -/
theorem unitarilyEquivalent_ofShadedRep (W : ShadedRep.{u} δ) (W' : ShadedRep.{v} δ) :
    (ofShadedRep W).UnitarilyEquivalent (ofShadedRep W') ↔ W.UnitarilyEquivalent W' :=
  Iff.rfl

/-- The invariant does not depend on the category. -/
theorem hasInvariant_ofShadedRep (W : ShadedRep.{u} δ) (inv : Invariant) :
    (ofShadedRep W).HasInvariant inv ↔ W.HasInvariant inv := by
  have hzero : W.HasLowestWeight 0 ↔ ∃ s, Nontrivial (W.space (.empty s)) := by
    constructor
    · rintro ⟨⟨x, hx, h⟩, -⟩
      rcases x with s | k
      · exact ⟨s, h⟩
      · exact absurd hx (Nat.mul_pos two_pos k.pos).ne'
    · rintro ⟨s, h⟩
      exact ⟨⟨.empty s, rfl, h⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  rcases inv with ⟨k, ω⟩ | t | s
  · constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨.marked k, rfl, h2⟩, fun x hx => h1 x (by simp only [ShadedObj.size] at hx; omega)⟩,
        fun v _ => h3 v⟩
    · rintro ⟨⟨⟨x, hx, h⟩, hlt⟩, hrho⟩
      have hlow : W.lowestWeightVectors (.marked k) = ⊤ := by
        refine top_le_iff.1 (le_iInf fun y => le_iInf fun hy => le_iInf fun D v _ => ?_)
        have := hlt y hy
        exact LinearMap.mem_ker.2 (Subsingleton.elim _ _)
      refine ⟨fun x hx => hlt x (by simp only [ShadedObj.size]; omega), ?_,
        fun v => hrho v (hlow ▸ Submodule.mem_top)⟩
      rcases x with s | j
      · exact absurd hx.symm (Nat.mul_pos two_pos k.pos).ne'
      · obtain rfl : j = k := PNat.coe_injective (by
          simp only [ShadedObj.size, ShadedObj.weight] at hx; omega)
        exact h
  · refine (and_congr hzero.symm (and_congr_right fun _ => forall_congr' fun s => ?_))
    exact ⟨fun h => ContinuousLinearMap.ext h, fun h v => congr($h v)⟩
  · constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hzero.2 ⟨s, h1⟩, fun s' => ContinuousLinearMap.ext (h3 s'), h1, h2⟩
    · rintro ⟨-, h3, h1, h2⟩
      exact ⟨h1, h2, fun s' v => congr($(h3 s') v)⟩

end FurtherNotions.AffineHilbertRep
