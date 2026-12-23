/-
The twisted curves of a fractional Dehn twist are closed curves.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Skein.Surface.ArcCurve

/-!
# The domain of a fractional Dehn twist

The domain of a fractional Dehn twist is glued from the cut curves and from one interval for each
crossing point.  All ends of the cut curves and all ends of the intervals take part, each once, so
that the glued space is a compact 1-manifold without boundary.

## Main results

* `ComplementaryLemmas.FractionalTwist.isClosedManifold_twistDomain`
-/

noncomputable section

open Set unitInterval Topology TopManifold

universe u

namespace ComplementaryLemmas.FractionalTwist

variable {g : ℕ} {V : Finset (ClosedSurface g)} {k : ℕ}

/-- The interval whose end is glued to the end `j₂ n` in the twist of order `ℓ / k`: its number is
`n - ℓ` modulo `k`. -/
def source (ℓ : ℤ) (n : Fin k) : Fin k :=
  ⟨(((n : ℕ) - ℓ) % k).toNat, by
    have h := n.pos
    have h1 := Int.emod_lt_of_pos (((n : ℕ) : ℤ) - ℓ) (by exact_mod_cast h : (0 : ℤ) < k)
    have h2 := Int.emod_nonneg (((n : ℕ) : ℤ) - ℓ) (by exact_mod_cast h.ne' : (k : ℤ) ≠ 0)
    omega⟩

/-- The condition on the numbers in the definition of the twist. -/
theorem dvd_iff_eq_source (ℓ : ℤ) (m n : Fin k) :
    (k : ℤ) ∣ ((m : ℕ) : ℤ) + ℓ - (n : ℕ) ↔ m = source ℓ n := by
  have h2 := Int.emod_nonneg (((n : ℕ) : ℤ) - ℓ) (by exact_mod_cast n.pos.ne' : (k : ℤ) ≠ 0)
  have e : ((m : ℕ) : ℤ) % k = m := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast m.2)
  rw [Fin.ext_iff, source, ← Int.natCast_inj, Int.toNat_of_nonneg h2,
    show ((m : ℕ) : ℤ) + ℓ - (n : ℕ) = (m : ℕ) - ((n : ℕ) - ℓ) by ring,
    ← Int.modEq_iff_dvd, Int.ModEq, e]
  exact eq_comm

/-- Every interval is glued to one of the ends `j₂ n`. -/
theorem source_surjective (ℓ : ℤ) : Function.Surjective (source (k := k) ℓ) := fun m => by
  have h := m.pos
  have h1 := Int.emod_lt_of_pos (((m : ℕ) : ℤ) + ℓ) (by exact_mod_cast h : (0 : ℤ) < k)
  have h2 := Int.emod_nonneg (((m : ℕ) : ℤ) + ℓ) (by exact_mod_cast h.ne' : (k : ℤ) ≠ 0)
  refine ⟨⟨((((m : ℕ) : ℤ) + ℓ) % k).toNat, by omega⟩, ((dvd_iff_eq_source ℓ m _).1 ?_).symm⟩
  rw [Int.toNat_of_nonneg h2]
  exact Int.dvd_self_sub_emod

/-- The ends of the intervals, in the order of the ends `j₁`, `j₂` to which they are glued. -/
def ends (ℓ : ℤ) (x : Fin k ⊕ Fin k) : Fin k × I :=
  x.elim (fun m => (m, 0)) fun n => (source ℓ n, 1)

/-- Different ends of the cut curves are glued to different ends of intervals. -/
theorem ends_injective (ℓ : ℤ) : Function.Injective (ends (k := k) ℓ) := by
  have hs := Finite.injective_iff_surjective.2 (source_surjective (k := k) ℓ)
  rintro (m | n) (m' | n') h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact absurd (congrArg Prod.snd h) zero_ne_one
  · exact absurd (congrArg Prod.snd h) one_ne_zero
  · exact congrArg Sum.inr (hs (congrArg Prod.fst h))

/-- Each of the intervals is open in their disjoint union. -/
theorem isOpenEmbedding_mk (m : Fin k) : IsOpenEmbedding (Prod.mk m : I → Fin k × I) := by
  refine ⟨isEmbedding_prodMkRight m, ?_⟩
  rw [show range (Prod.mk m : I → Fin k × I) = Prod.fst ⁻¹' {m} by ext ⟨x, y⟩; simp [eq_comm]]
  exact (isOpen_discrete _).preimage continuous_fst

/-- The disjoint union of the intervals is a 1-manifold. -/
theorem isTopologicalManifold_intervals : IsTopologicalManifold 1 (Fin k × I) :=
  isTopologicalManifold_of_forall_exists_chart fun ⟨m, t⟩ =>
    isTopologicalManifold_unitInterval.exists_halfSpace_chart_apply (isOpenEmbedding_mk m) t

/-- The boundary of the disjoint union of the intervals consists of their ends. -/
theorem range_ends (ℓ : ℤ) : range (ends (k := k) ℓ) = boundary 1 (Fin k × I) := by
  have h : boundary 1 (Fin k × I) = {x | x.2 = 0 ∨ x.2 = 1} := by
    ext ⟨m, t⟩
    exact (mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_mk m) t).trans
      (by rw [boundary_unitInterval]; rfl)
  rw [h]
  ext ⟨m, t⟩
  constructor
  · rintro ⟨m | n, h⟩
    · exact Or.inl (congrArg Prod.snd h).symm
    · exact Or.inr (congrArg Prod.snd h).symm
  · rintro (rfl | rfl)
    · exact ⟨.inl m, rfl⟩
    · obtain ⟨n, rfl⟩ := source_surjective ℓ m
      exact ⟨.inr n, rfl⟩

variable (c : TransverseCut.{u} V k) (ℓ : ℤ)

/-- The domain of the twist is glued from the cut curves and the intervals along their ends. -/
def homeomorphGluedSpace :
    c.TwistDomain ℓ ≃ₜ GluedSpace (Sum.elim c.j₁ c.j₂) (ends ℓ) where
  toFun := Quot.lift (GluedSpace.mk _ _) (by
    rintro _ _ ⟨m, ⟨rfl, rfl⟩ | ⟨n, h, rfl, rfl⟩⟩
    · exact (GluedSpace.inl_seam (a := Sum.elim c.j₁ c.j₂) (b := ends ℓ) (.inl m)).symm
    · rw [(dvd_iff_eq_source ℓ m n).1 h]
      exact (GluedSpace.inl_seam (a := Sum.elim c.j₁ c.j₂) (b := ends ℓ) (.inr n)).symm)
  invFun := Quot.lift (Quot.mk _) (by
    rintro _ _ ⟨m | n, rfl, rfl⟩
    · exact (Quot.sound ⟨m, .inl ⟨rfl, rfl⟩⟩).symm
    · exact (Quot.sound ⟨source ℓ n, .inr ⟨n, (dvd_iff_eq_source ℓ _ n).2 rfl, rfl, rfl⟩⟩).symm)
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- **The twisted curves are closed curves**: the domain of a fractional Dehn twist is a compact
1-manifold without boundary. -/
theorem isClosedManifold_twistDomain : IsClosedManifold 1 (c.TwistDomain ℓ) := by
  have : T2Space c.Cut := c.isTopologicalManifold.t2Space
  have hi : IsEmbedding (Sum.elim c.j₁ c.j₂) :=
    (continuous_of_discreteTopology.isClosedEmbedding c.injective_j).isEmbedding
  have hj : IsEmbedding (ends (k := k) ℓ) :=
    (continuous_of_discreteTopology.isClosedEmbedding (ends_injective ℓ)).isEmbedding
  have hb : range (Sum.elim c.j₁ c.j₂) = boundary (0 + 1) c.Cut := by
    rw [Sum.elim_range]
    exact c.boundary_eq.symm
  have h0 : range (isEmptyElim : Empty → Fin k × I) = ∅ := range_eq_empty _
  have hd : Disjoint (range (ends (k := k) ℓ)) (range (isEmptyElim : Empty → Fin k × I)) :=
    h0 ▸ disjoint_empty _
  have hu : range (ends (k := k) ℓ) ∪ range (isEmptyElim : Empty → Fin k × I) =
      boundary (0 + 1) (Fin k × I) := by
    rw [h0, union_empty]
    exact range_ends ℓ
  have e := (homeomorphGluedSpace c ℓ).symm
  have : CompactSpace (c.TwistDomain ℓ) := inferInstanceAs (CompactSpace (Quot _))
  refine isClosedManifold_iff_isTopologicalManifold.2 ⟨(isTopologicalManifold_gluedSpace
    c.isTopologicalManifold hi hb isTopologicalManifold_intervals hj hd hu).of_homeomorph e,
      inferInstance, ?_⟩
  rw [← image_boundary e]
  refine image_eq_empty.2 ((boundary_gluedSpace c.isTopologicalManifold hi hb
    isTopologicalManifold_intervals hj hd hu).trans (range_eq_empty _))

end ComplementaryLemmas.FractionalTwist
