/-
The simple metrized Lie superalgebras with a Cartan subspace are basic simple.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.DTwoOneDatum
import Canon.Lemmas.ComparisonTheorems.BasicClassical.ProjectiveRoots
import Canon.Lemmas.ComparisonTheorems.BasicClassical.PslTwo
import Canon.Lemmas.LieSuper.Kac.DatumOfRoots
import Canon.Lemmas.LieSuper.Kac.ExceptionalDatum
import Canon.Lemmas.LieSuper.Kac.OrthosymplecticRecognition
import Canon.Lemmas.LieSuper.Kac.RootDatumClassification
import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum

/-!
# The simple metrized Lie superalgebras with a Cartan subspace

A finite-dimensional simple Lie superalgebra over an algebraically closed field of characteristic
zero that is metrized by a form and has a Cartan subspace is basic simple.  Its root spaces are
lines, unless it is `psl(2|2)`.  The classification of the roots then leaves the roots of `sl(m|n)`,
of `osp(m|2n)`, of `G(3)`, of `F(4)` and of `D(2,1;α)`, and the algebra is recognised by Chevalley
generators, except for `sl(n|n)`, where it is `psl(n|n)` and is recognised by matrix units.

## Main statements

* `ComparisonTheorems.BasicClassical.isBasicSimple_of_isType`: recognition by the roots.
* `ComparisonTheorems.BasicClassical.isBasicSimple_of_isCartanSubspace`
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {H : Submodule K L}

/-- **Recognition by the roots.** A finite-dimensional simple metrized Lie superalgebra whose root
spaces are lines and whose roots are, in suitable coordinates, those of `sl(a + 1 | b + 1)` with
`a ≠ b`, of `osp(m|2n)` with `m, n ≥ 1`, of `G(3)` or of `F(4)` is isomorphic to that algebra. -/
theorem isBasicSimple_of_isType (hs : g.IsSimple) (h : g.IsMetrized B)
    (hH : g.IsCartanSubspace H)
    (hone : ∀ a : Module.Dual K H, a ≠ 0 → ∀ v ∈ g.weightSpace H a, v ≠ 0 →
      ∀ w ∈ g.weightSpace H a, ∃ t : K, w = t • v)
    (ht : (∃ a b ε δ t, a ≠ b ∧ (hH.rootDatum h hs hone).IsTypeA a b ε δ t) ∨
      (∃ m n ε δ t, 0 < n ∧ (hH.rootDatum h hs hone).IsTypeB m n ε δ t) ∨
      (∃ m n ε δ t, 0 < m ∧ 0 < n ∧ (hH.rootDatum h hs hone).IsTypeD m n ε δ t) ∨
      (∃ d x y t, (hH.rootDatum h hs hone).IsTypeG d x y t) ∨
      ∃ d e t, (hH.rootDatum h hs hone).IsTypeF d e t) : g.IsBasicSimple := by
  refine ⟨inferInstance, hs, Or.inr ?_⟩
  rcases hH.exists_cartanDatum_of_isType h hs hone ht with ⟨a, b, hab, d, hd⟩ | ⟨m, n, hn, d, hd⟩ |
    ⟨n, hn, d, hd⟩ | ⟨m, n, hm, hn, d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inl ⟨a + 1, b + 1, by omega, d.isSl_of_hasGram hab hs hd⟩
  · exact Or.inr (Or.inr (Or.inl ⟨2 * m + 1, n, d.isOsp_of_hasGram_gramB hn hs hd⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨2, n, d.isOsp_of_hasGram_gramC hn hs hd⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨2 * m, n, d.isOsp_of_hasGram_gramD hm hn hs hd⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (d.isGThree_of_hasGram hs hd)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d.isFFour_of_hasGram hs hd)))))

/-- **The simple metrized Lie superalgebras with a Cartan subspace.** A finite-dimensional simple
Lie superalgebra over an algebraically closed field of characteristic zero that is metrized by a
form and has a Cartan subspace is a Lie algebra, or it is isomorphic to `sl(m|n)` with `m ≠ n`, to
`psl(n|n)`, to `osp(m|2n)`, to `D(2,1;α)` with `α ≠ 0, -1`, to `F(4)` or to `G(3)`. -/
theorem isBasicSimple_of_isCartanSubspace (hs : g.IsSimple) (h : g.IsMetrized B)
    (hH : g.IsCartanSubspace H) : g.IsBasicSimple := by
  by_cases hodd : g.part 1 = ⊥
  · exact ⟨inferInstance, hs, Or.inl hodd⟩
  rcases forall_line_or_hasPslTwoRoots hH h hs with hone | ⟨c, c', hc⟩
  swap
  · exact ⟨inferInstance, hs, Or.inr (Or.inr (Or.inl ⟨2, hc.isPsl_two hH h hs⟩))⟩
  have key := isBasicSimple_of_isType hs h hH hone
  rcases (hH.rootDatum h hs hone).exists_isType (hH.rootSet_one_nonempty hodd) with
    ⟨a, b, ε, δ, c, hab, hA⟩ | hB | hD | hG | hF | ⟨x, y, z, hD⟩
  · by_cases heq : a = b
    · subst heq
      exact ⟨inferInstance, hs, Or.inr (Or.inr (Or.inl ⟨a + 1, isPsl_of_rootSet hs hH h hone
        (hab rfl) hA.ne_zero hA.form_sub hA.mem_even_iff hA.mem_odd_iff⟩))⟩
    · exact key (Or.inl ⟨a, b, ε, δ, c, heq, hA⟩)
  · exact key (Or.inr (Or.inl hB))
  · exact key (Or.inr (Or.inr (Or.inl hD)))
  · exact key (Or.inr (Or.inr (Or.inr (Or.inl hG))))
  · exact key (Or.inr (Or.inr (Or.inr (Or.inr hF))))
  · obtain ⟨α, hα⟩ := hD.exists_isBase
    obtain ⟨d, hd⟩ := hH.exists_cartanDatum_of_isBase h hs hone hD.add_notMem_odd
      hD.det_gramDTwoOne_ne_zero hα
    exact ⟨inferInstance, hs, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,
      isDTwoOneAlpha_of_hasGram hD.form_y_y_ne_zero hD.form_z_z_ne_zero
        hD.form_add_form_ne_zero d hs hd⟩))))⟩

end ComparisonTheorems.BasicClassical
