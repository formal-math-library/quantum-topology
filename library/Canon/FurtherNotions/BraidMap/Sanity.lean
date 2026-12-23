/-
Tests for the map of a braid on the homology of a cable.
-/
import Canon.Lasagna.CabledHomology.Sanity
import Canon.Lasagna.CabledKhR
import Canon.Models.FurtherNotions.BraidClassMap
import Canon.Models.FurtherNotions.ParallelBraids
import Canon.FurtherNotions.BraidMap

/-!
# Tests for the map of a braid

* On every lasagna algebra every braid of the parallels acts by exactly one family of automorphisms.
  A braid at rest acts as the identity, a braid that runs through two others acts by the composite
  of their maps, and braids joined by a homotopy act by the same maps: the braid groups act.
* A homomorphism is the action of the permutations of equally directed parallels exactly when every
  braid of such parallels acts by its value at the permutation of the braid.
* In the theory of colourings of the components of links a braid moves the colours by its
  permutation.  The exchange of two parallels is not the identity there.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric Lasagna Set Function

namespace FurtherNotions

open FloerLinks.ColouringTheory (colouringTheory permute)

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-! ### The braid groups act -/

section Theory

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

/-- **Every braid acts**, by exactly one automorphism of every bidegree, on every lasagna
algebra. -/
theorem existsUnique_inTheory (A : Theory.{v} R N) (T : Knot.Tube L) (b : CableBraid k) :
    ∃! f, IsBraidMap.InTheory A T b f :=
  ⟨fun d => LinearEquiv.ofBijective (A.classMap T _ d) (bijective_classMap _ d),
    inTheory_iff_classMap.2 fun _ => rfl, fun _ h => funext fun d =>
      LinearEquiv.toLinearMap_injective (inTheory_iff_classMap.1 h d)⟩

/-- A braid at rest acts as the identity. -/
theorem inTheory_one {b : CableBraid k}
    (hb : ∀ a, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, b.path a ρ = a.point) : IsBraidMap.InTheory A T b 1 := by
  obtain ⟨σ, γ, h⟩ := b
  obtain rfl : σ = 1 := StatementNotions.BraidClasses.onStrands_injective fun a => by
    rw [← (h.2.1 a).2, CablePerm.onStrands_one]
    exact hb a 1 ⟨by norm_num, le_rfl⟩
  refine inTheory_iff_classMap.2 fun d => (Theory.classMap_refl d).symm.trans
    (congrArg (fun q => A.classMap T q d) (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun u => Subtype.ext (funext fun a => ?_)))))
  exact (congrArg Strand.point (CablePerm.onStrands_one a)).trans
    (hb a _ ⟨by linarith [u.2.1], by linarith [u.2.2]⟩).symm

/-- **Products.**  A braid that runs through `b` and then through `b'` acts by the maps of `b`
followed by those of `b'`. -/
theorem inTheory_mul {b b' c : CableBraid k}
    {f f' : ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d}
    (h : IsBraidMap.InTheory A T b f) (h' : IsBraidMap.InTheory A T b' f')
    (hc : ∀ a, ∀ ρ ∈ Icc (1 / 2 : ℝ) (3 / 4), c.path a ρ = b.path a (2 * ρ - 1 / 2))
    (hc' : ∀ a, ∀ ρ ∈ Icc (3 / 4 : ℝ) 1,
      c.path a ρ = b'.path (b.perm.onStrands a) (2 * ρ - 1)) :
    IsBraidMap.InTheory A T c (f' * f) := by
  obtain ⟨σ, γ, hγ⟩ := c
  obtain rfl : σ = b'.perm * b.perm := StatementNotions.BraidClasses.onStrands_injective fun a => by
    rw [← (hγ.2.1 a).2, CablePerm.onStrands_mul, ← (b'.isBraidPath.2.1 _).2]
    exact (hc' a 1 ⟨by norm_num, le_rfl⟩).trans (by norm_num)
  refine inTheory_iff_classMap.2 fun d => ?_
  refine (congrArg₂ LinearMap.comp (inTheory_iff_classMap.1 h' d)
    (inTheory_iff_classMap.1 h d)).trans ((Theory.classMap_trans _ _ d).symm.trans
      (congrArg (fun q => A.classMap T q d) (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun u => Subtype.ext (funext fun a => ?_))))))
  have hu := u.2
  rw [Path.trans_apply]
  split_ifs with hh
  · refine Eq.trans ?_ (hc a ((1 + u) / 2) ⟨by linarith [hu.1], by linarith⟩).symm
    show b.path a ((1 + 2 * (u : ℝ)) / 2) = _
    ring_nf
  · refine Eq.trans ?_ (hc' a ((1 + u) / 2) ⟨by linarith, by linarith [hu.2]⟩).symm
    show b'.path (b.perm.onStrands a) ((1 + (2 * (u : ℝ) - 1)) / 2) = _
    ring_nf

/-- **Homotopic braids** act by the same maps. -/
theorem inTheory_iff_of_homotopy {b b' : CableBraid k} (hb : b.perm = b'.perm)
    {H : ℝ → ℝ → Strand k → ℂ} (hH : Continuous (uncurry H))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      (∀ a, ‖H s r a‖ < 1) ∧ ∀ a a', a.1 = a'.1 → H s r a = H s r a' → a = a')
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, H s (1 / 2) a = a.point ∧
      H s 1 a = (b.perm.onStrands a).point)
    (h0 : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H 0 r a = b.path a r)
    (h1 : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H 1 r a = b'.path a r)
    {f : ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d} :
    IsBraidMap.InTheory A T b f ↔ IsBraidMap.InTheory A T b' f := by
  have hs := Theory.sameBraidValue_of_homotopy (A := A) (T := T) b.isBraidPath
    (hb ▸ b'.isBraidPath) H hH hmem hends h0 h1
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  obtain ⟨E', hE'⟩ := exists_diagram_isBraid T b'
  exact ⟨fun h => ⟨⟨E', hE'⟩, fun D hD d v =>
      (congrFun (congrFun (hs E D hE.isBraidDiagram hD.isBraidDiagram) d) v).symm.trans
        (h.2 E hE d v)⟩,
    fun h => ⟨⟨E, hE⟩, fun D hD d v =>
      (congrFun (congrFun (hs D E' hD.isBraidDiagram hE'.isBraidDiagram) d) v).trans
        (h.2 E' hE' d v)⟩⟩

end Theory

/-! ### The actions of the permutations -/

section Functorial

variable {R : Type} [CommRing R] {N : ℕ} {K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}}
  {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
    ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d}

/-- Every braid acts on the `gl_N` homology of the cable by exactly one automorphism of every
bidegree. -/
theorem existsUnique_isBraidMap (b : CableBraid k) : ∃! f, IsBraidMap K T b f :=
  existsUnique_inTheory K.1 T b

/-- **Braids of equally directed parallels.**  The permutations of equally directed parallels act by
`ρ` exactly when every braid of such parallels acts by the value of `ρ` at its permutation. -/
theorem isParallelAction_iff_isBraidMap : IsParallelAction K T k ρ ↔
    ∀ b : CableBraid k, IsParallelAction.KeepsSides b → IsBraidMap K T b (ρ b.perm) :=
  ⟨fun h b hb => (h b.perm).2 b hb rfl, fun h σ => ⟨exists_keepsSides_perm σ, fun b hb e =>
    e ▸ h b hb⟩⟩

/-- The same for all braids that keep the directions. -/
theorem isStrandAction_iff_isBraidMap : FurtherTheory.IsStrandAction K T k ρ ↔
    ∀ b : CableBraid k, IsBraidMap K T b (ρ b.perm) :=
  ⟨fun h b => ⟨exists_diagram_isBraid T b, h b⟩, fun h b => (h b).2⟩

end Functorial

/-! ### Two theories -/

/-- **Example.**  In the theory of rank one in every bidegree all braids act as the identity. -/
theorem inTheory_shiftedTheory_iff : ∀ (N : ℕ) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k)
    (f : ∀ d : ℤ × ℤ, (ShiftedTheory.shiftedTheory ℚ N).space (cable T k) d ≃ₗ[ℚ]
      (ShiftedTheory.shiftedTheory ℚ N).space (cable T k) d),
    IsBraidMap.InTheory (ShiftedTheory.shiftedTheory ℚ N) T b f ↔ f = 1 := by
  intro N m L T k b f
  have h : IsBraidMap.InTheory (ShiftedTheory.shiftedTheory ℚ N) T b 1 := by
    refine ⟨exists_diagram_isBraid T b, fun E hE d v => ?_⟩
    have hv : (ShiftedTheory.shiftedTheory ℚ N).evaluate E (fun _ => d) (fun _ => v) = v :=
      (ShiftedTheory.oddFreeProduct_apply ℚ (fun _ : Unit => d) fun _ => v).trans
        ((if_pos fun _ _ _ _ => Subsingleton.elim _ _).trans (Fintype.prod_unique fun _ =>
          (show ℚ from v)))
    rw [hv, hE.isBraidDiagram.degree_eq b.isBraidPath]
    rfl
  exact ⟨fun h' => (existsUnique_inTheory _ T b).unique h' h, fun e => e ▸ h⟩

/-- **Example.**  In the theory of colourings of the components of links, the two-dimensional field
theory of a product of copies of `ℚ`, a braid moves the colours by its permutation and does nothing
else. -/
theorem isBraidMap_colouringTheory_iff : ∀ {C : Type} [Finite C] {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k)
    (f : ∀ d : ℤ × ℤ, (colouringTheory C ℚ).space (cable T k) d ≃ₗ[ℚ]
      (colouringTheory C ℚ).space (cable T k) d),
    IsBraidMap.InTheory (colouringTheory C ℚ) T b f ↔ f = permute C ℚ T k b.perm := by
  intro C _ m L T k b f
  have h : IsBraidMap.InTheory (colouringTheory C ℚ) T b (permute C ℚ T k b.perm) :=
    ⟨exists_diagram_isBraid T b, fun _ hE d v =>
      FloerLinks.ColouringTheory.of_evaluate_braid hE d v⟩
  exact ⟨fun h' => (existsUnique_inTheory _ T b).unique h' h, fun e => e ▸ h⟩

/-- **Non-example.**  There the braid that exchanges two equally directed parallels does not act as
the identity. -/
theorem exists_not_inTheory_one :
    ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L),
      ∃ b : CableBraid ((fun _ => 2, 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)),
        ¬ IsBraidMap.InTheory (colouringTheory (Fin 2) ℚ) T b 1 := by
  intro L T
  obtain ⟨b, E, v, hE, hne⟩ := exists_braid_moves_colouringTheory T
  exact ⟨b, fun h => hne (h.2 E hE 0 v)⟩

end FurtherNotions

end
