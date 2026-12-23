/-
Reduced multicurves are a basis of the algebra of curves.
-/
import Canon.Skein.RogerYang.Injectivity.Proofs

/-!
# The basis of reduced multicurves

Moon and Wong call a multicurve without crossings reduced when no component is a trivial loop or a
puncture loop.  Their first proposition on these multicurves says that the isotopy classes of them
are a basis of the curve algebra over the Laurent polynomials in the punctures.  It holds for the
multicurves of `Skein.RogerYang.IsEssentialParam`, so no class is missing and none is superfluous.

## Main results

* `Checks.RogerYang.exists_basis_reducedClass`: the basis.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang

noncomputable section

universe u

namespace Checks.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The isotopy classes of reduced multicurves. -/
def ReducedClass (V : Set Sbar) : Type _ :=
  {κ : LinkClass V // ∃ (L : Link V) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsEssentialParam L c a ∧ LinkClass.mk L = κ}

/-- The class of a reduced multicurve. -/
def ReducedClass.mk {V : Set Sbar} {L : Link V} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsEssentialParam L c a) : ReducedClass V :=
  ⟨LinkClass.mk L, L, n, m, c, a, h, rfl⟩

/-- A reduced multicurve has at most one end at each puncture. -/
theorem hasSimpleEnds {V : Set Sbar} {L : Link V} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsEssentialParam L c a) : Span.HasSimpleEnds a := by
  have hr : ∀ e : Bool, Straighten.endFlip e (0, 0) ∈ bandRect := fun e => by
    cases e <;> simp [Straighten.endFlip, bandRect]
  have hcore : ∀ (j : Fin m) (e : Bool), a j (Straighten.endFlip e (0, 0)) ∈
      (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := fun j e =>
    .inr (mem_iUnion.2 ⟨j, (Straighten.endFlip e (0, 0)).1, (hr e).1, by
      cases e <;> simp [Straighten.endFlip]⟩)
  rintro ⟨j, e⟩ ⟨j', e'⟩ hjj
  obtain ⟨rfl, he⟩ := h.1.1.2.2.2.2.1 j j' _ (hr e) _ (hr e') (h.2.1 (hcore j e) (hcore j' e') hjj)
  cases e <;> cases e' <;> simp [Straighten.endFlip] at he ⊢

/-- **The basis of reduced multicurves.**  On a punctured surface of negative Euler characteristic
the isotopy classes of reduced multicurves are a basis of the algebra of curves over the Laurent
polynomials in the punctures. -/
theorem exists_basis_reducedClass (o : Manifold.Orientation (𝓡 2) Sbar)
    (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let V : Set Sbar := (range (Subtype.val : U → Sbar))ᶜ
    ∀ (u : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra ℂ (V →₀ ℤ)
    ∃ b : Module.Basis (ReducedClass V) R (ClassicalLimit o R u),
      ∀ (L : Link V) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ)
        (h : IsEssentialParam L c a), b (ReducedClass.mk h) = ClassicalLimit.mk o R u L := by
  intro V u hu R
  have hspan := Span.span_reduced_of_isPuncturedSurface o R 1 u hU
  obtain ⟨Φ, hz, hv, -, -, -, hval, -⟩ := exists_classicalMap (o := o) hU (RingHom.id ℂ)
    (c₀ := 1) (s := 1) (by simp [AddMonoidAlgebra.one_def]) (by simp) hu
    (linkValues_of_isPuncturedSurface o hU hn) (Quantum.span_essential_of_span_reduced hspan)
  choose L p q c a hL hκ using fun κ : ReducedClass V => κ.2
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have hmk : ∀ {L L' : Link V}, LinkClass.mk L = LinkClass.mk L' →
      SkeinModule.mk o R 1 u L = SkeinModule.mk o R 1 u L' := fun h =>
    congrArg (fun l => Submodule.Quotient.mk (Finsupp.single l 1)) h
  have hli : LinearIndependent R fun κ => SkeinModule.mk o R 1 u (L κ) := by
    refine linearIndependent_iff.2 fun d hd => Finsupp.ext fun κ => ?_
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    exact Quantum.char_coeff_eq_zero_of_map_eq_zero (RingHom.id ℂ) Φ hu hz hv L
      (fun κ κ' h => Subtype.ext (by rw [← hκ, ← hκ]; exact h))
      (fun κ => ⟨_, _, _, _, (hL κ).1, hL κ, hasSimpleEnds (hL κ), hval _ _ _ _ _ (hL κ).1⟩)
      (independent_values_of_isPuncturedSurface o hU hn hgn) d (by rw [hd, map_zero]) κ m
  have hsp : ⊤ ≤ Submodule.span R (range fun κ => SkeinModule.mk o R 1 u (L κ)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨L', n', m', c', a', -, h, -, rfl⟩
    exact Submodule.subset_span ⟨ReducedClass.mk h, hmk (hκ (ReducedClass.mk h))⟩
  refine ⟨(Module.Basis.mk hli hsp).map e.symm, fun L' p' q' c' a' h => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.mk_apply, LinearEquiv.symm_apply_eq, he]
  exact hmk (hκ (ReducedClass.mk h))

end Checks.RogerYang
