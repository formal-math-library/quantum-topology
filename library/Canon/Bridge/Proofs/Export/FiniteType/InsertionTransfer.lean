import Canon.Bridge.Proofs.Export.FiniteType.FramedClosureClass
import Canon.Bridge.Proofs.Export.FiniteType.InsertionFiltration

/-!
# Insertion sums over surgeries on framed braid closures

Alternating sums of homology spheres obtained by surgery on the framed closures of a braid with
sets of factors kept are, in the older part of the library, the presented sums; with conjugates of the
Borromean braid these span the filtration by Y-graphs.

## Main results

* `Export.lmapDomain_surgerySum`: the sums correspond.
* `Export.exists_surgeryFamily`: presented classes are realised.
-/

noncomputable section

open scoped Manifold commutatorElement

namespace Export

variable {n d : ℕ}

/-- The isomorphism of the braid groups carries a kept product to the kept product. -/
theorem groupEquiv_keptProd (b : Fin d → Braid.BraidGroup n) (S : Finset (Fin d)) :
    Bridge.Braid.groupEquiv n (keptProd b S) =
      keptProd (fun i => Bridge.Braid.groupEquiv n (b i)) S := by
  rw [keptProd, keptProd, map_list_prod, List.map_ofFn]
  exact congrArg _ (congrArg _ (funext fun i => by
    show Bridge.Braid.groupEquiv n (if i ∈ S then b i else 1) = _
    split_ifs <;> simp))

/-- The alternating sum of a family of homology spheres presented by a family of framed braids
goes to the older alternating sum of their classes, each a class of its braid. -/
theorem lmapDomain_surgerySum {φ : Fin n → ℤ} (γ : Finset (Fin d) → Braid.BraidGroup n)
    (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier)
    (h : ∀ S, ∃ (m : ℕ) (g : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough (γ S) g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L (W S).carrier (W S).orientation) :
    ∃ c : Finset (Fin d) → Canon.HomologySphereClass,
      (∀ S, Canon.BraidGroup.IsClosureClass (Bridge.Braid.groupEquiv n (γ S)) φ (c S)) ∧
        Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv (∑ S : Finset (Fin d),
            (-1 : ℚ) ^ S.card • Finsupp.single
              (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1) =
          ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • Finsupp.single (c S) 1 :=
  ⟨fun S => Manifold3.HomologySphereClass.otherEquiv
      (Manifold3.HomologySphereClass.mk (W S) (hW S)),
    fun S => isClosureClass_otherEquiv_mk (hW S) (h S), by simp [map_sum]⟩

/-- Presented classes are those of homology spheres obtained by surgery on framed closures, with
the sums corresponding. -/
theorem exists_surgeryFamily {φ : Fin n → ℤ} {γ : Finset (Fin d) → Braid.BraidGroup n}
    {c : Finset (Fin d) → Canon.HomologySphereClass}
    (hc : ∀ S, Canon.BraidGroup.IsClosureClass (Bridge.Braid.groupEquiv n (γ S)) φ (c S)) :
    ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier),
      (∀ S, ∃ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough (γ S) g L.toLink ∧
           ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L (W S).carrier (W S).orientation) ∧
        Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv (∑ S : Finset (Fin d),
            (-1 : ℚ) ^ S.card • Finsupp.single
              (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1) =
          ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • Finsupp.single (c S) 1 := by
  choose W hW hS he using fun S => exists_of_isClosureClass (hc S)
  exact ⟨W, hW, hS, by simp [map_sum, he]⟩

/-- The commutator of the squares of the first two generators is the Borromean braid. -/
theorem groupEquiv_borromean (h₀ : 0 < n - 1) (h₁ : 1 < n - 1) :
    Bridge.Braid.groupEquiv n
        ⁅Braid.BraidGroup.σ (⟨0, h₀⟩ : Fin (n - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁⟩ ^ 2⁆ =
      Canon.BraidGroup.borromeanBraid n := by
  simp [Canon.BraidGroup.borromeanBraid, map_commutatorElement,
    Canon.BraidGroup.natGen_of_lt h₀, Canon.BraidGroup.natGen_of_lt h₁]

end Export
