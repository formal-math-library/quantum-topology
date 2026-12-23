/-
Along a deformation the minus complexes of nearby parameters are equivalent up to shifts.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Pushforward

/-!
# The minus complex at nearby parameters

Along a deformation of the complex structure a doubly pointed diagram gives one at every
parameter.  If the pulled back paths close to a path at one parameter have its minus differential,
then at nearby parameters some generic path has a minus complex equivalent to that one up to
shifts: the deformed path is moved to a generic one and the identity of the surface matches the
discs, indices and multiplicities.

## Main definitions

* `FloerAnalysis.Beltrami.Deformation.doublyPointedAt`: the diagram at a parameter.

## Main results

* `FloerAnalysis.Beltrami.Deformation.eventually_exists_areRelativelyEquivalent`: the equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerAnalysis.Beltrami.Deformation

variable {P : DoublyPointed} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation P.D.Surface S')

/-- The doubly pointed diagram at a parameter. -/
abbrev doublyPointedAt (t : ℝ) : DoublyPointed :=
  P.pushforward (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t)

variable (A₀ : AnalyticData P.D) {t₀ : ℝ} {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) P.D.d ≃ₘ^∞⟮𝓘(ℝ, Fin P.D.d → ℂ),
    𝓘(ℝ, Fin P.D.d → ℂ)⟯ SymmetricProductSpace (F.At (τ a)) P.D.d}
  {W : Set (SymmetricProductSpace (F.At t₀) P.D.d)}

/-- **Equivalence at nearby parameters.**  Let `Φ a` be the diffeomorphisms of the symmetric
products near `t₀`, entrywise the identity off `W`, and suppose that the paths close to a path
`J₀` of the data at `t₀` that are pullbacks of paths of the data at nearby parameters have the
minus differential of `J₀`.  Then at every parameter `τ a`, `a` near `t₀`, a path with the generic
property has a minus complex equivalent to that of `J₀` up to shifts. -/
theorem eventually_exists_areRelativelyEquivalent (hW : IsClosed W)
    (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
    (hid : ∀ a, ∀ p : Fin P.D.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hcont : Continuous fun q : ℝ × SymmetricProductSpace (F.At t₀) P.D.d =>
      SymmetricProductSpace.map (F.toBase (τ q.1)) (Φ q.1 q.2))
    (hbase : ∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (F.toBase (τ a)) (Φ a x) =
      SymmetricProductSpace.map (F.toBase t₀) x)
    (h₀ : pullbackPath (Φ t₀) (complexStructurePath (SymmetricProductSpace (F.At (τ t₀)) P.D.d)) =
      complexStructurePath (SymmetricProductSpace (F.At t₀) P.D.d))
    (hsmooth : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin P.D.d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (F.At (τ b.1)) P.D.d)))
        x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin P.D.d → ℂ) x₀).target)))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace (F.At t₀) P.D.d)}
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀)
    (Reg : ∀ t, EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace (F.At t) P.D.d) → Prop)
    (hgen : ∀ t, (F.dataAt A₀ t).HoldsForGenericPath (Reg t))
    (hrefl : (F.doublyPointedAt t₀).AreRelativelyEquivalent J₀ (F.doublyPointedAt t₀) J₀)
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ)
          (SymmetricProductSpace (F.At t₀) P.D.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin P.D.d → ℂ) A}] J₀,
      ∀ J, (F.dataAt A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 →
        (F.doublyPointedAt t₀).differential q.2 = (F.doublyPointedAt t₀).differential J₀) :
    ∀ᶠ a in 𝓝 t₀, ∃ J, (F.dataAt A₀ (τ a)).IsPath J ∧ Reg (τ a) J ∧
      (F.doublyPointedAt t₀).AreRelativelyEquivalent J₀ (F.doublyPointedAt (τ a)) J := by
  filter_upwards [F.eventually_exists_generic_pullback A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth
    hJ₀ Reg hgen (Q := fun q => (F.doublyPointedAt t₀).differential q =
      (F.doublyPointedAt t₀).differential J₀) hcount] with a ⟨K, hK, hKreg, hdiff, htori, hhom⟩
  refine ⟨K, hK, hKreg, (F.doublyPointedAt t₀).areRelativelyEquivalent_pushforward
    (F.identify t₀ (τ a)) (F.isOrientationPreservingOn_identify t₀ (τ a)) (fun v => ?_) hrefl⟩
  rw [← hdiff]
  exact (F.doublyPointedAt t₀).differential_pushforward_of_intertwines _ _
    (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
    (intertwines_pullbackPath (Φ a) K) v

end FloerAnalysis.Beltrami.Deformation

end
