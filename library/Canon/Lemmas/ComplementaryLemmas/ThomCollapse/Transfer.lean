/-
Transfers from an embedding.
-/
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Existence
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Naturality

/-!
# Transfers from an embedding

An embedding of the fibres of `E/K → E/G` with an embedded tube, for a compact free `G`-space `E`,
gives an embedding for each compact `G`-space over `E`.  So the collapse for `E` is a transfer.

## Main results

* `ComplementaryLemmas.exists_adjointThomTransfer`
-/

universe w v t

open CategoryTheory Unitary
open scoped InnerProductSpace

namespace ComplementaryLemmas

/-- **Existence of transfers.** The collapse that belongs to an embedding of the fibres of the map
`E/K → E/G` is a transfer. -/
theorem exists_adjointThomTransfer {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    {G K : Subgroup (unitary A)} [CompactSpace G] [FiniteDimensional ℝ (lieAlgebra G)] (hK : K ≤ G)
    (isClosed : IsClosed (K : Set (unitary A))) {E : Action TopCat.{t} G} [CompactSpace E.V]
    [T2Space E.V] (hE : Continuous fun q : G × E.V => (E.ρ q.1).hom q.2)
    (free : ∀ (g : G) (x : E.V), (E.ρ g).hom x = x → g = 1)
    {N : ℕ} (emb : C(E.V, EuclideanSpace ℝ (Fin N)))
    (emb_smul : ∀ (k : K) (x : E.V), emb ((E.ρ (Subgroup.inclusion hK k)).hom x) = emb x)
    (deriv : E.V → lieAlgebra G →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (continuous_deriv : Continuous fun q : E.V × lieAlgebra G => deriv q.1 q.2)
    (hasDerivAt : ∀ (x : E.V) (γ : ℝ → G) (X : lieAlgebra G), γ 0 = 1 →
      HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0 →
        HasDerivAt (fun t => emb ((E.ρ (γ t)).hom x)) (deriv x X) 0)
    (mem_of_deriv : ∀ (x : E.V) (X : lieAlgebra G), deriv x X = 0 → (X : A) ∈ lieAlgebra K)
    (retract : lieAlgebra G →ₗ[ℝ] lieAlgebra K)
    (retract_of_mem : ∀ (X : lieAlgebra G) (h : (X : A) ∈ lieAlgebra K), retract X = ⟨X, h⟩)
    (retract_adjointRep : ∀ (k : K) (X : lieAlgebra G),
      retract (adjointRep G (Subgroup.inclusion hK k) X) = adjointRep K k (retract X))
    {r : ℝ} (hr : 0 < r)
    (tube : ∀ (g : G) (x : E.V) (u v : EuclideanSpace ℝ (Fin N)), (∀ Y, ⟪deriv x Y, u⟫_ℝ = 0) →
      (∀ Y, ⟪deriv ((E.ρ g).hom x) Y, v⟫_ℝ = 0) → ‖u‖ ≤ r → ‖v‖ ≤ r →
        emb x + u = emb ((E.ρ g).hom x) + v → (g : unitary A) ∈ K)
    {D : Type w} [Category.{v} D] (Φ : Topology.FormalSuspension.{t} ⥤ D) :
    ∃ (c : AdjointCollapse hK E N) (R : AdjointThomTransfer hK E Φ),
      c.emb = emb ∧ c.radius = r ∧ R.tr = Φ.map (desuspend c.map) := by
  have key {P : Action TopCat.{t} G} (f : P ⟶ E) [CompactSpace P.V] [T2Space P.V]
      (hP : Continuous fun q : G × P.V => (P.ρ q.1).hom q.2) : ∃ c : AdjointCollapse hK P N,
        c.emb = emb.comp f.hom.hom ∧ c.deriv = deriv ∘ f.hom.hom ∧ c.retract = retract ∧
          c.radius = r := by
    have hf (g : G) (x : P.V) : f.hom.hom ((P.ρ g).hom x) = (E.ρ g).hom (f.hom.hom x) :=
      ConcreteCategory.congr_hom (f.comm g) x
    refine exists_adjointCollapse hK hP (emb.comp f.hom.hom) (fun k x => ?_) (deriv ∘ f.hom.hom)
      (continuous_deriv.comp (f.hom.hom.continuous.prodMap continuous_id)) (fun x γ X h0 hγ => ?_)
      (fun x => mem_of_deriv (f.hom.hom x)) retract retract_of_mem retract_adjointRep hr
      fun g x u v hu hv hu' hv' h => ?_
    · exact (congrArg emb (hf _ x)).trans (emb_smul k _)
    · exact (hasDerivAt (f.hom.hom x) γ X h0 hγ).congr_of_eventuallyEq
        (.of_forall fun t => congrArg emb (hf _ x))
    · refine tube g (f.hom.hom x) u v hu (fun Y => ?_) hu' hv' (h.trans ?_)
      · rw [← hf]
        exact hv Y
      · exact congrArg (· + v) (congrArg emb (hf g x))
  obtain ⟨c, h1, h2, h3, h4⟩ := key (𝟙 E) hE
  refine ⟨c, ⟨inferInstance, isClosed, hE, free, Φ.map (desuspend c.map), fun P f _ _ hP => ?_⟩,
    h1, h4, rfl⟩
  obtain ⟨c', h1', h2', h3', h4'⟩ := key f hP
  refine ⟨N, c', (Φ.map_comp _ _).symm.trans (congrArg Φ.map ?_)⟩
  exact AdjointCollapse.natural_desuspend f c c' (fun x => by rw [h1, h1']; rfl)
    (fun x => by rw [h2, h2']; rfl) (h4'.trans h4.symm) (h3'.trans h3.symm)

end ComplementaryLemmas
