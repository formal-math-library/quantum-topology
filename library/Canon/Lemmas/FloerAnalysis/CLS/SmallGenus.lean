/-
Closed surfaces of genus at most one have commutative fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# The fundamental group of the sphere and of the torus

For a diagram with one curve in each family the symmetric product is the surface itself, of
genus at most one.  Its loops commute: the sphere is simply connected and the torus is a product
of two circles.

## Main results

* `FloerAnalysis.SmallGenus.trans_homotopic_comm`: two loops at one point of a closed surface of
  genus at most one commute up to homotopy.
* `FloerAnalysis.SmallGenus.mul_comm_fundamentalGroup`: the same in the fundamental group.
-/

noncomputable section

open Set Metric

namespace FloerAnalysis

namespace SmallGenus

/-- A closed surface is homeomorphic to the standard one of its genus. -/
theorem nonempty_homeomorph_standard {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.IsOfType S g 0 0) : Nonempty (S ≃ₜ Surface.standard g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hset : ((⋃ j : Fin 0, D j '' ball 0 1) ∪
      ((∅ : Finset (Surface.standard g)) : Set (Surface.standard g)))ᶜ = univ := by
    simp
  exact ⟨e.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ _))⟩

/-- Commuting of loops is carried over by homeomorphisms. -/
theorem trans_homotopic_comm_of_homeomorph {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) (hT : ∀ (x : T) (γ δ : Path x x), (γ.trans δ).Homotopic (δ.trans γ))
    (x : S) (γ δ : Path x x) : (γ.trans δ).Homotopic (δ.trans γ) := by
  have h := (hT (e x) (γ.map e.continuous) (δ.map e.continuous)).map
    (⟨e.symm, e.symm.continuous⟩ : C(T, S))
  rw [← Path.map_trans, ← Path.map_trans] at h
  obtain ⟨H⟩ := h
  have hcast : ∀ α : Path x x,
      ((α.map e.continuous).map e.symm.continuous).cast (e.symm_apply_apply x).symm
        (e.symm_apply_apply x).symm = α := fun α => by
    ext t
    simp
  rw [← hcast (γ.trans δ), ← hcast (δ.trans γ)]
  exact ⟨Path.Homotopy.cast H rfl rfl⟩

/-- In a space with commutative fundamental groups two loops at one point commute. -/
theorem trans_homotopic_comm_of_mul_comm {T : Type*} [TopologicalSpace T]
    (h : ∀ (x : T) (p q : FundamentalGroup T x), p * q = q * p) (x : T) (γ δ : Path x x) :
    (γ.trans δ).Homotopic (δ.trans γ) := by
  have h' := h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

/-- **Two loops at one point of a closed surface of genus at most one commute up to
homotopy.** -/
theorem trans_homotopic_comm {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : g ≤ 1) (x : S) (γ δ : Path x x) :
    (γ.trans δ).Homotopic (δ.trans γ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_standard hS
  interval_cases g
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    exact trans_homotopic_comm_of_homeomorph
      (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere))
      (fun y α β => SimplyConnectedSpace.paths_homotopic _ _) x γ δ
  · refine trans_homotopic_comm_of_homeomorph (e.trans Surface.torusHomeomorphStandard.symm)
      (trans_homotopic_comm_of_mul_comm fun y p q => ?_) x γ δ
    apply (FundamentalGroup.prodMulEquiv y.1 y.2).injective
    rw [map_mul, map_mul]
    refine Prod.ext ((Circle.fundamentalGroupEquiv y.1).injective ?_)
      ((Circle.fundamentalGroupEquiv y.2).injective ?_) <;>
    · simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      exact mul_comm _ _

/-- **A closed surface of genus at most one has commutative fundamental groups.** -/
theorem mul_comm_fundamentalGroup {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : g ≤ 1) (x : S) (p q : FundamentalGroup S x) :
    p * q = q * p := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q)
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  change (FundamentalGroup.toPath q).trans (FundamentalGroup.toPath p) =
    (FundamentalGroup.toPath p).trans (FundamentalGroup.toPath q)
  rw [← hγ, ← hδ]
  exact Path.Homotopic.Quotient.eq.2 (trans_homotopic_comm hS hg x δ γ)

end SmallGenus

end FloerAnalysis
