/-
Harish-Chandra pairs whose open quotients are algebraic, and vectors with an expansion.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Quotients of the Lie algebra of a Harish-Chandra pair

Let `(𝔩, P)` be a Harish-Chandra pair and `𝔭 ≤ 𝔩` the Lie algebra of `P`.  A subspace of `𝔭` is open
when it contains every tangent vector of `P` at the unit that kills some finite set of regular
functions.  Beilinson and Drinfeld ask that `P` acts algebraically on the quotient of `𝔩` by any
`P`-stable open subspace of `𝔭`; this holds when `𝔩` has finite dimension.

Let `𝔩` and `P` act on a vector space, compatibly.  For such a pair `𝔩` keeps the subspace on which
the action of `P` is algebraic with the action of `𝔭` as derivative.

## Main definitions and results

All names are in `ComplementaryLemmas.HarishChandraAlgebra`.

* `IsOpenSubspace`: the open subspaces of `𝔭`.
* `HasAlgebraicQuotients`: the condition on the pair.
* `hasAlgebraicQuotients_of_finiteDimensional`: it holds when `𝔩` has finite dimension.
* `algebraicPart`: the vectors whose translates by `P` have an expansion.
* `algebraicPart_le_comap`: the action of `𝔩` keeps this subspace.
-/

noncomputable section

open HopfAlgebra TensorProduct

namespace ComplementaryLemmas.HarishChandraAlgebra

variable {k l P : Type*} [Field k] [LieRing l] [LieAlgebra k l] [Group P]
  (Q : LieAlgebra.HarishChandraPair k l P)

/-- The subspace `𝔞` of `𝔩` is open in the Lie algebra `𝔭` of `P`: it lies in `𝔭` and contains the
tangent vectors of `P` at the unit that kill some finite set of regular functions. -/
def IsOpenSubspace (𝔞 : Submodule k l) : Prop :=
  𝔞 ≤ Q.lieAlgebra.toSubmodule ∧ ∃ F : Set Q.regular.Ring, F.Finite ∧
    ∀ ξ, (∀ f ∈ F, PointDerivation.toForm k Q.regular.Ring ξ f = 0) → (Q.lieEquiv ξ : l) ∈ 𝔞

/-- The action of `P` on `𝔩`, as a representation. -/
def adjoint : Representation k P l := (Units.coeHom _).comp Q.Ad

/-- The condition of Beilinson and Drinfeld on a pair `(𝔩, P)`: for every `P`-stable open subspace
`𝔞` of the Lie algebra of `P`, the action of `P` on `𝔩/𝔞` is algebraic, and its derivative is the
bracket. -/
def HasAlgebraicQuotients : Prop :=
  ∀ (𝔞 : Submodule k l) (h𝔞 : ∀ g, 𝔞 ≤ 𝔞.comap (adjoint Q g)), IsOpenSubspace Q 𝔞 →
    ∃ a, Q.regular.IsAlgebraic ((adjoint Q).quotient 𝔞 h𝔞) a ∧
      ∀ ξ x, a ξ (𝔞.mkQ x) = 𝔞.mkQ ⁅(Q.lieEquiv ξ : l), x⁆

/-- When `𝔩` has finite dimension, its quotients are algebraic. -/
theorem hasAlgebraicQuotients_of_finiteDimensional [FiniteDimensional k l] :
    HasAlgebraicQuotients Q := fun 𝔞 h𝔞 _ ↦
  have h : ∀ ξ, 𝔞 ≤ 𝔞.comap (LieAlgebra.ad k l (Q.lieEquiv ξ)) :=
    fun ξ ↦ Q.isAlgebraic_Ad.derivative_mem h𝔞 ξ
  ⟨fun ξ ↦ 𝔞.mapQ 𝔞 _ (h ξ), Q.isAlgebraic_Ad.of_surjective 𝔞.mkQ 𝔞.mkQ_surjective
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

section AlgebraicPart

open RegularFunctions

variable {Q} {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k P V}
  {D : l →ₗ[k] Module.End k V}

/-- A subspace that `P` keeps is an algebraic representation when its vectors have an expansion, and
the derivative is the given one. -/
theorem exists_isAlgebraic_subrepresentation {S : RegularFunctions k P}
    {a : PointDerivation k S.Ring → Module.End k V} {W : Submodule k V}
    (hW : ∀ g, W ≤ W.comap (ρ g)) (hE : W ≤ expandable (S := S) ρ a) :
    ∃ b, S.IsAlgebraic (ρ.subrepresentation W hW) b ∧ ∀ ξ (w : W), (b ξ w : V) = a ξ w := by
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨fun ξ ↦ p ∘ₗ a ξ ∘ₗ W.subtype, isAlgebraic_of_forall_exists fun w ↦ ?_, fun ξ w ↦ ?_⟩
  · obtain ⟨t, ht, ht'⟩ := hE w.2
    refine ⟨p.rTensor S.Ring t, fun x ↦ ?_, fun ξ ↦ ?_⟩
    · rw [apply_rid_lTensor, ht]
      exact LinearMap.congr_fun hp ⟨ρ x w, hW x w.2⟩
    · rw [apply_rid_lTensor, ht']
      rfl
  · obtain ⟨t, ht⟩ := hE w.2
    have hu : S.IsExpansion ρ (fun ξ ↦ (W.subtype ∘ₗ p) ∘ₗ a ξ) w
        ((W.subtype ∘ₗ p).rTensor S.Ring t) :=
      ⟨fun x ↦ by
        rw [apply_rid_lTensor, ht.1]
        exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨ρ x w, hW x w.2⟩),
      fun ξ ↦ by rw [apply_rid_lTensor, ht.2]; rfl⟩
    have e := hu.2 ξ
    rw [← ht.unique hu, ht.2] at e
    exact e.symm

variable (Q ρ D) in
/-- The vectors all of whose translates by `P` have an expansion, with derivative given by the
action `D` of `𝔭 ≤ 𝔩`. -/
def algebraicPart : Submodule k V :=
  ⨅ g, (expandable (S := Q.regular) ρ fun ξ ↦ D (Q.lieEquiv ξ)).comap (ρ g)

/-- The membership in the algebraic part. -/
theorem mem_algebraicPart {v : V} : v ∈ algebraicPart Q ρ D ↔
    ∀ g, ∃ t, Q.regular.IsExpansion ρ (fun ξ ↦ D (Q.lieEquiv ξ)) (ρ g v) t :=
  Submodule.mem_iInf _

/-- Let `𝔩` and `P` act on `V` compatibly.  If `P` acts algebraically on the open quotients of `𝔩`,
the action of `𝔩` keeps the vectors whose translates by `P` have an expansion. -/
theorem algebraicPart_le_comap (hQ : HasAlgebraicQuotients Q)
    (hρ : ∀ g x v, ρ g (D x v) = D (adjoint Q g x) (ρ g v))
    (hD : ∀ x y v, D ⁅x, y⁆ v = D x (D y v) - D y (D x v)) (x : l) :
    algebraicPart Q ρ D ≤ (algebraicPart Q ρ D).comap (D x) := fun v hv ↦ by
  have hE : algebraicPart Q ρ D ≤ expandable (S := Q.regular) ρ fun ξ ↦ D (Q.lieEquiv ξ) :=
    fun w hw ↦ by
      have h := mem_algebraicPart.1 hw 1
      rwa [map_one] at h
  have hN : ∀ g, algebraicPart Q ρ D ≤ (algebraicPart Q ρ D).comap (ρ g) := fun g w hw ↦
    mem_algebraicPart.2 fun h ↦ by simpa using mem_algebraicPart.1 hw (h * g)
  obtain ⟨b, hb, -⟩ := exists_isAlgebraic_subrepresentation hN hE
  obtain ⟨U, hvU, hfin, hU⟩ := hb.locallyFinite ⟨v, hv⟩
  let W := U.map (algebraicPart Q ρ D).subtype
  have hW : ∀ g, W ≤ W.comap (ρ g) := by
    rintro g _ ⟨u, hu, rfl⟩
    exact ⟨_, hU g hu, rfl⟩
  obtain ⟨c, hc, hc'⟩ :=
    exists_isAlgebraic_subrepresentation hW ((Submodule.map_subtype_le _ _).trans hE)
  let B : l →ₗ[k] W →ₗ[k] V := LinearMap.lcomp k V W.subtype ∘ₗ D
  let 𝔞 : Submodule k l := Q.lieAlgebra.toSubmodule ⊓ LinearMap.ker B
  have h𝔞 : ∀ g, 𝔞 ≤ 𝔞.comap (adjoint Q g) := fun g y hy ↦
    ⟨Q.Ad_mem g y hy.1, LinearMap.ext fun w ↦ by
      have e := hρ g y (ρ g⁻¹ w)
      have e₀ : D y (ρ g⁻¹ w) = 0 := LinearMap.congr_fun hy.2 ⟨_, hW g⁻¹ w.2⟩
      rw [e₀, map_zero, ρ.self_inv_apply] at e
      exact e.symm⟩
  have hopen : IsOpenSubspace Q 𝔞 := by
    let β := Module.finBasis k W
    choose f hf hf' using fun i j ↦ hc.hasDerivative (β.coord i) (β j)
    refine ⟨inf_le_left, _, Set.finite_range fun p : _ × _ ↦ f p.1 p.2, fun ξ hξ ↦
      ⟨(Q.lieEquiv ξ).2, β.ext fun j ↦ ?_⟩⟩
    have e : c ξ (β j) = 0 := β.ext_elem fun i ↦ by
      rw [map_zero, Finsupp.zero_apply]
      exact (hf' i j ξ).symm.trans (hξ _ ⟨(i, j), rfl⟩)
    exact (hc' ξ (β j)).symm.trans (congrArg Subtype.val e)
  obtain ⟨a, ha, ha'⟩ := hQ 𝔞 h𝔞 hopen
  have key : ∀ y (w : W), ∃ t, Q.regular.IsExpansion ρ (fun ξ ↦ D (Q.lieEquiv ξ)) (D y w) t := by
    intro y w
    obtain ⟨t, ht⟩ := ha.exists_isExpansion (𝔞.mkQ y)
    obtain ⟨u, hu⟩ := hc.exists_isExpansion w
    refine ht.bilinear (𝔞.liftQ B inf_le_right) hu (fun g ↦ (hρ g y w).symm) fun ξ ↦ ?_
    rw [ha']
    change D ⁅(Q.lieEquiv ξ : l), y⁆ w + D y (c ξ w) = D (Q.lieEquiv ξ) (D y w)
    rw [hD, hc', sub_add_cancel]
  exact mem_algebraicPart.2 fun g ↦ by
    rw [hρ]
    exact key _ ⟨ρ g v, hW g ⟨_, hvU, rfl⟩⟩

end AlgebraicPart

end ComplementaryLemmas.HarishChandraAlgebra
