import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentInversion
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Gluing
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ReducedComposite
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoSlice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Exists
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Pants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsCapGluing
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsSwap
import Canon.Lemmas.Hamiltonian.PlanePair
import Canon.Lemmas.Hamiltonian.PowerGluing
import Canon.Lemmas.Hamiltonian.Powers
import Canon.Lemmas.Hamiltonian.SemisimpleMoment
import Canon.Lemmas.Supplements.Hamiltonian.ClosedVariety
import Canon.Lemmas.Supplements.Hamiltonian.Exchange
import Canon.Lemmas.Supplements.Hamiltonian.Relabel
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.Supplements.Hamiltonian.TwoPlanes
import Canon.Lemmas.Supplements.Hamiltonian.UnitScaling
import Canon.Lemmas.Supplements.MooreTachikawa.SymplecticGluing
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Composition
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReducedComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Capping

/-!
# Tests for Hamiltonian algebras of powers of a group

Points with levels tell the factors apart and glue to the point of the remaining levels when the
glued ones cancel.  Gluing is commutative, associative, unique up to isomorphism, keeps the
nilpotent functions of a singular zero fibre and has `T*G` as a unit at every factor.  The trinion
`ℂ² ⊗ ℂ² ⊗ ℂ²` of `SL₂`, two of them glued and `T*G` are symmetric, with permutations composed
covariantly.  Composites of symplectic varieties are unique with the scaling that comes from both
factors; along reductive groups they exist for correspondences, are associative and have the
cotangent bundles as identities.
-/

noncomputable section

namespace Supplements.HamiltonianPowerSanity

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra HamiltonianAction
open FurtherTheorems.MooreTachikawa (Scaling)

variable {α β : Type} {symplectic : Prop} {H : α → ComplexAlgebraicGroup}
  {K : β → ComplexAlgebraicGroup}

/-- The isomorphism respects the brackets, the actions and the moment maps of corresponding groups,
and the scalings. -/
theorem isIsomorphicAlong_iff {X : HamiltonianAlgebra H symplectic}
    {Y : HamiltonianAlgebra K symplectic} {e : α ≃ β} {h : H = fun a ↦ K (e a)} :
    X.IsIsomorphicAlong Y e h ↔ ∃ f : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, f (X.poisson.bracket a b) = Y.poisson.bracket (f a) (f b)) ∧
      (∀ a g g', HEq g g' → ∀ x, f ((X.action a).act g x) = (Y.action (e a)).act g' (f x)) ∧
      (∀ a ξ ξ', HEq ξ ξ' → f ((X.action a).comoment ξ) = (Y.action (e a)).comoment ξ') ∧
      ∀ h t x, f ((X.scaling h).act t x) = (Y.scaling h).act t (f x) := by
  subst h
  refine exists_congr fun f ↦ and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl))
  · exact ⟨fun h a g g' hg x ↦ by obtain rfl := eq_of_heq hg; exact h a g x,
      fun h a g x ↦ h a g g HEq.rfl x⟩
  · exact ⟨fun h a g g' hg ↦ by obtain rfl := eq_of_heq hg; exact h a g,
      fun h a g ↦ h a g g HEq.rfl⟩

/-- The products of two varieties in the two orders are isomorphic along the exchange of their
groups, which may differ. -/
theorem isIsomorphicAlong_prod_comm (X : HamiltonianAlgebra H symplectic)
    (Y : HamiltonianAlgebra K symplectic) :
    (X.prod Y).IsIsomorphicAlong (Y.prod X) (Equiv.sumComm α β)
      (funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)) := by
  let f : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Y.carrier ⊗[ℂ] X.carrier :=
    Algebra.TensorProduct.comm ℂ X.carrier Y.carrier
  have hf : ∀ x y, f (x ⊗ₜ y) = y ⊗ₜ x := Algebra.TensorProduct.comm_tmul ℂ
  have hb : ∀ u v, f ((X.poisson.tensorProduct Y.poisson).bracket u v) =
      (Y.poisson.tensorProduct X.poisson).bracket (f u) (f v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul a' b' =>
        simp [hf, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, add_comm]
  have hl : ∀ i (g : (H i).Point) u, f (((X.action i).extendLeft Y.poisson).act g u) =
      (extendRight Y.poisson (X.action i)).act g (f u) := fun i g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul a b => rw [act_extendLeft, hf, hf, act_extendRight]
  have hr : ∀ j (g : (K j).Point) u, f ((extendRight X.poisson (Y.action j)).act g u) =
      ((Y.action j).extendLeft X.poisson).act g (f u) := fun j g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul a b => rw [act_extendRight, hf, hf, act_extendLeft]
  have hs : ∀ h t u, f (((X.scaling h).prod (Y.scaling h)).act t u) =
      ((Y.scaling h).prod (X.scaling h)).act t (f u) := fun h t u ↦ by
    rw [Scaling.prod_act, Scaling.prod_act]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul a b => simp [hf]
  refine isIsomorphicAlong_iff.2 ⟨f, hb, ?_, ?_, hs⟩
  · rintro (i | j) g g' hg u
    · obtain rfl : g = g' := eq_of_heq hg
      exact hl i g u
    · obtain rfl : g = g' := eq_of_heq hg
      exact hr j g u
  · rintro (i | j) ξ ξ' hξ
    · obtain rfl : ξ = ξ' := eq_of_heq hξ
      exact hf _ _
    · obtain rfl : ξ = ξ' := eq_of_heq hξ
      exact hf _ _

end Supplements.HamiltonianPowerSanity

namespace HamiltonianPowerSanity

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness HamiltonianAlgebra
  HamiltonianAction
open Supplements (isGluingAlong_iff)
open Supplements.HamiltonianPowerSanity (isIsomorphicAlong_iff)

variable {α β : Type}

section Isomorphic

variable {γ : Type} {symplectic : Prop} {H : α → ComplexAlgebraicGroup}
  {K : β → ComplexAlgebraicGroup} {L : γ → ComplexAlgebraicGroup}

/-- Every algebra is isomorphic to itself along the identity. -/
theorem isIsomorphicAlong_refl (X : HamiltonianAlgebra H symplectic) :
    X.IsIsomorphicAlong X (Equiv.refl α) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Along the identity it is the identification of p.5. -/
theorem isIsomorphicAlong_refl_iff (X Y : HamiltonianAlgebra H symplectic) :
    X.IsIsomorphicAlong Y (Equiv.refl α) ↔ X.Isomorphic Y :=
  Iff.rfl

/-- Isomorphism along a bijection is symmetric along the inverse bijection. -/
theorem isIsomorphicAlong_symm {X : HamiltonianAlgebra H symplectic}
    {Y : HamiltonianAlgebra K symplectic} {e : α ≃ β} {h : H = fun a ↦ K (e a)}
    (hX : X.IsIsomorphicAlong Y e h) :
    Y.IsIsomorphicAlong X e.symm (funext fun b ↦ by simp [h]) := by
  obtain ⟨f, hb, ha, hc, hs⟩ := isIsomorphicAlong_iff.1 hX
  refine isIsomorphicAlong_iff.2 ⟨f.symm, fun a b ↦ ?_, fun b g g' hg y ↦ ?_, fun b ξ ξ' hξ ↦ ?_,
    fun h t y ↦ ?_⟩
  · rw [f.symm_apply_eq, hb, f.apply_symm_apply, f.apply_symm_apply]
  · have key : ∀ b' (_ : b' = b) (k : (K b').Point), HEq g k →
        (Y.action b').act k y = (Y.action b).act g y := by
      rintro _ rfl k hk
      rw [eq_of_heq hk]
    have hk := congrArg (fun b ↦ (K b).Point) (e.apply_symm_apply b).symm
    rw [f.symm_apply_eq, ha _ g' (cast hk g) (hg.symm.trans (cast_heq hk g).symm),
      f.apply_symm_apply, key _ (e.apply_symm_apply b) _ (cast_heq hk g).symm]
  · have key : ∀ b' (_ : b' = b) (ζ : (K b').LieAlg), HEq ξ ζ →
        (Y.action b').comoment ζ = (Y.action b).comoment ξ := by
      rintro _ rfl ζ hζ
      rw [eq_of_heq hζ]
    have hk := congrArg (fun b ↦ (K b).LieAlg) (e.apply_symm_apply b).symm
    rw [f.symm_apply_eq, hc _ ξ' (cast hk ξ) (hξ.symm.trans (cast_heq hk ξ).symm),
      key _ (e.apply_symm_apply b) _ (cast_heq hk ξ).symm]
  · rw [f.symm_apply_eq, hs, f.apply_symm_apply]

/-- Isomorphisms along bijections compose along the composite bijection. -/
theorem isIsomorphicAlong_trans {X : HamiltonianAlgebra H symplectic}
    {Y : HamiltonianAlgebra K symplectic} {Z : HamiltonianAlgebra L symplectic} {e : α ≃ β}
    {e' : β ≃ γ} {h : H = fun a ↦ K (e a)} {h' : K = fun b ↦ L (e' b)}
    (hX : X.IsIsomorphicAlong Y e h) (hY : Y.IsIsomorphicAlong Z e' h') :
    X.IsIsomorphicAlong Z (e.trans e') (by subst h h'; rfl) := by
  subst h h'
  obtain ⟨f, hf, hg, hμ, hs⟩ := hX
  obtain ⟨f', hf', hg', hμ', hs'⟩ := hY
  exact ⟨f.trans f', fun a b ↦ (congrArg f' (hf a b)).trans (hf' _ _),
    fun i g a ↦ (congrArg f' (hg i g a)).trans (hg' (e i) g _),
    fun i ξ ↦ (congrArg f' (hμ i ξ)).trans (hμ' (e i) ξ),
    fun h t a ↦ (congrArg f' (hs h t a)).trans (hs' h t _)⟩

/-- Symplectic algebras that are isomorphic along a bijection have underlying algebras that are. -/
theorem isIsomorphicAlong_underlying {X : HamiltonianAlgebra H symplectic}
    {Y : HamiltonianAlgebra K symplectic} {e : α ≃ β} {h : H = fun a ↦ K (e a)}
    (hX : X.IsIsomorphicAlong Y e h) : X.underlying.IsIsomorphicAlong Y.underlying e h := by
  subst h
  exact isomorphic_iff.2 (hX.imp fun _ ⟨hb, ha, hc, _⟩ ↦ ⟨hb, ha, hc⟩)

/-- The isomorphism commutes with the scalings: functions are moved or fixed together. -/
theorem isIsomorphicAlong_scaling_eq {X : HamiltonianAlgebra H True}
    {Y : HamiltonianAlgebra K True} {e : α ≃ β} {h : H = fun a ↦ K (e a)}
    (hXY : X.IsIsomorphicAlong Y e h) {t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ}
    (hX : ∀ a, (X.scaling ⟨⟩).act t a = a) (b : Y.carrier) : (Y.scaling ⟨⟩).act t b = b := by
  obtain ⟨f, -, -, -, hs⟩ := isIsomorphicAlong_iff.1 hXY
  obtain ⟨a, rfl⟩ := f.surjective b
  exact (hs ⟨⟩ t a).symm.trans (congrArg f (hX a))

/-- The isomorphism commutes with the actions: what fixes all functions on one side does so on the
other. -/
theorem isIsomorphicAlong_act_eq {G : ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (fun _ : α ↦ G) symplectic}
    {Y : HamiltonianAlgebra (fun _ : β ↦ G) symplectic} {e : α ≃ β} (h : X.IsIsomorphicAlong Y e)
    {i : α} {g : G.Point} (hX : ∀ a, (X.action i).act g a = a) (b : Y.carrier) :
    (Y.action (e i)).act g b = b := by
  obtain ⟨f, -, hf, -⟩ := isIsomorphicAlong_iff.1 h
  obtain ⟨a, rfl⟩ := f.surjective b
  exact (hf i g g .rfl a).symm.trans (congrArg f (hX a))

end Isomorphic

/-- Symplectic planes whose coordinates are scaled with the weights `(1, 1)` and `(2, 0)` are not
isomorphic along the identity. -/
theorem not_isIsomorphicAlong_scaling :
    ¬ (planeVariety 1 1 rfl).IsIsomorphicAlong (planeVariety 2 0 rfl) (Equiv.refl Unit) :=
  FurtherTheorems.MooreTachikawa.not_isomorphic_planeVariety

/-- Their underlying algebras are isomorphic along the identity. -/
theorem isIsomorphicAlong_planes : (planeVariety 1 1 rfl).underlying.IsIsomorphicAlong
    (planeVariety 2 0 rfl).underlying (Equiv.refl Unit) :=
  isIsomorphicAlong_refl plane

/-- A relabelled point of levels is isomorphic to the original along the relabelling. -/
theorem isIsomorphicAlong_levels (c : β → ℂ) (e : α ≃ β) :
    (levels fun a ↦ c (e a)).IsIsomorphicAlong (levels c) e :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Levels one and zero are exchanged by the swap, so are not isomorphic along it. -/
theorem not_isIsomorphicAlong_swap :
    ¬ (levels ![(1 : ℂ), 0]).IsIsomorphicAlong (levels ![(1 : ℂ), 0]) (Equiv.swap 0 1) := fun h ↦ by
  have h' := eq_of_isomorphic_levels h 0
  norm_num [Equiv.swap_apply_left] at h'

/-- The bracket is part of the structure: the symplectic plane and the plane with zero bracket,
both with trivial actions, are not isomorphic. -/
theorem not_isIsomorphicAlong_bracket :
    ¬ (inert multiplicativeGroup Unit (PoissonPlane.planeBracket (k := ℂ) 1)).IsIsomorphicAlong
        (inert multiplicativeGroup Unit (PoissonPlane.zeroBracket ℂ (PoissonPlane.Plane ℂ)))
        (Equiv.refl Unit) := fun ⟨f, hf, _, _⟩ ↦ by
  let f' : PoissonPlane.Plane ℂ ≃ₐ[ℂ] PoissonPlane.Plane ℂ := f
  have h : f' ((PoissonPlane.planeBracket 1).bracket (MvPolynomial.X 0) (MvPolynomial.X 1)) = 0 :=
    (hf _ _).trans (PoissonPlane.zeroBracket_apply _ _)
  rw [PoissonPlane.planeBracket_X_X, map_one] at h
  exact one_ne_zero h

/-- `T*SL₂` along any pair of factors exists. -/
theorem exists_isCotangentAlong (e : Unit ⊕ Unit ≃ Fin 2) :
    ∃ X : HamiltonianAlgebra fun _ : Fin 2 ↦ specialLinear 2, X.IsCotangentAlong e := by
  obtain ⟨T, f, hT⟩ := SlTwo.exists_cotangent
  refine ⟨(unsplit T).reindex e.symm, f, ?_⟩
  have hl : ((((unsplit T).reindex e.symm).reindex e).split).action (.inl ()) =
      T.action (.inl ()) := by
    change (unsplit T).action (e.symm (e (.inl ()))) = _
    rw [e.symm_apply_apply]
    rfl
  have hr : ((((unsplit T).reindex e.symm).reindex e).split).action (.inr ()) =
      T.action (.inr ()) := by
    change (unsplit T).action (e.symm (e (.inr ()))) = _
    rw [e.symm_apply_apply]
    rfl
  constructor
  · exact hT.bracket_base
  · exact hT.bracket_fibre_base
  · exact hT.bracket_fibre
  · rw [hl]; exact hT.act_left_base
  · rw [hl]; exact hT.act_left_fibre
  · rw [hr]; exact hT.act_right_base
  · rw [hr]; exact hT.act_right_fibre
  · rw [hl]; exact hT.comoment_left
  · rw [hr]; exact hT.comoment_right

/-- For every group some morphism of the source, with its symplectic form and its scaling, is `T*G`
along a given pair of factors. -/
theorem exists_isCotangentAlong_symplectic (G : ComplexAlgebraicGroup) (e : Unit ⊕ Unit ≃ α) :
    ∃ X : HamiltonianAlgebra (fun _ : α ↦ G) True, X.underlying.IsCotangentAlong e := by
  obtain ⟨C, f, h⟩ := FurtherTheorems.MooreTachikawa.Correspondence.exists_isCotangent G
  refine ⟨(unsplit C.toVariety).reindex e.symm, f, ?_⟩
  have ha : ∀ i, (unsplit C.toVariety).action (e.symm (e i)) = (unsplit C.toVariety).action i :=
    fun i ↦ by rw [e.symm_apply_apply]
  have hl : ((((unsplit C.toVariety).reindex e.symm).underlying.reindex e).split).action
      (.inl ()) = C.source := ha (.inl ())
  have hr : ((((unsplit C.toVariety).reindex e.symm).underlying.reindex e).split).action
      (.inr ()) = C.target := ha (.inr ())
  constructor
  · exact h.bracket_base
  · exact h.bracket_fibre_base
  · exact h.bracket_fibre
  · rw [hl]; exact h.source_base
  · rw [hl]; exact h.source_fibre
  · rw [hr]; exact h.target_base
  · rw [hr]; exact h.target_fibre
  · rw [hl]; exact h.source_comoment
  · rw [hr]; exact h.target_comoment

/-- In `T*G` the moment map of the right factor is injective. -/
theorem isCotangentAlong_comoment :
    ∀ (G : ComplexAlgebraicGroup) (α : Type) (X : HamiltonianAlgebra fun _ : α ↦ G)
      (e : Unit ⊕ Unit ≃ α) (ξ : G.LieAlg),
      X.IsCotangentAlong e → (X.action (e (.inr ()))).comoment ξ = 0 → ξ = 0 := by
  rintro G α X e ξ ⟨f, hf⟩ h
  have h' : -f (fibreFunction ξ) = 0 := (hf.comoment_right ξ).symm.trans h
  have h0 : fibreFunction ξ = 0 := f.injective ((neg_eq_zero.1 h').trans (map_zero f).symm)
  refine (Module.forall_dual_apply_eq_zero_iff ℂ ξ).1 fun φ ↦ ?_
  have := congrArg ((SymmetricAlgebra.lift φ).comp (restrictFibre unitPoint)) h0
  simpa [fibreFunction, restrictFibre] using this

/-- The point is not `T*G` for the torus. -/
theorem not_isCotangentAlong_levels :
    ¬ (levels fun _ : Unit ⊕ Unit ↦ (0 : ℂ)).IsCotangentAlong (Equiv.refl _) := fun h ↦ by
  have h0 := isCotangentAlong_comoment _ _ _ _ (tangent 1) h (comoment_levels_tangent _ _)
  simpa [h0] using toForm_tangent 1

/-- The factors left over when one point is glued to another. -/
def leftover : {a : Unit ⊕ Unit // a ≠ .inr ()} ⊕ {b : Unit // b ≠ ()} ≃ Unit where
  toFun _ := ()
  invFun _ := .inl ⟨.inl (), by simp⟩
  left_inv := by
    rintro (⟨⟨⟩ | ⟨⟩, h⟩ | ⟨⟨⟩, h⟩)
    · rfl
    · exact absurd rfl h
    · exact absurd rfl h
  right_inv _ := rfl

/-- Gluing keeps nilpotent functions: dual numbers glued with the point are dual numbers. -/
theorem isGluingAlong_dualNumber :
    ∀ G : ComplexAlgebraicGroup,
      (inert G (Unit ⊕ Unit) (PoissonPlane.zeroBracket ℂ (DualNumber ℂ))).IsGluingAlong
        (inert G Unit (PoissonPlane.zeroBracket ℂ ℂ))
        (inert G Unit (PoissonPlane.zeroBracket ℂ (DualNumber ℂ))) (.inr ()) () leftover :=
  fun G ↦ isGluingAlong_iff.2 (isCompositeAt_inert G _ _ (momentIdeal_inert G _ _))

/-- Gluing adds the two moment maps: two levels one have empty zero fibre. -/
theorem gluing_levels :
    ∀ (G : ComplexAlgebraicGroup) (α β γ : Type) (X : HamiltonianAlgebra fun _ : α ↦ G)
      (Y : HamiltonianAlgebra fun _ : β ↦ G) (Z : HamiltonianAlgebra fun _ : γ ↦ G) (i : α)
      (j : β) (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) (ξ : G.LieAlg),
      X.IsGluingAlong Y Z i j e → (X.action i).comoment ξ = 1 → (Y.action j).comoment ξ = 1 →
        (1 : Z.carrier) = 0 := by
  intro G α β γ X Y Z i j e ξ hZ h₁ h₂
  obtain ⟨π, -, hker, -⟩ := isGluingAlong_iff.1 hZ
  have h : (1 : X.carrier ⊗[ℂ] Y.carrier) + 1 ∈ momentIdeal (X.reindex (factorLast i)).split
      (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split := by
    refine Ideal.subset_span ⟨⟨(), ξ⟩, ?_⟩
    change (X.action i).comoment ξ ⊗ₜ[ℂ] (1 : Y.carrier) +
      (1 : X.carrier) ⊗ₜ[ℂ] (Y.action j).comoment ξ = _
    rw [h₁, h₂]
    rfl
  have h1 : (1 : X.carrier ⊗[ℂ] Y.carrier) ∈ momentIdeal (X.reindex (factorLast i)).split
      (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split := by
    have := Ideal.mul_mem_left _ (algebraMap ℂ _ (2 : ℂ)⁻¹) h
    rwa [one_add_one_eq_two, ← map_ofNat (algebraMap ℂ (X.carrier ⊗[ℂ] Y.carrier)), ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one] at this
  exact (map_one π).symm.trans ((hker 1).2 h1)

/-- The factors left over keep their levels. -/
theorem gluing_comoment :
    ∀ (G : ComplexAlgebraicGroup) (α β γ : Type) (X : HamiltonianAlgebra fun _ : α ↦ G)
      (Y : HamiltonianAlgebra fun _ : β ↦ G) (Z : HamiltonianAlgebra fun _ : γ ↦ G) (i : α)
      (j : β) (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) (a : {a // a ≠ i}) (ξ : G.LieAlg) (r : ℂ),
      X.IsGluingAlong Y Z i j e → (X.action a).comoment ξ = algebraMap ℂ X.carrier r →
        (Z.action (e (.inl a))).comoment ξ = algebraMap ℂ Z.carrier r := by
  intro G α β γ X Y Z i j e a ξ r hZ h
  obtain ⟨π, -, -, -, -, -, hc, -⟩ := isGluingAlong_iff.1 hZ
  obtain ⟨w, hw, hw'⟩ := hc a ξ
  refine hw'.symm.trans ((congrArg π (Subtype.ext (hw.trans ?_))).trans (π.commutes r))
  change (X.action a).comoment ξ ⊗ₜ[ℂ] (1 : Y.carrier) = algebraMap ℂ (X.carrier ⊗[ℂ] Y.carrier) r
  rw [h]
  rfl

/-- On two factors, gluing the second of one to the first of the other is the composition
`Y ∘ X`. -/
theorem gluing_square_iff :
    ∀ (G : ComplexAlgebraicGroup) (X Y Z : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G),
      X.IsGluingAlong Y Z (.inr ()) (.inl ()) squareEnds ↔
        IsComposite X.split Y.split Z.split :=
  fun _ X Y Z ↦ isGluingAlong_square_iff X Y Z

/-- `T*G` is a unit for gluing. -/
theorem gluing_cotangent {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (T X : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G)
    (hT : T.IsCotangentAlong (Equiv.refl _)) :
    T.IsGluingAlong X X (.inr ()) (.inl ()) squareEnds :=
  (isGluingAlong_square_iff T X X).2 (isComposite_cotangent_left T.split hT X.split)

/-- `T*G` glued to any one of any number of factors changes nothing, its other end taking that
factor's place. -/
theorem gluing_cotangent_any {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G) (X : HamiltonianAlgebra fun _ : β ↦ G)
    (j : β) (hT : T.IsCotangentAlong (Equiv.refl _)) :
    T.IsGluingAlong X X (.inr ()) j (replaceFactor j) :=
  isGluingAlong_cotangent hT X j

/-- `T*SL₂` glued to each leg of the trinion gives the trinion. -/
theorem gluing_cotangent_pants (j : Fin 3) :
    ∃ T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ specialLinear 2,
      T.IsGluingAlong GarsideBaxter.MooreTachikawa.pants GarsideBaxter.MooreTachikawa.pants
        (.inr ()) j (replaceFactor j) := by
  have : Algebra.Smooth ℂ (specialLinear 2).functions := SlTwo.smooth_functions
  let e : Unit ⊕ Unit ≃ Fin 2 := ((finSumFinEquiv (m := 1) (n := 1)).symm.trans
    (finOneEquiv.sumCongr finOneEquiv)).symm
  obtain ⟨X, hX⟩ := exists_isCotangentAlong e
  have hT : (X.reindex e).IsCotangentAlong (Equiv.refl _) := hX
  exact ⟨X.reindex e,
    isGluingAlong_cotangent hT GarsideBaxter.MooreTachikawa.pants j⟩

open Supplements Supplements.Hamiltonian in
/-- Gluing is commutative, with scalings and without. -/
theorem gluing_comm :
    ∀ (G : ComplexAlgebraicGroup) (α β γ : Type) (symplectic : Prop)
      (X : HamiltonianAlgebra (fun _ : α ↦ G) symplectic)
      (Y : HamiltonianAlgebra (fun _ : β ↦ G) symplectic)
      (Z : HamiltonianAlgebra (fun _ : γ ↦ G) symplectic) (i : α) (j : β)
      (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ),
      X.IsGluingAlong Y Z i j e → Y.IsGluingAlong X Z j i ((Equiv.sumComm _ _).trans e) := by
  intro G α β γ symplectic X Y Z i j e h
  by_cases hs : symplectic
  · obtain rfl : symplectic = True := eq_true hs
    obtain ⟨π, hπ, ht⟩ := isSymplecticComposite_iff.1 (isGluingAlong_symplectic_iff.1 h)
    have hI : ∀ z, exchange X Y i j z ∈
        (momentIdeal (toFactor X i).underlying (fromFactor Y j).underlying).radical ↔
          z ∈ (momentIdeal (toFactor Y j).underlying (fromFactor X i).underlying).radical := by
      intro z
      simp only [Ideal.mem_radical_iff, ← map_pow]
      exact exists_congr fun n ↦ exchange_mem_momentIdeal_iff (z ^ n)
    have hM := exchange_mem_invariantsModulo_iff hI
    obtain ⟨π', hπ', hc⟩ := exists_isSubquotient_exchange hπ hI
      (exchange_mem_invariantsModulo_iff exchange_mem_momentIdeal_iff) hM
    refine isGluingAlong_symplectic_iff.2 (isSymplecticComposite_iff.2 ⟨π', hπ', fun h t z ↦ ?_⟩)
    obtain ⟨r, hr, hr'⟩ := ht h t ⟨exchange X Y i j z.1, (hM z.1).2 z.2⟩
    have hz := (exchange_map ((Y.scaling h).act t) ((X.scaling h).act t) z.1).trans hr.symm
    exact ⟨⟨_, (hM _).1 (hz ▸ r.2)⟩, rfl, (hc _ r hz).trans
      (hr'.trans (congrArg ((Z.scaling h).act t) (hc z _ rfl).symm))⟩
  · obtain rfl : symplectic = False := eq_false hs
    exact h.comm

open Supplements in
/-- The gluing of two algebras is unique up to isomorphism, its scaling included, and depends on
their classes alone. -/
theorem gluing_unique :
    ∀ (G : ComplexAlgebraicGroup) (α β γ : Type) (symplectic : Prop)
      (X X' : HamiltonianAlgebra (fun _ : α ↦ G) symplectic)
      (Y Y' : HamiltonianAlgebra (fun _ : β ↦ G) symplectic)
      (Z Z' : HamiltonianAlgebra (fun _ : γ ↦ G) symplectic) (i : α) (j : β)
      (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ),
      X.Isomorphic X' → Y.Isomorphic Y' → X.IsGluingAlong Y Z i j e →
        X'.IsGluingAlong Y' Z' i j e → Z.Isomorphic Z' := by
  intro G α β γ symplectic X X' Y Y' Z Z' i j e hX hY h h'
  by_cases hs : symplectic
  · obtain rfl : symplectic = True := eq_true hs
    have key : ∀ {ι κ δ : Type} {W W' : HamiltonianAlgebra (fun _ : δ ↦ G) True} (f : ι ⊕ κ ≃ δ),
        W.Isomorphic W' → (W.reindex f).split.Isomorphic (W'.reindex f).split :=
      fun f ⟨u, hu, ha, hm, ht⟩ ↦ ⟨u, hu, Sum.rec (fun a ↦ ha (f (.inl a))) fun b ↦ ha (f (.inr b)),
        Sum.rec (fun a ↦ hm (f (.inl a))) fun b ↦ hm (f (.inr b)), ht⟩
    obtain ⟨u, hu, ha, hm, ht⟩ := IsSymplecticComposite.isomorphic (key _ hX) (key _ hY)
      (isGluingAlong_symplectic_iff.1 h) (isGluingAlong_symplectic_iff.1 h')
    refine ⟨u, hu, e.surjective.forall.2 ?_, e.surjective.forall.2 ?_, ht⟩
    · exact Sum.rec (fun a ↦ ha (.inl a)) fun b ↦ ha (.inr b)
    · exact Sum.rec (fun a ↦ hm (.inl a)) fun b ↦ hm (.inr b)
  · obtain rfl : symplectic = False := eq_false hs
    exact HamiltonianAlgebra.IsGluingAlong.isomorphic hX hY h h'

/-- Gluing tori's algebras in a row is associative. -/
theorem gluing_assoc
    (X Y W U V P Q : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ multiplicativeGroup)
    (hU : X.IsGluingAlong Y U (.inr ()) (.inl ()) squareEnds)
    (hV : Y.IsGluingAlong W V (.inr ()) (.inl ()) squareEnds)
    (hP : U.IsGluingAlong W P (.inr ()) (.inl ()) squareEnds)
    (hQ : X.IsGluingAlong V Q (.inr ()) (.inl ()) squareEnds) : P.Isomorphic Q := by
  have := smooth_multiplicativeGroup
  exact hU.isomorphic_assoc
    ⟨(torusIntegral_spec 1).1, fun f ↦ (torusIntegral_spec f).2⟩ hV hP hQ

/-- Two points whose levels at the glued factors cancel glue to the point of the other levels, the
factors left keeping their places along `e`. -/
theorem gluing_levels_value :
    ∀ (α β γ : Type) (c : α → ℂ) (d : β → ℂ) (i : α) (j : β)
      (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ), c i + d j = 0 →
      (levels c).IsGluingAlong (levels d)
        (levels fun x ↦ Sum.elim (fun a ↦ c a.1) (fun b ↦ d b.1) (e.symm x)) i j e := by
  intro α β γ c d i j e h
  have h1 : ∀ a, (fun x ↦ Sum.elim (fun a ↦ c a.1) (fun b ↦ d b.1) (e.symm x)) (e (.inl a)) =
      c (factorLast i (.inl a)) := fun a ↦ by
    change Sum.elim _ _ (e.symm (e (.inl a))) = _
    rw [e.symm_apply_apply]; rfl
  have h2 : ∀ b, (fun x ↦ Sum.elim (fun a ↦ c a.1) (fun b ↦ d b.1) (e.symm x)) (e (.inr b)) =
      d (((Equiv.sumComm _ _).trans (factorLast j)) (.inr b)) := fun b ↦ by
    change Sum.elim _ _ (e.symm (e (.inr b))) = _
    rw [e.symm_apply_apply]; rfl
  have h3 := momentIdeal_levels c d (factorLast i) ((Equiv.sumComm _ _).trans (factorLast j)) h
  refine isGluingAlong_iff.2 ?_
  unfold IsComposite
  exact isCompositeAt_levels c d _ (factorLast i) ((Equiv.sumComm _ _).trans (factorLast j)) e
    h1 h2 _ h3

/-- The two ends left keep their own levels: exchanged, they are not the gluing. -/
theorem not_gluing_levels_exchanged :
    ¬ (levels (Sum.elim (fun _ : Unit ↦ (1 : ℂ)) fun _ : Unit ↦ 0)).IsGluingAlong
        (levels (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) fun _ : Unit ↦ 2))
        (levels (Sum.elim (fun _ : Unit ↦ (2 : ℂ)) fun _ : Unit ↦ 1))
        (.inr ()) (.inl ()) squareEnds := fun h ↦ by
  have h' := gluing_comoment _ _ _ _ _ _ _ _ _ _ ⟨.inl (), Sum.inl_ne_inr⟩ (tangent 1) (1 : ℂ) h
    ((comoment_levels_tangent _ _).trans rfl)
  have h2 := (comoment_levels_tangent _ _).symm.trans h'
  have h3 : Sum.elim (fun _ : Unit ↦ (2 : ℂ)) (fun _ : Unit ↦ 1) (.inl ()) = 1 := h2
  norm_num at h3

/-- The line with zero bracket and moment map `x²` glued to the point is the double point: the
scheme-theoretic zero fibre of a variety, with a nilpotent function. -/
theorem gluing_square :
    (central fun _ : Unit ↦ (Polynomial.X ^ 2 : Polynomial ℂ)).IsGluingAlong
      (levels fun _ : Unit ↦ (0 : ℂ)) (central fun _ : Empty ↦ (0 : DualNumber ℂ)) () ()
      noFactorLeft :=
  haveI : IsEmpty {a : Unit // a ≠ ()} := ⟨fun a ↦ a.2 rfl⟩
  isGluingAlong_iff.2 <|
    isComposite_square (factorLast ()) ((Equiv.sumComm _ _).trans (factorLast ())) noFactorLeft

/-- The two legs of the trinion left when the third is glued to a cap, first and second. -/
def firstTwoLegs : {a : Fin 3 // a ≠ 2} ⊕ {b : Unit // b ≠ ()} ≃ Unit ⊕ Unit where
  toFun := Sum.elim (fun a ↦ if a.1 = 0 then .inl () else .inr ()) fun b ↦ absurd rfl b.2
  invFun := Sum.elim (fun _ ↦ .inl ⟨0, by decide⟩) fun _ ↦ .inl ⟨1, by decide⟩
  left_inv := by
    rintro (⟨a, ha⟩ | ⟨⟨⟩, hb⟩)
    · fin_cases a
      · rfl
      · rfl
      · exact absurd rfl ha
    · exact absurd rfl hb
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl

/-- The cap axiom for `SL₂`: the trinion glued to `SL₂ × (0 1; t 0)`, nilpotent functions kept, is
`T*SL₂`. -/
theorem gluing_pants_cap :
    ∃ U : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2,
      IsSliceBundle (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) U ∧
        ∃ T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ specialLinear 2,
          GarsideBaxter.MooreTachikawa.pants.IsGluingAlong U T 2 () firstTwoLegs ∧
            T.IsCotangentAlong (Equiv.refl _) := by
  obtain ⟨U, ε, hU, hε⟩ := GarsideBaxter.MooreTachikawa.SlTwo.exists_cap
  exact ⟨U, hU, GarsideBaxter.MooreTachikawa.SlTwo.exists_isGluingAlong_pants_cap hε _ rfl rfl⟩

/-- Equal levels are symmetric. -/
theorem isSymmetric_levels (c : ℂ) : (levels fun _ : α ↦ c).IsSymmetric :=
  ⟨1, fun _ _ _ ↦ rfl, fun _ i g a ↦ by rfl, fun _ _ _ ↦ rfl⟩

/-- Different levels are not symmetric. -/
theorem not_isSymmetric_levels : ¬ (levels ![(1 : ℂ), 0]).IsSymmetric := fun ⟨σ, _, _, hμ⟩ ↦ by
  have h := hμ (Equiv.swap 0 1) 0 (tangent 1)
  rw [comoment_levels_tangent] at h
  have h' : (1 : ℂ) = 0 := ((σ (Equiv.swap 0 1)).commutes (1 : ℂ)).symm.trans
    ((by simpa using h : σ (Equiv.swap 0 1) (1 : ℂ) = _).trans
      (comoment_levels_tangent ![(1 : ℂ), 0] 1))
  exact one_ne_zero h'

/-- Non-example. The torus fixes the line, once with the moment map `x²` and once with `-x²`.  The
automorphisms `x ↦ ± i x` exchange them, but they have order four, so that the permutations do not
act. -/
theorem not_isSymmetric_central :
    ¬ (central ![(Polynomial.X ^ 2 : Polynomial ℂ), -Polynomial.X ^ 2]).IsSymmetric := by
  rintro ⟨σ, -, -, hμ⟩
  let f : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ := (σ (Equiv.swap 0 1)).toAlgHom
  have hf : f (Polynomial.X ^ 2) = -Polynomial.X ^ 2 := by
    have h := hμ (Equiv.swap 0 1) 0 (tangent 1)
    rw [show ((central _).action _).comoment _ = _ from comoment_centralAction_tangent _,
      show ((central _).action _).comoment _ = _ from comoment_centralAction_tangent _] at h
    exact h
  have h2 : f (f Polynomial.X) = Polynomial.X := by
    have h := DFunLike.congr_fun (map_mul σ (Equiv.swap 0 1) (Equiv.swap 0 1))
      (Polynomial.X : Polynomial ℂ)
    rw [Equiv.swap_mul_self, map_one] at h
    exact h.symm
  have h3 : f Polynomial.X = Polynomial.C Complex.I * Polynomial.X ∨
      f Polynomial.X = -(Polynomial.C Complex.I * Polynomial.X) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [← map_pow, hf, mul_pow, ← Polynomial.C_pow, Complex.I_sq, Polynomial.C_neg, Polynomial.C_1,
      neg_one_mul]
  have h4 : f (f Polynomial.X) = -Polynomial.X := by
    have hC : f (Polynomial.C Complex.I) = Polynomial.C Complex.I := f.commutes Complex.I
    rcases h3 with h | h <;>
      simp [h, hC, ← mul_assoc, ← Polynomial.C_mul]
  exact Polynomial.X_ne_zero (R := ℂ) (self_eq_neg.1 (h2.symm.trans h4))

/-- The square of the plane is symmetric, by exchanging the planes. -/
theorem isSymmetric_planeSquare : planeSquare.IsSymmetric := by
  let c : PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ ≃ₐ[ℂ]
      PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ := Algebra.TensorProduct.comm ℂ _ _
  have hc : ∀ x, c (c x) = x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul a b => simp [c]
  have hperm : ∀ p : Equiv.Perm (Unit ⊕ Unit), p = 1 ∨ p = Equiv.swap (.inl ()) (.inr ()) := by
    decide
  let σ₀ : Equiv.Perm (Unit ⊕ Unit) →
      (PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ ≃ₐ[ℂ]
        PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ) :=
    fun p ↦ if p = 1 then 1 else c
  have hne : Equiv.swap (Sum.inl () : Unit ⊕ Unit) (.inr ()) ≠ 1 := by decide
  have hbr : ∀ u v, c (((PoissonPlane.planeBracket 1).tensorProduct
      (PoissonPlane.planeBracket 1)).bracket u v) = ((PoissonPlane.planeBracket 1).tensorProduct
        (PoissonPlane.planeBracket 1)).bracket (c u) (c v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul a' b' =>
        simp [c, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, add_comm]
  have hlr : ∀ g x, c ((extendLeft planeAction planePoisson).act g x) =
      (extendRight planePoisson planeAction).act g (c x) := fun g x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [c, act_extendLeft, act_extendRight]
  have hrl : ∀ g x, c ((extendRight planePoisson planeAction).act g x) =
      (extendLeft planeAction planePoisson).act g (c x) := fun g x ↦ by
    rw [← hc ((extendLeft planeAction planePoisson).act g (c x)), hlr, hc]
  have hσ : ∀ p q, σ₀ (p * q) = σ₀ p * σ₀ q := fun p q ↦ by
    rcases hperm p with rfl | rfl <;> rcases hperm q with rfl | rfl <;>
      simp only [σ₀, if_pos, if_neg hne, one_mul, mul_one, Equiv.swap_mul_self]
    exact (AlgEquiv.ext fun x ↦ hc x : c * c = 1).symm
  refine ⟨{ toFun := σ₀, map_one' := if_pos rfl, map_mul' := hσ }, fun p a b ↦ ?_,
    fun p i g a ↦ ?_, fun p i ξ ↦ ?_⟩
  · rcases hperm p with rfl | rfl
    · change σ₀ 1 _ = _
      simp only [σ₀, if_pos]
      rfl
    · change σ₀ _ _ = planeSquare.poisson.bracket (σ₀ _ a) (σ₀ _ b)
      simp only [σ₀, if_neg hne]
      exact hbr a b
  · rcases hperm p with rfl | rfl
    · change σ₀ 1 _ = _
      simp only [σ₀, if_pos]
      rfl
    · change σ₀ _ _ = (planeSquare.action _).act g (σ₀ _ a)
      simp only [σ₀, if_neg hne]
      rcases i with ⟨⟩ | ⟨⟩
      · rw [Equiv.swap_apply_left]
        change c ((extendLeft planeAction planePoisson).act g a) =
          (extendRight planePoisson planeAction).act g (c a)
        exact hlr g a
      · rw [Equiv.swap_apply_right]
        change c ((extendRight planePoisson planeAction).act g a) =
          (extendLeft planeAction planePoisson).act g (c a)
        exact hrl g a
  · rcases hperm p with rfl | rfl
    · change σ₀ 1 _ = _
      simp only [σ₀, if_pos]
      rfl
    · change σ₀ _ _ = _
      simp only [σ₀, if_neg hne]
      rcases i with ⟨⟩ | ⟨⟩
      · rw [Equiv.swap_apply_left]
        exact Algebra.TensorProduct.comm_tmul ℂ (planeComoment ξ) (1 : PoissonPlane.Plane ℂ)
      · rw [Equiv.swap_apply_right]
        exact Algebra.TensorProduct.comm_tmul ℂ (1 : PoissonPlane.Plane ℂ) (planeComoment ξ)

/-- The trinion of `SL₂` is symmetric: the three factors of `ℂ² ⊗ ℂ² ⊗ ℂ²` are permuted. -/
theorem isSymmetric_pants : GarsideBaxter.MooreTachikawa.pants.IsSymmetric :=
  ⟨MonoidHom.mk' GarsideBaxter.MooreTachikawa.pantsPerm GarsideBaxter.MooreTachikawa.pantsPerm_mul,
    fun p ↦ (GarsideBaxter.MooreTachikawa.pantsPerm_intertwines p).1,
    fun p ↦ (GarsideBaxter.MooreTachikawa.pantsPerm_intertwines p).2.1,
    fun p ↦ (GarsideBaxter.MooreTachikawa.pantsPerm_intertwines p).2.2⟩

open GarsideBaxter.MooreTachikawa Sum in
/-- Gluing is associative on the trinions of `SL₂`: two of them glued along a leg, the functions
taken modulo nilpotents, give an algebra on which all `24` permutations of the four legs left
act. -/
theorem exists_isSymmetric_gluedPants :
    ∃ Q : HamiltonianAlgebra fun _ : Fin 4 ↦ specialLinear 2,
      IsContraction (prod pants pants) (fun _ : Unit ↦ inl 2) (fun _ ↦ inr 0)
        ![inl 0, inl 1, inr 1, inr 2] Q ∧ Q.IsSymmetric := by
  have : Algebra.Smooth ℂ (specialLinear 2).functions := SlTwo.smooth_functions
  obtain ⟨Q, hQ⟩ := exists_isContraction (X := prod pants pants) (i := fun _ : Unit ↦ inl 2)
    (j := fun _ ↦ inr 0) (e := ![inl 0, inl 1, inr 1, inr 2]) (by decide)
  exact ⟨Q, hQ, pantsPair_isSymmetric hQ⟩

/-- Any number of copies of the line `𝔱*` with the coordinates as moment maps is symmetric, a
permutation `p` taking the coordinate `i` to the coordinate `p i`. -/
theorem isSymmetric_coordinates :
    ∀ α : Type, (central fun i : α ↦ (MvPolynomial.X i : MvPolynomial α ℂ)).IsSymmetric :=
  fun α ↦ ⟨MonoidHom.mk'
      (fun p : Equiv.Perm α ↦ (MvPolynomial.renameEquiv ℂ p :
        MvPolynomial α ℂ ≃ₐ[ℂ] MvPolynomial α ℂ))
      fun p q ↦ AlgEquiv.ext fun x ↦ (MvPolynomial.rename_rename q p x).symm,
    fun _ _ _ ↦ (congrArg _ (PoissonPlane.zeroBracket_apply _ _)).trans
      ((map_zero _).trans (PoissonPlane.zeroBracket_apply _ _).symm),
    fun _ _ g x ↦ (congrArg _ (act_centralAction _ g x)).trans (act_centralAction _ g _).symm,
    fun p i ξ ↦ (map_smul (MvPolynomial.renameEquiv ℂ p) _ _).trans
      (congrArg (levelComoment 1 ξ • ·) (MvPolynomial.rename_X p i))⟩

/-- A symmetric algebra is isomorphic to itself along every permutation of its factors. -/
theorem isSymmetric_isIsomorphicAlong :
    ∀ (G : ComplexAlgebraicGroup) (α : Type) (X : HamiltonianAlgebra fun _ : α ↦ G),
      X.IsSymmetric → ∀ p : Equiv.Perm α, X.IsIsomorphicAlong X p :=
  fun _ _ _ ⟨σ, hσ, hg, hμ⟩ p ↦
    isomorphic_iff.2 ⟨σ p, hσ p, fun i g a ↦ hg p i g a, fun i ξ ↦ hμ p i ξ⟩

/-- A relabelling of a symmetric algebra is symmetric. -/
theorem isSymmetric_reindex :
    ∀ (G : ComplexAlgebraicGroup) (α β : Type) (X : HamiltonianAlgebra fun _ : α ↦ G)
      (e : β ≃ α), X.IsSymmetric → (X.reindex e).IsSymmetric := by
  rintro G α β X e ⟨σ, hσ, hg, hμ⟩
  refine ⟨σ.comp e.permCongrHom.toMonoidHom, fun p a b ↦ hσ _ a b, fun p i g a ↦ ?_,
    fun p i ξ ↦ ?_⟩
  · have h := hg (e.permCongr p) (e i) g a
    rwa [show e.permCongr p (e i) = e (p i) by simp [Equiv.permCongr_apply]] at h
  · have h := hμ (e.permCongr p) (e i) ξ
    rwa [show e.permCongr p (e i) = e (p i) by simp [Equiv.permCongr_apply]] at h

/-- Inversion of the group makes `T*G` symmetric, exchanging left and right translations. -/
theorem isSymmetric_cotangent {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    (X : HamiltonianAlgebra fun _ : α ↦ G) (e : Unit ⊕ Unit ≃ α) (hX : X.IsCotangentAlong e) :
    X.IsSymmetric := by
  obtain ⟨ι, hι, hbr, hlr, hrl, hl, hr⟩ := IsCotangent.exists_swap hX
  suffices h : (X.reindex e).IsSymmetric by
    obtain ⟨σ, hσ, hg, hμ⟩ := isSymmetric_reindex G _ _ _ e.symm h
    refine ⟨σ, hσ, fun p i g a ↦ ?_, fun p i ξ ↦ ?_⟩
    · have := hg p i g a
      change σ p ((X.action (e (e.symm i))).act g a) =
        (X.action (e (e.symm (p i)))).act g (σ p a) at this
      rwa [e.apply_symm_apply, e.apply_symm_apply] at this
    · have := hμ p i ξ
      change σ p ((X.action (e (e.symm i))).comoment ξ) =
        (X.action (e (e.symm (p i)))).comoment ξ at this
      rwa [e.apply_symm_apply, e.apply_symm_apply] at this
  have hperm : ∀ p : Equiv.Perm (Unit ⊕ Unit), p = 1 ∨ p = Equiv.swap (.inl ()) (.inr ()) := by
    decide
  have hne : Equiv.swap (Sum.inl () : Unit ⊕ Unit) (.inr ()) ≠ 1 := by decide
  let σ₀ : Equiv.Perm (Unit ⊕ Unit) → (X.carrier ≃ₐ[ℂ] X.carrier) :=
    fun p ↦ if p = 1 then 1 else ι
  have hσ : ∀ p q, σ₀ (p * q) = σ₀ p * σ₀ q := fun p q ↦ by
    rcases hperm p with rfl | rfl <;> rcases hperm q with rfl | rfl <;>
      simp only [σ₀, if_pos, if_neg hne, one_mul, mul_one, Equiv.swap_mul_self, ↓reduceIte]
    exact (AlgEquiv.ext fun x ↦ hι x : ι * ι = 1).symm
  refine ⟨{ toFun := σ₀, map_one' := if_pos rfl, map_mul' := hσ }, fun p a b ↦ ?_,
    fun p i g a ↦ ?_, fun p i ξ ↦ ?_⟩
  · change σ₀ p _ = (X.poisson).bracket (σ₀ p a) (σ₀ p b)
    rcases hperm p with rfl | rfl <;> simp only [σ₀, if_pos, if_neg hne]
    · rfl
    · exact hbr a b
  · change σ₀ p _ = ((X.reindex e).action (p i)).act g (σ₀ p a)
    rcases hperm p with rfl | rfl <;> simp only [σ₀, if_pos, if_neg hne]
    · rfl
    · rcases i with ⟨⟩ | ⟨⟩
      · rw [Equiv.swap_apply_left]
        exact hlr g a
      · rw [Equiv.swap_apply_right]
        exact hrl g a
  · change σ₀ p _ = ((X.reindex e).action (p i)).comoment ξ
    rcases hperm p with rfl | rfl <;> simp only [σ₀, if_pos, if_neg hne]
    · rfl
    · rcases i with ⟨⟩ | ⟨⟩
      · rw [Equiv.swap_apply_left]
        exact hl ξ
      · rw [Equiv.swap_apply_right]
        exact hr ξ

/-- `T*SL₂` exists with a symmetry. -/
theorem exists_isSymmetric_cotangent :
    ∃ X : HamiltonianAlgebra fun _ : Fin 2 ↦ specialLinear 2,
      X.IsCotangentAlong ((finSumFinEquiv (m := 1) (n := 1)).symm.trans
        (finOneEquiv.sumCongr finOneEquiv)).symm ∧ X.IsSymmetric := by
  have : Algebra.Smooth ℂ (specialLinear 2).functions := SlTwo.smooth_functions
  obtain ⟨X, hX⟩ := exists_isCotangentAlong _
  exact ⟨X, hX, isSymmetric_cotangent X _ hX⟩

end HamiltonianPowerSanity

namespace Supplements.HamiltonianPowerSanity

open ComplexAlgebraicGroup HamiltonianAlgebra HamiltonianWitness Supplements.MooreTachikawa
open scoped TensorProduct
open FurtherTheorems.MooreTachikawa (Correspondence Scaling trinionVariety)
open _root_.HamiltonianPowerSanity (firstTwoLegs leftover)

/-- The cap axiom for `SL₂` with its scalings: the trinion `ℂ² ⊗ ℂ² ⊗ ℂ²` glued along its third leg
to `SL₂ × (0 1; t 0)` is `T*SL₂`, where `ℂ^×` scales the fibres. -/
theorem gluing_trinion_cap {C : Correspondence (specialLinear 2) (specialLinear 2)}
    (hC : C.IsCotangent) :
    trinionVariety.IsGluingAlong capVariety (unsplit C.toVariety) 2 () firstTwoLegs :=
  isGluingAlong_trinionVariety_capVariety hC rfl rfl

/-- For every group some holomorphic symplectic variety with scaling is `T*G`, and it is a unit for
gluing at every factor. -/
theorem gluing_cotangent_symplectic (G : ComplexAlgebraicGroup) :
    ∃ C : HamiltonianAlgebra (fun _ : Unit ⊕ Unit ↦ G) True,
      C.underlying.IsCotangentAlong (Equiv.refl _) ∧
      ∀ {β : Type} (X : HamiltonianAlgebra (fun _ : β ↦ G) True) (j : β),
        C.IsGluingAlong X X (.inr ()) j (replaceFactor j) :=
  Hamiltonian.exists_isGluingAlong_cotangent G

/-- The gluing has the scaling that comes from both: some variety, glued to the plane whose
coordinates have the weights `(1, 1)`, gives this plane and not the one with the weights
`(2, 0)`. -/
theorem gluing_plane_scaling :
    ∃ C : HamiltonianAlgebra (fun _ : Unit ⊕ Unit ↦ multiplicativeGroup) True,
      C.IsGluingAlong (planeVariety 1 1 rfl) (planeVariety 1 1 rfl) (.inr ()) () leftover ∧
      ¬ C.IsGluingAlong (planeVariety 1 1 rfl) (planeVariety 2 0 rfl) (.inr ()) () leftover :=
  have h : replaceFactor () = leftover := Equiv.ext fun _ ↦ rfl
  h ▸ Hamiltonian.exists_isGluingAlong_planeVariety

/-- A symplectic variety on which a group acts trivially, glued to a point, keeps its scaling. -/
theorem gluing_point {G : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
    {P : PoissonAlgebra ℂ A} (hP : P.IsHolomorphicSymplecticVariety) (s : Scaling P) :
    (inertVariety G Unit hP s).IsGluingAlong (inertPoint G Unit)
      (inertVariety G Empty hP s) () () noFactorLeft :=
  isGluingAlong_inertPoint hP s () () noFactorLeft

open GarsideBaxter.MooreTachikawa FurtherTheorems.MooreTachikawa in
/-- The plane with the weights `(1, 1)` glued to a point is not the plane with the weights
`(2, 0)`, which differs from it in the scaling alone. -/
theorem not_gluing_point_weights (G : ComplexAlgebraicGroup) :
    ¬ (inertVariety G Unit isHolomorphicSymplecticVariety_plane
        (planeScaling 1 1 rfl)).IsGluingAlong (inertPoint G Unit)
      (inertVariety G Empty isHolomorphicSymplecticVariety_plane
        (planeScaling 2 0 rfl)) () () noFactorLeft :=
  not_isGluingAlong_inertPoint () () noFactorLeft

variable {α β γ : Type} {symplectic : Prop} {H : α → ComplexAlgebraicGroup}
  {K : β → ComplexAlgebraicGroup} {L : γ → ComplexAlgebraicGroup}

/-- Only factors that are one group are glued. -/
theorem group_eq_of_gluing {X : HamiltonianAlgebra H symplectic}
    {Y : HamiltonianAlgebra K symplectic} {Z : HamiltonianAlgebra L symplectic} {i : α} {j : β}
    {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} : X.IsGluingAlong Y Z i j e → H i = K j :=
  fun ⟨_, _, _, hX, hY, _⟩ ↦ (congrFun hX (.inr ())).trans (congrFun hY (.inl ())).symm

/-- Gluing along the middle one of three groups is the composition of morphisms. -/
theorem gluing_composite {G₁ G₂ G₃ : ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂) True}
    {Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) fun _ : Unit ↦ G₃) True}
    {Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₃) True} :
    X.IsGluingAlong Y Z (.inr ()) (.inl ()) squareEnds ↔ X.IsSymplecticComposite Y Z :=
  Hamiltonian.isGluingAlong_iff_isComposite.trans
    ⟨fun h ↦ h.1 ⟨⟩, fun h ↦ ⟨fun _ ↦ h, fun h' ↦ (h' ⟨⟩).elim⟩⟩

/-- Symplectic varieties with a reduced zero fibre are glued as Poisson schemes. -/
theorem gluing_underlying {G : ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (fun _ : α ↦ G) True} {Y : HamiltonianAlgebra (fun _ : β ↦ G) True}
    {Z : HamiltonianAlgebra (fun _ : γ ↦ G) True} {i : α} {j : β}
    {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} (h : X.IsGluingAlong Y Z i j e)
    (hI : (Ideal.span (Set.range fun ξ ↦ (X.action i).comoment ξ ⊗ₜ[ℂ] (1 : Y.carrier) +
      (1 : X.carrier) ⊗ₜ[ℂ] (Y.action j).comoment ξ)).IsRadical) :
    X.underlying.IsGluingAlong Y.underlying Z.underlying i j e := by
  obtain ⟨π, hπ, -⟩ := Hamiltonian.isSymplecticComposite_iff.1 (isGluingAlong_symplectic_iff.1 h)
  have hr : (momentIdeal (X.underlying.reindex (factorLast i)).split
      (Y.underlying.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split).IsRadical := by
    refine Eq.mpr ?_ hI
    exact congrArg (fun s ↦ (Ideal.span s).IsRadical)
      (Set.ext fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨η, hη⟩ ↦ ⟨⟨(), η⟩, hη⟩⟩)
  have h' : IsReducedComposite (X.underlying.reindex (factorLast i)).split
      (Y.underlying.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split
      (Z.underlying.reindex e).split :=
    FurtherNotions.Hamiltonian.isReducedComposite_iff.2 ⟨π, hπ⟩
  rw [IsReducedComposite, hr.radical] at h'
  obtain ⟨ρ, hρ, hker, hbr, hrest⟩ := h'
  exact isGluingAlong_iff.2 ⟨ρ, hρ, hker, fun z w ↦ hbr.2 z w z.2 w.2, hrest⟩

/-- Two symplectic planes glued along `SL₂` are a point. -/
theorem gluing_slPlanes :
    Hamiltonian.slPlaneVariety.IsGluingAlong Hamiltonian.slPlaneVariety
      (Hamiltonian.pointVariety (specialLinear 2)) () () noFactorLeft :=
  Hamiltonian.isGluingAlong_slPlaneVariety

/-- As Poisson schemes they glue to a scheme that is not reduced. -/
theorem not_isReduced_gluing_slPlanes {Z : HamiltonianAlgebra fun _ : Empty ↦ specialLinear 2} :
    Hamiltonian.slPlaneVariety.underlying.IsGluingAlong Hamiltonian.slPlaneVariety.underlying Z
      () () noFactorLeft → ¬ IsReduced Z.carrier :=
  Hamiltonian.not_isReduced_of_isGluingAlong

/-! ### Composites of symplectic varieties -/

section SymplecticComposite

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra HamiltonianWitness
open FurtherTheorems.MooreTachikawa (Correspondence Scaling slTwoCap slTwoTrinion
  isComposite_slTwoCap_slTwoTrinion isReductive_specialLinear)

variable {ι κ μ : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : μ → ComplexAlgebraicGroup} {symplectic : Prop}

/-- For Poisson schemes without a scaling it is the composite through the reduced zero locus. -/
theorem isSymplecticComposite_iff_isReducedComposite {X : HamiltonianAlgebra (Sum.elim a b)}
    {Y : HamiltonianAlgebra (Sum.elim b c)} {Z : HamiltonianAlgebra (Sum.elim a c)} :
    X.IsSymplecticComposite Y Z ↔ IsReducedComposite X Y Z :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_iff_left fun h ↦ h.elim

/-- Along no group the composite is the product, and `ℂ^×` scales both factors. -/
theorem isSymplecticComposite_iff_prod {X : HamiltonianAlgebra (Sum.elim a noGroup) symplectic}
    {Y : HamiltonianAlgebra (Sum.elim noGroup c) symplectic} [IsReduced (X.prod Y).carrier]
    {Z : HamiltonianAlgebra (Sum.elim a c) symplectic} :
    X.IsSymplecticComposite Y Z ↔ ∃ e : (X.prod Y).carrier ≃ₐ[ℂ] Z.carrier,
      (∀ u v, e ((X.prod Y).poisson.bracket u v) = Z.poisson.bracket (e u) (e v)) ∧
      (∀ i g u, e (((X.prod Y).action (.inl (.inl i))).act g u) = (Z.action (.inl i)).act g (e u)) ∧
      (∀ m g u, e (((X.prod Y).action (.inr (.inr m))).act g u) = (Z.action (.inr m)).act g (e u)) ∧
      (∀ i ξ, e (((X.prod Y).action (.inl (.inl i))).comoment ξ) = (Z.action (.inl i)).comoment ξ) ∧
      (∀ m ξ, e (((X.prod Y).action (.inr (.inr m))).comoment ξ) = (Z.action (.inr m)).comoment ξ) ∧
      ∀ h t u, e (((X.prod Y).scaling h).act t u) = (Z.scaling h).act t (e u) := by
  have h0 : ∀ u : X.carrier ⊗[ℂ] Y.carrier,
      u ∈ (momentIdeal X.underlying Y.underlying).radical ↔ u = 0 := fun u ↦ by
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ h ▸ Ideal.zero_mem _⟩
    have hI : momentIdeal X.underlying Y.underlying = ⊥ :=
      Ideal.span_eq_bot.2 fun _ ⟨⟨k, _⟩, _⟩ ↦ k.elim
    exact eq_zero_of_pow_eq_zero (R := (X.prod Y).carrier) (Ideal.mem_bot.1 (hI ▸ hn))
  have hl : ∀ i g u, Algebra.TensorProduct.map ((X.action (.inl i)).act g) (AlgHom.id ℂ _) u =
      ((X.prod Y).action (.inl (.inl i))).act g u := fun i g u ↦
    DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x y ↦
      (HamiltonianAction.act_extendLeft (X.action (.inl i)) g x y).symm) u
  have hr : ∀ m g u, Algebra.TensorProduct.map (AlgHom.id ℂ _) ((Y.action (.inr m)).act g) u =
      ((X.prod Y).action (.inr (.inr m))).act g u := fun m g u ↦
    DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x y ↦
      (HamiltonianAction.act_extendRight (Y.action (.inr m)) g x y).symm) u
  have hs : ∀ h t u, Algebra.TensorProduct.map ((X.scaling h).act t) ((Y.scaling h).act t) u =
      ((X.prod Y).scaling h).act t u := fun h t u ↦
    (DFunLike.congr_fun (Scaling.prod_act (X.scaling h) (Y.scaling h) t) u).symm
  let S := invariantsModulo X.underlying Y.underlying
    (momentIdeal X.underlying Y.underlying).radical
  let j : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] S := (AlgHom.id ℂ _).codRestrict S fun u k ↦ k.elim
  constructor
  · rintro ⟨π, hπ, hk, ⟨-, hb⟩, hl', hr', hm, hm', hs'⟩
    have key : ∀ {u : X.carrier ⊗[ℂ] Y.carrier} {v : Z.carrier},
        (∃ r : S, (r : X.carrier ⊗[ℂ] Y.carrier) = u ∧ π r = v) → π (j u) = v := by
      rintro _ _ ⟨r, rfl, rfl⟩
      rfl
    exact ⟨AlgEquiv.ofBijective (π.comp j) ⟨(injective_iff_map_eq_zero (π.comp j)).2 fun u hu ↦
        (h0 u).1 ((hk (j u)).1 hu), fun z ↦ (hπ z).imp' Subtype.val fun _ h ↦ h⟩,
      fun u v ↦ key (hb (j u) (j v) (fun k ↦ k.elim) fun k ↦ k.elim),
      fun i g u ↦ (congrArg (π.comp j) (hl i g u)).symm.trans (key (hl' i g (j u))),
      fun m g u ↦ (congrArg (π.comp j) (hr m g u)).symm.trans (key (hr' m g (j u))),
      fun i ξ ↦ key (hm i ξ), fun m ξ ↦ key (hm' m ξ),
      fun h t u ↦ (congrArg (π.comp j) (hs h t u)).symm.trans (key (hs' h t (j u)))⟩
  · rintro ⟨e, hb, hl', hr', hm, hm', hs'⟩
    exact ⟨e.toAlgHom.comp (Subalgebra.val _), fun z ↦ ⟨j (e.symm z), e.apply_symm_apply z⟩,
      fun z ↦ (map_eq_zero_iff e e.injective).trans (h0 z.1).symm,
      ⟨fun z ↦ ⟨z, fun k ↦ k.elim, rfl⟩, fun z w _ _ ↦ ⟨j _, rfl, hb _ _⟩⟩,
      fun i g z ↦ ⟨j _, rfl, (congrArg e (hl i g z.1)).trans (hl' i g z.1)⟩,
      fun m g z ↦ ⟨j _, rfl, (congrArg e (hr m g z.1)).trans (hr' m g z.1)⟩,
      fun i ξ ↦ ⟨j _, rfl, hm i ξ⟩, fun m ξ ↦ ⟨j _, rfl, hm' m ξ⟩,
      fun h t z ↦ ⟨j _, rfl, (congrArg e (hs h t z.1)).trans (hs' h t z.1)⟩⟩

/-- A symplectic variety composes with the point to itself, scaling included. -/
theorem isSymplecticComposite_closedPoint (X : HamiltonianAlgebra (Sum.elim a noGroup) True) :
    X.IsSymplecticComposite closedPoint X := by
  have := ((X.prod closedPoint).isSymplectic ⟨⟩).isReduced
  let e : (X.prod closedPoint).carrier ≃ₐ[ℂ] X.carrier := Algebra.TensorProduct.rid ℂ ℂ X.carrier
  have key : ∀ (F : (X.prod closedPoint).carrier →ₐ[ℂ] (X.prod closedPoint).carrier)
      (f : X.carrier →ₐ[ℂ] X.carrier), (∀ x, F (x ⊗ₜ[ℂ] (1 : ℂ)) = f x ⊗ₜ[ℂ] (1 : ℂ)) →
        ∀ u, e (F u) = f (e u) := fun F f h u ↦ by
    obtain ⟨x, rfl⟩ := e.symm.surjective u
    rw [e.apply_symm_apply]
    exact (congrArg e (h x)).trans (e.apply_symm_apply (f x))
  exact isSymplecticComposite_iff_prod.2 ⟨e, rid_bracket X.poisson, fun i g ↦ key _ _ fun x ↦
    HamiltonianAction.act_extendLeft (X.action (.inl i)) g x 1, fun m ↦ m.elim,
    fun i ξ ↦ one_smul ℂ _, fun m ↦ m.elim, fun _ t ↦ key _ _ fun x ↦
      (DFunLike.congr_fun (Scaling.prod_act (X.scaling ⟨⟩) (closedPoint.scaling ⟨⟩) t) _).trans
        (congrArg ((X.scaling ⟨⟩).act t x ⊗ₜ[ℂ] ·) (map_one ((closedPoint.scaling ⟨⟩).act t)))⟩

/-- The point composes with a symplectic variety to that variety, scaling included. -/
theorem isSymplecticComposite_closedPoint_left (Y : HamiltonianAlgebra (Sum.elim noGroup c) True) :
    closedPoint.IsSymplecticComposite Y Y := by
  have := ((closedPoint.prod Y).isSymplectic ⟨⟩).isReduced
  let e : (closedPoint.prod Y).carrier ≃ₐ[ℂ] Y.carrier := Algebra.TensorProduct.lid ℂ Y.carrier
  have key : ∀ (F : (closedPoint.prod Y).carrier →ₐ[ℂ] (closedPoint.prod Y).carrier)
      (f : Y.carrier →ₐ[ℂ] Y.carrier), (∀ y, F ((1 : ℂ) ⊗ₜ[ℂ] y) = (1 : ℂ) ⊗ₜ[ℂ] f y) →
        ∀ u, e (F u) = f (e u) := fun F f h u ↦ by
    obtain ⟨y, rfl⟩ := e.symm.surjective u
    rw [e.apply_symm_apply]
    exact (congrArg e (h y)).trans (e.apply_symm_apply (f y))
  have hb : ∀ u v,
      e ((closedPoint.prod Y).poisson.bracket u v) = Y.poisson.bracket (e u) (e v) := by
    refine e.symm.surjective.forall₂.2 fun y y' ↦ ?_
    rw [e.apply_symm_apply, e.apply_symm_apply]
    refine (congrArg e (PoissonAlgebra.tensorProductBracket_tmul (PoissonPlane.zeroBracket ℂ ℂ)
      Y.poisson 1 1 y y')).trans ?_
    rw [PoissonPlane.zeroBracket_apply, TensorProduct.zero_tmul, zero_add, mul_one]
    exact one_smul ℂ (Y.poisson.bracket y y')
  exact isSymplecticComposite_iff_prod.2 ⟨e, hb, fun i ↦ i.elim, fun m g ↦ key _ _ fun y ↦
    HamiltonianAction.act_extendRight (Y.action (.inr m)) g 1 y, fun i ↦ i.elim,
    fun m ξ ↦ one_smul ℂ _, fun _ t ↦ key _ _ fun y ↦
      (DFunLike.congr_fun (Scaling.prod_act (closedPoint.scaling ⟨⟩) (Y.scaling ⟨⟩) t) _).trans
        (congrArg (· ⊗ₜ[ℂ] (Y.scaling ⟨⟩).act t y) (map_one ((closedPoint.scaling ⟨⟩).act t)))⟩

/-- Two composites of the same varieties are isomorphic, with their scalings. -/
theorem symplecticComposite_unique {X : HamiltonianAlgebra (Sum.elim a b) symplectic}
    {Y : HamiltonianAlgebra (Sum.elim b c) symplectic}
    {Z Z' : HamiltonianAlgebra (Sum.elim a c) symplectic} (h : X.IsSymplecticComposite Y Z)
    (h' : X.IsSymplecticComposite Y Z') : Z.Isomorphic Z' :=
  IsSymplecticComposite.isomorphic
    ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ h h'

/-- Non-example. The plane whose coordinates have the weights `(1, 1)` does not compose with the
point to the plane whose coordinates have the weights `(2, 0)`, although without the scalings it
does. -/
theorem not_isSymplecticComposite_closedPlane :
    ¬ (closedPlane 1 1 rfl).IsSymplecticComposite closedPoint (closedPlane 2 0 rfl) ∧
      IsReducedComposite (closedPlane 1 1 rfl).underlying closedPoint.underlying
        (closedPlane 2 0 rfl).underlying := by
  have hp := isSymplecticComposite_closedPoint (closedPlane 1 1 rfl)
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨e, -, -, -, he⟩ := symplecticComposite_unique hp h
    exact not_exists_conj_planeScaling ⟨e, he ⟨⟩⟩
  · have h : IsReducedComposite (closedPlane 1 1 rfl).underlying closedPoint.underlying
        (closedPlane 1 1 rfl).underlying := by
      first
        | (obtain ⟨π, hπ, -⟩ := Supplements.Hamiltonian.isSymplecticComposite_iff.1 hp
           exact ⟨π, hπ⟩)
        | (obtain ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := hp
           exact ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩)
        | (have : ∀ k, Algebra.Smooth ℂ (noGroup k).functions := fun k ↦ Empty.elim k
           exact (FurtherNotions.Hamiltonian.isReducedComposite_iff_fixed
             (μ := fun k ↦ Empty.elim k) (fun k ↦ Empty.elim k) (S := ⊤)
             fun _ ↦ ⟨fun _ k ↦ Empty.elim k, fun _ ↦ Algebra.mem_top⟩).2
             (((Supplements.Hamiltonian.isSymplecticComposite_iff_fixed
               (μ := fun k ↦ Empty.elim k) (fun k ↦ Empty.elim k) (S := ⊤)
               fun _ ↦ ⟨fun _ k ↦ Empty.elim k, fun _ ↦ Algebra.mem_top⟩).1 hp).imp
                 fun _ ↦ And.left))
        | (obtain ⟨π, hπ, -⟩ := Supplements.Hamiltonian.isSymplecticComposite_iff.1 hp
           open HamiltonianAlgebra FurtherNotions.Hamiltonian Supplements.Hamiltonian in
           exact ⟨π, isSubquotient_outer_iff.1 hπ⟩)
    rw [closedPlane, underlying_closedVariety] at h ⊢
    rwa [closedPlane, underlying_closedVariety]

/-- Moment maps of level one on both sides have an empty zero locus. -/
theorem symplecticComposite_levels {G : ComplexAlgebraicGroup}
    {U : HamiltonianAlgebra (Sum.elim noGroup fun _ : Unit ↦ G)}
    {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) noGroup)}
    {W : HamiltonianAlgebra (Sum.elim noGroup noGroup)} {ξ : G.LieAlg}
    (hU : (U.action (.inr ())).comoment ξ = 1) (hV : (V.action (.inl ())).comoment ξ = 1)
    (h : U.IsSymplecticComposite V W) : (1 : W.carrier) = 0 := by
  obtain ⟨π, -, hker, -⟩ := h
  have h2 : (1 : U.carrier ⊗[ℂ] V.carrier) + 1 ∈ momentIdeal U V :=
    Ideal.subset_span ⟨⟨(), ξ⟩, congrArg₂ (fun (u : U.carrier) (v : V.carrier) ↦
      u ⊗ₜ[ℂ] (1 : V.carrier) + (1 : U.carrier) ⊗ₜ[ℂ] v) hU hV⟩
  have h1 : (1 : U.carrier ⊗[ℂ] V.carrier) ∈ momentIdeal U V := by
    have := (momentIdeal U V).mul_mem_left (algebraMap ℂ _ (2 : ℂ)⁻¹) h2
    rwa [one_add_one_eq_two, ← map_ofNat (algebraMap ℂ (U.carrier ⊗[ℂ] V.carrier)), ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one] at this
  exact (map_one π).symm.trans ((hker 1).2 (Ideal.le_radical h1))

variable {G H K L : ComplexAlgebraicGroup}

/-- Over a reductive group the composites of symplectic correspondences are the composites of their
Hamiltonian varieties, scaling included. -/
theorem isSymplecticComposite_toVariety_iff (hH : IsReductive ℂ H.functions)
    (X : Correspondence G H) (Y : Correspondence H K) (Z : Correspondence G K) :
    X.toVariety.IsSymplecticComposite Y.toVariety Z.toVariety ↔ X.IsComposite Y Z := by
  first
    | exact Supplements.Hamiltonian.isSymplecticComposite_toVariety_iff_isComposite hH
    | exact Supplements.Hamiltonian.isSymplecticComposite_toVariety_iff hH
    | (open HamiltonianAlgebra FurtherNotions.Hamiltonian Supplements.Hamiltonian
         FurtherTheorems.MooreTachikawa FurtherTheorems.MooreTachikawa.Correspondence in
       have : Algebra.Smooth ℂ H.functions := hH.1
       have : Nontrivial H.functions :=
         (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
       obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hH.hasStableComplements
       have hI : (momentIdeal X.toAlgebra Y.toAlgebra).radical = zeroLocusIdeal X Y :=
         congrArg (fun s ↦ (Ideal.span s).radical) (Set.ext fun _ ↦
           ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨η, hη⟩ ↦ ⟨⟨(), η⟩, hη⟩⟩)
       have hred : ∀ π : invariants X Y →ₐ[ℂ] Z.carrier, IsReduction X Y Z π ↔
           IsSubquotient (outer X.toAlgebra Y.toAlgebra) Z.toAlgebra
             (momentIdeal X.toAlgebra Y.toAlgebra).radical (invariants X Y) π ∧
           ∀ t z, ∃ r : invariants X Y, r.1 = Algebra.TensorProduct.map (X.scaling.act t)
             (Y.scaling.act t) z.1 ∧ π r = Z.scaling.act t (π z) := by
         intro π
         rw [hI, isSubquotient_outer_iff]
         exact ⟨fun h ↦ ⟨⟨fun x ↦ (h.surjective x).imp fun z hz ↦ ⟨z.2, hz⟩, h.eq_zero_iff,
           fun z w _ _ ↦ h.bracket z w, fun _ ↦ h.source_act, fun _ ↦ h.target_act,
             fun _ ↦ h.source_comoment, fun _ ↦ h.target_comoment⟩, h.scaling_act⟩,
           fun ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈⟩ ↦ ⟨fun x ↦ (h₁ x).imp fun _ ↦ And.right, h₂,
             fun z w ↦ h₃ z w z.2 w.2, h₄ (), h₅ (), h₆ (), h₇ (), h₈⟩⟩
       refine (isSymplecticComposite_iff_fixed (μ := fun _ ↦ μ) (fun _ ↦ hμ)
         (S := invariants X Y)
         fun z ↦ Algebra.mem_iInf.trans ⟨fun hz _ ↦ hz, fun hz ↦ hz ()⟩).trans
           (exists_congr fun π ↦ Iff.trans ?_ (hred π).symm)
       exact and_congr_right fun _ ↦ ⟨fun h ↦ h trivial, fun h _ ↦ h⟩)

/-- The cotangent bundles of reductive groups, scaled along their fibres, are identities. -/
theorem isSymplecticComposite_cotangent (hG : IsReductive ℂ G.functions)
    (hH : IsReductive ℂ H.functions) {C : Correspondence G G} {D : Correspondence H H}
    (hC : C.IsCotangent) (hD : D.IsCotangent) (X : Correspondence G H) :
    C.toVariety.IsSymplecticComposite X.toVariety X.toVariety ∧
      X.toVariety.IsSymplecticComposite D.toVariety X.toVariety :=
  ⟨(isSymplecticComposite_toVariety_iff hG C X X).2 (hC.isComposite_left X),
    (isSymplecticComposite_toVariety_iff hH X D X).2 (hD.isComposite_right X)⟩

/-- Over a reductive group two symplectic correspondences have a composite, and only one. -/
theorem exists_isSymplecticComposite_toVariety (hH : IsReductive ℂ H.functions)
    (X : Correspondence G H) (Y : Correspondence H K) :
    ∃ Z : Correspondence G K, X.toVariety.IsSymplecticComposite Y.toVariety Z.toVariety ∧
      ∀ W, X.toVariety.IsSymplecticComposite Y.toVariety W → Z.toVariety.Isomorphic W := by
  obtain ⟨Z, hZ⟩ := X.exists_isComposite Y hH
  have hZ' := (isSymplecticComposite_toVariety_iff hH X Y Z).2 hZ
  exact ⟨Z, hZ', fun W ↦ symplecticComposite_unique hZ'⟩

/-- Over reductive groups composition of symplectic correspondences is associative. -/
theorem isSymplecticComposite_toVariety_assoc (hH : IsReductive ℂ H.functions)
    (hK : IsReductive ℂ K.functions) {X : Correspondence G H} {Y : Correspondence H K}
    {W : Correspondence K L} {U : Correspondence G K} {V : Correspondence H L}
    {P : Correspondence G L} (hU : X.toVariety.IsSymplecticComposite Y.toVariety U.toVariety)
    (hV : Y.toVariety.IsSymplecticComposite W.toVariety V.toVariety)
    (hP : U.toVariety.IsSymplecticComposite W.toVariety P.toVariety) :
    X.toVariety.IsSymplecticComposite V.toVariety P.toVariety := by
  rw [isSymplecticComposite_toVariety_iff hH] at hU ⊢
  rw [isSymplecticComposite_toVariety_iff hK] at hV hP
  exact hU.assoc hH hK hV hP

/-- The trinion `ℂ² ⊗ ℂ² ⊗ ℂ²` of `SL₂`, with a cap on one of its three legs, is the cotangent
bundle of `SL₂`. -/
theorem isSymplecticComposite_slTwoCap_slTwoTrinion :
    ∃ C : Correspondence (specialLinear 2) (specialLinear 2), C.IsCotangent ∧
      slTwoCap.toVariety.IsSymplecticComposite slTwoTrinion.toVariety C.toTarget.toVariety := by
  obtain ⟨C, hC⟩ := Correspondence.exists_isCotangent (specialLinear 2)
  exact ⟨C, hC, (isSymplecticComposite_toVariety_iff (isReductive_specialLinear 2) _ _ _).2
    (isComposite_slTwoCap_slTwoTrinion hC)⟩

end SymplecticComposite

end Supplements.HamiltonianPowerSanity

end
