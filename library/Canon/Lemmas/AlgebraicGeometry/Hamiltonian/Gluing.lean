/-
Gluing Hamiltonian algebras of powers of a group along one factor of each.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeUnique
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitLeft
import Canon.Lemmas.Hamiltonian.PowerGluing

/-!
# Gluing along one factor

## Main results

* `HamiltonianAlgebra.IsGluingAlong.comm`: gluing is commutative.
* `HamiltonianAlgebra.IsGluingAlong.isomorphic`: gluing depends only on isomorphism classes.
* `HamiltonianAlgebra.isGluingAlong_square_iff`: on two factors gluing is composition.
* `HamiltonianAlgebra.IsGluingAlong.isomorphic_assoc`: gluing in a row of squares is associative.
* `HamiltonianAlgebra.isGluingAlong_cotangent`: `T*G` is a unit at every factor.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianWitness

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} {α β γ : Type}
  {X X' : HamiltonianAlgebra fun _ : α ↦ G} {Y Y' : HamiltonianAlgebra fun _ : β ↦ G}
  {Z Z' : HamiltonianAlgebra fun _ : γ ↦ G} {i : α} {j : β}
  {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ}

/-- Splitting a constant family of groups in two is transport along an equality of families. -/
private theorem eqRec_eq_split {ι κ : Type}
    (h : (fun _ : ι ⊕ κ ↦ G) = Sum.elim (fun _ ↦ G) fun _ ↦ G)
    (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G) :
    (h ▸ X : HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ G) fun _ : κ ↦ G)) = X.split := by
  have key : ∀ (K : ι ⊕ κ → ComplexAlgebraicGroup) (h : (fun _ : ι ⊕ κ ↦ G) = K),
      HEq (h ▸ X : HamiltonianAlgebra K) X := by
    rintro _ rfl
    rfl
  refine eq_of_heq ((key _ h).trans ?_)
  clear key
  cases X
  unfold HamiltonianAlgebra.split
  try dsimp only
  congr! 1
  all_goals first
    | exact h
    | exact HEq.rfl
    | exact Function.hfunext rfl fun h ↦ False.elim h
    | (refine Function.hfunext rfl ?_
       rintro (x | x) _ ⟨⟩ <;> exact HEq.rfl)

/-- Gluing for powers of one group, as composition of the split algebras. -/
private theorem isGluingAlong_iff_split :
    X.IsGluingAlong Y Z i j e ↔
      IsComposite (X.reindex (factorLast i)).split
        (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split (Z.reindex e).split := by
  constructor
  · rintro ⟨A, H, B, h₁, h₂, h₃, -, h⟩
    obtain rfl : A = fun _ ↦ G := funext fun a ↦ (congrFun h₁ (.inl a)).symm
    obtain rfl : B = fun _ ↦ G := funext fun b ↦ (congrFun h₂ (.inr b)).symm
    obtain rfl : G = H := congrFun h₁ (.inr ())
    have h' := h not_false
    first
      | (simp only [eqRec_eq_split] at h'
         exact h')
      | (rw [← eqRec_eq_split h₁, ← eqRec_eq_split h₂, ← eqRec_eq_split h₃]
         exact h')
  · intro h
    have hs : ∀ ι κ : Type, (fun _ : ι ⊕ κ ↦ G) = Sum.elim (fun _ ↦ G) fun _ ↦ G :=
      fun _ _ ↦ funext fun x ↦ by cases x <;> rfl
    refine ⟨fun _ ↦ G, G, fun _ ↦ G, hs _ _, hs _ _, hs _ _, fun h ↦ h.elim, fun _ ↦ ?_⟩
    first
      | (simp only [eqRec_eq_split]
         exact h)
      | (rw [← eqRec_eq_split (hs _ _), ← eqRec_eq_split (hs _ _),
           ← eqRec_eq_split (hs _ _)] at h
         exact h)

/-- The isomorphism of the reindexed algebras underlying one of the algebras. -/
theorem Isomorphic.reindex_split {ι κ α : Type} {X X' : HamiltonianAlgebra fun _ : α ↦ G}
    (h : X.Isomorphic X') (f : ι ⊕ κ ≃ α) :
    (X.reindex f).split.Isomorphic (X'.reindex f).split := by
  obtain ⟨u, hu, hact, hmom⟩ := isomorphic_iff.1 h
  refine isomorphic_iff.2 ⟨u, hu, ?_, ?_⟩
  · rintro (a | b) g x
    · exact hact (f (.inl a)) g x
    · exact hact (f (.inr b)) g x
  · rintro (a | b) ξ
    · exact hmom (f (.inl a)) ξ
    · exact hmom (f (.inr b)) ξ

/-- An isomorphism of reindexed algebras, read back on all factors. -/
theorem Isomorphic.of_reindex_split {ι κ α : Type} {X X' : HamiltonianAlgebra fun _ : α ↦ G}
    {f : ι ⊕ κ ≃ α} (h : (X.reindex f).split.Isomorphic (X'.reindex f).split) :
    X.Isomorphic X' := by
  obtain ⟨u, hu, hact, hmom⟩ := isomorphic_iff.1 h
  refine isomorphic_iff.2 ⟨u, hu, fun c g x ↦ ?_, fun c ξ ↦ ?_⟩
  · obtain ⟨a | b, rfl⟩ := f.surjective c
    · exact hact (.inl a) g x
    · exact hact (.inr b) g x
  · obtain ⟨a | b, rfl⟩ := f.surjective c
    · exact hmom (.inl a) ξ
    · exact hmom (.inr b) ξ

/-- Gluings of isomorphic pairs along the same factors are isomorphic. -/
theorem IsGluingAlong.isomorphic (hX : X.Isomorphic X') (hY : Y.Isomorphic Y')
    (h : X.IsGluingAlong Y Z i j e) (h' : X'.IsGluingAlong Y' Z' i j e) : Z.Isomorphic Z' :=
  Isomorphic.of_reindex_split (f := e)
    (IsComposite.isomorphic (hX.reindex_split _) (hY.reindex_split _)
      (isGluingAlong_iff_split.1 h) (isGluingAlong_iff_split.1 h'))

/-- Gluing is commutative, the factors left exchanged. -/
theorem IsGluingAlong.comm (h : X.IsGluingAlong Y Z i j e) :
    Y.IsGluingAlong X Z j i ((Equiv.sumComm _ _).trans e) := by
  set A := (X.reindex (factorLast i)).split with hA
  set B := (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split with hB
  set A' := (Y.reindex (factorLast j)).split with hA'
  set B' := (X.reindex ((Equiv.sumComm _ _).trans (factorLast i))).split with hB'
  obtain ⟨π, hπ, hker, hbr, hl, hr, hml, hmr⟩ := isGluingAlong_iff_split.1 h
  let c : A'.carrier ⊗[ℂ] B'.carrier ≃ₐ[ℂ] A.carrier ⊗[ℂ] B.carrier :=
    Algebra.TensorProduct.comm ℂ Y.carrier X.carrier
  have hI : ∀ z, c z ∈ momentIdeal A B ↔ z ∈ momentIdeal A' B' := by
    have hmap : (momentIdeal A' B').map c.toRingEquiv.toRingHom = momentIdeal A B := by
      rw [momentIdeal, momentIdeal, Ideal.map_span]
      congr 1
      rw [← Set.range_comp]
      refine congrArg Set.range (funext fun p ↦ ?_)
      exact (map_add c _ _).trans (add_comm _ _)
    intro z
    rw [← hmap]
    exact Ideal.apply_mem_of_equiv_iff (f := c.toRingEquiv)
  have hd : ∀ k g z, c (diagonalAct A' B' k g z) = diagonalAct A B k g (c z) := fun k g ↦
    DFunLike.congr_fun (Algebra.TensorProduct.ext' (fun _ _ ↦ rfl) :
      c.toAlgHom.comp (diagonalAct A' B' k g) = (diagonalAct A B k g).comp c.toAlgHom)
  have hS : ∀ z, c z ∈ invariantsModulo A B (momentIdeal A B) ↔
      z ∈ invariantsModulo A' B' (momentIdeal A' B') := fun z ↦
    forall_congr' fun k ↦ forall_congr' fun g ↦ by rw [← hd, ← map_sub, hI]
  let φ : invariantsModulo A' B' (momentIdeal A' B') →ₐ[ℂ]
      invariantsModulo A B (momentIdeal A B) :=
    (c.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun z ↦ (hS z.1).2 z.2
  have key : ∀ (w : A.carrier ⊗[ℂ] B.carrier) (x : (Z.reindex e).split.carrier)
      (v : A'.carrier ⊗[ℂ] B'.carrier),
      c v = w → (∃ r : invariantsModulo A B (momentIdeal A B), r.1 = w ∧ π r = x) →
      ∃ r : invariantsModulo A' B' (momentIdeal A' B'), r.1 = v ∧ π.comp φ r = x := by
    rintro w x v rfl ⟨r, hr, rfl⟩
    exact ⟨⟨v, (hS v).1 (hr ▸ r.2)⟩, rfl, congrArg π (Subtype.ext hr.symm)⟩
  have hmapl : ∀ (f : A'.carrier →ₐ[ℂ] A'.carrier) v,
      c (Algebra.TensorProduct.map f (AlgHom.id ℂ B'.carrier) v) =
        Algebra.TensorProduct.map (AlgHom.id ℂ A.carrier) f (c v) := fun f ↦
    DFunLike.congr_fun (Algebra.TensorProduct.ext' (fun _ _ ↦ rfl) :
      c.toAlgHom.comp (Algebra.TensorProduct.map f (AlgHom.id ℂ B'.carrier)) =
        (Algebra.TensorProduct.map (AlgHom.id ℂ A.carrier) f).comp c.toAlgHom)
  have hmapr : ∀ (f : B'.carrier →ₐ[ℂ] B'.carrier) v,
      c (Algebra.TensorProduct.map (AlgHom.id ℂ A'.carrier) f v) =
        Algebra.TensorProduct.map f (AlgHom.id ℂ B.carrier) (c v) := fun f ↦
    DFunLike.congr_fun (Algebra.TensorProduct.ext' (fun _ _ ↦ rfl) :
      c.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ A'.carrier) f) =
        (Algebra.TensorProduct.map f (AlgHom.id ℂ B.carrier)).comp c.toAlgHom)
  refine isGluingAlong_iff_split.2
    ⟨π.comp φ, fun x ↦ ?_, fun z ↦ (hker _).trans (hI z.1), fun z w ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := hπ x
    obtain ⟨s, -, hs⟩ := key r.1 (π r) (c.symm r.1) (c.apply_symm_apply _) ⟨r, rfl, rfl⟩
    exact ⟨s, hs⟩
  · exact key _ _ _ (PoissonAlgebra.comm_tensorProduct_bracket _ _ _ _) (hbr (φ z) (φ w))
  · exact fun b g z ↦ key _ _ _ (hmapl _ _) (hr b g (φ z))
  · exact fun a g z ↦ key _ _ _ (hmapr _ _) (hl a g (φ z))
  · exact fun b ξ ↦ key _ _ _ rfl (hmr b ξ)
  · exact fun a ξ ↦ key _ _ _ rfl (hml a ξ)

/-- On two factors, gluing the second of one to the first of the other is composition. -/
theorem isGluingAlong_square_iff (X Y Z : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G) :
    X.IsGluingAlong Y Z (.inr ()) (.inl ()) squareEnds ↔
      IsComposite X.split Y.split Z.split := by
  rw [isGluingAlong_iff_split]
  constructor
  · rintro ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨π, h₁, h₂, h₃, fun _ ↦ h₄ ⟨.inl (), Sum.inl_ne_inr⟩,
      fun _ ↦ h₅ ⟨.inr (), Sum.inr_ne_inl⟩, fun _ ↦ h₆ ⟨.inl (), Sum.inl_ne_inr⟩,
      fun _ ↦ h₇ ⟨.inr (), Sum.inr_ne_inl⟩⟩
  · rintro ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    refine ⟨π, h₁, h₂, h₃, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨⟩ | ⟨⟩, h⟩
      · exact h₄ ()
      · exact absurd rfl h
    · rintro ⟨⟨⟩ | ⟨⟩, h⟩
      · exact absurd rfl h
      · exact h₅ ()
    · rintro ⟨⟨⟩ | ⟨⟩, h⟩
      · exact h₆ ()
      · exact absurd rfl h
    · rintro ⟨⟨⟩ | ⟨⟩, h⟩
      · exact absurd rfl h
      · exact h₇ ()

/-- Gluing three algebras of two factors in a row does not depend on the order of the gluings. -/
theorem IsGluingAlong.isomorphic_assoc [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : RightComodule.IsNormalizedIntegral μ)
    {X Y W U V P Q : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G}
    (hU : X.IsGluingAlong Y U (.inr ()) (.inl ()) squareEnds)
    (hV : Y.IsGluingAlong W V (.inr ()) (.inl ()) squareEnds)
    (hP : U.IsGluingAlong W P (.inr ()) (.inl ()) squareEnds)
    (hQ : X.IsGluingAlong V Q (.inr ()) (.inl ()) squareEnds) : P.Isomorphic Q := by
  obtain ⟨u, hu, hact, hmom⟩ := isomorphic_iff.1 <| IsComposite.isomorphic_assoc
    ((isGluingAlong_square_iff _ _ _).1 hU) ((isGluingAlong_square_iff _ _ _).1 hV)
    ((isGluingAlong_square_iff _ _ _).1 hP) ((isGluingAlong_square_iff _ _ _).1 hQ) hμ hμ
  refine isomorphic_iff.2 ⟨u, hu, ?_, ?_⟩
  · rintro (⟨⟩ | ⟨⟩) g x
    · exact hact (.inl ()) g x
    · exact hact (.inr ()) g x
  · rintro (⟨⟩ | ⟨⟩) ξ
    · exact hmom (.inl ()) ξ
    · exact hmom (.inr ()) ξ

/-- The factors left when the right end of an algebra of two factors is glued to the factor `j`:
the left end takes the place of `j`. -/
def replaceFactor (j : β) : {a : Unit ⊕ Unit // a ≠ .inr ()} ⊕ {b // b ≠ j} ≃ β :=
  ((⟨fun _ ↦ (), fun _ ↦ ⟨.inl (), Sum.inl_ne_inr⟩, by
      rintro ⟨⟨⟩ | ⟨⟩, h⟩
      · rfl
      · exact absurd rfl h, fun _ ↦ rfl⟩ : {a : Unit ⊕ Unit // a ≠ .inr ()} ≃ Unit).sumCongr
    (Equiv.refl _)).trans ((Equiv.sumComm _ _).trans (factorLast j))

/-- The cotangent bundle glued to any factor of any algebra changes nothing. -/
theorem isGluingAlong_cotangent [Algebra.Smooth ℂ G.functions]
    {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G} (hT : T.IsCotangentAlong (Equiv.refl _))
    (X : HamiltonianAlgebra fun _ : β ↦ G) (j : β) :
    T.IsGluingAlong X X (.inr ()) j (replaceFactor j) := by
  obtain ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := isComposite_cotangent_left T.split hT
    (X.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split
  refine isGluingAlong_iff_split.2 ⟨π, h₁, h₂, h₃, ?_, h₅, ?_, h₇⟩
  · rintro ⟨⟨⟩ | ⟨⟩, h⟩
    · exact h₄ ()
    · exact absurd rfl h
  · rintro ⟨⟨⟩ | ⟨⟩, h⟩
    · exact h₆ ()
    · exact absurd rfl h

end HamiltonianAlgebra

end
