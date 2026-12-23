/-
Tests for the operators of the pieces of a Morse decomposition.
-/
import Canon.Bordism.SlabOperator
import Canon.Bordism.Morse.Sanity
import Canon.Lemmas.Bordism.CylinderSlicing

/-!
# Tests for `BordismB.AdaptedMorseFunction.Slicing.slabOperator`
-/

namespace BordismB

namespace SlabOperatorSanity

open scoped Manifold ContDiff TensorProduct
open morseOperator MorseSanity

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- **The operator of the cobordism is the composite of the operators of its pieces.**  The
operator of the first `i + 1` pieces of a slicing is the operator of the `i`-th piece after the
operator of the first `i` pieces; the operator of no piece is the identity, and
`BordismB.morseOperator` is the operator of all pieces. -/
theorem partialOperator_succ (s : f.Slicing oin oout) (k : Type*) (C : Type*) [CommSemiring k]
    [CommSemiring C] [Algebra k C] [Coalgebra k C] [FrobeniusAlgebra k C] (i : Fin s.slabs) :
    s.partialOperator k C i.succ =
      (s.slabOperator k C i).comp (s.partialOperator k C i.castSucc) :=
  rfl

/-- **One piece.**  For a slicing with a single piece, the operator of the cobordism is the
operator of that piece, read through the identifications of the circles of the levels `0` and
`1` with the components of the two ends. -/
theorem morseOperator_eq_slabOperator (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] (i : Fin s.slabs) (h₀ : s.count i.castSucc = p)
    (h₁ : s.count i.succ = q) :
    morseOperator s k C = (PiTensorProduct.reindex k (fun _ => C) (finCongr h₁)).toLinearMap ∘ₗ
      s.slabOperator k C i ∘ₗ
        (PiTensorProduct.reindex k (fun _ => C) (finCongr h₀)).symm.toLinearMap := by
  obtain ⟨slabs, level, hmono, h0, hlast, hreg, hex, count, circle, hinj, hrange, hc0, hcl,
    hcirc0, hcircl⟩ := s
  dsimp only at h1
  subst h1
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- In a slicing with a single piece, the lower level of the piece is the level `0`: its circles
are numbered as the components of the incoming end. -/
theorem count_castSucc_of_slabs_eq_one (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (i : Fin s.slabs) : s.count i.castSucc = p := by
  have hi : i.castSucc = 0 := by
    have := i.isLt
    exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
  rw [hi]
  exact s.count_zero

/-- In a slicing with a single piece, the upper level of the piece is the level `1`: its circles
are numbered as the components of the outgoing end. -/
theorem count_succ_of_slabs_eq_one (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (i : Fin s.slabs) : s.count i.succ = q := by
  have hi : i.succ = Fin.last s.slabs := by
    have := i.isLt
    exact Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
  rw [hi]
  exact s.count_last

/-- The operator of the single piece of a slicing on a pure tensor, in terms of the operator of
the cobordism. -/
theorem slabOperator_tprod (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] (i : Fin s.slabs) (h₀ : s.count i.castSucc = p)
    (h₁ : s.count i.succ = q) (x : Fin (s.count i.castSucc) → C) :
    s.slabOperator k C i (PiTensorProduct.tprod k x) =
      (PiTensorProduct.reindex k (fun _ => C) (finCongr h₁)).symm
        (morseOperator s k C (PiTensorProduct.tprod k fun a => x (Fin.cast h₀.symm a))) := by
  rw [morseOperator_eq_slabOperator s h1 k C i h₀ h₁]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
  rfl

/-- **A cylinder gives the identity.**  For a Morse function without critical point on the
cylinder over a closed one-manifold, with the same enumeration of the circles at both ends, the
operator of the only piece of a slicing is the identity of `C^{⊗p}`, once the circles of its two
levels are numbered as the components of the ends. -/
theorem slabOperator_cylinder {M : ClosedOrientedManifold 1} {p : ℕ}
    {o : Fin p ≃ ConnectedComponents M.carrier} {f : AdaptedMorseFunction (cylinder M)}
    (hf : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (s : f.Slicing o o)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] (i : Fin s.slabs) (h₀ : s.count i.castSucc = p)
    (h₁ : s.count i.succ = p) :
    (PiTensorProduct.reindex k (fun _ => C) (finCongr h₁)).toLinearMap ∘ₗ
      s.slabOperator k C i ∘ₗ
        (PiTensorProduct.reindex k (fun _ => C) (finCongr h₀)).symm.toLinearMap =
      LinearMap.id := by
  rw [← morseOperator_eq_slabOperator s (slabs_eq_one_of_forall_not_isCriticalPoint s hf) k C i
    h₀ h₁]
  exact morseOperator_cylinder_self hf s k C

/-- Moving the two factors of an element of `C ⊗ C` to the positions `0` and `1` of `C^{⊗2}`
commutes with renumbering the two positions. -/
theorem reindex_symm_productMap (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C]
    [Algebra k C] {n : ℕ} (h : n = 2) (t : C ⊗[k] C) :
    (PiTensorProduct.reindex k (fun _ => C) (finCongr h)).symm
        (Algebra.TensorProduct.productMap
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1) t) =
      Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => C) (Fin.cast h.symm 0))
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => C) (Fin.cast h.symm 1))
        t := by
  subst h
  simp only [finCongr_refl, PiTensorProduct.reindex_refl, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, Fin.cast_eq_self]

/-- The pattern of one cylinder beside a pair of pants, for circles numbered by any two types
with three and two elements: if the incoming circles `0` and `2` lie in one component with the
outgoing circle `1`, and the incoming circle `1` lies in another component with the outgoing
circle `0`, the operator of the pattern sends `x ⊗ y ⊗ z` to `y ⊗ x z`. -/
theorem cospan_pants_beside_cylinder (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C]
    [Algebra k C] [Coalgebra k C] {P : Type*} {m m' : ℕ} (h₀ : m = 3) (h₁ : m' = 2)
    (inc : Fin m → P) (out : Fin m' → P)
    (hjoin : inc (Fin.cast h₀.symm 0) = inc (Fin.cast h₀.symm 2))
    (hpants : out (Fin.cast h₁.symm 1) = inc (Fin.cast h₀.symm 0))
    (hcyl : out (Fin.cast h₁.symm 0) = inc (Fin.cast h₀.symm 1))
    (hne : inc (Fin.cast h₀.symm 0) ≠ inc (Fin.cast h₀.symm 1)) (x y z : C) :
    cospan k C inc out (PiTensorProduct.tprod k fun a => ![x, y, z] (Fin.cast h₀ a)) =
      PiTensorProduct.tprod k fun b => ![y, x * z] (Fin.cast h₁ b) := by
  subst h₀ h₁
  simp only [Fin.cast_eq_self] at hjoin hpants hcyl hne ⊢
  have hg : Function.Injective (![inc 0, inc 1] : Fin 2 → P) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hinc : inc = ![inc 0, inc 1] ∘ ![0, 1, 0] := by
    funext a
    fin_cases a <;> simp [hjoin]
  have hout : out = ![inc 0, inc 1] ∘ ![1, 0] := by
    funext b
    fin_cases b <;> simp [hpants, hcyl]
  rw [hinc, hout, cospan_comp_injective k C _ _ _ hg]
  exact cospan_mul_cylinder k C x y z

section Elementary

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **Birth of a circle gives the unit.**  For a Morse function on the disc with outgoing
boundary with exactly one critical point, the operator of the only piece of a slicing sends the
empty tensor to `1`. -/
theorem slabOperator_disc {f : AdaptedMorseFunction disc}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (i : Fin s.slabs) (x : Fin (s.count i.castSucc) → C) :
    s.slabOperator k C i (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun _ => 1 := by
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  rw [slabOperator_tprod s h1 k C i (count_castSucc_of_slabs_eq_one s h1 i)
    (count_succ_of_slabs_eq_one s h1 i), morseOperator_disc k C hf s,
    PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]

/-- **Death of a circle gives the trace.**  For a Morse function on the disc with incoming
boundary with exactly one critical point, the operator of the only piece of a slicing is the
counit `ε` of `C`, applied to the entry of the only circle. -/
theorem slabOperator_cap {f : AdaptedMorseFunction cap}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 1 ≃ ConnectedComponents circle.carrier}
    {oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    (s : f.Slicing oin oout) (i : Fin s.slabs) (x : Fin (s.count i.castSucc) → C) :
    s.slabOperator k C i (PiTensorProduct.tprod k x) =
      Coalgebra.counit (R := k) (∏ a, x a) • PiTensorProduct.tprod k fun _ => 1 := by
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  have h₀ := count_castSucc_of_slabs_eq_one s h1 i
  have h₁ := count_succ_of_slabs_eq_one s h1 i
  have hprod : ∏ a, x a = x (Fin.cast h₀.symm 0) := by
    rw [← Fintype.prod_equiv (finCongr h₀.symm) (fun a => x (Fin.cast h₀.symm a)) x
      (fun _ => rfl), Fin.prod_univ_one]
  have : IsEmpty (Fin (s.count i.succ)) := by rw [h₁]; infer_instance
  rw [slabOperator_tprod s h1 k C i h₀ h₁, morseOperator_cap k C hf s, map_smul,
    PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod, hprod]
  exact congrArg _ (congrArg _ (funext fun b => isEmptyElim b))

/-- **Joining two circles gives the product.**  For a Morse function on the pair of pants with
two incoming circles and one outgoing circle with exactly one critical point, the operator of
the only piece of a slicing multiplies the entries of the two incoming circles. -/
theorem slabOperator_pants {f : AdaptedMorseFunction pants}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (i : Fin s.slabs) (x : Fin (s.count i.castSucc) → C) :
    s.slabOperator k C i (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun _ => ∏ a, x a := by
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  have h₀ := count_castSucc_of_slabs_eq_one s h1 i
  have h₁ := count_succ_of_slabs_eq_one s h1 i
  have hprod : ∏ a, x a = x (Fin.cast h₀.symm 0) * x (Fin.cast h₀.symm 1) := by
    rw [← Fintype.prod_equiv (finCongr h₀.symm) (fun a => x (Fin.cast h₀.symm a)) x
      (fun _ => rfl), Fin.prod_univ_two]
  rw [slabOperator_tprod s h1 k C i h₀ h₁, morseOperator_pants k C hf s,
    PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod, hprod]

/-- **Splitting a circle gives the coproduct.**  For a Morse function on the pair of pants with
one incoming circle and two outgoing circles with exactly one critical point, the operator of
the only piece of a slicing is the coproduct `φ ↦ ∑ φ φⱼ ⊗ φʲ` of the Frobenius algebra, its
first tensor factor at the first of the two outgoing circles. -/
theorem slabOperator_copants {f : AdaptedMorseFunction copants}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 1 ≃ ConnectedComponents circle.carrier}
    {oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier} (s : f.Slicing oin oout)
    (i : Fin s.slabs) (h₁ : s.count i.succ = 2) (x : Fin (s.count i.castSucc) → C) :
    s.slabOperator k C i (PiTensorProduct.tprod k x) =
      Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (s.count i.succ) => C)
          (Fin.cast h₁.symm 0))
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (s.count i.succ) => C)
          (Fin.cast h₁.symm 1))
        (Coalgebra.comul (R := k) (∏ a, x a)) := by
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  have h₀ := count_castSucc_of_slabs_eq_one s h1 i
  have hprod : ∏ a, x a = x (Fin.cast h₀.symm 0) := by
    rw [← Fintype.prod_equiv (finCongr h₀.symm) (fun a => x (Fin.cast h₀.symm a)) x
      (fun _ => rfl), Fin.prod_univ_one]
  rw [slabOperator_tprod s h1 k C i h₀ h₁, morseOperator_copants k C hf s,
    reindex_symm_productMap k C h₁, hprod]

/-- **One cylinder beside a pair of pants.**  Let a piece have three incoming and two outgoing
circles, and suppose that the incoming circles `0` and `2` lie in one component of the piece
together with the outgoing circle `1`, and that the incoming circle `1` lies in another component
together with the outgoing circle `0`.  Then the operator of the piece sends `x ⊗ y ⊗ z` to
`y ⊗ x z`: the product on the pair of pants and the identity on the cylinder, each placed at the
factors of its circles. -/
theorem slabOperator_pants_beside_cylinder {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
    {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout) (i : Fin s.slabs)
    (h₀ : s.count i.castSucc = 3) (h₁ : s.count i.succ = 2)
    (hjoin : s.incoming i (Fin.cast h₀.symm 0) = s.incoming i (Fin.cast h₀.symm 2))
    (hpants : s.outgoing i (Fin.cast h₁.symm 1) = s.incoming i (Fin.cast h₀.symm 0))
    (hcyl : s.outgoing i (Fin.cast h₁.symm 0) = s.incoming i (Fin.cast h₀.symm 1))
    (hne : s.incoming i (Fin.cast h₀.symm 0) ≠ s.incoming i (Fin.cast h₀.symm 1)) (x y z : C) :
    s.slabOperator k C i (PiTensorProduct.tprod k fun a => ![x, y, z] (Fin.cast h₀ a)) =
      PiTensorProduct.tprod k fun b => ![y, x * z] (Fin.cast h₁ b) :=
  cospan_pants_beside_cylinder k C h₀ h₁ (s.incoming i) (s.outgoing i) hjoin hpants hcyl hne
    x y z

/-- **The four kinds of pieces, on the unit tensor.**  Let the Morse function have a critical
point, and let `C` be a Frobenius algebra whose copairing is `c • 1 ⊗ 1`.  Every piece of every
slicing contains a critical point, of some index `j`, strictly between its two levels, and its
operator acts on the tensor `1 ⊗ ⋯ ⊗ 1` according to its kind: a piece where a circle is born
(`j = 0`, one circle more) or where two circles join (`j = 1`, one circle less) keeps the unit
tensor, a piece where a circle dies (`j = 2`, one circle less) multiplies it by the trace `ε 1`,
and a piece where a circle splits (`j = 1`, one circle more) multiplies it by `c`.  The cylinders
beside the disc or the pair of pants contribute nothing. -/
theorem slabOperator_tprod_one {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
    {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)
    (hcrit : ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) (i : Fin s.slabs)
    {c : k} (hc : Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C))) :
    ∃ j : ℕ,
      (∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Set.Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j) ∧
      ((j = 0 ∧ s.count i.succ = s.count i.castSucc + 1 ∧
          s.slabOperator k C i (PiTensorProduct.tprod k fun _ => 1) =
            PiTensorProduct.tprod k fun _ => 1) ∨
        (j = 2 ∧ s.count i.succ + 1 = s.count i.castSucc ∧
          s.slabOperator k C i (PiTensorProduct.tprod k fun _ => 1) =
            Coalgebra.counit (R := k) (1 : C) • PiTensorProduct.tprod k fun _ => 1) ∨
        (j = 1 ∧ s.count i.succ + 1 = s.count i.castSucc ∧
          s.slabOperator k C i (PiTensorProduct.tprod k fun _ => 1) =
            PiTensorProduct.tprod k fun _ => 1) ∨
        (j = 1 ∧ s.count i.succ = s.count i.castSucc + 1 ∧
          s.slabOperator k C i (PiTensorProduct.tprod k fun _ => 1) =
            c • PiTensorProduct.tprod k fun _ => 1)) := by
  obtain ⟨j, hj, hkind⟩ := s.exists_morseIndex_slab hcrit i
  have hval : s.slabOperator k C i (PiTensorProduct.tprod k fun _ => 1) =
      (Coalgebra.counit (R := k) (1 : C) ^ s.closedCount i * c ^ s.splitCount i) •
        PiTensorProduct.tprod k fun _ => 1 :=
    s.cospan_incoming_outgoing_tprod_one k C i hc
  refine ⟨j, (hj j).2 rfl, ?_⟩
  rcases hkind with ⟨h0, hcount, hcl, hsp⟩ | ⟨h2, hcount, hcl, hsp⟩ | ⟨h1, hcount, hcl, hsp⟩ |
    ⟨h1, hcount, hcl, hsp⟩
  · exact Or.inl ⟨h0, hcount, by rw [hval, hcl, hsp, pow_zero, pow_zero, mul_one, one_smul]⟩
  · exact Or.inr (Or.inl ⟨h2, hcount, by rw [hval, hcl, hsp, pow_one, pow_zero, mul_one]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hcount, by
      rw [hval, hcl, hsp, pow_zero, pow_zero, mul_one, one_smul]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, hcount, by rw [hval, hcl, hsp, pow_zero, pow_one, one_mul]⟩))

end Elementary

section BirthMerge

open ClosedOrientedManifold

/-- **A birth beside a cylinder: the components of the piece, not of the cobordism.**  The
cylinder over the circle, its incoming end read through `∅ ⊔ S¹ ≃ S¹`, is connected
(`MorseSanity.connectedSpace_birth_merge`).  It has a Morse function such that the first piece of
every slicing has two circles on its upper level: a circle is born beside the cylinder over the
incoming circle.  The operator of this piece keeps the unit tensor, for every Frobenius algebra
whose copairing is `c • 1 ⊗ 1`, whatever `c` is: the new circle and the cylinder lie in different
components of the piece, although in one component of the cobordism, so no copairing appears. -/
theorem exists_slabOperator_birth_beside_cylinder :
    ∃ f : AdaptedMorseFunction ((cylinder circle).relabelIn (emptySum circle)
        (preserves_emptySum circle)),
      ∀ (oin : Fin 1 ≃ ConnectedComponents ((ClosedOrientedManifold.empty 1).sum circle).carrier)
        (oout : Fin 1 ≃ ConnectedComponents circle.carrier),
        Nonempty (f.Slicing oin oout) ∧ ∀ (s : f.Slicing oin oout) (i : Fin s.slabs),
          (i : ℕ) = 0 → s.count i.succ = 2 ∧
            ∀ (k : Type) (C : Type) [CommSemiring k] [CommSemiring C] [Algebra k C]
              [Coalgebra k C] [FrobeniusAlgebra k C] (c : k),
              Coalgebra.comul (R := k) (1 : C) = c • ((1 : C) ⊗ₜ[k] (1 : C)) →
              s.slabOperator k C i (PiTensorProduct.tprod k fun _ => 1) =
                PiTensorProduct.tprod k fun _ => 1 := by
  let _ : Coalgebra ℚ (Unit → ℚ) := Frobenius.Diagonal.coalgebra fun _ => 1
  have : FrobeniusAlgebra ℚ (Unit → ℚ) := Frobenius.Diagonal.frobeniusAlgebra fun _ => 1
  obtain ⟨f, p, q, hcrit, hFp, hFq, hi0, -, H⟩ :=
    exists_adaptedMorseFunction_birth_merge ℚ (Unit → ℚ)
  refine ⟨f, fun oin oout => ⟨(H oin oout).1, fun s i hi => ?_⟩⟩
  obtain ⟨-, h0, -⟩ := (H oin oout).2 s
  obtain ⟨-, hcount, -⟩ := h0 i hi
  refine ⟨hcount, fun k C _ _ _ _ _ c hc => ?_⟩
  have hpc : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun p := (hcrit p).2 (Or.inl rfl)
  have hpi : p ∈ s.slab i :=
    ((slabs_eq_two_of_isCriticalPoint_iff s hcrit (by rw [hFp, hFq]; norm_num)).2 i).1 hi
  obtain ⟨j, ⟨x, hx, hxI, hxj⟩, hkind⟩ :=
    slabOperator_tprod_one k C s ⟨p, f.nondegenerate p hpc⟩ i hc
  obtain rfl : x = p := (existsUnique_isCriticalPoint_slab s ⟨p, hpc⟩ i).unique
    ⟨hx, Set.Ioo_subset_Icc_self hxI⟩ ⟨hpc, hpi⟩
  rw [hi0] at hxj
  rcases hkind with ⟨-, -, h⟩ | ⟨h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h
  · omega
  · omega
  · omega

end BirthMerge

section Built

/-- **A cylinder, built.**  The cylinder over a closed one-manifold with `p` circles has a Morse
function, the height, and a slicing of it with a piece whose two levels have `p` circles each and
whose operator is the identity of `C^{⊗p}`, for every Frobenius algebra `C`. -/
theorem exists_slabOperator_cylinder {M : ClosedOrientedManifold 1} {p : ℕ}
    (o : Fin p ≃ ConnectedComponents M.carrier) :
    ∃ (f : AdaptedMorseFunction (cylinder M)) (s : f.Slicing o o) (i : Fin s.slabs)
      (h₀ : s.count i.castSucc = p) (h₁ : s.count i.succ = p),
      ∀ (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
        [FrobeniusAlgebra k C],
        (PiTensorProduct.reindex k (fun _ => C) (finCongr h₁)).toLinearMap ∘ₗ
          s.slabOperator k C i ∘ₗ
            (PiTensorProduct.reindex k (fun _ => C) (finCongr h₀)).symm.toLinearMap =
          LinearMap.id := by
  obtain ⟨s⟩ := (cylinderMorse M).nonempty_slicing o o
  have hf := not_isCriticalPoint_cylinderMorse M
  have h1 := slabs_eq_one_of_forall_not_isCriticalPoint s hf
  let i : Fin s.slabs := ⟨0, by rw [h1]; exact Nat.one_pos⟩
  exact ⟨cylinderMorse M, s, i, count_castSucc_of_slabs_eq_one s h1 i,
    count_succ_of_slabs_eq_one s h1 i, fun k C _ _ _ _ _ => slabOperator_cylinder hf s k C i _ _⟩

/-- **A birth, built.**  The disc with outgoing boundary has a Morse function and a slicing of it
with a single piece, from no circle to one circle, whose operator sends the empty tensor to the
unit `1` of `C`, for every Frobenius algebra `C`. -/
theorem exists_slabOperator_disc
    (oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) :
    ∃ (f : AdaptedMorseFunction disc) (s : f.Slicing oin oout), s.slabs = 1 ∧
      ∀ i : Fin s.slabs, s.count i.castSucc = 0 ∧ s.count i.succ = 1 ∧
        ∀ (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C]
          [Coalgebra k C] [FrobeniusAlgebra k C] (x : Fin (s.count i.castSucc) → C),
          s.slabOperator k C i (PiTensorProduct.tprod k x) =
            PiTensorProduct.tprod k fun _ => 1 := by
  obtain ⟨f, hf, ⟨s⟩⟩ := exists_adaptedMorseFunction_disc oin oout
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  exact ⟨f, s, h1, fun i => ⟨count_castSucc_of_slabs_eq_one s h1 i,
    count_succ_of_slabs_eq_one s h1 i, fun k C _ _ _ _ _ x => slabOperator_disc k C hf s i x⟩⟩

/-- **A death, built.**  The disc with incoming boundary has a Morse function and a slicing of it
with a single piece, from one circle to no circle, whose operator is the trace `ε` of `C` on the
entry of the circle, for every Frobenius algebra `C`. -/
theorem exists_slabOperator_cap
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :
    ∃ (f : AdaptedMorseFunction cap) (s : f.Slicing oin oout), s.slabs = 1 ∧
      ∀ i : Fin s.slabs, s.count i.castSucc = 1 ∧ s.count i.succ = 0 ∧
        ∀ (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C]
          [Coalgebra k C] [FrobeniusAlgebra k C] (x : Fin (s.count i.castSucc) → C),
          s.slabOperator k C i (PiTensorProduct.tprod k x) =
            Coalgebra.counit (R := k) (∏ a, x a) • PiTensorProduct.tprod k fun _ => 1 := by
  obtain ⟨f, hf, ⟨s⟩⟩ := exists_adaptedMorseFunction_cap oin oout
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  exact ⟨f, s, h1, fun i => ⟨count_castSucc_of_slabs_eq_one s h1 i,
    count_succ_of_slabs_eq_one s h1 i, fun k C _ _ _ _ _ x => slabOperator_cap k C hf s i x⟩⟩

/-- **A saddle that joins two circles, built.**  The pair of pants with two incoming circles has
a Morse function and a slicing of it with a single piece, from two circles to one, whose operator
multiplies the entries of the two incoming circles, for every Frobenius algebra `C`. -/
theorem exists_slabOperator_pants
    (oin : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) :
    ∃ (f : AdaptedMorseFunction pants) (s : f.Slicing oin oout), s.slabs = 1 ∧
      ∀ i : Fin s.slabs, s.count i.castSucc = 2 ∧ s.count i.succ = 1 ∧
        ∀ (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C]
          [Coalgebra k C] [FrobeniusAlgebra k C] (x : Fin (s.count i.castSucc) → C),
          s.slabOperator k C i (PiTensorProduct.tprod k x) =
            PiTensorProduct.tprod k fun _ => ∏ a, x a := by
  obtain ⟨f, c, hcrit, -, -, -, ⟨s⟩⟩ := exists_adaptedMorseFunction_pants oin oout
  have hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x :=
    ⟨c, (hcrit c).2 rfl, fun y hy => (hcrit y).1 hy⟩
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  exact ⟨f, s, h1, fun i => ⟨count_castSucc_of_slabs_eq_one s h1 i,
    count_succ_of_slabs_eq_one s h1 i, fun k C _ _ _ _ _ x => slabOperator_pants k C hf s i x⟩⟩

/-- **A saddle that splits a circle, built.**  The pair of pants with two outgoing circles has a
Morse function and a slicing of it with a single piece, from one circle to two, whose operator is
the coproduct `φ ↦ ∑ φ φⱼ ⊗ φʲ` of `C`, its first tensor factor at the first of the two outgoing
circles, for every Frobenius algebra `C`. -/
theorem exists_slabOperator_copants
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier) :
    ∃ (f : AdaptedMorseFunction copants) (s : f.Slicing oin oout), s.slabs = 1 ∧
      ∀ i : Fin s.slabs, s.count i.castSucc = 1 ∧ ∃ h₁ : s.count i.succ = 2,
        ∀ (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C]
          [Coalgebra k C] [FrobeniusAlgebra k C] (x : Fin (s.count i.castSucc) → C),
          s.slabOperator k C i (PiTensorProduct.tprod k x) =
            Algebra.TensorProduct.productMap
              (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (s.count i.succ) => C)
                (Fin.cast h₁.symm 0))
              (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (s.count i.succ) => C)
                (Fin.cast h₁.symm 1))
              (Coalgebra.comul (R := k) (∏ a, x a)) := by
  obtain ⟨f, c, hcrit, -, -, -, ⟨s⟩⟩ := exists_adaptedMorseFunction_copants oin oout
  have hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x :=
    ⟨c, (hcrit c).2 rfl, fun y hy => (hcrit y).1 hy⟩
  have h1 := slabs_eq_one_of_existsUnique_isCriticalPoint s hf
  exact ⟨f, s, h1, fun i => ⟨count_castSucc_of_slabs_eq_one s h1 i,
    count_succ_of_slabs_eq_one s h1 i, fun k C _ _ _ _ _ x =>
      slabOperator_copants k C hf s i (count_succ_of_slabs_eq_one s h1 i) x⟩⟩

end Built

end SlabOperatorSanity

end BordismB
