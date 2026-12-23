import Canon.KLR.Flip
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.FlipVertical
import Canon.Lemmas.KLR.Examples

/-!
# Tests for the flip of diagrams about a horizontal axis

Tests for `KLRAlgebra.psi`: it reverses products, is an involution, fixes the idempotents and
the dots, flips the crossings, takes `1_j R(ν) 1_i` to `1_i R(ν) 1_j`, preserves degrees, and
is determined by these values; it commutes with the involution `σ` that flips diagrams about a
vertical axis; on two strands of the same colour it is not the identity.
-/

namespace KLRAlgebra.FlipSanity

universe u v

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- `ψ` reverses products and fixes the unit. -/
theorem psi_antihom (x y : KLRAlgebra Q ν) :
    psi Q ν (x * y) = psi Q ν y * psi Q ν x ∧ psi Q ν 1 = 1 :=
  ⟨psi_mul Q x y, psi_one Q⟩

/-- `ψ` is an involution. -/
theorem psi_involution (x : KLRAlgebra Q ν) : psi Q ν (psi Q ν x) = x := psi_psi Q x

/-- `ψ` fixes `1_i` and the dots, and takes the crossing `τ_{a,i}` to `τ_{a,s_a(i)}`. -/
theorem psi_generators (i : Seq ν) (a : Fin (Multiset.card ν)) (b : Fin (Multiset.card ν - 1)) :
    psi Q ν (idem Q i) = idem Q i ∧ psi Q ν (dot Q a i) = dot Q a i ∧
      psi Q ν (cross Q b i) = cross Q b (i.swap b) :=
  ⟨psi_idem Q i, psi_dot Q a i, psi_cross Q b i⟩

/-- `ψ` takes `1_j R(ν) 1_i` to `1_i R(ν) 1_j`. -/
theorem psi_corner (i j : Seq ν) (x : KLRAlgebra Q ν) :
    psi Q ν (idem Q j * x * idem Q i) = idem Q i * psi Q ν x * idem Q j :=
  psi_idem_mul_mul_idem Q i j x

/-- `ψ` preserves degrees, for a symmetric form on the colours. -/
theorem psi_degree (c : I → I → ℤ) (hc : ∀ i j, c i j = c j i) (d : ℤ) (x : KLRAlgebra Q ν)
    (hx : x ∈ grading c Q ν d) : psi Q ν x ∈ grading c Q ν d :=
  psi_mem_grading Q c hc hx

/-- `ψ` is the only linear map that reverses products, fixes the unit, the `1_i` and the dots,
and flips the crossings. -/
theorem psi_unique (f : KLRAlgebra Q ν →ₗ[k] KLRAlgebra Q ν) (h1 : f 1 = 1)
    (hmul : ∀ x y, f (x * y) = f y * f x) (hi : ∀ i, f (idem Q i) = idem Q i)
    (hd : ∀ a i, f (dot Q a i) = dot Q a i)
    (hc : ∀ a i, f (cross Q a i) = cross Q a (i.swap a)) : f = psi Q ν := by
  let F : KLRAlgebra Q ν →ₐ[k] (KLRAlgebra Q ν)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (f x)
      map_one' := by rw [h1, MulOpposite.op_one]
      map_mul' := fun x y => by rw [hmul, MulOpposite.op_mul]
      map_zero' := by rw [map_zero, MulOpposite.op_zero]
      map_add' := fun x y => by rw [map_add, MulOpposite.op_add]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, MulOpposite.op_smul,
          MulOpposite.op_one, ← Algebra.algebraMap_eq_smul_one] }
  have hF : F = lift Q (flipGen Q ν) (flipGen_rel Q ν) := by
    refine hom_ext Q (fun i => ?_) (fun a i => ?_) (fun a i => ?_)
    · rw [lift_idem]; exact congrArg MulOpposite.op (hi i)
    · rw [lift_dot]; exact congrArg MulOpposite.op (hd a i)
    · rw [lift_cross]; exact congrArg MulOpposite.op (hc a i)
  refine LinearMap.ext fun x => ?_
  have := congrArg MulOpposite.unop (DFunLike.congr_fun hF x)
  exact this

/-- Flipping a diagram about a vertical axis, with the sign `-1` for each crossing of two strands
of the same colour, is an involution `σ` of `R(ν)` that commutes with `ψ`, for a matrix with
`Q j i (u, v) = Q i j (v, u)`. Here `j` is the sequence `i` read from right to left: `σ` takes
`1_i` to `1_j`, a dot on the strand `a` to a dot on the strand `a` counted from the right, and
the crossing of the strands `a`, `a + 1` to the crossing of the same two strands counted from
the right (the pair `b` with `a + b + 2 = |ν|`), with the sign `-1` if their colours agree. -/
theorem exists_involution_comm_psi
    (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j)) :
    ∃ σ : KLRAlgebra Q ν →ₐ[k] KLRAlgebra Q ν,
      (∀ i j : Seq ν, (∀ c, j c = i c.rev) →
        σ (idem Q i) = idem Q j ∧ (∀ a, σ (dot Q a i) = dot Q a.rev j) ∧
          ∀ a b : Fin (Multiset.card ν - 1), a.1 + b.1 + 2 = Multiset.card ν →
            (i (lo a) ≠ i (hi a) → σ (cross Q a i) = cross Q b j) ∧
              (i (lo a) = i (hi a) → σ (cross Q a i) = -cross Q b j)) ∧
        (∀ x, σ (σ x) = x) ∧ ∀ x, psi Q ν (σ x) = σ (psi Q ν x) := by
  refine ⟨mirror Q hQ, fun i j hj => ?_, mirror_mirror Q hQ, psi_mirror Q hQ⟩
  obtain rfl : j = i.rev := Seq.ext hj
  refine ⟨mirror_idem Q hQ i, fun a => mirror_dot Q hQ a i, fun a b hab => ?_⟩
  obtain rfl : b = revPair a := Fin.ext (by simp only [revPair]; omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mirror_cross, eqSign_of_ne h, one_smul]
  · rw [mirror_cross, eqSign_of_eq h, neg_smul, one_smul]

/-- For the ring of a graph, the ring `R(ν)` of Khovanov and Lauda, the flip about a vertical
axis with these signs is an involution `σ` that commutes with `ψ`. -/
theorem exists_involution_comm_psi_graphDatum (G : SimpleGraph I) :
    ∃ σ : KLRAlgebra (graphDatum (k := k) G) ν →ₐ[k] KLRAlgebra (graphDatum G) ν,
      (∀ i j : Seq ν, (∀ c, j c = i c.rev) →
        σ (idem (graphDatum G) i) = idem (graphDatum G) j ∧
          (∀ a, σ (dot (graphDatum G) a i) = dot (graphDatum G) a.rev j) ∧
          ∀ a b : Fin (Multiset.card ν - 1), a.1 + b.1 + 2 = Multiset.card ν →
            (i (lo a) ≠ i (hi a) → σ (cross (graphDatum G) a i) = cross (graphDatum G) b j) ∧
              (i (lo a) = i (hi a) →
                σ (cross (graphDatum G) a i) = -cross (graphDatum G) b j)) ∧
        (∀ x, σ (σ x) = x) ∧
          ∀ x, psi (graphDatum G) ν (σ x) = σ (psi (graphDatum G) ν x) :=
  exists_involution_comm_psi (graphDatum G) (graphDatum_rename_swap G)

end General

section Examples

/-- On two strands of the same colour, `ψ` fixes the idempotent `1_{ii}`. -/
theorem psi_idem_example :
    ∀ (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ) (s : Seq ({0, 0} : Multiset (Fin 1))),
      psi Q {0, 0} (idem Q s) = idem Q s :=
  fun Q s => psi_idem Q s

/-- On two strands of the same colour, `ψ` takes `x_1 τ` to `τ x_1`, which is another element:
`ψ` is not the identity. -/
theorem psi_dot_mul_cross_example :
    ∀ (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ)
      (a : Fin (Multiset.card ({0, 0} : Multiset (Fin 1)) - 1))
      (s : Seq ({0, 0} : Multiset (Fin 1))),
      psi Q {0, 0} (dot Q (lo a) s * cross Q a s) = cross Q a s * dot Q (lo a) s ∧
        cross Q a s * dot Q (lo a) s ≠ dot Q (lo a) s * cross Q a s := by
  intro Q a s
  have : Subsingleton (Seq ({0, 0} : Multiset (Fin 1))) :=
    Seq.subsingleton_of_forall_eq (forall_eq_pair 0)
  have ha : (lo a : Fin (Multiset.card ({0, 0} : Multiset (Fin 1)))).1 = 0 := by
    have h1 := a.2
    have h2 := card_pair (0 : Fin 1)
    simp only [lo_val]
    omega
  refine ⟨?_, fun h => ?_⟩
  · rw [psi_mul, psi_dot, psi_cross, Subsingleton.elim (s.swap a) s]
  · have h1 := congrArg (nilRep Q 0) h
    rw [map_mul, map_mul, nilRep_cross, nilRep_dot, if_pos ha] at h1
    have h2 := congrFun (congrFun h1 0) 0
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] at h2

end Examples

end KLRAlgebra.FlipSanity
