import Canon.KacMoody.EnvelopingIdempotented
import Canon.Lemmas.KacMoody.Enveloping

/-!
# Tests for the integral idempotented enveloping algebra

Tests for `KacMoody.U1.Hom`, `KacMoody.U1.comp`, `KacMoody.U1.one` and `KacMoody.U1.divWord`:
the laws of a category, the products of divided powers and their rules, the relations between
the generators, the evaluation maps given by weight representations, the trivial representation
at the weight `0`, the case of `sl₂` (weights `ℤ`, simple root `2`, simple coroot the
identity), where the two composites of `e` and `f` at a weight other than `0` differ, and type `C₂`,
whose Cartan matrix is not symmetric.
-/

namespace KacMoody.EnvelopingIdempotentedTest

open QuantumGroup.Udot (wtDiv)

variable {I : Type*} {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ)

/-! ### The laws of a category -/

/-- The identity is a left unit. -/
theorem one_comp (lam mu : X) (x : U1.Hom α h lam mu) :
    U1.comp α h lam mu mu (U1.one α h mu) x = x :=
  U1.one_comp α h lam mu x

/-- The identity is a right unit. -/
theorem comp_one (lam mu : X) (x : U1.Hom α h lam mu) :
    U1.comp α h lam lam mu x (U1.one α h lam) = x :=
  U1.comp_one α h lam mu x

/-- The composition is associative. -/
theorem comp_assoc (lam mu nu ξ : X) (x : U1.Hom α h nu ξ) (y : U1.Hom α h mu nu)
    (z : U1.Hom α h lam mu) :
    U1.comp α h lam mu ξ (U1.comp α h mu nu ξ x y) z =
      U1.comp α h lam nu ξ x (U1.comp α h lam mu nu y z) :=
  U1.comp_assoc α h lam mu nu ξ x y z

/-! ### Products of divided powers -/

/-- The composition of two products of divided powers is the product of divided powers of the
concatenated sequence. -/
theorem comp_divWord (lam mu nu : X) (u v : List (ℤˣ × I × ℕ)) (hu : mu + wtDiv α u = nu)
    (hv : lam + wtDiv α v = mu) (huv : lam + wtDiv α (u ++ v) = nu) :
    U1.comp α h lam mu nu (U1.divWord α h u mu nu hu) (U1.divWord α h v lam mu hv) =
      U1.divWord α h (u ++ v) lam nu huv :=
  U1.comp_divWord α h lam mu nu u v hu hv huv

/-- The empty product of divided powers is the identity. -/
theorem divWord_nil (lam : X) (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    U1.divWord α h [] lam lam hw = U1.one α h lam :=
  U1.divWord_nil α h lam hw

/-- The products of divided powers generate the group of morphisms. -/
theorem closure_divWord (lam mu : X) :
    AddSubgroup.closure {x : U1.Hom α h lam mu | ∃ (w : List (ℤˣ × I × ℕ))
      (hw : lam + wtDiv α w = mu), x = U1.divWord α h w lam mu hw} = ⊤ :=
  U1.closure_divWord α h lam mu

/-- There are no morphisms other than zero between two weights whose difference is not the
weight of a signed sequence. -/
theorem subsingleton_hom (lam mu : X)
    (hne : ∀ w : List (ℤˣ × I × ℕ), lam + wtDiv α w ≠ mu) : Subsingleton (U1.Hom α h lam mu) := by
  have h1 : {x : U1.Hom α h lam mu | ∃ (w : List (ℤˣ × I × ℕ))
      (hw : lam + wtDiv α w = mu), x = U1.divWord α h w lam mu hw} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨w, hw, _⟩ => hne w hw
  have h2 := U1.closure_divWord α h lam mu
  rw [h1, AddSubgroup.closure_empty] at h2
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : AddSubgroup (U1.Hom α h lam mu)) := h2 ▸ AddSubgroup.mem_top x
  have hy : y ∈ (⊥ : AddSubgroup (U1.Hom α h lam mu)) := h2 ▸ AddSubgroup.mem_top y
  rw [AddSubgroup.mem_bot] at hx hy
  rw [hx, hy]

/-- A letter with exponent `0` may be dropped from a product of divided powers. -/
theorem divWord_cons_zero (e : ℤˣ) (i : I) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + wtDiv α ((e, i, 0) :: w) = mu) (hw' : lam + wtDiv α w = mu) :
    U1.divWord α h ((e, i, 0) :: w) lam mu hw = U1.divWord α h w lam mu hw' :=
  U1.divWord_cons_zero α h e i w lam mu hw hw'

/-- The divided power `x_i^(r) 1_λ` times `r!` is the power `x_i ^ r 1_λ`. -/
theorem factorial_smul_divWord (e : ℤˣ) (i : I) (r : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, r)] = mu)
    (hw' : lam + wtDiv α (List.replicate r (e, i, 1)) = mu) :
    (r.factorial : ℤ) • U1.divWord α h [(e, i, r)] lam mu hw =
      U1.divWord α h (List.replicate r (e, i, 1)) lam mu hw' :=
  U1.factorial_smul_divWord α h e i r lam mu hw hw'

/-- The product of two divided powers of a generator:
`x_i^(r) x_i^(s) 1_λ = (r + s choose r) x_i^(r + s) 1_λ`. -/
theorem divWord_mul_divWord (e : ℤˣ) (i : I) (r s : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, r), (e, i, s)] = mu)
    (hw' : lam + wtDiv α [(e, i, r + s)] = mu) :
    U1.divWord α h [(e, i, r), (e, i, s)] lam mu hw =
      ((r + s).choose r : ℤ) • U1.divWord α h [(e, i, r + s)] lam mu hw' :=
  U1.divWord_mul_divWord α h e i r s lam mu hw hw'

/-- The composite of two divided powers of a generator:
`x_i^(r) 1_μ ∘ x_i^(s) 1_λ = (r + s choose r) x_i^(r + s) 1_λ`. -/
theorem comp_divWord_same (e : ℤˣ) (i : I) (r s : ℕ) (lam mu nu : X)
    (hs : lam + wtDiv α [(e, i, s)] = mu) (hr : mu + wtDiv α [(e, i, r)] = nu)
    (hrs : lam + wtDiv α [(e, i, r + s)] = nu) :
    U1.comp α h lam mu nu (U1.divWord α h [(e, i, r)] mu nu hr)
        (U1.divWord α h [(e, i, s)] lam mu hs) =
      ((r + s).choose r : ℤ) • U1.divWord α h [(e, i, r + s)] lam nu hrs := by
  have huv : lam + wtDiv α ([(e, i, r)] ++ [(e, i, s)]) = nu := by
    rw [U1.wtDiv_append, add_comm (wtDiv α _), ← add_assoc, hs, hr]
  rw [U1.comp_divWord α h lam mu nu _ _ hr hs huv]
  exact U1.divWord_mul_divWord α h e i r s lam nu huv hrs

/-! ### The relations -/

/-- The relation `(e_i f_i - f_i e_i) 1_λ = ⟨h_i, λ⟩ 1_λ`. -/
theorem commutator_relation (i : I) (lam : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), (-1, i, 1)] = lam)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), i, 1), (1, i, 1)] = lam) :
    U1.divWord α h [(1, i, 1), (-1, i, 1)] lam lam hw -
        U1.divWord α h [(-1, i, 1), (1, i, 1)] lam lam hw' = h i lam • U1.one α h lam :=
  U1.commutator_relation α h i lam hw hw'

/-- The relation `(e_i f_i - f_i e_i) x = ⟨h_i, μ⟩ x` for every morphism `x` with target `μ`:
the scalar is the value of the coroot on the left weight. -/
theorem commutator_comp (i : I) (lam mu : X) (x : U1.Hom α h lam mu)
    (hw : mu + wtDiv α [((1 : ℤˣ), i, 1), (-1, i, 1)] = mu)
    (hw' : mu + wtDiv α [((-1 : ℤˣ), i, 1), (1, i, 1)] = mu) :
    U1.comp α h lam mu mu (U1.divWord α h [(1, i, 1), (-1, i, 1)] mu mu hw -
        U1.divWord α h [(-1, i, 1), (1, i, 1)] mu mu hw') x = h i mu • x := by
  rw [U1.commutator_relation, map_zsmul, AddMonoidHom.smul_apply, U1.one_comp]

/-- The relation `e_i f_j 1_λ = f_j e_i 1_λ` for `i ≠ j`. -/
theorem commutator_relation_of_ne {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), (-1, j, 1)] = mu)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), j, 1), (1, i, 1)] = mu) :
    U1.divWord α h [(1, i, 1), (-1, j, 1)] lam mu hw =
      U1.divWord α h [(-1, j, 1), (1, i, 1)] lam mu hw' :=
  U1.commutator_relation_of_ne α h hij lam mu hw hw'

/-- The relation `e_i 1_μ ∘ f_i 1_λ - f_i 1_ν ∘ e_i 1_λ = ⟨h_i, λ⟩ 1_λ` between the composites of
the generating morphisms, where `μ = λ - α_i` and `ν = λ + α_i`. -/
theorem comp_sub_comp (i : I) (lam mu nu : X)
    (hf : lam + wtDiv α [((-1 : ℤˣ), i, 1)] = mu) (he : mu + wtDiv α [((1 : ℤˣ), i, 1)] = lam)
    (he' : lam + wtDiv α [((1 : ℤˣ), i, 1)] = nu) (hf' : nu + wtDiv α [((-1 : ℤˣ), i, 1)] = lam) :
    U1.comp α h lam mu lam (U1.divWord α h [(1, i, 1)] mu lam he)
        (U1.divWord α h [(-1, i, 1)] lam mu hf) -
      U1.comp α h lam nu lam (U1.divWord α h [(-1, i, 1)] nu lam hf')
        (U1.divWord α h [(1, i, 1)] lam nu he') = h i lam • U1.one α h lam := by
  have h1 : lam + wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), i, 1)]) = lam := by
    rw [U1.wtDiv_append, add_comm (wtDiv α _), ← add_assoc, hf, he]
  have h2 : lam + wtDiv α ([((-1 : ℤˣ), i, 1)] ++ [((1 : ℤˣ), i, 1)]) = lam := by
    rw [U1.wtDiv_append, add_comm (wtDiv α _), ← add_assoc, he', hf']
  rw [U1.comp_divWord α h lam mu lam _ _ he hf h1, U1.comp_divWord α h lam nu lam _ _ hf' he' h2]
  exact U1.commutator_relation α h i lam h1 h2

/-- The relation `e_i 1_μ ∘ f_j 1_λ = f_j 1_ν ∘ e_i 1_λ` for `i ≠ j` between the composites of
the generating morphisms. -/
theorem comp_eq_comp_of_ne {i j : I} (hij : i ≠ j) (lam mu nu ξ : X)
    (hf : lam + wtDiv α [((-1 : ℤˣ), j, 1)] = mu) (he : mu + wtDiv α [((1 : ℤˣ), i, 1)] = ξ)
    (he' : lam + wtDiv α [((1 : ℤˣ), i, 1)] = nu) (hf' : nu + wtDiv α [((-1 : ℤˣ), j, 1)] = ξ) :
    U1.comp α h lam mu ξ (U1.divWord α h [(1, i, 1)] mu ξ he)
        (U1.divWord α h [(-1, j, 1)] lam mu hf) =
      U1.comp α h lam nu ξ (U1.divWord α h [(-1, j, 1)] nu ξ hf')
        (U1.divWord α h [(1, i, 1)] lam nu he') := by
  have h1 : lam + wtDiv α ([((1 : ℤˣ), i, 1)] ++ [((-1 : ℤˣ), j, 1)]) = ξ := by
    rw [U1.wtDiv_append, add_comm (wtDiv α _), ← add_assoc, hf, he]
  have h2 : lam + wtDiv α ([((-1 : ℤˣ), j, 1)] ++ [((1 : ℤˣ), i, 1)]) = ξ := by
    rw [U1.wtDiv_append, add_comm (wtDiv α _), ← add_assoc, he', hf']
  rw [U1.comp_divWord α h lam mu ξ _ _ he hf h1, U1.comp_divWord α h lam nu ξ _ _ hf' he' h2]
  exact U1.commutator_relation_of_ne α h hij lam ξ h1 h2

/-- The Serre relation for `h i (α j) = 0`: the generators `x_i` and `x_j` commute, among the
`e`s (`ε = 1`) and among the `f`s (`ε = -1`). -/
theorem serre_relation_zero (e : ℤˣ) {i j : I} (hij : i ≠ j) (ha : h i (α j) = 0) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, 1), (e, j, 1)] = mu)
    (hw' : lam + wtDiv α [(e, j, 1), (e, i, 1)] = mu) :
    U1.divWord α h [(e, i, 1), (e, j, 1)] lam mu hw =
      U1.divWord α h [(e, j, 1), (e, i, 1)] lam mu hw' :=
  U1.serre_relation_zero α h e hij ha lam mu hw hw'

/-- The Serre relation for `h i (α j) = -1`, in divided powers:
`x_i^(2) x_j 1_λ - x_i x_j x_i 1_λ + x_j x_i^(2) 1_λ = 0`. -/
theorem serre_relation_neg_one (e : ℤˣ) {i j : I} (hij : i ≠ j) (ha : h i (α j) = -1)
    (lam mu : X) (hw : lam + wtDiv α [(e, i, 2), (e, j, 1)] = mu)
    (hw' : lam + wtDiv α [(e, i, 1), (e, j, 1), (e, i, 1)] = mu)
    (hw'' : lam + wtDiv α [(e, j, 1), (e, i, 2)] = mu) :
    U1.divWord α h [(e, i, 2), (e, j, 1)] lam mu hw -
        U1.divWord α h [(e, i, 1), (e, j, 1), (e, i, 1)] lam mu hw' +
        U1.divWord α h [(e, j, 1), (e, i, 2)] lam mu hw'' = 0 :=
  U1.serre_relation_neg_one α h e hij ha lam mu hw hw' hw''

/-- The Serre relation in divided powers, for every value of `h i (α j)`:
`∑_{r + s = 1 - a_ij} (-1) ^ r x_i^(r) x_j x_i^(s) 1_λ = 0`, among the `e`s (`ε = 1`) and among
the `f`s (`ε = -1`), where `1 - a_ij` is `(-h i (α j)).toNat + 1`; the sum runs over the pairs
`(r, s)` of the antidiagonal, each with the proof that its word has weight `mu - lam`. -/
theorem serre_relation (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : ∀ p ∈ Finset.antidiagonal ((-h i (α j)).toNat + 1),
      lam + wtDiv α [(e, i, p.1), (e, j, 1), (e, i, p.2)] = mu) :
    ∑ p ∈ (Finset.antidiagonal ((-h i (α j)).toNat + 1)).attach,
      (-1 : ℤ) ^ p.1.1 • U1.divWord α h [(e, i, p.1.1), (e, j, 1), (e, i, p.1.2)] lam mu
        (hw p.1 p.2) = 0 :=
  U1.serre_relation α h e hij lam mu hw

/-! ### Weight representations -/

/-- Weight representations give evaluation maps.  Let operators `E i`, `F i` on a vector space
over `ℚ` with a family of subspaces `V μ` satisfy: `E i` maps `V μ` to `V (μ + α i)`, `F i` maps
`V μ` to `V (μ - α i)`, on `V μ` the commutator of `E i` and `F i` is `⟨h_i, μ⟩`, `E i` and `F j`
commute for `i ≠ j`, and the Serre sums in the `E`s and in the `F`s vanish.  Then for every
vector `v` of `V lam` there is an additive map from the morphisms `lam → mu` to the vector
space that sends every product of divided powers to the product of the divided powers
`x ^ a / a!` of the operators, applied to `v`. -/
theorem exists_eval {M : Type*} [AddCommGroup M] [Module ℚ M] (E F : I → Module.End ℚ M)
    (V : X → Submodule ℚ M)
    (hE : ∀ i μ, ∀ v ∈ V μ, E i v ∈ V (μ + α i))
    (hF : ∀ i μ, ∀ v ∈ V μ, F i v ∈ V (μ - α i))
    (hEF : ∀ i μ, ∀ v ∈ V μ, E i (F i v) - F i (E i v) = (h i μ : ℚ) • v)
    (hEF' : ∀ i j, i ≠ j → ∀ μ, ∀ v ∈ V μ, E i (F j v) = F j (E i v))
    (hSE : ∀ i j, i ≠ j → ∀ μ, ∀ v ∈ V μ,
      serreSum (E i) (E j) ((-h i (α j)).toNat + 1) v = 0)
    (hSF : ∀ i j, i ≠ j → ∀ μ, ∀ v ∈ V μ,
      serreSum (F i) (F j) ((-h i (α j)).toNat + 1) v = 0)
    (lam mu : X) (v : M) (hv : v ∈ V lam) :
    ∃ ev : U1.Hom α h lam mu →+ M, ∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + wtDiv α w = mu),
      ev (U1.divWord α h w lam mu hw) =
        (w.map fun s => (s.2.2.factorial : ℚ)⁻¹ •
          (if s.1 = 1 then E s.2.1 else F s.2.1) ^ s.2.2).prod v :=
  U1.exists_eval E F V hE hF hEF hEF' hSE hSF lam mu v hv

/-! ### The weight `0` -/

/-- The identity of the weight `0` is not zero. -/
theorem one_zero_ne_zero : U1.one α h 0 ≠ 0 :=
  U1.one_zero_ne_zero α h

/-- The identity of the weight `0` is not twice a morphism: half of it does not lie in the
integral form. -/
theorem two_zsmul_ne_one_zero (x : U1.Hom α h 0 0) : (2 : ℤ) • x ≠ U1.one α h 0 :=
  U1.two_zsmul_ne_one_zero α h x

/-! ### The case of `sl₂` -/

/-- For `sl₂` the identities are not zero. -/
theorem sl2_one_ne_zero (lam : ℤ) :
    U1.one (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam ≠ 0 :=
  U1.sl2_one_ne_zero lam

/-- For `sl₂` the divided powers `e^(n) 1_λ` are not zero. -/
theorem sl2_divWord_E_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), n)] = mu) :
    U1.divWord (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, (), n)] lam mu hw ≠ 0 :=
  U1.sl2_divWord_E_ne_zero n lam mu hw

/-- For `sl₂` the divided powers `f^(n) 1_λ` are not zero. -/
theorem sl2_divWord_F_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), n)] = mu) :
    U1.divWord (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, (), n)] lam mu hw ≠
      0 :=
  U1.sl2_divWord_F_ne_zero n lam mu hw

/-- For `sl₂` and a weight `λ ≠ 0` the morphisms `e f 1_λ` and `f e 1_λ` are different. -/
theorem sl2_divWord_EF_ne_FE (lam : ℤ) (hlam : lam ≠ 0)
    (hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), 1), (-1, (), 1)] = lam)
    (hw' : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), 1), (1, (), 1)] = lam) :
    U1.divWord (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        [(1, (), 1), (-1, (), 1)] lam lam hw ≠
      U1.divWord (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        [(-1, (), 1), (1, (), 1)] lam lam hw' := by
  intro h0
  have h1 := U1.commutator_relation (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) ()
    lam hw hw'
  rw [h0, sub_self] at h1
  obtain ⟨ev, hev⟩ := U1.exists_eval_ladder (fun m => (m : ℚ) * ((lam : ℚ) - m + 1))
    (fun _ => 1) lam (fun m => by push_cast; ring) 0 lam lam (by ring)
  have h2 := hev [] (by simp [wtDiv])
  have h3 := congrArg ev h1
  rw [map_zero, map_zsmul, ← U1.divWord_nil _ _ lam (by simp [wtDiv]), h2] at h3
  simp only [List.map_nil, List.prod_nil, Module.End.one_apply, AddMonoidHom.id_apply] at h3
  have h4 := congrFun h3 0
  simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one] at h4
  exact hlam (by exact_mod_cast h4.symm)

/-- Something that fails: for `sl₂` the trivial representation is not a weight representation
at the weight `1`, and there is no additive map on the endomorphisms of the weight `1` that
sends the products of divided powers to their values in the trivial representation. -/
theorem sl2_not_exists_eval_trivial :
    ¬ ∃ ev : U1.Hom (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1 →+ ℚ,
      ∀ (w : List (ℤˣ × Unit × ℕ)) (hw : (1 : ℤ) + wtDiv (fun _ : Unit => (2 : ℤ)) w = 1),
        ev (U1.divWord _ _ w 1 1 hw) = if ∀ s ∈ w, s.2.2 = 0 then 1 else 0 := by
  rintro ⟨ev, hev⟩
  have hw : (1 : ℤ) + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), 1), (-1, (), 1)] = 1 := by
    simp [wtDiv]
  have hw' : (1 : ℤ) + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), 1), (1, (), 1)] = 1 := by
    simp [wtDiv]
  have h1 := congrArg ev (U1.commutator_relation (fun _ : Unit => (2 : ℤ))
    (fun _ => AddMonoidHom.id ℤ) () 1 hw hw')
  rw [map_sub, map_zsmul, ← U1.divWord_nil _ _ (1 : ℤ) (by simp [wtDiv]), hev, hev, hev] at h1
  simp at h1

/-- Something that fails: the composition is not commutative.  For `sl₂` and a weight `λ ≠ 0`
the two endomorphisms `(e 1_{λ - 2}) (f 1_λ)` and `(f 1_{λ + 2}) (e 1_λ)` of `λ` are different. -/
theorem sl2_comp_ne_comp (lam : ℤ) (hlam : lam ≠ 0)
    (hF : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), 1)] = lam - 2)
    (hE' : lam - 2 + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), 1)] = lam)
    (hE : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), 1)] = lam + 2)
    (hF' : lam + 2 + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), 1)] = lam) :
    U1.comp (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam (lam - 2) lam
        (U1.divWord _ _ [(1, (), 1)] (lam - 2) lam hE')
        (U1.divWord _ _ [(-1, (), 1)] lam (lam - 2) hF) ≠
      U1.comp (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam (lam + 2) lam
        (U1.divWord _ _ [(-1, (), 1)] (lam + 2) lam hF')
        (U1.divWord _ _ [(1, (), 1)] lam (lam + 2) hE) := by
  have hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), 1), (-1, (), 1)] = lam := by
    simp [wtDiv]
  have hw' : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), 1), (1, (), 1)] = lam := by
    simp [wtDiv]
  rw [U1.comp_divWord _ _ lam (lam - 2) lam _ _ hE' hF hw,
    U1.comp_divWord _ _ lam (lam + 2) lam _ _ hF' hE hw']
  exact sl2_divWord_EF_ne_FE lam hlam hw hw'

/-! ### Type `C₂`, whose Cartan matrix is not symmetric -/

/-- For the simple roots `(1, -1)` and `(0, 2)` and the simple coroots `(a, b) ↦ a - b` and
`(a, b) ↦ b`, of type `C₂`, the identity of the weight `(0, 1)` is not zero: it fixes a vector of
the natural representation of `sp₄`.  With `1 - a_ji` factors `x_i` in place of `1 - a_ij` in the
Serre relations it would be zero. -/
theorem c2_one_ne_zero :
    U1.one (![(1, -1), (0, 2)] : Fin 2 → ℤ × ℤ)
      ![AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ, AddMonoidHom.snd ℤ ℤ] (0, 1) ≠ 0 := by
  let ω : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (0, -1), (-1, 0)]
  let e : Fin 2 → Module.End ℚ (Fin 4 → ℚ) :=
    ![{ toFun := fun v => ![v 1, 0, v 3, 0], map_add' := by simp, map_smul' := by simp },
      { toFun := fun v => ![0, v 2, 0, 0], map_add' := by simp, map_smul' := by simp }]
  let f : Fin 2 → Module.End ℚ (Fin 4 → ℚ) :=
    ![{ toFun := fun v => ![0, v 0, 0, v 2], map_add' := by simp, map_smul' := by simp },
      { toFun := fun v => ![0, 0, v 1, 0], map_add' := by simp, map_smul' := by simp }]
  let V : ℤ × ℤ → Submodule ℚ (Fin 4 → ℚ) := fun μ =>
    { carrier := {v | ∀ k, ω k ≠ μ → v k = 0}
      add_mem' := fun hv hw k hk => by simp [hv k hk, hw k hk]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv k hk => by simp [hv k hk] }
  obtain ⟨ev, hev⟩ := U1.exists_eval (α := (![(1, -1), (0, 2)] : Fin 2 → ℤ × ℤ))
    (h := ![AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ, AddMonoidHom.snd ℤ ℤ]) e f V
    (fun i ⟨a, b⟩ v hv k hk => by
      have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
      clear hv
      fin_cases i <;> fin_cases k <;> simp [e, ω] at h1 h2 h3 hk ⊢ <;> grind)
    (fun i ⟨a, b⟩ v hv k hk => by
      have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
      clear hv
      fin_cases i <;> fin_cases k <;> simp [f, ω] at h0 h1 h2 hk ⊢ <;> grind)
    (fun i μ v hv => by
      ext k
      by_cases hk : ω k = μ
      · subst hk
        fin_cases i <;> fin_cases k <;> simp [e, f, ω]
      · have h0 := hv k hk
        fin_cases i <;> fin_cases k <;> simp at h0 <;> simp [e, f, h0])
    (fun i j hij μ v hv => by
      fin_cases i <;> fin_cases j <;> simp [e, f] at hij ⊢)
    (fun i j hij μ v hv => by
      fin_cases i <;> fin_cases j <;>
        simp [serreSum, dividedPowerB, Finset.Nat.antidiagonal_succ, e, pow_succ] at hij ⊢)
    (fun i j hij μ v hv => by
      fin_cases i <;> fin_cases j <;>
        simp [serreSum, dividedPowerB, Finset.Nat.antidiagonal_succ, f, pow_succ] at hij ⊢)
    (0, 1) (0, 1) (Pi.single 1 1) (fun k hk => by fin_cases k <;> simp [ω] at hk ⊢)
  intro h
  have h1 := hev [] (by simp [wtDiv])
  rw [U1.divWord_nil, h] at h1
  simpa using congrFun h1 1

end KacMoody.EnvelopingIdempotentedTest
