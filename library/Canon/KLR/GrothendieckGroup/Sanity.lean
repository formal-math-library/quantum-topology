import Canon.KLR.GrothendieckGroup
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.InductionClass
import Canon.Lemmas.KLR.SerreClass
import Canon.Lemmas.KLR.SerreRelation

/-!
# Tests for the Grothendieck groups of the algebras `R(ν)`

* `KLRAlgebra.K₀`: the variable `q` acts by the shift of the grading, direct sums add, modules
  with isomorphic presentations have the same class, `P_{…ij…}` and `P_{…ji…}` have the same
  class for `i · j = 0`, `[P_{…iji…}] = [P_{…i^(2)j…}] + [P_{…ji^(2)…}]` for `i · j = -1`, and
  the classes of modules generate. For
  `ν = 0`, where `R(0) = k`, the graded rank shows that the classes `[R(0){a}]` are pairwise
  different, so that the group is not the Grothendieck group of ungraded modules.
* `KLRAlgebra.K0.ind`: the values that define the product; `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]`
  for sequences `i`, `j`; the product of the classes of `R(ν)` and `R(ν')` is the class of
  `R(ν + ν') 1_{ν,ν'}`; bilinearity over `ℤ[q, q⁻¹]`; associativity and the unit `[R(0)]`;
  compatibility with the identifications of `K₀(R(ν))` and `K₀(R(μ))` for `ν = μ`;
  uniqueness; `[M] [N] = [Ind_{ν,ν'} (M ⊠ N)]` for all finitely generated graded projective
  modules `M`, `N`, and the matrices that cut out the three modules; the rank of a product in
  `K₀(R(0))`, so that the product is not `0`;
  `[P_j] [P_i] ≠ [P_i] [P_j]` for two different vertices, so that the product is not
  commutative; the quantum Serre relation
  `[P_{iji}] = [R(2i) τ_1 x_1 {i · j}] [P_j] + [P_j] [R(2i) τ_1 x_1 {j · i}]`.
-/

namespace KLRAlgebra.GrothendieckGroupSanity

universe u v

open scoped TensorProduct

open KTheory.GradedK0 IdemModule LaurentPolynomial

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

section Group

variable {ν : Multiset I} {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- Value. Multiplication by `q ^ a` is the shift of the grading by `a`:
`q ^ a [P] = [P{a}]`, where `P{a}` is cut out by the same matrix with all shifts raised
by `a`. -/
theorem T_smul_ofMatrix (a : ℤ) (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p)
    (hd : IsHomog (grading c Q ν) d d p) :
    (T a : ℤ[T;T⁻¹]) • (ofMatrix d p hp hd : K₀ c Q ν) =
      ofMatrix (fun i => d i + a) p hp (IsHomog.add_right hd a) :=
  T_smul_ofIdem a ⟨d, p, hp, hd⟩

/-- Value. An integer constant of `ℤ[q, q⁻¹]` acts as the integer multiple. -/
theorem C_smul_eq (n : ℤ) (x : K₀ c Q ν) : (C n : ℤ[T;T⁻¹]) • x = n • x :=
  C_smul n x

/-- Property. The class of a direct sum is the sum of the classes: the block diagonal matrix
cuts out the direct sum of the two modules. -/
theorem ofMatrix_fromBlocks (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p)
    (hd : IsHomog (grading c Q ν) d d p) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν))
    (hp' : p' * p' = p') (hd' : IsHomog (grading c Q ν) d' d' p') :
    (ofMatrix (Sum.elim d d') (Matrix.fromBlocks p 0 0 p') (fromBlocks_mul_self hp hp')
        (isHomog_fromBlocks (grading c Q ν) hd hd') : K₀ c Q ν) =
      ofMatrix d p hp hd + ofMatrix d' p' hp' hd' :=
  ofIdem_sum ⟨d, p, hp, hd⟩ ⟨d', p', hp', hd'⟩

/-- Property. Isomorphic modules have the same class: if `p = u v` and `p' = v u` for
homogeneous matrices `u`, `v`, the modules cut out by `p` and `p'` are isomorphic. -/
theorem ofMatrix_eq_of_mul (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p)
    (hd : IsHomog (grading c Q ν) d d p) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν))
    (hp' : p' * p' = p') (hd' : IsHomog (grading c Q ν) d' d' p')
    (u : Matrix ι ι' (KLRAlgebra Q ν)) (v : Matrix ι' ι (KLRAlgebra Q ν))
    (hu : IsHomog (grading c Q ν) d d' u) (hv : IsHomog (grading c Q ν) d' d v)
    (huv : u * v = p) (hvu : v * u = p') :
    (ofMatrix d p hp hd : K₀ c Q ν) = ofMatrix d' p' hp' hd' :=
  ofIdem_eq_of_equivalent (P := ⟨d, p, hp, hd⟩) (P' := ⟨d', p', hp', hd'⟩)
    ⟨u, v, hu, hv, huv, hvu⟩

/-- Value. Khovanov–Lauda, Proposition 2.13, `P_{…ij…} ≅ P_{…ji…}` if `i · j = 0`: for a
sequence `i` whose entries at the neighbouring positions `a`, `a + 1` are different vertices
with `i_a · i_{a+1} = 0` and `Q = 1`, as for two vertices of a graph that are not joined by an
edge, the modules `P_{s_a i}{m}` and `P_i{m}` have the same class: the crossings of the two
strands are inverse isomorphisms of degree `0`. -/
theorem ofMatrix_idem_swap (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (hne : s (lo a) ≠ s (hi a)) (hQ : Q (s (lo a)) (s (hi a)) = 1)
    (hQ' : Q (s (hi a)) (s (lo a)) = 1) (hc : c (s (lo a)) (s (hi a)) = 0)
    (hc' : c (s (hi a)) (s (lo a)) = 0) (m : ℤ) :
    (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q (s.swap a))
        (single_mul_single (idem_mul_idem Q (s.swap a)))
        (IsHomog.single (idem_mem_grading c Q ν (s.swap a)) m) : K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q s)
        (single_mul_single (idem_mul_idem Q s))
        (IsHomog.single (idem_mem_grading c Q ν s) m) :=
  K0.ofMatrix_idem_swap c Q a s hne hQ hQ' hc hc' m

/-- Value. Khovanov–Lauda, Proposition 2.13, `P_{…iji…} ≅ P_{…i^(2)j…} ⊕ P_{…ji^(2)…}` if
`i · j = -1`: let the strands `a`, `a + 1`, `a + 2` of the sequence `s` be coloured `i`, `j`,
`i` with `Q_{ij} = Q_{ji} = u + v` and `i · i = -(i · j + j · i)`, as for two vertices of a
graph joined by an edge, where `i · i = 2` and `i · j = -1`. Then the class of `R(ν) 1_s {m}` is
the sum of the classes of `R(ν) τ_a x_a 1_{…iij…} {m + i · j}` and of
`R(ν) τ_{a+1} x_{a+1} 1_{…jii…} {m + j · i}`; here `τ_1 x_1` is the idempotent of `R(2i)` whose
module, with the grading shifted by `-1`, is `P_{i^(2)}`. -/
theorem ofMatrix_idem_eq_add_of_braid {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1)
    (s : Seq ν) (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q (s (hi a)) (s (lo a)) = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hc : c (s (lo a)) (s (lo a)) = -(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a))))
    (m : ℤ) :
    (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q s)
        (single_mul_single (idem_mul_idem Q s))
        (IsHomog.single (idem_mem_grading c Q ν s) m) : K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m + c (s (lo a)) (s (hi a)))
          (Matrix.of fun _ _ : Unit => cross Q a (s.swap b) * dot Q (lo a) (s.swap b))
          (single_mul_single (cross_mul_dot_lo_mul_self_of_eq Q
            (Seq.swap_succ_apply_lo_eq hab s h1)))
          (IsHomog.single (cross_mul_dot_lo_mem_grading Q c a (s.swap b)
            (Seq.swap_succ_apply_lo_eq hab s h1)) (m + c (s (lo a)) (s (hi a)))) +
        ofMatrix (fun _ : Unit => m + c (s (hi a)) (s (lo a)))
          (Matrix.of fun _ _ : Unit => cross Q b (s.swap a) * dot Q (lo b) (s.swap a))
          (single_mul_single (cross_mul_dot_lo_mul_self_of_eq Q
            (Seq.swap_pred_apply_lo_eq hab s h1)))
          (IsHomog.single (cross_mul_dot_lo_mem_grading Q c b (s.swap a)
            (Seq.swap_pred_apply_lo_eq hab s h1)) (m + c (s (hi a)) (s (lo a)))) :=
  K0.ofMatrix_idem_eq_add_of_braid c Q hab s h1 h2 hQ hQ' hc m

/-- Property. The class of every finitely generated graded projective `R(ν)`-module is the
class of a module cut out by a homogeneous idempotent matrix. -/
theorem exists_of_eq_ofMatrix (M : GradedModuleCatB (grading c Q ν))
    (hM : GradedModuleCatB.isFGProjective (grading c Q ν) M) :
    ∃ (n : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) (KLRAlgebra Q ν)) (hp : p * p = p)
      (hd : IsHomog (grading c Q ν) d d p),
      (KTheory.GradedK0.of M hM : K₀ c Q ν) = ofMatrix d p hp hd := by
  obtain ⟨n, P, hP⟩ := exists_of_eq_ofIdem (𝒜 := grading c Q ν) ⟨M, hM⟩
  exact ⟨n, P.shift, P.matrix, P.idem, P.homog, hP⟩

/-- Property. The classes of modules generate `K₀(R(ν))`: two homomorphisms that agree on
them are equal. -/
theorem addMonoidHom_ext {G : Type*} [AddCommGroup G] {f g : K₀ c Q ν →+ G}
    (h : ∀ (n : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) (KLRAlgebra Q ν))
      (hp : p * p = p) (hd : IsHomog (grading c Q ν) d d p),
      f (ofMatrix d p hp hd) = g (ofMatrix d p hp hd)) : f = g :=
  hom_ext_ofMatrix h

end Group

section Zero

/-- Value. In `K₀(R(0))`, where `R(0) = k`, the class `[R(0){a}]` has graded rank `q ^ a`. -/
theorem rankZero_T_smul_one (a : ℤ) :
    K0.rankZero c Q ((T a : ℤ[T;T⁻¹]) • K0.one c Q) = T a := by
  rw [K0.rankZero_T_smul, K0.rankZero_one, mul_one]

/-- Example. The classes `[R(0){a}]`, `a ∈ ℤ`, of the shifts of `R(0) = k` are pairwise
different. -/
theorem T_smul_one_injective [Nontrivial k] :
    Function.Injective fun a : ℤ => (T a : ℤ[T;T⁻¹]) • K0.one c Q := by
  intro a b h
  have h2 := congrArg (K0.rankZero c Q) h
  simp only [rankZero_T_smul_one] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [degree_T, degree_T] at h3
  exact WithBot.coe_injective h3

/-- Non-example. `K₀(R(0))` is not the Grothendieck group of ungraded modules, in which a
module and its shift have the same class: `q [R(0)] ≠ [R(0)]`. -/
theorem T_smul_one_ne_one [Nontrivial k] : (T 1 : ℤ[T;T⁻¹]) • K0.one c Q ≠ K0.one c Q := by
  intro h
  have h2 := T_smul_one_injective c Q (a₁ := 1) (a₂ := 0)
    (by simpa only [T_zero, one_smul] using h)
  exact one_ne_zero h2

/-- Example. The class of `R(0)` is not zero. -/
theorem one_ne_zero [Nontrivial k] : K0.one c Q ≠ 0 := by
  intro h
  have h2 := K0.rankZero_one c Q
  rw [h, map_zero] at h2
  exact zero_ne_one h2

end Zero

section Induction

variable {ν ν' ν'' : Multiset I} {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- Value. The product of the classes of the modules cut out by `p` and `p'` is the class of
the module cut out by the matrix with entries `ι_{ν,ν'}(p i k ⊗ p' j l)` and shifts
`d i + d' j`. -/
theorem ind_ofMatrix (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p)
    (hd : IsHomog (grading c Q ν) d d p) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν'))
    (hp' : p' * p' = p') (hd' : IsHomog (grading c Q ν') d' d' p')
    (r : Matrix (ι × ι') (ι × ι') (KLRAlgebra Q (ν + ν'))) (hr : r * r = r)
    (hdr : IsHomog (grading c Q (ν + ν')) (fun x : ι × ι' => d x.1 + d' x.2)
      (fun x : ι × ι' => d x.1 + d' x.2) r)
    (h : ∀ x y, r x y = juxt Q ν ν' (p x.1 y.1 ⊗ₜ[k] p' x.2 y.2)) :
    K0.ind c Q ν ν' (ofMatrix d p hp hd) (ofMatrix d' p' hp' hd') =
      ofMatrix (fun x : ι × ι' => d x.1 + d' x.2) r hr hdr :=
  (K0.isInd_ind c Q ν ν').2.2 ι ι' d p hp hd d' p' hp' hd' r hr hdr h

/-- Value. `[P_i{a}] [P_j{b}] = [P_{ij}{a + b}]` for sequences `i` and `j`, where
`P_i = R(ν) 1_i` is cut out by the matrix of size one with entry the idempotent `1_i`, of
degree `0`: the induction of `P_i ⊠ P_j` is `P_{ij}`. -/
theorem ind_idem (s : Seq ν) (s' : Seq ν') (a b : ℤ) :
    K0.ind c Q ν ν'
        (ofMatrix (fun _ : Unit => a) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (idem_mul_idem Q s)) (IsHomog.single (idem_mem_grading c Q ν s) a))
        (ofMatrix (fun _ : Unit => b) (Matrix.of fun _ _ : Unit => idem Q s')
          (single_mul_single (idem_mul_idem Q s'))
          (IsHomog.single (idem_mem_grading c Q ν' s') b)) =
      ofMatrix (fun _ : Unit => a + b) (Matrix.of fun _ _ : Unit => idem Q (s.append s'))
        (single_mul_single (idem_mul_idem Q (s.append s')))
        (IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b)) := by
  have h : juxt Q ν ν' (idem Q s ⊗ₜ[k] idem Q s') = idem Q (s.append s') :=
    juxt_idem_tmul_idem Q s s'
  rw [K0.ind_ofMatrix_unit c Q a b (idem Q s) (idem Q s') _ _ _ _
    (by rw [h]; exact single_mul_single (idem_mul_idem Q (s.append s')))
    (by rw [h]; exact IsHomog.single (idem_mem_grading c Q (ν + ν') (s.append s')) (a + b))]
  exact ofMatrix_congr rfl (by rw [h]) _ _ _ _

/-- Value. The product of the classes of `R(ν)` and `R(ν')` is the class of
`R(ν + ν') 1_{ν,ν'}`, the induction of `R(ν) ⊠ R(ν')`; the idempotent `1_{ν,ν'}` has
degree `0`. -/
theorem ind_free :
    K0.ind c Q ν ν'
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν))
          (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q ν) 0))
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => (1 : KLRAlgebra Q ν'))
          (single_mul_single (mul_one 1)) (IsHomog.single (one_mem_grading c Q ν') 0)) =
      ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => splitIdem Q ν ν')
        (single_mul_single (splitIdem_mul_self Q))
        (IsHomog.single (splitIdem_mem_grading Q c) 0) := by
  have h : juxt Q ν ν' ((1 : KLRAlgebra Q ν) ⊗ₜ[k] (1 : KLRAlgebra Q ν')) = splitIdem Q ν ν' :=
    juxt_one Q ν ν'
  rw [K0.ind_ofMatrix_unit c Q 0 0 1 1 _ _ _ _
    (by rw [h]; exact single_mul_single (splitIdem_mul_self Q))
    (by rw [h]; exact IsHomog.single (splitIdem_mem_grading Q c) (0 + 0))]
  exact ofMatrix_congr (funext fun _ => add_zero 0) (by rw [h]) _ _ _ _

/-- Property. The product is bilinear over `ℤ[q, q⁻¹]`. -/
theorem ind_smul_smul (r s : ℤ[T;T⁻¹]) (x : K₀ c Q ν) (y : K₀ c Q ν') :
    K0.ind c Q ν ν' (r • x) (s • y) = (r * s) • K0.ind c Q ν ν' x y := by
  rw [K0.ind_smul_left, K0.ind_smul_right, mul_smul]

/-- Property. The product is associative, up to the identification of `R((ν + ν') + ν'')`
with `R(ν + (ν' + ν''))`. -/
theorem ind_assoc (x : K₀ c Q ν) (y : K₀ c Q ν') (z : K₀ c Q ν'') :
    (GradedMonoid.mk (ν + ν' + ν'') (K0.ind c Q (ν + ν') ν'' (K0.ind c Q ν ν' x y) z) :
        GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk (ν + (ν' + ν'')) (K0.ind c Q ν (ν' + ν'') x (K0.ind c Q ν' ν'' y z)) :=
  K0.mk_ind_assoc c Q x y z

/-- Property. The class of `R(0)` is a two-sided unit for the product, up to the
identifications of `R(0 + ν)` and `R(ν + 0)` with `R(ν)`. -/
theorem ind_unit (x : K₀ c Q ν) :
    (GradedMonoid.mk (0 + ν) (K0.ind c Q 0 ν (K0.one c Q) x) : GradedMonoid (K₀ c Q)) =
        GradedMonoid.mk ν x ∧
      (GradedMonoid.mk (ν + 0) (K0.ind c Q ν 0 x (K0.one c Q)) : GradedMonoid (K₀ c Q)) =
        GradedMonoid.mk ν x :=
  ⟨K0.mk_one_ind c Q x, K0.mk_ind_one c Q x⟩

/-- Property. The product is compatible with the identifications of `K₀(R(ν))` with
`K₀(R(μ))` for `ν = μ` and of `K₀(R(ν'))` with `K₀(R(μ'))` for `ν' = μ'`. -/
theorem ind_castHom {μ μ' : Multiset I} (h : ν = μ) (h' : ν' = μ') (x : K₀ c Q ν)
    (y : K₀ c Q ν') :
    (GradedMonoid.mk (μ + μ') (K0.ind c Q μ μ'
        (castHom (fun ν : Multiset I => grading c Q ν) h x)
        (castHom (fun ν : Multiset I => grading c Q ν) h' y)) : GradedMonoid (K₀ c Q)) =
      GradedMonoid.mk (ν + ν') (K0.ind c Q ν ν' x y) :=
  (K0.mk_ind_castHom_right c Q h' _ y).trans (K0.mk_ind_castHom_left c Q h x y)

/-- Property. The product is the only biadditive map with the values of `ind_ofMatrix`. -/
theorem ind_unique (B : K₀ c Q ν →+ K₀ c Q ν' →+ K₀ c Q (ν + ν'))
    (hB : ∀ (n n' : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) (KLRAlgebra Q ν))
      (hp : p * p = p) (hd : IsHomog (grading c Q ν) d d p) (d' : Fin n' → ℤ)
      (p' : Matrix (Fin n') (Fin n') (KLRAlgebra Q ν')) (hp' : p' * p' = p')
      (hd' : IsHomog (grading c Q ν') d' d' p'),
      B (ofMatrix d p hp hd) (ofMatrix d' p' hp' hd') =
        K0.ind c Q ν ν' (ofMatrix d p hp hd) (ofMatrix d' p' hp' hd')) :
    B = K0.ind c Q ν ν' :=
  hom_ext_ofMatrix fun n d p hp hd => hom_ext_ofMatrix fun n' d' p' hp' hd' =>
    hB n n' d p hp hd d' p' hp' hd'

/-- Value. `[M] [N] = [Ind_{ν,ν'} (M ⊠ N)]` for all finitely generated graded projective
modules `M` over `R(ν)` and `N` over `R(ν')`: the product of the two classes is the class of the
module `R(ν + ν') 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} (M ⊗ N)` induced along `ι_{ν,ν'}` from the outer
tensor product `M ⊠ N`, the tensor product of `M` and `N` over the ground ring with the total
grading, on which `R(ν) ⊗ R(ν')` acts factor by factor. -/
theorem ind_of_of (M : GradedModuleCatB (grading c Q ν))
    (hM : GradedModuleCatB.isFGProjective (grading c Q ν) M)
    (N : GradedModuleCatB (grading c Q ν'))
    (hN : GradedModuleCatB.isFGProjective (grading c Q ν') N) :
    K0.ind c Q ν ν' (KTheory.GradedK0.of M hM) (KTheory.GradedK0.of N hN) =
      KTheory.GradedK0.of ((parabolicInd c Q ν ν').obj (GradedModuleCatB.outer M N))
        (isFGProjective_parabolicInd_outer c Q hM hN) :=
  K0.ind_of_of c Q M hM N hN

/-- Property. The product is given on the classes of all finitely generated graded projective
modules `M` over `R(ν)` and `N` over `R(ν')`: they are the classes of modules cut out by
homogeneous idempotent matrices `p`, `p'` with shifts `d`, `d'`, and `[M] [N]` is the class of
the module cut out by the matrix with entries `ι_{ν,ν'}(p i k ⊗ p' j l)` and shifts
`d i + d' j`. -/
theorem exists_ind_of_eq (M : GradedModuleCatB (grading c Q ν))
    (hM : GradedModuleCatB.isFGProjective (grading c Q ν) M)
    (N : GradedModuleCatB (grading c Q ν'))
    (hN : GradedModuleCatB.isFGProjective (grading c Q ν') N) :
    ∃ (n n' : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) (KLRAlgebra Q ν)) (hp : p * p = p)
      (hd : IsHomog (grading c Q ν) d d p) (d' : Fin n' → ℤ)
      (p' : Matrix (Fin n') (Fin n') (KLRAlgebra Q ν')) (hp' : p' * p' = p')
      (hd' : IsHomog (grading c Q ν') d' d' p')
      (r : Matrix (Fin n × Fin n') (Fin n × Fin n') (KLRAlgebra Q (ν + ν'))) (hr : r * r = r)
      (hdr : IsHomog (grading c Q (ν + ν')) (fun x : Fin n × Fin n' => d x.1 + d' x.2)
        (fun x : Fin n × Fin n' => d x.1 + d' x.2) r),
      (KTheory.GradedK0.of M hM : K₀ c Q ν) = ofMatrix d p hp hd ∧
      (KTheory.GradedK0.of N hN : K₀ c Q ν') = ofMatrix d' p' hp' hd' ∧
      (∀ x y, r x y = juxt Q ν ν' (p x.1 y.1 ⊗ₜ[k] p' x.2 y.2)) ∧
      K0.ind c Q ν ν' (KTheory.GradedK0.of M hM) (KTheory.GradedK0.of N hN) =
        ofMatrix (fun x : Fin n × Fin n' => d x.1 + d' x.2) r hr hdr := by
  obtain ⟨n, P, hP⟩ := exists_of_eq_ofIdem (𝒜 := grading c Q ν) ⟨M, hM⟩
  obtain ⟨n', P', hP'⟩ := exists_of_eq_ofIdem (𝒜 := grading c Q ν') ⟨N, hN⟩
  have h1 : (KTheory.GradedK0.of M hM : K₀ c Q ν) =
      ofMatrix P.shift P.matrix P.idem P.homog := hP
  have h2 : (KTheory.GradedK0.of N hN : K₀ c Q ν') =
      ofMatrix P'.shift P'.matrix P'.idem P'.homog := hP'
  refine ⟨n, n', P.shift, P.matrix, P.idem, P.homog, P'.shift, P'.matrix, P'.idem, P'.homog,
    IdemModule.kron (juxtHom Q ν ν') P.matrix P'.matrix,
    (Datum.kron (juxtHom Q ν ν') (juxtHom_mul Q ν ν') (juxtHom_mem_grading c Q ν ν') P P').idem,
    (Datum.kron (juxtHom Q ν ν') (juxtHom_mul Q ν ν') (juxtHom_mem_grading c Q ν ν') P P').homog,
    h1, h2, fun _ _ => rfl, ?_⟩
  rw [h1, h2]
  exact ind_ofMatrix c Q _ _ _ _ _ _ _ _ _ _ _ fun _ _ => rfl

/-- Value. In `K₀(R(0))` the graded rank of a product is the product of the graded ranks; the
product lies in `K₀(R(0 + 0))`, which is identified with `K₀(R(0))`. -/
theorem rankZero_ind (x y : K₀ c Q 0) :
    K0.rankZero c Q (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)
      (K0.ind c Q 0 0 x y)) = K0.rankZero c Q x * K0.rankZero c Q y :=
  K0.rankZero_ind c Q x y

/-- Value. `[R(0)] [R(0)]` has graded rank `1`: the induction of `R(0) ⊠ R(0)` is `R(0)`
without a shift of the grading. -/
theorem rankZero_ind_one :
    K0.rankZero c Q (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)
      (K0.ind c Q 0 0 (K0.one c Q) (K0.one c Q))) = 1 := by
  rw [K0.rankZero_ind, K0.rankZero_one, mul_one]

/-- Value. `[R(0){a}] [R(0){b}]` has graded rank `q ^ (a + b)`. -/
theorem rankZero_ind_T_smul_one (a b : ℤ) :
    K0.rankZero c Q (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)
      (K0.ind c Q 0 0 ((T a : ℤ[T;T⁻¹]) • K0.one c Q) ((T b : ℤ[T;T⁻¹]) • K0.one c Q))) =
      T (a + b) := by
  rw [K0.rankZero_ind, rankZero_T_smul_one, rankZero_T_smul_one, T_add]

/-- Non-example. The product is not the zero map: `[R(0)] [R(0)] ≠ 0`. -/
theorem ind_one_one_ne_zero [Nontrivial k] :
    K0.ind c Q 0 0 (K0.one c Q) (K0.one c Q) ≠ 0 := by
  intro h
  have h2 := rankZero_ind_one c Q
  rw [h] at h2
  have h3 : K0.rankZero c Q (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0) 0) = 0 :=
    (congrArg (K0.rankZero c Q)
      (map_zero (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)))).trans
      (map_zero (K0.rankZero c Q))
  exact zero_ne_one (h3.symm.trans h2)

/-- Non-example. The product is not commutative: for sequences `i`, `j` with one entry each,
two different vertices whose polynomial `Q` has no constant term, the class `[P_j] [P_i]`,
transported from `K₀(R(ν' + ν))` to `K₀(R(ν + ν'))`, is not `[P_i] [P_j]`. -/
theorem castHom_ind_idem_ne_ind_idem [Nontrivial k] (hν : Multiset.card ν = 1)
    (hν' : Multiset.card ν' = 1) (s : Seq ν) (s' : Seq ν') {i j : I}
    (hs : ∀ a, s a = i) (hs' : ∀ b, s' b = j) (hij : i ≠ j) (hQ : (Q i j).coeff 0 = 0) :
    castHom (fun ν : Multiset I => grading c Q ν) (add_comm ν' ν)
        (K0.ind c Q ν' ν
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s')
            (single_mul_single (idem_mul_idem Q s'))
            (IsHomog.single (idem_mem_grading c Q ν' s') 0))
          (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
            (single_mul_single (idem_mul_idem Q s))
            (IsHomog.single (idem_mem_grading c Q ν s) 0))) ≠
      K0.ind c Q ν ν'
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (idem_mul_idem Q s)) (IsHomog.single (idem_mem_grading c Q ν s) 0))
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s')
          (single_mul_single (idem_mul_idem Q s'))
          (IsHomog.single (idem_mem_grading c Q ν' s') 0)) := by
  rw [ind_idem, ind_idem]
  exact K0.castHom_ofMatrix_idem_append_ne c Q hν hν' s s' hs hs' hij hQ (0 + 0) (0 + 0)

/-- Value. The quantum Serre relation through the product `[Ind]`, for vertices `i ≠ j` with
`Q_{ij} = Q_{ji} = u + v` and `i · i = -(i · j + j · i)`, as for two vertices of a graph joined
by an edge: in `K₀(R(2i + j))` the class of `P_{iji}{m}` is the sum of the product of the class
of `R(2i) τ_1 x_1 {m + i · j}` with `[P_j]` and of the product of `[P_j]` with the class of
`R(2i) τ_1 x_1 {m + j · i}`; here `τ_1 x_1` is the idempotent of `R(2i)` whose module, with the
grading shifted by `-1`, is `P_{i^(2)}`. The products lie in `K₀(R(2i + j))` and
`K₀(R(j + 2i))`, which are identified with `K₀(R(i + j + i))`. -/
theorem ind_crossSum_mul_dotSum_add {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q j i = MvPolynomial.X 0 + MvPolynomial.X 1) (hc : c i i = -(c i j + c j i))
    {ν₁ ν₂ ν₃ : Multiset I} (hν₁ : ν₁ = {i}) (hν₂ : ν₂ = {j}) (hν₃ : ν₃ = {i, i})
    (s₁ : Seq ν₁) (s₂ : Seq ν₂) (a₀ : Fin (Multiset.card ν₃ - 1)) (m : ℤ)
    (h₁ : ν₃ + ν₂ = ν₁ + ν₂ + ν₁) (h₂ : ν₂ + ν₃ = ν₁ + ν₂ + ν₁) (h₃ : ∀ x ∈ ν₃, x = i) :
    (ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => idem Q ((s₁.append s₂).append s₁))
        (single_mul_single (idem_mul_idem Q ((s₁.append s₂).append s₁)))
        (IsHomog.single (idem_mem_grading c Q (ν₁ + ν₂ + ν₁) ((s₁.append s₂).append s₁)) m) :
        K₀ c Q (ν₁ + ν₂ + ν₁)) =
      castHom (fun ν : Multiset I => grading c Q ν) h₁
          (K0.ind c Q ν₃ ν₂
            (ofMatrix (fun _ : Unit => m + c i j)
              (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
              (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
                (fun x hx y hy => (h₃ x hx).trans (h₃ y hy).symm) a₀))
              (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h₃ a₀) (m + c i j)))
            (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s₂)
              (single_mul_single (idem_mul_idem Q s₂))
              (IsHomog.single (idem_mem_grading c Q ν₂ s₂) 0))) +
        castHom (fun ν : Multiset I => grading c Q ν) h₂
          (K0.ind c Q ν₂ ν₃
            (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s₂)
              (single_mul_single (idem_mul_idem Q s₂))
              (IsHomog.single (idem_mem_grading c Q ν₂ s₂) 0))
            (ofMatrix (fun _ : Unit => m + c j i)
              (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
              (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
                (fun x hx y hy => (h₃ x hx).trans (h₃ y hy).symm) a₀))
              (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h₃ a₀) (m + c j i)))) :=
  K0.ofMatrix_idem_append_append_eq_add Q c hij hQ hQ' hc hν₁ hν₂ hν₃ s₁ s₂ a₀ m h₁ h₂ h₃

end Induction

end KLRAlgebra.GrothendieckGroupSanity
