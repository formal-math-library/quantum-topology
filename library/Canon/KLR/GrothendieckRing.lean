import Canon.KLR.GrothendieckGroup
import Canon.KLR.Flip
import Canon.KLR.NilIdempotent
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.NilIdempotent
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LaurentSeries

/-!
# The Grothendieck ring of the Khovanov–Lauda–Rouquier algebras

The direct sum `K₀(R) = ⨁_ν K₀(R(ν))` of the Grothendieck groups of the algebras `R(ν)`,
written `⨁ ν, KLRAlgebra.K₀ c Q ν`, is an algebra over `ℤ[q, q⁻¹]`: the product is induced by
induction and the unit is the class of `R(0)`. It carries the comultiplication `[Res]` induced
by restriction, the bar involution induced by `P ↦ Hom(P, R(ν))^ψ`, the pairing
`([P], [Q]) = gdim (P^ψ ⊗ Q)`, and the classes of the projective modules `P_i` of divided
power sequences.

## Main definitions

* `KLRAlgebra.K0.gring c Q`: the graded ring of the groups `K₀(R(ν))` with its structure of
  graded algebra over `ℤ[q, q⁻¹]`; its two components are the instances
  `DirectSum.GRing (KLRAlgebra.K₀ c Q)` and
  `DirectSum.GAlgebra (LaurentPolynomial ℤ) (KLRAlgebra.K₀ c Q)`, which make
  `⨁ ν, KLRAlgebra.K₀ c Q ν` a ring and an algebra over `ℤ[q, q⁻¹]`;
* `KLRAlgebra.K0.IsComul c Q Δ`: the map `Δ` is the comultiplication `[Res]`, for a field `k`;
* `KLRAlgebra.K0.bar c Q`: the bar involution;
* `KLRAlgebra.K0.divClass c Q w`: the class `[P_i]` of a divided power sequence;
* `KLRAlgebra.K0.IsGdimPairing c Q B`: the map `B` is the pairing, for a field `k`.
-/

universe u v

open scoped TensorProduct DirectSum

open GradedModuleCatB

namespace KLRAlgebra

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

namespace K0

/-- The product `K0.ind` as a map that is linear over `ℤ[q, q⁻¹]` in each variable, `q` acting
on the classes by the shift of the grading. -/
noncomputable def indₗ (ν ν' : Multiset I) :
    K₀ c Q ν →ₗ[LaurentPolynomial ℤ] K₀ c Q ν' →ₗ[LaurentPolynomial ℤ] K₀ c Q (ν + ν') :=
  LinearMap.mk₂ (LaurentPolynomial ℤ) (fun x y => ind c Q ν ν' x y)
    (fun x x' y => DFunLike.congr_fun (map_add (ind c Q ν ν') x x') y)
    (fun r x y => ind_smul_left c Q r x y)
    (fun x y y' => map_add (ind c Q ν ν' x) y y')
    (fun r x y => ind_smul_right c Q r x y)

/-- The graded ring `K₀(R) = (K₀(R(ν)))_ν`, an associative unital algebra over `ℤ[q, q⁻¹]`: the
structure of graded ring in which the product `[Ind]` is `K0.indₗ`, the map `K0.ind` induced by
the induction functors for the inclusions `R(ν) ⊗ R(ν') ⊂ R(ν + ν')`, bilinear over `ℤ[q, q⁻¹]`,
and the unit is the class of `R(0) = k`, together with the structure of graded algebra over
`ℤ[q, q⁻¹]` for this graded ring, in which the scalar `r` goes to `r` times the unit, a central
element with `r • x = (r • 1) x`. With it the direct sum `⨁ ν, K₀ c Q ν` is a ring and an algebra
over `ℤ[q, q⁻¹]`.

See more: khovanov-lauda-i p.35
See more: khovanov-lauda-i p.36
Convention: this is the algebra `K₀(R)` of the source's Proposition 3.1, as a graded ring and graded algebra on the family `K₀(R(ν))`, whose direct sum is `K₀(R)`; the comultiplication induced by restriction is another notion, `KLRAlgebra.K0.IsComul`, and so is the group `G₀(R)` of finite-dimensional modules. -/
@[instance_reducible]
noncomputable def gring : (g : DirectSum.GRing (K₀ c Q)) ×'
    (letI := g; DirectSum.GAlgebra (LaurentPolynomial ℤ) (K₀ c Q)) :=
  letI : GradedMonoid.GMul (K₀ c Q) := ⟨fun x y => indₗ c Q _ _ x y⟩
  letI : GradedMonoid.GOne (K₀ c Q) := ⟨one c Q⟩
  letI g : DirectSum.GRing (K₀ c Q) :=
    { mul := fun x y => indₗ c Q _ _ x y
      one := one c Q
      mul_zero := fun x => map_zero (indₗ c Q _ _ x)
      zero_mul := fun {ν ν'} y => DFunLike.congr_fun (map_zero (indₗ c Q ν ν')) y
      mul_add := fun x y z => map_add (indₗ c Q _ _ x) y z
      add_mul := fun {ν ν'} x y z => DFunLike.congr_fun (map_add (indₗ c Q ν ν') x y) z
      one_mul := fun a => mk_one_ind c Q a.snd
      mul_one := fun a => mk_ind_one c Q a.snd
      mul_assoc := fun a b d => mk_ind_assoc c Q a.snd b.snd d.snd
      natCast := fun n => n • one c Q
      natCast_zero := zero_smul _ _
      natCast_succ := fun n => succ_nsmul _ _
      intCast := fun n => n • one c Q
      intCast_ofNat := fun n => natCast_zsmul _ _
      intCast_negSucc_ofNat := fun n => negSucc_zsmul _ _ }
  ⟨g,
    { toFun :=
        { toFun := fun r => r • one c Q
          map_zero' := zero_smul _ _
          map_add' := fun r s => add_smul r s _ }
      map_one := one_smul (LaurentPolynomial ℤ) _
      map_mul := fun r s => ((mk_smul_one_ind c Q r (s • one c Q)).trans
        (congrArg (GradedMonoid.mk 0) (mul_smul r s _).symm)).symm
      commutes := fun r x =>
        (mk_smul_one_ind c Q r x.snd).trans (mk_ind_smul_one c Q r x.snd).symm
      smul_def := fun r x => (mk_smul_one_ind c Q r x.snd).symm }⟩

noncomputable instance gring.instGRing : DirectSum.GRing (K₀ c Q) :=
  (gring c Q).1

noncomputable instance instGAlgebra : DirectSum.GAlgebra (LaurentPolynomial ℤ) (K₀ c Q) :=
  (gring c Q).2

end K0

/-- The form of a graph is symmetric. -/
instance instFactGraphFormSymm (G : SimpleGraph I) :
    Fact (∀ i j, graphForm G i j = graphForm G j i) :=
  ⟨fun i j => by
    classical
    unfold graphForm
    by_cases h : i = j
    · subst h
      rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      by_cases h' : G.Adj i j
      · rw [if_pos h', if_pos h'.symm]
      · rw [if_neg h', if_neg fun h'' => h' h''.symm]⟩

/-- The form of a graph has `i · i = 2` for every vertex `i`. -/
instance instFactGraphFormDiag (G : SimpleGraph I) : Fact (∀ i, graphForm G i i = 2) :=
  ⟨fun i => by
    unfold graphForm
    exact if_pos rfl⟩

section Symmetric

variable [hc : Fact (∀ i j, c i j = c j i)]

/-- An additive map `β` of `K₀(R(ν))` is induced by the duality `P ↦ Hom(P, R(ν))^ψ` when it
sends the class of the module `(⊕ᵢ R(ν){dᵢ}) p` cut out by a homogeneous idempotent matrix `p`
to the class of the module cut out by the transpose of `ψ(p)`, with entries `ψ(p j i)`, and
the shifts `-dᵢ`, which is the dual module. -/
def K0.IsBar (ν : Multiset I) (β : K₀ c Q ν →+ K₀ c Q ν) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (hp : p * p = p)
    (hd : IdemModule.IsHomog (grading c Q ν) d d p) (r : Matrix ι ι (KLRAlgebra Q ν))
    (hr : r * r = r)
    (hdr : IdemModule.IsHomog (grading c Q ν) (fun i : ι => -d i) (fun i : ι => -d i) r),
    (∀ i j, r i j = psi Q ν (p j i)) →
    β (KTheory.GradedK0.ofMatrix d p hp hd) =
      KTheory.GradedK0.ofMatrix (fun i : ι => -d i) r hr hdr

/-- There is an additive map of `K₀(R(ν))` induced by the duality `P ↦ Hom(P, R(ν))^ψ`. -/
theorem K0.exists_isBar (ν : Multiset I) : ∃ β, K0.IsBar c Q ν β := by
  refine ⟨KTheory.GradedK0.dualHom (psi Q ν).toAddMonoidHom (psi_mul Q)
    (fun _ _ hx => psi_mem_grading Q c hc.out hx), ?_⟩
  intro ι _ d p hp hd r hr hdr h
  have hr' : r = IdemModule.dual (psi Q ν).toAddMonoidHom p := Matrix.ext fun i j => h i j
  subst hr'
  exact KTheory.GradedK0.dualHom_ofIdem (psi Q ν).toAddMonoidHom (psi_mul Q)
    (fun _ _ hx => psi_mem_grading Q c hc.out hx) (P := ⟨d, p, hp, hd⟩)

/-- The bar involution of `K₀(R) = ⨁_ν K₀(R(ν))`, induced on each summand by the contravariant
duality `P ↦ Hom(P, R(ν))^ψ` of finitely generated graded projective modules, where the right
module `Hom(P, R(ν))` is made a left module through the antiinvolution `ψ`: the class of the
module `(⊕ᵢ R(ν){dᵢ}) p` cut out by a homogeneous idempotent matrix `p` goes to the class of
its dual, which is cut out by the transpose of `ψ(p)` with the shifts `-dᵢ`.

See more: khovanov-lauda-i p.26
Convention: modules are given by homogeneous idempotent matrices, every finitely generated graded projective module being cut out by one; on each summand the map is the only additive one with these values. -/
noncomputable def K0.bar [DecidableEq I] :
    (⨁ ν, KTheory.GradedK0 (grading c Q ν)) →+ (⨁ ν, KTheory.GradedK0 (grading c Q ν)) :=
  DirectSum.map fun ν => (K0.exists_isBar c Q ν).choose

/-- The content `n₁ i₁ + ⋯ + n_r i_r` of a divided power sequence `i₁^(n₁) ⋯ i_r^(n_r)`. -/
def divContent : List (I × ℕ) → Multiset I
  | [] => 0
  | p :: w => p.2 • ({p.1} : Multiset I) + divContent w

/-- The idempotent `1_i = e_{i₁,n₁} ⊗ ⋯ ⊗ e_{i_r,n_r}` of `R(ν)` of a divided power sequence
`i = i₁^(n₁) ⋯ i_r^(n_r)` of content `ν`: the idempotents `e_{i,n}` of the nilHecke rings
`R(n i)`, placed side by side. -/
noncomputable def divIdem : (w : List (I × ℕ)) → KLRAlgebra Q (divContent w)
  | [] => 1
  | p :: w => juxt Q (p.2 • ({p.1} : Multiset I)) (divContent w)
      (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem w)

/-- The integer `⟨i⟩ = ∑_k n_k (n_k - 1) / 2` of a divided power sequence
`i = i₁^(n₁) ⋯ i_r^(n_r)`. -/
def divShift (w : List (I × ℕ)) : ℤ :=
  (w.map fun p => ((p.2 * (p.2 - 1) / 2 : ℕ) : ℤ)).sum

theorem divIdem_mul_self (w : List (I × ℕ)) : divIdem Q w * divIdem Q w = divIdem Q w := by
  induction w with
  | nil => exact one_mul 1
  | cons p w ih =>
    change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem Q w) *
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem Q w) =
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem Q w)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, nilIdem_mul_self, ih]

omit [Fact (IsHomogeneous c Q)] hc in
theorem divIdem_mem_grading (w : List (I × ℕ)) : divIdem Q w ∈ grading c Q (divContent w) 0 := by
  induction w with
  | nil => exact one_mem_grading c Q _
  | cons p w ih =>
    have h := juxt_mem_grading Q c (nilIdem_mem_grading Q c p.1 p.2) ih
    rwa [add_zero] at h

omit [Fact (IsHomogeneous c Q)] hc in
/-- The matrix of size one with entry `ψ(1_i)` is idempotent. -/
theorem divMatrix_mul_self (w : List (I × ℕ)) :
    (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w)) *
        (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w)) =
      Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w) :=
  Matrix.ext fun _ _ => by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    rw [← psi_mul, divIdem_mul_self]

omit [Fact (IsHomogeneous c Q)] in
/-- The matrix of size one with entry `ψ(1_i)` is homogeneous, for any shift. -/
theorem divMatrix_isHomog (w : List (I × ℕ)) (a : ℤ) :
    IdemModule.IsHomog (grading c Q (divContent w)) (fun _ : Unit => a) (fun _ : Unit => a)
      (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w)) := fun _ _ => by
  have h := psi_mem_grading Q c hc.out (divIdem_mem_grading c Q w)
  simpa [sub_self] using h

/-- The class `[P_i]` in `K₀(R) = ⨁_ν K₀(R(ν))` of the graded projective module
`P_i = R(ν) ψ(1_i) {-⟨i⟩}` of a divided power sequence `i = i₁^(n₁) ⋯ i_r^(n_r)` of content
`ν = n₁ i₁ + ⋯ + n_r i_r`, for a form with `i · i = 2` for every vertex `i`, as the form of a
graph: the summand of `R(ν)` cut out by the idempotent `ψ(1_i)`, where
`1_i = e_{i₁,n₁} ⊗ ⋯ ⊗ e_{i_r,n_r}`, with the grading shifted by `-⟨i⟩`,
`⟨i⟩ = ∑_k n_k (n_k - 1) / 2`. For a sequence without repetitions, all `n_k = 1`, this is
`R(ν) 1_i`, and for a single vertex `i` it is `R(i)`.

See more: khovanov-lauda-i p.28
Convention: this is the class in `K₀(R)` of the module `P_i` that the source defines, the form in which its Proposition 3.4 uses it (`γ` sends `θ_i` to the class of `P_i`); the sequence is a list of pairs `(i_k, n_k)`, the module is cut out by the matrix with one entry `ψ(1_i)` and shift `-⟨i⟩`, and `i · i = 2` -/
noncomputable def K0.divClass [DecidableEq I] [Fact (∀ i, c i i = 2)] (w : List (I × ℕ)) :
    ⨁ ν, K₀ c Q ν :=
  DirectSum.of (K₀ c Q) (divContent w)
    (KTheory.GradedK0.ofMatrix (fun _ : Unit => -divShift w)
      (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w))
      (divMatrix_mul_self Q w) (divMatrix_isHomog c Q w (-divShift w)))

end Symmetric

end Ring

section Comul

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The restriction `1_{ν',ν''} X` of a graded `R(ν' + ν'')`-module `X` is the direct sum of the
outer tensor products `M a ⊠ N a` of graded `R(ν')`-modules `M a` and graded `R(ν'')`-modules
`N a`: there are `k`-bilinear maps `φ a : M a × N a → X` with
`φ a (r m, s n) = ι_{ν',ν''}(r ⊗ s) φ a (m, n)` that add degrees, such that the induced map
`⊕ₐ M a ⊗ N a → X` is injective with image `1_{ν',ν''} X`, the set of `x` with
`1_{ν',ν''} x = x`. -/
def IsRestrictionDecomposition {ν' ν'' : Multiset I}
    (X : GradedModuleCatB (grading c Q (ν' + ν''))) {n : ℕ}
    (M : Fin n → GradedModuleCatB (grading c Q ν'))
    (N : Fin n → GradedModuleCatB (grading c Q ν'')) : Prop :=
  letI (a : Fin n) : Module k (M a) := Module.compHom (M a) (algebraMap k (KLRAlgebra Q ν'))
  letI (a : Fin n) : Module k (N a) := Module.compHom (N a) (algebraMap k (KLRAlgebra Q ν''))
  letI : Module k X := Module.compHom X (algebraMap k (KLRAlgebra Q (ν' + ν'')))
  ∃ φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X,
    (∀ (a : Fin n) (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M a) (x : N a),
      φ a (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ a m x) ∧
    (∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d')) ∧
    Function.Injective (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) ∧
    ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a)) t = x) ↔
      splitIdem Q ν' ν'' • x = x

/-- The linear map `Δ : K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` is induced by restriction:
the restriction of every finitely generated graded projective `R(ν' + ν'')`-module `X` is a
finite direct sum of outer tensor products `M a ⊠ N a` of finitely generated graded projective
modules, and for every such decomposition `Δ [X] = ∑ₐ [M a] ⊗ [N a]`. There is at most one
such map. -/
def IsRestriction (ν' ν'' : Multiset I)
    (Δ : K₀ c Q (ν' + ν'') →ₗ[LaurentPolynomial ℤ]
      K₀ c Q ν' ⊗[LaurentPolynomial ℤ] K₀ c Q ν'') : Prop :=
  (∀ X : GradedModuleCatB (grading c Q (ν' + ν'')), isFGProjective (grading c Q (ν' + ν'')) X →
    ∃ (n : ℕ) (M : Fin n → GradedModuleCatB (grading c Q ν'))
      (N : Fin n → GradedModuleCatB (grading c Q ν'')),
      (∀ a, isFGProjective (grading c Q ν') (M a)) ∧
      (∀ a, isFGProjective (grading c Q ν'') (N a)) ∧ IsRestrictionDecomposition c Q X M N) ∧
  ∀ (X : GradedModuleCatB (grading c Q (ν' + ν'')))
    (hX : isFGProjective (grading c Q (ν' + ν'')) X) (n : ℕ)
    (M : Fin n → GradedModuleCatB (grading c Q ν'))
    (N : Fin n → GradedModuleCatB (grading c Q ν''))
    (hM : ∀ a, isFGProjective (grading c Q ν') (M a))
    (hN : ∀ a, isFGProjective (grading c Q ν'') (N a)),
    IsRestrictionDecomposition c Q X M N →
      Δ (KTheory.GradedK0.of X hX) =
        ∑ a, (KTheory.GradedK0.of (M a) (hM a) : K₀ c Q ν') ⊗ₜ[LaurentPolynomial ℤ]
          (KTheory.GradedK0.of (N a) (hN a) : K₀ c Q ν'')

/-- The linear map `Δ : K₀(R) → K₀(R) ⊗ K₀(R)` on `K₀(R) = ⨁_ν K₀(R(ν))`, for a field `k`, is
the comultiplication `[Res]` induced by the restriction functors: there are linear maps
`res ν' ν'' : K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))`, each induced by the restriction functor
`X ↦ 1_{ν',ν''} X` (the class of a module `X` goes to the class of its restriction, where the
class of an outer tensor product `M ⊠ N` is `[M] ⊗ [N]`), and on the summand `K₀(R(ν))` the map
`Δ` is the sum of the maps `res ν' ν''` over the pairs `(ν', ν'')` with `ν' + ν'' = ν`. There is
at most one such map.

See more: khovanov-lauda-i p.3
See more: khovanov-lauda-i p.35
Convention: a property that determines the map, no map being chosen; as the source takes the map induced by restriction to be a sum of maps into `K₀(R(ν)) ⊗ K₀(R(ν'))`, the class of a restricted module is read there, from its decomposition into outer tensor products of projectives (its Proposition 2.19). -/
def K0.IsComul [DecidableEq I] (Δ : (⨁ ν, K₀ c Q ν) →ₗ[LaurentPolynomial ℤ]
    (⨁ ν, K₀ c Q ν) ⊗[LaurentPolynomial ℤ] (⨁ ν, K₀ c Q ν)) : Prop :=
  ∃ res : ∀ ν' ν'' : Multiset I, K₀ c Q (ν' + ν'') →ₗ[LaurentPolynomial ℤ]
      K₀ c Q ν' ⊗[LaurentPolynomial ℤ] K₀ c Q ν'',
    (∀ ν' ν'', IsRestriction c Q ν' ν'' (res ν' ν'')) ∧
    ∀ (ν : Multiset I) (x : K₀ c Q ν),
      Δ (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν x) =
        ∑ p ∈ (Multiset.antidiagonal ν).toFinset,
          TensorProduct.map (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) p.1)
            (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) p.2)
            (res p.1 p.2 (DirectSum.component (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q)
              (p.1 + p.2) (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I) (K₀ c Q) ν x)))

end Comul

section Pairing

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The component of degree `N` of `P^ψ ⊗_{R(ν)} P'`, for the graded modules
`P = (⊕ᵢ R(ν){dᵢ}) p` and `P' = (⊕ⱼ R(ν){d'ⱼ}) p'` cut out by matrices `p`, `p'`: the space of
matrices `u` with `ψ(p)ᵀ u p' = u` whose entry `u i j` has degree `N - dᵢ - d'ⱼ`. The tensor
`v ⊗ w` of row vectors corresponds to the matrix with entries `ψ(v i) * w j`. -/
def pairSpace (ν : Multiset I) {ι ι' : Type} [Fintype ι] [Fintype ι'] (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν))
    (N : ℤ) : Submodule k (Matrix ι ι' (KLRAlgebra Q ν)) where
  carrier := {u | (Matrix.of fun i j => psi Q ν (p j i)) * u * p' = u ∧
    ∀ i j, u i j ∈ grading c Q ν (N - d i - d' j)}
  add_mem' := by
    rintro u u' ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨?_, fun i j => add_mem (hu' i j) (hv' i j)⟩
    rw [Matrix.mul_add, Matrix.add_mul, hu, hv]
  zero_mem' := ⟨by rw [Matrix.mul_zero, Matrix.zero_mul], fun i j => zero_mem _⟩
  smul_mem' := by
    rintro a u ⟨hu, hu'⟩
    refine ⟨?_, fun i j => Submodule.smul_mem _ a (hu' i j)⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hu]

/-- The biadditive map `B` on `K₀(R(ν))`, with values in Laurent series with integer
coefficients, is the graded dimension pairing `([P], [P']) = gdim (P^ψ ⊗_{R(ν)} P')`: for the
modules `P`, `P'` cut out by homogeneous idempotent matrices, the component of each degree `N`
of `P^ψ ⊗_{R(ν)} P'` is finite-dimensional over `k`, and its dimension is the coefficient of
`q ^ N` of the value of `B` on the classes of `P` and `P'`. There is at most one such map. -/
def K0.IsPairing (ν : Multiset I) (B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ) : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν))
    (hp : p * p = p) (hd : IdemModule.IsHomog (grading c Q ν) d d p) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν)) (hp' : p' * p' = p')
    (hd' : IdemModule.IsHomog (grading c Q ν) d' d' p') (N : ℤ),
    Module.Finite k (pairSpace c Q ν d p d' p' N) ∧
      (B (KTheory.GradedK0.ofMatrix d p hp hd)
        (KTheory.GradedK0.ofMatrix d' p' hp' hd')).coeff N =
        (Module.finrank k (pairSpace c Q ν d p d' p' N) : ℤ)

/-- The biadditive map `B` on `K₀(R) = ⨁_ν K₀(R(ν))`, with values in the Laurent series
`ℤ((q))`, is the pairing `( , )`: it is bilinear over `ℤ[q, q⁻¹]`,
`(q x, y) = q (x, y) = (x, q y)`, the summands for different `ν` are orthogonal, and on
`K₀(R(ν))` it is the graded dimension
`([P], [P']) = gdim_k (P^ψ ⊗_{R(ν)} P') = ∑_N dim_k (P^ψ ⊗_{R(ν)} P')_N q ^ N`, where `P^ψ` is
`P` as a right module through the antiinvolution `ψ` and the components `(P^ψ ⊗_{R(ν)} P')_N`
are finite-dimensional. There is at most one such map.

See more: khovanov-lauda-i p.27
See more: khovanov-lauda-i p.35
Convention: the values are integer Laurent series in `q`; a dimension is `Module.finrank`, whose default `0` for an infinite-dimensional space is never used, every component being required to be finite-dimensional; linearity is stated for `q`; modules are cut out by homogeneous idempotent matrices. -/
def K0.IsGdimPairing [DecidableEq I]
    (B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ) : Prop :=
  (∀ x y : ⨁ ν, K₀ c Q ν,
    B ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) y = HahnSeries.single 1 1 * B x y ∧
    B x ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • y) = HahnSeries.single 1 1 * B x y) ∧
  (∀ (ν ν' : Multiset I) (x : K₀ c Q ν) (y : K₀ c Q ν'), ν ≠ ν' →
    B (DirectSum.of (K₀ c Q) ν x) (DirectSum.of (K₀ c Q) ν' y) = 0) ∧
  ∀ ν : Multiset I, K0.IsPairing c Q ν
    ((B.comp (DirectSum.of (K₀ c Q) ν)).compl₂ (DirectSum.of (K₀ c Q) ν))

end Pairing

end KLRAlgebra
