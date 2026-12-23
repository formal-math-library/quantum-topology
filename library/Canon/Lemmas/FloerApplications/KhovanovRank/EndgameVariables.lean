/-
Putting null-homotopic variables of a polynomial complex to zero.
-/
import Canon.Lemmas.Dowlin.TildeEndgame
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Complexes over a polynomial ring with null-homotopic variables

Let a square-zero matrix over `k[X_j : j ∈ ι]` have every variable null-homotopic.  Then its
homology is finite-dimensional over the field `k` and that of its constant part is
`2 ^ |ι|` times as large.  In a weighted grid complex of a diagram of a knot with weight one off
the marks, the weights of any two `O`s are homotopic, and so are those of any two `X`s; so when
one of each is zero every weight of a mark is null-homotopic.

## Main results

* `FarFloer.KhovanovRank.finite_and_finrank_homologyIn_constantCoeff`: killing the variables.
* `FarFloer.KhovanovRank.weights_mem_nullScalars`: the homotopies of a weighted grid.
-/

open Finset MvPolynomial MonomialGenerators

namespace FarFloer.KhovanovRank

section Scalars

variable {A σ : Type*} [CommRing A] [Fintype σ] [DecidableEq σ]

/-- The scalars that are null-homotopic for a square matrix. -/
def nullScalars (M : Matrix σ σ A) : Ideal A where
  carrier := {a | ∃ H, M * H + H * M = a • (1 : Matrix σ σ A)}
  add_mem' := fun {a b} ⟨H, hH⟩ ⟨H', hH'⟩ =>
    ⟨H + H', by rw [mul_add, add_mul, add_add_add_comm, hH, hH', add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c a ⟨H, hH⟩ =>
    ⟨c • H, by rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hH, smul_smul, smul_eq_mul]⟩

/-- Membership in `nullScalars`. -/
theorem mem_nullScalars {M : Matrix σ σ A} {a : A} :
    a ∈ nullScalars M ↔ ∃ H, M * H + H * M = a • (1 : Matrix σ σ A) :=
  Iff.rfl

end Scalars

section Kill

variable {k : Type} [Field k] {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Families of polynomials as combinations of monomial generators. -/
noncomputable def generatorsEquiv (k ι σ : Type) [Field k] [Fintype ι] [Fintype σ] :
    ((σ × (ι → ℕ)) →₀ k) ≃ₗ[k] (σ → MvPolynomial ι k) :=
  (((Pi.basis fun _ : σ => (basisMonomials ι k).reindex Finsupp.equivFunOnFinite).reindex
    (Equiv.sigmaEquivProd σ (ι → ℕ))).repr).symm

omit [DecidableEq ι] in
/-- The value of `generatorsEquiv` on a generator. -/
theorem generatorsEquiv_single [DecidableEq σ] (x : σ) (m : ι → ℕ) (c : k) :
    generatorsEquiv k ι σ (Finsupp.single (x, m) c) =
      Pi.single x (monomial (Finsupp.equivFunOnFinite.symm m) c) := by
  rw [generatorsEquiv, Module.Basis.repr_symm_single, Module.Basis.reindex_apply]
  funext y
  simp [Pi.basis_apply, Pi.single_apply, smul_monomial]

omit [DecidableEq ι] in
/-- The operator of a matrix on monomial generators is its product with families of
polynomials. -/
theorem generatorsEquiv_comp_polyOp (M : Matrix σ σ (MvPolynomial ι k)) :
    ((Matrix.vecMulLinear M).restrictScalars k) ∘ₗ (generatorsEquiv k ι σ).toLinearMap =
      (generatorsEquiv k ι σ).toLinearMap ∘ₗ polyOp M := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨x, m⟩ := p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply, polyOp_single, one_smul,
    map_sum, generatorsEquiv_single, Matrix.single_vecMul]
  have key : ∀ (y : σ) (P : MvPolynomial ι k), generatorsEquiv k ι σ (generatorMap y m P) =
      Pi.single y (monomial (Finsupp.equivFunOnFinite.symm m) 1 * P) := fun y P => by
    induction P using MvPolynomial.induction_on' with
    | monomial e c =>
      have he : Finsupp.equivFunOnFinite.symm (m + ⇑e) = Finsupp.equivFunOnFinite.symm m + e :=
        Finsupp.ext fun i => by simp
      rw [generatorMap_monomial, generatorsEquiv_single, monomial_mul, one_mul, he]
    | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add, Pi.single_add]
  funext z
  simp only [key, Finset.sum_apply]
  simp [Pi.single_apply, Matrix.row]

omit [DecidableEq ι] [Fintype ι] [Fintype σ] in
/-- All generators, for the trivial grading. -/
theorem piece_empty_eq_top :
    piece k (fun _ : σ × (ι → ℕ) => ()) ∅ () = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_piece.2 fun _ _ => ⟨fun i hi => absurd hi (notMem_empty i), rfl⟩

omit [DecidableEq ι] [Fintype σ] in
/-- The generators without variables are the states. -/
theorem piece_univ_eq_map :
    piece k (fun _ : σ × (ι → ℕ) => ()) univ () =
      (⊤ : Submodule k (σ →₀ k)).map
        (Finsupp.lmapDomain k k fun x : σ => (x, (0 : ι → ℕ))) := by
  rw [← Finsupp.supported_univ, Finsupp.lmapDomain_supported, piece]
  refine congrArg (Finsupp.supported k k) (Set.ext fun p => ⟨fun hp => ?_, ?_⟩)
  · exact ⟨p.1, trivial, Prod.ext rfl (funext fun i => (hp.1 i (mem_univ i)).symm)⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨fun i _ => rfl, rfl⟩

omit [DecidableEq ι] in
/-- The homology of a polynomial matrix on generators is that on families of polynomials. -/
theorem nonempty_homologyIn_polyOp (M : Matrix σ σ (MvPolynomial ι k)) :
    Nonempty (SubquotientHomology.homologyIn (polyOp M)
        (piece k (fun _ : σ × (ι → ℕ) => ()) ∅ ()) (piece k (fun _ => ()) ∅ ()) ≃ₗ[k]
      SubquotientHomology.homologyIn ((Matrix.vecMulLinear M).restrictScalars k) ⊤ ⊤) := by
  obtain ⟨e⟩ := SubquotientHomology.nonempty_homologyIn_map (generatorsEquiv k ι σ).toLinearMap
    (generatorsEquiv k ι σ).injective (polyOp M) ((Matrix.vecMulLinear M).restrictScalars k)
    (generatorsEquiv_comp_polyOp M) ⊤ ⊤
  rw [Submodule.map_top, LinearEquiv.range] at e
  rw [piece_empty_eq_top]
  exact ⟨e⟩

/-- Putting all variables to zero leaves the constant coefficient. -/
theorem killHom_univ (P : MvPolynomial ι k) : killHom univ P = C (constantCoeff P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [killHom_monomial, constantCoeff_eq, coeff_monomial]
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg fun h => he (Finsupp.ext fun i => h i (mem_univ i)), if_neg he, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- **Killing null-homotopic variables.**  If every variable is null-homotopic for the square-zero
matrix `M`, its homology is finite-dimensional, and `2 ^ |ι|` copies of it make up that of a
matrix `M₀` over `k` with which the constant part of `M` agrees. -/
theorem finite_and_finrank_homologyIn_constantCoeff [DecidableEq σ]
    (M : Matrix σ σ (MvPolynomial ι k)) (hM : M * M = 0) (hnull : ∀ j, X j ∈ nullScalars M)
    (W : (σ →₀ k) →ₗ[k] (σ →₀ k))
    (hW : ∀ x y, constantCoeff (M x y) = W (Finsupp.single x 1) y) :
    Module.Finite k
        (SubquotientHomology.homologyIn ((Matrix.vecMulLinear M).restrictScalars k) ⊤ ⊤) ∧
      Module.finrank k (SubquotientHomology.homologyIn W ⊤ ⊤) =
        2 ^ Fintype.card ι * Module.finrank k
          (SubquotientHomology.homologyIn ((Matrix.vecMulLinear M).restrictScalars k) ⊤ ⊤) := by
  let d : Finset ι → _ := fun Z => polyOp (M.map (killHom Z))
  let deg : σ × (ι → ℕ) → Unit := fun _ => ()
  have hfix : ∀ (Z : Finset ι) (N : Matrix σ σ (MvPolynomial ι k)),
      (N.map (killHom Z)).map (killHom Z) = N.map (killHom Z) :=
    fun Z N => by ext x y; simp [killHom_killHom]
  have hpres : ∀ (Z : Finset ι) (N : Matrix σ σ (MvPolynomial ι k)) (c : (σ × (ι → ℕ)) →₀ k),
      c ∈ piece k deg Z () → polyOp (N.map (killHom Z)) c ∈ piece k deg Z () := fun Z N c hc => by
    -- the entries are free of the killed variables, so killing them fixes the image
    have hfree : ∀ (b : (σ × (ι → ℕ)) →₀ k),
        b ∈ piece k deg Z () ↔ ∀ j ∈ Z, killVar k σ j b = b := fun b => by
      rw [mem_piece]
      refine ⟨fun h j hj => killVar_eq_self j b fun p hp => (h p hp).1 j hj,
        fun h p hp => ⟨fun i hi => ?_, rfl⟩⟩
      by_contra hne
      have hb := DFunLike.congr_fun (h i hi) p
      rw [killVar_apply, if_neg hne] at hb
      exact hp hb.symm
    refine (hfree _).2 fun j hj => ?_
    have hkill : (N.map (killHom Z)).map (killHom {j}) = N.map (killHom Z) := by
      ext x y
      rw [Matrix.map_apply, Matrix.map_apply, killHom_killHom,
        union_eq_left.2 (singleton_subset_iff.2 hj)]
    rw [← LinearMap.comp_apply, killVar_comp_polyOp, hkill, LinearMap.comp_apply,
      (hfree c).1 hc j hj]
  have hkX : ∀ (Z : Finset ι) (i : ι), killHom Z (X i : MvPolynomial ι k) =
      if i ∈ Z then 0 else X i := fun Z i => by simp [killHom]
  have hstep : ∀ Z : Finset ι, ∅ ⊆ Z → ∀ j, j ∉ Z →
      d Z ∘ₗ d Z = 0 ∧ mulVar k σ j ∘ₗ d Z = d Z ∘ₗ mulVar k σ j ∧
      killVar k σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar k σ j ∧
      (∀ b, ∀ v ∈ piece k deg Z b, d Z v ∈ piece k deg Z (b + ())) ∧
      ∃ H, d Z ∘ₗ H + H ∘ₗ d Z = mulVar k σ j ∧
        ∀ b, ∀ v ∈ piece k deg Z b, H v ∈ piece k deg Z (b + (() - ())) := by
    intro Z _ j hj
    refine ⟨?_, mulVar_comp_polyOp _ j, ?_, fun b v hv => hpres Z M v hv, ?_⟩
    · simp only [d]
      rw [← polyOp_mul, ← Matrix.map_mul, hM, Matrix.map_zero _ (map_zero _), polyOp_zero]
    · simp only [d]
      rw [killVar_comp_polyOp]
      congr 2
      ext x y
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, killHom_killHom, insert_eq,
        union_comm]
    · obtain ⟨H, hE⟩ := mem_nullScalars.1 (hnull j)
      refine ⟨polyOp (H.map (killHom Z)), ?_, fun b v hv => hpres Z H v hv⟩
      have hE' := congrArg (fun N : Matrix σ σ _ => N.map (killHom Z)) hE
      simp only [Matrix.map_add _ (map_add _), Matrix.map_mul] at hE'
      simp only [d]
      rw [← polyOp_mul, ← polyOp_mul, ← polyOp_add, add_comm (H.map (killHom Z) * _), hE',
        ← polyOp_X_smul_one]
      congr 1
      ext x y
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_mul,
        hkX, if_neg hj, apply_ite (killHom Z), map_one, map_zero]
  obtain ⟨e⟩ := nonempty_linearEquiv_pi_subsets d (fun _ => ()) () (fun _ _ => rfl) ∅ hstep
    univ (disjoint_empty_left _) ()
  rw [empty_union] at e
  have h0 : M.map (killHom (∅ : Finset ι)) = M := by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.map_apply]
    exact (congrArg (fun f => f (M x y)) (by ext <;> simp [killHom] :
      killHom (k := k) (∅ : Finset ι) = RingHom.id _))
  obtain ⟨e₀⟩ := nonempty_homologyIn_polyOp M
  -- the constant part
  have hinj : Function.Injective (Finsupp.lmapDomain k k fun x : σ => (x, (0 : ι → ℕ))) :=
    Finsupp.mapDomain_injective fun x y h => congrArg Prod.fst h
  have hinter : d univ ∘ₗ Finsupp.lmapDomain k k (fun x : σ => (x, (0 : ι → ℕ))) =
      Finsupp.lmapDomain k k (fun x : σ => (x, (0 : ι → ℕ))) ∘ₗ W := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, d, polyOp_single, one_smul, Matrix.map_apply, killHom_univ]
    conv_rhs => rw [← Finsupp.univ_sum_single (W (Finsupp.single x 1))]
    rw [Finsupp.mapDomain_finsetSum]
    refine sum_congr rfl fun y _ => ?_
    rw [Finsupp.mapDomain_single, hW, ← monomial_zero', generatorMap_monomial, Finsupp.coe_zero,
      add_zero]
  obtain ⟨e₁⟩ := SubquotientHomology.nonempty_homologyIn_map _ hinj W (d univ) hinter ⊤ ⊤
  rw [← piece_univ_eq_map] at e₁
  -- every factor is the homology of `M`
  have hd0 : d ∅ = polyOp M := congrArg polyOp h0
  have hfac : ∀ T : {T : Finset ι // T ⊆ univ}, Nonempty
      (pieceHomology (d ∅) deg () ∅ (() - ∑ _j ∈ T.1, (() - ())) ≃ₗ[k]
        SubquotientHomology.homologyIn ((Matrix.vecMulLinear M).restrictScalars k) ⊤ ⊤) :=
    fun T => by
      obtain ⟨c⟩ := nonempty_pieceHomology_congr (deg := deg) (d ∅) () ∅
        (Subsingleton.elim (() - ∑ _j ∈ T.1, (() - ())) ())
      rw [hd0] at c ⊢
      exact ⟨c.trans e₀⟩
  let f := (e₁.trans e).trans (LinearEquiv.piCongrRight fun T => (hfac T).some)
  have : Module.Finite k (SubquotientHomology.homologyIn W ⊤ ⊤) := inferInstance
  have hfin := Module.Finite.equiv f
  have : Module.Finite k
      (SubquotientHomology.homologyIn ((Matrix.vecMulLinear M).restrictScalars k) ⊤ ⊤) :=
    Module.Finite.of_surjective
      (LinearMap.proj (R := k) (φ := fun _ : {T : Finset ι // T ⊆ univ} =>
        SubquotientHomology.homologyIn ((Matrix.vecMulLinear M).restrictScalars k) ⊤ ⊤)
        ⟨∅, empty_subset _⟩) (LinearMap.proj_surjective _)
  refine ⟨this, f.finrank_eq.trans ((Module.finrank_pi_fintype k).trans ?_)⟩
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_of_subtype (univ : Finset ι).powerset (fun T => mem_powerset), card_powerset,
    Finset.card_univ]

end Kill

section Grid

variable {n : ℕ} {A : Type*} [CommRing A] {G : Grid.Diagram n} (S : Grid.SignAssignment n)
  {w : Fin n × Fin n → A} (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1)

include h1

/-- The derivative of the potential at the `X` of a column: the two `O`s next to it. -/
theorem potentialDerivative_X (i : Fin n) :
    Grid.potentialDerivative w (i, G.X i) =
      w (G.O.symm (G.X i), G.O (G.O.symm (G.X i))) - w (i, G.O i) := by
  unfold Grid.potentialDerivative
  congr 1
  · rw [Fintype.prod_eq_single (G.O.symm (G.X i)) fun c hc => ?_,
      Function.update_of_ne (by simp [G.symm_O_X_ne i]), Equiv.apply_symm_apply]
    by_cases hi : c = i
    · subst hi; exact Function.update_self ..
    · rw [Function.update_of_ne (by simp [hi])]
      exact h1 _ (fun h : G.X i = G.O c => hc (by rw [h, Equiv.symm_apply_apply]))
        fun h => hi (G.X.injective h).symm
  · rw [Fintype.prod_eq_single (G.O i) fun r hr => ?_,
      Function.update_of_ne (by simp [G.O_ne_X i])]
    by_cases hX : r = G.X i
    · subst hX; exact Function.update_self ..
    · rw [Function.update_of_ne (by simp [hX])]
      exact h1 _ hr hX

/-- The derivative of the potential at the `O` of a column: the two `X`s next to it. -/
theorem potentialDerivative_O (i : Fin n) :
    Grid.potentialDerivative w (i, G.O i) =
      w (G.X.symm (G.O i), G.X (G.X.symm (G.O i))) - w (i, G.X i) := by
  have hne : G.X.symm (G.O i) ≠ i := fun h =>
    G.O_ne_X i (G.X.symm.injective (by rw [h, Equiv.symm_apply_apply]))
  unfold Grid.potentialDerivative
  congr 1
  · rw [Fintype.prod_eq_single (G.X.symm (G.O i)) fun c hc => ?_,
      Function.update_of_ne (by simp [hne]), Equiv.apply_symm_apply]
    by_cases hi : c = i
    · subst hi; exact Function.update_self ..
    · rw [Function.update_of_ne (by simp [hi])]
      exact h1 _ (fun h => hi (G.O.injective h).symm)
        fun h : G.O i = G.X c => hc (by rw [h, Equiv.symm_apply_apply])
  · rw [Fintype.prod_eq_single (G.X i) fun r hr => ?_,
      Function.update_of_ne (by simp [(G.O_ne_X i).symm])]
    by_cases hO : r = G.O i
    · subst hO; exact Function.update_self ..
    · rw [Function.update_of_ne (by simp [hO])]
      exact h1 _ hO hr

/-- **Homotopies in a weighted grid of a knot.**  When the weight of some `O` and that of some `X`
vanish, the weight of every mark is null-homotopic. -/
theorem weights_mem_nullScalars (hn : 2 ≤ n) (hG : ∀ i j, G.comp i = G.comp j)
    (hO : ∃ a, w (a, G.O a) = 0) (hX : ∃ b, w (b, G.X b) = 0) (i : Fin n) :
    w (i, G.O i) ∈ nullScalars (Grid.weightedMatrix S w) ∧
      w (i, G.X i) ∈ nullScalars (Grid.weightedMatrix S w) := by
  set N := nullScalars (Grid.weightedMatrix S w) with hN
  have hstep : ∀ v, Grid.potentialDerivative w v ∈ N := fun v =>
    mem_nullScalars.2 ⟨_, Grid.weightedMatrix_mul_cellDerivative_add S hn w v⟩
  have hstepO : ∀ c, w (c, G.O c) - w (G.next c, G.O (G.next c)) ∈ N := fun c => by
    have h := hstep (G.next c, G.X (G.next c))
    have e : G.O.symm (G.X (G.next c)) = c := by simp [Grid.Diagram.next]
    rwa [potentialDerivative_X h1, e] at h
  have hstepX : ∀ c, w (G.next c, G.X (G.next c)) - w (c, G.X c) ∈ N := fun c => by
    have h := hstep (c, G.O c)
    rwa [potentialDerivative_O h1] at h
  have hchain : ∀ (c j : Fin n), w (j, G.O j) - w (c, G.O c) ∈ N ∧
      w (j, G.X j) - w (c, G.X c) ∈ N := fun c j => by
    have hcj : Equiv.Perm.SameCycle G.next c j := Quotient.exact (hG c j)
    obtain ⟨m, rfl⟩ := hcj.exists_nat_pow_eq
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ihO, ihX⟩ := ih ⟨m, by simp⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
      generalize (G.next ^ m) c = a at *
      refine ⟨?_, ?_⟩
      · have := N.sub_mem ihO (hstepO a)
        rwa [sub_sub_sub_cancel_left] at this
      · have := N.add_mem (hstepX a) ihX
        rwa [sub_add_sub_cancel] at this
  obtain ⟨a, ha⟩ := hO
  obtain ⟨b, hb⟩ := hX
  exact ⟨by simpa [ha] using (hchain a i).1, by simpa [hb] using (hchain b i).2⟩

end Grid

end FarFloer.KhovanovRank
