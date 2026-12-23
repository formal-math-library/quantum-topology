import Canon.Lemmas.Cluster.QuantumDoubleInvolution

/-!
# Relabellings of the quantum torus algebra of the double of a feed

A bijection `σ` of the index sets of two feeds that carries the matrix and the multipliers of
the first to those of the second induces an isomorphism of the skew fields of fractions of the
quantum torus algebras of their doubles, which relabels the generators: `B' (σ a) ↦ B a` and
`X' (σ a) ↦ X a`. The quantum mutation of the double is natural under relabellings, and a
quantum mutation preceded by a relabelling is the quantum mutation along a bijection of the
index sets.

## Main definitions

* `Cluster.IsQuantumDouble.relabelEquiv f f₂ σ`: the relabelling isomorphism.
* `Cluster.IsQuantumDouble.mutationImageGen f k w`: the image of the generator of a lattice
  vector `w` under the quantum mutation of the double in the direction `k`.
* `Cluster.IsQuantumDouble.relabelMutation f f₂ k μ`: the quantum mutation of the double along
  a bijection `μ` of the index sets.

## Main results

* `relabelEquiv_mutationImageGen`: the quantum mutation of the double is natural under
  relabellings.
* `relabelEquiv_relabelEquiv`, `relabelMutation_relabelEquiv`, `relabelEquiv_relabelMutation`,
  `relabelMutation_relabelMutation`: the relations between relabellings and quantum mutations
  that hold for all feeds.
* `star_relabelEquiv`, `mapsTo_relabelEquiv`: relabellings commute with the involutions and are
  subtraction-free.
-/

noncomputable section

namespace Cluster

namespace IsQuantumDouble

open Feed Feed.QuantumTorus

section Lattice

variable {A B C : Type*}

/-- The isomorphism of lattices `ℤ ^ B ≃ ℤ ^ A` of a bijection `σ : A ≃ B`: a vector `v` goes
to the vector with the entry `v (σ a)` at `a`. -/
def relabelLattice (σ : A ≃ B) : (B → ℤ) ≃+ (A → ℤ) where
  toFun v := v ∘ σ
  invFun w := w ∘ σ.symm
  left_inv v := by
    ext b
    simp
  right_inv w := by
    ext a
    simp
  map_add' _ _ := rfl

/-- The entries of the relabelled vector. -/
theorem relabelLattice_apply (σ : A ≃ B) (v : B → ℤ) (a : A) :
    relabelLattice σ v a = v (σ a) :=
  rfl

/-- Relabellings of vectors compose. -/
theorem relabelLattice_trans (σ : A ≃ B) (τ : B ≃ C) (v : C → ℤ) :
    relabelLattice σ (relabelLattice τ v) = relabelLattice (σ.trans τ) v :=
  rfl

/-- The relabelling of a basis vector. -/
theorem relabelLattice_single [DecidableEq A] [DecidableEq B] (σ : A ≃ B) (b : B) :
    relabelLattice σ (Pi.single b 1) = Pi.single (σ.symm b) 1 := by
  ext a
  rw [relabelLattice_apply, Pi.single_apply, Pi.single_apply]
  simp [Equiv.eq_symm_apply]

end Lattice

section Form

variable {A B : Type*} [Finite A] [Finite B]

/-- Feeds with the same multipliers, up to a bijection of the index sets, have the same least
common multiple of the multipliers. -/
theorem lcmD_congr (i : Feed A) (j : Feed B) (σ : A ≃ B) (hd : ∀ a, j.d (σ a) = i.d a) :
    lcmD j = lcmD i := by
  have hrange : Set.range j.d = Set.range i.d := by
    ext n
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨σ.symm c, by rw [← hd, Equiv.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨σ a, hd a⟩
  unfold lcmD
  congr 1
  ext n
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hrange]

/-- The relabelling of vectors along an isomorphism of feeds carries the form of the second
feed to that of the first. -/
theorem form_relabelLattice (i : Feed A) (j : Feed B) (σ : A ≃ B)
    (hε : ∀ a b, j.ε (σ a) (σ b) = i.ε a b) (hd : ∀ a, j.d (σ a) = i.d a) (u v : B → ℤ) :
    i.torusForm (relabelLattice σ u) (relabelLattice σ v) = j.torusForm u v := by
  classical
  have key : (i.torusForm.comp (relabelLattice σ).toAddMonoidHom).compl₂
      (relabelLattice σ).toAddMonoidHom = j.torusForm := by
    refine form_ext fun a b => ?_
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    rw [relabelLattice_single, relabelLattice_single, torusForm_single, torusForm_single,
      scaledSkew, scaledSkew, ← hε, ← hd, lcmD_congr i j σ hd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  exact DFunLike.congr_fun (DFunLike.congr_fun key u) v

end Form

section Relabel

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
  [DecidableEq K]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The entries of the relabelled vector of the double lattice at the generators `B`. -/
theorem relabelLattice_sumCongr_inl (σ : I ≃ J) (v : J ⊕ J → ℤ) (a : I) :
    relabelLattice (Equiv.sumCongr σ σ) v (Sum.inl a) = v (Sum.inl (σ a)) :=
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The entries of the relabelled vector of the double lattice at the generators `X`. -/
theorem relabelLattice_sumCongr_inr (σ : I ≃ J) (v : J ⊕ J → ℤ) (a : I) :
    relabelLattice (Equiv.sumCongr σ σ) v (Sum.inr a) = v (Sum.inr (σ a)) :=
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
/-- Relabellings of vectors of the double lattices compose. -/
theorem relabelLattice_sumCongr_trans (σ : I ≃ J) (τ : J ≃ K) (v : K ⊕ K → ℤ) :
    relabelLattice (Equiv.sumCongr σ σ) (relabelLattice (Equiv.sumCongr τ τ) v) =
      relabelLattice (Equiv.sumCongr (σ.trans τ) (σ.trans τ)) v := by
  ext (a | a) <;> rfl

omit [DecidableEq I] [DecidableEq J] in
/-- An isomorphism of feeds is an isomorphism of their doubles: the matrices. -/
theorem doubleFeed_ε_sumCongr (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (a b : I ⊕ I) :
    (doubleFeed f₂).ε (Equiv.sumCongr σ σ a) (Equiv.sumCongr σ σ b) = (doubleFeed f).ε a b := by
  classical
  rcases a with a | a <;> rcases b with b | b
  · simp [doubleFeed]
  · simp [doubleFeed, Matrix.one_apply]
  · simp [doubleFeed, Matrix.one_apply]
  · simpa [doubleFeed] using hε a b

omit [DecidableEq I] [DecidableEq J] in
/-- An isomorphism of feeds is an isomorphism of their doubles: the multipliers. -/
theorem doubleFeed_d_sumCongr (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hd : ∀ a, f₂.d (σ a) = f.d a) (a : I ⊕ I) :
    (doubleFeed f₂).d (Equiv.sumCongr σ σ a) = (doubleFeed f).d a := by
  rcases a with a | a
  · simpa [doubleFeed] using hd a
  · simpa [doubleFeed] using hd a

/-- The relabelling isomorphism of the skew fields of fractions of the quantum torus algebras
of the doubles of two feeds, for a bijection `σ` of the index sets that carries the matrix and
the multipliers of the feed `f` to those of the feed `f₂`: it sends the generator of a vector
`v` of the lattice of `f₂` to the generator of the relabelled vector, so that
`B' (σ a) ↦ B a` and `X' (σ a) ↦ X a`. -/
def relabelEquiv (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a) :
    (doubleFeed f₂).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField :=
  monomialEquiv (relabelLattice (Equiv.sumCongr σ σ))
    (form_relabelLattice (doubleFeed f) (doubleFeed f₂) (Equiv.sumCongr σ σ)
      (doubleFeed_ε_sumCongr f f₂ σ hε) (doubleFeed_d_sumCongr f f₂ σ hd))

omit [DecidableEq I] [DecidableEq J] in
/-- The values of the relabelling isomorphism on the generators. -/
theorem relabelEquiv_gen (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a)
    (v : J ⊕ J → ℤ) :
    relabelEquiv f f₂ σ hε hd (gen f₂ v) = gen f (relabelLattice (Equiv.sumCongr σ σ) v) :=
  monomialEquiv_e _ _ v

omit [DecidableEq I] [DecidableEq J] in
/-- The relabelling isomorphism sends `B' (σ a)` to `B a`. -/
theorem relabelEquiv_B (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a) (a : I) :
    relabelEquiv f f₂ σ hε hd (B f₂ (σ a)) = B f a := by
  classical
  have h : (Equiv.sumCongr σ σ).symm (Sum.inl (σ a)) = Sum.inl a := by simp
  rw [B_eq_gen, B_eq_gen, relabelEquiv_gen, relabelLattice_single, h]

omit [DecidableEq I] [DecidableEq J] in
/-- The relabelling isomorphism sends `X' (σ a)` to `X a`. -/
theorem relabelEquiv_X (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a) (a : I) :
    relabelEquiv f f₂ σ hε hd (X f₂ (σ a)) = X f a := by
  classical
  have h : (Equiv.sumCongr σ σ).symm (Sum.inr (σ a)) = Sum.inr a := by simp
  rw [X_eq_gen, X_eq_gen, relabelEquiv_gen, relabelLattice_single, h]

omit [DecidableEq I] [DecidableEq J] in
/-- The relabelling isomorphism fixes `q ^ (1 / N)`. -/
theorem relabelEquiv_qRoot (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a) :
    relabelEquiv f f₂ σ hε hd (Feed.SkewField.qRoot (doubleFeed f₂)) =
      Feed.SkewField.qRoot (doubleFeed f) :=
  (relabelEquiv f f₂ σ hε hd).commutes (T 1)

/-- The relabelling of the vector of `X̃ (σ k)` is the vector of `X̃ k`. -/
theorem relabelLattice_tildeVec (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (k : I) :
    relabelLattice (Equiv.sumCongr σ σ) (tildeVec f₂ (σ k)) = tildeVec f k := by
  ext (a | a)
  · rw [relabelLattice_sumCongr_inl]
    simp [tildeVec, hε]
  · rw [relabelLattice_sumCongr_inr]
    simp [tildeVec, Pi.single_apply]

omit [Fintype I] [Fintype J] in
/-- The relabelling of the basis vector `e (σ k)` is the basis vector `e k`. -/
theorem relabelLattice_single_inr (σ : I ≃ J) (k : I) :
    relabelLattice (Equiv.sumCongr σ σ) (Pi.single (Sum.inr (σ k)) 1) =
      Pi.single (Sum.inr k) 1 := by
  rw [relabelLattice_single]
  simp

omit [Fintype I] [Fintype J] in
/-- The coefficients of the monomial part on the generators `X` under a relabelling. -/
theorem coeffX_relabel (ε : Matrix I I ℤ) (ε₂ : Matrix J J ℤ) (σ : I ≃ J)
    (hε : ∀ a b, ε₂ (σ a) (σ b) = ε a b) (k i : I) :
    coeffX ε₂ (σ k) (σ i) = coeffX ε k i := by
  simp [coeffX, hε]

omit [Fintype I] [Fintype J] in
/-- The coefficients of the monomial part on the generators `B` under a relabelling. -/
theorem coeffB_relabel (ε : Matrix I I ℤ) (ε₂ : Matrix J J ℤ) (σ : I ≃ J)
    (hε : ∀ a b, ε₂ (σ a) (σ b) = ε a b) (k j : I) :
    coeffB ε₂ (σ k) (σ j) = coeffB ε k j := by
  simp [coeffB, hε]

/-- The monomial part of the mutation commutes with relabellings. -/
theorem relabelLattice_latticeMap (ε : Matrix I I ℤ) (ε₂ : Matrix J J ℤ) (σ : I ≃ J)
    (hε : ∀ a b, ε₂ (σ a) (σ b) = ε a b) (k : I) (w : J ⊕ J → ℤ) :
    relabelLattice (Equiv.sumCongr σ σ) (latticeMap ε₂ (σ k) w) =
      latticeMap ε k (relabelLattice (Equiv.sumCongr σ σ) w) := by
  ext (a | a)
  · rw [relabelLattice_sumCongr_inl, latticeMap_apply_inl, latticeMap_apply_inl,
      coeffB_relabel ε ε₂ σ hε]
    rfl
  · rw [relabelLattice_sumCongr_inr, latticeMap_apply_inr, latticeMap_apply_inr,
      ← Equiv.sum_comp σ]
    simp only [coeffX_relabel ε ε₂ σ hε, σ.apply_eq_iff_eq]
    rfl

omit [DecidableEq I] [DecidableEq J] in
/-- The parameter `q_k` under a relabelling. -/
theorem qk_relabel (f : Feed I) (f₂ : Feed J) (σ : I ≃ J) (hd : ∀ a, f₂.d (σ a) = f.d a)
    (k : I) : qk f₂ (σ k) = qk f k := by
  rw [qk, qk, lcmD_congr f f₂ σ hd, hd]

/-- The image of the generator of a vector `w` of the lattice under the quantum mutation of the
double of a feed `f` in the direction `k`: the generator of the image of `w` under the monomial
part, times the dilogarithm ratio of `X̃ k` with the exponent `w (f k)`, times the inverse of
the dilogarithm ratio of `X k` with the exponent `∑ i, ε i k * w (e i) + w (f k)`. -/
def mutationImageGen (f : Feed I) (k : I) (w : I ⊕ I → ℤ) : (doubleFeed f).SkewField :=
  dilogRatio (qk f k) (gen f (tildeVec f k)) (w (Sum.inl k)) *
    ((dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1))
      (∑ i, f.ε i k * w (Sum.inr i) + w (Sum.inl k)))⁻¹ * gen f (latticeMap f.ε k w))

/-- The values of the quantum mutation of the double on the generators. -/
theorem doubleMutation_gen_eq (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (w : I ⊕ I → ℤ) :
    doubleMutation f f' k hd hε (gen f' w) = mutationImageGen f k w :=
  doubleMutation_gen f f' k hd hε w

/-- The quantum mutation of the double is natural under relabellings: the relabelling
isomorphism carries the images of the generators under the quantum mutation of the second feed
in the direction `σ k` to the images of the relabelled generators under the quantum mutation of
the first feed in the direction `k`. -/
theorem relabelEquiv_mutationImageGen (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a) (k : I)
    (w : J ⊕ J → ℤ) :
    relabelEquiv f f₂ σ hε hd (mutationImageGen f₂ (σ k) w) =
      mutationImageGen f k (relabelLattice (Equiv.sumCongr σ σ) w) := by
  have hmap : ∀ y s, relabelEquiv f f₂ σ hε hd (dilogRatio (qk f k) y s) =
      dilogRatio (qk f k) (relabelEquiv f f₂ σ hε hd y) s := fun y s =>
    DilogTwist.map_ratio (relabelEquiv f f₂ σ hε hd).toAlgHom (qk f k) y s
  have hsum : ∑ j, f₂.ε j (σ k) * w (Sum.inr j) =
      ∑ i, f.ε i k * relabelLattice (Equiv.sumCongr σ σ) w (Sum.inr i) := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by rw [hε, relabelLattice_sumCongr_inr]
  unfold mutationImageGen
  rw [qk_relabel f f₂ σ hd, map_mul, map_mul, map_inv₀, hmap, hmap, relabelEquiv_gen,
    relabelEquiv_gen, relabelEquiv_gen, relabelLattice_tildeVec f f₂ σ hε,
    relabelLattice_single_inr, relabelLattice_latticeMap f.ε f₂.ε σ hε, hsum,
    relabelLattice_sumCongr_inl]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The feed on the index set `I` obtained from a feed on `J` along a bijection `μ : I ≃ J`. -/
def pullFeed [Finite I] [Finite J] (μ : I ≃ J) (f₂ : Feed J) : Feed I where
  ε := Matrix.of fun a b => f₂.ε (μ a) (μ b)
  d a := f₂.d (μ a)
  d_pos a := f₂.d_pos (μ a)
  skew a b := f₂.skew (μ a) (μ b)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The matrix of the feed obtained along a bijection. -/
theorem pullFeed_ε [Finite I] [Finite J] (μ : I ≃ J) (f₂ : Feed J) (a b : I) :
    f₂.ε (μ a) (μ b) = (pullFeed μ f₂).ε a b :=
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The multipliers of the feed obtained along a bijection. -/
theorem pullFeed_d [Finite I] [Finite J] (μ : I ≃ J) (f₂ : Feed J) (a : I) :
    f₂.d (μ a) = (pullFeed μ f₂).d a :=
  rfl

/-- The quantum mutation of the double along a bijection `μ` of the index sets, for feeds `f`
and `f₂` such that `μ` carries the mutation of `f` in the direction `k` to `f₂`: the relabelling
along `μ` followed by the quantum mutation of the double of `f` in the direction `k`. -/
def relabelMutation (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a) (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    (doubleFeed f₂).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField :=
  (relabelEquiv (pullFeed μ f₂) f₂ μ (pullFeed_ε μ f₂) (pullFeed_d μ f₂)).trans
    (doubleMutation f (pullFeed μ f₂) k (funext hd) (Matrix.ext hε))

omit [DecidableEq J] in
/-- The values of the quantum mutation of the double along a bijection on the generators. -/
theorem relabelMutation_gen (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a) (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (v : J ⊕ J → ℤ) :
    relabelMutation f f₂ k μ hd hε (gen f₂ v) =
      mutationImageGen f k (relabelLattice (Equiv.sumCongr μ μ) v) := by
  unfold relabelMutation
  rw [AlgEquiv.trans_apply, relabelEquiv_gen, doubleMutation_gen_eq]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
/-- Relabellings compose. -/
theorem relabelEquiv_relabelEquiv (f : Feed I) (f₂ : Feed J) (f₃ : Feed K) (σ : I ≃ J)
    (τ : J ≃ K) (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a)
    (hε' : ∀ a b, f₃.ε (τ a) (τ b) = f₂.ε a b) (hd' : ∀ a, f₃.d (τ a) = f₂.d a)
    (hε'' : ∀ a b, f₃.ε (σ.trans τ a) (σ.trans τ b) = f.ε a b)
    (hd'' : ∀ a, f₃.d (σ.trans τ a) = f.d a) (y : (doubleFeed f₃).SkewField) :
    relabelEquiv f f₂ σ hε hd (relabelEquiv f₂ f₃ τ hε' hd' y) =
      relabelEquiv f f₃ (σ.trans τ) hε'' hd'' y := by
  have h : (relabelEquiv f f₂ σ hε hd).toAlgHom.comp (relabelEquiv f₂ f₃ τ hε' hd').toAlgHom =
      (relabelEquiv f f₃ (σ.trans τ) hε'' hd'').toAlgHom :=
    FractionField.algHom_ext_e fun v =>
      (((congrArg _ (relabelEquiv_gen f₂ f₃ τ hε' hd' v)).trans
        (relabelEquiv_gen f f₂ σ hε hd _)).trans
          (congrArg (gen f) (relabelLattice_sumCongr_trans σ τ v))).trans
            (relabelEquiv_gen f f₃ (σ.trans τ) hε'' hd'' v).symm
  exact DFunLike.congr_fun h y

omit [DecidableEq I] in
/-- The relabelling along the identity is the identity. -/
theorem relabelEquiv_refl (f : Feed I) (hε : ∀ a b, f.ε (Equiv.refl I a) (Equiv.refl I b) = f.ε a b)
    (hd : ∀ a, f.d (Equiv.refl I a) = f.d a) (y : (doubleFeed f).SkewField) :
    relabelEquiv f f (Equiv.refl I) hε hd y = y := by
  have h : (relabelEquiv f f (Equiv.refl I) hε hd).toAlgHom =
      AlgHom.id ℚ[T;T⁻¹] (doubleFeed f).SkewField :=
    FractionField.algHom_ext_e fun v => (relabelEquiv_gen f f (Equiv.refl I) hε hd v).trans
      (congrArg (gen f) (funext fun a => by rcases a with a | a <;> rfl))
  exact DFunLike.congr_fun h y

omit [DecidableEq J] [DecidableEq K] in
/-- A relabelling followed by a quantum mutation along a bijection is the quantum mutation
along the composite bijection. -/
theorem relabelMutation_relabelEquiv (f : Feed I) (f₂ : Feed J) (f₃ : Feed K) (k : I)
    (μ : I ≃ J) (σ : J ≃ K) (hd : ∀ a, f₂.d (μ a) = f.d a)
    (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (hε' : ∀ a b, f₃.ε (σ a) (σ b) = f₂.ε a b) (hd' : ∀ a, f₃.d (σ a) = f₂.d a)
    (hd'' : ∀ a, f₃.d (μ.trans σ a) = f.d a)
    (hε'' : ∀ a b, f₃.ε (μ.trans σ a) (μ.trans σ b) = matrixMutation id f.ε k a b)
    (y : (doubleFeed f₃).SkewField) :
    relabelMutation f f₂ k μ hd hε (relabelEquiv f₂ f₃ σ hε' hd' y) =
      relabelMutation f f₃ k (μ.trans σ) hd'' hε'' y := by
  have h : (relabelMutation f f₂ k μ hd hε).toAlgHom.comp
      (relabelEquiv f₂ f₃ σ hε' hd').toAlgHom =
      (relabelMutation f f₃ k (μ.trans σ) hd'' hε'').toAlgHom :=
    FractionField.algHom_ext_e fun v =>
      (((congrArg _ (relabelEquiv_gen f₂ f₃ σ hε' hd' v)).trans
        (relabelMutation_gen f f₂ k μ hd hε _)).trans
          (congrArg (mutationImageGen f k) (relabelLattice_sumCongr_trans μ σ v))).trans
            (relabelMutation_gen f f₃ k (μ.trans σ) hd'' hε'' v).symm
  exact DFunLike.congr_fun h y

omit [DecidableEq K] in
/-- A quantum mutation along a bijection followed by a relabelling is the quantum mutation
along the composite bijection. -/
theorem relabelEquiv_relabelMutation (f : Feed I) (f₂ : Feed J) (f₃ : Feed K) (σ : I ≃ J)
    (k : I) (μ : J ≃ K) (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a)
    (hd' : ∀ a, f₃.d (μ a) = f₂.d a)
    (hε' : ∀ a b, f₃.ε (μ a) (μ b) = matrixMutation id f₂.ε (σ k) a b)
    (hd'' : ∀ a, f₃.d (σ.trans μ a) = f.d a)
    (hε'' : ∀ a b, f₃.ε (σ.trans μ a) (σ.trans μ b) = matrixMutation id f.ε k a b)
    (y : (doubleFeed f₃).SkewField) :
    relabelEquiv f f₂ σ hε hd (relabelMutation f₂ f₃ (σ k) μ hd' hε' y) =
      relabelMutation f f₃ k (σ.trans μ) hd'' hε'' y := by
  have h : (relabelEquiv f f₂ σ hε hd).toAlgHom.comp
      (relabelMutation f₂ f₃ (σ k) μ hd' hε').toAlgHom =
      (relabelMutation f f₃ k (σ.trans μ) hd'' hε'').toAlgHom :=
    FractionField.algHom_ext_e fun v =>
      (((congrArg _ (relabelMutation_gen f₂ f₃ (σ k) μ hd' hε' v)).trans
        (relabelEquiv_mutationImageGen f f₂ σ hε hd k _)).trans
          (congrArg (mutationImageGen f k) (relabelLattice_sumCongr_trans σ μ v))).trans
            (relabelMutation_gen f f₃ k (σ.trans μ) hd'' hε'' v).symm
  exact DFunLike.congr_fun h y

/-- The quantum mutation of the double along a bijection `μ` in a direction `k`, preceded by the
quantum mutation along the inverse bijection in the direction `μ k`, is the identity. -/
theorem relabelMutation_relabelMutation (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a) (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (hd' : ∀ b, f.d (μ.symm b) = f₂.d b)
    (hε' : ∀ a b, f.ε (μ.symm a) (μ.symm b) = matrixMutation id f₂.ε (μ k) a b)
    (y : (doubleFeed f).SkewField) :
    relabelMutation f f₂ k μ hd hε (relabelMutation f₂ f (μ k) μ.symm hd' hε' y) = y := by
  have hback : f.ε = matrixMutation id (pullFeed μ f₂).ε k := by
    have h1 : (pullFeed μ f₂).ε = matrixMutation id f.ε k := Matrix.ext hε
    rw [h1, matrixMutation_matrixMutation]
  have h : (relabelMutation f f₂ k μ hd hε).toAlgHom.comp
      (relabelMutation f₂ f (μ k) μ.symm hd' hε').toAlgHom =
      AlgHom.id ℚ[T;T⁻¹] (doubleFeed f).SkewField := by
    refine FractionField.algHom_ext_e fun v => ?_
    have h1 : relabelLattice (Equiv.sumCongr μ μ)
        (relabelLattice (Equiv.sumCongr μ.symm μ.symm) v) = v := by
      ext (a | a)
      · rw [relabelLattice_sumCongr_inl, relabelLattice_sumCongr_inl, μ.symm_apply_apply]
      · rw [relabelLattice_sumCongr_inr, relabelLattice_sumCongr_inr, μ.symm_apply_apply]
    have h2 : relabelMutation f f₂ k μ hd hε
        (mutationImageGen f₂ (μ k) (relabelLattice (Equiv.sumCongr μ.symm μ.symm) v)) =
        gen f v := by
      unfold relabelMutation
      rw [AlgEquiv.trans_apply,
        relabelEquiv_mutationImageGen (pullFeed μ f₂) f₂ μ (pullFeed_ε μ f₂) (pullFeed_d μ f₂) k,
        h1, ← doubleMutation_gen_eq (pullFeed μ f₂) f k (funext fun a => (hd a).symm) hback v,
        doubleMutation_doubleMutation]
    exact (congrArg _ (relabelMutation_gen f₂ f (μ k) μ.symm hd' hε' v)).trans h2
  exact DFunLike.congr_fun h y

end Relabel

section Morphism

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial MulOpposite
  DivisionRing

omit [DecidableEq I] [DecidableEq J] in
/-- The relabelling isomorphism commutes with the involutions. -/
theorem star_relabelEquiv (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a)
    (y : (doubleFeed f₂).SkewField) :
    Feed.SkewField.star (doubleFeed f) (relabelEquiv f f₂ σ hε hd y) =
      op (relabelEquiv f f₂ σ hε hd (Feed.SkewField.star (doubleFeed f₂) y).unop) := by
  have hT : Feed.SkewField.star (doubleFeed f)
      (relabelEquiv f f₂ σ hε hd (algebraMap ℚ[T;T⁻¹] (doubleFeed f₂).SkewField (T 1))) =
      op (relabelEquiv f f₂ σ hε hd
        (algebraMap ℚ[T;T⁻¹] (doubleFeed f₂).SkewField (T (-1)))) := by
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
    exact @LaurentSkewField.antiHom_algebraMap_T (I ⊕ I) (Fintype.ofFinite _) laurentRoot
      (Matrix.of (scaledSkew (doubleFeed f))) _ _ _ 1
  exact @LaurentSkewField.antiHom_comm (J ⊕ J) (Fintype.ofFinite _) (Classical.decEq _)
    laurentRoot (Matrix.of (scaledSkew (doubleFeed f₂))) _ _ _ (I ⊕ I) (Fintype.ofFinite _)
    (Classical.decEq _) laurentRoot (Matrix.of (scaledSkew (doubleFeed f))) _ _
    (scaledSkew_antisymm (doubleFeed f₂))
    (relabelEquiv f f₂ σ hε hd : (doubleFeed f₂).SkewField →+* (doubleFeed f).SkewField)
    (fun a => (congrArg _ (relabelEquiv_gen f f₂ σ hε hd _)).trans
      ((star_gen f _).trans (congrArg op (relabelEquiv_gen f f₂ σ hε hd _).symm))) hT y

omit [DecidableEq I] [DecidableEq J] in
/-- The relabelling isomorphism is subtraction-free. -/
theorem mapsTo_relabelEquiv (f : Feed I) (f₂ : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, f₂.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f₂.d (σ a) = f.d a) :
    Set.MapsTo (relabelEquiv f f₂ σ hε hd) (Feed.SkewField.subtractionFree (doubleFeed f₂))
      (Feed.SkewField.subtractionFree (doubleFeed f)) := by
  classical
  refine mapsTo_subtractionFreeClosure
    (relabelEquiv f f₂ σ hε hd : (doubleFeed f₂).SkewField →+* (doubleFeed f).SkewField) ?_
  rintro _ (⟨a, rfl⟩ | rfl)
  · have h : Feed.SkewField.X (doubleFeed f₂) a = gen f₂ (Pi.single a 1) := by
      unfold Feed.SkewField.X gen
      congr!
    change relabelEquiv f f₂ σ hε hd (Feed.SkewField.X (doubleFeed f₂) a) ∈ _
    rw [h, relabelEquiv_gen]
    exact gen_mem_subtractionFree f _
  · change relabelEquiv f f₂ σ hε hd (Feed.SkewField.qRoot (doubleFeed f₂)) ∈ _
    rw [relabelEquiv_qRoot]
    exact qRoot_mem_subtractionFree f

omit [DecidableEq J] in
/-- The quantum mutation of the double along a bijection commutes with the involutions. -/
theorem star_relabelMutation (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a) (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (y : (doubleFeed f₂).SkewField) :
    Feed.SkewField.star (doubleFeed f) (relabelMutation f f₂ k μ hd hε y) =
      op (relabelMutation f f₂ k μ hd hε (Feed.SkewField.star (doubleFeed f₂) y).unop) := by
  unfold relabelMutation
  rw [AlgEquiv.trans_apply, star_doubleMutation, star_relabelEquiv, unop_op,
    AlgEquiv.trans_apply]

omit [DecidableEq J] in
/-- The quantum mutation of the double along a bijection is subtraction-free. -/
theorem mapsTo_relabelMutation (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a)
    (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    Set.MapsTo (relabelMutation f f₂ k μ hd hε) (Feed.SkewField.subtractionFree (doubleFeed f₂))
      (Feed.SkewField.subtractionFree (doubleFeed f)) := fun _ hy =>
  mapsTo_doubleMutation f (pullFeed μ f₂) k (funext hd) (Matrix.ext hε)
    (mapsTo_relabelEquiv (pullFeed μ f₂) f₂ μ (pullFeed_ε μ f₂) (pullFeed_d μ f₂) hy)

omit [DecidableEq J] in
/-- The quantum mutation of the double along a bijection fixes `q ^ (1 / N)`. -/
theorem relabelMutation_qRoot (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a)
    (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    relabelMutation f f₂ k μ hd hε (Feed.SkewField.qRoot (doubleFeed f₂)) =
      Feed.SkewField.qRoot (doubleFeed f) :=
  (relabelMutation f f₂ k μ hd hε).commutes (T 1)

omit [DecidableEq J] in
/-- The quantum mutation of the double along a bijection `μ` in the direction `k` sends the
generator `B' (μ j)` to the right-hand side of the quantum mutation formula. -/
theorem relabelMutation_B (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a) (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (j : I) :
    relabelMutation f f₂ k μ hd hε (B f₂ (μ j)) =
      mutationImageB f (Feed.SkewField.qRoot (doubleFeed f)) (monomialB f) (X f) k j := by
  unfold relabelMutation
  rw [AlgEquiv.trans_apply, relabelEquiv_B, doubleMutation_B]

omit [DecidableEq J] in
/-- The quantum mutation of the double along a bijection `μ` in the direction `k` sends the
generator `X' (μ j)` to the right-hand side of the quantum mutation formula. -/
theorem relabelMutation_X (f : Feed I) (f₂ : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, f₂.d (μ a) = f.d a) (hε : ∀ a b, f₂.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (j : I) :
    relabelMutation f f₂ k μ hd hε (X f₂ (μ j)) =
      IsQuantumXVariety.mutationImage f (Feed.SkewField.qRoot (doubleFeed f)) (X f) k j := by
  unfold relabelMutation
  rw [AlgEquiv.trans_apply, relabelEquiv_X, doubleMutation_X]

end Morphism

end IsQuantumDouble

end Cluster
