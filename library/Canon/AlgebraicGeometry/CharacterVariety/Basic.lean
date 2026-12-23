import Canon.AlgebraicGeometry.Group.Reductive.CompletelyReducible
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Maximal.Defs


/-!
# Representation schemes and character varieties of subgroups of `GL_n`

A subgroup `G` of `GL_n(k)` stands for the affine algebraic group cut out by the polynomial
equations in the entries that vanish on it; for a Zariski closed `G` this is `G` itself.

## Main definitions

* `Matrix.GeneralLinearGroup.points G A`: the group `G(A)` of the points in a `k`-algebra `A`.
* `Matrix.GeneralLinearGroup.RepresentationAlgebra Γ G`: the algebra `R(Γ, G)` which classifies
  the homomorphisms `Γ → G(A)`, with its universal representation
  `RepresentationAlgebra.universalRep` and the classifying map `RepresentationAlgebra.lift`.
* `Matrix.GeneralLinearGroup.representationScheme Γ G`: its spectrum.
* `Matrix.GeneralLinearGroup.characterVariety Γ G`: the maximal spectrum of the ring of the
  functions on the representations that conjugation leaves unchanged.
* `IsSurfaceGroup π`: being the group of a closed orientable surface of genus at least two.
-/

open MvPolynomial commutatorElement

noncomputable section

universe u

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  (Γ : Type u) [Group Γ] (G : Subgroup (GL n k))

/-- The ideal of relations of the representations of `Γ` in the algebraic group of `G`, in the
polynomials in the coordinates `x_{γ,i,j}`: the matrix of `γδ` is the product of those of `γ`
and `δ`, that of `1` is the identity, and that of each `γ` satisfies every equation that
vanishes on `G`.

See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.11
See more: sikora-character-varieties p.9; sikora-character-varieties p.10
Convention: `k` is any field, `Γ` any group and `G` any subgroup of `GL_n(k)`, read as the algebraic group whose equations are all those vanishing on it, its Zariski closure; the relations are written for all elements of `Γ`, not for chosen generators. -/
def repRelations : Ideal (MvPolynomial (Γ × n × n) k) :=
  Ideal.span ({p | ∃ γ δ i j, p = X (γ * δ, i, j) - ∑ l, X (γ, i, l) * X (δ, l, j)} ∪
    {p | ∃ i j, p = X ((1 : Γ), i, j) - C ((1 : Matrix n n k) i j)} ∪
    {p | ∃ γ, ∃ q ∈ vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2},
      p = rename (fun ij : n × n => (γ, ij.1, ij.2)) q})

/-- The universal representation algebra `R(Γ, G)`, as constructed in the proof of Sikora's
Lemma 26: the polynomials in the matrix entries `x_{γ,i,j}` of the group elements modulo the
relations `repRelations Γ G`, which say that `γ ↦ (x_{γ,i,j})` is a homomorphism into the
algebraic group of `G`. That this algebra classifies the homomorphisms into `points G A` is
`RepresentationAlgebra.universalRep` with `RepresentationAlgebra.lift`.

See more: sikora-character-varieties p.10
Convention: the presentation of Lemma 26's proof, on all elements of `Γ` as generators with the multiplication table as relations; `k` is any field, `Γ` any group, `G` any subgroup of `GL_n(k)`, read as the group of the equations vanishing on it, `G` itself when Zariski closed and otherwise its closure. -/
abbrev RepresentationAlgebra : Type _ := MvPolynomial (Γ × n × n) k ⧸ repRelations Γ G

/-- The representation scheme `Hom(Γ, G)`, the spectrum of `R(Γ, G)`.

See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.11
See more: sikora-character-varieties p.9; sikora-character-varieties p.11
Convention: as for `RepresentationAlgebra`, `G` is read as the algebraic group of all the equations vanishing on it, `G` itself when it is Zariski closed; `k` is any field and `Γ` any group. -/
def representationScheme : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (RepresentationAlgebra Γ G))




omit [IsAlgClosed k] in
private lemma eval_aeval_eq {σ τ B : Type*} [CommRing B] [Algebra k B] (f : τ → B)
    (g : σ → MvPolynomial τ B) (q : MvPolynomial σ k) :
    eval f (aeval g q) = aeval (fun i => eval f (g i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

omit [IsAlgClosed k] in
private lemma eval_eq_zero_of_vanishingIdeal {A σ : Type*} [CommRing A] [Algebra k A]
    {S : Set (σ → k)} (P : MvPolynomial σ A)
    (hP : ∀ s ∈ S, eval (fun i => algebraMap k A (s i)) P = 0) {M : σ → A}
    (hM : ∀ q ∈ vanishingIdeal k S, aeval M q = 0) : eval M P = 0 := by
  classical
  let b := Module.Free.chooseBasis k A
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b ((algebraTensorAlgEquiv k A).symm P)
  have hev : ∀ f : σ → A, eval f P = c.sum fun i p => b i * aeval f p := by
    intro f
    rw [← (algebraTensorAlgEquiv k A).apply_symm_apply P, ← hc, map_finsuppSum,
      map_finsuppSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [algebraTensorAlgEquiv_tmul, smul_eval, eval_map, ← aeval_def]
  have hzero : ∀ s ∈ S, ∀ i, aeval s (c i) = 0 := by
    intro s hs
    have h := hP s hs
    rw [hev] at h
    have hl := linearIndependent_iff.1 b.linearIndependent
      (c.mapRange (fun p => aeval s p) (map_zero _)) (by
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (fun i => zero_smul k (b i)), ← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [Algebra.smul_def, mul_comm, ← aeval_algebraMap_apply]
        rfl)
    intro i
    simpa only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] using
      DFunLike.congr_fun hl i
  rw [hev]
  exact Finset.sum_eq_zero fun i _ => by
    show b i * aeval M (c i) = 0
    rw [hM _ ((mem_vanishingIdeal_iff).2 fun s hs => hzero s hs i), mul_zero]


private def invPoly (q : MvPolynomial (n × n) k) : MvPolynomial (n × n) k :=
  ∑ m ∈ q.support, (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det ^
    (q.totalDegree - m.sum fun _ e => e) *
    aeval (fun ij : n × n => (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).adjugate
      ij.1 ij.2) (monomial m (coeff m q))


omit [IsAlgClosed k] in
private lemma aeval_invPoly (q : MvPolynomial (n × n) k) {B : Type*} [CommRing B] [Algebra k B]
    (M : GL n B) :
    aeval (fun ij : n × n => (M : Matrix n n B) ij.1 ij.2) (invPoly q) =
      (M : Matrix n n B).det ^ q.totalDegree *
        aeval (fun ij : n × n => ((M⁻¹ : GL n B) : Matrix n n B) ij.1 ij.2) q := by
  have hM : (aeval (fun ij : n × n => (M : Matrix n n B) ij.1 ij.2)).mapMatrix
      (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)) = (M : Matrix n n B) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
  have hadj : (M : Matrix n n B).adjugate =
      (M : Matrix n n B).det • ((M⁻¹ : GL n B) : Matrix n n B) := by
    calc (M : Matrix n n B).adjugate
        = (M : Matrix n n B).adjugate * ((M * M⁻¹ : GL n B) : Matrix n n B) := by
          rw [mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = _ := by
          rw [Units.val_mul, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
            Matrix.one_mul]
  rw [invPoly, map_sum]
  conv_rhs => enter [2]; rw [as_sum q]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_pow, AlgHom.map_det, hM, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun ij : n × n => aeval (fun ij : n × n => (M : Matrix n n B) ij.1 ij.2)
      ((Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).adjugate ij.1 ij.2)) =
      fun ij => ((M : Matrix n n B).det • ((M⁻¹ : GL n B) : Matrix n n B)) ij.1 ij.2 := by
    ext ij
    have h := congrArg (fun A : Matrix n n B => A ij.1 ij.2)
      (AlgHom.map_adjugate (aeval fun ij : n × n => (M : Matrix n n B) ij.1 ij.2)
        (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)))
    rw [hM] at h
    rw [← hadj]
    exact h
  rw [e, aeval_monomial, aeval_monomial]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have hpow : (m.prod fun _ e => (M : Matrix n n B).det ^ e) =
      (M : Matrix n n B).det ^ (m.sum fun _ e => e) := by
    rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [hpow]
  conv_rhs => rw [← Nat.sub_add_cancel (le_totalDegree hm), pow_add]
  ring


variable (A : Type*) [CommRing A] [Algebra k A]

/-- The group `G(A)` of the points in a `k`-algebra `A` of the algebraic group of `G`: the
invertible matrices over `A` whose entries satisfy every equation vanishing on `G`.

See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.11
See more: sikora-character-varieties p.9; sikora-character-varieties p.10
Convention: matrices stand for the algebra homomorphisms out of the coordinate ring; `k` is any field and `G` any subgroup of `GL_n(k)`, read as its Zariski closure, which is `G` itself in the source's domain. -/
def points : Subgroup (GL n A) where
  carrier := {M | ∀ q ∈ vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2},
    aeval (fun ij : n × n => (M : Matrix n n A) ij.1 ij.2) q = 0}
  one_mem' q hq := by
    have h1 := hq _ ⟨1, G.one_mem, rfl⟩
    have : (fun ij : n × n => ((1 : GL n A) : Matrix n n A) ij.1 ij.2) = fun ij =>
        algebraMap k A ((fun ij : n × n => ((1 : GL n k) : Matrix n n k) ij.1 ij.2) ij) := by
      ext ij
      simp only [Units.val_one, Matrix.one_apply, apply_ite (algebraMap k A), map_one, map_zero]
    rw [this, ← Function.comp_def, aeval_algebraMap_apply, h1, map_zero]
  mul_mem' {M N} hM hN q hq := by
    have h1 : ∀ g ∈ G, aeval (fun ij : n × n =>
        ∑ l, algebraMap k A ((g : Matrix n n k) ij.1 l) * (N : Matrix n n A) l ij.2) q = 0 := by
      intro g hg
      have hr : aeval (fun ij : n × n => ∑ l, C ((g : Matrix n n k) ij.1 l) * X (l, ij.2)) q ∈
          vanishingIdeal k
            {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
        rw [mem_vanishingIdeal_iff]
        rintro _ ⟨h, hh, rfl⟩
        rw [← AlgHom.comp_apply, comp_aeval]
        simpa only [map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
          Units.val_mul, Matrix.mul_apply] using hq _ ⟨g * h, G.mul_mem hg hh, rfl⟩
      have := hN _ hr
      rw [← AlgHom.comp_apply, comp_aeval] at this
      simpa only [map_sum, map_mul, aeval_C, aeval_X] using this
    have key := eval_eq_zero_of_vanishingIdeal
      (aeval (fun ij : n × n => ∑ l, X (ij.1, l) * C ((N : Matrix n n A) l ij.2)) q)
      (by
        rintro _ ⟨g, hg, rfl⟩
        rw [eval_aeval_eq]
        simpa only [map_sum, map_mul, eval_X, eval_C] using h1 g hg) hM
    rw [eval_aeval_eq] at key
    simpa only [map_sum, map_mul, eval_X, eval_C, Units.val_mul, Matrix.mul_apply] using key
  inv_mem' {M} hM q hq := by
    have hmem : invPoly q ∈ vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨g, hg, rfl⟩
      rw [aeval_invPoly, hq _ ⟨g⁻¹, G.inv_mem hg, rfl⟩, mul_zero]
    have := hM _ hmem
    rw [aeval_invPoly] at this
    exact (((Matrix.isUnits_det_units M).pow _).mul_right_eq_zero).1 this

/-- The inclusion of `G` in the group `G(k)` of its rational points; it is bijective exactly
when `G` is cut out of `GL_n(k)` by polynomial equations.

See more: sikora-character-varieties p.11 ; entries p.5571
Convention: `G` is any subgroup of `GL_n(k)`; the source's identification of `G` with `G(k)` holds for a Zariski closed `G`, and in general this is only an inclusion. -/
def toPoints : G →* points G k := Subgroup.inclusion fun g hg _ hq => hq _ ⟨g, hg, rfl⟩

variable {Γ G}

/-- The matrix of the coordinates `x_{γ,i,j}` of `γ` in `R(Γ, G)`. -/
def RepresentationAlgebra.universalMatrix (γ : Γ) : Matrix n n (RepresentationAlgebra Γ G) :=
  Matrix.of fun i j => Ideal.Quotient.mk _ (X (γ, i, j))



omit [IsAlgClosed k] in
/-- The coordinate matrix of a product is the product of the coordinate matrices. -/
lemma RepresentationAlgebra.universalMatrix_mul (γ δ : Γ) :
    universalMatrix (G := G) (γ * δ) = universalMatrix γ * universalMatrix δ := by
  ext i j
  simp only [universalMatrix, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl (Or.inl ⟨γ, δ, i, j, rfl⟩)))

omit [IsAlgClosed k] in
/-- The coordinate matrix of `1` is the identity. -/
lemma RepresentationAlgebra.universalMatrix_one : universalMatrix (G := G) (1 : Γ) = 1 := by
  ext i j
  have h : Ideal.Quotient.mk (repRelations Γ G) (X ((1 : Γ), i, j)) =
      Ideal.Quotient.mk _ (C ((1 : Matrix n n k) i j)) :=
    Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl (Or.inr ⟨i, j, rfl⟩)))
  rw [universalMatrix, Matrix.of_apply, h, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rw [C_1, map_one]
  · rw [C_0, map_zero]


/-- The universal representation `ρ_U : Γ → G(R(Γ, G))`, which sends `γ` to the matrix of its
coordinates.

See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.11
See more: sikora-character-varieties p.9; sikora-character-varieties p.10
Convention: as for `RepresentationAlgebra`, `G(A)` is the group of the points of the algebraic group of all equations vanishing on `G`, over any field and for any group `Γ`. -/
def RepresentationAlgebra.universalRep : Γ →* points G (RepresentationAlgebra Γ G) :=
  MonoidHom.codRestrict
    { toFun := fun γ => ⟨universalMatrix γ, universalMatrix γ⁻¹,
        by rw [← universalMatrix_mul, mul_inv_cancel, universalMatrix_one],
        by rw [← universalMatrix_mul, inv_mul_cancel, universalMatrix_one]⟩
      map_one' := Units.ext universalMatrix_one
      map_mul' := fun γ δ => Units.ext (universalMatrix_mul γ δ) }
    _ fun γ q hq => by
      have h : (fun ij : n × n => (universalMatrix (G := G) γ) ij.1 ij.2) =
          (Ideal.Quotient.mkₐ k (repRelations Γ G) ∘ X) ∘ fun ij : n × n => (γ, ij.1, ij.2) :=
        rfl
      change aeval (fun ij : n × n => (universalMatrix (G := G) γ) ij.1 ij.2) q = 0
      rw [h, ← aeval_rename, ← aeval_unique (Ideal.Quotient.mkₐ k _),
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inr ⟨γ, q, hq, rfl⟩)

variable {A}

/-- The algebra map `R(Γ, G) → A` which classifies a representation `ρ : Γ → G(A)`: it sends
`x_{γ,i,j}` to the entry of `ρ γ`, and it is the only one that carries the universal
representation to `ρ`.

See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.11
See more: sikora-character-varieties p.9; sikora-character-varieties p.10
Convention: as for `RepresentationAlgebra`, `G(A)` is the group of the points of the algebraic group of all equations vanishing on `G`, over any field and for any group `Γ`. -/
def RepresentationAlgebra.lift (ρ : Γ →* points G A) : RepresentationAlgebra Γ G →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (aeval fun x => ((ρ x.1 : GL n A) : Matrix n n A) x.2.1 x.2.2)
    fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker (aeval fun x : Γ × n × n =>
        ((ρ x.1 : GL n A) : Matrix n n A) x.2.1 x.2.2))).2 ?_ hp
      rintro p ((⟨γ, δ, i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨γ, q, hq, rfl⟩) <;>
        rw [SetLike.mem_coe, RingHom.mem_ker]
      · simp only [map_sub, map_sum, map_mul, aeval_X, Subgroup.coe_mul, Units.val_mul,
          Matrix.mul_apply, sub_self]
      · simp only [map_sub, aeval_X, aeval_C, map_one, OneMemClass.coe_one, Units.val_one,
          Matrix.one_apply, apply_ite (algebraMap k A), map_zero, sub_self]
      · rw [aeval_rename]; exact (ρ γ).2 q hq

/-- The representation `ρ` conjugated by `g`. -/
def repConj (g : G) (ρ : Γ →* G) : Γ →* G := (MulAut.conj g).toMonoidHom.comp ρ



omit [IsAlgClosed k] in
/-- The value of a conjugated representation. -/
@[simp] lemma repConj_apply (g : G) (ρ : Γ →* G) (γ : Γ) : repConj g ρ γ = g * ρ γ * g⁻¹ := rfl


/-- The coordinate function `ρ ↦ (ρ γ)_{ij}` on the representations. -/
def repCoord (γ : Γ) (i j : n) : (Γ →* G) → k := fun ρ => ((ρ γ : GL n k) : Matrix n n k) i j

variable (Γ G)

/-- The algebra of functions on the representations generated by the coordinates: the
coordinate ring of the representation variety. -/
def repCoordinateRing : Subalgebra k ((Γ →* G) → k) :=
  Algebra.adjoin k (Set.range fun x : Γ × n × n => repCoord x.1 x.2.1 x.2.2)

/-- The functions of the coordinate ring that conjugation leaves unchanged. -/
def characterRing : Subalgebra k ((Γ →* G) → k) where
  carrier := {f | f ∈ repCoordinateRing Γ G ∧ ∀ (g : G) ρ, f (repConj g ρ) = f ρ}
  mul_mem' hf hg := ⟨mul_mem hf.1 hg.1, fun g ρ => by simp only [Pi.mul_apply, hf.2 g ρ, hg.2 g ρ]⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun g ρ => by simp only [Pi.add_apply, hf.2 g ρ, hg.2 g ρ]⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun _ _ => rfl⟩

/-- The character variety as a set of closed points: the maximal ideals of the invariant
functions. -/
abbrev characterVariety : Type _ := MaximalSpectrum (characterRing Γ G)

variable {Γ G} in
/-- The point of the character variety under a representation: the functions vanishing at it. -/
def characterVariety.ofRep (ρ : Γ →* G) : characterVariety Γ G :=
  ⟨RingHom.ker ((Pi.evalAlgHom k (fun _ => k) ρ).comp (characterRing Γ G).val),
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, rfl⟩⟩

variable {Γ G}





/-- A representation is irreducible when its image is. -/
def IsIrreducibleRep (ρ : Γ →* G) : Prop := IsIrreducibleSubgroup ρ.range

/-- A representation is completely reducible when its image is. -/
def IsCompletelyReducibleRep (ρ : Γ →* G) : Prop := IsCompletelyReducibleSubgroup ρ.range

/-- A representation is Ad-irreducible when its image is. -/
def IsAdIrreducibleRep (ρ : Γ →* G) : Prop := IsAdIrreducibleSubgroup ρ.range

/-- The centralizer in `G` of the image of a representation. -/
def repCentralizer (ρ : Γ →* G) : Subgroup G := Subgroup.centralizer (ρ.range : Set G)

/-- The conjugation orbit of a representation. -/
def repOrbit (ρ : Γ →* G) : Set (Γ →* G) := Set.range fun g : G => repConj g ρ

/-- A representation is polystable when its orbit is Zariski closed: the zero set of some
regular functions on the representations. -/
def IsPolystableRep (ρ : Γ →* G) : Prop :=
  ∃ S ⊆ (repCoordinateRing Γ G : Set ((Γ →* G) → k)), repOrbit ρ = {σ | ∀ f ∈ S, f σ = 0}

variable (Γ G)

/-- The set of the irreducible representations. -/
def irreducibleLocus : Set (Γ →* G) := {ρ | IsIrreducibleRep ρ}

/-- Conjugacy of representations. -/
def repConjSetoid : Setoid (Γ →* G) where
  r ρ σ := ∃ g : G, σ = repConj g ρ
  iseqv := ⟨fun ρ => ⟨1, by ext; simp only [repConj_apply, one_mul, inv_one, mul_one]⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, by
      subst h; ext
      simp only [repConj_apply, mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one]⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by
      subst h h'; ext
      simp only [repConj_apply, mul_assoc, Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul,
        coe_units_inv, _root_.mul_inv_rev]⟩⟩

/-- The irreducible representations up to conjugation. -/
def IrreducibleCharacterVariety : Type _ :=
  Quotient ((repConjSetoid Γ G).comap ((↑) : irreducibleLocus Γ G → Γ →* G))

end Matrix.GeneralLinearGroup

/-- The product of the `g` commutators of the standard generators. -/
def SurfaceGroup.relator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g =>
    ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (Sum.inr i)⁆).prod

/-- The group presented by `2 g` generators and the product of their commutators, the
fundamental group of the closed orientable surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup {SurfaceGroup.relator g}

/-- A surface group: isomorphic to the fundamental group of a closed orientable surface of
genus at least two, given by its standard presentation.

See more: sikora-character-varieties p.12
See more: sikora-character-varieties p.3; sikora-character-varieties p.12
Convention: the fundamental group is taken in its standard presentation by `2 g` generators and one relation, a product of commutators. -/
def IsSurfaceGroup (π : Type*) [Group π] : Prop := ∃ g : ℕ, 2 ≤ g ∧ Nonempty (π ≃* SurfaceGroup g)
