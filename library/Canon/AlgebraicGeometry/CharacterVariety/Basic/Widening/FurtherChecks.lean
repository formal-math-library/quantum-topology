import Canon.AlgebraicGeometry.CharacterVariety.Basic

noncomputable section

universe u

namespace CharacterVarietyFurtherChecks

open MvPolynomial Matrix.GeneralLinearGroup Matrix.GeneralLinearGroup.RepresentationAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)}

/-- The functor `G(·)` on morphisms: for a `k`-algebra map `f : A → B`, `G(f) : G(A) → G(B)` is
`f` applied to each entry.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def pointsMap {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) : points G A →* points G B :=
  MonoidHom.codRestrict
    ((Units.map (f.toRingHom.mapMatrix : Matrix n n A →+* Matrix n n B).toMonoidHom).comp
      (points G A).subtype)
    _ fun M q hq => by
      change aeval (fun ij : n × n => f (((M : GL n A) : Matrix n n A) ij.1 ij.2)) q = 0
      rw [← comp_aeval_apply, M.2 q hq, map_zero]

omit [IsAlgClosed k] in
/-- `G(f)` is `f` applied to each entry.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
@[simp] theorem coe_pointsMap_apply {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) (M : points G A) :
    ((pointsMap f M : GL n B) : Matrix n n B) = ((M : GL n A) : Matrix n n A).map f :=
  rfl

omit [IsAlgClosed k] in
/-- `G(id) = id`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem pointsMap_id {A : Type*} [CommRing A] [Algebra k A] :
    pointsMap (G := G) (AlgHom.id k A) = MonoidHom.id (points G A) :=
  MonoidHom.ext fun _ => Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl))

omit [IsAlgClosed k] in
/-- `G(g ∘ f) = G(g) ∘ G(f)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem pointsMap_comp {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    pointsMap (G := G) (g.comp f) = (pointsMap g).comp (pointsMap f) :=
  MonoidHom.ext fun _ => Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl))

omit [IsAlgClosed k] in
/-- Lemma 26, factorisation: for every commutative `k`-algebra `A` and `ρ : Γ → G(A)`,
`ρ = G(f) ∘ ρ_U` with `f = lift ρ`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem pointsMap_lift_comp_universalRep {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) : (pointsMap (lift ρ)).comp universalRep = ρ :=
  MonoidHom.ext fun γ => Subtype.ext (Units.ext (Matrix.ext fun i j => by
    show lift ρ (Ideal.Quotient.mk _ (X (γ, i, j))) = _
    exact aeval_X _ _))

omit [IsAlgClosed k] in
/-- Lemma 26, uniqueness: a `k`-algebra map `f : R(Γ, G) → A` satisfies `G(f) ∘ ρ_U = ρ` if and
only if `f = lift ρ`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem pointsMap_comp_universalRep_eq_iff {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) (f : RepresentationAlgebra Γ G →ₐ[k] A) :
    (pointsMap f).comp universalRep = ρ ↔ f = lift ρ := by
  refine ⟨fun h => Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun x => ?_),
    fun h => h ▸ pointsMap_lift_comp_universalRep ρ⟩
  obtain ⟨γ, i, j⟩ := x
  have h1 := congrArg (fun σ : Γ →* points G A => ((σ γ : GL n A) : Matrix n n A) i j) h
  have h2 := congrArg (fun σ : Γ →* points G A => ((σ γ : GL n A) : Matrix n n A) i j)
    (pointsMap_lift_comp_universalRep ρ)
  exact h1.trans h2.symm

omit [IsAlgClosed k] in
/-- Lemma 26, the universal property in one statement: for every commutative `k`-algebra `A` and
`ρ : Γ → G(A)` there is exactly one `k`-algebra map `f : R(Γ, G) → A` with `G(f) ∘ ρ_U = ρ`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem existsUnique_pointsMap_comp_universalRep {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) :
    ∃! f : RepresentationAlgebra Γ G →ₐ[k] A, (pointsMap f).comp universalRep = ρ :=
  ⟨lift ρ, pointsMap_lift_comp_universalRep ρ,
    fun f hf => (pointsMap_comp_universalRep_eq_iff ρ f).1 hf⟩

/-- Lemma 26 as a bijection: `ρ ↦ lift ρ` is a bijection from `Hom(Γ, G(A))` to the `k`-algebra
maps `R(Γ, G) → A`, with inverse `f ↦ G(f) ∘ ρ_U`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def liftEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Γ →* points G A) ≃ (RepresentationAlgebra Γ G →ₐ[k] A) where
  toFun := lift
  invFun f := (pointsMap f).comp universalRep
  left_inv := pointsMap_lift_comp_universalRep
  right_inv f := ((pointsMap_comp_universalRep_eq_iff _ f).1 rfl).symm

omit [IsAlgClosed k] in
/-- `lift` is natural in `A`: `lift (G(g) ∘ ρ) = g ∘ lift ρ`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem lift_pointsMap_comp {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (ρ : Γ →* points G A) :
    lift ((pointsMap g).comp ρ) = g.comp (lift ρ) := by
  refine ((pointsMap_comp_universalRep_eq_iff _ _).1 ?_).symm
  rw [pointsMap_comp, MonoidHom.comp_assoc, pointsMap_lift_comp_universalRep]

omit [IsAlgClosed k] in
/-- `toPoints : G → G(k)` is injective.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem toPoints_injective : Function.Injective (toPoints G) :=
  Subgroup.inclusion_injective _

omit [IsAlgClosed k] in
/-- `toPoints : G → G(k)` is surjective exactly when `G` is Zariski closed in `GL_n(k)`: every
`g ∈ GL_n(k)` whose entries lie in the zero locus of the vanishing ideal of `G` lies in `G`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem toPoints_surjective_iff :
    Function.Surjective (toPoints G) ↔
      ∀ g : GL n k, (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) ∈
        zeroLocus k (vanishingIdeal k
          {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2}) → g ∈ G := by
  refine ⟨fun h g hg => ?_, fun h M => ⟨⟨M, h M M.2⟩, rfl⟩⟩
  obtain ⟨g', hg'⟩ := h ⟨g, hg⟩
  have : (g' : GL n k) = g := congrArg (fun x : points G k => (x : GL n k)) hg'
  exact this ▸ g'.2

omit [IsAlgClosed k] in
/-- `toPoints : G → G(k)` is bijective exactly when `G` is Zariski closed in `GL_n(k)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem toPoints_bijective_iff :
    Function.Bijective (toPoints G) ↔
      ∀ g : GL n k, (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) ∈
        zeroLocus k (vanishingIdeal k
          {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2}) → g ∈ G :=
  ⟨fun h => toPoints_surjective_iff.1 h.2,
    fun h => ⟨toPoints_injective, toPoints_surjective_iff.2 h⟩⟩

/-- For `G` Zariski closed in `GL_n(k)`, `toPoints` is a group isomorphism `G ≃* G(k)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def toPointsMulEquivOfClosed
    (hG : ∀ g : GL n k, (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) ∈
      zeroLocus k (vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2}) → g ∈ G) :
    G ≃* points G k :=
  MulEquiv.ofBijective (toPoints G) (toPoints_bijective_iff.2 hG)

omit [IsAlgClosed k] in
/-- The isomorphism `G ≃* G(k)` of a closed `G` is `toPoints`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem toPointsMulEquivOfClosed_apply
    (hG : ∀ g : GL n k, (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) ∈
      zeroLocus k (vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2}) → g ∈ G)
    (g : G) : toPointsMulEquivOfClosed hG g = toPoints G g :=
  rfl

omit [IsAlgClosed k] in
/-- Off the closed regime `toPoints` is not surjective: in characteristic `0` the cyclic subgroup
of `GL_1(k)` generated by `2` is not Zariski closed, and `3 ∈ G(k)` is not in `G`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem not_surjective_toPoints_zpowers_two [CharZero k] :
    ¬ Function.Surjective (toPoints (Subgroup.zpowers
      (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : k) two_ne_zero)))) := by
  have hent : ∀ u : kˣ, (fun ij : Fin 1 × Fin 1 =>
      ((Matrix.GeneralLinearGroup.scalar (Fin 1) u : GL (Fin 1) k) :
        Matrix (Fin 1) (Fin 1) k) ij.1 ij.2) = fun _ => (u : k) := by
    intro u
    funext ij
    obtain ⟨i, j⟩ := ij
    rw [Subsingleton.elim j i, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
  rw [toPoints_surjective_iff]
  intro h
  have h3 := h (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (3 : k) (by norm_num))) (by
    rw [mem_zeroLocus_iff]
    intro q hq
    rw [hent]
    have hf : ∀ t : k, Polynomial.eval t
        (aeval (fun _ : Fin 1 × Fin 1 => (Polynomial.X : Polynomial k)) q) =
          aeval (fun _ : Fin 1 × Fin 1 => t) q := by
      intro t
      rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
      simp only [Polynomial.aeval_X]
    have hf0 : aeval (fun _ : Fin 1 × Fin 1 => (Polynomial.X : Polynomial k)) q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        (Set.infinite_of_injective_forall_mem (f := fun a : ℕ => (2 : k) ^ a) ?_ fun a => ?_)
      · intro a b hab
        have hc : ((2 ^ a : ℕ) : k) = ((2 ^ b : ℕ) : k) := by
          push_cast
          exact hab
        exact Nat.pow_right_injective le_rfl (Nat.cast_injective hc)
      · show Polynomial.IsRoot _ ((2 : k) ^ a)
        rw [Polynomial.IsRoot, hf]
        refine hq _ ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : k) two_ne_zero) ^ a,
          Subgroup.npow_mem_zpowers _ _, ?_⟩
        rw [← map_pow, hent, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [← hf, hf0, Polynomial.eval_zero])
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h3
  have h32 := congrArg (fun g : GL (Fin 1) k => (g : Matrix (Fin 1) (Fin 1) k) 0 0) hm
  rw [← map_zpow, Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0] at h32
  rcases Int.eq_nat_or_neg m with ⟨a, rfl | rfl⟩
  · rw [zpow_natCast] at h32
    have hc : (2 ^ a : ℕ) = 3 := Nat.cast_injective (R := k) (by push_cast; exact h32)
    rcases a with _ | a
    · norm_num at hc
    · have h2 : (2 : ℕ) ∣ 3 := hc ▸ dvd_pow_self 2 (Nat.succ_ne_zero a)
      norm_num at h2
  · rw [zpow_neg, zpow_natCast] at h32
    have h2a : (2 : k) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
    have h1 : (1 : k) = 3 * 2 ^ a := by
      rw [← h32, inv_mul_cancel₀ h2a]
    have hc : (1 : ℕ) = 3 * 2 ^ a := Nat.cast_injective (R := k) (by push_cast; exact h1)
    omega

variable (G) in
/-- The ideal of `k[x_ij, d]` (`x_ij = X (some (i, j))`, `d = X none`) spanned by the polynomials
`q(x)`, `q` vanishing on `G`, and by `d · det(x) - 1`: the ideal of the Zariski closure of `G`
in `GL_n = Spec k[x_ij, d] / (d · det(x) - 1)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def coordIdeal : Ideal (MvPolynomial (Option (n × n)) k) :=
  Ideal.span ({p | ∃ q ∈ vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2},
      p = rename some q} ∪
    {X none * (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det - 1})

variable (G) in
/-- The coordinate ring `k[G] = k[x_ij, d] / I_G` of the Zariski closure of `G` in `GL_n` (of `G`
itself when `G` is Zariski closed).
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
abbrev CoordinateRing : Type _ := MvPolynomial (Option (n × n)) k ⧸ coordIdeal G

/-- The matrix `(x_ij)` of generators of `k[G]`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def coordMatrix : Matrix n n (CoordinateRing G) :=
  Matrix.of fun i j => Ideal.Quotient.mk _ (X (some (i, j)))

omit [IsAlgClosed k] in
/-- `f(det(x)) · f(d) = 1` for every `k`-algebra map `f : k[G] → A`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem det_coordMatrix_map_mul {A : Type*} [CommRing A] [Algebra k A]
    (f : CoordinateRing G →ₐ[k] A) :
    ((coordMatrix (G := G)).map f).det * f (Ideal.Quotient.mk _ (X none)) = 1 := by
  have h : Ideal.Quotient.mk (coordIdeal G) (X none *
      (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr rfl))
  have hdet : Ideal.Quotient.mk (coordIdeal G)
      (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det =
      (coordMatrix (G := G)).det := by
    rw [RingHom.map_det]
    rfl
  rw [map_sub, map_one, sub_eq_zero, map_mul, hdet] at h
  have h' := congrArg f h
  rw [map_mul, map_one, AlgHom.map_det] at h'
  rw [mul_comm]
  exact h'

omit [IsAlgClosed k] in
/-- The generators of `k[G]` satisfy every polynomial vanishing on `G`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem aeval_coordMatrix_eq_zero {q : MvPolynomial (n × n) k}
    (hq : q ∈ vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2}) :
    aeval (fun ij : n × n => (coordMatrix (G := G)) ij.1 ij.2) q = 0 := by
  have h : (fun ij : n × n => (coordMatrix (G := G)) ij.1 ij.2) =
      (Ideal.Quotient.mkₐ k (coordIdeal G) ∘ X) ∘ some :=
    rfl
  rw [h, ← aeval_rename, ← aeval_unique (Ideal.Quotient.mkₐ k _), Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨q, hq, rfl⟩)

/-- The `A`-point `(f(x_ij)) ∈ G(A)` of a `k`-algebra map `f : k[G] → A`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def pointOfAlgHom {A : Type*} [CommRing A] [Algebra k A] (f : CoordinateRing G →ₐ[k] A) :
    points G A :=
  ⟨Matrix.nonsingInvUnit ((coordMatrix (G := G)).map f)
      (IsUnit.of_mul_eq_one _ (det_coordMatrix_map_mul f)),
    fun q hq => by
      change aeval (fun ij : n × n => f ((coordMatrix (G := G)) ij.1 ij.2)) q = 0
      rw [← comp_aeval_apply, aeval_coordMatrix_eq_zero hq, map_zero]⟩

/-- The values `x_ij ↦ M_ij`, `d ↦ det(M)⁻¹` of an invertible matrix `M`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def glValues {A : Type*} [CommRing A] (M : GL n A) : Option (n × n) → A :=
  fun o => Option.elim o ((M⁻¹ : GL n A) : Matrix n n A).det fun ij => (M : Matrix n n A) ij.1 ij.2

/-- The `k`-algebra map `k[G] → A`, `x_ij ↦ M_ij`, `d ↦ det(M)⁻¹`, of a point `M ∈ G(A)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def algHomOfPoint {A : Type*} [CommRing A] [Algebra k A] (M : points G A) :
    CoordinateRing G →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (aeval (glValues (M : GL n A))) fun p hp => by
    refine (Ideal.span_le (I := RingHom.ker (aeval (glValues (M : GL n A))))).2 ?_ hp
    rintro p (⟨q, hq, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · rw [aeval_rename]
      exact M.2 q hq
    · have hM : (aeval (glValues (M : GL n A))).mapMatrix
          (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)) =
          ((M : GL n A) : Matrix n n A) := by
        ext i j
        rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
        rfl
      rw [map_sub, map_mul, map_one, AlgHom.map_det, hM, aeval_X, sub_eq_zero]
      show (((M : GL n A)⁻¹ : GL n A) : Matrix n n A).det * ((M : GL n A) : Matrix n n A).det = 1
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]

/-- `G(A) = Hom_k(k[G], A)`: `f ↦ (f(x_ij))` is a bijection from the `k`-algebra maps
`k[G] → A` onto `G(A)`, for every commutative `k`-algebra `A`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def coordEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (CoordinateRing G →ₐ[k] A) ≃ points G A where
  toFun := pointOfAlgHom
  invFun := algHomOfPoint
  left_inv f := by
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun o => ?_)
    cases o with
    | none =>
      show aeval (glValues ((pointOfAlgHom f : points G A) : GL n A)) (X none) =
        f (Ideal.Quotient.mk _ (X none))
      rw [aeval_X]
      exact Units.inv_eq_of_mul_eq_one_right
        (u := Matrix.GeneralLinearGroup.det ((pointOfAlgHom f : points G A) : GL n A))
        (det_coordMatrix_map_mul f)
    | some ij => exact aeval_X _ _
  right_inv M := Subtype.ext (Units.ext (Matrix.ext fun i j => aeval_X _ (some (i, j))))

omit [IsAlgClosed k] in
/-- The point of `f : k[G] → A` is the matrix `(f(x_ij))`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem coe_coordEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (f : CoordinateRing G →ₐ[k] A) :
    ((coordEquiv A f : GL n A) : Matrix n n A) = (coordMatrix (G := G)).map f :=
  rfl

omit [IsAlgClosed k] in
/-- `G(A) = Hom_k(k[G], A)` is natural in `A`: `g ∘ f ↦ G(g)(f(x_ij))`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem coordEquiv_comp {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (f : CoordinateRing G →ₐ[k] A) :
    coordEquiv B (g.comp f) = pointsMap g (coordEquiv A f) :=
  Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl))

/-- The comultiplication `Δ : k[G] → k[G] ⊗ k[G]`, the `k`-algebra map whose point is the product
of the two inclusions' points; `Δ x_ij = ∑ₗ x_il ⊗ x_lj` (`comul_mk_X`).
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def comul : CoordinateRing G →ₐ[k] TensorProduct k (CoordinateRing G) (CoordinateRing G) :=
  (coordEquiv (G := G) (TensorProduct k (CoordinateRing G) (CoordinateRing G))).symm
    (coordEquiv _ (Algebra.TensorProduct.includeLeft :
        CoordinateRing G →ₐ[k] TensorProduct k (CoordinateRing G) (CoordinateRing G)) *
      coordEquiv _ (Algebra.TensorProduct.includeRight :
        CoordinateRing G →ₐ[k] TensorProduct k (CoordinateRing G) (CoordinateRing G)))

omit [IsAlgClosed k] in
/-- `Δ x_ij = ∑ₗ x_il ⊗ x_lj`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem comul_mk_X (i j : n) :
    comul (G := G) (Ideal.Quotient.mk _ (X (some (i, j)))) =
      ∑ l, Ideal.Quotient.mk (coordIdeal G) (X (some (i, l))) ⊗ₜ[k]
        Ideal.Quotient.mk (coordIdeal G) (X (some (l, j))) := by
  have h := congrArg (fun M : points G (TensorProduct k (CoordinateRing G) (CoordinateRing G)) =>
      M.1.1 i j)
    ((coordEquiv (G := G) (TensorProduct k (CoordinateRing G) (CoordinateRing G))).apply_symm_apply
      (coordEquiv _ (Algebra.TensorProduct.includeLeft :
          CoordinateRing G →ₐ[k] TensorProduct k (CoordinateRing G) (CoordinateRing G)) *
        coordEquiv _ (Algebra.TensorProduct.includeRight :
          CoordinateRing G →ₐ[k] TensorProduct k (CoordinateRing G) (CoordinateRing G))))
  refine h.trans ?_
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, coe_coordEquiv_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- The convolution product `f ⋆ g = m ∘ (f ⊗ g) ∘ Δ` of two `k`-algebra maps `k[G] → A`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
def conv {A : Type*} [CommRing A] [Algebra k A] (f g : CoordinateRing G →ₐ[k] A) :
    CoordinateRing G →ₐ[k] A :=
  (Algebra.TensorProduct.productMap f g).comp comul

omit [IsAlgClosed k] in
/-- `G(A) = Hom_k(k[G], A)` is a group isomorphism for the convolution product:
the point of `m ∘ (f ⊗ g) ∘ Δ` is the product of the points of `f` and `g`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem coordEquiv_conv {A : Type*} [CommRing A] [Algebra k A]
    (f g : CoordinateRing G →ₐ[k] A) :
    coordEquiv A (conv f g) = coordEquiv A f * coordEquiv A g := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  refine (congrArg (Algebra.TensorProduct.productMap f g) (comul_mk_X i j)).trans ?_
  rw [map_sum]
  simp only [Algebra.TensorProduct.productMap_apply_tmul, Subgroup.coe_mul, Units.val_mul,
    Matrix.mul_apply, coe_coordEquiv_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply]

omit [IsAlgClosed k] in
/-- The inverse of `G(A) = Hom_k(k[G], A)` carries products to convolutions.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem coordEquiv_symm_mul {A : Type*} [CommRing A] [Algebra k A] (M N : points G A) :
    (coordEquiv A).symm (M * N) = conv ((coordEquiv A).symm M) ((coordEquiv A).symm N) := by
  rw [Equiv.symm_apply_eq, coordEquiv_conv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [IsAlgClosed k] in
/-- The convolution on generators: `(f ⋆ g)(x_ij) = ∑ₗ f(x_il) g(x_lj)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem conv_mk_X {A : Type*} [CommRing A] [Algebra k A] (f g : CoordinateRing G →ₐ[k] A)
    (i j : n) :
    conv f g (Ideal.Quotient.mk _ (X (some (i, j)))) =
      ∑ l, f (Ideal.Quotient.mk _ (X (some (i, l)))) * g (Ideal.Quotient.mk _ (X (some (l, j)))) :=
  congrArg (fun M : points G A => ((M : GL n A) : Matrix n n A) i j) (coordEquiv_conv f g)

omit [IsAlgClosed k] in
/-- `d · det(x) = 1` in `k[G]`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem mk_X_none_mul_mk_det :
    Ideal.Quotient.mk (coordIdeal G) (X none) *
      Ideal.Quotient.mk (coordIdeal G)
        (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (coordIdeal G)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr rfl)

omit [IsAlgClosed k] in
/-- Clearing `d`: for every `P ∈ k[x_ij, d]` there are `N` and `p ∈ k[x_ij]` with
`det(x)^N P ≡ p(x)` modulo `I_G` and `p(g) = det(g)^N P(g, det(g)⁻¹)` for every `g ∈ GL_n(k)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem exists_det_pow_mul_eq (P : MvPolynomial (Option (n × n)) k) :
    ∃ (N : ℕ) (p : MvPolynomial (n × n) k),
      Ideal.Quotient.mk (coordIdeal G)
          ((Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det ^ N *
            P) =
        Ideal.Quotient.mk (coordIdeal G) (rename some p) ∧
      ∀ g : GL n k, aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) p =
        (g : Matrix n n k).det ^ N * aeval (glValues g) P := by
  have hren : rename some (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det =
      (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, rename_X]
  have hdet : ∀ g : GL n k, aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2)
      (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det =
        (g : Matrix n n k).det := by
    intro g
    rw [AlgHom.map_det]
    congr 1
    ext i j
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
  have hdD := mk_X_none_mul_mk_det (G := G)
  have hginv : ∀ g : GL n k,
      ((g⁻¹ : GL n k) : Matrix n n k).det * (g : Matrix n n k).det = 1 := by
    intro g
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  generalize (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det = D
    at hren hdD ⊢
  generalize (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det = dx at hren hdet
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, by rw [pow_zero, one_mul, rename_C], fun g => ?_⟩
    rw [pow_zero, one_mul, aeval_C, aeval_C]
  | add P Q hP hQ =>
    obtain ⟨N₁, p₁, h₁, e₁⟩ := hP
    obtain ⟨N₂, p₂, h₂, e₂⟩ := hQ
    refine ⟨N₁ + N₂, dx ^ N₂ * p₁ + dx ^ N₁ * p₂, ?_, fun g => ?_⟩
    · simp only [map_add, map_mul, map_pow, hren] at h₁ h₂ ⊢
      linear_combination Ideal.Quotient.mk (coordIdeal G) D ^ N₂ * h₁ +
        Ideal.Quotient.mk (coordIdeal G) D ^ N₁ * h₂
    · have e₁' := e₁ g
      have e₂' := e₂ g
      simp only [map_add, map_mul, map_pow, hdet] at e₁' e₂' ⊢
      linear_combination (g : Matrix n n k).det ^ N₂ * e₁' + (g : Matrix n n k).det ^ N₁ * e₂'
  | mul_X P o hP =>
    obtain ⟨N, p, h, e⟩ := hP
    cases o with
    | none =>
      refine ⟨N + 1, p, ?_, fun g => ?_⟩
      · simp only [map_mul, map_pow] at h ⊢
        linear_combination h + Ideal.Quotient.mk (coordIdeal G) D ^ N *
          Ideal.Quotient.mk (coordIdeal G) P * hdD
      · have e' := e g
        have hv : glValues g none = ((g⁻¹ : GL n k) : Matrix n n k).det := rfl
        rw [map_mul, aeval_X, hv]
        linear_combination e' - (g : Matrix n n k).det ^ N * aeval (glValues g) P * hginv g
    | some ij =>
      refine ⟨N, p * X ij, ?_, fun g => ?_⟩
      · simp only [map_mul, map_pow, rename_X] at h ⊢
        linear_combination Ideal.Quotient.mk (coordIdeal G) (X (some ij)) * h
      · have e' := e g
        have hv : glValues g (some ij) = (g : Matrix n n k) ij.1 ij.2 := rfl
        rw [map_mul, map_mul, aeval_X, aeval_X, hv]
        linear_combination (g : Matrix n n k) ij.1 ij.2 * e'

omit [IsAlgClosed k] in
/-- `I_G` is the vanishing ideal of `G` in `k[x_ij, d]`: a polynomial `P(x, d)` lies in the ideal
spanned by the vanishing ideal of `G` in `k[x_ij]` and by `d · det(x) - 1` if and only if
`P(g, det(g)⁻¹) = 0` for every `g ∈ G`. So the vanishing ideal in `k[x_ij]` generates the ideal
of `G` in `k[GL_n] = k[x_ij, d] / (d · det(x) - 1)`.
See more: Sikora, Character varieties, §5, pp. 9-10, prose, including Lemma 26.
Catalogue: qt-con-representation-variety-as-a-scheme-via-the-universal-represe. -/
theorem mem_coordIdeal_iff (P : MvPolynomial (Option (n × n)) k) :
    P ∈ coordIdeal G ↔ ∀ g ∈ G, aeval (glValues (g : GL n k)) P = 0 := by
  constructor
  · intro hP g hg
    have h := congrArg (algHomOfPoint (toPoints G ⟨g, hg⟩)) (Ideal.Quotient.eq_zero_iff_mem.2 hP)
    rw [map_zero] at h
    exact h
  · intro hP
    obtain ⟨N, p, h, e⟩ := exists_det_pow_mul_eq (G := G) P
    have hp : p ∈ vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨g, hg, rfl⟩
      rw [e g, hP g hg, mul_zero]
    have h0 : Ideal.Quotient.mk (coordIdeal G) (rename some p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨p, hp, rfl⟩))
    have hdD := mk_X_none_mul_mk_det (G := G)
    rw [map_mul, map_pow, h0] at h
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    calc Ideal.Quotient.mk (coordIdeal G) P
        = (Ideal.Quotient.mk (coordIdeal G) (X none) * Ideal.Quotient.mk (coordIdeal G)
            (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det) ^ N *
          Ideal.Quotient.mk (coordIdeal G) P := by rw [hdD, one_pow, one_mul]
      _ = Ideal.Quotient.mk (coordIdeal G) (X none) ^ N * (Ideal.Quotient.mk (coordIdeal G)
            (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det ^ N *
          Ideal.Quotient.mk (coordIdeal G) P) := by ring
      _ = 0 := by rw [h, mul_zero]

end CharacterVarietyFurtherChecks
