import Canon.CharacterVariety.RepRing
import Canon.CharacterVariety.CharRing
import Canon.Lemmas.CharacterVariety.CharRing
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Tests for the universal `SL₂` representation ring

The universal property in both directions, the basic identities between the universal
matrices, and computed values: the ring of the trivial group is the base ring, the ring of a
free group is the coordinate ring of a product of copies of `SL₂`, and the ring of the free
abelian group of rank two is the coordinate ring of the scheme of pairs of commuting matrices
of `SL₂`.
-/

namespace CharacterVariety.RepRing.Sanity

open Matrix

universe u v

section UniversalProperty

variable {k : Type*} [CommRing k] {Γ : Type*} [Group Γ] {B : Type*} [CommRing B] [Algebra k B]

/-- Universal property, existence and uniqueness: for every representation `ρ` of `Γ` in
`SL₂(B)` exactly one `k`-algebra map from the universal representation ring to `B` carries each
universal matrix `X(γ)` to `ρ γ`. -/
theorem existsUnique_algHom_of_rep (ρ : Γ →* SpecialLinearGroup (Fin 2) B) :
    ∃! f : RepRing k Γ →ₐ[k] B, ∀ γ, (univMatrix k Γ γ).map f = (ρ γ).1 :=
  ⟨liftHom ρ, map_liftHom_univMatrix ρ, fun _ hg =>
    algHom_ext_univMatrix k Γ fun γ => (hg γ).trans (map_liftHom_univMatrix ρ γ).symm⟩

/-- Universal property, converse: every `k`-algebra map from the universal representation ring
to `B` comes from a representation of `Γ` in `SL₂(B)`, whose matrices are the images of the
universal matrices. -/
theorem exists_rep_of_algHom (f : RepRing k Γ →ₐ[k] B) :
    ∃ ρ : Γ →* SpecialLinearGroup (Fin 2) B, ∀ γ, (ρ γ).1 = (univMatrix k Γ γ).map f :=
  ⟨(SpecialLinearGroup.map (f : RepRing k Γ →+* B)).comp (univRep k Γ), fun _ => rfl⟩

/-- The universal property determines the universal representation ring up to isomorphism:
a `k`-algebra `A` with a representation `ρA` of `Γ` in `SL₂(A)` through which every
representation factors uniquely is isomorphic to it, the universal matrices going to the
matrices of `ρA`. -/
theorem exists_algEquiv_of_universal {k : Type u} [CommRing k] {Γ : Type v} [Group Γ]
    {A : Type (max u v)} [CommRing A] [Algebra k A] (ρA : Γ →* SpecialLinearGroup (Fin 2) A)
    (hA : ∀ (B : Type (max u v)) [CommRing B] [Algebra k B]
      (ρ : Γ →* SpecialLinearGroup (Fin 2) B),
      ∃! f : A →ₐ[k] B, ∀ γ, (ρA γ).1.map f = (ρ γ).1) :
    ∃ e : RepRing k Γ ≃ₐ[k] A, ∀ γ, (univMatrix k Γ γ).map e = (ρA γ).1 := by
  obtain ⟨ψ, hψ, -⟩ := hA (RepRing k Γ) (univRep k Γ)
  have hφ : ∀ γ, (univMatrix k Γ γ).map (liftHom (k := k) ρA) = (ρA γ).1 :=
    map_liftHom_univMatrix ρA
  have h1 : ψ.comp (liftHom ρA) = AlgHom.id k (RepRing k Γ) := by
    refine algHom_ext_univMatrix k Γ fun γ => ?_
    have h : (univMatrix k Γ γ).map (ψ.comp (liftHom ρA))
        = ((univMatrix k Γ γ).map (liftHom (k := k) ρA)).map ψ := by
      ext i j
      rfl
    rw [h, hφ, hψ]
    ext i j
    rfl
  have h2 : (liftHom ρA).comp ψ = AlgHom.id k A := by
    obtain ⟨f, -, huniq⟩ := hA A ρA
    have ha : (liftHom (k := k) ρA).comp ψ = f := by
      refine huniq _ fun γ => ?_
      have h : (ρA γ).1.map ((liftHom (k := k) ρA).comp ψ)
          = ((ρA γ).1.map ψ).map (liftHom (k := k) ρA) := by
        ext i j
        rfl
      rw [h, hψ]
      exact hφ γ
    have hb : AlgHom.id k A = f := by
      refine huniq _ fun γ => ?_
      ext i j
      rfl
    rw [ha, hb]
  exact ⟨AlgEquiv.ofAlgHom (liftHom ρA) ψ h2 h1, hφ⟩

end UniversalProperty

section Conjugation

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

/-- Conjugation by an invertible matrix `P` over `k`: exactly one `k`-algebra endomorphism of the
universal representation ring carries every universal matrix `X(γ)` to `P⁻¹ * X(γ) * P`. -/
theorem existsUnique_algHom_conj (P : GL (Fin 2) k) :
    ∃! f : RepRing k Γ →ₐ[k] RepRing k Γ, ∀ γ, (univMatrix k Γ γ).map f =
      (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ
        * P.1.map (algebraMap k (RepRing k Γ)) :=
  existsUnique_algHom_of_rep (conjRep k Γ P)

/-- The conjugations are automorphisms and form an action of `GL₂(k)` on the universal
representation ring: a homomorphism `f` from `GL₂(k)` to the group of `k`-algebra automorphisms
such that `f P` carries every universal matrix `X(γ)` to `P⁻¹ * X(γ) * P`. -/
theorem exists_monoidHom_algEquiv_conj :
    ∃ f : GL (Fin 2) k →* (RepRing k Γ ≃ₐ[k] RepRing k Γ),
      ∀ (P : GL (Fin 2) k) (γ : Γ), (univMatrix k Γ γ).map (f P) =
        (P⁻¹).1.map (algebraMap k (RepRing k Γ)) * univMatrix k Γ γ
          * P.1.map (algebraMap k (RepRing k Γ)) := by
  have h : ∀ P Q : GL (Fin 2) k, P * Q = 1 →
      (conjHom k Γ P).comp (conjHom k Γ Q) = AlgHom.id k (RepRing k Γ) := by
    intro P Q hPQ
    rw [← conjHom_mul, hPQ, conjHom_one]
  exact ⟨
    { toFun := fun P => AlgEquiv.ofAlgHom (conjHom k Γ P) (conjHom k Γ P⁻¹)
        (h P P⁻¹ (mul_inv_cancel P)) (h P⁻¹ P (inv_mul_cancel P))
      map_one' := AlgEquiv.ext fun x => by
        show conjHom k Γ 1 x = x
        rw [conjHom_one]
        rfl
      map_mul' := fun P Q => AlgEquiv.ext fun x => by
        show conjHom k Γ (P * Q) x = conjHom k Γ P (conjHom k Γ Q x)
        rw [conjHom_mul]
        rfl },
    fun P γ => map_conjHom_univMatrix k Γ P γ⟩

end Conjugation

section Identities

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

/-- The universal matrices have determinant one. -/
theorem det_univMatrix_eq_one (γ : Γ) : (univMatrix k Γ γ).det = 1 :=
  det_univMatrix k Γ γ

/-- The universal matrices multiply as the elements of the group do. -/
theorem univMatrix_mul_eq (γ δ : Γ) :
    univMatrix k Γ (γ * δ) = univMatrix k Γ γ * univMatrix k Γ δ :=
  univMatrix_mul k Γ γ δ

/-- The universal matrix of the identity element is the identity matrix. -/
theorem univMatrix_one_eq : univMatrix k Γ (1 : Γ) = 1 :=
  univMatrix_one k Γ

/-- The universal matrix of an inverse is the adjugate of the universal matrix. -/
theorem univMatrix_inv_eq (γ : Γ) : univMatrix k Γ γ⁻¹ = (univMatrix k Γ γ).adjugate := by
  have h : univMatrix k Γ γ⁻¹ * univMatrix k Γ γ = 1 := by
    rw [← univMatrix_mul, inv_mul_cancel, univMatrix_one]
  have h2 : univMatrix k Γ γ * (univMatrix k Γ γ).adjugate = 1 := by
    rw [mul_adjugate, det_univMatrix, one_smul]
  calc univMatrix k Γ γ⁻¹
      = univMatrix k Γ γ⁻¹ * (univMatrix k Γ γ * (univMatrix k Γ γ).adjugate) := by
        rw [h2, mul_one]
    _ = (univMatrix k Γ γ).adjugate := by rw [← mul_assoc, h, one_mul]

/-- Over a nontrivial base ring the universal representation ring is nontrivial: the trivial
representation gives it a point. -/
theorem nontrivial_repRing [Nontrivial k] : Nontrivial (RepRing k Γ) :=
  (liftHom (k := k) (1 : Γ →* SpecialLinearGroup (Fin 2) k)).toRingHom.domain_nontrivial

/-- The universal representation ring is generated, as an algebra, by the entries of the
universal matrices. -/
theorem adjoin_entries_eq_top :
    Algebra.adjoin k (Set.range fun x : Γ × Fin 2 × Fin 2 => univMatrix k Γ x.1 x.2.1 x.2.2)
      = ⊤ := by
  have h : (Set.range fun x : Γ × Fin 2 × Fin 2 => univMatrix k Γ x.1 x.2.1 x.2.2)
      = mk k Γ '' Set.range MvPolynomial.X := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
    (AlgHom.range_eq_top _).2 (mk_surjective k Γ)]

end Identities

section TrivialGroup

/-- Value: the universal representation ring of the trivial group is the base ring. -/
theorem bijective_algebraMap_unit (k : Type*) [CommRing k] :
    Function.Bijective (algebraMap k (RepRing k Unit)) := by
  constructor
  · intro a b h
    have h2 := congrArg (liftHom (k := k) (1 : Unit →* SpecialLinearGroup (Fin 2) k)) h
    simpa using h2
  · intro x
    have hle : Algebra.adjoin k
        (Set.range fun x : Unit × Fin 2 × Fin 2 => univMatrix k Unit x.1 x.2.1 x.2.2) ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨γ, i, j⟩, rfl⟩
      have h1 : univMatrix k Unit γ = 1 := univMatrix_one k Unit
      show univMatrix k Unit γ i j ∈ (⊥ : Subalgebra k (RepRing k Unit))
      rw [h1, Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [adjoin_entries_eq_top] at hle
    exact Algebra.mem_bot.1 (hle Algebra.mem_top)

end TrivialGroup

section FreeGroup

variable (k : Type*) [CommRing k] (α : Type*)

/-- The relations `det Y(a) = 1`, one for each `a`, between the entries `y (a, i, j)` of a family
of generic matrices `Y(a)`: they present the coordinate ring of a product of copies of `SL₂`. -/
def slRelations : Set (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  Set.range fun a : α => (Matrix.of fun i j : Fin 2 =>
    (MvPolynomial.X (a, i, j) : MvPolynomial (α × Fin 2 × Fin 2) k)).det - 1

/-- Value: the universal representation ring of the free group on `α` is the coordinate ring of
the product of copies of `SL₂` indexed by `α`; the isomorphism carries the entries of the
universal matrix of each generator to the coordinates of the corresponding copy. -/
theorem exists_algEquiv_freeGroup :
    ∃ e : RepRing k (FreeGroup α) ≃ₐ[k]
        MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (slRelations k α),
      ∀ a i j, e (univMatrix k (FreeGroup α) (FreeGroup.of a) i j)
        = Ideal.Quotient.mk (Ideal.span (slRelations k α)) (MvPolynomial.X (a, i, j)) := by
  set I := Ideal.span (slRelations k α) with hI
  let Y : α → Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k) := fun a =>
    Matrix.of fun i j => MvPolynomial.X (a, i, j)
  have hdet : ∀ a, ((Y a).map (Ideal.Quotient.mk I)).det = 1 := by
    intro a
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← sub_eq_zero,
      ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨a, rfl⟩
  let ρ₀ : FreeGroup α →* SpecialLinearGroup (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ I) :=
    FreeGroup.lift fun a => ⟨(Y a).map (Ideal.Quotient.mk I), hdet a⟩
  let φ : RepRing k (FreeGroup α) →ₐ[k] MvPolynomial (α × Fin 2 × Fin 2) k ⧸ I := liftHom ρ₀
  let ψ₀ : MvPolynomial (α × Fin 2 × Fin 2) k →ₐ[k] RepRing k (FreeGroup α) :=
    MvPolynomial.aeval fun x => univMatrix k (FreeGroup α) (FreeGroup.of x.1) x.2.1 x.2.2
  have hψ₀Y : ∀ a, (Y a).map ψ₀ = univMatrix k (FreeGroup α) (FreeGroup.of a) := by
    intro a
    ext i j
    simp [Y, ψ₀]
  have hψ₀ : ∀ p ∈ I, ψ₀ p = 0 := by
    have hle : I ≤ RingHom.ker ψ₀.toRingHom := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      show ψ₀ ((Y a).det - 1) = 0
      rw [map_sub, map_one, ← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
        AlgHom.coe_toRingHom, hψ₀Y, det_univMatrix, sub_self]
    exact fun p hp => hle hp
  let ψ : (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ I) →ₐ[k] RepRing k (FreeGroup α) :=
    Ideal.Quotient.liftₐ I ψ₀ hψ₀
  have hφ : ∀ γ, (univMatrix k (FreeGroup α) γ).map φ = (ρ₀ γ).1 := map_liftHom_univMatrix ρ₀
  have hψY : ∀ a, ((Y a).map (Ideal.Quotient.mk I)).map ψ
      = univMatrix k (FreeGroup α) (FreeGroup.of a) := by
    intro a
    rw [← hψ₀Y]
    ext i j
    rfl
  have h1 : φ.comp ψ = AlgHom.id k _ := by
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun x => ?_)
    have h := congrFun (congrFun (hφ (FreeGroup.of x.1)) x.2.1) x.2.2
    have h' : ρ₀ (FreeGroup.of x.1) = ⟨(Y x.1).map (Ideal.Quotient.mk I), hdet x.1⟩ :=
      FreeGroup.lift_apply_of
    rw [h'] at h
    show φ (ψ₀ (MvPolynomial.X x)) = Ideal.Quotient.mk I (MvPolynomial.X x)
    rw [MvPolynomial.aeval_X]
    exact h
  have h2 : ψ.comp φ = AlgHom.id k _ := by
    refine algHom_ext_univMatrix k (FreeGroup α) fun γ => ?_
    have hr : (SpecialLinearGroup.map (ψ : _ →+* RepRing k (FreeGroup α))).comp ρ₀
        = univRep k (FreeGroup α) := by
      refine FreeGroup.ext_hom _ _ fun a => Subtype.ext ?_
      have h' : ρ₀ (FreeGroup.of a) = ⟨(Y a).map (Ideal.Quotient.mk I), hdet a⟩ :=
        FreeGroup.lift_apply_of
      show (ρ₀ (FreeGroup.of a)).1.map ψ = univMatrix k (FreeGroup α) (FreeGroup.of a)
      rw [h']
      exact hψY a
    have h3 : (univMatrix k (FreeGroup α) γ).map (ψ.comp φ)
        = ((univMatrix k (FreeGroup α) γ).map φ).map ψ := by
      ext i j
      rfl
    rw [h3, hφ]
    have h4 := congrArg (fun r : FreeGroup α →* SpecialLinearGroup (Fin 2) _ => (r γ).1) hr
    ext i j
    exact congrFun (congrFun h4 i) j
  refine ⟨AlgEquiv.ofAlgHom φ ψ h1 h2, fun a i j => ?_⟩
  have h := congrFun (congrFun (hφ (FreeGroup.of a)) i) j
  have h' : ρ₀ (FreeGroup.of a) = ⟨(Y a).map (Ideal.Quotient.mk I), hdet a⟩ :=
    FreeGroup.lift_apply_of
  rw [h'] at h
  exact h

end FreeGroup

section FreeAbelian

variable (k : Type*) [CommRing k]

/-- The generic matrix `Y(t)`, for `t = 0, 1`: its `(i, j)` entry is the indeterminate
`y (t, i, j)`. -/
noncomputable def genericPair (t : Fin 2) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k) :=
  Matrix.of fun i j => MvPolynomial.X (t, i, j)

/-- The relations between the entries of the two generic matrices `Y(0)` and `Y(1)` saying that
both have determinant one and that they commute: they present the coordinate ring of the scheme
of pairs of commuting matrices of `SL₂`. -/
def commRelations : Set (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k) :=
  {p | ∃ t, p = (genericPair k t).det - 1} ∪
    {p | ∃ i j, p = (genericPair k 0 * genericPair k 1 - genericPair k 1 * genericPair k 0) i j}

/-- Example: the universal representation ring of the free abelian group of rank two is the
coordinate ring of the scheme of pairs of commuting matrices of `SL₂`; the isomorphism carries
the entries of the universal matrices of the two generators to the coordinates of the two
matrices. -/
theorem exists_algEquiv_int_prod_int :
    ∃ e : RepRing k (Multiplicative ℤ × Multiplicative ℤ) ≃ₐ[k]
        MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ Ideal.span (commRelations k),
      (∀ i j, e (univMatrix k (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1) i j)
        = Ideal.Quotient.mk (Ideal.span (commRelations k)) (MvPolynomial.X (0, i, j))) ∧
      ∀ i j, e (univMatrix k (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) i j)
        = Ideal.Quotient.mk (Ideal.span (commRelations k)) (MvPolynomial.X (1, i, j)) := by
  set Γ := Multiplicative ℤ × Multiplicative ℤ with hΓ
  set I := Ideal.span (commRelations k) with hI
  let Y : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k) :=
    genericPair k
  let gen : Fin 2 → Γ := ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  have hgen : gen 0 * gen 1 = gen 1 * gen 0 := by
    show ((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ)
        * (1, Multiplicative.ofAdd 1) = (1, Multiplicative.ofAdd 1) * (Multiplicative.ofAdd 1, 1)
    rw [Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul]
  have hdet : ∀ t, ((Y t).map (Ideal.Quotient.mk I)).det = 1 := by
    intro t
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← sub_eq_zero,
      ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl ⟨t, rfl⟩)
  have hcomm : (Y 0).map (Ideal.Quotient.mk I) * (Y 1).map (Ideal.Quotient.mk I)
      = (Y 1).map (Ideal.Quotient.mk I) * (Y 0).map (Ideal.Quotient.mk I) := by
    ext i j
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, j, rfl⟩)
  let A : Fin 2 → SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I) :=
    fun t => ⟨(Y t).map (Ideal.Quotient.mk I), hdet t⟩
  have hA : Commute (A 0) (A 1) := Subtype.ext hcomm
  let ρ₀ : Γ →* SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I) :=
    MonoidHom.noncommCoprod (zpowersHom _ (A 0)) (zpowersHom _ (A 1)) fun m n => by
      rw [zpowersHom_apply, zpowersHom_apply]
      exact hA.zpow_zpow _ _
  have hρ₀ : ∀ t, ρ₀ (gen t) = A t := by
    intro t
    fin_cases t
    · show ρ₀ (Multiplicative.ofAdd 1, 1) = A 0
      rw [MonoidHom.noncommCoprod_apply]
      simp
    · show ρ₀ (1, Multiplicative.ofAdd 1) = A 1
      rw [MonoidHom.noncommCoprod_apply]
      simp
  let φ : RepRing k Γ →ₐ[k] MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I := liftHom ρ₀
  let ψ₀ : MvPolynomial (Fin 2 × Fin 2 × Fin 2) k →ₐ[k] RepRing k Γ :=
    MvPolynomial.aeval fun x => univMatrix k Γ (gen x.1) x.2.1 x.2.2
  have hψ₀Y : ∀ t, (Y t).map ψ₀ = univMatrix k Γ (gen t) := by
    intro t
    ext i j
    simp [Y, ψ₀, genericPair]
  have hψ₀ : ∀ p ∈ I, ψ₀ p = 0 := by
    have hle : I ≤ RingHom.ker ψ₀.toRingHom := by
      rw [hI, Ideal.span_le]
      rintro _ (⟨t, rfl⟩ | ⟨i, j, rfl⟩)
      · show ψ₀ ((Y t).det - 1) = 0
        rw [map_sub, map_one, ← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
          AlgHom.coe_toRingHom, hψ₀Y, det_univMatrix, sub_self]
      · show ψ₀ ((Y 0 * Y 1 - Y 1 * Y 0) i j) = 0
        have h : ((Y 0 * Y 1 - Y 1 * Y 0).map ψ₀) i j = 0 := by
          rw [Matrix.map_sub ψ₀ (map_sub _), Matrix.map_mul, Matrix.map_mul, hψ₀Y, hψ₀Y,
            ← univMatrix_mul, ← univMatrix_mul, hgen, sub_self, Matrix.zero_apply]
        exact h
    exact fun p hp => hle hp
  let ψ : (MvPolynomial (Fin 2 × Fin 2 × Fin 2) k ⧸ I) →ₐ[k] RepRing k Γ :=
    Ideal.Quotient.liftₐ I ψ₀ hψ₀
  have hφ : ∀ γ, (univMatrix k Γ γ).map φ = (ρ₀ γ).1 := map_liftHom_univMatrix ρ₀
  have hφgen : ∀ t i j, φ (univMatrix k Γ (gen t) i j)
      = Ideal.Quotient.mk I (MvPolynomial.X (t, i, j)) := by
    intro t i j
    have h := congrFun (congrFun (hφ (gen t)) i) j
    rw [hρ₀] at h
    exact h
  have hψY : ∀ t, (A t).1.map ψ = univMatrix k Γ (gen t) := by
    intro t
    rw [← hψ₀Y]
    ext i j
    rfl
  have h1 : φ.comp ψ = AlgHom.id k _ := by
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun x => ?_)
    show φ (ψ₀ (MvPolynomial.X x)) = Ideal.Quotient.mk I (MvPolynomial.X x)
    rw [MvPolynomial.aeval_X]
    exact hφgen x.1 x.2.1 x.2.2
  have h2 : ψ.comp φ = AlgHom.id k _ := by
    refine algHom_ext_univMatrix k Γ fun γ => ?_
    have hr : (SpecialLinearGroup.map (ψ : _ →+* RepRing k Γ)).comp ρ₀ = univRep k Γ := by
      have hext : ∀ f g : Γ →* SpecialLinearGroup (Fin 2) (RepRing k Γ),
          f (gen 0) = g (gen 0) → f (gen 1) = g (gen 1) → f = g := by
        intro f g h0 h1
        have hl : f.comp (MonoidHom.inl _ _) = g.comp (MonoidHom.inl _ _) :=
          MonoidHom.ext_mint h0
        have hr : f.comp (MonoidHom.inr _ _) = g.comp (MonoidHom.inr _ _) :=
          MonoidHom.ext_mint h1
        refine MonoidHom.ext fun x => ?_
        have hx : x = (x.1, 1) * (1, x.2) := by
          rw [Prod.mk_mul_mk, mul_one, one_mul]
        rw [hx, map_mul, map_mul]
        exact congrArg₂ (· * ·) (DFunLike.congr_fun hl x.1) (DFunLike.congr_fun hr x.2)
      refine hext _ _ (Subtype.ext ?_) (Subtype.ext ?_)
      · show (ρ₀ (gen 0)).1.map ψ = univMatrix k Γ (gen 0)
        rw [hρ₀]
        exact hψY 0
      · show (ρ₀ (gen 1)).1.map ψ = univMatrix k Γ (gen 1)
        rw [hρ₀]
        exact hψY 1
    have h3 : (univMatrix k Γ γ).map (ψ.comp φ) = ((univMatrix k Γ γ).map φ).map ψ := by
      ext i j
      rfl
    rw [h3, hφ]
    have h4 := congrArg (fun r : Γ →* SpecialLinearGroup (Fin 2) _ => (r γ).1) hr
    ext i j
    exact congrFun (congrFun h4 i) j
  exact ⟨AlgEquiv.ofAlgHom φ ψ h1 h2, hφgen 0, hφgen 1⟩

end FreeAbelian

end CharacterVariety.RepRing.Sanity
