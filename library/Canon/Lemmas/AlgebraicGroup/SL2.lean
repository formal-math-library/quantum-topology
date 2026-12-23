/-
The special linear group of rank two as an affine group scheme: the group is smooth and connected,
and its smooth connected solvable normal subgroups are trivial.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Simple
import Canon.Lemmas.AlgebraicGroup.DerivedSeries
import Canon.Lemmas.AlgebraicGroup.SL2.CoordinateRing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The group scheme `SL₂`

The group functor `SL₂` over a field `K` sends a commutative `K`-algebra `R` to the group
`SL(2, R)` of `2 × 2` matrices of determinant one.

* `AlgebraicGroup.SL2.corep K`: the functor is corepresented by the ring `K[x_ij] / (det - 1)`.
* `AlgebraicGroup.SL2.isSmooth_functor`, `isConnected_functor`: `SL₂` is smooth and connected.
* `AlgebraicGroup.SL2.exists_mul_ne_mul`: over a nonzero algebra `SL₂` has two points that do not
  commute.
* `AlgebraicGroup.SL2.surjective_algebraMap_of_forall_eq_or_eq`: a connected reduced scheme of
  finite type over a field with a rational point and at most one other geometric point is a
  point.
* `AlgebraicGroup.SL2.le_center_of_normal_of_isSolvable`: a solvable normal subgroup of
  `SL(2, F)` is central, by the simplicity of `PSL(2, F)`.
* `AlgebraicGroup.SL2.range_eq_bot_of_isSolvable`, `range_eq_bot_of_isSolvable_points`: a smooth
  connected normal subgroup of `SL₂` that is solvable, as a group scheme over the algebraic
  closure or on its points over the algebraic closure, is trivial: the radical of `SL₂` is
  trivial.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
  AlgebraicGeometry.FunctorOfPoints TensorProduct

noncomputable section

namespace AlgebraicGroup.SL2

variable (K : Type u) [Field K]

/-- The group functor `SL₂`: a commutative `K`-algebra `R` goes to `SL(2, R)`. -/
def functor : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) R)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
  map_id R := by
    apply GrpCat.hom_ext
    ext g : 1
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    ext g : 1
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rfl

/-- The group functor `SL₂` is corepresented by the ring `K[x_ij] / (det - 1)`. -/
def corep : (functor K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (CoordRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => matrixOfHom K f.hom
      invFun := fun g => CommAlgCat.ofHom (evalHom K g)
      left_inv := fun f => CommAlgCat.hom_ext ((points K Y).left_inv f.hom)
      right_inv := fun g => (points K Y).right_inv g }
  homEquiv_comp {Y Y'} f g := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rfl

/-- `SL₂` is an affine group scheme: corepresented by `K[a, b, c, d] / (a d - b c - 1)`. -/
instance isCorepresentable : (functor K ⋙ forget GrpCat).IsCorepresentable :=
  (corep K).isCorepresentable

section Smooth

/-- `SL₂` is smooth: its ring is of finite type and geometrically reduced. -/
theorem isSmooth_functor : IsSmooth (functor K) :=
  ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (CoordRing K)))
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX),
    Algebra.IsGeometricallyReduced.of_injective
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.toAlgHom
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.injective⟩

/-- `SL₂` is connected. -/
theorem isConnected_functor : IsConnected (functor K) := by
  have : IsDomain (ringOfFunctions (C := CommAlgCat.{u} K) (functor K ⋙ forget GrpCat)) :=
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.injective.isDomain
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.toRingEquiv.toRingHom
  exact inferInstanceAs (ConnectedSpace (PrimeSpectrum _))

end Smooth

section NonCommutative

variable (K : Type u) [Field K]

/-- Over a nonzero algebra `R` the group `SL(2, R)` is not commutative: the two elementary
unipotent matrices do not commute. -/
theorem exists_mul_ne_mul (R : CommAlgCat.{u} K) [Nontrivial R] :
    ∃ a b : (functor K).obj R, a * b ≠ b * a := by
  refine ⟨(⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ :
      Matrix.SpecialLinearGroup (Fin 2) R),
    (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) R),
    fun h => ?_⟩
  have h00 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) R => g 0 0) h
  change (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) R) 0 0 =
    (!![1, 0; 1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) 0 0 at h00
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NonCommutative

section Points

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  {C : Type*} [CommRing C] [Algebra K C] [Algebra.FiniteType K C] [IsReduced C]

/-- A nonzero function on a reduced scheme of finite type over a field `K` does not vanish at
some point with values in a given algebraically closed extension of `K`. -/
theorem exists_algHom_apply_ne_zero {f : C} (hf : f ≠ 0) : ∃ p : C →ₐ[K] Ω, p f ≠ 0 := by
  have hJ : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := K) (B := C)
  have hjac : (⊥ : Ideal C).jacobson = ⊥ := hJ.out Ideal.isRadical_bot
  obtain ⟨m, hm, hfm⟩ : ∃ m : Ideal C, m.IsMaximal ∧ f ∉ m := by
    by_contra! h
    refine hf ?_
    have h' : f ∈ (⊥ : Ideal C).jacobson := Ideal.mem_sInf.2 fun {J} hJ => h J hJ.2
    rwa [hjac, Ideal.mem_bot] at h'
  let _ := Ideal.Quotient.field m
  have hft : Algebra.FiniteType K (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have hfin : Module.Finite K (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (C ⧸ m)
  have halg : Algebra.IsAlgebraic K (C ⧸ m) := Algebra.IsAlgebraic.of_finite K (C ⧸ m)
  let q : (C ⧸ m) →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨q.comp (Ideal.Quotient.mkₐ K m), ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, (map_ne_zero_iff q q.injective)]
  exact fun h0 => hfm (Ideal.Quotient.eq_zero_iff_mem.1 h0)

variable [Algebra.IsAlgebraic K Ω] [ConnectedSpace (PrimeSpectrum C)]

/-- A connected reduced scheme of finite type over a field `K` with a rational point `e` and at
most one other point with values in an algebraic closure of `K` is the point `Spec K`. -/
theorem surjective_algebraMap_of_forall_eq_or_eq (e : C →ₐ[K] K) (p₂ : C →ₐ[K] Ω)
    (h : ∀ p : C →ₐ[K] Ω, p = (Algebra.ofId K Ω).comp e ∨ p = p₂) :
    Function.Surjective (algebraMap K C) := by
  have he : ∀ f, (Algebra.ofId K Ω).comp e f = algebraMap K Ω (e f) := fun f => rfl
  have key : ∀ f : C, (Algebra.ofId K Ω).comp e f = 0 → p₂ f = 0 → f = 0 := by
    intro f h1 h2
    by_contra hf
    obtain ⟨p, hp⟩ := exists_algHom_apply_ne_zero (K := K) Ω hf
    rcases h p with rfl | rfl
    · exact hp h1
    · exact hp h2
  have hsub : ∀ f : C, (Algebra.ofId K Ω).comp e (f - algebraMap K C (e f)) = 0 := by
    intro f
    rw [he, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self, map_zero]
  by_cases h12 : (Algebra.ofId K Ω).comp e = p₂
  · intro f
    refine ⟨e f, ?_⟩
    have h0 : f - algebraMap K C (e f) = 0 := key _ (hsub f) (by rw [← h12]; exact hsub f)
    exact (sub_eq_zero.1 h0).symm
  · exfalso
    obtain ⟨f, hf⟩ : ∃ f, (Algebra.ofId K Ω).comp e f ≠ p₂ f := by
      by_contra! hh
      exact h12 (AlgHom.ext hh)
    have hc0 : p₂ (f - algebraMap K C (e f)) ≠ 0 := by
      rw [map_sub, AlgHom.commutes, sub_ne_zero]
      exact fun h0 => hf ((he f).trans h0.symm)
    have hint : IsIntegral K (p₂ (f - algebraMap K C (e f))) :=
      (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    have hP0 := minpoly.coeff_zero_ne_zero hint hc0
    set P := minpoly K (p₂ (f - algebraMap K C (e f))) with hP
    set g : C := (P.coeff 0)⁻¹ • Polynomial.aeval (f - algebraMap K C (e f)) P with hg
    have hg1 : (Algebra.ofId K Ω).comp e g = 1 := by
      rw [hg, map_smul, ← Polynomial.aeval_algHom_apply, hsub,
        ← Polynomial.coeff_zero_eq_aeval_zero', Algebra.smul_def, ← map_mul,
        inv_mul_cancel₀ hP0, map_one]
    have hg2 : p₂ g = 0 := by
      rw [hg, map_smul, ← Polynomial.aeval_algHom_apply, hP, minpoly.aeval, smul_zero]
    have hidem : IsIdempotentElem g := by
      have h0 := key (g * g - g) (by rw [map_sub, map_mul, hg1, mul_one, sub_self])
        (by rw [map_sub, map_mul, hg2, mul_zero, sub_self])
      exact sub_eq_zero.1 h0
    have hclopen : IsClopen (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C)) :=
      PrimeSpectrum.isClopen_iff.2 ⟨g, hidem, rfl⟩
    rcases isClopen_iff.1 hclopen with h0 | h0
    · have hx : (⟨RingHom.ker ((Algebra.ofId K Ω).comp e).toRingHom, RingHom.ker_isPrime _⟩ :
          PrimeSpectrum C) ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C)) := by
        rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker]
        exact fun h1 => one_ne_zero (hg1.symm.trans h1)
      rw [h0] at hx
      exact hx
    · have hx : (⟨RingHom.ker p₂.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum C) ∈
          (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C)) := h0 ▸ Set.mem_univ _
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker] at hx
      exact hx hg2

end Points

section Central

variable {F : Type*} [Field F]

/-- Over a field with an element other than `0`, `1` and `-1`, a solvable normal subgroup of
`SL(2, F)` is central: its image in the simple group `PSL(2, F)` is trivial. -/
theorem le_center_of_normal_of_isSolvable (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [H.Normal] [Group.IsSolvable H] :
    H ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have hsimple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hF
  let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  have hn : (H.map π).Normal :=
    Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  rcases hn.eq_bot_or_eq_top with h | h
  · have h' := (Subgroup.map_eq_bot_iff H).1 h
    rwa [QuotientGroup.ker_mk'] at h'
  · exfalso
    have hs : Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
      refine Group.isSolvable_of_surjective (f := π.comp H.subtype) ?_
      intro y
      have hy : y ∈ H.map π := h ▸ Subgroup.mem_top y
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hcomm := IsSimpleGroup.comm_iff_isSolvable.2 hs
    have hc : commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊥ := by
      rw [commutator_eq_closure, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨a, b, rfl⟩
      rw [Set.mem_singleton_iff, commutatorElement_def, hcomm a b, mul_inv_cancel_right,
        mul_inv_cancel]
    exact bot_ne_top (hc.symm.trans (SL2Simple.PSL_commutator_eq_top hF))

/-- Over an algebraically closed field, an element of a solvable normal subgroup of `SL(2, F)` is
the matrix `1` or the matrix `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem [IsAlgClosed F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [H.Normal] [Group.IsSolvable H]
    {g : Matrix.SpecialLinearGroup (Fin 2) F} (hg : g ∈ H) :
    g = 1 ∨ (g : Matrix (Fin 2) (Fin 2) F) = -1 := by
  classical
  have hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, fun h => (sq_eq_one_iff.1 h).elim ha.2.1 ha.2.2⟩
  obtain ⟨r, hr, hrg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
    (le_center_of_normal_of_isSolvable hF H hg)
  rw [Fintype.card_fin] at hr
  rcases sq_eq_one_iff.1 hr with h1 | h1
  · left
    apply Subtype.ext
    rw [← hrg, h1, map_one]
    rfl
  · right
    rw [← hrg, h1, map_neg, map_one]

end Central

section Radical

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- A smooth connected normal subgroup of a group whose points over the algebraic closure are
`SL(2, F̄)` is trivial as soon as its group of points over the algebraic closure is solvable. -/
theorem range_eq_bot_of_mulEquiv
    (φ : G.obj (CommAlgCat.of F (AlgebraicClosure F)) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure F))
    (N : SmoothConnectedNormalSubgroup G)
    (hN : Group.IsSolvable (N.group.obj (CommAlgCat.of F (AlgebraicClosure F))))
    (R : CommAlgCat.{u} F) : (N.ι.app R).hom.range = ⊥ := by
  let ψ : N.group.obj (CommAlgCat.of F (AlgebraicClosure F)) →*
      Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure F) :=
    φ.toMonoidHom.comp (N.ι.app (CommAlgCat.of F (AlgebraicClosure F))).hom
  have hψ : Function.Injective ψ := φ.injective.comp (N.isClosedEmbedding.injective_app _)
  have hnormal : ψ.range.Normal := by
    rw [MonoidHom.range_comp]
    exact Subgroup.Normal.map (N.normal _) _ φ.surjective
  have hsolv : Group.IsSolvable ψ.range :=
    Group.isSolvable_of_surjective (f := ψ.rangeRestrict) ψ.rangeRestrict_surjective
  have h2 : ∀ n, ψ n = 1 ∨ (ψ n : Matrix (Fin 2) (Fin 2) (AlgebraicClosure F)) = -1 :=
    fun n => eq_one_or_eq_neg_one_of_mem ψ.range ⟨n, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : N.group.obj (CommAlgCat.of F (AlgebraicClosure F)),
      ∀ n, n = 1 ∨ n = n₀ := by
    by_cases hex : ∃ n, ψ n ≠ 1
    · obtain ⟨n₀, h0⟩ := hex
      refine ⟨n₀, fun n => ?_⟩
      rcases h2 n with h | h
      · exact Or.inl (hψ (h.trans (map_one ψ).symm))
      · exact Or.inr (hψ (Subtype.ext (h.trans ((h2 n₀).resolve_left h0).symm)))
    · push Not at hex
      exact ⟨1, fun n => Or.inl (hψ ((hex n).trans (map_one ψ).symm))⟩
  have hft : Algebra.FiniteType F
      (ringOfFunctions (C := CommAlgCat.{u} F) (N.group ⋙ forget GrpCat)) := N.isSmooth.1
  have hgr := N.isSmooth.2
  have hred : IsReduced (ringOfFunctions (C := CommAlgCat.{u} F) (N.group ⋙ forget GrpCat)) :=
    Algebra.isReduced_of_isGeometricallyReduced F
  have hconn : ConnectedSpace (PrimeSpectrum
      (ringOfFunctions (C := CommAlgCat.{u} F) (N.group ⋙ forget GrpCat))) := N.isConnected
  let hE := (N.group ⋙ forget GrpCat).corepresentableBy
  have hsurj : Function.Surjective (algebraMap F
      (ringOfFunctions (C := CommAlgCat.{u} F) (N.group ⋙ forget GrpCat))) := by
    refine surjective_algebraMap_of_forall_eq_or_eq (AlgebraicClosure F)
      (hE.homEquiv.symm (1 : N.group.obj (CommAlgCat.of F F))).hom
      (hE.homEquiv.symm n₀).hom fun p => ?_
    rcases hn₀ (hE.homEquiv (CommAlgCat.ofHom p)) with h | h
    · left
      have h1 : hE.homEquiv (hE.homEquiv.symm (1 : N.group.obj (CommAlgCat.of F F)) ≫
          CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F))) =
          (1 : N.group.obj (CommAlgCat.of F (AlgebraicClosure F))) := by
        rw [hE.homEquiv_comp, Equiv.apply_symm_apply]
        exact map_one (N.group.map (CommAlgCat.ofHom (Algebra.ofId F (AlgebraicClosure F)))).hom
      exact congrArg CommAlgCat.Hom.hom (hE.homEquiv.injective (h.trans h1.symm))
    · right
      exact congrArg CommAlgCat.Hom.hom ((Equiv.symm_apply_eq hE.homEquiv).2 h.symm).symm
  have hsub : Subsingleton (N.group.obj R) := by
    refine ⟨fun a b => ?_⟩
    apply hE.homEquiv.symm.injective
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro c
    obtain ⟨x, rfl⟩ := hsurj c
    rw [AlgHom.commutes, AlgHom.commutes]
  refine eq_bot_iff.2 ?_
  rintro _ ⟨n, rfl⟩
  rw [Subsingleton.elim n 1, map_one]
  exact Subgroup.mem_bot.2 rfl

end Radical

section SL2

variable (K : Type u) [Field K]

/-- The radical of `SL₂` is trivial: over the algebraic closure, a smooth connected normal
subgroup of `SL₂` that is solvable is the trivial subgroup. -/
theorem range_eq_bot_of_isSolvable
    (N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) (functor K)))
    (hN : AffineGroupScheme.IsSolvable N.group) (R : CommAlgCat.{u} (AlgebraicClosure K)) :
    (N.ι.app R).hom.range = ⊥ :=
  range_eq_bot_of_mulEquiv (MulEquiv.refl _) N (hN.isSolvable_points _) R

/-- The same over the ground field, for the notions that test solvability on `K̄`-points. -/
theorem range_eq_bot_of_isSolvable_points
    (N : SmoothConnectedNormalSubgroup (functor K))
    (hN : Group.IsSolvable (N.group.obj (CommAlgCat.of K (AlgebraicClosure K))))
    (R : CommAlgCat.{u} K) : (N.ι.app R).hom.range = ⊥ :=
  range_eq_bot_of_mulEquiv (MulEquiv.refl _) N hN R

end SL2

end AlgebraicGroup.SL2
