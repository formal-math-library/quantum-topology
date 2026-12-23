import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.Lemmas.AlgebraicTopology.DGAlgebra.CochainMonoid
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.Data.Countable.Small
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace DGAlgCat.Sanity

section DegZero

variable (R : Type u) [CommRing R] (B : Type v) [Ring B] [Algebra R B]

/-- The grading concentrated in degree `0`. -/
def degZero (n : ℤ) : Submodule R B := if n = 0 then ⊤ else ⊥

instance : SetLike.GradedMonoid (degZero R B) where
  one_mem := by simp [degZero]
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [degZero, hi, hj]
      · simp only [degZero, hj, if_false, Submodule.mem_bot] at hb
        simp [hb]
    · simp only [degZero, hi, if_false, Submodule.mem_bot] at ha
      simp [ha]

theorem isInternal_degZero : DirectSum.IsInternal (degZero R B) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp [degZero])))
  by_cases hi : i = 0
  · subst hi
    have : ⨆ (j : ℤ) (_ : j ≠ 0), degZero R B j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [degZero, hj]
    simp [this]
  · simp [degZero, hi]

noncomputable instance : GradedAlgebra (degZero R B) :=
  { (inferInstance : SetLike.GradedMonoid (degZero R B)) with
    toDecomposition := (isInternal_degZero R B).chooseDecomposition }

/-- The dg algebra `B` concentrated in degree `0`, with `d = 0`. -/
noncomputable abbrev ofAlgebra : DGAlgCat.{v} R where
  carrier := B
  deg := degZero R B
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

end DegZero

open DualNumber TrivSqZeroExt

/-- The grading `ℚ · 1` in degree `0`, `ℚ · ε` in degree `1`. -/
def dualDeg (n : ℤ) : Submodule ℚ (DualNumber ℚ) :=
  if n = 0 then ℚ ∙ 1 else if n = 1 then ℚ ∙ ε else ⊥

theorem mem_dualDeg {n : ℤ} {x : DualNumber ℚ} (hx : x ∈ dualDeg n) :
    (n = 0 ∧ ∃ r : ℚ, r • 1 = x) ∨ (n = 1 ∧ ∃ r : ℚ, r • ε = x) ∨ x = 0 := by
  unfold dualDeg at hx
  split_ifs at hx with h0 h1
  · exact .inl ⟨h0, Submodule.mem_span_singleton.1 hx⟩
  · exact .inr (.inl ⟨h1, Submodule.mem_span_singleton.1 hx⟩)
  · exact .inr (.inr ((Submodule.mem_bot _).1 hx))

instance : SetLike.GradedMonoid dualDeg where
  one_mem := by simp [dualDeg, Submodule.mem_span_singleton_self]
  mul_mem i j a b ha hb := by
    rcases mem_dualDeg ha with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · rw [smul_one_mul, zero_add]
      exact Submodule.smul_mem _ r hb
    · rcases mem_dualDeg hb with ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩ | rfl
      · rw [mul_smul_one, add_zero]
        exact Submodule.smul_mem _ s (Submodule.smul_mem _ r (by simp [dualDeg,
          Submodule.mem_span_singleton_self]))
      · simp
      · simp
    · simp

theorem eps_mem_dualDeg : (ε : DualNumber ℚ) ∈ dualDeg 1 := by
  rw [dualDeg, if_neg one_ne_zero, if_pos rfl]
  exact Submodule.mem_span_singleton_self _

theorem isInternal_dualDeg : DirectSum.IsInternal dualDeg := by
  have h1 : (1 : DualNumber ℚ) ∈ dualDeg 0 := by simp [dualDeg, Submodule.mem_span_singleton_self]
  have hε : (ε : DualNumber ℚ) ∈ dualDeg 1 := eps_mem_dualDeg
  have hle0 : ⨆ (j : ℤ) (_ : j ≠ 0), dualDeg j ≤ ℚ ∙ ε := iSup₂_le fun j hj => by
    unfold dualDeg; split_ifs <;> simp_all
  have hle1 : ⨆ (j : ℤ) (_ : j ≠ 1), dualDeg j ≤ ℚ ∙ 1 := iSup₂_le fun j hj => by
    unfold dualDeg; split_ifs <;> simp_all
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rcases mem_dualDeg hx with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hle0 hx')
      have := congrArg TrivSqZeroExt.fst hs
      simp at this
      simp [← this]
    · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hle1 hx')
      have := congrArg TrivSqZeroExt.snd hs
      simp at this
      simp [← this]
    · rfl
  · refine eq_top_iff.2 fun x _ => ?_
    have : x = x.fst • (1 : DualNumber ℚ) + x.snd • ε := by ext <;> simp
    rw [this]
    exact add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ h1))
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ hε))

/-- The differential `d(a + bε) = b` of the dual numbers. -/
def dualD : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ where
  toFun x := inl x.snd
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- The acyclic dg algebra `ℚ[ε]/ε²`, `|ε| = 1`, `dε = 1`. Its Leibniz rule holds only with the
Koszul sign: `d(ε · ε) = dε · ε − ε · dε = 0`. -/
noncomputable abbrev dual : DGAlgCat.{0} ℚ where
  carrier := DualNumber ℚ
  deg := dualDeg
  gradedAlgebra := { (inferInstance : SetLike.GradedMonoid dualDeg) with
    toDecomposition := isInternal_dualDeg.chooseDecomposition }
  d := dualD
  d_mem {n x} hx := by
    rcases mem_dualDeg hx with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · have : dualD (r • 1) = 0 := by ext <;> simp [dualD]
      rw [this]; exact zero_mem _
    · have : dualD (r • ε) = r • 1 := by ext <;> simp [dualD]
      rw [this]
      exact Submodule.smul_mem _ _ (by simp [dualDeg, Submodule.mem_span_singleton_self])
    · rw [map_zero]; exact zero_mem _
  d_d x := by ext <;> simp [dualD]
  d_mul {m x} y hx := by
    rcases mem_dualDeg hx with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · ext <;> simp [dualD]
    · ext <;> simp [dualD, Int.negOnePow_one]
    · simp

/-- The unit `ℚ → ℚ[ε]` (`r ↦ r · 1`) of the acyclic dual numbers, a morphism of dg algebras
from `ℚ` concentrated in degree `0`: it lands in degree `0`, and `d(r · 1) = 0`. -/
noncomputable def unitDual : DGAlgCat.Hom (ofAlgebra ℚ ℚ) dual where
  toAlgHom := Algebra.ofId ℚ (DualNumber ℚ)
  map_mem {n x} hx := by
    by_cases hn : n = 0
    · subst hn
      show algebraMap ℚ (DualNumber ℚ) x ∈ dualDeg 0
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (by simp [dualDeg, Submodule.mem_span_singleton_self])
    · simp only [ofAlgebra, degZero, hn, if_false, Submodule.mem_bot] at hx
      subst hx
      rw [map_zero]
      exact zero_mem _
  map_d x := by ext <;> simp [dualD, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]

section Prod

variable {R : Type u} [CommRing R] (A B : DGAlgCat.{v} R)

/-- The degreewise grading `(A × B)ₙ = Aₙ × Bₙ`. -/
def prodDeg (n : ℤ) : Submodule R (A.carrier × B.carrier) := (A.deg n).prod (B.deg n)

instance : SetLike.GradedMonoid (prodDeg A B) where
  one_mem := ⟨SetLike.GradedOne.one_mem, SetLike.GradedOne.one_mem⟩
  mul_mem _ _ _ _ ha hb :=
    ⟨SetLike.GradedMul.mul_mem ha.1 hb.1, SetLike.GradedMul.mul_mem ha.2 hb.2⟩

theorem isInternal_prodDeg : DirectSum.IsInternal (prodDeg A B) := by
  have iA := DirectSum.Decomposition.isInternal A.deg
  have iB := DirectSum.Decomposition.isInternal B.deg
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · have hA := iA.submodule_iSupIndep i
    have hB := iB.submodule_iSupIndep i
    refine Disjoint.mono_right (iSup₂_le fun j hj => Submodule.prod_mono
      (le_iSup₂ (f := fun j (_ : j ≠ i) => A.deg j) j hj)
      (le_iSup₂ (f := fun j (_ : j ≠ i) => B.deg j) j hj)) ?_
    rw [Submodule.disjoint_def] at hA hB ⊢
    intro x hx hx'
    exact Prod.ext (hA _ hx.1 hx'.1) (hB _ hx.2 hx'.2)
  · have h1 : ∀ a : A.carrier, ((a, 0) : A.carrier × B.carrier) ∈ ⨆ n, prodDeg A B n :=
      fun a => Submodule.iSup_induction A.deg
        (motive := fun a => ((a, 0) : A.carrier × B.carrier) ∈ ⨆ n, prodDeg A B n)
        (iA.submodule_iSup_eq_top ▸ Submodule.mem_top)
        (fun n a ha => Submodule.mem_iSup_of_mem n ⟨ha, zero_mem _⟩) (zero_mem _)
        (fun a b ha hb => by simpa using add_mem ha hb)
    have h2 : ∀ b : B.carrier, ((0, b) : A.carrier × B.carrier) ∈ ⨆ n, prodDeg A B n :=
      fun b => Submodule.iSup_induction B.deg
        (motive := fun b => ((0, b) : A.carrier × B.carrier) ∈ ⨆ n, prodDeg A B n)
        (iB.submodule_iSup_eq_top ▸ Submodule.mem_top)
        (fun n b hb => Submodule.mem_iSup_of_mem n ⟨zero_mem _, hb⟩) (zero_mem _)
        (fun a b ha hb => by simpa using add_mem ha hb)
    refine eq_top_iff.2 fun x _ => ?_
    have : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    rw [this]
    exact add_mem (h1 _) (h2 _)

/-- The product dg algebra `A × B`: degreewise grading, componentwise product and `d`. -/
noncomputable abbrev prod : DGAlgCat.{v} R where
  carrier := A.carrier × B.carrier
  deg := prodDeg A B
  gradedAlgebra := { (inferInstance : SetLike.GradedMonoid (prodDeg A B)) with
    toDecomposition := (isInternal_prodDeg A B).chooseDecomposition }
  d := A.d.prodMap B.d
  d_mem hx := ⟨A.d_mem hx.1, B.d_mem hx.2⟩
  d_d x := Prod.ext (A.d_d x.1) (B.d_d x.2)
  d_mul y hx := Prod.ext (A.d_mul y.1 hx.1) (B.d_mul y.2 hx.2)

/-- The diagonal `A ⟶ A × A`, `x ↦ (x, x)`. -/
def diag : DGAlgCat.Hom A (prod A A) where
  toAlgHom := (AlgHom.id R A.carrier).prod (AlgHom.id R A.carrier)
  map_mem hx := ⟨hx, hx⟩
  map_d _ := rfl

end Prod

/-- The diagonal `ℚ[ε] ⟶ ℚ[ε] × ℚ[ε]` of the acyclic dual numbers: a morphism between dg algebras
with nonzero differentials (`dε = 1`, `d(ε, 0) = (1, 0)`), neither an identity nor a map out
of the initial or into the terminal dg algebra. -/
noncomputable def diagDual : DGAlgCat.Hom dual (prod dual dual) := diag dual

/-- Test (an algebra concentrated in degree `0` with `d = 0` is just an associative
algebra): `B ↦ ofAlgebra B` is fully faithful, dg maps being exactly the algebra maps. -/
theorem bijective_toAlgHom_ofAlgebra (R : Type u) [CommRing R] (B C : Type v) [Ring B]
    [Algebra R B] [Ring C] [Algebra R C] :
    Function.Bijective (fun f : ofAlgebra R B ⟶ ofAlgebra R C => f.toAlgHom) := by
  refine ⟨fun f g h => Hom.ext h, fun φ => ⟨⟨φ, fun {n x} hx => ?_, fun x => ?_⟩, rfl⟩⟩
  · by_cases hn : n = 0
    · simp [degZero, hn]
    · simp only [degZero, hn, if_false, Submodule.mem_bot] at hx ⊢
      simp [hx]
  · simp

/-- Dg algebras are the monoids in Mathlib's monoidal category of cochain complexes of modules, with
the grading reversed: there is an equivalence of categories under which the cochains of degree `n`
are the elements of degree `-n`, with the same differential and the same products. -/
theorem exists_equivalence_mon (R : Type u) [CommRing R] :
    ∃ (e : DGAlgCat.{u} R ≌ Mon (CochainComplex (ModuleCat.{u} R) ℤ))
      (i : ∀ (A : DGAlgCat.{u} R) (n : ℤ), (e.functor.obj A).X.X n →ₗ[R] A.carrier),
      ∀ A : DGAlgCat.{u} R, let M := e.functor.obj A
        (∀ n, Function.Injective (i A n) ∧ LinearMap.range (i A n) = A.deg (-n)) ∧
        (∀ n x, i A (n + 1) (M.X.d n (n + 1) x) = A.d (i A n x)) ∧
        ∀ p q x y, i A (p + q) (M.mon.mul.f (p + q)
          (HomologicalComplex.ιTensorObj M.X M.X p q (p + q) rfl (x ⊗ₜ[R] y))) =
            i A p x * i A q y :=
  DGAlgCat.exists_equivalence_mon R

/-- Characterisation (`A = ⨁ Aₙ`): every element is a sum of homogeneous elements. -/
theorem iSup_deg_eq_top {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) : ⨆ n, A.deg n = ⊤ :=
  (DirectSum.Decomposition.isInternal A.deg).submodule_iSup_eq_top

/-- Characterisation (Leibniz, easiest instance): `d 1 = 0`. -/
theorem d_one {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) : A.d 1 = 0 := by
  simpa using A.d_mul (1 : A.carrier) SetLike.GradedOne.one_mem

/-- The differential lowers the degree, so it vanishes on an algebra concentrated in degree `0`. -/
theorem d_eq_zero_of_deg_zero_eq_top {R : Type u} [CommRing R] (A : DGAlgCat.{v} R)
    (h : A.deg 0 = ⊤) : A.d = 0 := by
  ext x
  have h₁ : A.d x ∈ A.deg (0 - 1) := A.d_mem (h.symm ▸ Submodule.mem_top)
  have h₂ : A.d x ∈ A.deg 0 := h.symm ▸ Submodule.mem_top
  by_contra hx
  exact absurd (DirectSum.degree_eq_of_mem_mem A.deg h₁ h₂ hx) (by simp)

/-- The sign of the Leibniz rule stands at the term in which the second factor is differentiated:
if `1` is the boundary of an element `e` of degree one, then every cycle `y` is the boundary of
`e * y`, and not of its negative. -/
theorem d_mul_of_d_eq_one {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) {e y : A.carrier}
    (he : e ∈ A.deg 1) (h : A.d e = 1) (hy : A.d y = 0) : A.d (e * y) = y := by
  rw [A.d_mul y he, h, hy, one_mul, mul_zero, smul_zero, add_zero]

/-- A nonzero dg algebra over `ℚ` can have `1` as a boundary of a degree-`1` element
(`ℚ[ε]`, `dε = 1`). Without the Koszul sign, `d(ε²) = 2ε` and `d²(ε²) = 2 ≠ 0`. -/
theorem exists_nontrivial_d_eq_one :
    ∃ A : DGAlgCat.{0} ℚ, Nontrivial A.carrier ∧ ∃ e ∈ A.deg 1, A.d e = 1 :=
  ⟨dual, inferInstanceAs (Nontrivial (DualNumber ℚ)), ε,
    eps_mem_dualDeg, by ext <;> simp [dualD]⟩

open MvPolynomial in
/-- That `d` squares to zero does not follow from the other laws. On the polynomials over `ℤ/2` in
`y` of degree one and `x` of degree two the map `d = ∂/∂y + y ∂/∂x` lowers the degree by one and
satisfies the Leibniz rule, but `d (d x) = d y = 1`, so it is not the differential of a dg
algebra. -/
theorem exists_leibniz_not_dGAlgCat :
    ∃ (w : Fin 2 → ℤ) (d : MvPolynomial (Fin 2) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2)),
      (∀ {n : ℤ} {x}, x ∈ weightedHomogeneousSubmodule (ZMod 2) w n →
        d x ∈ weightedHomogeneousSubmodule (ZMod 2) w (n - 1)) ∧
      (∀ {m : ℤ} {x} (y), x ∈ weightedHomogeneousSubmodule (ZMod 2) w m →
        d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)) ∧
      ∀ (A : DGAlgCat.{0} (ZMod 2)) (e : MvPolynomial (Fin 2) (ZMod 2) ≃ₐ[ZMod 2] A.carrier),
        ∃ x, e (d x) ≠ A.d (e x) := by
  refine ⟨![1, 2], (pderiv 0).toLinearMap + LinearMap.mulLeft _ (X 0) ∘ₗ (pderiv 1).toLinearMap,
    ?_, ?_, ?_⟩
  · intro n x hx
    rw [mem_weightedHomogeneousSubmodule] at hx ⊢
    refine (hx.pderiv (i := 0) (by simp)).add ?_
    have h := (isWeightedHomogeneous_X (ZMod 2) ![(1 : ℤ), 2] 0).mul
      (hx.pderiv (i := 1) (n' := n - 2) (by simp))
    rwa [show ![(1 : ℤ), 2] 0 + (n - 2) = n - 1 by simp; ring] at h
  · intro m x y _
    have hs (z : MvPolynomial (Fin 2) (ZMod 2)) : (m.negOnePow : ℤ) • z = z := by
      rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h, CharTwo.neg_eq]
    simp only [hs, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring
  · intro A e
    by_contra! h
    have h₁ := (h _).trans ((congrArg A.d (h (X 1))).trans (A.d_d _))
    simpa [pderiv_X] using congrArg e.symm h₁

/-- For `A` concentrated in degree `0`, `H_*(A) ≅ A₀` as `R`-algebras. -/
theorem nonempty_homology_ofAlgebra (R : Type u) [CommRing R] (B : Type v) [Ring B]
    [Algebra R B] : Nonempty ((ofAlgebra R B).homology ≃ₐ[R] B) := by
  have hZ : ∀ x : B, x ∈ (ofAlgebra R B).cycles := fun x =>
    Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_inf.2 ⟨by simp [degZero], by simp⟩)
  have hB : (ofAlgebra R B).boundaries = ⊥ :=
    iSup_eq_bot.2 fun n => eq_bot_iff.2 fun y hy => by
      obtain ⟨z, -, rfl⟩ := hy
      simp
  let φ : B →ₐ[R] (ofAlgebra R B).homology :=
    (RingCon.mkₐ R (ofAlgebra R B).homologyIdeal.ringCon).comp
      ((AlgHom.id R B).codRestrict (ofAlgebra R B).cycles hZ)
  refine ⟨(AlgEquiv.ofBijective φ ⟨fun x y h => ?_, fun z => ?_⟩).symm⟩
  · have h' : Subtype.val (⟨x, hZ x⟩ - ⟨y, hZ y⟩ : (ofAlgebra R B).cycles) ∈
        (ofAlgebra R B).boundaries := (RingCon.eq _).1 h
    rw [hB, Submodule.mem_bot] at h'
    simpa [sub_eq_zero] using h'
  · obtain ⟨w, rfl⟩ := RingCon.mk'_surjective _ z
    exact ⟨w.1, rfl⟩

/-- The acyclic `ℚ[ε]`, `dε = 1`, has zero homology algebra (`1 = dε` is a boundary). -/
theorem subsingleton_homology_dual : Subsingleton dual.homology := by
  have hε : (ε : DualNumber ℚ) ∈ dual.deg 1 := eps_mem_dualDeg
  have h1 : (1 : dual.homology) = 0 := by
    have : dual.homologyIdeal.ringCon 1 0 := by
      show Subtype.val ((1 : dual.cycles) - 0) ∈ dual.boundaries
      rw [sub_zero, OneMemClass.coe_one]
      exact Submodule.mem_iSup_of_mem 1 ⟨ε, hε, by ext <;> simp [dualD]⟩
    exact (RingCon.eq _).2 this
  exact subsingleton_of_zero_eq_one h1.symm

/-- Test (graded): for `A` concentrated in degree `0`, all of `H_*(A)` lies in `H₀(A)`. -/
theorem homologyDeg_ofAlgebra_zero (R : Type u) [CommRing R] (B : Type v) [Ring B]
    [Algebra R B] : (ofAlgebra R B).homologyDeg 0 = ⊤ := by
  refine eq_top_iff.2 fun h _ => ?_
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective _ h
  exact ⟨z, by show (z : B) ∈ degZero R B 0; simp [degZero], rfl⟩

/-- Test (graded): for `A` concentrated in degree `0`, `Hₙ(A) = 0` for `n ≠ 0`. -/
theorem homologyDeg_ofAlgebra_of_ne_zero (R : Type u) [CommRing R] (B : Type v) [Ring B]
    [Algebra R B] {n : ℤ} (hn : n ≠ 0) : (ofAlgebra R B).homologyDeg n = ⊥ := by
  refine eq_bot_iff.2 fun h ⟨z, hz, e⟩ => ?_
  have hz' : (z : B) ∈ degZero R B n := hz
  simp only [degZero, hn, if_false, Submodule.mem_bot] at hz'
  rw [Submodule.mem_bot, ← e, show z = 0 from Subtype.ext hz', map_zero]

/-- Characterisation (grading): `1 ∈ H₀(A)`. -/
theorem one_mem_homologyDeg_zero {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) :
    (1 : A.homology) ∈ A.homologyDeg 0 :=
  ⟨1, show ((1 : A.cycles) : A.carrier) ∈ A.deg 0 from SetLike.GradedOne.one_mem,
    map_one (RingCon.mkₐ R A.homologyIdeal.ringCon)⟩

/-- Characterisation (grading): `Hₘ(A) · Hₙ(A) ⊆ H_{m+n}(A)`. -/
theorem mul_mem_homologyDeg {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) {m n : ℤ}
    {a b : A.homology} (ha : a ∈ A.homologyDeg m) (hb : b ∈ A.homologyDeg n) :
    a * b ∈ A.homologyDeg (m + n) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have hx' : (x : A.carrier) ∈ A.deg m := hx
  have hy' : (y : A.carrier) ∈ A.deg n := hy
  exact ⟨x * y, SetLike.GradedMul.mul_mem hx' hy', map_mul (RingCon.mkₐ R _) x y⟩

/-- A morphism of dg algebras carries cycles to cycles. -/
theorem toAlgHom_mem_cycles {R : Type u} [CommRing R] {A B : DGAlgCat.{v} R} (f : A ⟶ B)
    (z : A.cycles) : f.toAlgHom z ∈ B.cycles := by
  have hZ : (⨆ n, A.deg n ⊓ LinearMap.ker A.d) ≤
      (⨆ n, B.deg n ⊓ LinearMap.ker B.d).comap f.toAlgHom.toLinearMap :=
    iSup_le fun n y hy => Submodule.mem_iSup_of_mem n ⟨f.map_mem hy.1, by
      show B.d (f.toAlgHom y) = 0
      rw [← f.map_d, LinearMap.mem_ker.1 hy.2, map_zero]⟩
  exact hZ z.2

/-- Characterisation (functoriality): the identity of `A` induces the identity of `H_*(A)`. -/
theorem homologyMap_id {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) :
    homologyMap (𝟙 A) = AlgHom.id R A.homology := by
  refine AlgHom.ext fun h => ?_
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective _ h
  rfl

/-- Characterisation (functoriality is graded): `H_*(f)` maps `Hₙ(A)` into `Hₙ(B)`. -/
theorem homologyMap_mem_homologyDeg {R : Type u} [CommRing R] {A B : DGAlgCat.{v} R}
    (f : A ⟶ B) {n : ℤ} {h : A.homology} (hh : h ∈ A.homologyDeg n) :
    homologyMap f h ∈ B.homologyDeg n := by
  obtain ⟨z, hz, rfl⟩ := hh
  exact ⟨⟨f.toAlgHom z, toAlgHom_mem_cycles f z⟩, f.map_mem hz, rfl⟩

/-- The identity of a dg algebra is a quasi-isomorphism. -/
theorem isQuasiIso_id {R : Type u} [CommRing R] (A : DGAlgCat.{v} R) : IsQuasiIso (𝟙 A) := by
  have : Hom.toChainMap (𝟙 A) = 𝟙 A.toChainComplex := by ext n x; rfl
  unfold IsQuasiIso
  rw [this]
  infer_instance

/-- The augmentation `ℚ ⟶ 0` of dg algebras concentrated in degree `0`. -/
noncomputable def toZero : ofAlgebra ℚ ℚ ⟶ ofAlgebra ℚ PUnit.{1} :=
  Hom.mk (Algebra.ofId ℚ PUnit.{1}) (fun {n} {_} _ => by
    convert zero_mem ((ofAlgebra ℚ PUnit.{1}).deg n) using 1)
    (fun _ => Subsingleton.elim _ _)

/-- Non-instance: `ℚ ⟶ 0` is degreewise surjective but not a quasi-isomorphism
(`H₀ = ℚ ≠ 0`). -/
theorem not_isQuasiIso_toZero : ¬ IsQuasiIso toZero := by
  intro h
  have h' : QuasiIso (Hom.toChainMap toZero) := h
  have hK : ∀ i j, (ofAlgebra ℚ ℚ).toChainComplex.d i j = 0 := by
    intro i j
    by_cases hij : i = j + 1
    · subst hij
      ext x
      simp only [toChainComplex, ChainComplex.of_d]
      rfl
    · exact HomologicalComplex.shape _ _ _ (fun hr => hij hr.symm)
  have hL : (ofAlgebra ℚ PUnit.{1}).toChainComplex.ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff]
    have : Subsingleton ((ofAlgebra ℚ PUnit.{1}).toChainComplex.sc 0).X₂ :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton _)
  have h0 := (quasiIsoAt_iff_exactAt' (Hom.toChainMap toZero) 0 hL).1
    (h'.quasiIsoAt 0)
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff] at h0
  have hf : (HomologicalComplex.sc (ofAlgebra ℚ ℚ).toChainComplex 0).f = 0 := hK _ _
  have hg : (HomologicalComplex.sc (ofAlgebra ℚ ℚ).toChainComplex 0).g = 0 := hK _ _
  obtain ⟨x₁, hx⟩ := h0 ⟨1, by simp [degZero]⟩ (by rw [hg]; rfl)
  rw [hf] at hx
  exact one_ne_zero (congrArg Subtype.val hx).symm

/-- A dg algebra concentrated in degree `0` is commutative iff its degree-`0` ring is. -/
theorem isGradedCommutative_ofAlgebra_iff (R : Type u) [CommRing R] (B : Type v) [Ring B]
    [Algebra R B] : (ofAlgebra R B).IsGradedCommutative ↔ ∀ x y : B, x * y = y * x := by
  constructor
  · intro h x y
    unfold IsGradedCommutative at h
    simpa using h (m := 0) (n := 0) (x := x) (y := y) (by simp [ofAlgebra, degZero])
      (by simp [ofAlgebra, degZero])
  · intro h m n x y hx hy
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm hn
        simp [h x y]
      · simp only [ofAlgebra, degZero, hn, if_false, Submodule.mem_bot] at hy
        simp [hy]
    · simp only [ofAlgebra, degZero, hm, if_false, Submodule.mem_bot] at hx
      simp [hx]

/-- Characterisation (the Koszul sign): in a commutative dg algebra an odd element `x` has
`2 x² = 0`. -/
theorem two_nsmul_mul_self_eq_zero {R : Type u} [CommRing R] (A : DGAlgCat.{v} R)
    (hA : A.IsGradedCommutative) {m : ℤ} (hm : Odd m) {x : A.carrier} (hx : x ∈ A.deg m) :
    2 • (x * x) = 0 := by
  have h := hA hx hx
  rw [Int.negOnePow_mul_self, Int.negOnePow_odd m hm, Units.val_neg, Units.val_one, neg_smul,
    one_smul, eq_neg_iff_add_eq_zero] at h
  rwa [two_nsmul]

/-- A dg algebra concentrated in even degrees (`Aₙ = 0` for odd `n`) is commutative iff
it is commutative as an ungraded algebra. Products of homogeneous elements of different degrees
are compared, so requiring the sign rule only within one degree is not enough. -/
theorem isGradedCommutative_iff_of_odd_eq_bot {R : Type u} [CommRing R] (A : DGAlgCat.{v} R)
    (hA : ∀ n : ℤ, Odd n → A.deg n = ⊥) :
    A.IsGradedCommutative ↔ ∀ x y : A.carrier, x * y = y * x := by
  have sign : ∀ {m n : ℤ} {x y : A.carrier}, x ∈ A.deg m → y ∈ A.deg n →
      ((m * n).negOnePow : ℤ) • (y * x) = y * x := by
    intro m n x y hx hy
    rcases Int.even_or_odd (m * n) with h | h
    · rw [Int.negOnePow_even _ h, Units.val_one, one_smul]
    · have hx0 : x = 0 := by
        rw [hA m (Int.odd_mul.1 h).1] at hx
        exact (Submodule.mem_bot R).1 hx
      rw [hx0, mul_zero, smul_zero]
  refine ⟨fun h x y => ?_, fun h m n x y hx hy => (h x y).trans (sign hx hy).symm⟩
  induction x using DirectSum.Decomposition.inductionOn A.deg with
  | zero => rw [zero_mul, mul_zero]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | homogeneous a =>
    induction y using DirectSum.Decomposition.inductionOn A.deg with
    | zero => rw [zero_mul, mul_zero]
    | add c e hc he => rw [add_mul, mul_add, hc, he]
    | homogeneous c => exact (h a.2 c.2).trans (sign a.2 c.2)

/-- Over `ℚ`, a dg algebra whose multiplication is commutative without signs is graded commutative
exactly if every product of two elements of odd degrees is zero. -/
theorem isGradedCommutative_iff_of_mul_comm (A : DGAlgCat.{v} ℚ)
    (hA : ∀ x y : A.carrier, x * y = y * x) :
    A.IsGradedCommutative ↔
      ∀ m n : ℤ, Odd m → Odd n → ∀ x ∈ A.deg m, ∀ y ∈ A.deg n, x * y = 0 := by
  refine ⟨fun h m n hm hn x hx y hy => ?_, fun h m n x y hx hy => ?_⟩
  · have h₁ := h hx hy
    rw [Int.negOnePow_odd _ (hm.mul hn), Units.val_neg, Units.val_one, neg_smul, one_smul,
      ← hA x y, eq_neg_iff_add_eq_zero, ← two_smul ℚ] at h₁
    exact (smul_eq_zero.1 h₁).resolve_left two_ne_zero
  · rcases Int.even_or_odd (m * n) with e | e
    · rw [Int.negOnePow_even _ e, Units.val_one, one_smul, hA]
    · obtain ⟨hm, hn⟩ := Int.odd_mul.1 e
      rw [hA y x, h m n hm hn x hx y hy, smul_zero]

/-- In a commutative dg algebra over `ℚ` the elements of odd degree have square zero. So the
polynomials in a variable of odd degree are none, although their multiplication is commutative. -/
theorem commDGAlgCat_mul_self (A : CommDGAlgCat.{v} ℚ) {m : ℤ} (hm : Odd m) {x : A.obj.carrier}
    (hx : x ∈ A.obj.deg m) : x * x = 0 := by
  have h := two_nsmul_mul_self_eq_zero A.obj A.property hm hx
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.1 h).resolve_left (by norm_num)

/-- The acyclic dual numbers are graded commutative, with a nonzero odd element of square zero:
an object of the category of commutative dg algebras that is not concentrated in degree zero. -/
theorem exists_commDGAlgCat_odd :
    ∃ A : CommDGAlgCat.{0} ℚ, ∃ e ∈ A.obj.deg 1, e ≠ 0 ∧ e * e = 0 ∧ A.obj.d e = 1 := by
  refine ⟨⟨dual, ?_⟩, ε, eps_mem_dualDeg, ?_, DualNumber.eps_mul_eps,
    by ext <;> simp [dualD]⟩
  · intro m n x y hx hy
    rcases mem_dualDeg hx with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl
    · simp
    · rcases mem_dualDeg hy with ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩ | rfl
      · simp [smul_comm r s]
      · simp [DualNumber.eps_mul_eps]
      · simp
    · simp
  · intro h
    simpa using congrArg TrivSqZeroExt.snd h

/-- Maps of commutative dg algebras are all the maps of the underlying dg algebras. -/
theorem bijective_hom_commDGAlgCat {R : Type u} [CommRing R] (A B : CommDGAlgCat.{v} R) :
    Function.Bijective (fun f : A ⟶ B => f.hom) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- A noncommutative algebra in degree zero is no commutative dg algebra. -/
theorem not_commDGAlgCat_matrix (A : CommDGAlgCat.{0} ℚ) :
    A.obj ≠ ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have hA : A.obj.IsGradedCommutative := @A.property
  have hc : (ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsGradedCommutative := by
    rw [h] at hA
    exact hA
  have := congrFun (congrFun ((isGradedCommutative_ofAlgebra_iff ℚ _).1 hc
    (Matrix.single 0 1 (1 : ℚ)) (Matrix.single 1 0 (1 : ℚ))) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- A dg algebra need not be commutative: matrices in degree zero. -/
theorem exists_noncommutative : ∃ A : DGAlgCat.{0} ℚ, ∃ x y : A.carrier, x * y ≠ y * x := by
  refine ⟨ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ), Matrix.single 0 1 (1 : ℚ),
    Matrix.single 1 0 (1 : ℚ), fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The dual numbers `ℚ[ε]/ε²` with `|ε| = 1` and zero differential: the cohomology of a circle. -/
noncomputable abbrev dualZero : DGAlgCat.{0} ℚ where
  carrier := DualNumber ℚ
  deg := dualDeg
  gradedAlgebra := { (inferInstance : SetLike.GradedMonoid dualDeg) with
    toDecomposition := isInternal_dualDeg.chooseDecomposition }
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

/-- A morphism commutes with the differentials: from `ℚ[ε]` with `dε = 0` to the acyclic `ℚ[ε]`
with `dε = 1` each one kills `ε`, although the identity preserves products and degrees. -/
theorem toAlgHom_eps_of_dualZero_dual (f : dualZero ⟶ dual) :
    f.toAlgHom (ε : DualNumber ℚ) = 0 := by
  have hd : dualD (f.toAlgHom (ε : DualNumber ℚ)) = 0 := by
    have := f.map_d (ε : DualNumber ℚ)
    rwa [LinearMap.zero_apply, map_zero, eq_comm] at this
  rcases mem_dualDeg (f.map_mem eps_mem_dualDeg) with ⟨h, -⟩ | ⟨-, r, hr⟩ | h
  · exact absurd h one_ne_zero
  · rw [← hr] at hd ⊢
    have h0 : r = 0 := by simpa [dualD] using congrArg TrivSqZeroExt.fst hd
    rw [h0, zero_smul]
  · exact h

/-- A morphism preserves the degrees: from `ℚ[ε]` with `|ε| = 1` to the dual numbers in degree
zero, both with zero differential, each one kills `ε`. -/
theorem toAlgHom_eps_of_dualZero_ofAlgebra (f : dualZero ⟶ ofAlgebra ℚ (DualNumber ℚ)) :
    f.toAlgHom (ε : DualNumber ℚ) = 0 := by
  have h : f.toAlgHom (ε : DualNumber ℚ) ∈ degZero ℚ (DualNumber ℚ) 1 := f.map_mem eps_mem_dualDeg
  rwa [degZero, if_neg one_ne_zero, Submodule.mem_bot] at h

/-- An algebra map that preserves the degrees need not be a morphism of dg algebras: the identity
of `ℚ[ε]`, from the zero differential to `dε = 1`. -/
theorem exists_graded_algHom_not_hom : ∃ (A B : DGAlgCat.{0} ℚ) (φ : A.carrier →ₐ[ℚ] B.carrier),
    (∀ n, ∀ x ∈ A.deg n, φ x ∈ B.deg n) ∧ ¬ ∃ f : A ⟶ B, f.toAlgHom = φ := by
  refine ⟨dualZero, dual, AlgHom.id ℚ (DualNumber ℚ), fun _ _ hx => hx, fun ⟨f, hf⟩ => ?_⟩
  have h := toAlgHom_eps_of_dualZero_dual f
  rw [hf] at h
  simpa using congrArg TrivSqZeroExt.snd h

/-- An algebra map that commutes with the differentials need not be a morphism of dg algebras: the
identity of `ℚ[ε]`, from `|ε| = 1` to `|ε| = 0`. -/
theorem exists_differential_algHom_not_hom :
    ∃ (A B : DGAlgCat.{0} ℚ) (φ : A.carrier →ₐ[ℚ] B.carrier),
      (∀ x, φ (A.d x) = B.d (φ x)) ∧ ¬ ∃ f : A ⟶ B, f.toAlgHom = φ := by
  refine ⟨dualZero, ofAlgebra ℚ (DualNumber ℚ), AlgHom.id ℚ (DualNumber ℚ), fun _ => rfl,
    fun ⟨f, hf⟩ => ?_⟩
  have h := toAlgHom_eps_of_dualZero_ofAlgebra f
  rw [hf] at h
  simpa using congrArg TrivSqZeroExt.snd h

/-- A map of dg algebras need not be surjective: the unit `ℚ ⟶ ℚ[ε]`. -/
theorem exists_hom_not_surjective :
    ∃ (A B : DGAlgCat.{0} ℚ) (f : A ⟶ B), ¬ Function.Surjective f.toAlgHom := by
  refine ⟨_, _, unitDual, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (ε : DualNumber ℚ)
  have h : (algebraMap ℚ (DualNumber ℚ) x).snd = 1 := (congrArg TrivSqZeroExt.snd hx).trans rfl
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h

/-- A map of dg algebras need not be injective: `ℚ ⟶ 0`. -/
theorem exists_hom_not_injective :
    ∃ (A B : DGAlgCat.{0} ℚ) (f : A ⟶ B), ¬ Function.Injective f.toAlgHom :=
  ⟨_, _, toZero, fun h => one_ne_zero (h (Subsingleton.elim _ _) : (1 : ℚ) = 0)⟩

open AddMonoidAlgebra in
/-- Laurent polynomials in a variable of degree two are a commutative dg algebra with nonzero
elements of negative degree. -/
theorem exists_commDGAlgCat_deg_neg :
    ∃ A : CommDGAlgCat.{0} ℚ, ∃ x ∈ A.obj.deg (-2), x ≠ 0 := by
  refine ⟨⟨{ carrier := AddMonoidAlgebra ℚ ℤ
             deg := gradeBy ℚ (AddMonoidHom.mulLeft (2 : ℤ))
             d := 0
             d_mem := fun _ => zero_mem _
             d_d := fun _ => rfl
             d_mul := fun _ _ => by simp }, (isGradedCommutative_iff_of_odd_eq_bot _ ?_).2 ?_⟩,
    single (-1) 1, single_mem_gradeBy (AddMonoidHom.mulLeft (2 : ℤ)) (-1) 1,
    (single_ne_zero.2 one_ne_zero : (single (-1) 1 : AddMonoidAlgebra ℚ ℤ) ≠ 0)⟩
  · intro n hn
    refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot ℚ).2 ?_
    ext m
    by_contra h
    have hm : 2 * m = n := (mem_gradeBy_iff ℚ _ _ _).1 ha (Finsupp.mem_support_iff.2 h)
    exact Int.not_even_iff_odd.2 hn ⟨m, by omega⟩
  · exact fun x y => mul_comm x y

open AddMonoidAlgebra in
/-- Elements of odd degree need not square to zero: over a field of two elements, the polynomial
ring in a variable of degree one is a commutative dg algebra. -/
theorem exists_commDGAlgCat_mul_self_ne_zero :
    ∃ A : CommDGAlgCat.{0} (ZMod 2), ∃ x ∈ A.obj.deg 1, x * x ≠ 0 := by
  have h (z : AddMonoidAlgebra (ZMod 2) ℕ) : -z = z := neg_eq_of_add_eq_zero_left
    ((two_smul (ZMod 2) z).symm.trans (zero_smul (ZMod 2) z))
  refine ⟨⟨{ carrier := AddMonoidAlgebra (ZMod 2) ℕ
             deg := gradeBy (ZMod 2) (Nat.castAddMonoidHom ℤ)
             d := 0
             d_mem := fun _ => zero_mem _
             d_d := fun _ => rfl
             d_mul := fun _ _ => by simp }, fun {m n x y} _ _ => ?_⟩,
    single 1 1, single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 1, ?_⟩
  · rcases Int.even_or_odd (m * n) with e | e
    · rw [Int.negOnePow_even _ e, Units.val_one, one_smul]
      exact mul_comm (G := AddMonoidAlgebra (ZMod 2) ℕ) x y
    · rw [Int.negOnePow_odd _ e, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact (mul_comm (G := AddMonoidAlgebra (ZMod 2) ℕ) x y).trans (h _).symm
  · show (single 1 1 * single 1 1 : AddMonoidAlgebra (ZMod 2) ℕ) ≠ 0
    rw [single_mul_single]
    exact single_ne_zero.2 (by decide)

/-- The zero algebra is a commutative dg algebra; over the zero ring it is the only kind. -/
theorem nonempty_commDGAlgCat_zero_ring : Nonempty (CommDGAlgCat.{0} (ZMod 1)) :=
  ⟨⟨ofAlgebra (ZMod 1) PUnit.{1},
    (isGradedCommutative_ofAlgebra_iff (ZMod 1) PUnit.{1}).2 fun _ _ => Subsingleton.elim _ _⟩⟩

end DGAlgCat.Sanity

namespace SSet.DGAlgebraSanity

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) := ⟨fun x => by simpa using x.2⟩

/-- The vertex `i` of `Δ[1]`. -/
abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- `Δ[0]` has one simplex in each degree. -/
instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
  ⟨fun _ _ => stdSimplex.objEquiv.injective (by ext : 3; exact Subsingleton.elim (α := Fin 1) _ _)⟩

/-- `Δ[0]` is a quasi-category. -/
instance : (Δ[0] : SSet.{u}).Quasicategory where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsTerminal X) (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T => pullback.lift (hX.from T) (hY.from T) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
noncomputable def isTerminalIhom (A : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

/-- The terminal object `Δ[0]^A`. -/
noncomputable def isTerminalIhomZero (A : SSet.{u}) : IsTerminal ((ihom A).obj Δ[0]) :=
  isTerminalIhom A stdSimplex.isTerminalObj₀

/-- A map between terminal simplicial sets is an isomorphism. -/
theorem isIso_of_isTerminal {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : IsIso f :=
  ⟨⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

/-- The homotopy between equal maps. -/
noncomputable def homotopyOfEq {X Y : SSet.{u}} {a b : X ⟶ Y} (e : a = b) : Homotopy a b :=
  RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm e)

/-- Precomposing a homotopy with a map. -/
noncomputable def homotopyPrecomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (H : Homotopy a b) : Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Postcomposing a homotopy with a map. -/
noncomputable def homotopyPostcomp {X Y K : SSet.{u}} {a b : X ⟶ Y} (H : Homotopy a b)
    (g : Y ⟶ K) : Homotopy (a ≫ g) (b ≫ g) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm g)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Transport of a homotopy along equalities of its ends. -/
def homotopyCongr {X Y : SSet.{u}} {a a' b b' : X ⟶ Y} (ha : a = a') (hb : b = b')
    (H : Homotopy a b) : Homotopy a' b' :=
  ha ▸ hb ▸ H

/-- Precomposition preserves the equivalence relation generated by homotopy. -/
theorem eqvGen_precomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : W ⟶ K ↦ Nonempty (Homotopy a b)) (s ≫ a) (s ≫ b) := by
  induction h with
  | rel a b hab => exact .rel _ _ (hab.map (homotopyPrecomp s))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A map with a retraction `r` and a homotopy `r ≫ f ≃ 𝟙` is a weak equivalence. -/
theorem isWeakEquivalence_of_retraction {P C : SSet.{u}} (f : P ⟶ C) (r : C ⟶ P)
    (hr : f ≫ r = 𝟙 P) (H : Homotopy (r ≫ f) (𝟙 C)) : IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨r ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [← Category.assoc, hr, Category.id_comp]
    exact .refl _
  · have e : ∀ k : C ⟶ K, Relation.EqvGen (fun a b : C ⟶ K ↦ Nonempty (Homotopy a b))
        (r ≫ f ≫ k) k := fun k => .rel _ _ ⟨homotopyCongr (Category.assoc _ _ _)
          (Category.id_comp _) (homotopyPostcomp H k)⟩
    exact .trans _ _ _ (.symm _ _ (e h)) (.trans _ _ _ (eqvGen_precomp r hh) (e h'))

/-- `min : Δ¹ × Δ¹ ⟶ Δ¹`. -/
noncomputable def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z => stdSimplex.objMk
    ((stdSimplex.objEquiv z.1).toOrderHom ⊓ (stdSimplex.objEquiv z.2).toOrderHom)

theorem ι₀_minMap : ι₀ ≫ minMap.{u} = const (v 0) := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_right (Fin.zero_le _)

theorem ι₁_minMap : ι₁ ≫ minMap.{u} = 𝟙 _ := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_left (Fin.le_last _)

/-- The deformation `(a, (s, k), t) ↦ (a, (min(s, t), k))` of `Δ⁰ × (Δ¹ × K)`. -/
noncomputable def fibreDeformationMap (K : SSet.{u}) :
    ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
  lift (fst _ Δ[1] ≫ fst Δ[0] (Δ[1] ⊗ K))
    (lift (lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) ≫ minMap)
      (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ snd Δ[1] K))

theorem ι₀_fibreDeformationMap (K : SSet.{u}) :
    ι₀ ≫ fibreDeformationMap K =
      (Δ[0] ◁ snd Δ[1] K) ≫ (Δ[0] ◁ lift (const (v 0)) (𝟙 K)) := by
  have e : ι₀ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
  simp only [fibreDeformationMap, Category.assoc, lift_snd, lift_fst, reassoc_of% e, ι₀_minMap,
    comp_const]
  rfl

theorem ι₁_fibreDeformationMap (K : SSet.{u}) :
    ι₁ ≫ fibreDeformationMap K = 𝟙 _ := by
  have e : ι₁ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
  simp only [fibreDeformationMap, Category.assoc, lift_snd, lift_fst, reassoc_of% e, ι₁_minMap,
    Category.comp_id]
  rfl

/-- The deformation as a homotopy from the retraction onto `Δ⁰ × ({0} × K)` to the identity. -/
noncomputable def fibreDeformation (K : SSet.{u}) :
    Homotopy ((Δ[0] ◁ snd Δ[1] K) ≫ (Δ[0] ◁ lift (const (v 0)) (𝟙 K)))
      (𝟙 ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K))) :=
  RelativeMorphism.Homotopy.mk (fibreDeformationMap K) (ι₀_fibreDeformationMap K)
    (ι₁_fibreDeformationMap K) (by
      ext k ⟨⟨x, hx⟩, _⟩ <;> exact False.elim hx)

/-- Over `Δ[0]`, the fibre inclusion over `{0} × K` into `x ↓ q` is a weak equivalence. -/
theorem isWeakEquivalence_fibre_stdSimplex_zero {K : SSet.{u}} (x : (Δ[0] : SSet.{u}) _⦋0⦌)
    (q : Δ[1] ⊗ K ⟶ Δ[0]) :
    IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x) q)
      (Δ[0] ◁ lift (const (v 0)) (𝟙 K))) := by
  set T := comma.toProd (const (X := Δ[0]) x) q
  set j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) := Δ[0] ◁ lift (const (v 0)) (𝟙 K)
  have : IsIso (lift ((Δ[0] : SSet.{u}).evVertex 0) ((Δ[0] : SSet.{u}).evVertex 1)) :=
    isIso_of_isTerminal (isTerminalIhomZero Δ[1])
      (isTerminalTensor (isTerminalIhomZero Δ[0]) (isTerminalIhomZero Δ[0])) _
  have : IsIso T := by dsimp only [T, comma.toProd, comma]; infer_instance
  have hc : inv (pullback.snd T j) ≫ pullback.fst T j = j ≫ inv T := by
    rw [IsIso.eq_comp_inv, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine isWeakEquivalence_of_retraction _ (T ≫ (Δ[0] ◁ snd Δ[1] K) ≫ inv (pullback.snd T j))
    ?_ (homotopyCongr ?_ ?_ (homotopyPostcomp (homotopyPrecomp T (fibreDeformation K)) (inv T)))
  · rw [reassoc_of% pullback.condition]
    dsimp only [j]
    rw [← whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      IsIso.hom_inv_id]
  · simp only [Category.assoc, hc]
    rfl
  · simp only [Category.comp_id, IsIso.hom_inv_id]

/-- Every cocone quasi-category under a diagram in `Δ[0]` is terminal. -/
noncomputable def isTerminalCoconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhomZero Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminalTensor (isTerminalIhom K (isTerminalIhomZero Δ[0]))
      (isTerminalIhom K (isTerminalIhomZero Δ[0])))

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (a b : Q _⦋0⦌) :
    IsTerminal (homSpace Q a b) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) stdSimplex.isTerminalObj₀
    (isTerminalTensor hQ hQ)

/-- Every cocone under a diagram in `Δ[0]` is a colimit cocone. -/
theorem isColimitCocone_stdSimplex_zero {K : SSet.{u}} {p : K ⟶ Δ[0]}
    (c : (coconeSpace p) _⦋0⦌) : IsColimitCocone c := fun w => by
  have := isIso_of_isTerminal (isTerminalHomSpace (isTerminalCoconeSpace p) c w)
    CartesianMonoidalCategory.isTerminalTensorUnit (toUnit _)
  exact MorphismProperty.rlp_of_isIso _ _

/-- The cocone under a diagram in `Δ[0]`. -/
noncomputable def coconeStdSimplexZero {K : SSet.{u}} (p : K ⟶ Δ[0]) : (coconeSpace p) _⦋0⦌ :=
  yonedaEquiv ((isTerminalCoconeSpace p).from Δ[0])

/-- The point is presentable. -/
theorem isPresentable_stdSimplex_zero : IsPresentable.{w} (Δ[0] : SSet.{u}) := by
  refine ⟨inferInstance, fun _ _ p => ⟨coconeStdSimplexZero p, isColimitCocone_stdSimplex_zero _⟩,
    fun a b => ?_, Cardinal.aleph0, Set.univ, Cardinal.isRegular_aleph0, Countable.toSmall _,
    fun s _ _ _ _ c _ _ => isWeakEquivalence_fibre_stdSimplex_zero s (coconeHomotopy c),
    fun x => ?_⟩
  · let f := (isTerminalHomSpace stdSimplex.isTerminalObj₀ a b).from Δ[0]
    have := isIso_of_isTerminal stdSimplex.isTerminalObj₀
      (isTerminalHomSpace stdSimplex.isTerminalObj₀ a b) f
    exact ⟨Δ[0], fun _ => Countable.toSmall _, f, isWeakEquivalence_of_retraction f (inv f)
      (IsIso.hom_inv_id f) (homotopyOfEq (IsIso.inv_hom_id f))⟩
  · exact ⟨Δ[0], fun _ => Countable.toSmall _, 𝟙 _, coconeStdSimplexZero _, fun _ => trivial,
      isColimitCocone_stdSimplex_zero _, Subsingleton.elim _ _⟩

/-- A terminal simplicial set is contractible. -/
theorem isContractible_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : IsContractible X :=
  isWeakEquivalence_of_retraction _ (hX.from _) (hX.hom_ext _ _)
    (homotopyOfEq (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The point is sifted: the diagonal `Δ[0] ⟶ Δ[0] × Δ[0]` is final. -/
theorem isFinal_diag_stdSimplex_zero : IsFinal (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])) :=
  fun _ => isContractible_of_isTerminal (isTerminalPullback _ _
    (isTerminalIhom Δ[1] (isTerminalTensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀))
    stdSimplex.isTerminalObj₀
    (isTerminalTensor (isTerminalTensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀)
      (isTerminalTensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀)))

/-- Characterisation (the point is a sifted test diagram): for a compact projective vertex `x`
and every colimit cocone `c` of a one-vertex diagram `p : Δ[0] ⟶ X`, `Map(x, p) → Map(x, colim)`
is a weak equivalence, in the fibre form of the definition. -/
theorem IsCompactProjective.isWeakEquivalence_stdSimplex_zero {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : IsCompactProjective.{w} x) (p : Δ[0] ⟶ X) (c : (coconeSpace p) _⦋0⦌)
    (hc : IsColimitCocone c) :
    IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c))
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[0]))) :=
  hx Δ[0] (fun _ => Countable.toSmall _) p c
    ⟨inferInstance, ⟨stdSimplex.obj₀Equiv.symm 0⟩, isFinal_diag_stdSimplex_zero⟩ hc

/-- Characterisation (generation under small colimits): in a projectively generated `X`, a class
of vertices that contains every compact projective vertex and is closed under colimits of small
diagrams contains every vertex. -/
theorem IsProjectivelyGenerated.induction {X : SSet.{u}} (h : IsProjectivelyGenerated.{w} X)
    (P : X _⦋0⦌ → Prop) (hS : ∀ s, IsCompactProjective.{w} s → P s)
    (hc : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
      (c : (coconeSpace p) _⦋0⦌), (∀ k : K _⦋0⦌, P (p.app _ k)) → IsColimitCocone c →
        P (coconeApex c)) (x : X _⦋0⦌) : P x := by
  obtain ⟨-, S, -, hSc, hgen⟩ := h
  exact hgen P (fun s hs => hS s (hSc s hs)) hc x

/-- Instance: the vertex of `Δ[0]` is compact projective (the fibre inclusion is a deformation
retract, a weak equivalence but not an isomorphism). -/
theorem isCompactProjective_stdSimplex_zero (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsCompactProjective.{w} x :=
  fun _ _ _ c _ _ => isWeakEquivalence_fibre_stdSimplex_zero x (coconeHomotopy c)

/-- Instance (degenerate case): the point `Δ[0]` is projectively generated, by its vertex. -/
theorem isProjectivelyGenerated_stdSimplex_zero :
    IsProjectivelyGenerated.{w} (Δ[0] : SSet.{u}) :=
  ⟨isPresentable_stdSimplex_zero, Set.univ, Countable.toSmall _,
    fun s _ => isCompactProjective_stdSimplex_zero s, fun _ hP _ x => hP x trivial⟩

/-- Non-instance (degenerate case): the empty ∞-category is not projectively generated (it is
not presentable: the empty diagram has no colimit cocone, a cocone having an apex). -/
theorem not_isProjectivelyGenerated_empty : ¬ IsProjectivelyGenerated.{w} emptySSet.{u} :=
  fun h => by
    obtain ⟨c, -⟩ := h.1.2.1 emptySSet (fun _ => inferInstance) (𝟙 _)
    exact isEmptyElim (coconeApex c)

end SSet.DGAlgebraSanity
