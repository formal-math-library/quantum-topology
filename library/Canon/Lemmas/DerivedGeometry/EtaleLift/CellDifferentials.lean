import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearTarget
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Operations

/-!
# The relative linear complex of a cell extension, and local-to-global for tests

For an augmentation `ε : B → T` of a cell extension `B` of `R` there is a universal derivation
`δ : B → (cells →₀ T)` that vanishes on `R`, and the differential induces `d` on the free module.
A test is a functional killing the image of `d`; it is null when it factors through `d`.  So if
the tests into modules on which members of a family generating the unit ideal are invertible are
null, the complex is exact in positive degrees; if its cokernel in degree zero is projective as
well, it splits and all tests of positive degree are null.

## Main definitions

* `DerivedGeometry.CellExtension.differential ε`: the universal derivation.
* `DerivedGeometry.CellExtension.differentialD ε`: the differential of the free module.
* `DerivedGeometry.CellExtension.degreeProj T m`: the projection to the cells of degree `m`.

## Main results

* `DerivedGeometry.CellExtension.mem_range_differentialD`: exactness from local nullity.
* `DerivedGeometry.CellExtension.nullTests_of_local`: local to global.
-/

universe u

open CategoryTheory TrivSqZeroExt CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (E : CellExtension R)

/-- Induction on the elements of an extension over the generators. -/
theorem induction_generators {C : E.total.obj.carrier → Prop} (one : C 1)
    (add : ∀ p q, C p → C q → C (p + q))
    (incl_mul : ∀ a p, C p → C (E.incl.hom.toAlgHom a * p))
    (gen_mul : ∀ i p, C p → C (E.gen i * p)) (p : E.total.obj.carrier) : C p :=
  FreeExtension.induction_on (B := R) (n := E.degree) (C := C) one add incl_mul gen_mul p

/-- The projection to the cells of degree `m`. -/
noncomputable def degreeProj (T : Type u) [CommRing T] (m : ℤ) :
    (E.Index →₀ T) →ₗ[T] (E.Index →₀ T) :=
  Finsupp.linearCombination T fun i => if (E.degree i : ℤ) = m then Finsupp.single i 1 else 0

variable {T : Type u} [CommRing T]

theorem degreeProj_single (m : ℤ) (i : E.Index) (a : T) :
    E.degreeProj T m (Finsupp.single i a) =
      if (E.degree i : ℤ) = m then Finsupp.single i a else 0 := by
  rw [degreeProj, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem degreeProj_eq_self {m : ℤ} {x : E.Index →₀ T}
    (hx : ∀ i, (E.degree i : ℤ) ≠ m → x i = 0) : E.degreeProj T m x = x := by
  conv_rhs => rw [← x.sum_single]
  rw [degreeProj, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [if_pos (by_contra fun h => Finsupp.mem_support_iff.1 hi (hx i h))]
  simp

variable [Algebra k T] (ε : E.total.obj.carrier →ₐ[k] T)
  (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E.total.obj.deg n, ε x = 0)

include hε₀ in
theorem inl_comp_incl_mem {n : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg n) :
    ((inlAlgHom k T (E.Index →₀ T)).comp (ε.comp E.incl.hom.toAlgHom)) a ∈
      (linearTarget k T E.degree).obj.deg n :=
  ⟨fun hn => hε₀ n hn _ (E.incl.hom.map_mem ha), fun _ _ => rfl⟩

include hε₀ in
theorem inl_add_inr_single_mem (i : E.Index) :
    (inl (ε (E.gen i)) + inr (Finsupp.single i 1) : LinearCarrier T E.Index) ∈
      (linearTarget k T E.degree).obj.deg (E.degree i) :=
  ⟨fun hn => by simp [hε₀ _ hn _ (E.gen_mem i)], fun l hl => by
    classical
    have : l ≠ i := fun h => hl (h ▸ rfl)
    simp [this]⟩

/-- The augmentation and the universal derivation, as a map of algebras. -/
noncomputable def differentialPair : E.total.obj.carrier →ₐ[k] LinearCarrier T E.Index :=
  algLift (A := linearTarget k T E.degree)
    ((inlAlgHom k T (E.Index →₀ T)).comp (ε.comp E.incl.hom.toAlgHom))
    (E.inl_comp_incl_mem ε hε₀) (E.inl_add_inr_single_mem ε hε₀)

theorem differentialPair_incl (a : R.obj.carrier) :
    E.differentialPair ε hε₀ (E.incl.hom.toAlgHom a) = inl (ε (E.incl.hom.toAlgHom a)) :=
  algLift_incl (A := linearTarget k T E.degree) _ (E.inl_comp_incl_mem ε hε₀)
    (E.inl_add_inr_single_mem ε hε₀) a

theorem differentialPair_gen (i : E.Index) :
    E.differentialPair ε hε₀ (E.gen i) = inl (ε (E.gen i)) + inr (Finsupp.single i 1) :=
  algLift_gen (A := linearTarget k T E.degree) _ (E.inl_comp_incl_mem ε hε₀)
    (E.inl_add_inr_single_mem ε hε₀) i

theorem fst_differentialPair (x : E.total.obj.carrier) :
    (E.differentialPair ε hε₀ x).fst = ε x :=
  AlgHom.congr_fun (algHom_ext
    (φ := (fstHom k T (E.Index →₀ T)).comp (E.differentialPair ε hε₀))
    (fun a => by
      show (E.differentialPair ε hε₀ (E.incl.hom.toAlgHom a)).fst = _
      rw [differentialPair_incl, fst_inl])
    fun i => by
      show (E.differentialPair ε hε₀ (E.gen i)).fst = _
      rw [differentialPair_gen, fst_add, fst_inl, fst_inr, add_zero]) x

/-- The universal derivation vanishing on the base. -/
noncomputable def differential : E.total.obj.carrier →ₗ[k] E.Index →₀ T :=
  (sndHom T (E.Index →₀ T)).restrictScalars k ∘ₗ (E.differentialPair ε hε₀).toLinearMap

theorem differential_apply (x : E.total.obj.carrier) :
    E.differential ε hε₀ x = (E.differentialPair ε hε₀ x).snd :=
  rfl

theorem differential_gen (i : E.Index) :
    E.differential ε hε₀ (E.gen i) = Finsupp.single i 1 := by
  rw [differential_apply, differentialPair_gen, snd_add, snd_inl, snd_inr, zero_add]

theorem differential_incl (a : R.obj.carrier) :
    E.differential ε hε₀ (E.incl.hom.toAlgHom a) = 0 := by
  rw [differential_apply, differentialPair_incl, snd_inl]

theorem differential_mul (a b : E.total.obj.carrier) :
    E.differential ε hε₀ (a * b) =
      ε a • E.differential ε hε₀ b + ε b • E.differential ε hε₀ a := by
  simp only [differential_apply, map_mul, snd_mul, op_smul_eq_smul, fst_differentialPair]

theorem differential_apply_of_mem {m : ℤ} {x : E.total.obj.carrier} (hx : x ∈ E.total.obj.deg m)
    {i : E.Index} (hi : (E.degree i : ℤ) ≠ m) : E.differential ε hε₀ x i = 0 :=
  (algLift_mem (A := linearTarget k T E.degree) _ (E.inl_comp_incl_mem ε hε₀)
    (E.inl_add_inr_single_mem ε hε₀) hx).2 i hi

/-- A derivation vanishing on the base is linear in the universal one. -/
theorem eq_linearCombination_differential {N : Type u} [AddCommGroup N] [Module k N] [Module T N]
    {h : E.total.obj.carrier →ₗ[k] N} (hR : ∀ a, h (E.incl.hom.toAlgHom a) = 0)
    (hmul : ∀ a b, h (a * b) = ε a • h b + ε b • h a) (x : E.total.obj.carrier) :
    h x = Finsupp.linearCombination T (fun i => h (E.gen i)) (E.differential ε hε₀ x) := by
  induction x using E.induction_generators with
  | one =>
    rw [← map_one E.incl.hom.toAlgHom, hR, differential_incl, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | incl_mul a p hp =>
    rw [hmul, differential_mul, map_add, map_smul, map_smul, hR, differential_incl, hp]
    simp
  | gen_mul i p hp =>
    rw [hmul, differential_mul, map_add, map_smul, map_smul, differential_gen,
      Finsupp.linearCombination_single, one_smul, hp]

/-- The differential of the free module on the cells. -/
noncomputable def differentialD : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T) :=
  Finsupp.linearCombination T fun i => E.differential ε hε₀ (E.total.obj.d (E.gen i))

theorem differentialD_single (i : E.Index) :
    E.differentialD ε hε₀ (Finsupp.single i 1) =
      E.differential ε hε₀ (E.total.obj.d (E.gen i)) := by
  rw [differentialD, Finsupp.linearCombination_single, one_smul]

theorem degreeProj_differentialD (m : ℤ) (x : E.Index →₀ T) :
    E.degreeProj T m (E.differentialD ε hε₀ x) =
      E.differentialD ε hε₀ (E.degreeProj T (m + 1) x) := by
  suffices h : E.degreeProj T m ∘ₗ E.differentialD ε hε₀ =
      E.differentialD ε hε₀ ∘ₗ E.degreeProj T (m + 1) from LinearMap.congr_fun h x
  ext1 i
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, differentialD_single, degreeProj_single]
  have hdeg := E.total.obj.d_mem (E.gen_mem i)
  by_cases h : (E.degree i : ℤ) = m + 1
  · rw [if_pos h, differentialD_single]
    exact E.degreeProj_eq_self fun l hl =>
      E.differential_apply_of_mem ε hε₀ hdeg (by omega)
  · rw [if_neg h, map_zero, degreeProj, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    dsimp only
    by_cases hl : (E.degree l : ℤ) = m
    · rw [E.differential_apply_of_mem ε hε₀ hdeg (by omega), zero_smul]
    · rw [if_neg hl, smul_zero]

variable (hεd : ∀ x, ε (E.total.obj.d x) = 0)
include hεd

/-- The universal derivation commutes with the differentials. -/
theorem differential_d (x : E.total.obj.carrier) :
    E.differential ε hε₀ (E.total.obj.d x) = E.differentialD ε hε₀ (E.differential ε hε₀ x) := by
  refine E.eq_linearCombination_differential ε hε₀
    (h := E.differential ε hε₀ ∘ₗ E.total.obj.d) (fun a => ?_) (fun a b => ?_) x
  · show E.differential ε hε₀ (E.total.obj.d (E.incl.hom.toAlgHom a)) = 0
    rw [← E.incl.hom.map_d, differential_incl]
  · show E.differential ε hε₀ (E.total.obj.d (a * b)) = ε a • E.differential ε hε₀
      (E.total.obj.d b) + ε b • E.differential ε hε₀ (E.total.obj.d a)
    induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
    | zero => simp
    | add a a' ha ha' =>
      rw [add_mul, map_add, map_add, ha, ha', map_add, map_add, map_add, add_smul, smul_add]
      abel
    | @homogeneous m a =>
      rw [E.total.obj.d_mul b a.2, map_add, map_zsmul, differential_mul, differential_mul, hεd,
        hεd, zero_smul, zero_smul, zero_add, add_zero]
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Int.negOnePow_zero, Units.val_one, one_smul]
        abel
      · rw [hε₀ m hm _ a.2, zero_smul, zero_add, smul_zero, add_zero]

theorem differentialD_differentialD (x : E.Index →₀ T) :
    E.differentialD ε hε₀ (E.differentialD ε hε₀ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single i a =>
    rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul,
      map_smul, differentialD_single, ← E.differential_d ε hε₀ hεd, E.total.obj.d_d, map_zero,
      smul_zero]

variable {N : Type u} [AddCommGroup N] [Module k N] [Module T N] [IsScalarTower k T N]

omit hεd in
/-- A functional on the cells of degree `m` is a derivation of degree `m`. -/
theorem isDerivationInto_comp_differential {m : ℤ} {L : (E.Index →₀ T) →ₗ[T] N}
    (hL : ∀ x, L (E.degreeProj T m x) = L x) :
    IsDerivationInto E.incl ε (L.restrictScalars k ∘ₗ E.differential ε hε₀) m := by
  refine ⟨fun n hn x hx => ?_, fun r => ?_, fun a b => ?_⟩
  · show L (E.differential ε hε₀ x) = 0
    rw [← hL, degreeProj, Finsupp.linearCombination_apply]
    rw [show (Finsupp.sum (E.differential ε hε₀ x) fun i a =>
      a • if (E.degree i : ℤ) = m then Finsupp.single i (1 : T) else 0) = 0 from
      Finset.sum_eq_zero fun i _ => by
        dsimp only
        by_cases hi : (E.degree i : ℤ) = m
        · rw [E.differential_apply_of_mem ε hε₀ hx (by omega), zero_smul]
        · rw [if_neg hi, smul_zero], map_zero]
  · show L (E.differential ε hε₀ _) = 0
    rw [differential_incl, map_zero]
  · show L (E.differential ε hε₀ (a * b)) = _
    rw [differential_mul, map_add, map_smul, map_smul]
    rfl

/-- **Exactness from local nullity.** -/
theorem mem_range_differentialD {j : ℤ} (s : Set T) (hs : Ideal.span s = ⊤)
    (hloc : ∀ g ∈ s, ∀ (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
      [IsScalarTower k T N], IsUnit (algebraMap T (Module.End T N) g) →
      ∀ D : E.total.obj.carrier →ₗ[k] N, IsDerivationInto E.incl ε D j →
        (∀ x, D (E.total.obj.d x) = 0) →
        ∃ h : E.total.obj.carrier →ₗ[k] N, IsDerivationInto E.incl ε h (j - 1) ∧
          ∀ x, D x = h (E.total.obj.d x))
    {x : E.Index →₀ T} (hx : E.degreeProj T j x = x) (hdx : E.differentialD ε hε₀ x = 0) :
    x ∈ LinearMap.range (E.differentialD ε hε₀) := by
  set I := LinearMap.range (E.differentialD ε hε₀)
  suffices h : (I.colon {x} : Ideal T) = ⊤ by
    have h₁ : (1 : T) ∈ (I.colon {x} : Ideal T) := h ▸ Submodule.mem_top
    simpa using Submodule.mem_colon.1 h₁ x (Set.mem_singleton x)
  refine Ideal.radical_eq_top.1 (eq_top_iff.2 (hs.ge.trans (Ideal.span_le.2 fun g hg => ?_)))
  let M := LocalizedModule (Submonoid.powers g) ((E.Index →₀ T) ⧸ I)
  let ι : ((E.Index →₀ T) ⧸ I) →ₗ[T] M := LocalizedModule.mkLinearMap _ _
  let L : (E.Index →₀ T) →ₗ[T] M := ι ∘ₗ I.mkQ ∘ₗ E.degreeProj T j
  have hL : ∀ y, L (E.degreeProj T j y) = L y := fun y => by
    refine congrArg (fun z => ι (I.mkQ z)) ?_
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i a =>
      rw [degreeProj_single]
      split_ifs with h
      · rw [degreeProj_single, if_pos h]
      · rw [map_zero]
  have hLd : ∀ y, L (E.differentialD ε hε₀ y) = 0 := fun y => by
    show ι (I.mkQ (E.degreeProj T j _)) = 0
    rw [degreeProj_differentialD, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero I).2 ⟨_, rfl⟩, map_zero]
  have hunit : IsUnit (algebraMap T (Module.End T M) g) :=
    IsLocalizedModule.map_units (S := Submonoid.powers g) ι ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨h, hh, hDh⟩ := hloc g hg M hunit _ (E.isDerivationInto_comp_differential ε hε₀ hL)
    fun y => by
      show L (E.differential ε hε₀ (E.total.obj.d y)) = 0
      rw [E.differential_d ε hε₀ hεd, hLd]
  let L' : (E.Index →₀ T) →ₗ[T] M := Finsupp.linearCombination T fun i => h (E.gen i)
  have hL' : L = L' ∘ₗ E.differentialD ε hε₀ := by
    ext1 i
    refine LinearMap.ext_ring ?_
    show L (Finsupp.single i 1) = L' (E.differentialD ε hε₀ (Finsupp.single i 1))
    rw [differentialD_single]
    show L _ = Finsupp.linearCombination T (fun i => h (E.gen i)) _
    rw [← E.eq_linearCombination_differential ε hε₀ hh.map_image hh.leibniz, ← hDh]
    exact (congrArg L (E.differential_gen ε hε₀ i)).symm
  have h0 : ι (I.mkQ x) = 0 := by
    have h₁ : L x = L' (E.differentialD ε hε₀ x) := LinearMap.congr_fun hL' x
    rw [hdx, map_zero] at h₁
    rw [← hx]
    exact h₁
  obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) ι).1 h0
  refine Ideal.mem_radical_iff.2 ⟨n, Submodule.mem_colon.2 ?_⟩
  rintro _ rfl
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact hc

/-- **Local to global.** -/
theorem nullTests_of_local (s : Set T) (hs : Ideal.span s = ⊤)
    (hproj : Module.Projective T ((E.Index →₀ T) ⧸
      (LinearMap.range (E.differentialD ε hε₀) ⊔ LinearMap.ker (E.degreeProj T 0))))
    (hloc : ∀ g ∈ s, ∀ j : ℕ, 1 ≤ j → ∀ (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
      [IsScalarTower k T N], IsUnit (algebraMap T (Module.End T N) g) →
      ∀ D : E.total.obj.carrier →ₗ[k] N, IsDerivationInto E.incl ε D j →
        (∀ x, D (E.total.obj.d x) = 0) →
        ∃ h : E.total.obj.carrier →ₗ[k] N, IsDerivationInto E.incl ε h ((j : ℤ) - 1) ∧
          ∀ x, D x = h (E.total.obj.d x))
    {j : ℕ} (hj : 1 ≤ j) : NullTests E.incl ε j := by
  set d := E.differentialD ε hε₀ with hd
  set P := E.degreeProj T with hP
  have hPP : ∀ (m : ℤ) (x : E.Index →₀ T), P m (P m x) = P m x := fun m x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i a =>
      rw [hP, degreeProj_single]
      split_ifs with h
      · rw [degreeProj_single, if_pos h]
      · rw [map_zero]
  have hex : ∀ m : ℕ, ∀ x, d (P ((m : ℤ) + 1) x) = 0 →
      P ((m : ℤ) + 1) x ∈ LinearMap.range d := fun m x h =>
    E.mem_range_differentialD ε hε₀ hεd s hs
      (fun g hg N _ _ _ _ hN D hD hDd => hloc g hg (m + 1) (Nat.le_add_left 1 m) N hN D
        (by rw [Nat.cast_succ]; exact hD) hDd |>.imp fun h hh =>
          ⟨by have := hh.1; rwa [Nat.cast_succ] at this, hh.2⟩) (hPP _ x) h
  -- a splitting in each degree
  have hsplit : ∀ m : ℕ, ∃ σ : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T),
      ∀ x, d (σ (d (P ((m : ℤ) + 1) x))) = d (P ((m : ℤ) + 1) x) := fun m => by
    have hlift : ∀ u : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T), (∀ x, u x ∈ LinearMap.range d) →
        ∃ σ : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T), ∀ x, d (σ x) = u x := fun u hu => by
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property d.rangeRestrict
        (u.codRestrict (LinearMap.range d) hu) d.surjective_rangeRestrict
      exact ⟨σ, fun x => congrArg Subtype.val (LinearMap.congr_fun hσ x)⟩
    induction m with
    | zero =>
      obtain ⟨τ, hτ⟩ := Module.projective_lifting_property
        (LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ LinearMap.id (Submodule.mkQ_surjective _)
      obtain ⟨σ, hσ⟩ := hlift (P 0 ∘ₗ (LinearMap.id -
        τ ∘ₗ (LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ)) fun x => by
          have h : x - τ ((LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ x) ∈
              LinearMap.range d ⊔ LinearMap.ker (P 0) := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
            exact (LinearMap.congr_fun hτ _).symm
          obtain ⟨_, ⟨a, rfl⟩, b, hb, he⟩ := Submodule.mem_sup.1 h
          refine ⟨P 1 a, ?_⟩
          show d (P 1 a) = P 0 (x - τ _)
          rw [← he, map_add, LinearMap.mem_ker.1 hb, add_zero, hd, hP, degreeProj_differentialD]
          rfl
      refine ⟨σ, fun x => ?_⟩
      rw [hσ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (LinearMap.mem_range_self d _)),
        map_zero, sub_zero, hd, hP, degreeProj_differentialD, ← hP]
      exact congrArg d (by simpa using hPP 1 x)
    | succ m ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨σ', hσ'⟩ := hlift (P ((m : ℤ) + 1) ∘ₗ (LinearMap.id - σ ∘ₗ d) ∘ₗ
        P ((m : ℤ) + 1)) fun x => by
          refine hex m (P ((m : ℤ) + 1) x - σ (d (P ((m : ℤ) + 1) x))) ?_
          rw [hd, hP, ← degreeProj_differentialD, ← hd, ← hP, map_sub, hσ, sub_self, map_zero]
      refine ⟨σ', fun x => ?_⟩
      have h₁ : P ((m : ℤ) + 1) (d (P (((m + 1 : ℕ) : ℤ) + 1) x)) =
          d (P (((m + 1 : ℕ) : ℤ) + 1) x) := by
        rw [hd, hP, degreeProj_differentialD, ← hd, ← hP, Nat.cast_succ, hPP]
      rw [hσ', LinearMap.comp_apply, LinearMap.comp_apply, h₁, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, hd,
        E.differentialD_differentialD ε hε₀ hεd, map_zero, sub_zero, ← hd, h₁]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨σ, hσ⟩ := hsplit m
  intro N _ _ _ _ D hD hDd
  rw [show ((1 + m : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring] at hD ⊢
  rw [add_sub_cancel_right]
  let L : (E.Index →₀ T) →ₗ[T] N := Finsupp.linearCombination T fun i => D (E.gen i)
  have hDL : ∀ x, D x = L (E.differential ε hε₀ x) :=
    E.eq_linearCombination_differential ε hε₀ hD.map_image hD.leibniz
  have hLd : ∀ y, L (d y) = 0 := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single i a =>
      rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul,
        map_smul, hd, differentialD_single, ← hDL, hDd, smul_zero]
  have hLP : ∀ y, L (P ((m : ℤ) + 1) y) = L y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i a =>
      rw [hP, degreeProj_single]
      split_ifs with h
      · rfl
      · rw [map_zero, Finsupp.linearCombination_single,
          hD.eq_zero_of_ne _ h _ (E.gen_mem i), smul_zero]
  let L' : (E.Index →₀ T) →ₗ[T] N := L ∘ₗ P ((m : ℤ) + 1) ∘ₗ σ ∘ₗ P (m : ℤ)
  have hL' : ∀ y, L' (P (m : ℤ) y) = L' y := fun y => by
    simp only [L', LinearMap.comp_apply, hPP]
  refine ⟨_, E.isDerivationInto_comp_differential ε hε₀ hL', fun x => ?_⟩
  show D x = L' (E.differential ε hε₀ (E.total.obj.d x))
  rw [E.differential_d ε hε₀ hεd, hDL]
  set z := E.differential ε hε₀ x
  have h₁ : P ((m : ℤ) + 1) (P ((m : ℤ) + 1) z - σ (d (P ((m : ℤ) + 1) z))) ∈
      LinearMap.range d := hex m _ (by
    rw [hd, hP, ← degreeProj_differentialD, ← hd, ← hP]
    simp [hσ])
  obtain ⟨y, hy⟩ := h₁
  have h₂ := hLd y
  rw [hy, map_sub, map_sub, hPP, sub_eq_zero, hLP] at h₂
  rw [h₂]
  show L _ = L (P _ (σ (P (m : ℤ) (d z))))
  rw [hd, hP, degreeProj_differentialD]

end DerivedGeometry.CellExtension
