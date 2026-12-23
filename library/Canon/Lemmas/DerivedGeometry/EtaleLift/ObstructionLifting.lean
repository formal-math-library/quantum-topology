import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest
import Canon.Lemmas.DerivedGeometry.EtaleLift.KernelHomology

/-!
# Lifting out of cell extensions with null derivation tests

Let `E` be a cell extension of a connective algebra `B` and `p : S ⟶ T` a map of commutative dg
algebras, not required to be connective.
A lift of `E → T` to `S` that is compatible with the differentials on the cells of degree at most
`n` has as obstruction in the next degree a derivation test of degree `n + 1` into the homology of
degree `n` of the kernel of `p`.  When that test is null, changing the values in degree `n` by
cycles of the kernel removes the obstruction.  So, when all tests of degree at least `N` are null,
a partial lift up to degree `N - 1` extends to a lift.

## Main definitions

* `DerivedGeometry.CellExtension.IsPartialLift g p f N y`: values on the cells lifting `f`,
  compatible with the differentials below degree `N`.

## Main results

* `DerivedGeometry.CellExtension.IsPartialLift.exists_next`: one step.
* `DerivedGeometry.CellExtension.IsPartialLift.exists_lift`: all steps.
-/

universe u

open CategoryTheory CommDGAlgCat DirectSum

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {E : CellExtension B}
  {S T : CommDGAlgCat.{u} k}

attribute [local instance] CellExtension.order

/-- Values on the cells that lift `f` along `p` and commute with the differentials on the cells of
degree less than `N`. -/
structure IsPartialLift (g : B ⟶ S) (p : S ⟶ T) (f : E.total ⟶ T) (N : ℕ)
    (y : E.Index → S.obj.carrier) : Prop where
  /-- The values have the degrees of the cells. -/
  mem : ∀ i, y i ∈ S.obj.deg (E.degree i : ℤ)
  /-- They lift `f`. -/
  map_eq : ∀ i, p.hom.toAlgHom (y i) = f.hom.toAlgHom (E.gen i)
  /-- They commute with the differentials below degree `N`. -/
  d_eq : ∀ i, E.degree i < N → S.obj.d (y i) = extend g mem (E.val i)

namespace IsPartialLift

variable {g : B ⟶ S} {p : S ⟶ T} {f : E.total ⟶ T} {N : ℕ} {y : E.Index → S.obj.carrier}

/-- The graded map of a partial lift lifts `f`. -/
theorem map_extend (hy : IsPartialLift g p f N y) (hpf : g ≫ p = E.incl ≫ f)
    (r : E.total.obj.carrier) :
    p.hom.toAlgHom (extend g hy.mem r) = f.hom.toAlgHom r := by
  refine AlgHom.congr_fun (algHom_ext (φ := p.hom.toAlgHom.comp (extend g hy.mem)) (fun a => ?_)
    fun i => ?_) r
  · show p.hom.toAlgHom (extend g hy.mem (FreeExtension.monomial B E.degree 0 a)) = _
    rw [extend_coeff]
    exact congrArg (fun G : B ⟶ T => G.hom.toAlgHom a) hpf
  · show p.hom.toAlgHom (extend g hy.mem (FreeExtension.gen B E.degree i)) = _
    rw [extend_gen]
    exact hy.map_eq i

/-- The graded map of a partial lift commutes with the differentials below degree `N`. -/
theorem extend_d_eq (hy : IsPartialLift g p f N y)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) {m : ℤ} (hm : m < N)
    {r : E.total.obj.carrier} (hr : r ∈ E.total.obj.deg m) :
    extend g hy.mem (E.total.obj.d r) = S.obj.d (extend g hy.mem r) :=
  extend_d E g hy.mem hB (fun i hi => hy.d_eq i (by omega)) hr

/-- A partial lift stays one when values of degree at least `N` are changed by elements of the
kernel. -/
theorem congr (hy : IsPartialLift g p f N y) (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    {y' : E.Index → S.obj.carrier} (hy' : ∀ i, y' i ∈ S.obj.deg (E.degree i : ℤ))
    (hpy : ∀ i, p.hom.toAlgHom (y' i) = p.hom.toAlgHom (y i))
    (hlow : ∀ i, E.degree i < N → y' i = y i) : IsPartialLift g p f N y' :=
  ⟨hy', fun i => (hpy i).trans (hy.map_eq i), fun i hi => by
    rw [hlow i hi, hy.d_eq i hi]
    exact extend_congr E g hy.mem hB hy' (fun l hl => (hlow l (by omega)).symm) (E.val_mem i)⟩

/-- Two partial lifts that agree below degree `n` differ on an element of degree `n` of the
extension by a cycle of the kernel. -/
theorem sub_mem_kernelCycles (hy : IsPartialLift g p f N y) {y' : E.Index → S.obj.carrier}
    (hy' : IsPartialLift g p f N y') (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (hpf : g ≫ p = E.incl ≫ f) {n : ℕ} (hn : n < N) (hlow : ∀ i, E.degree i < n → y' i = y i)
    {r : E.total.obj.carrier} (hr : r ∈ E.total.obj.deg (n : ℤ)) :
    extend g hy'.mem r - extend g hy.mem r ∈ kernelCycles p (n : ℤ) := by
  refine mem_kernelCycles.2 ⟨sub_mem (extend_mem_deg g hy'.mem hr) (extend_mem_deg g hy.mem hr),
    ?_, ?_⟩
  · rw [map_sub, ← hy'.extend_d_eq hB (by omega) hr, ← hy.extend_d_eq hB (by omega) hr,
      sub_eq_zero]
    exact extend_congr E g hy'.mem hB hy.mem (fun l hl => hlow l (by omega)) (E.total.obj.d_mem hr)
  · rw [map_sub, hy'.map_extend hpf, hy.map_extend hpf, sub_self]

/-- The defect in degree `n + 1` of a lift up to degree `n` is a cycle of the kernel. -/
theorem defect_mem (hy : IsPartialLift g p f N y) (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (hpf : g ≫ p = E.incl ≫ f) {n : ℕ} (hn : n < N) {r : E.total.obj.carrier}
    (hr : r ∈ E.total.obj.deg ((n : ℤ) + 1)) :
    extend g hy.mem (E.total.obj.d r) - S.obj.d (extend g hy.mem r) ∈
      kernelCycles p (n : ℤ) := by
  have hdr : E.total.obj.d r ∈ E.total.obj.deg (n : ℤ) := by simpa using E.total.obj.d_mem hr
  refine mem_kernelCycles.2 ⟨sub_mem (extend_mem_deg g hy.mem hdr) ?_, ?_, ?_⟩
  · simpa using S.obj.d_mem (extend_mem_deg g hy.mem hr)
  · rw [map_sub, S.obj.d_d, sub_zero, ← hy.extend_d_eq hB (by omega) hdr, E.total.obj.d_d]
    exact map_zero _
  · rw [map_sub, hy.map_extend hpf, f.hom.map_d, p.hom.map_d, hy.map_extend hpf, sub_self]

/-- **One step of obstruction theory.**  If the tests of degree `n + 1` are null, a partial lift up
to degree `n` becomes one up to degree `n + 1` after changing the values in degrees at least `n`.
For `n = 0` the degree-zero cycles of the kernel must bound in `S`. -/
theorem exists_next {n : ℕ} (hy : IsPartialLift g p f (n + 1) y) (GA : FreeGenerators E.total)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (hpf : g ≫ p = E.incl ≫ f)
    (hK : n = 0 → kernelCycles p 0 ≤ boundaryZero S)
    (hT : NullTests E.incl GA.classZero ((n : ℤ) + 1)) :
    ∃ y', IsPartialLift g p f (n + 2) y' ∧
      (∀ i, E.degree i ≠ n → E.degree i ≠ n + 1 → y' i = y i) ∧
      ∀ i, E.degree i = 0 → y' i - y i ∈ boundaryZero S := by
  classical
  have hE := E.eq_zero_of_neg hB
  let G : E.total.obj.carrier →ₐ[k] S.obj.carrier := extend g hy.mem
  have hG : ∀ {m : ℤ} {r : E.total.obj.carrier}, r ∈ E.total.obj.deg m → G r ∈ S.obj.deg m :=
    fun hr => extend_mem_deg g hy.mem hr
  have hGd : ∀ {m : ℤ} {r : E.total.obj.carrier}, m ≤ n → r ∈ E.total.obj.deg m →
      G (E.total.obj.d r) = S.obj.d (G r) := fun hm hr => hy.extend_d_eq hB (by omega) hr
  have hGz : ∀ {r : E.total.obj.carrier}, r ∈ E.total.obj.deg 0 →
      G r ∈ S.zeroCycles := fun hr =>
    ⟨hG hr, by rw [← hGd (by omega) hr, hE _ (by omega) _ (E.total.obj.d_mem hr), map_zero]⟩
  -- The map induced on `H₀`.
  let G₀ : E.total.zeroCycles →ₐ[k] S.zeroCycles :=
    (G.comp E.total.zeroCycles.val).codRestrict S.zeroCycles fun r => hGz r.2.1
  let ψ : E.total.zeroHomology →ₐ[k] S.zeroHomology :=
    Ideal.Quotient.liftₐ E.total.zeroBoundaries (S.toZeroHomology.comp G₀) fun r hr => by
      obtain ⟨e, he, her⟩ := hr
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      have hmem := hy.defect_mem hB hpf (n := n) (by omega) (r := e)
      show G r.1 ∈ boundaryZero S
      rw [← her]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have hz : G (E.total.obj.d e) - S.obj.d (G e) ∈ boundaryZero S :=
          hK rfl (hmem (by simpa using he))
        simpa using add_mem hz ⟨G e, hG he, rfl⟩
      · rw [hGd (by omega) he]
        exact ⟨G e, hG he, rfl⟩
  have hψ : ∀ (r : E.total.obj.carrier) (hr : r ∈ E.total.obj.deg 0),
      ψ (GA.classZero r) = S.toZeroHomology ⟨G r, hGz hr⟩ := fun r hr =>
    congrArg S.toZeroHomology (Subtype.ext (congrArg G (decompose_of_mem_same _ hr)))
  let act : E.total.zeroHomology →ₐ[k] Module.End k (KernelHomology p (n : ℤ)) :=
    (kernelAction p (n : ℤ)).comp ψ
  let : Module E.total.zeroHomology (KernelHomology p (n : ℤ)) :=
    Module.compHom _ act.toRingHom
  have : IsScalarTower k E.total.zeroHomology (KernelHomology p (n : ℤ)) :=
    IsScalarTower.of_algebraMap_smul fun c x => by
      show act (algebraMap k _ c) x = c • x
      rw [act.commutes]
      rfl
  have hsmul : ∀ (r : E.total.obj.carrier) (hr : r ∈ E.total.obj.deg 0)
      (z : kernelCycles p (n : ℤ)),
      GA.classZero r • (Submodule.Quotient.mk z : KernelHomology p (n : ℤ)) =
        Submodule.Quotient.mk ⟨G r * z.1, mul_mem_kernelCycles ⟨G r, hGz hr⟩ z.2⟩ :=
    fun r hr z => by
      show act (GA.classZero r) _ = _
      show kernelAction p (n : ℤ) (ψ (GA.classZero r)) _ = _
      rw [hψ r hr, kernelAction_mk]
  -- The projection to degree `n + 1` and the obstruction.
  let π : E.total.obj.carrier →ₗ[k] E.total.obj.deg ((n : ℤ) + 1) :=
    DirectSum.component k ℤ (fun m => E.total.obj.deg m) ((n : ℤ) + 1) ∘ₗ
      (decomposeLinearEquiv E.total.obj.deg).toLinearMap
  have hπ : ∀ r, π r = decompose E.total.obj.deg r ((n : ℤ) + 1) := fun r => rfl
  let ob : E.total.obj.deg ((n : ℤ) + 1) →ₗ[k] kernelCycles p (n : ℤ) :=
    ((G.toLinearMap ∘ₗ E.total.obj.d - S.obj.d ∘ₗ G.toLinearMap) ∘ₗ
      (E.total.obj.deg ((n : ℤ) + 1)).subtype).codRestrict (kernelCycles p (n : ℤ))
      fun r => hy.defect_mem hB hpf (by omega) r.2
  let D : E.total.obj.carrier →ₗ[k] KernelHomology p (n : ℤ) :=
    Submodule.mkQ _ ∘ₗ ob ∘ₗ π
  have hD_eq : ∀ (r : E.total.obj.carrier) (hr : r ∈ E.total.obj.deg ((n : ℤ) + 1)),
      D r = Submodule.Quotient.mk
        ⟨G (E.total.obj.d r) - S.obj.d (G r), hy.defect_mem hB hpf (by omega) hr⟩ := fun r hr => by
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show G (E.total.obj.d (π r).1) - S.obj.d (G (π r).1) = _
    rw [hπ, decompose_of_mem_same _ hr]
  have hD₀ : ∀ {m : ℤ}, m ≠ (n : ℤ) + 1 → ∀ r ∈ E.total.obj.deg m, D r = 0 := fun hm r hr => by
    show Submodule.mkQ _ (ob (π r)) = 0
    rw [show π r = 0 from Subtype.ext (decompose_of_mem_ne _ hr hm), map_zero, map_zero]
  have hDmul : ∀ {i j : ℤ} (a b : E.total.obj.carrier), a ∈ E.total.obj.deg i →
      b ∈ E.total.obj.deg j → D (a * b) = GA.classZero a • D b + GA.classZero b • D a := by
    intro i j a b ha hb
    rcases lt_or_ge i 0 with hi | hi
    · simp [hE i hi a ha]
    rcases lt_or_ge j 0 with hj | hj
    · simp [hE j hj b hb]
    have hab : a * b ∈ E.total.obj.deg (i + j) := SetLike.mul_mem_graded ha hb
    by_cases hij : i + j = (n : ℤ) + 1
    · rw [hij] at hab
      rw [hD_eq _ hab]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [zero_add] at hij
        subst hij
        rw [GA.classZero_of_ne (by omega) hb, zero_smul, add_zero, hD_eq b hb, hsmul a ha]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        show G (E.total.obj.d (a * b)) - S.obj.d (G (a * b)) =
          G a * (G (E.total.obj.d b) - S.obj.d (G b))
        rw [E.total.obj.d_mul b ha, hE _ (by omega) _ (E.total.obj.d_mem ha), zero_mul, zero_add,
          map_mul G a b, S.obj.d_mul _ (hG ha), (hGz ha).2]
        simp [mul_sub]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [add_zero] at hij
        subst hij
        rw [GA.classZero_of_ne (by omega) ha, zero_smul, zero_add, hD_eq a ha, hsmul b hb]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        have hcomm : ∀ z ∈ S.obj.deg (n : ℤ), z * G b = G b * z := fun z hz => by
          simpa using S.property hz (hG hb)
        show G (E.total.obj.d (a * b)) - S.obj.d (G (a * b)) =
          G b * (G (E.total.obj.d a) - S.obj.d (G a))
        rw [← hcomm (G (E.total.obj.d a) - S.obj.d (G a))
            (mem_kernelCycles.1 (hy.defect_mem hB hpf (by omega) ha)).1,
          E.total.obj.d_mul b ha, hE _ (by omega) _ (E.total.obj.d_mem hb), mul_zero, smul_zero,
          add_zero, map_mul, map_mul G a b, S.obj.d_mul _ (hG ha), (hGz hb).2]
        simp [sub_mul]
      rw [GA.classZero_of_ne hi0 ha, GA.classZero_of_ne hj0 hb, zero_smul, zero_smul, add_zero,
        Submodule.Quotient.mk_eq_zero]
      show G (E.total.obj.d (a * b)) - S.obj.d (G (a * b)) ∈ kernelBoundaries p (n : ℤ)
      rw [E.total.obj.d_mul b ha, map_add, map_zsmul, map_mul, map_mul, map_mul,
        hGd (by omega) ha, hGd (by omega) hb, S.obj.d_mul _ (hG ha), sub_self]
      exact zero_mem _
    · rw [hD₀ hij _ hab]
      rcases eq_or_ne j ((n : ℤ) + 1) with hj' | hj'
      · rw [GA.classZero_of_ne (by omega) ha, GA.classZero_of_ne (by omega) hb, zero_smul,
          zero_smul, add_zero]
      · rw [hD₀ hj' b hb, smul_zero, zero_add]
        rcases eq_or_ne i ((n : ℤ) + 1) with hi' | hi'
        · rw [GA.classZero_of_ne (by omega) hb, zero_smul]
        · rw [hD₀ hi' a ha, smul_zero]
  have hD : IsDerivationInto E.incl GA.classZero D ((n : ℤ) + 1) := by
    refine ⟨fun m hm r hr => hD₀ hm r hr, fun a => ?_, fun a b => ?_⟩
    · induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
      | zero => simp
      | add a a' ha ha' => rw [map_add, map_add, ha, ha', add_zero]
      | @homogeneous i a =>
        rcases eq_or_ne i ((n : ℤ) + 1) with rfl | hi
        · rw [hD_eq _ (E.incl.hom.map_mem a.2), Submodule.Quotient.mk_eq_zero]
          show G (E.total.obj.d (E.incl.hom.toAlgHom a.1)) -
            S.obj.d (G (E.incl.hom.toAlgHom a.1)) ∈ kernelBoundaries p (n : ℤ)
          rw [← E.incl.hom.map_d,
            show G (E.incl.hom.toAlgHom (B.obj.d a.1)) = g.hom.toAlgHom (B.obj.d a.1) from
              extend_coeff g hy.mem _,
            show G (E.incl.hom.toAlgHom a.1) = g.hom.toAlgHom a.1 from extend_coeff g hy.mem _,
            g.hom.map_d, sub_self]
          exact zero_mem _
        · exact hD₀ hi _ (E.incl.hom.map_mem a.2)
    · induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
      | zero => simp
      | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
      | @homogeneous i a =>
        induction b using DirectSum.Decomposition.inductionOn E.total.obj.deg with
        | zero => simp
        | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
        | @homogeneous j b => exact hDmul _ _ a.2 b.2
  have hDd : ∀ r, D (E.total.obj.d r) = 0 := fun r => by
    induction r using DirectSum.Decomposition.inductionOn E.total.obj.deg with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | @homogeneous i r =>
      rcases eq_or_ne i ((n : ℤ) + 2) with rfl | hi
      · have hdr : E.total.obj.d r.1 ∈ E.total.obj.deg ((n : ℤ) + 1) := by
          have := E.total.obj.d_mem r.2
          rwa [show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by omega] at this
        rw [hD_eq _ hdr, Submodule.Quotient.mk_eq_zero]
        refine mem_kernelBoundaries.2
          ⟨S.obj.d (G r.1) - G (E.total.obj.d r.1),
            sub_mem (by
              have := S.obj.d_mem (hG r.2)
              rwa [show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by omega] at this) (hG hdr), ?_, ?_⟩
        · have hpG : ∀ s, p.hom.toAlgHom (G s) = f.hom.toAlgHom s := hy.map_extend hpf
          rw [map_sub, p.hom.map_d, hpG, hpG, f.hom.map_d, sub_self]
        · show S.obj.d (S.obj.d (G r.1) - G (E.total.obj.d r.1)) =
            G (E.total.obj.d (E.total.obj.d r.1)) - S.obj.d (G (E.total.obj.d r.1))
          rw [E.total.obj.d_d, map_zero, map_sub, S.obj.d_d]
      · exact hD₀ (by omega) _ (E.total.obj.d_mem r.2)
  obtain ⟨h, hh, hDh⟩ := hT _ D hD hDd
  have hh' : IsDerivationInto E.incl GA.classZero h (n : ℤ) := by simpa using hh
  -- Change the values in degree `n`.
  choose c hc using fun i => Submodule.Quotient.mk_surjective
    ((kernelBoundaries p (n : ℤ)).comap (kernelCycles p (n : ℤ)).subtype) (h (E.gen i))
  let y₁ : E.Index → S.obj.carrier := fun i => if E.degree i = n then y i - (c i).1 else y i
  have hy₁ne : ∀ i, E.degree i ≠ n → y₁ i = y i := fun i hi => if_neg hi
  have hy₁ : ∀ i, y₁ i ∈ S.obj.deg (E.degree i : ℤ) := fun i => by
    by_cases hi : E.degree i = n
    · rw [show y₁ i = y i - (c i).1 from if_pos hi]
      exact sub_mem (hy.mem i) (by rw [hi]; exact (mem_kernelCycles.1 (c i).2).1)
    · rw [hy₁ne i hi]
      exact hy.mem i
  have hpy₁ : ∀ i, p.hom.toAlgHom (y₁ i) = p.hom.toAlgHom (y i) := fun i => by
    by_cases hi : E.degree i = n
    · rw [show y₁ i = y i - (c i).1 from if_pos hi, map_sub,
        (mem_kernelCycles.1 (c i).2).2.2, sub_zero]
    · rw [hy₁ne i hi]
  have good₁ : IsPartialLift g p f (n + 1) y₁ := by
    refine ⟨hy₁, fun i => (hpy₁ i).trans (hy.map_eq i), fun i hi => ?_⟩
    have he : extend g hy₁ (E.val i) = extend g hy.mem (E.val i) :=
      extend_congr E g hy₁ hB hy.mem (fun l hl => hy₁ne l (by omega)) (E.val_mem i)
    rw [he, ← hy.d_eq i hi]
    by_cases hin : E.degree i = n
    · rw [show y₁ i = y i - (c i).1 from if_pos hin, map_sub,
        (mem_kernelCycles.1 (c i).2).2.1, sub_zero]
    · rw [hy₁ne i hin]
  let G₁ : E.total.obj.carrier →ₐ[k] S.obj.carrier := extend g hy₁
  -- The change is `- h` on all of degree `n`.
  have hsub : ∀ {r : E.total.obj.carrier}, r ∈ E.total.obj.deg (n : ℤ) →
      G₁ r - G r ∈ kernelCycles p (n : ℤ) := fun hr =>
    hy.sub_mem_kernelCycles good₁ hB hpf (by omega) (fun i hi => hy₁ne i (by omega)) hr
  let πn : E.total.obj.carrier →ₗ[k] E.total.obj.deg (n : ℤ) :=
    DirectSum.component k ℤ (fun m => E.total.obj.deg m) (n : ℤ) ∘ₗ
      (decomposeLinearEquiv E.total.obj.deg).toLinearMap
  let Δ : E.total.obj.carrier →ₗ[k] KernelHomology p (n : ℤ) :=
    Submodule.mkQ _ ∘ₗ (((G₁.toLinearMap - G.toLinearMap) ∘ₗ
      (E.total.obj.deg (n : ℤ)).subtype).codRestrict (kernelCycles p (n : ℤ))
      fun r => hsub r.2) ∘ₗ πn
  have hΔ_eq : ∀ (r : E.total.obj.carrier) (hr : r ∈ E.total.obj.deg (n : ℤ)),
      Δ r = Submodule.Quotient.mk ⟨G₁ r - G r, hsub hr⟩ := fun r hr => by
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show G₁ (decompose E.total.obj.deg r (n : ℤ) : E.total.obj.carrier) -
      G (decompose E.total.obj.deg r (n : ℤ) : E.total.obj.carrier) = _
    rw [decompose_of_mem_same _ hr]
  have hΔ₀ : ∀ {m : ℤ}, m ≠ (n : ℤ) → ∀ r ∈ E.total.obj.deg m, Δ r = 0 := fun hm r hr => by
    simp only [Δ, LinearMap.comp_apply]
    rw [show πn r = 0 from Subtype.ext (decompose_of_mem_ne _ hr hm), map_zero, map_zero]
  have hΔmul : ∀ {i j : ℤ} (a b : E.total.obj.carrier), a ∈ E.total.obj.deg i →
      b ∈ E.total.obj.deg j → Δ (a * b) = GA.classZero a • Δ b + GA.classZero b • Δ a := by
    intro i j a b ha hb
    rcases lt_or_ge i 0 with hi | hi
    · simp [hE i hi a ha]
    rcases lt_or_ge j 0 with hj | hj
    · simp [hE j hj b hb]
    have hab : a * b ∈ E.total.obj.deg (i + j) := SetLike.mul_mem_graded ha hb
    have heq : ∀ {m : ℤ} {r : E.total.obj.carrier}, m < n → r ∈ E.total.obj.deg m → G₁ r = G r :=
      fun hm hr => extend_congr E g hy₁ hB hy.mem (fun l hl => hy₁ne l (by omega)) hr
    by_cases hij : i + j = (n : ℤ)
    · rw [hij] at hab
      rw [hΔ_eq _ hab]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [zero_add] at hij
        subst hij
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          rw [hΔ_eq b hb, hΔ_eq a ha, hsmul a ha, hsmul b hb, ← Submodule.Quotient.mk_add,
            Submodule.Quotient.eq]
          show G₁ (a * b) - G (a * b) - (G a * (G₁ b - G b) + G b * (G₁ a - G a)) ∈
            kernelBoundaries p _
          have hcomm : (G₁ a - G a) * G b = G b * (G₁ a - G a) := by
            simpa using S.property (mem_kernelCycles.1 (hsub ha)).1 (hG hb)
          rw [map_mul, map_mul, ← hcomm,
            show G₁ a * G₁ b - G a * G b - (G a * (G₁ b - G b) + (G₁ a - G a) * G b) =
              (G₁ a - G a) * (G₁ b - G b) by noncomm_ring]
          exact zeroBoundary_mul_mem_kernelBoundaries
            (a := ⟨G₁ a - G a, (mem_kernelCycles.1 (hsub ha)).1,
              (mem_kernelCycles.1 (hsub ha)).2.1⟩) (hK rfl (hsub ha)) (hsub hb)
        · rw [GA.classZero_of_ne (by omega) hb, zero_smul, add_zero, hΔ_eq b hb, hsmul a ha]
          refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
          show G₁ (a * b) - G (a * b) = G a * (G₁ b - G b)
          rw [map_mul, map_mul, heq (by omega) ha, mul_sub]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [add_zero] at hij
        subst hij
        rw [GA.classZero_of_ne hi0 ha, zero_smul, zero_add, hΔ_eq a ha, hsmul b hb]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        have hcomm : (G₁ a - G a) * G b = G b * (G₁ a - G a) := by
          simpa using S.property (mem_kernelCycles.1 (hsub ha)).1 (hG hb)
        show G₁ (a * b) - G (a * b) = G b * (G₁ a - G a)
        rw [map_mul, map_mul, heq (by omega) hb, ← hcomm, sub_mul]
      rw [GA.classZero_of_ne hi0 ha, GA.classZero_of_ne hj0 hb, zero_smul, zero_smul, add_zero,
        Submodule.Quotient.mk_eq_zero]
      show G₁ (a * b) - G (a * b) ∈ kernelBoundaries p (n : ℤ)
      rw [map_mul, map_mul, heq (by omega) ha, heq (by omega) hb, sub_self]
      exact zero_mem _
    · rw [hΔ₀ hij _ hab]
      rcases eq_or_ne j (n : ℤ) with hj' | hj'
      · rw [GA.classZero_of_ne (by omega) ha, zero_smul, zero_add]
        rcases eq_or_ne i (n : ℤ) with hi' | hi'
        · rw [GA.classZero_of_ne (by omega) hb, zero_smul]
        · rw [hΔ₀ hi' a ha, smul_zero]
      · rw [hΔ₀ hj' b hb, smul_zero, zero_add]
        rcases eq_or_ne i (n : ℤ) with hi' | hi'
        · rw [GA.classZero_of_ne (by omega) hb, zero_smul]
        · rw [hΔ₀ hi' a ha, smul_zero]
  have hΔone : Δ 1 = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [hΔ_eq 1 (SetLike.one_mem_graded E.total.obj.deg), Submodule.Quotient.mk_eq_zero]
      show G₁ 1 - G 1 ∈ kernelBoundaries p _
      rw [map_one, map_one, sub_self]
      exact zero_mem _
    · exact hΔ₀ (m := 0) (by omega) _ (SetLike.one_mem_graded E.total.obj.deg)
  have hΔmul' : ∀ a b, Δ (a * b) = GA.classZero a • Δ b + GA.classZero b • Δ a := fun a b => by
    induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn E.total.obj.deg with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_smul, smul_add]; abel
      | @homogeneous j b => exact hΔmul _ _ a.2 b.2
  let agree : Subalgebra k E.total.obj.carrier :=
    { carrier := {r | Δ r + h r = 0}
      one_mem' := by
        show Δ 1 + h 1 = 0
        rw [hΔone, hh'.map_one, add_zero]
      zero_mem' := by simp
      add_mem' := fun {a b} (ha : Δ a + h a = 0) (hb : Δ b + h b = 0) => by
        show Δ (a + b) + h (a + b) = 0
        rw [map_add, map_add, add_add_add_comm, ha, hb, add_zero]
      mul_mem' := fun {a b} (ha : Δ a + h a = 0) (hb : Δ b + h b = 0) => by
        show Δ (a * b) + h (a * b) = 0
        rw [hΔmul', hh'.leibniz, add_add_add_comm, ← smul_add, ← smul_add, ha, hb, smul_zero,
          smul_zero, add_zero]
      algebraMap_mem' := fun s => by
        show Δ (algebraMap k _ s) + h (algebraMap k _ s) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hΔone, hh'.map_one, smul_zero,
          add_zero] }
  have hagree : ∀ {r : E.total.obj.carrier}, r ∈ E.total.obj.deg (n : ℤ) → Δ r + h r = 0 := by
    intro r hr
    refine mem_of_mem_deg E hB agree (fun a => ?_) (fun i hi => ?_) hr
    · show Δ (E.incl.hom.toAlgHom a) + h (E.incl.hom.toAlgHom a) = 0
      rw [hh'.map_image, add_zero]
      induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
      | zero => simp
      | add a a' ha ha' => rw [map_add, map_add, ha, ha', add_zero]
      | @homogeneous i a =>
        rcases eq_or_ne i (n : ℤ) with rfl | hi
        · rw [hΔ_eq _ (E.incl.hom.map_mem a.2), Submodule.Quotient.mk_eq_zero]
          show G₁ (E.incl.hom.toAlgHom a.1) - G (E.incl.hom.toAlgHom a.1) ∈ kernelBoundaries p _
          rw [show G₁ (E.incl.hom.toAlgHom a.1) = g.hom.toAlgHom a.1 from extend_coeff g hy₁ _,
            show G (E.incl.hom.toAlgHom a.1) = g.hom.toAlgHom a.1 from extend_coeff g hy.mem _,
            sub_self]
          exact zero_mem _
        · exact hΔ₀ hi _ (E.incl.hom.map_mem a.2)
    · show Δ (E.gen i) + h (E.gen i) = 0
      by_cases hin : E.degree i = n
      · have hmem : E.gen i ∈ E.total.obj.deg (n : ℤ) := hin ▸ E.gen_mem i
        rw [hΔ_eq _ hmem, ← hc i, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
        show G₁ (E.gen i) - G (E.gen i) + (c i).1 ∈ kernelBoundaries p _
        rw [show G₁ (E.gen i) = y₁ i from extend_gen g hy₁ i,
          show G (E.gen i) = y i from extend_gen g hy.mem i,
          show y₁ i = y i - (c i).1 from if_pos hin]
        simp
      · have hne : (E.degree i : ℤ) ≠ (n : ℤ) := by omega
        rw [hΔ₀ hne _ (E.gen_mem i), hh'.eq_zero_of_ne _ hne _ (E.gen_mem i), add_zero]
  -- The obstruction has vanished.
  have key : ∀ i, E.degree i = n + 1 → ∃ c' ∈ S.obj.deg ((n : ℤ) + 1),
      p.hom.toAlgHom c' = 0 ∧ S.obj.d c' = G₁ (E.val i) - S.obj.d (y i) := by
    intro i hi
    have hmem : E.gen i ∈ E.total.obj.deg ((n : ℤ) + 1) := by
      have := E.gen_mem i
      rwa [hi, Nat.cast_succ] at this
    have hval : E.val i ∈ E.total.obj.deg (n : ℤ) := by
      have := E.total.obj.d_mem hmem
      rw [E.d_gen, add_sub_cancel_right] at this
      exact this
    have h0 : D (E.gen i) + Δ (E.total.obj.d (E.gen i)) = 0 := by
      rw [hDh, add_comm]
      exact hagree (by simpa using E.total.obj.d_mem hmem)
    rw [hD_eq _ hmem, hΔ_eq _ (by simpa using E.total.obj.d_mem hmem), ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨c', hc', hpc', hdc'⟩ := mem_kernelBoundaries.1 h0
    refine ⟨c', hc', hpc', hdc'.trans ?_⟩
    show G (E.total.obj.d (E.gen i)) - S.obj.d (G (E.gen i)) +
      (G₁ (E.total.obj.d (E.gen i)) - G (E.total.obj.d (E.gen i))) = _
    rw [show G (E.gen i) = y i from extend_gen g hy.mem i, E.d_gen]
    abel
  choose c' hc' hpc' hdc' using key
  let y₂ : E.Index → S.obj.carrier := fun i =>
    if hi : E.degree i = n + 1 then y i + c' i hi else y₁ i
  have hy₂ne : ∀ i, E.degree i ≠ n + 1 → y₂ i = y₁ i := fun i hi => dif_neg hi
  have hy₂ : ∀ i, y₂ i ∈ S.obj.deg (E.degree i : ℤ) := fun i => by
    by_cases hi : E.degree i = n + 1
    · rw [show y₂ i = y i + c' i hi from dif_pos hi]
      exact add_mem (hy.mem i) (by rw [hi, Nat.cast_succ]; exact hc' i hi)
    · rw [hy₂ne i hi]
      exact hy₁ i
  have good₂ : IsPartialLift g p f (n + 1) y₂ := good₁.congr hB hy₂ (fun i => by
      by_cases hi : E.degree i = n + 1
      · rw [show y₂ i = y i + c' i hi from dif_pos hi, map_add, hpc', add_zero, hpy₁]
      · rw [hy₂ne i hi]) fun i hi => hy₂ne i (by omega)
  refine ⟨y₂, ⟨hy₂, good₂.map_eq, fun i hi => ?_⟩, fun i h₁ h₂ => ?_, fun i hi => ?_⟩
  · by_cases hin : E.degree i = n + 1
    · rw [show y₂ i = y i + c' i hin from dif_pos hin, map_add, hdc', add_sub_cancel]
      exact extend_congr E g hy₁ hB hy₂ (fun l hl => (hy₂ne l (by omega)).symm) (E.val_mem i)
    · exact good₂.d_eq i (by omega)
  · rw [hy₂ne i h₂, hy₁ne i h₁]
  · rw [hy₂ne i (by omega)]
    by_cases hin : E.degree i = n
    · rw [show y₁ i = y i - (c i).1 from if_pos hin, sub_sub_cancel_left]
      have hn : n = 0 := by omega
      subst hn
      exact neg_mem (hK rfl (c i).2)
    · rw [hy₁ne i hin, sub_self]
      exact zero_mem _

/-- **Obstruction theory for cell extensions.**  If the tests of degree above `n` are null, a
partial lift up to degree `n` gives a lift with the same classes on the cells of degree zero. -/
theorem exists_lift {n : ℕ} (hy : IsPartialLift g p f (n + 1) y) (GA : FreeGenerators E.total)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (hpf : g ≫ p = E.incl ≫ f)
    (hK : n = 0 → kernelCycles p 0 ≤ boundaryZero S)
    (hT : ∀ m : ℕ, n ≤ m → NullTests E.incl GA.classZero ((m : ℤ) + 1)) :
    ∃ F : E.total ⟶ S, E.incl ≫ F = g ∧ F ≫ p = f ∧
      ∀ i, E.degree i = 0 → F.hom.toAlgHom (E.gen i) - y i ∈ boundaryZero S := by
  have step : ∀ (j : ℕ) (v : E.Index → S.obj.carrier), ∃ v', IsPartialLift g p f (n + j + 1) v →
      IsPartialLift g p f (n + (j + 1) + 1) v' ∧
      (∀ i, E.degree i < n + j → v' i = v i) ∧
        ∀ i, E.degree i = 0 → v' i - v i ∈ boundaryZero S := fun j v => by
    by_cases hv : IsPartialLift g p f (n + j + 1) v
    · obtain ⟨v', h₁, h₂, h₃⟩ := hv.exists_next GA hB hpf (fun h => hK (by omega))
        (hT (n + j) (Nat.le_add_right n j))
      exact ⟨v', fun _ => ⟨h₁, fun i hi => h₂ i (by omega) (by omega), h₃⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose next hnext using step
  let seq : ℕ → E.Index → S.obj.carrier := fun j => Nat.rec y (fun i v => next i v) j
  have hgood : ∀ j, IsPartialLift g p f (n + j + 1) (seq j) := fun j => by
    induction j with
    | zero => exact hy
    | succ j ih => exact (hnext j (seq j) ih).1
  have hstable : ∀ i j, E.degree i + 1 ≤ j → seq j i = seq (E.degree i + 1) i := fun i j hj => by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((hnext j (seq j) (hgood j)).2.1 i (by omega)).trans ih
  have hzero : ∀ i, E.degree i = 0 → ∀ j, seq j i - y i ∈ boundaryZero S := fun i hi j => by
    induction j with
    | zero =>
      show y i - y i ∈ boundaryZero S
      rw [sub_self]
      exact zero_mem _
    | succ j ih =>
      have := add_mem ((hnext j (seq j) (hgood j)).2.2 i hi) ih
      rwa [sub_add_sub_cancel] at this
  let z : E.Index → S.obj.carrier := fun i => seq (E.degree i + 1) i
  have hz : ∀ i, z i ∈ S.obj.deg (E.degree i : ℤ) := fun i => (hgood (E.degree i + 1)).mem i
  have hd : ∀ i, S.obj.d (z i) = extend g hz (E.val i) := fun i => by
    show S.obj.d (seq (E.degree i + 1) i) = _
    have h1 := (hgood (E.degree i + 1)).d_eq i (by omega)
    exact h1.trans (extend_congr E g (hgood (E.degree i + 1)).mem hB hz
      (fun l hl => hstable l (E.degree i + 1) (by omega)) (E.val_mem i))
  refine ⟨lift g hz hd, incl_lift g hz hd, hom_ext ?_ fun i => ?_, fun i hi => ?_⟩
  · rw [← Category.assoc, incl_lift, hpf]
  · show p.hom.toAlgHom ((lift g hz hd).hom.toAlgHom (E.gen i)) = _
    rw [lift_gen]
    exact (hgood (E.degree i + 1)).map_eq i
  · rw [lift_gen]
    exact hzero i hi (E.degree i + 1)

end IsPartialLift

end DerivedGeometry.CellExtension
