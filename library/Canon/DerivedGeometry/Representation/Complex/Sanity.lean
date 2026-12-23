import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.Representation.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.LinearAlgebra.Prod

/-!
# Tests for complexes of comodules

Examples: a character in one degree, and a space with the coaction of a character in one degree.
A differential cannot join different characters, the pieces are subcomodules, the cohomology of
a character is a line in its degree, finite total cohomology means finite dimension for zero
differential but holds for every acyclic complex, and restriction along the counit forgets the
action.
-/

namespace DerivedGeometry.ComoduleComplexSanity

universe u

open CategoryTheory
open scoped TensorProduct

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A vector space on which the coaction is `v ↦ v ⊗ g`, for a group-like `g`. -/
noncomputable def scalarComod (V : Type u) [AddCommGroup V] [Module k V] (g : H)
    (hg : IsGroupLikeElem k g) : Comod.{u, u, u} k H where
  carrier := V
  coact := (TensorProduct.mk k V H).flip g
  coassoc := by
    ext v
    simp [hg.comul_eq_tmul_self]
  counit := by
    ext v
    simp [hg.counit_eq_one]

/-- The space `V` in degree `n` with the coaction of `g` and zero differential. -/
noncomputable def concentrated (V : Type u) [AddCommGroup V] [Module k V] (g : H)
    (hg : IsGroupLikeElem k g) (n : ℤ) : ComoduleComplex k H where
  toComod := scalarComod V g hg
  deg m := if m = n then ⊤ else ⊥
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
      (eq_top_iff.2 (le_iSup_of_le n (by simp)))
    by_cases hi : i = n
    · have : ⨆ (j : ℤ) (_ : j ≠ i), (if j = n then (⊤ : Submodule k (scalarComod V g hg).carrier)
          else ⊥) = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [show j ≠ n from hi ▸ hj]
      rw [this]
      exact disjoint_bot_right
    · simp [hi]
  coact_mem {m x} hx :=
    ⟨(⟨x, hx⟩ : ↥(if m = n then (⊤ : Submodule k (scalarComod V g hg).carrier) else ⊥)) ⊗ₜ[k] g,
      rfl⟩
  d := 0
  d_mem _ := zero_mem _
  d_d := Limits.comp_zero

/-- The character `g` in degree `n`. -/
noncomputable abbrev line (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) : ComoduleComplex k H :=
  concentrated k g hg n

theorem line_coact (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) (c : k) :
    (line g hg n).toComod.coact c = c ⊗ₜ[k] g :=
  rfl

/-- The line in degree `n` has cohomology in that degree and no other. -/
theorem homologyVanishes_line_iff (g : H) (hg : IsGroupLikeElem k g) (n m : ℤ) :
    (line g hg n).toDGModule.HomologyVanishes m ↔ m ≠ n := by
  refine ⟨fun h hm => ?_, fun hm x hx => ?_⟩
  · subst hm
    have h1 : (1 : k) ∈ (line g hg m).toDGModule.cycles m := by
      refine ⟨?_, rfl⟩
      change (1 : k) ∈ (if m = m then (⊤ : Submodule k k) else ⊥)
      simp
    obtain ⟨y, -, hy⟩ := h h1
    exact one_ne_zero (α := k) hy.symm
  · have h0 : x = (0 : k) := by
      have h : x ∈ (if m = n then (⊤ : Submodule k k) else ⊥) := hx.1
      rw [if_neg hm] at h
      exact (Submodule.mem_bot k).1 h
    subst h0
    exact zero_mem _

/-- A differential cannot join two different characters. -/
theorem eq_of_diff_ne_zero (M : ComoduleComplex k H) {g h : H} {x y : M.toComod.carrier}
    (hx : M.toComod.coact x = x ⊗ₜ[k] g) (hy : M.toComod.coact y = y ⊗ₜ[k] h)
    (hxy : M.diff x = y) (hne : y ≠ 0) : g = h := by
  have e : y ⊗ₜ[k] g = y ⊗ₜ[k] h := by
    have := Comod.Hom.comm_apply M.d x
    rw [hx] at this
    simp only [LinearMap.rTensor_tmul] at this
    rw [← hy, ← hxy]
    exact this.symm
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton k M.toComod.carrier y)
    (LinearMap.ker_toSpanSingleton k hne)
  have h1 : φ y = 1 := by simpa using LinearMap.congr_fun hφ 1
  simpa [h1] using congrArg (fun t => TensorProduct.lid k H (φ.rTensor H t)) e

/-- The coaction does not move an element out of its degree: if `x` of degree `n` coacts as
`y ⊗ 1`, then `y` has degree `n`. -/
theorem mem_deg_of_coact_eq (M : ComoduleComplex k H) {n : ℤ} {x y : M.toComod.carrier}
    (hx : x ∈ M.deg n) (h : M.toComod.coact x = y ⊗ₜ[k] (1 : H)) : y ∈ M.deg n := by
  obtain ⟨t, ht⟩ := M.coact_mem hx
  have e := congrArg (fun s => TensorProduct.rid k M.toComod.carrier
    ((Coalgebra.counit (R := k) (A := H)).lTensor M.toComod.carrier s)) (ht.trans h)
  simp only [LinearMap.lTensor_tmul, Bialgebra.counit_one, TensorProduct.rid_tmul, one_smul] at e
  rw [← e, ← ComoduleComplex.lTensor_rTensor]
  induction (Coalgebra.counit (R := k) (A := H)).lTensor (M.deg n) t using
    TensorProduct.induction_on with
  | zero => simp
  | tmul v c => simpa using (M.deg n).smul_mem c v.2
  | add a b ha hb => simpa using add_mem ha hb

/-- Every slice of the coaction on an element of degree `n` has degree `n`. -/
theorem slice_mem_deg (M : ComoduleComplex k H) {n : ℤ} {x : M.toComod.carrier}
    (hx : x ∈ M.deg n) (φ : H →ₗ[k] k) :
    TensorProduct.rid k M.toComod.carrier (φ.lTensor M.toComod.carrier (M.toComod.coact x)) ∈
      M.deg n := by
  obtain ⟨t, ht⟩ := M.coact_mem hx
  rw [← ht, ← ComoduleComplex.lTensor_rTensor]
  induction φ.lTensor (M.deg n) t using TensorProduct.induction_on with
  | zero => simp
  | tmul v c => simpa using (M.deg n).smul_mem c v.2
  | add a b ha hb => simpa using add_mem ha hb

/-- The underlying complex of vector spaces has the images of the differential as boundaries. -/
theorem diff_mem_boundaries (M : ComoduleComplex k H) {n : ℤ} {x : M.toComod.carrier}
    (hx : x ∈ M.deg (n + 1)) : M.diff x ∈ M.toDGModule.boundaries n :=
  ⟨x, hx, rfl⟩

/-- A character in one degree has finite total cohomology. -/
theorem hasFiniteTotalCohomology_line (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (line g hg n).HasFiniteTotalCohomology := by
  have : Module.Finite k (line g hg n).toComod.carrier := inferInstanceAs (Module.Finite k k)
  exact Module.Finite.quotient _ _

/-- For zero differential, finite total cohomology is finite dimension. -/
theorem hasFiniteTotalCohomology_concentrated_iff (V : Type u) [AddCommGroup V] [Module k V]
    (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (concentrated V g hg n).HasFiniteTotalCohomology ↔ Module.Finite k V := by
  let M := concentrated V g hg n
  have hd : M.diff = 0 := rfl
  let π : (LinearMap.ker M.diff ⧸
      (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype) →ₗ[k] V :=
    Submodule.liftQ _ (LinearMap.ker M.diff).subtype (by
      rintro x ⟨y, hy⟩
      exact hy.symm.trans (LinearMap.congr_fun hd y))
  let ι : V →ₗ[k] (LinearMap.ker M.diff ⧸
      (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype) :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict _ LinearMap.id fun v => LinearMap.congr_fun hd v)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Module.Finite k (LinearMap.ker M.diff ⧸
        (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype) := h
    exact Module.Finite.of_surjective π fun v => ⟨ι v, rfl⟩
  · refine Module.Finite.of_surjective ι fun x => ?_
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨z.1, rfl⟩

/-- Not every complex has finite total cohomology. -/
theorem exists_not_hasFiniteTotalCohomology :
    ∃ M : ComoduleComplex k H, ¬ M.HasFiniteTotalCohomology := by
  refine ⟨concentrated (ℕ →₀ k) 1 .one 0, fun h => ?_⟩
  have := (hasFiniteTotalCohomology_concentrated_iff _ _ _ _).1 h
  exact (Finsupp.basisSingleOne (ι := ℕ) (R := k)).linearIndependent.finite.false

/-- A line in every degree, with the trivial action and zero differential. -/
noncomputable def lines : ComoduleComplex k H where
  toComod := scalarComod (ℤ →₀ k) (1 : H) .one
  deg n := LinearMap.range (Finsupp.lsingle n : k →ₗ[k] ℤ →₀ k)
  isInternal := show DirectSum.IsInternal
      (fun n => LinearMap.range (Finsupp.lsingle n : k →ₗ[k] ℤ →₀ k)) from
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun i => by
        simpa using Finsupp.disjoint_lsingle_lsingle (R := k) (M := k) {i} {j | j ≠ i} (by simp))
      Finsupp.iSup_lsingle_range
  coact_mem {n x} hx :=
    ⟨(⟨x, hx⟩ : ↥(LinearMap.range (Finsupp.lsingle n : k →ₗ[k] ℤ →₀ k))) ⊗ₜ[k] (1 : H), rfl⟩
  d := 0
  d_mem _ := zero_mem _
  d_d := Limits.comp_zero

/-- Finite dimension in each degree is not enough: the cohomology must vanish in all but finitely
many degrees. -/
theorem exists_finite_deg_not_hasFiniteTotalCohomology :
    ∃ M : ComoduleComplex k H, (∀ n, Module.Finite k (M.deg n)) ∧
      ¬ M.HasFiniteTotalCohomology := by
  refine ⟨lines, fun n => Module.Finite.range (Finsupp.lsingle n : k →ₗ[k] ℤ →₀ k), fun h => ?_⟩
  let M : ComoduleComplex k H := lines
  have hd : M.diff = 0 := rfl
  let π : (LinearMap.ker M.diff ⧸
      (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype) →ₗ[k] ℤ →₀ k :=
    Submodule.liftQ _ (LinearMap.ker M.diff).subtype (by
      rintro x ⟨y, hy⟩
      exact hy.symm.trans (LinearMap.congr_fun hd y))
  have : Module.Finite k (LinearMap.ker M.diff ⧸
      (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype) := h
  have : Module.Finite k (ℤ →₀ k) := Module.Finite.of_surjective π
    fun v => ⟨Submodule.Quotient.mk ⟨v, LinearMap.congr_fun hd v⟩, rfl⟩
  exact (Finsupp.basisSingleOne (ι := ℤ) (R := k)).linearIndependent.finite.false

/-- An acyclic complex has finite total cohomology, whatever the size of its terms. -/
theorem hasFiniteTotalCohomology_of_exact (M : ComoduleComplex k H)
    (h : LinearMap.ker M.diff = LinearMap.range M.diff) : M.HasFiniteTotalCohomology := by
  have : Subsingleton (LinearMap.ker M.diff ⧸
      (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype) := by
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
    change x.1 ∈ LinearMap.range M.diff
    rw [← h]
    exact x.2
  exact Module.Finite.of_finite

/-- Restriction along the identity changes no coaction. -/
theorem restrict_id_coact (M : ComoduleComplex k H) (x : M.toComod.carrier) :
    (M.restrict (BialgHom.id k H)).toComod.coact x = M.toComod.coact x := by
  change LinearMap.id.lTensor M.toComod.carrier (M.toComod.coact x) = _
  rw [LinearMap.lTensor_id]
  rfl

/-- Restriction along the counit forgets the action: the coaction becomes trivial. -/
theorem restrict_counit_coact (M : ComoduleComplex k H) (x : M.toComod.carrier) :
    (M.restrict (Bialgebra.counitBialgHom k H)).toComod.coact x = x ⊗ₜ[k] (1 : k) :=
  M.toComod.counit_apply x

/-- A character restricts along a map of bialgebras to the image character. -/
theorem restrict_line_coact {H' : Type u} [CommRing H'] [Bialgebra k H'] (f : H →ₐc[k] H') (g : H)
    (hg : IsGroupLikeElem k g) (n : ℤ) (c : k) :
    ((line g hg n).restrict f).toComod.coact c = c ⊗ₜ[k] f g :=
  rfl

/-- Restriction keeps the differential. -/
theorem restrict_diff {H' : Type u} [CommRing H'] [Bialgebra k H'] (f : H →ₐc[k] H')
    (M : ComoduleComplex k H) (x : M.toComod.carrier) : (M.restrict f).diff x = M.diff x :=
  rfl

/-- The cone of the identity of a character: two lines in degrees one and zero with the
identity as differential. -/
noncomputable def lineCone (g : H) (hg : IsGroupLikeElem k g) : ComoduleComplex k H where
  toComod := scalarComod (k × k) g hg
  deg n := if n = 0 then LinearMap.range (LinearMap.inl k k k)
    else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥
  isInternal := by
    let A : ℤ → Submodule k (k × k) := fun n =>
      if n = 0 then LinearMap.range (LinearMap.inl k k k)
      else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥
    change DirectSum.IsInternal A
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
    · refine Submodule.disjoint_def.2 fun x hx hy => ?_
      have hle : ∀ j, j ≠ i → A j ≤ if i = 0 then LinearMap.range (LinearMap.inr k k k)
          else LinearMap.range (LinearMap.inl k k k) ⊔
            if i = 1 then ⊥ else LinearMap.range (LinearMap.inr k k k) := fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0
          simp [A, Ne.symm hj]
        · by_cases hj1 : j = 1
          · subst hj1
            by_cases hi : i = 0 <;> simp [A, hi, Ne.symm hj]
          · simp [A, hj0, hj1]
      have hy' := iSup₂_le (f := fun j (_ : j ≠ i) => A j) hle hy
      by_cases h0 : i = 0
      · subst h0
        obtain ⟨a, rfl⟩ := hy'
        obtain ⟨b, hb⟩ := hx
        have e : (0 : k) = a := congrArg Prod.snd hb
        simp [← e]
      · by_cases h1 : i = 1
        · subst h1
          simp only [one_ne_zero, if_false, if_true, sup_bot_eq] at hy'
          obtain ⟨a, rfl⟩ := hy'
          obtain ⟨b, hb⟩ := hx
          have e : (0 : k) = a := congrArg Prod.fst hb
          simp [← e]
        · simpa [A, h0, h1] using hx
    · refine eq_top_iff.2 fun x _ => ?_
      rw [show x = LinearMap.inl k k k x.1 + LinearMap.inr k k k x.2 by simp]
      exact add_mem (Submodule.mem_iSup_of_mem 0 ⟨x.1, rfl⟩)
        (Submodule.mem_iSup_of_mem 1 ⟨x.2, rfl⟩)
  coact_mem {n x} hx :=
    ⟨(⟨x, hx⟩ : ↥(if n = 0 then LinearMap.range (LinearMap.inl k k k)
      else if n = 1 then LinearMap.range (LinearMap.inr k k k) else
        (⊥ : Submodule k (k × k)))) ⊗ₜ[k] g, rfl⟩
  d := Comod.ofHom (LinearMap.inl k k k ∘ₗ LinearMap.snd k k k) (LinearMap.ext fun _ => rfl)
  d_mem {n x} hx := by
    change ((x : k × k).2, (0 : k)) ∈ (if n - 1 = 0 then LinearMap.range (LinearMap.inl k k k)
      else if n - 1 = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥)
    by_cases h1 : n = 1
    · subst h1
      exact ⟨(x : k × k).2, rfl⟩
    · have h2 : (x : k × k).2 = 0 := by
        change x ∈ (if n = 0 then LinearMap.range (LinearMap.inl k k k)
          else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥) at hx
        by_cases h0 : n = 0
        · rw [if_pos h0] at hx
          obtain ⟨a, rfl⟩ := hx
          rfl
        · rw [if_neg h0, if_neg h1] at hx
          exact congrArg Prod.snd (show (x : k × k) = 0 from hx)
      rw [h2]
      exact zero_mem _
  d_d := Comod.hom_ext (LinearMap.ext fun _ => rfl)

theorem homologyVanishes_lineCone (g : H) (hg : IsGroupLikeElem k g) (n : ℤ) :
    (lineCone g hg).toDGModule.HomologyVanishes n := by
  intro x hx
  have h2 : (x : k × k).2 = 0 := congrArg Prod.fst (hx.2 : ((x : k × k).2, (0 : k)) = 0)
  have hm : x ∈ (if n = 0 then LinearMap.range (LinearMap.inl k k k)
    else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥) := hx.1
  by_cases h0 : n = 0
  · subst h0
    refine ⟨((0 : k), (x : k × k).1), ?_, Prod.ext rfl h2.symm⟩
    exact ⟨(x : k × k).1, rfl⟩
  · have hz : x = (0 : k × k) := by
      by_cases h1 : n = 1
      · rw [if_neg h0, if_pos h1] at hm
        obtain ⟨a, rfl⟩ := hm
        exact Prod.ext rfl h2
      · rw [if_neg h0, if_neg h1] at hm
        exact (Submodule.mem_bot k).1 hm
    rw [hz]
    exact zero_mem _

/-- The differential of the cone of a character is not zero, and its value on the upper line is
the lower one. -/
theorem lineCone_diff (g : H) (hg : IsGroupLikeElem k g) (c : k) :
    (lineCone g hg).diff ((0, c) : k × k) = ((c, 0) : k × k) ∧ (lineCone g hg).diff ≠ 0 :=
  ⟨rfl, fun h => one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun h ((0, 1) : k × k)))⟩

end DerivedGeometry.ComoduleComplexSanity
