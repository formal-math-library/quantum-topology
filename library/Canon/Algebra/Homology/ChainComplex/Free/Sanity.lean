import Canon.Algebra.Homology.ChainComplex.Free

universe u

open CategoryTheory Limits ZeroObject

namespace ChainComplex

/-- `ℤ` in every degree, with `∂_{j+1} : ℤ → ℤ` multiplication by `c j`. -/
abbrev zComplex (c : ℤ → ℤ) (hc : ∀ j, c j = 0 ∨ c (j + 1) = 0) :
    ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = j + 1 then c j • 𝟙 (ModuleCat.of ℤ ℤ) else 0
  shape i j h := if_neg fun h' => h (by simp only [ComplexShape.down_Rel]; omega)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    subst hij hjk
    rcases hc k with h | h <;> simp [h]

/-- `ℤ` in every degree with zero differential: `H_n = ℤ` for all `n`. -/
abbrev flat : ChainComplex (ModuleCat.{0} ℤ) ℤ := zComplex (fun _ => 0) (fun _ => Or.inl rfl)

/-- `∂_1 = 1 : ℤ → ℤ` (degrees `1 → 0`), all other differentials zero. -/
abbrev disk1 : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  zComplex (fun j => if j = 0 then 1 else 0) (fun j => by by_cases h : j = 0 <;> simp [h])

/-- `∂_2 = 1 : ℤ → ℤ` (degrees `2 → 1`), all other differentials zero. -/
abbrev disk2 : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  zComplex (fun j => if j = 1 then 1 else 0) (fun j => by by_cases h : j = 1 <;> simp [h])

/-- `∂_1 = 2 : ℤ → ℤ` (degrees `1 → 0`), all other differentials zero: `H_0 = ℤ/2`, `H_1 = 0`. -/
abbrev twoDisk : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  zComplex (fun j => if j = 0 then 2 else 0) (fun j => by by_cases h : j = 0 <;> simp [h])

/-- The degree-`n` family `a_p • 𝟙` between two `zComplex`es, given the sign rule on the `a_p`. -/
def zDegreeHom {c c' : ℤ → ℤ} {hc : ∀ j, c j = 0 ∨ c (j + 1) = 0}
    {hc' : ∀ j, c' j = 0 ∨ c' (j + 1) = 0}
    (n : ℤ) (a : ℤ → ℤ) (ha : ∀ p, a (p + 1) * c' (p + n) = n.negOnePow * (c p * a p)) :
    (zComplex c hc).DegreeHom (zComplex c' hc') n where
  v p _ _ := a p • 𝟙 (ModuleCat.of ℤ ℤ)
  comm p q p' q' h h' := by
    subst h h'
    by_cases hp : p = p' + 1
    · subst hp
      have e : p' + 1 + n = p' + n + 1 := by omega
      simp [zComplex, e, smul_smul, Units.smul_def]
      rw [mul_comm (c' _), ha p', mul_comm (a p')]
    · have e : p + n ≠ p' + n + 1 := by omega
      simp [zComplex, hp, e]

/-- The degree-`1` chain mapping `disk1 → disk2` that is `-1` on `K_0` and `1` elsewhere. -/
def signedShift : disk1.DegreeHom disk2 1 :=
  zDegreeHom 1 (fun p => if p = 0 then -1 else 1) (by
    intro p
    by_cases hp : p = 0
    · subst hp; simp [Int.negOnePow_one]
    · have h1 : p + 1 ≠ 1 := by omega
      simp [hp, h1, Int.negOnePow_one])

/-- The identity of `flat` as a chain mapping of degree `0`. -/
def flatId : flat.DegreeHom flat 0 :=
  zDegreeHom 0 (fun _ => 1) (by intro p; simp [Int.negOnePow_zero])

/-- The filtration `F_p = 0` for `p < 0` and `F_p = A` for `p ≥ 0` of a `zComplex`. -/
def stepFiltration (c : ℤ → ℤ) (hc : ∀ j, c j = 0 ∨ c (j + 1) = 0) :
    (zComplex c hc).Filtration where
  piece p _ := if p < 0 then ⊥ else ⊤
  mono p q h n := by
    by_cases hq : q < 0
    · have hp : p < 0 := by omega
      simp [hp, hq]
    · by_cases hp : p < 0 <;> simp [hp, hq]
  map_d p i j x hx := by
    by_cases hp : p < 0
    · simp only [hp, if_true, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · simp only [hp, if_false, Submodule.mem_top]

/-- The filtration `F_p = 0` for `p < 0`, `F_0 = mℤ` and `F_p = A` for `p > 0` of a `zComplex`:
it is neither `⊥` nor `⊤` in filtration degree `0`. -/
def scaledFiltration (c : ℤ → ℤ) (hc : ∀ j, c j = 0 ∨ c (j + 1) = 0) (m : ℤ) :
    (zComplex c hc).Filtration where
  piece p _ := if p < 0 then ⊥ else if p = 0 then Ideal.span {m} else ⊤
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | (exfalso; omega)
  map_d p i j x hx := by
    have e : ((zComplex c hc).d i j).hom x = x * ((zComplex c hc).d i j).hom 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [e]
    split_ifs at hx ⊢ with h1 h2
    · rw [Submodule.mem_bot] at hx ⊢
      rw [hx, zero_mul]
    · exact Ideal.mul_mem_right _ _ hx
    · exact Submodule.mem_top

/-- The graded abelian group `n ↦ ℤ/|n|`. -/
abbrev zmodGraded : GradedObject ℤ (ModuleCat.{0} ℤ) :=
  fun n => ModuleCat.of ℤ (ZMod n.natAbs)

/-- The cyclic model of `flat`: one infinite cyclic summand in each degree, represented by `1`. -/
def flatModel : flat.CyclicModel where
  ι _ := Unit
  finite _ := inferInstance
  ord _ _ := 0
  cycle _ _ := (1 : ℤ)
  chain _ _ := (0 : ℤ)
  cycle_mem n _ := by simp [HomologicalComplex.cycleSubmodule]
  d_chain n _ := by simp
  span n z _ := ⟨Finsupp.single () z, by
    have hB : flat.boundarySubmodule n = ⊥ := by
      simp [HomologicalComplex.boundarySubmodule]
    rw [hB, Submodule.mem_bot, Finsupp.linearCombination_single, sub_eq_zero]
    exact (mul_one (z : ℤ)).symm⟩
  indep n a ha i := by
    have hB : flat.boundarySubmodule n = ⊥ := by
      simp [HomologicalComplex.boundarySubmodule]
    rw [hB, Submodule.mem_bot, Finsupp.linearCombination_unique] at ha
    have h0 : a () = 0 := (mul_one (a ())).symm.trans ha
    exact zero_dvd_iff.mpr h0

/-- The degree-`0` summand of `flatModel`. -/
def flatIdx : Σ n, flatModel.ι n := ⟨0, by exact ()⟩

/-- The cyclic model of `twoDisk` (`H_0 = ℤ/2`, `H_1 = 0`, `H_n = ℤ` otherwise): no summand in
degree `1`, the order-`2` summand `ξ = 1`, `η = 1` in degree `0`, and an infinite cyclic summand
`ξ = 1` in every other degree. -/
def twoDiskModel : twoDisk.CyclicModel where
  ι n := {_u : Unit // n ≠ 1}
  finite _ := inferInstance
  ord n _ := if n = 0 then 2 else 0
  cycle _ _ := (1 : ℤ)
  chain n _ := if n = 0 then (1 : ℤ) else 0
  cycle_mem n i := by
    have h1 : n - 1 ≠ 0 := by have := i.2; omega
    simp [HomologicalComplex.cycleSubmodule, h1]
  d_chain n _ := by by_cases h : n = 0 <;> simp [h]
  span n z hz := by
    by_cases h1 : n = 1
    · subst h1
      have hz0 : (z : ℤ) = 0 := by simpa [HomologicalComplex.cycleSubmodule] using hz
      exact ⟨0, by simp [hz0]⟩
    · refine ⟨Finsupp.single ⟨(), h1⟩ z, ?_⟩
      rw [Finsupp.linearCombination_single]
      have hz1 : z - z • ((1 : ℤ) : twoDisk.X n) = 0 := by
        rw [smul_eq_mul, mul_one, sub_self]
      rw [hz1]
      exact zero_mem _
  indep n a ha i := by
    have : Unique {_u : Unit // n ≠ 1} := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Finsupp.linearCombination_unique] at ha
    obtain ⟨y, hy⟩ := ha
    have hi : i = default := Subsingleton.elim _ _
    subst hi
    by_cases h0 : n = 0
    · subst h0
      simp only [if_true]
      exact ⟨y, by simpa [mul_comm] using hy.symm⟩
    · have hy0 : a default = 0 := by simpa [h0] using hy.symm
      simp [h0, hy0]

/-- The degree-`0` (order-`2`) summand of `twoDiskModel`. -/
def twoDiskIdx : Σ n, twoDiskModel.ι n := ⟨0, ⟨(), by decide⟩⟩

/-- `ξ = 1 ∈ twoDisk_0` is a cycle. -/
theorem one_mem_cycles_twoDisk : ((1 : ℤ) : twoDisk.X 0) ∈ twoDisk.cycleSubmodule 0 := by
  simp [HomologicalComplex.cycleSubmodule]

/-- `∂(1) = 2 • 1` in `twoDisk`. -/
theorem d_one_twoDisk : (twoDisk.d (0 + 1) 0).hom ((1 : ℤ) : twoDisk.X (0 + 1)) =
    2 • ((1 : ℤ) : twoDisk.X 0) := by
  simp

/-- The family `-1` on `K_0`, `1` elsewhere is a degree-`1` chain mapping `disk1 → disk2` (the
sign `(-1)^1` is exercised); the witness is a structure literal. -/
theorem degreeHom_signedShift : ∃ f : disk1.DegreeHom disk2 1,
    f.v 0 1 rfl = -𝟙 (ModuleCat.of ℤ ℤ) ∧ f.v 1 2 rfl = 𝟙 (ModuleCat.of ℤ ℤ) :=
  ⟨{ v := fun p _ _ => (if p = 0 then -1 else 1 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)
     comm := fun p q p' q' h h' => signedShift.comm p q p' q' h h' }, by simp, by simp⟩

/-- The family with both components `1` is NOT a degree-`1` chain mapping `disk1 → disk2`. -/
theorem not_degreeHom_unsigned : ¬ ∃ f : disk1.DegreeHom disk2 1,
    f.v 0 1 rfl = 𝟙 (ModuleCat.of ℤ ℤ) ∧ f.v 1 2 rfl = 𝟙 (ModuleCat.of ℤ ℤ) := by
  rintro ⟨f, h0, h1⟩
  have e := f.comm 1 2 0 1 rfl rfl
  rw [h0, h1] at e
  have e' := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℤ)) e
  simp [Int.negOnePow_one, Units.smul_def] at e'

/-- The identity is a chain mapping of degree `0` (no sign in degree `0`); the witness is a
structure literal. -/
theorem degreeHom_zero_id : ∃ f : disk1.DegreeHom disk1 0,
    ∀ p, f.v p p (add_zero p) = 𝟙 (ModuleCat.of ℤ ℤ) :=
  ⟨{ v := fun _ _ _ => 𝟙 (ModuleCat.of ℤ ℤ)
     comm := fun p q p' q' h h' => by subst h h'; simp }, fun _ => rfl⟩

/-- The zero family is a degree-`1` chain mapping `disk1 → disk2`; the witness is a structure
literal. -/
theorem degreeHom_zero : ∃ f : disk1.DegreeHom disk2 1, ∀ p q h, f.v p q h = 0 :=
  ⟨{ v := fun _ _ _ => 0
     comm := fun _ _ _ _ _ _ => by simp }, fun _ _ _ => rfl⟩

/-- `toHom` of the identity of `flat` is the identity in degree `3`. -/
theorem toHom_flatId_f : flatId.toHom.f 3 = 𝟙 (ModuleCat.of ℤ ℤ) := by
  simp [DegreeHom.toHom, flatId, zDegreeHom]

/-- In degree `0`, the map `f_*` on homology is Mathlib's homology map of the chain map
`f.toHom`, i.e. `ShortComplex.homologyMap` of its short-complex morphism in degree `p`. -/
theorem homologyMap_eq_shortComplex_homologyMap {V : Type*} [Category V] [Preadditive V]
    [CategoryWithHomology V] {K L : ChainComplex V ℤ} (f : K.DegreeHom L 0) (p : ℤ) :
    f.homologyMap p p (add_zero p) =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor V _ p).map f.toHom) := by
  have key : ∀ (a b : ℤ) (e : a = b) (h₁ : b + 0 = b) (h₂ : a + 0 = a),
      (K.XIsoOfEq e).hom ≫ f.v b b h₁ ≫ (L.XIsoOfEq e).inv = f.v a a h₂ := by
    rintro a _ rfl h₁ h₂
    simp
  rw [DegreeHom.homologyMap]
  congr 1
  ext
  · simp only [DegreeHom.toHom]
    simp
    exact key _ _ _ _ _
  · simp [DegreeHom.toHom]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · simp only [DegreeHom.toHom]
    simp
    exact key _ _ _ _ _

/-- `f_*` of the identity of `flat` is the identity of `H_0(flat) = ℤ`. -/
theorem homologyMap_flatId : flatId.homologyMap 0 0 rfl = 𝟙 (flat.homology 0) := by
  have h : flatId.toHom = 𝟙 flat := by
    ext p
    simp [DegreeHom.toHom, flatId, zDegreeHom]
  rw [homologyMap_eq_shortComplex_homologyMap, h]
  exact HomologicalComplex.homologyMap_id flat 0

/-- In every degree `n`, `f_*[z] = [f z]`: the class of a cycle `z ∈ Z_p(K)` goes to the class of
the cycle `f_p z ∈ Z_q(L)`, with no sign. This separates `f_*` from `(-1)ⁿ f_*` for odd `n`. -/
theorem homologyπ_comp_homologyMap {V : Type*} [Category V] [Preadditive V]
    [CategoryWithHomology V] {K L : ChainComplex V ℤ} {n : ℤ} (f : K.DegreeHom L n)
    (p q : ℤ) (h : p + n = q) :
    K.homologyπ p ≫ f.homologyMap p q h =
      L.liftCycles (K.iCycles p ≫ f.v p q h) (q - 1) (by simp) (by
        rw [Category.assoc, f.comm p q (p - 1) (q - 1) h (by omega), Linear.comp_units_smul,
          HomologicalComplex.iCycles_d_assoc, zero_comp, smul_zero]) ≫ L.homologyπ q := by
  rw [DegreeHom.homologyMap]
  erw [ShortComplex.homologyπ_naturality]
  congr 1
  apply (cancel_mono (L.iCycles q)).mp
  erw [ShortComplex.cyclesMap_i, HomologicalComplex.liftCycles_i]
  simp
  exact congrArg (K.iCycles p ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))

section Cone

variable {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
  {K L : ChainComplex V ℤ} {n : ℤ}

/-- The inclusion `L → K^f` is `b ↦ (0, b)`: the first map of `0 → L → K^f → K → 0`. -/
theorem mappingCone_inr (f : K.DegreeHom L n) (i : ℤ) :
    (DegreeHom.mappingCone.inr f).f i = biprod.inr :=
  rfl

/-- The projection `K^f → K`, `(a, b) ↦ a`, satisfies `∂ ∘ p = (-1)^{n+1} p ∘ ∂^f`: it is a
chain mapping of degree `-(n+1)`, the second map of `0 → L → K^f → K → 0`. -/
theorem mappingCone_d_fst (f : K.DegreeHom L n) (j : ℤ) :
    f.mappingCone.d (j + 1) j ≫ biprod.fst = (n + 1).negOnePow •
      ((biprod.fst : K.X (j + 1 - n - 1) ⊞ L.X (j + 1) ⟶ _) ≫
        K.d (j + 1 - n - 1) (j - n - 1)) := by
  apply biprod.hom_ext' <;> simp [DegreeHom.mappingCone]

/-- `0 → L → K^f → K`: the inclusion followed by the projection is zero. -/
theorem mappingCone_inr_fst (f : K.DegreeHom L n) (i q : ℤ) (h : i + -(n + 1) = q) :
    (DegreeHom.mappingCone.inr f).f i ≫ (DegreeHom.mappingCone.fst f).v i q h = 0 := by
  simp only [DegreeHom.mappingCone.inr, DegreeHom.mappingCone.fst]
  erw [biprod.inr_fst_assoc, zero_comp]

/-- Degenerate case: the cone of a map out of the zero complex is `L` degreewise, the inclusion
`L_i → K^f_i` being an isomorphism. -/
theorem isIso_mappingCone_inr_f_of_isZero (f : K.DegreeHom L n) (hK : ∀ i, IsZero (K.X i))
    (i : ℤ) : IsIso ((DegreeHom.mappingCone.inr f).f i) := by
  refine ⟨⟨biprod.snd, by erw [mappingCone_inr, biprod.inr_snd], ?_⟩⟩
  have h0 : (biprod.fst : K.X (i - n - 1) ⊞ L.X i ⟶ _) = 0 := (hK _).eq_of_tgt _ _
  show biprod.snd ≫ biprod.inr = 𝟙 (K.X (i - n - 1) ⊞ L.X i)
  rw [← biprod.total, h0, zero_comp, zero_add]

/-- The cone of the identity of `flat` has `∂(a, 0) = (0, a)`: its `K → L` block is `f = 1`. -/
theorem mappingCone_id_inl_d_snd (j : ℤ) :
    biprod.inl ≫ flatId.mappingCone.d (j + 1) j ≫ biprod.snd = 𝟙 (ModuleCat.of ℤ ℤ) := by
  simp [DegreeHom.mappingCone, flatId, zDegreeHom]

end Cone

/-- In the cone of the identity of `flat`, `inr` in degree `0` followed by the `L`-projection is
the identity of `ℤ`. -/
theorem mappingCone_inr_flatId :
    (DegreeHom.mappingCone.inr flatId).f 0 ≫ biprod.snd = 𝟙 (ModuleCat.of ℤ ℤ) := by
  erw [mappingCone_inr, biprod.inr_snd]

/-- In the cone of the identity of `flat`, `fst : K^f_0 → K_{-1}` restricted to the `K`-summand
is the identity of `ℤ`. -/
theorem mappingCone_fst_flatId :
    biprod.inl ≫ (DegreeHom.mappingCone.fst flatId).v 0 (-1) (by norm_num) =
      𝟙 (ModuleCat.of ℤ ℤ) := by
  simp [DegreeHom.mappingCone.fst]
  erw [Category.comp_id, biprod.inl_fst]

/-- `(ΣN)_3 = N_2`: for `N_n = ℤ/|n|`, `(ΣN)_3` has `2` elements. -/
theorem card_suspension_zmodGraded :
    Nat.card ((GradedObject.suspension (ModuleCat.{0} ℤ)).obj zmodGraded 3) = 2 :=
  Nat.card_zmod 2

/-- `ΣN` is Mathlib's shift of graded objects by `-1` (with shift step `1`). -/
theorem suspension_obj_eq_shift {C : Type*} [Category C] (N : GradedObject ℤ C) :
    (GradedObject.suspension C).obj N =
      (shiftFunctor (GradedObjectWithShift (1 : ℤ) C) (-1 : ℤ)).obj N :=
  rfl

/-- Degenerate case: for `N` concentrated in degree `0`, `(ΣN)_0` is zero and `(ΣN)_1 ≅ N_0`. -/
theorem suspension_concentrated_zero {C : Type*} [Category C] (N : GradedObject ℤ C)
    (hN : ∀ n, n ≠ 0 → IsZero (N n)) :
    IsZero ((GradedObject.suspension C).obj N 0) ∧
      Nonempty ((GradedObject.suspension C).obj N 1 ≅ N 0) :=
  ⟨hN _ (by decide), ⟨eqToIso (congrArg N (by decide))⟩⟩

/-- `F_pB ⊆ F_pZ` inside `A_n`, for every filtration of every complex. -/
theorem boundaryFiltration_le_cycleFiltration {R : Type u} [CommRing R]
    {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration) (p n : ℤ) :
    (F.boundaryFiltration.piece p n).map (A.boundarySubmodule n).subtype ≤
      (F.cycleFiltration.piece p n).map (A.cycleSubmodule n).subtype := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := x.2
  have hz : (x : A.X n) ∈ A.cycleSubmodule n := by
    show (A.d n _).hom x = 0
    rw [← hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
    rfl
  exact ⟨⟨x, hz⟩, hx, rfl⟩

/-- With zero differential, the step filtration gives `F_{-1}Z_0 = 0` and `F_0Z_0 = Z_0`. -/
theorem cycleFiltration_step :
    (stepFiltration _ _ : flat.Filtration).cycleFiltration.piece (-1) 0 = ⊥ ∧
      (stepFiltration _ _ : flat.Filtration).cycleFiltration.piece 0 0 = ⊤ := by
  constructor <;> simp [Filtration.cycleFiltration, stepFiltration]

/-- For the filtration `F_0 = 4ℤ` of `twoDisk`, `F_0Z_0 = 4ℤ ⊊ Z_0 = ℤ`. -/
theorem cycleFiltration_scaled (z : twoDisk.cycleSubmodule 0) :
    z ∈ (scaledFiltration _ _ 4 : twoDisk.Filtration).cycleFiltration.piece 0 0 ↔
      (4 : ℤ) ∣ (z : ℤ) := by
  simp [Filtration.cycleFiltration, scaledFiltration, Ideal.mem_span_singleton]

/-- For `∂_1 = 2`, `B_0 = 2ℤ ≠ 0`; the step filtration gives `F_{-1}B_0 = 0` and `F_0B_0 = B_0`. -/
theorem boundaryFiltration_step :
    (stepFiltration _ _ : twoDisk.Filtration).boundaryFiltration.piece (-1) 0 = ⊥ ∧
      (stepFiltration _ _ : twoDisk.Filtration).boundaryFiltration.piece 0 0 = ⊤ := by
  constructor <;> simp [Filtration.boundaryFiltration, stepFiltration]

/-- For the filtration `F_0 = 4ℤ` of `twoDisk`, `F_0B_0 = B_0 ∩ 4ℤ`, strictly between `0` and
`B_0 = 2ℤ`. -/
theorem boundaryFiltration_scaled (z : twoDisk.boundarySubmodule 0) :
    z ∈ (scaledFiltration _ _ 4 : twoDisk.Filtration).boundaryFiltration.piece 0 0 ↔
      (4 : ℤ) ∣ (z : ℤ) := by
  simp [Filtration.boundaryFiltration, scaledFiltration, Ideal.mem_span_singleton]

/-- `M(g)` for `g` of order `3` in degree `5`: `∂ : ℤ → ℤ` from degree `6` to `5` is `3`. -/
theorem cyclicCell_five_three_d :
    (cyclicCell 5 3).d 6 5 =
      (HomologicalComplex.doubleXIso₀ ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
          (rfl : (ComplexShape.down ℤ).Rel 6 5)).hom ≫ ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        (HomologicalComplex.doubleXIso₁ ((3 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
          (rfl : (ComplexShape.down ℤ).Rel 6 5) (by decide)).inv :=
  HomologicalComplex.double_d _ _ _

/-- An infinite-order generator in degree `5` gives nothing in degree `6`. -/
theorem isZero_cyclicCell_zero_X : IsZero ((cyclicCell 5 0).X 6) :=
  (isZero_zero (ModuleCat.{0} ℤ)).of_iso (HomologicalComplex.doubleXIso₀
    (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ) (rfl : (ComplexShape.down ℤ).Rel 6 5))

/-- `C(ℤ/4)`: `∂ : ℤ → ℤ` from degree `1` to degree `0` is multiplication by `4`. -/
theorem cyclicResolution_four_d :
    (cyclicResolution 4).d 1 0 =
      (HomologicalComplex.doubleXIso₀ ((4 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
          (rfl : (ComplexShape.down ℤ).Rel 1 0)).hom ≫ ((4 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        (HomologicalComplex.doubleXIso₁ ((4 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
          (rfl : (ComplexShape.down ℤ).Rel 1 0) (by decide)).inv :=
  HomologicalComplex.double_d _ _ _

/-- `C(ℤ/4)` vanishes in degree `2`. -/
theorem isZero_cyclicResolution_X_two : IsZero ((cyclicResolution 4).X 2) :=
  HomologicalComplex.isZero_double_X ((4 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    (rfl : (ComplexShape.down ℤ).Rel 1 0) 2 (by decide) (by decide)

/-- `C(ℤ)` is `ℤ` concentrated in degree `0`: it vanishes in degree `1`. -/
theorem isZero_cyclicResolution_zero_X_one : IsZero ((cyclicResolution 0).X 1) :=
  (isZero_zero (ModuleCat.{0} ℤ)).of_iso (HomologicalComplex.doubleXIso₀
    (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ) (rfl : (ComplexShape.down ℤ).Rel 1 0))

/-- The cell map `M(g) → twoDisk` for `g = [1]` of order `2`, `η = 1`, sends the degree-`1`
generator to `η = 1`. -/
theorem cyclicCell_desc_twoDisk :
    (HomologicalComplex.doubleXIso₀ (((1 + 1 : ℕ) : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
        (rfl : (ComplexShape.down ℤ).Rel (0 + 1) 0)).inv ≫
      (cyclicCell.desc (C := twoDisk) 0 (1 + 1) 1 1 one_mem_cycles_twoDisk
        d_one_twoDisk).f (0 + 1) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (twoDisk.X (0 + 1)) (1 : ℤ)) := by
  rw [cyclicCell.desc, HomologicalComplex.mkHomFromDouble_f₀, Iso.inv_hom_id_assoc]

/-- In any cyclic model of `flat`, no summand has order `2`: `H_n(flat) = ℤ` is torsion-free. -/
theorem ord_ne_two_of_flat (M : flat.CyclicModel) (n : ℤ) (i : M.ι n) : M.ord n i ≠ 2 := by
  intro h2
  have hd := M.d_chain n i
  have h0 : (flat.d (n + 1) n).hom (M.chain n i) = 0 := by simp
  rw [h2, h0] at hd
  have key : ∀ z : ℤ, z + z = 0 → z = 0 := fun z hz => by omega
  have hξ : M.cycle n i = 0 := key _ (by rw [← two_nsmul]; exact hd.symm)
  have hl := M.indep n (Finsupp.single i 1) (by
    rw [Finsupp.linearCombination_single, hξ, smul_zero]
    exact zero_mem _)
  have := hl i
  rw [h2, Finsupp.single_eq_same] at this
  omega

/-- In any cyclic model of `twoDisk`, every summand in degree `1` is trivial (order `1`):
`H_1(twoDisk) = 0`, so its representing cycle is `0`. -/
theorem ord_eq_one_of_twoDisk (M : twoDisk.CyclicModel) (i : M.ι 1) : M.ord 1 i = 1 := by
  have hz := M.cycle_mem 1 i
  have hξ : M.cycle 1 i = 0 := by simpa [HomologicalComplex.cycleSubmodule] using hz
  have hl := M.indep 1 (Finsupp.single i 1) (by
    rw [Finsupp.linearCombination_single, hξ, smul_zero]
    exact zero_mem _)
  have h := hl i
  rw [Finsupp.single_eq_same] at h
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)

/-- `σ` on the degree-`0` summand of `flatModel` sends the generator to the cycle `1`. -/
theorem flatModel_map_f :
    (HomologicalComplex.doubleXIso₁ (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ)
        (show (ComplexShape.down ℤ).Rel (0 + 1) 0 from rfl)
        (show (0 + 1 : ℤ) ≠ 0 by decide)).inv ≫
      (Sigma.ι (fun x : Σ n, flatModel.ι n => cyclicCell x.1 (flatModel.ord x.1 x.2)) flatIdx ≫
        flatModel.map).f 0 =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (flat.X 0) (1 : ℤ)) := by
  rw [CyclicModel.map, Sigma.ι_desc]
  erw [HomologicalComplex.mkHomFromDouble_f₁, Iso.inv_hom_id_assoc]
  all_goals first | rfl | (intro k _; simp)

/-- `σ` is Mathlib's `Sigma.desc` of the cell maps. -/
theorem flatModel_map_eq_sigmaDesc : flatModel.map = Sigma.desc fun x : Σ n, flatModel.ι n =>
    cyclicCell.desc x.1 0 (1 : ℤ) (0 : ℤ) (flatModel.cycle_mem x.1 x.2)
      (flatModel.d_chain x.1 x.2) :=
  rfl

/-- The minimal complex of `flatModel` is nonzero in degree `0`. -/
theorem not_isZero_flatModel_complex : ¬ IsZero (flatModel.complex.X 0) := by
  intro h
  have e := flatModel_map_f
  rw [HomologicalComplex.comp_f, h.eq_of_tgt ((Sigma.ι (fun x : Σ n, flatModel.ι n =>
    cyclicCell x.1 (flatModel.ord x.1 x.2)) flatIdx).f 0) 0] at e
  have e' := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℤ)) e
  have e'' : (0 : ℤ) = 1 * 1 := (map_zero (flatModel.map.f 0).hom).symm.trans e'
  omega

/-- `σ` on the order-`2` summand of `twoDiskModel` sends the degree-`1` generator to `η = 1`. -/
theorem twoDiskModel_map_f :
    (HomologicalComplex.doubleXIso₀ (((1 + 1 : ℕ) : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
        (rfl : (ComplexShape.down ℤ).Rel (0 + 1) 0)).inv ≫
      (Sigma.ι (fun x : Σ n, twoDiskModel.ι n => cyclicCell x.1 (twoDiskModel.ord x.1 x.2))
        twoDiskIdx ≫ twoDiskModel.map).f (0 + 1) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (twoDisk.X (0 + 1)) (1 : ℤ)) := by
  rw [CyclicModel.map, Sigma.ι_desc]
  exact cyclicCell_desc_twoDisk

/-- The minimal complex of `twoDiskModel` is nonzero in degree `1`: the order-`2` cell
`ℤ --2--> ℤ` contributes `ℤ` there, although `H_1(twoDisk) = 0`. -/
theorem not_isZero_twoDiskModel_complex_X_one : ¬ IsZero (twoDiskModel.complex.X 1) := by
  intro h
  have e := twoDiskModel_map_f
  rw [HomologicalComplex.comp_f, h.eq_of_tgt ((Sigma.ι (fun x : Σ n, twoDiskModel.ι n =>
    cyclicCell x.1 (twoDiskModel.ord x.1 x.2)) twoDiskIdx).f (0 + 1)) 0] at e
  have e' := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℤ)) e
  have e'' : (0 : ℤ) = 1 * 1 := (map_zero (twoDiskModel.map.f (0 + 1)).hom).symm.trans e'
  omega

end ChainComplex
