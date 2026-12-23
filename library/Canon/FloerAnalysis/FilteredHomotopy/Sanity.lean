/-
Tests for filtered chain homotopy equivalence over a polynomial ring.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.Grid.FilteredGraded
import Canon.Lemmas.Grid.FilteredQuasiIso
import Canon.Models.FloerAnalysis.FreeFilteredComplex

namespace FloerAnalysis.FilteredHomotopySanity

open HeegaardFloer HeegaardFloer.LinkComplexSanity FloerAnalysis.FreeComplexModel

universe u v w

section Laws

variable {k : Type u} [CommRing k] {σ ι : Type w} {g : σ → ι → ℚ} {A B C : Type v}
  [AddCommGroup A] [Module (MvPolynomial σ k) A] [AddCommGroup B] [Module (MvPolynomial σ k) B]
  [AddCommGroup C] [Module (MvPolynomial σ k) C]
  {gA : ℤ → AddSubgroup A} {lA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gB : ℤ → AddSubgroup B}
  {lB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
  {gC : ℤ → AddSubgroup C} {lC : (ι → ℚ) → Submodule (MvPolynomial σ k) C}
  {dC : C →ₗ[MvPolynomial σ k] C}

/-- Every filtered complex is equivalent to itself, and only filtered complexes are: the relation
carries the laws of both sides. -/
theorem refl_iff : FilteredHomotopyEquivalent g gA lA dA gA lA dA ↔
    Grid.IsFilteredComplex g gA lA dA := by
  refine ⟨fun h => h.1, fun h => ⟨h, h, LinearMap.id, LinearMap.id, 0, 0, ?_⟩⟩
  simp [zero_mem]

/-- The relation is symmetric. -/
theorem symm (h : FilteredHomotopyEquivalent g gA lA dA gB lB dB) :
    FilteredHomotopyEquivalent g gB lB dB gA lA dA := by
  obtain ⟨hA, hB, f, f', K, K', p1, p2, p3, p4, q1, q2, q3, q4, c1, c2, e1, e2⟩ := h
  exact ⟨hB, hA, f', f, K', K, p2, p1, p4, p3, q2, q1, q4, q3, c2, c1, e2, e1⟩

/-- The relation is transitive. -/
theorem trans (h₁ : FilteredHomotopyEquivalent g gA lA dA gB lB dB)
    (h₂ : FilteredHomotopyEquivalent g gB lB dB gC lC dC) :
    FilteredHomotopyEquivalent g gA lA dA gC lC dC := by
  obtain ⟨hA, -, f, f', K, K', p1, p2, p3, p4, q1, q2, q3, q4, c1, c2, e1, e2⟩ := h₁
  obtain ⟨-, hC, g₁, g₂, L, L', r1, r2, r3, r4, s1, s2, s3, s4, d1, d2, f1, f2⟩ := h₂
  refine ⟨hA, hC, g₁ ∘ₗ f, f' ∘ₗ g₂, K + f' ∘ₗ L ∘ₗ f, L' + g₁ ∘ₗ K' ∘ₗ g₂,
    fun e a ha => r1 e _ (p1 e a ha), fun e c hc => p2 e _ (r2 e c hc),
    fun e a ha => ?_, fun e c hc => ?_,
    fun s a ha => s1 s _ (q1 s a ha), fun s c hc => q2 s _ (s2 s c hc),
    fun s a ha => ?_, fun s c hc => ?_, ?_, ?_, ?_, ?_⟩
  · exact add_mem (p3 e a ha) (p2 _ _ (r3 e _ (p1 e a ha)))
  · exact add_mem (r4 e c hc) (r1 _ _ (p4 e _ (r2 e c hc)))
  · exact add_mem (q3 s a ha) (q2 _ _ (s3 s _ (q1 s a ha)))
  · exact add_mem (s4 s c hc) (s1 _ _ (q4 s _ (s2 s c hc)))
  · rw [LinearMap.comp_assoc, c1, ← LinearMap.comp_assoc, d1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, d2, ← LinearMap.comp_assoc, c2, LinearMap.comp_assoc]
  · ext a
    have k1 := LinearMap.congr_fun e1 a
    have k2 := congrArg f' (LinearMap.congr_fun f1 (f a))
    have k3 := LinearMap.congr_fun c1 a
    have k4 := LinearMap.congr_fun c2 (L (f a))
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_add, map_sub] at k1 k2 k3 k4 ⊢
    rw [k3, ← k4]
    rw [eq_sub_iff_add_eq] at k1 k2 ⊢
    rw [← k2, ← k1]
    abel
  · ext c
    have k1 := LinearMap.congr_fun f2 c
    have k2 := congrArg g₁ (LinearMap.congr_fun e2 (g₂ c))
    have k3 := LinearMap.congr_fun d2 c
    have k4 := LinearMap.congr_fun d1 (K' (g₂ c))
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_add, map_sub] at k1 k2 k3 k4 ⊢
    rw [k3, ← k4]
    rw [eq_sub_iff_add_eq] at k1 k2 ⊢
    rw [← k2, ← k1]
    abel

/-- Equivalent complexes are quasi-isomorphic as filtered complexes. -/
theorem filteredQuasiIsomorphic (h : FilteredHomotopyEquivalent g gA lA dA gB lB dB) :
    Grid.FilteredQuasiIsomorphic g gA lA dA gB lB dB := by
  obtain ⟨hA, -, f, f', K, K', p1, -, -, -, q1, q2, q3, q4, c1, c2, e1, e2⟩ := h
  exact Grid.filteredQuasiIsomorphic_of_homotopyEquiv hA f f' K K' p1 q1
    (fun a => LinearMap.congr_fun c1 a) q2 (fun b => LinearMap.congr_fun c2 b) q3 q4
    (fun a => LinearMap.congr_fun e1 a) (fun b => LinearMap.congr_fun e2 b)

end Laws

/-- Over the field with two elements, forgetting the variables leaves a filtered chain complex. -/
theorem gridConcordance_isComplex {σ ι : Type w} {g : σ → ι → ℚ} {A : Type v}
    [AddCommGroup A] [Module (ZMod 2) A] [Module (MvPolynomial σ (ZMod 2)) A]
    [IsScalarTower (ZMod 2) (MvPolynomial σ (ZMod 2)) A]
    {gA : ℤ → AddSubgroup A} {lA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
    {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} (h : Grid.IsFilteredComplex g gA lA dA) :
    GridConcordance.FilteredHomotopyEquivalent.IsComplex
      (fun e => AddSubgroup.toZModSubmodule 2 (gA e)) (fun s => (lA s).restrictScalars (ZMod 2))
      (dA.restrictScalars (ZMod 2)) := by
  refine ⟨GradedModule.isInternal_of_coe_eq (fun _ => rfl) h.grade_isInternal,
    fun s t hst => (Submodule.restrictScalars_le (ZMod 2) ..).2 (h.level_mono s t hst), ?_,
    fun s a ha => ?_, fun s a ha => h.d_mem_level s a ha, fun e a ha => h.d_mem_grade e a ha,
    LinearMap.ext fun a => (LinearMap.congr_fun h.d_comp_d a :)⟩
  · obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    exact ⟨s₀, fun s hs => (Submodule.restrictScalars_eq_top_iff (ZMod 2) _ _).2 (hs₀ s hs)⟩
  · have hle : (lA s).toAddSubgroup ≤ (⨆ e, (lA s).restrictScalars (ZMod 2) ⊓
        AddSubgroup.toZModSubmodule 2 (gA e)).toAddSubgroup :=
      (h.level_le_iSup_inf_grade s).trans (iSup_le fun e b hb =>
        Submodule.mem_iSup_of_mem e ⟨hb.1, hb.2⟩)
    exact hle ha

/-- Over the field with two elements, forgetting the variables turns an equivalence into a
filtered chain homotopy equivalence of graded filtered vector spaces. -/
theorem gridConcordance_filteredHomotopyEquivalent {σ ι : Type w} {g : σ → ι → ℚ} {A B : Type v}
    [AddCommGroup A] [Module (ZMod 2) A] [Module (MvPolynomial σ (ZMod 2)) A]
    [IsScalarTower (ZMod 2) (MvPolynomial σ (ZMod 2)) A]
    [AddCommGroup B] [Module (ZMod 2) B] [Module (MvPolynomial σ (ZMod 2)) B]
    [IsScalarTower (ZMod 2) (MvPolynomial σ (ZMod 2)) B]
    {gA : ℤ → AddSubgroup A} {lA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
    {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} {gB : ℤ → AddSubgroup B}
    {lB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
    {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B}
    (h : FilteredHomotopyEquivalent g gA lA dA gB lB dB) :
    GridConcordance.FilteredHomotopyEquivalent
      (fun e => AddSubgroup.toZModSubmodule 2 (gA e)) (fun s => (lA s).restrictScalars (ZMod 2))
      (dA.restrictScalars (ZMod 2))
      (fun e => AddSubgroup.toZModSubmodule 2 (gB e)) (fun s => (lB s).restrictScalars (ZMod 2))
      (dB.restrictScalars (ZMod 2)) := by
  obtain ⟨hA, hB, φ, ψ, H, H', p1, p2, p3, p4, q1, q2, q3, q4, c1, c2, e1, e2⟩ := h
  exact ⟨gridConcordance_isComplex hA, gridConcordance_isComplex hB, φ.restrictScalars _, ψ.restrictScalars _, H.restrictScalars _, H'.restrictScalars _,
    p1, p2, p3, p4, q1, q2, q3, q4,
    LinearMap.ext fun a => (LinearMap.congr_fun c1 a :),
    LinearMap.ext fun a => (LinearMap.congr_fun c2 a :),
    LinearMap.ext fun a => (LinearMap.congr_fun e1 a :),
    LinearMap.ext fun a => (LinearMap.congr_fun e2 a :)⟩

/-- Without variables the polynomial ring is the field, and on filtered complexes the relation is
exactly filtered chain homotopy equivalence of graded filtered vector spaces. -/
theorem iff_gridConcordance_of_isEmpty {σ ι : Type w} [IsEmpty σ] {g : σ → ι → ℚ} {A B : Type v}
    [AddCommGroup A] [Module (ZMod 2) A] [Module (MvPolynomial σ (ZMod 2)) A]
    [IsScalarTower (ZMod 2) (MvPolynomial σ (ZMod 2)) A]
    [AddCommGroup B] [Module (ZMod 2) B] [Module (MvPolynomial σ (ZMod 2)) B]
    [IsScalarTower (ZMod 2) (MvPolynomial σ (ZMod 2)) B]
    {gA : ℤ → AddSubgroup A} {lA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
    {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} {gB : ℤ → AddSubgroup B}
    {lB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
    {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B}
    (hA : Grid.IsFilteredComplex g gA lA dA) (hB : Grid.IsFilteredComplex g gB lB dB) :
    FilteredHomotopyEquivalent g gA lA dA gB lB dB ↔
      GridConcordance.FilteredHomotopyEquivalent
        (fun e => AddSubgroup.toZModSubmodule 2 (gA e)) (fun s => (lA s).restrictScalars (ZMod 2))
        (dA.restrictScalars (ZMod 2))
        (fun e => AddSubgroup.toZModSubmodule 2 (gB e)) (fun s => (lB s).restrictScalars (ZMod 2))
        (dB.restrictScalars (ZMod 2)) := by
  refine ⟨gridConcordance_filteredHomotopyEquivalent, fun h => ?_⟩
  obtain ⟨-, -, f, f', K, K', p1, p2, p3, p4, q1, q2, q3, q4, c1, c2, e1, e2⟩ := h
  have hsurj : Function.Surjective (algebraMap (ZMod 2) (MvPolynomial σ (ZMod 2))) :=
    MvPolynomial.C_surjective σ
  exact ⟨hA, hB, f.extendScalarsOfSurjective hsurj, f'.extendScalarsOfSurjective hsurj,
    K.extendScalarsOfSurjective hsurj, K'.extendScalarsOfSurjective hsurj,
    p1, p2, p3, p4, q1, q2, q3, q4,
    LinearMap.ext fun a => (LinearMap.congr_fun c1 a :),
    LinearMap.ext fun a => (LinearMap.congr_fun c2 a :),
    LinearMap.ext fun a => (LinearMap.congr_fun e1 a :),
    LinearMap.ext fun a => (LinearMap.congr_fun e2 a :)⟩

/-- A complex with two generators joined by an arrow is not equivalent to the same complex one
degree up. -/
theorem not_related_degree_shift (g : Empty → Unit → ℚ) :
    ¬ FilteredHomotopyEquivalent (k := ZMod 2) g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2))))
      (fun e : ℤ => (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2)))) :=
  fun h => Grid.not_filteredQuasiIsomorphic_degree_shift g (filteredQuasiIsomorphic h)

/-- An arrow is not equivalent to the same two generators without it, over the ring without
variables: the maps of an equivalence commute with the differentials. -/
theorem not_twoTerm_related_discrete (g : Empty → Unit → ℚ) :
    ¬ FilteredHomotopyEquivalent (k := ZMod 2) g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2))))
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      (0 : MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2) →ₗ[MvPolynomial Empty (ZMod 2)]
        MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2)) := by
  rintro ⟨-, -, f, f', H, H', -, -, -, -, -, -, -, -, c1, c2, -, e2⟩
  have hf : f (1, 0) = 0 := by simpa using LinearMap.congr_fun c1 (0, 1)
  have h2 : (f' (1, 0)).2 = 0 := by
    have h := congrArg Prod.fst (LinearMap.congr_fun c2 (1, 0))
    simpa using h.symm
  have h3 : f' (1, 0) =
      (f' (1, 0)).1 • ((1, 0) : MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2)) := by
    ext <;> simp [h2]
  have h := LinearMap.congr_fun e2 (1, 0)
  rw [LinearMap.sub_apply, LinearMap.comp_apply f f', h3, map_smul, hf, smul_zero] at h
  simp [Prod.ext_iff] at h

/-- Over the integers the sign of the homotopy matters: an arrow inside one level is equivalent
to the zero complex, by the homotopy against the arrow with coefficient `-1`. -/
theorem arrow_related_punit_int (g : Empty → Unit → ℚ) :
    FilteredHomotopyEquivalent (k := ℤ) g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty ℤ × MvPolynomial Empty ℤ)))
      (fun _ : Unit → ℚ => ⊤)
      ((LinearMap.inl (MvPolynomial Empty ℤ) (MvPolynomial Empty ℤ) (MvPolynomial Empty ℤ)).comp
        (LinearMap.snd (MvPolynomial Empty ℤ) (MvPolynomial Empty ℤ) (MvPolynomial Empty ℤ)))
      (fun _ : ℤ => (⊥ : AddSubgroup PUnit.{1}))
      (fun _ => ⊥) (0 : PUnit.{1} →ₗ[MvPolynomial Empty ℤ] PUnit.{1}) := by
  have h := Grid.isFilteredComplex_two_term (k := ℤ) g 0
  refine ⟨⟨h.weight_nonneg, h.grade_isInternal, h.C_smul_mem_grade, fun i => i.elim,
      fun _ _ _ => le_rfl, fun i => i.elim, ⟨0, fun _ _ => rfl⟩, fun s => ?_, fun _ _ _ => trivial,
      h.d_mem_grade, h.d_comp_d⟩,
    ⟨h.weight_nonneg, ?_, by simp, fun i => i.elim, by simp, fun i => i.elim,
      ⟨0, fun _ _ => Subsingleton.elim _ _⟩, by simp, by simp, by simp, by simp⟩,
    0, 0, LinearMap.prod 0 (-LinearMap.fst _ _ _), 0, by simp, by simp, ?_, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · have hs := h.level_le_iSup_inf_grade (fun _ => 1)
    simpa using hs
  · convert Grid.isInternal_ite_top PUnit.{1} 0 using 2 with e
    exact AddSubgroup.ext fun x => iff_of_true (Subsingleton.elim x 0 ▸ zero_mem _)
      (Subsingleton.elim x 0 ▸ zero_mem _)
  · intro e a ha
    by_cases he : e = 0
    · simp [he, AddSubgroup.mem_prod]
    · have := ha.1
      simp_all [AddSubgroup.mem_prod]
  · ext a <;> simp
  · exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- An arrow that drops the level is not contractible, over the ring without variables. -/
theorem not_twoTerm_related_punit (g : Empty → Unit → ℚ) :
    ¬ FilteredHomotopyEquivalent (k := ZMod 2) g
      (fun e : ℤ => (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2))))
      (fun _ : ℤ => (⊥ : AddSubgroup PUnit.{1}))
      (fun _ => ⊥) (0 : PUnit.{1} →ₗ[MvPolynomial Empty (ZMod 2)] PUnit.{1}) := by
  rintro ⟨-, -, f, f', H, H', -, -, -, -, -, -, q, -, -, -, e, -⟩
  have h := congrArg Prod.fst (LinearMap.congr_fun e (1, 0))
  have hH := Grid.mem_ite_prod_top_bot.1 (q 0 (1, 0) (Grid.mem_ite_prod_top_bot.2 rfl))
  have hf : f' (f (1, 0)) = 0 := by rw [Subsingleton.elim (f (1, 0)) 0, map_zero]
  simp [hf, hH, Prod.mk_zero_zero] at h

section Models

/-- The free module over `F₂[U]` on `G`. -/
abbrev Free (G : Type) : Type := G →₀ MvPolynomial (Fin 1) (ZMod 2)

/-- The weight of the variable: it lowers the one level by one. -/
abbrev weight : Fin 1 → Fin 1 → ℚ := fun i => Pi.single (id i) 1

/-- A constant level, as a family on the one component. -/
abbrev lvl {G : Type} (A : G → ℤ) : G → Fin 1 → ℚ := fun x _ => (A x : ℚ)

/-- The relation for free complexes over `F₂[U]` with Maslov gradings and Alexander levels. -/
abbrev Related {G G' : Type} (M A : G → ℤ) (d : Free G →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Free G)
    (M' A' : G' → ℤ) (d' : Free G' →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Free G') : Prop :=
  FilteredHomotopyEquivalent weight (maslovPiece M) (alexanderLevel id (lvl A)) d
    (maslovPiece M') (alexanderLevel id (lvl A')) d'

/-- The coefficient of `U^j x` can be non-zero only if `U^j x` has the grading and level. -/
theorem coeff_eq_zero {G : Type} {M : G → ℤ} {A : G → ℤ} {e t : ℤ} {c : Free G}
    (hc : c ∈ maslovPiece M e) (hl : c ∈ alexanderLevel id (lvl A) (fun _ => (t : ℚ))) (x : G)
    (h : ∀ j : ℕ, M x - 2 * j = e → t < A x - j) : c x = 0 := by
  classical
  ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hm
  have hm' : m ∈ (c x).support := by simpa using hm
  have h1 := (mem_maslovPiece_iff M e c).1 hc x m hm'
  have h2 := (mem_alexanderLevel_iff id (lvl A) _ c).1 hl x m hm' 0
  simp only [Fin.sum_univ_one] at h1
  rw [Finset.sum_filter, Fin.sum_univ_one, if_pos (id_eq (0 : Fin 1))] at h2
  simp only [lvl] at h2
  have h3 : A x - (m 0 : ℤ) ≤ t := by exact_mod_cast h2
  exact absurd (h (m 0) h1) (not_lt.2 h3)

/-- A generator lies in the level of its grading. -/
theorem single_mem_level {G : Type} (A : G → ℤ) (x : G) :
    (Finsupp.single x 1 : Free G) ∈ alexanderLevel id (lvl A) (fun _ => (A x : ℚ)) :=
  (single_one_mem_alexanderLevel_iff id (lvl A) _ x).2 le_rfl

/-- The tower `F₂[U]` with its generator in grading `0` and level `0`: the complex of the
unknot. -/
theorem isFilteredComplex_tower : Grid.IsFilteredComplex weight
    (maslovPiece (G := Unit) (fun _ => 0)) (alexanderLevel id (lvl fun _ : Unit => 0))
    (0 : Free Unit →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Free Unit) :=
  isFilteredComplex id 0 (fun _ => zero_mem _) (fun _ => zero_mem _) (by simp)

/-- The differential `x ↦ y` on two generators, `x = 0` and `y = 1`. -/
noncomputable def arrow : Free (Fin 2) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Free (Fin 2) :=
  Finsupp.linearCombination _ ![Finsupp.single 1 1, 0]

/-- The arrow is a filtered complex when it lowers the grading by one and raises no level. -/
theorem isFilteredComplex_arrow {A : Fin 2 → ℤ} (hA : A 1 ≤ A 0) : Grid.IsFilteredComplex weight
    (maslovPiece ![1, 0]) (alexanderLevel id (lvl A)) arrow := by
  refine isFilteredComplex id arrow (fun x => ?_) (fun x => ?_) ?_
  · fin_cases x
    · simpa [arrow] using single_one_mem_maslovPiece (l := 1) ![(1 : ℤ), 0] (1 : Fin 2)
    · simp [arrow, zero_mem]
  · fin_cases x
    · have h := single_one_mem_alexanderLevel_iff (l := 1) id (lvl A) (lvl A 0) 1
      simpa [arrow] using h.2 (fun _ => by simpa [lvl] using hA)
    · simp [arrow]
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [arrow]

/-- An arrow inside one level is equivalent to the zero complex. -/
theorem arrow_related_zero : Related ![1, 0] ![0, 0] arrow (G' := Empty) (fun _ => 0) (fun _ => 0)
    0 := by
  refine ⟨isFilteredComplex_arrow le_rfl,
    isFilteredComplex id 0 (fun x => x.elim) (fun x => x.elim) (by simp), 0, 0,
    Finsupp.linearCombination _ ![0, Finsupp.single 0 1], 0, by simp [zero_mem], by simp [zero_mem],
    fun e a ha => ?_, by simp [zero_mem], by simp, by simp, fun s a ha => ?_, by simp, by simp,
    by simp, ?_, ?_⟩
  · refine map_mem_maslovPiece (M := ![(1 : ℤ), 0]) 1 _ (fun x => ?_) ha
    fin_cases x
    · simp [zero_mem]
    · simpa using single_one_mem_maslovPiece (l := 1) ![(1 : ℤ), 0] (0 : Fin 2)
  · refine map_mem_alexanderLevel id _ (fun x => ?_) ha
    fin_cases x
    · simp
    · simpa [lvl] using (single_one_mem_alexanderLevel_iff (l := 1) id (lvl ![(0 : ℤ), 0])
        (lvl ![(0 : ℤ), 0] 1) 0).2 (fun _ => by simp [lvl])
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [arrow] <;>
      rw [← Finsupp.single_neg, CharTwo.neg_eq (1 : MvPolynomial (Fin 1) (ZMod 2))]
  · refine Finsupp.lhom_ext' fun x => x.elim

/-- The zero complex is equivalent to an arrow inside one level. -/
theorem zero_related_arrow :
    Related (G := Empty) (fun _ => 0) (fun _ => 0) 0 ![1, 0] ![0, 0] arrow :=
  symm arrow_related_zero

/-- An arrow that drops the level is not equivalent to the zero complex, though the complex
without its filtration is contractible: a homotopy may not raise the level. -/
theorem not_arrow_drop_related_zero : ¬ Related ![1, 0] ![1, 0] arrow (G' := Empty) (fun _ => 0)
    (fun _ => 0) 0 := by
  rintro ⟨-, -, f, f', K, K', -, -, p3, -, -, -, q3, -, -, -, e1, -⟩
  have hy := LinearMap.congr_fun e1 (Finsupp.single 1 1)
  have hf : f (Finsupp.single 1 1) = 0 := Subsingleton.elim _ _
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    hf, map_zero] at hy
  have hz : K (Finsupp.single 1 1) = 0 := by
    refine Finsupp.ext fun x => coeff_eq_zero (p3 _ _ (single_one_mem_maslovPiece _ 1))
      (q3 _ _ (single_mem_level _ 1)) x fun j hj => ?_
    fin_cases x <;> simp at hj ⊢ <;> omega
  have hd : arrow (Finsupp.single 1 1) = 0 := by simp [arrow]
  rw [hz, hd, map_zero, map_zero, add_zero, zero_sub] at hy
  have := DFunLike.congr_fun hy 1
  simp at this

/-- Two generators joined by an arrow are not equivalent to the same generators without it: the
maps of an equivalence are chain maps. -/
theorem not_arrow_related_discrete : ¬ Related ![1, 0] ![0, 0] arrow ![1, 0] ![0, 0] 0 := by
  intro h
  have h' := trans (symm h) arrow_related_zero
  obtain ⟨-, -, f, f', K, K', -, -, -, -, -, -, -, -, -, -, e1, -⟩ := h'
  have hy := LinearMap.congr_fun e1 (Finsupp.single 1 1)
  have hf : f (Finsupp.single 1 1) = 0 := Subsingleton.elim _ _
  simp [hf] at hy

/-- Towers in different gradings are not equivalent: the maps keep the grading. -/
theorem not_tower_related_shift : ¬ Related (G := Unit) (fun _ => 0) (fun _ => 0) 0
    (G' := Unit) (fun _ => 2) (fun _ => 0) 0 := by
  rintro ⟨-, -, f, f', K, K', -, p2, -, -, -, q2, -, -, -, -, -, e2⟩
  have hz : f' (Finsupp.single () 1) = 0 := by
    refine Finsupp.ext fun x => coeff_eq_zero (p2 _ _ (single_one_mem_maslovPiece _ ()))
      (q2 _ _ (single_mem_level _ ())) x fun j hj => ?_
    omega
  have hy := LinearMap.congr_fun e2 (Finsupp.single () 1)
  simp [hz] at hy

/-- Towers at different levels are not equivalent: the maps raise no level. -/
theorem not_tower_related_level : ¬ Related (G := Unit) (fun _ => 0) (fun _ => 1) 0
    (G' := Unit) (fun _ => 0) (fun _ => 0) 0 := by
  rintro ⟨-, -, f, f', K, K', -, p2, -, -, -, q2, -, -, -, -, -, e2⟩
  have hz : f' (Finsupp.single () 1) = 0 := by
    refine Finsupp.ext fun x => coeff_eq_zero (p2 _ _ (single_one_mem_maslovPiece _ ()))
      (q2 _ _ (single_mem_level _ ())) x fun j hj => ?_
    omega
  have hy := LinearMap.congr_fun e2 (Finsupp.single () 1)
  simp [hz] at hy

/-- The staircase of the right-handed trefoil: `x₁ ↦ U x₀ + x₂`. -/
noncomputable def staircase : Free (Fin 3) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Free (Fin 3) :=
  Finsupp.linearCombination _ ![0, Finsupp.single 0 (MvPolynomial.X 0) + Finsupp.single 2 1, 0]

/-- The staircase is a filtered complex for its gradings `0, -1, -2` and levels `1, 0, -1`. -/
theorem isFilteredComplex_staircase : Grid.IsFilteredComplex weight
    (maslovPiece ![0, -1, -2]) (alexanderLevel id (lvl ![1, 0, -1])) staircase := by
  have hX : (Finsupp.single 0 (MvPolynomial.X 0) : Free (Fin 3)) =
      Finsupp.single 0 (MvPolynomial.monomial (Finsupp.single 0 1) 1) := rfl
  refine isFilteredComplex id staircase (fun x => ?_) (fun x => ?_) ?_
  · fin_cases x <;> simp [staircase, zero_mem]
    refine add_mem ?_ (by simpa using single_one_mem_maslovPiece (l := 1) ![0, -1, -2] 2)
    rw [hX, single_monomial_mem_maslovPiece_iff]
    simp
  · fin_cases x <;> simp [staircase]
    refine add_mem ?_ ?_
    · rw [hX, single_monomial_mem_alexanderLevel_id_iff]
      simp [lvl]
    · rw [single_one_mem_alexanderLevel_iff]
      exact fun _ => by simp [lvl]
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [staircase]

/-- The complexes of the trefoil and of the unknot are not equivalent. -/
theorem not_staircase_related_tower : ¬ Related ![0, -1, -2] ![1, 0, -1] staircase
    (G' := Unit) (fun _ => 0) (fun _ => 0) 0 := by
  rintro ⟨-, -, f, f', K, K', -, p2, -, -, -, q2, -, -, -, -, -, e2⟩
  have hz : f' (Finsupp.single () 1) = 0 := by
    refine Finsupp.ext fun x => coeff_eq_zero (p2 _ _ (single_one_mem_maslovPiece _ ()))
      (q2 _ _ (single_mem_level _ ())) x fun j hj => ?_
    fin_cases x <;> simp at hj ⊢ <;> omega
  have hy := LinearMap.congr_fun e2 (Finsupp.single () 1)
  simp [hz] at hy

/-- A complex of the unknot on three generators: `b ↦ a + U c`. -/
noncomputable def threeUnknot : Free (Fin 3) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] Free (Fin 3) :=
  Finsupp.linearCombination _ ![0, Finsupp.single 0 1 + Finsupp.single 2 (MvPolynomial.X 0), 0]

/-- The complex `b ↦ a + U c`, with homology the tower of `c`, is equivalent to the tower. -/
theorem threeUnknot_related_tower : Related ![-2, -1, 0] ![-1, -1, 0] threeUnknot
    (G' := Unit) (fun _ => 0) (fun _ => 0) 0 := by
  have hX : ∀ {G : Type} (x : G), (Finsupp.single x (MvPolynomial.X 0) : Free G) =
      Finsupp.single x (MvPolynomial.monomial (Finsupp.single 0 1) 1) := fun _ => rfl
  refine ⟨isFilteredComplex id threeUnknot (fun x => ?_) (fun x => ?_) ?_, isFilteredComplex_tower,
    Finsupp.linearCombination _ ![Finsupp.single () (MvPolynomial.X 0), 0, Finsupp.single () 1],
    Finsupp.linearCombination _ fun _ => Finsupp.single 2 1,
    Finsupp.linearCombination _ ![Finsupp.single 1 1, 0, 0], 0,
    fun e a ha => ?_, fun e a ha => ?_, fun e a ha => ?_, by simp [zero_mem],
    fun s a ha => ?_, fun s a ha => ?_, fun s a ha => ?_, by simp, ?_, ?_, ?_, ?_⟩
  · fin_cases x <;> simp [threeUnknot, zero_mem]
    refine add_mem (by simpa using single_one_mem_maslovPiece (l := 1) ![(-2 : ℤ), -1, 0] 0) ?_
    rw [hX, single_monomial_mem_maslovPiece_iff]
    simp
  · fin_cases x <;> simp [threeUnknot]
    refine add_mem ?_ ?_
    · rw [single_one_mem_alexanderLevel_iff]
      exact fun _ => by simp [lvl]
    · rw [hX, single_monomial_mem_alexanderLevel_id_iff]
      simp [lvl]
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [threeUnknot]
  · simpa using map_mem_maslovPiece (M := ![(-2 : ℤ), -1, 0]) (M' := fun _ : Unit => 0) 0 _
      (fun x => by
        fin_cases x <;> simp [zero_mem]
        · rw [hX, single_monomial_mem_maslovPiece_iff]
          simp
        · simpa using single_one_mem_maslovPiece (l := 1) (fun _ : Unit => (0 : ℤ)) ()) ha
  · simpa using map_mem_maslovPiece (M := fun _ : Unit => (0 : ℤ)) (M' := ![(-2 : ℤ), -1, 0]) 0 _
      (fun x => by simpa using single_one_mem_maslovPiece (l := 1) ![(-2 : ℤ), -1, 0] 2) ha
  · refine map_mem_maslovPiece (M := ![(-2 : ℤ), -1, 0]) 1 _ (fun x => ?_) ha
    fin_cases x <;> simp [zero_mem]
    simpa using single_one_mem_maslovPiece (l := 1) ![(-2 : ℤ), -1, 0] 1
  · refine map_mem_alexanderLevel id _ (fun x => ?_) ha
    fin_cases x <;> simp
    · rw [hX, single_monomial_mem_alexanderLevel_id_iff]
      simp [lvl]
    · rw [single_one_mem_alexanderLevel_iff]
      exact fun _ => by simp [lvl]
  · refine map_mem_alexanderLevel id _ (fun x => ?_) ha
    simp only [Finsupp.linearCombination_single, one_smul]
    rw [single_one_mem_alexanderLevel_iff]
    exact fun _ => by simp [lvl]
  · refine map_mem_alexanderLevel id _ (fun x => ?_) ha
    fin_cases x <;> simp
    rw [single_one_mem_alexanderLevel_iff]
    exact fun _ => by simp [lvl]
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [threeUnknot, ZModModule.add_self]
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [threeUnknot]
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [threeUnknot] <;>
      first
      | (rw [sub_eq_add_neg, ← Finsupp.single_neg,
          CharTwo.neg_eq (1 : MvPolynomial (Fin 1) (ZMod 2)), add_comm])
      | (rw [← Finsupp.single_neg, CharTwo.neg_eq (1 : MvPolynomial (Fin 1) (ZMod 2))])
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp

/-- An endomorphism that does not lower the grading is related to nothing, not even itself. -/
theorem not_related_identity : ¬ Related (G := Unit) (fun _ => 0) (fun _ => 0) LinearMap.id
    (G' := Unit) (fun _ => 0) (fun _ => 0) LinearMap.id := by
  rintro ⟨h, -⟩
  have := LinearMap.congr_fun h.d_comp_d (Finsupp.single () 1)
  simp at this

end Models

end FloerAnalysis.FilteredHomotopySanity
