import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleCoordinates
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LiftGeneration

/-!
# The powers of an ample line bundle detect zero sheaves

Finitely many nonvanishing loci of sections of powers of `L`, each a chart, cover the classical
points with values in fields.  On each of them a sheaf whose twists by the powers of `L` have no
sections vanishes, because a power of the section lifts to the derived scheme (`LiftGeneration`).
So it vanishes.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.AmpleCoordinates.braiding_eq_id`: the powers form a commutative
  algebra.
* `DerivedGeometry.PerfectStacks.AmpleCoordinates.isZero_of_sections`: generation.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick
open scoped MonObj ZeroObject

universe t v u r w

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [SymmetricCategory C]

/-- Multiplication by an invertible section is invertible. -/
lemma isIso_mulBy_of_isUnit {P : C} [MonObj P] [IsCommMonObj P] {z : Sections P} (hz : IsUnit z) :
    IsIso (mulBy (show 𝟙_ C ⟶ P from z)) := by
  obtain ⟨z, rfl⟩ := hz
  refine ⟨mulBy (show 𝟙_ C ⟶ P from (↑z⁻¹ : Sections P)), ?_, ?_⟩
  · rw [← mulBy_mul, Units.inv_mul]
    exact mulBy_one
  · rw [← mulBy_mul, Units.mul_inv]
    exact mulBy_one

/-- Multiplication by a sum of sections. -/
lemma mulBy_add {P : C} [MonObj P] (a b : 𝟙_ C ⟶ P) : mulBy (a + b) = mulBy a + mulBy b := by
  simp only [mulBy, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add]

section Twisted

variable {L U V : C} [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) C]
  [∀ Y : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorLeft Y)]
  [∀ Y : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorRight Y)]
  [IsCommMonObj (powerAlgebra.{t} L)] [MonObj U] [IsCommMonObj U] [MonObj V] [IsCommMonObj V]

/-- The section `y * τ ^ e` of the powers of `L` over `U`, for a generator `g` of degree one. -/
noncomputable def twisted (g : 𝟙_ C ⟶ L ⊗ U) (y : Sections U) (e : ℕ) :
    Sections (powerAlgebra.{t} L ⊗ U) :=
  Sections.map (degreeZero (powerAlgebra L) U) y *
    (show Sections (powerAlgebra L ⊗ U) from degreeOne g) ^ e

/-- Restriction of `y * τ ^ e`. -/
lemma twisted_map (g : 𝟙_ C ⟶ L ⊗ U) (y : Sections U) (e : ℕ) (r : U ⟶ V) [IsMonHom r] :
    Sections.map (powerAlgebra.{t} L ◁ r) (twisted g y e) =
      twisted (g ≫ L ◁ r) (Sections.map r y) e := by
  have h0 : degreeZero (powerAlgebra.{t} L) U ≫ powerAlgebra.{t} L ◁ r =
      r ≫ degreeZero (powerAlgebra.{t} L) V := by
    simp only [degreeZero, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc r, whisker_exchange]
  have h1 : degreeOne.{t} g ≫ powerAlgebra.{t} L ◁ r = degreeOne (g ≫ L ◁ r) := by
    simp only [degreeOne, Category.assoc, whisker_exchange]
  rw [twisted, twisted, map_mul, map_pow]
  refine congr (congrArg _ ?_) (congrArg (· ^ e) h1)
  exact (Category.assoc (show 𝟙_ C ⟶ U from y) _ _).trans
    ((congrArg ((show 𝟙_ C ⟶ U from y) ≫ ·) h0).trans (Category.assoc _ _ _).symm)

/-- Multiplying the generator by `s` multiplies `y * τ ^ e` by `s ^ e`. -/
lemma twisted_mulBy (g : 𝟙_ C ⟶ L ⊗ U) (s y : Sections U) (e : ℕ) :
    twisted.{t} (g ≫ L ◁ mulBy (show 𝟙_ C ⟶ U from s)) y e = twisted g (s ^ e * y) e := by
  have h : (show Sections (powerAlgebra.{t} L ⊗ U) from
      degreeOne (g ≫ L ◁ mulBy (show 𝟙_ C ⟶ U from s))) =
      Sections.map (degreeZero (powerAlgebra L) U) s *
        (show Sections (powerAlgebra L ⊗ U) from degreeOne g) := by
    refine Eq.trans ?_ (comp_mulBy (show 𝟙_ C ⟶ _ from Sections.map (degreeZero _ U) s)
      (degreeOne g))
    change degreeOne (g ≫ L ◁ mulBy (show 𝟙_ C ⟶ U from s)) = degreeOne g ≫ _
    rw [show mulBy (show 𝟙_ C ⟶ powerAlgebra.{t} L ⊗ U from Sections.map (degreeZero _ U) s) =
      powerAlgebra.{t} L ◁ mulBy (show 𝟙_ C ⟶ U from s) from mulBy_tensor _]
    simp only [degreeOne, Category.assoc, whisker_exchange]
  rw [twisted, twisted, h, mul_pow, ← map_pow, map_mul]
  ring

end Twisted

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]

namespace AmpleCoordinates

variable {X : ChartSystem.{r, w}} {S : X.Sheaves C} {L : C} (A : AmpleCoordinates S L)

omit [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated] in
include A in
/-- A line bundle braids trivially with itself when `2` is invertible. -/
theorem braiding_eq_id (h2 : ∀ a ∈ A.cover, IsUnit (2 : X.ring (X.pt a))) :
    (β_ L L).hom = 𝟙 (L ⊗ L) := by
  let σ := (β_ L L).hom + 𝟙 (L ⊗ L)
  have hσ : IsIso σ := by
    obtain ⟨K, p, q, hK⟩ := distinguished_cocone_triangle σ
    refine (Triangle.isZero₃_iff_isIso₁ _ hK).1
      (S.isZero_of_cover A.cover A.exists_mem_cover K fun a ha => ?_)
    refine (Triangle.isZero₃_iff_isIso₁ _
      ((tensorRight (S.obj a)).map_distinguished _ hK)).2 ?_
    change IsIso (σ ▷ S.obj a)
    have := A.isIso_gen a ha
    have h : σ ▷ S.obj a = (2 : ℕ) • 𝟙 _ := by
      simp only [σ, MonoidalPreadditive.add_whiskerRight, id_whiskerRight,
        braiding_whiskerRight_eq_id (S.isIdempotent a) (A.gen a), two_nsmul]
    have hu : IsIso ((2 : ℕ) • 𝟙 (S.obj a)) := by
      have hu' := isIso_mulBy_of_isUnit ((h2 a ha).map (S.sectionsEquiv a))
      rw [show S.sectionsEquiv a 2 = (1 : Sections (S.obj a)) + 1 by
        rw [← one_add_one_eq_two, map_add, map_one]] at hu'
      rw [two_nsmul, ← mulBy_one (P := S.obj a), ← mulBy_add]
      exact hu'
    have h' : (2 : ℕ) • 𝟙 ((L ⊗ L) ⊗ S.obj a) = (L ⊗ L) ◁ ((2 : ℕ) • 𝟙 (S.obj a)) := by
      simp only [two_nsmul, MonoidalPreadditive.whiskerLeft_add, MonoidalCategory.whiskerLeft_id]
    rw [h, h']
    infer_instance
  rw [← sub_eq_zero, ← cancel_mono σ, zero_comp]
  simp only [σ, Preadditive.sub_comp, Preadditive.comp_add, SymmetricCategory.symmetry,
    Category.id_comp, Category.comp_id]
  abel

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated] in
/-- Finitely many section loci cover. -/
theorem exists_finset_isSectionLocus :
    ∃ s : Finset X.Chart, (∀ o ∈ s, A.IsSectionLocus o) ∧
      ∀ y ∈ X.fieldPoints, ∃ o ∈ s, y ∈ X.points o := by
  classical
  have key : ∀ c : X.Chart, ∃ s : Finset X.Chart, (∀ o ∈ s, A.IsSectionLocus o) ∧
      ∀ y ∈ X.fieldPoints, y ∈ X.points c → ∃ o ∈ s, y ∈ X.points o := by
    intro c
    choose V hV using X.exists_open c
    have hq : ∀ q : PrimeSpectrum (X.ring (X.pt c)), ∃ o, A.IsSectionLocus o ∧ q ∈ V o := by
      intro q
      obtain ⟨p, hp, ε, hpc, hε⟩ :=
        X.exists_point c q.asIdeal.ResidueField (algebraMap _ _)
      have hpf : IsField (X.ring p) :=
        MulEquiv.isField (Semifield.toIsField q.asIdeal.ResidueField) ε.toMulEquiv
      obtain ⟨o, hpo, ho⟩ := A.exists_affine_locus ⟨hpc, hpf⟩
      refine ⟨o, ho, (hV o p hp).1 hpo ⟨PrimeSpectrum.comap ε.toRingHom ⊥, ?_⟩⟩
      rw [← PrimeSpectrum.comap_comp_apply, hε]
      exact PrimeSpectrum.ext ((RingHom.ker_eq_comap_bot _).symm.trans
        (Ideal.ker_algebraMap_residueField _))
    choose o ho hqo using hq
    obtain ⟨Q, hQ⟩ := isCompact_univ.elim_finite_subcover
      (fun q => (V (o q) : Set (PrimeSpectrum (X.ring (X.pt c)))))
      (fun q => (V (o q)).isOpen) fun q _ => Set.mem_iUnion.2 ⟨q, hqo q⟩
    refine ⟨Q.image o, fun o' ho' => ?_, fun y hy hyc => ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ho'
      exact ho q
    · let := hy.2.toField
      obtain ⟨q, hqQ, hyq⟩ := Set.mem_iUnion₂.1
        (hQ (Set.mem_univ (PrimeSpectrum.comap (X.res c y hyc) ⟨⊥, Ideal.isPrime_bot⟩)))
      refine ⟨o q, Finset.mem_image_of_mem _ hqQ, (hV _ y hyc).2 ?_⟩
      rintro _ ⟨P, rfl⟩
      rwa [show P = ⟨⊥, Ideal.isPrime_bot⟩ from
        PrimeSpectrum.ext ((Ideal.eq_bot_or_top P.asIdeal).resolve_right P.isPrime.ne_top)]
  choose s hs using key
  refine ⟨A.cover.biUnion s, fun o ho => ?_, fun y hy => ?_⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 ho
    exact (hs c).1 o hc
  · obtain ⟨c, hc, hyc⟩ := A.exists_mem_cover y hy
    obtain ⟨o, ho, hyo⟩ := (hs c).2 y hy hyc
    exact ⟨o, Finset.mem_biUnion.2 ⟨c, hc, ho⟩, hyo⟩

variable [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) C]
  [∀ Y : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorLeft Y)]
  [∀ Y : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorRight Y)]
  [IsCommMonObj (powerAlgebra.{t} L)]

/-- On the locus of a section a sheaf whose twists have no sections has none. -/
theorem eq_zero_of_isSectionLocus {o : X.Chart} (ho : A.IsSectionLocus o) {N : C}
    (hN : ∀ x : 𝟙_ C ⟶ powerAlgebra.{t} L ⊗ N, x = 0) (z : 𝟙_ C ⟶ S.obj o ⊗ N) : z = 0 := by
  classical
  obtain ⟨e, y, a₀, he, ha₀, hpts, hfield, hcompat⟩ := ho
  obtain ⟨hoa₀, hou⟩ := (hpts (X.pt o)).1 (X.pt_mem o)
  let ι := Option {a // a ∈ A.cover}
  let c : ι → X.Chart := fun i => i.elim o (·.1)
  let a : ι → X.Chart := fun i => i.elim a₀ (·.1)
  have ha : ∀ i, a i ∈ A.cover := fun | none => ha₀ | some b => b.2
  have hmem : ∀ i, X.pt (c i) ∈ X.points (a i) := fun | none => hoa₀ | some b => X.pt_mem b.1
  have hres : ∀ i, ∃ r : S.obj (a i) ⟶ S.obj (c i), η ≫ r = η ∧ IsMonHom r :=
    fun i => S.exists_restriction _ _ (hmem i)
  choose ρ hρ hρm using hres
  let val : ∀ i, X.ring (X.pt (c i)) := fun i => X.res (a i) _ (hmem i) (y (a i))
  let f : ∀ i, Sections (powerAlgebra.{t} L ⊗ S.obj (c i)) :=
    fun i => twisted (A.gen (a i) ≫ L ◁ ρ i) (S.sectionsEquiv (c i) (val i)) e
  have hf : ∀ i j, (show 𝟙_ C ⟶ _ from f i) ≫
      powerAlgebra.{t} L ◁ ((ρ_ (S.obj (c i))).inv ≫ S.obj (c i) ◁ η[S.obj (c j)]) =
      (show 𝟙_ C ⟶ _ from f j) ≫
        powerAlgebra.{t} L ◁ ((λ_ (S.obj (c j))).inv ≫ η[S.obj (c i)] ▷ S.obj (c j)) := by
    intro i j
    obtain ⟨w, hw⟩ := X.exists_inter (c i) (c j)
    have hwi : X.pt w ∈ X.points (c i) := (hw ▸ X.pt_mem w).1
    have hwj : X.pt w ∈ X.points (c j) := (hw ▸ X.pt_mem w).2
    obtain ⟨pi, hpi, _⟩ := S.exists_restriction (c i) w hwi
    obtain ⟨pj, hpj, _⟩ := S.exists_restriction (c j) w hwj
    obtain ⟨hai, hresi⟩ := X.res_trans (a i) (c i) _ (hmem i) hwi
    obtain ⟨haj, hresj⟩ := X.res_trans (a j) (c j) _ (hmem j) hwj
    have hri : η[S.obj (a i)] ≫ ρ i ≫ pi = η[S.obj w] := by rw [← Category.assoc, hρ i, hpi]
    have hrj : η[S.obj (a j)] ≫ ρ j ≫ pj = η[S.obj w] := by rw [← Category.assoc, hρ j, hpj]
    have := A.isIso_gen (a i) (ha i)
    obtain ⟨s, hs⟩ := exists_transition (S.isIdempotent (a i)) (S.isIdempotent w) (A.gen (a i))
      (ρ i ≫ pi) hri (S.isIso_whiskerRight _ _ hai) (A.gen (a j) ≫ L ◁ (ρ j ≫ pj))
    let t' := (S.sectionsEquiv w).symm s
    have hs' : s = (show 𝟙_ C ⟶ S.obj w from S.sectionsEquiv w t') :=
      ((S.sectionsEquiv w).apply_symm_apply s).symm
    have hy := hcompat (a i) (ha i) (a j) (ha j) w hai haj _ _ hri hrj t' (hs' ▸ hs)
    have eqi : ∀ k, ∀ (q : S.obj (c k) ⟶ S.obj w) [IsMonHom q] (hk : X.pt w ∈ X.points (c k)),
        η ≫ q = η → Sections.map q (S.sectionsEquiv (c k) (val k)) =
          S.sectionsEquiv w (X.res (c k) _ hk (val k)) :=
      fun k q _ hk hq => S.sectionsEquiv_comp (c k) w hk q hq _
    have heq : Sections.map (powerAlgebra.{t} L ◁ pi) (f i) =
        Sections.map (powerAlgebra.{t} L ◁ pj) (f j) := by
      simp only [f, twisted_map, eqi i pi hwi hpi, eqi j pj hwj hpj, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp]
      rw [hs]
      conv_rhs => rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
      refine Eq.trans ?_ (twisted_mulBy _ s _ e).symm
      simp only [val, ← RingHom.comp_apply, hresi, hresj]
      rw [hy, map_mul, map_pow]
      exact congrArg (fun q => twisted _ (q ^ e * _) e) hs'.symm
    have hloc := S.isIso_whiskerRight_inter (c i) (c j) w hw
    obtain ⟨κ, hκ⟩ := ((S.isIdempotent w).bijective_comp_whiskerRight (𝟙_ C)
      (S.obj (c i) ⊗ S.obj (c j))).2 η
    let κ' : S.obj w ⟶ S.obj (c i) ⊗ S.obj (c j) := (ρ_ _).inv ≫ κ
    have hκ' : η[S.obj w] ≫ κ' = η := by
      rw [← hκ]
      simp only [κ', rightUnitor_inv_naturality_assoc, unitors_inv_equal]
    have hi : pi ≫ κ' = (ρ_ (S.obj (c i))).inv ≫ S.obj (c i) ◁ η[S.obj (c j)] :=
      restriction_ext (S.isIdempotent (c i)) ((S.isIdempotent (c i)).isIso_whiskerRight_tensor _)
        (by rw [← Category.assoc, hpi, hκ', one_comp_inl])
    have hj : pj ≫ κ' = (λ_ (S.obj (c j))).inv ≫ η[S.obj (c i)] ▷ S.obj (c j) :=
      restriction_ext (S.isIdempotent (c j)) (isIso_whiskerRight_of_retract
        (Retract.ofIso (β_ (S.obj (c i)) (S.obj (c j))))
        ((S.isIdempotent (c j)).isIso_whiskerRight_tensor _))
        (by rw [← Category.assoc, hpj, hκ', one_comp_inr])
    rw [← hi, ← hj, MonoidalCategory.whiskerLeft_comp _ pi κ',
      MonoidalCategory.whiskerLeft_comp _ pj κ']
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun q : 𝟙_ C ⟶ _ => q ≫ powerAlgebra.{t} L ◁ κ') heq
  refine eq_zero_of_ample_section (fun i => S.isIdempotent (c i)) f hf none (fun i => ?_)
    (fun K hK => S.isZero_of_cover A.cover A.exists_mem_cover K fun b hb => hK (some ⟨b, hb⟩))
    (fun k => ?_) hN z
  · refine ⟨_, _, rfl, localisesAt_of_torsion _ (S.isIdempotent o) _ fun F hF x => ?_⟩
    obtain ⟨n, hn⟩ := S.exists_torsion (c i) o (val i) (fun x hx hxc => by
      obtain ⟨hxa, hres⟩ := X.res_trans (a i) (c i) x (hmem i) hxc
      rw [hfield (a i) (ha i) x hx hxa, ← hres]
      rfl) F hF x
    refine ⟨n, (iterateHom_onTensor _ n x).trans ?_⟩
    rw [← map_pow]
    exact hn
  · have := A.isIso_gen a₀ ha₀
    have := isIso_generatorMap_comp (S.isIdempotent a₀) (S.isIdempotent o) (A.gen a₀) (ρ none)
      (hρ none) (S.isIso_whiskerRight a₀ o hoa₀)
    let g : 𝟙_ C ⟶ L ⊗ S.obj o := A.gen a₀ ≫ L ◁ ρ none
    have : IsIso (generatorMap g) := ‹IsIso (generatorMap (A.gen a₀ ≫ L ◁ ρ none))›
    let u : Sections (S.obj o) := S.sectionsEquiv o (val none)
    let d : Sections (powerAlgebra.{t} L ⊗ S.obj o) := degreeOne g
    change IsSplitMono (degreeZero (powerAlgebra.{t} L) (S.obj o) ≫ mulBy (show 𝟙_ C ⟶ _ from
      (Sections.map (degreeZero (powerAlgebra.{t} L) (S.obj o)) u * d ^ e) ^ k))
    rw [mul_pow, ← map_pow, ← pow_mul, mulBy_mul, ← Category.assoc]
    have : IsSplitMono (degreeZero (powerAlgebra.{t} L) (S.obj o) ≫
        mulBy (show 𝟙_ C ⟶ _ from d ^ (e * k))) := isSplitMono_degreeZero_mulBy_pow.{t} g (e * k)
    have hu : IsUnit (Sections.map (degreeZero (powerAlgebra.{t} L) (S.obj o)) (u ^ k)) :=
      ((hou.map (S.sectionsEquiv o)).pow k).map _
    have := isIso_mulBy_of_isUnit hu
    infer_instance

omit [IsCommMonObj (powerAlgebra.{t} L)] in
include A in
/-- **The powers of an ample line bundle detect zero sheaves.** -/
theorem isZero_of_sections (h2 : ∀ a ∈ A.cover, IsUnit (2 : X.ring (X.pt a)))
    (hone : factorsFiniteSums.{t} C (𝟙_ C)) {N : C}
    (hN : ∀ (n : ℕ) (m : ℤ) (x : 𝟙_ C ⟶ linePower L n ⊗ N⟦m⟧), x = 0) : IsZero N := by
  classical
  have := isCommMonObj_powerAlgebra.{t} (A.braiding_eq_id h2)
  obtain ⟨s, hs, hcover⟩ := A.exists_finset_isSectionLocus
  refine S.isZero_of_cover s hcover N fun o ho => IsZero.of_iso ?_ (β_ N (S.obj o))
  refine S.isZero_of_sections o N fun m z =>
    A.eq_zero_of_isSectionLocus (hs o ho) (fun x => ?_) z
  let F := tensorRight (N⟦m⟧)
  let K := fun n : ULift.{t} ℕ => linePower L n.down
  let i := PreservesCoproduct.iso F K
  obtain ⟨T, hT⟩ := hone _ ((show 𝟙_ C ⟶ F.obj (∐ K) from x) ≫ i.hom)
  have h0 : (show 𝟙_ C ⟶ F.obj (∐ K) from x) ≫ i.hom = 0 := by
    rw [← hT, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Category.assoc, hN j.down m
      (((show 𝟙_ C ⟶ F.obj (∐ K) from x) ≫ i.hom) ≫ sigmaProj _ j), zero_comp]
  exact (cancel_mono i.hom).1 (h0.trans zero_comp.symm)

end AmpleCoordinates

end DerivedGeometry.PerfectStacks
