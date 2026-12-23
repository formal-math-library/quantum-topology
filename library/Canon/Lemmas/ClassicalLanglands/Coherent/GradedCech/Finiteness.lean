import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.System
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness and vanishing for graded Čech complexes

Let `M` be a finitely presented graded module over `B[z_k : k ∈ ι]`, `B` Noetherian. The Čech
complex of the variables has finitely generated cohomology in each degree of the grading, and for
large degrees its cohomology vanishes in positive degrees.

For a free module the monomials are sorted by the first non-negative exponent, whose index
contracts the complex; the monomials with all exponents negative are finite in number and absent
in large degrees. A presentation with descending induction on the cohomological degree gives the
general case.

## Main results

* `GradedCech.finite_homology`: the cohomology in each degree is finitely generated.
* `GradedCech.exists_forall_isZero_homology`: positive cohomology vanishes in large degrees.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace GradedCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section General

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι] [LinearOrder ι]
  (G : Finset ι ⥤ ModuleCat.{u} B)

omit [LinearOrder ι] in
/-- A term of the complex with finite components is finite. -/
theorem finite_obj (n : ℕ) (h : ∀ s : FinsetComplex.Simplex ι n, Module.Finite B (G.obj s.1)) :
    Module.Finite B ↑(FinsetComplex.obj G n) :=
  Module.Finite.equiv
    (ModuleCat.piIsoPi fun s : FinsetComplex.Simplex ι n ↦ G.obj s.1).symm.toLinearEquiv

omit [LinearOrder ι] in
/-- There are no cochains in degrees from the number of indices on. -/
theorem isZero_obj {n : ℕ} (hn : Fintype.card ι ≤ n) : IsZero (FinsetComplex.obj G n) := by
  refine (IsZero.iff_id_eq_zero _).2 (FinsetComplex.hom_ext G fun s hs ↦ ?_)
  have := s.card_le_univ
  omega

/-- Finite cocycles give finite cohomology. -/
theorem finite_homology_of_ker (K : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ)
    [IsNoetherianRing B] (h : (LinearMap.ker (K.d q (q + 1)).hom).FG) :
    Module.Finite B (K.homology q) := by
  have hker : Module.Finite B (LinearMap.ker (K.d q (q + 1)).hom) := Module.Finite.iff_fg.2 h
  let φ : K.cycles q →ₗ[B] LinearMap.ker (K.d q (q + 1)).hom :=
    (K.iCycles q).hom.codRestrict _ fun z ↦
      congr($(K.iCycles_d q (q + 1)) z)
  have hφ : Function.Injective φ := fun a b hab ↦
    (ModuleCat.mono_iff_injective (K.iCycles q)).1 inferInstance (congrArg Subtype.val hab)
  have : Module.Finite B (K.cycles q) := Module.Finite.of_injective φ hφ
  exact Module.Finite.of_surjective (K.homologyπ q).hom
    ((ModuleCat.epi_iff_surjective (K.homologyπ q)).1 inferInstance)

/-- Finite cochains give finite cohomology. -/
theorem finite_homology_of_finite_X (K : CochainComplex (ModuleCat.{u} B) ℕ) (q : ℕ)
    [IsNoetherianRing B] [Module.Finite B (K.X q)] : Module.Finite B (K.homology q) :=
  finite_homology_of_ker K q (IsNoetherian.noetherian _)

/-- A contracting index kills positive cohomology. -/
theorem isZero_homology_of_contraction (j : ι)
    [∀ s, IsIso (FinsetComplex.trans G (Finset.subset_insert j s))] (q : ℕ) :
    IsZero ((FinsetComplex.complex G).homology (q + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp [add_assoc])]
  refine (ShortComplex.exact_iff_of_iso ?_).2 (FinsetComplex.exact_succ G j q)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'])
    (by simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'])

/-- A contracting index gives cocycles of degree zero from the augmentation. -/
theorem finite_homology_zero_of_contraction (j : ι) [IsNoetherianRing B]
    [∀ s, IsIso (FinsetComplex.trans G (Finset.subset_insert j s))]
    (h : Module.Finite B (G.obj ∅)) : Module.Finite B ((FinsetComplex.complex G).homology 0) := by
  refine finite_homology_of_ker _ 0 ?_
  have hex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (FinsetComplex.exact_augmentation G j)
  rw [FinsetComplex.complex_d, ← hex, LinearMap.range_eq_map]
  exact h.fg_top.map _

end General

section Free

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι] [LinearOrder ι] {J : Type}

/-- The first index with non-negative exponent, if there is one. -/
def cone (p : J × (ι → ℤ)) : Option ι :=
  if h : ∃ k, 0 ≤ p.2 k then some ((Finset.univ.filter fun k ↦ 0 ≤ p.2 k).min' <| by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by simp [hk]⟩)
  else none

theorem nonneg_of_cone_eq_some {p : J × (ι → ℤ)} {i : ι} (h : cone p = some i) : 0 ≤ p.2 i := by
  unfold cone at h
  split_ifs at h with h'
  rw [← Option.some.inj h]
  exact (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun k ↦ 0 ≤ p.2 k) _)).2

theorem neg_of_cone_eq_none {p : J × (ι → ℤ)} (h : cone p = none) (k : ι) : p.2 k < 0 := by
  unfold cone at h
  split_ifs at h with h'
  simp only [not_exists, not_le] at h'
  exact h' k

/-- The monomials with a given cone index. -/
def coneSet (o : Option ι) : Set (J × (ι → ℤ)) := {p | cone p = o}

instance isIso_trans_coneSet (d : J → ℤ) (m : ℤ) (i : ι) (S : Finset ι) :
    IsIso (FinsetComplex.trans (systemOn B d m (coneSet (some i))) (Finset.subset_insert i S)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Submodule.inclusion_injective (Finsupp.supported_mono (Set.inter_subset_inter_left _
      (exponents_mono d (Finset.subset_insert i S) m))), fun y ↦ ⟨⟨y.1, (Finsupp.mem_supported _ _).2 fun p hp ↦ ?_⟩,
      rfl⟩⟩
  obtain ⟨hp, hcone⟩ := (Finsupp.mem_supported _ _).1 y.2 hp
  refine ⟨⟨hp.1, fun k hk ↦ ?_⟩, hcone⟩
  by_cases hki : k = i
  · exact hki ▸ nonneg_of_cone_eq_some hcone
  · exact hp.2 k (by simp [hki, hk])

omit [LinearOrder ι] in
/-- Exponents of a given total with constant sign are finite in number. -/
theorem finite_exponents_of_sign [Finite J] (d : J → ℤ) (m : ℤ) :
    {p : J × (ι → ℤ) | d p.1 + ∑ k, p.2 k = m ∧ ((∀ k, 0 ≤ p.2 k) ∨ ∀ k, p.2 k < 0)}.Finite := by
  have : Fintype J := Fintype.ofFinite J
  let N : ℤ := ∑ j, |m - d j|
  refine ((Set.finite_univ (α := J)).prod
    (Set.Finite.pi fun _ : ι ↦ Set.finite_Icc (-N) N)).subset fun p hp ↦ ⟨trivial, fun k _ ↦ ?_⟩
  have hN : |m - d p.1| ≤ N :=
    Finset.single_le_sum (f := fun j ↦ |m - d j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ p.1)
  obtain ⟨hsum, hpos | hneg⟩ := hp
  · have h := Finset.single_le_sum (f := p.2) (fun k _ ↦ hpos k) (Finset.mem_univ k)
    have := hpos k
    have := le_abs_self (m - d p.1)
    exact ⟨by omega, by omega⟩
  · have h := Finset.single_le_sum (f := fun k ↦ -p.2 k) (fun k _ ↦ by linarith [hneg k])
      (Finset.mem_univ k)
    rw [Finset.sum_neg_distrib] at h
    have := hneg k
    have := neg_abs_le (m - d p.1)
    exact ⟨by omega, by omega⟩

omit [LinearOrder ι] [Fintype ι] in
theorem finite_supported_of_finite {A : Set (J × (ι → ℤ))} (h : A.Finite) :
    Module.Finite B (Finsupp.supported B B A) :=
  have := h.to_subtype
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp A).symm

instance finite_systemOn_none [Finite J] (d : J → ℤ) (m : ℤ) (S : Finset ι) :
    Module.Finite B ((systemOn B d m (coneSet none)).obj S) :=
  finite_supported_of_finite ((finite_exponents_of_sign d m).subset fun _ hp ↦
    ⟨hp.1.1, Or.inr (neg_of_cone_eq_none hp.2)⟩)

instance finite_systemOn_empty [Finite J] (d : J → ℤ) (m : ℤ) (A : Set (J × (ι → ℤ))) :
    Module.Finite B ((systemOn B d m A).obj ∅) :=
  finite_supported_of_finite ((finite_exponents_of_sign d m).subset fun _ hp ↦
    ⟨hp.1.1, Or.inl fun k ↦ hp.1.2 k (Finset.notMem_empty k)⟩)

/-- The cohomology of the part with a given cone index is finite. -/
theorem finite_homology_coneSet [IsNoetherianRing B] [Finite J] (d : J → ℤ) (m : ℤ)
    (o : Option ι) (q : ℕ) :
    Module.Finite B ((FinsetComplex.complex (systemOn B d m (coneSet o))).homology q) := by
  match o, q with
  | none, q =>
    have : Module.Finite B
        ((FinsetComplex.complex (systemOn B d m (coneSet (J := J) (ι := ι) none))).X q) :=
      finite_obj (systemOn B d m (coneSet none)) q fun _ ↦ inferInstance
    exact finite_homology_of_finite_X _ _
  | some i, 0 => exact finite_homology_zero_of_contraction _ i inferInstance
  | some i, q + 1 =>
    have := ModuleCat.subsingleton_of_isZero
      (isZero_homology_of_contraction (systemOn B d m (coneSet (some i))) i q)
    infer_instance

/-- In large degrees every part has no positive cohomology. -/
theorem isZero_homology_coneSet (d : J → ℤ) (m : ℤ) (hm : ∀ j, d j ≤ m) (o : Option ι) (q : ℕ) :
    IsZero ((FinsetComplex.complex (systemOn B d m (coneSet o))).homology (q + 1)) := by
  match o with
  | some i => exact isZero_homology_of_contraction _ i q
  | none =>
    refine (ShortComplex.exact_iff_isZero_homology _).1 (ShortComplex.exact_of_isZero_X₂ _ ?_)
    refine (IsZero.iff_id_eq_zero _).2 (FinsetComplex.hom_ext _ fun s hs ↦ ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (Finsupp.ext fun p ↦ ?_))
    by_contra hne
    have hp := (Finsupp.mem_supported B _).1
      (FinsetComplex.proj (systemOn B d m (coneSet (J := J) none)) (q + 1) s x).2
      (Finsupp.mem_support_iff.2 fun h ↦ hne (by rw [zero_comp]; exact h))
    obtain ⟨k, -⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    have hneg : ∑ k, p.2 k < 0 :=
      Finset.sum_neg (fun k _ ↦ neg_of_cone_eq_none hp.2 k) ⟨k, Finset.mem_univ k⟩
    have := hp.1.1
    have := hm p.1
    omega

/-- The free complex is the sum of its parts. -/
theorem sum_map_projection_inclusion (d : J → ℤ) (m : ℤ) (q : ℕ)
    (y : (FinsetComplex.complex (freeSystem B d m)).homology q) :
    y = ∑ o : Option ι,
      HomologicalComplex.homologyMap (FinsetComplex.map (systemOnInclusion B d m (coneSet o))) q
        (HomologicalComplex.homologyMap
          (FinsetComplex.map (systemOnProjection B d m (coneSet o))) q y) := by
  classical
  have hid : 𝟙 (FinsetComplex.complex (freeSystem B d m)) = ∑ o : Option ι,
      FinsetComplex.map (systemOnProjection B d m (coneSet o)) ≫
        FinsetComplex.map (systemOnInclusion B d m (coneSet o)) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    refine Eq.trans ?_ ((HomologicalComplex.eval (ModuleCat.{u} B) (.up ℕ) n).map_sum
      (fun o ↦ FinsetComplex.map (systemOnProjection B d m (coneSet o)) ≫
        FinsetComplex.map (systemOnInclusion B d m (coneSet o)))
      (Finset.univ : Finset (Option ι))).symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ext_obj fun s ↦ ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, _root_.map_sum]
    show Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (freeSystem B d m).obj s.1) s x =
      ∑ o : Option ι, Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (freeSystem B d m).obj s.1) s
        (FinsetComplex.mapObj (systemOnInclusion B d m (coneSet o)) n
          (FinsetComplex.mapObj (systemOnProjection B d m (coneSet o)) n x))
    simp_rw [π_mapObj]
    generalize Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (freeSystem B d m).obj s.1) s x = z
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    show z.1 = ∑ o : Option ι, z.1.filter fun p ↦ p ∈ coneSet o
    refine Finsupp.ext fun p ↦ ?_
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (cone p)]
    · exact (Finsupp.filter_apply_pos (fun r : J × (ι → ℤ) ↦ r ∈ coneSet (cone p)) _ rfl).symm
    · exact fun o _ ho ↦ Finsupp.filter_apply_neg (fun r : J × (ι → ℤ) ↦ r ∈ coneSet o) _
        fun h ↦ ho h.symm
    · simp
  have h := congr($(congrArg (fun f ↦ HomologicalComplex.homologyMap f q) hid) y)
  rw [HomologicalComplex.homologyMap_id] at h
  rw [show HomologicalComplex.homologyMap (∑ o : Option ι,
      FinsetComplex.map (systemOnProjection B d m (coneSet o)) ≫
        FinsetComplex.map (systemOnInclusion B d m (coneSet o))) q = _ from
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) q).map_sum _ Finset.univ] at h
  simpa [ModuleCat.hom_sum, HomologicalComplex.homologyMap_comp] using h

/-- The cohomology of a free graded module is finite in every degree. -/
theorem finite_homology_free [IsNoetherianRing B] [Finite J] (d : J → ℤ) (m : ℤ) (q : ℕ) :
    Module.Finite B ((FinsetComplex.complex (freeSystem B (ι := ι) d m)).homology q) := by
  have : ∀ o : Option ι, Module.Finite B
      ((FinsetComplex.complex (systemOn B d m (coneSet (J := J) o))).homology q) :=
    fun o ↦ finite_homology_coneSet d m o q
  let ψ : (∀ o : Option ι,
      ↑((FinsetComplex.complex (systemOn B d m (coneSet (J := J) (ι := ι) o))).homology q)) →ₗ[B]
      ↑((FinsetComplex.complex (freeSystem B (ι := ι) d m)).homology q) :=
    ∑ o : Option ι,
      (HomologicalComplex.homologyMap
        (FinsetComplex.map (systemOnInclusion B d m (coneSet o))) q).hom ∘ₗ LinearMap.proj o
  refine Module.Finite.of_surjective ψ fun y ↦ ⟨fun o ↦ HomologicalComplex.homologyMap
    (FinsetComplex.map (systemOnProjection B d m (coneSet o))) q y, ?_⟩
  simp only [ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact (sum_map_projection_inclusion d m q y).symm

/-- In large degrees a free graded module has no positive cohomology. -/
theorem isZero_homology_free (d : J → ℤ) (m : ℤ) (hm : ∀ j, d j ≤ m) (q : ℕ) :
    IsZero ((FinsetComplex.complex (freeSystem B (ι := ι) d m)).homology (q + 1)) := by
  have : Subsingleton ((FinsetComplex.complex (freeSystem B (ι := ι) d m)).homology (q + 1)) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    rw [sum_map_projection_inclusion d m (q + 1) y]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_coneSet (B := B) d m hm o q)
    rw [Subsingleton.elim (HomologicalComplex.homologyMap
      (FinsetComplex.map (systemOnProjection B d m (coneSet o))) (q + 1) y) 0, map_zero]
  exact ModuleCat.isZero_of_subsingleton _

end Free

section Presented

variable {B : Type u} [CommRing B] [IsNoetherianRing B] {ι : Type} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- Every homogeneous map between finite free graded modules extends to a presentation. -/
theorem exists_isExactPresentation {J J' : Type} [Finite J'] [DecidableEq ι] (d : J → ℤ)
    (d' : J' → ℤ) (g : J' → (J × (ι → ℤ)) →₀ B) (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) :
    ∃ (s : ℕ) (d'' : Fin s → ℤ) (g' : Fin s → (J' × (ι → ℤ)) →₀ B),
      IsExactPresentation B d d' d'' g g' := by
  obtain ⟨s, d'', g', hg', hK⟩ := exists_generators d'
    (fun m ↦ terms B d' ∅ m ⊓ LinearMap.ker (map g)) (fun m ↦ inf_le_left) fun m k x hx ↦
      ⟨shift_mem_terms subset_rfl
        (fun i _ ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num) (by simp) hx.1,
      LinearMap.mem_ker.2 (by rw [map_shift, LinearMap.mem_ker.1 hx.2, map_zero])⟩
  refine ⟨s, d'', g', hg, hg', fun x ↦ ?_, fun m x hx hx0 ↦ hK m ▸ ⟨hx, hx0⟩⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p b =>
    have hgen : g' p.1 ∈ terms B d' ∅ (d'' p.1) ⊓ LinearMap.ker (map g) := by
      rw [← hK]
      exact ⟨Finsupp.single (p.1, 0) 1, single_mem_terms ⟨by simp, fun _ _ ↦ le_rfl⟩ 1, by simp⟩
    rw [map_single, map_smul, map_shift, LinearMap.mem_ker.1 hgen.2, map_zero, smul_zero]

/-- The middle of an exact sequence of modules with finite ends is finite. -/
theorem finite_of_exact {S : ShortComplex (ModuleCat.{u} B)} (hS : S.Exact)
    (h₁ : Module.Finite B S.X₁) (h₃ : Module.Finite B S.X₃) : Module.Finite B S.X₂ :=
  have := isNoetherian_of_range_eq_ker _ _ ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hS)
  inferInstance

/-- Finiteness, and vanishing in large degrees, in the cohomological degrees from `q` on. -/
theorem finite_and_isZero_homology (k : ℕ) {J J' : Type} [Finite J] [Finite J'] (d : J → ℤ)
    (d' : J' → ℤ) (g : J' → (J × (ι → ℤ)) →₀ B) (hg : ∀ j, g j ∈ terms B d ∅ (d' j))
    (q : ℕ) (hq : Fintype.card ι ≤ q + k) :
    (∀ m, Module.Finite B ((FinsetComplex.complex (system B d d' g m)).homology q)) ∧
      (0 < q → ∃ m₀, ∀ m, m₀ ≤ m →
        IsZero ((FinsetComplex.complex (system B d d' g m)).homology q)) := by
  induction k generalizing J J' q with
  | zero =>
    have h (m : ℤ) : IsZero ((FinsetComplex.complex (system B d d' g m)).homology q) :=
      (ShortComplex.exact_iff_isZero_homology _).1
        (ShortComplex.exact_of_isZero_X₂ _ (isZero_obj _ (by simpa using hq)))
    refine ⟨fun m ↦ ?_, fun _ ↦ ⟨0, fun m _ ↦ h m⟩⟩
    have := ModuleCat.subsingleton_of_isZero (h m)
    infer_instance
  | succ k ih =>
    obtain ⟨s, d'', g', hpres⟩ := exists_isExactPresentation d d' g hg
    obtain ⟨hfin, hvan⟩ := ih d' d'' g' hpres.mem_terms' (q + 1) (by omega)
    refine ⟨fun m ↦ ?_, fun hpos ↦ ?_⟩
    · have hex := (presentationSequence_shortExact hpres m).homology_exact₃ q (q + 1) rfl
      exact finite_of_exact hex (finite_homology_free (B := B) (ι := ι) d m q) (hfin m)
    · obtain ⟨m₀, hm₀⟩ := hvan (Nat.succ_pos q)
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hpos
      have : Fintype J := Fintype.ofFinite J
      refine ⟨max m₀ (∑ j, |d j|), fun m hm ↦ ?_⟩
      have hd : ∀ j, d j ≤ m := fun j ↦ (le_abs_self _).trans <|
        (Finset.single_le_sum (f := fun j ↦ |d j|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ j)).trans ((le_max_right _ _).trans hm)
      exact ((presentationSequence_shortExact hpres m).homology_exact₃ _ _ rfl).isZero_X₂
        ((isZero_homology_free d m hd q).eq_of_src _ _)
        ((hm₀ m ((le_max_left _ _).trans hm)).eq_of_tgt _ _)

variable {J J' : Type} [Finite J] [Finite J'] (d : J → ℤ) (d' : J' → ℤ)
  (g : J' → (J × (ι → ℤ)) →₀ B)

/-- Over a Noetherian ring the Čech cohomology of a finitely presented graded module is finitely
generated in every degree of the grading. -/
theorem finite_homology (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) (m : ℤ) (q : ℕ) :
    Module.Finite B ((FinsetComplex.complex (system B d d' g m)).homology q) :=
  (finite_and_isZero_homology (Fintype.card ι) d d' g hg q (Nat.le_add_left _ _)).1 m

/-- In large degrees of the grading the positive Čech cohomology of a finitely presented graded
module vanishes. -/
theorem exists_forall_isZero_homology (hg : ∀ j, g j ∈ terms B d ∅ (d' j)) :
    ∃ m₀, ∀ m, m₀ ≤ m → ∀ q, 0 < q →
      IsZero ((FinsetComplex.complex (system B d d' g m)).homology q) := by
  choose m₀ hm₀ using fun q : Fin (Fintype.card ι) ↦
    (finite_and_isZero_homology (Fintype.card ι) d d' g hg (q + 1) (Nat.le_add_left _ _)).2
      (Nat.succ_pos _)
  refine ⟨∑ q, |m₀ q|, fun m hm q hq ↦ ?_⟩
  by_cases hcard : Fintype.card ι ≤ q
  · exact (ShortComplex.exact_iff_isZero_homology _).1
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_obj _ hcard))
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
    refine hm₀ ⟨q, by omega⟩ m ((le_abs_self _).trans (le_trans ?_ hm))
    exact Finset.single_le_sum (f := fun q ↦ |m₀ q|) (fun q _ ↦ abs_nonneg _) (Finset.mem_univ _)

end Presented

end GradedCech
