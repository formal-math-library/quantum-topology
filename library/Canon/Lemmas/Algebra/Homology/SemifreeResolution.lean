import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Semifree resolutions of unbounded complexes of modules

Every cochain complex `L` of modules over a ring receives a quasi-isomorphism from a
K-projective complex of free modules.  The resolution is built in stages: a stage is a graded set
of generators with a differential and a map to `L`, and the next stage adds a generator for every
pair of a cycle `z` of the stage and an element `y` of `L` with `d y` the image of `z`.  The
resolution is free on the generators of all stages.

See more: Spaltenstein, *Resolutions of unbounded complexes*.

## Main result

* `CochainComplex.exists_isKProjective_free_quasiIso`.
-/

universe u

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R]

/-- A map of short complexes of modules is a quasi-isomorphism if it is injective and surjective
on homology, elementwise. -/
theorem quasiIso_of_moduleCat {S T : ShortComplex (ModuleCat.{u} R)} (φ : S ⟶ T)
    (hinj : ∀ z, S.g z = 0 → ∀ y, T.f y = φ.τ₂ z → ∃ x, S.f x = z)
    (hsurj : ∀ w, T.g w = 0 → ∃ z, S.g z = 0 ∧ ∃ y, T.f y = w - φ.τ₂ z) : QuasiIso φ := by
  have hg : ∀ z : S.X₂, S.g z = 0 → T.g (φ.τ₂ z) = 0 := by
    intro z hz
    rw [← ConcreteCategory.comp_apply, φ.comm₂₃, ConcreteCategory.comp_apply, hz, map_zero]
  let K : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
    φ.τ₂.hom.restrict fun z hz => hg z hz
  have hK : LinearMap.range S.moduleCatToCycles ≤
      (LinearMap.range T.moduleCatToCycles).comap K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ.τ₁ x, Subtype.ext (ConcreteCategory.congr_hom φ.comm₁₂ x)⟩
  let γ : LeftHomologyMapData φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom K
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ K hK)
      commi := by ext x; rfl
      commf' := by ext x; exact Subtype.ext (ConcreteCategory.congr_hom φ.comm₁₂ x).symm
      commπ := by ext x; rfl }
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, fun q => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
    obtain ⟨x, hx⟩ := hinj z hz y (congrArg Subtype.val hy)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, Subtype.ext hx⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨z, hz, y, hy⟩ := hsurj w hw
    refine ⟨Submodule.mkQ _ ⟨z, hz⟩, (Submodule.Quotient.eq _).2 ⟨-y, Subtype.ext ?_⟩⟩
    exact ((map_neg T.f.hom y).trans (congrArg Neg.neg hy)).trans (neg_sub _ _)

end CategoryTheory.ShortComplex

namespace CochainComplex

namespace SemifreeResolution

variable {R : Type u} [Ring R] (L : CochainComplex (ModuleCat.{u} R) ℤ)

/-- A stage of the resolution: graded generators, a differential and a map to `L`. -/
structure Stage where
  /-- The generators of each degree. -/
  G : ℤ → Type u
  /-- The differential. -/
  d : ∀ n, (G n →₀ R) →ₗ[R] G (n + 1) →₀ R
  /-- The map to `L`. -/
  f : ∀ n, (G n →₀ R) →ₗ[R] L.X n

variable {L}

/-- The generators added to a stage: pairs of a cycle `z` and an element `y` of `L` whose
differential is the image of `z`. -/
@[reducible] def Stage.New (S : Stage L) (n : ℤ) : Type u :=
  {p : (S.G (n + 1) →₀ R) × L.X n // S.d (n + 1) p.1 = 0 ∧ S.f (n + 1) p.1 = L.d n (n + 1) p.2}

/-- The following stage. -/
noncomputable def Stage.next (S : Stage L) : Stage L where
  G n := S.G n ⊕ S.New n
  d n := Finsupp.linearCombination R (Sum.elim
    (fun s => Finsupp.mapDomain Sum.inl (S.d n (Finsupp.single s 1)))
    fun p => Finsupp.mapDomain Sum.inl p.1.1)
  f n := Finsupp.linearCombination R (Sum.elim (fun s => S.f n (Finsupp.single s 1))
    fun p => p.1.2)

variable (L)

/-- The stages of the resolution. -/
noncomputable def stage : ℕ → Stage L
  | 0 => ⟨fun _ => PEmpty, fun _ => 0, fun _ => 0⟩
  | k + 1 => (stage k).next

/-- The generators of the resolution. -/
@[reducible] def Gen (n : ℤ) : Type u := Σ k, (stage L k).New n

/-- A generator of a stage as a generator of the following one. -/
def inlGen (k : ℕ) {n : ℤ} (s : (stage L k).G n) : (stage L (k + 1)).G n :=
  Sum.inl s

/-- A new generator of a stage as a generator of the following one. -/
def inrGen (k : ℕ) {n : ℤ} (p : (stage L k).New n) : (stage L (k + 1)).G n :=
  Sum.inr p

/-- Every generator of the following stage is an old or a new one. -/
theorem eq_inlGen_or_inrGen {k : ℕ} {n : ℤ} (t : (stage L (k + 1)).G n) :
    (∃ s, t = inlGen L k s) ∨ ∃ p, t = inrGen L k p :=
  match t with
  | Sum.inl s => Or.inl ⟨s, rfl⟩
  | Sum.inr p => Or.inr ⟨p, rfl⟩

/-- The differential of an old generator. -/
theorem stage_d_inlGen (k : ℕ) {n : ℤ} (s : (stage L k).G n) (r : R) :
    (stage L (k + 1)).d n (Finsupp.single (inlGen L k s) r) =
      r • Finsupp.mapDomain (inlGen L k) ((stage L k).d n (Finsupp.single s 1)) := by
  exact Finsupp.linearCombination_single R (v := Sum.elim
    (fun s => Finsupp.mapDomain Sum.inl ((stage L k).d n (Finsupp.single s 1)))
    fun p : (stage L k).New n => Finsupp.mapDomain Sum.inl p.1.1) r (Sum.inl s)

/-- The differential of a new generator. -/
theorem stage_d_inrGen (k : ℕ) {n : ℤ} (p : (stage L k).New n) (r : R) :
    (stage L (k + 1)).d n (Finsupp.single (inrGen L k p) r) =
      r • Finsupp.mapDomain (inlGen L k) p.1.1 := by
  exact Finsupp.linearCombination_single R (v := Sum.elim
    (fun s => Finsupp.mapDomain Sum.inl ((stage L k).d n (Finsupp.single s 1)))
    fun p : (stage L k).New n => Finsupp.mapDomain Sum.inl p.1.1) r (Sum.inr p)

/-- The image of an old generator. -/
theorem stage_f_inlGen (k : ℕ) {n : ℤ} (s : (stage L k).G n) (r : R) :
    (stage L (k + 1)).f n (Finsupp.single (inlGen L k s) r) =
      r • (stage L k).f n (Finsupp.single s 1) :=
  Finsupp.linearCombination_single _ _ _

/-- The image of a new generator. -/
theorem stage_f_inrGen (k : ℕ) {n : ℤ} (p : (stage L k).New n) (r : R) :
    (stage L (k + 1)).f n (Finsupp.single (inrGen L k p) r) = r • p.1.2 :=
  Finsupp.linearCombination_single _ _ _

/-- The generators of a stage as generators of the resolution. -/
noncomputable def incl : ∀ (k : ℕ) (n : ℤ), (stage L k).G n → Gen L n
  | 0, _ => PEmpty.elim
  | k + 1, n => Sum.elim (incl k n) fun p => ⟨k, p⟩

/-- A generator of the stage `k` comes from an earlier level. -/
theorem incl_fst_lt : ∀ (k : ℕ) (n : ℤ) (s : (stage L k).G n), (incl L k n s).1 < k
  | 0, _, s => PEmpty.elim s
  | k + 1, n, s => by
    rcases s with s | p
    · exact (incl_fst_lt k n s).trans (Nat.lt_succ_self k)
    · exact Nat.lt_succ_self k

/-- Different generators of a stage are different generators of the resolution. -/
theorem incl_injective : ∀ (k : ℕ) (n : ℤ), Function.Injective (incl L k n)
  | 0, _ => fun s => PEmpty.elim s
  | k + 1, n => by
    rintro (s | p) (s' | p') h
    · exact congrArg Sum.inl (incl_injective k n h)
    · exact absurd (congrArg Sigma.fst h) (incl_fst_lt L k n s).ne
    · exact absurd (congrArg Sigma.fst h).symm (incl_fst_lt L k n s').ne
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- A generator of level less than `k` is a generator of the stage `k`. -/
theorem mem_range_incl {n : ℤ} (g : Gen L n) : ∀ k, g.1 < k → g ∈ Set.range (incl L k n)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    obtain ⟨j, p⟩ := g
    obtain rfl | hlt := eq_or_lt_of_le (Nat.lt_succ_iff.1 h)
    · exact ⟨Sum.inr p, rfl⟩
    · obtain ⟨s, hs⟩ := mem_range_incl ⟨j, p⟩ k hlt
      exact ⟨Sum.inl s, hs⟩

/-- The free module of a stage inside the free module of the resolution. -/
noncomputable abbrev incl' (k : ℕ) (n : ℤ) : ((stage L k).G n →₀ R) →ₗ[R] Gen L n →₀ R :=
  Finsupp.lmapDomain R R (incl L k n)

/-- Every element of the resolution lies in a stage. -/
theorem exists_incl'_eq {n : ℤ} (z : Gen L n →₀ R) : ∃ k z', incl' L k n z' = z := by
  refine ⟨(z.support.sup fun g => g.1) + 1, _, Finsupp.mapDomain_comapDomain _
    (incl_injective L _ n) z fun g hg => mem_range_incl L g _ ?_⟩
  exact Nat.lt_succ_iff.2 (Finset.le_sup (f := fun g : Gen L n => g.1) hg)

/-- The differential of the resolution. -/
noncomputable def dTot (n : ℤ) : (Gen L n →₀ R) →ₗ[R] Gen L (n + 1) →₀ R :=
  Finsupp.linearCombination R fun g => incl' L g.1 (n + 1) g.2.1.1

/-- The map from the resolution to `L`. -/
noncomputable def fTot (n : ℤ) : (Gen L n →₀ R) →ₗ[R] L.X n :=
  Finsupp.linearCombination R fun g => g.2.1.2

/-- The free module of a stage maps into that of the following stage compatibly. -/
theorem incl'_mapDomain_inlGen (k : ℕ) (n : ℤ) (z : (stage L k).G n →₀ R) :
    incl' L (k + 1) n (Finsupp.mapDomain (inlGen L k) z) = incl' L k n z :=
  Finsupp.mapDomain_comp.symm

/-- The differential of the resolution restricts to those of the stages. -/
theorem dTot_incl' : ∀ (k : ℕ) (n : ℤ) (z : (stage L k).G n →₀ R),
    dTot L n (incl' L k n z) = incl' L k (n + 1) ((stage L k).d n z)
  | 0, n, z => by
    rw [show z = 0 from Finsupp.ext fun s => PEmpty.elim s]
    simp only [map_zero]
  | k + 1, n, z => by
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | single t r =>
      rcases eq_inlGen_or_inrGen L t with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · have h := dTot_incl' k n (Finsupp.single s 1)
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
        rw [stage_d_inlGen, map_smul, incl'_mapDomain_inlGen, ← h, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, ← map_smul, Finsupp.smul_single_one]
        rfl
      · rw [stage_d_inrGen, map_smul, incl'_mapDomain_inlGen, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single]
        exact Finsupp.linearCombination_single _ _ _

/-- The map from the resolution to `L` restricts to those of the stages. -/
theorem fTot_incl' : ∀ (k : ℕ) (n : ℤ) (z : (stage L k).G n →₀ R),
    fTot L n (incl' L k n z) = (stage L k).f n z
  | 0, n, z => by
    rw [show z = 0 from Finsupp.ext fun s => PEmpty.elim s]
    simp only [map_zero]
  | k + 1, n, z => by
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | single t r =>
      rcases eq_inlGen_or_inrGen L t with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · have h := fTot_incl' k n (Finsupp.single s 1)
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
        rw [stage_f_inlGen, ← h, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← map_smul,
          Finsupp.smul_single_one]
        rfl
      · rw [stage_f_inrGen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        exact Finsupp.linearCombination_single _ _ _

/-- The differential of the resolution squares to zero. -/
theorem dTot_dTot (n : ℤ) (x : Gen L n →₀ R) : dTot L (n + 1) (dTot L n x) = 0 := by
  have h : dTot L (n + 1) ∘ₗ dTot L n = 0 := Finsupp.lhom_ext fun g r => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply,
      show dTot L n (Finsupp.single g r) = r • incl' L g.1 (n + 1) g.2.1.1 from
        Finsupp.linearCombination_single _ _ _,
      map_smul, dTot_incl', g.2.2.1, map_zero, smul_zero]
  exact LinearMap.congr_fun h x

/-- The map from the resolution to `L` commutes with the differentials. -/
theorem fTot_dTot (n : ℤ) (x : Gen L n →₀ R) :
    fTot L (n + 1) (dTot L n x) = L.d n (n + 1) (fTot L n x) := by
  have h : fTot L (n + 1) ∘ₗ dTot L n = (L.d n (n + 1)).hom ∘ₗ fTot L n :=
    Finsupp.lhom_ext fun g r => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, dTot, Finsupp.linearCombination_single,
        map_smul, fTot_incl', g.2.2.2, fTot, Finsupp.linearCombination_single, map_smul]
  exact LinearMap.congr_fun h x

/-- The semifree resolution. -/
noncomputable def complex : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of R (Gen L n →₀ R))
    (fun n => ModuleCat.ofHom (dTot L n))
    fun n => ModuleCat.hom_ext (LinearMap.ext (dTot_dTot L n))

/-- The differential of the semifree resolution between consecutive degrees. -/
theorem complex_d (n : ℤ) : (complex L).d n (n + 1) = ModuleCat.ofHom (dTot L n) :=
  CochainComplex.of_d (fun n => ModuleCat.of R (Gen L n →₀ R))
    (fun n => ModuleCat.ofHom (dTot L n)) n

/-- The augmentation of the semifree resolution. -/
noncomputable def π : complex L ⟶ L where
  f n := ModuleCat.ofHom (fTot L n)
  comm' := by
    rintro n m (rfl : n + 1 = m)
    rw [complex_d]
    ext x
    exact (LinearMap.congr_fun (LinearMap.ext (fTot_dTot L n)) x).symm

/-- The augmentation of the semifree resolution is a quasi-isomorphism. -/
theorem quasiIso_π : QuasiIso (π L) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
  rw [quasiIsoAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  refine ShortComplex.quasiIso_of_moduleCat _ (fun z hz y hy => ?_) fun w hw => ?_
  · replace hz : dTot L (n + 1) z = 0 := by
      have := complex_d L (n + 1)
      exact (ConcreteCategory.congr_hom this z).symm.trans hz
    obtain ⟨k, z', rfl⟩ := exists_incl'_eq L (n := n + 1) z
    have hz' : (stage L k).d (n + 1) z' = 0 :=
      Finsupp.mapDomain_injective (incl_injective L k _)
        (((dTot_incl' L k _ z').symm.trans hz).trans Finsupp.mapDomain_zero.symm)
    refine ⟨Finsupp.single (⟨k, ⟨(z', y), hz', ?_⟩⟩ : Gen L n) (1 : R), ?_⟩
    · exact (fTot_incl' L k _ z').symm.trans hy.symm
    · refine (ConcreteCategory.congr_hom (complex_d L n) _).trans ?_
      change dTot L n (Finsupp.single _ (1 : R)) = _
      exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  · let g : Gen L (n + 1) := ⟨0, ⟨(0, w), map_zero _, (map_zero _).trans hw.symm⟩⟩
    refine ⟨Finsupp.single g (1 : R), ?_, 0, ?_⟩
    · refine (ConcreteCategory.congr_hom (complex_d L (n + 1)) _).trans ?_
      change dTot L (n + 1) (Finsupp.single g (1 : R)) = 0
      exact (Finsupp.linearCombination_single _ _ _).trans
        ((one_smul _ _).trans (map_zero _))
    · refine (map_zero _).trans (sub_eq_zero.2 ?_).symm
      change w = fTot L (n + 1) (Finsupp.single g (1 : R))
      exact ((Finsupp.linearCombination_single R (v := fun g : Gen L (n + 1) => g.2.1.2) (1 : R)
        g).trans (one_smul R (g.2.1.2 : L.X (n + 1)))).symm

/-- The components of a map out of the resolution, as linear maps on the free modules. -/
noncomputable def component {M : CochainComplex (ModuleCat.{u} R) ℤ} (φ : complex L ⟶ M) (n : ℤ) :
    (Gen L n →₀ R) →ₗ[R] M.X n :=
  (φ.f n).hom

/-- A null homotopy of a map `φ` on the stage `k`. -/
structure PartialHomotopy {M : CochainComplex (ModuleCat.{u} R) ℤ} (φ : complex L ⟶ M)
    (k : ℕ) where
  /-- The components. -/
  h : ∀ n, ((stage L k).G (n + 1) →₀ R) →ₗ[R] M.X n
  spec : ∀ n z, M.d n (n + 1) (h n z) + h (n + 1) ((stage L k).d (n + 1) z) =
    component L φ (n + 1) (incl' L k (n + 1) z)

variable {L} {M : CochainComplex (ModuleCat.{u} R) ℤ} {φ : complex L ⟶ M}

/-- A partial null homotopy of a map to an acyclic complex takes, on a new generator, a value
with prescribed differential. -/
theorem exists_value (hM : M.Acyclic) {k : ℕ} (H : PartialHomotopy L φ k) (n : ℤ)
    (p : (stage L k).New (n + 1)) :
    ∃ m : M.X n, M.d n (n + 1) m =
      component L φ (n + 1) (Finsupp.single (⟨k, p⟩ : Gen L (n + 1)) (1 : R)) -
        H.h (n + 1) p.1.1 := by
  have hex : (M.sc' n (n + 1) (n + 1 + 1)).Exact :=
    (M.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).1 (hM (n + 1))
  refine (ShortComplex.moduleCat_exact_iff _).1 hex _ ?_
  change M.d (n + 1) (n + 1 + 1) _ = 0
  rw [map_sub, sub_eq_zero]
  refine (ConcreteCategory.congr_hom (φ.comm (n + 1) (n + 1 + 1)) _).trans ?_
  rw [complex_d]
  change component L φ (n + 1 + 1) (dTot L (n + 1) (Finsupp.single _ 1)) = _
  rw [dTot, Finsupp.linearCombination_single, one_smul]
  exact ((H.spec (n + 1) p.1.1).symm.trans (by rw [p.2.1, map_zero, add_zero]))

/-- The components of a partial null homotopy extended to the following stage. -/
noncomputable def nextH (hM : M.Acyclic) {k : ℕ} (H : PartialHomotopy L φ k) (n : ℤ) :
    ((stage L (k + 1)).G (n + 1) →₀ R) →ₗ[R] M.X n :=
  Finsupp.linearCombination R (Sum.elim (fun s => H.h n (Finsupp.single s 1))
    fun p => (exists_value hM H n p).choose)

/-- The extended homotopy on an old generator. -/
theorem nextH_inlGen (hM : M.Acyclic) {k : ℕ} (H : PartialHomotopy L φ k) {n : ℤ}
    (s : (stage L k).G (n + 1)) (r : R) :
    nextH hM H n (Finsupp.single (inlGen L k s) r) = r • H.h n (Finsupp.single s 1) :=
  Finsupp.linearCombination_single _ _ _

/-- The extended homotopy on a new generator. -/
theorem nextH_inrGen (hM : M.Acyclic) {k : ℕ} (H : PartialHomotopy L φ k) {n : ℤ}
    (p : (stage L k).New (n + 1)) (r : R) :
    nextH hM H n (Finsupp.single (inrGen L k p) r) = r • (exists_value hM H n p).choose :=
  Finsupp.linearCombination_single _ _ _

/-- The extended homotopy restricts to the given one. -/
theorem nextH_mapDomain_inlGen (hM : M.Acyclic) {k : ℕ} (H : PartialHomotopy L φ k) (n : ℤ)
    (w : (stage L k).G (n + 1) →₀ R) :
    nextH hM H n (Finsupp.mapDomain (inlGen L k) w) = H.h n w := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | add z z' hz hz' => simp only [Finsupp.mapDomain_add, map_add, hz, hz']
  | single s r =>
    rw [Finsupp.mapDomain_single, nextH_inlGen, ← map_smul, Finsupp.smul_single_one]

/-- A partial null homotopy extended to the following stage. -/
noncomputable def PartialHomotopy.next (hM : M.Acyclic) {k : ℕ} (H : PartialHomotopy L φ k) :
    PartialHomotopy L φ (k + 1) where
  h := nextH hM H
  spec n z := by
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero]
    | add z z' hz hz' =>
      simp only [map_add]
      rw [← hz, ← hz']
      abel
    | single t r =>
      rcases eq_inlGen_or_inrGen L t with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · rw [nextH_inlGen, stage_d_inlGen, map_smul, map_smul, nextH_mapDomain_inlGen, ← smul_add,
          H.spec, ← map_smul, ← map_smul, Finsupp.smul_single_one, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      · rw [nextH_inrGen, stage_d_inrGen, map_smul, map_smul, nextH_mapDomain_inlGen, ← smul_add,
          (exists_value hM H n p).choose_spec, sub_add_cancel, ← map_smul,
          Finsupp.smul_single_one, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl

/-- The partial null homotopies on all stages. -/
noncomputable def partialHomotopy (hM : M.Acyclic) (φ : complex L ⟶ M) :
    ∀ k, PartialHomotopy L φ k
  | 0 => ⟨fun _ => 0, fun n z => by
      rw [show z = 0 from Finsupp.ext fun s => PEmpty.elim s]
      simp only [map_zero, add_zero]⟩
  | k + 1 => (partialHomotopy hM φ k).next hM

/-- The components of the null homotopy on the whole resolution. -/
noncomputable def hTot (hM : M.Acyclic) (φ : complex L ⟶ M) (n : ℤ) :
    (Gen L (n + 1) →₀ R) →ₗ[R] M.X n :=
  Finsupp.linearCombination R fun g =>
    (exists_value hM (partialHomotopy hM φ g.1) n g.2).choose

/-- The null homotopy on the resolution restricts to those on the stages. -/
theorem hTot_incl' (hM : M.Acyclic) (φ : complex L ⟶ M) :
    ∀ (k : ℕ) (n : ℤ) (z : (stage L k).G (n + 1) →₀ R),
      hTot hM φ n (incl' L k (n + 1) z) = (partialHomotopy hM φ k).h n z
  | 0, n, z => by
    rw [show z = 0 from Finsupp.ext fun s => PEmpty.elim s]
    simp only [map_zero]
  | k + 1, n, z => by
    have hk : (partialHomotopy hM φ (k + 1)).h n = nextH hM (partialHomotopy hM φ k) n := rfl
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | single t r =>
      rw [hk]
      rcases eq_inlGen_or_inrGen L t with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · have h := hTot_incl' hM φ k n (Finsupp.single s 1)
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
        rw [nextH_inlGen, ← h, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← map_smul,
          Finsupp.smul_single_one]
        rfl
      · rw [nextH_inrGen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        exact Finsupp.linearCombination_single _ _ _

/-- The components of the null homotopy, as morphisms out of the resolution. -/
noncomputable def hHom (hM : M.Acyclic) (φ : complex L ⟶ M) (n : ℤ) :
    (complex L).X (n + 1) ⟶ M.X n :=
  ModuleCat.ofHom (hTot hM φ n)

/-- The semifree resolution is K-projective. -/
theorem isKProjective_complex (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (complex L).IsKProjective := by
  refine ⟨fun {M} φ hM => ⟨?_⟩⟩
  refine { hom := fun i j => if h : j + 1 = i then eqToHom (congrArg (complex L).X h.symm) ≫
             hHom hM φ j else 0
           zero := fun i j h => dif_neg h
           comm := fun i => ?_ }
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by ring⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl), dif_pos rfl, dif_pos rfl,
    eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    HomologicalComplex.zero_f, add_zero, complex_d]
  ext x
  obtain ⟨k, z, rfl⟩ := exists_incl'_eq L (n := n + 1) x
  refine ((partialHomotopy hM φ k).spec n z).symm.trans ?_
  change _ = hTot hM φ (n + 1) (dTot L (n + 1) (incl' L k (n + 1) z)) +
    M.d n (n + 1) (hTot hM φ n (incl' L k (n + 1) z))
  rw [dTot_incl', hTot_incl', hTot_incl']
  exact add_comm _ _

end SemifreeResolution

/-- Every cochain complex of modules receives a quasi-isomorphism from a K-projective complex of
free modules. -/
theorem exists_isKProjective_free_quasiIso {R : Type u} [Ring R]
    (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (F : CochainComplex (ModuleCat.{u} R) ℤ) (f : F ⟶ L),
      F.IsKProjective ∧ (∀ n, Module.Free R (F.X n)) ∧ QuasiIso f :=
  ⟨SemifreeResolution.complex L, SemifreeResolution.π L,
    SemifreeResolution.isKProjective_complex L, fun _ => Module.Free.finsupp R R _,
    SemifreeResolution.quasiIso_π L⟩

end CochainComplex
