/-
The quantum grading of the homology of complexes over disoriented cobordisms.
-/
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.Homology
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The quantum grading of disoriented homology

Modulo the relations a combination of cobordisms has one part of each degree, so the chains split
by quantum degree, and when the differential keeps it the homology is the direct sum of its parts.
A homogeneous map moves the parts by its degree.

## Main results

* `ClarkMorrisonWalker.isInternal_homologyPart`: homology is the direct sum of its parts.
* `ClarkMorrisonWalker.map_chainsD_le_of_mem_ofDegree`: entries of degree zero keep the degree.
* `ClarkMorrisonWalker.IsHomogeneous.map_homologyPart_le`: the parts are moved by the degree.
-/

noncomputable section

open CategoryTheory

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}

section cycles

/-- The chains in one height: cobordisms from the empty smoothing to each summand. -/
abbrev Chains (C : CochainComplex (Mat_ (DisCob R ω)) ℤ) (r : ℤ) : ModuleCat.{1} R :=
  (DisCob.sumFunctor R ω).obj (C.X r)

variable (C : CochainComplex (Mat_ (DisCob R ω)) ℤ) (s : ∀ r, (C.X r).ι → ℤ)

/-- The differential on chains. -/
abbrev chainsD (r r' : ℤ) : Chains C r →ₗ[R] Chains C r' :=
  ((DisCob.sumFunctor R ω).map (C.d r r')).hom

/-- A cycle as an element of the cycles of the complex of modules. -/
def cycleLift (r : ℤ) : LinearMap.ker (chainsD C r (r + 1)) →ₗ[R]
    ((khChains R ω).obj C).cycles r :=
  (((khChains R ω).obj C).liftCycles
    (ModuleCat.ofHom (LinearMap.ker (chainsD C r (r + 1))).subtype) (r + 1)
    (CochainComplex.next ℤ r) (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))).hom

/-- The chain of a lifted cycle. -/
theorem iCycles_cycleLift {r : ℤ} (x : LinearMap.ker (chainsD C r (r + 1))) :
    ((khChains R ω).obj C).iCycles r (cycleLift C r x) = x.1 :=
  congr($(((khChains R ω).obj C).liftCycles_i
    (ModuleCat.ofHom (LinearMap.ker (chainsD C r (r + 1))).subtype) (r + 1)
    (CochainComplex.next ℤ r) (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))).hom x)

/-- The class in homology of a cycle. -/
def cycleClass (r : ℤ) : LinearMap.ker (chainsD C r (r + 1)) →ₗ[R] (khFunctor R ω r).obj C :=
  (((khChains R ω).obj C).homologyπ r).hom ∘ₗ cycleLift C r

variable {C} in
/-- An element of the cycles of the complex of modules is a lifted cycle. -/
theorem exists_cycleLift_eq {r : ℤ} (z : ((khChains R ω).obj C).cycles r) :
    ∃ x : LinearMap.ker (chainsD C r (r + 1)),
      x.1 = ((khChains R ω).obj C).iCycles r z ∧ cycleLift C r x = z := by
  refine ⟨⟨((khChains R ω).obj C).iCycles r z,
    congr($(((khChains R ω).obj C).iCycles_d r (r + 1)).hom z)⟩, rfl, ?_⟩
  exact (ModuleCat.mono_iff_injective _).1 inferInstance (iCycles_cycleLift C _)

/-- The cycles of quantum degree `j`. -/
def homogeneousCycles (r j : ℤ) : Submodule R (Chains C r) :=
  homogeneousChains (C.X r) (s r) j ⊓ LinearMap.ker (chainsD C r (r + 1))

/-- The classes of the cycles of a degree are the part of that degree. -/
theorem map_cycleClass_eq_homologyPart (r j : ℤ) :
    LinearMap.range (cycleClass C r ∘ₗ
      Submodule.inclusion (inf_le_right : homogeneousCycles C s r j ≤ _)) =
      homologyPart C s r j := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hx'⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    refine (congrArg (· ∈ homogeneousChains (C.X r) (s r) j)
      (iCycles_cycleLift C ⟨x, hx'⟩)).mpr hx
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, e⟩ := exists_cycleLift_eq z
    exact ⟨⟨x.1, hx ▸ hz, x.2⟩, congrArg (((khChains R ω).obj C).homologyπ r) e⟩

/-- A cycle has class zero exactly when it is a boundary. -/
theorem cycleClass_eq_zero_iff {r : ℤ} (x : LinearMap.ker (chainsD C r (r + 1))) :
    cycleClass C r x = 0 ↔ ∃ u : Chains C (r - 1), chainsD C (r - 1) r u = x.1 := by
  let K := (khChains R ω).obj C
  constructor
  · intro hx
    have hexact := (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (K.toCycles (r - 1) r) (K.homologyπ r) (K.toCycles_comp_homologyπ _ _))
      (K.homologyIsCokernel (r - 1) r (CochainComplex.prev ℤ r)))
    obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1 hexact _ hx
    refine ⟨u, (congr($(K.toCycles_i (r - 1) r).hom u)).symm.trans ?_⟩
    exact (congrArg (K.iCycles r) hu).trans (iCycles_cycleLift C x)
  · rintro ⟨u, hu⟩
    refine Eq.trans (congrArg (K.homologyπ r) ((ModuleCat.mono_iff_injective (K.iCycles r)).1
      inferInstance (a₂ := K.toCycles (r - 1) r u) ?_))
      congr($(K.toCycles_comp_homologyπ (r - 1) r).hom u)
    exact (iCycles_cycleLift C x).trans
      (hu.symm.trans (congr($(K.toCycles_i (r - 1) r).hom u)).symm)

end cycles

section chains

variable {M N : Mat_ (DisCob R ω)} {s : M.ι → ℤ} {t : N.ι → ℤ}

variable (M s) in
/-- The part of quantum degree `j` of a chain. -/
def chainsPart (j : ℤ) :
    (DisCob.sumFunctor R ω).obj M →ₗ[R] (DisCob.sumFunctor R ω).obj M :=
  LinearMap.pi fun p =>
    DisCob.degreePart R ω DisorientedSmoothing.empty (DisCob.smoothing (M.X p)) (j - s p) ∘ₗ
      LinearMap.proj p

/-- A chain of degree `k` is its own part of that degree and has no other. -/
theorem chainsPart_of_mem {j k : ℤ} {v : (DisCob.sumFunctor R ω).obj M}
    (hv : v ∈ homogeneousChains M s k) :
    chainsPart M s j v = if k = j then v else 0 := by
  funext p
  refine (DisCob.degreePart_of_mem (Submodule.mem_pi.1 hv p (Set.mem_univ p))).trans ?_
  by_cases h : k = j
  · exact (if_pos (by rw [h])).trans (congrFun (if_pos h) p).symm
  · exact (if_neg fun e => h (sub_left_inj.1 e)).trans
      (congrFun (if_neg h : (if k = j then v else 0) = 0) p).symm

variable (M s) in
/-- Every chain is a sum of homogeneous ones. -/
theorem iSup_homogeneousChains_eq_top : ⨆ j, homogeneousChains M s j = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun v => ?_
  let O : ∀ p, ℤ → Submodule R ((DisCob.emptyTautological R ω).obj (M.X p)) := fun p n =>
    DisCob.ofDegree R ω n DisorientedSmoothing.empty (DisCob.smoothing (M.X p))
  have hO : ∀ p, ⨆ n, O p n = ⊤ := fun p => DisCob.iSup_ofDegree_eq_top _ _
  let single := LinearMap.single R fun p => (DisCob.emptyTautological R ω).obj (M.X p)
  have hle : ∀ p n, (O p n).map (single p) ≤ homogeneousChains M s (n + s p) := by
    rintro p n _ ⟨a, ha, rfl⟩
    refine Submodule.mem_pi.2 fun q _ => ?_
    by_cases h : q = p
    · subst h
      show Pi.single (M := fun p => (DisCob.emptyTautological R ω).obj (M.X p)) q a q ∈
        O q (n + s q - s q)
      rw [Pi.single_eq_same, add_sub_cancel_right]
      exact ha
    · show Pi.single (M := fun p => (DisCob.emptyTautological R ω).obj (M.X p)) p a q ∈ O q _
      rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  have hv : v = ∑ p, single p (v p) :=
    (Finset.univ_sum_single (M := fun p => (DisCob.emptyTautological R ω).obj (M.X p)) v).symm
  rw [hv]
  refine sum_mem fun p _ => ?_
  have h : single p (v p) ∈ (⨆ n, O p n).map (single p) :=
    Submodule.mem_map_of_mem (hO p ▸ Submodule.mem_top)
  rw [Submodule.map_iSup] at h
  exact iSup_le (fun n => (hle p n).trans
    (le_iSup (fun j => homogeneousChains M s j) (n + s p))) h

/-- A chain is the sum of finitely many of its parts. -/
theorem exists_sum_chainsPart (v : (DisCob.sumFunctor R ω).obj M) :
    ∃ A : Finset ℤ, (∀ k, chainsPart M s k v ∈ homogeneousChains M s k) ∧
      ∑ k ∈ A, chainsPart M s k v = v := by
  classical
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1
    ((iSup_homogeneousChains_eq_top M s).symm ▸ Submodule.mem_top)
  have hk : ∀ k, chainsPart M s k v = f k := by
    intro k
    rw [← hsum, map_finsuppSum, Finsupp.sum_eq_single k]
    · rw [chainsPart_of_mem (hf k), if_pos rfl]
    · intro i _ hi
      rw [chainsPart_of_mem (hf i), if_neg hi]
    · simp
  exact ⟨f.support, fun k => hk k ▸ hf k, (Finset.sum_congr rfl fun k _ => hk k).trans hsum⟩

/-- A matrix of entries of degree `n` moves the chains of each degree by `n`. -/
theorem sumFunctor_map_mem_homogeneousChains {n : ℤ} (x : M ⟶ N)
    (hx : ∀ p q, x p q ∈ DisCob.ofDegree R ω (n + s p - t q) (DisCob.smoothing (M.X p))
      (DisCob.smoothing (N.X q)))
    {j : ℤ} {v : (DisCob.sumFunctor R ω).obj M} (hv : v ∈ homogeneousChains M s j) :
    (DisCob.sumFunctor R ω).map x v ∈ homogeneousChains N t (j + n) := by
  refine Submodule.mem_pi.2 fun q _ => ?_
  let O : Submodule R ((DisCob.emptyTautological R ω).obj (N.X q)) :=
    DisCob.ofDegree R ω (j + n - t q) DisorientedSmoothing.empty (DisCob.smoothing (N.X q))
  refine (congrArg (· ∈ O) (matrixAct_apply x v q)).mpr ?_
  exact sum_mem fun p _ =>
    DisCob.comp_mem_ofDegree (by ring) (Submodule.mem_pi.1 hv p (Set.mem_univ p)) (hx p q)

/-- A linear map that keeps the degree commutes with the parts. -/
theorem chainsPart_map {D : (DisCob.sumFunctor R ω).obj M →ₗ[R] (DisCob.sumFunctor R ω).obj N}
    (hD : ∀ j, (homogeneousChains M s j).map D ≤ homogeneousChains N t j) (j : ℤ)
    (v : (DisCob.sumFunctor R ω).obj M) :
    D (chainsPart M s j v) = chainsPart N t j (D v) := by
  have hv : v ∈ ⨆ k, homogeneousChains M s k :=
    (iSup_homogeneousChains_eq_top M s).symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | mem k a ha =>
    rw [chainsPart_of_mem ha, chainsPart_of_mem (hD k (Submodule.mem_map_of_mem ha))]
    split_ifs <;> simp

end chains

variable {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ} {s : ∀ r, (C.X r).ι → ℤ}
  {s' : ∀ r, (C'.X r).ι → ℤ}

/-- A differential whose entries have degree zero for the shifts keeps the quantum degree of the
chains. -/
theorem map_chainsD_le_of_mem_ofDegree
    (hd : ∀ r r' p q, C.d r r' p q ∈ DisCob.ofDegree R ω (s r p - s r' q)
      (DisCob.smoothing ((C.X r).X p)) (DisCob.smoothing ((C.X r').X q))) (r r' j : ℤ) :
    (homogeneousChains (C.X r) (s r) j).map (chainsD C r r') ≤
      homogeneousChains (C.X r') (s r') j := by
  rintro _ ⟨v, hv, rfl⟩
  have h := sumFunctor_map_mem_homogeneousChains (n := 0) (C.d r r')
    (fun p q => by rw [zero_add]; exact hd r r' p q) hv
  rwa [add_zero] at h

/-- **Homology is the direct sum of its parts when the differential keeps the quantum degree.** -/
theorem isInternal_homologyPart
    (hd : ∀ r r' j, (homogeneousChains (C.X r) (s r) j).map (chainsD C r r') ≤
      homogeneousChains (C.X r') (s r') j) (r : ℤ) :
    DirectSum.IsInternal fun j => homologyPart C s r j := by
  have hpart : ∀ j, homologyPart C s r j =
      ((homogeneousChains (C.X r) (s r) j).comap
        (LinearMap.ker (chainsD C r (r + 1))).subtype).map (cycleClass C r) := by
    intro j
    rw [← map_cycleClass_eq_homologyPart]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1, x.2.2⟩, x.2.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.1, hx, x.2⟩, rfl⟩
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun y hy hy' => ?_)
    (eq_top_iff.2 fun y _ => ?_)
  · rw [hpart] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hle : ⨆ (k : ℤ) (_ : k ≠ j), homologyPart C s r k ≤
        (LinearMap.ker (chainsPart (C.X r) (s r) j ∘ₗ
          (LinearMap.ker (chainsD C r (r + 1))).subtype)).map (cycleClass C r) := by
      refine iSup₂_le fun k hk => (hpart k).trans_le (Submodule.map_mono fun x hx => ?_)
      exact (chainsPart_of_mem hx).trans (if_neg hk)
    obtain ⟨w, hw, hwz⟩ := hle hy'
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff C (z - w)).1 (by rw [map_sub, hwz, sub_self])
    refine (cycleClass_eq_zero_iff C z).2 ⟨chainsPart (C.X (r - 1)) (s (r - 1)) j u, ?_⟩
    rw [chainsPart_map (hd (r - 1) r), hu]
    show chainsPart (C.X r) (s r) j (z.1 - w.1) = _
    rw [map_sub, show chainsPart (C.X r) (s r) j w.1 = 0 from hw, sub_zero]
    exact (chainsPart_of_mem hz).trans (if_pos rfl)
  · obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (((khChains R ω).obj C).homologyπ r)).1
      inferInstance y
    obtain ⟨x, -, rfl⟩ := exists_cycleLift_eq z
    obtain ⟨A, hA, hsum⟩ := exists_sum_chainsPart (s := s r) x.1
    have hker : ∀ k, chainsPart (C.X r) (s r) k x.1 ∈ LinearMap.ker (chainsD C r (r + 1)) := by
      intro k
      rw [LinearMap.mem_ker, chainsPart_map (hd r (r + 1)), LinearMap.mem_ker.1 x.2, map_zero]
    let K := LinearMap.ker (chainsD C r (r + 1))
    have hx : x = ∑ k ∈ A, (⟨_, hker k⟩ : K) := by
      refine Subtype.ext (hsum.symm.trans ?_)
      exact (map_sum K.subtype (fun k => (⟨_, hker k⟩ : K)) A).symm
    show cycleClass C r x ∈ _
    rw [hx, map_sum]
    exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k
      ((hpart k).symm ▸ Submodule.mem_map_of_mem (hA k))

/-- A homogeneous chain map moves the parts by its degree. -/
theorem IsHomogeneous.map_homologyPart_le {φ : C ⟶ C'} {n : ℤ}
    (hφ : IsHomogeneous φ s s' n) (r j : ℤ) :
    (homologyPart C s r j).map ((khFunctor R ω r).map φ).hom ≤
      homologyPart C' s' r (j + n) := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨HomologicalComplex.cyclesMap ((khChains R ω).map φ) r z, ?_, ?_⟩
  · refine Eq.mpr (congrArg (· ∈ homogeneousChains (C'.X r) (s' r) (j + n))
      (congr($(HomologicalComplex.cyclesMap_i ((khChains R ω).map φ) r).hom z))) ?_
    exact sumFunctor_map_mem_homogeneousChains (φ.f r) (hφ r) hz
  · exact (congr($(HomologicalComplex.homologyπ_naturality ((khChains R ω).map φ) r).hom z)).symm

end ClarkMorrisonWalker

end
