/-
The homology over a commutative ring of the Khovanov complex of a link diagram is the direct sum
of its parts of each degree.
-/
import Canon.Lemmas.BarNatan.BracketDegree
import Canon.Lemmas.BarNatan.CrossinglessOver

/-!
# The bigrading of the Khovanov homology over a ring

Over a commutative ring `R`, every chain of the Khovanov complex of an oriented link diagram is,
in only one way, a finite sum of homogeneous chains of different degrees, and the differential
respects the degrees once the degrees of the chain module in homological degree `n` are raised
by `n`.  So the homology in every degree `i` is the internal direct sum of the submodules
`H^{i,j}` of the classes of the homogeneous cycles.

## Main results

* `BarNatan.isInternal_map_comap_over`: the homology of a graded complex of `R`-modules is
  graded.
* `BarNatan.isInternal_homologyPartOver`: the statement for the complex over `R` of a formal
  complex over `Cob³/l(∅)` whose differentials have homogeneous entries of degree `-1`.
* `BarNatan.isInternal_khovanovHomologyPartOver`: the homology over `R` in degree `i` of the
  Khovanov complex of a link diagram is the internal direct sum of the submodules `H^{i,j}`.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- A class of the homology of a complex of `R`-modules vanishes only for the cycles that are
boundaries. -/
theorem exists_d_eq_of_homologyπ_eq_zero_over (K : CochainComplex (ModuleCat.{0} R) ℤ) (j i : ℤ)
    (hji : j + 1 = i) (c : K.cycles i) (hc : (K.homologyπ i).hom c = 0) :
    ∃ y : K.X j, (K.d j i).hom y = (K.iCycles i).hom c := by
  have hex : (ShortComplex.mk (K.toCycles j i) (K.homologyπ i)
      (K.toCycles_comp_homologyπ j i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel j i (by simp [← hji]))
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c hc
  refine ⟨y, ?_⟩
  have h1 : (K.d j i).hom y = (K.iCycles i).hom ((K.toCycles j i).hom y) := by
    rw [← K.toCycles_i j i]
    rfl
  rw [h1]
  exact congrArg _ hy

/-- **The homology of a graded complex of `R`-modules is graded.**  Let the chain modules of a
complex carry families of submodules `P n q`, the chains of degree `q`, such that every chain is
a finite sum of chains of different degrees in only one way, and let the differential respect
the degrees.  Then every homology module is the internal direct sum of the submodules of the
classes of the cycles of degree `q`. -/
theorem isInternal_map_comap_over (K : CochainComplex (ModuleCat.{0} R) ℤ) (j i : ℤ)
    (hji : j + 1 = i) (P : ∀ n : ℤ, ℤ → Submodule R (K.X n))
    (hdec : ∀ (n : ℤ) (z : K.X n), ∃ (s : Finset ℤ) (v : ℤ → K.X n),
      (∀ q, v q ∈ P n q) ∧ ∑ q ∈ s, v q = z)
    (hind : ∀ (n : ℤ) (s : Finset ℤ) (v : ℤ → K.X n), (∀ q ∈ s, v q ∈ P n q) →
      ∑ q ∈ s, v q = 0 → ∀ q ∈ s, v q = 0)
    (hd : ∀ (n q : ℤ) (z : K.X n), z ∈ P n q → (K.d n (n + 1)).hom z ∈ P (n + 1) q) :
    DirectSum.IsInternal fun q : ℤ =>
      ((P i q).comap (K.iCycles i).hom).map (K.homologyπ i).hom := by
  subst hji
  classical
  have hinj : Function.Injective (K.iCycles (j + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hsurj : Function.Surjective (K.homologyπ (j + 1)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hdd : ∀ c : K.cycles (j + 1),
      (K.d (j + 1) (j + 1 + 1)).hom ((K.iCycles (j + 1)).hom c) = 0 := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d (j + 1) (j + 1 + 1))) c
  have hex : ∀ z : K.X (j + 1), (K.d (j + 1) (j + 1 + 1)).hom z = 0 →
      ∃ c : K.cycles (j + 1), (K.iCycles (j + 1)).hom c = z := by
    intro z hz
    have hex : (ShortComplex.mk (K.iCycles (j + 1)) (K.d (j + 1) (j + 1 + 1))
        (K.iCycles_d (j + 1) (j + 1 + 1))).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel (j + 1) (j + 1 + 1) (by simp))
    exact (ShortComplex.moduleCat_exact_iff _).1 hex z hz
  have hto : ∀ y : K.X j, (K.iCycles (j + 1)).hom ((K.toCycles j (j + 1)).hom y) =
      (K.d j (j + 1)).hom y := fun y =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i j (j + 1))) y
  have hπ : ∀ y : K.X j, (K.homologyπ (j + 1)).hom ((K.toCycles j (j + 1)).hom y) = 0 :=
    fun y => LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ j (j + 1))) y
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hv0 => ?_
    have hc : ∀ q, ∃ c : K.cycles (j + 1), q ∈ s →
        ((K.iCycles (j + 1)).hom c ∈ P (j + 1) q ∧ (K.homologyπ (j + 1)).hom c = v q) := by
      intro q
      by_cases hq : q ∈ s
      · obtain ⟨c, hc, hcv⟩ := hv q hq
        exact ⟨c, fun _ => ⟨hc, hcv⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose c hc using hc
    have h0 : (K.homologyπ (j + 1)).hom (∑ q ∈ s, c q) = 0 := by
      rw [map_sum, ← hv0]
      exact Finset.sum_congr rfl fun q hq => (hc q hq).2
    obtain ⟨y, hy⟩ := exists_d_eq_of_homologyπ_eq_zero_over R K j (j + 1) rfl _ h0
    obtain ⟨s', w, hw, rfl⟩ := hdec j y
    let u : ℤ → K.X (j + 1) := fun q =>
      (if q ∈ s then (K.iCycles (j + 1)).hom (c q) else 0) -
        (if q ∈ s' then (K.d j (j + 1)).hom (w q) else 0)
    have hu : ∀ q ∈ s ∪ s', u q ∈ P (j + 1) q := by
      intro q _
      refine Submodule.sub_mem _ ?_ ?_
      · split_ifs with hq
        · exact (hc q hq).1
        · exact Submodule.zero_mem _
      · split_ifs with hq
        · exact hd j q _ (hw q)
        · exact Submodule.zero_mem _
    have hu0 : ∑ q ∈ s ∪ s', u q = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, ← map_sum, ← map_sum,
        hy, sub_self]
    intro q hq
    have h1 : u q = 0 := hind (j + 1) (s ∪ s') u hu hu0 q (Finset.mem_union_left _ hq)
    have h2 : (K.iCycles (j + 1)).hom (c q) =
        (K.d j (j + 1)).hom (if q ∈ s' then w q else 0) := by
      have h3 : (K.iCycles (j + 1)).hom (c q) -
          (if q ∈ s' then (K.d j (j + 1)).hom (w q) else 0) = 0 := by
        have := h1
        simp only [u, if_pos hq] at this
        exact this
      rw [sub_eq_zero] at h3
      rw [h3]
      split_ifs
      · rfl
      · exact (map_zero _).symm
    have h4 : c q = (K.toCycles j (j + 1)).hom (if q ∈ s' then w q else 0) :=
      hinj (h2.trans (hto _).symm)
    rw [← (hc q hq).2, h4]
    exact hπ _
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨c, rfl⟩ := hsurj x
    obtain ⟨s, z, hz, hsum⟩ := hdec (j + 1) ((K.iCycles (j + 1)).hom c)
    have hdz : ∀ q ∈ s, (K.d (j + 1) (j + 1 + 1)).hom (z q) = 0 := by
      refine hind (j + 1 + 1) s (fun q => (K.d (j + 1) (j + 1 + 1)).hom (z q))
        (fun q _ => hd (j + 1) q _ (hz q)) ?_
      rw [← map_sum, hsum]
      exact hdd c
    have hc : ∀ q, ∃ c' : K.cycles (j + 1), q ∈ s → (K.iCycles (j + 1)).hom c' = z q := by
      intro q
      by_cases hq : q ∈ s
      · obtain ⟨c', hc'⟩ := hex (z q) (hdz q hq)
        exact ⟨c', fun _ => hc'⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose c' hc' using hc
    have hcsum : c = ∑ q ∈ s, c' q := by
      refine hinj ?_
      rw [map_sum, ← hsum]
      exact Finset.sum_congr rfl fun q hq => (hc' q hq).symm
    rw [hcsum, map_sum]
    refine Submodule.sum_mem _ fun q hq => Submodule.mem_iSup_of_mem q ?_
    exact Submodule.mem_map.2
      ⟨c' q, Submodule.mem_comap.2 (by rw [hc' q hq]; exact hz q), rfl⟩

/-- The element of a finite direct sum of `R`-modules with prescribed components. -/
theorem exists_π_eq_over {J : Type} [Fintype J] (f : J → ModuleCat.{0} R) (v : ∀ b, f b) :
    ∃ z : (⨁ f : ModuleCat.{0} R), ∀ b, (Limits.biproduct.π f b).hom z = v b := by
  refine ⟨(Limits.biproduct.lift fun b => ModuleCat.ofHom
    (LinearMap.toSpanSingleton R (f b) (v b))).hom (1 : R), fun b => ?_⟩
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.biproduct.lift_π
    (fun b => ModuleCat.ofHom (LinearMap.toSpanSingleton R (f b) (v b))) b)) (1 : R)
  refine h.trans ?_
  rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  exact one_smul R (v b)

/-- Two elements of a finite direct sum of `R`-modules with the same components are equal. -/
theorem eq_of_π_eq_over {J : Type} [Fintype J] (f : J → ModuleCat.{0} R)
    (x y : (⨁ f : ModuleCat.{0} R))
    (hxy : ∀ b, (Limits.biproduct.π f b).hom x = (Limits.biproduct.π f b).hom y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_π_eq_zero_over R f _ fun b => by rw [map_sub, hxy b, sub_self])

/-- If every element of each summand is a finite sum of elements of the submodules `Q p q`, one
for each `q`, then every element of a finite direct sum of `R`-modules is a finite sum of
elements `v q` whose components lie in the submodules `Q p q`. -/
theorem exists_sum_eq_of_forall_π_mem_over {J : Type} [Fintype J] (f : J → ModuleCat.{0} R)
    (Q : ∀ p, ℤ → Submodule R (f p))
    (hQ : ∀ p (w : f p), ∃ (s : Finset ℤ) (u : ℤ → f p),
      (∀ q, u q ∈ Q p q) ∧ ∑ q ∈ s, u q = w)
    (z : (⨁ f : ModuleCat.{0} R)) :
    ∃ (s : Finset ℤ) (v : ℤ → (⨁ f : ModuleCat.{0} R)),
      (∀ q p, (Limits.biproduct.π f p).hom (v q) ∈ Q p q) ∧ ∑ q ∈ s, v q = z := by
  classical
  choose s u hu hsum using fun p => hQ p ((Limits.biproduct.π f p).hom z)
  have hv : ∀ q, ∃ v : (⨁ f : ModuleCat.{0} R),
      ∀ p, (Limits.biproduct.π f p).hom v = if q ∈ s p then u p q else 0 :=
    fun q => exists_π_eq_over R f _
  choose v hv using hv
  refine ⟨Finset.univ.biUnion s, v, fun q p => ?_, eq_of_π_eq_over R f _ _ fun p => ?_⟩
  · rw [hv q p]
    split_ifs
    · exact hu p q
    · exact Submodule.zero_mem _
  · rw [map_sum, ← hsum p]
    simp only [hv]
    rw [Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem s (Finset.mem_univ p))]

/-- If the submodules `Q p q` of each summand are independent, so are the submodules of the
elements of a finite direct sum of `R`-modules whose components lie in the `Q p q`. -/
theorem eq_zero_of_sum_eq_zero_of_forall_π_mem_over {J : Type} [Fintype J]
    (f : J → ModuleCat.{0} R) (Q : ∀ p, ℤ → Submodule R (f p))
    (hQ : ∀ p (s : Finset ℤ) (u : ℤ → f p), (∀ q ∈ s, u q ∈ Q p q) → ∑ q ∈ s, u q = 0 →
      ∀ q ∈ s, u q = 0)
    (s : Finset ℤ) (v : ℤ → (⨁ f : ModuleCat.{0} R))
    (hv : ∀ q ∈ s, ∀ p, (Limits.biproduct.π f p).hom (v q) ∈ Q p q) (h0 : ∑ q ∈ s, v q = 0) :
    ∀ q ∈ s, v q = 0 := by
  intro q hq
  refine eq_zero_of_π_eq_zero_over R f _ fun p => ?_
  refine hQ p s (fun q => (Limits.biproduct.π f p).hom (v q)) (fun q hq => hv q hq p) ?_ q hq
  rw [← map_sum, h0, map_zero]

/-- Every element of the free `R`-module on the states of a smoothing is a finite sum of
elements `u j` of the parts of degree `j - g`. -/
theorem Smoothing.exists_sum_eq_of_mem_statePartOver (O : Smoothing 0) (g : ℤ)
    (w : Finset O.Loop → R) :
    ∃ (s : Finset ℤ) (u : ℤ → Finset O.Loop → R),
      (∀ j, u j ∈ O.statePartOver R (j - g)) ∧ ∑ j ∈ s, u j = w := by
  classical
  refine ⟨Finset.univ.image fun S : Finset O.Loop => O.stateDegree S + g,
    fun j => (fun S => if O.stateDegree S = j - g then w S else 0 : Finset O.Loop → R),
    fun j S hS => ?_, ?_⟩
  · by_contra hne
    exact hS (if_neg hne)
  · funext S
    refine (Finset.sum_apply S _ _).trans ?_
    rw [Finset.sum_eq_single (O.stateDegree S + g)]
    · exact if_pos (by ring)
    · intro j _ hj
      exact if_neg fun hS => hj (by rw [hS]; ring)
    · intro hn
      exact absurd (Finset.mem_image.2 ⟨S, Finset.mem_univ _, rfl⟩) hn

/-- Elements of the parts of different degrees of the free `R`-module on the states of a
smoothing are independent. -/
theorem Smoothing.eq_zero_of_sum_eq_zero_of_mem_statePartOver (O : Smoothing 0) (g : ℤ)
    (s : Finset ℤ) (u : ℤ → Finset O.Loop → R) (hu : ∀ j ∈ s, u j ∈ O.statePartOver R (j - g))
    (h0 : ∑ j ∈ s, u j = 0) : ∀ j ∈ s, u j = 0 := by
  classical
  intro j₀ hj₀
  funext S
  by_contra hne
  have hS : O.stateDegree S = j₀ - g := hu j₀ hj₀ S hne
  have h2 := (Finset.sum_apply S s u).symm.trans (congrFun h0 S)
  rw [Finset.sum_eq_single j₀] at h2
  · exact hne h2
  · intro j hj hjne
    by_contra hne'
    have hS' : O.stateDegree S = j - g := hu j hj S hne'
    exact hjne (by omega)
  · intro hn
    exact absurd hj₀ hn

/-- **The homology over `R` of a formal complex with differentials of degree `-1` is graded.**
Let every matrix entry of the differentials of a formal complex `Ω` over `Cob³/l(∅)` be
homogeneous of degree `-1`, and call a chain of homological degree `n` of the complex over `R`
of `Ω` homogeneous of degree `j` when all its components lie in the parts of degree `j - (n + c)`
of the graded modules of the summands.  Then the homology in degree `i` is the internal direct
sum, over `j`, of the submodules of the classes of the cycles that are homogeneous of degree
`j`. -/
theorem isInternal_homologyPartOver (Ω : Kom (Mat_ (Cob3l 0)))
    (hΩ : ∀ (n : ℤ) (a : (Ω.obj.X n).ι) (b : (Ω.obj.X (n + 1)).ι),
      Ω.obj.d n (n + 1) a b ∈ Cob3l.homogeneous ((Ω.obj.X n).X a).smoothing
        ((Ω.obj.X (n + 1)).X b).smoothing (-1))
    (c i : ℤ) :
    DirectSum.IsInternal fun j : ℤ => homologyPartOver R Ω i (j - (i + c)) :=
  isInternal_map_comap_over R (tqftComplexOver R Ω) (i - 1) i (by ring)
    (fun n j => homogeneousChainsOver R Ω n (j - (n + c)))
    (fun n z => by
      obtain ⟨s, v, hv, hsum⟩ := exists_sum_eq_of_forall_π_mem_over R
        (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj ((Ω.obj.X n).X p))
        (fun p j => ((khovanovTQFTOver R).obj ((Ω.obj.X n).X p)).part (j - (n + c)))
        (fun p w => Smoothing.exists_sum_eq_of_mem_statePartOver R _ (n + c) w) z
      exact ⟨s, v, fun j => (mem_iInf_comap_π_iff_over R _ _ _).2 (hv j), hsum⟩)
    (fun n s v hv h0 => eq_zero_of_sum_eq_zero_of_forall_π_mem_over R
      (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj ((Ω.obj.X n).X p))
      (fun p j => ((khovanovTQFTOver R).obj ((Ω.obj.X n).X p)).part (j - (n + c)))
      (fun p s u hu h0 => Smoothing.eq_zero_of_sum_eq_zero_of_mem_statePartOver R _ (n + c) s u
        hu h0) s v
      (fun j hj => (mem_iInf_comap_π_iff_over R _ _ _).1 (hv j hj)) h0)
    (fun n j z hz => (mem_iInf_comap_π_iff_over R _ _ _).2 fun p => by
      have hp := π_lift_map_mem_part_over R (Ω.obj.d n (n + 1)) (-1) (j - (n + c)) (hΩ n) z
        ((mem_iInf_comap_π_iff_over R _ _ _).1 hz) p
      rwa [show j - (n + c) + -1 = j - (n + 1 + c) by ring] at hp)

/-- **The Khovanov homology over `R` of a link diagram is bigraded.**  For every oriented link
diagram, every commutative ring `R` and every homological degree `i`, the homology in degree `i`
of the Khovanov complex over `R` is the internal direct sum of its submodules `H^{i,j}`: every
class is a finite sum of classes of different degrees `j`, in only one way. -/
theorem isInternal_khovanovHomologyPartOver (D : OrientedTangleDiagram [])
    (lo : LinearOrder D.Crossing) (so : LinearOrder D.State) (i : ℤ) :
    DirectSum.IsInternal fun j : ℤ => khovanovHomologyPartOver R D lo so i j := by
  have h := isInternal_homologyPartOver R ((toKob 0).obj (khovanovBracket D lo so))
    (toKob_khovanovBracket_d_mem_homogeneous D lo so) ((D.numPositive : ℤ) - D.numNegative) i
  have e : ∀ j : ℤ, j - (i + ((D.numPositive : ℤ) - D.numNegative)) =
      j - (i + D.numPositive - D.numNegative) := fun j => by ring
  simp only [e] at h
  exact h

end BarNatan
