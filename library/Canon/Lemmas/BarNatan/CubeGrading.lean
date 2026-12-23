/-
The complex of abelian groups of the cube of a link diagram is graded, and so is its homology.
-/
import Canon.Lemmas.BarNatan.CubeChains
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.BracketInvariance
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp

/-!
# The grading of the homology of the cube of a link diagram

Khovanov's topological field theory has values in graded abelian groups, and the edge
cobordisms of the cube of a link diagram are saddles, of degree `-1`.  So the differential of
the complex of abelian groups of the cube lowers by one the degree of a chain all of whose
components are homogeneous, and after the shift of the degrees by the homological degree the
complex is a complex of graded abelian groups.

* `BarNatan.exists_toKob_obj_khovanovBracket`: the bracket of an oriented tangle diagram,
  regarded within `Kob`, is the formal complex of its cube.
* `BarNatan.isInternal_map_comap`: the homology of a graded complex of abelian groups is the
  internal direct sum of the subgroups of the classes of the homogeneous cycles.
* `BarNatan.π_cubeComplex_d_mem_part`: the differential of the complex of the cube lowers the
  degree by one.
* `BarNatan.isInternal_map_comap_cubeComplex`: the homology of the cube of a link diagram is
  the internal direct sum of the subgroups of the classes of the homogeneous cycles.
* `BarNatan.exists_linearEquiv_map_comap_eq_map`,
  `BarNatan.exists_linearEquiv_mem_iInf_comap_π_iff`: a degree between two vanishing
  differentials, and a direct sum with a single summand.
* `BarNatan.exists_linearEquiv_map_map_comap_cubeComplex`: for two choices of the orders of the
  crossings and of the states, an isomorphism of the homology groups that carries the classes
  of the homogeneous cycles of every degree onto each other.
-/

open CategoryTheory

namespace BarNatan

/-- The cube of an oriented tangle diagram commutes, and its bracket, regarded within `Kob`, is
the formal complex of the cube of the classes of the edge cobordisms. -/
theorem exists_toKob_obj_khovanovBracket {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    ∃ h : IsCommCube T.cubeEdgeMap,
      (toKob s.length).obj (khovanovBracket T lo so) =
        ⟨cubeComplex T.cubeEdgeMap h lo so T.numNegative,
          finiteLength_cubeComplex _ h lo so _⟩ := by
  have hc : IsCommCube T.cubeFreeMap := T.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  have h : IsCommCube T.cubeEdgeMap := hc.map_functor (Cob3l.quotient s.length)
  refine ⟨h, (toKob_obj_khovanovBracket_of_isCommCube T hc lo so).trans ?_⟩
  unfold bracket
  rw [dif_pos h]

/-- **The homology of a graded complex of abelian groups is graded.**  Let the chain groups of a
complex carry families of subgroups `P n q`, the chains of degree `q`, such that every chain is
a finite sum of chains of different degrees in only one way, and let the differential respect
the degrees.  Then every homology group is the internal direct sum of the subgroups of the
classes of the cycles of degree `q`. -/
theorem isInternal_map_comap (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (j i : ℤ)
    (hji : j + 1 = i) (P : ∀ n : ℤ, ℤ → Submodule ℤ (K.X n))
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
    obtain ⟨y, hy⟩ := exists_d_eq_of_homologyπ_eq_zero K j (j + 1) rfl _ h0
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

/-- Two elements of a finite direct sum of abelian groups with the same components are equal. -/
theorem eq_of_π_eq {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℤ)
    (x y : (⨁ f : ModuleCat.{0} ℤ))
    (hxy : ∀ b, (Limits.biproduct.π f b).hom x = (Limits.biproduct.π f b).hom y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_π_eq_zero f _ fun b => by rw [map_sub, hxy b, sub_self])

/-- If every element of each summand is a finite sum of elements of the subgroups `Q p q`, one
for each `q`, then every element of a finite direct sum of abelian groups is a finite sum of
elements `v q` whose components lie in the subgroups `Q p q`. -/
theorem exists_sum_eq_of_forall_π_mem {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℤ)
    (Q : ∀ p, ℤ → Submodule ℤ (f p))
    (hQ : ∀ p (w : f p), ∃ (s : Finset ℤ) (u : ℤ → f p),
      (∀ q, u q ∈ Q p q) ∧ ∑ q ∈ s, u q = w)
    (z : (⨁ f : ModuleCat.{0} ℤ)) :
    ∃ (s : Finset ℤ) (v : ℤ → (⨁ f : ModuleCat.{0} ℤ)),
      (∀ q p, (Limits.biproduct.π f p).hom (v q) ∈ Q p q) ∧ ∑ q ∈ s, v q = z := by
  classical
  choose s u hu hsum using fun p => hQ p ((Limits.biproduct.π f p).hom z)
  have hv : ∀ q, ∃ v : (⨁ f : ModuleCat.{0} ℤ),
      ∀ p, (Limits.biproduct.π f p).hom v = if q ∈ s p then u p q else 0 :=
    fun q => exists_π_eq f _
  choose v hv using hv
  refine ⟨Finset.univ.biUnion s, v, fun q p => ?_, eq_of_π_eq f _ _ fun p => ?_⟩
  · rw [hv q p]
    split_ifs
    · exact hu p q
    · exact Submodule.zero_mem _
  · rw [map_sum, ← hsum p]
    simp only [hv]
    rw [Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem s (Finset.mem_univ p))]

/-- If the subgroups `Q p q` of each summand are independent, so are the subgroups of the
elements of a finite direct sum of abelian groups whose components lie in the `Q p q`. -/
theorem eq_zero_of_sum_eq_zero_of_forall_π_mem {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℤ)
    (Q : ∀ p, ℤ → Submodule ℤ (f p))
    (hQ : ∀ p (s : Finset ℤ) (u : ℤ → f p), (∀ q ∈ s, u q ∈ Q p q) → ∑ q ∈ s, u q = 0 →
      ∀ q ∈ s, u q = 0)
    (s : Finset ℤ) (v : ℤ → (⨁ f : ModuleCat.{0} ℤ))
    (hv : ∀ q ∈ s, ∀ p, (Limits.biproduct.π f p).hom (v q) ∈ Q p q) (h0 : ∑ q ∈ s, v q = 0) :
    ∀ q ∈ s, v q = 0 := by
  intro q hq
  refine eq_zero_of_π_eq_zero f _ fun p => ?_
  refine hQ p s (fun q => (Limits.biproduct.π f p).hom (v q)) (fun q hq => hv q hq p) ?_ q hq
  rw [← map_sum, h0, map_zero]

/-- Every element of the group that Khovanov's topological field theory assigns to a smoothing
is a finite sum of elements `u j` of the parts of degree `j - g`. -/
theorem exists_sum_eq_of_mem_part (O : Smoothing 0) (g : ℤ)
    (w : (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (Cob3l.of O)) :
    ∃ (s : Finset ℤ) (u : ℤ → (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (Cob3l.of O)),
      (∀ j, u j ∈ (khovanovTQFT.obj (Cob3l.of O)).part (j - g)) ∧ ∑ j ∈ s, u j = w := by
  classical
  refine ⟨Finset.univ.image fun S : Finset O.Loop => O.stateDegree S + g,
    fun j => (fun S => if O.stateDegree S = j - g then w S else 0 : Finset O.Loop → ℤ),
    fun j => ?_, ?_⟩
  · refine (mem_part_khovanovTQFT_iff O _ _).2 fun S hS => ?_
    by_contra hne
    exact hS (if_neg hne)
  · funext S
    refine (Finset.sum_apply S _ _).trans ?_
    rw [Finset.sum_eq_single (O.stateDegree S + g)]
    · exact if_pos (by ring)
    · intro j _ hj
      exact if_neg fun hS => hj (by rw [hS]; ring)
    · intro hn
      exact absurd (Finset.mem_image.2 ⟨S, Finset.mem_univ _, rfl⟩) hn

/-- Elements of the parts of different degrees of the group that Khovanov's topological field
theory assigns to a smoothing are independent. -/
theorem eq_zero_of_sum_eq_zero_of_mem_part (O : Smoothing 0) (g : ℤ) (s : Finset ℤ)
    (u : ℤ → (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (Cob3l.of O))
    (hu : ∀ j ∈ s, u j ∈ (khovanovTQFT.obj (Cob3l.of O)).part (j - g))
    (h0 : ∑ j ∈ s, u j = 0) : ∀ j ∈ s, u j = 0 := by
  classical
  intro j₀ hj₀
  funext S
  by_contra hne
  have hS : O.stateDegree S = j₀ - g := (mem_part_khovanovTQFT_iff O _ _).1 (hu j₀ hj₀) S hne
  have h2 := (Finset.sum_apply S s u).symm.trans (congrFun h0 S)
  rw [Finset.sum_eq_single j₀] at h2
  · exact hne h2
  · intro j hj hjne
    by_contra hne'
    have hS' := (mem_part_khovanovTQFT_iff O _ _).1 (hu j hj) S hne'
    exact hjne (by omega)
  · intro hn
    exact absurd hj₀ hn

/-- An element of a finite direct sum of abelian groups lies in the intersection of the preimages
of subgroups of the summands exactly when its components lie in these subgroups. -/
theorem mem_iInf_comap_π_iff {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℤ)
    (Q : ∀ p, Submodule ℤ (f p)) (z : (⨁ f : ModuleCat.{0} ℤ)) :
    z ∈ ⨅ p, Submodule.comap (Limits.biproduct.π f p).hom (Q p) ↔
      ∀ p, (Limits.biproduct.π f p).hom z ∈ Q p := by
  rw [Submodule.mem_iInf]
  rfl

/-- In a degree at which the differentials into it and out of it vanish, the homology of a
complex of abelian groups is its chain group, and the classes of the cycles in a subgroup of
the chains form the image of that subgroup. -/
theorem exists_linearEquiv_map_comap_eq_map (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i : ℤ)
    (hd : K.d i (i + 1) = 0) (hd' : K.d (i - 1) i = 0) :
    ∃ e : K.X i ≃ₗ[ℤ] K.homology i, ∀ P : Submodule ℤ (K.X i),
      (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom =
        P.map (e : K.X i →ₗ[ℤ] K.homology i) := by
  let e₁ := K.iCyclesIso i (i + 1) (by simp) hd
  let e₂ := K.isoHomologyπ (i - 1) i (by simp) hd'
  have k₁ : ∀ c, e₁.inv (e₁.hom c) = c := fun c => by simp
  have k₂ : ∀ z, e₁.hom (e₁.inv z) = z := fun z => by simp
  have k₃ : ∀ c, e₁.hom c = (K.iCycles i).hom c := fun c => rfl
  refine ⟨(e₁.symm ≪≫ e₂).toLinearEquiv, fun P => ?_⟩
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨e₁.hom c, hc, ?_⟩
    change e₂.hom (e₁.inv (e₁.hom c)) = _
    rw [k₁]
    rfl
  · rintro ⟨z, hz, rfl⟩
    refine ⟨e₁.inv z, ?_, rfl⟩
    change (K.iCycles i).hom (e₁.inv z) ∈ P
    rw [← k₃, k₂]
    exact hz

/-- The isomorphism of a biproduct over a one-element type with its only summand is the
projection. -/
theorem biproductUniqueIso_hom_eq_π {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {J : Type*} [Unique J] (f : J → C) :
    (Limits.biproductUniqueIso f).hom = Limits.biproduct.π f default := by
  refine Limits.biproduct.hom_ext' _ _ fun j => ?_
  obtain rfl := Unique.eq_default j
  simp [Limits.biproductUniqueIso, Limits.limitBiconeOfUnique]

/-- A direct sum of abelian groups with a single summand is that summand, and an element lies in
the intersection of the preimages of subgroups of the summands exactly when it corresponds to an
element of the subgroup of the only summand. -/
theorem exists_linearEquiv_mem_iInf_comap_π_iff {J : Type} [Unique J]
    (f : J → ModuleCat.{0} ℤ) :
    ∃ e : (⨁ f : ModuleCat.{0} ℤ) ≃ₗ[ℤ] f default,
      ∀ (Q : ∀ p, Submodule ℤ (f p)) (z : (⨁ f : ModuleCat.{0} ℤ)),
        z ∈ ⨅ p, Submodule.comap (Limits.biproduct.π f p).hom (Q p) ↔ e z ∈ Q default := by
  have key : ∀ z, (Limits.biproductUniqueIso f).toLinearEquiv z =
      (Limits.biproduct.π f default).hom z := fun z => by
    rw [← biproductUniqueIso_hom_eq_π]
    rfl
  refine ⟨(Limits.biproductUniqueIso f).toLinearEquiv, fun Q z => ?_⟩
  rw [Submodule.mem_iInf, key]
  constructor
  · intro hz
    exact hz default
  · intro hz p
    obtain rfl := Unique.eq_default p
    exact hz

/-- An isomorphism of complexes of abelian groups induces an isomorphism of the homology groups
in every degree.  If, in degree `i`, the isomorphism carries a subgroup `P` of the chains into a
subgroup `P'` and its inverse carries `P'` into `P`, the induced isomorphism carries the classes
of the cycles in `P` onto the classes of the cycles in `P'`. -/
theorem exists_linearEquiv_map_map_comap (K K' : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (ψ : K ≅ K') (i : ℤ) :
    ∃ e : K.homology i ≃ₗ[ℤ] K'.homology i,
      ∀ (P : Submodule ℤ (K.X i)) (P' : Submodule ℤ (K'.X i)),
        (∀ z ∈ P, (ψ.hom.f i).hom z ∈ P') → (∀ z ∈ P', (ψ.inv.f i).hom z ∈ P) →
        ((P.comap (K.iCycles i).hom).map (K.homologyπ i).hom).map
            (e : K.homology i →ₗ[ℤ] K'.homology i) =
          (P'.comap (K'.iCycles i).hom).map (K'.homologyπ i).hom := by
  let E := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i).mapIso ψ
  have k₁ : ∀ c : K.cycles i, E.hom.hom ((K.homologyπ i).hom c) =
      (K'.homologyπ i).hom ((HomologicalComplex.cyclesMap ψ.hom i).hom c) := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality ψ.hom i)) c
  have k₂ : ∀ c : K.cycles i, (K'.iCycles i).hom ((HomologicalComplex.cyclesMap ψ.hom i).hom c) =
      (ψ.hom.f i).hom ((K.iCycles i).hom c) := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i ψ.hom i)) c
  have k₃ : ∀ c : K'.cycles i, (K.iCycles i).hom ((HomologicalComplex.cyclesMap ψ.inv i).hom c) =
      (ψ.inv.f i).hom ((K'.iCycles i).hom c) := fun c =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i ψ.inv i)) c
  have k₄ : ∀ c : K'.cycles i, (HomologicalComplex.cyclesMap ψ.hom i).hom
      ((HomologicalComplex.cyclesMap ψ.inv i).hom c) = c := fun c => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_comp ψ.inv ψ.hom i)) c
    rw [ψ.inv_hom_id, HomologicalComplex.cyclesMap_id] at this
    exact this.symm
  refine ⟨E.toLinearEquiv, fun P P' hP hP' => ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨(HomologicalComplex.cyclesMap ψ.hom i).hom c, ?_, (k₁ c).symm⟩
    change (K'.iCycles i).hom _ ∈ P'
    rw [k₂]
    exact hP _ hc
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(K.homologyπ i).hom ((HomologicalComplex.cyclesMap ψ.inv i).hom c),
      ⟨_, ?_, rfl⟩, ?_⟩
    · change (K.iCycles i).hom _ ∈ P
      rw [k₃]
      exact hP' _ hc
    · change E.hom.hom _ = _
      rw [k₁, k₄]

/-- The entries of the isomorphism between the chain objects of the formal complexes of a cube
for two listings of the layers. -/
theorem cubeObjIso_hom_apply {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type*} [Category C]
    [Preadditive C] (X : (ι → Bool) → C) (so so' : LinearOrder (ι → Bool)) (shift j : ℤ)
    (ε : (ι → Bool) → ℤ) (hε : ∀ s, ε s * ε s = 1) (a b : Fin (cubeLayer ι shift j).card) :
    (cubeObjIso X so so' shift j ε hε).hom a b =
      ε (cubeVertex so shift j a) •
        cubeDelta X (cubeVertex so shift j a) (cubeVertex so' shift j b) :=
  rfl

/-- The components of the isomorphism between the formal complexes of a cube for two orders of
the coordinates and two listings of the layers. -/
theorem cubeComplexIso_hom_f {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type*} [Category C]
    [Preadditive C] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (he : IsCommCube e)
    (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift : ℤ)
    (ε : (ι → Bool) → ℤ) (hε : ∀ s, ε s * ε s = 1)
    (hc : ∀ s t, IsCubeEdge s t → ε s * cubeSign lo' s t = ε t * cubeSign lo s t) (j : ℤ) :
    (cubeComplexIso e he lo lo' so so' shift ε hε hc).hom.f j =
      (cubeObjIso X so so' shift j ε hε).hom :=
  rfl

/-- The components of the inverse of the isomorphism between the formal complexes of a cube for
two orders of the coordinates and two listings of the layers: the isomorphism of the chain
objects for the listings in the opposite order. -/
theorem cubeComplexIso_inv_f {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type*} [Category C]
    [Preadditive C] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (he : IsCommCube e)
    (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift : ℤ)
    (ε : (ι → Bool) → ℤ) (hε : ∀ s, ε s * ε s = 1)
    (hc : ∀ s t, IsCubeEdge s t → ε s * cubeSign lo' s t = ε t * cubeSign lo s t) (j : ℤ) :
    (cubeComplexIso e he lo lo' so so' shift ε hε hc).inv.f j =
      (cubeObjIso X so' so shift j ε hε).hom :=
  rfl

/-- The homomorphism that Khovanov's topological field theory makes of an entry of the identity
matrix of a cube respects the degrees. -/
theorem map_cubeDelta_mem_part {ι : Type} [Fintype ι] (X : (ι → Bool) → Cob3l 0)
    (s t : ι → Bool) (q : ℤ) (w : (khovanovTQFT.obj (X s)).carrier)
    (hw : w ∈ (khovanovTQFT.obj (X s)).part q) :
    ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeDelta X s t)).hom w ∈
      (khovanovTQFT.obj (X t)).part q := by
  by_cases h : s = t
  · subst h
    have h1 : (khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeDelta X s s) = 𝟙 _ := by
      rw [cubeDelta_self, CategoryTheory.Functor.map_id]
    exact (congrArg (fun f => f.hom w ∈ (khovanovTQFT.obj (X s)).part q) h1).mpr hw
  · have h1 : (khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeDelta X s t) = 0 := by
      rw [cubeDelta_of_ne X h, Functor.map_zero]
    exact (congrArg (fun f => f.hom w ∈ (khovanovTQFT.obj (X t)).part q) h1).mpr
      (Submodule.zero_mem _)

variable (T : OrientedTangleDiagram []) (h : IsCommCube T.cubeEdgeMap)
  (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)

/-- **The edge maps lower the degree by one.**  The homomorphism that Khovanov's topological
field theory makes of a signed edge map of the cube of a link diagram takes the part of degree
`q` of the group of the source smoothing into the part of degree `q - 1` of the group of the
target smoothing. -/
theorem map_cubeEdge_mem_part (t t' : T.State) (q : ℤ)
    (w : Finset (T.smoothing t).Loop → ℤ)
    (hw : w ∈ (khovanovTQFT.obj (Cob3l.of (T.smoothing t))).part q) :
    ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeEdge T.cubeEdgeMap lo t t')).hom w ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing t'))).part (q - 1) := by
  refine (mem_part_khovanovTQFT_iff _ _ _).2 fun S' hS' => ?_
  rw [map_cubeEdge_apply] at hS'
  split_ifs at hS' with he
  · obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hS')
    have h1 := (mem_part_khovanovTQFT_iff _ _ _).1 hw S (left_ne_zero_of_mul hS)
    have h2 := (T.cubeCob t t').stateDegree_eq_of_khovanovEntry_ne_zero (right_ne_zero_of_mul hS)
    rw [T.toTangleDiagram.degree_cubeCob_of_isCubeEdge he, he.2] at h2
    push_cast at h2
    omega
  · exact absurd rfl hS'

/-- **The differential lowers the degree by one.**  If all components of a chain of the complex
of abelian groups of the cube of a link diagram are homogeneous of degree `q`, all components of
its boundary are homogeneous of degree `q - 1`. -/
theorem π_cubeComplex_d_mem_part (shift j q : ℤ)
    (z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).X j)
    (hz : ∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) p).hom z ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift j p)))).part q)
    (b : Fin (cubeLayer T.Crossing shift (j + 1)).card) :
    (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))) b).hom
      (((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d j (j + 1)).hom
          z) ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) b)))).part
        (q - 1) := by
  rw [π_cubeComplex_d]
  exact Submodule.sum_mem _ fun a _ => map_cubeEdge_mem_part T lo _ _ q _ (hz a)

/-- **The homology of the cube of a link diagram is graded.**  In the complex of abelian groups
of the cube of a link diagram, call a chain of homological degree `n` homogeneous of degree `j`
when all its components lie in the parts of degree `j - (n + a - b)` of the groups of the
smoothings.  Then the homology in degree `i` is the internal direct sum, over `j`, of the
subgroups of the classes of the cycles that are homogeneous of degree `j`. -/
theorem isInternal_map_comap_cubeComplex (shift i a b : ℤ) :
    DirectSum.IsInternal fun j : ℤ =>
      ((⨅ p : Fin (cubeLayer T.Crossing shift i).card, Submodule.comap
          (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
            (Cob3l.of (T.smoothing (cubeVertex so shift i p)))) p).hom
          ((khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift i p)))).part
            (j - (i + a - b)))).comap
        ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).iCycles i).hom).map
        ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).homologyπ i).hom :=
  isInternal_map_comap (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)) (i - 1) i
          (sub_add_cancel _ _)
    (fun n j => ⨅ p : Fin (cubeLayer T.Crossing shift n).card, Submodule.comap
      (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift n p)))) p).hom
      ((khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift n p)))).part
        (j - (n + a - b))))
    (fun n z => by
      obtain ⟨s, v, hv, hsum⟩ := exists_sum_eq_of_forall_π_mem
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (T.smoothing (cubeVertex so shift n p))))
        (fun p j => (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift n p)))).part
          (j - (n + a - b)))
        (fun p w => exists_sum_eq_of_mem_part _ (n + a - b) w) z
      exact ⟨s, v, fun j => (mem_iInf_comap_π_iff _ _ _).2 (hv j), hsum⟩)
    (fun n s v hv h0 => eq_zero_of_sum_eq_zero_of_forall_π_mem
      (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift n p))))
      (fun p j => (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift n p)))).part
        (j - (n + a - b)))
      (fun p s u hu h0 => eq_zero_of_sum_eq_zero_of_mem_part _ (n + a - b) s u hu h0) s v
      (fun j hj => (mem_iInf_comap_π_iff _ _ _).1 (hv j hj)) h0)
    (fun n j z hz => (mem_iInf_comap_π_iff _ _ _).2 fun p => by
      have hp := π_cubeComplex_d_mem_part T h lo so shift n (j - (n + a - b)) z
        ((mem_iInf_comap_π_iff _ _ _).1 hz) p
      rwa [show j - (n + a - b) - 1 = j - (n + 1 + a - b) by ring] at hp)

/-! ### The orders of the crossings and of the states -/

variable (lo' : LinearOrder T.Crossing) (so' : LinearOrder T.State)

/-- The components of the image of a chain of the cube of a link diagram under the homomorphism
that Khovanov's topological field theory makes of the signed permutation matrix matching two
listings of a layer. -/
theorem π_map_cubeObjIso (shift i : ℤ) (ε : T.State → ℤ) (hε : ∀ s, ε s * ε s = 1)
    (z : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj
      (cubeObj (fun s => Cob3l.of (T.smoothing s)) so shift i))
    (b : Fin (cubeLayer T.Crossing shift i).card) :
    (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so' shift i p)))) b).hom
      (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map
        (cubeObjIso (fun s => Cob3l.of (T.smoothing s)) so so' shift i ε hε).hom).hom z) =
    ∑ a : Fin (cubeLayer T.Crossing shift i).card,
      ((khovanovTQFT ⋙ GradedModuleCatB.forget).map
        ((cubeObjIso (fun s => Cob3l.of (T.smoothing s)) so so' shift i ε hε).hom a b)).hom
      ((Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift i p)))) a).hom z) :=
  π_lift_map (cubeObjIso (fun s => Cob3l.of (T.smoothing s)) so so' shift i ε hε).hom z b

/-- The signed permutation matrix matching two listings of a layer of the cube of a link
diagram respects the degrees: if all components of a chain are homogeneous of degree `q`, so
are all components of its image. -/
theorem π_map_cubeObjIso_mem_part (shift i q : ℤ) (ε : T.State → ℤ)
    (hε : ∀ s, ε s * ε s = 1)
    (z : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj
      (cubeObj (fun s => Cob3l.of (T.smoothing s)) so shift i))
    (hz : ∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift i p)))) p).hom z ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift i p)))).part q)
    (b : Fin (cubeLayer T.Crossing shift i).card) :
    (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so' shift i p)))) b).hom
      (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map
        (cubeObjIso (fun s => Cob3l.of (T.smoothing s)) so so' shift i ε hε).hom).hom z) ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so' shift i b)))).part q := by
  rw [π_map_cubeObjIso T so so' shift i ε hε z b]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [cubeObjIso_hom_apply, Functor.map_zsmul]
  exact Submodule.smul_mem _ _ (map_cubeDelta_mem_part (fun s => Cob3l.of (T.smoothing s))
    (cubeVertex so shift i a) (cubeVertex so' shift i b) q _ (hz a))

/-- **The orders of the crossings and of the states are harmless.**  For two choices of these
orders the complexes of abelian groups of the cube of a link diagram have isomorphic homology
groups, by an isomorphism that carries, for every `q`, the classes of the cycles that are
homogeneous of degree `q` onto the classes of the cycles that are homogeneous of degree `q`. -/
theorem exists_linearEquiv_map_map_comap_cubeComplex (shift i : ℤ) :
    ∃ e : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).homology i ≃ₗ[ℤ]
        (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo' so' shift)).homology i,
      ∀ q : ℤ,
        (((⨅ p : Fin (cubeLayer T.Crossing shift i).card, Submodule.comap
            (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
              (Cob3l.of (T.smoothing (cubeVertex so shift i p)))) p).hom
            ((khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift i p)))).part
              q)).comap
          ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
              (cubeComplex T.cubeEdgeMap h lo so shift)).iCycles i).hom).map
          ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
              (cubeComplex T.cubeEdgeMap h lo so shift)).homologyπ i).hom).map
            (e : _ →ₗ[ℤ] _) =
        ((⨅ p : Fin (cubeLayer T.Crossing shift i).card, Submodule.comap
            (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
              (Cob3l.of (T.smoothing (cubeVertex so' shift i p)))) p).hom
            ((khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so' shift i p)))).part
              q)).comap
          ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
              (cubeComplex T.cubeEdgeMap h lo' so' shift)).iCycles i).hom).map
          ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
              (cubeComplex T.cubeEdgeMap h lo' so' shift)).homologyπ i).hom := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_map_comap _ _
    (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (cubeComplexIso T.cubeEdgeMap h lo lo' so so' shift
        (cubeInvSign lo lo') (cubeInvSign_mul_self lo lo')
        (fun _ _ h => cubeInvSign_mul_cubeSign lo lo' h))) i
  refine ⟨e, fun q => he _ _ (fun z hz => ?_) (fun z hz => ?_)⟩
  · refine (mem_iInf_comap_π_iff _ _ _).2 fun b => ?_
    rw [Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f, cubeComplexIso_hom_f]
    exact π_map_cubeObjIso_mem_part T so so' shift i q _ (cubeInvSign_mul_self lo lo') z
      ((mem_iInf_comap_π_iff _ _ _).1 hz) b
  · refine (mem_iInf_comap_π_iff _ _ _).2 fun b => ?_
    rw [Functor.mapIso_inv, Functor.mapHomologicalComplex_map_f, cubeComplexIso_inv_f]
    exact π_map_cubeObjIso_mem_part T so' so shift i q _ (cubeInvSign_mul_self lo lo') z
      ((mem_iInf_comap_π_iff _ _ _).1 hz) b

end BarNatan
