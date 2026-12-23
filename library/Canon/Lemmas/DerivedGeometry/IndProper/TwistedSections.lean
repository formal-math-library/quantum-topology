import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.Finiteness
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Single
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Sections of non-negative twists on projective space, universally

In degree `m` at least as large as all the generators, the Čech complex of a free graded module
over `B[z_k : k ∈ ι]` is homotopy equivalent, and not only quasi-isomorphic, to the finite free
module of monomials in that degree.  The equivalence survives every additive functor, so the
sections of `M ⊗ O(m)` on projective space are `M` tensored with that free module for every
coefficient complex `M`: this is what makes pullback from the base to projective space preserve
products.

## Main results

* `CategoryTheory.FinsetComplex.exists_homotopyEquiv_single`: a system which decomposes into
  parts contracted by indices has the complex of its augmentation.
* `GradedCech.exists_homotopyEquiv_free`: the statement on projective space.
* `GradedCech.finite_free_terms_empty`: the monomials in a degree form a finite free module.
-/

noncomputable section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.FinsetComplex

variable {ι : Type w} [LinearOrder ι] [Fintype ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteProducts C] [HasZeroObject C]
  {G G' : Finset ι ⥤ C}

omit [LinearOrder ι] [Preadditive C] [HasZeroObject C] in
/-- A map of systems commutes with the augmentations. -/
theorem augmentation_mapObj (α : G ⟶ G') :
    augmentation G ≫ mapObj α 0 = α.app ∅ ≫ augmentation G' := by
  refine Pi.hom_ext _ _ fun s => ?_
  simp only [augmentation, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π,
    Limits.Pi.lift_π_assoc]
  exact α.naturality _

omit [HasZeroObject C] in
/-- A map of systems commutes with the differentials. -/
theorem d_mapObj (α : G ⟶ G') (n : ℕ) :
    d G n ≫ mapObj α (n + 1) = mapObj α n ≫ d G' n := by
  have h := (map α).comm n (n + 1)
  simpa [complex_d, map_f] using h.symm

/-- If finitely many parts of a system, each contracted by an index, add up to the system, then
the complex of the system is homotopy equivalent to its component at the empty set. -/
theorem exists_homotopyEquiv_single {κ : Type*} [Fintype κ] (P : κ → (Finset ι ⥤ C))
    (j : κ → ι) [∀ i s, IsIso (trans (P i) (Finset.subset_insert (j i) s))]
    (a : ∀ i, G ⟶ P i) (b : ∀ i, P i ⟶ G) (hsum : ∀ s, ∑ i, (a i).app s ≫ (b i).app s = 𝟙 _) :
    Nonempty (HomotopyEquiv ((CochainComplex.single₀ C).obj (G.obj ∅)) (complex G)) := by
  have hobj : ∀ n, ∑ i, mapObj (a i) n ≫ mapObj (b i) n = 𝟙 (obj G n) := fun n => by
    refine Pi.hom_ext _ _ fun s => ?_
    rw [Preadditive.sum_comp, Category.id_comp]
    simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc]
    rw [← Preadditive.comp_sum, hsum, Category.comp_id]
  let r : obj G 0 ⟶ G.obj ∅ :=
    ∑ i, mapObj (a i) 0 ≫ contractionZero (P i) (j i) ≫ (b i).app ∅
  let h : ∀ n, obj G (n + 1) ⟶ obj G n := fun n =>
    ∑ i, mapObj (a i) (n + 1) ≫ contraction (P i) (j i) n ≫ mapObj (b i) n
  have er : augmentation G ≫ r = 𝟙 _ := by
    simp only [r, Preadditive.comp_sum, reassoc_of% augmentation_mapObj,
      reassoc_of% augmentation_comp_contractionZero]
    exact hsum ∅
  have h0 : r ≫ augmentation G + d G 0 ≫ h 0 = 𝟙 _ := by
    simp only [r, h, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
      ← augmentation_mapObj, reassoc_of% d_mapObj, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hobj 0)
    rw [← Preadditive.comp_add, ← Category.assoc (contractionZero _ _),
      ← Category.assoc (d (P i) 0), ← Preadditive.add_comp, contraction_homotopy_zero,
      Category.id_comp]
  have hn : ∀ n, h n ≫ d G n + d G (n + 1) ≫ h (n + 1) = 𝟙 _ := fun n => by
    simp only [h, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, ← d_mapObj,
      reassoc_of% d_mapObj, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hobj (n + 1))
    rw [← Preadditive.comp_add, ← Category.assoc (contraction _ _ n),
      ← Category.assoc (d (P i) (n + 1)), ← Preadditive.add_comp, contraction_homotopy,
      Category.id_comp]
  let ε : (CochainComplex.single₀ C).obj (G.obj ∅) ⟶ complex G :=
    (CochainComplex.fromSingle₀Equiv _ _).symm
      ⟨augmentation G, by rw [complex_d]; exact augmentation_comp_d G⟩
  let ρ : complex G ⟶ (CochainComplex.single₀ C).obj (G.obj ∅) :=
    (CochainComplex.toSingle₀Equiv _ _).symm r
  have hε : ε.f 0 = augmentation G := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  have hρ : ρ.f 0 = r := CochainComplex.toSingle₀Equiv_symm_apply_f_zero _
  have hρ' : ∀ n, ρ.f (n + 1) = 0 := CochainComplex.toSingle₀Equiv_symm_apply_f_succ _
  have hερ : ε ≫ ρ = 𝟙 _ := by
    refine HomologicalComplex.to_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, hε, hρ, HomologicalComplex.id_f]
    exact er
  refine ⟨⟨ε, ρ, Homotopy.ofEq hερ, ?_⟩⟩
  refine Homotopy.symm
    { hom := fun p q => if hq : q + 1 = p then eqToHom (by subst hq; rfl) ≫ h q else 0
      zero := fun p q hpq => dif_neg hpq
      comm := fun n => ?_ }
  cases n with
  | zero =>
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, HomologicalComplex.comp_f,
      hε, hρ, HomologicalComplex.id_f, complex_d, dif_pos rfl, add_zero]
    show 𝟙 (obj G 0) = d G 0 ≫ (𝟙 (obj G 1) ≫ h 0) + r ≫ augmentation G
    rw [Category.id_comp]
    exact h0.symm.trans (add_comm _ _)
  | succ n =>
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
      HomologicalComplex.comp_f, hρ', zero_comp, add_zero, HomologicalComplex.id_f, complex_d,
      complex_d, dif_pos rfl, dif_pos rfl]
    show 𝟙 (obj G (n + 1)) = d G (n + 1) ≫ (𝟙 (obj G (n + 2)) ≫ h (n + 1)) +
      (𝟙 (obj G (n + 1)) ≫ h n) ≫ d G n
    rw [Category.id_comp, Category.id_comp]
    exact (hn n).symm.trans (add_comm _ _)

end CategoryTheory.FinsetComplex

namespace GradedCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : Type u) [CommRing B] {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι] {J : Type}

/-- In degrees at least those of the generators, the Čech complex of a free graded module is
homotopy equivalent to its module of monomials. -/
theorem exists_homotopyEquiv_free (d : J → ℤ) (m : ℤ) (hm : ∀ j, d j ≤ m) :
    Nonempty (HomotopyEquiv
      ((CochainComplex.single₀ (ModuleCat.{u} B)).obj ((freeSystem B (ι := ι) d m).obj ∅))
      (FinsetComplex.complex (freeSystem B (ι := ι) d m))) := by
  classical
  refine FinsetComplex.exists_homotopyEquiv_single
    (fun i : ι => systemOn B d m (coneSet (some i))) id
    (fun i => systemOnProjection B d m (coneSet (some i)))
    (fun i => systemOnInclusion B d m (coneSet (some i))) fun s => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rw [AddSubmonoidClass.coe_finsetSum]
  show ∑ i : ι, z.1.filter (fun p => p ∈ coneSet (some i)) = z.1
  refine Finsupp.ext fun p => ?_
  rw [Finsupp.finsetSum_apply]
  by_cases hp : p ∈ z.1.support
  · have hexp : p ∈ exponents d s m := mem_terms_iff.1 z.2 p hp
    obtain ⟨i, hi⟩ : ∃ i, cone p = some i := by
      refine Option.ne_none_iff_exists'.1 fun hnone => ?_
      have := Finset.sum_neg (s := Finset.univ) (fun k _ => neg_of_cone_eq_none hnone k)
        Finset.univ_nonempty
      have := hm p.1
      have := hexp.1
      omega
    rw [Finset.sum_eq_single i]
    · exact Finsupp.filter_apply_pos (fun r : J × (ι → ℤ) => r ∈ coneSet (some i)) _ hi
    · exact fun k _ hk => Finsupp.filter_apply_neg (fun r : J × (ι → ℤ) => r ∈ coneSet (some k)) _
        fun h => hk (Option.some.inj (h.symm.trans hi))
    · simp
  · have hz : z.1 p = 0 := Finsupp.notMem_support_iff.1 hp
    rw [hz]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.filter_apply, hz, ite_self]

omit [LinearOrder ι] [Nonempty ι] in
/-- The monomials of a degree form a finite free module. -/
theorem finite_free_terms_empty [Finite J] (d : J → ℤ) (m : ℤ) :
    Module.Finite B (terms B d (∅ : Finset ι) m) ∧ Module.Free B (terms B d (∅ : Finset ι) m) := by
  have hfin : (exponents d (∅ : Finset ι) m).Finite :=
    (finite_exponents_of_sign d m).subset fun p hp =>
      ⟨hp.1, Or.inl fun k => hp.2 k (Finset.notMem_empty k)⟩
  exact ⟨finite_supported_of_finite hfin,
    Module.Free.of_equiv (Finsupp.supportedEquivFinsupp (exponents d (∅ : Finset ι) m)).symm⟩

end GradedCech
