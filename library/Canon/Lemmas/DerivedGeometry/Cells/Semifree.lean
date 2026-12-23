import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.Cells.FactorizationMap
import Canon.Lemmas.DerivedGeometry.GroundAlgebra.Initial

/-!
# Semifree resolutions of commutative dg algebras

A cell extension of a semifree algebra is semifree. Hence the factorisation of the map from the
ground ring gives every connective commutative dg algebra over a `ℚ`-algebra a semifree resolution
that is a strict functor of the algebra.

* `DerivedGeometry.CellExtension.isSemifree_total`: extensions of semifree algebras are semifree.
* `DerivedGeometry.semifreeResolution`, `resolutionProj`, `resolutionMap`: the resolution.
* `CommDGAlgCat.surjective_of_forall_mem`, `CommDGAlgCat.exists_kernel_primitive`: from the
  degreewise conditions on an acyclic surjection to the conditions on all elements.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k} (f : A ⟶ B)

/-- A map that is surjective in each degree is surjective. -/
theorem surjective_of_forall_mem
    (h : ∀ m, ∀ b ∈ B.obj.deg m, ∃ a ∈ A.obj.deg m, f.hom.toAlgHom a = b) :
    Function.Surjective f.hom.toAlgHom := fun b => by
  induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := And.intro hx hy
    exact ⟨a + a', map_add _ _ _⟩
  | @homogeneous m b =>
    obtain ⟨a, -, ha⟩ := h m b.1 b.2
    exact ⟨a, ha⟩

/-- If every homogeneous cycle of the kernel bounds in the kernel, so does every cycle. -/
theorem exists_kernel_primitive
    (h : ∀ m, ∀ a ∈ A.obj.deg m, f.hom.toAlgHom a = 0 → A.obj.d a = 0 →
      ∃ c ∈ A.obj.deg (m + 1), f.hom.toAlgHom c = 0 ∧ A.obj.d c = a)
    (a : A.obj.carrier) (hfa : f.hom.toAlgHom a = 0) (hda : A.obj.d a = 0) :
    ∃ c, f.hom.toAlgHom c = 0 ∧ A.obj.d c = a := by
  classical
  have key : ∀ m, ∃ c, f.hom.toAlgHom c = 0 ∧
      A.obj.d c = (decompose A.obj.deg a m : A.obj.carrier) := fun m => by
    obtain ⟨c, -, hc⟩ := h m _ (decompose A.obj.deg a m).2
      (by rw [map_decompose, hfa, decompose_zero]; rfl)
      (by rw [d_decompose, hda, decompose_zero]; rfl)
    exact ⟨c, hc⟩
  choose c hc hdc using key
  refine ⟨∑ m ∈ (decompose A.obj.deg a).support, c m, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun m _ => hc m
  · rw [map_sum, Finset.sum_congr rfl fun m _ => hdc m]
    exact DirectSum.sum_support_decompose A.obj.deg a

end CommDGAlgCat

namespace DerivedGeometry

namespace CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  {ι₀ : Type u} (n₀ : ι₀ → ℕ)

/-- The degrees of the generators of an extension together with those of the base. -/
def sumDegree (i : Lex (ι₀ ⊕ E.Index)) : ℕ :=
  Sum.elim n₀ E.degree (ofLex i)

/-- An exponent of all generators is one of the generators of the extension and one of those of
the base. -/
noncomputable def exponentEquiv :
    ((_ : FreeExtension.Exponent E.degree) × {e : ι₀ →₀ ℕ // ∀ i, Odd (n₀ i) → e i ≤ 1}) ≃
      {e : Lex (ι₀ ⊕ E.Index) →₀ ℕ // ∀ i, Odd (E.sumDegree n₀ i) → e i ≤ 1} where
  toFun p := ⟨(Finsupp.sumFinsuppEquivProdFinsupp.symm (p.2.1, p.1.1)).equivMapDomain toLex,
    fun i => by
      change ι₀ ⊕ E.Index at i
      rcases i with j | j
      · exact p.2.2 j
      · exact p.1.2 j⟩
  invFun e :=
    ⟨⟨(Finsupp.sumFinsuppEquivProdFinsupp (e.1.equivMapDomain ofLex)).2, fun j =>
      e.2 (toLex (Sum.inr j))⟩,
      ⟨(Finsupp.sumFinsuppEquivProdFinsupp (e.1.equivMapDomain ofLex)).1, fun j =>
        e.2 (toLex (Sum.inl j))⟩⟩
  left_inv p := Sigma.ext (Subtype.ext (Finsupp.ext fun _ => rfl))
    (heq_of_eq (Subtype.ext (Finsupp.ext fun _ => rfl)))
  right_inv e := Subtype.ext (Finsupp.ext fun i => by
    change ι₀ ⊕ E.Index at i
    rcases i with j | j <;> rfl)

variable {n₀} [LinearOrder ι₀] (x₀ : ι₀ → B.obj.carrier)

/-- The generators of an extension together with those of the base. -/
noncomputable def sumGen (i : Lex (ι₀ ⊕ E.Index)) : E.total.obj.carrier :=
  Sum.elim (fun j => E.incl.hom.toAlgHom (x₀ j)) E.gen (ofLex i)

theorem orderedMonomial_sumGen
    (p : (_ : FreeExtension.Exponent E.degree) ×
      {e : ι₀ →₀ ℕ // ∀ i, Odd (n₀ i) → e i ≤ 1}) :
    orderedMonomial (E.sumGen x₀) (E.exponentEquiv n₀ p).1 =
      E.incl.hom.toAlgHom (orderedMonomial x₀ p.2.1) * orderedMonomial E.gen p.1.1 := by
  classical
  let l₀ : List (Lex (ι₀ ⊕ E.Index)) :=
    (p.2.1.support.sort (· ≤ ·)).map fun j => toLex (Sum.inl j)
  let l₁ : List (Lex (ι₀ ⊕ E.Index)) :=
    (p.1.1.support.sort (· ≤ ·)).map fun j => toLex (Sum.inr j)
  have hl : (l₀ ++ l₁).Pairwise (· < ·) := by
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _))).imp
        fun h => Sum.Lex.inl_lt_inl_iff.2 (lt_of_le_of_ne h.1 h.2))
    · exact List.pairwise_map.2 ((((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _))).imp
        fun h => Sum.Lex.inr_lt_inr_iff.2 (lt_of_le_of_ne h.1 h.2))
    · intro a ha b hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact Sum.Lex.inl_lt_inr _ _
  have hs : ∀ j ∈ (E.exponentEquiv n₀ p).1.support, j ∈ l₀ ++ l₁ := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    change ι₀ ⊕ E.Index at j
    rcases j with i | i
    · exact List.mem_append_left _
        (List.mem_map.2 ⟨i, (Finset.mem_sort _).2 (Finsupp.mem_support_iff.2 hj), rfl⟩)
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨i, (Finset.mem_sort _).2 (Finsupp.mem_support_iff.2 hj), rfl⟩)
  rw [← listMonomial_eq_orderedMonomial (E.sumGen x₀) hl _ hs, orderedMonomial, orderedMonomial,
    map_list_prod, listMonomial, List.map_append, List.prod_append, List.map_map, List.map_map,
    List.map_map]
  refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i _ => ?_))
    (congrArg List.prod (List.map_congr_left fun i _ => ?_))
  · exact (map_pow E.incl.hom.toAlgHom (x₀ i) (p.2.1 i)).symm
  · rfl

variable
  (b₀ : Module.Basis {e : ι₀ →₀ ℕ // ∀ i, Odd (n₀ i) → e i ≤ 1} k B.obj.carrier)

/-- The basis of the extension from a basis of the base. -/
noncomputable def sumBasis :
    Module.Basis {e : Lex (ι₀ ⊕ E.Index) →₀ ℕ // ∀ i, Odd (E.sumDegree n₀ i) → e i ≤ 1} k
      E.total.obj.carrier :=
  (Finsupp.basis fun _ : FreeExtension.Exponent E.degree => b₀).reindex (E.exponentEquiv n₀)

/-- If the basis of the base consists of ordered monomials, so does that of the extension. -/
theorem sumBasis_apply (hb₀ : ∀ e, b₀ e = orderedMonomial x₀ e.1)
    (e : {e : Lex (ι₀ ⊕ E.Index) →₀ ℕ // ∀ i, Odd (E.sumDegree n₀ i) → e i ≤ 1}) :
    E.sumBasis b₀ e = orderedMonomial (E.sumGen x₀) e.1 := by
  obtain ⟨p, rfl⟩ := (E.exponentEquiv n₀).surjective e
  rw [orderedMonomial_sumGen E x₀ p]
  have hval : ((Finsupp.basis fun _ : FreeExtension.Exponent E.degree => b₀)
        ((E.exponentEquiv n₀).symm (E.exponentEquiv n₀ p)) : FreeExtension B E.degree) =
      Finsupp.single p.1 (b₀ p.2) := by
    rw [Equiv.symm_apply_apply, Finsupp.coe_basis]
  refine (Module.Basis.reindex_apply (Finsupp.basis fun _ : FreeExtension.Exponent E.degree => b₀)
    (E.exponentEquiv n₀) (E.exponentEquiv n₀ p)).trans (hval.trans ?_)
  rw [← hb₀ p.2]
  show (Finsupp.single p.1 (b₀ p.2) : FreeExtension B E.degree) =
    FreeExtension.monomial B E.degree 0 (b₀ p.2) *
      orderedMonomial (FreeExtension.gen B E.degree) p.1.1
  rw [FreeExtension.orderedMonomial_gen, ← FreeExtension.monomial_eq_mul,
    FreeExtension.monomial_coe]

omit [LinearOrder ι₀] in
theorem sumGen_mem (hx₀ : ∀ i, x₀ i ∈ B.obj.deg (n₀ i : ℤ)) (i : Lex (ι₀ ⊕ E.Index)) :
    E.sumGen x₀ i ∈ E.total.obj.deg (E.sumDegree n₀ i : ℤ) := by
  change ι₀ ⊕ E.Index at i
  rcases i with j | j
  · exact E.incl.hom.map_mem (hx₀ j)
  · exact E.gen_mem j

omit [LinearOrder ι₀] in
/-- An extension of a semifree algebra is semifree. -/
theorem isSemifree_total (hB : IsSemifree B) : IsSemifree E.total := by
  obtain ⟨ι₀, o₀, x₀, n₀, hx₀, -, b₀, hb₀⟩ := hB
  exact ⟨Lex (ι₀ ⊕ E.Index), inferInstance, E.sumGen x₀, E.sumDegree n₀, E.sumGen_mem x₀ hx₀,
    fun i hi => mul_self_eq_zero_of_odd hi (E.sumGen_mem x₀ hx₀ i),
    E.sumBasis b₀, E.sumBasis_apply x₀ b₀ hb₀⟩

end CellExtension

open CellExtension

variable {k : Type u} [CommRing k]

/-- The structure map of a commutative dg algebra, from the ground ring. -/
noncomputable def fromGround (A : CommDGAlgCat.{u} k) : groundAlgebra k ⟶ A :=
  groundMap (groundAlgebra k) A Function.bijective_id

/-- Maps out of the ground ring are equal. -/
theorem groundAlgebra_hom_ext {A : CommDGAlgCat.{u} k} (f g : groundAlgebra k ⟶ A) : f = g :=
  eq_of_scalars (R := groundAlgebra k) Function.bijective_id f g

variable [Algebra ℚ k]

/-- The semifree resolution of a commutative dg algebra. -/
noncomputable def semifreeResolution (A : CommDGAlgCat.{u} k) : CommDGAlgCat.{u} k :=
  (Factorization.extension (fromGround A)).total

/-- The map from the resolution to the algebra. -/
noncomputable def resolutionProj (A : CommDGAlgCat.{u} k) : semifreeResolution A ⟶ A :=
  Factorization.proj (fromGround A)

/-- The resolution is semifree. -/
theorem isSemifree_semifreeResolution (A : CommDGAlgCat.{u} k) :
    IsSemifree (semifreeResolution A) :=
  CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k)

omit [Algebra ℚ k] in
theorem groundAlgebra_deg_eq_zero (m : ℤ) (hm : m < 0) (a : (groundAlgebra k).obj.carrier)
    (ha : a ∈ (groundAlgebra k).obj.deg m) : a = 0 :=
  eq_zero_of_mem_groundDeg k hm.ne ha

/-- The resolution of a connective algebra maps onto it. -/
theorem surjective_resolutionProj (A : CommDGAlgCat.{u} k)
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) :
    Function.Surjective (resolutionProj A).hom.toAlgHom :=
  CommDGAlgCat.surjective_of_forall_mem _
    (Factorization.exists_proj_eq (fromGround A) hA)

/-- The kernel of the map from the resolution is acyclic. -/
theorem resolutionProj_exists_primitive (A : CommDGAlgCat.{u} k)
    (a : (semifreeResolution A).obj.carrier) (ha : (resolutionProj A).hom.toAlgHom a = 0)
    (hda : (semifreeResolution A).obj.d a = 0) :
    ∃ c, (resolutionProj A).hom.toAlgHom c = 0 ∧ (semifreeResolution A).obj.d c = a :=
  CommDGAlgCat.exists_kernel_primitive _
    (Factorization.exists_primitive (fromGround A) groundAlgebra_deg_eq_zero) a ha hda

variable {A A' A'' : CommDGAlgCat.{u} k}

/-- The map of resolutions given by a map of algebras. -/
noncomputable def resolutionMap (f : A ⟶ A') : semifreeResolution A ⟶ semifreeResolution A' :=
  Factorization.map (fromGround A) (fromGround A') (𝟙 _) f (groundAlgebra_hom_ext _ _)

/-- The maps from the resolutions are natural. -/
theorem resolutionMap_proj (f : A ⟶ A') :
    resolutionMap f ≫ resolutionProj A' = resolutionProj A ≫ f :=
  Factorization.map_proj _ _ _ f _

/-- The resolution preserves identities. -/
theorem resolutionMap_id (A : CommDGAlgCat.{u} k) : resolutionMap (𝟙 A) = 𝟙 _ :=
  Factorization.map_id _ _

/-- The resolution preserves composition. -/
theorem resolutionMap_comp (f : A ⟶ A') (g : A' ⟶ A'') :
    resolutionMap (f ≫ g) = resolutionMap f ≫ resolutionMap g :=
  Factorization.map_comp (fromGround A) (fromGround A') (𝟙 _) f (groundAlgebra_hom_ext _ _)
    (fromGround A'') (𝟙 _) g (groundAlgebra_hom_ext _ _) (groundAlgebra_hom_ext _ _)

end DerivedGeometry
