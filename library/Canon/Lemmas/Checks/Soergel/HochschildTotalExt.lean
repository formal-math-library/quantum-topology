/-
Hochschild cohomology as one module is the sum of the `Ext` groups of the terms.
-/
import Canon.Lemmas.Checks.Soergel.HochschildExt
import Canon.Lemmas.Checks.Soergel.TermParts
import Canon.Lemmas.Soergel.RestrictVariables
import Canon.Soergel.HochschildTotal

/-!
# The triply graded module of Hochschild cohomology as `Ext`

Let `S` be a set of variables.  A complex `M` of graded bimodules over the ring of all the variables
is one over the polynomial ring `R` in the variables of `S`, and `HochschildTotal M S` is the sum of
the groups `Ext_{R ⊗ R}(R, -)` of its terms, in all degrees.  The differential is the one that the
differential of `M` induces by functoriality, and the parts of the three degrees are those of
Hochschild cohomology.

## Main definitions

* `Checks.Hochschild.totalEquivExt`.
-/

open CategoryTheory Abelian DirectSum Soergel BimoduleComplex
open scoped ModuleCat.Algebra

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (S : Finset (Fin n))

/-- A complex of bimodules over the polynomial ring in the variables of `S`. -/
abbrev restrictTo : BimoduleComplex k S.card :=
  M.restrictVariables (S.orderEmbOfFin rfl)

/-- The subsets of `S` are the sets of variables of the smaller polynomial ring. -/
def subsetEquiv : {I : Finset (Fin n) // I ⊆ S} ≃ Finset (Fin S.card) where
  toFun I := I.1.preimage (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl).injective.injOn
  invFun J := ⟨J.map (S.orderEmbOfFin rfl).toEmbedding, fun i hi => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
    exact S.orderEmbOfFin_mem rfl l⟩
  left_inv I := Subtype.ext (Finset.ext fun i => by
    simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨_, h, hl⟩ => hl ▸ h, fun hi => ?_⟩
    obtain ⟨l, rfl⟩ := (S.range_orderEmbOfFin rfl).ge (I.2 hi)
    exact ⟨l, hi, rfl⟩)
  right_inv J := Finset.ext fun i => by simp

/-- The cochains of the variables in `S` as cochains over the smaller polynomial ring. -/
def cochainsEquiv : M.KoszulCochains S ≃ₗ[k] (Finset (Fin S.card) → (restrictTo M S).carrier) :=
  LinearEquiv.funCongrLeft k M.carrier (subsetEquiv S).symm

/-- The Koszul signs of a set of variables in `S` do not change when the variables of `S` are
numbered anew in their order. -/
theorem koszulSign_map (I : Finset (Fin S.card)) (i : Fin S.card) :
    koszulSign (I.map (S.orderEmbOfFin rfl).toEmbedding) (S.orderEmbOfFin rfl i) =
      koszulSign I i := by
  unfold koszulSign
  rw [Finset.filter_map, Finset.card_map]
  congr 3
  ext l
  simp

/-- A sum over the elements of `S` is the sum over their numbers in `S`. -/
theorem sum_eq_sum_orderEmbOfFin {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    ∑ i ∈ S, f i = ∑ l, f (S.orderEmbOfFin rfl l) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  exact Finset.sum_map _ _ _

/-- The comparison of the cochains of the variables in `S` with those of the smaller polynomial ring
commutes with the Koszul differentials. -/
theorem cochainsEquiv_koszulOn (φ : M.KoszulCochains S) :
    cochainsEquiv M S (M.koszulOn S φ) = (restrictTo M S).koszulD (cochainsEquiv M S φ) := by
  funext J
  change M.koszulOn S φ ((subsetEquiv S).symm J) = _
  rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply, sum_eq_sum_orderEmbOfFin, koszulD_apply]
  have hmem (l : Fin S.card) :
      S.orderEmbOfFin rfl l ∈ ((subsetEquiv S).symm J).1 ↔ l ∈ J :=
    Finset.mem_map' _
  refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ J) (fun l hl => ?_)
    fun l hl => ?_).symm
  · rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply,
      if_neg ((hmem l).not.2 (Finset.mem_sdiff.1 hl).2), map_zero]
  · rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply, if_pos ((hmem l).2 hl),
      map_zsmul]
    refine congrArg₂ (· • ·) (koszulSign_map S J l).symm (congrArg (M.theta _) (congrArg φ ?_))
    exact Subtype.ext (Finset.map_erase _ J l)

/-- The inverse comparison of the cochains commutes with the Koszul differentials. -/
theorem koszulOn_cochainsEquiv_symm (φ : Finset (Fin S.card) → (restrictTo M S).carrier) :
    M.koszulOn S ((cochainsEquiv M S).symm φ) =
      (cochainsEquiv M S).symm ((restrictTo M S).koszulD φ) := by
  rw [LinearEquiv.eq_symm_apply, cochainsEquiv_koszulOn, LinearEquiv.apply_symm_apply]

section Bidegree

variable {m : ℕ} (N : BimoduleComplex k m) (j : ℕ) (b : ℤ)

/-- The part of a family of elements on the sets of `j` variables, in the term of homological
degree `b`. -/
def bidegreePart : Module.End k (Finset (Fin m) → N.carrier) :=
  LinearMap.pi fun J => if J.card = j then termPart N b ∘ₗ LinearMap.proj J else 0

/-- The part of degrees `j` and `b` of a family has the parts of homological degree `b` of its
elements on the sets of `j` variables, and zero on the others. -/
theorem bidegreePart_apply (φ : Finset (Fin m) → N.carrier) (J : Finset (Fin m)) :
    bidegreePart N j b φ J = if J.card = j then termPart N b (φ J) else 0 := by
  rw [bidegreePart, LinearMap.pi_apply]
  split <;> rfl

/-- The part of degrees `j` and `b` of a family lives on the sets of `j` variables, with values in
the term of homological degree `b`. -/
theorem bidegreePart_mem (φ : Finset (Fin m) → N.carrier) :
    bidegreePart N j b φ ∈ termFamilies N b (· = j) := by
  intro J
  rw [bidegreePart_apply]
  split
  next h => exact ⟨termPart_mem b _, fun h' => absurd h h'⟩
  next => exact ⟨zero_mem _, fun _ => rfl⟩

variable {N j b} in
/-- A family of degrees `j` and `b` is its own part of these degrees. -/
theorem bidegreePart_of_mem {φ : Finset (Fin m) → N.carrier} (hφ : φ ∈ termFamilies N b (· = j)) :
    bidegreePart N j b φ = φ := by
  funext J
  rw [bidegreePart_apply]
  split
  next => exact termPart_of_mem (hφ J).1
  next h => exact ((hφ J).2 h).symm

variable {N j b} in
/-- A family has no part of other degrees than its own. -/
theorem bidegreePart_of_mem_ne {j' : ℕ} {b' : ℤ} (h : (j, b) ≠ (j', b'))
    {φ : Finset (Fin m) → N.carrier} (hφ : φ ∈ termFamilies N b' (· = j')) :
    bidegreePart N j b φ = 0 := by
  funext J
  rw [bidegreePart_apply, Pi.zero_apply]
  split
  next hJ =>
    by_cases hj : j = j'
    · exact termPart_of_mem_ne (fun hb => h (by rw [hj, hb])) (hφ J).1
    · rw [(hφ J).2 fun hJ' => hj (hJ.symm.trans hJ'), map_zero]
  next => rfl

/-- The Koszul differential takes the part of degrees `j` and `b` of a family to the part of degrees
`j + 1` and `b` of its image. -/
theorem koszulD_bidegreePart (φ : Finset (Fin m) → N.carrier) :
    N.koszulD (bidegreePart N j b φ) = bidegreePart N (j + 1) b (N.koszulD φ) := by
  funext J
  rw [koszulD_apply, bidegreePart_apply]
  split
  next h =>
    rw [koszulD_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : (J.erase i).card = j := by rw [Finset.card_erase_of_mem hi, h, Nat.add_sub_cancel]
    rw [bidegreePart_apply, if_pos hc, theta_termPart, map_zsmul]
  next h =>
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [bidegreePart_apply, if_neg fun hc => h (by rw [← Finset.card_erase_add_one hi, hc]),
      map_zero, smul_zero]

/-- The part of degrees `j` and `b` of a coboundary is a coboundary with values in the term. -/
theorem bidegreePart_koszulD_mem (φ : Finset (Fin m) → N.carrier) :
    bidegreePart N j b (N.koszulD φ) ∈ termCoboundaries N j b := by
  rcases j with - | j
  · refine ⟨0, zero_mem _, (map_zero _).trans (funext fun J => ?_)⟩
    rw [bidegreePart_apply, koszulD_apply]
    split
    next h => rw [Finset.card_eq_zero.1 h, Finset.sum_empty, map_zero, Pi.zero_apply]
    next => rfl
  · refine ⟨bidegreePart N j b φ, fun J => ?_, koszulD_bidegreePart N j b φ⟩
    have h := bidegreePart_mem N j b φ J
    exact ⟨h.1, fun hJ => h.2 fun hJ' => hJ (congrArg (· + 1) hJ')⟩

/-- Every family of elements is the sum of finitely many of its parts. -/
theorem exists_sum_bidegreePart (φ : Finset (Fin m) → N.carrier) :
    ∃ s : Finset (ℕ × ℤ), ∑ p ∈ s, bidegreePart N p.1 p.2 φ = φ := by
  classical
  choose s hs using fun J => exists_sum_termPart (φ J)
  refine ⟨Finset.range (m + 1) ×ˢ Finset.univ.biUnion s, funext fun J => ?_⟩
  simp only [Finset.sum_apply, Finset.sum_product, bidegreePart_apply]
  have hJ : J.card ∈ Finset.range (m + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.card_le_univ J).trans_eq (Fintype.card_fin m)))
  rw [Finset.sum_eq_single_of_mem J.card hJ fun j _ hj => Finset.sum_eq_zero fun b _ =>
    if_neg (Ne.symm hj)]
  simp only [if_true]
  exact hs J _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ J))

end Bidegree

/-- The cocycles of one Hochschild degree and one term, modulo the coboundaries, inside Hochschild
cohomology. -/
def termInclusion (p : ℕ × ℤ) : (termCocycles (restrictTo M S) p.1 p.2 ⧸
    (termCoboundaries (restrictTo M S) p.1 p.2).submoduleOf
      (termCocycles (restrictTo M S) p.1 p.2)) →ₗ[k] M.HochschildTotal S :=
  subquotientMap (cochainsEquiv M S).symm.toLinearMap
    (fun φ hφ => (koszulOn_cochainsEquiv_symm M S φ).trans
      ((congrArg (cochainsEquiv M S).symm hφ.2).trans (map_zero _)))
    (by
      rintro _ ⟨ψ, -, rfl⟩
      exact ⟨_, koszulOn_cochainsEquiv_symm M S ψ⟩)

/-- The cocycles modulo the coboundaries of all Hochschild degrees and all terms together are the
whole Hochschild cohomology. -/
theorem bijective_toModule_termInclusion :
    Function.Bijective (DirectSum.toModule k (ℕ × ℤ) _ (termInclusion M S)) := by
  refine bijective_toModule_subquotientMap _ _ _
    (fun p => bidegreePart (restrictTo M S) p.1 p.2 ∘ₗ (cochainsEquiv M S).toLinearMap)
    (fun p w hw => ⟨bidegreePart_mem _ _ _ _, ?_⟩) ?_ (fun w _ => ?_) (fun p φ hφ => ?_)
    (fun p p' h φ hφ => ?_)
  · refine (koszulD_bidegreePart _ _ _ _).trans (Eq.trans (congrArg _ ?_) (map_zero _))
    exact (cochainsEquiv_koszulOn M S w).symm.trans ((congrArg _ hw).trans (map_zero _))
  · rintro p _ ⟨ψ, rfl⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, cochainsEquiv_koszulOn]
    exact bidegreePart_koszulD_mem _ _ _ _
  · obtain ⟨s, hs⟩ := exists_sum_bidegreePart (restrictTo M S) (cochainsEquiv M S w)
    refine ⟨s, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_sum]
    rw [hs, LinearEquiv.symm_apply_apply]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact bidegreePart_of_mem hφ.1
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact bidegreePart_of_mem_ne h hφ.1

/-- The sum of the `Ext` groups as the sum of the classes of cocycles. -/
def extSumEquiv (N : BimoduleComplex k n) :
    (⨁ p : ℕ × ℤ, Ext (ringModule k n) (term N p.2) p.1) ≃ₗ[k]
      ⨁ p : ℕ × ℤ, (termCocycles N p.1 p.2 ⧸
        (termCoboundaries N p.1 p.2).submoduleOf (termCocycles N p.1 p.2)) :=
  DirectSum.congrLinearEquiv fun p => (cocycleEquivExt N p.1 p.2).symm

/-- **The module of Hochschild cohomology is the sum of the `Ext` groups.** For a set `S` of
variables and the polynomial ring `R` in them, it is the sum of the groups `Ext_{R ⊗ R}(R, -)` of
the terms of the complex, over all Hochschild and all homological degrees. -/
def totalEquivExt : (⨁ p : ℕ × ℤ, Ext (ringModule k S.card) (term (restrictTo M S) p.2) p.1) ≃ₗ[k]
    M.HochschildTotal S :=
  (extSumEquiv (restrictTo M S)).trans
    (LinearEquiv.ofBijective _ (bijective_toModule_termInclusion M S))

/-- The class of a cocycle as an element of the module of Hochschild cohomology. -/
theorem totalEquivExt_lof (j : ℕ) (b : ℤ) (φ : termCocycles (restrictTo M S) j b) :
    totalEquivExt M S (lof k _ _ (j, b) (cocycleToExt (restrictTo M S) j b φ)) =
      termInclusion M S (j, b) (Submodule.Quotient.mk φ) := by
  have h : extSumEquiv (restrictTo M S) (lof k _ _ (j, b) (cocycleToExt (restrictTo M S) j b φ)) =
      lof k _ _ (j, b) (Submodule.Quotient.mk φ) := by
    rw [extSumEquiv, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    exact congrArg (lof k _ _ (j, b)) ((LinearEquiv.symm_apply_eq _).2 rfl)
  rw [totalEquivExt, LinearEquiv.trans_apply, h, LinearEquiv.ofBijective_apply, toModule_lof]

/-- The differential of Hochschild cohomology is the map that the differential of the complex
induces on the `Ext` groups by functoriality. -/
theorem hochschildDifferential_totalEquivExt (j : ℕ) (b : ℤ)
    (x : Ext (ringModule k S.card) (term (restrictTo M S) b) j) :
    M.hochschildDifferential S (totalEquivExt M S (lof k _ _ (j, b) x)) =
      totalEquivExt M S (lof k _ _ (j, b + 1)
        (x.comp (Ext.mk₀ (termD (restrictTo M S) b)) (add_zero j))) := by
  obtain ⟨φ, rfl⟩ := cocycleToExt_surjective (restrictTo M S) j b x
  rw [cocycleToExt_comp_termD φ ⟨_, compLeft_d_mem_termCocycles φ.2⟩ fun I => rfl,
    totalEquivExt_lof, totalEquivExt_lof]
  rfl

/-- The comparison of the cochains respects the internal, the Hochschild and the homological
degree. -/
theorem cochainsEquiv_symm_mem_koszulPiece {a b : ℤ} {j : ℕ}
    {φ : Finset (Fin S.card) → (restrictTo M S).carrier} :
    (cochainsEquiv M S).symm φ ∈ M.koszulPiece S a j b ↔
      φ ∈ (restrictTo M S).hochschildCochain a j b := by
  rw [mem_koszulPiece]
  refine (subsetEquiv S).forall_congr fun {I} => ?_
  have hI : (subsetEquiv S I).card = I.1.card :=
    (Finset.card_map _).symm.trans
      (congrArg (fun J => J.1.card) ((subsetEquiv S).symm_apply_apply I))
  rw [hI]
  rfl

/-- The classes of internal degree `a` are the part of the module of this internal degree. -/
theorem range_totalEquivExt (a : ℤ) (j : ℕ) (b : ℤ) :
    LinearMap.range ((totalEquivExt M S).toLinearMap ∘ₗ lof k _ _ (j, b) ∘ₗ
      (cohomologyEquivExt (restrictTo M S) j b).toLinearMap ∘ₗ lof k _ _ a) =
        M.hochschildPiece S a j b := by
  have h (φ : (restrictTo M S).hochschildCocycle a j b) :
      totalEquivExt M S (lof k _ _ (j, b) (cohomologyEquivExt (restrictTo M S) j b
        (lof k _ _ a (Submodule.Quotient.mk φ)))) =
      termInclusion M S (j, b) (Submodule.Quotient.mk
        ⟨φ.1, hochschildCocycle_le (restrictTo M S) j b a φ.2⟩) := by
    rw [← totalEquivExt_lof]
    exact congrArg (fun x => totalEquivExt M S (lof k _ _ (j, b) x)) (cohomologyEquivExt_lof a _)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (h φ).symm ▸ ⟨_, (cochainsEquiv_symm_mem_koszulPiece M S).2 φ.2.1, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : (cochainsEquiv M S).symm (cochainsEquiv M S v.1) ∈ M.koszulPiece S a j b := by
      rw [LinearEquiv.symm_apply_apply]
      exact hv
    refine ⟨Submodule.Quotient.mk ⟨cochainsEquiv M S v.1,
      (cochainsEquiv_symm_mem_koszulPiece M S).1 hv', ?_⟩, (h _).trans ?_⟩
    · exact (cochainsEquiv_koszulOn M S v.1).symm.trans ((congrArg _ v.2).trans (map_zero _))
    · exact congrArg Submodule.Quotient.mk (Subtype.ext ((cochainsEquiv M S).symm_apply_apply v.1))

/-- **The triply graded complex of Hochschild cohomology** is the sum of the groups
`Ext_{R ⊗ R}(R, -)` of the terms of the complex, for the polynomial ring `R` in the variables of
`S`.  Its parts are those of the internal degrees of these groups, and its differential is the one
that the differential of the complex induces on them. -/
theorem exists_equiv_hochschildTotal :
    ∃ e : (⨁ p : ℕ × ℤ, Ext (ringModule k S.card) (term (restrictTo M S) p.2) p.1) ≃ₗ[k]
        (M.HochschildTotal S).carrier,
      (∀ (a : ℤ) (j : ℕ) (b : ℤ), (M.HochschildTotal S).piece a j b =
        LinearMap.range (e.toLinearMap ∘ₗ lof k _ _ (j, b) ∘ₗ
          (cohomologyEquivExt (restrictTo M S) j b).toLinearMap ∘ₗ lof k _ _ a)) ∧
      ∀ (j : ℕ) (b : ℤ) (x : Ext (ringModule k S.card) (term (restrictTo M S) b) j),
        (M.HochschildTotal S).d (e (lof k _ _ (j, b) x)) =
          e (lof k _ _ (j, b + 1) (x.comp (Ext.mk₀ (termD (restrictTo M S) b)) (add_zero j))) :=
  ⟨totalEquivExt M S, fun a j b => (range_totalEquivExt M S a j b).symm,
    hochschildDifferential_totalEquivExt M S⟩

end Checks.Hochschild
