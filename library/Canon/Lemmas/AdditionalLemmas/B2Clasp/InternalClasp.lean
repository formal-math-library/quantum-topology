/-
Clasped web spaces of the B2 spider as spaces of webs and as images of internal clasps.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Basis
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace

/-!
# Clasped web spaces and internal clasps of the B2 spider

Kuperberg defines a clasped web space as the span of the non-elliptic webs with non-convex clasps,
and reads it as a quotient of all webs as well, in which the webs with a partly convex clasp are
zero.  The two agree: the span is a complement of the webs that the quotient kills.

An internal clasp of a word `s` is an idempotent web from `s` to `s`, not zero, that annihilates the
webs from words of smaller weight.  Every word has exactly one, the projection on the irreducible
module `V(wt s)`, and a clasped web space is also the space of the webs that end in internal clasps.

* `AdditionalLemmas.B2Clasp.isCompl_span_basisWeb`: the clasped web space as a span of webs.
* `AdditionalLemmas.B2Clasp.IsInternalClasp`: the internal clasps.
* `AdditionalLemmas.B2Clasp.existsUnique_isInternalClasp`: every word has exactly one.
* `AdditionalLemmas.B2Clasp.exists_claspedWebSpace_equiv_range`: the clasped web space as the image of
  the internal clasps.
-/

open CategoryTheory MonoidalCategory FurtherNotions.B2Clasp PresentedBicategory QuantumGroup Skein
  Skein.B2 Skein.PlanarWebCategory Skein.PlanarWebSignature

namespace AdditionalLemmas.B2Clasp

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The words `t` whose weights are less than that of `s`. -/
def IsLower (s t : List Strand) : Prop :=
  WeightLE (weight t) (weight s) ∧ weight t ≠ weight s

theorem IsLower.not_weightLE {s t : List Strand} (h : IsLower s t) :
    ¬ WeightLE (weight s) (weight t) := by
  obtain ⟨⟨c, d, h2, h3⟩, h4⟩ := h
  rintro ⟨a, b, h0, h1⟩
  refine h4 (funext fun i => ?_)
  fin_cases i <;> simp <;> omega

/-- An internal clasp of the word `s`: an idempotent web from `s` to `s`, not zero, that annihilates
every web from a word of smaller weight. -/
structure IsInternalClasp (s : List Strand) (P : ofWord q s ⟶ ofWord q s) : Prop where
  ne_zero : P ≠ 0
  comp_self : P ≫ P = P
  comp_eq_zero {t : List Strand} (h : IsLower s t) (z : ofWord q t ⟶ ofWord q s) : z ≫ P = 0

variable {q}

theorem IsInternalClasp.comp_eq_zero_of_mem_span {s : List Strand} {P : ofWord q s ⟶ ofWord q s}
    (h : IsInternalClasp q s P) {x : ofWord q s ⟶ ofWord q s}
    (hx : x ∈ Submodule.span K (lowerEnds _ IsLower s)) : x ≫ P = 0 := by
  refine (Submodule.span_le (p := (Linear.rightComp K (ofWord q s) P).ker)).2 ?_ hx
  rintro _ ⟨t, u, v, ht, rfl⟩
  exact (Category.assoc u v P).trans ((congrArg _ (h.comp_eq_zero ht v)).trans Limits.comp_zero)

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The module `V(aλ₁ + bλ₂)` has no non-zero morphism to a representation of which `aλ₁ + bλ₂` is
no weight. -/
theorem eq_zero_of_simpleRep_hom
    {M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2))} {y : Fin 2 → ℤ}
    (h : HasTopWeight M y) {x : Fin 2 → ℕ} (hxy : ¬ ∃ ν : Fin 2 → ℤ, 0 ≤ ν ∧
      (fun i => (x i : ℤ)) = y - CartanDatum.typeB2.toWeight ν) (f : simpleRep q x ⟶ M) :
    f = 0 := by
  let R := RootDatum.rootLattice CartanDatum.typeB2
  let wt := CartanDatum.typeB2.weight fun i => (x i : ℤ)
  let g : SimpleModule q R wt →ₗ[Uq K q R] RepModule M.ρ :=
    { f.1 with map_smul' := fun a v => LinearMap.congr_fun (f.2 a) v }
  have hg : g (simpleVac q R wt) = 0 := by
    by_contra h0
    refine hxy (h.exists_of_finrank_ne_zero hq.out fun h1 => h0 ?_)
    have : FiniteDimensional K (RepModule M.ρ) := inferInstanceAs (FiniteDimensional K M.V)
    have hm := map_mem_weightSpace g (K_smul_simpleVac q R wt)
    rw [Submodule.finrank_eq_zero.1 h1] at hm
    exact (Submodule.mem_bot K).1 hm
  have h0 : g = 0 := LinearMap.ext_on (span_simpleVac q R wt) fun v hv => by
    rw [Set.mem_singleton_iff.1 hv, hg, LinearMap.zero_apply]
  exact Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun h0 v)

/-- Schur's lemma for `V(aλ₁ + bλ₂)`. -/
theorem exists_eq_smul_id {x : Fin 2 → ℕ} (f : simpleRep q x ⟶ simpleRep q x) :
    ∃ c : K, f = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := exists_smul_of_linearMap_simpleModule (k := K) (q := q)
    CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 hq.out (x := fun i => x i)
    (fun i => Int.natCast_nonneg _)
    { f.1 with map_smul' := fun a v => LinearMap.congr_fun (f.2 a) v }
  exact ⟨c, Hopf.FDRep.hom_ext (LinearMap.ext hc)⟩

variable (q)

/-- **The clasped web space as a space of webs.**  The non-elliptic webs with non-convex clasps span
a complement of the webs that are zero in the clasped web space. -/
theorem isCompl_span_basisWeb (C : List (List Strand)) :
    IsCompl (Submodule.span K
        (basisWeb q '' {c : BasisWeb C.flatten | ¬ HasPartlyConvexClasp C c.1}))
      (Submodule.span K (partlyConvexWebs q C)) := by
  obtain ⟨hli, -, -⟩ := basis_of_code (q := q) (exists_code_nonElliptic C.flatten)
  refine ⟨Disjoint.mono_right (span_partlyConvexWebs_le q C) (hli.disjoint_span_image
    (Set.disjoint_left.2 fun c hc hc' => hc hc')), ?_⟩
  rw [codisjoint_iff, eq_top_iff, ← span_basisWeb_eq_top q C.flatten, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  by_cases hc : HasPartlyConvexClasp C c.1
  · exact Submodule.mem_sup_right
      ((Submodule.Quotient.mk_eq_zero _).1 (mk_eq_zero_of_hasPartlyConvexClasp q hc))
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨c, hc, rfl⟩)

/-- The web that is the projection of the tensor product along the word `s` on `V(wt s)`. -/
theorem exists_projection (h2 : (2 : K) ≠ 0) (s : List Strand) :
    ∃ P : ofWord q s ⟶ ofWord q s, P ≠ 0 ∧
      (∀ x : ofWord q s ⟶ ofWord q s, ∃ c : K, P ≫ x ≫ P = c • P) ∧
      𝟙 _ - P ∈ Submodule.span K (lowerEnds _ IsLower s) ∧
      ∀ t, ¬ WeightLE (weight s) (weight t) →
        (∀ z : ofWord q t ⟶ ofWord q s, z ≫ P = 0) ∧ ∀ z : ofWord q s ⟶ ofWord q t, P ≫ z = 0 := by
  have hC := CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
  obtain ⟨-, Φ, ⟨hfull, hfaith, -⟩, -⟩ := spiderFunctor_equivalence_of_code (q := q)
    exists_code_nonElliptic
  choose! t ht using fun z => exists_weight_eq (z := z)
  obtain ⟨π, ι, h1, hlow⟩ := (hasTopWeight_tensorWord q s).exists_splitting h2 hC hq.out
    (fun z => tensorWord (strandRep q) (t z))
    (fun z hz => Eq.mp (congrArg _ (ht z hz)) (hasTopWeight_tensorWord q (t z)))
    (S := simpleRep q (weight s)) (LinearEquiv.refl _ _)
  let w := wordIso Φ.functor Φ.strandIso
  let L : (tensorWord (strandRep q) s ⟶ tensorWord (strandRep q) s) →ₗ[K]
      (ofWord q s ⟶ ofWord q s) :=
    { toFun := fun f => Φ.functor.preimage ((w s).hom ≫ f ≫ (w s).inv)
      map_add' := fun f g => Φ.functor.map_injective (by simp)
      map_smul' := fun r f => Φ.functor.map_injective (by simp) }
  have hL (f) : Φ.functor.map (L f) = (w s).hom ≫ f ≫ (w s).inv := Φ.functor.map_preimage _
  refine ⟨L (π ≫ ι), fun h => ?_, fun x => ?_, ?_, fun t h => ⟨fun z => ?_, fun z => ?_⟩⟩
  · have h3 := hL (π ≫ ι)
    rw [h, Functor.map_zero] at h3
    have h4 : ι ≫ (w s).inv ≫ ((w s).hom ≫ (π ≫ ι) ≫ (w s).inv) ≫ (w s).hom ≫ π = 𝟙 _ := by
      simp [h1]
    rw [← h3, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero] at h4
    exact simpleVac_ne_zero q (RootDatum.rootLattice CartanDatum.typeB2) _
      (LinearMap.congr_fun (congrArg Subtype.val h4) _).symm
  · obtain ⟨c, hc⟩ := exists_eq_smul_id (ι ≫ (w s).inv ≫ Φ.functor.map x ≫ (w s).hom ≫ π)
    refine ⟨c, Φ.functor.map_injective ?_⟩
    simpa [hL] using congrArg (fun f => (w s).hom ≫ π ≫ f ≫ ι ≫ (w s).inv) hc
  · have h3 : L (𝟙 _ - π ≫ ι) = 𝟙 _ - L (π ≫ ι) := by
      rw [map_sub]
      congr 1
      exact Φ.functor.map_injective (by simp [hL])
    rw [← h3]
    refine Submodule.mem_comap.1
      (Submodule.span_le (p := (Submodule.span K _).comap L).2 ?_ hlow)
    rintro _ ⟨z, ν, hz, hν, hν0, hzν, u, v, rfl⟩
    refine Submodule.subset_span ⟨t z, Φ.functor.preimage ((w s).hom ≫ u ≫ (w (t z)).inv),
      Φ.functor.preimage ((w (t z)).hom ≫ v ≫ (w s).inv),
      ⟨weightLE_iff.2 ⟨ν, hν, (ht z hz).trans hzν⟩, fun h => hν0 ?_⟩,
      Φ.functor.map_injective (by simp [L])⟩
    rw [← ht z hz, h, eq_comm, sub_eq_self, ← CartanDatum.toWeight_zero] at hzν
    exact hC.toWeight_injective hzν
  · have h3 := (hasTopWeight_tensorWord q t).eq_zero_of_hom hC hq.out (S := simpleRep q (weight s))
      (LinearEquiv.refl _ _) (fun h' => h (weightLE_iff.2 h'))
      ((w t).inv ≫ Φ.functor.map z ≫ (w s).hom ≫ π)
    refine Φ.functor.map_injective ?_
    simpa [hL] using congrArg (fun f => (w t).hom ≫ f ≫ ι ≫ (w s).inv) h3
  · have h3 := eq_zero_of_simpleRep_hom (hasTopWeight_tensorWord q t)
      (fun h' => h (weightLE_iff.2 h')) (ι ≫ (w s).inv ≫ Φ.functor.map z ≫ (w t).hom)
    refine Φ.functor.map_injective ?_
    simpa [hL] using congrArg (fun f => (w s).hom ≫ π ≫ f ≫ (w t).inv) h3

/-- The only internal clasp of a word `s` annihilates the webs from and to all words whose weights
are not greater than or equal to that of `s`, and differs from the bare strands by webs that factor
through words of smaller weight. -/
theorem exists_isInternalClasp_iff (h2 : (2 : K) ≠ 0) (s : List Strand) :
    ∃ P : ofWord q s ⟶ ofWord q s, (∀ Q, IsInternalClasp q s Q ↔ Q = P) ∧
      𝟙 _ - P ∈ Submodule.span K (lowerEnds _ IsLower s) ∧
      ∀ t, ¬ WeightLE (weight s) (weight t) →
        (∀ z : ofWord q t ⟶ ofWord q s, z ≫ P = 0) ∧ ∀ z : ofWord q s ⟶ ofWord q t, P ≫ z = 0 := by
  obtain ⟨P, h0, hc, hP, hlow⟩ := exists_projection q h2 s
  have hcl {Q : ofWord q s ⟶ ofWord q s} (h : IsInternalClasp q s Q) : P ≫ Q = Q := by
    have h3 := h.comp_eq_zero_of_mem_span hP
    rwa [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, eq_comm] at h3
  have hPP : P ≫ P = P := by
    have h3 : (𝟙 _ - P) ≫ P = 0 := by
      refine (Submodule.span_le (p := (Linear.rightComp K (ofWord q s) P).ker)).2 ?_ hP
      rintro _ ⟨t, u, v, ht, rfl⟩
      exact (Category.assoc u v P).trans
        ((congrArg _ ((hlow t ht.not_weightLE).1 v)).trans Limits.comp_zero)
    rwa [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, eq_comm] at h3
  refine ⟨P, fun Q => ⟨fun h => ?_, ?_⟩, hP, hlow⟩
  · have h3 : (P ≫ Q) ≫ (𝟙 _ - P) = 0 := by
      refine (Submodule.span_le (p := (Linear.leftComp K (ofWord q s) (P ≫ Q)).ker)).2 ?_ hP
      rintro _ ⟨t, u, v, ht, rfl⟩
      simpa using congrArg (· ≫ v) ((hlow t ht.not_weightLE).2 (Q ≫ u))
    obtain ⟨c, hc⟩ := hc Q
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero, Category.assoc, hc, hcl h] at h3
    subst h3
    have h4 := h.comp_self
    rw [Linear.smul_comp, Linear.comp_smul, hPP] at h4
    exact smul_right_injective _ (fun h5 => h.ne_zero (by rw [h5, zero_smul])) h4
  · rintro rfl
    exact ⟨h0, hPP, fun ht z => (hlow _ ht.not_weightLE).1 z⟩

/-- Every word has exactly one internal clasp. -/
theorem existsUnique_isInternalClasp (h2 : (2 : K) ≠ 0) (s : List Strand) :
    ∃! P : ofWord q s ⟶ ofWord q s, IsInternalClasp q s P :=
  let ⟨P, hP, _⟩ := exists_isInternalClasp_iff q h2 s
  ⟨P, (hP P).2 rfl, fun Q => (hP Q).1⟩

variable {q} {P : ∀ s, ofWord q s ⟶ ofWord q s}

/-- A combination of webs is zero in the clasped web space exactly if it vanishes when internal
clasps are put at the clasps. -/
theorem comp_atWords_eq_zero_iff (h2 : (2 : K) ≠ 0) (hP : ∀ s, IsInternalClasp q s (P s))
    {C : List (List Strand)} (x : 𝟙_ (Spider q) ⟶ ofWord q C.flatten) :
    x ≫ atWords P C = 0 ↔ x ∈ Submodule.span K (partlyConvexWebs q C) := by
  choose R hR hid hlow using exists_isInternalClasp_iff q h2
  obtain rfl : P = R := funext fun s => (hR s (P s)).1 (hP s)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hid' (s) : 𝟙 _ - P s ∈ Submodule.span K
        (lowerEnds _ (fun s t => ¬ WeightLE (weight s) (weight t)) s) := by
      refine Submodule.span_mono ?_ (hid s)
      rintro _ ⟨t, u, v, ht, rfl⟩
      exact ⟨t, u, v, ht.not_weightLE, rfl⟩
    have h1 := comp_mem_span_cutWebs x (id_sub_atWords_mem_span_cutWebs hid' C)
    rwa [Preadditive.comp_sub, h, sub_zero, Category.comp_id] at h1
  · refine (Submodule.span_le (p := (Linear.rightComp K _ (atWords P C)).ker)).2 (fun y hy => ?_) h
    have h1 := map_topProj_eq_zero (F := 𝟭 (Spider q)) (π := P)
      (P := fun s t => ¬ WeightLE (weight s) (weight t)) (fun s t hst v => (hlow s t hst).1 v) hy
    have h2 := map_atWords (F := 𝟭 (Spider q)) (π := P) (ι := fun s => 𝟙 _) (e := P)
      (fun s => (Category.comp_id _).symm) C
    change y ≫ (𝟭 (Spider q)).map (atWords P C) = 0
    rw [h2]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans Limits.zero_comp)

/-- **The clasped web space as the image of the internal clasps.**  A web goes to the web with an
internal clasp at each of its clasps. -/
theorem exists_claspedWebSpace_equiv_range (h2 : (2 : K) ≠ 0)
    (hP : ∀ s, IsInternalClasp q s (P s)) (C : List (List Strand)) :
    ∃ e : ClaspedWebSpace q C ≃ₗ[K] (Linear.rightComp K (𝟙_ (Spider q)) (atWords P C)).range,
      ∀ x : 𝟙_ (Spider q) ⟶ ofWord q C.flatten,
        (e (Submodule.Quotient.mk x) : 𝟙_ (Spider q) ⟶ ofWord q C.flatten) = x ≫ atWords P C :=
  ⟨(Submodule.quotEquivOfEq _ _
    (Submodule.ext fun x => (comp_atWords_eq_zero_iff h2 hP x).symm)).trans
      (LinearMap.quotKerEquivRange _), fun _ => rfl⟩

end

end AdditionalLemmas.B2Clasp
