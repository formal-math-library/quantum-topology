/-
The homology of a free complex determines its homotopy type and its homology with all coefficients.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology

/-!
# Universal coefficients for endomorphisms

Let `δ` and `ε` be endomorphisms with square zero of free modules, of any rank, over a principal
ideal domain.  An isomorphism of their homologies comes from a chain map, and this chain map is a
homotopy equivalence, since its mapping cone contracts.  So an integral complex determines its
homology over every commutative ring up to isomorphism by its integral homology.

## Main results

* `FarFloer.exists_cyclesMap_eq`: maps on homology come from chain maps.
* `FarFloer.exists_homotopyEquiv`: complexes with isomorphic homology are homotopy equivalent.
* `FarFloer.nonempty_linearEquiv_of_integral`: **universal coefficients**.
-/

open Finsupp LinearMap

noncomputable section

namespace FarFloer

section Domain

variable {R V W : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup V]
  [Module R V] [Module.Free R V] [AddCommGroup W] [Module R W] {δ : V →ₗ[R] V} {ε : W →ₗ[R] W}
  (hδ : ∀ v, δ (δ v) = 0)

include hδ

/-- An acyclic free complex of any rank contracts. -/
private theorem exists_contraction_of_free (h : Subsingleton (CyclesModBoundaries δ)) :
    ∃ κ : V →ₗ[R] V, ∀ v, δ (κ v) + κ (δ v) = v := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (ker δ)
  let d := δ.codRestrict (ker δ) hδ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d LinearMap.id fun v =>
    ((Submodule.Quotient.mk_eq_zero ((range δ).submoduleOf (ker δ)) (x := v)).1
      (Subsingleton.elim _ _)).imp fun _ => Subtype.ext
  have hs' (z) : δ (s z) = z := congrArg Subtype.val (LinearMap.congr_fun hs z)
  let r : V →ₗ[R] ker δ := (LinearMap.id - s ∘ₗ d).codRestrict _ fun v => by
    rw [mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs']
    exact sub_self (δ v)
  refine ⟨s ∘ₗ r, fun v => ?_⟩
  have h : r (δ v) = d v := Subtype.ext <| by
    change δ v - s (d (δ v)) = δ v
    rw [show d (δ v) = 0 from Subtype.ext (hδ v), map_zero, sub_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hs', h]
  exact sub_add_cancel v (s (d v))

/-- **A map on homology comes from a chain map** if the first complex is free. -/
theorem exists_cyclesMap_eq (φ : CyclesModBoundaries δ →ₗ[R] CyclesModBoundaries ε) :
    ∃ (f : V →ₗ[R] W) (hf : ∀ v, f (δ v) = ε (f v)), cyclesMap f hf = φ := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (ker δ)
  have := Submodule.free_of_free_of_isPrincipalIdealRing (range δ)
  let d := δ.codRestrict (ker δ) hδ
  obtain ⟨a, ha⟩ := Module.projective_lifting_property
    ((range ε).submoduleOf (ker ε)).mkQ (φ ∘ₗ ((range δ).submoduleOf (ker δ)).mkQ)
    (Submodule.mkQ_surjective _)
  have had (v) : (a (d v) : W) ∈ range ε := by
    refine (Submodule.Quotient.mk_eq_zero ((range ε).submoduleOf (ker ε))).1 ?_
    refine (LinearMap.congr_fun ha (d v)).trans ?_
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)).trans (map_zero φ)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property δ.rangeRestrict LinearMap.id
    δ.surjective_rangeRestrict
  obtain ⟨t, ht⟩ := Module.projective_lifting_property ε.rangeRestrict
    ((Submodule.subtype _ ∘ₗ a ∘ₗ d).codRestrict (range ε) had) ε.surjective_rangeRestrict
  have hσ' (b) : δ (σ b) = b := congrArg Subtype.val (LinearMap.congr_fun hσ b)
  have ht' (v) : ε (t v) = a (d v) := congrArg Subtype.val (LinearMap.congr_fun ht v)
  let p : V →ₗ[R] ker δ := (LinearMap.id - σ ∘ₗ δ.rangeRestrict).codRestrict _ fun v => by
    rw [mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hσ']
    exact sub_self (δ v)
  have hp (z : ker δ) : p z = z ∧ δ.rangeRestrict z = 0 := by
    have h : δ.rangeRestrict z = 0 := Subtype.ext z.2
    refine ⟨Subtype.ext ?_, h⟩
    change (z : V) - σ (δ.rangeRestrict z) = z
    rw [h, map_zero, sub_zero]
  let f := Submodule.subtype _ ∘ₗ a ∘ₗ p + t ∘ₗ σ ∘ₗ δ.rangeRestrict
  have hf (z : ker δ) : f z = a z := by
    change (a (p z) : W) + t (σ (δ.rangeRestrict z)) = a z
    rw [(hp z).1, (hp z).2, map_zero, map_zero, add_zero]
  have hf' (v) : f (δ v) = ε (f v) := by
    refine (hf (d v)).trans ?_
    change _ = ε ((a (p v) : W) + t (σ (δ.rangeRestrict v)))
    rw [map_add, (a (p v)).2, zero_add, ht']
    exact congrArg (fun z => (a z : W)) (Subtype.ext (hσ' (δ.rangeRestrict v)).symm)
  refine ⟨f, hf', LinearMap.ext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  exact (congrArg Submodule.Quotient.mk (Subtype.ext (hf z))).trans (LinearMap.congr_fun ha z)

/-- **Free complexes with isomorphic homology are homotopy equivalent.** -/
theorem exists_homotopyEquiv [Module.Free R W] (hε : ∀ w, ε (ε w) = 0)
    (φ : CyclesModBoundaries δ ≃ₗ[R] CyclesModBoundaries ε) :
    ∃ (f : V →ₗ[R] W) (g : W →ₗ[R] V) (s : V →ₗ[R] V) (t : W →ₗ[R] W),
      (∀ v, f (δ v) = ε (f v)) ∧ (∀ w, g (ε w) = δ (g w)) ∧
        (∀ v, g (f v) = v + δ (s v) + s (δ v)) ∧ ∀ w, f (g w) = w - ε (t w) - t (ε w) := by
  obtain ⟨f, hf, hφ⟩ := exists_cyclesMap_eq hδ φ.toLinearMap
  have hφ' (v : ker δ) : φ (Submodule.Quotient.mk v) = Submodule.Quotient.mk
      ⟨f v, by rw [mem_ker, ← hf, mem_ker.1 v.2, map_zero]⟩ :=
    (LinearMap.congr_fun hφ _).symm
  -- the mapping cone
  let D : V × W →ₗ[R] V × W := (-(δ ∘ₗ .fst R V W)).prod (f ∘ₗ .fst R V W + ε ∘ₗ .snd R V W)
  have hD (v w) : D (v, w) = (-δ v, f v + ε w) := rfl
  obtain ⟨κ, hκ⟩ := exists_contraction_of_free (δ := D) (fun ⟨v, w⟩ => by
      rw [hD, hD, map_neg, hδ, map_neg, hf, map_add, hε]
      simp) <| subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨⟨⟨v, w⟩, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨hv, hw⟩ := Prod.ext_iff.1 (mem_ker.1 hv)
    have hv' : δ v = 0 := neg_eq_zero.1 hv
    obtain ⟨v, rfl⟩ : v ∈ range δ := by
      have h : f v ∈ range ε := ⟨-w, (map_neg ε w).trans (eq_neg_of_add_eq_zero_left hw).symm⟩
      have h : φ (Submodule.Quotient.mk ⟨v, hv'⟩) = φ 0 := (hφ' _).trans <|
        ((Submodule.Quotient.mk_eq_zero ((range ε).submoduleOf (ker ε))).2 h).trans
          (map_zero φ).symm
      exact (Submodule.Quotient.mk_eq_zero ((range δ).submoduleOf (ker δ))).1 (φ.injective h)
    have hw' : ε (f v + w) = 0 := by
      rw [map_add, ← hf]
      exact hw
    obtain ⟨z, hz⟩ := φ.surjective (Submodule.Quotient.mk ⟨f v + w, hw'⟩)
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨w', hw'⟩ := (Submodule.Quotient.eq _).1 ((hφ' z).symm.trans hz)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(z - v, -w'), Prod.ext ?_ ?_⟩
    · change -δ (z - v) = δ v
      rw [map_sub, mem_ker.1 z.2, zero_sub, neg_neg]
    · change f (z - v) + ε (-w') = w
      rw [map_neg, show ε w' = f z - (f v + w) from hw', map_sub]
      abel
  have h₁ (v w) : -δ (κ (v, w)).1 + (κ (-δ v, f v + ε w)).1 = v := congrArg Prod.fst (hκ (v, w))
  have h₂ (v w) : f (κ (v, w)).1 + ε (κ (v, w)).2 + (κ (-δ v, f v + ε w)).2 = w :=
    congrArg Prod.snd (hκ (v, w))
  refine ⟨f, .fst R V W ∘ₗ κ ∘ₗ .inr R V W, .fst R V W ∘ₗ κ ∘ₗ .inl R V W,
    .snd R V W ∘ₗ κ ∘ₗ .inr R V W, hf, fun w => ?_, fun v => ?_, fun w => ?_⟩
  · have h := h₁ 0 w
    rw [map_zero, map_zero, neg_zero, zero_add] at h
    exact (neg_add_eq_zero.1 h).symm
  · have h := h₁ v 0
    rw [map_zero, add_zero, show ((-δ v, f v) : V × W) = (0, f v) - (δ v, 0) by simp,
      map_sub] at h
    change (κ (0, f v)).1 = v + δ (κ (v, 0)).1 + (κ (δ v, 0)).1
    change -δ (κ (v, 0)).1 + ((κ (0, f v)).1 - (κ (δ v, 0)).1) = v at h
    nth_rw 2 [← h]
    abel
  · have h := h₂ 0 w
    rw [map_zero, map_zero, neg_zero, zero_add] at h
    change f (κ (0, w)).1 = w - ε (κ (0, w)).2 - (κ (0, ε w)).2
    nth_rw 2 [← h]
    abel

end Domain

variable {R : Type*} [CommRing R]

/-- Chain maps that are inverse up to homotopy give an isomorphism on homology. -/
private theorem nonempty_linearEquiv_of_homotopy {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {δ : V →ₗ[R] V} {ε : W →ₗ[R] W} {f : V →ₗ[R] W} {g : W →ₗ[R] V}
    (hf : ∀ v, f (δ v) = ε (f v)) (hg : ∀ w, g (ε w) = δ (g w))
    (h : ∀ v, δ v = 0 → g (f v) - v ∈ range δ) (h' : ∀ w, ε w = 0 → f (g w) - w ∈ range ε) :
    Nonempty (CyclesModBoundaries δ ≃ₗ[R] CyclesModBoundaries ε) := by
  refine ⟨.ofLinearMap (cyclesMap f hf) (cyclesMap g hg) (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_)⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (Submodule.Quotient.eq _).2 (h' x x.2)
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (Submodule.Quotient.eq _).2 (h x x.2)

/-- Linear maps that agree on the vectors with integral coefficients are equal. -/
private theorem ext_intCast {A M : Type*} [AddCommGroup M] [Module R M] {a b : (A →₀ R) →ₗ[R] M}
    (h : ∀ v : A →₀ ℤ, a (mapRange.addMonoidHom (Int.castAddHom R) v) =
      b (mapRange.addMonoidHom (Int.castAddHom R) v)) : a = b :=
  lhom_ext' fun x => LinearMap.ext_ring (by simpa using h (single x 1))

variable (R) in
/-- A linear map between free groups extends to other coefficients. -/
private theorem exists_intCast {A B : Type*} (f : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) :
    ∃ f' : (A →₀ R) →ₗ[R] (B →₀ R), ∀ v, f' (mapRange.addMonoidHom (Int.castAddHom R) v) =
      mapRange.addMonoidHom (Int.castAddHom R) (f v) := by
  refine ⟨linearCombination R fun x => mapRange.addMonoidHom (Int.castAddHom R) (f (single x 1)),
    fun v => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x a =>
    rw [mapRange.addMonoidHom_apply _ (single x a), mapRange_single, linearCombination_single,
      Int.coe_castAddHom, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, smul_single,
      smul_eq_mul, mul_one]

variable (R) in
/-- **Integral homology determines homology with all coefficients**: free complexes over the
integers with isomorphic homology have isomorphic homology over every commutative ring. -/
theorem nonempty_linearEquiv_of_integral {G G' : Type*} {δ : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)}
    {ε : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)} (hδ : ∀ v, δ (δ v) = 0) (hε : ∀ w, ε (ε w) = 0)
    {δ' : (G →₀ R) →ₗ[R] (G →₀ R)} {ε' : (G' →₀ R) →ₗ[R] (G' →₀ R)}
    (hδ' : ∀ v, mapRange.addMonoidHom (Int.castAddHom R) (δ v) =
      δ' (mapRange.addMonoidHom (Int.castAddHom R) v))
    (hε' : ∀ v, mapRange.addMonoidHom (Int.castAddHom R) (ε v) =
      ε' (mapRange.addMonoidHom (Int.castAddHom R) v))
    (φ : CyclesModBoundaries δ ≃+ CyclesModBoundaries ε) :
    Nonempty (CyclesModBoundaries δ' ≃ₗ[R] CyclesModBoundaries ε') := by
  obtain ⟨f, g, s, t, hf, hg, hs, ht⟩ := exists_homotopyEquiv hδ hε φ.toIntLinearEquiv
  obtain ⟨f', hf'⟩ := exists_intCast R f
  obtain ⟨g', hg'⟩ := exists_intCast R g
  obtain ⟨s', hs'⟩ := exists_intCast R s
  obtain ⟨t', ht'⟩ := exists_intCast R t
  have h₁ : f' ∘ₗ δ' = ε' ∘ₗ f' := ext_intCast fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hδ', hf', hf', ← hε', hf]
  have h₂ : g' ∘ₗ ε' = δ' ∘ₗ g' := ext_intCast fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hε', hg', hg', ← hδ', hg]
  have h₃ : g' ∘ₗ f' = .id + δ' ∘ₗ s' + s' ∘ₗ δ' := ext_intCast fun v => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hf', hg', hs', ← hδ',
      hs, map_add]
  have h₄ : f' ∘ₗ g' = .id - ε' ∘ₗ t' - t' ∘ₗ ε' := ext_intCast fun v => by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hf', hg', ht', ← hε',
      ht, map_sub]
  refine nonempty_linearEquiv_of_homotopy (LinearMap.congr_fun h₁) (LinearMap.congr_fun h₂)
    (fun v hv => ⟨s' v, ?_⟩) fun w hw => ⟨-t' w, ?_⟩
  · have h := LinearMap.congr_fun h₃ v
    rw [LinearMap.add_apply, LinearMap.comp_apply s', hv, map_zero, add_zero] at h
    exact eq_sub_of_add_eq' h.symm
  · have h := LinearMap.congr_fun h₄ w
    rw [LinearMap.sub_apply, LinearMap.comp_apply t', hw, map_zero, sub_zero] at h
    rw [map_neg]
    exact (sub_eq_of_eq_add' (h.trans (sub_eq_add_neg _ _))).symm

end FarFloer
