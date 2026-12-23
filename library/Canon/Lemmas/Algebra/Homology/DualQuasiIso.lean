/-
Cochains of projective chain complexes with the same homology.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Prod

/-!
# Cochains of a quasi-isomorphism of projective complexes

Let `f : P → Q` be a map of chain complexes of projective modules, in degrees `0, 1, …`, which
induces an isomorphism of the homology, stated on elements (`LinearMap.IsHomologyIso`).  Its
mapping cone is exact, so it is contractible (`LinearMap.IsHomologyIso.exists_cone_contraction`),
and composition with `f` induces an isomorphism of the cohomology with coefficients in every
module (`LinearMap.IsHomologyIso.exists_cocycle`, `LinearMap.IsHomologyIso.exists_coboundary`, with
`_zero` variants in degree zero).
This is the part of the universal coefficient theorem which compares two complexes.  A map
of pairs of complexes which induces isomorphisms of the homology of both terms induces one of the
homology of the quotients (`LinearMap.IsHomologyIso.quotient`).
-/

namespace LinearMap

variable {R : Type*} [CommRing R] {P Q : ℕ → Type*} [∀ q, AddCommGroup (P q)]
  [∀ q, Module R (P q)] [∀ q, AddCommGroup (Q q)] [∀ q, Module R (Q q)]
  (dP : ∀ q, P (q + 1) →ₗ[R] P q) (dQ : ∀ q, Q (q + 1) →ₗ[R] Q q) (f : ∀ q, P q →ₗ[R] Q q)

/-- A chain map which induces a bijection of the homology in every degree, on elements. -/
structure IsHomologyIso : Prop where
  /-- The source is a complex. -/
  dP_dP : ∀ q x, dP q (dP (q + 1) x) = 0
  /-- The target is a complex. -/
  dQ_dQ : ∀ q x, dQ q (dQ (q + 1) x) = 0
  /-- It is a chain map. -/
  comm : ∀ q x, f q (dP q x) = dQ q (f (q + 1) x)
  /-- Every class of degree zero of the target comes from the source. -/
  surj_zero : ∀ y, ∃ x c, y = f 0 x + dQ 0 c
  /-- Every class of positive degree of the target comes from the source. -/
  surj : ∀ q y, dQ q y = 0 → ∃ x c, dP q x = 0 ∧ y = f (q + 1) x + dQ (q + 1) c
  /-- A class of degree zero which goes to zero is zero. -/
  inj_zero : ∀ x c, f 0 x = dQ 0 c → ∃ a, x = dP 0 a
  /-- A class of positive degree which goes to zero is zero. -/
  inj : ∀ q x c, dP q x = 0 → f (q + 1) x = dQ (q + 1) c → ∃ a, x = dP (q + 1) a

variable {dP dQ f}

/-- The differential of the mapping cone, from the degree `q + 2` to the degree `q + 1`. -/
def mappingConeDiff (dP : ∀ q, P (q + 1) →ₗ[R] P q) (dQ : ∀ q, Q (q + 1) →ₗ[R] Q q)
    (f : ∀ q, P q →ₗ[R] Q q) (q : ℕ) : P (q + 1) × Q (q + 2) →ₗ[R] P q × Q (q + 1) :=
  (-(dP q ∘ₗ fst R _ _)).prod (f (q + 1) ∘ₗ fst R _ _ + dQ (q + 1) ∘ₗ snd R _ _)

/-- The differential of the mapping cone into the degree zero. -/
def mappingConeAugment (dQ : ∀ q, Q (q + 1) →ₗ[R] Q q) (f : ∀ q, P q →ₗ[R] Q q) :
    P 0 × Q 1 →ₗ[R] Q 0 :=
  f 0 ∘ₗ fst R _ _ + dQ 0 ∘ₗ snd R _ _

section Quotient

variable {P' Q' P'' Q'' : ℕ → Type*} [∀ q, AddCommGroup (P' q)] [∀ q, Module R (P' q)]
  [∀ q, AddCommGroup (Q' q)] [∀ q, Module R (Q' q)] [∀ q, AddCommGroup (P'' q)]
  [∀ q, Module R (P'' q)] [∀ q, AddCommGroup (Q'' q)] [∀ q, Module R (Q'' q)]
  {dP' : ∀ q, P' (q + 1) →ₗ[R] P' q} {dQ' : ∀ q, Q' (q + 1) →ₗ[R] Q' q}
  {f' : ∀ q, P' q →ₗ[R] Q' q}
  {dP'' : ∀ q, P'' (q + 1) →ₗ[R] P'' q} {dQ'' : ∀ q, Q'' (q + 1) →ₗ[R] Q'' q}
  {f'' : ∀ q, P'' q →ₗ[R] Q'' q}

/-- **Quotients of a map of pairs of complexes.**  If `f` and its restriction `f'` to the
subcomplexes `i P'`, `j Q'` induce isomorphisms of the homology, so does the induced map `f''`
of the quotients. -/
theorem IsHomologyIso.quotient (h : IsHomologyIso dP dQ f) (h' : IsHomologyIso dP' dQ' f')
    {i : ∀ q, P' q →ₗ[R] P q} {j : ∀ q, Q' q →ₗ[R] Q q} {p : ∀ q, P q →ₗ[R] P'' q}
    {r : ∀ q, Q q →ₗ[R] Q'' q} (hi : ∀ q, Function.Injective (i q))
    (hj : ∀ q, Function.Injective (j q)) (hp : ∀ q, Function.Surjective (p q))
    (hr : ∀ q, Function.Surjective (r q)) (hip : ∀ q, range (i q) = ker (p q))
    (hjr : ∀ q, range (j q) = ker (r q)) (hdi : ∀ q x, i q (dP' q x) = dP q (i (q + 1) x))
    (hdj : ∀ q x, j q (dQ' q x) = dQ q (j (q + 1) x))
    (hdp : ∀ q x, p q (dP q x) = dP'' q (p (q + 1) x))
    (hdr : ∀ q x, r q (dQ q x) = dQ'' q (r (q + 1) x))
    (hfi : ∀ q x, j q (f' q x) = f q (i q x)) (hfp : ∀ q x, r q (f q x) = f'' q (p q x)) :
    IsHomologyIso dP'' dQ'' f'' := by
  have hpi : ∀ q x, p q (i q x) = 0 := fun q x => mem_ker.1 (hip q ▸ mem_range_self (i q) x)
  have hrj : ∀ q x, r q (j q x) = 0 := fun q x => mem_ker.1 (hjr q ▸ mem_range_self (j q) x)
  have hlift : ∀ q x, p q x = 0 → ∃ x', i q x' = x := fun q x hx => by
    rwa [← mem_range, hip, mem_ker]
  have hlift' : ∀ q x, r q x = 0 → ∃ x', j q x' = x := fun q x hx => by
    rwa [← mem_range, hjr, mem_ker]
  refine ⟨fun q x => ?_, fun q x => ?_, fun q x => ?_, fun y => ?_, fun q y hy => ?_,
    fun x c e => ?_, fun q x c hx e => ?_⟩
  · obtain ⟨x, rfl⟩ := hp _ x
    rw [← hdp, ← hdp, h.dP_dP, map_zero]
  · obtain ⟨x, rfl⟩ := hr _ x
    rw [← hdr, ← hdr, h.dQ_dQ, map_zero]
  · obtain ⟨x, rfl⟩ := hp _ x
    rw [← hdp, ← hfp, ← hfp, ← hdr, h.comm]
  · obtain ⟨y, rfl⟩ := hr _ y
    obtain ⟨x, c, rfl⟩ := h.surj_zero y
    exact ⟨p 0 x, r 1 c, by rw [map_add, hfp, hdr]⟩
  · obtain ⟨y, rfl⟩ := hr _ y
    obtain ⟨w, hw⟩ := hlift' _ (dQ q y) (by rw [hdr, hy])
    have key : ∀ x' c', w = f' q x' + dQ' q c' → f q (i q x') = dQ q (y - j (q + 1) c') :=
      fun x' c' hwe => by rw [← hfi, map_sub, ← hdj, ← hw, hwe, map_add, add_sub_cancel_right]
    obtain ⟨x', c', hwe, a, ha⟩ :
        ∃ x' c', w = f' q x' + dQ' q c' ∧ ∃ a, i q x' = dP q a := by
      cases q with
      | zero =>
        obtain ⟨x', c', hwe⟩ := h'.surj_zero w
        exact ⟨x', c', hwe, h.inj_zero _ _ (key x' c' hwe)⟩
      | succ m =>
        obtain ⟨x', c', hx', hwe⟩ :=
          h'.surj m w (hj m (by rw [map_zero, hdj, hw, h.dQ_dQ]))
        exact ⟨x', c', hwe, h.inj m _ _ (by rw [← hdi, hx', map_zero]) (key x' c' hwe)⟩
    have hcyc : dQ q (y - j (q + 1) c' - f (q + 1) a) = 0 := by
      rw [map_sub, ← key x' c' hwe, ← h.comm, ← ha, sub_self]
    obtain ⟨x, c, hx, e⟩ := h.surj q _ hcyc
    refine ⟨p (q + 1) (x + a), r (q + 2) c, ?_, ?_⟩
    · rw [← hdp, map_add, hx, zero_add, ← ha, hpi]
    · rw [← hfp, ← hdr, ← map_add, map_add (f (q + 1)), add_right_comm, ← e, sub_add_cancel,
        map_sub, hrj, sub_zero]
  · obtain ⟨x, rfl⟩ := hp _ x
    obtain ⟨c, rfl⟩ := hr _ c
    obtain ⟨w, hw⟩ := hlift' _ (f 0 x - dQ 0 c) (by rw [map_sub, hfp, hdr, e, sub_self])
    obtain ⟨z, c', hwz⟩ := h'.surj_zero w
    obtain ⟨a, ha⟩ := h.inj_zero (x - i 0 z) (c + j 1 c') (by
      rw [map_sub, map_add, ← hfi, ← hdj, ← sub_eq_iff_eq_add'.2 hwz, map_sub, hw]
      abel)
    exact ⟨p 1 a, by rw [← hdp, ← ha, map_sub, hpi, sub_zero]⟩
  · obtain ⟨x, rfl⟩ := hp _ x
    obtain ⟨c, rfl⟩ := hr _ c
    obtain ⟨w, hw⟩ := hlift' _ (f (q + 1) x - dQ (q + 1) c)
      (by rw [map_sub, hfp, hdr, e, sub_self])
    obtain ⟨x', hx'⟩ := hlift _ (dP q x) (by rw [hdp, hx])
    have hw' : f' q x' = dQ' q w := hj q (by
      rw [hfi, hdj, hx', hw, map_sub, h.dQ_dQ, sub_zero, h.comm])
    obtain ⟨a', rfl⟩ : ∃ a', x' = dP' q a' := by
      cases q with
      | zero => exact h'.inj_zero _ _ hw'
      | succ m => exact h'.inj m _ _ (hi m (by rw [map_zero, hdi, hx', h.dP_dP])) hw'
    obtain ⟨z, c', hz, hwz⟩ := h'.surj q (w - f' (q + 1) a')
      (by rw [map_sub, ← h'.comm, hw', sub_self])
    obtain ⟨a, ha⟩ := h.inj q (x - i (q + 1) a' - i (q + 1) z) (c + j (q + 2) c')
      (by rw [map_sub, map_sub, ← hdi, ← hdi, hz, map_zero, hx', sub_self, sub_zero]) (by
      rw [map_sub, map_sub, map_add, ← hfi, ← hfi, ← hdj, ← sub_eq_iff_eq_add'.2 hwz, map_sub,
        map_sub, hw]
      abel)
    exact ⟨p (q + 2) a, by rw [← hdp, ← ha, map_sub, map_sub, hpi, hpi, sub_zero, sub_zero]⟩

end Quotient

variable [∀ q, Module.Projective R (P q)] [∀ q, Module.Projective R (Q q)]

/-- **The mapping cone is contractible.** -/
theorem IsHomologyIso.exists_cone_contraction (h : IsHomologyIso dP dQ f) :
    ∃ (t : Q 0 →ₗ[R] P 0 × Q 1) (s : ∀ q, P q × Q (q + 1) →ₗ[R] P (q + 1) × Q (q + 2)),
      mappingConeAugment dQ f ∘ₗ t = .id ∧
      mappingConeDiff dP dQ f 0 ∘ₗ s 0 + t ∘ₗ mappingConeAugment dQ f = .id ∧
      ∀ q, mappingConeDiff dP dQ f (q + 1) ∘ₗ s (q + 1) + s q ∘ₗ mappingConeDiff dP dQ f q = .id := by
  classical
  have hsurj : Function.Surjective (mappingConeAugment dQ f) := fun y => by
    obtain ⟨x, c, hy⟩ := h.surj_zero y
    exact ⟨(x, c), by simp [mappingConeAugment, hy]⟩
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (mappingConeAugment dQ f) .id hsurj
  have hex₀ : ∀ v, mappingConeAugment dQ f v = 0 → ∃ w, mappingConeDiff dP dQ f 0 w = v := by
    rintro ⟨x, y⟩ hv
    simp only [mappingConeAugment, add_apply, coe_comp, Function.comp_apply, fst_apply, snd_apply] at hv
    obtain ⟨a, rfl⟩ := h.inj_zero x (-y) (by rw [map_neg, ← eq_neg_iff_add_eq_zero.2 hv])
    rw [h.comm, ← map_add] at hv
    obtain ⟨x', c, hx', e⟩ := h.surj 0 _ hv
    refine ⟨(x' - a, c), Prod.ext ?_ ?_⟩
    · simp [mappingConeDiff, map_sub, hx']
    · simp [mappingConeDiff, map_sub]
      rw [sub_add_eq_add_sub, ← e, add_sub_cancel_left]
  have hex : ∀ q v, mappingConeDiff dP dQ f q v = 0 → ∃ w, mappingConeDiff dP dQ f (q + 1) w = v := by
    rintro q ⟨x, y⟩ hv
    simp [mappingConeDiff, Prod.ext_iff] at hv
    obtain ⟨a, rfl⟩ := h.inj q x (-y) hv.1 (by rw [map_neg, ← eq_neg_iff_add_eq_zero.2 hv.2])
    have hv' := hv.2
    rw [h.comm, ← map_add] at hv'
    obtain ⟨x', c, hx', e⟩ := h.surj (q + 1) _ hv'
    refine ⟨(x' - a, c), Prod.ext ?_ ?_⟩
    · simp [mappingConeDiff, map_sub, hx']
    · simp [mappingConeDiff, map_sub]
      rw [sub_add_eq_add_sub, ← e, add_sub_cancel_left]
  -- a lift of a map into the cycles
  have hlift : ∀ (q : ℕ) (g : P (q + 1) × Q (q + 2) →ₗ[R] P (q + 1) × Q (q + 2)),
      (∀ v, mappingConeDiff dP dQ f q (g v) = 0) →
        ∃ s, mappingConeDiff dP dQ f (q + 1) ∘ₗ s = g := fun q g hg => by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (mappingConeDiff dP dQ f (q + 1)).rangeRestrict
      (g.codRestrict (range (mappingConeDiff dP dQ f (q + 1))) fun v => hex q _ (hg v))
      (surjective_rangeRestrict _)
    exact ⟨s, LinearMap.ext fun v => congrArg Subtype.val (LinearMap.congr_fun hs v)⟩
  have hdd : ∀ q v, mappingConeDiff dP dQ f q (mappingConeDiff dP dQ f (q + 1) v) = 0 := fun q v => by
    simp [mappingConeDiff, h.dP_dP, h.dQ_dQ, h.comm, map_add, map_neg]
  have hdd₀ : ∀ v, mappingConeAugment dQ f (mappingConeDiff dP dQ f 0 v) = 0 := fun v => by
    simp [mappingConeAugment, mappingConeDiff, h.dQ_dQ, h.comm, map_add, map_neg]
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property (mappingConeDiff dP dQ f 0).rangeRestrict
    ((.id - t ∘ₗ mappingConeAugment dQ f).codRestrict (range (mappingConeDiff dP dQ f 0)) fun v => hex₀ _ (by
      rw [sub_apply, map_sub, coe_comp, Function.comp_apply,
        show mappingConeAugment dQ f (t _) = _ from LinearMap.congr_fun ht _]
      exact sub_self _))
    (surjective_rangeRestrict _)
  have hs₀' : mappingConeDiff dP dQ f 0 ∘ₗ s₀ = .id - t ∘ₗ mappingConeAugment dQ f :=
    LinearMap.ext fun v => congrArg Subtype.val (LinearMap.congr_fun hs₀ v)
  -- the operators above `s₀`, by induction on the degree
  have hbase : ∀ v, mappingConeDiff dP dQ f 0 (v - s₀ (mappingConeDiff dP dQ f 0 v)) = 0 := fun v => by
    have h' := LinearMap.congr_fun hs₀' (mappingConeDiff dP dQ f 0 v)
    simp only [sub_apply, id_apply, coe_comp, Function.comp_apply, hdd₀, map_zero, sub_zero] at h'
    rw [map_sub, h', sub_self]
  have hnext : ∀ q (σ : {s : P q × Q (q + 1) →ₗ[R] P (q + 1) × Q (q + 2) //
      ∀ v, mappingConeDiff dP dQ f q (v - s (mappingConeDiff dP dQ f q v)) = 0}),
      ∃ σ' : {s : P (q + 1) × Q (q + 2) →ₗ[R] P (q + 2) × Q (q + 3) //
        ∀ v, mappingConeDiff dP dQ f (q + 1) (v - s (mappingConeDiff dP dQ f (q + 1) v)) = 0},
        mappingConeDiff dP dQ f (q + 1) ∘ₗ σ'.1 = .id - σ.1 ∘ₗ mappingConeDiff dP dQ f q := by
    intro q σ
    obtain ⟨s', hs'⟩ := hlift q (.id - σ.1 ∘ₗ mappingConeDiff dP dQ f q) σ.2
    refine ⟨⟨s', fun v => ?_⟩, hs'⟩
    have h' := LinearMap.congr_fun hs' (mappingConeDiff dP dQ f (q + 1) v)
    simp only [sub_apply, id_apply, coe_comp, Function.comp_apply, hdd, map_zero, sub_zero] at h'
    rw [map_sub, h', sub_self]
  choose next hnext using hnext
  let s : ∀ q, {s : P q × Q (q + 1) →ₗ[R] P (q + 1) × Q (q + 2) //
      ∀ v, mappingConeDiff dP dQ f q (v - s (mappingConeDiff dP dQ f q v)) = 0} :=
    fun q => Nat.rec ⟨s₀, hbase⟩ next q
  refine ⟨t, fun q => (s q).1, ht, ?_, fun q => ?_⟩
  · change _ ∘ₗ s₀ + _ = _
    rw [hs₀', sub_add_cancel]
  · change _ ∘ₗ (next q (s q)).1 + _ = _
    rw [hnext, sub_add_cancel]

variable {A : Type*} [AddCommGroup A] [Module R A]

omit [∀ q, Module.Projective R (P q)] [∀ q, Module.Projective R (Q q)] in
/-- A map out of the cone which kills the boundaries factors through the cone differential. -/
theorem eq_comp_of_comp_mappingConeDiff_eq_zero {q : ℕ} {Φ : P (q + 1) × Q (q + 2) →ₗ[R] A}
    {s : P q × Q (q + 1) →ₗ[R] P (q + 1) × Q (q + 2)}
    {s' : P (q + 1) × Q (q + 2) →ₗ[R] P (q + 2) × Q (q + 3)}
    (hs : mappingConeDiff dP dQ f (q + 1) ∘ₗ s' + s ∘ₗ mappingConeDiff dP dQ f q = .id)
    (hΦ : Φ ∘ₗ mappingConeDiff dP dQ f (q + 1) = 0) : Φ = Φ ∘ₗ s ∘ₗ mappingConeDiff dP dQ f q := by
  conv_lhs => rw [← comp_id Φ, ← hs, comp_add, ← comp_assoc, hΦ, zero_comp, zero_add]

omit [∀ q, Module.Projective R (P q)] [∀ q, Module.Projective R (Q q)] in
/-- A map out of the cone in degree one which kills the boundaries factors through the
augmentation. -/
theorem eq_comp_of_comp_mappingConeDiff_eq_zero₀ {Φ : P 0 × Q 1 →ₗ[R] A} {t : Q 0 →ₗ[R] P 0 × Q 1}
    {s₀ : P 0 × Q 1 →ₗ[R] P 1 × Q 2}
    (hs : mappingConeDiff dP dQ f 0 ∘ₗ s₀ + t ∘ₗ mappingConeAugment dQ f = .id)
    (hΦ : Φ ∘ₗ mappingConeDiff dP dQ f 0 = 0) : Φ = Φ ∘ₗ t ∘ₗ mappingConeAugment dQ f := by
  conv_lhs => rw [← comp_id Φ, ← hs, comp_add, ← comp_assoc, hΦ, zero_comp, zero_add]

omit [∀ q, Module.Projective R (P q)] [∀ q, Module.Projective R (Q q)] in
/-- A cocycle of the source, as a map out of the cone, kills the boundaries. -/
theorem fst_comp_mappingConeDiff_eq_zero {q : ℕ} {φ : P q →ₗ[R] A} (hφ : φ ∘ₗ dP q = 0) :
    (φ ∘ₗ fst R _ (Q (q + 1))) ∘ₗ mappingConeDiff dP dQ f q = 0 :=
  LinearMap.ext fun v => by simpa [mappingConeDiff] using LinearMap.congr_fun hφ v.1

/-- **In degree zero every cocycle of the source comes from the target.** -/
theorem IsHomologyIso.exists_cocycle_zero (h : IsHomologyIso dP dQ f) (φ : P 0 →ₗ[R] A)
    (hφ : φ ∘ₗ dP 0 = 0) : ∃ ψ : Q 0 →ₗ[R] A, ψ ∘ₗ dQ 0 = 0 ∧ φ = ψ ∘ₗ f 0 := by
  obtain ⟨t, s, -, hs₀, -⟩ := h.exists_cone_contraction
  have key := LinearMap.congr_fun
    (eq_comp_of_comp_mappingConeDiff_eq_zero₀ hs₀ (fst_comp_mappingConeDiff_eq_zero (f := f) hφ))
  refine ⟨φ ∘ₗ fst R _ _ ∘ₗ t, LinearMap.ext fun c => ?_, LinearMap.ext fun x => ?_⟩
  · simpa [mappingConeAugment] using (key (0, c)).symm
  · simpa [mappingConeAugment] using key (x, 0)

/-- **Every cocycle of the source differs by a coboundary from one of the target.** -/
theorem IsHomologyIso.exists_cocycle (h : IsHomologyIso dP dQ f) {q : ℕ}
    (φ : P (q + 1) →ₗ[R] A) (hφ : φ ∘ₗ dP (q + 1) = 0) :
    ∃ (ψ : Q (q + 1) →ₗ[R] A) (θ : P q →ₗ[R] A),
      ψ ∘ₗ dQ (q + 1) = 0 ∧ φ = ψ ∘ₗ f (q + 1) + θ ∘ₗ dP q := by
  obtain ⟨t, s, -, -, hs⟩ := h.exists_cone_contraction
  have key := LinearMap.congr_fun
    (eq_comp_of_comp_mappingConeDiff_eq_zero (hs q) (fst_comp_mappingConeDiff_eq_zero (f := f) hφ))
  set Ψ := φ ∘ₗ fst R _ (Q (q + 2)) ∘ₗ s q
  refine ⟨Ψ ∘ₗ inr R _ _, -(Ψ ∘ₗ inl R _ _), LinearMap.ext fun c => ?_,
    LinearMap.ext fun x => ?_⟩
  · simpa [mappingConeDiff, Ψ] using (key (0, c)).symm
  · have h' : φ x = Ψ (mappingConeDiff dP dQ f q (x, 0)) := key (x, 0)
    rw [h', show mappingConeDiff dP dQ f q (x, 0) =
      inr R _ _ (f (q + 1) x) + -inl R (P q) (Q (q + 1)) (dP q x) by simp [mappingConeDiff], map_add,
      map_neg]
    rfl

/-- **A cohomology class of the target which pulls back to zero is zero.** -/
theorem IsHomologyIso.exists_coboundary (h : IsHomologyIso dP dQ f) {q : ℕ}
    {ψ : Q (q + 1) →ₗ[R] A} (hψ : ψ ∘ₗ dQ (q + 1) = 0) {θ : P q →ₗ[R] A}
    (hθ : ψ ∘ₗ f (q + 1) = θ ∘ₗ dP q) : ∃ η : Q q →ₗ[R] A, ψ = η ∘ₗ dQ q := by
  obtain ⟨t, s, -, hs₀, hs⟩ := h.exists_cone_contraction
  set Φ : P q × Q (q + 1) →ₗ[R] A := θ ∘ₗ fst R _ _ + ψ ∘ₗ snd R _ _
  have hzero : Φ ∘ₗ mappingConeDiff dP dQ f q = 0 := by
    refine LinearMap.ext fun v => ?_
    have h₁ := LinearMap.congr_fun hψ v.2
    have h₂ := LinearMap.congr_fun hθ v.1
    simp only [coe_comp, Function.comp_apply, zero_apply] at h₁ h₂
    simp [Φ, mappingConeDiff, h₁, h₂]
  cases q with
  | zero =>
    refine ⟨Φ ∘ₗ t, LinearMap.ext fun c => ?_⟩
    simpa [Φ, mappingConeAugment] using
      LinearMap.congr_fun (eq_comp_of_comp_mappingConeDiff_eq_zero₀ hs₀ hzero) (0, c)
  | succ q =>
    refine ⟨Φ ∘ₗ s q ∘ₗ inr R _ _, LinearMap.ext fun c => ?_⟩
    simpa [Φ, mappingConeDiff] using
      LinearMap.congr_fun (eq_comp_of_comp_mappingConeDiff_eq_zero (hs q) hzero) (0, c)

omit [∀ q, Module.Projective R (P q)] [∀ q, Module.Projective R (Q q)] in
/-- In degree zero a cocycle which pulls back to zero is zero. -/
theorem IsHomologyIso.eq_zero_of_comp_eq_zero (h : IsHomologyIso dP dQ f) {ψ : Q 0 →ₗ[R] A}
    (hψ : ψ ∘ₗ dQ 0 = 0) (hψf : ψ ∘ₗ f 0 = 0) : ψ = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, c, rfl⟩ := h.surj_zero y
  have h₁ := LinearMap.congr_fun hψ c
  have h₂ := LinearMap.congr_fun hψf x
  simp only [coe_comp, Function.comp_apply, zero_apply] at h₁ h₂
  simp [h₁, h₂]

end LinearMap
