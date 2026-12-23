import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Germ

/-!
# Composition of exceptional inverse images

For quasi-finite algebras of finite type `A → B → C` over a Noetherian ring `A`, the germ of
`φ : C → M` is sent to the germ of `c ↦ (b ↦ φ (b c))`. This is an isomorphism from the exceptional
inverse image of `M` in `C` to the iterated one (`compEquiv`).
-/

namespace ComplementaryLemmas.UpperShriek

open Filter

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Algebra A C] [IsScalarTower A B C]
  [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] [Algebra.FiniteType B C]
  [Algebra.QuasiFinite B C] [Algebra.FiniteType A C] [Algebra.QuasiFinite A C]
  {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

omit [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] in
theorem LinearOn.map_zero {J : Submodule A B} {φ : B → M} (h : LinearOn J φ) : φ 0 = 0 := by
  have := h.map_smul 0 0 J.zero_mem
  rwa [zero_smul, zero_smul] at this

omit [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] in
theorem LinearOn.map_sum {J : Submodule A B} {φ : B → M} (h : LinearOn J φ) {ι : Type*}
    (s : Finset ι) (x : ι → B) (hx : ∀ i ∈ s, x i ∈ J) : φ (∑ i ∈ s, x i) = ∑ i ∈ s, φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.map_add _ (hx i (Finset.mem_insert_self i s))
      _ (J.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem comp_mem_nearlyLinear (f : M →ₗ[A] N) {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) :
    (fun x => f (φ x)) ∈ nearlyLinear A B N := by
  obtain ⟨J, hJ, h⟩ := hφ
  exact ⟨J, hJ, fun x hx y hy => by rw [h.map_add x hx y hy, map_add],
    fun a x hx => by rw [h.map_smul a x hx, map_smul]⟩

/-- Functoriality of the exceptional inverse image as an additive map: `φ ↦ f ∘ φ`. -/
noncomputable def shriekMapHom (f : M →ₗ[A] N) : Shriek A B M →+ Shriek A B N :=
  QuotientAddGroup.map _ _
    ({ toFun := fun φ => ⟨fun x => f (φ.1 x), comp_mem_nearlyLinear f φ.2⟩
       map_zero' := Subtype.ext (funext fun _ => map_zero f)
       map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _) } :
      nearlyLinear A B M →+ nearlyLinear A B N)
    fun φ hφ => by
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, mem_nearlyZero]
      filter_upwards [mem_nearlyZero.1 (AddSubgroup.mem_addSubgroupOf.1 hφ)] with x hx
      exact (congrArg f hx).trans (map_zero f)

theorem shriekMapHom_germ (f : M →ₗ[A] N) {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) :
    shriekMapHom f (germ A φ) = germ A fun x => f (φ x) := by
  rw [germ_eq hφ, germ_eq (comp_mem_nearlyLinear f hφ)]
  rfl

/-- Functoriality of the exceptional inverse image: `φ ↦ f ∘ φ`. -/
noncomputable def shriekMap (f : M →ₗ[A] N) : Shriek A B M →ₗ[B] Shriek A B N where
  toFun := shriekMapHom f
  map_add' := map_add _
  map_smul' b γ := by
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    rw [smul_germ b hφ, shriekMapHom_germ f hφ,
      shriekMapHom_germ f (comp_mul_mem_nearlyLinear hφ b), RingHom.id_apply,
      smul_germ b (comp_mem_nearlyLinear f hφ)]

theorem shriekMap_germ (f : M →ₗ[A] N) {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) :
    shriekMap f (germ A φ) = germ A fun x => f (φ x) := shriekMapHom_germ f hφ

/-- What holds near zero in `C` over `A` holds for `b c`, for `c` near zero in `C` over `B` and `b`
near zero in `B` over `A`. -/
theorem eventually_eventually_smul {p : C → Prop} (h : ∀ᶠ c in nhdZero A C, p c) :
    ∀ᶠ c in nhdZero B C, ∀ᶠ b in nhdZero A B, p (b • c) := by
  obtain ⟨K, hK, hp⟩ := h
  obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
  obtain ⟨K', hK', hle, hJK⟩ := hJ.exists_stable hK
  refine ⟨_, hK'.span, fun c hc => ?_⟩
  obtain ⟨n, hn⟩ := hJ.exists_smul_mem hJK hc
  exact ⟨_, hJ.pow n, fun b hb => hp (hle (hn b hb))⟩

theorem eventually_smul_mem_nearlyLinear {φ : C → M} (hφ : φ ∈ nearlyLinear A C M) :
    ∀ᶠ c in nhdZero B C, (fun b : B => φ (b • c)) ∈ nearlyLinear A B M := by
  obtain ⟨K, hK, hφ⟩ := hφ
  filter_upwards [eventually_eventually_smul (B := B) hK.eventually_mem] with c hc
  obtain ⟨J, hJ, h⟩ := hc
  refine ⟨J, hJ, fun x hx y hy => ?_, fun a x hx => ?_⟩
  · rw [add_smul, hφ.map_add _ (h hx) _ (h hy)]
  · rw [smul_assoc, hφ.map_smul a _ (h hx)]

theorem germ_smul_mem_nearlyLinear {φ : C → M} (hφ : φ ∈ nearlyLinear A C M) :
    (fun c => germ A fun b : B => φ (b • c)) ∈ nearlyLinear B C (Shriek A B M) := by
  obtain ⟨L, hL, h⟩ := eventually_smul_mem_nearlyLinear (B := B) hφ
  obtain ⟨K, hK, hφ⟩ := hφ
  obtain ⟨L', hL', h'⟩ := eventually_eventually_smul (B := B) hK.eventually_mem
  obtain ⟨L'', hL'', hle, hle'⟩ := hL.exists_le_inf hL'
  refine ⟨L'', hL'', fun x hx y hy => ?_, fun b x hx => ?_⟩
  · rw [← germ_add (h (hle hx)) (h (hle hy))]
    refine germ_congr ?_
    filter_upwards [h' (hle' hx), h' (hle' hy)] with b hbx hby
    rw [smul_add, hφ.map_add _ hbx _ hby, Pi.add_apply]
  · rw [smul_germ b (h (hle hx))]
    exact congrArg (germ A) (funext fun b' => by rw [mul_smul, smul_comm])

variable (B) in
/-- The composition map on representatives. -/
noncomputable def compHom : nearlyLinear A C M →+ Shriek B C (Shriek A B M) where
  toFun φ := germ B fun c => germ A fun b : B => φ.1 (b • c)
  map_zero' := by
    rw [← germ_zero]
    exact congrArg (germ B) (funext fun c => germ_zero)
  map_add' φ ψ := by
    rw [← germ_add (germ_smul_mem_nearlyLinear φ.2) (germ_smul_mem_nearlyLinear ψ.2)]
    refine germ_congr ?_
    filter_upwards [eventually_smul_mem_nearlyLinear (B := B) φ.2,
      eventually_smul_mem_nearlyLinear (B := B) ψ.2] with c h h'
    exact germ_add h h'

variable (B) in
/-- The composition map: the germ of `φ` goes to the germ of `c ↦ (b ↦ φ (b c))`. -/
noncomputable def compMapHom : Shriek A C M →+ Shriek B C (Shriek A B M) :=
  QuotientAddGroup.lift _ (compHom B) fun φ hφ => by
    have h := mem_nearlyZero.1 (AddSubgroup.mem_addSubgroupOf.1 hφ)
    change (germ B fun c => germ A fun b : B => φ.1 (b • c)) = 0
    rw [← germ_zero]
    refine germ_congr ?_
    filter_upwards [eventually_eventually_smul (B := B) h] with c hc
    exact (germ_congr hc).trans germ_zero

theorem compMapHom_germ {φ : C → M} (hφ : φ ∈ nearlyLinear A C M) :
    compMapHom B (germ A φ) = germ B fun c => germ A fun b : B => φ (b • c) := by
  rw [germ_eq hφ]
  rfl

variable (B) in
/-- The composition map as a `C`-linear map. -/
noncomputable def compMap : Shriek A C M →ₗ[C] Shriek B C (Shriek A B M) where
  toFun := compMapHom B
  map_add' := map_add _
  map_smul' c γ := by
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    rw [smul_germ c hφ, compMapHom_germ hφ, compMapHom_germ (comp_mul_mem_nearlyLinear hφ c),
      RingHom.id_apply, smul_germ c (germ_smul_mem_nearlyLinear hφ)]
    simp only [mul_smul_comm]

theorem compMap_germ {φ : C → M} (hφ : φ ∈ nearlyLinear A C M) :
    compMap B (germ A φ) = germ B fun c => germ A fun b : B => φ (b • c) :=
  compMapHom_germ hφ

theorem compMap_injective : Function.Injective (compMap (A := A) (C := C) (M := M) B) := by
  refine (injective_iff_map_eq_zero _).2 fun γ hγ => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
  rw [compMap_germ hφ, germ_eq_zero_iff (germ_smul_mem_nearlyLinear hφ)] at hγ
  rw [germ_eq_zero_iff hφ]
  have h₁ := eventually_smul_mem_nearlyLinear (B := B) hφ
  obtain ⟨K, hK, hφ⟩ := hφ
  obtain ⟨L, hL, h⟩ := hγ.and (h₁.and (eventually_eventually_smul (B := B) hK.eventually_mem))
  obtain ⟨r, κ, hκ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hL.fg
  have hκL (i : Fin r) : κ i ∈ L := hκ ▸ Submodule.subset_span (Set.mem_range_self i)
  have hb : ∀ᶠ b in nhdZero A B, ∀ i, φ (b • κ i) = 0 ∧ b • κ i ∈ K := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨h₀, h₁, h₂⟩ := h (hκL i)
    exact ((germ_eq_zero_iff h₁).1 h₀).and h₂
  obtain ⟨J, hJ, hb⟩ := hb
  obtain ⟨K', hK', h'⟩ := hJ.exists_forall_exists_sum hK hL hκ.ge
  refine ⟨K', hK', fun c hc => ?_⟩
  obtain ⟨b, hbJ, rfl⟩ := h' c hc
  exact (hφ.map_sum _ _ fun i _ => (hb (hbJ i) i).2).trans
    (Finset.sum_eq_zero fun i _ => (hb (hbJ i) i).1)

theorem sum_mul_mem_nearlyLinear {ι : Type*} (s : Finset ι) (β : ι → B) {θ : ι → B → M}
    (hθ : ∀ i, θ i ∈ nearlyLinear A B M) :
    (fun b => ∑ i ∈ s, θ i (β i * b)) ∈ nearlyLinear A B M := by
  have : (fun b => ∑ i ∈ s, θ i (β i * b)) = ∑ i ∈ s, fun b => θ i (β i * b) := by
    funext b; rw [Finset.sum_apply]
  rw [this]
  exact sum_mem fun i _ => comp_mul_mem_nearlyLinear (hθ i) (β i)

theorem sum_smul_germ {ι : Type*} (s : Finset ι) (β : ι → B) {θ : ι → B → M}
    (hθ : ∀ i, θ i ∈ nearlyLinear A B M) :
    ∑ i ∈ s, β i • germ A (θ i) = germ A fun b => ∑ i ∈ s, θ i (β i * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact germ_zero.symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, smul_germ _ (hθ i),
      ← germ_add (comp_mul_mem_nearlyLinear (hθ i) _) (sum_mul_mem_nearlyLinear s β hθ)]
    exact congrArg (germ A) (funext fun b => by rw [Finset.sum_insert hi]; rfl)

theorem compMap_surjective [IsNoetherianRing A] :
    Function.Surjective (compMap (A := A) (C := C) (M := M) B) := by
  classical
  intro δ
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  obtain ⟨ψ, ⟨L, hL, hψ⟩, rfl⟩ := exists_germ δ
  obtain ⟨r, κ, hκ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hL.fg
  have hκL (i : Fin r) : κ i ∈ L := hκ ▸ Submodule.subset_span (Set.mem_range_self i)
  -- representatives of the values at the generators, linear on one conductor `J`
  choose θ hθ hθψ using fun i => exists_germ (ψ (κ i))
  have hJ : ∃ J, IsConductor A B J ∧ ∀ i, LinearOn J (θ i) := by
    choose J hJ hJθ using hθ
    obtain ⟨J', hJ', h⟩ := eventually_all.2 fun i => (hJ i).eventually_mem
    exact ⟨J', hJ', fun i => (hJθ i).mono fun b hb => h hb i⟩
  obtain ⟨J, hJ, hJθ⟩ := hJ
  -- the relations between the generators
  obtain ⟨s, ρ, hρ⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination B κ)))
  have hρ0 (l : Fin s) : ∑ i, ρ l i • κ i = 0 := by
    have : ρ l ∈ LinearMap.ker (Fintype.linearCombination B κ) :=
      hρ ▸ Submodule.subset_span (Set.mem_range_self l)
    rwa [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
  have hψκ (β : Fin r → B) : ψ (∑ i, β i • κ i) = germ A fun b => ∑ i, θ i (β i * b) := by
    rw [← sum_smul_germ _ _ hθ, hψ.map_sum _ _ fun i _ => L.smul_mem _ (hκL i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hψ.map_smul _ _ (hκL i), hθψ]
  have hrel (l : Fin s) : ∀ᶠ b in nhdZero A B, ∑ i, θ i (ρ l i * b) = 0 := by
    rw [← germ_eq_zero_iff (sum_mul_mem_nearlyLinear _ (ρ l) hθ), ← hψκ, hρ0, hψ.map_zero]
  -- on small coefficients the relations are respected, by the Artin-Rees lemma
  have hsmall : ∀ᶠ b in nhdZero A B, ∀ l, ∑ i, θ i (ρ l i * b) = 0 ∧ ∀ i, ρ l i * b ∈ J :=
    eventually_all.2 fun l => (hrel l).and
      (eventually_all.2 fun i => (tendsto_mul_nhdZero (ρ l i)).eventually hJ.eventually_mem)
  obtain ⟨J₁, hJ₁, hJ₁'⟩ := hsmall
  obtain ⟨n, hn⟩ := hJ₁.exists_pow_le hJ
  obtain ⟨m, hm⟩ := hJ.exists_forall_mem_pow ρ n
  have hJm := hJ.pow m
  have hmJ : J ^ (m + 1) ≤ J := pow_le_self hJ.mul_le m
  have hzero (b : Fin r → B) (hb : ∀ i, b i ∈ J ^ (m + 1)) (h : ∑ i, b i • κ i = 0) :
      ∑ i, θ i (b i) = 0 := by
    have hb' : b ∈ Submodule.span B (Set.range ρ) := by
      rw [hρ, LinearMap.mem_ker, Fintype.linearCombination_apply, h]
    obtain ⟨β, hβ, rfl⟩ := hm b hb' hb
    have : ∀ i, θ i ((∑ l, β l • ρ l) i) = ∑ l, θ i (ρ l i * β l) := fun i => by
      rw [Finset.sum_apply, (hJθ i).map_sum]
      · exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro l _
        rw [Pi.smul_apply, smul_eq_mul, mul_comm]
        exact (hJ₁' (hn (hβ l)) l).2 i
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => (hJ₁' (hn (hβ l)) l).1
  have hwell (b b' : Fin r → B) (hb : ∀ i, b i ∈ J ^ (m + 1)) (hb' : ∀ i, b' i ∈ J ^ (m + 1))
      (h : ∑ i, b i • κ i = ∑ i, b' i • κ i) : ∑ i, θ i (b i) = ∑ i, θ i (b' i) := by
    have h1 := hzero (fun i => b i + (-1 : A) • b' i)
      (fun i => add_mem (hb i) (Submodule.smul_mem _ _ (hb' i))) (by
        simp only [add_smul, Finset.sum_add_distrib, h, neg_smul, one_smul, Finset.sum_neg_distrib]
        exact add_neg_cancel _)
    have h2 (i : Fin r) : θ i (b i + (-1 : A) • b' i) = θ i (b i) - θ i (b' i) := by
      rw [(hJθ i).map_add _ (hmJ (hb i)) _ (J.smul_mem _ (hmJ (hb' i))),
        (hJθ i).map_smul _ _ (hmJ (hb' i)), neg_smul, one_smul, sub_eq_add_neg]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, sub_eq_zero] at h1
    exact h1
  -- the map `∑ bᵢ κᵢ ↦ ∑ θᵢ (bᵢ)`
  let φ : C → M := fun c => if h : ∃ b : Fin r → B, (∀ i, b i ∈ J ^ (m + 1)) ∧ c = ∑ i, b i • κ i
    then ∑ i, θ i (h.choose i) else 0
  have hφ (b : Fin r → B) (hb : ∀ i, b i ∈ J ^ (m + 1)) :
      φ (∑ i, b i • κ i) = ∑ i, θ i (b i) := by
    have h : ∃ b' : Fin r → B, (∀ i, b' i ∈ J ^ (m + 1)) ∧ ∑ i, b i • κ i = ∑ i, b' i • κ i :=
      ⟨b, hb, rfl⟩
    exact (dif_pos h).trans (hwell _ _ h.choose_spec.1 hb h.choose_spec.2.symm)
  obtain ⟨K, hK⟩ := exists_isConductor (A := A) (B := C)
  obtain ⟨K', hK', hK''⟩ := hJm.exists_forall_exists_sum hK hL hκ.ge
  have hφ' : φ ∈ nearlyLinear A C M := by
    refine ⟨K', hK', fun x hx y hy => ?_, fun a x hx => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := hK'' x hx
      obtain ⟨b', hb', rfl⟩ := hK'' y hy
      have : ∑ i, b i • κ i + ∑ i, b' i • κ i = ∑ i, (b i + b' i) • κ i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
      rw [this, hφ _ hb, hφ _ hb', hφ _ fun i => add_mem (hb i) (hb' i), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hJθ i).map_add _ (hmJ (hb i)) _ (hmJ (hb' i))
    · obtain ⟨b, hb, rfl⟩ := hK'' x hx
      have : a • ∑ i, b i • κ i = ∑ i, (a • b i) • κ i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => (smul_assoc _ _ _).symm
      rw [this, hφ _ hb, hφ _ fun i => Submodule.smul_mem _ a (hb i), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (hJθ i).map_smul _ _ (hmJ (hb i))
  refine ⟨germ A φ, ?_⟩
  rw [compMap_germ hφ']
  refine germ_congr (eventually_nhdZero.2 ⟨L, hL, fun c hc => ?_⟩)
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (hκ.ge hc)
  rw [hψκ]
  refine germ_congr ?_
  filter_upwards [eventually_all.2 fun i => (tendsto_mul_nhdZero (β i)).eventually
    hJm.eventually_mem] with b hb
  rw [← hφ _ hb, Finset.smul_sum]
  exact congrArg φ (Finset.sum_congr rfl fun i _ => by rw [← mul_smul, mul_comm])

variable (B) in
/-- The composition isomorphism of exceptional inverse images. -/
noncomputable def compEquiv [IsNoetherianRing A] :
    Shriek A C M ≃ₗ[C] Shriek B C (Shriek A B M) :=
  LinearEquiv.ofBijective (compMap B) ⟨compMap_injective, compMap_surjective⟩

/-- The composition maps are associative. -/
theorem compMap_assoc {D : Type*} [CommRing D] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D] [IsScalarTower B C D] [Algebra.FiniteType A D]
    [Algebra.QuasiFinite A D] [Algebra.FiniteType B D] [Algebra.QuasiFinite B D]
    [Algebra.FiniteType C D] [Algebra.QuasiFinite C D] (γ : Shriek A D M) :
    shriekMap (compMap B) (compMap C γ) = compMap C (compMap B γ) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
  rw [compMap_germ hφ, compMap_germ hφ, shriekMap_germ _ (germ_smul_mem_nearlyLinear hφ),
    compMap_germ (germ_smul_mem_nearlyLinear hφ)]
  refine germ_congr ?_
  filter_upwards [eventually_smul_mem_nearlyLinear (B := C) hφ] with d hd
  rw [compMap_germ hd]
  exact congrArg (germ B) (funext fun c => congrArg (germ A) (funext fun b => by rw [smul_assoc]))

end ComplementaryLemmas.UpperShriek
