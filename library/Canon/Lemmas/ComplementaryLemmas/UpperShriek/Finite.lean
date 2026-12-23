import Canon.Lemmas.ComplementaryLemmas.UpperShriek.BaseChange

/-!
# The exceptional inverse image of a finite algebra

For a finite algebra `B` over `A` the exceptional inverse image of `M` is the module of `A`-linear
maps `B → M` (`bijective_germ_linearMap`), and for an étale base change `S` of `A` the two ways to
pull `M` back to `S ⊗ B` agree (`compMap_left`).
-/

namespace ComplementaryLemmas.UpperShriek

open Filter TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {M : Type*} [AddCommGroup M] [Module A M]

theorem linearMap_mem_nearlyLinear [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]
    (φ : B →ₗ[A] M) : (φ : B → M) ∈ nearlyLinear A B M := by
  obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
  exact ⟨J, hJ, fun x _ y _ => map_add φ x y, fun a x _ => map_smul φ a x⟩

section Finite

variable [Module.Finite A B]

theorem eventually_nhdZero_of_finite {P : B → Prop} : (∀ᶠ b in nhdZero A B, P b) ↔ ∀ b, P b := by
  refine ⟨fun ⟨J, hJ, h⟩ b => h (hJ.eq_top ▸ Submodule.mem_top), fun h => Eventually.of_forall h⟩

theorem mem_nearlyLinear_iff_of_finite {φ : B → M} :
    φ ∈ nearlyLinear A B M ↔ ∃ f : B →ₗ[A] M, f = φ := by
  refine ⟨fun ⟨J, hJ, h⟩ => ?_, fun ⟨f, hf⟩ => hf ▸ linearMap_mem_nearlyLinear f⟩
  obtain rfl := hJ.eq_top
  exact ⟨{ toFun := φ, map_add' := fun x y => h.map_add x trivial y trivial,
           map_smul' := fun a x => h.map_smul a x trivial }, rfl⟩

/-- For a finite algebra every germ is the germ of exactly one linear map. -/
theorem bijective_germ_linearMap :
    Function.Bijective fun φ : B →ₗ[A] M => germ A (φ : B → M) := by
  constructor
  · intro φ ψ h
    exact DFunLike.ext _ _ (eventually_nhdZero_of_finite.1
      ((germ_eq_germ_iff (linearMap_mem_nearlyLinear φ) (linearMap_mem_nearlyLinear ψ)).1 h))
  · intro γ
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    obtain ⟨f, rfl⟩ := mem_nearlyLinear_iff_of_finite.1 hφ
    exact ⟨f, rfl⟩

end Finite

section BaseChange

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra A S] [Algebra A T] [Algebra S T]
  [Algebra B T] [IsScalarTower A S T] [IsScalarTower A B T] [Algebra.IsPushout A S B T]
  [Module.Finite A B] [Module.Finite S T] [Algebra.FiniteType A S] [Algebra.QuasiFinite A S]
  [Algebra.FiniteType B T] [Algebra.QuasiFinite B T] [Algebra.FiniteType A T]
  [Algebra.QuasiFinite A T]

omit [Algebra S T] [IsScalarTower A S T] [Algebra.IsPushout A S B T] [Module.Finite S T]
  [Algebra.FiniteType A S] [Algebra.QuasiFinite A S] [Algebra A S] in
/-- For a finite algebra `B` over `A`, what holds near zero in `T` over `B` holds near zero over
`A`. -/
theorem eventually_nhdZero_of_finite_left {P : T → Prop} (h : ∀ᶠ t in nhdZero B T, P t) :
    ∀ᶠ t in nhdZero A T, P t := by
  obtain ⟨K, hK, hP⟩ := h
  obtain ⟨L, hL⟩ := exists_isConductor (A := A) (B := T)
  obtain ⟨r, κ, hκ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hK.fg
  obtain ⟨K', hK', h'⟩ :=
    (isConductor_top (A := A) (B := B)).exists_forall_exists_sum hL hK hκ.ge
  refine ⟨K', hK', fun t ht => hP ?_⟩
  obtain ⟨b, -, rfl⟩ := h' t ht
  exact K.sum_mem fun i _ => K.smul_mem _ (hκ ▸ Submodule.subset_span (Set.mem_range_self i))

omit [Algebra S T] [IsScalarTower A S T] [Algebra.IsPushout A S B T] [Module.Finite S T]
  [Algebra.FiniteType A S] [Algebra.QuasiFinite A S] [Algebra A S] in
theorem IsTrace.comp_mem_nearlyLinear {K : Submodule B T} {τ : T → B} (h : IsTrace K τ)
    (φ : B →ₗ[A] M) : (fun t => φ (τ t)) ∈ nearlyLinear A T M := by
  obtain ⟨K', hK', hle⟩ :=
    eventually_nhdZero_of_finite_left (A := A) (B := B) h.isConductor.eventually_mem
  refine ⟨K', hK', fun x hx y hy => ?_, fun a x hx => ?_⟩
  · rw [h.linearOn.map_add x (hle hx) y (hle hy), map_add]
  · rw [← algebraMap_smul B a x, h.linearOn.map_smul _ x (hle hx), algebraMap_smul, map_smul]

omit [Algebra S T] [IsScalarTower A S T] [Algebra.IsPushout A S B T] [Module.Finite S T]
  [Algebra.FiniteType A S] [Algebra.QuasiFinite A S] [Algebra A S] in
/-- Base change, first half: over `B` the germ of `φ ∘ τ` is `1 ⊗ φ`. -/
theorem IsTrace.compMap_left {K : Submodule B T} {τ : T → B} (h : IsTrace K τ)
    (φ : B →ₗ[A] M) : compMap B (germ A fun t => φ (τ t)) =
      germ B fun t : T => germ A fun b : B => φ (b * τ t) := by
  rw [compMap_germ (h.comp_mem_nearlyLinear φ)]
  refine germ_congr ?_
  filter_upwards [h.isConductor.eventually_mem] with t ht
  exact congrArg (germ A) (funext fun b => by rw [h.linearOn.map_smul b t ht, smul_eq_mul])

/-- Base change, second half: over `S` the germ of `φ ∘ τ'` is the base change of `φ`. -/
theorem IsTrace.compMap_right [Algebra.FormallyUnramified A S] {J : Submodule A S}
    {K : Submodule B T} {τ : S → A} {τ' : T → B} (h : IsTrace J τ) (h' : IsTrace K τ')
    (φ : B →ₗ[A] M) (ψ : T →ₗ[S] S ⊗[A] M) (hψ : ∀ b, ψ (algebraMap B T b) = 1 ⊗ₜ φ b) :
    compMap S (germ A fun t => φ (τ' t)) = germ S fun t : T => h.tensorMap M (ψ t) := by
  have hmem := h'.comp_mem_nearlyLinear φ
  rw [compMap_germ hmem]
  obtain ⟨f, hf⟩ := mem_nearlyLinear_iff_of_finite.1 (germ_smul_mem_nearlyLinear (B := S) hmem)
  refine congrArg (germ S) (funext fun t => ?_)
  rw [← congrFun hf t]
  suffices h1 : ∀ b : B, f (algebraMap B T b) = h.tensorMap M (ψ (algebraMap B T b)) by
    obtain ⟨n, s, b, rfl⟩ := exists_sum_smul_algebraMap (h := Algebra.IsPushout.symm ‹_›)
      (A := A) (S := B) (B := S) t
    simp only [map_sum, map_smul, h1]
  intro b
  rw [hψ, h.tensorMap_tmul, congrFun hf]
  refine germ_congr ?_
  filter_upwards [h.eventually_baseChange h',
    eventually_algebraMap (A := A) (S := S) h'.isConductor.eventually_mem] with s hs hs'
  rw [Algebra.smul_def, mul_comm, ← Algebra.smul_def, h'.linearOn.map_smul b _ hs', hs, one_mul,
    smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul]

end BaseChange

end ComplementaryLemmas.UpperShriek
