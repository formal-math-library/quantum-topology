import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.Span

/-!
# The linear extension of an isometry between character groups

* `ComplementaryLemmas.existsUnique_linearMap_extends`: over a splitting field of `H`, an additive map
  from the characters of a block of `H` to those of a block of `G` that comes from a bimodule has
  exactly one linear extension to class functions.
* `ComplementaryLemmas.eq_of_bimoduleInduction_eq`: over such a field the bimodule character that induces
  it is unique.
-/

namespace ComplementaryLemmas

open MonoidAlgebra

universe u v w

variable {K : Type u} [Field K] {G : Type v} {H : Type w} [Group G] [Group H]

/-- The coefficients of a central element are a class function. -/
theorem coeff_conj_of_isMulCentral {f : K[H]} (hc : IsMulCentral f) (k x : H) :
    f.coeff (k * x * k⁻¹) = f.coeff x := by
  have h := congrArg (fun a => a.coeff (k * x)) (hc.comm (single k 1)).eq
  simpa using h

/-- The form `(α, β) ↦ Σ_h α(h⁻¹) β(h)` on the class functions of a central idempotent is
non-degenerate if the order of the group is invertible. -/
theorem eq_zero_of_forall_sum_eq_zero [Fintype H] (hH : (Nat.card H : K) ≠ 0) {f : K[H]}
    (hf : IsIdempotentElem f) (hc : IsMulCentral f) {α : H → K} (hα : α ∈ blockClassFunctions f)
    (h : ∀ β ∈ blockClassFunctions f, ∑ h, α h⁻¹ * β h = 0) : α = 0 := by
  obtain ⟨hα₁, hα₂⟩ := mem_blockClassFunctions_iff.1 hα
  have hfc := coeff_conj_of_isMulCentral hc
  have hff : ∀ g, ∑ x, f.coeff x * f.coeff (g * x⁻¹) = f.coeff g := fun g => by
    conv_rhs => rw [← hf.eq, coeff_mul_apply_right, Finsupp.sum_fintype _ _ fun _ => mul_zero _]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  funext c
  have hβ : (fun h => ∑ k, f.coeff (c⁻¹ * (k * h⁻¹ * k⁻¹))) ∈ blockClassFunctions f := by
    refine mem_blockClassFunctions_iff.2 ⟨fun g u => ?_, fun g => ?_⟩
    · exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun k => by simp [mul_assoc]
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hfc k⁻¹ (c⁻¹ * (k * g⁻¹ * k⁻¹)), ← hff]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hfc k⁻¹ (c⁻¹ * (k * (x * g)⁻¹ * k⁻¹))]
      simp [mul_assoc]
  have h1 := h _ hβ
  simp only [Finset.mul_sum] at h1
  rw [Finset.sum_comm] at h1
  have h2 : ∀ k : H, ∑ h, α h⁻¹ * f.coeff (c⁻¹ * (k * h⁻¹ * k⁻¹)) = α c := fun k => by
    rw [← hα₂ c]
    refine Fintype.sum_equiv ((Equiv.inv H).trans ((MulAut.conj k).toEquiv.trans
      (Equiv.mulLeft c⁻¹))) _ _ fun h => ?_
    have h3 : α (c⁻¹ * (k * h⁻¹ * k⁻¹) * c) = α h⁻¹ := by
      have := hα₁ (k * h⁻¹ * k⁻¹) c⁻¹
      rwa [inv_inv, hα₁] at this
    simp [mul_comm, ← h3]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h1
  exact (mul_eq_zero.1 h1).resolve_left hH

/-- For a representation of `G × Hᵐᵒᵖ`, the trace of `m ↦ g·m·(a h)` for `a` in the group algebra of
`H`. -/
theorem trace_mul_asAlgebraHom_op [Fintype H] (V : FDRep K (G × Hᵐᵒᵖ)) (g : G) (h : H) (a : K[H]) :
    LinearMap.trace K V (V.ρ (g, .op h) * Representation.asAlgebraHom
      (V.ρ.comp (MonoidHom.inr G Hᵐᵒᵖ)) (mapDomain MulOpposite.op a)) =
      ∑ x, a.coeff x * V.character (g, .op (x * h)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mapDomain_add, map_add, mul_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [coeff_add, Finsupp.add_apply, add_mul]
  | single x c =>
    classical
    rw [mapDomain_single, Representation.asAlgebraHom_single, mul_smul_comm, map_smul,
      MonoidHom.comp_apply, ← map_mul]
    simp [coeff_single, Finsupp.single_apply, FDRep.character]

/-- The character of a bimodule on which `f` acts on the right as the identity is, in its second
variable, a class function of `f`. -/
theorem bimoduleCharacters_right [Fintype H] {e : K[G]} {f : K[H]} {μ : G × H → K}
    (hμ : μ ∈ bimoduleCharacters e f) (g : G) : (fun h => μ (g, h)) ∈ blockClassFunctions f := by
  have h : bimoduleCharacters e f ≤ ((blockClassFunctions f).comap
      (LinearMap.funLeft K K fun h : H => (g, h))).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨V, -, hV, rfl⟩
    refine mem_blockClassFunctions_iff.2 ⟨fun h u => ?_, fun h => ?_⟩
    · have h1 := V.char_conj (g, .op h) (1, .op u⁻¹)
      simpa [LinearMap.funLeft_apply, mul_assoc] using h1
    · have h1 := trace_mul_asAlgebraHom_op V g h f
      rw [hV, mul_one] at h1
      exact h1.symm
  exact h hμ

/-- **The linear extension of an isometry is unique**: if the order of `H` is invertible in `K` and
every simple `KH`-module has only scalar endomorphisms, then a map from the characters of a block of
`H` comes from at most one bimodule character. -/
theorem eq_of_bimoduleInduction_eq [Fintype H] (hH : (Nat.card H : K) ≠ 0)
    (hK : ∀ S : Ideal K[H], IsSimpleModule K[H] S →
      Function.Surjective (algebraMap K (Module.End K[H] S)))
    {e : K[G]} {f : K[H]} (hf : IsIdempotentElem f) (hc : IsMulCentral f) {μ μ' : G × H → K}
    (hμ : μ ∈ bimoduleCharacters e f) (hμ' : μ' ∈ bimoduleCharacters e f)
    (h : ∀ β ∈ blockCharacters f, bimoduleInduction μ β = bimoduleInduction μ' β) : μ = μ' := by
  funext ⟨g, y⟩
  have h1 : (fun h => μ (g, h)) - (fun h => μ' (g, h)) = 0 := by
    refine eq_zero_of_forall_sum_eq_zero hH hf hc (Submodule.sub_mem _
      (bimoduleCharacters_right hμ g) (bimoduleCharacters_right hμ' g)) fun β hβ => ?_
    rw [← span_blockCharacters hH hK hf hc] at hβ
    have h2 := congrFun (LinearMap.eqOn_span (f := bimoduleInduction μ) (g := bimoduleInduction μ')
      h hβ) g
    simp only [bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk] at h2
    rw [← Nat.card_eq_fintype_card] at h2
    have h3 := mul_left_cancel₀ (inv_ne_zero hH) h2
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h3, sub_self]
  exact sub_eq_zero.1 (congrFun h1 y)

/-- If the order of `H` is invertible in `K` and every simple `KH`-module has only scalar
endomorphisms, then a perfect isometry has exactly one linear extension to the class functions of
the two blocks. -/
theorem existsUnique_linearMap_extends [Fintype G] [Fintype H] (hH : (Nat.card H : K) ≠ 0)
    (hK : ∀ S : Ideal K[H], IsSimpleModule K[H] S →
      Function.Surjective (algebraMap K (Module.End K[H] S)))
    {O : Subring K} {ℓ : ℕ} {e : K[G]} {f : K[H]} (hf : IsIdempotentElem f) (hc : IsMulCentral f)
    (I : PerfectIsometry O ℓ e f) :
    ∃! L : blockClassFunctions f →ₗ[K] blockClassFunctions e, ∀ β : blockCharacters f,
      (L ⟨β, blockCharacters_subset f β.2⟩ : G → K) = I.toAddEquiv β := by
  obtain ⟨μ, -, -, hμ⟩ := I.exists_perfect_character
  have hspan := span_blockCharacters hH hK hf hc
  have hmap : ∀ β ∈ blockClassFunctions f, bimoduleInduction μ β ∈ blockClassFunctions e :=
    fun β hβ => by
      rw [← hspan] at hβ
      refine Submodule.span_induction (p := fun β _ =>
        bimoduleInduction μ β ∈ blockClassFunctions e) (fun β hβ => ?_) ?_ (fun x y _ _ hx hy => ?_)
        (fun c x _ hx => ?_) hβ
      · rw [← hμ ⟨β, hβ⟩]
        exact blockCharacters_subset e (I.toAddEquiv ⟨β, hβ⟩).2
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_add]
        exact Submodule.add_mem _ hx hy
      · rw [map_smul]
        exact Submodule.smul_mem _ _ hx
  refine ⟨(bimoduleInduction μ).restrict hmap, fun β => (hμ β).symm, fun L hL => ?_⟩
  refine LinearMap.ext fun ⟨β, hβ⟩ => ?_
  refine Submodule.span_induction (p := fun β hβ => L ⟨β, hspan.le hβ⟩ =
    (bimoduleInduction μ).restrict hmap ⟨β, hspan.le hβ⟩) (fun β hβ => ?_) ?_
    (fun x y hx hy hx' hy' => ?_) (fun c x hx hx' => ?_) (hspan.ge hβ)
  · exact Subtype.ext ((hL ⟨β, hβ⟩).trans (hμ ⟨β, hβ⟩))
  · exact (map_zero L).trans (map_zero _).symm
  · exact (map_add L ⟨x, hspan.le hx⟩ ⟨y, hspan.le hy⟩).trans
      ((congrArg₂ (· + ·) hx' hy').trans (map_add _ _ _).symm)
  · exact (map_smul L c ⟨x, hspan.le hx⟩).trans
      ((congrArg (c • ·) hx').trans (map_smul _ _ _).symm)

end ComplementaryLemmas
