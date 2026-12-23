/-
Equivariant isometries of universes by back and forth, and the sum of two copies of a universe.
-/
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Mathlib.Order.Ideal

/-!
# The sum of two copies of a universe

Let a group act by isometries on two inner product spaces of countable dimension, each the union of
its finite-dimensional invariant subspaces.  If each of these subspaces has copies in the other
space that are orthogonal to any given finite-dimensional subspace, then the two spaces are
isomorphic: an isomorphism of two finite-dimensional invariant subspaces is extended step by step,
in both directions.  In particular the sum of two copies of a universe is isomorphic to the
universe.

## Main definition

* `ComplementaryLemmas.HasCopies`: the subrepresentations of one space have orthogonal copies in another.

## Main results

* `ComplementaryLemmas.exists_equivariant_linearIsometryEquiv`: back and forth.
* `ComplementaryLemmas.exists_equivariant_sum_equiv`: the sum of two copies of a universe.
-/

open CoordinateFree
open scoped RealInnerProductSpace

noncomputable section

namespace ComplementaryLemmas

variable {G : Type*} [Group G] {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] {ρ : G →* (A ≃ₗᵢ[ℝ] A)} {σ : G →* (B ≃ₗᵢ[ℝ] B)}
  {Γ : Submodule ℝ (A × B)}

/-- The space of `ρ` is the union of its finite-dimensional invariant subspaces, and each of these
has a copy in the space of `σ` that is orthogonal to a given finite-dimensional subspace. -/
structure HasCopies (ρ : G →* (A ≃ₗᵢ[ℝ] A)) (σ : G →* (B ≃ₗᵢ[ℝ] B)) : Prop where
  /-- Every vector lies in a finite-dimensional invariant subspace. -/
  exists_mem : ∀ a : A, ∃ V : Submodule ℝ A, FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, ρ g v ∈ V) ∧
    a ∈ V
  /-- A finite-dimensional invariant subspace `V` has an equivariant copy orthogonal to `W`. -/
  exists_copy : ∀ (V : Submodule ℝ A) (W : Submodule ℝ B), FiniteDimensional ℝ V →
    FiniteDimensional ℝ W → (∀ g, ∀ v ∈ V, ρ g v ∈ V) → ∃ f : V →ₗᵢ[ℝ] B,
      (∀ g (v v' : V), (v' : A) = ρ g v → f v' = σ g (f v)) ∧ ∀ v, f v ∈ Wᗮ

/-- The graph of an equivariant isometry between finite-dimensional invariant subspaces. -/
private structure IsPartialIso (ρ : G →* (A ≃ₗᵢ[ℝ] A)) (σ : G →* (B ≃ₗᵢ[ℝ] B))
    (Γ : Submodule ℝ (A × B)) : Prop where
  finiteDimensional : FiniteDimensional ℝ Γ
  act_mem : ∀ g, ∀ p ∈ Γ, (ρ g p.1, σ g p.2) ∈ Γ
  norm_eq : ∀ p ∈ Γ, ‖p.1‖ = ‖p.2‖

/-- An equivariant isometry between finite-dimensional invariant subspaces extends to any given
vector of the first space. -/
private theorem IsPartialIso.exists_fst (h : IsPartialIso ρ σ Γ) (hc : HasCopies ρ σ) (a : A) :
    ∃ Γ', IsPartialIso ρ σ Γ' ∧ Γ ≤ Γ' ∧ ∃ b, (a, b) ∈ Γ' := by
  obtain ⟨W₀, hW₀, hW₀i, ha⟩ := hc.exists_mem a
  have := h.finiteDimensional
  let V : Submodule ℝ A := Γ.map (LinearMap.fst ℝ A B)
  have hV (g : G) : ∀ v ∈ V, ρ g v ∈ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, h.act_mem g p hp, rfl⟩
  let C : Submodule ℝ A := Vᗮ ⊓ (V ⊔ W₀)
  have hC (g : G) (c : A) (hc : c ∈ C) : ρ g c ∈ C := by
    refine ⟨(Submodule.mem_orthogonal _ _).2 fun v hv => ?_, ?_⟩
    · have h1 : v = ρ g (ρ g⁻¹ v) := by simp
      rw [h1, LinearIsometryEquiv.inner_map_map]
      exact Submodule.inner_right_of_mem_orthogonal (hV g⁻¹ v hv) hc.1
    · obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.1 hc.2
      rw [← e, map_add]
      exact Submodule.add_mem_sup (hV g v hv) (hW₀i g w hw)
  have hCf : FiniteDimensional ℝ C := Submodule.finiteDimensional_inf_right _ _
  obtain ⟨φ, hφ, hφD⟩ := hc.exists_copy C (Γ.map (LinearMap.snd ℝ A B)) hCf inferInstance hC
  refine ⟨Γ ⊔ LinearMap.range (C.subtype.prod φ.toLinearMap), ⟨inferInstance, ?_, ?_⟩,
    le_sup_left, ?_⟩
  · intro g p hp
    obtain ⟨q, hq, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hp
    have h1 := hφ g c ⟨ρ g c, hC g c c.2⟩ rfl
    have h2 : (ρ g c, σ g (φ c)) ∈ LinearMap.range (C.subtype.prod φ.toLinearMap) :=
      ⟨⟨ρ g c, hC g c c.2⟩, Prod.ext rfl h1⟩
    simpa using Submodule.add_mem_sup (h.act_mem g q hq) h2
  · intro p hp
    obtain ⟨q, hq, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hp
    have h1 : ⟪q.1, (c : A)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_map_of_mem (f := LinearMap.fst ℝ A B) hq) c.2.1
    have h2 : ⟪q.2, φ c⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_map_of_mem (f := LinearMap.snd ℝ A B) hq) (hφD c)
    have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_real h1
    have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_real h2
    rw [φ.norm_map, ← h.norm_eq q hq] at h4
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (h3.trans h4.symm)
  · have h1 : a ∈ V ⊔ C := by
      rw [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection le_sup_left]
      exact Submodule.mem_sup_right ha
    obtain ⟨_, ⟨q, hq, rfl⟩, c, hc, e⟩ := Submodule.mem_sup.1 h1
    have h2 : (c, φ ⟨c, hc⟩) ∈ LinearMap.range (C.subtype.prod φ.toLinearMap) := ⟨⟨c, hc⟩, rfl⟩
    exact ⟨q.2 + φ ⟨c, hc⟩, e ▸ Submodule.add_mem_sup hq h2⟩

/-- The inverse of an equivariant isometry between finite-dimensional invariant subspaces. -/
private theorem IsPartialIso.symm (h : IsPartialIso ρ σ Γ) :
    IsPartialIso σ ρ (Γ.map (LinearEquiv.prodComm ℝ A B).toLinearMap) := by
  have := h.finiteDimensional
  refine ⟨inferInstance, ?_, ?_⟩
  · rintro g _ ⟨p, hp, rfl⟩
    exact ⟨_, h.act_mem g p hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (h.norm_eq p hp).symm

/-- An equivariant isometry between finite-dimensional invariant subspaces extends to one with any
given vector of the second space in its image. -/
private theorem IsPartialIso.exists_snd (h : IsPartialIso ρ σ Γ) (hc : HasCopies σ ρ) (b : B) :
    ∃ Γ', IsPartialIso ρ σ Γ' ∧ Γ ≤ Γ' ∧ ∃ a, (a, b) ∈ Γ' := by
  obtain ⟨Γ', h', hΓ, a, ha⟩ := h.symm.exists_fst hc b
  exact ⟨_, h'.symm, fun p hp => ⟨_, hΓ ⟨p, hp, rfl⟩, rfl⟩, a, _, ha, rfl⟩

/-- **Back and forth.**  Two spaces of countable dimension with isometric actions of a group, each
the union of finite-dimensional invariant subspaces with copies in the other one, are isomorphic. -/
theorem exists_equivariant_linearIsometryEquiv (hAB : HasCopies ρ σ) (hBA : HasCopies σ ρ)
    {s : Set A} (hs : s.Countable) (hs' : Submodule.span ℝ s = ⊤) {t : Set B} (ht : t.Countable)
    (ht' : Submodule.span ℝ t = ⊤) : ∃ e : A ≃ₗᵢ[ℝ] B, ∀ g a, e (ρ g a) = σ g (e a) := by
  let _ := hs.toEncodable
  let _ := ht.toEncodable
  let P := {Γ : Submodule ℝ (A × B) // IsPartialIso ρ σ Γ}
  let p : P := ⟨⊥, inferInstance, fun g p hp => by simp [(Submodule.mem_bot ℝ).1 hp],
    fun p hp => by simp [(Submodule.mem_bot ℝ).1 hp]⟩
  let D : s ⊕ t → Order.Cofinal P := Sum.elim
    (fun a => ⟨{Γ | ∃ b, ((a : A), b) ∈ Γ.1}, fun Γ =>
      let ⟨Γ', h, hle, hb⟩ := Γ.2.exists_fst hAB a
      ⟨⟨Γ', h⟩, hb, hle⟩⟩)
    fun b => ⟨{Γ | ∃ a, (a, (b : B)) ∈ Γ.1}, fun Γ =>
      let ⟨Γ', h, hle, ha⟩ := Γ.2.exists_snd hBA b
      ⟨⟨Γ', h⟩, ha, hle⟩⟩
  let S : ℕ → P := Order.sequenceOfCofinals p D
  have hS : Monotone fun n => (S n).1 := Order.sequenceOfCofinals.monotone p D
  have hmem {q : A × B} : q ∈ ⨆ n, (S n).1 ↔ ∃ n, q ∈ (S n).1 :=
    Submodule.mem_iSup_of_directed _ hS.directed_le
  set Γ : Submodule ℝ (A × B) := ⨆ n, (S n).1
  have hact (g : G) (q) (hq : q ∈ Γ) : (ρ g q.1, σ g q.2) ∈ Γ := by
    obtain ⟨n, hn⟩ := hmem.1 hq
    exact hmem.2 ⟨n, (S n).2.act_mem g q hn⟩
  have hnorm (q) (hq : q ∈ Γ) : ‖q.1‖ = ‖q.2‖ := by
    obtain ⟨n, hn⟩ := hmem.1 hq
    exact (S n).2.norm_eq q hn
  have h1 : Function.Bijective ((LinearMap.fst ℝ A B).domRestrict Γ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => Subtype.ext (Prod.ext hq ?_), ?_⟩
    · exact norm_eq_zero.1 ((hnorm q q.2).symm.trans (norm_eq_zero.2 hq))
    · rw [← LinearMap.range_eq_top, ← top_le_iff, ← hs', Submodule.span_le]
      intro a ha
      obtain ⟨b, hb⟩ := Order.sequenceOfCofinals.encode_mem p D (.inl ⟨a, ha⟩)
      exact ⟨⟨_, hmem.2 ⟨_, hb⟩⟩, rfl⟩
  have h2 : Function.Bijective ((LinearMap.snd ℝ A B).domRestrict Γ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => Subtype.ext (Prod.ext ?_ hq), ?_⟩
    · exact norm_eq_zero.1 ((hnorm q q.2).trans (norm_eq_zero.2 hq))
    · rw [← LinearMap.range_eq_top, ← top_le_iff, ← ht', Submodule.span_le]
      intro b hb
      obtain ⟨a, ha⟩ := Order.sequenceOfCofinals.encode_mem p D (.inr ⟨b, hb⟩)
      exact ⟨⟨_, hmem.2 ⟨_, ha⟩⟩, rfl⟩
  let e₁ : Γ ≃ₗ[ℝ] A := LinearEquiv.ofBijective _ h1
  let e₂ : Γ ≃ₗ[ℝ] B := LinearEquiv.ofBijective _ h2
  have he (a : A) : (e₁.symm a).1.1 = a := e₁.apply_symm_apply a
  refine ⟨⟨e₁.symm.trans e₂, fun a => ?_⟩, fun g a => ?_⟩
  · exact (hnorm _ (e₁.symm a).2).symm.trans (congrArg norm (he a))
  · have h3 : e₁.symm (ρ g a) = ⟨_, hact g _ (e₁.symm a).2⟩ :=
      e₁.symm_apply_eq.2 (congrArg (ρ g) (he a)).symm
    exact congrArg e₂ h3

/-- **The sum of two copies of a universe** is isomorphic to the universe. -/
theorem exists_equivariant_sum_equiv [TopologicalSpace G] {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (𝒰 : GUniverse G U) :
    ∃ e : PiLp 2 (fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U, ∀ (g : G) (x : PiLp 2 fun _ : Fin 2 => U),
      e (WithLp.toLp 2 fun i => 𝒰.act g (x i)) = 𝒰.act g (e x) := by
  let ρ : G →* (PiLp 2 (fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U) :=
    { toFun := fun g => LinearIsometryEquiv.piLpCongrRight 2 fun _ => 𝒰.act g
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp }
  let ι (i : Fin 2) : U →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U :=
    ⟨(WithLp.linearEquiv 2 ℝ (Fin 2 → U)).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => U) i,
      fun u => by simp⟩
  have hρ (g : G) (i : Fin 2) (u : U) : ρ g (ι i u) = ι i (𝒰.act g u) :=
    PiLp.ext fun j => by by_cases h : j = i <;> simp [ρ, ι, h]
  have hι (x : PiLp 2 fun _ : Fin 2 => U) : x = ι 0 (x 0) + ι 1 (x 1) :=
    PiLp.ext fun j => by fin_cases j <;> simp [ι]
  have h1 : HasCopies ρ 𝒰.act := by
    constructor
    · intro x
      obtain ⟨V, hV, hVi, hle⟩ := 𝒰.exists_invariant_le (Submodule.span ℝ {x 0, x 1})
        (.span_of_finite ℝ (Set.toFinite _))
      refine ⟨V.map (ι 0).toLinearMap ⊔ V.map (ι 1).toLinearMap, inferInstance, ?_, ?_⟩
      · intro g v hv
        obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
        rw [map_add]
        exact Submodule.add_mem_sup ⟨_, hVi g a ha, (hρ g 0 a).symm⟩
          ⟨_, hVi g b hb, (hρ g 1 b).symm⟩
      · rw [hι x]
        exact Submodule.add_mem_sup ⟨_, hle (Submodule.subset_span (by simp)), rfl⟩
          ⟨_, hle (Submodule.subset_span (by simp)), rfl⟩
    · intro V W hV hW hVi
      let V' (i : Fin 2) : Submodule ℝ U := V.map (PiLp.projₗ 2 (fun _ : Fin 2 => U) i)
      have hV' (i : Fin 2) (g : G) : ∀ v ∈ V' i, 𝒰.act g v ∈ V' i := by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨_, hVi g v hv, rfl⟩
      obtain ⟨f₀, h₀, hf₀⟩ := 𝒰.exists_copy (V' 0) W inferInstance hW (hV' 0)
      obtain ⟨f₁, h₁, hf₁⟩ := 𝒰.exists_copy (V' 1) (W ⊔ LinearMap.range f₀.toLinearMap)
        inferInstance inferInstance (hV' 1)
      let q (i : Fin 2) : V →ₗ[ℝ] V' i := ((PiLp.projₗ 2 (fun _ : Fin 2 => U) i).domRestrict
        V).codRestrict (V' i) fun v => ⟨v, v.2, rfl⟩
      refine ⟨⟨f₀.toLinearMap ∘ₗ q 0 + f₁.toLinearMap ∘ₗ q 1, fun v => ?_⟩, fun g v v' hv => ?_,
        fun v => ?_⟩
      · have h3 : ⟪f₀ (q 0 v), f₁ (q 1 v)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_sup_right (LinearMap.mem_range_self f₀.toLinearMap (q 0 v))) (hf₁ (q 1 v))
        have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_real h3
        rw [f₀.norm_map, f₁.norm_map] at h4
        refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (h4.trans ?_)
        rw [← sq, ← sq, ← sq]
        exact ((PiLp.norm_sq_eq_of_L2 _ v.1).trans (Fin.sum_univ_two _)).symm
      · have h3 (i : Fin 2) : (q i v' : U) = 𝒰.act g (q i v) := congrArg (fun x => x i) hv
        exact (congrArg₂ (· + ·) (h₀ g _ _ (h3 0)) (h₁ g _ _ (h3 1))).trans (map_add _ _ _).symm
      · exact add_mem (hf₀ _) (Submodule.orthogonal_le le_sup_left (hf₁ _))
  have h2 : HasCopies 𝒰.act ρ := by
    constructor
    · intro u
      obtain ⟨V, hV, hVi, hle⟩ := 𝒰.exists_invariant_le (ℝ ∙ u) inferInstance
      exact ⟨V, hV, hVi, hle (Submodule.mem_span_singleton_self u)⟩
    · intro V W hV hW hVi
      obtain ⟨f, hf, hfW⟩ := 𝒰.exists_copy V (W.map (PiLp.projₗ 2 (fun _ : Fin 2 => U) 0)) hV
        inferInstance hVi
      refine ⟨(ι 0).comp f, fun g v v' hv => ?_, fun v => ?_⟩
      · exact (congrArg (ι 0) (hf g v v' hv)).trans (hρ g 0 (f v)).symm
      · refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
        have h3 := Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem
          (f := PiLp.projₗ 2 (fun _ : Fin 2 => U) 0) hw) (hfW v)
        simpa [PiLp.inner_apply, ι] using h3
  obtain ⟨s, hs, hs'⟩ : ∃ s : Set U, s.Countable ∧ Submodule.span ℝ s = ⊤ := by
    let b := Module.Basis.ofVectorSpace ℝ U
    have h3 : Countable (Module.Basis.ofVectorSpaceIndex ℝ U) :=
      Cardinal.mk_le_aleph0_iff.1 (b.mk_eq_rank''.trans 𝒰.isUniverse.rank_eq_aleph0).le
    exact ⟨Set.range b, Set.countable_range b, b.span_eq⟩
  obtain ⟨e, he⟩ := exists_equivariant_linearIsometryEquiv h1 h2
    ((hs.image (ι 0)).union (hs.image (ι 1))) (by
      refine eq_top_iff.2 fun x _ => ?_
      rw [hι x, Submodule.span_union]
      have h3 (i : Fin 2) : ι i (x i) ∈ Submodule.span ℝ (ι i '' s) := by
        rw [← LinearIsometry.coe_toLinearMap, Submodule.span_image, hs']
        exact ⟨x i, trivial, rfl⟩
      exact Submodule.add_mem_sup (h3 0) (h3 1)) hs hs'
  exact ⟨e, fun g x => he g x⟩

end ComplementaryLemmas
