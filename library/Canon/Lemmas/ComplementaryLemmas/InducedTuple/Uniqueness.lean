import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Norm

/-!
# Uniqueness of the norm of a commutative algebra with an action

## Main results

* `ComplementaryLemmas.InducedTuple.exists_homotopy_of_isEquivariantNorm`: two norms of a commutative
  algebra with an action of a group that permutes the places freely and transitively are homotopic.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace ComplementaryLemmas.InducedTuple

open InfinityCat (snoc_castSucc snoc_last)

/-- A triangle in a nerve that begins with a degenerate edge is degenerate. -/
theorem eq_σ_zero {E : Type} [Category.{0} E] {t : (nerve E) _⦋2⦌} {v : (nerve E) _⦋0⦌}
    (h : (nerve E).δ 2 t = (nerve E).σ 0 v) : t = (nerve E).σ 0 ((nerve E).δ 0 t) := by
  have h₁ : (nerve E).δ 1 ((nerve E).δ 0 t) = v := by
    refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans ?_
    exact (congrArg _ h).trans (δ_comp_σ_self_apply 0 v)
  have h₂ : (nerve E).δ 0 ((nerve E).σ 0 ((nerve E).δ 0 t)) = (nerve E).δ 0 t :=
    δ_comp_σ_self_apply 0 _
  refine InfinityCat.nerve_ext_two (h.trans ?_) h₂.symm
  refine Eq.trans ?_ (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).symm
  exact congrArg _ h₁.symm

/-- The degenerate edge at a vertex, with a further vertex. -/
theorem σ_zero_slice {O : SSet.{u}} {z : O _⦋0⦌} (x : (slice z) _⦋0⦌) :
    ((slice z).σ 0 x).1 = O.σ 0 x.1 :=
  congrArg (fun θ : ⦋2⦌ ⟶ ⦋1⦌ => O.map θ.op x.1) (hom_ext_last (X := ⦋1⦌) (fun a => by
    refine (snoc_castSucc _ a).trans ?_
    fin_cases a <;> rfl) (snoc_last _))

theorem yonedaEquiv_const_one {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ X) = X.σ 0 x :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => X.map θ.op x) (Subsingleton.elim _ _)

variable {G : Type u} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {O : SSet.{u}}
  {q : O ⟶ finPointedNerve.{u}} {P : EquivariantTensorProduct q ρ fun _ => 𝟙 (underlyingCategory q)}
  {i : Fin n} {A : nerve (SingleObj G) ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})}

/-- The triangles that end with the multiplication lie over degenerate triangles. -/
theorem comp_eq_σ_zero {σ : nerve (SingleObj G) ⊗ Δ[2] ⟶ O}
    (h₂ : nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ σ ≫ q = fst _ _ ≫ permNerveMap ρ)
    (h₀ : nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ σ = multiplication P A) :
    σ ≫ q = nerve (SingleObj G) ◁ stdSimplex.σ 0 ≫ foldAt P (underlying A) ≫ q := by
  have e₂ : (stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 0 = stdSimplex.σ 0 ≫ stdSimplex.δ 1 :=
    stdSimplex.{u}.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)
  have e₀ : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ :=
    stdSimplex.{u}.δ_comp_σ_self (i := 0)
  refine hom_ext_triangles (h₂.trans ?_) ?_
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₂, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_δ_one_comp, ι₀_foldAt_comp, whiskerLeft_fst_assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₀, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← Category.assoc, h₀, multiplication_comp]

/-- The triangles that begin with the transport to the tensor product and end in the underlying
category lie over degenerate triangles. -/
theorem comp_eq_σ_one {R : (underlyingCategory q) _⦋0⦌} {τ : nerve (SingleObj G) ⊗ Δ[2] ⟶ O}
    {norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory q}
    (h₂ : nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ τ = foldAt P R)
    (h₀ : nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ τ = norm ≫ underlyingι q) :
    τ ≫ q = nerve (SingleObj G) ◁ stdSimplex.σ 1 ≫ foldAt P R ≫ q := by
  have e₂ : (stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ :=
    stdSimplex.{u}.δ_comp_σ_succ (i := 1)
  have e₀ : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ stdSimplex.δ 0 :=
    stdSimplex.{u}.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl
  refine hom_ext_triangles ?_ ?_
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₂, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← Category.assoc, h₂]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₀, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_δ_zero_comp, ι₁_foldAt_comp, whiskerLeft_fst_assoc, ← Category.assoc, h₀,
      Category.assoc, underlyingι_comp, comp_const]

/-- The equivariant map to the tuple of the algebra that is the identity on one component is
induced. -/
theorem isInduced {σ : nerve (SingleObj G) ⊗ Δ[2] ⟶ O} {ω : O _⦋2⦌}
    (h₂ : nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ σ ≫ q = fst _ _ ≫ permNerveMap ρ)
    (h₀ : nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ σ = multiplication P A)
    (hω₂ : O.δ 2 ω = SSet.yonedaEquiv (lift (SSet.const (baseVertex G)) (𝟙 Δ[1]) ≫
      nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ σ))
    (hω₀ : O.δ 0 ω = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm
      (finStarEdge (FinPointed.proj n i))) (SSet.const (baseVertex G)) ≫ commAlgebraFamily A))
    (hω₁ : O.δ 1 ω = componentEdge P (underlying A) i) :
    IsInduced q (algebraTuple ρ (commAlgebraFamily A)) (algebraCone ρ i (commAlgebraFamily A))
      (componentCone P i A) (nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ σ) := by
  have hω₀' : O.δ 0 ω = ((algebraCone ρ i (commAlgebraFamily A)).app _ (one G)).1 :=
    hω₀.trans algebraCone_one.symm
  have hω : O.map (atLast ⦋1⦌).op ω =
      (fromVertices ρ i ≫ commAlgebraFamily A).app _ (finalVertex G) := by
    refine Eq.trans ?_ ((algebraCone ρ i (commAlgebraFamily A)).app _ (one G)).2
    rw [← hω₀', SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋2⦌ => O.map θ.op ω)
      ((atLast_comp_snoc (SimplexCategory.δ 0)).symm.trans (congrArg _ (snoc_δ 0)))
  let W : (slice ((fromVertices ρ i ≫ commAlgebraFamily A).app _ (finalVertex G))) _⦋1⦌ := ⟨ω, hω⟩
  obtain ⟨φ, hφ⟩ := SSet.yonedaEquiv.surjective W
  have hφω : (SSet.yonedaEquiv φ).1 = ω := congrArg Subtype.val hφ
  refine ⟨?_, ?_, φ, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₂, algebraTuple_comp]
  · rw [← ι₀_whiskerLeft_δ_zero, h₀, ι₀_multiplication]
  · refine SSet.yonedaEquiv.injective ?_
    rw [← δ_two_yonedaEquiv, hφω, hω₂, proj_one]
  · refine SSet.yonedaEquiv.injective (Subtype.ext ?_)
    have hq₂ : finPointedNerve.{u}.δ 2 (q.app _ ω) =
        finPointedNerve.σ 0 ((permNerveMap ρ).app _ (baseVertex G)) := by
      rw [← δ_naturality_apply, hω₂, ← yonedaEquiv_comp, Category.assoc, Category.assoc, h₂,
        lift_fst_assoc, const_comp, yonedaEquiv_const_one]
    have hqω : q.app _ ω = finPointedNerve.σ 0 (finPointedNerve.δ 0 (q.app _ ω)) :=
      ULift.ext _ _ (eq_σ_zero (congrArg ULift.down hq₂))
    rw [yonedaEquiv_const_one, σ_zero_slice, yonedaEquiv_comp, hφ]
    refine hqω.trans (congrArg (finPointedNerve.σ 0) ?_)
    exact (δ_naturality_apply q 0 ω).symm.trans (congrArg (q.app _) hω₀')
  · refine Subtype.ext (Eq.trans ?_ hω₁)
    rw [← δ_one_yonedaEquiv, hφω]
  · refine Subtype.ext (Eq.trans ?_ hω₀')
    rw [← δ_zero_yonedaEquiv, hφω]

/-- Two norms of a commutative algebra with an action are homotopic if the group permutes the places
freely and transitively. -/
theorem exists_homotopy_of_isEquivariantNorm (hq : IsInfinityOperad q) {ε : Fin n ≃ G}
    (hε : ∀ j, ρ (ε j) i = j) {norm norm' : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory q}
    (h : IsEquivariantNorm P i A norm) (h' : IsEquivariantNorm P i A norm') :
    ∃ K : nerve (SingleObj G) ⊗ Δ[2] ⟶ underlyingCategory q,
      nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ K = norm ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 1 ≫ K = norm' ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ K = fst _ _ ≫ ι₁ ≫ norm := by
  have : InnerFibration q := ⟨hq.1⟩
  obtain ⟨σ, τ, ω, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  obtain ⟨σ', τ', ω', h₁', h₂', h₃', h₄', h₅', h₆', h₇', h₈'⟩ := h'
  obtain ⟨H, hH, hH₂, hH₀, hH₁⟩ := exists_homotopy (algebraCone_body ρ i (commAlgebraFamily A))
    (isProductOf_algebra hq (commAlgebraFamily_proj A)
      (fun b _ hf => isCocartesianEdge_commAlgebraFamily A b hf) hε)
    (isInduced h₁ h₂ h₆ h₇ h₈) (isInduced h₁' h₂' h₆' h₇' h₈') (by
      rw [← ι₀_whiskerLeft_δ_one, ← ι₀_whiskerLeft_δ_one, h₅, h₅', ι₀_whiskerLeft_δ_one,
        ι₀_whiskerLeft_δ_one, h₃, h₃'])
  obtain ⟨K, k₂, k₁, k₀, hK⟩ := exists_homotopy_of_factorisation (p := (ihom _).map q)
    (m := toSimplex (multiplication P A)) (H := toSimplex H) (σ := toSimplex σ)
    (σ' := toSimplex σ') (τ := toSimplex τ) (τ' := toSimplex τ') (isCoCartesianEdge_foldAt P _ hq.1)
    (by rw [map_toSimplex, map_toSimplex, multiplication_comp])
    (by
      rw [δ_toSimplex, hH₀, δ_one_toSimplex, σ_toSimplex, whiskerLeft_fst_assoc, ι₀_multiplication])
    (by rw [δ_toSimplex, hH₁, δ_toSimplex])
    (by rw [δ_toSimplex, hH₂, δ_toSimplex])
    (by rw [δ_toSimplex]; exact congrArg toSimplex h₂)
    (by rw [δ_toSimplex]; exact congrArg toSimplex h₂')
    (by rw [δ_toSimplex]; exact congrArg toSimplex h₃)
    (by rw [δ_toSimplex]; exact congrArg toSimplex h₃')
    (by rw [δ_toSimplex, δ_toSimplex, h₅])
    (by rw [δ_toSimplex, δ_toSimplex, h₅'])
    (by
      rw [map_toSimplex, map_toSimplex, δ_one_toSimplex, σ_toSimplex, σ_toSimplex,
        whiskerLeft_fst_assoc, whiskerLeft_fst_assoc, hH, algebraTuple_comp, ι₀_foldAt_comp])
    (by rw [map_toSimplex, map_toSimplex, σ_toSimplex, comp_eq_σ_zero h₁ h₂])
    (by rw [map_toSimplex, map_toSimplex, σ_toSimplex, comp_eq_σ_zero h₁' h₂'])
    (by rw [map_toSimplex, map_toSimplex, σ_toSimplex, comp_eq_σ_one h₃ h₄])
    (by rw [map_toSimplex, map_toSimplex, σ_toSimplex, comp_eq_σ_one h₃' h₄'])
  obtain ⟨K, rfl⟩ := toSimplex_surjective K
  rw [δ_toSimplex, δ_toSimplex] at k₂ k₁
  rw [δ_toSimplex, δ_zero_toSimplex, σ_toSimplex, whiskerLeft_fst_assoc] at k₀
  rw [map_toSimplex, map_toSimplex, δ_zero_toSimplex, σ_toSimplex, σ_toSimplex,
    whiskerLeft_fst_assoc, whiskerLeft_fst_assoc, ι₁_foldAt_comp, comp_const] at hK
  replace k₂ := toSimplex_injective k₂
  replace k₁ := toSimplex_injective k₁
  replace k₀ := toSimplex_injective k₀
  replace hK := toSimplex_injective hK
  refine ⟨pullback.lift K (stdSimplex.isTerminalObj₀.from _) (hK.trans (comp_const _ _).symm),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [Category.assoc, pullback.lift_fst, k₂]
    exact h₄
  · rw [Category.assoc, pullback.lift_fst, k₁]
    exact h₄'
  · rw [Category.assoc, pullback.lift_fst, k₀, Category.assoc, Category.assoc]
    refine congrArg (fst _ _ ≫ ·) (Eq.trans ?_ (congrArg (ι₁ ≫ ·) h₄))
    refine Eq.trans (congrArg (ι₁ ≫ ·) h₂).symm ?_
    rw [ι₁_whiskerLeft_δ_zero, ι₁_whiskerLeft_δ_zero, h₅]

end ComplementaryLemmas.InducedTuple
