/-
Homotopies of p₁-structures on gluings, and gluings of equivalent bordisms.
-/
import Canon.Lemmas.Bordism.P1.Equiv
import Canon.Lemmas.Bordism.P1.Gluing

/-!
# Gluing `p₁`-structures up to homotopy

A `p₁`-structure of a gluing restricts to the two pieces.  Two structures of the gluing whose
restrictions are homotopic relative to the boundary are homotopic, so gluings of equivalent bordisms
with `p₁`-structure are equivalent.

## Main definitions

* `BordismB.IsGluing.restrictLeft`, `BordismB.IsGluing.restrictRight`: the restrictions to the pieces.

## Main results

* `BordismB.IsGluing.homotopic_of_restrict`: homotopies on the two pieces glue.
* `BordismB.IsGluing.exists_homotopic`: structures of the pieces that are homotopic to the
  restrictions come from a homotopic structure of the gluing.
* `BordismB.P1Cobordism.IsGluing.homotopic_comap`: a diffeomorphism between gluings that restricts
  to equivalences of the pieces pulls the `p₁`-structure back to a homotopic one.
* `BordismB.P1Cobordism.IsGluing.equiv_of_equiv`: gluings of equivalent bordisms are equivalent.
* `BordismB.P1Cobordism.IsGluing.of_equiv`: a bordism equivalent to a gluing is a gluing.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.IsGluing

section Diffeomorph

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}

/-- Two gluings of the same bordisms are compared by an orientation-preserving diffeomorphism that
fixes the collars near the boundary and carries each piece to itself. -/
theorem exists_diffeomorph (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂ X' j₁' j₂') :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier,
      X.orientation.Preserves X'.orientation ψ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ψ (X.inCollar p) = X'.inCollar p) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
        ψ (X.outCollar p) = X'.outCollar p) ∧
      (∀ w, ψ (j₁ w) = j₁' w) ∧ ∀ w, ψ (j₂ w) = j₂' w := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h'
  refine ⟨(h.isLocalDiffeomorph_comparison h' hψ₁ hψ₂).diffeomorphOfBijective
    (h.bijective_comparison h' hψ₁ hψ₂), h.preserves_comparison h' hψ₁ hψ₂, ?_, ?_, hψ₁, hψ₂⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := h'.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (X.inCollar p) = X'.inCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := h'.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (X.outCollar p) = X'.outCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- Diffeomorphisms of the pieces that respect the collars extend to a diffeomorphism between the
gluings. -/
theorem exists_diffeomorph_of_equiv {W₁' : BordismB M N} {W₂' : BordismB N P}
    {i₁ : W₁'.carrier → X'.carrier} {i₂ : W₂'.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁' W₂' X' i₁ i₂)
    (ψ₁ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₁'.carrier)
    (hψ₁ : W₁.orientation.Preserves W₁'.orientation ψ₁)
    (hin₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ₁ (W₁.inCollar p) = W₁'.inCollar p)
    (hout₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ₁ (W₁.outCollar p) = W₁'.outCollar p)
    (ψ₂ : W₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₂'.carrier)
    (hψ₂ : W₂.orientation.Preserves W₂'.orientation ψ₂)
    (hin₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ₂ (W₂.inCollar p) = W₂'.inCollar p)
    (hout₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ₂ (W₂.outCollar p) = W₂'.outCollar p) :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier,
      X.orientation.Preserves X'.orientation ψ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ψ (X.inCollar p) = X'.inCollar p) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
        ψ (X.outCollar p) = X'.outCollar p) ∧
      ψ ∘ j₁ = i₁ ∘ ψ₁ ∧ ψ ∘ j₂ = i₂ ∘ ψ₂ := by
  obtain ⟨ψ, hψ, hin, hout, hc₁, hc₂⟩ :=
    (h.of_equiv_source ψ₁ hψ₁ hin₁ hout₁ ψ₂ hψ₂ hin₂ hout₂).exists_diffeomorph h'
  exact ⟨ψ, hψ, hin, hout,
    funext fun w => (congrArg (fun v => ψ (j₁ v)) (ψ₁.symm_apply_apply w)).symm.trans (hc₁ (ψ₁ w)),
    funext fun w => (congrArg (fun v => ψ (j₂ v)) (ψ₂.symm_apply_apply w)).symm.trans (hc₂ (ψ₂ w))⟩

end Diffeomorph

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)

/-- The restriction of a `p₁`-structure of a gluing to the first piece. -/
def restrictLeft (β : P1Lift X.orientation 0) : P1Lift W₁.orientation 0 :=
  β.comap h.preserves_left (h.contMDiff_left.of_le (by simp)) β.add_finrank

/-- The restriction of a `p₁`-structure of a gluing to the second piece. -/
def restrictRight (β : P1Lift X.orientation 0) : P1Lift W₂.orientation 0 :=
  β.comap h.preserves_right (h.contMDiff_right.of_le (by simp)) β.add_finrank

/-- The restrictions of a `p₁`-structure of a gluing to the two pieces agree along the middle
surface. -/
theorem restrict_stableEndMap (β : P1Lift X.orientation 0) (y : N.carrier)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    (h.restrictLeft β).toFun (W₁.outCollar (halfLineMk 0, y))
        (0, stableEndMap W₁.outCollar (-1) y u) =
      (h.restrictRight β).toFun (W₂.inCollar (halfLineMk 0, y))
        (0, stableEndMap W₂.inCollar 1 y u) :=
  congrArg (fun v : TangentBundle (𝓡∂ 3) X.carrier => β.toFun v.proj (0, v.2))
    (h.tangentMap_stableEndMap y u)

/-- Structures on the pieces that agree along the middle surface are the restrictions of one
structure of the gluing. -/
theorem existsUnique_restrict (α₁ : P1Lift W₁.orientation 0)
    (α₂ : P1Lift W₂.orientation 0)
    (hα : ∀ (y : N.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
      α₁.toFun (W₁.outCollar (halfLineMk 0, y)) (0, stableEndMap W₁.outCollar (-1) y u) =
        α₂.toFun (W₂.inCollar (halfLineMk 0, y)) (0, stableEndMap W₂.inCollar 1 y u)) :
    ∃! β : P1Lift X.orientation 0, h.restrictLeft β = α₁ ∧ h.restrictRight β = α₂ := by
  obtain ⟨β, ⟨hβ₁, hβ₂⟩, hu⟩ := h.existsUnique_p1Structure α₁ α₂ hα
  refine ⟨β, ⟨(P1Lift.eq_comap _ _ fun w u => (hβ₁ w u).symm).symm,
    (P1Lift.eq_comap _ _ fun w u => (hβ₂ w u).symm).symm⟩, ?_⟩
  rintro β' ⟨rfl, rfl⟩
  exact hu β' ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A `p₁`-structure of a gluing is determined by its restrictions to the two pieces. -/
theorem ext_restrict {β β' : P1Lift X.orientation 0} (h₁ : h.restrictLeft β = h.restrictLeft β')
    (h₂ : h.restrictRight β = h.restrictRight β') : β = β' :=
  (h.existsUnique_restrict _ _ (h.restrict_stableEndMap β')).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩

/-- Structures on the pieces that are homotopic, relative to the boundary, to the restrictions of a
structure of the gluing agree along the middle surface. -/
theorem stableEndMap_of_homotopic {β : P1Lift X.orientation 0}
    {α₁ : P1Lift W₁.orientation 0} {α₂ : P1Lift W₂.orientation 0}
    (h₁ : ∀ x ∈ (𝓡∂ 3).boundary W₁.carrier, α₁.toFun x = (h.restrictLeft β).toFun x)
    (h₂ : ∀ x ∈ (𝓡∂ 3).boundary W₂.carrier, α₂.toFun x = (h.restrictRight β).toFun x)
    (y : N.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    α₁.toFun (W₁.outCollar (halfLineMk 0, y)) (0, stableEndMap W₁.outCollar (-1) y u) =
      α₂.toFun (W₂.inCollar (halfLineMk 0, y)) (0, stableEndMap W₂.inCollar 1 y u) := by
  rw [h₁ _ (W₁.boundary_eq ▸ Or.inr ((mem_outSeam_iff W₁ _).2 ⟨y, rfl⟩)),
    h₂ _ (W₂.boundary_eq ▸ Or.inl ((mem_inSeam_iff W₂ _).2 ⟨y, rfl⟩))]
  exact h.restrict_stableEndMap β y u

/-- **Homotopies of `p₁`-structures glue**: two `p₁`-structures of a gluing are homotopic relative to
the boundary if their restrictions to both pieces are. -/
theorem homotopic_of_restrict {β β' : P1Lift X.orientation 0}
    (h₁ : (h.restrictLeft β).Homotopic (h.restrictLeft β'))
    (h₂ : (h.restrictRight β).Homotopic (h.restrictRight β')) : β.Homotopic β' := by
  obtain ⟨F₁, h₁0, h₁1, hF₁, hb₁⟩ := h₁
  obtain ⟨F₂, h₂0, h₂1, hF₂, hb₂⟩ := h₂
  have key := fun t => h.existsUnique_restrict (F₁ t) (F₂ t)
    (h.stableEndMap_of_homotopic (hb₁ t) (hb₂ t))
  choose G hG hGu using key
  refine ⟨G, (hGu 0 β ⟨h₁0.symm, h₂0.symm⟩).symm, (hGu 1 β' ⟨h₁1.symm, h₂1.symm⟩).symm,
    h.continuous_p1Structure hF₁ hF₂ (fun t w u => ?_) fun t w u => ?_, fun t x hx => ?_⟩
  · rw [← (hG t).1]
    rfl
  · rw [← (hG t).2]
    rfl
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := h.exists_eq x
    · obtain ⟨A, hA, -⟩ := h.preserves_left w
      refine LinearMap.ext fun ⟨a, v⟩ => ?_
      obtain ⟨v, rfl⟩ := A.surjective v
      rw [hA]
      refine Eq.trans ?_ (DFunLike.congr_fun (hb₁ t w ((h.left_mem_boundary_iff w).1 hx).1) (a, v))
      rw [← (hG t).1]
      rfl
    · obtain ⟨A, hA, -⟩ := h.preserves_right w
      refine LinearMap.ext fun ⟨a, v⟩ => ?_
      obtain ⟨v, rfl⟩ := A.surjective v
      rw [hA]
      refine Eq.trans ?_ (DFunLike.congr_fun (hb₂ t w ((h.right_mem_boundary_iff w).1 hx).1) (a, v))
      rw [← (hG t).2]
      rfl

/-- Structures on the pieces that are homotopic to the restrictions of a structure of the gluing are
the restrictions of a homotopic structure. -/
theorem exists_homotopic {β : P1Lift X.orientation 0} {α₁ : P1Lift W₁.orientation 0}
    {α₂ : P1Lift W₂.orientation 0} (h₁ : (h.restrictLeft β).Homotopic α₁)
    (h₂ : (h.restrictRight β).Homotopic α₂) :
    ∃ β' : P1Lift X.orientation 0,
      β.Homotopic β' ∧ h.restrictLeft β' = α₁ ∧ h.restrictRight β' = α₂ := by
  have hα₁ : ∀ x ∈ (𝓡∂ 3).boundary W₁.carrier, α₁.toFun x = (h.restrictLeft β).toFun x := by
    obtain ⟨F, -, rfl, -, hb⟩ := h₁
    exact hb 1
  have hα₂ : ∀ x ∈ (𝓡∂ 3).boundary W₂.carrier, α₂.toFun x = (h.restrictRight β).toFun x := by
    obtain ⟨F, -, rfl, -, hb⟩ := h₂
    exact hb 1
  obtain ⟨β', ⟨rfl, rfl⟩, -⟩ :=
    h.existsUnique_restrict α₁ α₂ (h.stableEndMap_of_homotopic hα₁ hα₂)
  exact ⟨β', h.homotopic_of_restrict h₁ h₂, rfl, rfl⟩

end BordismB.IsGluing

namespace BordismB.P1Cobordism

variable {M N P : P1Surface} {W₁ W₁' : P1Cobordism M N} {W₂ W₂' : P1Cobordism N P}
  {X X' : P1Cobordism M P} {j₁ : W₁.bordism.carrier → X.bordism.carrier}
  {j₂ : W₂.bordism.carrier → X.bordism.carrier} {j₁' : W₁'.bordism.carrier → X'.bordism.carrier}
  {j₂' : W₂'.bordism.carrier → X'.bordism.carrier}

/-- The condition of `BordismB.P1Cobordism.IsGluing` in terms of restrictions. -/
theorem isGluing_iff : W₁.IsGluing W₂ X j₁ j₂ ↔
    ∃ h : BordismB.IsGluing W₁.bordism W₂.bordism X.bordism j₁ j₂,
      ∃ φ : P1Lift X.bordism.orientation 0, X.p1Structure.Homotopic φ ∧
        h.restrictLeft φ = W₁.p1Structure ∧ h.restrictRight φ = W₂.p1Structure := by
  constructor
  · rintro ⟨h, φ, hφ, h₁, h₂⟩
    exact ⟨h, φ, hφ, (P1Lift.eq_comap _ _ fun x u => (h₁ x u).symm).symm,
      (P1Lift.eq_comap _ _ fun x u => (h₂ x u).symm).symm⟩
  · rintro ⟨h, φ, hφ, h₁, h₂⟩
    exact ⟨h, φ, hφ, fun w u => DFunLike.congr_fun (congrArg (fun α => α.toFun w) h₁) u,
      fun w u => DFunLike.congr_fun (congrArg (fun α => α.toFun w) h₂) u⟩

/-- A diffeomorphism between two gluings that restricts to diffeomorphisms of the pieces, which pull
the `p₁`-structures back to homotopic ones, does so itself. -/
theorem IsGluing.homotopic_comap (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂')
    {ψ₁ : W₁.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W₁'.bordism.carrier}
    {ψ₂ : W₂.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W₂'.bordism.carrier}
    {ψ : X.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ X'.bordism.carrier}
    (hψ₁ : W₁.bordism.orientation.Preserves W₁'.bordism.orientation ψ₁)
    (hψ₂ : W₂.bordism.orientation.Preserves W₂'.bordism.orientation ψ₂)
    (hψ : X.bordism.orientation.Preserves X'.bordism.orientation ψ)
    (hc₁ : ψ ∘ j₁ = j₁' ∘ ψ₁) (hc₂ : ψ ∘ j₂ = j₂' ∘ ψ₂)
    (e₁ : W₁.p1Structure.Homotopic (W₁'.p1Structure.comap hψ₁ (ψ₁.contMDiff.of_le (by simp))
      W₁.p1Structure.add_finrank))
    (e₂ : W₂.p1Structure.Homotopic (W₂'.p1Structure.comap hψ₂ (ψ₂.contMDiff.of_le (by simp))
      W₂.p1Structure.add_finrank)) :
    X.p1Structure.Homotopic (X'.p1Structure.comap hψ (ψ.contMDiff.of_le (by simp))
      X.p1Structure.add_finrank) := by
  obtain ⟨h, φ, hφ, hφ₁, hφ₂⟩ := isGluing_iff.1 h
  obtain ⟨h', φ', hφ', hφ₁', hφ₂'⟩ := isGluing_iff.1 h'
  have hψc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hE : Equivalence (P1Lift.Homotopic (o := X.bordism.orientation) (k := 0)) :=
    P1Lift.homotopic_equivalence
  refine hE.trans hφ (hE.trans (h.homotopic_of_restrict ?_ ?_)
    (hE.symm (hφ'.comap hψ hψc X.p1Structure.add_finrank fun x hx => ?_)))
  · have key : h.restrictLeft (φ'.comap hψ hψc X.p1Structure.add_finrank) =
        (h'.restrictLeft φ').comap hψ₁ (ψ₁.contMDiff.of_le (by simp)) W₁.p1Structure.add_finrank :=
      P1Lift.comap_comap_congr φ' hc₁ _ _ _ _ _ _ _ _ _ _ _
    rwa [key, hφ₁, hφ₁']
  · have key : h.restrictRight (φ'.comap hψ hψc X.p1Structure.add_finrank) =
        (h'.restrictRight φ').comap hψ₂ (ψ₂.contMDiff.of_le (by simp)) W₂.p1Structure.add_finrank :=
      P1Lift.comap_comap_congr φ' hc₂ _ _ _ _ _ _ _ _ _ _ _
    rwa [key, hφ₂, hφ₂']
  · rw [← ψ.image_boundary (by simp)]
    exact mem_image_of_mem _ hx

/-- **Gluings of equivalent bordisms with `p₁`-structure are equivalent.** -/
theorem IsGluing.equiv_of_equiv (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂')
    (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : X.Equiv X' := by
  obtain ⟨ψ₁, hψ₁, hin₁, hout₁, e₁⟩ := e₁
  obtain ⟨ψ₂, hψ₂, hin₂, hout₂, e₂⟩ := e₂
  obtain ⟨ψ, hψ, hin, hout, hc₁, hc₂⟩ :=
    h.1.exists_diffeomorph_of_equiv h'.1 ψ₁ hψ₁ hin₁ hout₁ ψ₂ hψ₂ hin₂ hout₂
  exact ⟨ψ, hψ, hin, hout, (exists_pullback_iff hψ).2 (h.homotopic_comap h' hψ₁ hψ₂ hψ hc₁ hc₂
    ((exists_pullback_iff hψ₁).1 e₁) ((exists_pullback_iff hψ₂).1 e₂))⟩

/-- A bordism with `p₁`-structure that is equivalent to a gluing is a gluing. -/
theorem IsGluing.of_equiv (h : W₁.IsGluing W₂ X j₁ j₂) (e : X.Equiv X') :
    ∃ (j₁' : W₁.bordism.carrier → X'.bordism.carrier)
      (j₂' : W₂.bordism.carrier → X'.bordism.carrier), W₁.IsGluing W₂ X' j₁' j₂' := by
  obtain ⟨h, φ, hφ, hφ₁, hφ₂⟩ := isGluing_iff.1 h
  obtain ⟨ψ, hψ, hin, hout, e⟩ := e
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hψ' : X'.bordism.orientation.Preserves X.bordism.orientation ψ.symm :=
    Orientation.Preserves.of_inverse hψ ψ.apply_symm_apply (ψ.contMDiff.mdifferentiable h1)
      (ψ.symm.contMDiff.mdifferentiable h1)
  have hψc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hψc' : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ.symm := ψ.symm.contMDiff.of_le (by simp)
  have hE : Equivalence (P1Lift.Homotopic (o := X.bordism.orientation) (k := 0)) :=
    P1Lift.homotopic_equivalence
  have h' := h.of_equiv_target ψ hψ hin hout
  have he := (hE.trans (hE.symm ((exists_pullback_iff hψ).1 e)) hφ).comap hψ' hψc'
    φ.add_finrank fun x hx => by
      rw [← ψ.symm.image_boundary (by simp)]
      exact mem_image_of_mem _ hx
  rw [P1Lift.comap_comap_of_rightInverse _ ψ.apply_symm_apply] at he
  refine ⟨ψ ∘ j₁, ψ ∘ j₂, isGluing_iff.2 ⟨h', φ.comap hψ' hψc' φ.add_finrank, he, ?_, ?_⟩⟩
  · have hc : ψ.symm ∘ (ψ ∘ j₁) = j₁ := funext fun w => ψ.symm_apply_apply (j₁ w)
    exact ((P1Lift.comap_comap φ _ _ (by rw [hc]; exact h.preserves_left) _ _ _ _).trans
      (P1Lift.comap_congr φ hc _ _ _ _ _)).trans hφ₁
  · have hc : ψ.symm ∘ (ψ ∘ j₂) = j₂ := funext fun w => ψ.symm_apply_apply (j₂ w)
    exact ((P1Lift.comap_comap φ _ _ (by rw [hc]; exact h.preserves_right) _ _ _ _).trans
      (P1Lift.comap_congr φ hc _ _ _ _ _)).trans hφ₂

end BordismB.P1Cobordism
