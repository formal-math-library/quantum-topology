/-
Products of two bundles moved separately to the outer factors of a composite.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeTransfer

/-!
# Products of two bundles moved separately to the outer factors of a composite

When natural maps of coordinates move trivialised subquotients of two correspondences one by one to
subquotients of the outer factors at the points of their composite, the product of the two is a
twist of the product of those by the sum of the weights of the maps.

## Main definitions and results

* `GradedRingDiagram.Subquotient.mapProd`
* `GradedRingDiagram.Subquotient.nonempty_twist_transfer_tensor_iso`
-/

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

section MapProd

variable {C σ τ κ μ : Type} [CommRing C]

/-- The map of the products of coordinates given by maps of the two sets of coordinates. -/
def mapProd (f₁ : (σ → C) →ₗ[C] (κ → C)) (f₂ : (τ → C) →ₗ[C] (μ → C)) :
    (σ × τ → C) →ₗ[C] (κ × μ → C) :=
  LinearMap.pi fun p => LinearMap.proj p.2 ∘ₗ f₂ ∘ₗ
    LinearMap.pi fun t => LinearMap.proj p.1 ∘ₗ f₁ ∘ₗ LinearMap.funLeft C C fun s => (s, t)

theorem mapProd_apply (f₁ : (σ → C) →ₗ[C] (κ → C)) (f₂ : (τ → C) →ₗ[C] (μ → C))
    (v : σ × τ → C) (p : κ × μ) :
    mapProd f₁ f₂ v p = f₂ (fun t => f₁ (fun s => v (s, t)) p.1) p.2 :=
  rfl

theorem mapProd_mul (f₁ : (σ → C) →ₗ[C] (κ → C)) (f₂ : (τ → C) →ₗ[C] (μ → C)) (a : σ → C)
    (b : τ → C) :
    mapProd f₁ f₂ (fun p => a p.1 * b p.2) = fun p => f₁ a p.1 * f₂ b p.2 := by
  funext p
  rw [mapProd_apply, show (fun t => f₁ (fun s => a s * b t) p.1) = f₁ a p.1 • b from
    funext fun t => by
      rw [show (fun s => a s * b t) = b t • a from funext fun s => mul_comm _ _, map_smul]
      exact mul_comm _ _, map_smul]
  rfl

end MapProd

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q R : Type} [Preorder Q] [Preorder R]
  {X : GradedRingDiagram Q} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {V : GradedRingDiagram R} {σ τ κ μ : Type} [Fintype σ] [Fintype τ] [Fintype κ] [Fintype μ]
  (A : (X.prod Y).Subquotient σ) (B : (Y.prod V).Subquotient τ) (W₁ : (X.prod V).Subquotient κ)
  (W₂ : (X.prod V).Subquotient μ)
  {J : ∀ U, Ideal ((X.prod Y).ring U)} {J' : ∀ U, Ideal ((Y.prod V).ring U)}
  {L : ∀ U, Ideal ((X.prod V).ring U)}
  (hJ : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ J U, (X.prod Y).res h x ∈ J U')
  (hJ' : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ J' U, (Y.prod V).res h x ∈ J' U')
  (hL : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ L U, (X.prod V).res h x ∈ L U')

omit [Fintype σ] [Fintype τ] [Fintype κ] [Fintype μ] in
/-- A product of vectors of two spans of pullbacks is a pullback of a product. -/
theorem mul_mem_span_of_mem {C R' : Type} [CommRing C] [CommRing R'] (χ : R' →+* C)
    {M : Submodule R' (κ → R')} {N : Submodule R' (μ → R')} {S : Submodule R' (κ × μ → R')}
    (hS : productSubmodule M N ≤ S) {a : κ → C} {b : μ → C}
    (ha : a ∈ Submodule.span C ((χ ∘ ·) '' (M : Set (κ → R'))))
    (hb : b ∈ Submodule.span C ((χ ∘ ·) '' (N : Set (μ → R')))) :
    (fun p => a p.1 * b p.2) ∈ Submodule.span C ((χ ∘ ·) '' (S : Set (κ × μ → R'))) := by
  refine apply₂_mem_of_mem_span mulVec₂ ?_ ha hb
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact Submodule.subset_span ⟨_, hS (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩),
    funext fun p => map_mul χ _ _⟩

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- **Two bundles moved separately** make their product a twist of that of the bundles of the outer
factors. -/
theorem nonempty_twist_transfer_tensor_iso (m₁ m₂ : ℤ)
    (f₁ : ∀ (C : Type) [CommRing C], (σ → C) →ₗ[C] (κ → C))
    (f₂ : ∀ (C : Type) [CommRing C], (τ → C) →ₗ[C] (μ → C))
    (hf₁ : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : σ → C),
      g ∘ f₁ C v = f₁ C' (g ∘ v))
    (hf₂ : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : τ → C),
      g ∘ f₂ C v = f₂ C' (g ∘ v))
    (hw₁ : ∀ (U : {s : Finset ι // s.Nonempty} × Q × R) (v : σ → (Y.prod (X.prod V)).ring U)
      (k : ℤ), (∀ s, v s ∈ (Y.prod (X.prod V)).piece U (k - A.exp s)) →
      ∀ i, f₁ _ v i ∈ (Y.prod (X.prod V)).piece U (k + m₁ - W₁.exp i))
    (hw₂ : ∀ (U : {s : Finset ι // s.Nonempty} × Q × R) (v : τ → (Y.prod (X.prod V)).ring U)
      (k : ℤ), (∀ t, v t ∈ (Y.prod (X.prod V)).piece U (k - B.exp t)) →
      ∀ i, f₂ _ v i ∈ (Y.prod (X.prod V)).piece U (k + m₂ - W₂.exp i))
    (hJc : ∀ U, HasComponents (J U)) (hJc' : ∀ U, HasComponents (J' U))
    (hLc : ∀ U, HasComponents (L U))
    (hLK : ∀ U : {s : Finset ι // s.Nonempty} × Q × R, ∀ r ∈ L ((Map.snd Y (X.prod V)).base U),
      (Map.snd Y (X.prod V)).app U r ∈ compositeIdeal X Y V J J' U)
    (hpts : ∀ (U : {s : Finset ι // s.Nonempty} × Q × R),
      let C := (Y.prod (X.prod V)).ring U ⧸ compositeIdeal X Y V J J' U
      let θ := Ideal.Quotient.mk (compositeIdeal X Y V J J' U)
      let χ₁ := θ.comp ((Map.proj₁₂ X Y V).app U).toRingHom
      let χ₂ := θ.comp ((Map.proj₂₃ X Y V).app U).toRingHom
      let χ₃ := θ.comp ((Map.snd Y (X.prod V)).app U).toRingHom
      ((∀ a ∈ A.num _, f₁ _ (χ₁ ∘ a) ∈ Submodule.span C
          ((χ₃ ∘ ·) '' (W₁.num ((Map.snd Y (X.prod V)).base U) : Set _))) ∧
        (∀ a ∈ A.den _, f₁ _ (χ₁ ∘ a) ∈ Submodule.span C
          ((χ₃ ∘ ·) '' (W₁.den ((Map.snd Y (X.prod V)).base U) : Set _))) ∧
        ∃ g φ η g' φ' η', A.IsTrivialisedBy _ g φ η ∧ W₁.IsTrivialisedBy _ g' φ' η' ∧
          IsUnit ((χ₃ ∘ φ') ⬝ᵥ f₁ _ (χ₁ ∘ g))) ∧
      ((∀ b ∈ B.num _, f₂ _ (χ₂ ∘ b) ∈ Submodule.span C
          ((χ₃ ∘ ·) '' (W₂.num ((Map.snd Y (X.prod V)).base U) : Set _))) ∧
        (∀ b ∈ B.den _, f₂ _ (χ₂ ∘ b) ∈ Submodule.span C
          ((χ₃ ∘ ·) '' (W₂.den ((Map.snd Y (X.prod V)).base U) : Set _))) ∧
        ∃ g φ η g' φ' η', B.IsTrivialisedBy _ g φ η ∧ W₂.IsTrivialisedBy _ g' φ' η' ∧
          IsUnit ((χ₃ ∘ φ') ⬝ᵥ f₂ _ (χ₂ ∘ g)))) :
    Nonempty (((Y.prod (X.prod V)).twist (m₁ + m₂)).obj
      (((A.restrictTo J hJ).pullbackSpan (Map.proj₁₂ X Y V)).tensorSpan
        ((B.restrictTo J' hJ').pullbackSpan (Map.proj₂₃ X Y V))).toModule ≅
      ((((W₁.tensorSpan W₂).restrictTo L hL).pullbackSpan (Map.snd Y (X.prod V))).restrictTo
        (compositeIdeal X Y V J J')
          fun h x hx => res_mem_compositeIdeal hJ hJ' h x hx).toModule) := by
  refine nonempty_twist_transfer_iso A B (W₁.tensorSpan W₂) hJ hJ' hL (m₁ + m₂)
    (fun C _ => mapProd (f₁ C) (f₂ C)) (fun C C' _ _ g v => funext fun p => ?_)
    (fun U v k hv p => ?_) hJc hJc' hLc hLK fun U => ?_
  · show g (f₂ C (fun t => f₁ C (fun s => v (s, t)) p.1) p.2) =
      f₂ C' (fun t => f₁ C' (fun s => g (v (s, t))) p.1) p.2
    refine (congrFun (hf₂ C C' g _) p.2).trans
      (congrArg (fun u => f₂ C' u p.2) (funext fun t => ?_))
    exact congrFun (hf₁ C C' g _) p.1
  · rw [mapProd_apply, show k + (m₁ + m₂) - (W₁.tensorSpan W₂).exp p =
        k + m₁ - W₁.exp p.1 + m₂ - W₂.exp p.2 by
      show k + (m₁ + m₂) - (W₁.exp p.1 + W₂.exp p.2) = _
      ring]
    refine hw₂ U _ _ (fun t => ?_) p.2
    rw [show k + m₁ - W₁.exp p.1 - B.exp t = k - B.exp t + m₁ - W₁.exp p.1 by ring]
    refine hw₁ U _ _ (fun s => ?_) p.1
    rw [show k - B.exp t - A.exp s = k - (A.exp s + B.exp t) by ring]
    exact hv (s, t)
  obtain ⟨⟨hn₁, hd₁, g, φ, η, g', φ', η', ht₁, ht₁', hu₁⟩,
    hn₂, hd₂, h, ψ, ζ, h', ψ', ζ', ht₂, ht₂', hu₂⟩ := hpts U
  refine ⟨fun a ha b hb => ?_, fun a b hab => ?_, g, φ, η, h, ψ, ζ, _, _, _, ht₁, ht₂,
    ht₁'.tensor ht₂', ?_⟩
  · exact (congrArg (fun u => u ∈ _) (mapProd_mul (f₁ _) (f₂ _) (_ ∘ a) (_ ∘ b))).mpr
      (mul_mem_span_of_mem _ le_rfl (hn₁ a ha) (hn₂ b hb))
  · refine (congrArg (fun u => u ∈ _) (mapProd_mul (f₁ _) (f₂ _) (_ ∘ a) (_ ∘ b))).mpr ?_
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_mem_span_of_mem _ le_sup_left (hd₁ a ha) (hn₂ b hb)
    · exact mul_mem_span_of_mem _ le_sup_right (hn₁ a ha) (hd₂ b hb)
  · refine (congrArg (fun u => IsUnit (_ ⬝ᵥ u))
      (mapProd_mul (f₁ _) (f₂ _) (_ ∘ g) (_ ∘ h))).mpr ?_
    refine (congrArg IsUnit ?_).mpr (hu₁.mul hu₂)
    refine Eq.trans ?_ (IsCyclicBy.dot_mul_mul _ _ _ _)
    exact congrArg (· ⬝ᵥ _) (funext fun p => map_mul _ _ _)

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
