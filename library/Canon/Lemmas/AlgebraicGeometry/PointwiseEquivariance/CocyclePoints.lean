import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointAction
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.CocycleLaw
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.ProductPoints

/-!
# The cocycle law of an equivariant sheaf at points

Let an affine group scheme `G` with enough points over a field act on a scheme `X` with a cover by
affine opens that `G` preserves. An isomorphism `σ^* E ≅ pr₂^* E` satisfies the cocycle law of an
equivariant structure if and only if the points of `G` act on the sections of `E`.

## Main results

* `ComplementaryLemmas.iso_cocycle_iff`: the cocycle law can be checked at points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {G X : Over S}

/-! ### Pairs of points -/

/-- The morphism `x ↦ (s, t, x)` from `X` to `G × G × X`. -/
def pairSection (X : Over S) (s t : 𝟙_ (Over S) ⟶ G) : X.left ⟶ (G ⊗ G ⊗ X).left :=
  (pointSection X t ≫ pointSection (G ⊗ X) s).left

theorem pairSection_mul [GrpObj G] (s t : 𝟙_ (Over S) ⟶ G) :
    pairSection X s t ≫ ((α_ G G X).inv ≫ μ[G] ▷ X).left = (pointSection X (s * t)).left := by
  rw [pairSection, ← Over.comp_left, Category.assoc, pointSection_comp_mul]

theorem pairSection_snd (s t : 𝟙_ (Over S) ⟶ G) :
    pairSection X s t ≫ (snd G (G ⊗ X)).left = (pointSection X t).left := by
  rw [pairSection, ← Over.comp_left, Category.assoc, pointSection_snd, Category.comp_id]

theorem pairSection_smul [GrpObj G] [ModObj G X] (s t : 𝟙_ (Over S) ⟶ G) :
    pairSection X s t ≫ (G ◁ γ[G, X]).left =
      ((pointSection X t).left ≫ (γ[G, X] : G ⊗ X ⟶ X).left) ≫ (pointSection X s).left := by
  rw [pairSection, ← Over.comp_left, Category.assoc, pointSection_comp_smul]
  rfl

theorem toUnit_left (X : Over S) : (toUnit X).left = X.hom :=
  (Category.comp_id _).symm.trans (Over.w (toUnit X))

/-- The morphism of schemes given by a point. -/
def schemePoint (t : 𝟙_ (Over S) ⟶ G) : S ⟶ G.left :=
  t.left

theorem schemePoint_hom (t : 𝟙_ (Over S) ⟶ G) : schemePoint t ≫ G.hom = 𝟙 S :=
  Over.w t

theorem schemePoint_comp {H : Over S} (t : 𝟙_ (Over S) ⟶ G) (f : G ⟶ H) :
    schemePoint t ≫ f.left = schemePoint (t ≫ f) :=
  rfl

theorem pairSection_fst (s t : 𝟙_ (Over S) ⟶ G) :
    pairSection X s t ≫ ((α_ G G X).inv ≫ fst (G ⊗ G) X).left = X.hom ≫ schemePoint (lift s t) := by
  have h : pointSection X t ≫ pointSection (G ⊗ X) s ≫ (α_ G G X).inv ≫ fst (G ⊗ G) X =
      toUnit X ≫ lift s t := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [pointSection]
  rw [pairSection, ← Over.comp_left, Category.assoc, h, Over.comp_left, toUnit_left]
  rfl

/-- The product `G × G × X` over the base. -/
theorem isPullback_pair [GrpObj G] : IsPullback ((α_ G G X).inv ≫ fst (G ⊗ G) X).left
    (((α_ G G X).inv ≫ μ[G] ▷ X).left ≫ (snd G X).left) (G ⊗ G).hom X.hom := by
  have h : ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ snd G X = (α_ G G X).inv ≫ snd (G ⊗ G) X := by simp
  rw [← Over.comp_left, h]
  exact (isPullback_fst_snd (G := G ⊗ G) X).of_iso ((Over.forget S).mapIso (α_ G G X)) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp [← Over.comp_left]) (by simp [← Over.comp_left]) (by simp)
    (by simp)

/-- The points of `G × G` separate functions. -/
theorem eq_zero_of_lift [IsAffine S] [IsAffine G.left] (hS : IsField Γ(S, ⊤))
    (hG : ∀ f, (∀ t : 𝟙_ (Over S) ⟶ G, (schemePoint t).appTop f = 0) → f = 0)
    (f : Γ((G ⊗ G).left, ⊤))
    (hf : ∀ s t : 𝟙_ (Over S) ⟶ G, (schemePoint (lift s t)).appTop f = 0) : f = 0 :=
  Scheme.eq_zero_of_pairs (isPullback_fst_snd (G := G) G) hS hG hG schemePoint_hom
    (fun s t => by rw [schemePoint_comp, lift_fst]) (fun s t => by rw [schemePoint_comp, lift_snd])
    schemePoint_hom hf

/-! ### The cocycle law -/

section Generic

variable [GrpObj G] {E : X.left.Modules} [E.IsQuasicoherent] {σ : (G ⊗ X).left ⟶ X.left}
  {b : (G ⊗ G ⊗ X).left ⟶ (G ⊗ X).left} {h₁ : ((α_ G G X).inv ≫ μ[G] ▷ X).left ≫ σ = b ≫ σ}
  {h₂ : b ≫ (snd G X).left = (snd G (G ⊗ X)).left ≫ σ}
  {φ : (pullback σ).obj E ⟶ (pullback (snd G X).left).obj E}

/-- The cocycle law for an action `σ` of `G` on `X` can be checked at points. -/
theorem cocycleLaw_iff [IsAffine S] [IsAffine G.left] (hS : IsField Γ(S, ⊤))
    (hG : ∀ f, (∀ t : 𝟙_ (Over S) ⟶ G, (schemePoint t).appTop f = 0) → f = 0)
    {κ : Type u} {U : κ → X.left.Opens} {V : κ → (G ⊗ X).left.Opens} (hU : ∀ k, IsAffineOpen (U k))
    (hcov : ∀ x, ∃ k, x ∈ U k) (hσ : ∀ k, V k = σ ⁻¹ᵁ U k) (hπ : ∀ k, V k = (snd G X).left ⁻¹ᵁ U k)
    (hsb : ∀ s t : 𝟙_ (Over S) ⟶ G, pairSection X s t ≫ b =
      ((pointSection X t).left ≫ σ) ≫ (pointSection X s).left)
    (ht : ∀ k (t : 𝟙_ (Over S) ⟶ G), U k ≤ (pointSection X t).left ⁻¹ᵁ V k)
    {act : ∀ k, (𝟙_ (Over S) ⟶ G) → Γ(E, U k) →+ Γ(E, U k)}
    (hact : ∀ k t, act k t = sectionAction φ (pointSection_left_snd X t) (hσ k).le (ht k t)) :
    CocycleLaw h₁ h₂ (snd_snd_left G X) φ ↔ ∀ k (s t : 𝟙_ (Over S) ⟶ G) m,
      act k (s * t) m = act k t (act k s m) := by
  obtain ⟨V', hV'⟩ : ∃ V' : κ → (G ⊗ G ⊗ X).left.Opens, ∀ k, V' k =
      (((α_ G G X).inv ≫ μ[G] ▷ X).left ≫ (snd G X).left) ⁻¹ᵁ U k := ⟨_, fun _ => rfl⟩
  have ha (k) : V' k = ((α_ G G X).inv ≫ μ[G] ▷ X).left ⁻¹ᵁ V k := by
    rw [hπ, hV', Scheme.Hom.comp_preimage]
  have hc (k) : V' k = (snd G (G ⊗ X)).left ⁻¹ᵁ V k := by
    rw [hπ, hV', ← snd_snd_left, Scheme.Hom.comp_preimage]
  have hb (k) : V' k = b ⁻¹ᵁ V k := by
    rw [hπ, ← Scheme.Hom.comp_preimage, h₂, Scheme.Hom.comp_preimage, ← hσ, hc]
  have hs (k) (s t : 𝟙_ (Over S) ⟶ G) : U k ≤ pairSection X s t ⁻¹ᵁ V' k := by
    rw [hc, ← Scheme.Hom.comp_preimage, pairSection_snd]
    exact ht k t
  have hV (k) : IsAffineOpen (V k) := by
    have : IsAffineHom (snd G X).left :=
      MorphismProperty.of_isPullback (isPullback_fst_snd (G := G) X) inferInstance
    exact hπ k ▸ (hU k).preimage _
  have haσ (k) : V' k = (((α_ G G X).inv ≫ μ[G] ▷ X).left ≫ σ) ⁻¹ᵁ U k := by
    rw [Scheme.Hom.comp_preimage, ← hσ, ha]
  have hp (s t : 𝟙_ (Over S) ⟶ G) : pairSection X s t ≫ ((α_ G G X).inv ≫ μ[G] ▷ X).left ≫
      (snd G X).left = 𝟙 X.left := by
    rw [← Category.assoc, pairSection_mul, pointSection_left_snd]
  refine ⟨fun h k s t m => ?_, fun h => ?_⟩
  · rw [hact, hact, hact]
    exact h.sectionAction_mul (hU k) (hV k) (hσ k).le (hπ k).le (ha k).le (hb k).le (hc k).le
      (hp s t) (hs k s t) (pointSection_left_snd X s) (ht k s) (pointSection_left_snd X t) (ht k t)
      (pointSection_left_snd X (s * t)) (ht k (s * t)) (pairSection_mul s t) (pairSection_snd s t)
      (hsb s t) m
  · have : IsAffine (G ⊗ G).left := .of_isPullback (isPullback_fst_snd (G := G) G)
    obtain ⟨z, hz⟩ : ∃ z : (𝟙_ (Over S) ⟶ G) × (𝟙_ (Over S) ⟶ G) → (X.left ⟶ (G ⊗ G ⊗ X).left),
      ∀ i, z i = pairSection X i.1 i.2 := ⟨_, fun _ => rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : (𝟙_ (Over S) ⟶ G) × (𝟙_ (Over S) ⟶ G) → (S ⟶ (G ⊗ G).left),
      ∀ i, x i = schemePoint (lift i.1 i.2) := ⟨_, fun _ => rfl⟩
    have hz₁ (i) : z i ≫ ((α_ G G X).inv ≫ μ[G] ▷ X).left ≫ (snd G X).left = 𝟙 X.left := by
      rw [hz, hp]
    have hz₂ (i) : z i ≫ ((α_ G G X).inv ≫ fst (G ⊗ G) X).left = X.hom ≫ x i := by
      rw [hz, hx, pairSection_fst]
    have hz₃ (k i) : U k ≤ z i ⁻¹ᵁ V' k := by
      rw [hz]
      exact hs k i.1 i.2
    have hx₁ (f) (hf : ∀ i, (x i).appTop f = 0) : f = 0 :=
      eq_zero_of_lift hS hG f fun s t => by rw [← hf (s, t), hx]
    refine CocycleLaw.of_valueAtSection hU hcov haσ hV' isPullback_pair hS hx₁ hz₁ hz₂ hz₃
      fun k i m => ?_
    rw [valueAtSection_pullbackHomComp (hU k) (hV k) (hσ k).le (hπ k).le (ha k).le (hz₁ i) (hz₃ k i)
      (pointSection_left_snd X (i.1 * i.2)) (ht k _) (by rw [hz, pairSection_mul]) (haσ k).le,
      ← hact, h, hact, hact, valueAtSection_cocycle (hU k) (hV k) (hσ k).le (hπ k).le (hb k).le
      (hc k).le (hz₁ i) (hz₃ k i) (pointSection_left_snd X i.1) (ht k _)
      (pointSection_left_snd X i.2) (ht k _) (by rw [hz, pairSection_snd]) (by rw [hz, hsb])
      (haσ k).le]

end Generic

variable [GrpObj G] [ModObj G X] {E : X.left.Modules}

/-- The action of a point in terms of any open subset of `G × X` equal to `G × U`. -/
theorem actionAtPoint_eq
    {φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E}
    {U : X.left.Opens} (hU : IsStableOpen G X U) {V : (G ⊗ X).left.Opens}
    (hV : V = (snd G X).left ⁻¹ᵁ U) (hσ : V ≤ (γ[G, X] : G ⊗ X ⟶ X).left ⁻¹ᵁ U)
    (t : 𝟙_ (Over S) ⟶ G) (ht : U ≤ (pointSection X t).left ⁻¹ᵁ V) :
    actionAtPoint φ hU t =
      sectionAction (Y := (G ⊗ X).left) φ (pointSection_left_snd X t) hσ ht := by
  subst hV
  rfl

/-- The cocycle law of an equivariant structure can be checked at points. -/
theorem iso_cocycle_iff [E.IsQuasicoherent] [IsAffine S] [IsAffine G.left] (hS : IsField Γ(S, ⊤))
    (hG : ∀ f : Γ(G.left, ⊤), (∀ t : 𝟙_ (Over S) ⟶ G, t.left.appTop f = 0) → f = 0)
    {κ : Type u} {U : κ → X.left.Opens} (hU : ∀ k, IsStableOpen G X (U k))
    (hUa : ∀ k, IsAffineOpen (U k)) (hcov : ∀ x, ∃ k, x ∈ U k)
    (φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ≅ (pullback (snd G X).left).obj E) :
    (pullbackIsoComp ((α_ G G X).inv ≫ μ[G] ▷ X).left φ =
        (pullbackCongr (mul_smul_left G X)).app E ≪≫
          pullbackIsoComp (G ◁ γ[G, X]).left φ ≪≫
          (pullbackCongr (whiskerLeft_smul_snd_left G X)).app E ≪≫
          pullbackIsoComp (snd G (G ⊗ X)).left φ ≪≫
          (pullbackCongr (snd_snd_left G X)).app E) ↔
      ∀ k (s t : 𝟙_ (Over S) ⟶ G) m, actionAtPoint φ.hom (hU k) (s * t) m =
        actionAtPoint φ.hom (hU k) t (actionAtPoint φ.hom (hU k) s m) := by
  rw [← cocycleLaw_hom_iff (mul_smul_left G X) (whiskerLeft_smul_snd_left G X) (snd_snd_left G X) φ]
  obtain ⟨V, hV⟩ : ∃ V : κ → (G ⊗ X).left.Opens, ∀ k, V k = (snd G X).left ⁻¹ᵁ U k :=
    ⟨_, fun _ => rfl⟩
  have hσ (k) : V k = (γ[G, X] : G ⊗ X ⟶ X).left ⁻¹ᵁ U k := (hV k).trans (hU k).symm
  have ht (k) (t : 𝟙_ (Over S) ⟶ G) : U k ≤ (pointSection X t).left ⁻¹ᵁ V k := by
    rw [hV]
    exact le_preimage_pointSection t (U k)
  obtain ⟨act, hact⟩ : ∃ act : ∀ k, (𝟙_ (Over S) ⟶ G) → Γ(E, U k) →+ Γ(E, U k),
      ∀ k t, act k t = actionAtPoint φ.hom (hU k) t := ⟨_, fun _ _ => rfl⟩
  simp only [← hact]
  refine cocycleLaw_iff hS hG hUa hcov hσ hV pairSection_smul ht fun k t => ?_
  rw [hact]
  exact actionAtPoint_eq (hU k) (hV k) (hσ k).le t (ht k t)

end ComplementaryLemmas
