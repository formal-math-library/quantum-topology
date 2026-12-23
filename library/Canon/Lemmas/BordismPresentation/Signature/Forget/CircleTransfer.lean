/-
The classes of the circle read through other presentations of the same surfaces.
-/
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.ProductLines

/-!
# Change of presentation of the classes of the circle

An associator class and a unitor class stay such classes when the surfaces are carried to other
ones by isomorphisms which carry pieces to pieces, the reflections of the pants and of the disc to
those of their images, and product structures to product structures.

## Main results

* `BordismB.IsPiecewiseMap.transfer`, `BordismB.IsFibrewise.transfer`,
  `BordismB.IsLegExchange.transfer`, `BordismB.TwoBordism.Class.IsDehnTwist.transfer`.
* `BordismB.TwoBordism.Class.IsEquivariant.transfer`.
* `BordismB.TwoBordism.Class.IsAssociatorClass.transfer`,
  `BordismB.TwoBordism.Class.IsUnitorClass.transfer`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A map made of two maps, carried along bijections which respect the two pieces. -/
theorem IsPiecewiseMap.transfer {W₁ W₂ X W₁' W₂' X' : Type*} {j₁ : W₁ → X} {j₂ : W₂ → X}
    {j₁' : W₁' → X'} {j₂' : W₂' → X'} {R₁ : (W₁ → W₁) → Prop} {R₂ : (W₂ → W₂) → Prop}
    {R₁' : (W₁' → W₁') → Prop} {R₂' : (W₂' → W₂') → Prop} {τ : X → X}
    (h : IsPiecewiseMap j₁ j₂ R₁ R₂ τ) (e : X ≃ X') (e₁ : W₁ ≃ W₁') (e₂ : W₂ ≃ W₂')
    (h₁ : ∀ p, e (j₁ p) = j₁' (e₁ p)) (h₂ : ∀ p, e (j₂ p) = j₂' (e₂ p))
    (hR₁ : ∀ t, R₁ t → R₁' (e₁ ∘ t ∘ e₁.symm)) (hR₂ : ∀ t, R₂ t → R₂' (e₂ ∘ t ∘ e₂.symm)) :
    IsPiecewiseMap j₁' j₂' R₁' R₂' (e ∘ τ ∘ e.symm) := by
  obtain ⟨τ₁, τ₂, r₁, r₂, k₁, k₂⟩ := h
  refine ⟨_, _, hR₁ τ₁ r₁, hR₂ τ₂ r₂, fun p => ?_, fun p => ?_⟩
  · obtain ⟨q, rfl⟩ := e₁.surjective p
    simp [← h₁, k₁]
  · obtain ⟨q, rfl⟩ := e₂.surjective p
    simp [← h₂, k₂]

/-- The map equal to `σ`, carried along a bijection which carries `σ` to `σ'`, is equal to `σ'`. -/
theorem eq_transfer {W W' : Type*} (e : W ≃ W') {σ : W → W} {σ' : W' → W'}
    (h : ∀ p, e (σ p) = σ' (e p)) (t : W → W) (ht : t = σ) : e ∘ t ∘ e.symm = σ' :=
  funext fun p => by subst ht; simp [h]

/-- A map which preserves a product structure, carried along a diffeomorphism which respects the
orientations and the collars. -/
theorem IsFibrewise.transfer {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    {τ : S.carrier → S.carrier} (h : IsFibrewise τ) (p : CollarDiffeo S T)
    (hi : ∀ q, p (S.inCollar q) = T.inCollar q) (ho : ∀ q, p (S.outCollar q) = T.outCollar q) :
    IsFibrewise (p ∘ τ ∘ p.symm) := by
  obtain ⟨f, c, ρ, hc, hρc, hρi, hρd, hτ⟩ := h
  have hi' : ∀ q, p.symm (T.inCollar q) = S.inCollar q := fun q => by
    rw [← hi, p.symm_apply_apply]
  have ho' : ∀ q, p.symm (T.outCollar q) = S.outCollar q := fun q => by
    rw [← ho, p.symm_apply_apply]
  refine ⟨f, c.trans p.symm.toDiffeomorph.symm, ρ,
    hc.of_collars p.symm.toDiffeomorph p.symm.preserves hi' ho', hρc, hρi, hρd, fun u x => ?_⟩
  have e : p.symm.toDiffeomorph.symm = p.toDiffeomorph := Diffeomorph.ext fun z => by
    rw [← p.symm.toDiffeomorph.injective.eq_iff]
    exact (p.symm.toDiffeomorph.apply_symm_apply z).trans (p.symm_apply_apply z).symm
  rw [e]
  change p (τ (p.symm (p (c (u, x))))) = p (c (u, ρ x))
  rw [p.symm_apply_apply, hτ]

/-- An exchange of the legs carried along bijections of the pants and of their composite with the
lines which respect the models, the collar, the lines and the inclusion. -/
theorem IsLegExchange.transfer {L W X W' X' : Type*} {ι : W → ℂ}
    {collar : EuclideanHalfSpace 1 × L → W} {f : L → L} {c : Set.Icc (0 : ℝ) 1 × L → X}
    {j ψ : W → X} (h : IsLegExchange ι collar f c j ψ) {ι' : W' → ℂ}
    {collar' : EuclideanHalfSpace 1 × L → W'} {c' : Set.Icc (0 : ℝ) 1 × L → X'} {j' : W' → X'}
    (e : W ≃ W') (Φ : X ≃ X') (hι : ∀ p, ι' (e p) = ι p) (hcol : ∀ q, e (collar q) = collar' q)
    (hc : ∀ q, Φ (c q) = c' q) (hj : ∀ p, Φ (j p) = j' (e p)) :
    IsLegExchange ι' collar' f c' j' (Φ ∘ ψ ∘ e.symm) := by
  obtain ⟨b, hb, hoff, hleg⟩ := h
  refine ⟨b, hb, fun p q h1 h2 h3 => ?_, fun t x => ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    simp only [hι] at h1 h2 h3
    simp [hoff _ _ h1 h2 h3, hj]
  · rcases hleg t x with ⟨v, hv⟩ | ⟨t', ht⟩
    · exact Or.inl ⟨v, by simp [← hcol, hv, hc]⟩
    · exact Or.inr ⟨t', by simp [← hcol, ht, hj]⟩

namespace TwoBordism.Class

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' T T' : BordismB M N}

/-- An equivariant class carried along isomorphisms of its source and target. -/
theorem IsEquivariant.transfer {a : Class S T} {τ : S.carrier → S.carrier}
    {τ' : T.carrier → T.carrier} (h : a.IsEquivariant τ τ') (Φ : CollarDiffeo S S')
    (Ψ : CollarDiffeo T T') :
    (vcomp (ofDiffeo Φ.symm) (vcomp a (ofDiffeo Ψ))).IsEquivariant (Φ ∘ τ ∘ Φ.symm)
      (Ψ ∘ τ' ∘ Ψ.symm) := by
  obtain ⟨ψ, ha, hτ⟩ := h
  obtain ⟨P, hP, rfl⟩ := ha.exists_eq_ofDiffeo
  rw [vcomp_ofDiffeo, vcomp_ofDiffeo]
  exact ⟨_, isMappingCylinder_ofDiffeo _, fun x => by simp [hP, hτ]⟩

/-- The class of a Dehn twist carried along an isomorphism of the cylinders which respects the
collars. -/
theorem IsDehnTwist.transfer {M : ClosedOrientedManifold 1} {S T : BordismB M M} {a : Class S S}
    (h : a.IsDehnTwist) (p : CollarDiffeo S T) (hi : ∀ q, p (S.inCollar q) = T.inCollar q)
    (ho : ∀ q, p (S.outCollar q) = T.outCollar q) :
    (vcomp (ofDiffeo p.symm) (vcomp a (ofDiffeo p))).IsDehnTwist := by
  obtain ⟨ψ, ha, r, f, c, g, hr, hc, hg, g0, g1, hψ⟩ := h
  obtain ⟨P, hP, rfl⟩ := ha.exists_eq_ofDiffeo
  have hi' : ∀ q, p.symm (T.inCollar q) = S.inCollar q := fun q => by
    rw [← hi, p.symm_apply_apply]
  have ho' : ∀ q, p.symm (T.outCollar q) = S.outCollar q := fun q => by
    rw [← ho, p.symm_apply_apply]
  have e : p.symm.toDiffeomorph.symm = p.toDiffeomorph := Diffeomorph.ext fun z => by
    rw [← p.symm.toDiffeomorph.injective.eq_iff]
    exact (p.symm.toDiffeomorph.apply_symm_apply z).trans (p.symm_apply_apply z).symm
  rw [vcomp_ofDiffeo, vcomp_ofDiffeo]
  refine ⟨_, isMappingCylinder_ofDiffeo _, r, f, c.trans p.symm.toDiffeomorph.symm, g, hr,
    hc.of_collars p.symm.toDiffeomorph p.symm.preserves hi' ho', hg, g0, g1, fun u x => ?_⟩
  rw [e]
  change p (P (p.symm (p (c (u, x))))) = p (c (u, r (2 * Real.pi * g u) x))
  rw [p.symm_apply_apply, hP, hψ]

section Circle

variable {K K' K'' L L' L'' T₁ T₂ T₀ T₀' A A' U U' : ClosedOrientedManifold 1}
  {W : BordismB T₀ A} {W' : BordismB T₀' A'} {C : BordismB K K'} {C' : BordismB L L'}
  {σ : W.carrier → W.carrier} {σ' : W'.carrier → W'.carrier}

/-- An associator class carried along isomorphisms which respect the pieces. -/
theorem IsAssociatorClass.transfer {P : BordismB T₁ K''} {Q : BordismB T₂ K''}
    {R : BordismB T₁ T₂} {Y : BordismB T₂ A} {X Z : BordismB T₁ A}
    {P' : BordismB T₁ L''} {Q' : BordismB T₂ L''}
    {R' : BordismB T₁ T₂} {Y' : BordismB T₂ A} {X' Z' : BordismB T₁ A} {W' : BordismB T₀' A}
    {σ' : W'.carrier → W'.carrier} {a : Class X Z}
    {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    {il : W.carrier → P.carrier} {ir : C.carrier → P.carrier}
    {l₁ : R.carrier → Z.carrier} {l₂ : Y.carrier → Z.carrier}
    {k₁ : Q.carrier → Y.carrier} {k₂ : W.carrier → Y.carrier}
    {kl : C.carrier → Q.carrier} {kr : W.carrier → Q.carrier}
    {i₁' : P'.carrier → X'.carrier} {i₂' : W'.carrier → X'.carrier}
    {il' : W'.carrier → P'.carrier} {ir' : C'.carrier → P'.carrier}
    {l₁' : R'.carrier → Z'.carrier} {l₂' : Y'.carrier → Z'.carrier}
    {k₁' : Q'.carrier → Y'.carrier} {k₂' : W'.carrier → Y'.carrier}
    {kl' : C'.carrier → Q'.carrier} {kr' : W'.carrier → Q'.carrier}
    (h : a.IsAssociatorClass σ i₁ i₂ il ir l₁ l₂ k₁ k₂ kl kr)
    (Φ : CollarDiffeo X X') (Ψ : CollarDiffeo Z Z') (eW : W.carrier ≃ W'.carrier)
    (eC : C.carrier ≃ C'.carrier) (eP : P.carrier ≃ P'.carrier) (eQ : Q.carrier ≃ Q'.carrier)
    (eR : R.carrier ≃ R'.carrier) (eY : Y.carrier ≃ Y'.carrier)
    (hσ : ∀ p, eW (σ p) = σ' (eW p))
    (hC : ∀ t, IsFibrewise t → IsFibrewise (eC ∘ t ∘ eC.symm))
    (hR : ∀ t, IsFibrewise t → IsFibrewise (eR ∘ t ∘ eR.symm))
    (h₁ : ∀ p, Φ (i₁ p) = i₁' (eP p)) (h₂ : ∀ p, Φ (i₂ p) = i₂' (eW p))
    (hl : ∀ p, eP (il p) = il' (eW p)) (hr : ∀ p, eP (ir p) = ir' (eC p))
    (g₁ : ∀ p, Ψ (l₁ p) = l₁' (eR p)) (g₂ : ∀ p, Ψ (l₂ p) = l₂' (eY p))
    (f₁ : ∀ p, eY (k₁ p) = k₁' (eQ p)) (f₂ : ∀ p, eY (k₂ p) = k₂' (eW p))
    (fl : ∀ p, eQ (kl p) = kl' (eC p)) (fr : ∀ p, eQ (kr p) = kr' (eW p)) :
    (vcomp (ofDiffeo Φ.symm) (vcomp a (ofDiffeo Ψ))).IsAssociatorClass σ' i₁' i₂' il' ir'
      l₁' l₂' k₁' k₂' kl' kr' := by
  obtain ⟨τ, τ', ha, hτ, hτ'⟩ := h
  refine ⟨_, _, ha.transfer Φ Ψ, ?_, ?_⟩
  · exact hτ.transfer ⟨Φ, Φ.symm, Φ.symm_apply_apply, Φ.apply_symm_apply⟩ eP eW h₁ h₂
      (fun _ hs => hs.transfer eP eW eC hl hr (eq_transfer eW hσ) hC) (eq_transfer eW hσ)
  · exact hτ'.transfer ⟨Ψ, Ψ.symm, Ψ.symm_apply_apply, Ψ.apply_symm_apply⟩ eR eY g₁ g₂ hR
      fun _ hs => hs.transfer eY eQ eW f₁ f₂
        (fun _ hq => hq.transfer eQ eC eW fl fr hC (eq_transfer eW hσ)) (eq_transfer eW hσ)

/-- A unitor class carried along isomorphisms which respect the pieces. -/
theorem IsUnitorClass.transfer {D : BordismB U K'} {D' : BordismB U' L'}
    {C : BordismB K K'} {C' : BordismB L L'}
    {δ : D.carrier → D.carrier} {δ' : D'.carrier → D'.carrier}
    {P : BordismB T₁ K''} {P' : BordismB T₁ L''} {X X' R R' : BordismB T₁ A}
    {W' : BordismB T₀' A} {σ' : W'.carrier → W'.carrier} {a : Class X R}
    {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    {pd : D.carrier → P.carrier} {pc : C.carrier → P.carrier}
    {i₁' : P'.carrier → X'.carrier} {i₂' : W'.carrier → X'.carrier}
    {pd' : D'.carrier → P'.carrier} {pc' : C'.carrier → P'.carrier}
    (h : a.IsUnitorClass σ δ i₁ i₂ pd pc)
    (Φ : CollarDiffeo X X') (Ψ : CollarDiffeo R R') (eW : W.carrier ≃ W'.carrier)
    (eD : D.carrier ≃ D'.carrier) (eC : C.carrier ≃ C'.carrier) (eP : P.carrier ≃ P'.carrier)
    (hσ : ∀ p, eW (σ p) = σ' (eW p)) (hδ : ∀ p, eD (δ p) = δ' (eD p))
    (hC : ∀ t, IsFibrewise t → IsFibrewise (eC ∘ t ∘ eC.symm))
    (hR : ∀ t, IsFibrewise t → IsFibrewise (Ψ ∘ t ∘ Ψ.symm))
    (h₁ : ∀ p, Φ (i₁ p) = i₁' (eP p)) (h₂ : ∀ p, Φ (i₂ p) = i₂' (eW p))
    (hd : ∀ p, eP (pd p) = pd' (eD p)) (hc : ∀ p, eP (pc p) = pc' (eC p)) :
    (vcomp (ofDiffeo Φ.symm) (vcomp a (ofDiffeo Ψ))).IsUnitorClass σ' δ' i₁' i₂' pd' pc' := by
  obtain ⟨τ, τ', ha, hτ, hτ'⟩ := h
  refine ⟨_, _, ha.transfer Φ Ψ, ?_, hR _ hτ'⟩
  exact hτ.transfer ⟨Φ, Φ.symm, Φ.symm_apply_apply, Φ.apply_symm_apply⟩ eP eW h₁ h₂
    (fun _ hs => hs.transfer eP eD eC hd hc (eq_transfer eD hδ) hC) (eq_transfer eW hσ)

end Circle

end TwoBordism.Class

end BordismB
