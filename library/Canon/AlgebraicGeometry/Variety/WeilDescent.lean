import Canon.AlgebraicGeometry.Variety.Descent

universe u u'

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {Ω : Type u} [Field Ω] {V : Scheme.{u}}

/-- An action `σ ↦ (P ↦ σ · P)` of `A = Aut(Ω/k)` on the points `V(Ω)` of an `Ω`-scheme
`f : V ⟶ Spec Ω` is continuous if there are a subfield `L ⊆ Ω` containing `k` and finitely
generated over `k`, and a model `(V₀, ϕ)` of `V` over `L`, such that `ϕ(σP) = σ · ϕ(P)` for all
`P ∈ V₀(Ω)` and all `σ ∈ Aut(Ω/L)`: on `Aut(Ω/L)` the action is the one defined by the
`L`-structure `V₀`.

See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), Definition 14.3.
See more: Milne, Introduction to Shimura varieties, Definition 14.3.
Catalogue: nt-def-continuous-action-of-aut-k-on-v-weil-descent-continuity-cond. -/
def IsContinuousAutAction (k : Type u') [Field k] [Algebra k Ω] (f : V ⟶ Spec (.of Ω))
    (ρ : (Ω ≃ₐ[k] Ω) →* Equiv.Perm {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _}) : Prop :=
  ∃ (L : IntermediateField k Ω) (_ : L.FG) (M : Scheme.Model L f),
    ∀ (σ : Ω ≃ₐ[L] Ω) (P : Spec (.of Ω) ⟶ M.X₀)
      (hP : P ≫ M.f₀ = Spec.map (CommRingCat.ofHom (algebraMap L Ω))),
      (ρ (σ.restrictScalars k)
          ⟨pullback.lift P (𝟙 _) (by rw [hP, Category.id_comp]) ≫ M.iso.hom.left,
            by rw [Category.assoc, show M.iso.hom.left ≫ f = pullback.snd _ _ from
              Over.w M.iso.hom, pullback.lift_snd]⟩).1 =
        pullback.lift (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P) (𝟙 _)
            (by
              rw [Category.assoc, hP, Category.id_comp, ← Spec.map_comp,
                ← CommRingCat.ofHom_comp]
              exact congrArg (fun g => Spec.map (CommRingCat.ofHom g))
                (RingHom.ext fun x => σ.commutes x)) ≫
          M.iso.hom.left

variable {k : Type u'} [Field k] [Algebra k Ω]

/-- The canonical identification `^σ(^τV) ⟶ ^{στ}V`, `((x, ω'), ω) ↦ (x, ω)`, of the iterated
conjugate of an `Ω`-scheme `f : V ⟶ Spec Ω` with its conjugate by `στ`.

See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), Remark 14.2(b).
See more: Milne, Introduction to Shimura varieties, Remark 14.2(b).
Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
noncomputable def conjugateMulHom (f : V ⟶ Spec (.of Ω)) (σ τ : Ω ≃ₐ[k] Ω) :
    pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))))
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom ((σ * τ : Ω ≃ₐ[k] Ω) : Ω →+* Ω))) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl)

/-- Descent data for an `Ω`-scheme `f : V ⟶ Spec Ω` relative to `A = Aut(Ω/k)`: isomorphisms of
`Ω`-schemes `f_σ : ^σV ≅ V`, one for each `σ ∈ A`, satisfying the cocycle condition
`f_σ ∘ σ(f_τ) = f_{στ}` on `^σ(^τV) = ^{στ}V`. Here `σ(f_τ) : ^σ(^τV) ⟶ ^σV` is the base change
of `f_τ` along `Spec σ`. The family attached to a regular action is descent data, and conversely
descent data define an action (`WeilDescentDatum.pointAction`) satisfying the regularity
condition.

See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), Remark 14.2(b).
See more: Milne, Introduction to Shimura varieties, Remark 14.2(b).
Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
structure WeilDescentDatum (k : Type u') [Field k] [Algebra k Ω] (f : V ⟶ Spec (.of Ω)) where
  /-- The isomorphism `f_σ : ^σV ≅ V`. -/
  iso (σ : Ω ≃ₐ[k] Ω) : pullback f (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) ≅ V
  iso_hom_comp (σ : Ω ≃ₐ[k] Ω) : (iso σ).hom ≫ f = pullback.snd _ _
  cocycle (σ τ : Ω ≃ₐ[k] Ω) :
    pullback.map (pullback.snd f (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))))
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) f
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (iso τ).hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, iso_hom_comp]) (by rw [Category.comp_id, Category.id_comp]) ≫
        (iso σ).hom =
      conjugateMulHom f σ τ ≫ (iso (σ * τ)).hom

namespace WeilDescentDatum

variable {f : V ⟶ Spec (.of Ω)}

/-- The action on `V(Ω)` defined by descent data `(f_σ)`: `σ · P = f_σ(^σP)`, where
`^σP = (Spec σ ≫ P, 𝟙) ∈ (^σV)(Ω)`.

See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), Remark 14.2(b).
See more: Milne, Introduction to Shimura varieties, Remark 14.2(b).
Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
noncomputable def pointAction (D : WeilDescentDatum k f) (σ : Ω ≃ₐ[k] Ω)
    (P : {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _}) : {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _} :=
  ⟨pullback.lift (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P.1) (𝟙 _)
      (by rw [Category.assoc, P.2, Category.comp_id, Category.id_comp]) ≫ (D.iso σ).hom,
    by rw [Category.assoc, D.iso_hom_comp, pullback.lift_snd]⟩

end WeilDescentDatum

end AlgebraicGeometry.Scheme
