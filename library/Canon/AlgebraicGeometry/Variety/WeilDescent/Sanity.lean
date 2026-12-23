import Canon.AlgebraicGeometry.Variety.WeilDescent

universe u u'

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {Ω : Type u} [Field Ω]

section Continuity

variable {k : Type u'} [Field k] [Algebra k Ω]

/-- The action defined by an `L`-structure is continuous: if `L ⊆ Ω` is finitely generated over
`k`, `V = V₀ ×_L Ω` for an `L`-scheme `V₀`, and `σ ∈ Aut(Ω/L)` acts on `V(Ω)` by conjugating the
`V₀`-coordinate (`σ · (x, 𝟙) = (Spec σ ≫ x, 𝟙)`), then the action is continuous.

Catalogue: nt-def-continuous-action-of-aut-k-on-v-weil-descent-continuity-cond. -/
theorem isContinuousAutAction_of_model (L : IntermediateField k Ω) (hL : L.FG) {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ Spec (CommRingCat.of L))
    (ρ : (Ω ≃ₐ[k] Ω) →* Equiv.Perm {P : Spec (.of Ω) ⟶
      pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) // P ≫ pullback.snd _ _ = 𝟙 _})
    (hρ : ∀ (σ : Ω ≃ₐ[L] Ω) P, (ρ (σ.restrictScalars k) P).1 ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P.1 ≫ pullback.fst _ _) :
    IsContinuousAutAction k
      (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap L Ω)))) ρ := by
  refine ⟨L, hL, ⟨X₀, f₀, Iso.refl _⟩, fun σ P hP => ?_⟩
  dsimp only
  apply pullback.hom_ext
  · rw [hρ]
    simp only [Iso.refl_hom, Over.id_left, Over.mk_left, Category.comp_id, pullback.lift_fst]
  · rw [(ρ _ _).2]
    simp only [Over.mk_left, Iso.refl_hom, Over.id_left, Category.comp_id, pullback.lift_snd]

/-- Degenerate case, a point: every action of `Aut(Ω/k)` on the one-point set `(Spec Ω)(Ω)` is
continuous, witnessed by `L = k` and the model `Spec k`.

Catalogue: nt-def-continuous-action-of-aut-k-on-v-weil-descent-continuity-cond. -/
theorem isContinuousAutAction_spec
    (ρ : (Ω ≃ₐ[k] Ω) →* Equiv.Perm {P : Spec (.of Ω) ⟶ Spec (.of Ω) // P ≫ 𝟙 _ = 𝟙 _}) :
    IsContinuousAutAction k (𝟙 (Spec (.of Ω))) ρ := by
  have key (Q : {P : Spec (.of Ω) ⟶ Spec (.of Ω) // P ≫ 𝟙 _ = 𝟙 _}) : Q.1 = 𝟙 _ := by
    simpa using Q.2
  refine ⟨⊥, IntermediateField.fg_bot, ⟨Spec (CommRingCat.of (⊥ : IntermediateField k Ω)), 𝟙 _,
    Over.isoMk (asIso (pullback.snd (𝟙 _) _))
      (by simp only [Over.mk_left, asIso_hom, Over.mk_hom, Category.comp_id])⟩,
    fun σ P hP => ?_⟩
  dsimp only
  rw [key]
  simp only [Over.mk_left, Over.isoMk_hom_left, asIso_hom, pullback.lift_snd]

end Continuity

namespace WeilDescentDatum

section BaseChange

variable {k : Type u} [Field k] [Algebra k Ω] {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k))

/-- A scheme defined over `k` has descent data: for `V = X₀ ×_k Ω` the canonical isomorphisms
`^σV = X₀ ×_k Ω ×_{Ω,σ} Ω ≅ X₀ ×_k Ω` form descent data, and the action they define on `V(Ω)` is
conjugation of the `X₀`-coordinate, `σ · (x, 𝟙) = (Spec σ ≫ x, 𝟙)`.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
theorem exists_pullback_pointAction :
    ∃ D : WeilDescentDatum k (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))),
      ∀ σ P, (D.pointAction σ P).1 ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ P.1 ≫ pullback.fst _ _ := by
  have h (σ : Ω ≃ₐ[k] Ω) : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun x => σ.commutes x)
  refine ⟨{ iso := fun σ => pullbackLeftPullbackSndIso f₀ _ _ ≪≫ pullback.congrHom rfl (h σ)
            iso_hom_comp := fun σ => by
              simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc,
                pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]
            cocycle := fun σ τ => by
              apply pullback.hom_ext
              · simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc,
                  pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
                  pullback.lift_fst_assoc, conjugateMulHom]
              · simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc,
                  pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd,
                  conjugateMulHom] }, fun σ P => ?_⟩
  simp only [pointAction, Iso.trans_hom, pullback.congrHom_hom, Category.assoc,
    pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst,
    pullback.lift_fst_assoc]

/-- The canonical descent datum on `V = X₀ ×_k Ω` for a `k`-scheme `f₀ : X₀ ⟶ Spec k`:
`f_σ : ^σV = X₀ ×_k Ω ×_{Ω,σ} Ω ≅ X₀ ×_k Ω`, `((x, ω'), ω) ↦ (x, ω)`.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
noncomputable def baseChange :
    WeilDescentDatum k (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) where
  iso σ := pullbackLeftPullbackSndIso f₀ _ _ ≪≫ pullback.congrHom rfl (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun x => σ.commutes x))
  iso_hom_comp σ := by
    simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc, pullback.lift_snd,
      Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]
  cocycle σ τ := by
    apply pullback.hom_ext
    · simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc, pullback.lift_fst,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_fst, pullback.lift_fst_assoc,
        conjugateMulHom]
    · simp only [Iso.trans_hom, pullback.congrHom_hom, Category.assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd, conjugateMulHom]

end BaseChange

variable {k : Type u'} [Field k] [Algebra k Ω] {V : Scheme.{u}} {f : V ⟶ Spec (.of Ω)}

/-- Descent data define an action: `(στ) · P = σ · (τ · P)` for the action `σ · P = f_σ(^σP)`
on `V(Ω)` (the converse half of Remark 14.2(b), composition law).

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
theorem pointAction_mul (D : WeilDescentDatum k f) (σ τ : Ω ≃ₐ[k] Ω)
    (P : {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _}) :
    D.pointAction (σ * τ) P = D.pointAction σ (D.pointAction τ P) := by
  obtain ⟨P, hP⟩ := P
  apply Subtype.ext
  simp only [pointAction]
  let Pτ : Spec (.of Ω) ⟶ pullback f (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))) :=
    pullback.lift (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω)) ≫ P) (𝟙 _)
      (by rw [Category.assoc, hP, Category.comp_id, Category.id_comp])
  let Q : Spec (.of Ω) ⟶ pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))))
      (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) :=
    pullback.lift (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Pτ) (𝟙 _)
      (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp])
  have key (R : Spec (.of Ω) ⟶ _) (R' : Spec (.of Ω) ⟶ _) (hR : R = Q ≫ conjugateMulHom f σ τ)
      (hR' : R' = Q ≫ pullback.map (pullback.snd f (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))))
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) f
        (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (D.iso τ).hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, D.iso_hom_comp]) (by simp)) :
      R ≫ (D.iso (σ * τ)).hom = R' ≫ (D.iso σ).hom := by
    rw [hR, hR', Category.assoc, Category.assoc, D.cocycle]
  refine key _ _ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Q, Pτ, conjugateMulHom, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    · simp only [Q, conjugateMulHom, Category.assoc, pullback.lift_snd]
  · apply pullback.hom_ext
    · simp only [Q, Pτ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [Q, Category.assoc, Category.comp_id, pullback.lift_snd]

/-- Each `σ` acts injectively on `V(Ω)`: the `f_σ` are isomorphisms, not merely morphisms.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
theorem pointAction_injective (D : WeilDescentDatum k f) (σ : Ω ≃ₐ[k] Ω) :
    Function.Injective (D.pointAction σ) := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
  apply Subtype.ext
  have h' := congrArg (fun R => R.1 ≫ (D.iso σ).inv ≫ pullback.fst _ _) h
  simp only [pointAction, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst] at h'
  have hinv : Spec.map (CommRingCat.ofHom ((σ⁻¹ : Ω ≃ₐ[k] Ω) : Ω →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact σ.symm_apply_apply x
  change P = Q
  rw [← Category.id_comp P, ← Category.id_comp Q, ← hinv, Category.assoc, Category.assoc, h']

/-- Degenerate case `σ = 1`: no normalisation `f_1 = id` is imposed, and the cocycle condition
forces `f_1 : ^1V ≅ V` to be the canonical identification, the first projection.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
theorem iso_one_hom (D : WeilDescentDatum k f) :
    (D.iso 1).hom = pullback.fst f (Spec.map (CommRingCat.ofHom ((1 : Ω ≃ₐ[k] Ω) : Ω →+* Ω))) := by
  have hS : Spec.map (CommRingCat.ofHom ((1 : Ω ≃ₐ[k] Ω) : Ω →+* Ω)) = 𝟙 _ := by
    rw [← Spec.map_id]; rfl
  have : IsIso (Spec.map (CommRingCat.ofHom ((1 : Ω ≃ₐ[k] Ω) : Ω →+* Ω))) := by
    rw [hS]; infer_instance
  have h2 := (cancel_mono (D.iso 1).hom).1 (D.cocycle 1 1)
  have h3 := congrArg (· ≫ pullback.fst _ _) h2
  simp only [pullback.lift_fst, pullback.map] at h3
  exact (cancel_epi (pullback.fst _ _)).1 (h3.trans (pullback.lift_fst _ _ _))

/-- Degenerate case `σ = 1`: the identity of `Aut(Ω/k)` acts trivially on `V(Ω)`, i.e. the
identity half of the action axioms for `pointAction`.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
theorem pointAction_one (D : WeilDescentDatum k f) (P : {P : Spec (.of Ω) ⟶ V // P ≫ f = 𝟙 _}) :
    D.pointAction 1 P = P := by
  have hS : Spec.map (CommRingCat.ofHom ((1 : Ω ≃ₐ[k] Ω) : Ω →+* Ω)) = 𝟙 _ := by
    rw [← Spec.map_id]; rfl
  apply Subtype.ext
  simp only [pointAction, iso_one_hom, pullback.lift_fst, hS, Category.id_comp]

/-- Degenerate case, a point: on `V = Spec Ω` a descent datum is unique, its isomorphisms
`f_σ : ^σV ≅ V` being the second projections.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
theorem iso_hom_eq_snd_of_spec (D : WeilDescentDatum k (𝟙 (Spec (.of Ω)))) (σ : Ω ≃ₐ[k] Ω) :
    (D.iso σ).hom = pullback.snd _ _ := by
  simpa only [Category.comp_id] using D.iso_hom_comp σ

/-- The affine line `𝔸¹ = 𝔸¹_ℚ ×_ℚ ℚ^al = Spec ℚ^al[X]`, defined over `ℚ`, with its canonical
descent data relative to `Aut(ℚ^al/ℚ)`: `f_σ : ^σ𝔸¹ ≅ 𝔸¹`, under which `σ` acts on
`𝔸¹(ℚ^al) = ℚ^al` by `a ↦ σ(a)` — the descent data of a variety defined over `k` (Milne,
Introduction to Shimura varieties, Remark 14.2(b)), in the source's setting `Ω` algebraically
closed of characteristic zero.

Catalogue: nt-def-descent-data-galois-descent-cocycle. -/
noncomputable def affineLine :
    WeilDescentDatum ℚ (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AlgebraicClosure ℚ))))) :=
  baseChange _

end WeilDescentDatum

end AlgebraicGeometry.Scheme
