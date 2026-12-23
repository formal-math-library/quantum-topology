import Canon.AlgebraicGeometry.Descent.Quasicoherent
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

namespace Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
/-- The canonical descent datum of `M^~` along the identity of `Spec R` is quasi-coherent. -/
theorem isQuasicoherentDescentDatum_ofObj_tilde {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    IsQuasicoherentDescentDatum (f := 𝟙 (Spec R))
      (Pseudofunctor.DescentData.ofObj (tilde M)) := by
  unfold IsQuasicoherentDescentDatum
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((Scheme.Modules.pullbackId (Spec R)).app (tilde M)).symm
    (inferInstanceAs (tilde M).IsQuasicoherent)

set_option backward.isDefEq.respectTransparency false in
/-- Quasi-coherence of a descent datum is invariant under isomorphism of descent data. -/
theorem IsQuasicoherentDescentDatum.of_iso {X Y : Scheme.{u}} {f : X ⟶ Y}
    {D D' : (pseudofunctor.comp Bicategory.Adj.forget₁).DescentData (fun _ : Unit ↦ f)}
    (e : D ≅ D') (h : IsQuasicoherentDescentDatum D) : IsQuasicoherentDescentDatum D' :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    { hom := e.hom.hom ()
      inv := e.inv.hom ()
      hom_inv_id := congrArg (fun φ ↦ Pseudofunctor.DescentData.Hom.hom φ ()) e.hom_inv_id
      inv_hom_id := congrArg (fun φ ↦ Pseudofunctor.DescentData.Hom.hom φ ()) e.inv_hom_id } h

end Scheme.Modules

namespace Scheme.OverDescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X' : Over S'}

set_option backward.isDefEq.respectTransparency false in
/-- Base change of `g^*φ` along `k : T' → T` is `(k ≫ g)^*φ`. -/
theorem lift_comp_pullHom {T T' : Scheme.{u}}
    (φ : (Over.pullback (pullback.fst p p)).obj X' ⟶ (Over.pullback (pullback.snd p p)).obj X')
    (g : T ⟶ pullback p p) (k : T' ⟶ T) (g' : T' ⟶ pullback p p) (hg : k ≫ g = g')
    (q₁ q₂ : T ⟶ S') (hq₁ : g ≫ pullback.fst p p = q₁) (hq₂ : g ≫ pullback.snd p p = q₂)
    (r₁ r₂ : T' ⟶ S') (hr₁ : g' ≫ pullback.fst p p = r₁) (hr₂ : g' ≫ pullback.snd p p = r₂)
    (hk₁ : k ≫ q₁ = r₁) (hk₂ : k ≫ q₂ = r₂) :
    pullback.lift (pullback.fst X'.hom r₁) (pullback.snd X'.hom r₁ ≫ k)
        (by rw [pullback.condition, Category.assoc, hk₁]) ≫ pullHom p φ g q₁ q₂ hq₁ hq₂ =
      pullHom p φ g' r₁ r₂ hr₁ hr₂ ≫ pullback.lift (pullback.fst X'.hom r₂)
        (pullback.snd X'.hom r₂ ≫ k) (by rw [pullback.condition, Category.assoc, hk₂]) := by
  subst hg
  have e : pullback.lift (pullback.fst X'.hom r₁) (pullback.snd X'.hom r₁ ≫ k)
        (by rw [pullback.condition, Category.assoc, hk₁]) ≫
      pullback.lift (pullback.fst X'.hom q₁) (pullback.snd X'.hom q₁ ≫ g)
        (by rw [pullback.condition, Category.assoc, hq₁]) =
      pullback.lift (pullback.fst X'.hom r₁) (pullback.snd X'.hom r₁ ≫ k ≫ g)
        (by rw [pullback.condition, Category.assoc, Category.assoc, hq₁, hk₁]) := by
    apply pullback.hom_ext <;> simp
  apply pullback.hom_ext
  · simp only [pullHom, Category.assoc, pullback.lift_fst, reassoc_of% e]
  · simp [pullHom]

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle condition forces the restriction `Δ^*φ` of a descent datum to the diagonal
`Δ : S' → S' ×_S S'` to be idempotent. -/
theorem pullHom_diagonal_idem (D : OverDescentDatum p X') :
    pullHom p D.iso.hom (pullback.diagonal p) (𝟙 S') (𝟙 S') (pullback.diagonal_fst p)
        (pullback.diagonal_snd p) ≫
      pullHom p D.iso.hom (pullback.diagonal p) (𝟙 S') (𝟙 S') (pullback.diagonal_fst p)
        (pullback.diagonal_snd p) =
    pullHom p D.iso.hom (pullback.diagonal p) (𝟙 S') (𝟙 S') (pullback.diagonal_fst p)
      (pullback.diagonal_snd p) := by
  let δ : S' ⟶ pullback (pullback.snd p p) (pullback.fst p p) :=
    pullback.lift (pullback.diagonal p) (pullback.diagonal p) (by simp)
  have h₁ : δ ≫ pr₀₁ p = pullback.diagonal p := pullback.lift_fst _ _ _
  have h₂ : δ ≫ pr₁₂ p = pullback.diagonal p := pullback.lift_snd _ _ _
  have h₃ : δ ≫ pr₀₂ p = pullback.diagonal p := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, h₁]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, h₂]
  have a₀ : δ ≫ pr₀₁ p ≫ pullback.fst p p = 𝟙 S' := by
    rw [← Category.assoc, h₁, pullback.diagonal_fst]
  have a₁ : δ ≫ pr₀₁ p ≫ pullback.snd p p = 𝟙 S' := by
    rw [← Category.assoc, h₁, pullback.diagonal_snd]
  have a₂ : δ ≫ pr₁₂ p ≫ pullback.snd p p = 𝟙 S' := by
    rw [← Category.assoc, h₂, pullback.diagonal_snd]
  have n₁ := lift_comp_pullHom D.iso.hom (pr₀₁ p) δ _ h₁ _ _ rfl rfl (𝟙 S') (𝟙 S')
    (pullback.diagonal_fst p) (pullback.diagonal_snd p) a₀ a₁
  have n₂ := lift_comp_pullHom D.iso.hom (pr₁₂ p) δ _ h₂ (pr₀₁ p ≫ pullback.snd p p) _
    (pullback.condition (f := pullback.snd p p) (g := pullback.fst p p)).symm rfl (𝟙 S') (𝟙 S')
    (pullback.diagonal_fst p) (pullback.diagonal_snd p) a₁ a₂
  have n₃ := lift_comp_pullHom D.iso.hom (pr₀₂ p) δ _ h₃ (pr₀₁ p ≫ pullback.fst p p)
    (pr₁₂ p ≫ pullback.snd p p) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (𝟙 S') (𝟙 S')
    (pullback.diagonal_fst p) (pullback.diagonal_snd p) a₀ a₂
  rw [← D.cocycle, reassoc_of% n₁, n₂] at n₃
  apply pullback.hom_ext
  · have h := congrArg (· ≫ pullback.fst X'.hom (pr₁₂ p ≫ pullback.snd p p)) n₃
    simpa only [Category.assoc, pullback.lift_fst] using h
  · simp [pullHom]

set_option backward.isDefEq.respectTransparency false in
/-- Poonen: `p^*X` carries the canonical descent datum `φ_X`, i.e. `φ_X` satisfies the cocycle
condition. -/
theorem exists_canonical (X : Over S) :
    ∃ D : OverDescentDatum p ((Over.pullback p).obj X), D.iso = canonicalIso X := by
  refine ⟨⟨canonicalIso X, ?_⟩, rfl⟩
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [pullHom, canonicalIso]
  · simp [pullHom]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical descent datum `(p^*X, φ_X)` is effective, descending to `X`. -/
theorem isEffective_of_iso_eq_canonicalIso (X : Over S)
    (D : OverDescentDatum p ((Over.pullback p).obj X)) (hD : D.iso = canonicalIso X) :
    D.IsEffective :=
  ⟨⟨X, Iso.refl _, by simp [hD]⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- An effectivity witness `(X, α)` determines `φ`: `φ = (p₁^*α)⁻¹ ≫ φ_X ≫ p₂^*α`. -/
theorem Effectivity.iso_hom_eq {D : OverDescentDatum p X'} (e : D.Effectivity) :
    D.iso.hom = (Over.pullback (pullback.fst p p)).map e.iso.inv ≫ (canonicalIso e.base).hom ≫
      (Over.pullback (pullback.snd p p)).map e.iso.hom :=
  (Iso.eq_inv_comp ((Over.pullback (pullback.fst p p)).mapIso e.iso)).2 e.comm

set_option backward.isDefEq.respectTransparency false in
/-- `g^*(-)` is natural in `X'`. If `β : Y → X'` carries `φ` to `φ'`, i.e.
`p₁^*β ≫ φ' = φ ≫ p₂^*β`, then `q₁^*β ≫ g^*φ' = g^*φ ≫ q₂^*β`. -/
theorem map_comp_pullHom {Y : Over S'} {T : Scheme.{u}} (β : Y ⟶ X')
    (φ : (Over.pullback (pullback.fst p p)).obj Y ⟶ (Over.pullback (pullback.snd p p)).obj Y)
    (φ' : (Over.pullback (pullback.fst p p)).obj X' ⟶ (Over.pullback (pullback.snd p p)).obj X')
    (h : (Over.pullback (pullback.fst p p)).map β ≫ φ' =
      φ ≫ (Over.pullback (pullback.snd p p)).map β)
    (g : T ⟶ pullback p p) (q₁ q₂ : T ⟶ S') (hq₁ : g ≫ pullback.fst p p = q₁)
    (hq₂ : g ≫ pullback.snd p p = q₂) :
    pullback.map Y.hom q₁ X'.hom q₁ β.left (𝟙 T) (𝟙 S') (by simp) (by simp) ≫
        pullHom p φ' g q₁ q₂ hq₁ hq₂ =
      pullHom p φ g q₁ q₂ hq₁ hq₂ ≫
        pullback.map Y.hom q₂ X'.hom q₂ β.left (𝟙 T) (𝟙 S') (by simp) (by simp) := by
  have hl := congrArg (fun k ↦ k.left ≫ pullback.fst X'.hom (pullback.snd p p)) h
  simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst] at hl
  apply pullback.hom_ext
  · simp only [pullHom, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [← hl, ← Category.assoc, ← Category.assoc (pullback.lift _ _ _)]
    congr 1
    apply pullback.hom_ext <;> simp
  · simp [pullHom]

set_option backward.isDefEq.respectTransparency false in
/-- Transport: for an `S`-scheme `X` and an `S'`-isomorphism `α : p^*X ≅ X'`, the conjugate
`(p₁^*α)⁻¹ ≫ φ_X ≫ p₂^*α` of the canonical datum satisfies the cocycle condition, so it is a
descent datum on `X'`, and it is effective with witness `(X, α)`. -/
theorem exists_effectivity_conj_canonicalIso (X : Over S) (α : (Over.pullback p).obj X ≅ X') :
    ∃ (D : OverDescentDatum p X') (e : D.Effectivity),
      D.iso = (Over.pullback (pullback.fst p p)).mapIso α.symm ≪≫ canonicalIso X ≪≫
        (Over.pullback (pullback.snd p p)).mapIso α ∧
      (⟨e.base, e.iso⟩ : Σ B : Over S, (Over.pullback p).obj B ≅ X') = ⟨X, α⟩ := by
  obtain ⟨D₀, hD₀⟩ := exists_canonical (p := p) X
  have h₀ := D₀.cocycle
  rw [hD₀] at h₀
  let ψ := (Over.pullback (pullback.fst p p)).mapIso α.symm ≪≫ canonicalIso X ≪≫
    (Over.pullback (pullback.snd p p)).mapIso α
  have hcomm : (Over.pullback (pullback.fst p p)).map α.hom ≫ ψ.hom =
      (canonicalIso X).hom ≫ (Over.pullback (pullback.snd p p)).map α.hom := by
    simp [ψ, ← Functor.map_comp_assoc]
  refine ⟨⟨ψ, ?_⟩, ⟨X, α, hcomm⟩, rfl, rfl⟩
  rw [← cancel_epi (pullback.map ((Over.pullback p).obj X).hom (pr₀₁ p ≫ pullback.fst p p) X'.hom
    (pr₀₁ p ≫ pullback.fst p p) α.hom.left (𝟙 _) (𝟙 S') (by simp) (by simp))]
  rw [reassoc_of% map_comp_pullHom α.hom _ ψ.hom hcomm,
    map_comp_pullHom α.hom _ ψ.hom hcomm, map_comp_pullHom α.hom _ ψ.hom hcomm,
    reassoc_of% h₀]

set_option backward.isDefEq.respectTransparency false in
/-- `U'` is stable under `φ` iff it is stable under `φ⁻¹`: `φ` restricts to an isomorphism. -/
theorem isStable_iff_inv (D : OverDescentDatum p X') (U : X'.left.Opens) :
    D.IsStable U ↔ D.iso.inv.left ⁻¹ᵁ pullback.fst X'.hom (pullback.fst p p) ⁻¹ᵁ U =
      pullback.fst X'.hom (pullback.snd p p) ⁻¹ᵁ U := by
  unfold IsStable
  constructor
  · intro h
    rw [← h, ← Scheme.Hom.comp_preimage D.iso.inv.left D.iso.hom.left, ← Over.comp_left,
      Iso.inv_hom_id, Over.id_left, Scheme.Hom.id_preimage]
  · intro h
    rw [← h, ← Scheme.Hom.comp_preimage D.iso.hom.left D.iso.inv.left, ← Over.comp_left,
      Iso.hom_inv_id, Over.id_left, Scheme.Hom.id_preimage]

set_option backward.isDefEq.respectTransparency false in
/-- The preimage in `p^*X` of an open `V ⊆ X` is stable under the canonical datum `φ_X`. -/
theorem isStable_preimage_of_iso_eq_canonicalIso (X : Over S)
    (D : OverDescentDatum p ((Over.pullback p).obj X)) (hD : D.iso = canonicalIso X)
    (V : X.left.Opens) : D.IsStable (pullback.fst X.hom p ⁻¹ᵁ V) := by
  have key : (canonicalIso X).hom.left ≫ pullback.fst (pullback.snd X.hom p) (pullback.snd p p) ≫
      pullback.fst X.hom p = pullback.fst (pullback.snd X.hom p) (pullback.fst p p) ≫
      pullback.fst X.hom p := by
    simp [canonicalIso]
  unfold IsStable
  rw [hD]
  exact congrArg (fun g ↦ g ⁻¹ᵁ V) key

end Scheme.OverDescentDatum

end AlgebraicGeometry

namespace DescentSanity

open AlgebraicGeometry AlgebraicGeometry.Scheme

/-- The cover `p : Spec ℤ[i] → Spec ℤ`, finite flat, hence fpqc. -/
noncomputable abbrev gaussianCover :
    Spec (CommRingCat.of GaussianInt) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ GaussianInt))

/-- The affine line `𝔸¹_ℤ = Spec ℤ[t]` as a `Spec ℤ`-scheme. -/
noncomputable abbrev affineLineInt : Over (Spec (CommRingCat.of ℤ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical descent datum `φ_X` on `𝔸¹_{ℤ[i]} = p^*𝔸¹_ℤ` along `p : Spec ℤ[i] → Spec ℤ`.
This is a standard example. -/
noncomputable def gaussianLineDatum :
    OverDescentDatum gaussianCover ((Over.pullback gaussianCover).obj affineLineInt) where
  iso := OverDescentDatum.canonicalIso affineLineInt
  cocycle := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [OverDescentDatum.pullHom, OverDescentDatum.canonicalIso]
    · simp [OverDescentDatum.pullHom]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical descent datum on `𝔸¹_{ℤ[i]}` is effective: it descends to `𝔸¹_ℤ` via `α = id`.
This is a standard example. -/
noncomputable def gaussianLineEffectivity : gaussianLineDatum.Effectivity where
  base := affineLineInt
  iso := Iso.refl _
  comm := by simp [gaussianLineDatum]

end DescentSanity

namespace AlgebraicGeometry.Scheme.OverDescentDatum

variable {S S' : Scheme.{u}} {p : S' ⟶ S}

/-- Poonen (fpqc `p`); here every `p`: `φ_X` satisfies the cocycle condition on
`S' ×_S S' ×_S S'`. -/
theorem canonicalIso_cocycle (X : Over S) :
    pullHom p (canonicalIso X).hom (pr₀₁ p) (pr₀₁ p ≫ pullback.fst p p)
        (pr₀₁ p ≫ pullback.snd p p) rfl rfl ≫
      pullHom p (canonicalIso X).hom (pr₁₂ p) (pr₀₁ p ≫ pullback.snd p p)
        (pr₁₂ p ≫ pullback.snd p p)
        (pullback.condition (f := pullback.snd p p) (g := pullback.fst p p)).symm rfl =
    pullHom p (canonicalIso X).hom (pr₀₂ p) (pr₀₁ p ≫ pullback.fst p p)
      (pr₁₂ p ≫ pullback.snd p p) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) := by
  obtain ⟨D, hD⟩ := exists_canonical (p := p) X
  have h := D.cocycle
  rw [hD] at h
  exact h

/-- Poonen's canonical descent datum `(p^*X, φ_X)` on the base change `p^*X` of an `S`-scheme `X`,
for every `p`. -/
noncomputable def canonical (X : Over S) : OverDescentDatum p ((Over.pullback p).obj X) :=
  { iso := canonicalIso X
    cocycle := canonicalIso_cocycle X }

/-- The gluing isomorphism of the canonical datum is `φ_X`. -/
theorem canonical_iso (X : Over S) : (canonical (p := p) X).iso = canonicalIso X :=
  rfl

/-- The canonical descent datum `(p^*X, φ_X)` is effective, for every `p`. -/
theorem isEffective_canonical (X : Over S) : (canonical (p := p) X).IsEffective :=
  isEffective_of_iso_eq_canonicalIso X (canonical X) (canonical_iso X)

end AlgebraicGeometry.Scheme.OverDescentDatum

namespace DescentSanity

open AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Inside Poonen's domain: along the finite flat (so fpqc) cover `Spec ℤ[i] → Spec ℤ`, the
canonical datum on `𝔸¹_{ℤ[i]} = p^*𝔸¹_ℤ` is a descent datum and is effective. -/
theorem canonical_gaussianLine_isEffective :
    (OverDescentDatum.canonical
      (p := Spec.map (CommRingCat.ofHom (algebraMap ℤ GaussianInt)))
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))))).IsEffective :=
  OverDescentDatum.isEffective_canonical _

/-- Outside Poonen's domain: along the closed immersion `Spec 𝔽₂ → Spec ℤ` (not flat, as
`ℤ/2` is `ℤ`-torsion, hence not fpqc; not proved here), the canonical datum on
`𝔸¹_{𝔽₂} = p^*𝔸¹_ℤ` is still a descent datum, and it is effective.
`p` is a monomorphism, so `S' ×_S S' ≅ S'`: only totality is tested (not proved here).
Here `p` is a monomorphism, so `S' ×_S S' ≅ S'`: this statement tests totality off the fpqc domain,
not the cocycle. -/
theorem canonical_modTwoLine_isEffective :
    (OverDescentDatum.canonical
      (p := Spec.map (CommRingCat.ofHom (algebraMap ℤ (ZMod 2))))
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))))).IsEffective :=
  OverDescentDatum.isEffective_canonical _

end DescentSanity

