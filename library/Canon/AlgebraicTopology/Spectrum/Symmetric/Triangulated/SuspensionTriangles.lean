import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated

open CategoryTheory CartesianMonoidalCategory

universe u

namespace SSet.SymmetricSpectrum

open Simplicial in
/-- `S¹ ∧ f : S¹ ∧ X → S¹ ∧ Y` for a morphism `f` of symmetric spectra, levelwise
`(x, s) ↦ (fₙ x, s)`.
See more: Schwede, Symmetric spectra, Example 3.6 (auxiliary; the printed notion is `S¹ ∧ −`).
Catalogue: ht-con-suspension-functor-on-the-stable-homotopy-category. -/
def suspensionHom {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    X.suspension ⟶ Y.suspension where
  app n := smashCubeMapLeft 1 (Hom.app f n) (Hom.base f n)
  base n := by
    ext k u
    exact congrArg (Quotient.mk _) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.base f n) k) u) rfl)
  act n γ := by
    ext k x
    induction x using Quotient.ind with | _ p => ?_
    exact congrArg (Quotient.mk _) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.act f n γ) k) p.1) rfl)
  σ n := by
    ext k ⟨x, t⟩
    induction x using Quotient.ind with | _ p => ?_
    exact congrArg (Quotient.mk _) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.σ f n) k)
        (@Prod.mk ((X.X n).obj k) ((Δ[1] : SSet.{u}).obj k) p.1 t)) rfl)

/-- The input for the suspension functor on `SHC`: the functor `S¹ ∧ −` on symmetric spectra,
equal on objects to `SSet.SymmetricSpectrum.suspension` and on morphisms to
`SSet.SymmetricSpectrum.suspensionHom` (up to the `eqToHom`s of that equality), which preserves
stable equivalences (Proposition I.4.29).
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 228, prose, before Proposition 2.2).
Catalogue: ht-con-suspension-functor-on-the-stable-homotopy-category. -/
structure SuspensionData where
  /-- The suspension `S¹ ∧ −`. -/
  susp : SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u}
  /-- On objects, `susp` is the suspension `S¹ ∧ X` of Example I.3.6. -/
  susp_obj (X : SSet.SymmetricSpectrum.{u}) : susp.obj X = X.suspension
  /-- On morphisms, `susp` is `S¹ ∧ f`, levelwise `(x, s) ↦ (fₙ x, s)`, transported along
  `susp_obj`. -/
  susp_map {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    susp.map f = eqToHom (susp_obj X) ≫ suspensionHom f ≫ eqToHom (susp_obj Y).symm
  /-- `S¹ ∧ −` preserves stable equivalences (Proposition I.4.29). -/
  isStableEquivalence_susp_map {A B : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B) :
    IsStableEquivalence f → IsStableEquivalence (susp.map f)

/-- The input for the desuspension functor on `SHC`: besides `S¹ ∧ −`, the induction functor `.`
(Example I.3.17), preserving stable equivalences (Proposition I.4.14), the natural stable
equivalence `λ̂_A : S¹ ∧ .A → A` (Proposition I.4.28) and the isomorphism `.(S¹ ∧ A) ≅ S¹ ∧ (.A)`.
See more: Schwede, Symmetric spectra, p. 229, prose (within the proof of Proposition 2.2).
Catalogue: ht-con-desuspension-functor-on-the-stable-homotopy-category. -/
structure DesuspensionData extends SuspensionData.{u} where
  /-- The induction functor `.`. -/
  ind : SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u}
  /-- `.` preserves stable equivalences (Proposition I.4.14). -/
  isStableEquivalence_ind_map {A B : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B) :
    IsStableEquivalence f → IsStableEquivalence (ind.map f)
  /-- The natural map `λ̂_A : S¹ ∧ .A → A`. -/
  lam : ind ⋙ susp ⟶ 𝟭 _
  /-- `λ̂_A` is a stable equivalence (Proposition I.4.28). -/
  isStableEquivalence_lam (A : SSet.SymmetricSpectrum.{u}) : IsStableEquivalence (lam.app A)
  /-- The natural isomorphism `.(S¹ ∧ A) ≅ S¹ ∧ (.A)`. -/
  indSuspIso : susp ⋙ ind ≅ ind ⋙ susp

/-- The input for connecting morphisms: besides `S¹ ∧ −`, the mapping cone `C(j)` (I.(2.8)) with
`i : B → C(j)` and `p : C(j) → S¹ ∧ A` exhibiting `S¹ ∧ A` as the cofibre `C(j)/B` of `i`, the
quotient `B/A` with `q : B → B/A`, the pushout of `j` along `A → ∗`, and the collapse
`0 ∪ q : C(j) → B/A` of `Δ[1] ∧ A`, with `(0 ∪ q) ∘ i = q`, a level, hence stable, equivalence when
`j` is a monomorphism.
See more: Schwede, Symmetric spectra, formula (2.3), p. 229, prose.
Catalogue: ht-con-connecting-morphism-of-a-cofiber-sequence. -/
structure CofiberData extends SuspensionData.{u} where
  /-- The mapping cone `C(j)`. -/
  cone : Arrow SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u}
  /-- The inclusion `i : B → C(j)`. -/
  coneIncl : Arrow.rightFunc ⟶ cone
  /-- The projection `p : C(j) → S¹ ∧ A`. -/
  coneProj : cone ⟶ Arrow.leftFunc ⋙ susp
  /-- `p : C(j) → S¹ ∧ A` is the cofibre of `i : B → C(j)`: `S¹ ∧ A = C(j) ∪_B ∗`. -/
  isPushout_coneProj (f : Arrow SSet.SymmetricSpectrum.{u}) :
    IsPushout (coneIncl.app f) (toTrivial f.right) (coneProj.app f) (fromTrivial _)
  /-- The quotient `B/A`. -/
  quot : Arrow SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u}
  /-- The quotient morphism `q : B → B/A`. -/
  quotMap : Arrow.rightFunc ⟶ quot
  /-- `q : B → B/A` is the cofibre of `j : A → B`: `B/A = B ∪_A ∗`. -/
  isPushout_quotMap (f : Arrow SSet.SymmetricSpectrum.{u}) :
    IsPushout f.hom (toTrivial f.left) (quotMap.app f) (fromTrivial _)
  /-- The collapse `0 ∪ q : C(j) → B/A`. -/
  collapse : cone ⟶ quot
  /-- `(0 ∪ q) ∘ i = q`. -/
  coneIncl_collapse : coneIncl ≫ collapse = quotMap
  /-- For a monomorphism `j`, `0 ∪ q` is a stable equivalence (the source: a level equivalence). -/
  isStableEquivalence_collapse (f : Arrow SSet.SymmetricSpectrum.{u}) :
    (∀ n, Mono (Hom.app f.hom n)) → IsStableEquivalence (collapse.app f)

variable {D : Type*} [Category* D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
  [L.IsLocalization stableEquivalences]

/-- The suspension functor `Σ : SHC → SHC`, the functor induced through the localization by
`γ ∘ (S¹ ∧ −)`, which inverts stable equivalences: `Σ ∘ γ ≅ γ ∘ (S¹ ∧ −)`, `ΣX = S¹ ∧ X`.
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 228, prose, before Proposition 2.2).
Catalogue: ht-con-suspension-functor-on-the-stable-homotopy-category. -/
noncomputable abbrev SuspensionData.suspension (T : SuspensionData.{u}) : D ⥤ D :=
  Localization.lift (W := stableEquivalences) (T.susp ⋙ L) (fun _ _ f hf =>
    Localization.inverts L stableEquivalences _ (T.isStableEquivalence_susp_map f hf)) L

/-- The desuspension functor `Σ⁻¹ : SHC → SHC`, the functor induced through the localization by
`γ ∘ (.)` for the induction functor `.`: `Σ⁻¹ ∘ γ ≅ γ ∘ (.)`.
See more: Schwede, Symmetric spectra, p. 229, prose (within the proof of Proposition 2.2).
Catalogue: ht-con-desuspension-functor-on-the-stable-homotopy-category. -/
noncomputable abbrev DesuspensionData.desuspension (T : DesuspensionData.{u}) : D ⥤ D :=
  Localization.lift (W := stableEquivalences) (T.ind ⋙ L) (fun _ _ f hf =>
    Localization.inverts L stableEquivalences _ (T.isStableEquivalence_ind_map f hf)) L

/-- The lifting `Σ ∘ γ ≅ γ ∘ (S¹ ∧ −)` of `S¹ ∧ −` by the suspension functor (notation plumbing:
instance search does not see through `suspension`).
See more: Schwede, Symmetric spectra, §2, unnumbered (p. 228, prose, before Proposition 2.2).
Catalogue: ht-con-suspension-functor-on-the-stable-homotopy-category. -/
noncomputable instance SuspensionData.liftingSuspension (T : SuspensionData.{u}) :
    Localization.Lifting L stableEquivalences (T.susp ⋙ L) (T.suspension L) :=
  Localization.liftingLift _ _ _

/-- The lifting `Σ⁻¹ ∘ γ ≅ γ ∘ (.)` of the induction functor by the desuspension functor (notation
plumbing: instance search does not see through `desuspension`).
See more: Schwede, Symmetric spectra, p. 229, prose (within the proof of Proposition 2.2).
Catalogue: ht-con-desuspension-functor-on-the-stable-homotopy-category. -/
noncomputable instance DesuspensionData.liftingDesuspension (T : DesuspensionData.{u}) :
    Localization.Lifting L stableEquivalences (T.ind ⋙ L) (T.desuspension L) :=
  Localization.liftingLift _ _ _

namespace CofiberData

variable (T : CofiberData.{u}) (S : D ⥤ D)
  [Localization.Lifting L stableEquivalences (T.susp ⋙ L) S] {A B : SSet.SymmetricSpectrum.{u}}

/-- The connecting morphism `δ(j) = γ(p) ∘ γ(0 ∪ q)⁻¹ : B/A → ΣA` in `SHC` of a monomorphism
`j : A → B`, followed by the canonical `γ(S¹ ∧ A) ≅ Σ(γA)` of the lifting `S` of `S¹ ∧ −`.
See more: Schwede, Symmetric spectra, formula (2.3), p. 229, prose.
Catalogue: ht-con-connecting-morphism-of-a-cofiber-sequence. -/
noncomputable def connecting (j : A ⟶ B) (hj : ∀ n, Mono (Hom.app j n)) :
    L.obj (T.quot.obj (Arrow.mk j)) ⟶ S.obj (L.obj A) :=
  (Localization.isoOfHom L stableEquivalences _ (T.isStableEquivalence_collapse _ hj)).inv ≫
    L.map (T.coneProj.app (Arrow.mk j)) ≫
      (Localization.Lifting.iso L stableEquivalences (T.susp ⋙ L) S).inv.app A

/-- The elementary distinguished triangle `A --γ(j)--> B --γ(q)--> B/A --δ(j)--> ΣA` in `SHC` of
a monomorphism `j : A → B` of symmetric spectra.
See more: Schwede, Symmetric spectra, p. 229, prose.
Catalogue: ht-def-elementary-distinguished-triangle-in-the-stable-homotopy-cat. -/
noncomputable def elementaryTriangle (j : A ⟶ B) (hj : ∀ n, Mono (Hom.app j n)) :
    Pretriangulated.EndoTriangle S where
  obj₁ := L.obj A
  obj₂ := L.obj B
  obj₃ := L.obj (T.quot.obj (Arrow.mk j))
  mor₁ := L.map j
  mor₂ := L.map (T.quotMap.app (Arrow.mk j))
  mor₃ := T.connecting L S j hj

/-- The distinguished triangles of `SHC`: the triangles `X → Y → Z → ΣX` isomorphic, as
triangles, to the elementary distinguished triangle of some monomorphism of symmetric spectra.
See more: Schwede, Symmetric spectra, p. 229, prose.
Catalogue: ht-def-distinguished-triangle-3. -/
def distinguishedTriangles : Set (Pretriangulated.EndoTriangle S) :=
  {Δ | ∃ (A B : SSet.SymmetricSpectrum.{u}) (j : A ⟶ B) (hj : ∀ n, Mono (Hom.app j n)),
    Nonempty (Δ ≅ T.elementaryTriangle L S j hj)}

end CofiberData

end SSet.SymmetricSpectrum
