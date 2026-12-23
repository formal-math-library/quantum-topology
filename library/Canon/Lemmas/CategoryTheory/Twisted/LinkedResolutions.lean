/-
Common resolutions and caps that correspond.
-/
import Canon.Lemmas.CategoryTheory.Twisted.CommonResolution
import Canon.Lemmas.CategoryTheory.Twisted.Correspondence
import Canon.Lemmas.CategoryTheory.Twisted.Objects
import Canon.Lemmas.ChainFactorization.DerivedExtension.CapsUnderPullback

/-!
# Common resolutions and caps that correspond

Let `F : E ⥤ C` and `G : E ⥤ D` be monoidal functors of differential graded categories. If caps of
two objects correspond over `E`, a common resolution of objects of `C` and `D` induces
quasi-isomorphisms on morphisms in `D` if it does so in `C`.

## Main results

* `CategoryTheory.CommonResolution.exists_of_correspond`
* `CategoryTheory.CommonResolution.isHomologyIso_leftComp_of_correspond`,
  `CategoryTheory.CommonResolution.isHomologyIso_rightComp_of_correspond`
-/

universe t u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
  DGSymmetricMonoidalCategory StatementNotions.OpenModuli

/-- Composition with an isomorphism does not change a closed morphism up to isomorphism. -/
theorem ClosedArrow.closedIso_comp {R C : Type*} [CommRing R] [Category* C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] {X Y Z : C} (j : X ≅ Y) (hj : closedDegZero C j.hom)
    {A : Y ⟶ Z} (hA : closedDegZero C A) :
    ClosedIso (⟨X, Z, j.hom ≫ A, (closedDegZero C).comp_mem _ _ hj hA⟩ : ClosedArrow R C)
      ⟨Y, Z, A, hA⟩ :=
  ⟨isoMk j (Iso.refl Z) (Category.comp_id _).symm, ⟨hj.1, id_mem Z⟩, hom_ext hj.2 (d_id Z)⟩

variable {K : Type u} [Field K] {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E]
  [ChainDGCategory K E] [DGSymmetricMonoidalCategory K E] {C : Type u} [Category.{u} C]
  [Preadditive C] [Linear K C] [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C]
  {D : Type u} [Category.{u} D] [Preadditive D] [Linear K D] [ChainDGCategory K D]
  [DGSymmetricMonoidalCategory K D] {F : DGSymmetricMonoidalFunctor K E C}
  {G : DGSymmetricMonoidalFunctor K E D}

/-- Caps that correspond identify the morphisms from twisted complexes. -/
theorem TwistedComplexes.exists_isCorrespondence_of_correspond {a : C} {b : D} {v : E}
    {α : a ⟶ F.obj v} {α' : b ⟶ G.obj v} (h : Correspond F G α α') :
    ∃ ρ : ∀ X, Submodule K (((map F).obj X ⟶ (inclusion.{t} K C).obj a) ×
        ((map G).obj X ⟶ (inclusion.{t} K D).obj b)),
      IsCorrespondence (R := K) (map F).toFunctor (map G).toFunctor
        (fun X => ∃ r, Twisted.HasRank X r) ρ ∧
      ∀ (w : E) (x : F.obj w ⟶ a) (y : G.obj w ⟶ b) (e : w ⟶ v), d _ _ x = 0 → d _ _ y = 0 →
        d _ _ e = 0 → AreHomologous (R := K) (F.map e) (x ≫ α) →
        AreHomologous (R := K) (G.map e) (y ≫ α') →
        ((inclusionIso F w).hom ≫ (inclusion K C).map x,
          (inclusionIso G w).hom ≫ (inclusion K D).map y) ∈ ρ ((inclusion K E).obj w) := by
  obtain ⟨N₁, N₂, N₃, r₁, r₂, r₃, r₄, h₁, h₂, h₃, h₄, h⟩ := h
  obtain ⟨ρ, hρ, hρ'⟩ := exists_isCorrespondence.{t} F G a b r₁ r₂ r₃ r₄ h₁ h₂ h₃ h₄
  refine ⟨ρ, hρ, fun w x y e hx hy he hex hey => ?_⟩
  obtain ⟨z, hz, h₅, h₆⟩ := h w x y e hx hy he hex hey
  exact hρ' w x y z hx hy hz h₅ h₆

namespace CommonResolution

variable [∀ X Y, IsIso (F.μ X Y)] [∀ X Y, IsIso (G.μ X Y)] {w v : E} {a a' : C} {b b' : D}
  {x : F.obj w ⟶ a} {y : G.obj w ⟶ b}

/-- **Existence of common resolutions**, with caps that correspond. -/
theorem exists_of_correspond {α : a ⟶ F.obj v} {α' : b ⟶ G.obj v} (h : Correspond F G α α')
    (hx : closedDegZero C x) (hy : closedDegZero D y) {e : w ⟶ v} (he : d w v e = 0)
    (hex : AreHomologous (R := K) (F.map e) (x ≫ α))
    (hey : AreHomologous (R := K) (G.map e) (y ≫ α')) (hF : IsQuasiFullyFaithful F)
    {X : TwistedComplexes.{t} K E} (hX : ∃ r, Twisted.HasRank X r) {Y : TwistedComplexes.{t} K C}
    (hY : ClosedIso ((TwistedComplexes.map F).obj X) Y)
    {A : Y ⟶ (TwistedComplexes.inclusion K C).obj a} (hA : closedDegZero _ A)
    (h₁ : IsHomologyIso (d _ _) (d _ _)
      (Linear.rightComp K ((TwistedComplexes.inclusion K C).obj (F.obj w)) A)) :
    ∃ S : CommonResolution (TwistedComplexes.extension.{t} F) (TwistedComplexes.extension.{t} G)
      (w := w) (a := a) (b := b) x y, S.obj = X ∧ ClosedIso S.fstArrow ⟨Y, _, A, hA⟩ := by
  obtain ⟨j, hj⟩ := hY
  obtain ⟨r, hr⟩ := hX
  obtain ⟨ρ, hρ, hρ'⟩ := TwistedComplexes.exists_isCorrespondence_of_correspond.{t} h
  have hw := TwistedComplexes.hasRank_inclusion.{t} (R := K) w fun _ => 0
  have h₂ := ClosedArrow.isHomologyIso_rightComp_of_iso (f := ⟨Y, _, A, hA⟩)
    ⟨TwistedComplexes.inclusionIso F w, TwistedComplexes.inclusionIso_mem F w⟩ h₁
  obtain ⟨S, hS, hS'⟩ := exists_fstArrow_eq (F := TwistedComplexes.extension.{t} F)
    (G := TwistedComplexes.extension.{t} G) (x := x) (y := y)
    ((closedDegZero _).comp_mem _ _ hj hA) ⟨r, hr⟩ ⟨_, hw⟩ hx hy hρ
    ((ClosedArrow.isStable_rightComp _).comp hj hA
      (ChainDGCategory.isHomologyIso_rightComp _ (homotopyEquivalences_of_isIso j.hom hj)) h₂)
    (TwistedComplexes.isHomologyIso_map F hw hr fun _ _ => hF _ _)
    (hρ' w x y e hx.2 hy.2 he hex hey)
  exact ⟨S, hS, hS' ▸ ClosedArrow.closedIso_comp j hj hA⟩

variable (S : CommonResolution (TwistedComplexes.extension.{t} F)
    (TwistedComplexes.extension.{t} G) (w := w) (a := a) (b := b) x y)

/-- The morphism to `b`, from the image of a given twisted complex. -/
theorem exists_snd {X : TwistedComplexes.{t} K E} (hS : S.obj = X) :
    ∃ (B : (TwistedComplexes.map G).obj X ⟶ (TwistedComplexes.inclusion K D).obj b)
      (hB : closedDegZero _ B), ClosedIso S.sndArrow ⟨_, _, B, hB⟩ := by
  subst hS
  exact ⟨S.snd, S.snd_mem, .refl _⟩

variable (hS : ∃ r, Twisted.HasRank S.obj r) (hx : d _ _ x = 0) (hy : d _ _ y = 0)

include hS hx hy

/-- **Morphisms from a common resolution**, with caps that correspond. -/
theorem isHomologyIso_leftComp_of_correspond {α : a' ⟶ F.obj v} {α' : b' ⟶ G.obj v}
    (h : Correspond F G α α')
    (h₁ : IsHomologyIso (d _ _) (d _ _)
      (Linear.leftComp K ((TwistedComplexes.inclusion.{t} K C).obj a') S.fst))
    (h₂ : ∀ g : a ⟶ a', d a a' g = 0 → ∃ (f : b ⟶ b') (e : w ⟶ v), d b b' f = 0 ∧ d w v e = 0 ∧
      AreHomologous (R := K) (F.map e) ((x ≫ g) ≫ α) ∧
        AreHomologous (R := K) (G.map e) ((y ≫ f) ≫ α'))
    (h₃ : ∀ g : a ⟶ a', d a a' g = 0 → x ≫ g ∈ LinearMap.range (d _ _) →
      g ∈ LinearMap.range (d a a'))
    (h₄ : ∀ f : b ⟶ b', d b b' f = 0 → y ≫ f ∈ LinearMap.range (d _ _) →
      f ∈ LinearMap.range (d b b')) :
    IsHomologyIso (d _ _) (d _ _)
      (Linear.leftComp K ((TwistedComplexes.inclusion.{t} K D).obj b') S.snd) := by
  obtain ⟨ρ, hρ, hρ'⟩ := TwistedComplexes.exists_isCorrespondence_of_correspond.{t} h
  refine S.isHomologyIso_leftComp hS ⟨fun _ => 0, TwistedComplexes.hasRank_inclusion w _⟩ hρ
    TwistedComplexes.inclusion_bijective TwistedComplexes.inclusion_bijective h₁
    (fun g hg => ?_) h₃ h₄
  obtain ⟨f, e, hf, he, hex, hey⟩ := h₂ g hg
  exact ⟨f, hf, hρ' w (x ≫ g) (y ≫ f) e ((closed C).comp_mem _ _ hx hg)
    ((closed D).comp_mem _ _ hy hf) he hex hey⟩

/-- **Morphisms to a common resolution**, with caps that correspond. -/
theorem isHomologyIso_rightComp_of_correspond {α : a ⟶ F.obj v} {α' : b ⟶ G.obj v}
    (h : Correspond F G α α') {e : w ⟶ v} (he : d w v e = 0)
    (hex : AreHomologous (R := K) (F.map e) (x ≫ α))
    (hey : AreHomologous (R := K) (G.map e) (y ≫ α'))
    (hF : IsQuasiFullyFaithful F) (hG : IsQuasiFullyFaithful G)
    (h₁ : IsHomologyIso (d _ _) (d _ _)
      (Linear.leftComp K ((TwistedComplexes.inclusion.{t} K C).obj a) S.fst))
    (h₂ : ∀ g : a ⟶ a, d a a g = 0 → x ≫ g ∈ LinearMap.range (d _ _) →
      g ∈ LinearMap.range (d a a))
    {W : TwistedComplexes.{t} K E} (hW : ∃ r, Twisted.HasRank W r)
    (h₃ : IsHomologyIso (d _ _) (d _ _)
      (Linear.rightComp K ((TwistedComplexes.map F).obj W) S.fst)) :
    IsHomologyIso (d _ _) (d _ _)
      (Linear.rightComp K ((TwistedComplexes.map G).obj W) S.snd) := by
  obtain ⟨ρ, hρ, hρ'⟩ := TwistedComplexes.exists_isCorrespondence_of_correspond.{t} h
  obtain ⟨r, hr⟩ := hW
  obtain ⟨s, hs⟩ := hS
  exact S.isHomologyIso_rightComp ⟨s, hs⟩ ⟨fun _ => 0, TwistedComplexes.hasRank_inclusion w _⟩ hρ
    TwistedComplexes.inclusion_bijective h₁ h₂ (hρ' w x y e hx hy he hex hey) ⟨r, hr⟩
    (TwistedComplexes.isHomologyIso_map F hr hs fun _ _ => hF _ _)
    (TwistedComplexes.isHomologyIso_map G hr hs fun _ _ => hG _ _) h₃

end CommonResolution

end CategoryTheory
