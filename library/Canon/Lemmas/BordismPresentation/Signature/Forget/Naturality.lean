/-
The naturality cells of the associator, the unitors and the braiding, forwarded to those of the
bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.SquarePieces
import Canon.Lemmas.BordismPresentation.Signature.Forget.StructureCells

/-!
# Naturality cells, forwarded

Between the comparisons of the bordisms themselves the naturality cells are squares with one
description, so they are forwarded.  Those of `BordismB.BordismBicat m` are natural in the
1-cells, so they are forwarded through all comparisons of the 1-cells.

## Main results

* `BordismB.MonoidalCells.Forwards.assocNat`, `leftUnitorNat`, `rightUnitorNat`, `braidingNat`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c c' : M.carrier}
  {X X' Y Y' Z Z' : (BordismBicat m).carrier}

include K

variable {K} in
/-- A forwarded square is forwarded through further comparisons which its image respects. -/
theorem Forwards.of_natural {A B C D : M.carrier} {A' B' C' D' : (BordismBicat m).carrier}
    {hA : obj A = A'} {hB : obj B = B'} {hC : obj C = C'} {hD : obj D = D'} {F : A ⟶ B}
    {P : B ⟶ D} {Q : A ⟶ C} {G : C ⟶ D} {F₀ F₁ : A' ⟶ B'} {P' : B' ⟶ D'} {Q' : A' ⟶ C'}
    {G₀ G₁ : C' ⟶ D'} {i : K.bord hA hB F ≅ F₀} {iP : K.bord hB hD P ≅ P'}
    {iQ : K.bord hA hC Q ≅ Q'} {j : K.bord hC hD G ≅ G₀} {η : F ≫ P ⟶ Q ≫ G}
    {η₀ : F₀ ≫ P' ⟶ Q' ≫ G₀} (h : K.Forwards hA hD (K.compCmp i iP) (K.compCmp iQ j) η η₀)
    (u : F₀ ≅ F₁) (v : G₀ ≅ G₁) {η₁ : F₁ ≫ P' ⟶ Q' ≫ G₁}
    (hn : (u.hom ▷ P') ≫ η₁ = η₀ ≫ Q' ◁ v.hom) :
    K.Forwards hA hD (K.compCmp (i ≪≫ u) iP) (K.compCmp iQ (j ≪≫ v)) η η₁ := by
  unfold Forwards at h ⊢
  simp only [compCmp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp] at h ⊢
  rw [reassoc_of% h, ← hn, whisker_exchange_assoc]

/-- Comparisons of tensor products are natural in the comparisons of the factors. -/
theorem tensorCmp_trans {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y} {hy' : obj b' = Y'}
    {f : a ⟶ b} {g : a' ⟶ b'} {f' f'' : X ⟶ Y} {g' g'' : X' ⟶ Y'} (i : K.bord hx hy f ≅ f')
    (j : K.bord hx' hy' g ≅ g') (u : f' ≅ f'') (v : g' ≅ g'') :
    K.tensorCmp (i ≪≫ u) (j ≪≫ v) =
      K.tensorCmp i j ≪≫ (BordismBicat m).monoidal.tensorHomIso u v := by
  refine Iso.ext ((congrArg (CategoryStruct.comp _) ?_).trans (Category.assoc _ _ _).symm)
  exact (BordismBicat m).monoidal.tensor.map₂_comp
    (i.hom ×ₘ j.hom : (K.bord hx hy f ×ₘ K.bord hx' hy' g) ⟶ (f' ×ₘ g'))
    (u.hom ×ₘ v.hom : (f' ×ₘ g') ⟶ (f'' ×ₘ g''))

omit K in
/-- The identity keeps the collars. -/
private theorem keepsCollars_refl {M₀ N₀ : ClosedOrientedManifold m} (S : BordismB M₀ N₀) :
    KeepsCollars (CollarDiffeo.refl S) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y} {hy' : obj b' = Y'}
  {hz : obj c = Z} {hz' : obj c' = Z'}

/-- The naturality cell of the associator between the bordisms is forwarded. -/
private theorem forwards_assocNat_refl (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    K.Forwards (K.obj_tensor_eq (K.obj_tensor_eq hx hy) hz)
      (K.obj_tensor_eq hx' (K.obj_tensor_eq hy' hz'))
      (K.compCmp (K.tensorCmp (K.tensorCmp (Iso.refl (K.bord hx hx' f))
        (Iso.refl (K.bord hy hy' g))) (Iso.refl (K.bord hz hz' h))) (K.assocCmp hx' hy' hz'))
      (K.compCmp (K.assocCmp hx hy hz) (K.tensorCmp (Iso.refl (K.bord hx hx' f))
        (K.tensorCmp (Iso.refl (K.bord hy hy' g)) (Iso.refl (K.bord hz hz' h)))))
      (M.monoidal.assocNat f g h).hom
      ((BordismBicat m).monoidal.assocNat (K.bord hx hx' f) (K.bord hy hy' g)
        (K.bord hz hz' h)).hom := by
  obtain ⟨Θ, m₁, m₂, m₃⟩ := K.assocNat f g h
  obtain ⟨Θ', k₁, k₂, k₃⟩ := (BordismBicat.monoidalCells m).assocNat (K.bord hx hx' f)
    (K.bord hy hy' g) (K.bord hz hz' h)
  have hr : ∀ {A B : M.carrier} {A' B' : (BordismBicat m).carrier} (hA : obj A = A')
      (hB : obj B = B') (p : A ⟶ B), (Iso.refl (K.bord hA hB p)).hom =
        Class.ofDiffeo (CollarDiffeo.refl (K.bordism hA hB p)) :=
    fun _ _ _ => (Class.ofDiffeo_refl _).symm
  obtain ⟨Φ₁, c₁, kc₁, l₁, r₁⟩ := K.exists_tensorCmp_keepsCollars (keepsCollars_refl _)
    (keepsCollars_refl _) (hr hx hx' f) (hr hy hy' g)
  obtain ⟨Φ, cΦ, kΦ, lΦ, rΦ⟩ := K.exists_tensorCmp_keepsCollars kc₁ (keepsCollars_refl _) c₁
    (hr hz hz' h)
  obtain ⟨Ψ₁, d₁, kd₁, l₂, r₂⟩ := K.exists_tensorCmp_keepsCollars (keepsCollars_refl _)
    (keepsCollars_refl _) (hr hy hy' g) (hr hz hz' h)
  obtain ⟨Ψ, dΨ, kΨ, lΨ, rΨ⟩ := K.exists_tensorCmp_keepsCollars (keepsCollars_refl _) kd₁
    (hr hx hx' f) d₁
  have eΦ : mapCyl (X := CobBicat.of (((CobBicat.as X).sum (CobBicat.as Y)).sum (CobBicat.as Z)))
      (Y := CobBicat.of (((CobBicat.as X').sum (CobBicat.as Y')).sum (CobBicat.as Z'))) Φ = _ :=
    Iso.ext cΦ.symm
  have eΨ : mapCyl (X := CobBicat.of ((CobBicat.as X).sum ((CobBicat.as Y).sum (CobBicat.as Z))))
      (Y := CobBicat.of ((CobBicat.as X').sum ((CobBicat.as Y').sum (CobBicat.as Z')))) Ψ = _ :=
    Iso.ext dΨ.symm
  refine eΦ ▸ eΨ ▸ Forwards.of_squareMap K (φ := Tight.sumAssoc X Y Z)
    (ψ := Tight.sumAssoc X' Y' Z') kΦ (K.isStrict_assocCmp hx' hy' hz')
    (K.isStrict_assocCmp hx hy hz) kΨ Θ Θ'.2.1 Θ'.2.2 ?_
  obtain ⟨ε₁, hε₁, e₁⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => Ψ (K.bordPoint _ _ v))
    (fun t x => by
      obtain ⟨y, hy⟩ := (K.sumInl_collars f g).1 t x
      obtain ⟨y', hy'⟩ := (K.sumInl_collars (M.monoidal.tensorHom f g) h).1 t y
      exact ⟨y', (congrArg _ hy).trans hy'⟩)
    (fun t x => by
      obtain ⟨y, hy⟩ := (K.sumInl_collars f g).2 t x
      obtain ⟨y', hy'⟩ := (K.sumInl_collars (M.monoidal.tensorHom f g) h).2 t y
      exact ⟨y', (congrArg _ hy).trans hy'⟩)
    m₁ (K.isPieceMap_bordPoint hx hx'
      (fun p => congrArg (glueL _ _) ((lΦ _).trans (congrArg Sum.inl (l₁ p))))
      (fun p => congrArg (glueR _ _) (lΨ p)) k₁)
  obtain ⟨ε₂, hε₂, e₂⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => Ψ (K.bordPoint _ _ v))
    (fun t x => by
      obtain ⟨y, hy⟩ := (K.sumInr_collars f g).1 t x
      obtain ⟨y', hy'⟩ := (K.sumInl_collars (M.monoidal.tensorHom f g) h).1 t y
      exact ⟨y', (congrArg _ hy).trans hy'⟩)
    (fun t x => by
      obtain ⟨y, hy⟩ := (K.sumInr_collars f g).2 t x
      obtain ⟨y', hy'⟩ := (K.sumInl_collars (M.monoidal.tensorHom f g) h).2 t y
      exact ⟨y', (congrArg _ hy).trans hy'⟩)
    m₂ (K.isPieceMap_bordPoint hy hy'
      (fun p => congrArg (glueL _ _) ((lΦ _).trans (congrArg Sum.inl (r₁ p))))
      (fun p => congrArg (glueR _ _) ((rΨ _).trans (congrArg Sum.inr (l₂ p)))) k₂)
  obtain ⟨ε₃, hε₃, e₃⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => Ψ (K.bordPoint _ _ v))
    (K.sumInr_collars (M.monoidal.tensorHom f g) h).1
    (K.sumInr_collars (M.monoidal.tensorHom f g) h).2
    m₃ (K.isPieceMap_bordPoint hz hz'
      (fun p => congrArg (glueL _ _) (rΦ p))
      (fun p => congrArg (glueR _ _) ((rΨ _).trans (congrArg Sum.inr (r₂ p)))) k₃)
  refine ⟨max ε₁ (max ε₂ ε₃), lt_max_of_lt_left hε₁, fun w hw hw' => ?_⟩
  rcases K.exists_sumInl_or_sumInr w with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rcases K.exists_sumInl_or_sumInr v with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact e₁ p (not_mem_collar_of_le (le_max_left _ _) hw)
        (not_mem_collar_of_le (le_max_left _ _) hw')
    · exact e₂ p (not_mem_collar_of_le (le_max_of_le_right (le_max_left _ _)) hw)
        (not_mem_collar_of_le (le_max_of_le_right (le_max_left _ _)) hw')
  · exact e₃ v (not_mem_collar_of_le (le_max_of_le_right (le_max_right _ _)) hw)
      (not_mem_collar_of_le (le_max_of_le_right (le_max_right _ _)) hw')

/-- The naturality cell of the associator is forwarded. -/
theorem Forwards.assocNat {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {f' : X ⟶ X'} {g' : Y ⟶ Y'}
    {h' : Z ⟶ Z'} (i : K.bord hx hx' f ≅ f') (j : K.bord hy hy' g ≅ g')
    (k : K.bord hz hz' h ≅ h') :
    K.Forwards (K.obj_tensor_eq (K.obj_tensor_eq hx hy) hz)
      (K.obj_tensor_eq hx' (K.obj_tensor_eq hy' hz'))
      (K.compCmp (K.tensorCmp (K.tensorCmp i j) k) (K.assocCmp hx' hy' hz'))
      (K.compCmp (K.assocCmp hx hy hz) (K.tensorCmp i (K.tensorCmp j k)))
      (M.monoidal.assocNat f g h).hom ((BordismBicat m).monoidal.assocNat f' g' h').hom := by
  have h₀ := K.forwards_assocNat_refl (hx := hx) (hx' := hx') (hy := hy) (hy' := hy') (hz := hz)
    (hz' := hz') f g h
  have h₁ := Forwards.of_natural h₀
    ((BordismBicat m).monoidal.tensorHomIso ((BordismBicat m).monoidal.tensorHomIso i j) k)
    ((BordismBicat m).monoidal.tensorHomIso i ((BordismBicat m).monoidal.tensorHomIso j k))
    ((BordismBicat m).monoidal.associator.hom.naturality_naturality
      ((i.hom ×ₘ j.hom) ×ₘ k.hom : (((K.bord hx hx' f ×ₘ K.bord hy hy' g) ×ₘ K.bord hz hz' h)) ⟶
        ((f' ×ₘ g') ×ₘ h')))
  rw [← K.tensorCmp_trans, ← K.tensorCmp_trans, ← K.tensorCmp_trans, ← K.tensorCmp_trans,
    Iso.refl_trans, Iso.refl_trans, Iso.refl_trans] at h₁
  exact h₁

/-- The naturality cell of the left unitor between the bordisms is forwarded. -/
private theorem forwards_leftUnitorNat_refl (f : a ⟶ a') :
    K.Forwards (K.obj_tensor_eq K.obj_unit_eq hx) hx'
      (K.compCmp (K.tensorCmp (K.idIso K.obj_unit_eq) (Iso.refl (K.bord hx hx' f)))
        (K.leftUnitorCmp hx'))
      (K.compCmp (K.leftUnitorCmp hx) (Iso.refl (K.bord hx hx' f)))
      (M.monoidal.tensorUnit.lNat f).hom
      ((BordismBicat m).monoidal.tensorUnit.lNat (K.bord hx hx' f)).hom := by
  obtain ⟨Θ, m₁⟩ := K.leftUnitorNat f
  obtain ⟨Θ', k₁⟩ := (BordismBicat.monoidalCells m).leftUnitorNat (K.bord hx hx' f)
  obtain ⟨φ, hφ, kφ⟩ := K.isStrict_idIso K.obj_unit_eq
  obtain ⟨Φ, cΦ, kΦ, lΦ, rΦ⟩ := K.exists_tensorCmp_keepsCollars kφ
    (keepsCollars_refl (K.bordism hx hx' f)) hφ (j := Iso.refl _) (Class.ofDiffeo_refl _).symm
  have eΦ : mapCyl
      (X := CobBicat.of ((CobBicat.as (BordismBicat m).monoidal.tensorUnit.unit).sum
          (CobBicat.as X)))
      (Y := CobBicat.of ((CobBicat.as (BordismBicat m).monoidal.tensorUnit.unit).sum
        (CobBicat.as X'))) Φ = _ := Iso.ext cΦ.symm
  have eΨ : mapCyl (X := CobBicat.of (CobBicat.as X)) (Y := CobBicat.of (CobBicat.as X'))
      (CollarDiffeo.refl (K.bordism hx hx' f)) = Iso.refl (K.bord hx hx' f) :=
    Iso.ext (Class.ofDiffeo_refl _)
  refine eΦ ▸ eΨ ▸ Forwards.of_squareMap K (φ := Tight.emptySum X) (ψ := Tight.emptySum X') kΦ
    (K.isStrict_leftUnitorCmp hx') (K.isStrict_leftUnitorCmp hx) (keepsCollars_refl _) Θ Θ'.2.1
    Θ'.2.2 ?_
  obtain ⟨ε, hε, e⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => K.bordPoint hx hx' v)
    (K.sumInr_collars (𝟙 M.monoidal.tensorUnit.unit) f).1
    (K.sumInr_collars (𝟙 M.monoidal.tensorUnit.unit) f).2
    m₁ (K.isPieceMap_bordPoint hx hx' (fun p => congrArg (glueL _ _) (rΦ p)) (fun _ => rfl) k₁)
  refine ⟨ε, hε, fun w hw hw' => ?_⟩
  rcases K.exists_sumInl_or_sumInr w with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact (K.isEmpty_hom_id_unit.false v).elim
  · exact e v hw hw'

/-- The naturality cell of the left unitor is forwarded. -/
theorem Forwards.leftUnitorNat {f : a ⟶ a'} {f' : X ⟶ X'} (i : K.bord hx hx' f ≅ f') :
    K.Forwards (K.obj_tensor_eq K.obj_unit_eq hx) hx'
      (K.compCmp (K.tensorCmp (K.idIso K.obj_unit_eq) i) (K.leftUnitorCmp hx'))
      (K.compCmp (K.leftUnitorCmp hx) i)
      (M.monoidal.tensorUnit.lNat f).hom
      ((BordismBicat m).monoidal.tensorUnit.lNat f').hom := by
  have h₁ := Forwards.of_natural (K.forwards_leftUnitorNat_refl (hx := hx) (hx' := hx') f)
    ((BordismBicat m).monoidal.tensorHomIso (Iso.refl _) i) i
    ((BordismBicat m).monoidal.tensorUnit.leftUnitor.hom.naturality_naturality i.hom)
  rw [← K.tensorCmp_trans, Iso.trans_refl, Iso.refl_trans] at h₁
  exact h₁

/-- The naturality cell of the right unitor between the bordisms is forwarded. -/
private theorem forwards_rightUnitorNat_refl (f : a ⟶ a') :
    K.Forwards (K.obj_tensor_eq hx K.obj_unit_eq) hx'
      (K.compCmp (K.tensorCmp (Iso.refl (K.bord hx hx' f)) (K.idIso K.obj_unit_eq))
        (K.rightUnitorCmp hx'))
      (K.compCmp (K.rightUnitorCmp hx) (Iso.refl (K.bord hx hx' f)))
      (M.monoidal.tensorUnit.rNat f).hom
      ((BordismBicat m).monoidal.tensorUnit.rNat (K.bord hx hx' f)).hom := by
  obtain ⟨Θ, m₁⟩ := K.rightUnitorNat f
  obtain ⟨Θ', k₁⟩ := (BordismBicat.monoidalCells m).rightUnitorNat (K.bord hx hx' f)
  obtain ⟨φ, hφ, kφ⟩ := K.isStrict_idIso K.obj_unit_eq
  obtain ⟨Φ, cΦ, kΦ, lΦ, rΦ⟩ := K.exists_tensorCmp_keepsCollars
    (keepsCollars_refl (K.bordism hx hx' f)) kφ (i := Iso.refl _) (Class.ofDiffeo_refl _).symm hφ
  have eΦ : mapCyl
      (X := CobBicat.of ((CobBicat.as X).sum (CobBicat.as
          (BordismBicat m).monoidal.tensorUnit.unit)))
      (Y := CobBicat.of ((CobBicat.as X').sum
        (CobBicat.as (BordismBicat m).monoidal.tensorUnit.unit))) Φ = _ := Iso.ext cΦ.symm
  have eΨ : mapCyl (X := CobBicat.of (CobBicat.as X)) (Y := CobBicat.of (CobBicat.as X'))
      (CollarDiffeo.refl (K.bordism hx hx' f)) = Iso.refl (K.bord hx hx' f) :=
    Iso.ext (Class.ofDiffeo_refl _)
  refine eΦ ▸ eΨ ▸ Forwards.of_squareMap K (φ := Tight.sumEmpty X) (ψ := Tight.sumEmpty X') kΦ
    (K.isStrict_rightUnitorCmp hx') (K.isStrict_rightUnitorCmp hx) (keepsCollars_refl _) Θ
    Θ'.2.1 Θ'.2.2 ?_
  obtain ⟨ε, hε, e⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => K.bordPoint hx hx' v)
    (K.sumInl_collars f (𝟙 M.monoidal.tensorUnit.unit)).1
    (K.sumInl_collars f (𝟙 M.monoidal.tensorUnit.unit)).2
    m₁ (K.isPieceMap_bordPoint hx hx' (fun p => congrArg (glueL _ _) (lΦ p)) (fun _ => rfl) k₁)
  refine ⟨ε, hε, fun w hw hw' => ?_⟩
  rcases K.exists_sumInl_or_sumInr w with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact e v hw hw'
  · exact (K.isEmpty_hom_id_unit.false v).elim

/-- The naturality cell of the right unitor is forwarded. -/
theorem Forwards.rightUnitorNat {f : a ⟶ a'} {f' : X ⟶ X'} (i : K.bord hx hx' f ≅ f') :
    K.Forwards (K.obj_tensor_eq hx K.obj_unit_eq) hx'
      (K.compCmp (K.tensorCmp i (K.idIso K.obj_unit_eq)) (K.rightUnitorCmp hx'))
      (K.compCmp (K.rightUnitorCmp hx) i)
      (M.monoidal.tensorUnit.rNat f).hom
      ((BordismBicat m).monoidal.tensorUnit.rNat f').hom := by
  have h₁ := Forwards.of_natural (K.forwards_rightUnitorNat_refl (hx := hx) (hx' := hx') f)
    ((BordismBicat m).monoidal.tensorHomIso i (Iso.refl _)) i
    ((BordismBicat m).monoidal.tensorUnit.rightUnitor.hom.naturality_naturality i.hom)
  rw [← K.tensorCmp_trans, Iso.trans_refl, Iso.refl_trans] at h₁
  exact h₁

/-- The naturality cell of the braiding between the bordisms is forwarded. -/
private theorem forwards_braidingNat_refl (f : a ⟶ a') (g : b ⟶ b') :
    K.Forwards (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hy' hx')
      (K.compCmp (K.tensorCmp (Iso.refl (K.bord hx hx' f)) (Iso.refl (K.bord hy hy' g)))
        (K.braidCmp hx' hy'))
      (K.compCmp (K.braidCmp hx hy)
        (K.tensorCmp (Iso.refl (K.bord hy hy' g)) (Iso.refl (K.bord hx hx' f))))
      (M.symmetric.braiding.bNat f g).hom
      ((BordismBicat m).symmetric.braiding.bNat (K.bord hx hx' f) (K.bord hy hy' g)).hom := by
  obtain ⟨Θ, m₁, m₂⟩ := K.braidingNat f g
  obtain ⟨Θ', k₁, k₂⟩ := (BordismBicat.monoidalCells m).braidingNat (K.bord hx hx' f)
    (K.bord hy hy' g)
  obtain ⟨Φ, cΦ, kΦ, lΦ, rΦ⟩ := K.exists_tensorCmp_keepsCollars
    (keepsCollars_refl (K.bordism hx hx' f)) (keepsCollars_refl (K.bordism hy hy' g))
    (i := Iso.refl _) (Class.ofDiffeo_refl _).symm (j := Iso.refl _) (Class.ofDiffeo_refl _).symm
  obtain ⟨Ψ, cΨ, kΨ, lΨ, rΨ⟩ := K.exists_tensorCmp_keepsCollars
    (keepsCollars_refl (K.bordism hy hy' g)) (keepsCollars_refl (K.bordism hx hx' f))
    (i := Iso.refl _) (Class.ofDiffeo_refl _).symm (j := Iso.refl _) (Class.ofDiffeo_refl _).symm
  have eΦ : mapCyl (X := CobBicat.of ((CobBicat.as X).sum (CobBicat.as Y)))
      (Y := CobBicat.of ((CobBicat.as X').sum (CobBicat.as Y'))) Φ = _ := Iso.ext cΦ.symm
  have eΨ : mapCyl (X := CobBicat.of ((CobBicat.as Y).sum (CobBicat.as X)))
      (Y := CobBicat.of ((CobBicat.as Y').sum (CobBicat.as X'))) Ψ = _ := Iso.ext cΨ.symm
  refine eΦ ▸ eΨ ▸ Forwards.of_squareMap K (φ := Tight.sumComm X Y) (ψ := Tight.sumComm X' Y') kΦ
    (K.isStrict_braidCmp hx' hy') (K.isStrict_braidCmp hx hy) kΨ Θ Θ'.2.1 Θ'.2.2 ?_
  obtain ⟨ε₁, hε₁, e₁⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => Ψ (K.bordPoint _ _ v))
    (K.sumInl_collars f g).1 (K.sumInl_collars f g).2
    m₁ (K.isPieceMap_bordPoint hx hx' (fun p => congrArg (glueL _ _) (lΦ p))
      (fun p => congrArg (glueR _ _) (rΨ p)) k₁)
  obtain ⟨ε₂, hε₂, e₂⟩ := K.agree_of_matches
    (qF := fun w => Φ (K.bordPoint _ _ w)) (qG := fun v => Ψ (K.bordPoint _ _ v))
    (K.sumInr_collars f g).1 (K.sumInr_collars f g).2
    m₂ (K.isPieceMap_bordPoint hy hy' (fun p => congrArg (glueL _ _) (rΦ p))
      (fun p => congrArg (glueR _ _) (lΨ p)) k₂)
  refine ⟨max ε₁ ε₂, lt_max_of_lt_left hε₁, fun w hw hw' => ?_⟩
  rcases K.exists_sumInl_or_sumInr w with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact e₁ v (not_mem_collar_of_le (le_max_left _ _) hw)
      (not_mem_collar_of_le (le_max_left _ _) hw')
  · exact e₂ v (not_mem_collar_of_le (le_max_right _ _) hw)
      (not_mem_collar_of_le (le_max_right _ _) hw')

/-- The naturality cell of the braiding is forwarded. -/
theorem Forwards.braidingNat {f : a ⟶ a'} {g : b ⟶ b'} {f' : X ⟶ X'} {g' : Y ⟶ Y'}
    (i : K.bord hx hx' f ≅ f') (j : K.bord hy hy' g ≅ g') :
    K.Forwards (K.obj_tensor_eq hx hy) (K.obj_tensor_eq hy' hx')
      (K.compCmp (K.tensorCmp i j) (K.braidCmp hx' hy'))
      (K.compCmp (K.braidCmp hx hy) (K.tensorCmp j i))
      (M.symmetric.braiding.bNat f g).hom
      ((BordismBicat m).symmetric.braiding.bNat f' g').hom := by
  have h₁ := Forwards.of_natural
    (K.forwards_braidingNat_refl (hx := hx) (hx' := hx') (hy := hy) (hy' := hy') f g)
    ((BordismBicat m).monoidal.tensorHomIso i j) ((BordismBicat m).monoidal.tensorHomIso j i)
    ((BordismBicat m).symmetric.braiding.hom.naturality_naturality
      (i.hom ×ₘ j.hom : (K.bord hx hx' f ×ₘ K.bord hy hy' g) ⟶ (f' ×ₘ g')))
  rw [← K.tensorCmp_trans, ← K.tensorCmp_trans, Iso.refl_trans, Iso.refl_trans] at h₁
  exact h₁

end MonoidalCells

end BordismB
