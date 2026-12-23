import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.InvertibleModel
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalLocal
import Canon.Lemmas.ClassicalLanglands.Mukai.TranslationKernel

/-!
# Models of finite type for families in `Pic⁰`

A rigidified family of line bundles in `Pic⁰` of an abelian variety over an arbitrary affine base
comes from a rigidified family over an affine base of finite type. The closure of each image point
contains a rational point at which the fibre of the latter lies in `Pic⁰`: that a bundle and its
inverse have non-zero sections on the fibres is a closed condition on the base.

## Main results

* `AlgebraicGeometry.exists_finiteType_model`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite Limits

noncomputable section

namespace AlgebraicGeometry

open Scheme (LineClass)
open Scheme.LineClass Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A trivial module on a non-empty scheme has a non-zero section. -/
theorem Scheme.Modules.exists_section_ne_zero_of_iso_unit {X : Scheme.{u}} [Nonempty X]
    {L : X.Modules} (θ : L ≅ SheafOfModules.unit X.ringCatSheaf) : ∃ s : Γ(L, ⊤), s ≠ 0 :=
  ⟨θ.inv.app ⊤ (1 : Γ(X, ⊤)), fun h ↦ by
    have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    have : IsIso (θ.inv.app ⊤) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_inv θ) ⊤
    exact one_ne_zero (α := Γ(X, ⊤))
      ((ConcreteCategory.bijective_of_isIso (θ.inv.app ⊤)).1 (h.trans (map_zero _).symm))⟩

variable {k : Type u} [Field k]

/-- A class on `X × Spec C` trivial at a point of `Spec C` with values in a field is trivial at the
rational points to which its image specializes. -/
theorem along_retractionPoint_eq_one_of_specializes {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [IsIntegral X.left] {C : CommRingCat.{u}} [IsNoetherianRing C]
    {φ : CommRingCat.of k ⟶ C} (D : (X ⊗ Over.mk (Spec.map φ)).left.LineClass)
    {K : Type u} [Field K] (χ : C ⟶ CommRingCat.of K)
    (hD : along (X ◁ (Over.homMk (Spec.map χ) (by simp) :
      Over.mk (Spec.map (φ ≫ χ)) ⟶ Over.mk (Spec.map φ))) D = 1)
    {ψ : C ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _)
    (h : RingHom.ker χ.hom ≤ RingHom.ker ψ.hom) :
    along (X ◁ retractionPoint ψ hψ) D = 1 := by
  let T := Over.mk (Spec.map φ)
  let f : (X ⊗ T).left ⟶ Spec C := (snd X T).left
  have H0 : IsPullback (fst X T).left f X.hom (Spec.map φ) := IsPullback.of_hasPullback X.hom T.hom
  have : IsProper f := MorphismProperty.of_isPullback H0 inferInstance
  have : Flat f := MorphismProperty.of_isPullback H0 inferInstance
  obtain ⟨M, hM, rfl⟩ := mk_surjective D
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_isClosed_forall_section_ne_zero f hM
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_isClosed_forall_section_ne_zero f hM.dual
  -- the fibre over the field
  let s : Over.mk (Spec.map (φ ≫ χ)) ⟶ T := Over.homMk (Spec.map χ) (by simp [T])
  have H : IsPullback (X ◁ s).left (snd X _).left f (Spec.map χ) :=
    ((FourierMukai.isPullback_snd_whiskerLeft X s).flip).map (Over.forget _)
  have : Nonempty (X ⊗ Over.mk (Spec.map (φ ≫ χ))).left := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.hom)
      (g := Spec.map (φ ≫ χ)) x (IsLocalRing.closedPoint K)
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    exact ⟨z⟩
  have hD' : along (X ◁ s) (LineClass.mk _ hM.dual) = 1 := by
    rw [← inv_mk hM, ← inv_one, ← hD]
    exact map_inv _ _
  have hmem : Spec.map χ (IsLocalRing.closedPoint K) ∈ C₁ ∩ C₂ :=
    ⟨(hC₁' K χ _ _ H).2 (exists_section_ne_zero_of_iso_unit (mk_eq_one_iff.1 hD).some),
      (hC₂' K χ _ _ H).2 (exists_section_ne_zero_of_iso_unit (mk_eq_one_iff.1 hD').some)⟩
  -- the fibre over the rational point
  have hspec : Spec.map χ (IsLocalRing.closedPoint K) ⤳ Spec.map ψ (IsLocalRing.closedPoint k) := by
    refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
    change Ideal.comap χ.hom (IsLocalRing.maximalIdeal K) ≤
      Ideal.comap ψ.hom (IsLocalRing.maximalIdeal k)
    simpa [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot] using h
  obtain ⟨h₁, h₂⟩ := hspec.mem_closed (hC₁.inter hC₂) hmem
  let y := retractionPoint ψ hψ
  let g : X.left ⟶ (X ⊗ T).left := ((ρ_ X).inv ≫ X ◁ y).left
  have Hy : IsPullback g X.hom f (Spec.map ψ) := isPullback_whiskerLeft_rationalPoint X y
  obtain ⟨s₁, hs₁⟩ := (hC₁' k ψ _ _ Hy).1 h₁
  obtain ⟨s₂, hs₂⟩ := (hC₂' k ψ _ _ Hy).1 h₂
  obtain ⟨e⟩ : Nonempty (tensorObj ((Scheme.Modules.pullback g).obj M)
      ((Scheme.Modules.pullback g).obj (Scheme.Modules.dual M)) ≅
        SheafOfModules.unit X.left.ringCatSheaf) :=
    mk_eq_one_iff.1 (((map_mul (LineClass.pullback g) (LineClass.mk M hM) _).symm.trans
      (congrArg _ (mk_mul_mk_dual hM))).trans (map_one _))
  have hg : along ((ρ_ X).inv ≫ X ◁ y) (LineClass.mk M hM) = 1 := mk_eq_one_iff.2
    (nonempty_iso_unit_of_tensorObj_iso_unit X.hom (hM.pullback g) (hM.dual.pullback g) e hs₁ hs₂)
  have hy := congrArg (along (ρ_ X).hom) hg
  rwa [along_along, Iso.hom_inv_id_assoc, along_one] at hy

variable [IsAlgClosed k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]

/-- **Models of finite type**: a rigidified family with fibres in `Pic⁰` over an affine base is
induced by one over an affine base of finite type whose fibre lies in `Pic⁰` at some rational
point in the closure of each image point. -/
theorem exists_finiteType_model {S : CommRingCat.{u}} (φS : CommRingCat.of k ⟶ S)
    (L : RigidifiedLineBundle η[A] (Over.mk (Spec.map φS)))
    (hL : HasPicZeroFibres L.bundle.1) :
    ∃ (C : CommRingCat.{u}) (φ : CommRingCat.of k ⟶ C) (ρ : C ⟶ S) (h : φ ≫ ρ = φS)
      (L₀ : RigidifiedLineBundle η[A] (Over.mk (Spec.map φ))),
      φ.hom.FiniteType ∧
      along (A ◁ (Over.homMk (Spec.map ρ) (by simp [← Spec.map_comp, h]) :
        Over.mk (Spec.map φS) ⟶ Over.mk (Spec.map φ))) L₀.lineClass = L.lineClass ∧
      ∀ x : Spec S, ∃ (ψ : C ⟶ CommRingCat.of k) (hψ : φ ≫ ψ = 𝟙 _),
        (Spec.map ρ x).asIdeal ≤ RingHom.ker ψ.hom ∧
          IsPicZero A (L₀.pullback (retractionPoint ψ hψ)).bundle.1 := by
  let : Algebra k S := φS.hom.toAlgebra
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨C', hC', N, hN, ⟨e⟩⟩ :=
    exists_invertible_model (Y := A) (S := CommAlgCat.of k S) L.bundle.2
  let C : CommRingCat.{u} := CommRingCat.of C'
  let φ : CommRingCat.of k ⟶ C := CommRingCat.ofHom (algebraMap k C')
  let ρ : C ⟶ S := CommRingCat.ofHom C'.val.toRingHom
  have hρ : φ ≫ ρ = φS := CommRingCat.hom_ext (RingHom.ext fun a ↦ rfl)
  let j : Over.mk (Spec.map φS) ⟶ Over.mk (Spec.map φ) :=
    Over.homMk (Spec.map ρ) (by simp [← Spec.map_comp, hρ])
  have hj : along (A ◁ j) (LineClass.mk N hN) = L.lineClass := mk_eq_mk_iff.2 ⟨e⟩
  -- rigidify the model
  let T := Over.mk (Spec.map φ)
  let n : (A ⊗ T).left.LineClass := LineClass.mk N hN
  let c := n / along (snd A T ≫ sectionAlong η[A] T) n
  have hσ (U : Over (Spec (CommRingCat.of k))) : sectionAlong η[A] U ≫ snd A U = 𝟙 U :=
    lift_snd _ _
  obtain ⟨L₀, hL₀⟩ := exists_rigidifiedLineBundle_lineClass_eq c (by
    rw [along_div, along_along, reassoc_of% hσ, div_self'])
  have hL₀j : along (A ◁ j) L₀.lineClass = L.lineClass := by
    have hnat : j ≫ sectionAlong η[A] T = sectionAlong η[A] _ ≫ A ◁ j :=
      Over.OverMorphism.ext (sectionAlong_naturality η[A] j).symm
    rw [hL₀, along_div, hj, along_along, whiskerLeft_snd_assoc, hnat, ← Category.assoc,
      ← along_along, hj, ← along_along, L.along_sectionAlong_lineClass, along_one, div_one]
  have hφ : φ.hom.FiniteType :=
    RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType C').1 hC')
  let : Algebra k C := φ.hom.toAlgebra
  have : Algebra.FiniteType k C := hφ
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  refine ⟨C, φ, ρ, hρ, L₀, hφ, hL₀j, fun x ↦ ?_⟩
  -- the fibre at the point
  let χ : S ⟶ CommRingCat.of x.asIdeal.ResidueField :=
    CommRingCat.ofHom (algebraMap S x.asIdeal.ResidueField)
  let s : Over.mk (Spec.map (φ ≫ ρ ≫ χ)) ⟶ Over.mk (Spec.map φS) :=
    Over.homMk (Spec.map χ) (by simp [← Spec.map_comp, ← hρ])
  have hker : RingHom.ker (ρ ≫ χ).hom = (Spec.map ρ x).asIdeal := by
    change RingHom.ker ((algebraMap S x.asIdeal.ResidueField).comp ρ.hom) = x.asIdeal.comap ρ.hom
    rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Spec.map ρ x).isPrime.ne_top
  obtain ⟨ψ, hψ, rfl⟩ := exists_retraction_of_isMaximal hφ m
  refine ⟨ψ, hψ, hle, ?_⟩
  have := IsAbelianVariety.smooth A
  have : ConnectedSpace A.left := IsAbelianVariety.connectedSpace (A := A)
  have : IsIntegral (A ⊗ A).left := isIntegral_pullback_of_smooth A.hom A.hom
  have : IsProper (snd A A).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom A.hom)
      inferInstance
  have : IsProper (A ⊗ A).hom := by rw [← Over.w (snd A A)]; infer_instance
  let D {U : Over (Spec (CommRingCat.of k))} (l : (A ⊗ U).left.LineClass) :
      ((A ⊗ A) ⊗ U).left.LineClass :=
    along (μ[A] ▷ U) l / (along (fst A A ▷ U) l * along (snd A A ▷ U) l)
  have hnatD {U : Over (Spec (CommRingCat.of k))} (f : U ⟶ T) :
      D (along (A ◁ f) L₀.lineClass) = along ((A ⊗ A) ◁ f) (D L₀.lineClass) := by
    simp only [D, along_div, along_mul, along_along, whisker_exchange]
  have hfield : along ((A ⊗ A) ◁ (s ≫ j)) (D L₀.lineClass) = 1 := by
    rw [← hnatD, MonoidalCategory.whiskerLeft_comp, ← along_along, hL₀j]
    exact div_eq_one.2 (mk_eq_mk_iff.2 (hL _ _ s).2)
  have hpoint : along ((A ⊗ A) ◁ retractionPoint ψ hψ) (D L₀.lineClass) = 1 :=
    along_retractionPoint_eq_one_of_specializes (D L₀.lineClass) (ρ ≫ χ) (by
      convert hfield using 4
      exact Over.OverMorphism.ext (Spec.map_comp ρ χ)) hψ (hker.le.trans hle)
  rw [← hnatD] at hpoint
  exact ⟨L₀.bundle.2.pullback _, mk_eq_mk_iff.1 (div_eq_one.1 hpoint)⟩

end AlgebraicGeometry
