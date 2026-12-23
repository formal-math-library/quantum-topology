/-
Localizations and maps over a base that admits no nontrivial transformations in a class.
-/
import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalenceCriterion
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Localizations over a base

Restriction along a localization `f : X ⟶ L` is full and faithful on the classes of
transformations.  Let `q : V ⟶ S` lift invertible transformations, and let two transformations
into `S` with the same class be equal.  Then maps out of `X` over `S` that invert the class extend
along `f` to maps over `S`, and transformations over `S` between the restrictions come from
transformations over `S`.

## Main definitions and results

* `InfinityCat.exists_cylinderHom_whiskerRight_eq`, `InfinityCat.cylinderHom_eq_of_whiskerRight`
* `InfinityCat.exists_extension_over`: extension over the base.
* `InfinityCat.exists_transformation_over`: transformations over the base extend.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open SSet.Truncated (HomotopyCategory₂)
open HomologyTheories (cylinderHom cylinderHom_fst cylinderHom_comp_iff exists_cylinderHom_eq)

noncomputable section

namespace InfinityCat

variable {X L Y Z S V : SSet.{u}}

/-- Two edges of a quasicategory have the same class in one homotopy category exactly when they
have in the other. -/
theorem homMk_eq_homMk_iff [Quasicategory Y] {x y : Y _⦋0⦌} (a b : Edge x y) :
    Truncated.HomotopyCategory.homMk a.toTruncated =
        Truncated.HomotopyCategory.homMk b.toTruncated ↔
      HomotopyCategory₂.homMk a.toTruncated = HomotopyCategory₂.homMk b.toTruncated := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (Truncated.HomotopyCategory.toClasses ((truncation 2).obj Y)).map h
    exact (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).symm.trans
      (h'.trans (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _))
  · obtain ⟨s⟩ : Nonempty (Truncated.Edge.CompStruct a.toTruncated
        (Truncated.Edge.id _) b.toTruncated) :=
      Truncated.Edge.CompStruct.nonempty_iff.2
        (((congrArg (_ ≫ ·) (HomotopyCategory₂.homMk_id _)).trans (Category.comp_id _)).trans h)
    have hs := Truncated.HomotopyCategory.homMk_comp_homMk s
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans hs)

/-- Equality of classes of parallel edges does not depend on the names of their ends. -/
theorem homMk_eq_of_edge_eq [Quasicategory Y] {x y x' y' : Y _⦋0⦌} {a b : Edge x y}
    {a' b' : Edge x' y'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : HomotopyCategory₂.homMk a.toTruncated = HomotopyCategory₂.homMk b.toTruncated) :
    HomotopyCategory₂.homMk a'.toTruncated = HomotopyCategory₂.homMk b'.toTruncated := by
  obtain rfl : x = x' := by rw [← a.src_eq, ← a'.src_eq, ha]
  obtain rfl : y = y' := by rw [← a.tgt_eq, ← a'.tgt_eq, ha]
  obtain rfl : a = a' := Edge.ext ha
  obtain rfl : b = b' := Edge.ext hb
  exact h

/-- A whiskered transformation is the restriction of the transformation. -/
theorem funEdge_whiskerRight_edge (w : X ⟶ L) {f g : L ⟶ Y} (a : L ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ a = f) (h₁ : ι₁ ≫ a = g) {f' g' : X ⟶ Y}
    (h₀' : ι₀ ≫ w ▷ Δ[1] ≫ a = f') (h₁' : ι₁ ≫ w ▷ Δ[1] ≫ a = g') :
    (funEdge (w ▷ Δ[1] ≫ a) h₀' h₁').edge = ((funEdge a h₀ h₁).map ((pre w).app Y)).edge := by
  show yonedaEquiv (curry (w ▷ Δ[1] ≫ a)) = ((pre w).app Y).app _ (yonedaEquiv (curry a))
  rw [← yonedaEquiv_comp, curry_pre_app]

section Whiskering

variable [Quasicategory Y] (w : X ⟶ L) {φ φ' : L ⟶ Y}

/-- When restriction is full, classes of transformations between restrictions come from classes of
transformations. -/
theorem exists_cylinderHom_whiskerRight_eq [hfull : (hoFunctor.map ((pre w).app Y)).toFunctor.Full]
    (b : X ⊗ Δ[1] ⟶ Y) (b₀ : ι₀ ≫ b = w ≫ φ) (b₁ : ι₁ ≫ b = w ≫ φ') :
    ∃ (a : L ⊗ Δ[1] ⟶ Y) (a₀ : ι₀ ≫ a = φ) (a₁ : ι₁ ≫ a = φ'),
      cylinderHom (w ▷ Δ[1] ≫ a) (by rw [ι₀_comp_assoc, a₀]) (by rw [ι₁_comp_assoc, a₁]) =
        cylinderHom b b₀ b₁ := by
  let e : Edge (((pre w).app Y).app _ (homVertex_o φ)) (((pre w).app Y).app _ (homVertex_o φ')) :=
    Edge.mk (funEdge b b₀ b₁).edge
      ((funEdge b b₀ b₁).src_eq.trans (pre_app_homVertex w φ).symm)
      ((funEdge b b₀ b₁).tgt_eq.trans (pre_app_homVertex w φ').symm)
  obtain ⟨m, hm⟩ := hfull.map_surjective
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom L).obj Y)) (homVertex_o φ))
    (Y := Truncated.HomotopyCategory.mk (homVertex_o φ'))
    (Truncated.HomotopyCategory.homMk e.toTruncated)
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨a, a₀, a₁, ha⟩ := exists_cylinderHom_eq (X := L) (Y := Y)
    (HomotopyCategory₂.homMk ε.toTruncated)
  refine ⟨a, a₀, a₁, homMk_eq_of_edge_eq (a := (funEdge a a₀ a₁).map ((pre w).app Y)) (b := e)
    (funEdge_whiskerRight_edge w a a₀ a₁ _ _).symm rfl ((homMk_eq_homMk_iff _ _).1 ?_)⟩
  refine Eq.trans ?_ hm
  exact (congrArg (hoFunctor.map ((pre w).app Y)).toFunctor.map ((homMk_eq_homMk_iff _ _).2 ha) :)

/-- When restriction is faithful, transformations with the same restricted class have the same
class. -/
theorem cylinderHom_eq_of_whiskerRight [(hoFunctor.map ((pre w).app Y)).toFunctor.Faithful]
    {a b : L ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = φ) (a₁ : ι₁ ≫ a = φ') (b₀ : ι₀ ≫ b = φ)
    (b₁ : ι₁ ≫ b = φ') {f f' : X ⟶ Y} (hf : w ≫ φ = f) (hf' : w ≫ φ' = f')
    (h : cylinderHom (w ▷ Δ[1] ≫ a) (f := f) (g := f') (by rw [ι₀_comp_assoc, a₀, hf])
        (by rw [ι₁_comp_assoc, a₁, hf']) =
      cylinderHom (w ▷ Δ[1] ≫ b) (by rw [ι₀_comp_assoc, b₀, hf])
        (by rw [ι₁_comp_assoc, b₁, hf'])) :
    cylinderHom a a₀ a₁ = cylinderHom b b₀ b₁ :=
  (homMk_eq_homMk_iff _ _).1 ((hoFunctor.map ((pre w).app Y)).toFunctor.map_injective
    (((homMk_eq_homMk_iff _ _).2 (homMk_eq_of_edge_eq
      (a' := (funEdge a a₀ a₁).map ((pre w).app Y))
      (b' := (funEdge b b₀ b₁).map ((pre w).app Y)) (funEdge_whiskerRight_edge w a a₀ a₁ _ _)
      (funEdge_whiskerRight_edge w b b₀ b₁ _ _) h)) :))

/-- When restriction is full and faithful, a transformation whose restriction is invertible is
invertible. -/
theorem isInvertibleTransformation_of_whiskerRight
    [(hoFunctor.map ((pre w).app Y)).toFunctor.Full]
    [(hoFunctor.map ((pre w).app Y)).toFunctor.Faithful] (a : L ⊗ Δ[1] ⟶ Y)
    (a₀ : ι₀ ≫ a = φ) (a₁ : ι₁ ≫ a = φ') {f f' : X ⟶ Y} (hf : w ≫ φ = f) (hf' : w ≫ φ' = f')
    [IsIso (cylinderHom (w ▷ Δ[1] ≫ a) (f := f) (g := f') (by rw [ι₀_comp_assoc, a₀, hf])
      (by rw [ι₁_comp_assoc, a₁, hf']))] :
    IsInvertibleTransformation a := by
  subst hf hf'
  obtain ⟨b, b₀, b₁, hb⟩ := exists_cylinderHom_eq (inv (cylinderHom (w ▷ Δ[1] ≫ a)
    (f := w ≫ φ) (g := w ≫ φ') (ι₀_comp_assoc w a |>.trans (congrArg (w ≫ ·) a₀))
    (ι₁_comp_assoc w a |>.trans (congrArg (w ≫ ·) a₁))))
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cylinderHom_whiskerRight_eq w b b₀ b₁
  have key : ∀ {ψ ψ' : L ⟶ Y} {d d' : L ⊗ Δ[1] ⟶ Y} (d₀ : ι₀ ≫ d = ψ) (d₁ : ι₁ ≫ d = ψ')
      (d₀' : ι₀ ≫ d' = ψ') (d₁' : ι₁ ≫ d' = ψ),
      cylinderHom (w ▷ Δ[1] ≫ d) (f := w ≫ ψ) (g := w ≫ ψ') (by rw [ι₀_comp_assoc, d₀])
          (by rw [ι₁_comp_assoc, d₁]) ≫
        cylinderHom (w ▷ Δ[1] ≫ d') (g := w ≫ ψ) (by rw [ι₀_comp_assoc, d₀'])
          (by rw [ι₁_comp_assoc, d₁']) = 𝟙 _ →
      cylinderHom d d₀ d₁ ≫ cylinderHom d' d₀' d₁' = 𝟙 _ := by
    intro ψ ψ' d d' d₀ d₁ d₀' d₁' h
    obtain ⟨k, k₀, k₁, hk⟩ := exists_cylinderHom_eq (cylinderHom d d₀ d₁ ≫ cylinderHom d' d₀' d₁')
    rw [← hk, ← cylinderHom_fst ψ (ι₀_fst_assoc _ ψ) (ι₁_fst_assoc _ ψ)]
    refine cylinderHom_eq_of_whiskerRight w k₀ k₁ (ι₀_fst_assoc _ ψ) (ι₁_fst_assoc _ ψ)
      rfl rfl ?_
    refine (HomologyTheories.cylinderHom_whiskerRight_comp w d₀ d₁ d₀' d₁' k₀ k₁ rfl rfl rfl
      hk.symm).symm.trans (h.trans ?_)
    simp only [whiskerRight_fst_assoc, cylinderHom_fst]
  exact HomologyTheories.isInvertibleTransformation_of_isIso_cylinderHom a a₀ a₁
    ⟨cylinderHom c c₀ c₁, key a₀ a₁ c₀ c₁ (by rw [hc, hb, IsIso.hom_inv_id]),
      key c₀ c₁ a₀ a₁ (by rw [hc, hb, IsIso.inv_hom_id])⟩

end Whiskering

/-- Transformations with equal classes keep equal classes after composition with a map. -/
theorem cylinderHom_postcomp_congr [Quasicategory Y] [Quasicategory Z] (ψ : Y ⟶ Z)
    {f g : X ⟶ Y} {a b : X ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g) (h : cylinderHom a a₀ a₁ = cylinderHom b b₀ b₁)
    {f' g' : X ⟶ Z} (hf : f ≫ ψ = f') (hg : g ≫ ψ = g') :
    cylinderHom (a ≫ ψ) (f := f') (g := g') (by rw [← Category.assoc, a₀, hf])
        (by rw [← Category.assoc, a₁, hg]) =
      cylinderHom (b ≫ ψ) (by rw [← Category.assoc, b₀, hf])
        (by rw [← Category.assoc, b₁, hg]) := by
  have h' := HomologyTheories.cylinderHom_postcomp_comp ψ a₀ a₁ (ι₀_fst_assoc _ g)
    (ι₁_fst_assoc _ g) b₀ b₁ hf hg hg (by rw [cylinderHom_fst, Category.comp_id, h])
  simp only [Category.assoc, hg, cylinderHom_fst, Category.comp_id] at h'
  exact h'

/-- A map lifts invertible transformations: every one of them starting at the image of a map
lifts to one starting at the map. -/
abbrev LiftsInvertibleTransformations (q : V ⟶ S) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (φ : A ⟶ V) (β : A ⊗ Δ[1] ⟶ S), ι₀ ≫ β = φ ≫ q →
    IsInvertibleTransformation β →
      ∃ M : A ⊗ Δ[1] ⟶ V, M ≫ q = β ∧ ι₀ ≫ M = φ ∧ IsInvertibleTransformation M

/-- Only constant transformations into `S` have the class of an identity. -/
abbrev HasRigidTransformations (S : SSet.{u}) [Quasicategory S] : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (g : A ⟶ S) (a : A ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ a = g) (h₁ : ι₁ ≫ a = g),
    cylinderHom a h₀ h₁ = 𝟙 _ → a = fst A Δ[1] ≫ g

variable [Quasicategory V] [Quasicategory S] {W : X _⦋1⦌ → Prop} {f : X ⟶ L}
  (hf : IsLocalizationAt W f) (q : V ⟶ S) (hS : HasRigidTransformations S)

include hf hS

/-- A map over the base that inverts the class extends along a localization to a map over the
base, up to an invertible transformation over the base. -/
theorem exists_extension_over (hq : LiftsInvertibleTransformations q) (p : L ⟶ S) (h : X ⟶ V)
    (hh : h ≫ q = f ≫ p) (hW : LocalizationExistence.InvertsEdges W h) :
    ∃ (φ : L ⟶ V) (a : X ⊗ Δ[1] ⟶ V), φ ≫ q = p ∧ ι₀ ≫ a = f ≫ φ ∧ ι₁ ≫ a = h ∧
      a ≫ q = fst X Δ[1] ≫ f ≫ p ∧ IsInvertibleTransformation a := by
  have := (hf.2 S inferInstance).1
  have := (hf.2 S inferInstance).2.1
  obtain ⟨φ₀, hφ₀⟩ := CobordismGeneral.Localisation.exists_extension hf inferInstance h hW
  obtain ⟨H, H₀, H₁, hH⟩ := ((areNaturallyEquivalent_iff_vertexIso :
    AreNaturallyEquivalent (f ≫ φ₀) h ↔ NatEquiv (f ≫ φ₀) h)).2 hφ₀
  have := HomologyTheories.isIso_cylinderHom H H₀ H₁ hH
  have Hq₀ : ι₀ ≫ H ≫ q = f ≫ φ₀ ≫ q := by rw [← Category.assoc, H₀, Category.assoc]
  have Hq₁ : ι₁ ≫ H ≫ q = f ≫ p := by rw [← Category.assoc, H₁, hh]
  have := HomologyTheories.isIso_cylinderHom_postcomp q H₀ H₁ (Category.assoc f φ₀ q) hh Hq₀ Hq₁
  obtain ⟨β, β₀, β₁, hβ⟩ := exists_cylinderHom_whiskerRight_eq f (H ≫ q) Hq₀ Hq₁
  have : IsIso (cylinderHom (f ▷ Δ[1] ≫ β) (f := f ≫ φ₀ ≫ q) (g := f ≫ p)
      (by rw [ι₀_comp_assoc, β₀]) (by rw [ι₁_comp_assoc, β₁])) := hβ ▸ inferInstance
  have hβi := isInvertibleTransformation_of_whiskerRight f β β₀ β₁ rfl rfl
  obtain ⟨M, hMq, M₀, hM⟩ := hq φ₀ β β₀ hβi
  have hp : (ι₁ ≫ M) ≫ q = p := by rw [Category.assoc, hMq, β₁]
  have := HomologyTheories.isIso_cylinderHom M M₀ rfl hM
  have fM₀ : ι₀ ≫ f ▷ Δ[1] ≫ M = f ≫ φ₀ := by rw [ι₀_comp_assoc, M₀]
  have fM₁ : ι₁ ≫ f ▷ Δ[1] ≫ M = f ≫ ι₁ ≫ M := by rw [ι₁_comp_assoc]
  have := HomologyTheories.isIso_cylinderHom_whiskerRight f M₀ rfl rfl rfl fM₀ fM₁
  obtain ⟨a, a₀, a₁, ha⟩ :=
    exists_cylinderHom_eq (inv (cylinderHom _ fM₀ fM₁) ≫ cylinderHom H H₀ H₁)
  have : IsIso (cylinderHom a a₀ a₁) := ha ▸ inferInstance
  refine ⟨ι₁ ≫ M, a, hp, a₀, a₁, hS (f ≫ p) (a ≫ q) (by rw [← Category.assoc, a₀,
    Category.assoc, hp]) (by rw [← Category.assoc, a₁, hh]) ?_,
    HomologyTheories.isInvertibleTransformation_of_isIso_cylinderHom a a₀ a₁ inferInstance⟩
  have hcomp := HomologyTheories.cylinderHom_postcomp_comp q fM₀ fM₁ a₀ a₁ H₀ H₁
    (Category.assoc f φ₀ q) ((Category.assoc f _ q).trans (congrArg (f ≫ ·) hp)) hh
    (by rw [ha, IsIso.hom_inv_id_assoc])
  simp only [Category.assoc, hMq] at hcomp
  rw [← hβ] at hcomp
  exact (cancel_epi _).1 (hcomp.trans (Category.comp_id _).symm)

/-- An invertible transformation over the base between restrictions along a localization comes
from one over the base between the maps. -/
theorem exists_transformation_over {p : L ⟶ S} {φ φ' : L ⟶ V} (hφ : φ ≫ q = p)
    (hφ' : φ' ≫ q = p) (α : X ⊗ Δ[1] ⟶ V) (α₀ : ι₀ ≫ α = f ≫ φ) (α₁ : ι₁ ≫ α = f ≫ φ')
    (hαq : α ≫ q = fst X Δ[1] ≫ f ≫ p) (hα : IsInvertibleTransformation α) :
    ∃ γ : L ⊗ Δ[1] ⟶ V, ι₀ ≫ γ = φ ∧ ι₁ ≫ γ = φ' ∧ γ ≫ q = fst L Δ[1] ≫ p ∧
      IsInvertibleTransformation γ := by
  have := (hf.2 V inferInstance).1
  have := (hf.2 V inferInstance).2.1
  have := (hf.2 S inferInstance).2.1
  have := HomologyTheories.isIso_cylinderHom α α₀ α₁ hα
  obtain ⟨γ, γ₀, γ₁, hγ⟩ := exists_cylinderHom_whiskerRight_eq f α α₀ α₁
  have : IsIso (cylinderHom (f ▷ Δ[1] ≫ γ) (f := f ≫ φ) (g := f ≫ φ')
      (by rw [ι₀_comp_assoc, γ₀]) (by rw [ι₁_comp_assoc, γ₁])) := hγ ▸ inferInstance
  refine ⟨γ, γ₀, γ₁, hS p (γ ≫ q) (by rw [← Category.assoc, γ₀, hφ])
    (by rw [← Category.assoc, γ₁, hφ']) ?_,
    isInvertibleTransformation_of_whiskerRight f γ γ₀ γ₁ rfl rfl⟩
  rw [← cylinderHom_fst p (ι₀_fst_assoc _ p) (ι₁_fst_assoc _ p)]
  refine cylinderHom_eq_of_whiskerRight f _ _ (ι₀_fst_assoc _ p) (ι₁_fst_assoc _ p)
    rfl rfl ?_
  have h' := cylinderHom_postcomp_congr q _ _ α₀ α₁ hγ ((Category.assoc f φ q).trans
    (congrArg (f ≫ ·) hφ)) ((Category.assoc f φ' q).trans (congrArg (f ≫ ·) hφ'))
  simp only [Category.assoc, hαq, whiskerRight_fst_assoc, cylinderHom_fst] at h' ⊢
  exact h'

end InfinityCat

end
