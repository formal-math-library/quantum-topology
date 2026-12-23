/-
Schematic morphisms from affine schemes to stacks with affine diagonal.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Morphisms from affine schemes to a stack with affine diagonal

A morphism from a scheme that is affine over the base to a stack with affine diagonal is affine:
the fibre product with an object over `T` is the scheme of isomorphisms over the product of the
two schemes, which is affine over `T`.

## Main results

* `CategoryTheory.Functor.IsSchematicAt.of_iso`
* `CategoryTheory.Functor.IsSchematicAt.inf_isAffineHom`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  {P : MorphismProperty Scheme.{u}}

/-- Being representable with a property is invariant under isomorphisms. -/
theorem IsSchematicAt.of_iso {x x' : 𝒳} (e : x' ≅ x) (h : p.IsSchematicAt P x) :
    p.IsSchematicAt P x' := fun t => by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := h t
  refine ⟨c, φ ≫ e.inv, ψ, ⟨BinaryFan.IsLimit.mk _
    (fun f g => (BinaryFan.IsLimit.lift' hc (f ≫ e.hom) g).1) (fun f g => ?_)
    (fun f g => (BinaryFan.IsLimit.lift' hc (f ≫ e.hom) g).2.2) (fun f g χ h₁ h₂ => ?_)⟩, hψ⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv)
      (BinaryFan.IsLimit.lift' hc (f ≫ e.hom) g).2.1).trans (by simp))
  · refine BinaryFan.IsLimit.hom_ext hc
      (Eq.trans ?_ (BinaryFan.IsLimit.lift' hc (f ≫ e.hom) g).2.1.symm)
      (h₂.trans (BinaryFan.IsLimit.lift' hc (f ≫ e.hom) g).2.2.symm)
    simp [← h₁]

set_option backward.isDefEq.respectTransparency.types false in
/-- **A schematic morphism from a scheme affine over the base to a stack with affine diagonal is
affine.** -/
theorem IsSchematicAt.inf_isAffineHom [p.IsFiberedInGroupoids] [P.RespectsIso]
    (hΔ : p.HasSchematicDiagonal @IsAffineHom) {x : 𝒳} [IsAffineHom (p.obj x).hom]
    (h : p.IsSchematicAt P x) : p.IsSchematicAt (@IsAffineHom ⊓ P) x := fun t => by
  obtain ⟨d, φ, ψ, ⟨hd⟩, hψ⟩ := h t
  let Q : Over B :=
    Over.mk (pullback.fst (p.obj x).hom (p.obj t).hom ≫ (p.obj x).hom)
  let q₁ : Q ⟶ p.obj x := Over.homMk (pullback.fst _ _) rfl
  let q₂ : Q ⟶ p.obj t := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have ha : p.obj (restrict p x q₁) = Q := restrict_obj p x q₁
  have hb : p.obj (restrict p t q₂) = Q := restrict_obj p t q₂
  obtain ⟨c, α, β, hαβ, hα, huniv⟩ := hΔ _ _ (ha.trans hb.symm)
  let φ' : c ⟶ x := α ≫ restrictMap p x q₁
  let ψ' : c ⟶ t := β ≫ restrictMap p t q₂
  have key (z : 𝒳) (f : z ⟶ x) (g : z ⟶ t) : ∃! χ : z ⟶ c, χ ≫ φ' = f ∧ χ ≫ ψ' = g := by
    let l : p.obj z ⟶ Q := Over.homMk
      (pullback.lift (p.map f).left (p.map g).left ((Over.w _).trans (Over.w _).symm))
      ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w _))
    have hl₁ : l ≫ q₁ = p.map f :=
      Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have hl₂ : l ≫ q₂ = p.map g :=
      Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := huniv z (toRestrict f l hl₁) (toRestrict g l hl₂) (by simp)
    refine ⟨χ, ⟨by rw [← Category.assoc, h₁, toRestrict_comp],
      by rw [← Category.assoc, h₂, toRestrict_comp]⟩, fun χ' ⟨h₁', h₂'⟩ => hu χ' ?_⟩
    have hbase : p.map (χ' ≫ α) ≫ eqToHom ha = l := by
      refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
      · refine Eq.trans ?_ (congrArg (fun v => v.left) hl₁).symm
        have := congrArg (fun v => (p.map v).left) h₁'
        simpa [φ', q₁, map_restrictMap] using this
      · refine Eq.trans ?_ (congrArg (fun v => v.left) hl₂).symm
        have := congrArg (fun v => (p.map v).left) h₂'
        simpa [ψ', q₂, map_restrictMap, ← hαβ] using this
    refine ⟨restrict_hom_ext ?_ ?_, restrict_hom_ext ?_ ?_⟩
    · simp [← hbase]
    · rw [toRestrict_comp, Category.assoc]
      exact h₁'
    · simp [← hbase, ← hαβ]
    · rw [toRestrict_comp, Category.assoc]
      exact h₂'
  have hc : IsLimit (BinaryFan.mk φ' ψ') := BinaryFan.IsLimit.mk _
    (fun f g => (key _ f g).choose)
    (fun f g => (key _ f g).choose_spec.1.1) (fun f g => (key _ f g).choose_spec.1.2)
    (fun f g χ h₁ h₂ => (key _ f g).choose_spec.2 χ ⟨h₁, h₂⟩)
  refine ⟨c, φ', ψ', ⟨hc⟩, ?_, ?_⟩
  · have hq : IsAffineHom q₂.left :=
      MorphismProperty.pullback_snd (P := (@IsAffineHom : MorphismProperty Scheme.{u})) _ _
        ‹IsAffineHom (p.obj x).hom›
    have hψ' : (p.map ψ').left = (p.map α).left ≫
        (eqToHom (ha.trans hb.symm)).left ≫ (eqToHom hb).left ≫ q₂.left := by
      simp [ψ', map_restrictMap, ← hαβ]
    have := hα
    have : IsIso (eqToHom (ha.trans hb.symm)).left :=
      inferInstanceAs (IsIso ((Over.forget B).map (eqToHom (ha.trans hb.symm))))
    have : IsIso (eqToHom hb).left :=
      inferInstanceAs (IsIso ((Over.forget B).map (eqToHom hb)))
    rw [hψ']
    infer_instance
  · let e := hc.conePointUniqueUpToIso hd
    have he : e.hom ≫ ψ = ψ' :=
      hc.conePointUniqueUpToIso_hom_comp hd ⟨WalkingPair.right⟩
    have : IsIso (p.map e.hom).left :=
      inferInstanceAs (IsIso ((p ⋙ Over.forget B).map e.hom))
    rw [← he, Functor.map_comp, Over.comp_left]
    exact (P.cancel_left_of_respectsIso _ _).2 hψ

end CategoryTheory.Functor
