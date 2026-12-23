/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.CurveParameter
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.CurveGrassmannian
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Rigid

/-!
# Maps between trivialised families

A bundle on a family of curves with a trivialisation away from a point has no automorphisms, so that
there is at most one map over a map of bases, and it exists if and only if the isomorphism classes
correspond.

## Main results

* `ClassicalLanglands.CurveGrassmannian.Hom.ext_base`: a map is determined by its map of bases.
* `ClassicalLanglands.CurveGrassmannian.exists_hom_iff`: a map exists if the classes correspond.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- The complement of a point with a uniformiser is schematically dense in a family of curves. -/
theorem AlgebraicGeometry.IsUniformizerAt.isFlatlyDense_punctureAt [LocallyOfFiniteType X.hom]
    (ht : IsUniformizerAt x t) (S : Over (Spec (CommRingCat.of k))) :
    IsFlatlyDense (punctureAt x S) := by
  obtain ⟨A, _, _, w, -, t₀, hw, hpar, -, -, hxw, hzero⟩ := ht.exists_parameterChart
  have : Flat (fst X S).left := inferInstanceAs (Flat (pullback.fst X.hom S.hom))
  refine IsFlatlyDense.preimage (U := ⟨{ratPointImage x}ᶜ,
    (isClosed_singleton_ratPointImage x).isOpen_compl⟩) ?_ _
  refine @isFlatlyDense_of_cover _ _ Unit (fun _ => .of A) (fun _ => w.left) (fun _ => hw)
    (fun _ => t₀) (fun _ a b hab => sub_eq_zero.1 (hpar.regular _ ?_))
    (fun _ p hp h => hp ((hzero p).1 h))
    fun y => or_iff_not_imp_left.2 fun hy => ⟨(), (of_not_not hy : y = ratPointImage x) ▸ hxw⟩
  rw [mul_sub]
  exact sub_eq_zero.2 hab

namespace ClassicalLanglands.CurveGrassmannian

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The family over `S` given by a torsor with a trivialisation. -/
abbrev ofTorsor {S : Over (Spec (CommRingCat.of k))}
    (a : TrivialisedTorsor G (openInclusion (punctureAt x S))) : CurveGrassmannian x G where
  bundle := ⟨S, a.torsor⟩
  triv := a.triv
  triv_proj := a.triv_proj

/-- The torsor with a trivialisation of a family. -/
abbrev toTorsor (z : CurveGrassmannian x G) :
    TrivialisedTorsor G (openInclusion (punctureAt x z.bundle.base)) :=
  ⟨z.bundle.torsor, z.triv, z.triv_proj⟩

/-- The inverse image of the complement of a point in a family of curves. -/
theorem punctureAt_eq_preimage {S S' : Over (Spec (CommRingCat.of k))} (f : S' ⟶ S) :
    punctureAt x S' = (X ◁ f).left ⁻¹ᵁ punctureAt x S := by
  rw [punctureAt, punctureAt, ← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

/-- **There is a map over a map of bases if and only if the classes correspond.** -/
theorem exists_hom_iff {a b : CurveGrassmannian x G} (f : a.bundle.base ⟶ b.bundle.base) :
    (∃ m : a ⟶ b, Bun.Hom.base m.map = f) ↔
      b.toTorsor.toClass.pullbackOpen (X ◁ f) (punctureAt_eq_preimage f).le =
        a.toTorsor.toClass := by
  have h : b.toTorsor.toClass.pullbackOpen (X ◁ f) (punctureAt_eq_preimage f).le =
    (b.toTorsor.pullback (X ◁ f) (punctureMap x f) (punctureMap_comp f)).toClass := rfl
  rw [h]
  constructor
  · rintro ⟨m, rfl⟩
    exact (TrivialisedTorsor.toClass_eq_pullback (a := b.toTorsor) (b := a.toTorsor)
      (punctureMap_comp _) (Bun.Hom.map m.map).hom
      (Bun.Hom.map m.map).isPullback (Bun.Hom.map m.map).act_hom m.triv_map).symm
  · intro h
    obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h.symm
    have hp := (b.toTorsor.pullback_triv_fst (X ◁ f) (punctureMap x f) (punctureMap_comp f))
    exact ⟨⟨⟨f, (SchemeTorsor.MapOver.ofIso e).compOver (.ofPullback _ _) (Category.id_comp _)⟩,
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans hp)⟩, rfl⟩

variable [LocallyOfFiniteType X.hom] [IsAffine G.left]

/-- **A map of trivialised families is determined by its map of bases.** -/
theorem Hom.ext_base (ht : IsUniformizerAt x t) {a b : CurveGrassmannian x G} {f g : a ⟶ b}
    (h : Bun.Hom.base f.map = Bun.Hom.base g.map) : f = g := by
  obtain ⟨⟨f₀, f₁⟩, hf⟩ := f
  obtain ⟨⟨g₀, g₁⟩, hg⟩ := g
  obtain rfl : f₀ = g₀ := h
  have hU := ht.isFlatlyDense_punctureAt a.bundle.base
  have hQ := b.bundle.torsor.isPullback_pullbackFst (X ◁ f₀)
  let u := openRestriction a.bundle.torsor.proj
    (le_rfl : a.bundle.torsor.proj.left ⁻¹ᵁ punctureAt x a.bundle.base ≤ _)
  obtain ⟨γ, hγ⟩ := exists_eq_translate (U := punctureAt x a.bundle.base)
    ⟨a.bundle.torsor, a.triv, a.triv_proj⟩ (openInclusion _) u
    (openRestriction_comp_inclusion _ _).symm
  have h₁ (m : SchemeTorsor.MapOver (X ◁ f₀) a.bundle.torsor b.bundle.torsor)
      (hm : a.triv ≫ m.hom = punctureMap x f₀ ≫ b.triv) :
      openInclusion (a.bundle.torsor.proj.left ⁻¹ᵁ punctureAt x a.bundle.base) ≫ m.hom =
        lift (u ≫ punctureMap x f₀ ≫ b.triv) γ ≫ b.bundle.torsor.act := by
    rw [← hγ, Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc,
      hm]
  have := a.bundle.torsor.flat
  have : Flat a.bundle.torsor.proj.left := this
  have key : hQ.lift f₁.hom a.bundle.torsor.proj f₁.isPullback.w =
      hQ.lift g₁.hom a.bundle.torsor.proj g₁.isPullback.w := by
    refine hU.torsor_hom_ext _ a.bundle.torsor.proj (hQ.lift_snd _ _ _) (hQ.lift_snd _ _ _)
      (hQ.hom_ext ?_ ?_)
    · rw [Category.assoc, hQ.lift_fst, Category.assoc, hQ.lift_fst, h₁ f₁ hf, h₁ g₁ hg]
    · rw [Category.assoc, hQ.lift_snd, Category.assoc, hQ.lift_snd]
  exact Hom.ext (Bun.Hom.ext' rfl ((hQ.lift_fst _ _ _).symm.trans
    ((congrArg (· ≫ _) key).trans (hQ.lift_fst _ _ _))))

end ClassicalLanglands.CurveGrassmannian
