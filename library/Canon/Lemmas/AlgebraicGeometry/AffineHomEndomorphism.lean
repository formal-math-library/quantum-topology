import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Endomorphisms over the target of an affine morphism

For an affine `π : S ⟶ B`, endomorphisms of the rings of functions on the preimages of the affine
opens of `B` that are compatible with restriction and fix the functions of `B` come from an
endomorphism of `S` over `B`.

## Main results

* `AlgebraicGeometry.exists_hom_of_affineOpen_endomorphisms`: the morphism.
* `AlgebraicGeometry.isIso_of_endomorphism_over`: for an affine homomorphism from a group scheme
  without non-constant functions such endomorphisms are invertible.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S B : Scheme.{u}} (π : S ⟶ B) [IsAffineHom π]

/-- **An endomorphism over the base from endomorphisms of functions.** -/
theorem exists_hom_of_affineOpen_endomorphisms
    (θ : ∀ W : B.affineOpens, Γ(S, π ⁻¹ᵁ W.1) ⟶ Γ(S, π ⁻¹ᵁ W.1))
    (hres : ∀ {W W' : B.affineOpens} (h : W'.1 ≤ W.1),
      θ W ≫ S.presheaf.map (homOfLE (π.preimage_mono h)).op =
        S.presheaf.map (homOfLE (π.preimage_mono h)).op ≫ θ W')
    (hbase : ∀ W : B.affineOpens, π.app W.1 ≫ θ W = π.app W.1) :
    ∃ (f : S ⟶ S) (hf : f ≫ π = π), ∀ (W : B.affineOpens),
      f.appLE (π ⁻¹ᵁ W.1) (π ⁻¹ᵁ W.1) (le_of_eq (congrArg (· ⁻¹ᵁ W.1) hf).symm) = θ W := by
  let hV : ∀ W : B.affineOpens, IsAffineOpen (π ⁻¹ᵁ W.1) := fun W => W.2.preimage π
  let g : ∀ W : B.affineOpens, (π ⁻¹ᵁ W.1).toScheme ⟶ S := fun W =>
    (π ⁻¹ᵁ W.1).toSpecΓ ≫ Spec.map (θ W) ≫ (hV W).fromSpec
  have hg : ∀ {W W' : B.affineOpens} (h : W'.1 ≤ W.1),
      S.homOfLE (π.preimage_mono h) ≫ g W = g W' := fun {W W'} h => by
    simp only [g]
    rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, ← Spec.map_comp_assoc, hres h,
      Spec.map_comp_assoc, (hV W).map_fromSpec (hV W')]
  have hcover : IsOpenCover fun W : B.affineOpens => π ⁻¹ᵁ W.1 :=
    eq_top_iff.2 fun x _ => by
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := π x) trivial
      exact Opens.mem_iSup.2 ⟨⟨W, hW⟩, hxW⟩
  let 𝒰 := S.openCoverOfIsOpenCover _ hcover
  have hagree : ∀ W W' : B.affineOpens,
      Limits.pullback.fst (𝒰.f W) (𝒰.f W') ≫ g W = Limits.pullback.snd _ _ ≫ g W' := fun W W' => by
    refine (cancel_epi (isPullback_opens_inf (π ⁻¹ᵁ W.1) (π ⁻¹ᵁ W'.1)).isoPullback.hom).1 ?_
    erw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    refine Scheme.hom_ext_of_forall _ _ fun z => ?_
    obtain ⟨U, hU, hzU, hle⟩ := exists_isAffineOpen_mem_and_subset (U := W.1 ⊓ W'.1)
      (x := π ((π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W'.1).ι z)) ⟨z.2.1, z.2.2⟩
    let O := (π ⁻¹ᵁ W.1 ⊓ π ⁻¹ᵁ W'.1)
    have key : ∀ (Z : B.affineOpens) (hle₀ : O ≤ π ⁻¹ᵁ Z.1) (hUZ : U ≤ Z.1),
        (O.ι ⁻¹ᵁ (π ⁻¹ᵁ U)).ι ≫ S.homOfLE hle₀ ≫ g Z = (O.ι ∣_ (π ⁻¹ᵁ U)) ≫ g ⟨U, hU⟩ :=
      fun Z hle₀ hUZ => by
        have e : (O.ι ⁻¹ᵁ (π ⁻¹ᵁ U)).ι ≫ S.homOfLE hle₀ =
            (O.ι ∣_ (π ⁻¹ᵁ U)) ≫ S.homOfLE (π.preimage_mono hUZ) := by
          rw [← cancel_mono (π ⁻¹ᵁ Z.1).ι]
          simp only [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g Z) e)).trans
          ((Category.assoc _ _ _).trans
            (congrArg ((O.ι ∣_ (π ⁻¹ᵁ U)) ≫ ·) (hg (W := Z) (W' := ⟨U, hU⟩) hUZ)))
    exact ⟨O.ι ⁻¹ᵁ (π ⁻¹ᵁ U), hzU, (key W inf_le_left fun y hy => (hle hy).1).trans
      (key W' inf_le_right fun y hy => (hle hy).2).symm⟩
  let f := 𝒰.glueMorphisms g hagree
  have hfW : ∀ W : B.affineOpens, (π ⁻¹ᵁ W.1).ι ≫ f = g W := fun W =>
    Scheme.Cover.ι_glueMorphisms 𝒰 g hagree W
  have hf : f ≫ π = π := 𝒰.hom_ext _ _ fun W => by
    change (π ⁻¹ᵁ W.1).ι ≫ f ≫ π = (π ⁻¹ᵁ W.1).ι ≫ π
    rw [reassoc_of% hfW W]
    simp only [g, Category.assoc]
    rw [← W.2.SpecMap_appLE_fromSpec π (hV W) le_rfl, ← Scheme.Hom.app_eq_appLE,
      ← Spec.map_comp_assoc, hbase W, Scheme.Hom.app_eq_appLE,
      W.2.SpecMap_appLE_fromSpec π (hV W) le_rfl, IsAffineOpen.toSpecΓ_fromSpec_assoc]
  refine ⟨f, hf, fun W => Spec.map_injective ?_⟩
  rw [← cancel_mono (hV W).fromSpec, (hV W).SpecMap_appLE_fromSpec f (hV W),
    ← (hV W).isoSpec_inv_ι, Category.assoc, hfW W]
  simp [g, ← IsAffineOpen.isoSpec_hom (hV W)]

variable {k : Type u} [CommRing k] {S B : Over (Spec (CommRingCat.of k))}

open MonoidalCategory CartesianMonoidalCategory MonObj Limits

/-- **Endomorphisms over an affine homomorphism are translations.**  If the only functions on the
group scheme `S` are the constants, an endomorphism of `S` over an affine homomorphism `π` to `B`
is invertible: it differs from the identity by a map to the affine kernel, a constant. -/
theorem isIso_of_endomorphism_over [GrpObj S] [GrpObj B] (π : S ⟶ B) [IsMonHom π]
    [IsAffineHom π.left] (hΓ : Function.Surjective (S.hom.appTop : _ → Γ(S.left, ⊤)))
    (f : S ⟶ S) (hf : f ≫ π = π) : IsIso f := by
  let g : S ⟶ S := f * (𝟙 S)⁻¹
  have hg : g ≫ π = toUnit S ≫ η[B] := by
    simp only [g, MonObj.mul_comp, GrpObj.inv_comp, hf, Category.id_comp, mul_inv_cancel]
    rfl
  have hw : g.left ≫ π.left = S.hom ≫ (η[B]).left := congr(($hg).left)
  let h := pullback.lift g.left S.hom hw
  have : IsAffineHom (pullback.snd π.left (η[B]).left) :=
    MorphismProperty.pullback_snd _ _ ‹_›
  have : IsAffine (pullback π.left (η[B]).left) :=
    have : IsAffine (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
    isAffine_of_isAffineHom (pullback.snd π.left (η[B]).left)
  have hh : h = S.hom ≫ (η[S]).left ≫ h := ext_of_isAffine <| ConcreteCategory.hom_ext _ _ fun a => by
    obtain ⟨c, hc⟩ := hΓ (h.appTop a)
    have e : (η[S]).left ≫ S.hom = 𝟙 _ := Over.w (η[S])
    have e' := congr(($e).appTop c)
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] at e' ⊢
    rw [← hc]
    exact congrArg (fun z => S.hom.appTop z) e'.symm
  let c : S ⟶ S := toUnit S ≫ η[S] ≫ g
  have hgc : g = c := Over.OverMorphism.ext <| calc
    g.left = h ≫ pullback.fst _ _ := (pullback.lift_fst _ _ hw).symm
    _ = (S.hom ≫ (η[S]).left ≫ h) ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) hh
    _ = _ := by simp [h, c]
  have hfc : f = c * 𝟙 S := by simp [← hgc, g]
  have hc : ∀ x : S ⟶ S, x ≫ c = c := fun x => by simp [c]
  refine ⟨⟨c⁻¹ * 𝟙 S, ?_, ?_⟩⟩
  · rw [MonObj.comp_mul, GrpObj.comp_inv, hc, Category.comp_id, hfc, inv_mul_cancel_left]
  · rw [hfc, MonObj.comp_mul, hc, Category.comp_id, mul_inv_cancel_left]

end AlgebraicGeometry
