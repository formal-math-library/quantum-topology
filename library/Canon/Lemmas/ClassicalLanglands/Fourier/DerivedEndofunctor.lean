import Canon.Lemmas.Algebra.Homology.DerivedCategory.ForgetfulEquivalence
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.ClassicalLanglands.Fourier.PushforwardEndofunctor

/-!
# Endofunctors over the direct image along the universal extension

Let `π : S ⟶ B` be an affine flat homomorphism of group schemes over a ring, with `B` separated
and no functions on `S` but constants.  An endofunctor with a right adjoint of the derived category
of quasi-coherent modules on `S` that commutes with `π_*` is an equivalence: on every inverse image
it is the twist by an endomorphism of `S` over `B`, a translation.  For the forgetful map of the
moduli of line bundles with connection this gives the Fourier transform from the abelian one.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isEquivalence_of_pushforward_comp`
-/

universe w w' u

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


/-- The direct image along an affine morphism is faithful on quasi-coherent modules. -/
theorem faithful_qcPushforward_of_isAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    (qcPushforward f).Faithful where
  map_injective {M N} a b h := by
    refine InducedCategory.hom_ext (hom_ext _ _ fun V => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have : M.obj.IsQuasicoherent := M.property
    choose U hU hzU using fun z : V => show ∃ U : Y.Opens, IsAffineOpen U ∧ f z.1 ∈ U by
      obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f z.1) trivial
      exact ⟨U, hU, hz⟩
    choose g hgV hzg using fun z : V => ((hU z).preimage f).exists_basicOpen_le ⟨z.1, z.2⟩ (hzU z)
    let G : TopCat.Sheaf Ab X := ⟨_, N.obj.isSheaf⟩
    refine G.eq_of_locally_eq' (fun z : V => X.basicOpen (g z)) V
      (fun z => homOfLE (hgV z)) (fun z hz => TopologicalSpace.Opens.mem_iSup.2
        ⟨⟨z, hz⟩, hzg ⟨z, hz⟩⟩) _ _ fun z => ?_
    change N.obj.res (hgV z) (a.hom.app V x) = N.obj.res (hgV z) (b.hom.app V x)
    rw [res_app, res_app]
    let W := f ⁻¹ᵁ U z
    obtain ⟨n, t, ht⟩ := (isLocalizingOn_of_isAffineOpen (M := M.obj)
      ((hU z).preimage f)).exists_lift (g z) (M.obj.res (hgV z) x)
    have hab : a.hom.app W t = b.hom.app W t := congr(($h).hom.app (U z) t)
    have hg : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le (g z))).op (g z) ^ n) :=
      (X.toRingedSpace.isUnit_res_basicOpen (g z)).pow n
    refine hg.smul_left_cancel.1 ?_
    rw [← Hom.app_smul, ← Hom.app_smul, ← ht, ← res_app, ← res_app, hab]

/-- The unit on quasi-coherent modules is the unit on modules. -/
theorem qcUnit_app_hom {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (N : (qcProp Y).FullSubcategory) :
    ((qcPullbackPushforwardAdjunction f).unit.app N).hom =
      (pullbackPushforwardAdjunction f).unit.app N.obj := by
  have h := (pullbackPushforwardAdjunction f).map_restrictFullyFaithful_unit_app
    (iC := (qcProp Y).ι) (iD := (qcProp X).ι) (L := qcPullback f) (R := qcPushforward f)
    (qcProp Y).fullyFaithfulι (qcProp X).fullyFaithfulι (Iso.refl _) (Iso.refl _) N
  refine h.trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((pushforward f).map_id _)).trans
    (Category.id_comp _))).trans ?_
  exact Category.comp_id _

/-- **Endofunctors over the direct image along an affine homomorphism are equivalences.** -/
theorem isEquivalence_of_pushforward_comp {k : Type u} [CommRing k]
    {S B : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj B] (π : S ⟶ B) [IsMonHom π]
    [IsAffineHom π.left] [Flat π.left] [B.left.IsSeparated]
    (hΓ : Function.Surjective (S.hom.appTop : _ → Γ(S.left, ⊤)))
    [HasDerivedCategory.{w} (qcProp S.left).FullSubcategory]
    [HasDerivedCategory.{w'} (qcProp B.left).FullSubcategory]
    {φ r : DerivedCategory (qcProp S.left).FullSubcategory ⥤
      DerivedCategory (qcProp S.left).FullSubcategory} (adj : φ ⊣ r)
    (γ : (qcPushforward π.left).mapDerivedCategory ≅
      φ ⋙ (qcPushforward π.left).mapDerivedCategory) : φ.IsEquivalence := by
  have := faithful_qcPushforward_of_isAffineHom π.left
  refine DerivedCategory.isEquivalence_of_forgetful (qcPullbackPushforwardAdjunction π.left) adj γ
    fun Φ γ₀ N ν hν => ?_
  have hend : ∀ f : S.left ⟶ S.left, f ≫ π.left = π.left → IsIso f := fun f hf => by
    let g : S ⟶ S := Over.homMk f (by rw [← Over.w π, ← Category.assoc, hf])
    have := isIso_of_endomorphism_over π hΓ g (Over.OverMorphism.ext hf)
    exact inferInstanceAs (IsIso ((Over.forget _).map g))
  have : N.obj.IsQuasicoherent := N.property
  refine isIso_of_pushforward_endofunctor π.left Φ γ₀ hend (N := N.obj) (Iso.refl _) ν
    fun W n => ?_
  have h : ν.hom.app (π.left ⁻¹ᵁ W.1)
      (((qcPullbackPushforwardAdjunction π.left).unit.app N).hom.app W.1 n) =
      PushforwardEndofunctor.sectionsIso π.left Φ γ₀ _ W.1
        (((qcPullbackPushforwardAdjunction π.left).unit.app N).hom.app W.1 n) :=
    congr(($hν).hom.app W.1 n)
  rw [qcUnit_app_hom] at h
  have e : pullbackSectionHom π.left N.obj (le_refl (π.left ⁻¹ᵁ W.1)) n =
      ((pullbackPushforwardAdjunction π.left).unit.app N.obj).app W.1 n :=
    res_self _
  exact (congrArg (ν.hom.app (π.left ⁻¹ᵁ W.1)) e).trans
    (h.trans (congrArg (PushforwardEndofunctor.sectionsIso π.left Φ γ₀ _ W.1) e.symm))

end AlgebraicGeometry.Scheme.Modules
