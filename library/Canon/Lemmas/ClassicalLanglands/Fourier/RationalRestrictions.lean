import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Restrictions to rational slices are jointly monic

On a reduced scheme a section of an invertible module vanishes if its pullbacks vanish along
morphisms whose images meet every non-empty open. For `A` smooth and `S` reduced, locally of
finite type over an algebraically closed field, the slices `A × σ` at the rational points `σ` of
`S` are such a family on `A × S`, so two maps into the direct image on `A` of an invertible module
agree if their restrictions to all the slices do.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsInvertible.eq_zero_of_pullbackSection_eq_zero`
* `AlgebraicGeometry.exists_rationalSlice_mem`
* `AlgebraicGeometry.hom_ext_of_rationalSlices`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

variable {X B : Scheme.{u}} [IsReduced X] {L : X.Modules} {J : Type w} {Z : J → Scheme.{u}}
  {f : ∀ j, Z j ⟶ X}

/-- On a reduced scheme a section of an invertible module is zero if its pullbacks along a family
of morphisms whose images meet every non-empty open are zero. -/
theorem IsInvertible.eq_zero_of_pullbackSection_eq_zero (hL : L.IsInvertible)
    (hf : ∀ W : X.Opens, W ≠ ⊥ → ∃ j z, f j z ∈ W) {V : X.Opens} (s : Γ(L, V))
    (hs : ∀ j, pullbackSectionHom (f j) L (le_refl (f j ⁻¹ᵁ V)) s = 0) : s = 0 := by
  choose U hxU e he using hL.exists_isGenerator
  let F : TopCat.Sheaf Ab X := ⟨_, L.isSheaf⟩
  refine F.eq_of_locally_eq' (fun x : X ↦ V ⊓ U x) V (fun x ↦ homOfLE inf_le_left)
    (fun x hx ↦ Opens.mem_iSup.2 ⟨x, hx, hxU x⟩) s 0 fun x ↦ ?_
  refine Eq.trans ?_ (map_zero _).symm
  obtain ⟨g, hg⟩ := (he x _ (inf_le_right : V ⊓ U x ≤ U x)).2 (L.res inf_le_left s)
  have hg₀ : g = 0 := by
    refine eq_zero_of_basicOpen_eq_bot g (by_contra fun hne ↦ ?_)
    obtain ⟨j, z, hz⟩ := hf _ hne
    have hgen := (he x).pullbackSection_of_le (f j) hL.isQuasicoherent
      ((f j).preimage_mono (inf_le_right : V ⊓ U x ≤ U x))
    have h₀ : pullbackSectionHom (f j) L (le_refl (f j ⁻¹ᵁ (V ⊓ U x))) (L.res inf_le_left s) = 0 := by
      rw [pullbackSection_res, ← res_pullbackSection L le_rfl ((f j).preimage_mono inf_le_left),
        hs j]
      exact map_zero _
    have hgz : (f j).app (V ⊓ U x) g = 0 := by
      refine (hgen _ le_rfl).1 ?_
      simp only [res_self, zero_smul]
      rw [← hg, pullbackSection_smul, pullbackSection_res, Scheme.Hom.appLE_eq_app] at h₀
      exact h₀
    have hz' : z ∈ f j ⁻¹ᵁ X.basicOpen g := hz
    rw [Scheme.preimage_basicOpen, hgz, Scheme.basicOpen_zero] at hz'
    exact hz'
  exact hg.symm.trans ((congrArg (· • _) hg₀).trans (zero_smul _ _))

/-- Two maps into a direct image of an invertible module on a reduced scheme are equal if they
agree after pulling back along a family of morphisms whose images meet every non-empty open. -/
theorem IsInvertible.hom_ext_pushforward (hL : L.IsInvertible)
    (hf : ∀ W : X.Opens, W ≠ ⊥ → ∃ j z, f j z ∈ W) (p : X ⟶ B) {M : B.Modules}
    {a b : M ⟶ (pushforward p).obj L}
    (h : ∀ j, a ≫ (pushforward p).map ((pullbackPushforwardAdjunction (f j)).unit.app L) =
      b ≫ (pushforward p).map ((pullbackPushforwardAdjunction (f j)).unit.app L)) : a = b := by
  refine hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun m ↦ sub_eq_zero.1
    (hL.eq_zero_of_pullbackSection_eq_zero hf (V := p ⁻¹ᵁ U)
      (show Γ(L, p ⁻¹ᵁ U) from a.app U m - b.app U m) fun j ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have e := congr(($(h j)).app U m)
  change pullbackSectionHom (f j) L le_rfl (show Γ(L, p ⁻¹ᵁ U) from a.app U m) =
    pullbackSectionHom (f j) L le_rfl (show Γ(L, p ⁻¹ᵁ U) from b.app U m)
  exact congrArg (((Scheme.Modules.pullback (f j)).obj L).res (le_refl (f j ⁻¹ᵁ (p ⁻¹ᵁ U)))) e

end Scheme.Modules

variable {k : Type u} [Field k] {A S : Over (Spec (CommRingCat.of k))}

/-- The product of a smooth and a reduced scheme locally of finite type over a field is reduced. -/
theorem isReduced_tensor_left_of_smooth [Smooth A.hom] [IsReduced S.left]
    [LocallyOfFiniteType S.hom] : IsReduced (A ⊗ S).left :=
  have := GeometricallyReduced.of_smooth A.hom
  have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  inferInstanceAs (IsReduced (Limits.pullback A.hom S.hom))

variable [IsAlgClosed k]

/-- Over an algebraically closed field every non-empty open of a product of schemes locally of
finite type meets a slice at a rational point. -/
theorem exists_rationalSlice_mem [LocallyOfFiniteType A.hom] [LocallyOfFiniteType S.hom]
    (W : (A ⊗ S).left.Opens) (hW : W ≠ ⊥) :
    ∃ (σ : 𝟙_ _ ⟶ S) (z : A.left), ((ρ_ A).inv ≫ A ◁ σ).left z ∈ W := by
  have : LocallyOfFiniteType (A ⊗ S).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.hom S.hom ≫ A.hom))
  have : JacobsonSpace (A ⊗ S).left := LocallyOfFiniteType.jacobsonSpace (A ⊗ S).hom
  obtain ⟨z, hzW, hz⟩ := nonempty_inter_closedPoints
    ((Opens.ne_bot_iff_nonempty W).1 hW) W.isOpen.isLocallyClosed
  let s : 𝟙_ _ ⟶ A ⊗ S :=
    Over.homMk (pointOfClosedPoint (A ⊗ S).hom z hz) (pointOfClosedPoint_comp _ _ hz)
  have hs : (s ≫ fst A S) ≫ (ρ_ A).inv ≫ A ◁ (s ≫ snd A S) = s := by
    ext1 <;> simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, rightUnitor_inv_fst,
      rightUnitor_inv_snd_assoc, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, toUnit_unique ((s ≫ fst A S) ≫ toUnit A) (𝟙 _)]
    simp
  refine ⟨s ≫ snd A S, (s ≫ fst A S).left (IsLocalRing.closedPoint k), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]
  exact (pointOfClosedPoint_apply (A ⊗ S).hom z hz _).symm ▸ hzW

/-- **Restrictions to rational slices are jointly monic.** For `A` smooth and `S` reduced,
locally of finite type over an algebraically closed field and `P` invertible on `A × S`, two maps
of modules on `A` into the direct image of `P` are equal if their composites with the restrictions
to `A × σ` agree for every rational point `σ` of `S`. -/
theorem hom_ext_of_rationalSlices [Smooth A.hom] [IsReduced S.left] [LocallyOfFiniteType S.hom]
    {P : (A ⊗ S).left.Modules} (hP : P.IsInvertible) {M : A.left.Modules}
    {a b : M ⟶ (pushforward (fst A S).left).obj P}
    (h : ∀ σ : 𝟙_ _ ⟶ S,
      a ≫ (pushforward (fst A S).left).map
          ((pullbackPushforwardAdjunction ((ρ_ A).inv ≫ A ◁ σ).left).unit.app P) =
        b ≫ (pushforward (fst A S).left).map
          ((pullbackPushforwardAdjunction ((ρ_ A).inv ≫ A ◁ σ).left).unit.app P)) : a = b :=
  have : IsReduced (A ⊗ S).left := isReduced_tensor_left_of_smooth
  hP.hom_ext_pushforward exists_rationalSlice_mem _ h

end AlgebraicGeometry

end
