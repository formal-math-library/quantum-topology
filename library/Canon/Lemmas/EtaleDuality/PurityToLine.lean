import Canon.Lemmas.EtaleDuality.Purity
import Canon.Lemmas.EtaleDuality.SectionUnit
import Canon.Lemmas.GeometricCanonicalBasis.Duality.PurityToLine

/-!
# The direct image of a projective line

Purity for the zero section `i` of the affine line `r` over `S` is a natural isomorphism
`N⟦-2⟧ ≅ i^! r^* N` for the complexes `N` of étale sheaves on `S`. The affine line is an open
subscheme of a projective line `f` over `S`. So we get a natural morphism `N⟦-2⟧ ⟶ f_* f^* N`, a
complement of the unit `N ⟶ f_* f^* N`.

## Main results

* `EtaleComplex.nonempty_upperShriek_iso`: the functor `i^!` for a closed subscheme of an open one.
* `EtaleComplex.exists_isDirectSum`: the complement of the unit of a projective line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {P S U V X Z : Scheme.{u}} {f : P ⟶ S}

section Open

variable (κ) (i : Z ⟶ U) (w : U ⟶ X) [IsOpenImmersion w] [IsClosedImmersion (i ≫ w)]

/-- The direct image from a closed subscheme that is contained in an open subscheme is an extension
by zero. -/
theorem nonempty_push_shriek_iso :
    Nonempty (push κ i ⋙ shriek κ w ≅ push κ (i ≫ w)) := by
  obtain ⟨Z', i', _, h⟩ := exists_isCompl_range w
  obtain ⟨V, hV⟩ := exists_isCompl_range_ι (i ≫ w)
  have hw : (shriek κ w).FullyFaithful := (Adjunction.Triple.mk (shriekPullAdj κ w)
    (pullPushAdj κ w)).fullyFaithfulEquiv.symm (.ofFullyFaithful _)
  have := hw.full
  have := hw.faithful
  have hi' : Set.range i' ⊆ Set.range V.ι := by
    rw [← h.symm.compl_eq, ← hV.compl_eq, Set.compl_subset_compl]
    rintro _ ⟨z, rfl⟩
    exact ⟨i z, rfl⟩
  let α := Functor.whiskerLeft (push κ (i ≫ w)) (shriekPullAdj κ w).counit
  have (K : EtaleComplex κ Z) : IsIso (α.app K) := by
    have hK : IsZero ((pull κ i').obj ((push κ (i ≫ w)).obj K)) :=
      ((pull κ _).map_isZero ((isRecollement κ hV).isZero_obj K)).of_iso
        ((pullComp (IsOpenImmersion.lift_fac V.ι i' hi')).app _)
    have : IsIso ((pull κ i').map (α.app K)) :=
      ⟨0, ((isRecollement κ h).isZero_obj_leftAdjoint (shriekPullAdj κ w) _).eq_of_src _ _,
        hK.eq_of_src _ _⟩
    have : IsIso ((pull κ w).map (α.app K)) :=
      inferInstanceAs (IsIso ((pull κ w).map ((shriekPullAdj κ w).counit.app _)))
    exact (isRecollement κ h).isIso_of_isIso_map _
  have := (NatTrans.isIso_iff_isIso_app α).2 this
  let e : push κ i ≅ push κ (i ≫ w) ⋙ pull κ w :=
    (Functor.isoWhiskerLeft (push κ i) (asIso (pullPushAdj κ w).counit)).symm ≪≫
      Functor.isoWhiskerRight (pushComp rfl) (pull κ w)
  exact ⟨Functor.isoWhiskerRight e (shriek κ w) ≪≫ asIso α⟩

/-- Let `i : Z ⟶ U` be a closed subscheme of an open subscheme `w : U ⟶ X` that is closed in `X` as
well. Then `(i ≫ w)^!` is `i^! w^*`. -/
theorem nonempty_upperShriek_iso [IsClosedImmersion i] :
    Nonempty (pull κ w ⋙ upperShriek κ i ≅ upperShriek κ (i ≫ w)) := by
  obtain ⟨e⟩ := nonempty_push_shriek_iso κ i w
  exact ⟨(((upperShriekAdj κ i).comp (shriekPullAdj κ w)).ofNatIsoLeft e).rightAdjointUniq
    (upperShriekAdj κ (i ≫ w))⟩

end Open

/-- Let `i` be a section of `r : U ⟶ S` and `w : U ⟶ P` an open subscheme over `S`. A natural
isomorphism `T N ≅ i^! r^* N` gives a complement of the unit `N ⟶ f_* f^* N`. -/
theorem exists_isDirectSum_of_section {r : U ⟶ S} {i : S ⟶ U} {w : U ⟶ P} {v : V ⟶ P}
    (hi : i ≫ r = 𝟙 S) (hw : w ≫ f = r) [IsClosedImmersion i] [IsOpenImmersion w]
    [IsClosedImmersion (i ≫ w)] [IsOpenImmersion v]
    (h : IsCompl (Set.range (i ≫ w)) (Set.range v)) {T : EtaleComplex κ S ⥤ EtaleComplex κ S}
    (ξ : T ⟶ pull κ r ⋙ upperShriek κ i) :
    ∃ ξ' : T ⟶ pull κ f ⋙ push κ f, ∀ N, IsIso (ξ.app N) →
      IsIso ((pullPushAdj κ (v ≫ f)).unit.app N) →
        IsDirectSum ((pullPushAdj κ f).unit.app N) (ξ'.app N) := by
  have hf : (i ≫ w) ≫ f = 𝟙 S := by rw [Category.assoc, hw, hi]
  obtain ⟨e⟩ := nonempty_upperShriek_iso κ i w
  obtain ⟨ξ', hξ'⟩ := exists_app_eq_comp ξ (pullComp hw) e
    (rightAdjointToSection (upperShriekAdj κ (i ≫ w)) ((pushId κ).inv ≫ (pushComp hf).inv))
  refine ⟨ξ', fun N hN hN' ↦ ?_⟩
  obtain ⟨a, ha⟩ := hξ' N hN
  have := isDirectSum_rightAdjointToSection hf h N
  rw [← (Iso.inv_comp_eq a).2 ha] at this
  exact isDirectSum_of_comp _ a.inv

/-- **The direct image of a projective line**: the complex `f_* f^* N` is the direct sum of `N` and
`N⟦-2⟧`, if the affine line does not change complexes and `t_* t^* N` is the direct sum of `N` and
`N⟦-1⟧` for the punctured line `t` and the direct images `N` of nonzero sheaves on geometric
points. -/
theorem exists_isDirectSum {κ : Type u} [Field κ] [Finite κ] [IsNoetherian S] {k : Type u} [Field k]
    (s : S ⟶ Spec (.of k)) (L : ProjectiveLine f)
    (line : ∀ N, IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; S) ↘ S)).unit.app N))
    (punctured : ∀ {V : Scheme.{u}} {t : V ⟶ S} {y : V ⟶ Spec (.of k[T;T⁻¹])},
      IsPullback t y s (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) →
        ∃ E : SelfExtension (EtaleSheaf κ V), ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
          (x : Spec (.of Ω) ⟶ S), ∃ M : EtaleSheaf κ (Spec (.of Ω)), ¬ IsZero M ∧
            unitSumLocus E.actionPlus (pullPushAdj κ t)
              ((DerivedCategory.Plus.singleFunctor _ 0).obj ((EtaleSheaf.push κ x).obj M))) :
    ∃ ξ : shiftFunctor (EtaleComplex κ S) (-2 : ℤ) ⟶ pull κ f ⋙ push κ f,
      ∀ N, IsDirectSum ((pullPushAdj κ f).unit.app N) (ξ.app N) := by
  obtain ⟨V, j, _, hj⟩ : ∃ (V : Scheme.{u}) (j : V ⟶ 𝔸(PUnit.{u + 1}; S)), IsOpenImmersion j ∧
      Set.range j = (Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit) : Set _) :=
    ⟨_, (Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit)).ι, inferInstance,
      Scheme.Opens.range_ι _⟩
  obtain ⟨y, hy⟩ := exists_isPullback_laurent s j hj
  obtain ⟨E, hE⟩ := punctured hy
  have hi : affinePoint (𝟙 S) 0 ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = 𝟙 S := AffineSpace.homOfVector_over _ _
  have : IsClosedImmersion (affinePoint (𝟙 S) 0 ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) := by
    rw [hi]
    infer_instance
  have : IsClosedImmersion (affinePoint (𝟙 S) 0) := .of_comp _ (𝔸(PUnit.{u + 1}; S) ↘ S)
  have : IsLocallyNoetherian 𝔸(PUnit.{u + 1}; S) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u + 1}; S) ↘ S)
  obtain ⟨ξ, hξ⟩ := exists_purity (isCompl_range_zero j hj) hi rfl line E hE
  have : IsClosedImmersion (affinePoint (𝟙 S) 0 ≫ L.w) := L.isClosedImmersion_infty
  obtain ⟨ξ', hξ'⟩ := exists_isDirectSum_of_section hi L.w_comp (v := L.z) L.isCompl_range ξ
  exact ⟨ξ', fun N ↦ hξ' N (hξ N) (by
    rw [L.z_comp]
    exact line N)⟩

end EtaleDuality.EtaleComplex
