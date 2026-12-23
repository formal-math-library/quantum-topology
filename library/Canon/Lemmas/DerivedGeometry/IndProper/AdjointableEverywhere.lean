import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints

/-!
# Left adjointability at every map into the target

If pullback along the projection of a fibre product has universal arrows out of all sheaves and
keeps them universal after all base changes, the map is left adjointable at the map it was
changed along.  As universally left adjointable maps are stable under base change, they are left
adjointable at every map into their target as soon as all of them have these two properties.

## Main results

* `DerivedGeometry.Prestack.IsLeftAdjointableAt.of_snd`: from the projection.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.isLeftAdjointableAt`: at every map.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V : Prestack k}

/-- Universal arrows to pullback along the projection `fibreProduct f g ⟶ U` which all base
changes keep give left adjointability of `f` at `g`. -/
theorem IsLeftAdjointableAt.of_snd {f : X ⟶ V} {g : U ⟶ V}
    (hE : ∀ M : qcohHo.obj (op (fibreProduct f g)), ∃ (N : qcohHo.obj (op U))
      (η : M ⟶ (sheafPullback (fibreProduct.snd f g)).obj N),
      (sheafPullback (fibreProduct.snd f g)).IsUniversalArrowTo η)
    (hR : ∀ {M : qcohHo.obj (op (fibreProduct f g))} {N : qcohHo.obj (op U)}
      (η : M ⟶ (sheafPullback (fibreProduct.snd f g)).obj N),
      (sheafPullback (fibreProduct.snd f g)).IsUniversalArrowTo η →
        ∀ (U' : Prestack k) (r : U' ⟶ U),
          IsKeptUniversal (fibreProduct.toPathReplacement_proj (fibreProduct.snd f g) r).symm η) :
    IsLeftAdjointableAt f g := by
  intro M
  have : (sheafPullback (fibreProduct.snd (𝟙 V) g)).IsEquivalence :=
    isEquivalence_qcohHo_map_of_rlp _
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property)
  obtain ⟨N₀, η₀, hη₀⟩ := hE ((sheafPullback (𝟙 (fibreProduct f g))).objPreimage M)
  obtain ⟨η, hη, hc⟩ := exists_universalArrow_of_equivalence_left (a := fibreProduct.snd f g)
    (a₁ := fibreProduct.toPathReplacement f g) (κ := 𝟙 (fibreProduct f g))
    (ι := fibreProduct.snd (𝟙 V) g)
    (by rw [Category.id_comp, fibreProduct.toPathReplacement_snd]) M hη₀
  refine ⟨_, η, hη, fun U' r g' h => ?_⟩
  subst h
  refine (hc _ _ _ _ _ _ _ _ _ _ (fibreProduct.pasteSnd f g r)
    (fibreProduct.snd (𝟙 V) (r ≫ g) ≫ pathReplacement.incl r)
    (isEquivalence_qcohHo_map_pasteSnd f g r) (isEquivalence_qcohHo_map_snd_incl g r)
    (fibreProduct.toPathReplacement_proj (fibreProduct.snd f g) r).symm
    (toPathReplacement_mapRight f r rfl).symm (fibreProduct.pasteSnd_toPathReplacement f g r)
    ?_ ?_).1 (hR η₀ hη₀ U' r)
  · rw [fibreProduct.pasteSnd, fibreProduct.lift_fst, Category.comp_id]
  · rw [Category.assoc, pathReplacement.incl_proj, fibreProduct.mapRight_snd]

/-- **Universally left adjointable maps are left adjointable at every map into their target**,
given universal arrows to pullback along all of them which all base changes keep. -/
theorem IsUniversallyLeftAdjointable.isLeftAdjointableAt
    (hE : ∀ (X' V' : Prestack k) (φ : X' ⟶ V'), IsUniversallyLeftAdjointable φ →
      ∀ M : qcohHo.obj (op X'), ∃ (N : qcohHo.obj (op V'))
        (η : M ⟶ (sheafPullback φ).obj N), (sheafPullback φ).IsUniversalArrowTo η)
    (hR : ∀ (X' V' : Prestack k) (φ : X' ⟶ V'), IsUniversallyLeftAdjointable φ →
      ∀ {M : qcohHo.obj (op X')} {N : qcohHo.obj (op V')} (η : M ⟶ (sheafPullback φ).obj N),
        (sheafPullback φ).IsUniversalArrowTo η → ∀ (U' : Prestack k) (r : U' ⟶ V'),
          IsKeptUniversal (fibreProduct.toPathReplacement_proj φ r).symm η)
    {f : X ⟶ V} (hf : IsUniversallyLeftAdjointable f) (g : U ⟶ V) : IsLeftAdjointableAt f g :=
  IsLeftAdjointableAt.of_snd (hE _ _ _ (hf.baseChange g)) (hR _ _ _ (hf.baseChange g))

end DerivedGeometry.Prestack

end
