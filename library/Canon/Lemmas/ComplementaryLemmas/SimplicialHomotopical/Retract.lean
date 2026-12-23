import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Basic

/-!
# Homotopy equivalences in a simplicial homotopical category

In a homotopical category `M` enriched, tensored and cotensored over simplicial sets, a map with a
retraction that is inverse to it up to a homotopy is a weak equivalence.

## Main results

* `ComplementaryLemmas.homPoint`: the vertex of the mapping space that is a given map.
* `ComplementaryLemmas.weakEquivalences_of_homotopyRetract`: inclusions of deformation retracts are weak
  equivalences.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Simplicial

universe u v w

namespace ComplementaryLemmas

section Point

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction SSet.{w} M] (C : ClosedModule SSet.{w} M)

/-- The maps `K ⊙ x ⟶ y` are the maps from `K` to the mapping space `hom(x, y)`. -/
def homTranspose {K : SSet.{w}} {x y : M} :
    (K ⊙ₗ x ⟶ y) ≃ (K ⟶ (C.enrichedHom.obj (op x)).obj y) :=
  C.twoVariableAdjunction.adj₂.homEquiv

theorem homTranspose_comp {K : SSet.{w}} {x y z : M} (f : K ⊙ₗ x ⟶ y) (g : y ⟶ z) :
    homTranspose C (f ≫ g) = homTranspose C f ≫ (C.enrichedHom.obj (op x)).map g :=
  C.twoVariableAdjunction.adj₂.homEquiv_naturality_three g f

theorem homTranspose_whiskerRight_comp {K L : SSet.{w}} {x y : M} (k : K ⟶ L) (f : L ⊙ₗ x ⟶ y) :
    homTranspose C (k ⊵ₗ x ≫ f) = k ≫ homTranspose C f :=
  C.twoVariableAdjunction.adj₂.homEquiv_naturality_two k f

theorem homTranspose_whiskerLeft_comp {K : SSet.{w}} {x y z : M} (g : x ⟶ y) (f : K ⊙ₗ y ⟶ z) :
    homTranspose C (K ⊴ₗ g ≫ f) = homTranspose C f ≫ (C.enrichedHom.map g.op).app z :=
  C.twoVariableAdjunction.adj₂.homEquiv_naturality_one g f

/-- The vertex of the mapping space `hom(x, y)` that is a map `f`. -/
def homPoint {x y : M} (f : x ⟶ y) : 𝟙_ SSet.{w} ⟶ (C.enrichedHom.obj (op x)).obj y :=
  homTranspose C ((λₗ x).hom ≫ f)

theorem homPoint_comp_map {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    homPoint C f ≫ (C.enrichedHom.obj (op x)).map g = homPoint C (f ≫ g) := by
  rw [homPoint, ← homTranspose_comp, Category.assoc, homPoint]

theorem homPoint_comp_map_op {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    homPoint C g ≫ (C.enrichedHom.map f.op).app z = homPoint C (f ≫ g) := by
  rw [homPoint, ← homTranspose_whiskerLeft_comp, ← actionUnitIso_hom_naturality_assoc, homPoint]

theorem homPoint_bijective {x y : M} : Function.Bijective (homPoint C : (x ⟶ y) → _) :=
  (homTranspose C).bijective.comp (((λₗ x).homFromEquiv (Z := y)).symm.bijective)

end Point

section HomotopicalCategory

variable {M : Type u} [Category.{v} M] [HomotopicalCategory M]

theorem weakEquivalences_of_comp_left {x y z : M} {f : x ⟶ y} {g : y ⟶ z}
    (hf : weakEquivalences M f) (hfg : weakEquivalences M (f ≫ g)) : weakEquivalences M g :=
  (MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix (𝟙 x) f g
    (by rwa [Category.id_comp]) hfg).2.2.1

theorem weakEquivalences_of_comp_right {x y z : M} {f : x ⟶ y} {g : y ⟶ z}
    (hg : weakEquivalences M g) (hfg : weakEquivalences M (f ≫ g)) : weakEquivalences M f :=
  (MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix f g (𝟙 z) hfg
    (by rwa [Category.comp_id])).1

theorem weakEquivalences_of_isIso {x y : M} (f : x ⟶ y) [IsIso f] : weakEquivalences M f :=
  (MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix f (inv f) f
    (by rw [IsIso.hom_inv_id]; exact MorphismProperty.id_mem _ _)
    (by rw [IsIso.inv_hom_id]; exact MorphismProperty.id_mem _ _)).1

/-- Isomorphic functors take the same maps to weak equivalences. -/
theorem weakEquivalences_map_of_iso {J : Type*} [Category* J] {A B : J ⥤ M} (e : A ≅ B) {i j : J}
    {f : i ⟶ j} (h : weakEquivalences M (A.map f)) : weakEquivalences M (B.map f) := by
  refine weakEquivalences_of_comp_left (weakEquivalences_of_isIso (e.hom.app i)) ?_
  rw [← e.hom.naturality]
  exact MorphismProperty.comp_mem _ _ _ h (weakEquivalences_of_isIso _)

/-- A right deformation respects weak equivalences. -/
theorem weakEquivalences_map_rightDeformation (R : RightDeformation M) {x y : M} {f : x ⟶ y}
    (hf : weakEquivalences M f) : weakEquivalences M (R.functor.map f) := by
  refine weakEquivalences_of_comp_left (R.weakEquivalence_ι_app x) ?_
  rw [← R.ι.naturality]
  exact MorphismProperty.comp_mem _ _ _ hf (R.weakEquivalence_ι_app y)

end HomotopicalCategory

section Retract

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction SSet.{w} M] [HomotopicalCategory M]
  [EnrichedHomotopicalCategory SSet.{w} M]

open EnrichedHomotopicalCategory in
/-- A map `f` with a retraction `r` is a weak equivalence when `r ≫ f` and the identity are two
points of the mapping space that are joined in it by a contractible simplicial set. -/
theorem weakEquivalences_of_homotopyRetract {x y : M} (f : x ⟶ y) (r : y ⟶ x) (hfr : f ≫ r = 𝟙 x)
    {K : SSet.{w}} (hK : HigherCat.IsWeakEquivalence (toUnit K)) (e₀ e₁ : 𝟙_ SSet.{w} ⟶ K)
    (h : K ⟶ ((closedModule (V := SSet.{w}) (M := M)).enrichedHom.obj (op y)).obj y)
    (h₀ : e₀ ≫ h = homPoint closedModule (r ≫ f)) (h₁ : e₁ ≫ h = homPoint closedModule (𝟙 y)) :
    weakEquivalences M f := by
  let Q : LeftDeformation M := leftDeformation SSet.{w}
  let q : Q.functor.obj y ⟶ y := Q.ι.app y
  have hq : weakEquivalences M q := Q.weakEquivalence_ι_app y
  have hp : weakEquivalences M (toUnit K ⊵ₗ Q.functor.obj y ≫ (λₗ _).hom) := by
    refine MorphismProperty.comp_mem _ _ _ ?_ (weakEquivalences_of_isIso _)
    have : weakEquivalences M (toUnit K ⊵ₗ Q.functor.obj y ≫ 𝟙_ SSet.{w} ⊴ₗ 𝟙 _) :=
      isHomotopicalOn_action (V := SSet.{w}) (toUnit K) (𝟙 (Q.functor.obj y)) trivial trivial
        (isCofibrantObjects y) (isCofibrantObjects y) hK (MorphismProperty.id_mem _ _)
    simpa using this
  let H : K ⊙ₗ Q.functor.obj y ⟶ y := K ⊴ₗ q ≫ (homTranspose closedModule).symm h
  have hE (e : 𝟙_ SSet.{w} ⟶ K) :
      weakEquivalences M ((λₗ (Q.functor.obj y)).inv ≫ e ⊵ₗ Q.functor.obj y) := by
    refine weakEquivalences_of_comp_right hp ?_
    have he : e ≫ toUnit K = 𝟙 _ := toUnit_unique _ _
    rw [Category.assoc, ← comp_actionHomLeft_assoc, he, id_actionHomLeft, Category.id_comp,
      Iso.inv_hom_id]
    exact MorphismProperty.id_mem _ _
  have hH {e : 𝟙_ SSet.{w} ⟶ K} {g : y ⟶ y} (he : e ≫ h = homPoint closedModule g) :
      ((λₗ (Q.functor.obj y)).inv ≫ e ⊵ₗ Q.functor.obj y) ≫ H = q ≫ g := by
    have hg : e ⊵ₗ y ≫ (homTranspose closedModule).symm h = (λₗ y).hom ≫ g := by
      apply (homTranspose closedModule).injective
      rw [homTranspose_whiskerRight_comp, Equiv.apply_symm_apply, he, homPoint]
    rw [Category.assoc, ← action_exchange_assoc, hg, ← actionUnitIso_hom_naturality_assoc,
      Iso.inv_hom_id_assoc]
  have hH' : weakEquivalences M H :=
    weakEquivalences_of_comp_left (hE e₁) (by rwa [hH h₁, Category.comp_id])
  have hrf : weakEquivalences M (r ≫ f) :=
    weakEquivalences_of_comp_left hq (hH h₀ ▸ MorphismProperty.comp_mem _ _ _ (hE e₀) hH')
  exact (MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix f r f
    (by rw [hfr]; exact MorphismProperty.id_mem _ _) hrf).1

end Retract

end ComplementaryLemmas
