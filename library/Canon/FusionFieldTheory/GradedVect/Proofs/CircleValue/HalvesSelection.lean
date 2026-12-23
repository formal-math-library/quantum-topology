/-
Two different arrows at the value of a cut boundary, transposed to its halves.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedTranspose
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Selection at the halves of a cut boundary

Let an invertible boundary `P` have values `Vf` and `Vg` on two adjoint edges with a boundary
`Q` between them. Moved by the inverse of `P`, these are a cell `u` out of the first edge and a
cell `ε` closing the second, and the value on the composite is the boundary beside `u ▷ f₂ ≫ ε`.
After any map of targets two different arrows from a cell `k` closed by the counit to this cell
are two different arrows from `k` to `u` followed by the transpose of `ε`.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_map_homEquiv₂_iff`: transposes under maps of targets.
* `FusionFieldTheory.Extension.hasTwoCells_map_counit_iff`: transposition under maps of targets.
* `FusionFieldTheory.Extension.targetHom_map_whiskerLeft_rightUnitor`: cells closed by idle values.
* `FusionFieldTheory.CircleValue.exists_halves_hasTwoCells_iff`: **the halves.**
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Extension

universe w

variable {C₀ C AR : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
  {h₀ : IsSymmetricMonoidalComplete C₀} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) (T : C₀ ⟶ C) {x y z : LabelBicat h₀ oneLabel}
  {x' y' z' : LabelBicat hC oneLabel}
  (hx : (targetMap h₀ hC T oneLabel).obj x = x') (hy : (targetMap h₀ hC T oneLabel).obj y = y')
  (hz : (targetMap h₀ hC T oneLabel).obj z = z')

/-- Conjugation keeps two different arrows between images. -/
theorem hasTwoCells_map_conj_iff {f g f' g' : x ⟶ y} (j : f ≅ f') (k : g ≅ g') (p q : f ⟶ g) :
    HasTwoCells hA hs ht ((targetHom T hx hy).map (j.inv ≫ p ≫ k.hom))
        ((targetHom T hx hy).map (j.inv ≫ q ≫ k.hom)) ↔
      HasTwoCells hA hs ht ((targetHom T hx hy).map p) ((targetHom T hx hy).map q) := by
  simpa using hasTwoCells_conj_iff hs ht ((targetHom T hx hy).mapIso j)
    ((targetHom T hx hy).mapIso k) ((targetHom T hx hy).map p) ((targetHom T hx hy).map q)

include hz in
/-- **Transposes.** Transposing along an adjunction keeps two different arrows between images
under a map of targets. -/
theorem hasTwoCells_map_homEquiv₂_iff {l : y ⟶ z} {r : z ⟶ y} (adj : l ⊣ r) {g : x ⟶ y}
    {h : x ⟶ z} (p q : g ≫ l ⟶ h) :
    HasTwoCells hA hs ht ((targetHom T hx hy).map (adj.homEquiv₂ p))
        ((targetHom T hx hy).map (adj.homEquiv₂ q)) ↔
      HasTwoCells hA hs ht ((targetHom T hx hz).map p) ((targetHom T hx hz).map q) := by
  rw [targetHom_eq_homImage T hx hy, targetHom_eq_homImage T hx hz,
    homImage_map_homEquiv₂ _ hx hy hz, homImage_map_homEquiv₂ _ hx hy hz, transposeImage_apply,
    transposeImage_apply]
  have h₁ := hasTwoCells_conj_iff (hA := hA) hs ht
    (Iso.refl ((homImage (targetMap h₀ hC T oneLabel) hx hy).obj g))
    (homImageComp (targetMap h₀ hC T oneLabel) hx hz hy h r).symm
  simp only [Iso.refl_inv, Category.id_comp, Iso.symm_hom] at h₁
  exact (h₁ _ _).trans ((hasTwoCells_homEquiv₂_iff hs ht _ _ _).trans
    (hasTwoCells_comp_iff hs ht (homImageComp (targetMap h₀ hC T oneLabel) hx hy hz g l).symm _ _))

/-- **Transposition under maps of targets.** After a map of targets two different arrows from `k`
closed by a counit to `u` closed by `ε` are two different arrows from `k` to `u` followed by the
transpose of `ε`. -/
theorem hasTwoCells_map_counit_iff {c b : x ⟶ y} {ev : y ⟶ x} (adj : ev ⊣ c) {l : x ⟶ x}
    (ι : l ≅ c ≫ ev) (k : c ⟶ c) (u : c ⟶ b) (ε : b ≫ ev ⟶ 𝟙 x) :
    HasTwoCells hA hs ht ((targetHom T hx hx).map (ι.hom ≫ k ▷ ev ≫ adj.counit))
        ((targetHom T hx hx).map (ι.hom ≫ u ▷ ev ≫ ε)) ↔
      HasTwoCells hA hs ht ((targetHom T hx hy).map k)
        ((targetHom T hx hy).map (u ≫ adj.homEquiv₂ ε ≫ (λ_ c).hom)) := by
  have hc : adj.homEquiv₂ (k ▷ ev ≫ adj.counit) = k ≫ (λ_ c).inv := by
    rw [Boundary.homEquiv₂_whiskerRight_comp adj k adj.counit]
    refine congrArg (k ≫ ·) ?_
    simpa [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.rightZigzag, bicategoricalComp]
      using congrArg ((ρ_ c).inv ≫ ·) adj.right_triangle
  have hι : HasTwoCells hA hs ht ((targetHom T hx hx).map (ι.hom ≫ k ▷ ev ≫ adj.counit))
        ((targetHom T hx hx).map (ι.hom ≫ u ▷ ev ≫ ε)) ↔
      HasTwoCells hA hs ht ((targetHom T hx hx).map (k ▷ ev ≫ adj.counit))
        ((targetHom T hx hx).map (u ▷ ev ≫ ε)) := by
    simpa using hasTwoCells_comp_iff hs ht ((targetHom T hx hx).mapIso ι)
      ((targetHom T hx hx).map (k ▷ ev ≫ adj.counit)) ((targetHom T hx hx).map (u ▷ ev ≫ ε))
  have hl := hasTwoCells_map_conj_iff (hA := hA) hs ht T hx hy (Iso.refl c) (λ_ c)
    (k ≫ (λ_ c).inv) (u ≫ adj.homEquiv₂ ε)
  simp only [Iso.refl_inv, Category.id_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at hl
  have ht' := hasTwoCells_map_homEquiv₂_iff (hA := hA) hs ht T hx hy hx adj
    (k ▷ ev ≫ adj.counit) (u ▷ ev ≫ ε)
  rw [hc, Boundary.homEquiv₂_whiskerRight_comp adj u ε] at ht'
  exact hι.trans (ht'.symm.trans hl.symm)

omit hz in
/-- A map of targets carries a cell closed by an idle value to its image closed by one. -/
theorem targetHom_map_whiskerLeft_rightUnitor (P : x ⟶ y) {l : y ⟶ y} (v : l ⟶ 𝟙 y) :
    (targetHomCompNat T hx hy hy).inv.app (P, l) ≫
        (targetHom T hx hy).map (P ◁ v ≫ (ρ_ P).hom) =
      (targetHom T hx hy).obj P ◁ ((targetHom T hy hy).map v ≫ (targetHomId T hy).hom) ≫
        (ρ_ _).hom := by
  subst hx hy
  show ((targetMap h₀ hC T oneLabel).mapComp P l).inv ≫
      (targetMap h₀ hC T oneLabel).map₂ (P ◁ v ≫ (ρ_ P).hom) =
    (targetMap h₀ hC T oneLabel).map P ◁ ((targetMap h₀ hC T oneLabel).map₂ v ≫
      ((targetMap h₀ hC T oneLabel).mapId y).hom) ≫ (ρ_ ((targetMap h₀ hC T oneLabel).map P)).hom
  simp

end Extension

namespace CircleValue

variable {C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {h₀ : IsSymmetricMonoidalComplete C₀}
  {e a b : LabelBicat h₀ oneLabel} {P : e ⟶ a} {Q : e ⟶ b} {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {l : a ⟶ a}

/-- **The halves.** The values at an invertible boundary on adjoint edges are a cell `u` to an
edge `R` beside the boundary and a cell `u'` back, the transpose of a cell `ε` out of the value on
the second edge, such that, for the value `v` on the composite and after every map of targets, two
different arrows from a cell closed by the counit to `v` are two different arrows from that cell to
`u ≫ u'`. -/
theorem exists_halves_hasTwoCells_iff (hP : IsInvertible P) (adj : f₂ ⊣ f₁) (ι : l ≅ f₁ ≫ f₂)
    (Vf : P ≫ f₁ ⟶ Q) (Vg : Q ≫ f₂ ⟶ P) :
    ∃ (R : a ⟶ b) (w : P ≫ R ≅ Q) (u : f₁ ⟶ R) (ε : R ≫ f₂ ⟶ 𝟙 a) (u' : R ⟶ f₁)
      (v : l ⟶ 𝟙 a),
      P ◁ u ≫ w.hom = Vf ∧
      (w.inv ▷ f₂ ≫ (α_ P R f₂).hom ≫ P ◁ ε ≫ (ρ_ P).hom = Vg ∧
        u' = adj.homEquiv₂ ε ≫ (λ_ f₁).hom) ∧
      P ◁ v ≫ (ρ_ P).hom = P ◁ ι.hom ≫ (α_ P f₁ f₂).inv ≫ Vf ▷ f₂ ≫ Vg ∧
      ∀ {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
        {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
        (ht : i ≫ t = 𝟙 C) (T : C₀ ⟶ C) {a' b' : LabelBicat hC oneLabel}
        (ha : (targetMap h₀ hC T oneLabel).obj a = a')
        (hb : (targetMap h₀ hC T oneLabel).obj b = b') (k : f₁ ⟶ f₁),
        HasTwoCells hA hs ht ((targetHom T ha ha).map (ι.hom ≫ k ▷ f₂ ≫ adj.counit))
            ((targetHom T ha ha).map v) ↔
          HasTwoCells hA hs ht ((targetHom T ha hb).map k) ((targetHom T ha hb).map (u ≫ u')) := by
  obtain ⟨P', ⟨η⟩, ⟨δ⟩⟩ := hP
  let w : P ≫ P' ≫ Q ≅ Q :=
    (α_ P P' Q).symm ≪≫ Bicategory.whiskerRightIso η.symm Q ≪≫ λ_ Q
  obtain ⟨u, hu⟩ : ∃ u : f₁ ⟶ P' ≫ Q, P ◁ u = Vf ≫ w.inv :=
    ((Bicategory.precompEquivalenceOfIso η δ b).fullyFaithfulFunctor.map_bijective f₁ (P' ≫ Q)).2 _
  obtain ⟨ε, hε⟩ : ∃ ε : (P' ≫ Q) ≫ f₂ ⟶ 𝟙 a,
      P ◁ ε = (α_ P (P' ≫ Q) f₂).inv ≫ w.hom ▷ f₂ ≫ Vg ≫ (ρ_ P).inv :=
    ((Bicategory.precompEquivalenceOfIso η δ a).fullyFaithfulFunctor.map_bijective _ _).2 _
  refine ⟨P' ≫ Q, w, u, ε, adj.homEquiv₂ ε ≫ (λ_ f₁).hom, ι.hom ≫ u ▷ f₂ ≫ ε, ?_, ⟨?_, rfl⟩,
    ?_, ?_⟩
  · rw [hu, Category.assoc, w.inv_hom_id, Category.comp_id]
  · simp [hε, ← Bicategory.comp_whiskerRight_assoc]
  · rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, hε, Category.assoc,
      Category.assoc]
    refine congrArg (P ◁ ι.hom ≫ ·) ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Bicategory.associator_inv_naturality_middle_assoc, ← Bicategory.comp_whiskerRight_assoc,
      hu, Category.assoc, w.inv_hom_id, Category.comp_id]
  · intro C AR hC hA i s t hs ht T a' b' ha hb k
    exact Extension.hasTwoCells_map_counit_iff hs ht T ha hb adj ι k u ε

end CircleValue

end FusionFieldTheory
