/-
Symmetry and cyclic permutations along weak equivalences of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.Exchange
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows
import Canon.FusionFieldTheory.Proofs.Extension.EquivalenceArrows
import Canon.FusionFieldTheory.Proofs.Extension.IdleEdges
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget

/-!
# Cyclic permutations along weak equivalences of targets

A levelwise weak equivalence of targets is full, faithful and essentially surjective on
1-morphisms between images of objects. Hence symmetry and cyclic permutation of two different
arrows between two objects of a target hold between objects equivalent to their images in another
one, and every object there is equivalent to an image. Symmetry with cyclic permutations gives
the inputs of a pair of births.

## Main results

* `FusionFieldTheory.Extension.essSurj_targetHom`: the essential surjectivity.
* `FusionFieldTheory.Extension.hasTwoCells_id_swap_targetHom`,
  `hasTwoCells_comp_id_targetHom`: the two properties at images.
* `FusionFieldTheory.Extension.hasCyclicArrows_of_cyclic`: the inputs of a pair of births.
* `FusionFieldTheory.Extension.exists_isInvertible_image`: objects of a weakly equivalent target.
* `FusionFieldTheory.Extension.isCyclicArrows_of_image`: **between equivalents of two images.**
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

universe u

section WeakEquivalence

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} {Φ : C ⟶ C'}
  (hΦ : ∀ m k, IsWeakEquivalence ((Φ.app m).app k))

include hΦ in
/-- **A levelwise weak equivalence of targets is essentially surjective on 1-morphisms** between
images of objects. -/
theorem essSurj_targetHom {k : SegalGamma} {x y : LabelBicat hC k} {a b : LabelBicat hC' k}
    (hx : (targetMap hC hC' Φ k).obj x = a) (hy : (targetMap hC hC' Φ k).obj y = b) :
    (targetHom Φ hx hy).EssSurj := by
  subst hx hy
  refine ⟨fun H => ?_⟩
  have hψ : ∀ i j, IsWeakEquivalence (((cellsMap 1 (Φ.app k)).app i).app j) := fun _ _ ↦ hΦ _ _
  obtain ⟨ω, hω, hπ⟩ := exists_pinnedPoint_lift (isSegalSpace_cells_row hC' k)
    (isSegalSpace_cells_row hC k) hψ H.edge ![x.mark, y.mark] fun v => by
      fin_cases v
      · exact H.start_eq.symm.trans (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) H.edge 0)
      · exact H.end_eq.symm.trans (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) H.edge 0)
  refine ⟨⟨ω, (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) ω 0).trans (congrFun hω 0),
    (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) ω 0).trans (congrFun hω 1)⟩, ?_⟩
  obtain ⟨e⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_label hC' k).isPinned.segal 1)
    (p := ⟨mapPoint (pinnedMap (cellsMap 1 (Φ.app k))) ω⟩) (q := ⟨H.edge⟩) hπ
  exact ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

variable {AR AR' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hA : IsSymmetricMonoidalComplete AR}
  {hA' : IsSymmetricMonoidalComplete AR'} {i : C ⟶ AR} {s t : AR ⟶ C} {i' : C' ⟶ AR'}
  {s' t' : AR' ⟶ C'} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C) (hs' : i' ≫ s' = 𝟙 C')
  (ht' : i' ≫ t' = 𝟙 C') (G : AR ⟶ AR') (hi : i ≫ G = Φ ≫ i') (hGs : G ≫ s' = s ≫ Φ)
  (hGt : G ≫ t' = t ≫ Φ) (hG : ∀ m k, IsWeakEquivalence ((G.app m).app k))
  {a b : LabelBicat hC oneLabel} {a' b' : LabelBicat hC' oneLabel}
  (ha : (targetMap hC hC' Φ oneLabel).obj a = a') (hb : (targetMap hC hC' Φ oneLabel).obj b = b')
  {F : a ⟶ b} {F' : a' ⟶ b'} (e : (targetHom Φ ha hb).obj F ≅ F')

include hi hGs hGt hΦ hG ha hb e in
/-- Symmetry of two different arrows to the identity passes to images. -/
theorem hasTwoCells_id_swap_targetHom
    (h : ∀ w : F ⟶ F, HasTwoCells hA hs ht (𝟙 F) w ↔ HasTwoCells hA hs ht w (𝟙 F))
    (w' : F' ⟶ F') : HasTwoCells hA' hs' ht' (𝟙 F') w' ↔ HasTwoCells hA' hs' ht' w' (𝟙 F') := by
  have := (full_faithful_targetHom hΦ ha hb).1
  obtain ⟨w, hw⟩ := (targetHom Φ ha hb).map_surjective (e.hom ≫ w' ≫ e.inv)
  have key := fun p q => (hasTwoCells_conj_iff hs' ht' e e ((targetHom Φ ha hb).map p)
    ((targetHom Φ ha hb).map q)).trans
      (hasTwoCells_targetHom_iff (hA := hA) (hA' := hA') hs ht hs' ht' G hi hGs hGt hΦ hG ha hb p q)
  have h₁ : e.inv ≫ (targetHom Φ ha hb).map (𝟙 F) ≫ e.hom = 𝟙 F' := by simp
  have h₂ : e.inv ≫ (targetHom Φ ha hb).map w ≫ e.hom = w' := by simp [hw]
  rw [← h₁, ← h₂, key, key]
  exact h w

include hi hGs hGt hΦ hG ha hb e in
/-- A cyclic permutation of two different arrows to the identity passes to images. -/
theorem hasTwoCells_comp_id_targetHom {H : a ⟶ b} {H' : a' ⟶ b'}
    (e₁ : (targetHom Φ ha hb).obj H ≅ H')
    (h : ∀ (u : F ⟶ H) (v : H ⟶ F),
      HasTwoCells hA hs ht (u ≫ v) (𝟙 F) ↔ HasTwoCells hA hs ht (v ≫ u) (𝟙 H))
    (u' : F' ⟶ H') (v' : H' ⟶ F') :
    HasTwoCells hA' hs' ht' (u' ≫ v') (𝟙 F') ↔ HasTwoCells hA' hs' ht' (v' ≫ u') (𝟙 H') := by
  have := (full_faithful_targetHom hΦ ha hb).1
  obtain ⟨u, hu⟩ := (targetHom Φ ha hb).map_surjective (e.hom ≫ u' ≫ e₁.inv)
  obtain ⟨v, hv⟩ := (targetHom Φ ha hb).map_surjective (e₁.hom ≫ v' ≫ e.inv)
  have key : ∀ {p q : a ⟶ b} {p' q' : a' ⟶ b'} (i : (targetHom Φ ha hb).obj p ≅ p')
      (j : (targetHom Φ ha hb).obj q ≅ q') (x y : p ⟶ q),
      HasTwoCells hA' hs' ht' (i.inv ≫ (targetHom Φ ha hb).map x ≫ j.hom)
        (i.inv ≫ (targetHom Φ ha hb).map y ≫ j.hom) ↔ HasTwoCells hA hs ht x y := fun i j x y =>
    (hasTwoCells_conj_iff hs' ht' i j _ _).trans
      (hasTwoCells_targetHom_iff (hA := hA) (hA' := hA') hs ht hs' ht' G hi hGs hGt hΦ hG ha hb x y)
  have h₁ : e.inv ≫ (targetHom Φ ha hb).map (𝟙 F) ≫ e.hom = 𝟙 F' := by simp
  have h₂ : e₁.inv ≫ (targetHom Φ ha hb).map (𝟙 H) ≫ e₁.hom = 𝟙 H' := by simp
  have h₃ : e.inv ≫ (targetHom Φ ha hb).map (u ≫ v) ≫ e.hom = u' ≫ v' := by simp [hu, hv]
  have h₄ : e₁.inv ≫ (targetHom Φ ha hb).map (v ≫ u) ≫ e₁.hom = v' ≫ u' := by simp [hu, hv]
  rw [← h₁, ← h₂, ← h₃, ← h₄, key, key]
  exact h u v

end WeakEquivalence

section Cyclic

variable {Z : CobordismLow.Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z} (hs : i ≫ s = 𝟙 _)
  (ht : i ≫ t = 𝟙 _)

/-- Symmetry at a boundary and cyclic permutations with its composites with right adjoints give
the inputs of a pair of births. -/
theorem hasCyclicArrows_of_cyclic {e a b : LabelBicat hZ oneLabel} (F : e ⟶ a) (G : e ⟶ b)
    {Q : (a ⟶ b) → (b ⟶ a) → Prop}
    (hswap : ∀ w : F ⟶ F, HasTwoCells hA hs ht (𝟙 F) w ↔ HasTwoCells hA hs ht w (𝟙 F))
    (hcyc : ∀ (f : a ⟶ b) (g : b ⟶ a), Bicategory.Adjunction f g → Q f g →
      ∀ (u : F ⟶ G ≫ g) (v : G ≫ g ⟶ F),
        HasTwoCells hA hs ht (u ≫ v) (𝟙 F) ↔ HasTwoCells hA hs ht (v ≫ u) (𝟙 (G ≫ g))) :
    HasCyclicArrows (hA := hA) hs ht F G Q := by
  intro f g adj hQ φv ψv
  refine ⟨?_, hcyc f g adj hQ _ _⟩
  have hR := relation_unit_pasting_iff (HasTwoCells hA hs ht) (hasTwoCells_conj_iff hs ht) adj φv ψv
  have hR' : HasTwoCells hA hs ht (ρ_ F).hom
      (F ◁ adj.unit ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv) ↔
        HasTwoCells hA hs ht (𝟙 F) (adj.homEquiv₂ φv ≫ ψv) := by
    rw [unit_pasting_eq]
    refine Iff.trans (Iff.of_eq ?_)
      (hasTwoCells_conj_iff hs ht (ρ_ F).symm (Iso.refl F) (𝟙 F) (adj.homEquiv₂ φv ≫ ψv))
    simp
  exact hR'.trans ((hswap _).trans hR.symm)

end Cyclic

section Images

variable {C AR C' AR' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'}
  {hA : IsSymmetricMonoidalComplete AR} {hA' : IsSymmetricMonoidalComplete AR'} {Φ : C ⟶ C'}
  (hΦ : ∀ m k, IsWeakEquivalence ((Φ.app m).app k))

include hΦ in
/-- **Every object of a weakly equivalent target is equivalent to the image of one.** -/
theorem exists_isInvertible_image (a' : LabelBicat hC' oneLabel) :
    ∃ (a : LabelBicat hC oneLabel)
      (j : (targetMap hC hC' Φ oneLabel).obj a ⟶ a'), IsInvertible j := by
  let T := targetMap hC hC' Φ oneLabel
  have hw : IsWeakEquivalence (((cellsMap 1 (Φ.app oneLabel)).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    hΦ oneLabel _
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk a'.mark)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  let a : LabelBicat hC oneLabel := ⟨x⟩
  have h : SSet.π₀.mk (T.obj a).mark = SSet.π₀.mk a'.mark :=
    (SSet.mapπ₀_mk _ x).symm.trans hc
  obtain ⟨j, hj, -⟩ := exists_isInvertible_idle
    (hrows := isSegalSpace_cells_row hC' oneLabel)
    (hcols := isSegalSpace_cells_column hC' oneLabel) (a := T.obj a) (b := a') h
  exact ⟨a, j, hj⟩

variable {i : C ⟶ AR} {s t : AR ⟶ C} {hs : i ≫ s = 𝟙 C} {ht : i ≫ t = 𝟙 C} {i' : C' ⟶ AR'}
  {s' t' : AR' ⟶ C'} {hs' : i' ≫ s' = 𝟙 C'} {ht' : i' ≫ t' = 𝟙 C'} (G : AR ⟶ AR')
  (hi : i ≫ G = Φ ≫ i') (hGs : G ≫ s' = s ≫ Φ) (hGt : G ≫ t' = t ≫ Φ)
  (hG : ∀ m k, IsWeakEquivalence ((G.app m).app k))

include hΦ hi hGs hGt hG in
/-- **At images.** Cyclic permutations between two objects of a target hold between objects
equivalent to their images in a target weakly equivalent to it. -/
theorem isCyclicArrows_of_image {a b : LabelBicat hC oneLabel} {a' b' : LabelBicat hC' oneLabel}
    {j : (targetMap hC hC' Φ oneLabel).obj a ⟶ a'} (hj : IsInvertible j)
    {k : (targetMap hC hC' Φ oneLabel).obj b ⟶ b'} (hk : IsInvertible k)
    (h : IsCyclicArrows (hA := hA) hs ht fun _ : a ⟶ b => True) :
    IsCyclicArrows (hA := hA') hs' ht' fun _ : a' ⟶ b' => True := by
  obtain ⟨k', hk⟩ := hk
  have := essSurj_targetHom hΦ (hC := hC) (hC' := hC') (x := a) (y := b) rfl rfl
  refine IsCyclicArrows.of_isInvertible _ _ (⟨?_, ?_⟩ : IsCyclicArrows (hA := hA') hs' ht'
    (fun _ : _ ⟶ (targetMap hC hC' Φ oneLabel).obj b => True)) hj
    (k := k') ⟨k, hk.2.map Iso.symm, hk.1.map Iso.symm⟩
  · intro F' _ w
    obtain ⟨F, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := targetHom Φ rfl rfl) F'
    exact hasTwoCells_id_swap_targetHom hΦ hs ht hs' ht' G hi hGs hGt hG rfl rfl e
      (h.swap trivial) w
  · intro F' H' _ _ u v
    obtain ⟨F, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := targetHom Φ rfl rfl) F'
    obtain ⟨H, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage (F := targetHom Φ rfl rfl) H'
    exact hasTwoCells_comp_id_targetHom hΦ hs ht hs' ht' G hi hGs hGt hG rfl rfl e e₁
      (h.cyclic trivial trivial) u v

end Images

end FusionFieldTheory.Extension
