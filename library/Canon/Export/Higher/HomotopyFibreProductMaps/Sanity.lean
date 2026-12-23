import Canon.Export.Higher.HomotopyFibreProductMaps
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.KanFibration
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of the comparison map and of the induced map of homotopy fibre products
-/

namespace Export

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

section general

variable {W X Y Z X' Y' Z' X'' Y'' Z'' : SSet.{u}}

/-- For a commuting square the comparison map is the library's comparison by constant paths, and
no other map. -/
theorem isComparisonMap_iff {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g) (φ : W ⟶ hoPullback f g) :
    IsComparisonMap a b f g φ ↔ φ = hoPullback.lift w := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact hoPullback.hom_ext (by rw [h₁, hoPullback.lift_fst])
      (by rw [h₂, hoPullback.lift_snd]) (by rw [h₃, hoPullback.lift_path])
  · rintro rfl
    exact ⟨hoPullback.lift_fst w, hoPullback.lift_snd w, hoPullback.lift_path w⟩

/-- Only commuting squares have a comparison map. -/
theorem exists_isComparisonMap_iff (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    (∃ φ, IsComparisonMap a b f g φ) ↔ a ≫ f = b ≫ g := by
  refine ⟨?_, fun w => ⟨_, (isComparisonMap_iff w _).2 rfl⟩⟩
  rintro ⟨φ, h₁, h₂, h₃⟩
  have h := congrArg (· ≫ pathSpace.ev Z 1) h₃
  simp only [Category.assoc, pathSpace.const_ev, Category.comp_id] at h
  rw [← hoPullback.condition₁, ← Category.assoc, h₂] at h
  exact h.symm

/-- For a map of cospans the induced map is the library's functoriality map, and no other. -/
theorem isInducedMap_iff {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a : X ⟶ X'}
    {b : Y ⟶ Y'} {c : Z ⟶ Z'} (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (F : hoPullback f g ⟶ hoPullback f' g') :
    IsInducedMap f g f' g' a b c F ↔ F = hoPullback.map a b c hf hg := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact hoPullback.hom_ext (by rw [h₁, hoPullback.map_fst])
      (by rw [h₂, hoPullback.map_snd]) (by rw [h₃, hoPullback.map_path])
  · rintro rfl
    exact ⟨hoPullback.map_fst _ _ _ _ _, hoPullback.map_snd _ _ _ _ _,
      hoPullback.map_path _ _ _ _ _⟩

/-- The identity maps of a cospan induce the identity. -/
theorem isInducedMap_id (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsInducedMap f g f g (𝟙 X) (𝟙 Y) (𝟙 Z) (𝟙 _) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [(ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id, Category.id_comp]

/-- Induced maps compose. -/
theorem isInducedMap_comp {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {a' : X' ⟶ X''} {b' : Y' ⟶ Y''} {c' : Z' ⟶ Z''}
    {F : hoPullback f g ⟶ hoPullback f' g'} {G : hoPullback f' g' ⟶ hoPullback f'' g''}
    (hF : IsInducedMap f g f' g' a b c F) (hG : IsInducedMap f' g' f'' g'' a' b' c' G) :
    IsInducedMap f g f'' g'' (a ≫ a') (b ≫ b') (c ≫ c') (F ≫ G) := by
  obtain ⟨h₁, h₂, h₃⟩ := hF
  obtain ⟨k₁, k₂, k₃⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, k₁, ← Category.assoc, h₁, Category.assoc]
  · rw [Category.assoc, k₂, ← Category.assoc, h₂, Category.assoc]
  · rw [Category.assoc, k₃, ← Category.assoc, h₃, Category.assoc, Functor.map_comp]

end general

section Loop

/-- The nerve of the group `ℤ` as a category with one object. -/
private abbrev loops : SSet := nerve (SingleObj (Multiplicative ℤ))

/-- The only vertex of the nerve of `ℤ`. -/
private abbrev base : (Δ[0] : SSet) ⟶ loops :=
  SSet.const (nerveEquiv.symm (SingleObj.star (Multiplicative ℤ)))

/-- The path of a loop, as a point of the path space. -/
private noncomputable def loopPath (k : ℤ) : (Δ[0] : SSet) ⟶ pathSpace loops :=
  MonoidalClosed.curry (fst _ _ ≫ SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (C := SingleObj (Multiplicative ℤ))
      (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (Multiplicative.ofAdd k)))

private theorem hom_point_eq (p q : (Δ[0] : SSet) ⟶ loops) : p = q :=
  SSet.yonedaEquiv.injective (nerveEquiv.injective (Subsingleton.elim (α := Unit) _ _))

private theorem loopPath_injective : Function.Injective loopPath := by
  intro k k' h
  have h₁ := congrArg (fun q => lift (𝟙 (Δ[1] : SSet)) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ q)
    (MonoidalClosed.curry_injective h)
  simp only [lift_fst_assoc, Category.id_comp] at h₁
  have h₂ := SSet.yonedaEquiv.symm.injective h₁
  have h₃ := congrArg (fun s : ComposableArrows (SingleObj (Multiplicative ℤ)) 1 =>
    (s.map' 0 1 : Multiplicative ℤ)) h₂
  exact h₃

/-- The point of the homotopy fibre product of the vertex with itself given by a loop. -/
private noncomputable def loopPoint (k : ℤ) : (Δ[0] : SSet) ⟶ hoPullback base base :=
  hoPullback.mk (𝟙 _) (𝟙 _) (loopPath k) (hom_point_eq _ _) (hom_point_eq _ _)

/-- Of two different loops at most one is the comparison map of the constant square, so being a
comparison map restricts the path. -/
theorem not_isComparisonMap_loop {k k' : ℤ} (hk : k ≠ k') :
    ¬ (IsComparisonMap (𝟙 _) (𝟙 _) base base (loopPoint k) ∧
      IsComparisonMap (𝟙 _) (𝟙 _) base base (loopPoint k')) := by
  rintro ⟨⟨-, -, h⟩, ⟨-, -, h'⟩⟩
  have e : loopPoint k ≫ hoPullback.path base base = loopPoint k' ≫ hoPullback.path base base :=
    h.trans h'.symm
  rw [loopPoint, loopPoint, hoPullback.mk_path, hoPullback.mk_path] at e
  exact hk (loopPath_injective e)

/-- Some map into a homotopy fibre product has the two point components of the comparison map
without being the comparison map. -/
theorem exists_not_isComparisonMap :
    ∃ (Z : SSet.{0}) (x : (Δ[0] : SSet) ⟶ Z) (φ : (Δ[0] : SSet) ⟶ hoPullback x x),
      φ ≫ hoPullback.fst x x = 𝟙 _ ∧ φ ≫ hoPullback.snd x x = 𝟙 _ ∧
        ¬ IsComparisonMap (𝟙 _) (𝟙 _) x x φ := by
  by_contra H
  refine not_isComparisonMap_loop (k := 0) (k' := 1) (by decide) ⟨?_, ?_⟩ <;>
  exact Classical.not_not.1 fun h => H ⟨_, base, _, hoPullback.mk_fst _ _ _ _ _,
    hoPullback.mk_snd _ _ _ _ _, h⟩

/-- The map induced by the collapse of the base to a point is not injective: it forgets loops. -/
theorem isInducedMap_collapse_not_injective
    {F : hoPullback base base ⟶ hoPullback (𝟙 (Δ[0] : SSet)) (𝟙 (Δ[0] : SSet))}
    (hF : IsInducedMap base base (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      (SSet.stdSimplex.isTerminalObj₀.from _) F) :
    loopPoint 0 ≫ F = loopPoint 1 ≫ F ∧ loopPoint 0 ≠ loopPoint 1 := by
  obtain ⟨h₁, h₂, -⟩ := hF
  refine ⟨hoPullback.hom_ext ?_ ?_ ?_, fun h => ?_⟩
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · have e := congrArg (· ≫ hoPullback.path base base) h
    simp only [loopPoint, hoPullback.mk_path] at e
    exact absurd (loopPath_injective e) (by decide)

/-- The endomorphism of the homotopy fibre product that replaces every loop by the constant one
keeps both points but is not induced by the identity maps. -/
theorem exists_not_isInducedMap :
    ∃ (Z : SSet.{0}) (x : (Δ[0] : SSet) ⟶ Z) (F : hoPullback x x ⟶ hoPullback x x),
      F ≫ hoPullback.fst x x = hoPullback.fst x x ∧ F ≫ hoPullback.snd x x = hoPullback.snd x x ∧
        ¬ IsInducedMap x x x x (𝟙 _) (𝟙 _) (𝟙 _) F := by
  refine ⟨_, base, hoPullback.fst base base ≫ hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) (rfl),
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  rintro ⟨-, -, h⟩
  rw [(ihom (Δ[1] : SSet)).map_id, Category.comp_id] at h
  have e := fun k => congrArg (loopPoint k ≫ ·) h
  have e' : ∀ k, loopPath k = base ≫ pathSpace.const loops := fun k => by
    have h' := (e k).symm
    simp only [loopPoint, hoPullback.mk_path, Category.assoc, hoPullback.lift_path,
      hoPullback.mk_fst_assoc, Category.id_comp] at h'
    exact h'
  exact absurd (loopPath_injective ((e' 0).trans (e' 1).symm)) (by decide)

end Loop

end Export
