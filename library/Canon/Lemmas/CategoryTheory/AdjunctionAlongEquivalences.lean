import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Adjunctions along equivalences

If `F' : C' ⥤ D'` is isomorphic to `F : C ⥤ D` along equivalences `Φ : C ⥤ C'` and `Ψ : D ⥤ D'`,
adjoints of `F` give adjoints of `F'`, and whatever adjoint of `F'` one takes, its counit (unit)
at an object `Ψ k` is the image of that of `F` at `k`, up to a unique isomorphism.

## Main results

* `CategoryTheory.Adjunction.exists_iso_counit_along`: the comparison of counits.
* `CategoryTheory.Adjunction.exists_iso_unit_along`: the comparison of units.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {Φ : C ⥤ C'} {Ψ : D ⥤ D'}
  [Φ.IsEquivalence] [Ψ.IsEquivalence]

omit [Φ.IsEquivalence] [Ψ.IsEquivalence] in
/-- An arrow out of a value of `F` that differs from a counit by an isomorphism of the sources has
an invertible transpose. -/
theorem isIso_transpose_of_map_comp_eq_counit (adj : F ⊣ G) {x : C} {y : D} (i : G.obj y ⟶ x)
    (hi : IsIso i) (e : F.obj x ⟶ y) (h : F.map i ≫ e = adj.counit.app y) :
    IsIso (adj.unit.app x ≫ G.map e) := by
  have h' : i ≫ adj.homEquiv x y e = 𝟙 _ := by
    rw [← adj.homEquiv_naturality_left, h, adj.homEquiv_unit]
    exact adj.right_triangle_components y
  have he : IsIso (adj.homEquiv x y e) := by
    rw [← IsIso.inv_eq_of_hom_inv_id h']
    infer_instance
  rwa [adj.homEquiv_unit] at he

/-- A right adjoint transfers along equivalences. -/
theorem exists_rightAdjoint_along (adj : F ⊣ G) (α : F ⋙ Ψ ≅ Φ ⋙ F') :
    ∃ G' : D' ⥤ C', Nonempty (F' ⊣ G') :=
  ⟨_, ⟨((Φ.asEquivalence.symm.toAdjunction.comp adj).comp Ψ.asEquivalence.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ.inv α ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Φ.asEquivalence.counitIso F' ≪≫ F'.leftUnitor)⟩⟩

/-- A left adjoint transfers along equivalences. -/
theorem exists_leftAdjoint_along {L : D ⥤ C} (adj : L ⊣ F) (α : F ⋙ Ψ ≅ Φ ⋙ F') :
    ∃ L' : D' ⥤ C', Nonempty (L' ⊣ F') :=
  ⟨_, ⟨((Ψ.asEquivalence.symm.toAdjunction.comp adj).comp Φ.asEquivalence.toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerLeft Φ.inv α ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Φ.asEquivalence.counitIso F' ≪≫ F'.leftUnitor)⟩⟩

/-- The counit of any right adjoint of the transferred functor at an object `Ψ k` is the image
of the counit at `k`. -/
theorem exists_iso_counit_along (adj : F ⊣ G) (α : F ⋙ Ψ ≅ Φ ⋙ F') {G' : D' ⥤ C'}
    (adj' : F' ⊣ G') (k : D) :
    ∃ u : Φ.obj (G.obj k) ≅ G'.obj (Ψ.obj k),
      F'.map u.hom ≫ adj'.counit.app (Ψ.obj k) =
        α.inv.app (G.obj k) ≫ Ψ.map (adj.counit.app k) := by
  let w := α.inv.app (G.obj k) ≫ Ψ.map (adj.counit.app k)
  let u := adj'.homEquiv (Φ.obj (G.obj k)) (Ψ.obj k) w
  have hu : F'.map u ≫ adj'.counit.app (Ψ.obj k) = w :=
    (adj'.homEquiv_counit _ _ u).symm.trans (Equiv.symm_apply_apply _ _)
  let i := Φ.objObjPreimageIso (G'.obj (Ψ.obj k))
  let v := adj.homEquiv _ k
    (Ψ.preimage (α.hom.app _ ≫ F'.map i.hom ≫ adj'.counit.app (Ψ.obj k)))
  have hv : F'.map (i.inv ≫ Φ.map v) ≫ w = adj'.counit.app (Ψ.obj k) := by
    have h : F.map v ≫ adj.counit.app k =
        Ψ.preimage (α.hom.app _ ≫ F'.map i.hom ≫ adj'.counit.app (Ψ.obj k)) :=
      (adj.homEquiv_counit _ _ v).symm.trans (Equiv.symm_apply_apply _ _)
    have e := α.inv.naturality v
    dsimp at e
    simp only [w, F'.map_comp, Category.assoc, reassoc_of% e]
    rw [← Ψ.map_comp, h, Ψ.map_preimage]
    simp [← F'.map_comp_assoc]
  have h₁ : (i.inv ≫ Φ.map v) ≫ u = 𝟙 _ := by
    refine (adj'.homEquiv _ _).symm.injective ?_
    rw [adj'.homEquiv_counit, adj'.homEquiv_counit, F'.map_comp, Category.assoc, hu, hv]
    simp
  obtain ⟨s, hs⟩ := Φ.map_surjective (u ≫ i.inv ≫ Φ.map v)
  have h₂ : u ≫ i.inv ≫ Φ.map v = 𝟙 _ := by
    have hs' : s = 𝟙 _ := by
      refine (adj.homEquiv _ _).symm.injective (Ψ.map_injective ?_)
      rw [adj.homEquiv_counit, adj.homEquiv_counit, ← cancel_epi (α.inv.app (G.obj k))]
      have e := α.inv.naturality s
      dsimp at e
      simp only [Ψ.map_comp, Functor.map_id, Category.id_comp, ← reassoc_of% e]
      rw [hs, F'.map_comp, Category.assoc]
      change _ ≫ F'.map (i.inv ≫ Φ.map v) ≫ w = w
      rw [hv, hu]
    rw [← hs, hs', Φ.map_id]
  exact ⟨⟨u, i.inv ≫ Φ.map v, h₂, h₁⟩, hu⟩

/-- The unit of any left adjoint of the transferred functor at an object `Ψ k` is the image of
the unit at `k`. -/
theorem exists_iso_unit_along {L : D ⥤ C} (adj : L ⊣ F) (α : F ⋙ Ψ ≅ Φ ⋙ F') {L' : D' ⥤ C'}
    (adj' : L' ⊣ F') (k : D) :
    ∃ u : L'.obj (Ψ.obj k) ≅ Φ.obj (L.obj k),
      adj'.unit.app (Ψ.obj k) ≫ F'.map u.hom =
        Ψ.map (adj.unit.app k) ≫ α.hom.app (L.obj k) := by
  let w := Ψ.map (adj.unit.app k) ≫ α.hom.app (L.obj k)
  let u := (adj'.homEquiv (Ψ.obj k) (Φ.obj (L.obj k))).symm w
  have hu : adj'.unit.app (Ψ.obj k) ≫ F'.map u = w :=
    (adj'.homEquiv_unit _ _ u).symm.trans (Equiv.apply_symm_apply _ _)
  let i := Φ.objObjPreimageIso (L'.obj (Ψ.obj k))
  let v := (adj.homEquiv k _).symm
    (Ψ.preimage (adj'.unit.app (Ψ.obj k) ≫ F'.map i.inv ≫ α.inv.app _))
  have hv : w ≫ F'.map (Φ.map v ≫ i.hom) = adj'.unit.app (Ψ.obj k) := by
    have h : adj.unit.app k ≫ F.map v =
        Ψ.preimage (adj'.unit.app (Ψ.obj k) ≫ F'.map i.inv ≫ α.inv.app _) :=
      (adj.homEquiv_unit _ _ v).symm.trans (Equiv.apply_symm_apply _ _)
    have e := α.hom.naturality v
    dsimp at e
    simp only [w, F'.map_comp, Category.assoc, ← reassoc_of% e]
    rw [← Ψ.map_comp_assoc, h, Ψ.map_preimage]
    simp [← F'.map_comp]
  have h₁ : u ≫ Φ.map v ≫ i.hom = 𝟙 _ := by
    refine (adj'.homEquiv _ _).injective ?_
    rw [adj'.homEquiv_unit, adj'.homEquiv_unit, F'.map_comp, ← Category.assoc, hu, hv]
    simp
  obtain ⟨s, hs⟩ := Φ.map_surjective ((Φ.map v ≫ i.hom) ≫ u)
  have h₂ : (Φ.map v ≫ i.hom) ≫ u = 𝟙 _ := by
    have hs' : s = 𝟙 _ := by
      refine (adj.homEquiv _ _).injective (Ψ.map_injective ?_)
      rw [adj.homEquiv_unit, adj.homEquiv_unit, ← cancel_mono (α.hom.app (L.obj k))]
      have e := α.hom.naturality s
      dsimp at e
      simp only [Ψ.map_comp, Functor.map_id, Category.assoc, e]
      erw [Ψ.map_id, Category.id_comp]
      rw [hs, F'.map_comp, ← Category.assoc, ← Category.assoc]
      change (w ≫ F'.map (Φ.map v ≫ i.hom)) ≫ F'.map u = w
      rw [hv, hu]
    rw [← hs, hs', Φ.map_id]
  exact ⟨⟨u, Φ.map v ≫ i.hom, h₁, h₂⟩, hu⟩

/-- An arrow into a value of `F` has an invertible transpose if its image along the equivalences
has one. -/
theorem isIso_transpose_of_along {L : D ⥤ C} (adj : L ⊣ F) (α : F ⋙ Ψ ≅ Φ ⋙ F') {L' : D' ⥤ C'}
    (adj' : L' ⊣ F') {k : D} {x : C} (e : k ⟶ F.obj x)
    (he : IsIso ((adj'.homEquiv (Ψ.obj k) (Φ.obj x)).symm (Ψ.map e ≫ α.hom.app x))) :
    IsIso (L.map e ≫ adj.counit.app x) := by
  obtain ⟨u, hu⟩ := exists_iso_unit_along adj α adj' k
  let a := (adj.homEquiv k x).symm e
  have ha : adj.unit.app k ≫ F.map a = e :=
    (adj.homEquiv_unit _ _ a).symm.trans (Equiv.apply_symm_apply _ _)
  have h : (adj'.homEquiv (Ψ.obj k) (Φ.obj x)).symm (Ψ.map e ≫ α.hom.app x) = u.hom ≫ Φ.map a := by
    refine (adj'.homEquiv _ _).injective ?_
    rw [Equiv.apply_symm_apply, adj'.homEquiv_unit, F'.map_comp, reassoc_of% hu, ← ha,
      Ψ.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (α.hom.naturality a)
  rw [h] at he
  have := IsIso.of_isIso_comp_left u.hom (Φ.map a)
  have hfin : IsIso a := isIso_of_reflects_iso a Φ
  rwa [show a = L.map e ≫ adj.counit.app x from adj.homEquiv_counit k x e] at hfin

end CategoryTheory.Adjunction
