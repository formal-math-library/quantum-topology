/-
Forgetting the embedding of combinations of cobordisms that are placed into the hole of a picture.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlacedForget
import Canon.Lemmas.BarNatan.DiskCob3l.Forget
import Canon.Lemmas.BarNatan.DiskCob3l.Plug
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# Forgetting the embedding of placed combinations of cobordisms

A picture with one hole takes combinations of embedded cobordisms in the cylinder over the hole to
combinations of cobordisms in the whole cylinder.  If the embedding is forgotten, the result depends
only on the underlying combination of abstract cobordisms.

## Main results

* `BarNatan.DiskCob3l.forget_map_plug_eq_zero`: a combination whose underlying combination of
  abstract cobordisms is zero modulo the local relations keeps this property.
-/

open CategoryTheory Set

noncomputable section

namespace BarNatan

/-- A functor of one variable that is additive in its only slot is additive. -/
theorem IsSlotAdditive.map_add_of_fin_one {C : Fin 1 → Type*} [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] {C' : Type*} [Category* C'] [Preadditive C'] {F : (∀ i, C i) ⥤ C'}
    (hF : IsSlotAdditive F) {X Y : ∀ i, C i} (f g : ∀ i, X i ⟶ Y i) :
    F.map (X := X) (Y := Y) (fun i => f i + g i) =
      F.map (X := X) (Y := Y) f + F.map (X := X) (Y := Y) g := by
  have h := hF X Y f 0 (f 0) (g 0)
  have key : ∀ u : ∀ i, X i ⟶ Y i, Function.update f 0 (u 0) = u := fun u => funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact Function.update_self ..
  rwa [key, key, key fun i => f i + g i] at h

namespace DiskCob3l

open DiskCob3 (Plugs typeIso isReading_type IsCobordism)

variable {m k : ℕ} {P : ArcPicture (Fin 1) (fun _ => m) k} (hP : P.IsCollared)
  {S T : DiskCob3 (circlePoints m)} {S' T' : DiskCob3 (circlePoints k)}

include hP in
/-- A smoothing in the hole of a picture is plugged into its arcs. -/
theorem eq_place (hS : Plugs (P.coordHomeomorph 0) (⋃₀ P.arcs) S S') :
    S' = P.place hP fun _ => S :=
  hS.unique ⟨hS.image_subset, hS.disjoint, by
    change ⋃₀ P.arcs ∪ ⋃ i, P.coord i '' S.curve = _
    rw [iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]]
    rfl⟩

/-- A cobordism in the hole of a picture is plugged into the curtains over its arcs. -/
theorem plug_homMk_eq_placeMap
    (hS : Plugs (P.coordHomeomorph 0) (⋃₀ P.arcs) S (P.place hP fun _ => S))
    (hT : Plugs (P.coordHomeomorph 0) (⋃₀ P.arcs) T (P.place hP fun _ => T)) {C : Set (ℂ × ℝ)}
    (hC : IsCobordism S T C) : DiskCob3.plug hS hT (DiskCob3.homMk C hC) =
      ArcPicture.placeMap hP fun _ => DiskCob3.homMk C hC := by
  have h : DiskCob3.plugSurface (P.coordHomeomorph 0) (⋃₀ P.arcs) C =
      P.actSurface fun _ => C := by
    rw [DiskCob3.plugSurface_eq, union_comm]
    exact congrArg (_ ∪ ·) (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]; rfl).symm
  exact (DiskCob3.homMk_eq_homMk.2 (h ▸ DiskCob3.Isotopic.refl _)).trans
    (ArcPicture.placeMap_homMk hP fun _ => hC).symm

include hP in
/-- **Forgetting the embedding of placed combinations**: a combination of embedded cobordisms whose
underlying combination of abstract cobordisms is zero still has this property when it is placed into
the hole of a picture. -/
theorem forget_map_plug_eq_zero (hS : Plugs (P.coordHomeomorph 0) (⋃₀ P.arcs) S S')
    (hT : Plugs (P.coordHomeomorph 0) (⋃₀ P.arcs) T T')
    {x : (proj (circlePoints m)).obj S ⟶ (proj (circlePoints m)).obj T}
    (hx : (forget m).map x = 0) : (forget k).map (plug hS hT x) = 0 := by
  obtain ⟨c, L, R, h⟩ := P.exists_isRecord
  obtain rfl := eq_place hP hS
  obtain rfl := eq_place hP hT
  set D := c.toArcDiagram
  have hD : D.IsDrawable := c.isRegions.1
  let θ (V : DiskCob3 (circlePoints m)) := (Cob3l.proj k).mapIso (typeIso (isReading_type _)
    (ArcPicture.isReading_place hP h.pair (fun _ : Fin 1 => isReading_type V) h.closed_arcs hD))
  let G : (Cob3l.of S.type ⟶ Cob3l.of T.type) →+
      (Cob3l.of (D.smoothing fun _ => S.type) ⟶ Cob3l.of (D.smoothing fun _ => T.type)) :=
    AddMonoidHom.mk' (fun f => (D.coblOp hD).map (X := fun _ => Cob3l.of S.type)
      (Y := fun _ => Cob3l.of T.type) fun _ => f)
      fun f g => (D.isSlotAdditive_coblOp hD).map_add_of_fin_one (fun _ => f) fun _ => g
  let Φ : ((proj (circlePoints m)).obj S ⟶ (proj (circlePoints m)).obj T) →+
      (Cob3l.of (ArcPicture.place hP fun _ => S).type ⟶ Cob3l.of (D.smoothing fun _ => T.type)) :=
    (Preadditive.rightComp _ (θ T).hom).comp ((forget k).mapAddHom.comp (plug hS hT))
  let Ψ : ((proj (circlePoints m)).obj S ⟶ (proj (circlePoints m)).obj T) →+
      (Cob3l.of (ArcPicture.place hP fun _ => S).type ⟶ Cob3l.of (D.smoothing fun _ => T.type)) :=
    (Preadditive.leftComp _ (θ S).hom).comp (G.comp (forget m).mapAddHom)
  have key : EqOn Φ Ψ {y | ∃ C hC, y = homMk C hC} := by
    rintro _ ⟨C, hC, rfl⟩
    have h1 : (Cob3l.proj k).map ((DiskCob3.forget k).map
        (ArcPicture.placeMap hP fun _ => DiskCob3.homMk C hC)) ≫ (θ T).hom =
          (θ S).hom ≫ Cob3l.homMk (D.map fun _ => DiskCob3.abstract hC) :=
      ((Cob3l.proj k).map_comp _ _).symm.trans ((congrArg (Cob3l.proj k).map
        (ArcPicture.forget_map_placeMap_comp hP h.pair h.closed_arcs hD (fun _ => isReading_type S)
          (fun _ => isReading_type T) fun _ => hC)).trans ((Cob3l.proj k).map_comp _ _))
    have h2 : (forget k).map (plug hS hT (homMk C hC)) = (Cob3l.proj k).map
        ((DiskCob3.forget k).map (ArcPicture.placeMap hP fun _ => DiskCob3.homMk C hC)) := by
      rw [← plug_homMk_eq_placeMap hP hS hT hC]
      exact (congrArg (forget k).map (plug_map hS hT _)).trans (forget_map_homMk _)
    have h3 : G ((forget m).map (homMk C hC)) =
        Cob3l.homMk (D.map fun _ => DiskCob3.abstract hC) :=
      (congrArg G (forget_map_homMk hC)).trans (D.coblOp_map hD fun _ => DiskCob3.abstract hC)
    exact (congrArg (· ≫ (θ T).hom) h2).trans (h1.trans (congrArg ((θ S).hom ≫ ·) h3.symm))
  have h2 : Φ x = Ψ x := AddMonoidHom.eqOn_closure key (mem_closure_homMk x)
  have h3 : Ψ x = 0 := (congrArg (fun f => (θ S).hom ≫ G f) hx).trans
    ((congrArg ((θ S).hom ≫ ·) (map_zero G)).trans Limits.comp_zero)
  exact (cancel_mono (θ T).hom).1 (h2.trans (h3.trans Limits.zero_comp.symm))

end DiskCob3l

end BarNatan
