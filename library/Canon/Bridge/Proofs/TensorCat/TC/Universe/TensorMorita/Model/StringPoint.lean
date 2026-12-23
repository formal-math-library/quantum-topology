import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalTransformation
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelHomInverse
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCondition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringColumn
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringReindex

/-!
# Strings over one point, and the diagram of strings

Over one point a morphism of level diagrams is given by monoidal equivalences and an icon by
monoidal transformations, so every edge is invertible and every morphism of strings an isomorphism:
the diagram of strings of Morita diagrams is a diagram of strings.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {C : LevelCondition k} {m : ℕ} {P R : Type} [Preorder P]
  [Preorder R] [Subsingleton P]

/-- Over one point icons between morphisms out of a Morita diagram are invertible. -/
theorem CollageHom.isIso_icon {B B' : Collage k P} (hB : B.IsMoritaDiagram) {F G : CollageHom B B'}
    (η : F ⟶ G) : IsIso η := by
  have hη : ∀ i j h, IsIso (η.app i j h) := by
    intro i j h
    obtain rfl := Subsingleton.elim i j
    let := B.monoidal i
    let := B'.monoidal i
    obtain ⟨r⟩ := hB.rigid i
    let core (H : CollageHom B B') : (H.app i i le_rfl).CoreMonoidal :=
      { εIso := H.ε i
        μIso := fun X Y ↦ H.μ le_rfl le_rfl X Y
        μIso_hom_natural_left := fun f Y ↦ H.μ_naturality_left le_rfl le_rfl f Y
        μIso_hom_natural_right := fun X g ↦ H.μ_naturality_right le_rfl le_rfl X g
        associativity := fun X Y Z ↦ H.μ_assoc le_rfl le_rfl le_rfl X Y Z
        left_unitality := fun X ↦ (H.μ_lu le_rfl X).symm
        right_unitality := fun X ↦ (H.μ_ru le_rfl X).symm }
    let := (core F).toMonoidal
    let := (core G).toMonoidal
    have : NatTrans.IsMonoidal (η.app i i le_rfl) :=
      { unit := η.ε_comm i
        tensor := fun X Y ↦ (η.μ_comm le_rfl le_rfl X Y).trans (Category.assoc _ _ _).symm }
    exact isIso_of_rightRigid (η.app i i le_rfl)
  exact (CollageHom.isoMk η (fun i j h ↦ have := hη i j h; inv (η.app i j h))
    (fun i j h ↦ have := hη i j h; IsIso.hom_inv_id _)
    fun i j h ↦ have := hη i j h; IsIso.inv_hom_id _).isIso_hom

/-- Over one point icons between morphisms out of Morita diagrams are invertible. -/
theorem LevelHom.isIso_icon {L L' : LevelData k m P}
    (hL : ∀ S, (L.collage S).IsMoritaDiagram) {F G : LevelHom L L'} (η : F ⟶ G) : IsIso η :=
  (LevelHom.isoMk η fun S ↦ CollageHom.isIso_icon (hL S) (η.app S)).isIso_hom

/-- Over one point all functors of a morphism of level diagrams are equivalences. -/
theorem LevelHom.isEquivalence_app {L L' : LevelData k m P} (F : LevelHom L L')
    (S : Fin m → Bool) (i j : P) (h : i ≤ j) : ((F.hom S).app i j h).IsEquivalence := by
  obtain rfl := Subsingleton.elim i j
  exact (F.hom S).isEquivalence i

namespace LevelCondition

/-- Over one point morphisms of strings of Morita diagrams are invertible. -/
theorem isGroupoid_stringCat_point
    (hC : ∀ (L : C.Obj m P) S, (L.1.collage S).IsMoritaDiagram) :
    IsGroupoid (C.StringCat m P R) := by
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | mk η =>
    have : IsIso η :=
      (LevelString.isoMk η fun h ↦ LevelHom.isIso_icon (hC _) (η.app h)).isIso_hom
    exact inferInstanceAs (IsIso ((C.stringIncl _).map η))

omit [Subsingleton P] in
/-- Strings of length `1` with equal vertices and isomorphic edges are isomorphic. -/
theorem nonempty_iso_of_vertices {U U' : Fin 2 → C.Obj m P} (hU : U = U')
    {x : C.StringsWith U} {y : C.StringsWith U'} {L L' : LevelData k m P} {F G : LevelHom L L'}
    (e : F ≅ G) (hL : (U 0).1 = L) (hL' : (U 1).1 = L')
    (hx : HEq (x.map (Fin.zero_le (1 : Fin 2))) F) (hy : HEq (y.map (Fin.zero_le (1 : Fin 2))) G) :
    Nonempty ((⟨U, x⟩ : C.StringCat m P (Fin 2)) ≅ ⟨U', y⟩) := by
  subst hU hL hL'
  cases eq_of_heq hx
  cases eq_of_heq hy
  obtain ⟨i⟩ := LevelString.nonempty_iso_of_edge (x := x) (y := y) e
  exact ⟨(C.stringIncl U).mapIso i⟩

omit [Subsingleton P] in
/-- An edge all of whose functors are equivalences is the first edge of a triangle with degenerate
long edge. -/
theorem exists_right_inverse (f : C.StringCat m P (Fin 2))
    (hf : ∀ S i j h,
      (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j h).IsEquivalence) :
    ∃ (s : C.StringCat m P (Fin 3)) (z : C.StringCat m P (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 2).toOrderHom).obj s ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj s ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) := by
  obtain ⟨V, x⟩ := f
  let F : LevelHom (V 0).1 (V 1).1 := x.map (Fin.zero_le (1 : Fin 2))
  have : ∀ S i j h, ((F.hom S).app i j h).IsEquivalence := hf
  let W : Fin 3 → C.Obj m P := ![V 0, V 1, V 0]
  refine ⟨⟨W, LevelString.ofTriangle (W := fun β ↦ (W β).1) F.compInverse⟩,
    ⟨fun _ ↦ V 0, LevelString.single⟩, ?_, ?_⟩
  · exact nonempty_iso_of_vertices
      (funext (Fin.forall_fin_two.2 ⟨(V 0).pullback_id, (V 1).pullback_id⟩)) (Iso.refl F)
      (congrArg Subtype.val (V 0).pullback_id) (congrArg Subtype.val (V 1).pullback_id)
      F.heq_pullback_id HEq.rfl
  · refine nonempty_iso_of_vertices (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      (Iso.refl ((LevelHom.id (V 0).1).pullback (ColourMap.id m) OrderHom.id)) ?_ ?_ ?_ ?_
    exacts [rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl]

omit [Subsingleton P] in
/-- An edge all of whose functors are equivalences is the second edge of a triangle with degenerate
long edge. -/
theorem exists_left_inverse (f : C.StringCat m P (Fin 2))
    (hf : ∀ S i j h,
      (((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).app i j h).IsEquivalence) :
    ∃ (t : C.StringCat m P (Fin 3)) (z : C.StringCat m P (Fin 1)),
      Nonempty ((restrictVertices (SimplexCategory.δ 0).toOrderHom).obj t ≅ f) ∧
        Nonempty ((restrictVertices (SimplexCategory.δ 1).toOrderHom).obj t ≅
          (restrictVertices (SimplexCategory.σ 0).toOrderHom).obj z) := by
  obtain ⟨V, x⟩ := f
  let F : LevelHom (V 0).1 (V 1).1 := x.map (Fin.zero_le (1 : Fin 2))
  have : ∀ S i j h, ((F.hom S).app i j h).IsEquivalence := hf
  let W : Fin 3 → C.Obj m P := ![V 1, V 0, V 1]
  refine ⟨⟨W, LevelString.ofTriangle (W := fun β ↦ (W β).1) F.inverseComp⟩,
    ⟨fun _ ↦ V 1, LevelString.single⟩, ?_, ?_⟩
  · exact nonempty_iso_of_vertices
      (funext (Fin.forall_fin_two.2 ⟨(V 0).pullback_id, (V 1).pullback_id⟩)) (Iso.refl F)
      (congrArg Subtype.val (V 0).pullback_id) (congrArg Subtype.val (V 1).pullback_id)
      F.heq_pullback_id HEq.rfl
  · refine nonempty_iso_of_vertices (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      (Iso.refl ((LevelHom.id (V 1).1).pullback (ColourMap.id m) OrderHom.id)) ?_ ?_ ?_ ?_
    exacts [rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl]

end LevelCondition

/-- The diagram of strings of diagrams of the Morita 3-category is a diagram of strings. -/
theorem moritaCondition.isStringDiagram : (moritaCondition k).stringDiagram.IsStringDiagram where
  isStringColumn γ a := LevelCondition.isStringColumn γ a
  isInvertibleString _ f :=
    ⟨LevelCondition.exists_right_inverse (C := moritaCondition k) (P := Fin 1) f
        (LevelHom.isEquivalence_app (P := Fin 1) _),
      LevelCondition.exists_left_inverse (C := moritaCondition k) (P := Fin 1) f
        (LevelHom.isEquivalence_app (P := Fin 1) _)⟩
  isGroupoid _ b :=
    LevelCondition.isGroupoid_stringCat_point (C := moritaCondition k) (P := Fin 1)
      (R := Fin (b.unop.len + 1)) fun L S ↦ L.2.1.isMoritaDiagram S

end Canon

end
