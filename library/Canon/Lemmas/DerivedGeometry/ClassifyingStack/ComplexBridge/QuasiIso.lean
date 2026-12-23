import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.Comodule.Comonadic
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge

/-!
# Quasi-isomorphisms of complexes of comodules

A map of complexes of comodules is a quasi-isomorphism of the underlying tuples exactly when the
map of cochain complexes of comodules is a quasi-isomorphism.

## Main results

* `DerivedGeometry.ComoduleTuple.isQuasiIso_iff_quasiIso`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ComoduleTuple

open ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A map over the point permutes the positions. -/
theorem isIso_indexHom {X Y : Point k H} (φ : X ⟶ Y) : IsIso φ.1.1.indexHom := by
  refine ⟨fun _ => some (pos X), funext fun a => ?_, funext fun b => ?_⟩
  · change (φ.1.1.indexHom a).bind _ = some a
    rw [indexHom_pos φ a, eq_pos X a]
    rfl
  · change (some (pos X)).bind φ.1.1.indexHom = some b
    rw [eq_pos Y b]
    exact indexHom_pos φ _

/-- A map over the point is a quasi-isomorphism of tuples exactly when it is one at its
position. -/
theorem isQuasiIso_iff {X Y : Point k H} (φ : X ⟶ Y) :
    ModuleTuple.IsQuasiIso ((forget k H).map φ.1) ↔
      (φ.1.1.maps (pos Y)).IsQuasiIsoAt (pos X) := by
  refine ⟨fun h => h.2 _ _ (indexHom_pos φ _), fun h => ⟨isIso_indexHom φ, fun a j haj => ?_⟩⟩
  obtain rfl := eq_pos X a
  obtain rfl := eq_pos Y j
  exact h

/-- A map of complexes of comodules is a quasi-isomorphism exactly when the map of cochain
complexes is one. -/
theorem isQuasiIso_iff_quasiIso {X Y : Point k H} (φ : X ⟶ Y) :
    ModuleTuple.IsQuasiIso ((forget k H).map φ.1) ↔
      QuasiIso ((toCochainFunctor k H).map φ) := by
  rw [isQuasiIso_iff, ← HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    ((toCochainFunctor k H).map φ) (Comod.forget k H), quasiIso_iff]
  let c : ∀ n u (_ : u ∈ (complexOf X).deg n), (complexOf Y).toComod.carrier :=
    fun n u hu => (mapComponent φ n ⟨u, hu⟩).1
  have hX : ∀ i (v : ((complexOf X).toCochain.X i).carrier),
      (complexOf X).toCochainVal i v ∈ (complexOf X).deg (-i) := fun i v => Subtype.prop _
  constructor
  · intro h i
    rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (i - 1) i (i + 1) (by simp) (by simp)]
    refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
    · have hdz : (complexOf Y).diff ((complexOf Y).toCochainVal i z) = 0 :=
        ((complexOf Y).toCochainVal_d i z).symm.trans
          (congrArg ((complexOf Y).toCochainVal (i + 1)) hz)
      obtain ⟨x, hx, w, hw, e⟩ := (h (-i)).1 ((complexOf Y).toCochainVal i z)
        ⟨Subtype.prop (show (complexOf Y).deg (-i) from z), hdz⟩
      let z' : (complexOf Y).toComod.carrier := (complexOf Y).toCochainVal i z
      let w' : ((complexOf Y).toCochain.X (i - 1)).carrier :=
        ⟨-w, (congrArg (complexOf Y).deg (by omega : -(i - 1) = -i + 1)).ge (neg_mem hw)⟩
      have e' : (complexOf Y).diff w = c (-i) x hx.1 - z' := e
      have key : z' = c (-i) x hx.1 + (complexOf Y).diff ((complexOf Y).toCochainVal (i - 1) w') := by
        change _ = _ + (complexOf Y).diff (-w)
        rw [map_neg, e']
        abel
      exact ⟨(⟨x, hx.1⟩ : (complexOf X).deg (-i)), w',
        Subtype.ext (((complexOf X).toCochainVal_d i _).trans hx.2),
        Subtype.ext (key.trans (congrArg (c (-i) x hx.1 + ·) ((complexOf Y).toCochainVal_d_pred i w').symm))⟩
    · obtain ⟨y, hy, e⟩ := (h (-i)).2 ((complexOf X).toCochainVal i x) ⟨hX i x,
          ((complexOf X).toCochainVal_d i x).symm.trans
            (congrArg ((complexOf X).toCochainVal (i + 1)) hx)⟩
        ⟨(complexOf Y).toCochainVal (i - 1) w,
          (congrArg (complexOf Y).deg (by omega : -(i - 1) = -i + 1)).le
            (Subtype.prop (show (complexOf Y).deg (-(i - 1)) from w)),
          ((congrArg ((complexOf Y).toCochainVal i) hw).trans ((complexOf Y).toCochainVal_d_pred i w)).symm⟩
      let y' : ((complexOf X).toCochain.X (i - 1)).carrier :=
        ⟨y, (congrArg (complexOf X).deg (by omega : -(i - 1) = -i + 1)).ge hy⟩
      exact ⟨y', Subtype.ext (e.symm.trans ((complexOf X).toCochainVal_d_pred i y').symm)⟩
  · intro h n
    obtain ⟨i, rfl⟩ : ∃ i, n = -i := ⟨-n, (neg_neg n).symm⟩
    obtain ⟨hs, hi⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff _ (i - 1) i (i + 1) (by simp)
      (by simp)).1 (h i)
    refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
    · obtain ⟨x, w, hx, e⟩ := hs (⟨y, hy.1⟩ : (complexOf Y).deg (-i))
        (Subtype.ext (((complexOf Y).toCochainVal_d i _).trans hy.2))
      refine ⟨(complexOf X).toCochainVal i x, ⟨hX i x,
        ((complexOf X).toCochainVal_d i x).symm.trans
          (congrArg ((complexOf X).toCochainVal (i + 1)) hx)⟩,
        -(complexOf Y).toCochainVal (i - 1) w,
        (congrArg (complexOf Y).deg (by omega : -(i - 1) = -i + 1)).le
          (neg_mem (Subtype.prop (show (complexOf Y).deg (-(i - 1)) from w))), ?_⟩
      have e' : y = c (-i) ((complexOf X).toCochainVal i x) (hX i x) +
          (complexOf Y).diff ((complexOf Y).toCochainVal (i - 1) w) :=
        (congrArg ((complexOf Y).toCochainVal i) e).trans (congrArg (_ + ·) ((complexOf Y).toCochainVal_d_pred i w))
      let y₀ : (complexOf Y).toComod.carrier := y
      change (complexOf Y).diff (-(complexOf Y).toCochainVal (i - 1) w) =
        c (-i) ((complexOf X).toCochainVal i x) (hX i x) - y₀
      rw [map_neg, show y₀ = _ from e']
      abel
    · obtain ⟨w, hw, e⟩ := hb
      let w' : ((complexOf Y).toCochain.X (i - 1)).carrier :=
        ⟨w, (congrArg (complexOf Y).deg (by omega : -(i - 1) = -i + 1)).ge hw⟩
      obtain ⟨y, hy⟩ := hi (⟨x, hx.1⟩ : (complexOf X).deg (-i)) w'
        (Subtype.ext (((complexOf X).toCochainVal_d i _).trans hx.2))
        (Subtype.ext (e.symm.trans ((complexOf Y).toCochainVal_d_pred i w').symm))
      exact ⟨(complexOf X).toCochainVal (i - 1) y,
        (congrArg (complexOf X).deg (by omega : -(i - 1) = -i + 1)).le
          (Subtype.prop (show (complexOf X).deg (-(i - 1)) from y)),
        ((congrArg ((complexOf X).toCochainVal i) hy).trans ((complexOf X).toCochainVal_d_pred i y)).symm⟩

end DerivedGeometry.ComoduleTuple
