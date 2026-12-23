import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.DiagonalTorus
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.GmPoints

/-!
# The multiplicative group is a torus

## Main results

* `ComplementaryLemmas.HiggsForms.isTorus_gmOver`: the multiplicative group over a scheme is a torus.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace ComplementaryLemmas.HiggsForms

open CameralPresentation

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

instance isCommMonObj_gmOver : IsCommMonObj (gmOver p) where
  mul_comm := by
    have h := gmOver_mul_comm (snd (gmOver p) (gmOver p)) (fst (gmOver p) (gmOver p))
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp] at h
    exact h

variable {p} {T : Over X}

/-- The function of a point of the split torus of rank one. -/
theorem torusCoords_comp_val {T' : Over X} (h : T' ⟶ T) (f : T ⟶ (splitTorus X 1).X) :
    (torusCoords (h ≫ f) 0).val = h.left.appTop (torusCoords f 0).val :=
  congrArg Units.val (torusCoords_comp h f 0)

theorem splitTorus_ext {f g : T ⟶ (splitTorus X 1).X}
    (h : (torusCoords f 0).val = (torusCoords g 0).val) : f = g :=
  torusCoords_injective (funext fun i => Units.ext (by rwa [Subsingleton.elim i 0]))

variable (p)

/-- The split torus of rank one is the multiplicative group. -/
theorem nonempty_splitTorus_iso : Nonempty (splitTorus X 1 ≅ ⟨gmOver p⟩) := by
  obtain ⟨f, hf⟩ := exists_unitOf_eq (p := p) (torusCoords (𝟙 (splitTorus X 1).X) 0).isUnit
  let g : gmOver p ⟶ (splitTorus X 1).X := ofTorusCoords fun _ => (isUnit_unitOf (𝟙 _)).unit
  have hg : (torusCoords g 0).val = unitOf (𝟙 (gmOver p)) :=
    congrArg Units.val (congrFun (torusCoords_ofTorusCoords _) 0)
  have hf' {T : Over X} (y : T ⟶ (splitTorus X 1).X) : unitOf (y ≫ f) = (torusCoords y 0).val := by
    rw [unitOf_comp, hf, ← torusCoords_comp_val, Category.comp_id]
  have hg' {T : Over X} (y : T ⟶ gmOver p) : (torusCoords (y ≫ g) 0).val = unitOf y := by
    rw [torusCoords_comp_val, hg, ← unitOf_comp, Category.comp_id]
  let e : (splitTorus X 1).X ≅ gmOver p :=
    ⟨f, g, splitTorus_ext (by rw [hg', ← Category.id_comp f, hf']),
      unitOf_injective (by rw [hf', ← Category.id_comp g, hg'])⟩
  have : IsMonHom e.hom := isMonHom_of_points f fun y z => unitOf_injective (by
    rw [unitOf_mul, hf', hf', hf', torusCoords_mul]
    rfl)
  exact ⟨CommGrp.mkIso' e⟩

theorem isTorus_gmOver : GroupScheme.IsTorus ⟨gmOver p⟩ :=
  let ⟨e'⟩ := nonempty_splitTorus_iso p
  let ⟨Y, f, h₁, h₂, h₃, n, ⟨e⟩⟩ := isTorus_splitTorus X 1
  ⟨Y, f, h₁, h₂, h₃, n, ⟨((Over.pullback f).mapCommGrp.mapIso e').symm ≪≫ e⟩⟩

end ComplementaryLemmas.HiggsForms
