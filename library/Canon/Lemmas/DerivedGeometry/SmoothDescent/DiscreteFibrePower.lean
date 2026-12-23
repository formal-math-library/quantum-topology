import Canon.Lemmas.DerivedGeometry.SmoothDescent.ContractibleSections
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.Lemmas.SatakeTheory.CrystalMaps.FamilyPoints

/-!
# Fibre powers over a discrete left fibration

Let `q : K ⟶ S` be a discrete left fibration, such as the points of a prestack of sets, and `φ` a
map from `U` to `K`.  If the families of simplices of `U` over one simplex of `S` are the simplices
of `L`, the fibre powers of `φ` are the full parts of `L` on the vertices whose members have one
image in `K`.

## Main results

* `DerivedGeometry.isIso_tupleMap_commonImage`: the fibre powers;
* `DerivedGeometry.hasContractibleSections_of_commonImage`: sections of left fibrations over them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat hiding const_app_vertex

noncomputable section

namespace DerivedGeometry

variable {L U K S : SSet.{u}} {φ : U ⟶ K} {q : K ⟶ S} {m : SimplexCategory}
  {r : Fin (m.len + 1) → (L ⟶ U)}

variable (φ r) in
/-- The vertices whose members have one image. -/
def commonImage : Set (L _⦋0⦌) :=
  {w | ∀ a, φ.app _ ((r a).app _ w) = φ.app _ ((r 0).app _ w)}

variable (φ r) in
/-- The part of `L` on the vertices whose members have one image. -/
abbrev commonPart : L.Subcomplex := InfinityCat.fullSubcomplex L (commonImage φ r)

variable (hq : IsDiscreteLeftFibration q) (hr : ∀ a, r a ≫ φ ≫ q = r 0 ≫ φ ≫ q)

include hq hr in
/-- There all members have one image. -/
theorem commonPart_comp (a : Fin (m.len + 1)) :
    ((commonPart φ r).ι ≫ r a) ≫ φ = (commonPart φ r).ι ≫ r 0 ≫ φ :=
  hq.hom_ext (by simp only [Category.assoc, hr a]) fun v => by
    have h := v.2 (𝟙 _) a
    rw [op_id, Functor.map_id_apply] at h
    exact h

variable (hu : ∀ (n : SimplexCategoryᵒᵖ) (u : Fin (m.len + 1) → U.obj n),
  (∀ a, q.app n (φ.app n (u a)) = q.app n (φ.app n (u 0))) →
    ∃! z : L.obj n, ∀ a, (r a).app n z = u a)

include hu in
/-- **The fibre powers.** -/
theorem isIso_tupleMap_commonImage :
    IsIso (SatakeTheory.tupleMap _ _ (commonPart_comp hq hr)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro z z' h
    have h' : ∀ a, (r a).app n z.1 = (r a).app n z'.1 := fun a => congrArg (fun p => p.1.2 a) h
    refine Subtype.ext ((hu n (fun a => (r a).app n z'.1) fun a => ?_).unique h' fun a => rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hr a) n) z'.1
  · rintro ⟨⟨x, u⟩, hx⟩
    obtain ⟨z, hz, -⟩ := hu n u fun a => congrArg (q.app n) ((hx a).trans (hx 0).symm)
    refine ⟨⟨z, fun v a => ?_⟩, Subtype.ext (Prod.ext ?_ (funext hz))⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply,
        NatTrans.naturality_apply, hz, hz, hx a, hx 0]
    · exact (congrArg (φ.app n) (hz 0)).trans (hx 0)

include hq hr hu in
/-- **Sections over the fibre powers.** -/
theorem hasContractibleSections_of_commonImage {W : Over K} (hW : SSet.leftFibrations W.hom)
    (h : HasContractibleSections W ((commonPart φ r).ι ≫ r 0 ≫ φ)) :
    HasContractibleSections W (fibrePowerObj.image φ m) := by
  have := isIso_tupleMap_commonImage hq hr hu
  let g : Over.mk ((commonPart φ r).ι ≫ r 0 ≫ φ) ⟶ Over.mk (fibrePowerObj.image φ m) :=
    Over.homMk (SatakeTheory.tupleMap _ _ (commonPart_comp hq hr)) rfl
  have : IsIso ((Over.forget K).map g) := this
  have : IsIso g := isIso_of_reflects_iso g (Over.forget K)
  exact h.of_isLocalAlong hW g (isLocalAlong_of_isIso hW g)

end DerivedGeometry
