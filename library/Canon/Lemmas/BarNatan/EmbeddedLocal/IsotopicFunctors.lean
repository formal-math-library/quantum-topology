/-
Operations whose values differ by a homeomorphism of the disc.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Isotopies
import Canon.Lemmas.BarNatan.SlotAdditiveIso

/-!
# Operations that differ by a homeomorphism of the disc

Let two operations take curves to curves and surfaces to surfaces, and let one homeomorphism of the
disc carry the values of the first operation to those of the second one.  Then the operations are
isomorphic through planar isotopies.

## Main results

* `RefinedNotions.forget_map_image_comp`: a surface and its image.
* `RefinedNotions.exists_natIso_planarIsotopies`: operations.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  RefinedNotions.EmbeddedLocal

noncomputable section

namespace RefinedNotions

open EmbeddedCob3l (of)

variable {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg) {B : Set ℂ} (hB : range b = B)
  {S S' T T' : BarNatan.EmbeddedCob3 B}

/-- A surface and its image under a homeomorphism of the disc correspond under the renamings of the
loops at their ends. -/
theorem forget_map_image_comp {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) {C : Set (ℂ × ℝ)}
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C)
    (hC' : IsCobordism B (curve T') (curve T) (Prod.map e id '' C))
    (hv' : IsVertical (Prod.map e id '' C)) (h : e '' curve S = curve T)
    (h' : e '' curve S' = curve T') :
    (EmbeddedCob3l.forget hb hB).map (EmbeddedCob3l.homMk (BarNatan.EmbeddedCob3.homMk C hC hv)) ≫
        (renameAlong hb hB (X := of S') (Y := of T') e he h').hom =
      (renameAlong hb hB (X := of S) (Y := of T) e he h).hom ≫
        (EmbeddedCob3l.forget hb hB).map
          (EmbeddedCob3l.homMk (BarNatan.EmbeddedCob3.homMk _ hC' hv')) := by
  subst hB
  obtain ⟨M, hM⟩ := exists_isUnderlying hb S.2 S'.2 hC
  have hM' := isUnderlying_image (hT := T.2) (hT' := T'.2) hM hC (E := fun _ => e)
    (e.continuous.comp continuous_fst) (e.symm.continuous.comp continuous_fst) (fun _ => he) hC' h
    h'
  refine (congrArg (· ≫ _) (EmbeddedCob3l.forget_map_homMk hb rfl hM)).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (EmbeddedCob3l.forget_map_homMk hb rfl (hC := hC') (hv := hv') hM').symm))
  exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk
    (Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ rfl).symm).trans (Cob3l.homMk_comp _ _).symm)

/-- **Operations that differ by a homeomorphism of the disc** are isomorphic through planar
isotopies. -/
theorem exists_natIso_planarIsotopies [(EmbeddedCob3l.forget hb hB).Faithful] {ι : Type} [Fintype ι]
    [DecidableEq ι] {A : ι → Set ℂ} {F F' : (∀ i, EmbeddedCob3l (A i)) ⥤ EmbeddedCob3l B}
    (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F') {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z)
    (hobj : ∀ X, e '' curve (F.obj X).as = curve (F'.obj X).as)
    (hmap : ∀ {X Y : ∀ i, BarNatan.EmbeddedCob3 (A i)} (f : ∀ i, X i ⟶ Y i), ∃ (C : Set (ℂ × ℝ))
      (hC : IsCobordism B (curve (F.obj fun i => of (Y i)).as)
        (curve (F.obj fun i => of (X i)).as) C) (hv : IsVertical C)
      (hC' : IsCobordism B (curve (F'.obj fun i => of (Y i)).as)
        (curve (F'.obj fun i => of (X i)).as) (Prod.map e id '' C))
      (hv' : IsVertical (Prod.map e id '' C)),
      F.map (X := fun i => of (X i)) (Y := fun i => of (Y i)) (fun i => EmbeddedCob3l.homMk (f i)) =
        EmbeddedCob3l.homMk (BarNatan.EmbeddedCob3.homMk C hC hv) ∧
      F'.map (X := fun i => of (X i)) (Y := fun i => of (Y i))
        (fun i => EmbeddedCob3l.homMk (f i)) =
          EmbeddedCob3l.homMk (BarNatan.EmbeddedCob3.homMk _ hC' hv')) :
    ∃ α : F ≅ F', ∀ X, planarIsotopies B (α.hom.app X) := by
  let G := EmbeddedCob3l.forget hb hB
  choose a ha haf using fun X => exists_iso_planarIsotopies hb hB he (hobj X)
  have key : ∃ α : F ≅ F', ∀ X, α.app X = a X := by
    refine @exists_iso_of_isSlotAdditive ι _ _ _ _ _ _ _
      (fun i => RefinedNotions.EmbeddedCob3.localRel (A i)) _
      (fun i => EmbeddedCob3l.quotient_additive (A i)) F F' hF hF' (fun X => a fun i => of (X i))
      fun {X Y} f => ?_
    obtain ⟨C, hC, hv, hC', hv', h1, h2⟩ := hmap f
    refine G.map_injective ((G.map_comp _ _).trans (Eq.trans ?_ (G.map_comp _ _).symm))
    refine (congrArg₂ (· ≫ ·) (congrArg G.map h1) (haf _)).trans (Eq.trans ?_
      (congrArg₂ (· ≫ ·) (haf _) (congrArg G.map h2)).symm)
    exact forget_map_image_comp hb hB he hC hv hC' hv' (hobj _) (hobj _)
  obtain ⟨α, hα⟩ := key
  refine ⟨α, fun X => ?_⟩
  rw [← Iso.app_hom, hα]
  exact ha X

end RefinedNotions
