/-
Composition and unit of the operations of planar arc diagrams on complexes bounded above.
-/
import Canon.Lemmas.BarNatan.CubeOperation
import Canon.Lemmas.BarNatan.JonesWenzl.AboveAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.AboveUnits
import Canon.Lemmas.BarNatan.JonesWenzl.ComposeSlots
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits

/-!
# Planar operations on complexes bounded above

The operations of planar arc diagrams on complexes bounded above compose by substitution of the
diagrams, for any order of the holes of the composite, and the radial diagram is a unit.

## Main results

* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_compose`
* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_radial`
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ}
variable {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι'] {ks' : ι' → ℕ}

/-- **The operations on complexes bounded above compose**: for a diagram `T` with the arcs and
closed arcs of the substitution, its holes named along any bijection `e`. -/
theorem nonempty_boundedAboveOperation_compose (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (joinEnd e h x) = joinEnd e h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) (hc : StepsByOne sh)
    (Ω : ∀ i j, HomologicalComplex (Mat_ (ShiftedDotted R (ls i j))) sh)
    (hΩ : ∀ i j, boundedAbove (Ω i j))
    (Ω' : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (ks' c))) sh)
    (hΩ' : ∀ c, boundedAbove (Ω' c))
    (hΩΩ' : ∀ c, HEq (Ω (e.symm c).1 (e.symm c).2) (Ω' c)) :
    Nonempty (boundedAboveOperation (T.shiftedDotOp hT) (isSlotAdditive_shiftedDotOp R T hT) hc
        Ω' hΩ' ≅
      boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD) hc
        (fun i => boundedAboveOperation ((E i).shiftedDotOp (hE i))
          (isSlotAdditive_shiftedDotOp R (E i) (hE i)) hc (Ω i) (hΩ i))
        fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  obtain rfl : (fun c => Ω (e.symm c).1 (e.symm c).2) = Ω' := funext fun c => eq_of_heq (hΩΩ' c)
  obtain rfl := eq_reindex_subst_of_joinEnd D E e T hp hl
  let lo : LinearOrder (Σ i, κ i) :=
    sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i))
  have hG := isSlotAdditive_shiftedDotOp R D hD
  have hF := fun i => isSlotAdditive_shiftedDotOp R (E i) (hE i)
  obtain ⟨i₁⟩ := nonempty_boundedAboveOperation_relist
    (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2)) e.symm
    (shiftedDotOpSubstIso R D E hD hE e hT)
    (isSlotAdditive_sigmaComp (Equiv.refl _) hF hG) (isSlotAdditive_shiftedDotOp R _ hT) hc
    (fun x => Ω x.1 x.2) fun x => hΩ x.1 x.2
  obtain ⟨i₂⟩ := nonempty_boundedAboveOperation_sigma
    (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2))
    (D := fun i => ShiftedDotted R (ks i)) (e := Equiv.refl _) (Ω := fun x => Ω x.1 x.2)
    (F := fun i => (E i).shiftedDotOp (R := R) (hE i)) (G := D.shiftedDotOp (R := R) hD)
    (fun i i' j j' h => sigmaLexOrder_lt_of_lt
      (fun i => (inferInstance : LinearOrder (κ i))) i i' j j' h)
    (fun i j j' h => (sigmaLexOrder_lt_iff
      (fun i => (inferInstance : LinearOrder (κ i))) i j j').2 h) hF hG hc
    fun x => hΩ x.1 x.2
  exact ⟨i₁.symm ≪≫ i₂⟩

/-- **The radial diagram is a unit** on complexes bounded above. -/
theorem nonempty_boundedAboveOperation_radial {m : ℕ} (h : (radial m).IsDrawable)
    (hc : StepsByOne sh) (K : HomologicalComplex (Mat_ (ShiftedDotted R m)) sh)
    (hK : boundedAbove K) :
    Nonempty (boundedAboveOperation ((radial m).shiftedDotOp h)
        (isSlotAdditive_shiftedDotOp R (radial m) h) hc (fun _ => K) (fun _ => hK) ≅ K) := by
  let η : Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R m)) ⋙ (radial m).shiftedDotOp h ≅
      𝟭 (ShiftedDotted R m) :=
    Functor.isoWhiskerLeft _ (shiftedDotOpRadialIso R h) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R m)) ⋙
      (radial m).shiftedDotOp h).Additive := Functor.additive_of_iso η.symm
  obtain ⟨i⟩ := nonempty_boundedAboveOperation_unique (isSlotAdditive_shiftedDotOp R (radial m) h)
    hc K hK
  exact ⟨i ≪≫ mapSummandsIso η K ≪≫ mapSummandsIdIso K⟩

end ArcDiagram

end BarNatan
