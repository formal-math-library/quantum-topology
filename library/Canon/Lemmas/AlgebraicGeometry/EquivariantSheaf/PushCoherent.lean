import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndCoherence
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Finiteness
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Pushforward along a projective factor keeps bounded coherent complexes

Let the charts of `X` carry projective ratios for coherent modules.  For a complex on `X × Y` with
bounded coherent cohomology, the Čech complex in the charts of `X` of its restrictions to the opens
of `Y` has bounded coherent cohomology: it is bounded as there are finitely many charts, finite over
each open of `Y` by the ratios, and localises.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_Q_totalOn_sndSystem`
* `AlgebraicGeometry.GradedRingDiagram.isBoundedCoherent_descend_totalOn_sndSystem`: the same in
  the derived categories.
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- A functor of complexes that keeps quasi-isomorphisms and sends the complexes in the degrees
`a` to `b` to ones that are zero in degree `p` sends those with cohomology in these degrees to ones
without cohomology in degree `p`. -/
theorem isZero_homology_obj_of_isGE_isLE {C D : Type*} [Category C] [Abelian C] [Category D]
    [Abelian D] (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
    (hF : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L), QuasiIso f → QuasiIso (F.map f))
    (K : CochainComplex C ℤ) (a b : ℤ) [K.IsGE a] [K.IsLE b] {p : ℤ}
    (h : ∀ L : CochainComplex C ℤ, L.IsStrictlyGE a → L.IsStrictlyLE b → IsZero ((F.obj L).X p)) :
    IsZero ((F.obj K).homology p) := by
  have : (K.truncLE b).IsGE a := ((K.truncLE b).isGE_iff a).2 fun q hq => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso ((K.exactAt_iff_isZero_homology q).1 (K.exactAt_of_isGE a q hq))
      (asIso (HomologicalComplex.homologyMap (K.ιTruncLE b) q))
  have hq : QuasiIso ((K.truncLE b).πTruncGE a) := inferInstance
  have hf := (quasiIsoAt_iff_isIso_homologyMap (F.map (K.ιTruncLE b)) p).1
    ((hF _ inferInstance).quasiIsoAt p)
  have hg := (quasiIsoAt_iff_isIso_homologyMap (F.map ((K.truncLE b).πTruncGE a)) p).1
    ((hF _ hq).quasiIsoAt p)
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _
    (h ((K.truncLE b).truncGE a) inferInstance inferInstance)).of_iso
      ((@asIso _ _ _ _ _ hf).symm ≪≫ @asIso _ _ _ _ _ hg)

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} [LinearOrder ι] [Fintype ι] {pos : Finset ι → P}
  {hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T}

/-- The Čech complex is zero outside finitely many degrees. -/
theorem isZero_totalOn_sndSystem {a b : ℤ} (K : CochainComplex (X.prod Y).Modules ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] {i : ℤ} (hi : i < a ∨ b + Fintype.card ι < i) :
    IsZero (((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K).X i) := by
  refine (IsZero.iff_id_eq_zero _).2 (AlternatingCech.hom_ext fun s hs q hq => ?_)
  have hcard := Finset.card_pos.2 (AlternatingCech.mem_nonemptyFamily.1 hs)
  have := s.card_le_univ
  have hzero : IsZero (K.X q) := by
    rcases hi with hi | hi
    · exact K.isZero_of_isStrictlyGE a q (by omega)
    · exact K.isZero_of_isStrictlyLE b q (by omega)
  exact ((AlternatingCech.valueAt (sndSystem (X := X) (Y := Y) pos hpos) s).map_isZero
    hzero).eq_of_tgt _ _

/-- **Pushforward keeps bounded coherent complexes.** -/
theorem isBoundedCoherent_Q_totalOn_sndSystem [IsLocalizing Y]
    (hratio : ∀ (V : Q) (M : (X.prod Y).Modules), IsCoherent M →
      Nonempty (GradedCech.ChartRatios ((cechSystem (X := X) (Y := Y) pos hpos V).obj M)))
    (K : CochainComplex (X.prod Y).Modules ℤ)
    (hK : isBoundedCoherent (X.prod Y) (DerivedCategory.Q.obj K)) :
    isBoundedCoherent Y (DerivedCategory.Q.obj
      ((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K)) := by
  obtain ⟨⟨a, b, hab⟩, hcoh⟩ := hK
  have hKc (p : ℤ) : IsCoherent (K.homology p) :=
    (hcoh p).of_iso ((DerivedCategory.homologyFunctorFactors _ p).app K)
  have hzero (p : ℤ) (hp : p < a ∨ b < p) : IsZero (K.homology p) :=
    (hab p hp).of_iso ((DerivedCategory.homologyFunctorFactors _ p).app K).symm
  have : K.IsGE a := (K.isGE_iff a).2 fun p hp => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hzero p (Or.inl hp)
  have : K.IsLE b := (K.isLE_iff b).2 fun p hp => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hzero p (Or.inr hp)
  have hiso (p : ℤ) : (DerivedCategory.homologyFunctor Y.Modules p).obj
      (DerivedCategory.Q.obj ((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K)) ≅
        ((AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj K).homology p :=
    (DerivedCategory.homologyFunctorFactors _ p).app _
  refine ⟨⟨a, b + Fintype.card ι, fun p hp => IsZero.of_iso ?_ (hiso p)⟩, fun p =>
    IsCoherent.of_iso (hiso p).symm ?_⟩
  · exact isZero_homology_obj_of_isGE_isLE
      (AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι))
      (fun f _ => AlternatingCech.quasiIso_totalOn_map (sndSystem (X := X) (Y := Y) pos hpos)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι) f) K a b fun L _ _ =>
        isZero_totalOn_sndSystem L hp
  · exact isCoherent_homology_totalOn_sndSystem (X := X) (Y := Y) pos hpos K hKc (fun V m => by
        have := IsNoetherianFlat.isNoetherianRing (X := Y) V
        exact AlternatingCech.finite_homology_totalOn (a := a) (b := b)
          (cechSystem (X := X) (Y := Y) pos hpos V) K (fun p => hratio V _ (hKc p)) m) p

/-- **Pushforward on derived categories keeps bounded coherent objects.** -/
theorem isBoundedCoherent_descend_totalOn_sndSystem [IsLocalizing Y]
    (hratio : ∀ (V : Q) (M : (X.prod Y).Modules), IsCoherent M →
      Nonempty (GradedCech.ChartRatios ((cechSystem (X := X) (Y := Y) pos hpos V).obj M)))
    {A : DerivedCategory (X.prod Y).Modules} (hA : isBoundedCoherent (X.prod Y) A) :
    isBoundedCoherent Y ((CochainComplex.descend (AlternatingCech.totalOn
      (sndSystem (X := X) (Y := Y) pos hpos)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι))).obj A) := by
  let F := AlternatingCech.totalOn (sndSystem (X := X) (Y := Y) pos hpos)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι)
  let i := DerivedCategory.Q.objObjPreimageIso A
  exact (isBoundedCoherent Y).prop_of_iso
    (((CochainComplex.descendFactors F).app _).symm ≪≫ (CochainComplex.descend F).mapIso i)
    (isBoundedCoherent_Q_totalOn_sndSystem hratio _ ((isBoundedCoherent _).prop_of_iso i.symm hA))

end AlgebraicGeometry.GradedRingDiagram
