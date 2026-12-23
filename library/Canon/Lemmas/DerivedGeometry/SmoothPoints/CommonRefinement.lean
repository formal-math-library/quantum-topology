import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Smooth points under equivalences and refinements of two smooth points

An equivalence of prestacks sends smooth points to smooth points. The fibre product of the
affines of two smooth points is the affine of a third one, smooth over both, and an edge between
the two is a section of its projection.

## Main results

* `DerivedGeometry.Prestack.IsSmoothPoint.app_of_isEquivalence`: smooth points go to smooth
  points.
* `DerivedGeometry.Prestack.exists_refinement_of_edge`: the refinement with its section.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial IsInvertibleEdge IsEquivalence altSlice)

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}} {F : X ⟶ Y}

/-- Every vertex of the target of an equivalence is reached by an invertible edge from an
image. -/
theorem IsEquivalence.exists_invertible_edge_to (hF : IsEquivalence F) (y : Y _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (j : Edge (F.app _ x) y), IsInvertibleEdge j := by
  have := hF.2.1
  have := isEquivalence_hoFunctor_map hF
  let P := (hoFunctor.map F).toFunctor
  let i := P.objObjPreimageIso (SSet.hoObj y)
  let x : X _⦋0⦌ := (P.objPreimage (SSet.hoObj y)).as.as
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq (E := Y) (x := F.app _ x) (y := y) i.hom
  refine ⟨x, j, (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_)⟩
  rw [hj]
  exact inferInstanceAs (IsIso i.hom)

end InfinityCat

namespace SSet

/-- A vertex of a pullback from vertices with the same image. -/
theorem exists_pullback_vertex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) (a : A _⦋0⦌)
    (b : B _⦋0⦌) (h : f.app _ a = g.app _ b) :
    ∃ v : (pullback f g : SSet.{u}) _⦋0⦌,
      (pullback.fst f g).app _ v = a ∧ (pullback.snd f g).app _ v = b := by
  let l : (Δ[0] : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (by
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h)
  refine ⟨yonedaEquiv l, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

end SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **An equivalence of prestacks sends smooth points to smooth points.** -/
theorem IsSmoothPoint.app_of_isEquivalence {Y' Y : Prestack k} (F : Y'.obj ⟶ Y.obj)
    (hF : IsEquivalence F.left) {y : Y'.points _⦋0⦌} (h : IsSmoothPoint Y' y) :
    IsSmoothPoint Y (F.left.app _ y) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let b := F.left.app _ y
  let τ := altSlice.forget (const b : Δ[0] ⟶ Y.points)
  have hτ : leftFibrations τ := InfinityCat.altSlice.leftFibrations_forget _
  have hib := InfinityCat.HomInitial.isStronglyInitial_identity b
  have := hτ.innerFibration
  have : Quasicategory (altSlice (const b : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration τ
  -- the Limits.pullback of a left fibration along the equivalence is equivalent to it
  have hpull : ∀ {T : SSet.{u + 1}} (π : T ⟶ Y.points), leftFibrations π →
      IsEquivalence (Limits.pullback.snd F.left π) := fun π hπ => by
    obtain ⟨-, -, g, -, hg⟩ := id hF
    exact (InfinityCat.IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
      (leftFibrations.isCoCartesianFibration hπ)
      (IsPullback.of_hasPullback F.left π).flip hF hg.symm).1
  have hl : leftFibrations (Limits.pullback.fst F.left τ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) F.left τ hτ
  have := hl.innerFibration
  have : Quasicategory Y'.points := hF.1
  have : Quasicategory (Limits.pullback F.left τ : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (Limits.pullback.fst F.left τ)
  obtain ⟨t, ht₁, ht₂⟩ := SSet.exists_pullback_vertex F.left τ y (sliceIdentity b)
    (SSet.yonedaEquiv_const b).symm
  have ht : IsStronglyInitial t :=
    (hpull τ hτ).isStronglyInitial_of_app (by rw [ht₂]; exact hib)
  have hT : IsAffineMorphismWith Y'.proj {e | animatedAlgebras.IsSmooth e}
      (Limits.pullback.fst F.left τ) :=
    IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge Y'.property h
      (InfinityCat.altSlice.leftFibrations_forget _) hl
      (InfinityCat.HomInitial.isStronglyInitial_identity y) ht
      (ht₁.trans (SSet.yonedaEquiv_const y).symm)
  refine isAffineMorphismWith_of_forall isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq (MorphismProperty.comp_mem
      leftHornInclusions.rlp _ _ (InfinityCat.altSlice.leftFibrations_forget _) hq) fun z => ?_
  let π := altSlice.forget (const z : Δ[0] ⟶ Y.points)
  have hπ : leftFibrations π := InfinityCat.altSlice.leftFibrations_forget _
  have hiz := InfinityCat.HomInitial.isStronglyInitial_identity z
  have := hπ.innerFibration
  have : Quasicategory (altSlice (const z : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration π
  have hlπ : leftFibrations (Limits.pullback.fst F.left π) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) F.left π hπ
  have := hlπ.innerFibration
  have : Quasicategory (Limits.pullback F.left π : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (Limits.pullback.fst F.left π)
  -- a point of the preimage with a strongly initial image in the slice
  obtain ⟨z', j, hj⟩ := hF.exists_invertible_edge_to z
  obtain ⟨w₀, hw₀⟩ := hπ.exists_edge_to_of_invertible (sliceIdentity z) j.edge
    (j.tgt_eq.trans (SSet.yonedaEquiv_const z).symm)
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
  let w := (altSlice (const z : Δ[0] ⟶ Y.points)).δ 1 w₀
  have hwπ : π.app _ w = F.left.app _ z' := by
    rw [δ_naturality_apply π, hw₀.2, j.src_eq]
  let jl : Edge w (sliceIdentity z) := Edge.mk w₀ rfl hw₀.1
  obtain ⟨I⟩ := hπ.isInvertibleEdge_of_map (e := w₀) (by
    rw [hw₀.2]
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 hj)
  let I' : jl.InvStruct := I.ofEq (rfl : w₀ = w₀)
  have hw : IsStronglyInitial w :=
    hiz.of_invStruct (⟨jl, I'.invHomId, I'.homInvId⟩ : I'.inv.InvStruct)
  obtain ⟨w', hw'₁, hw'₂⟩ := SSet.exists_pullback_vertex F.left π z' w hwπ.symm
  have hw' : IsStronglyInitial w' :=
    (hpull π hπ).isStronglyInitial_of_app (by rw [hw'₂]; exact hw)
  obtain ⟨v, e, hv, he⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y'.property hT hlπ hw'
  -- the fibre products before and after the equivalence are equivalent
  let Φ : Limits.pullback (Limits.pullback.fst F.left π) (Limits.pullback.fst F.left τ) ⟶ Limits.pullback π τ :=
    Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.snd F.left π)
      (Limits.pullback.snd _ _ ≫ Limits.pullback.snd F.left τ) (by
        rw [Category.assoc, Category.assoc, ← Limits.pullback.condition, ← Limits.pullback.condition,
          Limits.pullback.condition_assoc])
  have hΦ : IsEquivalence Φ := by
    have hlast : leftFibrations (Limits.pullback.fst π τ) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π τ hτ
    obtain ⟨-, -, g, -, hg⟩ := id (hpull π hπ)
    have hsq : IsPullback Φ (Limits.pullback.fst _ _) (Limits.pullback.fst π τ)
        (Limits.pullback.snd F.left π) := by
      refine IsPullback.of_right (h₁₂ := Limits.pullback.snd π τ) (h₂₂ := π) ?_
        (Limits.pullback.lift_fst _ _ _) (IsPullback.of_hasPullback π τ).flip
      rw [Limits.pullback.lift_snd, ← Limits.pullback.condition]
      exact (IsPullback.of_hasPullback _ _).flip.paste_horiz
        (IsPullback.of_hasPullback F.left τ).flip
    exact (InfinityCat.IsCoCartesianFibration.exists_isEquivalence_lift_of_isPullback
      (leftFibrations.isCoCartesianFibration hlast) hsq (hpull π hπ) hg.symm).1
  have hΦv : (Limits.pullback.fst π τ).app _ (Φ.app _ v) =
      (Limits.pullback.snd F.left π).app _ ((Limits.pullback.fst (Limits.pullback.fst F.left π)
        (Limits.pullback.fst F.left τ)).app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (show Φ ≫ Limits.pullback.fst π τ = Limits.pullback.fst _ _ ≫ Limits.pullback.snd F.left π
        from Limits.pullback.lift_fst _ _ _) (op ⦋0⦌)) v
  let e' : Edge w ((Limits.pullback.fst π τ).app _ (Φ.app _ v)) :=
    (e.map (Limits.pullback.snd F.left π)).ofEq hw'₂ hΦv.symm
  obtain ⟨r⟩ := hiz.nonempty_edge ((Limits.pullback.fst π τ).app _ (Φ.app _ v))
  obtain ⟨i⟩ := hiz.nonempty_edge w
  obtain ⟨s⟩ := hiz.nonempty_compStruct i e' r
  refine ⟨_, π, sliceIdentity z, Φ.app _ v, r, hπ, hiz, SSet.yonedaEquiv_const z,
    hΦ.isStronglyInitial_app hv, ?_⟩
  let s' := (s.map π).map Y.proj
  have h' := isSmooth_δ_one s'.simplex
    (by
      rw [s'.d₂]
      exact animatedAlgebras.isSmooth_of_isInvertibleEdge _
        (((hiz.isInvertibleEdge hw i).map π).map Y.proj))
    (by
      rw [s'.d₀]
      refine (congrArg animatedAlgebras.IsSmooth ?_).mp he
      change Y'.proj.app _ ((Limits.pullback.fst F.left π).app _ e.edge) =
        Y.proj.app _ (π.app _ ((Limits.pullback.snd F.left π).app _ e.edge))
      rw [← ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F) (op ⦋1⦌)) _]
      exact congrArg (Y.proj.app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (Limits.pullback.condition (f := F.left) (g := π)) (op ⦋1⦌)) e.edge))
  rw [s'.d₁] at h'
  exact h'

/-- **The refinement of two smooth points, with the section of an edge between them.** -/
theorem exists_refinement_of_edge {Y : Prestack k} {a b : Y.points _⦋0⦌}
    (ha : IsSmoothPoint Y a) (hb : IsSmoothPoint Y b) (e : Edge a b) :
    ∃ (c : Y.points _⦋0⦌) (α : Edge a c) (β : Edge b c) (σ : Edge c b),
      IsSmoothPoint Y c ∧ animatedAlgebras.IsSmooth (Y.proj.app _ α.edge) ∧
        animatedAlgebras.IsSmooth (Y.proj.app _ β.edge) ∧
        Nonempty (Edge.CompStruct α σ e) ∧ Nonempty (Edge.CompStruct β σ (Edge.id b)) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let τa := altSlice.forget (const a : Δ[0] ⟶ Y.points)
  let τb := altSlice.forget (const b : Δ[0] ⟶ Y.points)
  have hτa : leftFibrations τa := InfinityCat.altSlice.leftFibrations_forget _
  have hτb : leftFibrations τb := InfinityCat.altSlice.leftFibrations_forget _
  have := hτa.innerFibration
  have := hτb.innerFibration
  have : Quasicategory (altSlice (const a : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration τa
  have : Quasicategory (altSlice (const b : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration τb
  have hia := InfinityCat.HomInitial.isStronglyInitial_identity a
  have hib := InfinityCat.HomInitial.isStronglyInitial_identity b
  obtain ⟨v, εa, hv, hεa⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq hb hτa hia
  obtain ⟨v₂, εb, hv₂, hεb⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq ha hτb hib
  let w := (pullbackSymmetry τb τa).hom.app _ v₂
  have hw : IsStronglyInitial w := (InfinityCat.isStronglyInitial_app_iff_of_isIso _ v₂).2 hv₂
  obtain ⟨j⟩ := hw.nonempty_edge v
  have hwb : (Limits.pullback.snd τa τb).app _ w = (Limits.pullback.fst τb τa).app _ v₂ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullbackSymmetry_hom_comp_snd τb τa) _) v₂
  -- the edge from the second identity to the refinement
  obtain ⟨η⟩ := hib.nonempty_edge ((Limits.pullback.snd τa τb).app _ v)
  obtain ⟨s⟩ := hib.nonempty_compStruct εb ((j.map (Limits.pullback.snd τa τb)).ofEq hwb rfl) η
  have hη : animatedAlgebras.IsSmooth (Y.proj.app _ (τb.app _ η.edge)) := by
    let s' := (s.map τb).map Y.proj
    have h' := isSmooth_δ_one s'.simplex (by rw [s'.d₂]; exact hεb) (by
      rw [s'.d₀]
      exact animatedAlgebras.isSmooth_of_isInvertibleEdge _
        ((((InfinityCat.isInvertibleEdge_iff_edge
          ((j.map (Limits.pullback.snd τa τb)).ofEq hwb rfl)).2
            ((InfinityCat.isInvertibleEdge_iff_edge (j.map (Limits.pullback.snd τa τb))).1
              ((hw.isInvertibleEdge hv j).map (Limits.pullback.snd τa τb)))).map τb).map Y.proj))
    rw [s'.d₁] at h'
    exact h'
  let c := τa.app _ ((Limits.pullback.fst τa τb).app _ v)
  have hc : τb.app _ ((Limits.pullback.snd τa τb).app _ v) = c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.pullback.condition (f := τa) (g := τb)) (op ⦋0⦌)) v).symm
  -- the section
  obtain ⟨x, l, hx, hl⟩ := hτa.exists_edge_lift (sliceIdentity a)
    (e.ofEq (SSet.yonedaEquiv_const a).symm rfl)
  obtain ⟨u', hu₁, hu₂⟩ := SSet.exists_pullback_vertex τa τb x (sliceIdentity b)
    (hx.trans (SSet.yonedaEquiv_const b).symm)
  obtain ⟨ω⟩ := hv.nonempty_edge u'
  let σ : Edge c b := ((ω.map (Limits.pullback.fst τa τb)).map τa).ofEq rfl (by rw [hu₁, hx])
  refine ⟨c, (εa.map τa).ofEq (SSet.yonedaEquiv_const a) rfl,
    (η.map τb).ofEq (SSet.yonedaEquiv_const b) hc, σ, ?_, hεa, hη, ?_, ?_⟩
  · -- the refinement is a smooth point
    have hT : leftFibrations (Limits.pullback.snd τa τb) :=
      MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) τa τb hτa
    have := hT.innerFibration
    have : Quasicategory (Limits.pullback τa τb : SSet.{u + 1}) :=
      quasicategory_of_innerFibration (Limits.pullback.snd τa τb)
    have h₁ : IsAffineMorphismWith (τb ≫ Y.proj) {e | animatedAlgebras.IsSmooth e}
        (Limits.pullback.snd τa τb) :=
      IsAffineMorphismWith.of_isPullback isSmooth_δ_one
        animatedAlgebras.isSmooth_of_isInvertibleEdge hq rfl ha (IsPullback.of_hasPullback τa τb)
        hτb
    have h₂ : IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e}
        (Limits.pullback.snd τa τb ≫ τb) :=
      IsAffineMorphismWith.comp isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hq
        (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτb hq) rfl h₁ hb
    exact IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge hq h₂
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hT hτb)
      (InfinityCat.altSlice.leftFibrations_forget _) hv
      (InfinityCat.HomInitial.isStronglyInitial_identity c)
      ((SSet.yonedaEquiv_const c).trans hc.symm)
  · obtain ⟨t⟩ := hia.nonempty_compStruct εa ((ω.map (Limits.pullback.fst τa τb)).ofEq rfl hu₁) l
    exact ⟨(t.map τa).ofEq rfl rfl hl⟩
  · obtain ⟨t⟩ := hib.nonempty_compStruct η ((ω.map (Limits.pullback.snd τa τb)).ofEq rfl hu₂)
      (Edge.id (sliceIdentity b))
    refine ⟨(t.map τb).ofEq rfl ?_ ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (Limits.pullback.condition (f := τa) (g := τb)) (op ⦋1⦌)) ω.edge).symm
    · rw [Edge.map_id]
      exact congrArg (fun x => (Edge.id x).edge) (SSet.yonedaEquiv_const b)

end DerivedGeometry.Prestack

end
