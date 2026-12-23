import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres

/-!
# Initial points are found on a cover by loci

Let functions on a left fibration with descent along basic covers generate the unit ideal.  A
point whose localisation at each of them is initial in the locus of that function is initial.

## Main results

* `DerivedGeometry.isStronglyInitial_of_loci`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {p : X ⟶ B}

/-- Being a localisation depends on the simplex of the edge. -/
theorem IsLocalisationAt.of_edge_eq {f : ∀ x : X _⦋0⦌, pointRing π p x} {x x' y y' : X _⦋0⦌}
    {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
    (he : IsLocalisationAt π (e.map p) (f x)) : IsLocalisationAt π (e'.map p) (f x') := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  exact he

variable [Quasicategory B] (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s))
  (hp : leftFibrations p) (hd : HasBasicDescent π p)

include hrep hp hd in
/-- **Initiality is local for basic covers.**  A point is strongly initial when its localisations
at functions generating the unit ideal are initial in the loci of these functions. -/
theorem isStronglyInitial_of_loci {n : ℕ} (f : Fin n → ∀ y : X _⦋0⦌, pointRing π p y)
    (hf : ∀ i, IsNaturalElement π p (f i))
    (hspan : ∀ y, Ideal.span (Set.range fun i ↦ f i y) = ⊤) {x : X _⦋0⦌}
    (h : ∀ i, ∃ (x' : X _⦋0⦌) (e : Edge x x') (hx' : x' ∈ unitLocus π p (f i)),
      IsLocalisationAt π (e.map p) (f i x) ∧
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex X (unitLocus π p (f i)) : SSet.{u + 1}))
          ⟨x', (vertex_mem_fullSubcomplex_iff _).2 hx'⟩) :
    IsStronglyInitial x := by
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : InnerFibration π := innerFibration_of_quasicategory_nerve π
  let W := altSlice (SSet.const x : Δ[0] ⟶ X)
  let σ : W ⟶ X := altSlice.forget (SSet.const x : Δ[0] ⟶ X)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσp : leftFibrations (σ ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hp
  obtain ⟨o, ho, hox⟩ := exists_slice_vertex x
  have : Quasicategory W := quasicategory_of_leftFibrations hσ
  -- the affine of `x` is contractible over each locus
  have hfib : ∀ i z, z ∈ unitLocus π p (f i) → (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd σ (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
    intro i z hz
    obtain ⟨x', e, hx', he, hinit⟩ := h i
    obtain ⟨w, E, hw, hE⟩ := hσ.exists_edge_lift o (e.ofEq hox.symm rfl)
    let g : ∀ w : W _⦋0⦌, pointRing π (σ ≫ p) w := fun w ↦ f i (σ.app _ w)
    have hg : IsNaturalElement π (σ ≫ p) g := fun a ↦ hf i (a.map σ)
    have hwmem : w ∈ Set.univ ∩ unitLocus π (σ ≫ p) g :=
      ⟨trivial, show σ.app _ w ∈ unitLocus π p (f i) from hw.symm ▸ hx'⟩
    have hwinit := IsLocalisationAt.isStronglyInitial_push (P := Set.univ) (hx := trivial) hσp hg
      (isStronglyInitial_univ ho) E
      (show IsLocalisationAt π ((E.map σ).map p) (f i (σ.app _ o)) from
        IsLocalisationAt.of_edge_eq (f := f i) (e := e) (e' := E.map σ) hE.symm he) hwmem
    obtain ⟨τ, hτ, sq⟩ := exists_isPullback_fullSubcomplex_preimage σ (unitLocus π p (f i))
    have hτl : leftFibrations τ :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hσ
    obtain ⟨w₀, hw₀, hw₀i⟩ : ∃ w₀ : (InfinityCat.fullSubcomplex W
        {w | σ.app _ w ∈ unitLocus π p (f i)} : SSet.{u + 1}) _⦋0⦌,
        w₀.1 = w ∧ IsStronglyInitial w₀ := by
      have hset : Set.univ ∩ unitLocus π (σ ≫ p) g = {w | σ.app _ w ∈ unitLocus π p (f i)} :=
        (Set.univ_inter _).trans rfl
      revert hwinit
      generalize_proofs hm
      revert hm
      rw [hset]
      exact fun hm hwinit ↦ ⟨_, rfl, hwinit⟩
    have hτw : τ.app _ w₀ = ⟨x', (vertex_mem_fullSubcomplex_iff _).2 hx'⟩ := by
      refine Subtype.ext ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) w₀).trans ?_
      exact (congrArg (σ.app _) hw₀).trans hw
    have htriv := trivialFibrations_of_isStronglyInitial hτl hw₀i (hτw ▸ hinit)
    let z' : (InfinityCat.fullSubcomplex X (unitLocus π p (f i)) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
    let ιL := (InfinityCat.fullSubcomplex X (unitLocus π p (f i))).ι
    let cz : (Δ[0] : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex X (unitLocus π p (f i)) : SSet.{u + 1}) := SSet.const z'
    have hcz : cz ≫ ιL = SSet.const z := SSet.const_comp _ _
    let l := sq.lift (pullback.fst σ (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (pullback.snd σ (SSet.const z) ≫ cz)
      (by rw [Category.assoc, hcz, pullback.condition])
    refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_right (h₁₁ := l) (h₂₁ := cz) ?_ (sq.lift_snd _ _ _) sq) htriv
    rw [sq.lift_fst, hcz]
    exact IsPullback.of_hasPullback _ _
  have hdW : HasBasicDescent π (σ ≫ p) := hasBasicDescent_of_isStronglyInitial hrep hσp ho
  have htriv : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp σ := by
    refine SSet.leftFibrations.rlp_monomorphisms_of_locally (W := Over.mk (σ ≫ p)) (M := Over.mk p)
      hσp hp (Over.homMk σ rfl) hσ fun y ↦ ?_
    obtain ⟨c, hc, hce, hci⟩ := exists_isStronglyInitial_slice π (p.app _ y)
    have := quasicategory_of_leftFibrations (leftFibrations_sliceEnd (p.app _ y))
    obtain ⟨b, hb, hbc⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hp
      (sliceEnd (p.app _ y)) hci y hc.symm
    refine ⟨_, _, subι (sliceEnd (p.app _ y)) (InfinityCat.fullSubcomplex _
        (unitArrows π fun j ↦ (f j y : pointRing π (𝟙 B) (p.app _ y)))), inferInstance,
      Over.homMk b hb, c, hdW _ n _ (hspan y), hd _ n _ (hspan y), ?_, hbc, fun s ↦ ?_⟩
    · rw [← SSet.yonedaEquiv_symm_zero c]
      exact hci.leftAnodyne
    obtain ⟨j, hj⟩ := (vertex_mem_fullSubcomplex_iff _).1 s.2
    refine hfib j _ ?_
    obtain ⟨ω⟩ := hci.nonempty_edge s.1
    change IsUnit ((edgeMap π (sliceEdge s.1)).hom (f j y : pointRing π (𝟙 B) (p.app _ y))) at hj
    let ω' : Edge y (b.app _ s.1) := (ω.map b).ofEq hbc rfl
    have hω : (ω.map (sliceEnd (p.app _ y))).edge = (ω'.map p).edge :=
      (congrArg (fun φ ↦ φ.app _ ω.edge) hb).symm
    rw [← edgeMap_sliceEdge_comp π ω] at hj
    have hj' := (edgeMap_id_comp_iff π (fun m ↦ IsUnit (m.hom (f j y : pointRing π (𝟙 B) _)))
      (sliceEdge c) hce _ _ hω).1 hj
    show IsUnit (f j (b.app _ s.1))
    rw [← hf j ω']
    exact hj'
  have := quasicategory_of_leftFibrations hσ
  exact hox ▸ (isEquivalence_of_trivialFibration σ fun n ↦ htriv _
    (MorphismProperty.monomorphisms.infer_property _)).isStronglyInitial_app ho

end DerivedGeometry

end
