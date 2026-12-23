import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Coordinates

/-!
# Uniqueness of the classes of coordinates

On a derived fibre of a smooth algebra each coordinate has only one class: the difference of two
of them has coordinates zero, so is trivial.

* `DerivedGeometry.DerivedFibrePresentation.eq_of_isCoordinateClass`.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule FreeGenerators DG Amplitude

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]

namespace DerivedFibrePresentation

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}

/-- **A coordinate has one class**: the defining condition does not depend on the chosen map of
degree zero. -/
theorem eq_of_isCoordinateClass (P : DerivedFibrePresentation φ A θ) {i : Fin m}
    {c c' : DegreeTwoClass A.1} (hc : P.IsCoordinateClass i c) (hc' : P.IsCoordinateClass i c') :
    c = c' := by
  classical
  obtain ⟨g, rfl, s, hs, hsd, hst⟩ := hc
  obtain ⟨g', rfl, s', hs', hsd', hst'⟩ := hc'
  obtain ⟨GA⟩ := nonempty_of_isSemifree A.2
  obtain ⟨ι, o, v, deg, hv, ⟨b, hb⟩, σ, hσ, hval⟩ := P.equations_free
  let GU : FreeGenerators P.model.1 := ⟨ι, o, v, deg, hv, b, hb⟩
  let E := coordinateCells P.coordinates
  let : Fintype E.Index := inferInstanceAs (Fintype (ULift.{u} (Fin m)))
  let z : E.Index → P.model.1.zeroCycles := fun j => P.coordinates j.down
  have hz : ∀ j, E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom (z j).1 :=
    fun j => d_gen_coordinateCells P.coordinates j.down
  have hinj := fun n b hb hdb => P.isHomologyBijective_cellMap.exists_deg_primitive n b hb hdb
  have hsurj := P.isHomologyBijective_cellMap.exists_deg_preimage
  obtain ⟨hexA, hfinA⟩ := P.isExactAfterTensor_and_isFiniteDegreeOne GA
  have : Algebra.FiniteType k A.1.zeroHomology := P.finiteType_zeroHomology
  have : IsNoetherianRing A.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨nA, xA, hxA⟩ := exists_surjective_classMap (A := A.1)
  have hcA := Amplitude.exists_contraction GA xA hxA hexA hfinA
  have hf : E.incl ≫ P.cellMap = P.map := P.incl_cellMap
  let t : (differentials P.model.1).carrier →+ (valueModule P.map).carrier := s - s'
  have ht : t ∈ gradedHom (differentials P.model.1) (valueModule P.map) 0 := sub_mem hs hs'
  -- the pullback of the difference is the differential of `t`
  have htd : homD (differentials P.model.1) (valueModule P.map) 0 t =
      (show ((differentials A.1).restrictScalars P.map.hom).carrier →+ (valueModule P.map).carrier
        from (g - g').1).comp (differentialsMap P.map) := AddMonoidHom.ext fun x => by
    refine (DFunLike.congr_fun (map_sub _ s s') x).trans ?_
    show homD _ _ 0 s x - homD _ _ 0 s' x = _
    rw [hsd, hsd']
    rfl
  let ψ : GU.Index → A.1.zeroHomology := classValue GU GA t
  have hgen : ∀ j, evalValues GA (𝟙 A.1) (classValue GA GA (g - g').1)
      (GA.linearPart (P.map.hom.toAlgHom (GU.gen j))) =
        -evalValues GU P.map ψ (GU.linearPart (P.model.1.obj.d (GU.gen j))) := fun j => by
    rw [← classValue_pullback GA GU P.map (g - g') j, ← htd, classValue_homD GU GA P.map ht]
    norm_num
    rfl
  have hψ : ∀ x ∈ GU.linearPiece 1, evalValues GA (𝟙 A.1) (classValue GA GA (g - g').1)
      (linearComplexMap GA GU (E.incl ≫ P.cellMap) x) =
        -evalValues GU (E.incl ≫ P.cellMap) ψ (GU.linearD x) := fun x hx => by
    clear hx
    rw [hf]
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, neg_zero]
    | add p q hp hq =>
      simp only [map_add, neg_add]
      exact congrArg₂ (· + ·) hp hq
    | single j a =>
      rw [linearComplexMap_single, GU.linearD_single, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
        hgen, smul_neg]
      exact congrArg Neg.neg (congrArg₂ (· • ·) (mapZeroHomology_id_apply _) rfl)
  have hD : ∀ j, evalValues GU (E.incl ≫ P.cellMap) ψ (GU.linearPart (z j).1) =
      mapZeroHomology (E.incl ≫ P.cellMap)
        ((0 : Derivation k P.model.1.zeroHomology P.model.1.zeroHomology)
          (GU.classZero (z j).1)) := fun j => by
    rw [Derivation.zero_apply, map_zero, show (z j).1 = GU.gen (σ j.down) from (hval j.down).1.symm,
      GU.linearPart_gen, evalValues_single_one]
    show GA.classZero (show A.1.obj.carrier from
      s (universalDerivation P.model.1 (GU.gen (σ j.down))) -
        s' (universalDerivation P.model.1 (GU.gen (σ j.down)))) = 0
    rw [show GU.gen (σ j.down) = _ from (hval j.down).1, hst, hst']
    exact (congrArg GA.classZero (sub_self _)).trans (map_zero _)
  obtain ⟨ω, hω⟩ := E.trivial_of_derivation GA GU hz P.cellMap P.cellMap_gen hinj hsurj
    (classValue GA GA (g - g').1) (fun y => by
      rw [evalValues_id]
      exact linearCombination_classValue_linearD GA (g - g') y) ψ hψ 0 hD
  refine QuotientAddGroup.eq_iff_sub_mem.2
    (mem_homBoundaries_of_classValue GA GA (𝟙 A.1) hexA hcA (toValueModule (g - g')) ω
      fun i hi => ?_)
  have e := hω _ ((GA.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne
    (a := i) (b := (1 : A.1.zeroHomology)) (by rintro rfl; exact hl hi))
  rwa [evalValues_single_one, GA.linearD_single, one_smul] at e

end DerivedFibrePresentation

end DerivedGeometry
