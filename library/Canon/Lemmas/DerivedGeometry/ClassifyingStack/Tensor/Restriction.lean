import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Lift

/-!
# Restriction of representations carries tensor products to tensor products

Along a map of bialgebras the restricted map to a tensor product is still universal: a
multilinear map out of restricted complexes factors through the restricted tensor products, and
the factor is equivariant when the map is.  So change of the bialgebra carries the strongly
cocartesian lifts to strongly cocartesian maps.

## Main results

* `DerivedGeometry.ComoduleComplex.restrictComparison_surjective`;
* `DerivedGeometry.ComoduleTuple.isStronglyCocartesian_restrict_liftHom`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul DerivedGeometry.ComoduleComplex
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {p : ℕ}

section Surjective

variable {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj} {S : Finset (Fin p)}
  {P Q : Fin p → ComoduleComplex k H} {N : ComoduleComplex k H}
  (e : ∀ a, (P a).toDGModule ⟶ (Q a).toDGModule)

/-- A map of complexes on the piece of one degree. -/
def pieceMap (a : Fin p) (n : ℤ) : (P a).deg n →ₗ[k] (Q a).deg n :=
  ((show (P a).toComod.carrier →ₗ[k] (Q a).toComod.carrier from (e a).toLinearMap) ∘ₗ
    ((P a).deg n).subtype).codRestrict _ fun v => (e a).map_mem v.2

/-- A multilinear map is equivariant when its composite with equivariant maps that are surjective
in every degree is. -/
theorem isEquivariant_of_precompTuple
    (he : ∀ a (x : (P a).toComod.carrier), (Q a).toComod.coact ((e a).toLinearMap x) =
      LinearMap.rTensor H (show (P a).toComod.carrier →ₗ[k] (Q a).toComod.carrier from
        (e a).toLinearMap) ((P a).toComod.coact x))
    (hsurj : ∀ a n, Function.Surjective (pieceMap e a n))
    (f : MultilinearMap φ (fun a => (Q a).toDGModule) S N.toDGModule)
    (hf : IsEquivariant (precompTuple (P := fun a => (P a).toDGModule)
      (fun a => (e a).toLinearMap.toAddMonoidHom) (fun a _ _ h => (e a).map_mem h)
      (fun a r x => (e a).toLinearMap.map_smul r x) (fun a x => (e a).map_d x) f)) :
    IsEquivariant f := by
  let f' := precompTuple (P := fun a => (P a).toDGModule)
    (fun a => (e a).toLinearMap.toAddMonoidHom) (fun a _ _ h => (e a).map_mem h)
    (fun a r x => (e a).toLinearMap.map_smul r x) (fun a x => (e a).map_d x) f
  refine (isEquivariant_iff f).2 fun d v => ?_
  choose v' hv' using fun a : {a // a ∈ S} => hsurj a.1 (d a) (v a)
  have hev : ∀ w : ∀ a : {a // a ∈ S}, (P a.1).deg (d a),
      evalAt f' d w = evalAt f d fun a => pieceMap e a.1 (d a) (w a) := fun w =>
    f.congr' fun a ha => by
      refine (congrArg (imageHomog (Q := fun a => (Q a).toDGModule) _ _ a)
        (fillTuple_of_mem d w ha)).trans ?_
      rw [fillTuple_of_mem (M := Q) d _ ha]
      rfl
  have hev' : ∀ t : ∀ a : {a // a ∈ S}, (P a.1).deg (d a) ⊗[k] H,
      evalTensor f' d H t = evalTensor f d H fun a => (pieceMap e a.1 (d a)).rTensor H (t a) :=
    congrFun (congrArg DFunLike.coe (_root_.MultilinearMap.ext_tmul
      (f := evalTensor f' d H)
      (g := (evalTensor f d H).compLinearMap fun a => (pieceMap e a.1 (d a)).rTensor H)
      fun w r => by
        rw [evalTensor_tmul, _root_.MultilinearMap.compLinearMap_apply]
        simp only [LinearMap.rTensor_tmul]
        rw [evalTensor_tmul, hev]))
  have hcoact : ∀ a : {a // a ∈ S}, ((Q a.1).piece (d a)).coact (v a) =
      (pieceMap e a.1 (d a)).rTensor H (((P a.1).piece (d a)).coact (v' a)) := fun a => by
    refine (Q a.1).injective_rTensor_subtype _ ?_
    rw [rTensor_subtype_piece_coact, ← LinearMap.rTensor_comp_apply, pieceMap,
      LinearMap.subtype_comp_codRestrict, LinearMap.rTensor_comp_apply,
      rTensor_subtype_piece_coact, ← hv' a]
    exact he a.1 (v' a).1
  rw [show v = fun a => pieceMap e a.1 (d a) (v' a) from funext fun a => (hv' a).symm, ← hev]
  refine ((isEquivariant_iff f').1 hf d v').trans ((hev' _).trans ?_)
  exact congrArg _ (funext fun a => (hcoact a).symm.trans
    (congrArg ((Q a.1).piece (d a)).coact (hv' a).symm))

/-- Values of equivariant maps only depend on the values of the maps. -/
theorem isEquivariant_congr {M : Fin p → ComoduleComplex k H}
    {f f' : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule}
    (hf : IsEquivariant f') (hv : ∀ x, f.toFun x = f'.toFun x) : IsEquivariant f := by
  obtain rfl : f = f' := MultilinearMap.ext hv
  exact hf

/-- If equivariance is detected after composition with `E`, then also after composition with the
maps that surjective maps of complexes commuting with the coactions carry `E` to. -/
theorem isEquivariant_of_comp_surjective {q : ℕ} {ψ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
    {M : Fin p → ComoduleComplex k H} {A : Fin q → ComoduleComplex k H}
    {B : Fin q → ComoduleComplex k H} {T : Finset (Fin q)} {α : Fin p → Option (Fin q)}
    (hS : IsPreimage α T S) (e : ∀ j, (A j).toDGModule ⟶ (B j).toDGModule)
    (he : ∀ j (x : (A j).toComod.carrier), (B j).toComod.coact ((e j).toLinearMap x) =
      LinearMap.rTensor H (show (A j).toComod.carrier →ₗ[k] (B j).toComod.carrier from
        (e j).toLinearMap) ((A j).toComod.coact x))
    (hsurj : ∀ j n, Function.Surjective (pieceMap e j n))
    (E : ∀ j, MultilinearMap φ (fun a => (M a).toDGModule) (fibre α j) (A j).toDGModule)
    (E' : ∀ j, MultilinearMap φ (fun a => (M a).toDGModule) (fibre α j) (B j).toDGModule)
    (hE : ∀ j x, (e j).toLinearMap ((E j).toFun x) = (E' j).toFun x)
    (hdetect : ∀ G : MultilinearMap ψ (fun j => (A j).toDGModule) T N.toDGModule,
      IsEquivariant (MultilinearMap.comp E G hS) → IsEquivariant G)
    (G : MultilinearMap ψ (fun j => (B j).toDGModule) T N.toDGModule)
    (hG : IsEquivariant (MultilinearMap.comp E' G hS)) : IsEquivariant G :=
  isEquivariant_of_precompTuple e he hsurj G (hdetect _ (isEquivariant_congr hG fun x =>
    congrArg₂ (fun (s : ℤ) (w : N.toComod.carrier) => s • w) rfl
      (congrArg G.toFun (funext fun j => DGModule.Homog.ext rfl (hE j x)))))

end Surjective

namespace ComoduleComplex

variable {H' : Type u} [CommRing H'] [Bialgebra k H'] (h : H →ₐc[k] H')
  (M : Fin p → ComoduleComplex k H) (S : Finset (Fin p))

/-- The comparison of the tensor product of the restrictions with the restricted tensor
product. -/
def restrictComparison :
    (tensor (fun a => (M a).restrict h) S).toDGModule ⟶ ((tensor M S).restrict h).toDGModule :=
  tensorLift (restrictMap h (tensorMap M S))

/-- It carries the universal map to the restricted universal map. -/
theorem restrictComparison_tensorMap (x : ∀ a, ((M a).restrict h).toDGModule.Homog) :
    (restrictComparison h M S).toLinearMap ((tensorMap (fun a => (M a).restrict h) S).toFun x) =
      (restrictMap h (tensorMap M S)).toFun x :=
  tensorDesc_tensorMap (restrictMap h (tensorMap M S)) x

/-- It commutes with the coactions. -/
theorem coact_restrictComparison (x : (tensor (fun a => (M a).restrict h) S).toComod.carrier) :
    ((tensor M S).restrict h).toComod.coact ((restrictComparison h M S).toLinearMap x) =
      (tensorDesc (restrictMap h (tensorMap M S))).rTensor H'
        ((tensor (fun a => (M a).restrict h) S).toComod.coact x) :=
  LinearMap.congr_fun
    (coact_tensorDesc _ (isEquivariant_restrictMap h (isEquivariant_tensorMap M S))) x

/-- It is surjective in every degree. -/
theorem restrictComparison_surjective (n : ℤ) {y : ((tensor M S).restrict h).toComod.carrier}
    (hy : y ∈ ((tensor M S).restrict h).deg n) :
    ∃ x ∈ (tensor (fun a => (M a).restrict h) S).deg n,
      (restrictComparison h M S).toLinearMap x = y := by
  let y' : (tensor M S).toComod.carrier := y
  let L : (tensor (fun a => (M a).restrict h) S).toComod.carrier →ₗ[k]
      (tensor M S).toComod.carrier :=
    tensorDesc (restrictMap h (tensorMap M S))
  let W : Submodule k (tensor M S).toComod.carrier :=
    ((tensor (fun a => (M a).restrict h) S).deg n).map L
  suffices y' ∈ W by
    obtain ⟨x, hx, e⟩ := Submodule.mem_map.1 this
    exact ⟨x, hx, e⟩
  rw [← (tensorBasis M S).linearCombination_repr y', Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  obtain rfl : ∑ a, (i a).1 = n := by
    by_contra hne
    exact Finsupp.mem_support_iff.1 hi (eq_zero_of_mem_groundDeg k
      (show n - (tensorModel M S).degree i ≠ 0 from sub_ne_zero.2 (Ne.symm hne)) (hy i))
  rw [tensorBasis_apply]
  let d : {a // a ∈ S} → ℤ := fun a => (i a).1
  let v : ∀ a : {a // a ∈ S}, ((M a.1).restrict h).deg (d a) :=
    fun a => (M a.1).basisIn (i a).1 (i a).2
  refine ⟨evalAt (tensorMap (fun a => (M a).restrict h) S) d v,
    toFun_fillTuple_mem (tensorMap (fun a => (M a).restrict h) S) d v, ?_⟩
  exact (tensorDesc_evalAt (restrictMap h (tensorMap M S)) d v).trans rfl

end ComoduleComplex

namespace ComoduleTuple

variable {H' : Type u} [CommRing H'] [Bialgebra k H'] (h : H →ₐc[k] H') {X : ComoduleTuple k H}
  {i : FinPtd.{u + 1}}

/-- **Change of the bialgebra carries the transports to strongly cocartesian maps.** -/
theorem isStronglyCocartesian_restrict_liftHom (f : (toFinPtd k H).obj X ⟶ i) :
    (toFinPtd k H').IsStronglyCocartesian f ((restrict h).map (liftHom X f)) where
  toIsHomLift := IsHomLift.map (toFinPtd k H') ((restrict h).map (liftHom X f))
  universal_property' {Z} g φ' hφ' := by
    obtain ⟨⟨a, γ, F⟩, hF⟩ := φ'
    obtain rfl : γ = f ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H') ((restrict h).obj X) Z (f ≫ g)
        (⟨⟨a, γ, F⟩, hF⟩ : (restrict h).obj X ⟶ Z) hφ').symm
    obtain rfl : a = 𝟙 _ := groundAlgebra_hom_ext _ _
    choose G hG huniq using fun l => existsUnique_comp_tensorMap X.obj
      (ψ := 𝟙 (groundAlgebra k).obj) (isPreimage_fibre f g l)
      (K := (Z.obj l).toDGModule) (F l)
    let N : Fin i.card → ComoduleComplex k H' := fun j => (tensor X.obj (fibre f j)).restrict h
    let Q : Fin i.card → ComoduleComplex k H' := fun j =>
      tensor (fun a => (X.obj a).restrict h) (fibre f j)
    let e : ∀ j, (Q j).toDGModule ⟶ (N j).toDGModule := fun j =>
      restrictComparison h X.obj (fibre f j)
    have hGe : ∀ l, IsEquivariant (M := N) (G l) := fun l => by
      refine isEquivariant_of_comp_surjective (A := Q) (B := N) (M := fun a => (X.obj a).restrict h)
        (isPreimage_fibre f g l) e (fun j => coact_restrictComparison h X.obj (fibre f j))
        (fun j n y => ?_) (fun j => tensorMap (fun a => (X.obj a).restrict h) (fibre f j))
        (fun j => restrictMap h (tensorMap X.obj (fibre f j)))
        (fun j => restrictComparison_tensorMap h X.obj (fibre f j))
        (fun G' hG' => isEquivariant_of_comp_tensorMap (fun a => (X.obj a).restrict h)
          (isPreimage_fibre f g l) G' hG') (G l) ?_
      · obtain ⟨x, hx, hxy⟩ := restrictComparison_surjective h X.obj (fibre f j) n y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      · exact isEquivariant_congr (hF l) fun x => congrArg (fun m => m.toFun x) (hG l)
    let χ : (restrict h).obj (liftObj X f) ⟶ Z := ⟨⟨𝟙 _, g, G⟩, hGe⟩
    have hχ : (toFinPtd k H').IsHomLift ((toFinPtd k H').map χ) χ := IsHomLift.map (toFinPtd k H') χ
    refine ⟨χ, ⟨hχ, ?_⟩, ?_⟩
    · refine Subtype.ext (ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) rfl fun l x => ?_)
      exact congrArg (fun m => m.toFun x) (hG l)
    · rintro ⟨⟨b, δ, G'⟩, hG'⟩ ⟨hlift, hcomp⟩
      obtain rfl : δ = g := (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H')
        ((restrict h).obj (liftObj X f)) Z g
        (⟨⟨b, δ, G'⟩, hG'⟩ : (restrict h).obj (liftObj X f) ⟶ Z) hlift).symm
      obtain rfl : b = 𝟙 _ := groundAlgebra_hom_ext _ _
      refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun l x => ?_)
      refine congrArg (fun m => m.toFun x) (huniq l (G' l) (MultilinearMap.ext fun y => ?_))
      exact congrArg (fun m : ((restrict h).obj X).toModuleTuple ⟶ Z.toModuleTuple =>
        (m.maps l).toFun y) (congrArg Subtype.val hcomp)

end ComoduleTuple

end DerivedGeometry
