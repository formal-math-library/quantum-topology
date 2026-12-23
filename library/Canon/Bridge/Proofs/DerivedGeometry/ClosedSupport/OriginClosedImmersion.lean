import Canon.Bridge.Proofs.DerivedGeometry.SpecPointComponents
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The origin of the affine line is a closed immersion

A map of affine prestacks to one whose components are a quotient of `k[x]`, from one whose
components are a quotient of the field `k`, has the map of the components as map of underlying
schemes.  This is a closed immersion cut out by one equation, whose localisation gives the open
complement.  The origin `Spec k ⟶ Spec k[x]` is such a map.

## Main results

* `DerivedGeometry.exists_isClosedImmersionWithComplement_of_surjective`
* `DerivedGeometry.exists_isClosedImmersionWithComplement_line`,
  `DerivedGeometry.exists_isClosedImmersionWithComplement_line_function`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- An ideal of a quotient of `k[x]` is principal. -/
theorem exists_eq_span_singleton_of_surjective {R : Type u} [CommRing R] [Algebra k R]
    (π : MvPolynomial (Fin 1) k →ₐ[k] R) (hπ : Function.Surjective π) (I : Ideal R) :
    ∃ f, I = Ideal.span {f} := by
  let ρ : Polynomial k →ₐ[k] R := π.comp (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom
  have hρ : Function.Surjective ρ :=
    hπ.comp (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I.comap ρ)).principal
  refine ⟨ρ g, ?_⟩
  rw [← Ideal.map_comap_of_surjective ρ hρ I, hg, ← Ideal.span, Ideal.map_span,
    Set.image_singleton]

/-- A classical point whose arrow is inverted by the components has an invertible map on
components. -/
theorem isIso_classicalPiZero_of_edge {A : (animatedAlgebras k) _⦋0⦌}
    (v : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌)
    (hv : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ v =
      (animatedAlgebras.piZero k).app _ A)
    (e : SSet.Edge A ((animatedAlgebras.ofAlgebraFunctor k).app _
      ((animatedAlgebras.piZero k).app _ A)))
    (he : IsIso (nerve.homEquiv (e.map (animatedAlgebras.piZero k))))
    (hve : (homotopyEdge (altSlice.eval A) v.1.1).edge = e.edge)
    {z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌}
    (hz : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ v = z) :
    IsIso (Prestack.Spec.classicalPiZero v hz) := by
  obtain rfl : z = (animatedAlgebras.piZero k).app _ A := hz.symm.trans hv
  have h : Prestack.Spec.pointArrow v.1.1
      (v.2.trans (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hz)) = e :=
    SSet.Edge.ext hve
  rw [Prestack.Spec.classicalPiZero, Prestack.Spec.pointPiZero, h]
  exact he

variable {A : (animatedAlgebras k) _⦋0⦌} {R T : CommAlgCat.{u} k}
  {ν : ∀ z : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌, nerveEquiv
    ((animatedAlgebras.piZero k).app _ ((animatedAlgebras.ofAlgebraFunctor k).app _ z)) ≅
      nerveEquiv z}
  {vA : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌}
  {eA : (classicalPoints (Prestack.Spec A).obj).left ⟶
    schemePointsNerve ((algSpec (CommRingCat.of k)).obj (op R))}

/-- The value of the map of a classical point at the function that gives `f`. -/
theorem classicalPiZero_apply_inv
    (hzA : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ vA = ComposableArrows.mk₀ R)
    [IsIso (Prestack.Spec.classicalPiZero vA hzA)]
    (hν : ∀ {z z' : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge z z'),
      Prestack.Spec.discretePiZero f ≫ (ν z').hom = (ν z).hom ≫ nerve.homEquiv f)
    (hvA : InfinityCat.IsStronglyInitial vA)
    (hX : IsUnderlyingScheme (Prestack.Spec A).obj _ eA) (hXv : eA.app _ vA = algSpecIdentity R)
    {c : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌}
    (hzc : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ c = ComposableArrows.mk₀ T)
    {ψ : R ⟶ T} (hc : eA.app _ c = ComposableArrows.mk₀ (Functor.elementsMk
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R))) T
        ((algSpec (CommRingCat.of k)).map ψ.op))) (f : R) :
    (Prestack.Spec.classicalPiZero c hzc).hom ((inv (Prestack.Spec.classicalPiZero vA hzA)).hom
      ((ν (ComposableArrows.mk₀ R)).inv.hom f)) =
        (ν (ComposableArrows.mk₀ T)).inv.hom (ψ.hom f) := by
  let e := (hvA.nonempty_edge c).some
  let g := (e.map (classicalPointsAlgebra (Prestack.Spec A).obj)).ofEq hzA hzc
  have hg : nerve.homEquiv g = ψ := Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      (algSpec_map_homEquiv_of_edge hX hXv hc e g rfl))
  have h : (inv (Prestack.Spec.classicalPiZero vA hzA)) ≫
      Prestack.Spec.classicalPiZero c hzc =
        (ν (ComposableArrows.mk₀ R)).hom ≫ ψ ≫ (ν (ComposableArrows.mk₀ T)).inv := by
    rw [Prestack.Spec.classicalPiZero_of_edge hzA hzc e g rfl, IsIso.inv_hom_id_assoc]
    refine (Iso.eq_comp_inv _).2 ((hν g).trans ?_) |>.trans (Category.assoc _ _ _)
    exact congrArg ((ν (ComposableArrows.mk₀ R)).hom ≫ ·) hg
  have hy : (ν (ComposableArrows.mk₀ R)).hom.hom ((ν (ComposableArrows.mk₀ R)).inv.hom f) = f :=
    ConcreteCategory.congr_hom (ν (ComposableArrows.mk₀ R)).inv_hom_id f
  generalize (ν (ComposableArrows.mk₀ R)).inv.hom f = y at hy ⊢
  have h' := ConcreteCategory.congr_hom h y
  simp only [CommAlgCat.comp_apply] at h'
  exact h'.trans (congrArg (fun a : R => (ν (ComposableArrows.mk₀ T)).inv.hom (ψ.hom a)) hy)

/-- A map after which an isomorphism kills an element kills it. -/
theorem eq_zero_of_eq_comp {P Q T : CommAlgCat.{u} k} {a : P ⟶ T} {b : P ⟶ Q} {c : Q ⟶ T}
    [IsIso c] (h : a = b ≫ c) {x : P} (hx : a.hom x = 0) : b.hom x = 0 := by
  subst h
  exact (ConcreteCategory.bijective_of_isIso c).1 (hx.trans (map_zero c.hom).symm)

/-- A map keeps units. -/
theorem isUnit_of_eq_comp {P Q T : CommAlgCat.{u} k} {a : P ⟶ T} {b : P ⟶ Q} {c : Q ⟶ T}
    (h : a = b ≫ c) {x : P} (hx : IsUnit (b.hom x)) : IsUnit (a.hom x) := by
  subst h
  exact hx.map c.hom

/-- A map of spectra whose underlying map is a section of a quotient of `k[x]` over a quotient of
`k` is a closed immersion with an open complement, on all of whose points some function that the
map kills is invertible. -/
theorem exists_isClosedImmersionWithComplement_of_surjective {A B : (animatedAlgebras k) _⦋0⦌}
    (π : MvPolynomial (Fin 1) k →ₐ[k] (animatedAlgebras.piZeroChain A).obj (0 : Fin 1))
    (hπ : Function.Surjective π)
    (hB : Function.Surjective
      (algebraMap k ((animatedAlgebras.piZeroChain B).obj (0 : Fin 1))))
    (o : Prestack.Spec B ⟶ Prestack.Spec A) :
    ∃ (U : Prestack k) (j : U ⟶ Prestack.Spec A),
      Prestack.IsClosedImmersionWithComplement o j ∧
        ∃ x : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1),
          (Prestack.Spec.pointPiZero ((Prestack.Hom.points o).app _ (Prestack.Spec.identityPoint B))
              ((congrArg (fun m => m.app _ (Prestack.Spec.identityPoint B))
                (Prestack.Hom.points_proj o)).trans (Prestack.Spec.proj_identityPoint B))).hom x = 0 ∧
            ∀ q : U.points _⦋0⦌, IsUnit ((Prestack.Spec.pointPiZero
              ((Prestack.Hom.points j).app _ q) rfl).hom x) := by
  have := animatedAlgebras.quasicategory k
  let RA : CommAlgCat.{u} k := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  let RB : CommAlgCat.{u} k := (animatedAlgebras.piZeroChain B).obj (0 : Fin 1)
  obtain ⟨vA, hvA, hA, uA, huA, hvuA⟩ := exists_isStronglyInitial_classicalPoints_spec A
  obtain ⟨vB, hvB, hB', uB, huB, hvuB⟩ := exists_isStronglyInitial_classicalPoints_spec B
  obtain ⟨eA, hX, hXv⟩ := exists_isUnderlyingScheme_of_isStronglyInitial hvA (R := RA)
    (hA.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨eB, hZ, hZv⟩ := exists_isUnderlyingScheme_of_isStronglyInitial hvB (R := RB)
    (hB'.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨i₀, hi, hiv⟩ := exists_isUnderlyingMap_of_isStronglyInitial o hvB hZ hZv hX
  let φ : RA ⟶ RB := ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage i₀).unop
  have hφ : (algSpec (CommRingCat.of k)).map φ.op = i₀ :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage i₀
  have hi₀ : i₀.left = Spec.map (CommRingCat.ofHom φ.hom.toRingHom) :=
    (congrArg CommaMorphism.left hφ).symm
  have hsurj : Function.Surjective φ.hom.toRingHom := fun b => by
    obtain ⟨c, rfl⟩ := hB b
    exact ⟨algebraMap k RA c, φ.hom.commutes c⟩
  obtain ⟨f, hf⟩ := exists_eq_span_singleton_of_surjective π hπ (RingHom.ker φ.hom.toRingHom)
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away f)
  let loc : RA ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k RA (Localization.Away f))
  obtain ⟨j, eW, hW, hj, w, hw, hjw⟩ := exists_hom_spec_of_algSpec_hom hX hXv
    ((algSpec (CommRingCat.of k)).map loc.op)
  have : Algebra.FiniteType k RA := Algebra.FiniteType.of_surjective π hπ
  refine ⟨_, j, ⟨_, _, _, eA, eB, eW, i₀, _, hX, hZ, hW, hi, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k RA))))
  · change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k RA)))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 this)
  · exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k RA))))
  · rw [hi₀]
    exact IsClosedImmersion.spec_of_surjective _ hsurj
  · exact IsOpenImmersion.of_isLocalization f
  · rw [hi₀]
    change Set.range (PrimeSpectrum.comap (algebraMap RA (Localization.Away f))) =
      (Set.range (PrimeSpectrum.comap φ.hom.toRingHom))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f,
      range_comap_of_surjective _ _ hsurj, hf, PrimeSpectrum.zeroLocus_span,
      PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  · obtain ⟨ν, hν⟩ := Prestack.Spec.exists_discretePiZero_iso k
    have hzA : (classicalPointsAlgebra (Prestack.Spec A).obj).app _ vA =
        ComposableArrows.mk₀ RA := hA.trans (ComposableArrows.ext₀ rfl)
    have : IsIso (Prestack.Spec.classicalPiZero vA hzA) :=
      isIso_classicalPiZero_of_edge vA hA uA huA hvuA hzA
    let y := (ν (ComposableArrows.mk₀ RA)).inv.hom (show RA from f)
    refine ⟨(inv (Prestack.Spec.classicalPiZero vA hzA)).hom y, ?_, fun q => ?_⟩
    · have hzB : (classicalPointsAlgebra (Prestack.Spec B).obj).app _ vB =
          ComposableArrows.mk₀ RB := hB'.trans (ComposableArrows.ext₀ rfl)
      have hzo : (classicalPointsAlgebra (Prestack.Spec A).obj).app _
          ((classicalPointsMap o.hom).app _ vB) = ComposableArrows.mk₀ RB := hzB
      have : IsIso (Prestack.Spec.classicalPiZero vB hzB) :=
        isIso_classicalPiZero_of_edge vB hB' uB huB hvuB hzB
      have h := classicalPiZero_apply_inv hzA hν hvA hX hXv hzo (ψ := φ)
        (hiv.trans (by rw [hφ])) f
      have h' := h.trans ((congrArg (ν (ComposableArrows.mk₀ RB)).inv.hom
        (RingHom.mem_ker.1 (hf.symm ▸ Ideal.mem_span_singleton_self f))).trans (map_zero _))
      exact eq_zero_of_eq_comp (Prestack.Spec.classicalPiZero_map o vB hzB
        ((congrArg (fun m => m.app _ (Prestack.Spec.identityPoint B))
          (Prestack.Hom.points_proj o)).trans (Prestack.Spec.proj_identityPoint B)) hzo) h'
    · have hzj : (classicalPointsAlgebra (Prestack.Spec A).obj).app _
          ((classicalPointsMap j.hom).app _ w) = ComposableArrows.mk₀ S :=
        ((congrArg (fun m => m.app _ ((classicalPointsMap j.hom).app _ w)) hX.1).symm.trans
          (congrArg ((schemePointsProjection _).app _) hjw)).trans (ComposableArrows.ext₀ rfl)
      have hu : IsUnit ((Prestack.Spec.classicalPiZero ((classicalPointsMap j.hom).app _ w) hzj).hom
          ((inv (Prestack.Spec.classicalPiZero vA hzA)).hom y)) := by
        rw [classicalPiZero_apply_inv hzA hν hvA hX hXv hzj (ψ := loc) hjw f]
        exact (IsLocalization.Away.algebraMap_isUnit f : IsUnit (loc.hom f)).map _
      obtain ⟨g, hg⟩ := Prestack.Spec.exists_pointPiZero_app_eq_comp j hw
        (((classicalPointsMap j.hom).app _ w).2.trans
          (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hzj)) q
        (congrArg (fun m => m.app _ q) (Prestack.Hom.points_proj j)).symm rfl
      have e1 : Prestack.Spec.classicalPiZero ((classicalPointsMap j.hom).app _ w) hzj =
          Prestack.Spec.pointPiZero ((Prestack.Hom.points j).app _ w.1.1)
            (((classicalPointsMap j.hom).app _ w).2.trans
              (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) hzj)) := rfl
      have e2 := hg.trans (congrArg (· ≫ g) e1.symm)
      exact isUnit_of_eq_comp e2 hu

variable (k) [Algebra ℚ k]

/-- The origin of the line has an open complement, on all of whose points some function that the
origin kills is invertible. -/
theorem exists_isClosedImmersionWithComplement_line_function
    (o : Prestack.Spec ((toAnimated k).app _
        (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)) ⟶
      Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))) :
    ∃ (U : Prestack k) (j : U ⟶ _), Prestack.IsClosedImmersionWithComplement o j ∧
      ∃ x, (Prestack.Spec.pointPiZero ((Prestack.Hom.points o).app _
          (Prestack.Spec.identityPoint _))
            ((congrArg (fun m => m.app _ (Prestack.Spec.identityPoint _))
              (Prestack.Hom.points_proj o)).trans (Prestack.Spec.proj_identityPoint _))).hom x = 0 ∧
        ∀ q : U.points _⦋0⦌, IsUnit ((Prestack.Spec.pointPiZero
          ((Prestack.Hom.points j).app _ q) rfl).hom x) := by
  let e₁ := zeroHomologyEquiv (algebraVertex (polynomialDGAlgebra k 1)) (0 : Fin 1)
  let e₀ := zeroHomologyEquiv
    (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩) (0 : Fin 1)
  let c₁ : MvPolynomial (Fin 1) k →ₐ[k]
      CommDGAlgCat.zeroCycles (polynomialDGAlgebra k 1).1 :=
    (AlgHom.id k _).codRestrict _ fun p => ⟨CommDGAlgCat.mem_degreeZeroDeg_zero p, rfl⟩
  refine exists_isClosedImmersionWithComplement_of_surjective
    (e₁.toAlgHom.comp ((CommDGAlgCat.toZeroHomology _).comp c₁))
    (e₁.surjective.comp (Ideal.Quotient.mk_surjective.comp fun z => ⟨z.1, Subtype.ext rfl⟩))
    (fun b => ?_) o
  obtain ⟨a, rfl⟩ := e₀.surjective b
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨z.1, (e₀.toAlgHom.commutes z.1).symm.trans (congrArg e₀ ?_)⟩
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)

/-- Every map from `Spec k` to the affine line is a closed immersion with an open complement. -/
theorem exists_isClosedImmersionWithComplement_line
    (o : Prestack.Spec ((toAnimated k).app _
        (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)) ⟶
      Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))) :
    ∃ (U : Prestack k) (j : U ⟶ _), Prestack.IsClosedImmersionWithComplement o j :=
  let ⟨U, j, h, _⟩ := exists_isClosedImmersionWithComplement_line_function k o
  ⟨U, j, h⟩

end DerivedGeometry

end
