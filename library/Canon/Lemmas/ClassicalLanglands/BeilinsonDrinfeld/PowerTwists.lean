import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.LineWitness
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.ClassOrder
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Torsors of the multiplicative group trivialised away from a point

On a scheme with a point whose local ring is a discrete valuation ring, let `t` be a function that
is invertible away from the point and has order one there.  Every torsor of the multiplicative
group trivialised away from the point is the trivial torsor trivialised by `t ^ n` for exactly one
integer `n`.  So the points of the Beilinson–Drinfeld Grassmannian of `𝔾_m` over the origin of the
affine line are the powers of the coordinate.

## Main results

* `BeilinsonDrinfeldLineWitness.existsUnique_toClass_twist_zpow_eq`: the classes are the powers.
* `BeilinsonDrinfeldLineWitness.existsUnique_power_eq`: the points over the origin of the line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite TopologicalSpace
open scoped MonObj

namespace AlgebraicGeometry

/-- At a point given by the prime ideal of a generator the local ring is a discrete valuation ring
with that generator as a uniformiser. -/
theorem irreducible_germ_of_asIdeal_eq_span {X : Scheme.{u}} [IsIntegral X] {R : Type u}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (f : X ⟶ Spec (CommRingCat.of R))
    [IsOpenImmersion f] (x : X) {π : R} (h0 : π ≠ 0)
    (hπ : PrimeSpectrum.asIdeal (f x) = Ideal.span {π}) :
    IsDiscreteValuationRing (X.presheaf.stalk x) ∧
      Irreducible (X.presheaf.germ ⊤ x (Opens.mem_top x)
        (f.appTop ((Scheme.ΓSpecIso _).inv π))) := by
  let p : PrimeSpectrum R := f x
  have hp : p.asIdeal.IsPrime := p.isPrime
  let S := (Spec.structureSheaf R).presheaf.stalk p
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  have hne : p.asIdeal ≠ ⊥ := by
    rw [hπ, Ne, Ideal.span_singleton_eq_bot]
    exact h0
  have : IsDomain S := IsLocalization.isDomain_of_atPrime S p.asIdeal
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hne S
  have hirr : Irreducible (algebraMap R S π) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S, hπ, Ideal.map_span,
      Set.image_singleton]
  let e : S ≃+* X.presheaf.stalk x := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have he : e (algebraMap R S π) =
      X.presheaf.germ ⊤ x (Opens.mem_top x) (f.appTop ((Scheme.ΓSpecIso _).inv π)) :=
    Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial _
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e,
    he ▸ (MulEquiv.irreducible_iff e).2 hirr⟩

namespace SplitTorus

open BeilinsonDrinfeldLineWitness

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]

/-- A character of a point of a split torus is the inverse image of the monomial. -/
theorem charactersEquiv_ofAdd {W : Over (Spec (CommRingCat.of k))} (g : W ⟶ scheme k M) (m : M) :
    (charactersEquiv M W g (Multiplicative.ofAdd m) : Γ(W.left, ⊤)) =
      g.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.single m 1)) := by
  let := globalAlgebra W
  let f := charactersEquiv M W g
  have hg : toSpecGlobal W ≫ pointsEquiv k Γ(W.left, ⊤) f = g :=
    (charactersEquiv M W).symm_apply_apply g
  have h := ΓSpecIso_inv_toSpecΓ_SpecMap (X := W.left)
    (CommRingCat.ofHom (convEquiv k Γ(W.left, ⊤) f).ofConv.toRingHom)
  conv_rhs => rw [← hg]
  refine Eq.trans ?_ (congrArg (fun ψ : CommRingCat.of (AddMonoidAlgebra k M) ⟶ Γ(W.left, ⊤) =>
      ψ (AddMonoidAlgebra.single m 1)) h).symm
  change _ = AddMonoidAlgebra.lift k Γ(W.left, ⊤) M _ (AddMonoidAlgebra.single m 1)
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

variable {Y : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left]

/-- The rational function of the restriction of a regular function to an open subset is that of the
function. -/
theorem openToFunctionField_appTop {U : Y.left.Opens} [Nonempty U] {x : Y.left}
    (t : Γ(Y.left, ⊤)) : openToFunctionField U (U.ι.appTop t) =
      algebraMap (Y.left.presheaf.stalk x) _ (Y.left.presheaf.germ ⊤ x (Opens.mem_top x) t) := by
  have : Nonempty (⊤ : Y.left.Opens) := ⟨⟨x, trivial⟩⟩
  have h : U.ι.appTop ≫ U.topIso.hom = Y.left.presheaf.map (homOfLE le_top).op :=
    (Y.left.presheaf.map_comp _ _).symm
  rw [Y.left.algebraMap_germ_eq_germToFunctionField, ← germToFunctionField_res (le_top : U ≤ ⊤)]
  exact congrArg (fun φ => Y.left.germToFunctionField U (φ.hom t)) h

variable [Module.Free ℤ M] [IsLocallyNoetherian Y.left] {U : Y.left.Opens} [Nonempty U]
  [Flat (scheme k M).hom] [LocallyOfFinitePresentation (scheme k M).hom]

/-- The order of the trivial torsor trivialised by a point of the torus is the order of its
characters. -/
theorem toMultiplicative_classOrder_twist (x : Y.left)
    [IsDiscreteValuationRing (Y.left.presheaf.stalk x)] (g : openOver U ⟶ scheme k M) :
    AddMonoidHom.toMultiplicative (classOrder x (twist (openInclusion U) g).toClass) =
      (pointOrder x).comp (genericChar U g) := by
  have := (SchemeTorsor.trivial (scheme k M) Y).flat
  have := (SchemeTorsor.trivial (scheme k M) Y).surjective
  have := (SchemeTorsor.trivial (scheme k M) Y).locallyOfFinitePresentation
  let _ := torsorActObj (SchemeTorsor.trivial (scheme k M) Y)
  have : Nonempty (⊤ : Y.left.Opens) := ⟨⟨x, trivial⟩⟩
  let σ : openOver (⊤ : Y.left.Opens) ⟶ (SchemeTorsor.trivial (scheme k M) Y).tot :=
    lift (openι ⊤) 1
  have hσ : σ ≫ (SchemeTorsor.trivial (scheme k M) Y).proj = openι ⊤ := lift_fst _ _
  refine (torsorOrder_eq (SchemeTorsor.trivial (scheme k M) Y).isPullback
    (lift_fst (openι U) g) hσ (x := x) trivial).symm.trans (congrArg _ ?_)
  refine ratTranslation_eq _ hσ _ le_top le_rfl g ?_
  have e : openIncl (le_refl U) = 𝟙 (openOver U) :=
    openι_cancel (by rw [openIncl_ι, Category.id_comp])
  change lift (openIncl le_top ≫ lift (openι ⊤) (1 : openOver ⊤ ⟶ scheme k M)) g ≫
    lift (fst (Y ⊗ scheme k M) (scheme k M) ≫ fst Y (scheme k M))
      ((fst (Y ⊗ scheme k M) (scheme k M) ≫ snd Y (scheme k M)) * snd (Y ⊗ scheme k M) _) =
    openIncl le_rfl ≫ lift (openι U) g
  rw [e, Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.comp_mul, MonObj.comp_one, openIncl_ι (le_top : U ≤ ⊤)]

end SplitTorus

end AlgebraicGeometry

namespace BeilinsonDrinfeldLineWitness

open AlgebraicGeometry AlgebraicGeometry.SplitTorus AlgebraicGeometry.BeilinsonDrinfeld

/-- **Torsors of the multiplicative group trivialised away from a point** whose local ring is a
discrete valuation ring: if an invertible function away from the point has order one there, its
powers give all classes, each once. -/
theorem existsUnique_toClass_twist_zpow_eq {k : Type} [CommRing k]
    {Y : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left] [IsLocallyNoetherian Y.left]
    {U : Y.left.Opens} [Nonempty U] [Flat (scheme k ℤ).hom]
    [LocallyOfFinitePresentation (scheme k ℤ).hom] {x : Y.left}
    [IsDiscreteValuationRing (Y.left.presheaf.stalk x)] (hU : ∀ y ∉ U, y = x)
    {g : openOver U ⟶ scheme k ℤ}
    (hg : pointOrder x (genericChar U g (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1)
    (c : TrivialisedTorsor.Class (scheme k ℤ) (openInclusion U)) :
    ∃! n : ℤ, (twist (openInclusion U) (g ^ n)).toClass = c := by
  have key (n : ℤ) : classOrder x (twist (openInclusion U) (g ^ n)).toClass (1 : ℤ) = n := by
    refine Multiplicative.ofAdd.injective ((DFunLike.congr_fun
      (toMultiplicative_classOrder_twist x (g ^ n)) (Multiplicative.ofAdd (1 : ℤ))).trans ?_)
    rw [map_zpow, MonoidHom.comp_apply, MonoidHom.zpow_apply, map_zpow, hg, ← ofAdd_zsmul,
      smul_eq_mul, mul_one]
  refine ⟨classOrder x c (1 : ℤ), classOrder_injective (fun y hy => (hU y hy) ▸ ‹_›)
    (fun y hy _ => ?_), fun n hn => by rw [← hn, key]⟩
  obtain rfl := hU y hy
  exact AddMonoidHom.ext_int (key _)

/-- The ideal of the origin of the line is generated by the coordinate. -/
theorem asIdeal_evalPoint_zero (o : PrimeSpectrum ℚ) :
    (PrimeSpectrum.comap (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom o).asIdeal =
      Ideal.span {Polynomial.X} := by
  ext p
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, PrimeSpectrum.comap_asIdeal,
    Ideal.mem_comap, o.asIdeal.eq_bot_of_prime, Ideal.mem_bot]
  simp [Polynomial.coeff_zero_eq_aeval_zero]

/-- **The points over the origin of the line** of the Grassmannian of the multiplicative group,
with values in the field, are the trivial torsors trivialised by the powers of the coordinate. -/
theorem existsUnique_power_eq (a : Point line mult PUnit point) (ha : a.x = originTuple) :
    ∃! n : ℤ, a = ⟨originTuple,
      (twist (openInclusion (offGraphs originTuple)) (coordinateUnit ^ n)).toClass⟩ := by
  obtain ⟨x, c⟩ := a
  obtain rfl : x = originTuple := ha
  let f : (line ⊗ point).left ⟶ Spec (CommRingCat.of (Polynomial ℚ)) := (fst line point).left
  have : IsIso (fst line point) := ⟨atPoint line, fst_atPoint line, lift_fst _ _⟩
  have : IsIso f := inferInstanceAs (IsIso ((Over.forget _).map (fst line point)))
  obtain ⟨o⟩ : Nonempty point.left := inferInstance
  let x₀ : (line ⊗ point).left := (graph (evalPoint 0)).left o
  have hf₀ : f x₀ = (evalPoint 0).left o :=
    congrArg (fun f : point ⟶ line => f.left o) (lift_fst (evalPoint 0) (𝟙 point))
  have : Nonempty (line ⊗ point).left := ⟨x₀⟩
  have : IsIntegral (line ⊗ point).left := isIntegral_of_isOpenImmersion f
  have : IsLocallyNoetherian (line ⊗ point).left := isLocallyNoetherian_of_isOpenImmersion f
  obtain ⟨_, hirr⟩ := irreducible_germ_of_asIdeal_eq_span f x₀ Polynomial.X_ne_zero
    ((congrArg PrimeSpectrum.asIdeal hf₀).trans (asIdeal_evalPoint_zero o))
  have hU : ∀ y ∉ offGraphs originTuple, y = x₀ := fun y hy => by
    rw [mem_offGraphs] at hy
    push Not at hy
    obtain ⟨i, t, rfl⟩ := hy
    rw [coord_tuple]
    exact congrArg _ (@Subsingleton.elim (PrimeSpectrum ℚ) _ t o)
  have : Nonempty (offGraphs originTuple) := by
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum (LaurentPolynomial ℚ)) := inferInstance
    exact ⟨⟨(puncture ≫ atPoint line).left q, mem_offGraphs_originTuple.2 ⟨q, (congrArg
      (fun g : mult ⟶ line => g.left q)
      (show (puncture ≫ atPoint line) ≫ fst line point = puncture by simp [atPoint])).symm⟩⟩⟩
  have hord : pointOrder x₀ (genericChar (offGraphs originTuple) coordinateUnit
      (Multiplicative.ofAdd (1 : ℤ))) = Multiplicative.ofAdd 1 := by
    let t : Γ(line.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X
    have hT : (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℚ))).inv
        (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) = puncture.left.appTop t :=
      (congrArg (Scheme.ΓSpecIso _).inv Polynomial.toLaurent_X.symm).trans
        (congrArg (fun φ => φ.hom Polynomial.X) (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))))
    have hc : coordinateUnit.left ≫ puncture.left = (offGraphs originTuple).ι ≫ f :=
      IsOpenImmersion.lift_fac _ _ _
    refine pointOrder_eq_iff.2 (Eq.trans (congrArg _ ?_) (Ring.ordFrac_irreducible hirr))
    change openToFunctionField (offGraphs originTuple) (charactersEquiv ℤ _ coordinateUnit
      (Multiplicative.ofAdd (1 : ℤ)) : Γ((openOver (offGraphs originTuple)).left, ⊤)) = _
    rw [charactersEquiv_ofAdd, ← openToFunctionField_appTop (U := offGraphs originTuple)]
    exact congrArg (openToFunctionField _) ((congrArg coordinateUnit.left.appTop hT).trans
      (congrArg (fun φ : (openOver (offGraphs originTuple)).left ⟶ line.left => φ.appTop.hom t) hc))
  obtain ⟨n, hn, hu⟩ := existsUnique_toClass_twist_zpow_eq hU hord c
  exact ⟨n, congrArg (Point.mk _) hn.symm,
    fun m hm => hu m (eq_of_heq ((Point.mk.injEq _ _ _ _).mp hm).2).symm⟩

end BeilinsonDrinfeldLineWitness
