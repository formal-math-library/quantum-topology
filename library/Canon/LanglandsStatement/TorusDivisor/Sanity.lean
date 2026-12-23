import Canon.LanglandsStatement.TorusDivisor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.RationalPoint
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder
import Canon.Lemmas.LanglandsStatement.TorusDivisorDisc

/-!
# Tests for the divisor of a trivialised torsor under a torus

The maps to the torus are the homomorphisms from its characters to the invertible functions.

* `existsUnique_isTorusDivisor`, `existsUnique_class`: on a smooth curve every class has exactly one
  divisor, and every divisor off the open subset is that of exactly one class.
* `exists_equiv_cocharacters`: so the classes trivialised off one point are the cocharacters.
* `isTorusDivisor_twist_iff`: a trivial torsor trivialised by a map `g` to the torus has the
  divisors of the functions `χ(g)`.
* `isTorusDivisor_polynomial_iff`: on the line the divisor of a polynomial is that of its roots.
* `not_isTorusDivisor_of_irreducible`: over a field that is not algebraically closed some functions
  have zeros that are not rational, and there is no divisor.
* `not_isTorusDivisor_plane`: nor is there one on the plane.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open SplitTorus PolynomialLine ClassicalLanglands.CurveBridge
open BeilinsonDrinfeldLineWitness (twist)
open scoped MonObj

namespace LanglandsStatement.TorusDivisorTests

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-! ### The torus -/

/-- **Points.** The maps of an open subscheme `W` to the torus are the homomorphisms from `M` to the
invertible functions on `W`: a map `g` gives the functions `χ(g)`. -/
theorem exists_points_mulEquiv (W : X.left.Opens) :
    ∃ e : (Over.mk (W.ι ≫ X.hom) ⟶ torusScheme k M) ≃* (Multiplicative M →* Γ(X.left, W)ˣ),
      ∀ g χ, (e g (.ofAdd χ) : Γ(X.left, W)) = characterValue g χ :=
  ⟨(SplitTorus.charactersEquiv M _).trans
    (Units.mapEquiv W.topIso.commRingCatIsoToRingEquiv.toMulEquiv).monoidHomCongrRight,
    fun g χ => congrArg W.topIso.hom.hom (SplitTorus.charactersEquiv_apply _ g χ)⟩

/-- The function of a sum of characters is the product of their functions. -/
theorem characterValue_add {W : X.left.Opens} (g : Over.mk (W.ι ≫ X.hom) ⟶ torusScheme k M)
    (χ χ' : M) : characterValue g (χ + χ') = characterValue g χ * characterValue g χ' := by
  obtain ⟨e, he⟩ := exists_points_mulEquiv (k := k) (M := M) W
  rw [← he, ← he, ← he, ofAdd_add, map_mul, Units.val_mul]

/-- If `M` is free, then the torus is a power of the multiplicative group: a map to it is one
invertible function for every element of a basis. -/
theorem exists_points_basis {I : Type*} (b : Module.Basis I ℤ M)
    (W : Over (Spec (CommRingCat.of k))) :
    Nonempty ((W ⟶ torusScheme k M) ≃* (I → Γ(W.left, ⊤)ˣ)) := by
  let r : (Multiplicative M →* Γ(W.left, ⊤)ˣ) →* (I → Γ(W.left, ⊤)ˣ) :=
    MonoidHom.mk' (fun f i => f (.ofAdd (b i))) fun _ _ => rfl
  refine ⟨(SplitTorus.charactersEquiv M W).trans
    (MulEquiv.ofBijective r ⟨fun f g h => ?_, fun v => ?_⟩)⟩
  · refine MonoidHom.toAdditiveRight.injective
      (AddMonoidHom.toIntLinearMap_injective (b.ext fun i => ?_))
    exact congrArg Additive.ofMul (congrFun h i)
  · refine ⟨MonoidHom.toAdditiveRight.symm
      (b.constr ℤ fun i => Additive.ofMul (v i)).toAddMonoidHom, funext fun i => ?_⟩
    exact congrArg Additive.toMul (b.constr_basis ℤ _ i)

/-! ### Classes and divisors -/

section Curve

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
  [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Nonempty U]

/-- Property: on a smooth curve every class has exactly one divisor. -/
theorem existsUnique_isTorusDivisor [QuasiCompact X.hom]
    (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) :
    ∃! D, IsTorusDivisor c D := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have hf : (Function.support fun p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X =>
      classOrder (p.left (IsLocalRing.closedPoint k)) c).Finite :=
    ((finite_compl_of_nonempty X.hom U (Set.nonempty_coe_sort.1 ‹Nonempty U›)).preimage
      rationalPoint_injective.injOn).subset fun p hp =>
        ⟨trivial, fun hU => hp (classOrder_eq_zero hU c)⟩
  refine ⟨Finsupp.ofSupportFinite _ hf, (isTorusDivisor_iff c _).2 fun p => rfl, fun D hD =>
    Finsupp.ext fun p => ((isTorusDivisor_iff c D).1 hD p).symm⟩

variable [Module.Finite ℤ M]

/-- Property: on a smooth curve every divisor supported off `U` is that of exactly one class. -/
theorem existsUnique_class [QuasiCompact X.hom]
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ))
    (hD : ∀ p ∈ D.support, p.left (IsLocalRing.closedPoint k) ∉ U) :
    ∃! c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U), IsTorusDivisor c D := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have hp (x : X.left) (hx : x ∉ U) : ∃ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      p.left (IsLocalRing.closedPoint k) = x := by
    refine (eq_genericPoint_or_exists_rationalPoint x).resolve_left fun h => hx (h ▸ ?_)
    exact ((genericPoint_spec X.left).mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)
  have hdvr (x) (hx : x ∉ U) : IsDiscreteValuationRing (X.left.presheaf.stalk x) := by
    obtain ⟨p, rfl⟩ := hp x hx
    infer_instance
  have hfin := finite_compl_of_nonempty X.hom U (Set.nonempty_coe_sort.1 ‹Nonempty U›)
  have hb := bijective_classOrder (M := M) (Set.compl_eq_univ_sdiff (U : Set X.left) ▸ hfin)
    (fun x hx => by obtain ⟨p, rfl⟩ := hp x hx; exact isClosed_singleton_point p) hdvr
  choose p hp using hp
  obtain ⟨c, hc⟩ := hb.2 fun x => D (p x.1 x.2)
  refine ⟨c, (isTorusDivisor_iff c D).2 fun q => ?_,
    fun c' hc' => hb.1 (hc.symm ▸ funext fun x => ?_)⟩
  · by_cases hq : q.left (IsLocalRing.closedPoint k) ∈ U
    · exact (classOrder_eq_zero hq c).trans (Finsupp.notMem_support_iff.1 fun h => hD q h hq).symm
    · exact (congrFun hc ⟨_, hq⟩).trans (congrArg D (rationalPoint_injective (hp _ hq)))
  · have key (y) (hy : (p x.1 x.2).left (IsLocalRing.closedPoint k) = y)
        [IsDiscreteValuationRing (X.left.presheaf.stalk y)] :
        classOrder y c' = D (p x.1 x.2) := by
      subst hy
      exact (isTorusDivisor_iff c' D).1 hc' _
    have := hdvr x.1 x.2
    exact key x (hp _ _)

/-- Property: the points of the affine Grassmannian of a torus are its cocharacters.  The classes
trivialised off one point of a smooth curve are determined by their coefficient there, which can be
any cocharacter. -/
theorem exists_equiv_cocharacters [QuasiCompact X.hom]
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (hU : ∀ x, x ∉ U ↔ x = p.left (IsLocalRing.closedPoint k)) :
    ∃ e : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U) ≃ (M →+ ℤ),
      ∀ c, IsTorusDivisor c (Finsupp.single p (e c)) := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have hp (l : M →+ ℤ) (q) (hq : q ∈ (Finsupp.single p l).support) :
      q.left (IsLocalRing.closedPoint k) ∉ U := by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]
    exact (hU _).2 rfl
  have hc (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U)) :
      IsTorusDivisor c (Finsupp.single p (classOrder (p.left (IsLocalRing.closedPoint k)) c)) := by
    refine (isTorusDivisor_iff c _).2 fun q => ?_
    by_cases hq : q = p
    · rw [hq, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hq]
      exact classOrder_eq_zero (not_not.1 fun h => hq (rationalPoint_injective ((hU _).1 h))) c
  refine ⟨Equiv.ofBijective _ ⟨fun c c' h => ?_, fun l => ?_⟩, hc⟩
  · exact (existsUnique_class _ (hp _)).unique (hc c)
      ((congrArg (fun l => IsTorusDivisor c' (Finsupp.single p l)) h).mpr (hc c'))
  · obtain ⟨c, hc, -⟩ := existsUnique_class _ (hp l)
    exact ⟨c, ((isTorusDivisor_iff c _).1 hc p).trans Finsupp.single_eq_same⟩

end Curve

/-! ### Trivial torsors -/

section Trivial

/-- The value of a character at a point is a unit. -/
theorem isUnit_characterValue {W : X.left.Opens}
    (g : Over.mk (W.ι ≫ X.hom) ⟶ torusScheme k M) (χ : M) : IsUnit (characterValue g χ) := by
  have h : IsUnit (AddMonoidAlgebra.single χ (1 : k)) :=
    IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-χ) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
      rfl)
  exact ((h.map (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom).map
    g.left.appTop.hom).map W.topIso.hom.hom

variable [IsIntegral X.left] [IsLocallyNoetherian X.left] [Nonempty U.toScheme]

/-- The orders at `x` of the functions `χ(g)`. -/
def orders (g : Over.mk (U.ι ≫ X.hom) ⟶ torusScheme k M) (x : X.left) : M →+ ℤ :=
  AddMonoidHom.mk' (fun χ => Scheme.ord (X.left.germToFunctionField U (characterValue g χ)) x)
    fun χ χ' => by
      rw [characterValue_add, map_mul, Scheme.ord_mul
        ((isUnit_characterValue g χ).map (X.left.germToFunctionField U).hom).ne_zero
        ((isUnit_characterValue g χ').map (X.left.germToFunctionField U).hom).ne_zero]

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Property: the trivial torsor trivialised by a map `g` to the torus has the divisors of the
functions `χ(g)`. -/
theorem isTorusDivisor_twist_iff (g : Over.mk (U.ι ≫ X.hom) ⟶ torusScheme k M)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    IsTorusDivisor (twist (openInclusion U) g).toClass D ↔ ∀ p χ, D p χ =
      Scheme.ord (X.left.germToFunctionField U (characterValue g χ))
        (p.left (IsLocalRing.closedPoint k)) := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  refine (isTorusDivisor_iff _ D).trans (forall_congr' fun p => ?_)
  have h := (hasCoefficientAt_iff _ (p.left (IsLocalRing.closedPoint k)) (orders g _)).1
    (hasCoefficientAt_twisted g _ _ fun χ => rfl)
  exact (Eq.congr_left h).trans (eq_comm.trans DFunLike.ext_iff)

/-- Example: the unit section has divisor zero. -/
theorem isTorusDivisor_unit : IsTorusDivisor
    (TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion U))
      (0 : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) := by
  refine (isTorusDivisor_twist_iff 1 0).2 fun p χ => ?_
  obtain ⟨e, he⟩ := exists_points_mulEquiv (k := k) (M := M) U
  have h := Scheme.ord_zpow (one_ne_zero (α := X.left.functionField))
    (p.left (IsLocalRing.closedPoint k)) 0
  rw [zpow_zero, zero_mul] at h
  rw [← he, map_one, MonoidHom.one_apply, Units.val_one, map_one]
  exact h.symm

end Trivial

/-! ### The affine line -/

section Line

variable {k : Type} [Field k]

variable (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) →₀ (ℤ →+ ℤ))

/-- Example: the divisor of a polynomial is that of its roots, with their multiplicities. -/
theorem isTorusDivisor_polynomial_iff [IsAlgClosed k] {f : Polynomial k} (hf : f ≠ 0) :
    IsTorusDivisor (functionTorsor k f).toClass D ↔ ∀ a, D (point a) 1 = f.rootMultiplicity a := by
  have := nonempty_nonzero k hf
  refine (isTorusDivisor_twist_iff _ D).trans ⟨fun h a => ?_, fun h p χ => ?_⟩
  · refine (h _ 1).trans ((ord_functionMap (unit k f) 1 _).trans ?_)
    rw [one_mul, ord_unit hf]
  · obtain ⟨a, rfl⟩ := exists_eq_point p
    refine Eq.trans ?_ (ord_functionMap (unit k f) χ _).symm
    rw [ord_unit hf, ← h a, ← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]

/-- Non-example: over a field that is not algebraically closed a function may have zeros that are
not rational.  Then it has no divisor, though no rational point is a zero. -/
theorem not_isTorusDivisor_of_irreducible {f : Polynomial k} (hf : Irreducible f)
    (hr : ∀ a, f.eval a ≠ 0) : ¬ IsTorusDivisor (functionTorsor k f).toClass D := by
  rintro ⟨_, -⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (Polynomial.degree_pos_of_irreducible hf).ne'
  exact hr a ha

/-- Non-example: on the plane the coordinate vanishes along a line and not at points.  It has no
divisor, though its order is zero at all rational points. -/
theorem not_isTorusDivisor_plane
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ plane k) →₀ (ℤ →+ ℤ)) :
    ¬ IsTorusDivisor (functionTorsor k (Polynomial.X : Polynomial (Polynomial k))).toClass D := by
  rintro ⟨_, _, -⟩
  let φ : Polynomial (Polynomial k) →+* k :=
    (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
  let p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ plane k :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ)) <| by
      refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_id _))
      ext c
      simp [φ]
  exact coheight_point_plane p (coheight_eq_one_of_isDiscreteValuationRing _)

end Line

end LanglandsStatement.TorusDivisorTests

end
