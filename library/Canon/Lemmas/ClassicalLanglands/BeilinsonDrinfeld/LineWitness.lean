import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Examples of points of Beilinson–Drinfeld Grassmannians of the line

For a commutative group, inverting trivialisations acts on the Grassmannians and commutes with
inverse images.  On the affine line over `ℚ` the rational points `0` and `1` have disjoint graphs,
and the coordinate twists the trivial torsor at the origin to a point of the Grassmannian of
`𝔾_m` that differs from its inverse.

## Main definitions

* `BeilinsonDrinfeldLineWitness.flipPoint`: inversion on a Grassmannian of a commutative group.
* `BeilinsonDrinfeldLineWitness.twistedOrigin`: the torsor at the origin given by the coordinate.

## Main results

* `BeilinsonDrinfeldLineWitness.disjoint_graph_evalPoint`: distinct rational points have disjoint
  graphs.
* `BeilinsonDrinfeldLineWitness.flipPoint_twistedOrigin_ne`: inversion moves the twisted origin.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace BeilinsonDrinfeldLineWitness

open AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld

section Flip

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {U Y U' Y' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- The map `(p, g) ↦ (p, g⁻¹)`. -/
abbrev invSnd (P : Over B) : P ⊗ G ⟶ P ⊗ G :=
  lift (fst P G) (snd P G)⁻¹

/-- On points, the map inverts the element of the group. -/
theorem lift_invSnd {T P : Over B} (x : T ⟶ P) (g : T ⟶ G) :
    lift x g ≫ invSnd P = lift x g⁻¹ := by
  rw [comp_lift, lift_fst, GrpObj.comp_inv, lift_snd]

/-- Inverting twice does nothing. -/
theorem invSnd_invSnd (P : Over B) : invSnd P ≫ invSnd P = 𝟙 (P ⊗ G) := by
  rw [lift_invSnd, inv_inv, lift_fst_snd]

variable [IsCommMonObj G]

/-- Inversion distributes over products in a commutative group. -/
theorem inv_mul_distrib {T : Over B} (g h : T ⟶ G) : (g * h)⁻¹ = g⁻¹ * h⁻¹ := by
  simp [mul_comm]

/-- A torsor with the action composed with inversion. -/
def flipTorsor (P : SchemeTorsor G Y) : SchemeTorsor G Y where
  tot := P.tot
  proj := P.proj
  action := GrpObj.RightAction.ofPoints (invSnd P.tot ≫ P.act)
    (fun x => by rw [← Category.assoc, lift_invSnd, inv_one, P.action.act_one_point])
    (fun x g h => by
      rw [← Category.assoc, lift_invSnd, inv_mul_distrib, P.action.act_mul, ← Category.assoc,
        lift_invSnd, ← Category.assoc, lift_invSnd])
  act_proj := by
    change (invSnd P.tot ≫ P.act) ≫ P.proj = fst P.tot G ≫ P.proj
    rw [Category.assoc, P.act_proj, ← Category.assoc, lift_fst]
  isPullback := by
    have : IsIso (invSnd (G := G) P.tot) :=
      ⟨invSnd P.tot, invSnd_invSnd P.tot, invSnd_invSnd P.tot⟩
    have h : IsPullback (invSnd (G := G) P.tot) (fst P.tot G) (fst P.tot G) (𝟙 P.tot) :=
      IsPullback.of_horiz_isIso (CommSq.mk ((lift_fst _ _).trans (Category.comp_id _).symm))
    have h' := h.paste_horiz P.isPullback
    rw [Category.id_comp] at h'
    exact h'
  flat := P.flat
  surjective := P.surjective
  locallyOfFinitePresentation := P.locallyOfFinitePresentation

/-- Isomorphic torsors stay isomorphic, by the same map. -/
def flipIso {P Q : SchemeTorsor G Y} (e : P ≅ Q) : flipTorsor P ≅ flipTorsor Q :=
  SchemeTorsor.isoMk
    ⟨e.hom.hom, e.inv.hom, congrArg SchemeTorsor.Hom.hom e.hom_inv_id,
      congrArg SchemeTorsor.Hom.hom e.inv_hom_id⟩
    e.hom.hom_proj (by
      change (invSnd P.tot ≫ P.act) ≫ e.hom.hom =
        lift (fst P.tot G ≫ e.hom.hom) (snd P.tot G) ≫ invSnd Q.tot ≫ Q.act
      rw [Category.assoc, e.hom.act_hom, ← Category.assoc, ← Category.assoc, lift_invSnd]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp)

/-- A trivialised torsor with the inverted action. -/
def flipTrivialised (a : TrivialisedTorsor G j) : TrivialisedTorsor G j :=
  ⟨flipTorsor a.torsor, a.triv, a.triv_proj⟩

/-- Inversion of isomorphism classes of trivialised torsors. -/
def flipClass (c : TrivialisedTorsor.Class G j) : TrivialisedTorsor.Class G j :=
  Quotient.map (sa := TrivialisedTorsor.setoid G j) (sb := TrivialisedTorsor.setoid G j)
    flipTrivialised (fun _ _ ⟨e, he⟩ => ⟨flipIso e, he⟩) c

/-- Inversion is an involution. -/
theorem flipClass_flipClass (c : TrivialisedTorsor.Class G j) : flipClass (flipClass c) = c := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨SchemeTorsor.isoMk (Iso.refl a.torsor.tot)
    (Category.id_comp _) ?_, Category.comp_id _⟩
  change (invSnd a.torsor.tot ≫ invSnd a.torsor.tot ≫ a.torsor.act) ≫ 𝟙 a.torsor.tot =
    lift (fst a.torsor.tot G ≫ 𝟙 a.torsor.tot) (snd a.torsor.tot G) ≫ a.torsor.act
  rw [← Category.assoc (invSnd a.torsor.tot), invSnd_invSnd, Category.id_comp, Category.comp_id,
    Category.comp_id, lift_fst_snd, Category.id_comp]

/-- Inversion commutes with inverse images. -/
theorem pullback_flipClass (c : TrivialisedTorsor.Class G j) (f : Y' ⟶ Y) (g : U' ⟶ U)
    (w : g ≫ j = j' ≫ f) : (flipClass c).pullback f g w = flipClass (c.pullback f g w) := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  refine (TrivialisedTorsor.toClass_eq_pullback (a := flipTrivialised a)
    (b := flipTrivialised (a.pullback f g w)) w (a.torsor.pullbackFst f)
    (a.torsor.isPullback_pullbackFst f) ?_ (a.pullback_triv_fst f g w)).symm
  change (invSnd _ ≫ (a.torsor.pullback f).act) ≫ a.torsor.pullbackFst f =
    lift (fst _ G ≫ a.torsor.pullbackFst f) (snd _ G) ≫ invSnd _ ≫ a.torsor.act
  rw [Category.assoc, a.torsor.act_pullbackFst f, ← Category.assoc, ← Category.assoc, lift_invSnd]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (j) in
/-- The trivial torsor trivialised by a point of the group over `U`. -/
abbrev twist (g : U ⟶ G) : TrivialisedTorsor G j where
  torsor := SchemeTorsor.trivial G Y
  triv := lift j g
  triv_proj := lift_fst _ _

/-- Inversion takes the twist by a point to the twist by its inverse. -/
theorem flipClass_twist (g : U ⟶ G) : flipClass (twist j g).toClass = (twist j g⁻¹).toClass := by
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨SchemeTorsor.isoMk
    ⟨invSnd Y, invSnd Y, invSnd_invSnd Y, invSnd_invSnd Y⟩ (lift_fst _ _) ?_,
    lift_invSnd j g⟩
  change (invSnd (Y ⊗ G) ≫ lift (fst _ G ≫ fst Y G) ((fst _ G ≫ snd Y G) * snd _ G)) ≫
      invSnd Y =
    lift (fst (Y ⊗ G) G ≫ invSnd Y) (snd (Y ⊗ G) G) ≫
      lift (fst _ G ≫ fst Y G) ((fst _ G ≫ snd Y G) * snd _ G)
  rw [Category.assoc, lift_invSnd]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.comp_mul, GrpObj.comp_inv, mul_comm]

omit [IsCommMonObj G] in
/-- Twists with equal classes differ by a point of the group over the whole base. -/
theorem exists_mul_eq_of_twist_eq {g g' : U ⟶ G}
    (h : (twist j g).toClass = (twist j g').toClass) : ∃ f : Y ⟶ G, (j ≫ f) * g = g' := by
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h
  let φ : Y ⊗ G ⟶ Y ⊗ G := e.hom.hom
  refine ⟨lift (𝟙 Y) 1 ≫ φ ≫ snd Y G, ?_⟩
  have hφ : lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ φ =
      lift (fst (Y ⊗ G) G ≫ φ) (snd (Y ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) :=
    e.hom.act_hom
  have h1 := congrArg (fun t => lift (lift j (1 : U ⟶ G)) g ≫ t ≫ snd Y G) hφ
  have he' : lift j g ≫ φ = lift j g' := he
  simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, MonObj.comp_mul, one_mul] at h1
  rw [he', lift_snd] at h1
  rw [h1]
  simp [comp_lift_assoc]

end Flip

section FlipPoint

variable {k : CommRingCat.{u}} {X : Over (Spec k)} [IsSeparated X.hom] {G : Over (Spec k)}
  [GrpObj G] [IsCommMonObj G] {I : Type u} [Finite I] {T T' : Over (Spec k)}

/-- Inversion of a point of the Grassmannian. -/
def flipPoint (a : Point X G I T) : Point X G I T :=
  ⟨a.x, flipClass a.cls⟩

omit [IsSeparated X.hom] in
/-- Inversion of a point is an involution. -/
theorem flipPoint_flipPoint (a : Point X G I T) : flipPoint (flipPoint a) = a :=
  congrArg (Point.mk a.x) (flipClass_flipClass a.cls)

/-- Inversion of points commutes with inverse images. -/
theorem map_flipPoint (f : T' ⟶ T) (a : Point X G I T) :
    (flipPoint a).map f = flipPoint (a.map f) :=
  congrArg (Point.mk _) (pullback_flipClass a.cls _ _ _)

/-- Inversion of points commutes with repeating coordinates. -/
theorem repeatCoordinates_flipPoint {J : Type u} [Finite J] {φ : J → I}
    (hφ : Function.Surjective φ) (a : Point X G I T) :
    (flipPoint a).repeatCoordinates hφ = flipPoint (a.repeatCoordinates hφ) :=
  congrArg (Point.mk _) (pullback_flipClass a.cls _ _ _)

end FlipPoint

section Line

/-- The rational numbers as the ground ring. -/
abbrev ground : CommRingCat := CommRingCat.of ℚ

/-- The affine line over `ℚ`. -/
abbrev line : Over (Spec ground) :=
  (algSpec ground).obj (op (CommAlgCat.of ℚ (Polynomial ℚ)))

/-- The spectrum of `ℚ`. -/
abbrev point : Over (Spec ground) :=
  (algSpec ground).obj (op (CommAlgCat.of ℚ ℚ))

/-- The multiplicative group over `ℚ`. -/
abbrev mult : Over (Spec ground) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))

instance : LocallyOfFinitePresentation mult.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

instance : IsSeparated line.hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))))

instance : IsIso point.hom := by
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

instance (A : Over (Spec ground)) : Subsingleton (A ⟶ point) :=
  ⟨fun a b => Over.OverMorphism.ext
    ((cancel_mono point.hom).1 ((Over.w a).trans (Over.w b).symm))⟩

instance : Nonempty point.left :=
  inferInstanceAs (Nonempty (PrimeSpectrum ℚ))

/-- The map of a scheme over `ℚ` to the point. -/
def toPoint (A : Over (Spec ground)) : A ⟶ point :=
  Over.homMk (A.hom ≫ inv point.hom) ((Category.assoc _ _ _).trans
    ((congrArg (A.hom ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))

/-- The point of the line with coordinate `r`. -/
def evalPoint (r : ℚ) : point ⟶ line :=
  (algSpec ground).map (CommAlgCat.ofHom (Polynomial.aeval (R := ℚ) r)).op

/-- Distinct rational points have disjoint graphs. -/
theorem disjoint_graph_evalPoint {r s : ℚ} (h : r ≠ s) :
    Disjoint (Set.range (graph (evalPoint r)).left) (Set.range (graph (evalPoint s)).left) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, rfl⟩ ⟨t', ht⟩
  have hfst : ∀ (q : ℚ) (t : point.left), (fst line point).left ((graph (evalPoint q)).left t) =
      (evalPoint q).left t := fun q t =>
    congrArg (fun f : point ⟶ line => f.left t) (lift_fst (evalPoint q) (𝟙 point))
  have key : (evalPoint s).left t' = (evalPoint r).left t := by rw [← hfst, ← hfst, ht]
  let e (q : ℚ) (t : point.left) : PrimeSpectrum (Polynomial ℚ) := (evalPoint q).left t
  have h0 : Polynomial.X - Polynomial.C r ∈ (e r t).asIdeal := by
    change Polynomial.aeval (R := ℚ) r (Polynomial.X - Polynomial.C r) ∈
      (t : PrimeSpectrum ℚ).asIdeal
    simp
    exact Submodule.zero_mem _
  rw [show e r t = e s t' from key.symm] at h0
  change Polynomial.aeval (R := ℚ) s (Polynomial.X - Polynomial.C r) ∈
    (t' : PrimeSpectrum ℚ).asIdeal at h0
  refine (t' : PrimeSpectrum ℚ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 ?_)
  simp
  exact isUnit_iff_ne_zero.2 (sub_ne_zero.2 h.symm)

/-- Distinct rational numbers give distinct points. -/
theorem evalPoint_injective : Function.Injective evalPoint := fun r s h => by
  by_contra hne
  have hd := disjoint_graph_evalPoint hne
  rw [h] at hd
  obtain ⟨t⟩ : Nonempty point.left := inferInstance
  exact Set.disjoint_left.1 hd ⟨t, rfl⟩ ⟨t, rfl⟩

/-- The origin, as a point of the power with one factor. -/
abbrev originTuple : point ⟶ power line PUnit :=
  tuple fun _ => evalPoint 0

/-- The points `0` and `1` of the line. -/
abbrev zeroOne : point ⟶ power line Bool :=
  tuple fun b => evalPoint (cond b 1 0)

/-- A moving point and the origin: they meet over the origin and differ elsewhere. -/
abbrev movingPair : line ⟶ power line Bool :=
  tuple fun b => cond b (𝟙 line) (toPoint line ≫ evalPoint 0)

/-- Over the origin the moving point is the origin. -/
theorem evalPoint_comp_movingPair (b : Bool) :
    evalPoint 0 ≫ coord movingPair b = evalPoint 0 := by
  cases b <;> simp [← Category.assoc, Subsingleton.elim (evalPoint 0 ≫ toPoint line) (𝟙 point)]

/-- The moving point is not the constant origin. -/
theorem coord_movingPair_ne : coord movingPair true ≠ coord movingPair false := fun h => by
  have h1 := congrArg (evalPoint 1 ≫ ·) h
  simp only [coord_tuple, cond_true, cond_false, Category.comp_id, ← Category.assoc,
    Subsingleton.elim (evalPoint 1 ≫ toPoint line) (𝟙 point), Category.id_comp] at h1
  exact one_ne_zero (evalPoint_injective h1)

/-- The inclusion of `𝔾_m` in the line. -/
def puncture : mult ⟶ line :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))) (by
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
      (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))))

instance : IsOpenImmersion puncture.left :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial ℚ)

/-- The inclusion of `𝔾_m` misses exactly the origin. -/
theorem mem_range_puncture {p : line.left} :
    p ∈ Set.range puncture.left ↔ p ∉ Set.range (evalPoint 0).left := by
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ))) ↔
    p ∉ Set.range (PrimeSpectrum.comap (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom)
  rw [PrimeSpectrum.localization_away_comap_range _ (Polynomial.X : Polynomial ℚ)]
  constructor
  · rintro hp ⟨q, rfl⟩
    exact hp (show Polynomial.aeval (0 : ℚ) Polynomial.X ∈ q.asIdeal by simp)
  · intro hp hX
    have hker : RingHom.ker (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom =
        Ideal.span {Polynomial.X} := by
      ext f
      simp [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have hmax : (RingHom.ker (Polynomial.aeval (R := ℚ) (0 : ℚ)).toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun r => ⟨Polynomial.C r, by simp⟩
    exact hp ⟨⊥, PrimeSpectrum.ext (hmax.eq_of_le p.isPrime.ne_top
      (hker ▸ (Ideal.span_singleton_le_iff_mem _).2 hX))⟩

/-- The section of the first projection of the product with the point. -/
def atPoint (A : Over (Spec ground)) : A ⟶ A ⊗ point :=
  lift (𝟙 A) (toPoint A)

/-- The product with the point is the scheme itself. -/
theorem fst_atPoint (A : Over (Spec ground)) : fst A point ≫ atPoint A = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [atPoint]) (Subsingleton.elim _ _)

/-- Off the graph of the origin means off the origin. -/
theorem mem_offGraphs_originTuple {z : (line ⊗ point).left} :
    z ∈ offGraphs originTuple ↔ (fst line point).left z ∈ Set.range puncture.left := by
  have hg : graph (evalPoint 0) = evalPoint 0 ≫ atPoint line :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [graph, atPoint]) (Subsingleton.elim _ _)
  rw [mem_offGraphs, mem_range_puncture]
  constructor
  · rintro h ⟨t, ht⟩
    refine h PUnit.unit ⟨t, ?_⟩
    rw [coord_tuple, hg]
    exact (congrArg (atPoint line).left ht).trans
      (congrArg (fun f : line ⊗ point ⟶ line ⊗ point => f.left z) (fst_atPoint line))
  · rintro h i ⟨t, rfl⟩
    rw [coord_tuple] at h
    exact h ⟨t, (congrArg (fun f : point ⟶ line => f.left t)
      (lift_fst (evalPoint 0) (𝟙 point))).symm⟩

/-- The coordinate, as an invertible function away from the origin. -/
def coordinateUnit : Over.mk ((offGraphs originTuple).ι ≫ (line ⊗ point).hom) ⟶ mult :=
  Over.homMk (IsOpenImmersion.lift puncture.left
    ((offGraphs originTuple).ι ≫ (fst line point).left) (by
      rintro _ ⟨z, rfl⟩
      exact mem_offGraphs_originTuple.1 z.2)) (by
    rw [← Over.w puncture]
    exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (fst line point)))))

/-- The trivial torsor modified at the origin by the coordinate. -/
def twistedOrigin : Point line mult PUnit point :=
  ⟨originTuple, (twist (openInclusion (offGraphs originTuple)) coordinateUnit).toClass⟩

/-- A map of the line to `𝔾_m` is constant. -/
theorem exists_eq_toUnit_comp (c : line ⟶ mult) : ∃ p, c = toUnit line ≫ p := by
  have : (algSpec ground).Full := algSpec.instFull
  obtain ⟨ψ, rfl⟩ := (algSpec ground).map_surjective
    (X := op (CommAlgCat.of ℚ (Polynomial ℚ))) (Y := op (CommAlgCat.of ℚ (LaurentPolynomial ℚ))) c
  refine ⟨toPoint (𝟙_ _) ≫ evalPoint 0 ≫ (algSpec ground).map ψ, ?_⟩
  rw [← Category.assoc (toUnit line), Subsingleton.elim (toUnit line ≫ toPoint (𝟙_ _))
    ((algSpec ground).map (CommAlgCat.ofHom (Algebra.ofId ℚ (Polynomial ℚ))).op)]
  unfold evalPoint
  refine (congrArg (algSpec ground).map (Quiver.Hom.unop_inj (CommAlgCat.hom_ext ?_))).trans
    (((algSpec ground).map_comp _ _).trans (congrArg (_ ≫ ·) ((algSpec ground).map_comp _ _)))
  refine AddMonoidAlgebra.algHom_ext (R := ℚ) (M := ℤ) (fun n => ?_) (Subsingleton.elim _ _)
  obtain ⟨a, -, ha⟩ := Polynomial.isUnit_iff.1
    ((LaurentPolynomial.isUnit_T (R := ℚ) n).map ψ.unop.hom)
  simp [← ha]

/-- Inversion on `𝔾_m` is not the identity. -/
theorem inv_mult_ne_id : (𝟙 mult)⁻¹ ≠ 𝟙 mult := fun h => by
  rw [CategoryTheory.Hom.inv_def, Category.id_comp] at h
  have h1 : Spec.map (CommRingCat.ofHom
      (HopfAlgebra.antipodeAlgHom ℚ (LaurentPolynomial ℚ)).toRingHom) =
      Spec.map (𝟙 (CommRingCat.of (LaurentPolynomial ℚ))) := by
    rw [Spec.map_id]
    exact congrArg CommaMorphism.left h
  have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h1))
    (LaurentPolynomial.T 1)
  have h3 : (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) = LaurentPolynomial.T 1 :=
    (LaurentPolynomial.antipode_T (R := ℚ) (A := ℚ) 1).symm.trans h2
  unfold LaurentPolynomial.T at h3
  have h4 := AddMonoidAlgebra.single_left_injective (one_ne_zero' ℚ) h3
  omega

/-- Inversion moves the twisted origin. -/
theorem flipPoint_twistedOrigin_ne : flipPoint twistedOrigin ≠ twistedOrigin := fun h => by
  have hc : (twist (openInclusion (offGraphs originTuple)) coordinateUnit).toClass =
      (twist (openInclusion (offGraphs originTuple)) coordinateUnit⁻¹).toClass := by
    rw [← flipClass_twist]
    exact (eq_of_heq ((Point.mk.injEq _ _ _ _).mp h).2).symm
  obtain ⟨f, hf⟩ := exists_mul_eq_of_twist_eq hc
  have hrange : Set.range (puncture ≫ atPoint line).left ⊆
      Set.range (offGraphs originTuple).ι := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨_, mem_offGraphs_originTuple.2 ⟨z, ?_⟩⟩, rfl⟩
    exact (congrArg (fun g : mult ⟶ line => g.left z)
      (show (puncture ≫ atPoint line) ≫ fst line point = puncture by simp [atPoint])).symm
  let l : mult ⟶ Over.mk ((offGraphs originTuple).ι ≫ (line ⊗ point).hom) :=
    Over.homMk (IsOpenImmersion.lift _ _ hrange)
      ((IsOpenImmersion.lift_fac_assoc _ _ hrange _).trans (Over.w _))
  have hl : l ≫ openInclusion (offGraphs originTuple) = puncture ≫ atPoint line :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)
  have hu : l ≫ coordinateUnit = 𝟙 mult := by
    apply Over.OverMorphism.ext
    rw [← cancel_mono puncture.left, Over.comp_left, Category.assoc]
    refine (congrArg (l.left ≫ ·) (IsOpenImmersion.lift_fac _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (fst line point).left) (congrArg CommaMorphism.left hl)).trans ?_)
    exact (congrArg CommaMorphism.left (show (puncture ≫ atPoint line) ≫ fst line point =
      puncture by simp [atPoint])).trans (Category.id_comp _).symm
  obtain ⟨p, hp⟩ := exists_eq_toUnit_comp (atPoint line ≫ f)
  have h1 := l ≫= hf
  simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hl, hu] at h1
  rw [Category.assoc puncture, hp, ← Category.assoc, toUnit_unique (puncture ≫ toUnit line)
    (toUnit mult)] at h1
  have hp1 : p = 1 := by
    have h2 := (1 : 𝟙_ _ ⟶ mult) ≫= h1
    simpa [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
      toUnit_unique ((1 : 𝟙_ _ ⟶ mult) ≫ toUnit mult) (𝟙 _)] using h2
  rw [hp1, MonObj.comp_one, one_mul] at h1
  exact inv_mult_ne_id h1.symm

end Line

end BeilinsonDrinfeldLineWitness

end
