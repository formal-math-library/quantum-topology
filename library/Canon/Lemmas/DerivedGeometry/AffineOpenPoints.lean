import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.UnitObjects
import Mathlib.RingTheory.DualNumber

/-!
# Affine open points

* `DerivedGeometry.AffineOpenPoints.isAffineOpenPoint_identityPoint`: the identity point of an
  affine prestack is an affine open.
* `DerivedGeometry.AffineOpenPoints.mem_of_subsingleton`: a point with trivial algebra lies in
  every open, so the constant prestack with two points has no affine open.
* `DerivedGeometry.AffineOpenPoints.isStronglyInitial_of_isAffineOpenPoint`: when the spectrum has
  one point, an affine open with nonzero algebra is everything.
* `DerivedGeometry.AffineOpenPoints.exists_field_point_not_isAffineOpenPoint`: the closed point of
  the dual numbers is no affine open.
-/

namespace DerivedGeometry.AffineOpenPoints

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

variable {k : Type u} [CommRing k]

section

variable {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : X ⟶ B)

/-- Pushing forward along a triangle is composition. -/
theorem pointMap_comp {x y z : X _⦋0⦌} {e : Edge x y} {e' : Edge y z} {e'' : Edge x z}
    (s : Edge.CompStruct e e' e'') : pointMap π p e ≫ pointMap π p e' = pointMap π p e'' :=
  nerve.homEquiv_comp (s.map (p ≫ π))

/-- A round trip from a strongly initial point is the identity on `π₀`. -/
theorem pointMap_comp_of_isStronglyInitial {x y : X _⦋0⦌}
    (hx : InfinityCat.IsStronglyInitial x) (e : Edge x y) (e' : Edge y x) :
    pointMap π p e ≫ pointMap π p e' = 𝟙 (pointRing π p x) := by
  obtain ⟨σ, h₀, hσ⟩ := InfinityCat.exists_boundary_two e e' (Edge.id x)
  obtain ⟨s⟩ := hσ.1 (hx 1 σ h₀)
  rw [pointMap_comp π p s, pointMap, Edge.map_id]
  exact nerve.homEquiv_id _

/-- A point with trivial algebra lies in every open. -/
theorem mem_of_subsingleton {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P) (z : X _⦋0⦌)
    [Subsingleton (pointRing π p z)] : z ∈ P := by
  obtain ⟨W, hW⟩ := hP z
  refine (hW z (Edge.id z)).2 ?_
  rintro _ ⟨q, rfl⟩
  exact (q.isPrime.ne_top (Subsingleton.elim _ _)).elim

/-- Where the spectrum has one point, an open containing the target of an edge with nonzero
algebra contains the target of every edge. -/
theorem mem_of_subsingleton_spectrum {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P) {x y z : X _⦋0⦌}
    [Subsingleton (PrimeSpectrum (pointRing π p x))] [Nontrivial (pointRing π p y)]
    (hy : y ∈ P) (e : Edge x y) (e' : Edge x z) : z ∈ P := by
  obtain ⟨W, hW⟩ := hP x
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum (pointRing π p y)))
  have hq := (hW y e).1 hy ⟨q, rfl⟩
  refine (hW z e').2 fun r _ => ?_
  rw [Subsingleton.elim r]
  exact hq

end

/-- An algebra as a discrete animated algebra. -/
abbrev discrete (R : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex R)

/-- The `π₀` of a point over a discrete algebra is that algebra. -/
theorem nonempty_algEquiv_of_proj_eq (Y : Prestack k) (x : Y.points _⦋0⦌) (R : CommAlgCat.{u} k)
    (hx : Y.proj.app _ x = discrete R) :
    Nonempty (pointRing (animatedAlgebras.piZero k) Y.proj x ≃ₐ[k] R) := by
  have h : pointRing (animatedAlgebras.piZero k) Y.proj x = piZeroObj (Y.proj.app _ x) := rfl
  rw [h, hx]
  exact ⟨CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso R)⟩

/-- An edge out of an algebra is a point of its affine prestack. -/
theorem exists_point_over {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    ∃ x : (Prestack.Spec A).points _⦋0⦌, (Prestack.Spec A).proj.app _ x = B := by
  refine ⟨InfinityCat.altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm e.edge) B ?_ ?_,
    SSet.yonedaEquiv_const B⟩
  · rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq]
  · rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq]

/-- The identity point is strongly initial among the points of an affine prestack. -/
theorem isStronglyInitial_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsStronglyInitial (Prestack.Spec.identityPoint A) :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.HomInitial.isStronglyInitial_identity A

/-- A point that is strongly initial among all points is an affine open. -/
theorem isAffineOpenPoint_of_isStronglyInitial {Y : Prestack k} {y : Y.points _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y) : Y.IsAffineOpenPoint y := by
  refine ⟨Set.univ, fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
    fun _ => trivial, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hy n (σ ≫ (InfinityCat.fullSubcomplex Y.points Set.univ).ι)
    (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift τ (fun _ x _ _ => trivial), ?_⟩
  rw [← cancel_mono (InfinityCat.fullSubcomplex Y.points Set.univ).ι, Category.assoc]
  exact hτ

/-- The identity point of an affine prestack is an affine open. -/
theorem isAffineOpenPoint_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsAffineOpenPoint (Prestack.Spec A) (Prestack.Spec.identityPoint A) :=
  isAffineOpenPoint_of_isStronglyInitial (isStronglyInitial_identityPoint A)

/-- An affine open with nonzero algebra of an affine prestack whose spectrum has one point is
strongly initial among all points. -/
theorem isStronglyInitial_of_isAffineOpenPoint (A : (animatedAlgebras k) _⦋0⦌)
    [Subsingleton (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (Prestack.Spec A).proj
      (Prestack.Spec.identityPoint A)))]
    {y : (Prestack.Spec A).points _⦋0⦌}
    [Nontrivial (pointRing (animatedAlgebras.piZero k) (Prestack.Spec A).proj y)]
    (hy : Prestack.IsAffineOpenPoint (Prestack.Spec A) y) :
    InfinityCat.IsStronglyInitial y := by
  obtain ⟨P, hP, hmem, hv⟩ := hy
  have hyP : y ∈ P := by simpa using hmem (𝟙 _)
  have hall : ∀ z, z ∈ P := fun z => by
    obtain ⟨e⟩ := (isStronglyInitial_identityPoint A).nonempty_edge y
    obtain ⟨e'⟩ := (isStronglyInitial_identityPoint A).nonempty_edge z
    exact mem_of_subsingleton_spectrum _ _ hP hyP e e'
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hv n (Subcomplex.lift σ fun d x _ i => hall _) (Subtype.ext hσ)
  exact ⟨τ ≫ (InfinityCat.fullSubcomplex (Prestack.Spec A).points P).ι,
    by rw [← Category.assoc, hτ]; rfl⟩

/-- A point of the constant prestack with two points. -/
abbrev twoPoint (A : (animatedAlgebras k) _⦋0⦌) (b : Bool) : (twoPointPrestack k).points _⦋0⦌ :=
  (A, nerveEquiv.symm (Discrete.mk (ULift.up b)))

/-- An edge stays at one of the two points. -/
theorem eq_of_edge_twoPoint {y : (twoPointPrestack k).points _⦋0⦌}
    {A : (animatedAlgebras k) _⦋0⦌} {b : Bool} (e : Edge y (twoPoint A b)) :
    (nerveEquiv y.2).as.down = b :=
  (congrArg ULift.down (Discrete.eq_of_hom (nerve.homEquiv
    (e.map (snd (animatedAlgebras k) (nerve (Discrete (ULift.{u + 1} Bool)))))))).trans
    (congrArg (fun a : Discrete (ULift.{u + 1} Bool) => a.as.down) (nerveEquiv.apply_symm_apply _))

/-- No point of the constant prestack with two points is an affine open: over the zero algebra
both points lie in every open, and no point reaches both. -/
theorem not_isAffineOpenPoint_twoPoint (y : (twoPointPrestack k).points _⦋0⦌) :
    ¬ (twoPointPrestack k).IsAffineOpenPoint y := by
  rintro ⟨P, hP, hmem, hv⟩
  have h : ∀ b, (nerveEquiv y.2).as.down = b := fun b => by
    let T := discrete (CommAlgCat.of k PUnit.{u + 1})
    obtain ⟨E⟩ := nonempty_algEquiv_of_proj_eq (twoPointPrestack k) (twoPoint T b)
      (CommAlgCat.of k PUnit.{u + 1}) rfl
    have : Subsingleton (pointRing (animatedAlgebras.piZero k) (twoPointPrestack k).proj
        (twoPoint T b)) :=
      @Equiv.subsingleton _ _ E.toEquiv (inferInstanceAs (Subsingleton PUnit.{u + 1}))
    obtain ⟨e⟩ := hv.nonempty_edge
      ⟨twoPoint T b, fun w => by
        rw [Subsingleton.elim w (𝟙 _), op_id, Functor.map_id_apply]
        exact mem_of_subsingleton _ _ hP _⟩
    exact eq_of_edge_twoPoint (e.map (InfinityCat.fullSubcomplex _ P).ι)
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/-- The two points over a field have fields as `π₀`. -/
theorem isField_twoPoint (hk : IsField k) (b : Bool) :
    IsField (pointRing (animatedAlgebras.piZero k) (twoPointPrestack k).proj
      (twoPoint (discrete (CommAlgCat.of k k)) b)) := by
  obtain ⟨E⟩ := nonempty_algEquiv_of_proj_eq (twoPointPrestack k)
    (twoPoint (discrete (CommAlgCat.of k k)) b) (CommAlgCat.of k k) rfl
  exact MulEquiv.isField hk E.toRingEquiv.toMulEquiv

section DualNumbers

/-- The dual numbers over the rationals. -/
abbrev dual : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (DualNumber ℚ)

/-- The rationals. -/
abbrev rationals : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ

/-- The spectrum of the dual numbers has one point. -/
theorem subsingleton_primeSpectrum_dual : Subsingleton (PrimeSpectrum dual) := by
  have key : ∀ (p : PrimeSpectrum dual) (a : DualNumber ℚ), a ∈ p.asIdeal ↔ a.fst = 0 := by
    intro p a
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · by_contra h
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit h)))
    · refine p.isPrime.mem_of_pow_mem 2 ?_
      have h : a ^ 2 = 0 := TrivSqZeroExt.ext (by simp [pow_two, ha]) (by simp [pow_two, ha])
      rw [h]
      exact zero_mem _
  exact ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun a => (key p a).trans (key q a).symm)⟩

/-- The closed point lies in an affine open and is none itself. -/
theorem exists_field_point_not_isAffineOpenPoint :
    ∃ x : (Prestack.Spec (discrete dual)).points _⦋0⦌,
      IsField (pointRing (animatedAlgebras.piZero ℚ) (Prestack.Spec (discrete dual)).proj x) ∧
        ¬ Prestack.IsAffineOpenPoint (Prestack.Spec (discrete dual)) x := by
  let f : dual ⟶ rationals := CommAlgCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
  obtain ⟨x, hx⟩ := exists_point_over (A := discrete dual) (B := discrete rationals)
    ((nerve.edgeMk f).map (animatedAlgebras.ofAlgebraFunctor ℚ))
  have hfield : IsField (pointRing (animatedAlgebras.piZero ℚ)
      (Prestack.Spec (discrete dual)).proj x) := by
    obtain ⟨E⟩ := nonempty_algEquiv_of_proj_eq (Prestack.Spec (discrete dual)) x rationals hx
    exact MulEquiv.isField (Field.toIsField ℚ) E.toRingEquiv.toMulEquiv
  refine ⟨x, hfield, fun hopen => ?_⟩
  obtain ⟨E⟩ := nonempty_algEquiv_of_proj_eq (Prestack.Spec (discrete dual)) _ dual
    (Prestack.Spec.proj_identityPoint (discrete dual))
  have : Subsingleton (PrimeSpectrum (pointRing (animatedAlgebras.piZero ℚ)
      (Prestack.Spec (discrete dual)).proj (Prestack.Spec.identityPoint (discrete dual)))) :=
    @Equiv.subsingleton _ _ (PrimeSpectrum.comapEquiv E.toRingEquiv).toEquiv
      subsingleton_primeSpectrum_dual
  have := hfield.nontrivial
  obtain ⟨e⟩ := (isStronglyInitial_identityPoint (discrete dual)).nonempty_edge x
  obtain ⟨e'⟩ := (isStronglyInitial_of_isAffineOpenPoint (discrete dual) hopen).nonempty_edge
    (Prestack.Spec.identityPoint (discrete dual))
  have hcomp := pointMap_comp_of_isStronglyInitial (animatedAlgebras.piZero ℚ)
    (Prestack.Spec (discrete dual)).proj (isStronglyInitial_identityPoint (discrete dual)) e e'
  have hinj : Function.Injective (pointMap (animatedAlgebras.piZero ℚ)
      (Prestack.Spec (discrete dual)).proj e).hom :=
    Function.LeftInverse.injective (g := (pointMap (animatedAlgebras.piZero ℚ)
      (Prestack.Spec (discrete dual)).proj e').hom) fun a => ConcreteCategory.congr_hom hcomp a
  have := hfield.isDomain
  have heps : E.symm DualNumber.eps * E.symm DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have h0 : E.symm DualNumber.eps = 0 := hinj (by
    rw [map_zero]
    exact mul_self_eq_zero.1 ((map_mul _ _ _).symm.trans ((congrArg _ heps).trans (map_zero _))))
  exact one_ne_zero (α := ℚ) ((DualNumber.snd_eps).symm.trans
    ((congrArg TrivSqZeroExt.snd (E.symm.injective (h0.trans (map_zero E.symm).symm))).trans
      TrivSqZeroExt.snd_zero))

end DualNumbers

end

end DerivedGeometry.AffineOpenPoints
