import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.LinearTwist
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.TensoratorCochain
import Canon.FurtherTheorems.PointedBraided
import Canon.TensorCat.Invertible.Sanity
import Canon.TensorCat.PreMetricGroupOf
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for pointed braided fusion categories and their pre-metric groups

* Two braided tensor functors have the same class exactly when a natural isomorphism between them
  is monoidal; over the rationals the tensor structures of one functor can have infinitely many
  classes.  Two objects are isomorphic exactly when they are braided equivalent.
* The pre-metric group is one in the sense of `TensorCat.IsPreMetricGroupOf`.  Its form has at the
  class of `X` the scalar of the braiding of `X` with itself, for every `X` in the class, and its
  polar form is the double braiding.
* The graded vector spaces of an abelian 3-cocycle `(ω, c)` on `G` have the group `G` with the form
  `g ↦ c g g`, and the functor of a homomorphism of groups induces this homomorphism.
* The semion category has a value `i` and the super vector spaces have a value `-1`, so that no
  braided tensor functor goes from the first to the second.  A functor goes from the vector spaces
  to the super vector spaces, which are not equivalent.
* The representations of the dihedral group of order six are not pointed, and a braided functor
  that is not linear is no braided tensor functor.
-/

namespace FurtherTheorems.PointedBraided.Sanity

open CategoryTheory MonoidalCategory TensorCat PointedBraidedFusionCat groupCohomology

universe w v u x

section General

variable {k : Type w} [Field k] {C D : PointedBraidedFusionCat.{w, v, u} k}

/-- Two braided tensor functors are isomorphic exactly when some natural isomorphism of the
underlying functors is monoidal. -/
theorem nonempty_iso_iff {F G : BraidedTensorFunctor k C.carrier D.carrier} :
    Nonempty (F ≅ G) ↔ ∃ e : F.obj.toFunctor ≅ G.obj.toFunctor, NatTrans.IsMonoidal e.hom :=
  ⟨fun ⟨e⟩ => ⟨BraidedTensorFunctor.natIso e, e.hom.hom.isMonoidal⟩,
    fun ⟨e, he⟩ => BraidedTensorFunctor.nonempty_iso e he⟩

/-- Two braided tensor functors have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {F G : BraidedTensorFunctor k C.carrier D.carrier} :
    (Quotient.mk _ F : C ⟶ D) = Quotient.mk _ G ↔ Nonempty (F ≅ G) :=
  Quotient.eq

/-- Two objects of the category are isomorphic exactly when they are braided equivalent. -/
theorem nonempty_iso_iff_isBraidedEquivalent :
    Nonempty (C ≅ D) ↔ IsBraidedEquivalent k C.carrier D.carrier := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨F, hF⟩ := Quotient.exists_rep e.hom
    obtain ⟨G, hG⟩ := Quotient.exists_rep e.inv
    have h₁ : (Quotient.mk _ (F.comp G) : C ⟶ C) = Quotient.mk _ (.id k C.carrier) := by
      have := e.hom_inv_id
      rwa [← hF, ← hG] at this
    have h₂ : (Quotient.mk _ (G.comp F) : D ⟶ D) = Quotient.mk _ (.id k D.carrier) := by
      have := e.inv_hom_id
      rwa [← hF, ← hG] at this
    obtain ⟨i⟩ := mk_eq_mk_iff.1 h₁
    obtain ⟨j⟩ := mk_eq_mk_iff.1 h₂
    exact ⟨F.obj.toFunctor, inferInstance, F.property,
      (CategoryTheory.Equivalence.mk _ _ (BraidedTensorFunctor.natIso i).symm
        (BraidedTensorFunctor.natIso j)).isEquivalence_functor⟩
  · rintro ⟨F, hB, hF, hE⟩
    let e := F.asEquivalence
    have : e.functor.Additive := hF.additive
    have : e.functor.Linear k := hF.linear
    let _ : e.functor.Braided := hB
    let _ : e.inverse.Braided := inverseBraided e
    have : e.IsMonoidal := isMonoidal_inverseMonoidal e
    let F' : BraidedTensorFunctor k C.carrier D.carrier := ⟨{ toFunctor := F }, hF⟩
    let G' : BraidedTensorFunctor k D.carrier C.carrier :=
      ⟨{ toFunctor := e.inverse }, IsTensorFunctor.of_isEquivalence e.inverse⟩
    exact ⟨⟨Quotient.mk _ F', Quotient.mk _ G',
      (mk_eq_mk_iff (F := F'.comp G') (G := .id k C.carrier)).2
        (BraidedTensorFunctor.nonempty_iso e.unitIso.symm
          (inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv))),
      (mk_eq_mk_iff (F := G'.comp F') (G := .id k D.carrier)).2
        (BraidedTensorFunctor.nonempty_iso e.counitIso
          (inferInstanceAs (NatTrans.IsMonoidal e.counit)))⟩⟩

variable [IsAlgClosed k]

/-- The functor takes a pointed braided fusion category to its pre-metric group in the sense of the
relation `TensorCat.IsPreMetricGroupOf`. -/
theorem isPreMetricGroupOf (C : PointedBraidedFusionCat.{w, v, u} k) :
    IsPreMetricGroupOf k C.carrier ((toPreMetricGroup k).obj C) :=
  ⟨_, (isGroupOfSimples_fromSkeleton k C.isPointed).comp_mulEquiv
    (MulEquiv.multiplicativeAdditive (InvertibleClasses C.carrier)), fun _ _ ⟨e⟩ =>
    braiding_self_eq_smul_of_iso e.symm (C.braiding_eq_selfBraiding_smul _)⟩

/-- The value of the form at the class of `X` is the scalar by which the braiding of `X` with itself
acts, for every `X` in the class. -/
theorem form_apply (C : PointedBraidedFusionCat.{w, v, u} k) {X : C.carrier}
    {g : InvertibleClasses C.carrier} (hX : g.val = toSkeleton X) {c : kˣ}
    (hc : (β_ X X).hom = (c : k) • 𝟙 (X ⊗ X)) :
    C.preMetricGroup.form (.ofMul g) = (.ofMul c : Additive kˣ) := by
  have hx := isGroupOfSimples_fromSkeleton k C.isPointed
  have e : X ≅ (fromSkeleton C.carrier).obj g :=
    (fromSkeletonToSkeletonIso X).symm ≪≫ eqToIso (congrArg _ hX.symm)
  exact congrArg Additive.ofMul (Units.ext (hx.smul_id_tensor_injective g g
    ((C.braiding_eq_selfBraiding_smul g).symm.trans (braiding_self_eq_smul_of_iso e hc))))

/-- The double braiding of two simple objects is the polar form of the pre-metric group. -/
theorem braiding_comp_braiding (C : PointedBraidedFusionCat.{w, v, u} k)
    (g h : InvertibleClasses C.carrier) :
    letI X := (fromSkeleton C.carrier).obj g
    letI Y := (fromSkeleton C.carrier).obj h
    (β_ X Y).hom ≫ (β_ Y X).hom =
      ((QuadraticMap.polar C.preMetricGroup.form (.ofMul g) (.ofMul h)).toMul : k) •
        𝟙 (X ⊗ Y) :=
  ((isGroupOfSimples_fromSkeleton k C.isPointed).doubleBraiding_eq_polar
    C.braiding_eq_selfBraiding_smul g h).trans
      (congrArg (fun c : kˣ => (c : k) • 𝟙 _) (div_div _ _ _).symm)

/-- The functor to pre-metric groups takes the class of a braided tensor functor to the induced
homomorphism. -/
theorem toPreMetricGroup_map_mk (F : BraidedTensorFunctor k C.carrier D.carrier) :
    (toPreMetricGroup k).map (Quotient.mk _ F : C ⟶ D) = inducedHom F :=
  rfl

/-- The induced homomorphism takes the class of an object to the class of its image. -/
theorem inducedHom_apply (F : BraidedTensorFunctor k C.carrier D.carrier) {X : C.carrier}
    {g : InvertibleClasses C.carrier} {h : InvertibleClasses D.carrier} (hg : g.val = toSkeleton X)
    (hh : h.val = toSkeleton (F.obj.toFunctor.obj X)) :
    (inducedHom F).toLinearMap (.ofMul g) = (.ofMul h : Additive _) :=
  congrArg Additive.ofMul (Units.ext
    (((congrArg F.obj.toFunctor.mapSkeleton.obj hg).trans
      (F.obj.toFunctor.mapSkeleton_obj_toSkeleton X)).trans hh.symm))

end General

section Cocycle

variable {k : Type w} [Field k] {G : Type x} [CommGroup G] [Finite G]

/-- The pointed braided fusion category of an abelian 3-cocycle on a finite group. -/
noncomputable def ofCocycle (ζ : mulAbelianCocycles₃ G kˣ) : PointedBraidedFusionCat k where
  carrier := VecG k (mulAbelianCocycles₃.toCocycle ζ)
  isPointed := (VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ)).isPointed

/-- The class of the graded vector space with one basis vector, of degree `g`. -/
noncomputable def lineEquiv (ζ : mulAbelianCocycles₃ G kˣ) :
    G ≃* InvertibleClasses (ofCocycle ζ).carrier :=
  .ofBijective _ ((VecG.isGroupOfSimples_single k (mulAbelianCocycles₃.toCocycle ζ)
    ).toUnitsSkeleton_bijective (IsFusion.simple_unit k _))

variable [IsAlgClosed k]

/-- The pre-metric group of an abelian 3-cocycle `(ω, c)` on `G` is `G` with the form
`g ↦ c g g`. -/
theorem form_lineEquiv (ζ : mulAbelianCocycles₃ G kˣ) (g : G) :
    (ofCocycle ζ).preMetricGroup.form (.ofMul (lineEquiv ζ g)) =
      (.ofMul (ζ.1.2 g g) : Additive kˣ) :=
  form_apply _ (X := VecG.single k _ g) rfl (VecG.braiding_single_self ζ g)

omit [IsAlgClosed k] in
/-- A homomorphism of groups that carries one cocycle back to another gives a tensor functor. -/
theorem isTensorFunctor_pushforward {H : Type x} [CommGroup H] [Finite H]
    {ζ : mulAbelianCocycles₃ G kˣ} {ζ' : mulAbelianCocycles₃ H kˣ}
    (φ : VecG.AbelianCocycleHom ζ ζ') :
    IsTensorFunctor k (VecG.pushforward φ.toCocycleHom) :=
  have := preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k
    (VecG.pushforward φ.toCocycleHom)
  have := preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k
    (VecG.pushforward φ.toCocycleHom)
  .of_instances _

/-- The functor of a homomorphism of groups that carries one cocycle back to another induces this
homomorphism. -/
theorem inducedHom_pushforward {H : Type x} [CommGroup H] [Finite H]
    {ζ : mulAbelianCocycles₃ G kˣ} {ζ' : mulAbelianCocycles₃ H kˣ}
    (φ : VecG.AbelianCocycleHom ζ ζ') (g : G) :
    (inducedHom (C := ofCocycle ζ) (D := ofCocycle ζ')
      ⟨⟨VecG.pushforward φ.toCocycleHom, VecG.pushforward_braided φ⟩,
        isTensorFunctor_pushforward φ⟩).toLinearMap (.ofMul (lineEquiv ζ g)) =
      (.ofMul (lineEquiv ζ' (φ.toMonoidHom g)) : Additive (InvertibleClasses _)) :=
  inducedHom_apply _ (X := VecG.single k _ g) rfl rfl

/-- Where there is a braided tensor functor, each value of the form of the source is one of the form
of the target. -/
theorem exists_diag_eq {H : Type x} [CommGroup H] [Finite H] {ζ : mulAbelianCocycles₃ G kˣ}
    {ζ' : mulAbelianCocycles₃ H kˣ} (F : ofCocycle ζ ⟶ ofCocycle ζ') (g : G) :
    ∃ h : H, ζ'.1.2 h h = ζ.1.2 g g := by
  let f := (toPreMetricGroup k).map F
  obtain ⟨h, hh⟩ := (lineEquiv ζ').surjective
    (Additive.toMul (α := InvertibleClasses _) (f.toLinearMap (.ofMul (lineEquiv ζ g))))
  refine ⟨h, congrArg Additive.toMul ((form_lineEquiv ζ' h).symm.trans ?_)⟩
  rw [hh]
  exact (f.map_app' _).trans (form_lineEquiv ζ g)

end Cocycle

section TensorStructure

open VecG mulAbelianCocycles₃

variable {k : Type w} [Field k] {G : Type x} [CommGroup G]

/-- The identity functor of graded vector spaces with the tensor structure of a symmetric
2-cocycle `ψ`. -/
@[implicit_reducible]
def relabelBraided (ζ : mulAbelianCocycles₃ G kˣ) (ψ : G → G → kˣ)
    (hψ : ∀ a b c, ψ b c * ψ a (b * c) = ψ a b * ψ (a * b) c) (hs : ∀ a b, ψ a b = ψ b a) :
    (relabel (ω := toCocycle ζ) (toCocycle ζ)).Braided :=
  let hM : (relabel (ω := toCocycle ζ) (toCocycle ζ)).Monoidal :=
    relabelMonoidal ψ fun a b c => by rw [mul_assoc, hψ, mul_assoc]
  { hM with
    braided := fun X Y => by
      change (tensorator (ω' := toCocycle ζ) ψ X Y).hom ≫
          relabelMap (toCocycle ζ) (braidingIso ζ.1.2 X Y).hom =
        (braidingIso ζ.1.2 (relabelObj (toCocycle ζ) X) (relabelObj (toCocycle ζ) Y)).hom ≫
          (tensorator (ω' := toCocycle ζ) ψ Y X).hom
      rw [tensorator_hom, tensorator_hom, braidingIso_hom, braidingIso_hom, relabelMap_mono,
        mono_comp_mono, mono_comp_mono]
      refine mono_congr (fun _ => rfl) ?_
      rintro ⟨i, j⟩
      exact (congrArg (fun c : kˣ => (c : k) * _) (hs _ _)).trans (mul_comm _ _) }

/-- The same functor as an object of the category of braided tensor functors. -/
def relabelFunctor [Finite G] (ζ : mulAbelianCocycles₃ G kˣ) (ψ : G → G → kˣ)
    (hψ : ∀ a b c, ψ b c * ψ a (b * c) = ψ a b * ψ (a * b) c) (hs : ∀ a b, ψ a b = ψ b a) :
    BraidedTensorFunctor k (ofCocycle ζ).carrier (ofCocycle ζ).carrier :=
  let hB := relabelBraided ζ ψ hψ hs
  have h : IsTensorFunctor k (relabel (ω := toCocycle ζ) (toCocycle ζ)) := .of_isEquivalence _
  ⟨⟨relabel (ω := toCocycle ζ) (toCocycle ζ), hB⟩, h⟩

/-- If two tensor structures on the identity functor are isomorphic, the cocycles differ by a
coboundary. -/
theorem exists_coboundary [Finite G] {ζ : mulAbelianCocycles₃ G kˣ} {ψ ψ' : G → G → kˣ}
    {hψ : ∀ a b c, ψ b c * ψ a (b * c) = ψ a b * ψ (a * b) c} {hs : ∀ a b, ψ a b = ψ b a}
    {hψ' : ∀ a b c, ψ' b c * ψ' a (b * c) = ψ' a b * ψ' (a * b) c} {hs' : ∀ a b, ψ' a b = ψ' b a}
    (e : relabelFunctor ζ ψ hψ hs ≅ relabelFunctor ζ ψ' hψ' hs') :
    ∃ r : G → k, (∀ a, r a ≠ 0) ∧ ∀ a b, ψ a b * r (a * b) = r a * r b * ψ' a b := by
  let η : ∀ X : VecG k (toCocycle ζ), X ⟶ X := fun X => e.hom.hom.hom.app X
  let η' : ∀ X : VecG k (toCocycle ζ), X ⟶ X := fun X => e.inv.hom.hom.app X
  have hη (X : VecG k (toCocycle ζ)) : η X ≫ η' X = 𝟙 X :=
    NatTrans.congr_app (BraidedTensorFunctor.natIso e).hom_inv_id X
  have hn {X Y : VecG k (toCocycle ζ)} (f : X ⟶ Y) : f ≫ η Y = η X ≫ f :=
    e.hom.hom.hom.naturality f
  have hm (X Y : VecG k (toCocycle ζ)) :
      (tensorator (ω := toCocycle ζ) ψ X Y).hom ≫ η (X ⊗ Y) =
        (η X ⊗ₘ η Y) ≫ (tensorator (ω := toCocycle ζ) ψ' X Y).hom :=
    e.hom.hom.isMonoidal.tensor X Y
  let o : PUnit × PUnit := (PUnit.unit, PUnit.unit)
  let m (a b : G) : single k (toCocycle ζ) a ⊗ single k _ b ⟶ single k _ (a * b) :=
    mono (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1
  refine ⟨fun a => mat (η (single k _ a)) PUnit.unit PUnit.unit, fun a h0 => ?_, fun a b => ?_⟩
  · change mat (η (single k _ a)) PUnit.unit PUnit.unit = 0 at h0
    have h := congrArg (fun f => mat f PUnit.unit PUnit.unit) (hη (single k _ a))
    rw [mat_comp_of_forall_eq _ _ _ _ PUnit.unit fun _ => rfl, h0, zero_mul,
      mat_id_apply_self] at h
    exact zero_ne_one h
  · have h1 := congrArg (fun f => mat f o o) (hm (single k _ a) (single k _ b))
    have h2 := congrArg (fun f => mat f o PUnit.unit) (hn (m a b))
    rw [mat_comp_of_forall_eq _ _ _ _ PUnit.unit fun _ => rfl,
      mat_comp_of_forall_eq _ _ _ _ o fun _ => rfl] at h2
    rw [mat_comp_of_forall_eq _ _ _ _ o fun _ => rfl,
      mat_comp_of_forall_eq _ _ _ _ o fun _ => rfl] at h1
    have hc : mat (m a b) o PUnit.unit = 1 := (mat_mono_apply _ _ _ _ _).trans (if_pos rfl)
    rw [hc, one_mul, mul_one] at h2
    change _ * mat (η (single k _ (a * b))) PUnit.unit PUnit.unit = _
    rw [h2]
    have ht (φ : G → G → kˣ) :
        mat (tensorator (ω' := toCocycle ζ) φ (single k (toCocycle ζ) a) (single k _ b)).hom o o =
          φ a b := by
      rw [tensorator_hom, mat_mono_apply]
      exact if_pos rfl
    rwa [ht, ht] at h1

/-- The identity functor of the vector spaces graded by `ℤ/2`, with the tensor structure that has
the factor `t` on pairs of odd spaces. -/
def oddTwist (t : kˣ) : BraidedTensorFunctor k
    (ofCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)).carrier
    (ofCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)).carrier :=
  relabelFunctor 1 (fun a b => if a = genTwo ∧ b = genTwo then t else 1)
    (fun a b c => by
      rcases eq_one_or_eq_genTwo a with rfl | rfl <;>
        rcases eq_one_or_eq_genTwo b with rfl | rfl <;>
        rcases eq_one_or_eq_genTwo c with rfl | rfl <;>
        simp [genTwo_mul_genTwo, one_ne_genTwo])
    fun _ _ => if_congr and_comm rfl rfl

/-- The tensor structures of `s` and `t` are isomorphic only if `s` is a square times `t`. -/
theorem exists_eq_sq_mul {s t : kˣ} (e : oddTwist s ≅ oddTwist t) : ∃ r : k, s = r ^ 2 * t := by
  obtain ⟨r, hr, h⟩ := exists_coboundary e
  have h1 := h 1 1
  have h2 := h genTwo genTwo
  simp [genTwo_mul_genTwo, one_ne_genTwo, hr] at h1 h2
  exact ⟨r genTwo, by rwa [h1, mul_one, ← sq] at h2⟩

/-- Over the rationals the class of a functor involves its tensor structure: the identity functor of
the vector spaces graded by `ℤ/2` has a tensor structure, with the factor `2` on pairs of odd
spaces, that is not isomorphic to the trivial one. -/
theorem exists_mk_ne_mk :
    ∃ (C : PointedBraidedFusionCat.{0, 0, 1} ℚ) (F G : BraidedTensorFunctor ℚ C.carrier C.carrier),
      F.obj.toFunctor = G.obj.toFunctor ∧ (Quotient.mk _ F : C ⟶ C) ≠ Quotient.mk _ G := by
  refine ⟨ofCocycle 1, oddTwist (.mk0 2 two_ne_zero), oddTwist 1, rfl, fun h => ?_⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.1 h
  obtain ⟨r, hr⟩ := exists_eq_sq_mul e
  exact absurd ⟨r, hr.trans ((mul_one _).trans (sq r))⟩ (show ¬ IsSquare (2 : ℚ) by norm_num)

/-- Over the rationals there can be infinitely many morphisms: for two primes `p ≠ q`, the tensor
structures with the factors `p` and `q` on pairs of odd spaces have different classes. -/
theorem exists_infinite_hom :
    ∃ C : PointedBraidedFusionCat.{0, 0, 1} ℚ, Infinite (C ⟶ C) := by
  refine ⟨ofCocycle 1, .of_injective (fun p : Nat.Primes =>
    (Quotient.mk _ (oddTwist (.mk0 (p : ℚ) (Nat.cast_ne_zero.2 p.2.ne_zero))) :
      ofCocycle 1 ⟶ ofCocycle 1)) fun p q h => ?_⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.1 h
  obtain ⟨r, hr : (p : ℚ) = r ^ 2 * q⟩ := exists_eq_sq_mul e
  obtain ⟨m, hm⟩ : IsSquare (p * q : ℕ) :=
    Rat.isSquare_natCast_iff.1 ⟨r * q, by push_cast; rw [hr]; ring⟩
  obtain ⟨c, rfl⟩ : (p : ℕ) ∣ m := (or_self_iff.1 (p.2.dvd_mul.1 ⟨q, hm.symm⟩))
  rw [mul_assoc, mul_right_inj' p.2.ne_zero, mul_left_comm] at hm
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 ⟨_, hm⟩)

end TensorStructure

section Examples

open VecG

/-- The form of the semion category takes the value `i`. -/
theorem form_semion :
    (ofCocycle semion).preMetricGroup.form (.ofMul (lineEquiv semion genTwo)) =
      (.ofMul imagUnit : Additive ℂˣ) :=
  (form_lineEquiv semion genTwo).trans
    (congrArg Additive.ofMul ((semion_braid _ _).trans (if_pos ⟨rfl, rfl⟩)))

/-- The form of the super vector spaces takes the value `-1`. -/
theorem form_fermion :
    (ofCocycle fermion).preMetricGroup.form (.ofMul (lineEquiv fermion genTwo)) =
      (.ofMul (-1) : Additive ℂˣ) :=
  (form_lineEquiv fermion genTwo).trans
    (congrArg Additive.ofMul ((fermion_braid _ _).trans (if_pos ⟨rfl, rfl⟩)))

/-- No braided tensor functor goes from the semion category to the super vector spaces. -/
theorem isEmpty_semion_hom_fermion : IsEmpty (ofCocycle semion ⟶ ofCocycle fermion) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨h, hh⟩ := exists_diag_eq F genTwo
  rw [semion_braid, if_pos ⟨rfl, rfl⟩, fermion_braid] at hh
  have hi := congrArg (fun c : ℂˣ => (c : ℂ).im) hh
  split_ifs at hi <;> simp [imagUnit] at hi

/-- A braided tensor functor may join categories that are not equivalent: the super vector spaces
contain the vector spaces. -/
theorem exists_functor_isEmpty_equivalence :
    ∃ C D : PointedBraidedFusionCat.{0, 0, 1} ℂ,
      Nonempty (BraidedTensorFunctor ℂ C.carrier D.carrier) ∧ IsEmpty (C.carrier ≌ D.carrier) := by
  let φ : AbelianCocycleHom (1 : mulAbelianCocycles₃ PUnit ℂˣ) fermion := .ofSubsingleton _ _
  refine ⟨ofCocycle 1, ofCocycle fermion,
    ⟨⟨pushforward φ.toCocycleHom, pushforward_braided φ⟩, isTensorFunctor_pushforward φ⟩,
    ⟨fun e : VecG ℂ (mulAbelianCocycles₃.toCocycle 1) ≌
      VecG ℂ (mulAbelianCocycles₃.toCocycle fermion) => one_ne_genTwo ?_⟩⟩
  have hD := isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle fermion)
  have h (g : Multiplicative (ZMod 2)) :
      Nonempty (e.inverse.obj (single ℂ _ g) ≅ single ℂ _ PUnit.unit) :=
    have := hD.simple g
    let ⟨_, i⟩ := ((isGroupOfSimples_single ℂ _).2.1 _
      (simple_obj e.inverse (single ℂ _ g))).exists
    i
  obtain ⟨i⟩ := h 1
  obtain ⟨j⟩ := h genTwo
  exact (hD.2.1 _ (hD.simple 1)).unique ⟨.refl _⟩ ⟨e.inverse.preimageIso (i ≪≫ j.symm)⟩

/-- **Non-example.**  The representations of the dihedral group of order six are a braided fusion
category that is not pointed. -/
theorem exists_not_pointed :
    ∃ C : BraidedFusionCat.{0, 0, 1} ℂ,
      ∀ P : PointedBraidedFusionCat ℂ, P.toBraidedFusionCat ≠ C := by
  have := fdRep_isFusion ℂ (DihedralGroup 3)
  refine ⟨{ carrier := FDRep ℂ (DihedralGroup 3) }, fun P hP =>
    not_isPointed_fdRep_dihedralThree ?_⟩
  have := P.isPointed
  rwa [hP] at this

/-- **Non-example.**  The identity functor from complex vector spaces to their copy with scalars
twisted by complex conjugation is a braided monoidal functor and not a tensor functor. -/
theorem exists_not_isTensorFunctor :
    ∃ F : BraidedFunctor (FGModuleCat.{0} ℂ) (LinearTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)),
      ∀ G : BraidedTensorFunctor ℂ (FGModuleCat.{0} ℂ)
        (LinearTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)), G.obj ≠ F :=
  ⟨{ toFunctor := LinearTwist.toTwist _ _ }, fun G hG =>
    LinearTwist.not_linear_toTwist_conj (hG ▸ G.property).linear⟩

end Examples

end FurtherTheorems.PointedBraided.Sanity
