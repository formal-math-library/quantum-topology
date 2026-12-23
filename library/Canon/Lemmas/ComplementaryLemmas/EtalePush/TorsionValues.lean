import Canon.Lemmas.ComplementaryLemmas.EtalePush.Torsion
import Canon.NumberTheory.ModularForms.EichlerShimura.LAdic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# The characters of the torsion over a geometric point

Let `E_N` be the kernel of multiplication by `N`, and finite. Over a geometric point of `S` its
locally constant characters are the characters of the group of its points. If `E` has a level
structure, they form a group isomorphic to `(ℤ/N)²`: the sheaf `R¹f_* ℤ/N` of an elliptic curve has
rank two.

## Main results

* `ComplementaryLemmas.TorsionValues.evalEquiv`: a character is given by its values at the points.
* `ComplementaryLemmas.TorsionValues.nonempty_equiv`: the characters for a level structure.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas.TorsionValues

section Characters

variable (N : ℕ) [NeZero N]

/-- The inclusion of `ℤ/N` into `ℚ/ℤ` that sends `1` to `1/N`. -/
def zmodToCircle : ZMod N →+ AddCircle (1 : ℚ) :=
  ZMod.lift N ⟨(QuotientAddGroup.mk' _).comp (zmultiplesHom ℚ (1 / N : ℚ)), by
    have : (N : ℚ) ≠ 0 := NeZero.ne _
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨1, ?_⟩
    simp [this]⟩

/-- The inclusion sends `k` to `k/N`. -/
theorem zmodToCircle_intCast (k : ℤ) : zmodToCircle N k = ((k / N : ℚ) : AddCircle (1 : ℚ)) := by
  rw [zmodToCircle, ZMod.lift_coe]
  simp [div_eq_mul_inv]

/-- The inclusion of `ℤ/N` into `ℚ/ℤ` is injective. -/
theorem zmodToCircle_injective : Function.Injective (zmodToCircle N) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [zmodToCircle_intCast] at ha
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 ha
  have : (N : ℚ) ≠ 0 := NeZero.ne _
  rw [eq_div_iff this] at hm
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨m, ?_⟩
  have : ((k : ℤ) : ℚ) = ((N * m : ℤ) : ℚ) := by rw [← hm]; push_cast; simp [mul_comm]
  exact_mod_cast this

/-- The elements of `ℚ/ℤ` killed by `N` come from `ℤ/N`. -/
theorem exists_zmodToCircle_eq {q : AddCircle (1 : ℚ)} (hq : N • q = 0) :
    ∃ a, zmodToCircle N a = q := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 hq
  have : (N : ℚ) ≠ 0 := NeZero.ne _
  refine ⟨m, (zmodToCircle_intCast N m).trans (congrArg _ ?_)⟩
  rw [div_eq_iff this]
  simpa [mul_comm] using hm

/-- The pairing of `(ℤ/N)²` with itself with values in `ℚ/ℤ`. -/
def zmodPairing : ZMod N × ZMod N →+ ZMod N × ZMod N →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun a => (zmodToCircle N).comp
    ((AddMonoidHom.mulLeft a.1).coprod (AddMonoidHom.mulLeft a.2))) fun a b => by
      refine DFunLike.ext _ _ fun c => ?_
      simp [add_mul, add_add_add_comm]

/-- Every character of `(ℤ/N)²` is the pairing with exactly one element. -/
theorem zmodPairing_bijective : Function.Bijective (zmodPairing N) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun f => ?_⟩
  · refine Prod.ext (zmodToCircle_injective N ?_) (zmodToCircle_injective N ?_)
    · simpa [zmodPairing] using DFunLike.congr_fun ha (1, 0)
    · simpa [zmodPairing] using DFunLike.congr_fun ha (0, 1)
  · have key (g : ZMod N →+ AddCircle (1 : ℚ)) : ∃ a, ∀ c, zmodToCircle N (a * c) = g c := by
      obtain ⟨a, ha⟩ := exists_zmodToCircle_eq N (q := g 1) (by rw [← map_nsmul]; simp)
      refine ⟨a, fun c => ?_⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
      rw [← zsmul_eq_mul', map_zsmul, ha, ← map_zsmul, zsmul_one]
    obtain ⟨a, ha⟩ := key (f.comp (AddMonoidHom.inl _ _))
    obtain ⟨b, hb⟩ := key (f.comp (AddMonoidHom.inr _ _))
    refine ⟨(a, b), DFunLike.ext _ _ fun c => ?_⟩
    change zmodToCircle N (a * c.1 + b * c.2) = f c
    rw [map_add, ha, hb, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_add]
    simp

end Characters

section General

variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsFinite g]

/-- A finite scheme over a field is discrete. -/
theorem discreteTopology_of_isFinite {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsFinite g] : DiscreteTopology Y := by
  have : DiscreteTopology (Spec (.of K)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum K))
  exact isDiscrete_univ_iff.1 (g.isDiscrete_preimage (isDiscrete_univ_iff.2 this))

/-- A field-valued point of a finite scheme over an algebraically closed field `K` comes from the
`K`-point at its image. -/
theorem eq_comp_pointOfClosedPoint {L : Type u} [Field L] (q : Spec (.of L) ⟶ Y)
    (h : IsClosed {q (IsLocalRing.closedPoint L)}) :
    q = q ≫ g ≫ pointOfClosedPoint g _ h := by
  have h1 : Y.fromSpecResidueField (q (IsLocalRing.closedPoint L)) =
      Y.fromSpecResidueField (q (IsLocalRing.closedPoint L)) ≫ g ≫ pointOfClosedPoint g _ h := by
    rw [pointOfClosedPoint, ← SpecMap_residueFieldIsoBase_inv_assoc g _ h, ← Spec.map_comp_assoc]
    simp
  have h2 := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y q
  exact h2.symm.trans ((congrArg (Spec.map _ ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g ≫ pointOfClosedPoint g _ h) h2)))

/-- A field-valued point of a finite scheme over an algebraically closed field `K` comes from any
`K`-point with the same image. -/
theorem eq_comp_section {L : Type u} [Field L] (q : Spec (.of L) ⟶ Y) (s : Spec (.of K) ⟶ Y)
    (hs : s ≫ g = 𝟙 _)
    (h : s (IsLocalRing.closedPoint K) = q (IsLocalRing.closedPoint L)) : q = q ≫ g ≫ s := by
  have := discreteTopology_of_isFinite g
  have h1 := eq_comp_pointOfClosedPoint g q (isClosed_discrete _)
  have h2 : s = pointOfClosedPoint g _ (isClosed_discrete {q (IsLocalRing.closedPoint L)}) :=
    ext_of_apply_closedPoint_eq g hs (pointOfClosedPoint_comp _ _ _)
      (h.trans (pointOfClosedPoint_apply _ _ _ _).symm)
  rwa [← h2] at h1

end General

section Points

variable {S : Scheme.{u}} {E : CommGrp (Over S)} {N : ℕ} {K : Type u} [Field K]
  {x : Spec (.of K) ⟶ S}

/-- `N` kills the points of `E` that it kills. -/
theorem torsionPoints_pow {U : Over S} (p : torsionPoints E N U) : p.1 ^ N = 1 := p.2

/-- The point of `E_N` over `x` that a point of `E` killed by `N` has as its image. -/
def torsionPoint (p : torsionPoints E N (Over.mk x)) : (torsionScheme E N ⊗ Over.mk x).left :=
  (lift (torsionScheme.point p.1 (torsionPoints_pow p)) (𝟙 _)).left (IsLocalRing.closedPoint K)

/-- The values of a character at the points of `E` killed by `N`. -/
def eval : torsionDual E N (Over.mk x) →+
    Additive (torsionPoints E N (Over.mk x)) →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun χ => AddMonoidHom.mk' (fun p => χ.1 (torsionPoint p.toMul)) fun p q =>
    χ.2.2 (Over.mk x) (𝟙 _) _ _ _ (by
      rw [torsionScheme.point_ι, torsionScheme.point_ι, torsionScheme.point_ι]
      rfl) (IsLocalRing.closedPoint K)) fun _ _ => rfl

/-- Two points agree if they do over some non-empty scheme. -/
theorem torsionPoint_congr {U : Over S} (w : U ⟶ Over.mk x) (u : U.left)
    {p q : torsionPoints E N (Over.mk x)} (h : w ≫ p.1 = w ≫ q.1) :
    torsionPoint p = torsionPoint q := by
  have hu : w.left u = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
  have h1 (p : torsionPoints E N (Over.mk x)) : torsionPoint p =
      (w ≫ lift (torsionScheme.point p.1 (torsionPoints_pow p)) (𝟙 _)).left u := by
    rw [Over.comp_left, Scheme.Hom.comp_apply, hu]
    rfl
  have h2 : w ≫ torsionScheme.point p.1 (torsionPoints_pow p) =
      w ≫ torsionScheme.point q.1 (torsionPoints_pow q) := by
    rw [← cancel_mono (torsionScheme.ι E N), Category.assoc, Category.assoc, torsionScheme.point_ι,
      torsionScheme.point_ι, h]
  rw [h1, h1, comp_lift, comp_lift, h2]

variable [IsAlgClosed K] [IsFinite (torsionScheme E N).hom]

/-- The torsion over a geometric point is finite. -/
instance : IsFinite (snd (torsionScheme E N) (Over.mk x)).left :=
  inferInstanceAs (IsFinite (pullback.snd (torsionScheme E N).hom x))

/-- A point of `E` killed by `N` is determined by its image in `E_N`. -/
theorem torsionPoint_injective : Function.Injective (torsionPoint (E := E) (N := N) (x := x)) := by
  intro p q h
  have h1 := ext_of_apply_closedPoint_eq (K := K) (snd (torsionScheme E N) (Over.mk x)).left
    (f := (lift (torsionScheme.point p.1 (torsionPoints_pow p)) (𝟙 (Over.mk x))).left)
    (g := (lift (torsionScheme.point q.1 (torsionPoints_pow q)) (𝟙 (Over.mk x))).left)
    (by rw [← Over.comp_left, lift_snd]; rfl) (by rw [← Over.comp_left, lift_snd]; rfl) h
  have h2 := congrArg (· ≫ fst _ _ ≫ torsionScheme.ι E N) (Over.OverMorphism.ext h1)
  simp only [lift_fst_assoc] at h2
  exact Subtype.ext ((torsionScheme.point_ι p.1 (torsionPoints_pow p)).symm.trans
    (h2.trans (torsionScheme.point_ι q.1 (torsionPoints_pow q))))

/-- Every point of `E_N` over `x` is a point of `E` killed by `N`. -/
theorem torsionPoint_surjective :
    Function.Surjective (torsionPoint (E := E) (N := N) (x := x)) := by
  intro y
  have := discreteTopology_of_isFinite (snd (torsionScheme E N) (Over.mk x)).left
  let s := pointOfClosedPoint (snd (torsionScheme E N) (Over.mk x)).left y (isClosed_discrete _)
  have hs : s ≫ (snd (torsionScheme E N) (Over.mk x)).left = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let t : Over.mk x ⟶ torsionScheme E N ⊗ Over.mk x := Over.homMk s (by
    rw [← Over.w (snd (torsionScheme E N) (Over.mk x)), reassoc_of% hs])
  have ht : t ≫ snd _ _ = 𝟙 _ := Over.OverMorphism.ext hs
  let p := t ≫ fst _ _ ≫ torsionScheme.ι E N
  have hp : p ^ N = 1 := by
    rw [← MonObj.comp_pow, ← MonObj.comp_pow, torsionScheme.ι_pow, MonObj.comp_one, MonObj.comp_one]
  refine ⟨⟨p, hp⟩, ?_⟩
  have : lift (torsionScheme.point p hp) (𝟙 _) = t := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, ← cancel_mono (torsionScheme.ι E N), torsionScheme.point_ι, Category.assoc]
    · rw [lift_snd, ht]
  rw [torsionPoint, this]
  exact pointOfClosedPoint_apply _ _ _ _

/-- At a point of `T` a `T`-valued point of `E_N` comes from the geometric point at its image. -/
theorem comp_eq_of_torsionPoint_eq {T : Over S} (a : T ⟶ torsionScheme E N) (v : T ⟶ Over.mk x)
    (t : T.left) (p : torsionPoints E N (Over.mk x)) (h : torsionPoint p = (lift a v).left t) :
    (Over.homMk (T.left.fromSpecResidueField t) : Over.mk (_ ≫ T.hom) ⟶ T) ≫
        a ≫ torsionScheme.ι E N =
      (Over.homMk (T.left.fromSpecResidueField t) : Over.mk (_ ≫ T.hom) ⟶ T) ≫ v ≫ p.1 := by
  let i : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ T :=
    Over.homMk (T.left.fromSpecResidueField t)
  have h1 : i ≫ lift a v = i ≫ lift a v ≫ snd _ _ ≫
      lift (torsionScheme.point p.1 (torsionPoints_pow p)) (𝟙 _) :=
    Over.OverMorphism.ext (eq_comp_section (K := K) (L := T.left.residueField t)
      (snd (torsionScheme E N) (Over.mk x)).left (T.left.fromSpecResidueField t ≫ (lift a v).left)
      (lift (torsionScheme.point p.1 (torsionPoints_pow p)) (𝟙 _)).left
      (by rw [← Over.comp_left, lift_snd]; rfl)
      (h.trans (congrArg (lift a v).left (Scheme.fromSpecResidueField_apply t _).symm)))
  have h2 := congrArg (· ≫ fst _ _ ≫ torsionScheme.ι E N) h1
  simp only [Category.assoc, lift_fst_assoc, lift_snd_assoc, torsionScheme.point_ι] at h2
  exact h2

variable (E N x) in
/-- The characters of `E_N` over a geometric point are the characters of the group of its points. -/
theorem bijective_eval :
    Function.Bijective (eval (E := E) (N := N) (x := x)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun χ hχ => ?_, fun h => ?_⟩
  · refine Subtype.ext (funext fun y => ?_)
    obtain ⟨p, rfl⟩ := torsionPoint_surjective y
    exact DFunLike.congr_fun hχ (Additive.ofMul p)
  have := discreteTopology_of_isFinite (snd (torsionScheme E N) (Over.mk x)).left
  let e := Equiv.ofBijective _ ⟨torsionPoint_injective (E := E) (N := N) (x := x),
    torsionPoint_surjective⟩
  refine ⟨⟨fun y => h (Additive.ofMul (e.symm y)), IsLocallyConstant.of_discrete _,
    fun T v a b c habc t => ?_⟩, ?_⟩
  · rw [← map_add, ← ofMul_mul]
    refine congrArg (fun p => h (Additive.ofMul p)) (e.injective ?_)
    have key (a : T ⟶ torsionScheme E N) := comp_eq_of_torsionPoint_eq a v t
      (e.symm ((lift a v).left t)) (e.apply_symm_apply _)
    refine torsionPoint_congr ((Over.homMk (T.left.fromSpecResidueField t) :
      Over.mk (_ ≫ T.hom) ⟶ T) ≫ v) (IsLocalRing.closedPoint (T.left.residueField t)) ?_
    rw [Category.assoc, ← key c, ← habc, MonObj.comp_mul, key a, key b, ← MonObj.comp_mul,
      ← MonObj.comp_mul, Category.assoc]
    rfl
  · ext p
    exact congrArg (fun p => h (Additive.ofMul p)) (e.symm_apply_apply p)

variable (E N x) in
/-- The characters of `E_N` over a geometric point correspond to the characters of the group of the
points of `E` killed by `N`, by their values at these points. -/
def evalEquiv : torsionDual E N (Over.mk x) ≃+
    (Additive (torsionPoints E N (Over.mk x)) →+ AddCircle (1 : ℚ)) :=
  AddEquiv.ofBijective _ (bijective_eval E N x)

end Points

section LevelStructure

variable {S : Scheme.{u}} {E : CommGrp (Over S)} {N : ℕ} {U : Over S}

/-- The points `a P + b Q` of `E`, for points `P` and `Q` killed by `N` and `a`, `b` modulo `N`. -/
def combinations (P Q : torsionPoints E N U) :
    ZMod N × ZMod N →+ Additive (torsionPoints E N U) :=
  have h (P : torsionPoints E N U) : zmultiplesHom _ (Additive.ofMul P) N = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow]
    exact congrArg Additive.ofMul (Subtype.ext (torsionPoints_pow P))
  (ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul P), h P⟩).coprod
    (ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul Q), h Q⟩)

/-- The point `a P + b Q`, written multiplicatively. -/
theorem combinations_apply [NeZero N] (P Q : torsionPoints E N U) (a : ZMod N × ZMod N) :
    (combinations P Q a).toMul.1 = P.1 ^ a.1.val * Q.1 ^ a.2.val := by
  have h (P : torsionPoints E N U) (h) (a : ZMod N) :
      ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul P), h⟩ a = Additive.ofMul (P ^ a.val) := by
    have := ZMod.lift_coe N ⟨zmultiplesHom _ (Additive.ofMul P), h⟩ (a.val : ℤ)
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val, zmultiplesHom_apply, natCast_zsmul,
      ← ofMul_pow] at this
  rw [combinations, AddMonoidHom.coprod_apply, h, h]
  rfl

/-- The characters of the `N`-torsion of an elliptic curve with a level structure form, over every
geometric point, a group isomorphic to `(ℤ/N)²`. -/
theorem nonempty_equiv [NeZero N] [IsFinite (torsionScheme E N).hom]
    {P Q : 𝟙_ (Over S) ⟶ E.X} (h : IsLevelStructure E N P Q) {K : Type u} [Field K] [IsAlgClosed K]
    (x : Spec (.of K) ⟶ S) : Nonempty (torsionDual E N (Over.mk x) ≃+ ZMod N × ZMod N) := by
  obtain ⟨hP, hQ, h⟩ := h
  let P' : torsionPoints E N (Over.mk x) := ⟨toUnit _ ≫ P,
    (MonObj.comp_pow _ _ _).symm.trans ((congrArg _ hP).trans (MonObj.comp_one _))⟩
  let Q' : torsionPoints E N (Over.mk x) := ⟨toUnit _ ≫ Q,
    (MonObj.comp_pow _ _ _).symm.trans ((congrArg _ hQ).trans (MonObj.comp_one _))⟩
  have hb : Function.Bijective (combinations P' Q') := by
    refine (Function.bijective_iff_existsUnique _).2 fun y => ?_
    obtain ⟨a, ha, ha'⟩ := h K x y.toMul.1 y.toMul.2
    exact ⟨a, Subtype.ext ((combinations_apply P' Q' a).trans ha), fun b hb =>
      ha' b ((combinations_apply P' Q' b).symm.trans (congrArg Subtype.val hb))⟩
  exact ⟨(evalEquiv E N x).trans
    (((AddEquiv.ofBijective _ hb).symm.addMonoidHomCongrLeft).trans
      (AddEquiv.ofBijective _ (zmodPairing_bijective N)).symm)⟩

end LevelStructure

end ComplementaryLemmas.TorsionValues

end
