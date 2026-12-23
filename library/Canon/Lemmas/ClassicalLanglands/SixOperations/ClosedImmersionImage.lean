import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeSections

/-!
# Direct images of a tensor product on a chart

Let `g : Z ⟶ W` be a morphism, `S` and `R` sheaves of rings on `Z` under the functions of `W` and of
`Z`, and `W'` an affine open of `W` with affine preimage, for example one in which an immersion `g`
is closed. Let `T` be an `(S, R)`-bimodule with a frame from the right over the preimage of `W'`,
localizing there for the left action of the functions of `W`, as the transfer bimodule of an
immersion has. If `L` is an `R`-module quasi-coherent over `O_Z`, the direct image of `T ⊗ L` is
localizing on `W'`: in coordinates, a section over `D(f)` of `L` is a section over the chart divided
by a power of `f`, and left multiplication by powers of `f` clears this denominator in `T`.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsLeftLocalizingOn`: the hypothesis on `T`.
* `ClassicalLanglands.RelativeBimodule.isLocalizingOn_pushforward_sheafTensor`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Z W : Scheme.{u}} (g : Z ⟶ W)
  {S R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (θ : W.ringCatSheaf ⟶ ((Opens.map g.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology Z)).obj S)

/-- A function on `W'` as a scalar on its preimage. -/
abbrev leftScalar {W' : W.Opens} : Γ(W, W') →+* S.obj.obj (op (g ⁻¹ᵁ W')) :=
  (θ.hom.app (op W')).hom

lemma map_leftScalar {W' W'' : W.Opens} (h : W'' ≤ W') (f : Γ(W, W')) :
    (S.obj.map (homOfLE (g.preimage_mono h)).op).hom (leftScalar g θ f) =
      leftScalar g θ (W.presheaf.map (homOfLE h).op f) :=
  (NatTrans.naturality_apply θ.hom (homOfLE h).op f).symm

variable (T : RelativeBimodule (𝟙 Z.toTopCat) S.obj R.obj)

/-- Restriction is semilinear for the functions of `W`. -/
lemma restrict_leftScalar_smul (M : PresheafOfModules.{u} R.obj) {W' W'' : W.Opens} (h : W'' ≤ W')
    (f : Γ(W, W')) (n : ℕ) (y : T.TensorObj M (g ⁻¹ᵁ W')) :
    T.restrict (homOfLE (g.preimage_mono h)) (leftScalar g θ f ^ n • y) =
      leftScalar g θ (W.presheaf.map (homOfLE h).op f) ^ n •
        T.restrict (homOfLE (g.preimage_mono h)) y := by
  rw [LinearMap.map_smulₛₗ]
  exact congrArg (· • T.restrict (homOfLE (g.preimage_mono h)) y)
    ((map_pow _ _ n).trans (congrArg (· ^ n) (map_leftScalar g θ h f)))

/-- For the left action of the functions of `W`, sections of `T` over the preimage of each `D(f)`
are those over the preimage of `W'` with `f` inverted. -/
structure IsLeftLocalizingOn (W' : W.Opens) : Prop where
  exists_lift (f : Γ(W, W')) (t : T.carrier.obj (op (g ⁻¹ᵁ W.basicOpen f))) :
    ∃ (n : ℕ) (t' : T.carrier.obj (op (g ⁻¹ᵁ W'))),
      T.res (homOfLE (g.preimage_mono (W.basicOpen_le f))) t' =
        leftScalar g θ (W.presheaf.map (homOfLE (W.basicOpen_le f)).op f) ^ n • t
  exists_torsion (f : Γ(W, W')) (t : T.carrier.obj (op (g ⁻¹ᵁ W'))) :
    T.res (homOfLE (g.preimage_mono (W.basicOpen_le f))) t = 0 →
      ∃ n : ℕ, leftScalar g θ f ^ n • t = 0

variable {g θ T} (c : Z.ringCatSheaf ⟶ R) (L : SheafOfModules.{u} R)
  [hL : ((toModules c).obj L).IsQuasicoherent]

/-- A function as a scalar in `R`. -/
abbrev rightScalar {U : Z.Opens} : Γ(Z, U) →+* R.obj.obj (op U) :=
  (c.hom.app (op U)).hom

omit hL in
lemma map_rightScalar {U U' : Z.Opens} (h : U' ≤ U) (r : Γ(Z, U)) :
    (R.obj.map (homOfLE h).op).hom (rightScalar c r) =
      rightScalar c (Z.presheaf.map (homOfLE h).op r) :=
  (NatTrans.naturality_apply c.hom (homOfLE h).op r).symm

include hL in
/-- A section over a basic open of an affine open is a fraction. -/
lemma exists_eq_rightScalar_smul {V U' : Z.Opens} (hV : IsAffineOpen V) (f : Γ(Z, V))
    (hU' : U' = Z.basicOpen f) (i : U' ⟶ V) (m : L.val.obj (op U')) :
    ∃ (v : Γ(Z, U')) (m' : L.val.obj (op V)),
      m = rightScalar c v • resSection L.val (nhdsMap i (selfNhds V)) m' := by
  subst hU'
  obtain ⟨n, m', hm'⟩ :=
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (toModules c).obj L) hV).exists_lift f m
  have hunit : IsUnit (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op f ^ n) :=
    (RingedSpace.isUnit_res_basicOpen Z.toLocallyRingedSpace.toRingedSpace f).pow n
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  have h : resSection L.val (nhdsMap i (selfNhds V)) m' =
      rightScalar c (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op f ^ n) • m := hm'
  refine ⟨u, m', ?_⟩
  rw [h, smul_smul]
  exact (((congrArg (· • m) (map_mul (rightScalar c) u _).symm).trans
    (congrArg (fun r ↦ rightScalar c r • m) hu)).trans
    ((congrArg (· • m) (map_one _)).trans (one_smul _ m))).symm

include hL in
/-- A section vanishing on a basic open is killed by a function invertible there. -/
lemma exists_smul_eq_zero {V U' : Z.Opens} (hV : IsAffineOpen V) (f : Γ(Z, V))
    (hU' : U' = Z.basicOpen f) (i : U' ⟶ V) (m : L.val.obj (op V))
    (hm : resSection L.val (nhdsMap i (selfNhds V)) m = 0) :
    ∃ (r : Γ(Z, V)) (v : Γ(Z, U')), rightScalar c r • m = 0 ∧
      v * Z.presheaf.map i.op r = 1 := by
  subst hU'
  obtain ⟨n, hn⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen
    (M := (toModules c).obj L) hV).exists_torsion f m hm
  have hunit : IsUnit (Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op f ^ n) :=
    (RingedSpace.isUnit_res_basicOpen Z.toLocallyRingedSpace.toRingedSpace f).pow n
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  exact ⟨f ^ n, u, hn, by rw [map_pow]; exact hu⟩

variable {W' : W.Opens} (hW : IsAffineOpen (g ⁻¹ᵁ W')) {ι : Type u}
  {e : ι → T.carrier.obj (op (g ⁻¹ᵁ W'))} (he : T.IsFreeBelow e)
  (hT : T.IsLeftLocalizingOn g θ W')

omit hL in
include hT in
/-- Left multiplication by powers of `f` clears the denominators on the right of `t ⊗ m`. -/
lemma exists_restrict_tmul_eq_smul (f : Γ(W, W')) {i : g ⁻¹ᵁ W.basicOpen f ⟶ g ⁻¹ᵁ W'}
    (t : T.carrier.obj (op (g ⁻¹ᵁ W.basicOpen f))) (r : R.obj.obj (op (g ⁻¹ᵁ W.basicOpen f)))
    (m : L.val.obj (op (g ⁻¹ᵁ W'))) :
    ∃ (n : ℕ) (y : T.TensorObj L.val (g ⁻¹ᵁ W')), T.restrict i y =
      leftScalar g θ (W.presheaf.map (homOfLE (W.basicOpen_le f)).op f) ^ n •
        T.tmul (selfNhds _) t (r • resSection L.val (nhdsMap i (selfNhds _)) m) := by
  obtain ⟨n, t', ht'⟩ := hT.exists_lift f (T.act (selfNhds _).2 (MulOpposite.op r) t)
  refine ⟨n, T.tmul (selfNhds _) t' m, ?_⟩
  rw [restrict_tmul, ← act_tmul, smul_tmul]
  exact (T.tmul_map (nhdsMap i (selfNhds _)) (V' := selfNhds _) i _ m).symm.trans
    (congrArg (fun t ↦ T.tmul (selfNhds _) t _) ht')

include hL hW he hT

omit he in
/-- A power of `f` kills `t ⊗ m` if `m` vanishes on the preimage of `D(f)`. -/
lemma exists_smul_tmul_eq_zero (f : Γ(W, W')) {i : g ⁻¹ᵁ W.basicOpen f ⟶ g ⁻¹ᵁ W'}
    (t : T.carrier.obj (op (g ⁻¹ᵁ W'))) (m : L.val.obj (op (g ⁻¹ᵁ W')))
    (hm : resSection L.val (nhdsMap i (selfNhds _)) m = 0) :
    ∃ n : ℕ, leftScalar g θ f ^ n • T.tmul (selfNhds _) t m = 0 := by
  obtain rfl : i = homOfLE (g.preimage_mono (W.basicOpen_le f)) := Subsingleton.elim _ _
  obtain ⟨r, v, hr, hv⟩ := exists_smul_eq_zero c L hW (g.app W' f)
    (Scheme.preimage_basicOpen g f) (homOfLE (g.preimage_mono (W.basicOpen_le f))) m hm
  obtain ⟨n, t', ht'⟩ := hT.exists_lift f
    (T.act (selfNhds _).2 (MulOpposite.op (rightScalar c v)) 
      (T.res (homOfLE (g.preimage_mono (W.basicOpen_le f))) t))
  obtain ⟨k, hk⟩ := hT.exists_torsion f
    (T.act (selfNhds _).2 (MulOpposite.op (rightScalar c r)) t' - leftScalar g θ f ^ n • t) (by
      rw [map_sub, res_smul, map_pow, map_leftScalar, sub_eq_zero, res_act, ← T.act_map_right
        (homOfLE (g.preimage_mono (W.basicOpen_le f)))
        (selfNhds _).2, ht', LinearMap.map_smul, ← Module.End.mul_apply, ← map_mul,
        ← MulOpposite.op_mul, map_rightScalar, ← map_mul, hv, map_one, MulOpposite.op_one,
        map_one, Module.End.one_apply])
  refine ⟨k + n, ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add, ← LinearMap.map_smul] at hk
  rw [smul_tmul, ← hk, act_tmul, hr]
  exact (T.selfTmul L.val _).map_zero

/-- A power of `f` times a combination over the preimage of `D(f)` extends. -/
lemma exists_restrict_eq_smul (f : Γ(W, W'))
    (x : T.TensorObj L.val (g ⁻¹ᵁ W.basicOpen f)) :
    ∃ (n : ℕ) (y : T.TensorObj L.val (g ⁻¹ᵁ W')),
      T.restrict (homOfLE (g.preimage_mono (W.basicOpen_le f))) y =
        leftScalar g θ (W.presheaf.map (homOfLE (W.basicOpen_le f)).op f) ^ n • x := by
  let i : g ⁻¹ᵁ W.basicOpen f ⟶ g ⁻¹ᵁ W' := homOfLE (g.preimage_mono (W.basicOpen_le f))
  obtain ⟨d, rfl⟩ := (he.bijective_scatter L.val i).2 x
  induction d using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp only [map_zero, smul_zero]⟩
  | add p q hp hq =>
    obtain ⟨np, yp, hyp⟩ := hp
    obtain ⟨nq, yq, hyq⟩ := hq
    refine ⟨np + nq, leftScalar g θ f ^ nq • yp + leftScalar g θ f ^ np • yq, ?_⟩
    refine (map_add (T.restrict i) _ _).trans ?_
    rw [restrict_leftScalar_smul, restrict_leftScalar_smul, hyp, hyq, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm nq, map_add, smul_add]
  | single a m =>
    obtain ⟨v, m', rfl⟩ := exists_eq_rightScalar_smul c L hW (g.app W' f)
      (Scheme.preimage_basicOpen g f) i m
    rw [scatter_single]
    exact exists_restrict_tmul_eq_smul L hT f _ _ m'

/-- A combination vanishing on the preimage of `D(f)` is killed by a power of `f`. -/
lemma exists_smul_eq_zero_of_restrict_eq_zero (f : Γ(W, W')) (x : T.TensorObj L.val (g ⁻¹ᵁ W'))
    (hx : T.restrict (homOfLE (g.preimage_mono (W.basicOpen_le f))) x = 0) :
    ∃ n : ℕ, leftScalar g θ f ^ n • x = 0 := by
  classical
  obtain ⟨d, rfl⟩ := (he.bijective_scatter L.val (𝟙 _)).2 x
  have hd := he.resSection_eq_zero L (𝟙 _) _ d hx
  rw [← d.sum_single, map_finsuppSum, Finsupp.sum]
  refine Finset.induction_on d.support ⟨0, by simp⟩ fun a A ha hA ↦ ?_
  obtain ⟨p, hp⟩ := hA
  obtain ⟨q, hq⟩ := exists_smul_tmul_eq_zero c L hW hT f (e a) (d a) (hd a)
  refine ⟨p + q, ?_⟩
  rw [Finset.sum_insert ha, smul_add, scatter_single, res_id]
  nth_rw 1 [pow_add]
  rw [mul_smul, hq, smul_zero, zero_add, add_comm p, pow_add, mul_smul, hp, smul_zero]

/-- On a chart the direct image of `T ⊗ L` is localizing. -/
theorem isLocalizingOn_pushforward_sheafTensor :
    Scheme.Modules.IsLocalizingOn
      ((SheafOfModules.pushforward.{u} θ).obj (T.sheafTensorOnSheaves.obj L)) W' := by
  refine ⟨fun f s ↦ ?_, fun f s hs ↦ ?_⟩
  all_goals
    let i : g ⁻¹ᵁ W.basicOpen f ⟶ g ⁻¹ᵁ W' := homOfLE (g.preimage_mono (W.basicOpen_le f))
  · obtain ⟨x, hx⟩ := (he.bijective_tensorSection L
      (Scheme.preimage_basicOpen g f ▸ (hW.basicOpen (g.app W' f)).isCompact) i).2 s
    obtain ⟨n, y, hy⟩ := exists_restrict_eq_smul c L hW he hT f x
    refine ⟨n, T.tensorSection L _ y, ?_⟩
    refine (T.map_tensorSection L i y).trans ?_
    rw [hy, map_smul]
    refine (congrArg
      (leftScalar g θ (W.presheaf.map (homOfLE (W.basicOpen_le f)).op f) ^ n • ·) hx).trans ?_
    exact congrArg (fun r ↦ r • (show (T.sheafTensorOnSheaves.obj L).val.obj _ from s))
      (map_pow (leftScalar g θ) _ n).symm
  · obtain ⟨x, rfl⟩ := (he.bijective_tensorSection L hW.isCompact (𝟙 _)).2 s
    obtain ⟨n, hn⟩ := exists_smul_eq_zero_of_restrict_eq_zero c L hW he hT f x
      (he.injective_tensorSection L i
        (((T.map_tensorSection L i x).symm.trans hs).trans (map_zero _).symm))
    refine ⟨n, ?_⟩
    refine (congrArg (fun r ↦ r • T.tensorSection L _ x) (map_pow (leftScalar g θ) f n)).trans ?_
    rw [← map_smul, hn, map_zero]
    rfl

end ClassicalLanglands.RelativeBimodule
