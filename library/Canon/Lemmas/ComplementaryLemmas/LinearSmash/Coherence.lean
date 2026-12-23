import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Closed

/-!
# Coherence of smash products given on points

The smash product is associative and commutative, with the pentagon and the hexagon, and the sphere
is a weak unit.

## Main definitions

* `ComplementaryLemmas.LinearSmash.SmashData.assocIso`: `(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`.
* `ComplementaryLemmas.LinearSmash.SmashData.braidIso`: `x ∧ y ↦ y ∧ x`.
* `ComplementaryLemmas.LinearSmash.SmashData.unitHom`: `1 ∧ x ↦ x`.

All these hold up to fixed isometries, which move the points on both sides to the same level.
-/

universe u v w

open CategoryTheory CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U}

section Isometries

variable (e) {f g : U →ₗᵢ[ℝ] U}

theorem isometry_ext_right
    (h : ∀ a b c, f (pair e a (pair e b c)) = g (pair e a (pair e b c))) : f = g :=
  isometry_ext e fun a u => by
    obtain ⟨b, c, rfl⟩ := exists_pair e u
    exact h a b c

theorem isometry_ext_left
    (h : ∀ a b c, f (pair e (pair e a b) c) = g (pair e (pair e a b) c)) : f = g :=
  isometry_ext e fun u c => by
    obtain ⟨a, b, rfl⟩ := exists_pair e u
    exact h a b c

theorem twist_mul_twist : twist e * twist e = 1 := isometry_ext e fun a b => by
  simp only [LinearIsometry.coe_mul, Function.comp_apply, twist_pair, LinearIsometry.coe_one, id]

theorem reassoc_mul_reassocInv : reassoc e * reassocInv e = 1 := isometry_ext_left e fun a b c => by
  simp only [LinearIsometry.coe_mul, Function.comp_apply, reassocInv_pair, reassoc_pair,
    LinearIsometry.coe_one, id]

theorem reassocInv_mul_reassoc : reassocInv e * reassoc e = 1 :=
  isometry_ext_right e fun a b c => by
  simp only [LinearIsometry.coe_mul, Function.comp_apply, reassocInv_pair, reassoc_pair,
    LinearIsometry.coe_one, id]

theorem reassoc_mul_sum (h k l : U →ₗᵢ[ℝ] U) :
    reassoc e * sum e h (sum e k l) = sum e (sum e h k) l * reassoc e :=
  isometry_ext_right e fun a b c => by
    simp only [LinearIsometry.coe_mul, Function.comp_apply, sum_pair, reassoc_pair]

theorem pentagon_isometry :
    sum e (reassoc e) 1 * (reassoc e * sum e 1 (reassoc e)) = reassoc e * reassoc e :=
  isometry_ext_right e fun a b u => by
    obtain ⟨c, d, rfl⟩ := exists_pair e u
    simp only [LinearIsometry.coe_mul, Function.comp_apply, sum_pair, reassoc_pair,
      LinearIsometry.coe_one, id]

theorem hexagon_isometry : reassoc e * (twist e * reassoc e) =
    sum e (twist e) 1 * (reassoc e * sum e 1 (twist e)) :=
  isometry_ext_right e fun a b c => by
    simp only [LinearIsometry.coe_mul, Function.comp_apply, sum_pair, reassoc_pair, twist_pair,
      LinearIsometry.coe_one, id]

theorem reassoc_mul_inr : reassoc e * inr e = sum e (inr e) 1 := isometry_ext e fun a b => by
  simp only [LinearIsometry.coe_mul, Function.comp_apply, sum_pair, inr_apply, reassoc_pair,
    LinearIsometry.coe_one, id]

theorem sum_mul_inr (h k : U →ₗᵢ[ℝ] U) : sum e h k * inr e = inr e * k :=
  LinearIsometry.ext fun b => by
    simp only [LinearIsometry.coe_mul, Function.comp_apply, inr_apply, sum_pair, map_zero]

end Isometries

variable {𝒜 : Type v} [Category.{w} 𝒜] {pts : 𝒜 ⥤ PointSystem U}

namespace SmashData

variable (S : SmashData e pts) (M N P Q : 𝒜)

section Braid

/-- The map `x ∧ y ↦ y ∧ x`. -/
def braidHom : S.tensor M N ⟶ S.tensor N M := S.lift S.isBilinear_tmul.swap

variable {M N}

@[simp]
theorem ap_braidHom (x : (pts.obj M).Point) (y : (pts.obj N).Point) :
    ap pts (S.braidHom M N) (S.tmul x y) = (pts.obj _).act (twist e) (S.tmul y x) :=
  S.ap_lift _ x y

variable (M N)

theorem braidHom_braidHom : S.braidHom M N ≫ S.braidHom N M = 𝟙 _ := S.hom_ext fun x y => by
  rw [ap_comp, ap_braidHom, ap_act, ap_braidHom, ← (pts.obj _).act_mul, twist_mul_twist,
    (pts.obj _).act_one, ap_id]

variable {M N} in
theorem tensorMap_braidHom {M' N' : 𝒜} (f : M ⟶ M') (g : N ⟶ N') :
    S.tensorMap f g ≫ S.braidHom M' N' = S.braidHom M N ≫ S.tensorMap g f := S.hom_ext fun x y => by
  rw [ap_comp, ap_comp, ap_tensorMap, ap_braidHom, ap_braidHom, ap_act, ap_tensorMap]

/-- The isomorphism `x ∧ y ↦ y ∧ x`. -/
@[simps]
def braidIso : S.tensor M N ≅ S.tensor N M :=
  ⟨S.braidHom M N, S.braidHom N M, S.braidHom_braidHom M N, S.braidHom_braidHom N M⟩

end Braid

variable [pts.Full] [pts.Faithful]

section Assoc

variable {M N P}

omit [pts.Full] [pts.Faithful] in
theorem isTrilinear_tmul : IsTrilinear (e := e) fun (x : (pts.obj M).Point) (y : (pts.obj N).Point)
    (z : (pts.obj P).Point) => (pts.obj _).act (reassoc e) (S.tmul x (S.tmul y z)) where
  level x y z := by
    rw [(pts.obj _).level_act, S.isBilinear_tmul.level, S.isBilinear_tmul.level,
      mapIsometry_reassoc]
  push V W X a b c x y z := by
    rw [S.isBilinear_tmul.push, S.isBilinear_tmul.push, (pts.obj _).act_push, mapIsometry_reassoc,
      reassoc_pair]
  act h k l x y z := by
    rw [S.isBilinear_tmul.act, S.isBilinear_tmul.act, ← (pts.obj _).act_mul, reassoc_mul_sum,
      (pts.obj _).act_mul]
  isFamily hx hy hz :=
    (pts.obj _).isFamily_act _ (S.isBilinear_tmul.isFamily hx (S.isBilinear_tmul.isFamily hy hz))

variable (M N P)

/-- The map `(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`. -/
def assocHom : S.tensor (S.tensor M N) P ⟶ S.tensor M (S.tensor N P) :=
  S.lift₃ S.isTrilinear_tmul

variable {M N P}

@[simp]
theorem ap_assocHom (x : (pts.obj M).Point) (y : (pts.obj N).Point) (z : (pts.obj P).Point) :
    ap pts (S.assocHom M N P) (S.tmul (S.tmul x y) z) =
      (pts.obj _).act (reassoc e) (S.tmul x (S.tmul y z)) :=
  S.ap_lift₃ _ x y z

theorem tensorMap_assocHom {M' N' P' : 𝒜} (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    S.tensorMap (S.tensorMap f g) h ≫ S.assocHom M' N' P' =
      S.assocHom M N P ≫ S.tensorMap f (S.tensorMap g h) := S.hom_ext₃ fun x y z => by
  simp only [ap_comp, ap_tensorMap, ap_assocHom, ap_act]

variable (M N P)

/-- The map `x ∧ (y ∧ z) ↦ (x ∧ y) ∧ z`. -/
def assocInv : S.tensor M (S.tensor N P) ⟶ S.tensor (S.tensor M N) P :=
  S.braidHom M (S.tensor N P) ≫ S.tensorMap (S.braidHom N P) (𝟙 M) ≫ S.assocHom P N M ≫
    S.braidHom P (S.tensor N M) ≫ S.tensorMap (S.braidHom N M) (𝟙 P)

variable {M N P}

@[simp]
theorem ap_assocInv (x : (pts.obj M).Point) (y : (pts.obj N).Point) (z : (pts.obj P).Point) :
    ap pts (S.assocInv M N P) (S.tmul x (S.tmul y z)) =
      (pts.obj _).act (reassocInv e) (S.tmul (S.tmul x y) z) := by
  simp only [assocInv, ap_comp, ap_braidHom, ap_act, ap_tensorMap, ap_id,
    S.isBilinear_tmul.act_left, ap_assocHom, reassocInv, (pts.obj _).act_mul]

/-- Maps out of `M ∧ (N ∧ P)` that agree on the points `x ∧ (y ∧ z)` are equal. -/
theorem hom_ext_right {φ ψ : S.tensor M (S.tensor N P) ⟶ Q}
    (h : ∀ x y z, ap pts φ (S.tmul x (S.tmul y z)) = ap pts ψ (S.tmul x (S.tmul y z))) :
    φ = ψ := by
  refine (cancel_epi (S.braidIso (S.tensor N P) M).hom).1 (S.hom_ext₃ fun y z x => ?_)
  rw [ap_comp, ap_comp, braidIso_hom, ap_braidHom, ap_act, ap_act, h]

variable (M N P)

/-- The isomorphism `(x ∧ y) ∧ z ↦ x ∧ (y ∧ z)`. -/
@[simps]
def assocIso : S.tensor (S.tensor M N) P ≅ S.tensor M (S.tensor N P) where
  hom := S.assocHom M N P
  inv := S.assocInv M N P
  hom_inv_id := S.hom_ext₃ fun x y z => by
    rw [ap_comp, ap_assocHom, ap_act, ap_assocInv, ← (pts.obj _).act_mul, reassoc_mul_reassocInv,
      (pts.obj _).act_one, ap_id]
  inv_hom_id := S.hom_ext_right _ fun x y z => by
    rw [ap_comp, ap_assocInv, ap_act, ap_assocHom, ← (pts.obj _).act_mul, reassocInv_mul_reassoc,
      (pts.obj _).act_one, ap_id]

theorem pentagon : S.tensorMap (S.assocHom M N P) (𝟙 Q) ≫ S.assocHom M (S.tensor N P) Q ≫
      S.tensorMap (𝟙 M) (S.assocHom N P Q) =
    S.assocHom (S.tensor M N) P Q ≫ S.assocHom M N (S.tensor P Q) := S.hom_ext₄ fun x y z w => by
  simp only [ap_comp, ap_tensorMap, ap_assocHom, ap_id, S.isBilinear_tmul.act_left, ap_act,
    S.isBilinear_tmul.act_right, ← (pts.obj _).act_mul, pentagon_isometry]

theorem hexagon : S.assocHom M N P ≫ S.braidHom M (S.tensor N P) ≫ S.assocHom N P M =
    S.tensorMap (S.braidHom M N) (𝟙 P) ≫ S.assocHom N M P ≫ S.tensorMap (𝟙 N) (S.braidHom M P) :=
  S.hom_ext₃ fun x y z => by
    simp only [ap_comp, ap_tensorMap, ap_assocHom, ap_id, S.isBilinear_tmul.act_left, ap_act,
      S.isBilinear_tmul.act_right, ap_braidHom, ← (pts.obj _).act_mul, hexagon_isometry]

end Assoc

section Unit

omit [pts.Full] [pts.Faithful] in
/-- The functions `x ↦ i x`, for the isometry `i` that is the inclusion of the second summand. -/
theorem isSemilinear_inr {X Y : PointSystem U} (f : X ⟶ Y) :
    IsSemilinear e zeroLevel fun x => Y.act (inr e) (f.toFun x) where
  level x := by rw [Y.level_act, f.level_toFun, mapIsometry_inr]
  push W c x := by rw [f.toFun_push, Y.act_push, mapIsometry_inr, inr_apply]
  act k x := by rw [f.toFun_act, ← Y.act_mul, ← Y.act_mul, sum_mul_inr]
  isFamily hx := Y.isFamily_act _ (f.isFamily hx)

variable {M P}

omit [pts.Full] [pts.Faithful] in
/-- Maps out of the sphere that agree on `1` are equal. -/
theorem sphere_ext {φ ψ : S.sphere ⟶ P} (h : ap pts φ S.one = ap pts ψ S.one) : φ = ψ :=
  (S.existsUnique_hom_sphere (((pts.map ψ).level_toFun _).trans S.level_one) fun k => by
    rw [← (pts.map ψ).toFun_act, S.act_one]).unique h rfl

/-- Maps out of `S ∧ M` that agree on the points `1 ∧ x` are equal. -/
theorem sphere_tensor_ext {φ ψ : S.tensor S.sphere M ⟶ P}
    (h : ∀ x, ap pts φ (S.tmul S.one x) = ap pts ψ (S.tmul S.one x)) : φ = ψ :=
  S.homEquiv.injective (S.sphere_ext (S.eval_injective (by
    rw [eval_homEquiv, eval_homEquiv, funext h])))

variable (M)

theorem exists_unitHom : ∃ φ : S.tensor S.sphere M ⟶ M, ∀ x,
    ap pts φ (S.tmul S.one x) = (pts.obj M).act (inr e) x := by
  obtain ⟨p, hp⟩ := S.exists_eval_eq (N := M) (P := M) (isSemilinear_inr (𝟙 (pts.obj M)))
  have hev := S.isBilinear_eval (N := M) (P := M)
  obtain ⟨y₀⟩ := (pts.obj M).nonempty
  obtain ⟨φ, hφ, -⟩ := S.existsUnique_hom_sphere (p := p)
    ((sumLevel_inj e).1 ((hev.level p y₀).symm.trans ((congrArg _ (congrFun hp y₀)).trans
      ((isSemilinear_inr (𝟙 (pts.obj M))).level y₀)))).1
    fun k => S.eval_injective (funext fun x => by
      rw [hev.act_left, hp, ← (pts.obj M).act_mul, sum_mul_inr, mul_one])
  change ap pts φ S.one = p at hφ
  refine ⟨S.homEquiv.symm φ, fun x => ?_⟩
  have h := congrFun (S.eval_homEquiv (S.homEquiv.symm φ) S.one) x
  rw [Equiv.apply_symm_apply, hφ, hp] at h
  exact h.symm

/-- The map `1 ∧ x ↦ x`. -/
def unitHom : S.tensor S.sphere M ⟶ M := (S.exists_unitHom M).choose

variable {M}

@[simp]
theorem ap_unitHom (x : (pts.obj M).Point) :
    ap pts (S.unitHom M) (S.tmul S.one x) = (pts.obj M).act (inr e) x :=
  (S.exists_unitHom M).choose_spec x

theorem unitHom_naturality (f : M ⟶ P) :
    S.tensorMap (𝟙 S.sphere) f ≫ S.unitHom P = S.unitHom M ≫ f := S.sphere_tensor_ext fun x => by
  rw [ap_comp, ap_comp, ap_tensorMap, ap_id, ap_unitHom, ap_unitHom, ap_act]

variable (M)

theorem assocHom_unitHom : S.assocHom S.sphere M N ≫ S.unitHom (S.tensor M N) =
    S.tensorMap (S.unitHom M) (𝟙 N) :=
  S.homEquiv.injective (S.sphere_tensor_ext fun x => S.eval_injective (by
    rw [eval_homEquiv, eval_homEquiv]
    funext y
    rw [ap_comp, ap_assocHom, ap_act, ap_unitHom, ap_tensorMap, ap_unitHom, ap_id,
      S.isBilinear_tmul.act_left, ← (pts.obj _).act_mul, reassoc_mul_inr]))

theorem isIso_unitHom_sphere : IsIso (S.unitHom S.sphere) := by
  obtain ⟨ψ, hψ, -⟩ := S.existsUnique_hom_sphere (p := S.tmul S.one S.one)
    (by rw [S.isBilinear_tmul.level, S.level_one, ← mapIsometry_inr]
        exact Subtype.ext (Submodule.map_bot _)) S.act_tmul_one
  change ap pts ψ S.one = S.tmul S.one S.one at hψ
  refine ⟨ψ, S.sphere_tensor_ext fun x => ?_, S.sphere_ext ?_⟩
  · rw [ap_comp, ap_unitHom, ap_act, ap_id]
    refine congrFun (S.semilinear_ext (isSemilinear_inr (pts.map ψ))
      (S.level_one ▸ S.isBilinear_tmul.isSemilinear S.one) ?_) x
    exact (congrArg _ hψ).trans (S.act_tmul_one _)
  · rw [ap_comp, hψ, ap_unitHom, S.act_one, ap_id]

end Unit

end SmashData

end ComplementaryLemmas.LinearSmash
