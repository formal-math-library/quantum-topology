import Canon.Lemmas.ComplementaryLemmas.LinearSmash.PointSystem

/-!
# Smash products given on points are closed

Maps `M ∧ N → P` are bilinear maps and maps `M → F(N, P)`.

## Main definitions

* `ComplementaryLemmas.LinearSmash.SmashData.lift`: the map out of `M ∧ N` of a bilinear map.
* `ComplementaryLemmas.LinearSmash.SmashData.curry`: the map `M → F(N, P)` of a bilinear map.
* `ComplementaryLemmas.LinearSmash.SmashData.lift₃`: the map out of `(M ∧ N) ∧ P` of a trilinear map.
-/

universe u v w

open CategoryTheory CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U}

namespace IsBilinear

variable {M N P : PointSystem U} {b : M.Point → N.Point → P.Point} (hb : IsBilinear e b)
include hb

theorem push_left (V : Level U) (a : U) (x : M.Point) (y : N.Point) :
    b (M.push V a x) y = P.push (sumLevel e V (N.level y)) (pair e a 0) (b x y) := by
  conv_lhs => rw [← N.push_self y, hb.push]

theorem push_right (W : Level U) (c : U) (x : M.Point) (y : N.Point) :
    b x (N.push W c y) = P.push (sumLevel e (M.level x) W) (pair e 0 c) (b x y) := by
  conv_lhs => rw [← M.push_self x, hb.push]

theorem act_left (h : U →ₗᵢ[ℝ] U) (x : M.Point) (y : N.Point) :
    b (M.act h x) y = P.act (sum e h 1) (b x y) := by
  conv_lhs => rw [← N.act_one y, hb.act]

theorem act_right (k : U →ₗᵢ[ℝ] U) (x : M.Point) (y : N.Point) :
    b x (N.act k y) = P.act (sum e 1 k) (b x y) := by
  conv_lhs => rw [← M.act_one x, hb.act]

theorem isSemilinear (x : M.Point) : IsSemilinear e (M.level x) (b x) where
  level := hb.level x
  push W c y := hb.push_right W c x y
  act k y := hb.act_right k x y
  isFamily hy := hb.isFamily (M.isFamily_const x) hy

/-- A bilinear map with its variables exchanged. -/
theorem swap : IsBilinear e fun y x => P.act (twist e) (b x y) where
  level y x := by rw [P.level_act, hb.level, mapIsometry_twist]
  push V W a c y x := by rw [hb.push, P.act_push, mapIsometry_twist, twist_pair]
  act h k y x := by
    rw [hb.act, ← P.act_mul, ← P.act_mul]
    congr 1
    exact isometry_ext e fun a c => by
      simp only [LinearIsometry.coe_mul, Function.comp_apply, sum_pair, twist_pair]
  isFamily hy hx := P.isFamily_act _ (hb.isFamily hx hy)

/-- A bilinear map followed and preceded by maps of point systems. -/
theorem comp {M' N' P' : PointSystem U} (f : M' ⟶ M) (g : N' ⟶ N) (h : P ⟶ P') :
    IsBilinear e fun x y => h.toFun (b (f.toFun x) (g.toFun y)) where
  level x y := by rw [h.level_toFun, hb.level, f.level_toFun, g.level_toFun]
  push V W a c x y := by rw [f.toFun_push, g.toFun_push, hb.push, h.toFun_push]
  act k l x y := by rw [f.toFun_act, g.toFun_act, hb.act, h.toFun_act]
  isFamily hx hy := h.isFamily (hb.isFamily (f.isFamily hx) (g.isFamily hy))

end IsBilinear

/-- Bilinear maps `M × N → P` are maps from `M` to the point system of the semilinear functions. -/
theorem exists_pointHom {M N P F : PointSystem U} {ev : F.Point → N.Point → P.Point}
    (hev : IsBilinear e ev) (hinj : Function.Injective ev)
    (hex : ∀ V f, IsSemilinear e V f → ∃ x, ev x = f)
    (hfam : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : K → F.Point),
      (∀ {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L] (y : L → N.Point),
        N.IsFamily y → P.IsFamily fun p : K × L => ev (f p.1) (y p.2)) → F.IsFamily f)
    {b : M.Point → N.Point → P.Point} (hb : IsBilinear e b) :
    ∃ φ : M ⟶ F, ∀ x, ev (φ.toFun x) = b x := by
  choose f hf using fun x => hex _ _ (hb.isSemilinear x)
  obtain ⟨y₀⟩ := N.nonempty
  exact ⟨{ toFun := f
           level_toFun := fun x => ((sumLevel_inj e).1 ((hev.level (f x) y₀).symm.trans
             ((congrArg _ (congrFun (hf x) y₀)).trans (hb.level x y₀)))).1
           toFun_push := fun W a x => hinj ((hf _).trans (funext fun y => by
             rw [hev.push_left, hf, hb.push_left]))
           toFun_act := fun k x => hinj ((hf _).trans (funext fun y => by
             rw [hev.act_left, hf, hb.act_left]))
           isFamily := fun {K} _ _ _ x hx => hfam _ fun {L} _ _ _ y hy => by
             simp only [hf]
             exact hb.isFamily (M.isFamily_comp hx continuous_fst)
               (N.isFamily_comp hy continuous_snd) }, hf⟩

/-- The functions of three points that are linear in each: the maps out of `(M ∧ N) ∧ P`. -/
structure IsTrilinear {M N P Q : PointSystem U}
    (t : M.Point → N.Point → P.Point → Q.Point) : Prop where
  level : ∀ x y z,
    Q.level (t x y z) = sumLevel e (sumLevel e (M.level x) (N.level y)) (P.level z)
  push : ∀ V W X a b c x y z, t (M.push V a x) (N.push W b y) (P.push X c z) =
    Q.push (sumLevel e (sumLevel e V W) X) (pair e (pair e a b) c) (t x y z)
  act : ∀ h k l x y z,
    t (M.act h x) (N.act k y) (P.act l z) = Q.act (sum e (sum e h k) l) (t x y z)
  isFamily : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {x : K → M.Point}
    {y : K → N.Point} {z : K → P.Point}, M.IsFamily x → N.IsFamily y → P.IsFamily z →
      Q.IsFamily fun l => t (x l) (y l) (z l)

variable {𝒜 : Type v} [Category.{w} 𝒜] {pts : 𝒜 ⥤ PointSystem U}

variable (pts) in
/-- The value of a map at a point. -/
def ap {M N : 𝒜} (φ : M ⟶ N) (x : (pts.obj M).Point) : (pts.obj N).Point := (pts.map φ).toFun x

section Ap

variable {M N P : 𝒜}

@[simp]
theorem ap_id (x : (pts.obj M).Point) : ap pts (𝟙 M) x = x :=
  congrArg (fun f : pts.obj M ⟶ pts.obj M => f.toFun x) (pts.map_id M)

@[simp]
theorem ap_comp (φ : M ⟶ N) (ψ : N ⟶ P) (x : (pts.obj M).Point) :
    ap pts (φ ≫ ψ) x = ap pts ψ (ap pts φ x) :=
  congrArg (fun f : pts.obj M ⟶ pts.obj P => f.toFun x) (pts.map_comp φ ψ)

@[simp]
theorem ap_act (φ : M ⟶ N) (k : U →ₗᵢ[ℝ] U) (x : (pts.obj M).Point) :
    ap pts φ ((pts.obj M).act k x) = (pts.obj N).act k (ap pts φ x) :=
  (pts.map φ).toFun_act k x

theorem ap_ext [pts.Faithful] {φ ψ : M ⟶ N} (h : ∀ x, ap pts φ x = ap pts ψ x) : φ = ψ :=
  pts.map_injective (PointSystem.Hom.ext (funext h))

end Ap

namespace SmashData

variable (S : SmashData e pts) {M N P Q R : 𝒜}

section Tensor

/-- The map out of `M ∧ N` of a bilinear map. -/
def lift {b : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point} (hb : IsBilinear e b) :
    S.tensor M N ⟶ P :=
  (S.existsUnique_hom hb).choose

@[simp]
theorem ap_lift {b : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point}
    (hb : IsBilinear e b) (x : (pts.obj M).Point) (y : (pts.obj N).Point) :
    ap pts (S.lift hb) (S.tmul x y) = b x y :=
  (S.existsUnique_hom hb).choose_spec.1 x y

/-- A map out of `M ∧ N` as a bilinear map. -/
theorem isBilinear_ap (φ : S.tensor M N ⟶ P) :
    IsBilinear e fun (x : (pts.obj M).Point) (y : (pts.obj N).Point) => ap pts φ (S.tmul x y) :=
  S.isBilinear_tmul.comp (𝟙 _) (𝟙 _) (pts.map φ)

/-- Maps out of `M ∧ N` that agree on the points `x ∧ y` are equal. -/
theorem hom_ext {φ ψ : S.tensor M N ⟶ P}
    (h : ∀ x y, ap pts φ (S.tmul x y) = ap pts ψ (S.tmul x y)) : φ = ψ :=
  (S.existsUnique_hom (S.isBilinear_ap ψ)).unique h fun _ _ => rfl

/-- The smash product of two maps. -/
def tensorMap {M' N' : 𝒜} (f : M ⟶ M') (g : N ⟶ N') : S.tensor M N ⟶ S.tensor M' N' :=
  S.lift (S.isBilinear_tmul.comp (pts.map f) (pts.map g) (𝟙 _))

@[simp]
theorem ap_tensorMap {M' N' : 𝒜} (f : M ⟶ M') (g : N ⟶ N') (x : (pts.obj M).Point)
    (y : (pts.obj N).Point) :
    ap pts (S.tensorMap f g) (S.tmul x y) = S.tmul (ap pts f x) (ap pts g y) :=
  S.ap_lift _ x y

variable (M N) in
theorem tensorMap_id : S.tensorMap (𝟙 M) (𝟙 N) = 𝟙 _ := S.hom_ext fun x y => by
  rw [ap_tensorMap, ap_id, ap_id, ap_id]

theorem tensorMap_comp {M' N' M'' N'' : 𝒜} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    S.tensorMap (f ≫ f') (g ≫ g') = S.tensorMap f g ≫ S.tensorMap f' g' := S.hom_ext fun x y => by
  rw [ap_tensorMap, ap_comp, ap_comp, ap_comp, ap_tensorMap, ap_tensorMap]

end Tensor

section Function

theorem function_ext [pts.Faithful] {φ ψ : M ⟶ S.function N P}
    (h : ∀ x, S.eval (ap pts φ x) = S.eval (ap pts ψ x)) : φ = ψ :=
  ap_ext fun x => S.eval_injective (h x)

theorem exists_curry [pts.Full] {b : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point}
    (hb : IsBilinear e b) : ∃ φ : M ⟶ S.function N P, ∀ x, S.eval (ap pts φ x) = b x := by
  obtain ⟨φ, hφ⟩ := exists_pointHom S.isBilinear_eval (fun _ _ h => S.eval_injective h)
    (fun _ _ hf => S.exists_eval_eq hf) (fun _ hf => S.isFamily_function fun hy => hf _ hy) hb
  obtain ⟨φ, rfl⟩ := pts.map_surjective φ
  exact ⟨φ, hφ⟩

/-- A map `M → F(N, P)` as a bilinear map. -/
theorem isBilinear_eval_ap (φ : M ⟶ S.function N P) :
    IsBilinear e fun (x : (pts.obj M).Point) (y : (pts.obj N).Point) => S.eval (ap pts φ x) y :=
  S.isBilinear_eval.comp (pts.map φ) (𝟙 _) (𝟙 _)

variable [pts.Full]

/-- The map `M → F(N, P)` of a bilinear map. -/
def curry {b : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point} (hb : IsBilinear e b) :
    M ⟶ S.function N P :=
  (S.exists_curry hb).choose

@[simp]
theorem eval_curry {b : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point}
    (hb : IsBilinear e b) (x : (pts.obj M).Point) : S.eval (ap pts (S.curry hb) x) = b x :=
  (S.exists_curry hb).choose_spec x

/-- Maps `M ∧ N → P` are maps `M → F(N, P)`. -/
def homEquiv [pts.Faithful] : (S.tensor M N ⟶ P) ≃ (M ⟶ S.function N P) where
  toFun φ := S.curry (S.isBilinear_ap φ)
  invFun ψ := S.lift (S.isBilinear_eval_ap ψ)
  left_inv φ := S.hom_ext fun x y => by rw [ap_lift, eval_curry]
  right_inv ψ := S.function_ext fun x => by
    rw [eval_curry]
    exact funext fun y => S.ap_lift _ x y

theorem eval_homEquiv [pts.Faithful] (φ : S.tensor M N ⟶ P) (x : (pts.obj M).Point) :
    S.eval (ap pts (S.homEquiv φ) x) = fun y => ap pts φ (S.tmul x y) :=
  S.eval_curry (S.isBilinear_ap φ) x

end Function

section Trilinear

variable [pts.Full] [pts.Faithful]

/-- Maps out of `(M ∧ N) ∧ P` that agree on the points `(x ∧ y) ∧ z` are equal. -/
theorem hom_ext₃ {φ ψ : S.tensor (S.tensor M N) P ⟶ Q}
    (h : ∀ x y z, ap pts φ (S.tmul (S.tmul x y) z) = ap pts ψ (S.tmul (S.tmul x y) z)) : φ = ψ :=
  S.homEquiv.injective (S.hom_ext fun x y => S.eval_injective (by
    rw [eval_homEquiv, eval_homEquiv, funext (h x y)]))

/-- Maps out of `((M ∧ N) ∧ P) ∧ Q` that agree on the points `((x ∧ y) ∧ z) ∧ w` are equal. -/
theorem hom_ext₄ {φ ψ : S.tensor (S.tensor (S.tensor M N) P) Q ⟶ R}
    (h : ∀ x y z w, ap pts φ (S.tmul (S.tmul (S.tmul x y) z) w) =
      ap pts ψ (S.tmul (S.tmul (S.tmul x y) z) w)) : φ = ψ :=
  S.homEquiv.injective (S.hom_ext₃ fun x y z => S.eval_injective (by
    rw [eval_homEquiv, eval_homEquiv, funext (h x y z)]))

theorem exists_lift₃ {t : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point →
      (pts.obj Q).Point} (ht : IsTrilinear (e := e) t) :
    ∃ φ : S.tensor (S.tensor M N) P ⟶ Q, ∀ x y z,
      ap pts φ (S.tmul (S.tmul x y) z) = t x y z := by
  have hs (x : (pts.obj M).Point) (y : (pts.obj N).Point) :
      IsSemilinear e (sumLevel e ((pts.obj M).level x) ((pts.obj N).level y)) (t x y) :=
    { level := ht.level x y
      push := fun W c z => by
        conv_lhs => rw [← (pts.obj M).push_self x, ← (pts.obj N).push_self y, ht.push, pair_zero]
      act := fun k z => by
        conv_lhs => rw [← (pts.obj M).act_one x, ← (pts.obj N).act_one y, ht.act, sum_one]
      isFamily := fun hz =>
        ht.isFamily ((pts.obj M).isFamily_const x) ((pts.obj N).isFamily_const y) hz }
  choose f hf using fun x y => S.exists_eval_eq (hs x y)
  obtain ⟨z₀⟩ := (pts.obj P).nonempty
  have hev := S.isBilinear_eval (N := P) (P := Q)
  have hb : IsBilinear e f :=
    { level := fun x y => ((sumLevel_inj e).1 ((hev.level (f x y) z₀).symm.trans
        ((congrArg _ (congrFun (hf x y) z₀)).trans (ht.level x y z₀)))).1
      push := fun V W a b x y => S.eval_injective ((hf _ _).trans (funext fun z => by
        rw [hev.push_left, hf, ← ht.push, (pts.obj P).push_self]))
      act := fun h k x y => S.eval_injective ((hf _ _).trans (funext fun z => by
        rw [hev.act_left, hf, ← ht.act, (pts.obj P).act_one]))
      isFamily := fun {K} _ _ _ x y hx hy => S.isFamily_function fun {L} _ _ _ z hz => by
        simp only [hf]
        exact ht.isFamily ((pts.obj M).isFamily_comp hx continuous_fst)
          ((pts.obj N).isFamily_comp hy continuous_fst)
          ((pts.obj P).isFamily_comp hz continuous_snd) }
  refine ⟨S.homEquiv.symm (S.lift hb), fun x y z => ?_⟩
  have h := congrFun (S.eval_homEquiv (S.homEquiv.symm (S.lift hb)) (S.tmul x y)) z
  rw [Equiv.apply_symm_apply, ap_lift, hf] at h
  exact h.symm

/-- The map out of `(M ∧ N) ∧ P` of a trilinear map. -/
def lift₃ {t : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point → (pts.obj Q).Point}
    (ht : IsTrilinear (e := e) t) : S.tensor (S.tensor M N) P ⟶ Q :=
  (S.exists_lift₃ ht).choose

@[simp]
theorem ap_lift₃ {t : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point →
      (pts.obj Q).Point} (ht : IsTrilinear (e := e) t) (x : (pts.obj M).Point)
    (y : (pts.obj N).Point) (z : (pts.obj P).Point) :
    ap pts (S.lift₃ ht) (S.tmul (S.tmul x y) z) = t x y z :=
  (S.exists_lift₃ ht).choose_spec x y z

end Trilinear

end SmashData

end ComplementaryLemmas.LinearSmash
