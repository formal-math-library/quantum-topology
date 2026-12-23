import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Continuity
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.PointOf

/-!
# Semilinear functions between the points of `𝕃`-spectra
-/

universe u v

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry imageLevel piLevel)
open ComplementaryLemmas.FunctionSpectrum (Point Test levels functionSpectrum)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)
  (N P : LSpectrum 𝕃)

/-- The isometry `e`, as a family over a point. -/
abbrev overPoint : C(PUnit.{u + 1}, LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :=
  .const _ ⟨e.toLinearIsometry⟩

/-- The points of the level `V` of the spectrum of the maps `− ∧ N → P` along `e`. -/
abbrev Maps (V : Level U) : Type u := Point (overPoint e) (fun _ : Fin 1 => N.A.obj) P.A V

variable {e N P} {V W : Level U}

/-- The levels `(V, W)`. -/
theorem levels_eq (V : Level U) (V' : Fin 1 → Level U) : ![V, V' 0] = levels V V' :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The function on points of a point of the function spectrum. -/
def Maps.toFun (f : Maps e N P V) (y : (pointSystem N).Point) : (pointSystem P).Point :=
  pointOf P (V := sumLevel e V y.1) (f.val PUnit.unit ![y.1] (Fin.cons y.2 finZeroElim))

theorem Maps.level_toFun (f : Maps e N P V) (y : (pointSystem N).Point) :
    (pointSystem P).level (f.toFun y) = sumLevel e V ((pointSystem N).level y) :=
  rfl

theorem Maps.toFun_pointOf (f : Maps e N P V) {V' : Fin 1 → Level U}
    (x : ∀ i, N.A.obj.space (V' i)) :
    f.toFun (pointOf N (x 0)) = pointOf P (f.val PUnit.unit V' x) := by
  obtain ⟨W, rfl⟩ : ∃ W, V' = ![W] := ⟨V' 0, funext (Fin.forall_fin_one.2 rfl)⟩
  refine congrArg (pointOf P) (congrArg (f.val PUnit.unit ![W]) ?_)
  exact funext (Fin.forall_fin_one.2 rfl)

/-- A semilinear function respects base points. -/
theorem IsSemilinear.map_base [IsUniverse U] {g : (pointSystem N).Point → (pointSystem P).Point}
    (hg : IsSemilinear e V g) (W : Level U) :
    g (pointOf N (N.A.obj.base W)) = pointOf P (P.A.obj.base (sumLevel e V W)) := by
  obtain ⟨a, ha⟩ := exists_notMem W
  have h := hg.push W a (pointOf N (N.A.obj.base W))
  rwa [push_eq_base fun h => ha h.2.1, push_eq_base fun h => ha ((pair_mem_sumLevel e).1 h.2.1).2]
    at h

/-- The semilinear functions are points of the function spectrum. -/
theorem exists_toFun_eq [IsUniverse U] {g : (pointSystem N).Point → (pointSystem P).Point}
    (hg : IsSemilinear e V g) : ∃ f : Maps e N P V, f.toFun = g := by
  have hl (V' : Fin 1 → Level U) (x : ∀ i, N.A.obj.space (V' i)) :
      ∃ y, pointOf P y = g (pointOf N (x 0)) :=
    exists_pointOf (V := imageLevel ⟨e.toLinearIsometry⟩ (levels V V'))
      ((hg.level _).trans (congrArg (imageLevel _) (levels_eq V V')))
  choose φ hφ using hl
  refine ⟨⟨fun _ => φ, fun _ V' x i hx => ?_, fun _ V' V'' h h' x a b hb => ?_, fun τ => ?_⟩,
    funext fun y => hφ _ _⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine pointOf_injective ((hφ V' x).trans ?_)
    rw [hx, hg.map_base, sumLevel, levels_eq]
    rfl
  · refine pointOf_injective ((hφ _ _).trans ?_)
    rw [← push_pointOf, hg.push, ← hφ]
    refine Eq.trans ?_ (push_pointOf h' (φ V' x) b)
    refine congrArg₂ (fun A c => (pointSystem P).push A c (pointOf P (φ V' x)))
      (congrArg (imageLevel _) (levels_eq V V'')) (Eq.trans ?_ hb.symm)
    exact congrArg e (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  · have h : Continuous fun p => φ τ.V (τ.x p) := isFamily_pointOf.1 (by
      simp only [hφ]
      exact hg.isFamily (isFamily_pointOf.2 ((continuous_apply 0).comp τ.x.continuous)))
    exact FunctionSpectrum.exists_section_const h

/-- A point of the function spectrum is determined by its function on points. -/
theorem Maps.toFun_injective :
    Function.Injective (Maps.toFun (e := e) (N := N) (P := P) (V := V)) :=
  fun f f' h => Point.ext (funext fun _ => funext fun _ => funext fun x => pointOf_injective
    ((f.toFun_pointOf x).symm.trans ((congrFun h _).trans (f'.toFun_pointOf x))))

/-- Along a continuous family of points the values are a continuous family. -/
theorem Maps.continuous_iff {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {φ : K → Maps e N P V} : Continuous φ ↔ ∀ (L : Type u) [TopologicalSpace L] [CompactSpace L]
      [T2Space L] (y : L → (pointSystem N).Point), (pointSystem N).IsFamily y →
        (pointSystem P).IsFamily fun p : K × L => (φ p.1).toFun (y p.2) := by
  rw [FunctionSpectrum.continuous_const_iff]
  constructor
  · rintro h L _ _ _ y ⟨W, y, hy⟩
    let τ : Test PUnit.{u + 1} fun _ : Fin 1 => N.A.obj := ⟨L, .const _ PUnit.unit, ![W],
      ⟨fun l => Fin.cons (y l) finZeroElim, continuous_pi (Fin.forall_fin_one.2 y.continuous)⟩⟩
    obtain rfl : _ = _ := funext hy
    exact isFamily_pointOf.2 (h τ)
  · intro h τ
    refine isFamily_pointOf.1 ?_
    refine (congrArg (pointSystem P).IsFamily ?_).mp (h τ.P (fun p => pointOf N (τ.x p 0))
      (isFamily_pointOf.2 ((continuous_apply 0).comp τ.x.continuous)))
    exact funext fun p => (φ p.1).toFun_pointOf (τ.x p.2)

/-- A vector `e(a, b)` is in the complement of sums of levels if `a` and `b` are in the
complements. -/
theorem pair_mem_complement {V V' W W' : Level U} {a b : U} :
    ((sumLevel e V V').1 ≤ (sumLevel e W W').1 ∧
      pair e a b ∈ (sumLevel e W W').1 ⊓ (sumLevel e V V').1ᗮ) ↔
    (V.1 ≤ W.1 ∧ a ∈ W.1 ⊓ V.1ᗮ) ∧ V'.1 ≤ W'.1 ∧ b ∈ W'.1 ⊓ V'.1ᗮ := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    replace h₁ := (pair_mem_sumLevel e).1 h₁
    refine ⟨⟨fun v hv => ?_, h₁.1, fun v hv => ?_⟩, fun v hv => ?_, h₁.2, fun v hv => ?_⟩
    · exact ((pair_mem_sumLevel e).1 (h ((pair_mem_sumLevel e).2 ⟨hv, zero_mem _⟩))).1
    · simpa [inner_pair] using h₂ _ ((pair_mem_sumLevel e).2 ⟨hv, zero_mem _⟩)
    · exact ((pair_mem_sumLevel e).1 (h ((pair_mem_sumLevel e).2 ⟨zero_mem _, hv⟩))).2
    · simpa [inner_pair] using h₂ _ ((pair_mem_sumLevel e).2 ⟨zero_mem _, hv⟩)
  · rintro ⟨⟨h, h₁, h₂⟩, h', h₁', h₂'⟩
    refine ⟨fun u hu => ?_, (pair_mem_sumLevel e).2 ⟨h₁, h₁'⟩, fun u hu => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hu
      exact (pair_mem_sumLevel e).2 ⟨h ha, h' hb⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sumLevel e).1 hu
      rw [inner_pair, h₂ a ha, h₂' b hb, add_zero]

/-- Sums of levels are monotone. -/
theorem sumLevel_mono {V V' W W' : Level U} (h : V.1 ≤ W.1) (h' : V'.1 ≤ W'.1) :
    (sumLevel e V V').1 ≤ (sumLevel e W W').1 :=
  (pair_mem_complement.2 ⟨⟨h, zero_mem _⟩, h', zero_mem _⟩).1

/-- The structure map to a sum of levels in two steps. -/
theorem push_push_pair {A B : Level U} {z : (pointSystem P).Point}
    (hz : (pointSystem P).level z = sumLevel e A B) (V W : Level U) (a c : U) :
    (pointSystem P).push (sumLevel e V W) (pair e a 0)
        ((pointSystem P).push (sumLevel e A W) (pair e 0 c) z) =
      (pointSystem P).push (sumLevel e V W) (pair e a c) z := by
  obtain ⟨z, rfl⟩ := exists_pointOf hz
  by_cases hc : B.1 ≤ W.1 ∧ c ∈ W.1 ⊓ B.1ᗮ
  · have h₁ := pair_mem_complement (e := e) (V := A) (W := A) |>.2 ⟨⟨le_rfl, zero_mem _⟩, hc⟩
    by_cases ha : A.1 ≤ V.1 ∧ a ∈ V.1 ⊓ A.1ᗮ
    · have h₂ := pair_mem_complement (e := e) (V' := W) (W' := W) |>.2
        ⟨ha, ⟨le_rfl, zero_mem _⟩⟩
      rw [push_push h₁.1 h₂.1 h₁.2 h₂.2, ← pair_add, zero_add, add_zero]
    · rw [push_pointOf h₁.1 z ⟨_, h₁.2⟩,
        push_pointOf_of_not fun h => ha (pair_mem_complement.1 h).1,
        push_pointOf_of_not fun h => ha (pair_mem_complement.1 h).1]
  · rw [push_pointOf_of_not fun h => hc (pair_mem_complement.1 h).2, push_base,
      push_pointOf_of_not fun h => hc (pair_mem_complement.1 h).2]

/-- The function on points of a point of the function spectrum respects the structure maps. -/
theorem Maps.toFun_push (f : Maps e N P V) (W : Level U) (c : U) (y : (pointSystem N).Point) :
    f.toFun ((pointSystem N).push W c y) =
      (pointSystem P).push (sumLevel e V W) (pair e 0 c) (f.toFun y) := by
  obtain ⟨V', x, rfl⟩ := exists_eq_pointOf y
  by_cases h : V'.1 ≤ W.1 ∧ c ∈ W.1 ⊓ V'.1ᗮ
  · have h' := pair_mem_complement (e := e) (V := V) (a := 0) |>.2 ⟨⟨le_rfl, zero_mem _⟩, h⟩
    rw [push_pointOf h.1 x ⟨c, h.2⟩]
    refine Eq.trans ?_ (push_pointOf h'.1 _ ⟨_, h'.2⟩).symm
    refine congrArg (pointOf P) (Eq.trans (congrArg (f.val PUnit.unit ![W]) ?_)
      (f.map_structureMap PUnit.unit ![V'] ![W] (Fin.forall_fin_one.2 h.1) h'.1
        (Fin.cons x finZeroElim) (Fin.cons ⟨c, h.2⟩ finZeroElim) ⟨_, h'.2⟩ (congrArg e ?_)))
    · exact funext (Fin.forall_fin_one.2 rfl)
    · exact PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · rw [push_eq_base h, push_eq_base fun h' => h (pair_mem_complement.1 h').2]
    exact congrArg (pointOf P) (f.map_base PUnit.unit ![W] _ 0 rfl)

/-- A point of the function spectrum is semilinear if it commutes with the action. -/
theorem Maps.isSemilinear_iff (f : Maps e N P V) : IsSemilinear e V f.toFun ↔
    ∀ k y, f.toFun ((pointSystem N).act k y) = (pointSystem P).act (sum e 1 k) (f.toFun y) :=
  ⟨fun h => h.act, fun h => ⟨fun _ => rfl, f.toFun_push, h, fun {K} _ _ _ y hy => by
    have := (Maps.continuous_iff (φ := fun _ : PUnit.{u + 1} => f)).1 continuous_const K y hy
    exact (pointSystem P).isFamily_comp this (f := fun k => (PUnit.unit, k)) (by fun_prop)⟩⟩

/-- The function on points of the structure map of the function spectrum. -/
theorem Maps.toFun_suspend (h : V.1 ≤ W.1) (f : Maps e N P V) (a : ↥(W.1 ⊓ V.1ᗮ))
    (y : (pointSystem N).Point) : Maps.toFun (f.suspend h (OnePoint.some a)) y =
      (pointSystem P).push (sumLevel e W ((pointSystem N).level y)) (pair e a 0) (f.toFun y) := by
  obtain ⟨V', x, rfl⟩ := exists_eq_pointOf y
  have h' := pair_mem_complement (e := e) (V' := V') (W' := V') (b := 0) |>.2
    ⟨⟨h, a.2⟩, le_rfl, zero_mem _⟩
  refine Eq.trans ?_ (push_pointOf h'.1 _ ⟨_, h'.2⟩).symm
  refine congrArg (fun b => pointOf P (P.A.obj.structureMap _ _ h'.1 (_, OnePoint.some b)))
    (Subtype.ext (congrArg e (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))

/-- The base point is semilinear. -/
theorem isSemilinear_base (V : Level U) : IsSemilinear e V
    (Maps.toFun (Point.base (overPoint e) (fun _ : Fin 1 => N.A.obj) P.A V)) := by
  refine (Maps.isSemilinear_iff _).2 fun k y => ?_
  refine Eq.trans ?_
    (act_base (sum e 1 k) (sumLevel e V ((pointSystem N).level y))).symm
  exact congrArg (fun W => pointOf P (P.A.obj.base W))
    (by rw [mapIsometry_sum, mapIsometry_one]; rfl)

/-- The structure maps take semilinear functions to semilinear functions. -/
theorem Maps.isSemilinear_suspend (h : V.1 ≤ W.1) {f : Maps e N P V}
    (hf : IsSemilinear e V f.toFun) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    IsSemilinear e W (Maps.toFun (f.suspend h a)) := by
  induction a using OnePoint.rec with
  | infty =>
    refine (congrArg (fun f => IsSemilinear e W (Maps.toFun f)) ?_).mpr (isSemilinear_base W)
    exact (FunctionSpectrum.functionObj (overPoint e) _ P.A).structureMap_infty V W h f
  | coe a =>
    refine (Maps.isSemilinear_iff _).2 fun k y => ?_
    rw [Maps.toFun_suspend, Maps.toFun_suspend, hf.act]
    simp

/-- A function is semilinear if its images under a structure map are. -/
theorem Maps.isSemilinear_of_suspend (h : V.1 ≤ W.1) {f : Maps e N P V}
    (hf : ∀ a, IsSemilinear e W (Maps.toFun (f.suspend h a))) : IsSemilinear e V f.toFun := by
  refine (Maps.isSemilinear_iff _).2 fun k y => ?_
  have hk : sumLevel e V ((pointSystem N).level ((pointSystem N).act k y)) =
      mapIsometry (sum e 1 k) (sumLevel e V ((pointSystem N).level y)) := by simp
  refine eq_of_push_eq (W := sumLevel e W ((pointSystem N).level ((pointSystem N).act k y))) hk
    (sumLevel_mono h le_rfl) fun b hb => ?_
  obtain ⟨a, c, rfl⟩ := exists_pair e b
  obtain ⟨⟨-, ha⟩, -, hc, hc'⟩ := pair_mem_complement.1 ⟨sumLevel_mono h le_rfl, hb⟩
  obtain rfl : c = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (hc' c hc)
  have := (hf (OnePoint.some ⟨a, ha⟩)).act k y
  rw [Maps.toFun_suspend, Maps.toFun_suspend] at this
  refine this.trans ?_
  simp

/-- Composites of sums of isometries. -/
theorem sum_mul (h h' k k' : U →ₗᵢ[ℝ] U) :
    sum e (h * h') (k * k') = sum e h k * sum e h' k' :=
  isometry_ext e fun a b => by simp

/-- The action on semilinear functions. -/
theorem IsSemilinear.act_left {N P : PointSystem U} {f : N.Point → P.Point}
    (hf : IsSemilinear e V f) (c : U →ₗᵢ[ℝ] U) :
    IsSemilinear e (mapIsometry c V) fun y => P.act (sum e c 1) (f y) where
  level y := by simp [hf.level]
  push W a y := by simp [hf.push]
  act k y := by rw [hf.act, ← P.act_mul, ← P.act_mul, ← sum_mul, ← sum_mul, one_mul, mul_one,
    one_mul, mul_one]
  isFamily hy := P.isFamily_act _ (hf.isFamily hy)

end ComplementaryLemmas.LinearSmash
