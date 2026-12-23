/-
The parity of a change of complex frames with a square root of the determinant.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.RootedChange
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Relation
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Primitive.ChernPrimitive

/-!
# The parity of a rooted change

Let `η` be a cochain of the pairs of tangent vectors of an almost complex pair which gives
primitives of a cocycle of the first Chern class.  The difference of its values along two paths of
independent pairs over one path of the manifold is even on loops when the determinant of the one in
the other has a square root along them.  So modulo two it is the increase of a function of the
rooted changes, their parity.  The parity is additive and the opposite root has the opposite parity.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.IsChernPrimitive S ψ η`: the cochains `η`.
* `ComparisonTheorems.QuadraticLinking.IsParity S η h`: the function `h` is the parity.

## Main results

* `ComparisonTheorems.QuadraticLinking.IsChernPrimitive.exists_isParity`: the parity exists.
-/

open scoped Manifold ContDiff Bundle Real
open Set AlgebraicTopology FloerAnalysis FloerTheory.NegativeDefinite SingularSimplex

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} (S : AlmostComplexPair oX)

/-- Every section by independent pairs pulls `η` back to a primitive of the pull-back of `ψ`, and
along two loops of pairs over one loop of the manifold `η` differs by minus the number of turns of
the determinant. -/
structure IsChernPrimitive (ψ : singularCochain X ℤ 2) (η : singularCochain S.Pairs ℤ 1) :
    Prop where
  /-- The primitive of a section. -/
  coboundary_eq : ∀ {A : Type} [TopologicalSpace A] (s : C(A, S.Pairs)),
    (∀ a, s a ∈ S.independentPairs) →
      singularCoboundary ℤ A ℤ 1 (singularCochainMap ℤ ℤ 1 s η) =
        singularCochainMap ℤ ℤ 2 ((pairPoint S).comp s) ψ
  /-- The values along two loops. -/
  sub_eq : ∀ {p q : S.Pairs} (γ : Path p p) (γ' : Path q q), (∀ t, γ t ∈ S.independentPairs) →
    ∀ z : unitInterval → (ℂ × ℂ) × (ℂ × ℂ), (∀ t, γ' t = changePair S (γ t) (z t)) →
      ∀ L : C(unitInterval, ℂ), (∀ t, coordDet (z t) = Complex.exp (L t)) →
        ∀ k : ℤ, L 1 = L 0 + k * (2 * π * Complex.I) → η (ofPath γ') - η (ofPath γ) = -k

/-- A cocycle of the first Chern class of a compact manifold has such a cochain. -/
theorem exists_isChernPrimitive [T2Space X] [CompactSpace X]
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c)
    (ψ : relativeCocycles ℤ X ℤ (∅ : Set X) 2) (hψ : Submodule.Quotient.mk ψ = c) :
    ∃ η, IsChernPrimitive S ψ.1 η := by
  obtain ⟨η, h₁, h₂⟩ := exists_chernPrimitive S hc ψ hψ
  exact ⟨η, h₁, fun γ γ' hγ z hz L hL k hk => h₂ γ γ' hγ z (fun t => congrArg Subtype.val (hz t)) L
    hL k hk⟩

/-- The function `h` of rooted changes is additive, changes with the sign of the root and has modulo
two the increase of `η` from one path of independent pairs to another. -/
structure IsParity (η : singularCochain S.Pairs ℤ 1) (h : S.Pairs → S.Pairs → ℂ → ZMod 2) :
    Prop where
  /-- The increase along a path. -/
  sub_eq : ∀ {A : Type} [TopologicalSpace A] (s s' : C(A, S.Pairs)) (w : C(A, ℂ)),
    (∀ a, IsRootedChange S (s a) (s' a) (w a)) → ∀ {a b : A} (γ : Path a b),
      ((η (ofPath (γ.map s'.continuous)) - η (ofPath (γ.map s.continuous)) : ℤ) : ZMod 2) =
        h (s b) (s' b) (w b) - h (s a) (s' a) (w a)
  /-- The parity of a composite. -/
  mul_eq : ∀ {s s' s'' : S.Pairs} {w w' : ℂ}, IsRootedChange S s s' w →
    IsRootedChange S s' s'' w' → h s s'' (w * w') = h s s' w + h s' s'' w'
  /-- The parity of the opposite root. -/
  neg_eq : ∀ {s s' : S.Pairs} {w : ℂ}, IsRootedChange S s s' w → h s s' (-w) = h s s' w + 1

/-- The space of rooted changes. -/
abbrev RootedChanges : Type :=
  {p : S.Pairs × S.Pairs × ℂ // IsRootedChange S p.1 p.2.1 p.2.2}

/-- The first pair of a rooted change. -/
def fstPair : C(RootedChanges S, S.Pairs) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The second pair of a rooted change. -/
def sndPair : C(RootedChanges S, S.Pairs) :=
  ⟨fun p => p.1.2.1, (continuous_fst.comp continuous_snd).comp continuous_subtype_val⟩

variable {S} {ψ : singularCochain X ℤ 2} {η : singularCochain S.Pairs ℤ 1}

/-- **The parity of rooted changes.** -/
theorem IsChernPrimitive.exists_isParity (hη : IsChernPrimitive S ψ η) :
    ∃ h, IsParity S η h := by
  classical
  -- the difference of the two pull-backs to the space of rooted changes is a cocycle
  set κ : singularCochain (RootedChanges S) ℤ 1 :=
    singularCochainMap ℤ ℤ 1 (sndPair S) η - singularCochainMap ℤ ℤ 1 (fstPair S) η with hκdef
  have hκ : singularCoboundary ℤ (RootedChanges S) ℤ 1 κ = 0 := by
    rw [hκdef, map_sub, hη.coboundary_eq _ fun p => p.2.mem, hη.coboundary_eq _ fun p => p.2.1,
      sub_eq_zero]
    exact congrArg (fun f => singularCochainMap ℤ ℤ 2 f ψ)
      (ContinuousMap.ext fun p => p.2.proj_eq)
  have hΘ := isPathInvariant_ofPath hκ
  have hκp : ∀ {p q : RootedChanges S} (γ : Path p q), κ (ofPath γ) =
      η (ofPath (γ.map (sndPair S).continuous)) - η (ofPath (γ.map (fstPair S).continuous)) :=
    fun γ => by
      rw [hκdef, ← toSSet_map_ofPath, ← toSSet_map_ofPath]
      rfl
  -- it is even on loops
  have hloop : ∀ {p : RootedChanges S} (γ : Path p p), ((κ (ofPath γ) : ℤ) : ZMod 2) = 0 := by
    intro p γ
    have hz : ∀ t, ∃ z, coordDet z = (γ t).1.2.2 ^ 2 ∧ changePair S (γ t).1.1 z = (γ t).1.2.1 :=
      fun t => (γ t).2.2.2
    choose z hz hz' using hz
    obtain ⟨L, hL, hLe, -⟩ := Complex.exists_continuous_log_path (g := fun t => (γ t).1.2.2)
      ((continuous_snd.comp continuous_snd).comp (continuous_subtype_val.comp γ.continuous))
      (fun t => (γ t).2.2.1) (Complex.exp_log (γ 0).2.2.1)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (L 1) = Complex.exp (L 0) by rw [hLe, hLe, γ.source, γ.target])
    rw [hκp, hη.sub_eq (γ.map (fstPair S).continuous) (γ.map (sndPair S).continuous)
      (fun t => (γ t).2.1) z (fun t => (hz' t).symm) ⟨fun t => 2 * L t, by fun_prop⟩
      (fun t => by
        show coordDet (z t) = Complex.exp (2 * L t)
        rw [hz, ← hLe, ← Complex.exp_nat_mul]
        norm_num) (2 * k) (by
        show 2 * L 1 = 2 * L 0 + _
        rw [hk]
        push_cast
        ring)]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, neg_zero]
  let r : RootedChanges S → RootedChanges S := fun p => (Quotient.mk (pathSetoid _) p).out
  have hr : ∀ p, Joined (r p) p := Quotient.mk_out (s := pathSetoid _)
  let H : RootedChanges S → ZMod 2 := fun p => (κ (ofPath (hr p).somePath) : ℤ)
  have hH : ∀ {a b p q : RootedChanges S} (γ : Path p q) (δ : Path a p) (ε : Path b q), a = b →
      ((κ (ofPath γ) : ℤ) : ZMod 2) = (κ (ofPath ε) : ℤ) - (κ (ofPath δ) : ℤ) := by
    rintro a _ p q γ δ ε rfl
    have h := hloop ((δ.trans γ).trans ε.symm)
    rw [hΘ.trans, hΘ.trans, hΘ.symm] at h
    push_cast at h
    linear_combination h
  have hH' : ∀ {p q : RootedChanges S} (γ : Path p q), ((κ (ofPath γ) : ℤ) : ZMod 2) = H q - H p :=
    fun γ => hH γ _ _ (congrArg Quotient.out (Quotient.sound ⟨γ⟩))
  -- the parity vanishes on the trivial changes
  let h : S.Pairs → S.Pairs → ℂ → ZMod 2 := fun s s' w =>
    if hw : IsRootedChange S s s' w then H ⟨(s, s', w), hw⟩ - H ⟨(s, s, 1), .refl hw.1⟩ else 0
  have hval : ∀ {s s' : S.Pairs} {w : ℂ} (hw : IsRootedChange S s s' w),
      h s s' w = H ⟨(s, s', w), hw⟩ - H ⟨(s, s, 1), .refl hw.1⟩ := fun hw => dif_pos hw
  have hsub : ∀ {A : Type} [TopologicalSpace A] (s s' : C(A, S.Pairs)) (w : C(A, ℂ)),
      (∀ a, IsRootedChange S (s a) (s' a) (w a)) → ∀ {a b : A} (γ : Path a b),
        ((η (ofPath (γ.map s'.continuous)) - η (ofPath (γ.map s.continuous)) : ℤ) : ZMod 2) =
          h (s b) (s' b) (w b) - h (s a) (s' a) (w a) := fun {A} _ s s' w hw a b γ => by
    let F : C(A, RootedChanges S) := ⟨fun a => ⟨(s a, s' a, w a), hw a⟩, by fun_prop⟩
    let D : C(A, RootedChanges S) := ⟨fun a => ⟨(s a, s a, 1), .refl (hw a).1⟩, by fun_prop⟩
    have h1 : _ = H (F b) - H (F a) := hH' (γ.map F.continuous)
    have h2 : _ = H (D b) - H (D a) := hH' (γ.map D.continuous)
    rw [hκp] at h1 h2
    have h2' : H (D b) - H (D a) = 0 :=
      h2.symm.trans ((congrArg (Int.cast : ℤ → ZMod 2) (sub_self _)).trans Int.cast_zero)
    rw [hval (hw b), hval (hw a)]
    refine h1.trans ?_
    show H (F b) - H (F a) = H (F b) - H (D b) - (H (F a) - H (D a))
    linear_combination h2'
  let e : Path (0 : unitInterval) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have hconst : ∀ {s s' : S.Pairs} {w : ℂ}, IsRootedChange S s s' w →
      ((η (ofPath (e.map (ContinuousMap.const _ s').continuous)) -
        η (ofPath (e.map (ContinuousMap.const _ s).continuous)) : ℤ) : ZMod 2) = 0 :=
    fun {s s' w} hw =>
    (hsub (ContinuousMap.const unitInterval s) (ContinuousMap.const _ s') (ContinuousMap.const _ w)
      (fun _ => hw) e).trans (sub_self _)
  refine ⟨h, hsub, fun {s s' s'' w w'} h₁ h₂ => ?_, fun {s s' w} h₁ => ?_⟩
  · have hs' := h₁.mem
    have hc := hconst h₁
    have h0 : h s' s' 1 = 0 := (hval (.refl hs')).trans (sub_self _)
    obtain ⟨-, hw', z, hz, rfl⟩ := h₂
    obtain ⟨y, u, hy, hu, hyu, hy0, hu0, rfl, rfl⟩ := exists_path_sq_eq_coordDet hw' hz
    have a₁ := hsub (ContinuousMap.const unitInterval s')
      ⟨fun t => changePair S s' (y t), (continuous_changePair S s').comp hy⟩ ⟨u, hu⟩
      (fun t => ⟨hs', (hyu t).1, y t, (hyu t).2, rfl⟩) e
    have a₂ := hsub (ContinuousMap.const unitInterval s)
      ⟨fun t => changePair S s' (y t), (continuous_changePair S s').comp hy⟩
      ⟨fun t => w * u t, continuous_const.mul hu⟩ (fun t => h₁.changePair (hyu t).1 (hyu t).2) e
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, hy0, hu0, mul_one, changePair_one,
      h0, sub_zero, Int.cast_sub] at a₁ a₂ hc
    linear_combination a₁ - a₂ + hc
  · obtain ⟨hs, hw, z, hz, rfl⟩ := h₁
    let r : unitInterval → ℂ := fun t => Complex.exp ((t : ℝ) * (π * Complex.I))
    have hr : Continuous r := by fun_prop
    have hr0 : r 0 = 1 := by simp [r]
    have hr1 : r 1 = -1 := by simp [r, Complex.exp_pi_mul_I]
    let y : unitInterval → (ℂ × ℂ) × (ℂ × ℂ) := fun t => (r t ^ 2 • z.1, z.2)
    have hy : Continuous y := ((hr.pow 2).smul continuous_const).prodMk continuous_const
    have hyd : ∀ t, coordDet (y t) = (r t * w) ^ 2 := fun t => by
      rw [mul_pow, ← hz]
      simp only [y, coordDet, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hy0 : y 0 = z := by simp [y, hr0]
    have hy1 : y 1 = z := by simp [y, hr1]
    have a₁ := hsub (ContinuousMap.const unitInterval s)
      ⟨fun t => changePair S s (y t), (continuous_changePair S s).comp hy⟩
      ⟨fun t => r t * w, hr.mul continuous_const⟩
      (fun t => ⟨hs, mul_ne_zero (Complex.exp_ne_zero _) hw, y t, hyd t, rfl⟩) e
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, hy0, hy1, hr0, hr1, one_mul,
      neg_one_mul] at a₁
    let γ : Path (changePair S s z) (changePair S s z) :=
      (e.map ((continuous_changePair S s).comp hy)).cast (by simp [hy0]) (by simp [hy1])
    have a₂ := hη.sub_eq (e.map (ContinuousMap.const unitInterval s).continuous) γ (fun _ => hs) y
      (fun t => rfl) ⟨fun t => 2 * ((t : ℝ) * (π * Complex.I) + Complex.log w), by fun_prop⟩
      (fun t => by
        show coordDet (y t) = Complex.exp (2 * _)
        rw [hyd, two_mul, Complex.exp_add, Complex.exp_add, Complex.exp_log hw, ← sq]) 1 (by
        simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
        push_cast
        ring)
    have a₃ : ofPath γ = ofPath (e.map ((continuous_changePair S s).comp hy)) :=
      ext_toMap fun x => by rw [toMap_ofPath, toMap_ofPath]; rfl
    rw [a₃] at a₂
    have a₄ := (congrArg (Int.cast : ℤ → ZMod 2) a₂).symm.trans a₁
    rw [show ((-1 : ℤ) : ZMod 2) = 1 from rfl] at a₄
    linear_combination -a₄

end ComparisonTheorems.QuadraticLinking

end
