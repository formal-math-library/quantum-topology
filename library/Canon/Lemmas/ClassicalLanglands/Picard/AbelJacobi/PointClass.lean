import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.BaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Effective
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EulerClass
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ClassGroup

/-!
# The classes of the points of a curve

A point of either chart over `R` has a class, that of its divisor. It commutes with change of
base and the two charts agree on the overlap, so it is the Abel-Jacobi map on points. Over `k`
every class of degree zero is a product of `h¹(𝒪)` quotients of the classes of a point and of a
given one.

## Main results

* `TwoChartCurve.BundleClass.ofPoint`, `BundleClass.baseChange_ofPoint`,
  `BundleClass.ofPoint_overlap`.
* `TwoChartCurve.BundleClass.exists_eq_prod_ofPoint_div`.
-/

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

namespace Bundle

variable {R : Type u} [CommRing R] [Algebra k R]

/-- A morphism bijective on the three modules as an isomorphism. -/
noncomputable def Hom.toIso {L L' : C.Bundle R} (f : Hom L L') (h₀ : Function.Bijective f.map₀)
    (h₁ : Function.Bijective f.map₁) (h : Function.Bijective f.map) : Iso L L' where
  equiv₀ := LinearEquiv.ofBijective f.map₀ h₀
  equiv₁ := LinearEquiv.ofBijective f.map₁ h₁
  equiv := LinearEquiv.ofBijective f.map h
  equiv_ι₀ := f.map_ι₀
  equiv_ι₁ := f.map_ι₁

/-- An isomorphism on the curve with exchanged charts as an isomorphism on the curve. -/
def Iso.unswap {L L' : C.swap.Bundle R} (e : Iso L L') : Iso L.unswap L'.unswap where
  equiv₀ := e.equiv₁
  equiv₁ := e.equiv₀
  equiv := e.equiv
  equiv_ι₀ := e.equiv_ι₁
  equiv_ι₁ := e.equiv_ι₀

theorem baseChange_unswap (L : C.swap.Bundle R) (R' : Type u) [CommRing R'] [Algebra k R']
    [Algebra R R'] [IsScalarTower k R R'] :
    L.unswap.baseChange R' = (L.baseChange R').unswap :=
  rfl

end Bundle

namespace BundleClass

variable [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]

variable (C) in
/-- The class of the divisor of a point over `R` of one of the charts. -/
noncomputable def ofPoint : (C.A₁ →ₐ[k] R) ⊕ (C.A₀ →ₐ[k] R) → C.BundleClass R
  | .inl e => (mk (Bundle.ofSection C e))⁻¹
  | .inr e => (mk (Bundle.ofSection C.swap e).unswap)⁻¹

variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- The class of a point commutes with change of base. -/
theorem baseChange_ofPoint (p : (C.A₁ →ₐ[k] R) ⊕ (C.A₀ →ₐ[k] R)) :
    baseChange R' (ofPoint C p) = ofPoint C (p.map (IsScalarTower.toAlgHom k R R').comp
      (IsScalarTower.toAlgHom k R R').comp) := by
  rcases p with e | e
  · refine (map_inv _ _).trans (congrArg _ ((baseChange_mk R' _).trans (mk_eq_mk_iff.2 ?_)))
    obtain ⟨g, h₀, h₁, h⟩ := C.exists_ofSection_baseChange_iso e R'
    exact ⟨g.toIso h₀ h₁ h⟩
  · refine (map_inv _ _).trans (congrArg _ ((baseChange_mk R' _).trans (mk_eq_mk_iff.2 ?_)))
    obtain ⟨g, h₀, h₁, h⟩ := C.swap.exists_ofSection_baseChange_iso e R'
    rw [Bundle.baseChange_unswap]
    exact ⟨(g.toIso h₀ h₁ h).unswap⟩

/-- A point of the overlap has the same class seen from both charts. -/
theorem ofPoint_overlap (g : C.A →ₐ[k] R) :
    ofPoint C (.inr (g.comp C.i₀)) = ofPoint C (.inl (g.comp C.i₁)) := by
  obtain ⟨f, h₀, h₁, h⟩ := C.exists_ofSection_swap_iso g
  exact congrArg (·⁻¹) (mk_eq_mk_iff.2 ⟨f.toIso h₀ h₁ h⟩)

theorem mk_foldl_tensor_ofPoint (l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))) (L : C.Bundle k) :
    mk (l.foldl (fun M p ↦ M.tensor (Bundle.ofPoint C p)) L) =
      mk L * ((l.map (ofPoint C)).prod)⁻¹ := by
  induction l generalizing L with
  | nil => simp
  | cons p l ih =>
    have hp : mk (Bundle.ofPoint C p) = (ofPoint C p)⁻¹ := by
      rcases p with e | e <;> exact (inv_inv _).symm
    rw [List.foldl_cons, ih, mk_tensor, hp, List.map_cons, List.prod_cons, mul_inv, mul_assoc]

/-- Adding a point raises the Euler characteristic by one. -/
theorem euler_mul_ofPoint (a : C.BundleClass k) (p : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)) :
    (a * ofPoint C p).euler = a.euler + 1 := by
  obtain ⟨L, hL⟩ := mk_surjective (a * ofPoint C p)
  have hp : mk (Bundle.ofPoint C p) = (ofPoint C p)⁻¹ := by
    rcases p with e | e <;> exact (inv_inv _).symm
  have ha : a = mk (L.tensor (Bundle.ofPoint C p)) := by
    rw [mk_tensor, hL, hp, mul_inv_cancel_right]
  rw [← hL, ha, euler_mk, euler_mk]
  exact L.euler_tensor_ofPoint p

/-- Every class of degree zero over `k` is a product of `h¹(𝒪)` classes of points, each divided by
the class of the base point. -/
theorem exists_eq_prod_ofPoint_div (a : C.BundleClass k)
    (ha : a.euler = (1 : C.BundleClass k).euler) (x : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)) :
    ∃ l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)), l.length = (Bundle.trivial C k).h1 ∧
      a = (l.map fun p ↦ ofPoint C p / ofPoint C x).prod := by
  set n := (Bundle.trivial C k).h1
  have hn : ∀ m : ℕ, (a * ofPoint C x ^ m).euler = (Bundle.trivial C k).euler + m := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, mul_one, ha, ← mk_trivial, euler_mk]
      simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, euler_mul_ofPoint, ih]
      push_cast
      ring
  obtain ⟨L, hL⟩ := mk_surjective (a * ofPoint C x ^ n)
  have he : L.euler = (Bundle.trivial C k).euler + n := by rw [← euler_mk, hL, hn]
  have h0 : L.h0 ≠ 0 := fun h ↦ by
    have hpos : (Bundle.trivial C k).h0 ≠ 0 := fun h' ↦ by
      have := C.isDomain (K := k)
      have hmem : (1 : TensorProduct k k C.A) ∈ (Bundle.trivial C k).sections :=
        ⟨⟨(1 : TensorProduct k k C.A₀), map_one (C.res₀ k)⟩,
          (1 : TensorProduct k k C.A₁), map_one (C.res₁ k)⟩
      rw [Bundle.sections_eq_bot_iff.2 h'] at hmem
      exact (one_ne_zero (α := TensorProduct k k C.A))
        ((Submodule.mem_bot (M := (Bundle.trivial C k).M) k).1 hmem)
    rw [L.euler_eq, (Bundle.trivial C k).euler_eq, h] at he
    omega
  obtain ⟨l, hl, f, hf⟩ := Bundle.exists_isIso_foldl_tensor_ofPoint n he h0
  refine ⟨l, hl, ?_⟩
  have hprod : mk L = (l.map (ofPoint C)).prod := by
    rw [← mul_inv_eq_one, ← mk_foldl_tensor_ofPoint, eq_comm, ← mk_trivial, mk_eq_mk_iff]
    exact ⟨f.toIso hf.bijective₀ hf.bijective₁ hf.bijective⟩
  have hdiv : ∀ l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)),
      (l.map fun p ↦ ofPoint C p / ofPoint C x).prod =
        (l.map (ofPoint C)).prod / ofPoint C x ^ l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ']
      exact div_mul_div_comm _ _ _ _
  rw [hdiv, hl, ← hprod, hL, mul_div_cancel_right]

end BundleClass

end ClassicalLanglands.Picard.TwoChartCurve
