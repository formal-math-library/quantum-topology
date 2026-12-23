/-
Tests of the Pontryagin–Whitehead function.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Extension.PontryaginWhitehead
import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.FourthObstruction
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.Semion

/-!
# Tests of the Pontryagin–Whitehead function

It does not depend on the representatives, for a trivial action it depends only on the quadratic
form, and for a trivial associator it is the cup square.  For the semions it is not trivial.
-/

namespace groupCohomology

open ComplementaryLemmas Multiplicative

section General

variable {G A M : Type*} [Group G] [CommGroup A] [CommGroup M] {σ : G →* MulAut A}
  {D D' : PointedBraidedAction σ M}

/-- Two values agree when the 4-cocycles differ by a coboundary. -/
theorem pontryaginWhitehead_eq (L : (mulAutCoboundaryHom σ 2).ker) (ζ : (Fin 3 → G) → M)
    (h : D'.cochain L.1 = D.cochain L.1 * mulAutCoboundary (1 : G →* MulAut M) 3 ζ) :
    pontryaginWhitehead D L = pontryaginWhitehead D' L :=
  QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨ζ, (inv_mul_eq_iff_eq_mul.2 h).symm⟩)

variable (D) in
/-- A value is trivial when the 4-cocycle is a coboundary. -/
theorem pontryaginWhitehead_eq_one_iff (L : (mulAutCoboundaryHom σ 2).ker) :
    pontryaginWhitehead D L = 1 ↔
      ∃ ζ, mulAutCoboundary (1 : G →* MulAut M) 3 ζ = D.cochain L.1 :=
  (QuotientGroup.eq_one_iff _).trans Subgroup.mem_subgroupOf

/-- **Independence of the representatives.**  A change `κ` of the isomorphisms from the tensor
products of representatives to representatives, and a change `θ` of the isomorphisms from the
images of representatives to representatives, do not change the function. -/
theorem pontryaginWhitehead_eq_of_gauge {κ : A → A → M} {θ : G → A → M}
    (ha : ∀ x y z, D'.assoc x y z =
      D.assoc x y z * (κ y z * κ x (y * z) / (κ (x * y) z * κ x y)))
    (hb : ∀ x y, D'.braid x y = D.braid x y * (κ y x / κ x y))
    (ht : ∀ g x y, D'.tensor g x y =
      D.tensor g x y * (κ x y / κ (σ g x) (σ g y)) * (θ g x * θ g y / θ g (x * y)))
    (hc : ∀ f g x, D'.comp f g x = D.comp f g x * (θ f (σ g x) * θ g x / θ (f * g) x)) :
    pontryaginWhitehead D = pontryaginWhitehead D' := by
  funext c
  obtain ⟨L, rfl⟩ := QuotientGroup.mk_surjective c
  refine pontryaginWhitehead_eq L (fun x => κ (L.1 ![x 0 * x 1, x 2]) (L.1 ![x 0, x 1]) /
    κ (L.1 ![x 0, x 1 * x 2]) (σ (x 0) (L.1 ![x 1, x 2])) * θ (x 0) (L.1 ![x 1, x 2]))
    (funext fun x => ?_)
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hx, Pi.mul_apply, PontryaginWhitehead.coboundary_three_apply]
  exact PontryaginWhitehead.coboundary_of_gauge ha hb ht hc
    (L := fun f g => L.1 ![f, g]) (PointedBraidedAction.cocycle_two L.2)
    (ν := fun f g h k => D.cochain L.1 ![f, g, h, k])
    (ν' := fun f g h k => D'.cochain L.1 ![f, g, h, k])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _ _

/-- The value at the trivial class is trivial. -/
theorem pontryaginWhitehead_one : pontryaginWhitehead D 1 = 1 := by
  refine (pontryaginWhitehead_eq_one_iff D 1).2 ⟨fun x => D.tensor (x 0) 1 1, funext fun x => ?_⟩
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have h := congrArg Additive.ofMul (D.comp_tensor (x 0) (x 1) 1 1)
  rw [hx, PontryaginWhitehead.coboundary_three_apply]
  apply Additive.ofMul.injective
  simp only [PointedBraidedAction.cochain, OneMemClass.coe_one, Pi.one_apply, map_one, div_self',
    mul_one, D.isAbelianMulCocycle₃.quad_one, one_mul, ofMul_mul, ofMul_div,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  linear_combination (norm := abel) h

end General

section Trivial

variable {G A M : Type*} [Group G] [CommGroup A] [CommGroup M]

/-- For a trivial action only the quadratic form of the braided category matters. -/
theorem pontryaginWhitehead_trivial_eq {p p' : mulAbelianCocycles₃ A M}
    (h : ∀ a, p.1.2 a a = p'.1.2 a a) :
    pontryaginWhitehead (.trivial G p) = pontryaginWhitehead (.trivial G p') := by
  obtain ⟨κ, ha, hb⟩ := (exists_coboundary_iff_diag_eq_one (p' / p).2).2 fun a =>
    div_eq_one.2 (h a).symm
  refine pontryaginWhitehead_eq_of_gauge (κ := κ) (θ := 1) (fun x y z => ?_) (fun x y => ?_)
    (by simp [PointedBraidedAction.trivial]) (by simp [PointedBraidedAction.trivial])
  · have h := congrArg Additive.ofMul (ha x y z)
    change Additive.ofMul (p'.1.1 x y z / p.1.1 x y z) = _ at h
    apply Additive.ofMul.injective
    simp only [PointedBraidedAction.trivial, ofMul_mul, ofMul_div, ofMul_inv] at h ⊢
    linear_combination (norm := abel) h
  · have h := hb x y
    change p'.1.2 x y / p.1.2 x y = _ at h
    rw [← div_eq_mul_inv] at h
    exact div_eq_iff_eq_mul'.1 h

end Trivial

section Bicharacter

variable {G A M : Type*} [Group G] [CommGroup A] [CommGroup M] (σ : G →* MulAut A)
  (c : A →* A →* M) (hc : ∀ g x y, c (σ g x) (σ g y) = c x y)

/-- The action of `G` on the braided category with trivial associators of an invariant bicharacter
`c` of `A`. -/
def _root_.ComplementaryLemmas.PointedBraidedAction.ofBicharacter : PointedBraidedAction σ M where
  assoc := 1
  braid x y := c x y
  isAbelianMulCocycle₃ := (isAbelianMulCocycle₃_one_left_iff _).2 ⟨by simp, by simp⟩
  tensor := 1
  comp := 1
  tensor_assoc := by simp
  tensor_braid := by simp [hc]
  comp_tensor := by simp
  comp_assoc := by simp

/-- For trivial associators the 4-cocycle is the cup square. -/
theorem cochain_ofBicharacter (L : (Fin 2 → G) → A) (f g h k : G) :
    (PointedBraidedAction.ofBicharacter σ c hc).cochain L ![f, g, h, k] =
      c (L ![f, g]) (σ (f * g) (L ![h, k])) := by
  simp [PointedBraidedAction.cochain, PointedBraidedAction.ofBicharacter]

/-- The function is quadratic. -/
theorem pontryaginWhitehead_pow (x : MulCohomology σ 2) (n : ℕ) :
    pontryaginWhitehead (.ofBicharacter σ c hc) (x ^ n) =
      pontryaginWhitehead (.ofBicharacter σ c hc) x ^ (n ^ 2) := by
  obtain ⟨L, rfl⟩ := QuotientGroup.mk_surjective x
  refine congrArg QuotientGroup.mk (Subtype.ext (funext fun x => ?_))
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hx]
  exact (cochain_ofBicharacter σ c hc _ _ _ _ _).trans (by
    simp [cochain_ofBicharacter, ← pow_mul, pow_two])

end Bicharacter

section Examples

/-- There are braided categories with objects of order 2 whose twist has order 4: the semions. -/
theorem exists_twist_order_four :
    ∃ D : PointedBraidedAction (1 : Unit →* MulAut (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 4)), D.braid (ofAdd 1) (ofAdd 1) = ofAdd 1 :=
  ⟨.trivial Unit (mulAbelianCocycles₃.cyclic (ofAdd 1) rfl rfl), rfl⟩

/-- The cup product of two homomorphisms to the group of order 2. -/
def cup {G : Type*} [Group G] (p q : G →* Multiplicative (ZMod 2)) :
    (mulAutCoboundaryHom (1 : G →* MulAut (Multiplicative (ZMod 2))) 2).ker :=
  ⟨fun x => ofAdd ((p (x 0)).toAdd * (q (x 1)).toAdd),
    MonoidHom.mem_ker.2 (PontryaginWhitehead.cup_cocycle p q)⟩

/-- **The semions.**  For `t` of order 4, as `t = i` in the complex numbers, the value at the cup
product of the two projections of the Klein four-group is not trivial. -/
theorem pontryaginWhitehead_semion {M : Type*} [CommGroup M] {t : M} (h : t ^ 4 = 1)
    (ht : t ^ 2 ≠ 1) :
    pontryaginWhitehead (.trivial (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
      (mulAbelianCocycles₃.cyclic (n := 2) t h h))
        (QuotientGroup.mk (cup (MonoidHom.fst _ _) (MonoidHom.snd _ _))) ≠ 1 := by
  intro h1
  obtain ⟨ζ, hζ⟩ := (pontryaginWhitehead_eq_one_iff _ _).1 h1
  have key := PontryaginWhitehead.coboundary_shuffle
    (G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (a := (ofAdd 1, 1))
    (b := (1, ofAdd 1)) rfl rfl ζ hζ
  exact ht (by simpa [PointedBraidedAction.cochain, PointedBraidedAction.trivial, cup,
    mulAbelianCocycles₃.cyclic, cyclicAssoc, cyclicBraid, ZMod.val_one,
    show (1 + 1 : ZMod 2) = 0 from rfl] using key)

/-- An action of the group of order 2 on the graded vector spaces of the group of order 2, with
trivial associators and braidings, in which only the isomorphisms `f (g x) → (f g) x` are not
trivial. -/
def signAction : PointedBraidedAction
    (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2)) where
  assoc := 1
  braid := 1
  isAbelianMulCocycle₃ := (isAbelianMulCocycle₃_one_left_iff _).2 ⟨by simp, by simp⟩
  tensor := 1
  comp f g x := ofAdd (f.toAdd * g.toAdd * x.toAdd)
  tensor_assoc := by simp
  tensor_braid := by simp
  comp_tensor f g x y := by simp [mul_add, ofAdd_add]
  comp_assoc f g h x := by
    apply toAdd.injective
    simp
    ring

/-- The function depends on the action and not only on the braided category. -/
theorem pontryaginWhitehead_signAction :
    pontryaginWhitehead signAction
      (QuotientGroup.mk (cup (MonoidHom.id _) (MonoidHom.id _))) ≠ 1 := by
  intro h
  obtain ⟨ζ, hζ⟩ := (pontryaginWhitehead_eq_one_iff _ _).1 h
  have h5 : (ofAdd 1 * ofAdd 1 : Multiplicative (ZMod 2)) = 1 := rfl
  have h1 := (congrFun hζ ![ofAdd 1, ofAdd 1, ofAdd 1, ofAdd 1]).trans (b := ofAdd 1) rfl
  have h2 := (congrFun hζ ![1, 1, ofAdd 1, ofAdd 1]).trans (b := 1) rfl
  have h3 := (congrFun hζ ![ofAdd 1, 1, 1, ofAdd 1]).trans (b := 1) rfl
  have h4 := (congrFun hζ ![ofAdd 1, ofAdd 1, 1, 1]).trans (b := 1) rfl
  simp only [PontryaginWhitehead.coboundary_three_apply, h5, one_mul, mul_one] at h1 h2 h3 h4
  revert h1 h2 h3 h4
  generalize ζ ![ofAdd 1, ofAdd 1, ofAdd 1] = a, ζ ![1, ofAdd 1, ofAdd 1] = b,
    ζ ![ofAdd 1, 1, ofAdd 1] = c, ζ ![ofAdd 1, ofAdd 1, 1] = d, ζ ![1, 1, ofAdd 1] = e,
    ζ ![ofAdd 1, 1, 1] = f, ζ ![1, 1, 1] = g
  revert a b c d e f g
  decide

/-- The function is not trivial. -/
theorem exists_pontryaginWhitehead_ne_one :
    ∃ (D : PointedBraidedAction (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2))) (x : MulCohomology 1 2), pontryaginWhitehead D x ≠ 1 :=
  ⟨_, _, pontryaginWhitehead_signAction⟩

end Examples

section Obstruction

open CategoryTheory TensorCat

universe w t v

variable {k : Type w} [Field k] {A : Type v} [CommGroup A] [Finite A] {p : mulAbelianCocycles₃ A kˣ}
  {G : Type (max w t)} [Group G] {L : (Fin 2 → G) → A}

/-- **The fourth obstruction.**  The trivial lift of `G` to the braided autoequivalences of the
pointed category of `p`, twisted by the 2-cocycle `L` of invertible objects, has as its fourth
obstruction the inverse of the value at the class of `L`. -/
theorem isFourthObstruction_cochain (hL : mulAutCoboundary (1 : G →* MulAut A) 2 L = 1)
    (hp : ∀ a : A, (∀ b : A, p.1.2 a b * p.1.2 b a = 1) → a = 1)
    (x : cocycles (trivialUnitsModule.{w, t} k G) 4)
    (hx : unitsOfCocycle₄ x =
      fun f g h l => ((PointedBraidedAction.trivial G p).cochain L ![f, g, h, l])⁻¹) :
    letI : BraidedCategory (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle p)).carrier :=
      inferInstanceAs (BraidedCategory (VecG k (mulAbelianCocycles₃.toCocycle p)))
    letI : IsSemisimple (FinTensorCat.vecG k (mulAbelianCocycles₃.toCocycle p)).carrier :=
      (VecG.isFusion (k := k) (ω := mulAbelianCocycles₃.toCocycle p)).toIsMultifusion.toIsSemisimple
    IsFourthObstruction.{w, w, max 1 v, t} (PontryaginWhitehead.lineCocycle p hL).lift (π _ 4 x) :=
  PontryaginWhitehead.isFourthObstruction_lift hL
    (ν := fun ω c L x => c (L ![x 0, x 1]) (L ![x 2, x 3]) *
      (ω (L ![x 0, x 1 * x 2 * x 3]) (L ![x 1 * x 2, x 3]) (L ![x 1, x 2]) /
        ω (L ![x 0 * x 1 * x 2, x 3]) (L ![x 0, x 1 * x 2]) (L ![x 1, x 2])) *
      (ω (L ![x 0 * x 1, x 2 * x 3]) (L ![x 0, x 1]) (L ![x 2, x 3]) /
        ω (L ![x 0, x 1 * x 2 * x 3]) (L ![x 1, x 2 * x 3]) (L ![x 2, x 3])) *
      (ω (L ![x 0 * x 1 * x 2, x 3]) (L ![x 0 * x 1, x 2]) (L ![x 0, x 1]) /
        ω (L ![x 0 * x 1, x 2 * x 3]) (L ![x 2, x 3]) (L ![x 0, x 1])))
    (fun _ _ _ _ _ _ _ => rfl) hp x
    (hx.trans (by simp [PointedBraidedAction.cochain, PointedBraidedAction.trivial]))

end Obstruction

end groupCohomology
