/-
The Pontryagin–Whitehead function of an action on a pointed braided category.
-/
import Canon.Lemmas.ComplementaryLemmas.PontryaginWhitehead.Classes

/-!
# The Pontryagin–Whitehead function

Let a group `G` act by braided functors on a braided category whose objects are invertible.  Up to
isomorphism the objects form an abelian group `A`, on which `G` acts, and a class in `H²(G, A)` gives
a class of degree 4 with values in the automorphisms of the unit.

* `ComplementaryLemmas.PointedBraidedAction σ M`: such an action, on representatives of the objects.
* `groupCohomology.pontryaginWhitehead D`: the function from `H²(G, A)` to `H⁴(G, M)`.

For the action of `G` on the invertible objects of the centre of a tensor category `C` that a lift
`T` of `G` to the Brauer–Picard group gives, it measures how the obstruction to realising `T` by a
graded extension of `C` changes when `T` is multiplied by a class in `H²(G, A)`.
-/

namespace ComplementaryLemmas

open groupCohomology

variable {G A : Type*} [Group G] [CommGroup A]

/-- An **action by braided functors** of a group `G` on a braided category with group of objects
`A`, all invertible, and automorphisms `M` of the unit.  The action on objects is `σ`; the other data
are the scalars of the structure isomorphisms on chosen representatives of the objects. -/
structure PointedBraidedAction (σ : G →* MulAut A) (M : Type*) [CommGroup M] where
  /-- The associator `(x ⊗ y) ⊗ z ⟶ x ⊗ (y ⊗ z)`. -/
  assoc : A → A → A → M
  /-- The braiding `x ⊗ y ⟶ y ⊗ x`. -/
  braid : A → A → M
  /-- The pentagon and the two hexagons. -/
  isAbelianMulCocycle₃ : IsAbelianMulCocycle₃ assoc braid
  /-- The tensor structure `g x ⊗ g y ⟶ g (x ⊗ y)` of the functor of `g`. -/
  tensor : G → A → A → M
  /-- The isomorphism `f (g x) ⟶ (f g) x`. -/
  comp : G → G → A → M
  tensor_assoc (g : G) (x y z : A) : tensor g (x * y) z * tensor g x y * assoc x y z =
    assoc (σ g x) (σ g y) (σ g z) * tensor g x (y * z) * tensor g y z
  tensor_braid (g : G) (x y : A) :
    braid x y * tensor g x y = tensor g y x * braid (σ g x) (σ g y)
  comp_tensor (f g : G) (x y : A) :
    comp f g (x * y) * tensor g x y * tensor f (σ g x) (σ g y) =
      tensor (f * g) x y * comp f g x * comp f g y
  comp_assoc (f g h : G) (x : A) :
    comp (f * g) h x * comp f g (σ h x) = comp f (g * h) x * comp g h x

namespace PointedBraidedAction

variable {σ : G →* MulAut A} {M : Type*} [CommGroup M] (D : PointedBraidedAction σ M)

/-- The 4-cochain of a 2-cochain `L`.  For a cocycle `L` the objects

`L(fgh,k) L(fg,h) L(f,g)`, `L(fgh,k) L(f,gh) f L(g,h)`, `L(f,ghk) f L(gh,k) f L(g,h)`,
`L(f,ghk) f L(g,hk) (fg) L(h,k)`, `L(fg,hk) L(f,g) (fg) L(h,k)`, `L(fg,hk) (fg) L(h,k) L(f,g)`

are equal, and the value at `f, g, h, k` is the scalar of the way once round them: one braiding, the
structure isomorphisms of the functors of `f` and of `f` after `g`, and the associators between the
bracketings. -/
def cochain (L : (Fin 2 → G) → A) (x : Fin 4 → G) : M :=
  let f := x 0
  let g := x 1
  let h := x 2
  let k := x 3
  D.braid (L ![f, g]) (σ (f * g) (L ![h, k])) * D.comp f g (L ![h, k]) *
    (D.tensor f (L ![g * h, k]) (L ![g, h]) / D.tensor f (L ![g, h * k]) (σ g (L ![h, k]))) *
    (D.assoc (L ![f, g * h * k]) (σ f (L ![g * h, k])) (σ f (L ![g, h])) /
      D.assoc (L ![f * g * h, k]) (L ![f, g * h]) (σ f (L ![g, h]))) *
    (D.assoc (L ![f * g, h * k]) (L ![f, g]) (σ (f * g) (L ![h, k])) /
      D.assoc (L ![f, g * h * k]) (σ f (L ![g, h * k])) (σ (f * g) (L ![h, k]))) *
    (D.assoc (L ![f * g * h, k]) (L ![f * g, h]) (L ![f, g]) /
      D.assoc (L ![f * g, h * k]) (σ (f * g) (L ![h, k])) (L ![f, g]))

/-- The coboundary of a cochain of degree 1, for an action `σ` on the values. -/
theorem coboundary_one_apply (l : (Fin 1 → G) → A) (f g : G) :
    mulAutCoboundary σ 1 l ![f, g] = σ f (l ![g]) * l ![f] / l ![f * g] := by
  have e0 : Fin.contractNth 0 (· * ·) ![f, g] = ![f * g] := by
    funext i; fin_cases i; simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![f, g] = ![f] := by
    funext i; fin_cases i; simp [Fin.contractNth]
  have e2 : (fun _ => g) = ![g] := by
    funext i; fin_cases i; rfl
  apply Additive.ofMul.injective
  simp [mulAutCoboundary, Fin.prod_univ_two, e0, e1, e2]
  abel

/-- The coboundary of a cochain of degree 2, for an action `σ` on the values. -/
theorem coboundary_two_apply (L : (Fin 2 → G) → A) (f g h : G) :
    mulAutCoboundary σ 2 L ![f, g, h] =
      σ f (L ![g, h]) * L ![f, g * h] / (L ![f, g] * L ![f * g, h]) := by
  have e0 : Fin.contractNth 0 (· * ·) ![f, g, h] = ![f * g, h] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![f, g, h] = ![f, g * h] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e2 : Fin.contractNth 2 (· * ·) ![f, g, h] = ![f, g] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  apply Additive.ofMul.injective
  simp [mulAutCoboundary, Fin.prod_univ_three, e0, e1, e2]
  abel

/-- The equation of a 2-cocycle, for an action `σ` on the values. -/
theorem cocycle_two {L : (Fin 2 → G) → A} (hL : mulAutCoboundary σ 2 L = 1) (f g h : G) :
    L ![f, g] * L ![f * g, h] = σ f (L ![g, h]) * L ![f, g * h] := by
  have h := congrFun hL ![f, g, h]
  rw [coboundary_two_apply, Pi.one_apply, div_eq_one] at h
  exact h.symm

/-- The 4-cochain of a 2-cocycle is a cocycle. -/
theorem coboundary_cochain {L : (Fin 2 → G) → A} (hL : mulAutCoboundary σ 2 L = 1) :
    mulAutCoboundary (1 : G →* MulAut M) 4 (D.cochain L) = 1 := by
  have hL' : (fun x => L ![x 0, x 1]) = L := by
    funext x; congr 1; funext i; fin_cases i <;> rfl
  funext x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
  have h := PontryaginWhitehead.cocycle D.isAbelianMulCocycle₃ D.tensor_assoc D.tensor_braid
    D.comp_tensor D.comp_assoc
    (ν := fun L f g h k => D.cochain (fun x => L (x 0) (x 1)) ![f, g, h, k])
    (fun _ _ _ _ _ => rfl) (L := fun f g => L ![f, g]) (cocycle_two hL)
    (x 0) (x 1) (x 2) (x 3) (x 4)
  simp only [hL'] at h
  rw [hx, PontryaginWhitehead.coboundary_four_apply, Pi.one_apply, div_eq_one]
  exact h

/-- The 4-cochains of cohomologous 2-cocycles are cohomologous. -/
theorem exists_cochain_eq {L L' : (Fin 2 → G) → A} (hL : mulAutCoboundary σ 2 L = 1)
    {l : (Fin 1 → G) → A} (hl : mulAutCoboundary σ 1 l = L⁻¹ * L') :
    ∃ ζ, mulAutCoboundary (1 : G →* MulAut M) 3 ζ = (D.cochain L)⁻¹ * D.cochain L' := by
  have hL' (L : (Fin 2 → G) → A) : (fun x => L ![x 0, x 1]) = L := by
    funext x; congr 1; funext i; fin_cases i <;> rfl
  obtain ⟨ζ, h⟩ := PontryaginWhitehead.exists_coboundary D.isAbelianMulCocycle₃ D.tensor_assoc
    D.tensor_braid D.comp_tensor D.comp_assoc
    (ν := fun L f g h k => D.cochain (fun x => L (x 0) (x 1)) ![f, g, h, k])
    (fun _ _ _ _ _ => rfl) (L := fun f g => L ![f, g]) (L' := fun f g => L' ![f, g])
    (l := fun f => l ![f]) (cocycle_two hL) (fun f g => by
      have h := congrFun hl ![f, g]
      rw [coboundary_one_apply, Pi.mul_apply, Pi.inv_apply, div_eq_iff_eq_mul, mul_assoc,
        eq_inv_mul_iff_mul_eq] at h
      rw [← h, mul_assoc, mul_comm (l ![f])])
  refine ⟨fun x => ζ (x 0) (x 1) (x 2), funext fun x => ?_⟩
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  have h := h (x 0) (x 1) (x 2) (x 3)
  simp only [hL'] at h
  rw [hx, PontryaginWhitehead.coboundary_three_apply, Pi.mul_apply, Pi.inv_apply, h,
    inv_mul_cancel_left]
  rfl

/-- The trivial action on the braided category of an abelian 3-cocycle. -/
def trivial (G : Type*) [Group G] (p : mulAbelianCocycles₃ A M) :
    PointedBraidedAction (1 : G →* MulAut A) M where
  assoc := p.1.1
  braid := p.1.2
  isAbelianMulCocycle₃ := p.2
  tensor := 1
  comp := 1
  tensor_assoc := by simp
  tensor_braid := by simp
  comp_tensor := by simp
  comp_assoc := by simp

end PointedBraidedAction

end ComplementaryLemmas

namespace groupCohomology

variable {G A M : Type*} [Group G] [CommGroup A] [CommGroup M] {σ : G →* MulAut A}

/-- The **Pontryagin–Whitehead function** `H²(G, A) → H⁴(G, M)` of an action of `G` by braided
functors on a braided category with group of objects `A` and automorphisms `M` of the unit.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Section 8.
Catalogue: rt-con-pontryagin-whitehead-quadratic-function-attached-graded-exte. -/
def pontryaginWhitehead (D : ComplementaryLemmas.PointedBraidedAction σ M) :
    MulCohomology σ 2 → MulCohomology (1 : G →* MulAut M) 4 :=
  Quotient.map' (fun L => ⟨D.cochain L.1, MonoidHom.mem_ker.2 (D.coboundary_cochain L.2)⟩)
    fun L L' h => by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at h ⊢
      obtain ⟨l, hl⟩ := h
      exact D.exists_cochain_eq L.2 hl

end groupCohomology
