import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.PiTensorProduct

/-!
# The bar cosimplicial algebra of a commutative bialgebra

For a commutative bialgebra `H` over a commutative ring `k`, the points `R ↦ (H →ₐ[k] R)` form a
monoid valued functor on commutative `k`-algebras under convolution; for a commutative Hopf
algebra it is the affine group scheme `G` of `H`.  The nerve of this monoid is the simplicial
presheaf whose value in degree `n` is `G(R)^n`, and it is corepresented by the cosimplicial
algebra whose term in degree `n` is the `n`-fold tensor power of `H`.  Its colimit as a prestack
is the classifying prestack of `G`.

## Main definitions

* `DerivedGeometry.intervalProd`: the product of the entries of a tuple over an interval.
* `DerivedGeometry.tensorPowerPoint`: the tautological points of the tensor powers of `H`.
* `DerivedGeometry.barCosimplicialAlgebra`: the cosimplicial algebra `⦋n⦌ ↦ H^⊗n`.
-/

universe u

open CategoryTheory Simplicial TensorProduct PiTensorProduct WithConv

namespace DerivedGeometry

section IntervalProd

variable {M : Type*} [Monoid M] {n : ℕ}

/-- The entry of a tuple at a natural number, and `1` beyond the end of the tuple. -/
def entry (g : Fin n → M) (i : ℕ) : M :=
  if h : i < n then g ⟨i, h⟩ else 1

/-- The product `g a * g (a + 1) * ⋯ * g (b - 1)` of the entries of a tuple over the half open
interval from `a` to `b`, in increasing order. -/
def intervalProd (g : Fin n → M) (a b : ℕ) : M :=
  ((List.range' a (b - a)).map (entry g)).prod

/-- The product over the empty interval is one. -/
@[simp]
theorem intervalProd_self (g : Fin n → M) (a : ℕ) : intervalProd g a a = 1 := by
  simp [intervalProd]

/-- The product over an interval with one element is the entry there. -/
theorem intervalProd_succ_self (g : Fin n → M) (i : Fin n) :
    intervalProd g i (i + 1) = g i := by
  simp [intervalProd, entry]

/-- Products over adjacent intervals multiply. -/
theorem intervalProd_mul (g : Fin n → M) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalProd g a b * intervalProd g b c = intervalProd g a c := by
  unfold intervalProd
  rw [← List.prod_append, ← List.map_append]
  have h : List.range' b (c - b) = List.range' (a + 1 * (b - a)) (c - b) := by
    rw [one_mul, Nat.add_sub_cancel' hab]
  rw [h, List.range'_append]
  congr 3
  omega

/-- Interval products commute with homomorphisms of monoids. -/
theorem map_intervalProd {N : Type*} [Monoid N] (f : M →* N) (g : Fin n → M) (a b : ℕ) :
    f (intervalProd g a b) = intervalProd (fun i => f (g i)) a b := by
  unfold intervalProd
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, entry]
  split
  · rfl
  · exact map_one f

/-- The tuple of interval products of `g` along a monotone map, as in the nerve of a monoid:
its entry at `i` is the product over the interval from `φ i` to `φ (i + 1)`. -/
def nervePullback {m : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (g : Fin n → M) (i : Fin m) : M :=
  intervalProd g (φ i.castSucc) (φ i.succ)

/-- Interval products of interval products are interval products. -/
theorem intervalProd_nervePullback {m : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (g : Fin n → M)
    (a : Fin (m + 1)) :
    ∀ b : Fin (m + 1), a ≤ b →
      intervalProd (nervePullback φ g) a b = intervalProd g (φ a) (φ b) := by
  intro b
  induction b using Fin.induction with
  | zero =>
    intro h
    obtain rfl : a = 0 := le_antisymm h (Fin.zero_le a)
    simp
  | succ b ih =>
    intro h
    rcases h.eq_or_lt with rfl | h
    · simp
    · have h' : a ≤ b.castSucc := Fin.le_castSucc_iff.mpr h
      have h₁ : (a : ℕ) ≤ b.castSucc := h'
      rw [← intervalProd_mul (nervePullback φ g) h₁ (by simp), ih h',
        show intervalProd (nervePullback φ g) (b.castSucc : ℕ) (b.succ : ℕ)
          = nervePullback φ g b from intervalProd_succ_self _ b]
      exact intervalProd_mul g (φ.monotone h') (φ.monotone Fin.castSucc_lt_succ.le)

end IntervalProd

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [Bialgebra k H]

/-- The `n`-fold tensor power of `H` as a commutative `k`-algebra. -/
abbrev tensorPower (n : ℕ) : Type u :=
  ⨂[k] _ : Fin n, H

/-- The `j`-th tautological point of the `n`-fold tensor power of `H`: the algebra map from `H`
to the `j`-th tensor factor, in the convolution monoid. -/
noncomputable def tensorPowerPoint {n : ℕ} (j : Fin n) :
    WithConv (H →ₐ[k] tensorPower k H n) :=
  toConv (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => H) j)

variable {k H}

/-- The algebra map out of a tensor power of `H` given by a family of algebra maps out of `H`
into a commutative algebra: a pure tensor goes to the product of the images of its factors. -/
noncomputable def tensorPowerLift {n : ℕ} {S : Type u} [CommRing S] [Algebra k S]
    (f : Fin n → WithConv (H →ₐ[k] S)) : tensorPower k H n →ₐ[k] S :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin n) S).compLinearMap fun i => (f i).ofConv.toLinearMap)
    (by simp)
    (fun x y => by simp [Finset.prod_mul_distrib])

/-- The lift of a family restricts to the family on the tensor factors. -/
@[simp]
theorem tensorPowerLift_comp_single {n : ℕ} {S : Type u} [CommRing S] [Algebra k S]
    (f : Fin n → WithConv (H →ₐ[k] S)) (i : Fin n) :
    (tensorPowerLift f).comp (PiTensorProduct.singleAlgHom i) = (f i).ofConv := by
  refine AlgHom.ext fun a => ?_
  have h : (tensorPowerLift f).comp (PiTensorProduct.singleAlgHom i) a
      = ∏ j, (f j).ofConv (MonoidHom.mulSingle (fun _ : Fin n => H) i a j) := by
    change PiTensorProduct.lift _ (tprod k (MonoidHom.mulSingle (fun _ : Fin n => H) i a)) = _
    rw [PiTensorProduct.lift.tprod]
    rfl
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Composition with an algebra map, as a homomorphism of convolution monoids of points. -/
noncomputable def mapPoints {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (h : S →ₐ[k] T) : WithConv (H →ₐ[k] S) →* WithConv (H →ₐ[k] T) where
  toFun f := toConv (h.comp f.ofConv)
  map_one' := by
    apply WithConv.ext
    refine AlgHom.ext fun a => ?_
    simp [AlgHom.convOne_def, Algebra.ofId_apply]
  map_mul' f g := by
    apply WithConv.ext
    exact AlgHom.comp_convMul_distrib h f g

variable (k H)

/-- The algebra map between tensor powers of `H` induced by a map of finite ordinals: on
points it is the map of nerves, which sends a tuple of points to its interval products. -/
noncomputable def barMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    tensorPower k H m →ₐ[k] tensorPower k H n :=
  tensorPowerLift (nervePullback φ (tensorPowerPoint k H))

theorem barMap_id (n : ℕ) : barMap k H (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = .id _ _ := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [barMap, tensorPowerLift_comp_single, AlgHom.id_comp]
  change (intervalProd (tensorPowerPoint k H) (i : ℕ) ((i : ℕ) + 1)).ofConv = _
  rw [intervalProd_succ_self]
  rfl

theorem barMap_comp {l m n : ℕ} (φ : Fin (l + 1) →o Fin (m + 1))
    (ψ : Fin (m + 1) →o Fin (n + 1)) :
    barMap k H (ψ.comp φ) = (barMap k H ψ).comp (barMap k H φ) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [AlgHom.comp_assoc, barMap, barMap, barMap, tensorPowerLift_comp_single,
    tensorPowerLift_comp_single]
  have h : ∀ j, mapPoints (tensorPowerLift (nervePullback ψ (tensorPowerPoint k H)))
      (tensorPowerPoint k H j) = nervePullback ψ (tensorPowerPoint k H) j := fun j => by
    apply WithConv.ext
    exact tensorPowerLift_comp_single _ j
  have h' := map_intervalProd (mapPoints (tensorPowerLift (nervePullback ψ (tensorPowerPoint k H))))
    (tensorPowerPoint k H) (φ i.castSucc) (φ i.succ)
  simp only [h] at h'
  refine Eq.trans ?_ (congrArg ofConv h').symm
  exact congrArg ofConv (intervalProd_nervePullback ψ (tensorPowerPoint k H) (φ i.castSucc)
    (φ i.succ) (φ.monotone Fin.castSucc_lt_succ.le)).symm

/-- The bar cosimplicial algebra of a commutative bialgebra `H` over `k`: its term in degree
`n` is the `n`-fold tensor power of `H`, and a map of ordinals acts so that, on the points with
values in any algebra `R`, it becomes the nerve of the convolution monoid `H →ₐ[k] R`.  For a
commutative Hopf algebra it corepresents the simplicial presheaf `⦋n⦌ ↦ G(R)^n` whose colimit
is the classifying prestack of the affine group `G`.

See more: standard notion (bar construction of the classifying space of a monoid, dually for coordinate rings)
Convention: a point of degree `n` is a tuple `(g_0, …, g_{n-1})` and the inner face `i` multiplies `g_{i-1} * g_i` in that order. -/
noncomputable def barCosimplicialAlgebra : SimplexCategory ⥤ CommAlgCat.{u} k where
  obj n := CommAlgCat.of k (tensorPower k H n.len)
  map φ := CommAlgCat.ofHom (barMap k H φ.toOrderHom)
  map_id n := by
    ext1
    exact barMap_id k H n.len
  map_comp φ ψ := by
    ext1
    exact barMap_comp k H φ.toOrderHom ψ.toOrderHom

variable {k H} {H' : Type u} [CommRing H'] [Bialgebra k H']

/-- Composition with a bialgebra map, as a homomorphism of convolution monoids of points. -/
noncomputable def pullbackPoints (f : H →ₐc[k] H') (S : Type u) [CommRing S] [Algebra k S] :
    WithConv (H' →ₐ[k] S) →* WithConv (H →ₐ[k] S) where
  toFun g := toConv (g.ofConv.comp (f : H →ₐ[k] H'))
  map_one' := by
    apply WithConv.ext
    refine AlgHom.ext fun a => ?_
    simp [AlgHom.convOne_def, Algebra.ofId_apply]
  map_mul' g g' := by
    apply WithConv.ext
    exact AlgHom.convMul_comp_bialgHom_distrib g g' f

/-- The algebra map between `n`-fold tensor powers given by a bialgebra map, factor by factor. -/
noncomputable def tensorPowerMap (f : H →ₐc[k] H') (n : ℕ) :
    tensorPower k H n →ₐ[k] tensorPower k H' n :=
  tensorPowerLift fun i => pullbackPoints f _ (tensorPowerPoint k H' i)

theorem tensorPowerMap_naturality (f : H →ₐc[k] H') {m n : ℕ}
    (φ : Fin (m + 1) →o Fin (n + 1)) :
    (tensorPowerMap f n).comp (barMap k H φ) = (barMap k H' φ).comp (tensorPowerMap f m) := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  rw [AlgHom.comp_assoc, AlgHom.comp_assoc, barMap, tensorPowerMap, tensorPowerMap,
    tensorPowerLift_comp_single, tensorPowerLift_comp_single]
  have h : ∀ j, mapPoints (tensorPowerLift fun i => pullbackPoints f _ (tensorPowerPoint k H' i))
      (tensorPowerPoint k H j) =
        pullbackPoints f (tensorPower k H' n) (tensorPowerPoint k H' j) := fun j => by
    apply WithConv.ext
    exact tensorPowerLift_comp_single _ j
  have h₁ := map_intervalProd
    (mapPoints (tensorPowerLift fun i : Fin n =>
      pullbackPoints f (tensorPower k H' n) (tensorPowerPoint k H' i)))
    (tensorPowerPoint k H) (φ i.castSucc) (φ i.succ)
  simp only [h] at h₁
  have h₂ := map_intervalProd (pullbackPoints f (tensorPower k H' n))
    (tensorPowerPoint k H') (φ i.castSucc) (φ i.succ)
  refine (congrArg ofConv (h₁.trans h₂.symm)).trans ?_
  have h₃ := tensorPowerLift_comp_single (nervePullback φ (tensorPowerPoint k H')) i
  change (nervePullback φ (tensorPowerPoint k H') i).ofConv.comp (f : H →ₐ[k] H') =
    (barMap k H' φ).comp ((PiTensorProduct.singleAlgHom i).comp (f : H →ₐ[k] H'))
  rw [← AlgHom.comp_assoc, barMap, h₃]

/-- The map of bar cosimplicial algebras induced by a map of bialgebras `H → H'`, factor by
factor; for Hopf algebras it corepresents the map of classifying prestacks induced by the
homomorphism of affine groups. -/
noncomputable def barCosimplicialAlgebraMap (f : H →ₐc[k] H') :
    barCosimplicialAlgebra k H ⟶ barCosimplicialAlgebra k H' where
  app n := CommAlgCat.ofHom (tensorPowerMap f n.len)
  naturality m n φ := by
    ext1
    exact tensorPowerMap_naturality f φ.toOrderHom

end DerivedGeometry
