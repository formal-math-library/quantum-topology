/-
The Khovanov complex of a union is the tensor product of those of its parts.
-/
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.StateBasis
import Canon.Lemmas.BarNatan.Union.ProductSign
import Canon.Lemmas.Homology.BasedTensor

/-!
# The Khovanov complex of a union of two records

Over a commutative ring the enhanced states of a union are the pairs of enhanced states of the
parts.  With the signs `BarNatan.OrientedTangleDiagram.Union.productSign` this pairing of bases
obeys the Leibniz rule: the complex of the union is the tensor product of those of the parts.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Union.pairIndex`: the enhanced state of two enhanced states.
* `BarNatan.OrientedTangleDiagram.Union.pairing`: the pairing of the complexes.
* `BarNatan.OrientedTangleDiagram.Union.isBasedPairing`: it is based.
-/

open CategoryTheory

noncomputable section

namespace BarNatan.OrientedTangleDiagram

variable (R : Type) [CommRing R]

/-- The entry of the cobordism of a state to itself is one at equal states and zero otherwise. -/
theorem khovanovEntry_cubeCob_self (D : OrientedTangleDiagram []) (s : D.State)
    (S S' : Finset (D.smoothing s).Loop) :
    (D.cubeCob s s).khovanovEntry S S' = if S = S' then 1 else 0 :=
  (congrArg (fun C => Cobordism.khovanovEntry C S S')
    (D.toTangleDiagram.cubeCob_self D.toTangleDiagram.hasComposedArcs s)).trans
      (Cobordism.khovanovEntry_id _ S S')

/-- The enhanced states of a layer. -/
abbrev EnhancedLayer (D : OrientedTangleDiagram []) (p : ℤ) : Type :=
  Σ s : D.LayerState p, Finset (D.smoothing s.1).Loop

namespace Union

variable {X Y Z : OrientedTangleDiagram []} (u : Union X Y Z)
  (soX : LinearOrder X.State) (soY : LinearOrder Y.State) (soZ : LinearOrder Z.State)

/-- The enhanced state of the union of two enhanced states. -/
def pairIndex (p q n : ℤ) (h : p + q = n) (a : X.EnhancedLayer p) (b : Y.EnhancedLayer q) :
    Z.EnhancedLayer n :=
  ⟨⟨u.state a.1.1 b.1.1, by
    rw [u.cubeHeight_state, Nat.cast_add, a.1.2, b.1.2, u.numNegative_eq, Nat.cast_add]
    omega⟩, u.loops a.2 b.2⟩

/-- The pairs of enhanced states of the parts, over all degrees of one sum, are the enhanced
states of the union. -/
theorem bijective_pairIndex (n : ℤ) :
    Function.Bijective fun x : Σ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
        X.EnhancedLayer pq.1.1 × Y.EnhancedLayer pq.1.2 =>
      u.pairIndex x.1.1.1 x.1.1.2 n x.1.2 x.2.1 x.2.2 := by
  constructor
  · rintro ⟨⟨⟨p, q⟩, h⟩, ⟨⟨s, hs⟩, S⟩, ⟨⟨t, ht⟩, T⟩⟩ ⟨⟨⟨p', q'⟩, h'⟩, ⟨⟨s', hs'⟩, S'⟩, ⟨⟨t', ht'⟩, T'⟩⟩ e
    have hst : u.state s t = u.state s' t' :=
      congrArg (fun z : Z.EnhancedLayer n => z.1.1) e
    obtain ⟨rfl, rfl⟩ := (u.state_inj).1 hst
    obtain rfl : p = p' := by simp only at hs hs'; omega
    obtain rfl : q = q' := by simp only at ht ht'; omega
    have hST : u.loops S T = u.loops S' T' := eq_of_heq (Sigma.mk.inj e).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((u.bijective_loops s t).1 (a₁ := (S, T)) (a₂ := (S', T')) hST)
    rfl
  · rintro ⟨⟨w, hw⟩, W⟩
    obtain ⟨s, t, rfl⟩ := u.exists_state w
    obtain ⟨⟨S, T⟩, rfl⟩ := (u.bijective_loops s t).2 W
    refine ⟨⟨⟨((cubeHeight s : ℤ) - X.numNegative, (cubeHeight t : ℤ) - Y.numNegative), ?_⟩,
      ⟨⟨s, by simp⟩, S⟩, ⟨⟨t, by simp⟩, T⟩⟩, rfl⟩
    rw [u.cubeHeight_state, Nat.cast_add, u.numNegative_eq, Nat.cast_add] at hw
    show (cubeHeight s : ℤ) - X.numNegative + ((cubeHeight t : ℤ) - Y.numNegative) = n
    omega

/-- The sign of a pair of enhanced states, read in the ring. -/
def pairSign (p q : ℤ) (a : X.EnhancedLayer p) (b : Y.EnhancedLayer q) : R :=
  (u.productSign a.1.1 b.1.1 : R)

theorem isUnit_pairSign (p q : ℤ) (a : X.EnhancedLayer p) (b : Y.EnhancedLayer q) :
    IsUnit (u.pairSign R p q a b) :=
  IsUnit.of_mul_eq_one _
    (by rw [pairSign, ← Int.cast_mul, u.productSign_mul_self, Int.cast_one])

/-- **The pairing of the complexes of the parts into that of the union.** -/
def pairing :
    CochainComplex.BilinearFamily (X.chainsOver R soX) (Y.chainsOver R soY) (Z.chainsOver R soZ) :=
  CochainComplex.basedPairing (stateBasis R soX) (stateBasis R soY) (stateBasis R soZ)
    u.pairIndex (u.pairSign R)

/-- The value of the pairing at two basis vectors. -/
theorem pairing_stateBasis (p q n : ℤ) (h : p + q = n) (a : X.EnhancedLayer p)
    (b : Y.EnhancedLayer q) :
    u.pairing R soX soY soZ p q n h (stateBasis R soX p a) (stateBasis R soY q b) =
      (u.productSign a.1.1 b.1.1 : R) • stateBasis R soZ n (u.pairIndex p q n h a b) :=
  CochainComplex.basedPairing_basis ..

open Classical in
/-- The coefficient of the value of the pairing at two chains at the enhanced state of two. -/
theorem repr_pairing (p q n : ℤ) (h : p + q = n) (x : (X.chainsOver R soX).X p)
    (y : (Y.chainsOver R soY).X q) (a : X.EnhancedLayer p) (b : Y.EnhancedLayer q) :
    (stateBasis R soZ n).repr (u.pairing R soX soY soZ p q n h x y) (u.pairIndex p q n h a b) =
      (u.productSign a.1.1 b.1.1 : R) *
        ((stateBasis R soX p).repr x a * (stateBasis R soY q).repr y b) := by
  have key : (u.pairing R soX soY soZ p q n h).compr₂
      ((Finsupp.lapply (u.pairIndex p q n h a b)).comp (stateBasis R soZ n).repr.toLinearMap) =
      (u.productSign a.1.1 b.1.1 : R) • ((LinearMap.mul R R).compl₁₂
        ((Finsupp.lapply a).comp (stateBasis R soX p).repr.toLinearMap)
        ((Finsupp.lapply b).comp (stateBasis R soY q).repr.toLinearMap)) := by
    refine (stateBasis R soX p).ext fun a' => (stateBasis R soY q).ext fun b' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      pairing_stateBasis, map_smul, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hab : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · have hne : u.pairIndex p q n h a' b' ≠ u.pairIndex p q n h a b := fun e => hab (by
        have e' := (u.bijective_pairIndex n).1
          (a₁ := ⟨⟨(p, q), h⟩, a', b'⟩) (a₂ := ⟨⟨(p, q), h⟩, a, b⟩) e
        exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj e').2))
      rw [if_neg hne, mul_zero]
      rcases not_and_or.1 hab with h' | h' <;> simp [h']
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The value of the pairing has no coefficient at enhanced states of other degrees. -/
theorem repr_pairing_of_ne (p q n : ℤ) (h : p + q = n) (p' q' : ℤ) (h' : p' + q' = n) (hp : p ≠ p')
    (x : (X.chainsOver R soX).X p) (y : (Y.chainsOver R soY).X q) (a : X.EnhancedLayer p')
    (b : Y.EnhancedLayer q') :
    (stateBasis R soZ n).repr (u.pairing R soX soY soZ p q n h x y)
      (u.pairIndex p' q' n h' a b) = 0 := by
  have key : (u.pairing R soX soY soZ p q n h).compr₂
      ((Finsupp.lapply (u.pairIndex p' q' n h' a b)).comp (stateBasis R soZ n).repr.toLinearMap) =
      0 := by
    refine (stateBasis R soX p).ext fun a' => (stateBasis R soY q).ext fun b' => ?_
    have hne : u.pairIndex p q n h a' b' ≠ u.pairIndex p' q' n h' a b := fun e => hp
      (congrArg (fun z : (Σ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
          X.EnhancedLayer pq.1.1 × Y.EnhancedLayer pq.1.2) => z.1.1.1)
        ((u.bijective_pairIndex n).1 (a₁ := ⟨⟨(p, q), h⟩, a', b'⟩)
          (a₂ := ⟨⟨(p', q'), h'⟩, a, b⟩) e))
    simp [pairing_stateBasis, hne]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The differential of the union between two pairs of enhanced states. -/
theorem repr_d_pairIndex (p q n : ℤ) (h : p + q = n) (p' q' : ℤ) (h' : p' + q' = n + 1)
    (a : X.EnhancedLayer p) (b : Y.EnhancedLayer q) (a' : X.EnhancedLayer p')
    (b' : Y.EnhancedLayer q') :
    (stateBasis R soZ (n + 1)).repr (((Z.chainsOver R soZ).d n (n + 1)).hom
        (stateBasis R soZ n (u.pairIndex p q n h a b))) (u.pairIndex p' q' (n + 1) h' a' b') =
      if IsCubeEdge (u.state a.1.1 b.1.1) (u.state a'.1.1 b'.1.1) then
        ((cubeSign Fin.instLinearOrder (u.state a.1.1 b.1.1) (u.state a'.1.1 b'.1.1) *
          ((X.cubeCob a.1.1 a'.1.1).khovanovEntry a.2 a'.2 *
            (Y.cubeCob b.1.1 b'.1.1).khovanovEntry b.2 b'.2) : ℤ) : R)
      else 0 := by
  rw [← u.khovanovEntry_cubeCob_state a.2 b.2 a'.2 b'.2]
  exact repr_d_stateBasis R soZ n (u.pairIndex p q n h a b).1 (u.pairIndex p q n h a b).2
    (u.pairIndex p' q' (n + 1) h' a' b').1 (u.pairIndex p' q' (n + 1) h' a' b').2

/-- **The pairing obeys the Leibniz rule.** -/
theorem isPairing : CochainComplex.IsPairing (u.pairing R soX soY soZ) := by
  classical
  refine CochainComplex.IsPairing.of_basis (stateBasis R soX) (stateBasis R soY)
    fun p q n h a b => (stateBasis R soZ (n + 1)).repr.injective (Finsupp.ext fun z => ?_)
  obtain ⟨⟨s, hs⟩, S⟩ := a
  obtain ⟨⟨t, ht⟩, T⟩ := b
  obtain ⟨⟨⟨⟨p', q'⟩, h'⟩, ⟨⟨s', hs'⟩, S'⟩, ⟨⟨t', ht'⟩, T'⟩⟩, rfl⟩ :=
    (u.bijective_pairIndex (n + 1)).2 z
  simp only at h' hs' ht' ⊢
  rw [pairing_stateBasis, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_add,
    map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul]
  rw [u.repr_d_pairIndex R soZ p q n h p' q' h']
  by_cases h₁ : p' = p + 1
  · subst h₁
    obtain rfl : q' = q := by omega
    rw [u.repr_pairing_of_ne R soX soY soZ p (q' + 1) (n + 1) _ (p + 1) q' h' (by omega),
      mul_zero, add_zero]
    erw [u.repr_pairing R soX soY soZ (p + 1) q' (n + 1) h' _ _ ⟨⟨s', hs'⟩, S'⟩ ⟨⟨t', ht'⟩, T'⟩]
    rw [repr_d_stateBasis, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases he : IsCubeEdge s s' ∧ t = t'
    · obtain ⟨he, rfl⟩ := he
      rw [if_pos ((u.isCubeEdge_state_iff).2 (.inl ⟨he, rfl⟩)), if_pos he,
        khovanovEntry_cubeCob_self]
      by_cases hT : T = T'
      · subst hT
        rw [if_pos rfl, if_pos rfl, mul_one, mul_one, ← Int.cast_mul, ← Int.cast_mul]
        refine congrArg Int.cast ?_
        linear_combination ((X.cubeCob s s').khovanovEntry S S') *
          (u.productSign_mul_cubeSign_left t he)
      · have hne : (⟨⟨t, ht⟩, T⟩ : Y.EnhancedLayer q') ≠ ⟨⟨t, ht'⟩, T'⟩ := fun e =>
          hT (eq_of_heq (Sigma.mk.inj e).2)
        simp [hT, hne]
    · rw [if_neg fun hh => (u.isCubeEdge_state_iff.1 hh).elim he
        (fun hr => by obtain ⟨rfl, -⟩ := hr; omega)]
      rcases not_and_or.1 he with he | he
      · simp [he]
      · have hne : (⟨⟨t, ht⟩, T⟩ : Y.EnhancedLayer q') ≠ ⟨⟨t', ht'⟩, T'⟩ := fun e =>
          he (congrArg (fun z : Y.EnhancedLayer q' => z.1.1) e)
        simp [hne]
  by_cases h₂ : p' = p
  · subst h₂
    obtain rfl : q' = q + 1 := by omega
    rw [u.repr_pairing_of_ne R soX soY soZ (p' + 1) q (n + 1) _ p' (q + 1) h' (by omega),
      zero_add]
    erw [u.repr_pairing R soX soY soZ p' (q + 1) (n + 1) h' _ _ ⟨⟨s', hs'⟩, S'⟩ ⟨⟨t', ht'⟩, T'⟩]
    rw [repr_d_stateBasis, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases he : s = s' ∧ IsCubeEdge t t'
    · obtain ⟨rfl, he⟩ := he
      rw [if_pos ((u.isCubeEdge_state_iff).2 (.inr ⟨rfl, he⟩)), if_pos he,
        khovanovEntry_cubeCob_self]
      by_cases hS : S = S'
      · subst hS
        rw [if_pos rfl, if_pos rfl, one_mul, one_mul, ← Int.cast_mul, ← Int.cast_mul,
          ← Int.cast_mul]
        refine congrArg Int.cast ?_
        linear_combination ((Y.cubeCob t t').khovanovEntry T T') *
          (u.productSign_mul_cubeSign_right s he p' hs)
      · have hne : (⟨⟨s, hs⟩, S⟩ : X.EnhancedLayer p') ≠ ⟨⟨s, hs'⟩, S'⟩ := fun e =>
          hS (eq_of_heq (Sigma.mk.inj e).2)
        simp [hS, hne]
    · rw [if_neg fun hh => (u.isCubeEdge_state_iff.1 hh).elim
        (fun hl => by obtain ⟨⟨-, hl⟩, -⟩ := hl; omega) he]
      rcases not_and_or.1 he with he | he
      · have hne : (⟨⟨s, hs⟩, S⟩ : X.EnhancedLayer p') ≠ ⟨⟨s', hs'⟩, S'⟩ := fun e =>
          he (congrArg (fun z : X.EnhancedLayer p' => z.1.1) e)
        simp [hne]
      · simp [he]
  rw [u.repr_pairing_of_ne R soX soY soZ (p + 1) q (n + 1) _ p' q' h' (Ne.symm h₁),
    u.repr_pairing_of_ne R soX soY soZ p (q + 1) (n + 1) _ p' q' h' (Ne.symm h₂),
    if_neg fun hh => (u.isCubeEdge_state_iff.1 hh).elim
      (fun hl => by have := hl.1.2; simp only at this; omega)
      (fun hr => by have := congrArg cubeHeight hr.1; simp only at this; omega)]
  simp

/-- **The complex of a union is the based tensor product of those of the parts.** -/
theorem isBasedPairing :
    CochainComplex.IsBasedPairing (stateBasis R soX) (stateBasis R soY) (stateBasis R soZ)
      u.pairIndex (u.pairSign R) where
  isPairing := u.isPairing R soX soY soZ
  bijective := u.bijective_pairIndex
  isUnit := u.isUnit_pairSign R

end Union

end BarNatan.OrientedTangleDiagram
