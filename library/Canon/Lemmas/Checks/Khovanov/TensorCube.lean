/-
The cube of smoothings of a link diagram with tensor powers of an algebra at its vertices.
-/
import Canon.Khovanov.Lee
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Khovanov.IncidenceBridge
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The cube of a link diagram with tensor powers at its vertices

Let `A` be a commutative algebra with a map `Δ : A → A ⊗ A`.  Khovanov's construction puts the
tensor power of `A` over the circles at each smoothing of a diagram.  An edge of the cube changes
one crossing from the 0-smoothing to the 1-smoothing.  Its map multiplies the factors of two
circles that merge, applies `Δ` to the factor of a circle that splits and keeps the other factors.
The library writes these maps as matrices on smoothings with labelled circles.  This file computes
the matrix of an edge in a basis of `A`.

## Main definitions

* `Checks.TensorCube.edgeMap`: the map of an edge, between tensor powers.

## Main results

* `Checks.TensorCube.edgeMap_tprod_of_merge`, `Checks.TensorCube.edgeMap_tprod_of_split`: its two
  forms.
* `Checks.TensorCube.edgeMap_marking`: its matrix in a basis of `A`.
-/

open Diagram KhovanovB TensorProduct DirectSum Module

noncomputable section

namespace Checks.TensorCube

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

section Places

variable {ι κ X : Type*} [DecidableEq κ]

/-- The algebra map that puts an element in the tensor factor `k` and `1` in the others. -/
abbrev single (k : κ) : A →ₐ[R] ⨂[R] _ : κ, A :=
  PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) k

/-- The algebra map that puts the two factors of `A ⊗ A` in the tensor factors `k` and `l`. -/
abbrev pair (k l : κ) : A ⊗[R] A →ₐ[R] ⨂[R] _ : κ, A :=
  Algebra.TensorProduct.productMap (single k) (single l)

/-- A product of elements in single factors, factor by factor. -/
theorem prod_single_eq_tprod (s : Finset ι) (h : ι → κ) (v : ι → A) :
    ∏ i ∈ s, single (R := R) (h i) (v i) =
      PiTensorProduct.tprod R fun k => ∏ i ∈ s with h i = k, v i := by
  have e : (fun k => ∏ i ∈ s with h i = k, v i) =
      ∏ i ∈ s, Pi.mulSingle (M := fun _ : κ => A) (h i) (v i) := by
    funext k
    rw [Finset.prod_apply, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by simp [Pi.mulSingle_apply, eq_comm]
  rw [e, PiTensorProduct.tprod_prod]
  rfl

variable [Fintype ι] {f : X → ι} {g : X → κ} {p q : X} {h : ι → κ}

/-- When two indices `f p`, `f q` go to one place and the others to places of their own, the
factors at these two are multiplied and the others are kept. -/
theorem prod_single_of_merge (hfg : CubeCommutes.Refines f g p q) (hf : f.Surjective)
    (hg : g.Surjective) (hh : ∀ z, h (f z) = g z) {v : ι → A} {w : κ → A}
    (hp : w (g p) = v (f p) * v (f q)) (hw : ∀ z, f z ≠ f p → f z ≠ f q → w (g z) = v (f z)) :
    ∏ i, single (R := R) (h i) (v i) = PiTensorProduct.tprod R w := by
  classical
  rw [prod_single_eq_tprod]
  congr 1
  funext k
  obtain ⟨z, rfl⟩ := hg k
  by_cases hz : g z = g p
  · have hon : (Finset.univ.filter fun i => h i = g z) = {f p, f q} := by
      ext i
      obtain ⟨y, rfl⟩ := hf i
      simp [hh, hz, hfg.coarse_eq_iff]
    rw [hon, Finset.prod_pair hfg.1, hz, hp]
  · have hoff : (Finset.univ.filter fun i => h i = g z) = {f z} := by
      ext i
      obtain ⟨y, rfl⟩ := hf i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, Finset.mem_singleton]
      refine ⟨fun e => ?_, hfg.of_fine_eq⟩
      rcases (hfg.2.2 y z).1 e with e' | ⟨-, e'⟩
      · exact e'
      · exact absurd ((hfg.coarse_eq_iff z).2 e') hz
    rw [hoff, Finset.prod_singleton, hw z (fun e => hz ((hfg.coarse_eq_iff z).2 (.inl e)))
      fun e => hz ((hfg.coarse_eq_iff z).2 (.inr e))]

/-- When one index `f p` is replaced by two places `g p`, `g q` and the others go to places of
their own, the two places take the factors of a tensor and the others are kept. -/
theorem pair_mul_prod_single_of_split (hgf : CubeCommutes.Refines g f p q) (hf : f.Surjective)
    (hg : g.Surjective) (hh : ∀ z, f z ≠ f p → h (f z) = g z) [DecidableEq ι] {v : ι → A}
    {w : κ → A} (hw : ∀ z, f z ≠ f p → w (g z) = v (f z)) :
    pair (g p) (g q) (w (g p) ⊗ₜ[R] w (g q)) *
        ∏ i ∈ Finset.univ.erase (f p), single (R := R) (h i) (v i) =
      PiTensorProduct.tprod R w := by
  rw [prod_single_eq_tprod, Algebra.TensorProduct.productMap_apply_tmul]
  simp only [single, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext k
  obtain ⟨z, rfl⟩ := hg k
  simp only [Pi.mul_apply, MonoidHom.mulSingle_apply]
  have hno : ∀ z, f z = f p → (Finset.univ.erase (f p)).filter (fun i => h i = g z) = ∅ := by
    intro z hz
    ext i
    obtain ⟨y, rfl⟩ := hf i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.notMem_empty, iff_false, not_and]
    intro hy e
    exact hy ((hgf.of_fine_eq ((hh y hy).symm.trans e)).trans hz)
  by_cases hzp : g z = g p
  · rw [hno z (hgf.of_fine_eq hzp), hzp, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hgf.1]
    simp
  by_cases hzq : g z = g q
  · rw [hno z ((hgf.coarse_eq_iff z).2 (.inr hzq)), hzq, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne hgf.1.symm]
    simp
  have hz : f z ≠ f p := fun e => ((hgf.coarse_eq_iff z).1 e).elim hzp hzq
  have hon : (Finset.univ.erase (f p)).filter (fun i => h i = g z) = {f z} := by
    ext i
    obtain ⟨y, rfl⟩ := hf i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton]
    refine ⟨fun ⟨hy, e⟩ => hgf.of_fine_eq ((hh y hy).symm.trans e), fun e => ?_⟩
    rw [e]
    exact ⟨hz, hh z hz⟩
  rw [hon, Pi.mulSingle_eq_of_ne hzp, Pi.mulSingle_eq_of_ne hzq, Finset.prod_singleton, hw z hz]
  simp

end Places

section Edge

variable (Δ : A →ₗ[R] A ⊗[R] A) (D : PD)

/-- The circle of the smoothing `s'` through the first dart of a circle of the smoothing `s`. -/
def follow {D : PD} {s : D.State} (s' : D.State) : D.Circle s → D.Circle s' :=
  Sum.elim (fun d => D.dartCircle s' d.1) (D.loopCircle s')

/-- Where the tensor factor of a circle of the smoothing `s` goes when the crossing `c` is changed
to the 1-smoothing: to the circle that contains it, and through `Δ` to the two circles through `c`
if the circle splits. -/
def factor (s : D.State) (c : D.Crossing) (C : D.Circle s) :
    A →ₗ[R] ⨂[R] _ : D.Circle (Function.update s c true), A :=
  if D.dartCircle s (c, 0) = C ∧ D.dartCircle s (c, 2) = C then
    (pair (D.dartCircle _ (c, 0)) (D.dartCircle _ (c, 2))).toLinearMap ∘ₗ Δ
  else (single (follow _ C)).toLinearMap

/-- The map of the edge of the cube that leaves the smoothing `s` and changes the crossing `c`,
between the tensor powers of `A` over the circles. -/
def edgeMap (s : D.State) (c : D.Crossing) : (⨂[R] _ : D.Circle s, A) →ₗ[R]
    ⨂[R] _ : D.Circle (Function.update s c true), A :=
  PiTensorProduct.lift <|
    (MultilinearMap.mkPiAlgebra R (D.Circle s) _).compLinearMap (factor Δ D s c)

/-- The map of an edge on a pure tensor, as a product over the circles. -/
theorem edgeMap_tprod (s : D.State) (c : D.Crossing) (v : D.Circle s → A) :
    edgeMap Δ D s c (PiTensorProduct.tprod R v) = ∏ C, factor Δ D s c C (v C) := by
  simp [edgeMap]

variable {Δ D} {s : D.State} {c : D.Crossing}

/-- A circle and the one that follows it have an arc in common. -/
theorem exists_follow_eq (s' : D.State) (C : D.Circle s) :
    ∃ z : D.Edge, D.circleOf s z = C ∧ follow s' C = D.circleOf s' z := by
  rcases C with ⟨d, hd⟩ | l
  · exact ⟨D.edgeOf d, congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s d).2 hd)), rfl⟩
  · exact ⟨Sum.inr l, rfl, rfl⟩

/-- An edge of the cube merges two circles or splits one. -/
theorem mergeOrSplit (hs : s c = false) : CubeCommutes.MergeOrSplit (D.circleOf s)
    (D.circleOf (Function.update s c true)) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) :=
  (D.isPlanar.circleOf_merge_or_split s c hs).imp id fun h => ⟨h.2.1, h.1, h.2.2⟩

/-- On an edge that merges two circles the map multiplies their two factors and keeps the factors
of the other circles. -/
theorem edgeMap_tprod_of_merge (hs : s c = false)
    (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) {v : D.Circle s → A}
    {w : D.Circle (Function.update s c true) → A}
    (hp : w (D.dartCircle _ (c, 0)) = v (D.dartCircle s (c, 0)) * v (D.dartCircle s (c, 2)))
    (hw : ∀ z, D.circleOf s z ≠ D.dartCircle s (c, 0) → D.circleOf s z ≠ D.dartCircle s (c, 2) →
      w (D.circleOf _ z) = v (D.circleOf s z)) :
    edgeMap Δ D s c (PiTensorProduct.tprod R v) = PiTensorProduct.tprod R w := by
  have hfg := (mergeOrSplit hs).merge hne
  rw [edgeMap_tprod, ← prod_single_of_merge hfg (D.circleOf_surjective s)
    (D.circleOf_surjective _) (h := follow _) (fun z => ?_) hp hw]
  · refine Finset.prod_congr rfl fun C _ => ?_
    rw [factor, if_neg fun h => hne (h.1.trans h.2.symm)]
    rfl
  · obtain ⟨y, hy, hy'⟩ := exists_follow_eq (Function.update s c true) (D.circleOf s z)
    rw [hy', hfg.of_fine_eq hy]

/-- On an edge that splits a circle the map applies `Δ` to its factor and keeps the factors of the
other circles. -/
theorem edgeMap_tprod_of_split (hs : s c = false)
    (he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) {v : D.Circle s → A} {J : Type*}
    {t : Finset J} {a b : J → A} (hΔ : Δ (v (D.dartCircle s (c, 0))) = ∑ j ∈ t, a j ⊗ₜ b j)
    {w : J → D.Circle (Function.update s c true) → A}
    (ha : ∀ j, w j (D.dartCircle _ (c, 0)) = a j) (hb : ∀ j, w j (D.dartCircle _ (c, 2)) = b j)
    (hw : ∀ j z, D.circleOf s z ≠ D.dartCircle s (c, 0) →
      w j (D.circleOf _ z) = v (D.circleOf s z)) :
    edgeMap Δ D s c (PiTensorProduct.tprod R v) = ∑ j ∈ t, PiTensorProduct.tprod R (w j) := by
  have hgf := (mergeOrSplit hs).split he
  have hfollow : ∀ z, D.circleOf s z ≠ D.circleOf s (D.edgeOf (c, 0)) →
      follow (Function.update s c true) (D.circleOf s z) = D.circleOf _ z := fun z hz => by
    obtain ⟨y, hy, hy'⟩ := exists_follow_eq (Function.update s c true) (D.circleOf s z)
    rw [hy']
    rcases (hgf.2.2 y z).1 hy with h | ⟨h, -⟩
    · exact h
    · exact absurd (hy.symm.trans ((hgf.coarse_eq_iff y).2 h)) hz
  rw [edgeMap_tprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (D.dartCircle s (c, 0))),
    factor, if_pos ⟨rfl, he.symm⟩, LinearMap.comp_apply, hΔ, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pair_mul_prod_single_of_split hgf (D.circleOf_surjective s) (D.circleOf_surjective _)
    hfollow (hw j)]
  refine congrArg₂ _ (by rw [← ha j, ← hb j]; rfl) (Finset.prod_congr rfl fun C hC => ?_)
  rw [factor, if_neg fun h => Finset.ne_of_mem_erase hC h.1.symm]
  rfl

/-- The tensor of the labels of an enhanced state, in a basis of `A` indexed by the labels. -/
def marking (b : Basis Bool R A) (x : EnhancedState D) : ⨂[R] _ : D.Circle x.state, A :=
  PiTensorProduct.tprod R fun C => b (x.label C)

variable (b : Basis Bool R A)

/-- A labelling of the circles of the next smoothing that agrees with `ℓ` away from the crossing
`c`. -/
def nextLabel (ℓ : D.Circle s → Bool) (c : D.Crossing) :
    D.Circle (Function.update s c true) → Bool :=
  fun C => ℓ (D.circleOf s (Function.surjInv (D.circleOf_surjective _) C))

/-- **An edge of the cube in the basis of labels.** The map of an edge that leaves an enhanced
state has the matrix with the structure constants of `A` on the circles through the crossing and
equal labels on the others. -/
theorem edgeMap_marking (hs : s c = false) (ℓ : D.Circle s → Bool)
    {e : (D.Circle (Function.update s c true) → Bool) → R}
    (he : ∀ ℓ', e ℓ' = if ∀ z : D.Edge, D.circleOf s z ≠ D.dartCircle s (c, 0) →
        D.circleOf s z ≠ D.dartCircle s (c, 2) → ℓ' (D.circleOf _ z) = ℓ (D.circleOf s z) then
      (if D.dartCircle s (c, 0) = D.dartCircle s (c, 2) then
        (b.tensorProduct b).repr (Δ (b (ℓ (D.dartCircle s (c, 0)))))
          (ℓ' (D.dartCircle _ (c, 0)), ℓ' (D.dartCircle _ (c, 2)))
      else b.repr (b (ℓ (D.dartCircle s (c, 0))) * b (ℓ (D.dartCircle s (c, 2))))
        (ℓ' (D.dartCircle _ (c, 0)))) else 0) :
    edgeMap Δ D s c (marking b ⟨s, ℓ⟩) =
      ∑ ℓ' : D.Circle (Function.update s c true) → Bool, e ℓ' •
        marking b ⟨Function.update s c true, ℓ'⟩ := by
  set P := D.dartCircle (Function.update s c true) (c, 0)
  set Q := D.dartCircle (Function.update s c true) (c, 2)
  set L := nextLabel ℓ c
  by_cases hpq : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · have hgf := (mergeOrSplit hs).split hpq
    have hPQ : P ≠ Q := hgf.1
    have hL : ∀ z, L (D.circleOf _ z) = ℓ (D.circleOf s z) := fun z =>
      congrArg ℓ (hgf.of_fine_eq (Function.surjInv_eq (D.circleOf_surjective _) _))
    have hoff : ∀ z, D.circleOf s z ≠ D.dartCircle s (c, 0) →
        D.circleOf (Function.update s c true) z ≠ P ∧
          D.circleOf (Function.update s c true) z ≠ Q := fun z hz =>
      ⟨fun h => hz ((hgf.coarse_eq_iff z).2 (.inl h)),
        fun h => hz ((hgf.coarse_eq_iff z).2 (.inr h))⟩
    set r := (b.tensorProduct b).repr (Δ (b (ℓ (D.dartCircle s (c, 0)))))
    have hup : ∀ j k, (fun C => b (Function.update (Function.update L P j) Q k C)) =
        Function.update (Function.update (fun C => b (L C)) P (b j)) Q (b k) := fun j k => by
      funext C
      by_cases hQ : C = Q
      · subst hQ; simp
      by_cases hP : C = P
      · subst hP; simp [hQ]
      · simp [hP, hQ]
    rw [marking, edgeMap_tprod_of_split (J := Bool × Bool) (t := Finset.univ)
      (a := fun j => r j • b j.1) (b := fun j => b j.2)
      (w := fun j => Function.update (Function.update (fun C => b (L C)) P (r j • b j.1)) Q (b j.2))
      hs hpq ?_ (fun j => by rw [Function.update_of_ne hPQ, Function.update_self])
      (fun j => Function.update_self ..) fun j z hz => ?_]
    · refine Finset.sum_of_injOn (fun j => Function.update (Function.update L P j.1) Q j.2)
        (fun j _ k _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun ℓ' _ h => ?_) fun j _ => ?_
      · have h1 := congrFun h P
        have h2 := congrFun h Q
        simp only [Function.update_of_ne hPQ, Function.update_self] at h1 h2
        exact Prod.ext h1 h2
      · rw [he, if_neg, zero_smul]
        refine fun h' => h ⟨(ℓ' P, ℓ' Q), Finset.mem_coe.2 (Finset.mem_univ _), funext fun C => ?_⟩
        obtain ⟨z, rfl⟩ := D.circleOf_surjective _ C
        by_cases hQ : D.circleOf _ z = Q
        · rw [hQ]; exact Function.update_self ..
        by_cases hP : D.circleOf _ z = P
        · rw [hP]; exact (Function.update_of_ne hPQ ..).trans (Function.update_self ..)
        have hz : D.circleOf s z ≠ D.dartCircle s (c, 0) := fun e =>
          ((hgf.coarse_eq_iff z).1 e).elim hP hQ
        simp only [Function.update_of_ne hQ, Function.update_of_ne hP]
        rw [hL, h' z hz (hpq ▸ hz)]
      · rw [he, if_pos, if_pos hpq, marking, hup, Function.update_comm hPQ,
          MultilinearMap.map_update_smul, Function.update_comm hPQ.symm]
        · simp [Function.update_of_ne hPQ, Function.update_self, r, P, Q]
        · intro z hz hz'
          obtain ⟨h1, h2⟩ := hoff z hz
          rw [Function.update_of_ne h2, Function.update_of_ne h1, hL]
    · refine ((b.tensorProduct b).sum_repr _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [Basis.tensorProduct_apply', TensorProduct.smul_tmul']
    · obtain ⟨h1, h2⟩ := hoff z hz
      rw [Function.update_of_ne h2, Function.update_of_ne h1, hL]
  · have hfg := (mergeOrSplit hs).merge hpq
    have hoff : ∀ z, D.circleOf s z ≠ D.dartCircle s (c, 0) →
        D.circleOf s z ≠ D.dartCircle s (c, 2) →
          D.circleOf (Function.update s c true) z ≠ P := fun z hz hz' h =>
      ((hfg.coarse_eq_iff z).1 h).elim hz hz'
    have hL : ∀ z, D.circleOf s z ≠ D.dartCircle s (c, 0) →
        D.circleOf s z ≠ D.dartCircle s (c, 2) → L (D.circleOf _ z) = ℓ (D.circleOf s z) :=
      fun z hz hz' => by
        rcases (hfg.2.2 _ z).1 (Function.surjInv_eq (D.circleOf_surjective _) (D.circleOf _ z))
          with h | ⟨-, h | h⟩
        · exact congrArg ℓ h
        · exact absurd h hz
        · exact absurd h hz'
    set r := b.repr (b (ℓ (D.dartCircle s (c, 0))) * b (ℓ (D.dartCircle s (c, 2))))
    have hup : ∀ j, (fun C => b (Function.update L P j C)) =
        Function.update (fun C => b (L C)) P (b j) := fun j => by
      funext C
      by_cases hP : C = P
      · subst hP; simp
      · simp [hP]
    rw [marking, edgeMap_tprod_of_merge (w := Function.update (fun C => b (L C)) P (∑ j, r j • b j))
      hs hpq ?_ fun z hz hz' => ?_, MultilinearMap.map_update_sum]
    · refine Finset.sum_of_injOn (fun j => Function.update L P j)
        (fun j _ k _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun ℓ' _ h => ?_) fun j _ => ?_
      · simpa using congrFun h P
      · rw [he, if_neg, zero_smul]
        refine fun h' => h ⟨ℓ' P, Finset.mem_coe.2 (Finset.mem_univ _), funext fun C => ?_⟩
        obtain ⟨z, rfl⟩ := D.circleOf_surjective _ C
        by_cases hP : D.circleOf _ z = P
        · rw [hP]; exact Function.update_self ..
        have hz : D.circleOf s z ≠ D.dartCircle s (c, 0) ∧
            D.circleOf s z ≠ D.dartCircle s (c, 2) :=
          ⟨fun e => hP ((hfg.coarse_eq_iff z).2 (.inl e)),
            fun e => hP ((hfg.coarse_eq_iff z).2 (.inr e))⟩
        simp only [Function.update_of_ne hP]
        rw [hL z hz.1 hz.2, h' z hz.1 hz.2]
      · rw [he, if_pos, if_neg hpq, marking, hup, MultilinearMap.map_update_smul]
        · simp [r, P]
        · intro z hz hz'
          rw [Function.update_of_ne (hoff z hz hz'), hL z hz hz']
    · rw [b.sum_repr]
      exact Function.update_self ..
    · rw [Function.update_of_ne (hoff z hz hz'), hL z hz hz']

end Edge

end Checks.TensorCube
