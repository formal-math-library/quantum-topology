/-
Doubling strands in intertwiners.
-/
import Canon.Lemmas.HenningsSmall.Gadgets
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Doubling

/-!
# Doubled intertwiners

Doubling some strands of an intertwiner gives an intertwiner between the lists of parallels; its
matrix is the pull back of the matrix under the map from parallels to strands, and its image is
the double of the image.

## Main definitions

* `HenningsSmall.block`: the parallels of a strand.
* `HenningsSmall.Intertwiner.double`: the doubled intertwiner.

## Main results

* `HenningsSmall.CrossingReduction.ev_double`: the image of a doubled intertwiner.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Coalgebra

namespace HenningsSmall

open Canon.BraidBeads

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (d : Doubling n κ)

/-- The parallels of a strand, from left to right. -/
def block (p : Fin n) : List κ := if d.doubled p then [d.first p, d.second p] else [d.first p]

/-- The parallels of a list of strands. -/
def blocks (l : List (Fin n)) : List κ := l.flatMap (block d)

/-- A map from the parallels back to their strands. -/
structure IsParent (par : κ → Fin n) : Prop where
  first : ∀ p, par (d.first p) = p
  second : ∀ p, d.doubled p = true → par (d.second p) = p

variable {d}

omit [Fintype κ] [DecidableEq κ] in
/-- The parallels of a strand come back to it. -/
theorem IsParent.eq_of_mem {par : κ → Fin n} (h : IsParent d par) {p : Fin n} {x : κ}
    (hx : x ∈ block d p) : par x = p := by
  unfold block at hx
  split_ifs at hx with hd
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact h.first p
    · rw [List.mem_singleton.1 hx]
      exact h.second p hd
  · rw [List.mem_singleton.1 hx]
    exact h.first p

omit [Fintype κ] [DecidableEq κ] in
/-- The parallels of a strand are distinct. -/
theorem nodup_block (p : Fin n) : (block d p).Nodup := by
  unfold block
  split_ifs with hd
  · simp [d.first_ne_second p p hd]
  · simp

omit [Fintype κ] [DecidableEq κ] in
/-- The parallels of distinct strands are distinct. -/
theorem nodup_blocks {par : κ → Fin n} (h : IsParent d par) {l : List (Fin n)} (hl : l.Nodup) :
    (blocks d l).Nodup := by
  induction l with
  | nil => simp [blocks]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    rw [blocks, List.flatMap_cons]
    refine List.nodup_append.2 ⟨nodup_block p, ih hl, fun x hx y hy e => ?_⟩
    obtain ⟨t, ht, hy⟩ := List.mem_flatMap.1 hy
    subst e
    exact ne_of_mem_of_not_mem ht hp ((h.eq_of_mem hy).symm.trans (h.eq_of_mem hx))

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {q : kˣ}
  {𝒜 : ℤ → Submodule k A}

variable (d) in
omit [Fintype κ] in
/-- A bead on a doubled strand is the coproduct along its parallels. -/
theorem double_bead (p : Fin n) (a : A) :
    d.double k A (bead k p a) = coprodList k A (block d p) a := by
  rw [show bead k p a = single k p a from rfl, d.double_single]
  unfold block
  split_ifs with hd
  · rw [d.bead_of_doubled hd, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      coprodList_cons a, ← (ℛ k a).eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Algebra.TensorProduct.lift_tmul, coprodList_singleton]
      rfl
  · rw [d.bead_of_not_doubled hd, coprodList_singleton]
    rfl

variable (d) in
omit [Fintype κ] in
/-- The double of a coproduct along a list is the coproduct along the parallels. -/
theorem double_coprodList (l : List (Fin n)) (a : A) :
    d.double k A (coprodList k A l a) = coprodList k A (blocks d l) a :=
  comp_coprodList (d.double k A) LinearMap.id (fun _ => by simp) (fun _ => rfl) (block d)
    (fun p _ b => double_bead d p b) a

namespace CartanGrading

variable (D : CartanGrading q 𝒜)

/-- The double of Cartan factors. -/
theorem double_KzVec (hKz : ∀ z, comul (R := k) (D.Kz z) = D.Kz z ⊗ₜ[k] D.Kz z)
    {par : κ → Fin n} (h : IsParent d par) (hs : ∀ x, x ∈ block d (par x)) (v : Fin n → ℤ) :
    d.double k A (D.KzVec v) = D.KzVec fun x => v (par x) := by
  have key : ∀ s : Finset (Fin n), d.double k A (D.KzVec fun p => if p ∈ s then v p else 0) =
      D.KzVec fun x => if par x ∈ s then v (par x) else 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h1 : ∀ {μ : Type} [Fintype μ] [DecidableEq μ], D.KzVec (fun _ : μ => (0 : ℤ)) = 1 := by
        intro μ _ _
        simp only [CartanGrading.KzVec, D.Kz_zero]
        rfl
      simp [h1]
    | insert p s hp ih =>
      have e₁ : (fun r => if r ∈ insert p s then v r else 0) =
          (Pi.single p (v p) : Fin n → ℤ) + fun r => if r ∈ s then v r else 0 := by
        funext r
        rcases eq_or_ne r p with rfl | hr
        · simp [hp]
        · simp [hr]
      have e₂ : (fun x => if par x ∈ insert p s then v (par x) else 0) =
          (fun x => if par x = p then v p else 0) +
            fun x => if par x ∈ s then v (par x) else 0 := by
        funext x
        rcases eq_or_ne (par x) p with e | hr
        · simp [hp, e]
        · simp [hr]
      have e₃ : D.KzVec (Pi.single p (v p) : Fin n → ℤ) = bead k p (D.Kz (v p)) := by
        rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
          CartanGrading.KzVec]
        refine congrArg _ (funext fun r => ?_)
        rcases eq_or_ne r p with rfl | hr
        · simp
        · simp [hr, D.Kz_zero]
      rw [e₁, e₂, D.KzVec_add, D.KzVec_add, map_mul, ih, e₃, double_bead]
      congr 1
      unfold block
      split_ifs with hd
      · rw [coprodList_cons _]
        have e : ∑ i ∈ (ℛ k (D.Kz (v p))).index, bead k (d.first p) ((ℛ k (D.Kz (v p))).left i) *
            coprodList k A [d.second p] ((ℛ k (D.Kz (v p))).right i) =
            pairMap k (d.first p) (d.second p) (D.Kz (v p) ⊗ₜ[k] D.Kz (v p)) := by
          rw [← hKz, ← (ℛ k (D.Kz (v p))).eq, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [pairMap_tmul, coprodList_singleton]; rfl
        rw [e, pairMap_tmul, bead, bead, PiTensorProduct.singleAlgHom_apply,
          PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
          CartanGrading.KzVec]
        refine congrArg _ (funext fun x => ?_)
        have hx : par x = p ↔ x = d.first p ∨ x = d.second p := ⟨fun e => by
          simpa [block, e, hd] using hs x, fun e => by
            rcases e with rfl | rfl
            exacts [h.first p, h.second p hd]⟩
        rcases eq_or_ne x (d.first p) with rfl | h₁
        · simp [h.first p, d.first_ne_second p p hd]
        · rcases eq_or_ne x (d.second p) with rfl | h₂
          · simp [h.second p hd, (d.first_ne_second p p hd).symm]
          · simp [h₁, h₂, hx, D.Kz_zero]
      · rw [coprodList_singleton, AlgHom.toLinearMap_apply, bead,
          PiTensorProduct.singleAlgHom_apply, CartanGrading.KzVec]
        refine congrArg _ (funext fun x => ?_)
        rcases eq_or_ne x (d.first p) with rfl | h₁
        · simp [h.first p]
        · have hx : par x ≠ p := fun e => h₁ (by simpa [block, e, hd] using hs x)
          simp [h₁, hx, D.Kz_zero]
  simpa using key Finset.univ

end CartanGrading

variable [GradedAlgebra 𝒜]

/-- The coproduct of a homogeneous element along a list is made of homogeneous tensors. -/
theorem coprodList_mem (hmem : ∀ (e : ℤ) (a : A), a ∈ 𝒜 e → comul (R := k) a ∈
    Submodule.span k {z : A ⊗[k] A | ∃ (e' : ℤ) (x y : A), x ∈ 𝒜 e' ∧ y ∈ 𝒜 (e - e') ∧
      z = x ⊗ₜ[k] y}) :
    ∀ {m : List κ}, m ≠ [] → m.Nodup → ∀ {e : ℤ} {a : A}, a ∈ 𝒜 e → coprodList k A m a ∈
      Submodule.span k {z : ⨂[k] _ : κ, A | ∃ (v : κ → ℤ) (b : κ → A), (∀ x, b x ∈ 𝒜 (v x)) ∧
        (∀ x, x ∉ m → v x = 0 ∧ b x = 1) ∧ ∑ x, v x = e ∧ z = PiTensorProduct.tprod k b}
  | [], hm, _, _, _, _ => (hm rfl).elim
  | [t], _, _, e, a, ha => by
    rw [coprodList_singleton]
    refine Submodule.subset_span ⟨Pi.single t e, Pi.mulSingle t a,
      CartanGrading.mulSingle_mem ha, fun x hx => ?_, by simp, rfl⟩
    simp [List.mem_singleton.not.1 hx]
  | t :: s :: m, _, hn, e, a, ha => by
    obtain ⟨htm, hn⟩ := List.nodup_cons.1 hn
    have e₀ : coprodList k A (t :: s :: m) a =
        LinearMap.mul' k _ (TensorProduct.map (bead k t).toLinearMap
          (coprodList k A (s :: m)) (comul (R := k) a)) := by
      rw [coprodList_cons a, ← (ℛ k a).eq, map_sum, map_sum]
      simp
    rw [e₀]
    generalize hz : comul (R := k) a = z
    have hz' := hz ▸ hmem e a ha
    clear hz e₀
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨e', x, y, hx, hy, rfl⟩ := hz
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
      have ih := coprodList_mem hmem (List.cons_ne_nil s m) hn hy
      generalize coprodList k A (s :: m) y = u at ih ⊢
      induction ih using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, b, hb, hv, hsum, rfl⟩ := hw
        rw [AlgHom.toLinearMap_apply, bead, PiTensorProduct.singleAlgHom_apply,
          PiTensorProduct.tprod_mul_tprod]
        refine Submodule.subset_span ⟨Pi.single t e' + v, Pi.mulSingle t x * b,
          fun r => SetLike.mul_mem_graded (CartanGrading.mulSingle_mem hx r) (hb r),
          fun r hr => ?_, ?_, rfl⟩
        · have hr' : r ≠ t ∧ r ∉ s :: m := by simpa [List.mem_cons] using hr
          obtain ⟨h₁, h₂⟩ := hv r hr'.2
          simp [h₁, h₂, hr'.1]
        · simp [Finset.sum_add_distrib, hsum]
      | zero => simp
      | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
      | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u w _ _ hu hw => rw [map_add, map_add]; exact add_mem hu hw
    | smul c u _ hu => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hu

/-- The pull back of a matrix from strands to parallels. -/
def pullMatrix (par : κ → Fin n) (X : Matrix (Fin n) (Fin n) ℤ) : Matrix κ κ ℤ :=
  Matrix.of fun x y => X (par x) (par y)

omit [Fintype κ] [DecidableEq κ] in
/-- A pull back of a symmetric matrix is symmetric. -/
theorem isSymm_pullMatrix (par : κ → Fin n) {X : Matrix (Fin n) (Fin n) ℤ} (hX : X.IsSymm) :
    (pullMatrix par X).IsSymm :=
  Matrix.IsSymm.ext fun x y => hX.apply (par x) (par y)

variable {D : CartanGrading q 𝒜}

/-- Doubling commutes with the conjugations. -/
theorem double_conjLinear (hmem : ∀ (e : ℤ) (a : A), a ∈ 𝒜 e → comul (R := k) a ∈
      Submodule.span k {z : A ⊗[k] A | ∃ (e' : ℤ) (x y : A), x ∈ 𝒜 e' ∧ y ∈ 𝒜 (e - e') ∧
        z = x ⊗ₜ[k] y})
    (hKz : ∀ z, comul (R := k) (D.Kz z) = D.Kz z ⊗ₜ[k] D.Kz z) {par : κ → Fin n}
    (h : IsParent d par) (hs : ∀ x, x ∈ block d (par x)) {X : Matrix (Fin n) (Fin n) ℤ}
    (hX : X.IsSymm) (y : ⨂[k] _ : Fin n, A) :
    d.double k A (D.conjLinear X y) = D.conjLinear (pullMatrix par X) (d.double k A y) := by
  suffices e : (d.double k A).comp (D.conj X hX) =
      (D.conj _ (isSymm_pullMatrix par hX)).comp (d.double k A) from AlgHom.congr_fun e y
  refine PiTensorProduct.algHom_ext fun p => AlgHom.ext fun a => ?_
  show d.double k A (D.conjLinear X (bead k p a)) =
    D.conjLinear (pullMatrix par X) (d.double k A (bead k p a))
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero (bead k p)]; simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | homogeneous a =>
    rename_i e
    rw [D.conjLinear_bead X a.2, map_smul, map_mul, D.double_KzVec hKz h hs, double_bead]
    have hm := coprodList_mem (k := k) hmem (m := block d p)
      (by unfold block; split_ifs <;> simp) (nodup_block p) a.2
    generalize coprodList k A (block d p) (a : A) = u at hm ⊢
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, b, hb, hv, hsum, rfl⟩ := hz
      rw [D.conjLinear_tprod _ hb]
      have hpush : ∀ g : Fin n → ℤ, ∑ x, g (par x) * v x = g p * e := fun g => by
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ block d p
        · rw [h.eq_of_mem hx]
        · simp [(hv x hx).1]
      have hXv : pullMatrix par X *ᵥ v = fun x => e * X (par x) p := by
        funext x
        simp only [mulVec, dotProduct, pullMatrix, of_apply]
        rw [hpush (X (par x)), mul_comm]
      rw [hXv]
      congr 2
      rw [dotProduct, ← hX.apply p p]
      calc -(e * e * X p p) = -(∑ x, (e * X (par x) p) * v x) := by
            rw [hpush fun t => e * X t p]
            ring
        _ = _ := congrArg _ (Finset.sum_congr rfl fun x _ => mul_comm _ _)
    | zero => simp
    | add u w _ _ hu hw => simp only [map_add, add_mul, smul_add, hu, hw]
    | smul c u _ hu => rw [map_smul, smul_mul_assoc, smul_comm, hu]

variable {H : Type*} [Ring H] [HopfAlgebra k H] {ℓ : ℕ} [NeZero ℓ]

/-- The doubled intertwiner. -/
def Intertwiner.double (r : CrossingReduction D H ℓ) {l l' : List (Fin n)} {par : κ → Fin n}
    (h : IsParent d par) (hs : ∀ x, x ∈ block d (par x)) (f : Intertwiner D l l') :
    Intertwiner D (blocks d l) (blocks d l') where
  Θ := d.double k A f.Θ
  X := pullMatrix par f.X
  isSymm := isSymm_pullMatrix par f.isSymm
  intertwines a := by
    rw [← double_coprodList, ← double_coprodList,
      ← double_conjLinear r.comul_mem r.comul_Kz h hs f.isSymm, ← map_mul, ← map_mul,
      f.intertwines]

namespace CrossingReduction

variable (r : CrossingReduction D H ℓ)

/-- The double of a diagonal element. -/
theorem double_diag (F : (Fin n → ZMod ℓ) → k) :
    d.double k H (r.diag F) = r.diag fun x => F fun p => ((block d p).map x).sum := by
  have hbead : ∀ p g, d.double k H (bead k p (r.π g)) =
      r.diag fun x => if ((block d p).map x).sum = g then 1 else 0 := by
    intro p g
    rw [double_bead]
    unfold block
    split_ifs with hd
    · have e : coprodList k H [d.first p, d.second p] (r.π g) =
          pairMap k (d.first p) (d.second p) (∑ y, r.π y ⊗ₜ[k] r.π (g - y)) := by
        rw [coprodList_cons _, ← r.comul_π, ← (ℛ k (r.π g)).eq, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [pairMap_tmul, coprodList_singleton]; rfl
      rw [e, map_sum]
      simp only [pairMap_tmul, r.bead_π, r.diag_mul]
      simp only [CartanReduction.diag]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Pi.mul_apply, mul_ite, mul_one, mul_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [Finset.sum_eq_single (x (d.first p))]
      · simp only [if_true, eq_sub_iff_add_eq']
      · intro y _ hy
        simp [hy.symm]
      · simp
    · rw [coprodList_singleton, AlgHom.toLinearMap_apply, r.bead_π]
      simp
  have hprod : ∀ (g : Fin n → ZMod ℓ) (l : List (Fin n)),
      (l.map fun p => r.diag (fun x : κ → ZMod ℓ =>
        if ((block d p).map x).sum = g p then (1 : k) else 0)).prod =
      r.diag fun x => if ∀ p ∈ l, ((block d p).map x).sum = g p then 1 else 0 := by
    intro g l
    induction l with
    | nil => simp [r.diag_one]
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons, ih, r.diag_mul]
      congr 1
      funext x
      by_cases hp : ((block d p).map x).sum = g p <;> simp [hp]
  have htprod : ∀ g : Fin n → ZMod ℓ, d.double k H (PiTensorProduct.tprod k fun p => r.π (g p)) =
      r.diag fun x => if (fun p => ((block d p).map x).sum) = g then 1 else 0 := by
    intro g
    rw [d.double_tprod, List.ofFn_eq_map,
      List.map_congr_left fun p _ => show d.bead k H p (r.π (g p)) = _ from
        ((d.double_single p _).symm.trans (hbead p (g p))), hprod]
    simp [funext_iff]
  simp only [CartanReduction.diag, map_sum, map_smul] at htprod ⊢
  simp only [htprod, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul]
  simp

/-- The double of the factor of a matrix. -/
theorem double_gauss {par : κ → Fin n} (h : IsParent d par) (hs : ∀ x, x ∈ block d (par x))
    (X : Matrix (Fin n) (Fin n) ℤ) :
    d.double k H (r.gauss X) = r.gauss (pullMatrix par X) := by
  rw [CartanReduction.gauss, r.double_diag, CartanReduction.gauss]
  congr 1
  funext x
  congr 2
  have key : ∀ g : Fin n → ZMod ℓ, ∑ p, ((block d p).map x).sum * g p =
      ∑ y, x y * g (par y) := by
    intro g
    rw [← Finset.sum_fiberwise (g := par) (f := fun y => x y * g (par y))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← List.sum_toFinset _ (nodup_block p), Finset.sum_mul]
    refine Finset.sum_congr ?_ fun y hy => by rw [(Finset.mem_filter.1 hy).2]
    ext y
    exact ⟨fun hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, h.eq_of_mem (List.mem_toFinset.1 hy)⟩,
      fun hy => List.mem_toFinset.2 ((Finset.mem_filter.1 hy).2 ▸ hs y)⟩
  simp only [dotProduct, mulVec, CartanReduction.modMatrix, map_apply, pullMatrix, of_apply]
  rw [key fun p => ∑ t, (X p t : ZMod ℓ) * ((block d t).map x).sum]
  refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
  simp only [mul_comm (X (par y) _ : ZMod ℓ)]
  exact key fun t => (X (par y) t : ZMod ℓ)

/-- The image of a doubled intertwiner is the double of the image. -/
theorem ev_double {l l' : List (Fin n)} {par : κ → Fin n} (h : IsParent d par)
    (hs : ∀ x, x ∈ block d (par x)) (f : Intertwiner D l l') :
    (f.double r h hs).ev r.toCartanReduction = d.double k H (f.ev r.toCartanReduction) := by
  rw [Intertwiner.ev, Intertwiner.ev, map_mul, r.double_gauss h hs]
  congr 1
  suffices e : (r.redPi κ).comp (d.double k A) = (d.double k H).comp (r.redPi (Fin n)) from
    AlgHom.congr_fun e f.Θ
  refine PiTensorProduct.algHom_ext fun p => AlgHom.ext fun a => ?_
  show r.redPi κ (d.double k A (bead k p a)) = d.double k H (r.redPi (Fin n) (bead k p a))
  rw [double_bead, r.redPi_bead, double_bead, r.redPi_coprodList]

end CrossingReduction

end HenningsSmall
