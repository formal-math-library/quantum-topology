import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic
import Canon.Lemmas.RingTheory.AffineDimension.Differentials

/-!
# Inverse images along smooth maps in terms of frames

Let `Φ` be a frame of `D` over `R`, `Ψ` one of `E` over an `R`-algebra `B`, and `ℓ : M → N` a
semilinear map from a `D`-module to an `E`-module that generates `N` over `B`, on which `∂'ᵢ` acts
by the chain rule `∂'ᵢ ℓ x = ∑ cᵢₗ ℓ (∂ₗ x)`.  If the matrix `c` has a left inverse, as the
Jacobian of a smooth map does, the images of a good filtration give a good filtration of `N`,
whose symbols are those of `M` pulled back and killed by the symbols of the vertical fields.  So
the inverse image of a holonomic module is holonomic.

## Main results

* `DifferentialFrame.Filtration.pullback`: the filtration of the inverse image.
* `DifferentialFrame.Filtration.IsGood.pullback`: it is good.
* `DifferentialFrame.HasCharDimLE.pullback_of_smooth`: inverse images of holonomic modules are
  holonomic.
-/

noncomputable section

open MvPolynomial

universe u

namespace DifferentialFrame

variable {R B : Type u} {D E M N : Type*} [CommRing R] [CommRing B] [Algebra R B] [Ring D] [Ring E]
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module E N] {n m : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E m} {c : Fin m → Fin n → B}
  {ℓ : M →+ N}
  (hcoeff : ∀ r x, ℓ (Φ.coeff r • x) = Ψ.coeff (algebraMap R B r) • ℓ x)
  (hop : ∀ i x, Ψ.op i • ℓ x = ∑ l, Ψ.coeff (c i l) • ℓ (Φ.op l • x))
  (hgen : AddSubgroup.closure (Set.range fun p : B × M => Ψ.coeff p.1 • ℓ p.2) = ⊤)

variable (Ψ ℓ) in
/-- The `B`-combinations of the images of a subgroup. -/
def pullbackSpan (s : AddSubgroup M) : AddSubgroup N :=
  AddSubgroup.closure ((fun p : B × M => Ψ.coeff p.1 • ℓ p.2) '' (Set.univ ×ˢ (s : Set M)))

theorem coeff_smul_mem_pullbackSpan {s : AddSubgroup M} (b : B) {x : M} (hx : x ∈ s) :
    Ψ.coeff b • ℓ x ∈ pullbackSpan Ψ ℓ s :=
  AddSubgroup.subset_closure ⟨(b, x), ⟨trivial, hx⟩, rfl⟩

theorem pullbackSpan_mono {s t : AddSubgroup M} (h : s ≤ t) :
    pullbackSpan Ψ ℓ s ≤ pullbackSpan Ψ ℓ t :=
  AddSubgroup.closure_mono (Set.image_mono (Set.prod_mono le_rfl h))

theorem coeff_mul_smul_mem_pullbackSpan {s : AddSubgroup M} (b : B) {y : N}
    (hy : y ∈ pullbackSpan Ψ ℓ s) : Ψ.coeff b • y ∈ pullbackSpan Ψ ℓ s := by
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨⟨b', x⟩, ⟨-, hx⟩, rfl⟩ := hz
    rw [← mul_smul, ← map_mul]
    exact coeff_smul_mem_pullbackSpan _ hx
  | zero => rw [smul_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
  | neg p _ hp => rw [smul_neg]; exact neg_mem hp

namespace Filtration

variable (G : Φ.Filtration M)

omit [Algebra R B] in
include hop in
/-- A derivation of the frame raises the degree of the images by one. -/
theorem op_smul_mem_pullbackSpan (i : Fin m) {j : ℕ} {y : N}
    (hy : y ∈ pullbackSpan Ψ ℓ (G.level j)) :
    Ψ.op i • y ∈ pullbackSpan Ψ ℓ (G.level (j + 1)) := by
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩ := hz
    rw [← mul_smul, Ψ.op_coeff, add_smul, mul_smul, hop, Finset.smul_sum]
    refine add_mem (sum_mem fun l _ => ?_)
      (coeff_smul_mem_pullbackSpan _ (G.mono' (Nat.le_succ j) hx))
    rw [← mul_smul, ← map_mul, Nat.add_comm j 1]
    exact coeff_smul_mem_pullbackSpan _ (G.smul_mem' (a := 1) (Φ.op_mem_orderLT l) hx)
  | zero => rw [smul_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
  | neg p _ hp => rw [smul_neg]; exact neg_mem hp

omit [Algebra R B] in
include hop in
theorem opMonomial_smul_mem_pullbackSpan (α : Fin m →₀ ℕ) {j : ℕ} {y : N}
    (hy : y ∈ pullbackSpan Ψ ℓ (G.level j)) :
    Ψ.opMonomial α • y ∈ pullbackSpan Ψ ℓ (G.level (α.degree + j)) := by
  induction hd : α.degree generalizing α y j with
  | zero => rwa [(Finsupp.degree_eq_zero_iff α).1 hd, Ψ.opMonomial_zero, one_smul, Nat.zero_add]
  | succ d ih =>
    obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := α)
      (by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    rw [Ψ.opMonomial_add, Ψ.opMonomial_single, mul_smul, show d + 1 + j = d + (j + 1) by omega]
    exact ih β (G.op_smul_mem_pullbackSpan hop i hy) (by omega)

/-- The filtration of an inverse image by the combinations of the images of a filtration. -/
def pullback : Ψ.Filtration N where
  level j := pullbackSpan Ψ ℓ (G.level j)
  level_zero := by
    rw [pullbackSpan, AddSubgroup.closure_eq_bot_iff]
    rintro _ ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩
    rw [SetLike.mem_coe, G.level_zero, AddSubgroup.mem_bot] at hx
    show Ψ.coeff b • ℓ x = 0
    rw [show x = 0 from hx, map_zero, smul_zero]
  mono' _ _ h := pullbackSpan_mono (G.mono' h)
  exhaustive y := by
    have hy : y ∈ AddSubgroup.closure _ := hgen ▸ AddSubgroup.mem_top y
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨b, x⟩, rfl⟩ := hz
      exact (G.exhaustive x).imp fun j hj => coeff_smul_mem_pullbackSpan b hj
    | zero => exact ⟨0, zero_mem _⟩
    | add p q _ _ hp hq =>
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      exact ⟨max i j, add_mem (pullbackSpan_mono (G.mono' (le_max_left i j)) hi)
        (pullbackSpan_mono (G.mono' (le_max_right i j)) hj)⟩
    | neg p _ hp => exact hp.imp fun j hj => neg_mem hj
  smul_mem' {d j P y} hP hy := by
    obtain ⟨s, hs, rfl⟩ := hP
    change Ψ.nf s • y ∈ _
    refine polyLT_induction (P := fun s => Ψ.nf s • y ∈ pullbackSpan Ψ ℓ (G.level (d + j)))
      (by rw [map_zero, zero_smul]; exact zero_mem _)
      (fun p q hp hq => by rw [map_add, add_smul]; exact add_mem hp hq) (fun α b hα => ?_) hs
    rw [nf_monomial, mul_smul]
    exact coeff_mul_smul_mem_pullbackSpan b (pullbackSpan_mono (G.mono' (by omega))
      (G.opMonomial_smul_mem_pullbackSpan hop α hy))

omit [Algebra R B] in
theorem apply_mem_pullback_level {j : ℕ} {x : M} (hx : x ∈ G.level j) :
    ℓ x ∈ (G.pullback hop hgen).level j := by
  show ℓ x ∈ pullbackSpan Ψ ℓ (G.level j)
  simpa using coeff_smul_mem_pullbackSpan (Ψ := Ψ) (ℓ := ℓ) (1 : B) hx

/-- The classes of images. -/
def grPullback : G.Gr →+ (G.pullback hop hgen).Gr :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    (((G.pullback hop hgen).cls j).comp (AddMonoidHom.mk'
      (fun x : G.level (j + 1) =>
        (⟨ℓ x, G.apply_mem_pullback_level hop hgen x.2⟩ : (G.pullback hop hgen).level (j + 1)))
      fun x y => Subtype.ext (map_add ℓ (x : M) y)))
    fun _ hx => ((G.pullback hop hgen).cls_eq_zero_iff _).2
      (G.apply_mem_pullback_level hop hgen (AddSubgroup.mem_addSubgroupOf.1 hx))

omit [Algebra R B] in
theorem grPullback_cls (j : ℕ) (x : G.level (j + 1)) :
    G.grPullback hop hgen (G.cls j x) =
      (G.pullback hop hgen).cls j ⟨ℓ x, G.apply_mem_pullback_level hop hgen x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

omit [Algebra R B] in
/-- The classes of images generate. -/
theorem span_range_grPullback :
    Submodule.span (MvPolynomial (Fin m) B) (Set.range (G.grPullback hop hgen)) = ⊤ := by
  let H := G.pullback hop hgen
  refine eq_top_iff.2 fun y _ => ?_
  induction y using H.gr_induction with
  | zero => exact zero_mem _
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | cls j y =>
    obtain ⟨y, hy⟩ := y
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩ := hz
      have h : C b • H.cls j ⟨ℓ x, G.apply_mem_pullback_level hop hgen hx⟩ ∈
          Submodule.span (MvPolynomial (Fin m) B) (Set.range (G.grPullback hop hgen)) :=
        Submodule.smul_mem _ (C b) (Submodule.subset_span
          ⟨G.cls j ⟨x, hx⟩, G.grPullback_cls hop hgen j ⟨x, hx⟩⟩)
      rw [H.smul_cls (isHomogeneous_C _ b)] at h
      convert h using 1
      exact H.cls_congr (zero_add j).symm (by simp)
    | zero => exact (show H.cls j 0 ∈ _ by rw [map_zero]; exact zero_mem _)
    | add p q hp hq ihp ihq =>
      rw [show (⟨p + q, _⟩ : H.level (j + 1)) = ⟨p, hp⟩ + ⟨q, hq⟩ from rfl, map_add]
      exact add_mem (ihp trivial) (ihq trivial)
    | neg p hp ihp =>
      rw [show (⟨-p, _⟩ : H.level (j + 1)) = -⟨p, hp⟩ from rfl, map_neg]
      exact neg_mem (ihp trivial)

omit [Algebra R B] in
/-- A symbol kills the graded module if it kills the classes of images. -/
theorem mem_annihilator_pullback {t : MvPolynomial (Fin m) B}
    (h : ∀ y, t • G.grPullback hop hgen y = 0) :
    t ∈ Module.annihilator (MvPolynomial (Fin m) B) (G.pullback hop hgen).Gr := by
  refine Module.mem_annihilator.2 fun y => ?_
  have hy := (G.span_range_grPullback hop hgen).ge (Submodule.mem_top (x := y))
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨y, rfl⟩ := hz; exact h y
  | zero => exact smul_zero _
  | add p q _ _ hp hq => rw [smul_add, hp, hq, add_zero]
  | smul s p _ hp => rw [smul_comm, hp, smul_zero]

/-- The symbol of a linear combination of the derivations. -/
theorem nf_sum_C_mul_X (v : Fin m → B) :
    Ψ.nf (∑ i, C (v i) * X i) = ∑ i, Ψ.coeff (v i) * Ψ.op i := by
  simp [map_sum, nf_C_mul]

omit [Algebra R B] in
include hop in
/-- Such a combination acts on images through its values on the functions of the target. -/
theorem sum_smul_apply (v : Fin m → B) (x : M) :
    (∑ i, Ψ.coeff (v i) * Ψ.op i) • ℓ x =
      ∑ l, Ψ.coeff (∑ i, v i * c i l) • ℓ (Φ.op l • x) := by
  simp only [Finset.sum_smul, mul_smul, hop, Finset.smul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]

theorem isHomogeneous_sum_C_mul_X (v : Fin m → B) :
    (∑ i, C (v i) * X i : MvPolynomial (Fin m) B).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X B i).C_mul _

omit [Algebra R B] in
/-- The symbols of vertical fields kill the graded module. -/
theorem sum_C_mul_X_mem_annihilator_pullback {v : Fin m → B}
    (hv : ∀ l, ∑ i, v i * c i l = 0) :
    (∑ i, C (v i) * X i) ∈
      Module.annihilator (MvPolynomial (Fin m) B) (G.pullback hop hgen).Gr := by
  refine G.mem_annihilator_pullback hop hgen fun y => ?_
  induction y using G.gr_induction with
  | zero => rw [map_zero, smul_zero]
  | add p q hp hq => rw [map_add, smul_add, hp, hq, add_zero]
  | cls j x =>
    rw [grPullback_cls, (G.pullback hop hgen).smul_cls (isHomogeneous_sum_C_mul_X v),
      cls_eq_zero_iff]
    simp only [nf_sum_C_mul_X, sum_smul_apply hop, hv, map_zero, zero_smul,
      Finset.sum_const_zero]
    exact zero_mem _

variable {a : Fin n → Fin m → B}

/-- The map of symbols given by a left inverse of the Jacobian. -/
def symbolPullback (a : Fin n → Fin m → B) : MvPolynomial (Fin n) R →+* MvPolynomial (Fin m) B :=
  eval₂Hom ((C : B →+* MvPolynomial (Fin m) B).comp (algebraMap R B))
    fun l => ∑ i, C (a l i) * X i

@[simp]
theorem symbolPullback_C (a : Fin n → Fin m → B) (r : R) :
    symbolPullback a (C r) = C (algebraMap R B r) :=
  eval₂_C _ _ r

@[simp]
theorem symbolPullback_X (a : Fin n → Fin m → B) (l : Fin n) :
    symbolPullback (R := R) a (X l) = ∑ i, C (a l i) * X i :=
  eval₂_X _ _ l

variable (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)

include hcoeff hac in
/-- The classes of images are semilinear over the map of symbols. -/
theorem grPullback_smul (s : MvPolynomial (Fin n) R) (y : G.Gr) :
    G.grPullback hop hgen (s • y) = symbolPullback a s • G.grPullback hop hgen y := by
  induction s using MvPolynomial.induction_on generalizing y with
  | C r =>
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [symbolPullback_C, G.smul_cls (isHomogeneous_C _ r), grPullback_cls, grPullback_cls,
        (G.pullback hop hgen).smul_cls (isHomogeneous_C _ _)]
      exact (G.pullback hop hgen).cls_congr rfl (by simp [hcoeff])
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | mul_X p l hp =>
    rw [map_mul, mul_smul, mul_smul, hp]
    congr 1
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [symbolPullback_X, G.smul_cls (isHomogeneous_X R l), grPullback_cls, grPullback_cls,
        (G.pullback hop hgen).smul_cls (isHomogeneous_sum_C_mul_X _)]
      refine (G.pullback hop hgen).cls_congr rfl ?_
      classical
      change ℓ (Φ.nf (X l) • (x : M)) = Ψ.nf (∑ i, C (a l i) * X i) • ℓ (x : M)
      rw [nf_X, nf_sum_C_mul_X, sum_smul_apply hop]
      simp [hac, apply_ite Ψ.coeff, ite_smul]

include hcoeff hac in
/-- The filtration of an inverse image along a smooth map is good. -/
theorem IsGood.pullback {G : Φ.Filtration M} (hG : G.IsGood) :
    (G.pullback hop hgen).IsGood := by
  obtain ⟨s, hs⟩ := hG.fg_top
  classical
  refine ⟨⟨s.image (G.grPullback hop hgen), eq_top_iff.2 ?_⟩⟩
  rw [← G.span_range_grPullback hop hgen, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  have hy := hs.ge (Submodule.mem_top (x := y))
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul t p _ hp =>
    rw [G.grPullback_smul hcoeff hop hgen hac]
    exact Submodule.smul_mem _ _ hp

include hcoeff hac in
/-- The pulled back symbols of the annihilator kill the graded module. -/
theorem symbolPullback_mem_annihilator {s : MvPolynomial (Fin n) R}
    (hs : s ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr) :
    symbolPullback a s ∈
      Module.annihilator (MvPolynomial (Fin m) B) (G.pullback hop hgen).Gr :=
  G.mem_annihilator_pullback hop hgen fun y => by
    rw [← G.grPullback_smul hcoeff hop hgen hac, Module.mem_annihilator.1 hs, map_zero]

end Filtration

section Dimension

variable (k : Type u) [Field k] [CharZero k] [Algebra k R] [Algebra k B] [IsScalarTower k R B]
  [Algebra.FiniteType k R] [Algebra.FiniteType k B] {a : Fin n → Fin m → B}
  (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)

open KaehlerDifferential Filtration

include hcoeff hop hgen hac in
/-- **The inverse image of a holonomic module along a smooth map is holonomic**, in terms of
frames: `x` are functions of the target whose differentials combine through the Jacobian the
differentials of functions `w` of the source, which generate. -/
theorem HasCharDimLE.pullback_of_smooth (x : Fin n → R) (w : Fin m → B)
    (hw : Submodule.span B (Set.range fun i => KaehlerDifferential.D k B (w i)) = ⊤)
    (hx : ∀ l, KaehlerDifferential.D k B (algebraMap R B (x l)) = ∑ i, c i l • KaehlerDifferential.D k B (w i))
    (hM : Φ.HasCharDimLE M n) : Ψ.HasCharDimLE N m := by
  classical
  obtain ⟨G, hG, hdim⟩ := hM.exists_isGood
  refine hasCharDimLE_of_isGood (hG.pullback hcoeff hop hgen hac) fun P hP hle => ?_
  let θ : MvPolynomial (Fin n) R →ₐ[k] MvPolynomial (Fin m) B :=
    { symbolPullback a with
      commutes' := fun r => by
        show symbolPullback a (algebraMap k _ r) = _
        rw [IsScalarTower.algebraMap_apply k R, MvPolynomial.algebraMap_eq, symbolPullback_C,
          ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k B
            (MvPolynomial (Fin m) B), MvPolynomial.algebraMap_eq] }
  have hθ : ∀ s, θ s = symbolPullback a s := fun _ => rfl
  let p := P.comap θ
  have hp : p.IsPrime := Ideal.IsPrime.comap θ
  have hA : ringKrullDim (MvPolynomial (Fin n) R ⧸ p) ≤ n := hdim p hp fun s hs =>
    hle (G.symbolPullback_mem_annihilator hcoeff hop hgen hac hs)
  let f : MvPolynomial (Fin n) R ⧸ p →ₐ[k] MvPolynomial (Fin m) B ⧸ P :=
    Ideal.quotientMapₐ P θ le_rfl
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) R ⧸ p) (MvPolynomial (Fin m) B ⧸ P) :=
    .of_algHom f
  have : FaithfulSMul (MvPolynomial (Fin n) R ⧸ p) (MvPolynomial (Fin m) B ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      Ideal.quotientMap_injective
  let Q := MvPolynomial (Fin m) B ⧸ P
  -- the images of the variables are combinations of pulled back symbols
  have hX : ∀ i, Ideal.Quotient.mk P (X i) =
      ∑ l, algebraMap B Q (c i l) * algebraMap _ Q (Ideal.Quotient.mk p (X l)) := fun i => by
    let v : Fin m → B := fun i' => (if i' = i then 1 else 0) - ∑ l, c i l * a l i'
    have hv : ∀ j, ∑ i', v i' * c i' j = 0 := fun j => by
      simp only [v, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hac]
    have hmem := hle (G.sum_C_mul_X_mem_annihilator_pullback hop hgen hv)
    have e : (∑ i', C (v i') * X i') = (X i : MvPolynomial (Fin m) B) -
        ∑ l, C (c i l) * θ (X l) := by
      simp only [v, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (C (σ := Fin m)), map_one,
        map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        map_sum, map_mul, Finset.sum_mul, hθ, symbolPullback_X, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [e, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum] at hmem
    rw [hmem]
    exact Finset.sum_congr rfl fun l _ => map_mul (Ideal.Quotient.mk P) _ _
  let S : Submodule Q Ω[Q⁄k] := Submodule.span Q
    (Set.range (fun y => KaehlerDifferential.D k Q (algebraMap (MvPolynomial (Fin n) R ⧸ p) Q y)) ∪
      Set.range fun i => KaehlerDifferential.D k Q (algebraMap B Q (w i)))
  have hB : ∀ b, KaehlerDifferential.D k Q (algebraMap B Q b) ∈ S := fun b => by
    rw [← KaehlerDifferential.map_D k k B Q]
    suffices h : ∀ z ∈ Submodule.span B (Set.range fun i => KaehlerDifferential.D k B (w i)),
        KaehlerDifferential.map k k B Q z ∈ S from h _ (hw.ge Submodule.mem_top)
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span (.inr ⟨i, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul b' y _ hy =>
      rw [map_smul, ← algebraMap_smul Q b']
      exact Submodule.smul_mem _ _ hy
  have hspan : S = ⊤ := by
    rw [← top_le_iff, ← span_range_derivation k Q, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using MvPolynomial.induction_on with
    | C b => exact hB b
    | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
    | mul_X y i hy =>
      rw [map_mul, Derivation.leibniz, hX i, map_sum]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => ?_))
        (Submodule.smul_mem _ _ hy)
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨_, rfl⟩)))
        (Submodule.smul_mem _ _ (hB _))
  have hfin := Algebra.FiniteType.ringKrullDim_add_le_of_span_kaehler k hA
    (fun i => algebraMap B Q (w i)) (fun l => Ideal.Quotient.mk p (C (x l)))
    (fun i l => algebraMap B Q (c i l)) (fun l i => algebraMap B Q (a l i))
    (fun l l' => by
      rw [← (algebraMap B Q).map_one, ← (algebraMap B Q).map_zero, ← apply_ite, ← hac, map_sum]
      simp only [map_mul])
    (fun l => by
      have e : algebraMap (MvPolynomial (Fin n) R ⧸ p) Q (Ideal.Quotient.mk p (C (x l))) =
          algebraMap B Q (algebraMap R B (x l)) :=
        congrArg (Ideal.Quotient.mk P) (symbolPullback_C a (x l))
      have h := congrArg (KaehlerDifferential.map k k B Q) (hx l)
      rw [KaehlerDifferential.map_D, map_sum] at h
      rw [e, h]
      simp only [map_smul, KaehlerDifferential.map_D]
      exact Finset.sum_congr rfl fun i _ => (algebraMap_smul Q (c i l)
        (KaehlerDifferential.D k Q (algebraMap B Q (w i)))).symm)
    hspan
  obtain ⟨d, -, hd⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
    (A := MvPolynomial (Fin m) B ⧸ P)
  rw [hd] at hfin ⊢
  have : d + n ≤ n + m := by exact_mod_cast hfin
  exact_mod_cast (show d ≤ m by omega)

end Dimension

end DifferentialFrame
