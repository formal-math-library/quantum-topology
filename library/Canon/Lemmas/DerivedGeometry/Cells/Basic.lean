import Canon.Lemmas.DerivedGeometry.Cells.Extend

/-!
# Cell extensions of commutative dg algebras

A cell extension of a commutative dg algebra `B` over a `ℚ`-algebra adjoins a set of free
generators of natural degrees, with prescribed differentials. The generators may be attached in
any order, as long as the differential of each one is a cycle.

* `DerivedGeometry.CellExtension`: the generators and their differentials.
* `DerivedGeometry.CellExtension.total`: the extended algebra, with `incl` and `gen`.
* `DerivedGeometry.CellExtension.lift`: maps out of the extended algebra.
* `DerivedGeometry.CellExtension.ofCycles`: cells attached along cycles of `B`.
* `DerivedGeometry.CellExtension.exists_lift`: lifting against maps with acyclic common kernel.
-/

universe u w

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Free generators over `B` with prescribed differentials that square to zero. -/
structure CellExtension (B : CommDGAlgCat.{u} k) where
  /-- The index type of the generators. -/
  Index : Type u
  /-- The order in which monomials are written. -/
  order : LinearOrder Index
  /-- The degrees of the generators. -/
  degree : Index → ℕ
  /-- Their differentials. -/
  val : Index → FreeExtension B degree
  val_mem : ∀ i, val i ∈ FreeExtension.deg B degree ((degree i : ℤ) - 1)
  d_val : ∀ i, @FreeExtension.deriv k _ B Index degree order _ val val_mem (val i) = 0

namespace CellExtension

attribute [local instance] CellExtension.order

variable {B : CommDGAlgCat.{u} k} (E : CellExtension B)

/-- The extended algebra. -/
noncomputable def total : CommDGAlgCat.{u} k where
  obj :=
    { carrier := FreeExtension B E.degree
      deg := FreeExtension.deg B E.degree
      d := FreeExtension.deriv E.val_mem
      d_mem := FreeExtension.deriv_mem E.val_mem
      d_d := FreeExtension.deriv_deriv E.val_mem E.d_val
      d_mul := FreeExtension.deriv_mul E.val_mem }
  property := (freeExtension B E.degree).property

/-- The inclusion of `B`. -/
noncomputable def incl : B ⟶ E.total :=
  ObjectProperty.homMk
    { toAlgHom := (FreeExtension.incl B E.degree).hom.toAlgHom
      map_mem := (FreeExtension.incl B E.degree).hom.map_mem
      map_d := fun a => (FreeExtension.deriv_coeff E.val_mem a).symm }

/-- A generator. -/
noncomputable def gen (i : E.Index) : E.total.obj.carrier :=
  FreeExtension.gen B E.degree i

theorem gen_mem (i : E.Index) : E.gen i ∈ E.total.obj.deg (E.degree i : ℤ) :=
  FreeExtension.gen_mem i

theorem d_gen (i : E.Index) : E.total.obj.d (E.gen i) = E.val i :=
  FreeExtension.deriv_gen E.val_mem i

variable {E}

/-- Two maps out of an extension agree when they agree on `B` and on the generators. -/
theorem hom_ext {S : CommDGAlgCat.{u} k} {F F' : E.total ⟶ S} (hB : E.incl ≫ F = E.incl ≫ F')
    (hgen : ∀ i, F.hom.toAlgHom (E.gen i) = F'.hom.toAlgHom (E.gen i)) : F = F' :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (FreeExtension.algHom_ext
    (fun a => congrArg (fun G : B ⟶ S => G.hom.toAlgHom a) hB) hgen))

/-- Maps of algebras out of an extension agree when they agree on `B` and on the generators. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A] {φ ψ : E.total.obj.carrier →ₐ[k] A}
    (hB : ∀ a, φ (E.incl.hom.toAlgHom a) = ψ (E.incl.hom.toAlgHom a))
    (hgen : ∀ i, φ (E.gen i) = ψ (E.gen i)) : φ = ψ :=
  FreeExtension.algHom_ext hB hgen

/-- A map of graded algebras out of an extension that commutes with the differential and a
derivation `δ` of the target on `B` and on the generators does so everywhere. -/
theorem map_d {A : CommDGAlgCat.{u} k} (φ : E.total.obj.carrier →ₐ[k] A.obj.carrier)
    (hφ : ∀ {N : ℤ} {p : E.total.obj.carrier}, p ∈ E.total.obj.deg N → φ p ∈ A.obj.deg N)
    (δ : A.obj.carrier →ₗ[k] A.obj.carrier)
    (hδ : ∀ {N : ℤ} {x : A.obj.carrier} (y : A.obj.carrier), x ∈ A.obj.deg N →
      δ (x * y) = δ x * y + (N.negOnePow : ℤ) • (x * δ y))
    (hB : ∀ a, φ (E.incl.hom.toAlgHom (B.obj.d a)) = δ (φ (E.incl.hom.toAlgHom a)))
    (hgen : ∀ i, φ (E.total.obj.d (E.gen i)) = δ (φ (E.gen i))) (p : E.total.obj.carrier) :
    φ (E.total.obj.d p) = δ (φ p) :=
  FreeExtension.map_deriv E.val_mem φ hφ δ hδ hB
    (fun i => (congrArg φ (E.d_gen i)).symm.trans (hgen i)) p

section AlgLift

variable {A : CommDGAlgCat.{u} k} (φ : B.obj.carrier →ₐ[k] A.obj.carrier)
  (hφ : ∀ {N : ℤ} {a : B.obj.carrier}, a ∈ B.obj.deg N → φ a ∈ A.obj.deg N)
  {x : E.Index → A.obj.carrier} (hx : ∀ i, x i ∈ A.obj.deg (E.degree i : ℤ))

/-- The map of graded algebras out of an extension with given values on the generators. -/
noncomputable def algLift : E.total.obj.carrier →ₐ[k] A.obj.carrier :=
  FreeExtension.extend φ hφ hx

theorem algLift_incl (a : B.obj.carrier) :
    algLift φ hφ hx (E.incl.hom.toAlgHom a) = φ a :=
  FreeExtension.extend_coeff φ hφ hx a

theorem algLift_gen (i : E.Index) : algLift φ hφ hx (E.gen i) = x i :=
  FreeExtension.extend_gen φ hφ hx i

theorem algLift_mem {N : ℤ} {p : E.total.obj.carrier} (hp : p ∈ E.total.obj.deg N) :
    algLift φ hφ hx p ∈ A.obj.deg N :=
  FreeExtension.extend_mem_deg φ hφ hx hp

end AlgLift

variable {S : CommDGAlgCat.{u} k} (g : B ⟶ S) {y : E.Index → S.obj.carrier}
  (hy : ∀ i, y i ∈ S.obj.deg (E.degree i : ℤ))

/-- The map of graded algebras with given values on the generators. -/
noncomputable def extend : FreeExtension B E.degree →ₐ[k] S.obj.carrier :=
  FreeExtension.extend g.hom.toAlgHom g.hom.map_mem hy

theorem extend_coeff (a : B.obj.carrier) :
    extend g hy (FreeExtension.monomial B E.degree 0 a) = g.hom.toAlgHom a :=
  FreeExtension.extend_coeff g.hom.toAlgHom g.hom.map_mem hy a

theorem extend_gen (i : E.Index) : extend g hy (FreeExtension.gen B E.degree i) = y i :=
  FreeExtension.extend_gen g.hom.toAlgHom g.hom.map_mem hy i

theorem extend_monomial (e : E.Index →₀ ℕ) (a : B.obj.carrier) :
    extend g hy (FreeExtension.monomial B E.degree e a) =
      g.hom.toAlgHom a * orderedMonomial y e :=
  FreeExtension.extend_monomial g.hom.toAlgHom g.hom.map_mem hy e a

theorem extend_mem_deg {m : ℤ} {p : FreeExtension B E.degree}
    (hp : p ∈ FreeExtension.deg B E.degree m) : extend g hy p ∈ S.obj.deg m :=
  FreeExtension.extend_mem_deg g.hom.toAlgHom g.hom.map_mem hy hp

theorem extend_coeff_d (a : B.obj.carrier) :
    extend g hy (FreeExtension.monomial B E.degree 0 (B.obj.d a)) =
      S.obj.d (extend g hy (FreeExtension.monomial B E.degree 0 a)) := by
  rw [extend_coeff, extend_coeff, g.hom.map_d]

/-- The map with given values on the generators, compatible with their differentials. -/
noncomputable def lift (h : ∀ i, S.obj.d (y i) = extend g hy (E.val i)) : E.total ⟶ S :=
  ObjectProperty.homMk
    { toAlgHom := extend g hy
      map_mem := fun hp => extend_mem_deg g hy hp
      map_d := FreeExtension.map_deriv E.val_mem (extend g hy)
        (fun hp => extend_mem_deg g hy hp) S.obj.d S.obj.d_mul (extend_coeff_d g hy) fun i => by
        rw [← h i, extend_gen] }

variable (h : ∀ i, S.obj.d (y i) = extend g hy (E.val i))

theorem lift_gen (i : E.Index) : (lift g hy h).hom.toAlgHom (E.gen i) = y i :=
  extend_gen g hy i

theorem incl_lift : E.incl ≫ lift g hy h = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
    extend_coeff g hy a))

variable (E)

/-- The extension of a map in terms of the map. -/
theorem extend_eq (F : E.total ⟶ S) (hF : E.incl ≫ F = g)
    (hFy : ∀ i, F.hom.toAlgHom (E.gen i) = y i) (p : FreeExtension B E.degree) :
    extend g hy p = F.hom.toAlgHom p := by
  subst hF
  exact DFunLike.congr_fun (FreeExtension.algHom_ext
    (f := extend (E.incl ≫ F) hy) (g := (F.hom.toAlgHom : FreeExtension B E.degree →ₐ[k] _))
    (fun a => extend_coeff (E.incl ≫ F) hy a)
    fun i => (extend_gen (E.incl ≫ F) hy i).trans (hFy i).symm) p

section OfCycles

variable (B) {ι : Type u} (n : ι → ℕ) (z : ι → B.obj.carrier)
  (hz : ∀ i, z i ∈ B.obj.deg ((n i : ℤ) - 1)) (hdz : ∀ i, B.obj.d (z i) = 0)

/-- The extension by cells attached along cycles of `B`. -/
@[reducible] noncomputable def ofCycles : CellExtension B where
  Index := ι
  order := @linearOrderOfSTO ι WellOrderingRel _ (Classical.decRel _)
  degree := n
  val i := FreeExtension.monomial B n 0 (z i)
  val_mem i := FreeExtension.monomial_mem_deg (hz i) (by simp)
  d_val i := by
    let _ : LinearOrder ι := @linearOrderOfSTO ι WellOrderingRel _ (Classical.decRel _)
    rw [FreeExtension.deriv_coeff, hdz, map_zero]

variable {B}

/-- The map out of cells attached along cycles with given values on them. -/
noncomputable def liftCycles {S : CommDGAlgCat.{u} k} (g : B ⟶ S) {y : ι → S.obj.carrier}
    (hy : ∀ i, y i ∈ S.obj.deg (n i : ℤ)) (h : ∀ i, S.obj.d (y i) = g.hom.toAlgHom (z i)) :
    (ofCycles B n z hz hdz).total ⟶ S :=
  lift (E := ofCycles B n z hz hdz) g hy fun i => by
    rw [h i]
    exact (extend_coeff (E := ofCycles B n z hz hdz) g hy (z i)).symm

/-- The differential of a generator attached along a cycle is the cycle. -/
theorem ofCycles_d_gen (i : ι) : (ofCycles B n z hz hdz).total.obj.d ((ofCycles B n z hz hdz).gen i) =
    (ofCycles B n z hz hdz).incl.hom.toAlgHom (z i) :=
  d_gen (ofCycles B n z hz hdz) i

end OfCycles

section Connective

variable (hneg : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)

include hneg in
/-- An element of degree `m` is a sum of terms in the generators of degree at most `m`, over a
connective algebra. -/
theorem deg_induction {m : ℤ} {C : FreeExtension B E.degree → Prop}
    {p : FreeExtension B E.degree} (hp : p ∈ FreeExtension.deg B E.degree m) (zero : C 0)
    (add : ∀ p q, C p → C q → C (p + q))
    (mono : ∀ (e : E.Index →₀ ℕ) (a : B.obj.carrier),
      a ∈ B.obj.deg (m - FreeExtension.weight E.degree e) →
      (∀ i ∈ e.support, (E.degree i : ℤ) ≤ m) → C (FreeExtension.monomial B E.degree e a)) :
    C p := by
  refine FreeExtension.deg_induction hp zero add fun e a ha => ?_
  by_cases h : (FreeExtension.weight E.degree e : ℤ) ≤ m
  · exact mono e a ha fun i hi =>
      le_trans (Int.ofNat_le.2 (FreeExtension.degree_le_weight hi)) h
  · rw [hneg _ (by omega) a ha, map_zero]
    exact zero

include hneg in
/-- An extension of a connective algebra is connective. -/
theorem eq_zero_of_neg : ∀ m : ℤ, m < 0 → ∀ p ∈ E.total.obj.deg m, p = 0 := by
  intro m hm p hp
  exact deg_induction E hneg (C := fun p => p = 0) hp rfl (by rintro _ _ rfl rfl; exact add_zero _)
    fun e a ha _ => by rw [hneg _ (by omega) a ha, map_zero]

include hneg in
/-- A subalgebra that contains `B` and the generators of degree at most `m` contains the elements
of degree `m`, over a connective algebra. -/
theorem mem_of_mem_deg {m : ℤ} (A : Subalgebra k E.total.obj.carrier)
    (hB : ∀ a, E.incl.hom.toAlgHom a ∈ A) (hgen : ∀ i, (E.degree i : ℤ) ≤ m → E.gen i ∈ A)
    {p : E.total.obj.carrier} (hp : p ∈ E.total.obj.deg m) : p ∈ A :=
  deg_induction E hneg (C := fun p => (p : E.total.obj.carrier) ∈ A) hp (zero_mem _)
    (fun _ _ h h' => add_mem h h') fun e a _ he => by
      rw [FreeExtension.monomial_eq_mul, ← FreeExtension.orderedMonomial_gen]
      refine A.mul_mem (hB a) (list_prod_mem (S := A) fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact pow_mem (hgen i (he i ((Finset.mem_sort _).1 hi))) _

include hneg in
theorem extend_congr {y' : E.Index → S.obj.carrier}
    (hy' : ∀ i, y' i ∈ S.obj.deg (E.degree i : ℤ)) {m : ℤ}
    (hyy : ∀ i, (E.degree i : ℤ) ≤ m → y i = y' i) {p : FreeExtension B E.degree}
    (hp : p ∈ FreeExtension.deg B E.degree m) : extend g hy p = extend g hy' p :=
  deg_induction E hneg (C := fun p => extend g hy p = extend g hy' p) hp (by simp)
    (fun p q h h' => by rw [map_add, h, h', map_add]) fun e a _ he => by
      rw [extend_monomial, extend_monomial]
      refine congrArg (g.hom.toAlgHom a * ·) (congrArg List.prod (List.map_congr_left fun i hi => ?_))
      rw [hyy i (he i ((Finset.mem_sort _).1 hi))]

include hneg in
theorem extend_d {m : ℤ}
    (hd : ∀ i, (E.degree i : ℤ) ≤ m → S.obj.d (y i) = extend g hy (E.val i))
    {p : FreeExtension B E.degree} (hp : p ∈ FreeExtension.deg B E.degree m) :
    extend g hy (E.total.obj.d p) = S.obj.d (extend g hy p) :=
  deg_induction E hneg
    (C := fun p => extend g hy (FreeExtension.deriv E.val_mem p) = S.obj.d (extend g hy p)) hp
    (by simp) (fun p q h h' => by rw [map_add, map_add, h, h', map_add, map_add])
    fun e a _ he => FreeExtension.map_deriv_monomial E.val_mem (extend g hy)
      (fun hp => extend_mem_deg g hy hp) S.obj.d S.obj.d_mul (extend_coeff_d g hy)
      (fun i hi => by rw [← hd i (he i hi), extend_gen]) a

include hneg in
/-- **Lifting property of cell extensions** of a connective algebra. If the images of the
generators lift to `S` and every cycle of the common kernel bounds in the common kernel, then a
family of maps out of the extension lifts to a map into `S` that restricts to the given one. -/
theorem exists_lift {J : Type w} {C : J → CommDGAlgCat.{u} k} (φ : ∀ j, S ⟶ C j)
    (F : ∀ j, E.total ⟶ C j) (hF : ∀ j, E.incl ≫ F j = g ≫ φ j)
    (hext : ∀ i, ∃ b ∈ S.obj.deg (E.degree i : ℤ),
      ∀ j, (φ j).hom.toAlgHom b = (F j).hom.toAlgHom (E.gen i))
    (hker : ∀ (m : ℕ), ∀ b ∈ S.obj.deg ((m : ℤ) - 1), (∀ j, (φ j).hom.toAlgHom b = 0) →
      S.obj.d b = 0 → ∃ c ∈ S.obj.deg (m : ℤ), (∀ j, (φ j).hom.toAlgHom c = 0) ∧ S.obj.d c = b) :
    ∃ G : E.total ⟶ S, E.incl ≫ G = g ∧ ∀ j, G ≫ φ j = F j := by
  let IsGood (N : ℕ) (y : E.Index → S.obj.carrier) : Prop :=
    ∃ hy : ∀ i, y i ∈ S.obj.deg (E.degree i : ℤ),
      (∀ i j, (φ j).hom.toAlgHom (y i) = (F j).hom.toAlgHom (E.gen i)) ∧
        ∀ i, E.degree i < N → S.obj.d (y i) = extend g hy (E.val i)
  have proj : ∀ (y : E.Index → S.obj.carrier) (hy : ∀ i, y i ∈ S.obj.deg (E.degree i : ℤ)),
      (∀ i j, (φ j).hom.toAlgHom (y i) = (F j).hom.toAlgHom (E.gen i)) → ∀ j,
        ∀ p : FreeExtension B E.degree,
          (φ j).hom.toAlgHom (extend g hy p) = (F j).hom.toAlgHom p := by
    intro y hy hφ j p
    refine DFunLike.congr_fun (FreeExtension.algHom_ext
      (f := (φ j).hom.toAlgHom.comp (extend g hy))
      (g := ((F j).hom.toAlgHom : FreeExtension B E.degree →ₐ[k] _))
      (fun a => ?_) fun i => ?_) p
    · show (φ j).hom.toAlgHom (extend g hy (FreeExtension.monomial B E.degree 0 a)) = _
      rw [extend_coeff]
      exact (congrArg (fun G : B ⟶ C j => G.hom.toAlgHom a) (hF j)).symm
    · show (φ j).hom.toAlgHom (extend g hy (FreeExtension.gen B E.degree i)) = _
      rw [extend_gen]
      exact hφ i j
  have step : ∀ N y, IsGood N y → ∃ y', IsGood (N + 1) y' ∧ ∀ i, E.degree i < N → y' i = y i := by
    rintro N y ⟨hy, hφ, hd⟩
    have key : ∀ i, E.degree i = N → ∃ c ∈ S.obj.deg (E.degree i : ℤ),
        (∀ j, (φ j).hom.toAlgHom c = 0) ∧ S.obj.d (y i + c) = extend g hy (E.val i) := by
      intro i hi
      obtain ⟨c, hc, hc₀, hcd⟩ := hker (E.degree i)
        (extend g hy (E.val i) - S.obj.d (y i))
        (sub_mem (extend_mem_deg g hy (E.val_mem i)) (S.obj.d_mem (hy i))) (fun j => by
          rw [map_sub, proj y hy hφ j, ← E.d_gen i, (F j).hom.map_d, ← hφ i j, ← (φ j).hom.map_d,
            sub_self])
        (by
          rw [map_sub, S.obj.d_d, sub_zero,
            ← extend_d E g hy hneg (fun l hl => hd l (by omega)) (E.val_mem i)]
          exact (congrArg _ (E.d_val i)).trans (map_zero _))
      exact ⟨c, hc, hc₀, by rw [map_add, hcd, add_sub_cancel]⟩
    choose c hc hc₀ hcd using key
    let y' : E.Index → S.obj.carrier := fun i =>
      if h : E.degree i = N then y i + c i h else y i
    have hy' : ∀ i, y' i ∈ S.obj.deg (E.degree i : ℤ) := fun i => by
      by_cases h : E.degree i = N
      · simpa [y', h] using add_mem (hy i) (hc i h)
      · simpa [y', h] using hy i
    have hlow : ∀ i, E.degree i ≤ N → extend g hy' (E.val i) = extend g hy (E.val i) := fun i hi =>
      extend_congr E g hy' hneg hy (fun l hl => dif_neg (by omega)) (E.val_mem i)
    refine ⟨y', ⟨hy', fun i j => ?_, fun i hi => ?_⟩, fun i hi => dif_neg (by omega)⟩
    · by_cases h : E.degree i = N
      · simp [y', h, map_add, hc₀ i h j, hφ i j]
      · simp [y', h, hφ i j]
    · rw [hlow i (by omega)]
      by_cases h : E.degree i = N
      · simpa [y', h] using hcd i h
      · simpa [y', h] using hd i (by omega)
  choose y₀ hy₀ hφ₀ using hext
  choose next hnext hstable using step
  let seq : ∀ N, {y // IsGood N y} := fun N => Nat.rec
    (motive := fun N => {y // IsGood N y})
    ⟨y₀, hy₀, hφ₀, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    (fun N y => ⟨next N y.1 y.2, hnext N y.1 y.2⟩) N
  have stable : ∀ i M, E.degree i < M → (seq M).1 i = (seq (E.degree i + 1)).1 i := by
    intro i M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => exact (hstable M (seq M).1 (seq M).2 i hM).trans ih
  let y : E.Index → S.obj.carrier := fun i => (seq (E.degree i + 1)).1 i
  have hy : ∀ i, y i ∈ S.obj.deg (E.degree i : ℤ) := fun i => (seq _).2.choose i
  have hd : ∀ i, S.obj.d (y i) = extend g hy (E.val i) := by
    intro i
    obtain ⟨hy₁, -, h₁⟩ := (seq (E.degree i + 1)).2
    rw [extend_congr E g hy hneg hy₁
      (fun l hl => (stable l (E.degree i + 1) (by omega)).symm) (E.val_mem i)]
    exact h₁ i (Nat.lt_succ_self _)
  refine ⟨lift g hy hd, incl_lift g hy hd, fun j => hom_ext ?_ fun i => ?_⟩
  · rw [← Category.assoc, incl_lift g hy hd, hF j]
  · show (φ j).hom.toAlgHom ((lift g hy hd).hom.toAlgHom (E.gen i)) = _
    rw [lift_gen g hy hd]
    exact (seq _).2.choose_spec.1 i j

end Connective

end CellExtension

end DerivedGeometry
