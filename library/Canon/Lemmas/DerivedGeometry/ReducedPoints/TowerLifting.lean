import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulTower

/-!
# Maps from cell extensions into a pro-system with pro-zero homology

Let `F` and `C` be towers of commutative dg algebras and `φ : F ⟶ C` a map such that in degree zero
the kernel of `φ` consists of boundaries, in positive degrees the cycles of the kernel are
pro-zero, and above some degree `r` they bound at the same stage. Then for every stage `n` there is
a later stage `m` such that every map from a cell extension of `F m` to `C m` extending `φ` lifts,
after composing with the transition maps, to a map to `F n` extending the transition map.

For `F` the Koszul algebras of the powers of finitely many elements and `C` the quotients by the
powers this gives maps from the ordinary quotient by high powers to the derived quotient.

## Main results

* `CommDGAlgCat.exists_eventual_lift`
-/

universe u

open CategoryTheory Opposite DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {F C : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k} (φ : F ⟶ C)

/-- The cycles of the kernel of `φ` are pro-zero in degree `q`: those of a later stage bound in
the kernel at an earlier one. -/
def IsKernelProZero (q : ℤ) : Prop :=
  ∀ n, ∃ m, ∃ h : n ≤ m, ∀ z ∈ homogeneousCycles (F.obj (op m)) q,
    (φ.app (op m)).hom.toAlgHom z = 0 → ∃ c ∈ (F.obj (op n)).obj.deg (q + 1),
      (φ.app (op n)).hom.toAlgHom c = 0 ∧ (F.obj (op n)).obj.d c = (towerMap F h).hom.toAlgHom z

omit [Algebra ℚ k] in
/-- A map in a tower commutes with the transition maps. -/
theorem app_towerMap {n m : ℕ} (h : n ≤ m) (z : (F.obj (op m)).obj.carrier) :
    (φ.app (op n)).hom.toAlgHom ((towerMap F h).hom.toAlgHom z) =
      (towerMap C h).hom.toAlgHom ((φ.app (op m)).hom.toAlgHom z) :=
  congrArg (fun f : F.obj (op m) ⟶ C.obj (op n) => f.hom.toAlgHom z)
    (φ.naturality (homOfLE h).op)

/-- A chain of `K` moves from the stage `m` down to `n`, the last of which makes the cycles of the
kernel of degree `K - 2` bound, the one before those of degree `K - 3`, and so on. -/
def HasChain : ℕ → ℕ → ℕ → Prop
  | 0, n, m => n = m
  | K + 1, n, m => ∃ l, HasChain K l m ∧ ∃ h : n ≤ l,
      ∀ z ∈ homogeneousCycles (F.obj (op l)) ((K : ℤ) - 1),
        (φ.app (op l)).hom.toAlgHom z = 0 → ∃ c ∈ (F.obj (op n)).obj.deg (K : ℤ),
          (φ.app (op n)).hom.toAlgHom c = 0 ∧ (F.obj (op n)).obj.d c = (towerMap F h).hom.toAlgHom z

omit [Algebra ℚ k] in
/-- A chain goes from a later stage to an earlier one. -/
theorem HasChain.le {K n m : ℕ} (hc : HasChain φ K n m) : n ≤ m := by
  induction K generalizing n with
  | zero => exact le_of_eq hc
  | succ K ih => obtain ⟨l, hc', h, -⟩ := hc; exact h.trans (ih hc')

omit [Algebra ℚ k] in
/-- Chains of stages exist. -/
theorem exists_hasChain {K : ℕ} (hφ : ∀ q : ℕ, q < K → IsKernelProZero φ ((q : ℤ) - 1)) (n : ℕ) :
    ∃ m, n ≤ m ∧ HasChain φ K n m := by
  induction K generalizing n with
  | zero => exact ⟨n, le_rfl, rfl⟩
  | succ K ih =>
    obtain ⟨l, h, hl⟩ := hφ K (Nat.lt_succ_self K) n
    obtain ⟨m, hm, hc⟩ := ih (fun q hq => hφ q (hq.trans (Nat.lt_succ_self K))) l
    refine ⟨m, h.trans hm, l, hc, h, fun z hz hz₀ => ?_⟩
    simpa using hl z hz hz₀

variable (hF : ∀ (n : ℕ) (i : ℤ), i < 0 → ∀ a ∈ (F.obj (op n)).obj.deg i, a = 0)
  (hsurj : ∀ (n : ℕ) (i : ℤ), ∀ c ∈ (C.obj (op n)).obj.deg i,
    ∃ a ∈ (F.obj (op n)).obj.deg i, (φ.app (op n)).hom.toAlgHom a = c)

section

variable {n m : ℕ} {h : n ≤ m} {E : CellExtension (F.obj (op m))}
  {G : E.total ⟶ C.obj (op m)}

attribute [local instance] CellExtension.order

/-- Values on the cells at stage `n` lifting those of `G`, compatible with the differential on
the cells of degree less than `N`. -/
def IsPartialLift (G : E.total ⟶ C.obj (op m)) (h : n ≤ m) (N : ℕ)
    (y : E.Index → (F.obj (op n)).obj.carrier) : Prop :=
  ∃ hy : ∀ i, y i ∈ (F.obj (op n)).obj.deg (E.degree i : ℤ),
    (∀ i, (φ.app (op n)).hom.toAlgHom (y i) =
      (towerMap C h).hom.toAlgHom (G.hom.toAlgHom (E.gen i))) ∧
    ∀ i, E.degree i < N →
      (F.obj (op n)).obj.d (y i) = CellExtension.extend (towerMap F h) hy (E.val i)

/-- A partial lift projects to `G`. -/
theorem app_extend_eq (hG : E.incl ≫ G = φ.app (op m))
    {y : E.Index → (F.obj (op n)).obj.carrier}
    (hy : ∀ i, y i ∈ (F.obj (op n)).obj.deg (E.degree i : ℤ))
    (hφy : ∀ i, (φ.app (op n)).hom.toAlgHom (y i) =
      (towerMap C h).hom.toAlgHom (G.hom.toAlgHom (E.gen i)))
    (p : FreeExtension (F.obj (op m)) E.degree) :
    (φ.app (op n)).hom.toAlgHom (CellExtension.extend (towerMap F h) hy p) =
      (towerMap C h).hom.toAlgHom (G.hom.toAlgHom p) := by
  refine DFunLike.congr_fun (FreeExtension.algHom_ext
    (f := (φ.app (op n)).hom.toAlgHom.comp (CellExtension.extend (towerMap F h) hy))
    (g := ((G ≫ towerMap C h).hom.toAlgHom :
      FreeExtension (F.obj (op m)) E.degree →ₐ[k] _))
    (fun a => ?_) fun i => ?_) p
  · show (φ.app (op n)).hom.toAlgHom
      (CellExtension.extend (towerMap F h) hy (FreeExtension.monomial _ E.degree 0 a)) = _
    rw [CellExtension.extend_coeff, app_towerMap]
    exact congrArg _ (congrArg (fun f : F.obj (op m) ⟶ C.obj (op m) => f.hom.toAlgHom a) hG).symm
  · show (φ.app (op n)).hom.toAlgHom
      (CellExtension.extend (towerMap F h) hy (FreeExtension.gen _ E.degree i)) = _
    rw [CellExtension.extend_gen]
    exact hφy i

/-- Pushing the extension of values is the extension of the pushed values. -/
theorem towerMap_extend {l : ℕ} (h' : l ≤ n) {y : E.Index → (F.obj (op n)).obj.carrier}
    (hy : ∀ i, y i ∈ (F.obj (op n)).obj.deg (E.degree i : ℤ))
    (p : FreeExtension (F.obj (op m)) E.degree) :
    (towerMap F h').hom.toAlgHom (CellExtension.extend (towerMap F h) hy p) =
      CellExtension.extend (towerMap F (h'.trans h))
        (fun i => (towerMap F h').hom.map_mem (hy i)) p :=
  DFunLike.congr_fun (FreeExtension.algHom_ext
    (f := (towerMap F h').hom.toAlgHom.comp (CellExtension.extend (towerMap F h) hy))
    (g := CellExtension.extend (towerMap F (h'.trans h)) fun i =>
      (towerMap F h').hom.map_mem (hy i))
    (fun a => (congrArg _ (CellExtension.extend_coeff (towerMap F h) hy a)).trans
      ((towerMap_trans F h' h a).symm.trans (CellExtension.extend_coeff _ _ a).symm))
    fun i => by
      show (towerMap F h').hom.toAlgHom
          (CellExtension.extend (towerMap F h) hy (FreeExtension.gen _ E.degree i)) =
        CellExtension.extend (towerMap F (h'.trans h)) _ (FreeExtension.gen _ E.degree i)
      rw [CellExtension.extend_gen, CellExtension.extend_gen]) p

/-- A partial lift moves to an earlier stage. -/
theorem IsPartialLift.push {l : ℕ} (h' : l ≤ n) {N : ℕ}
    {y : E.Index → (F.obj (op n)).obj.carrier} (hy : IsPartialLift φ G h N y) :
    IsPartialLift φ G (h'.trans h) N fun i => (towerMap F h').hom.toAlgHom (y i) := by
  obtain ⟨hy, hφy, hd⟩ := hy
  refine ⟨fun i => (towerMap F h').hom.map_mem (hy i), fun i => ?_, fun i hi => ?_⟩
  · rw [app_towerMap, hφy, ← towerMap_trans]
  · rw [← (towerMap F h').hom.map_d, hd i hi]
    exact towerMap_extend h' hy (E.val i)

include hF in
/-- The next degree: after moving to a stage where the obstructions bound in the kernel, a partial
lift extends by one degree without changing the cells below it. -/
theorem IsPartialLift.exists_step (hG : E.incl ≫ G = φ.app (op m)) {l : ℕ} (h' : l ≤ n) {N : ℕ}
    (hker : ∀ z ∈ homogeneousCycles (F.obj (op n)) ((N : ℤ) - 1),
      (φ.app (op n)).hom.toAlgHom z = 0 → ∃ c ∈ (F.obj (op l)).obj.deg (N : ℤ),
        (φ.app (op l)).hom.toAlgHom c = 0 ∧
          (F.obj (op l)).obj.d c = (towerMap F h').hom.toAlgHom z)
    {y : E.Index → (F.obj (op n)).obj.carrier} (hy : IsPartialLift φ G h N y) :
    ∃ y', IsPartialLift φ G (h'.trans h) (N + 1) y' ∧
      ∀ i, E.degree i ≠ N → y' i = (towerMap F h').hom.toAlgHom (y i) := by
  obtain ⟨hy₁, hφy₁, hd₁⟩ := hy
  obtain ⟨hy₂, hφy₂, hd₂⟩ := IsPartialLift.push φ h' (G := G) (h := h) (N := N) ⟨hy₁, hφy₁, hd₁⟩
  have key : ∀ i, E.degree i = N → ∃ c ∈ (F.obj (op l)).obj.deg (E.degree i : ℤ),
      (φ.app (op l)).hom.toAlgHom c = 0 ∧
        (F.obj (op l)).obj.d c = (towerMap F h').hom.toAlgHom
          (CellExtension.extend (towerMap F h) hy₁ (E.val i) - (F.obj (op n)).obj.d (y i)) := by
    intro i hi
    rw [hi]
    refine hker _ ⟨?_, ?_⟩ ?_
    · rw [← hi]
      exact sub_mem (CellExtension.extend_mem_deg _ hy₁ (E.val_mem i))
        ((F.obj (op n)).obj.d_mem (hy₁ i))
    · show (F.obj (op n)).obj.d _ = 0
      rw [map_sub, (F.obj (op n)).obj.d_d, sub_zero, ← CellExtension.extend_d E _ hy₁ (hF m)
        (fun j hj => hd₁ j (by omega)) (E.val_mem i)]
      exact (congrArg _ (E.d_val i)).trans (map_zero _)
    · rw [map_sub, app_extend_eq φ hG hy₁ hφy₁, (φ.app (op n)).hom.map_d, hφy₁, ← E.d_gen i,
        G.hom.map_d, (towerMap C h).hom.map_d, sub_self]
  choose c hc hc₀ hcd using key
  let y' : E.Index → (F.obj (op l)).obj.carrier := fun i =>
    if hi : E.degree i = N then (towerMap F h').hom.toAlgHom (y i) + c i hi
    else (towerMap F h').hom.toAlgHom (y i)
  have hy' : ∀ i, y' i ∈ (F.obj (op l)).obj.deg (E.degree i : ℤ) := fun i => by
    by_cases hi : E.degree i = N
    · simpa [y', hi] using add_mem (hy₂ i) (hc i hi)
    · simpa [y', hi] using hy₂ i
  have hlow : ∀ i, E.degree i ≤ N →
      CellExtension.extend (towerMap F (h'.trans h)) hy' (E.val i) =
        CellExtension.extend (towerMap F (h'.trans h)) hy₂ (E.val i) := fun i hi =>
    CellExtension.extend_congr E _ hy' (hF m) hy₂
      (fun j hj => dif_neg (by omega)) (E.val_mem i)
  have hpush : ∀ p : FreeExtension (F.obj (op m)) E.degree, (towerMap F h').hom.toAlgHom
      (CellExtension.extend (towerMap F h) hy₁ p) =
        CellExtension.extend (towerMap F (h'.trans h)) hy₂ p := towerMap_extend h' hy₁
  refine ⟨y', ⟨hy', fun i => ?_, fun i hi => ?_⟩, fun i hi => dif_neg hi⟩
  · by_cases hi : E.degree i = N
    · simp [y', hi, map_add, hc₀ i hi, hφy₂ i]
    · simp [y', hi, hφy₂ i]
  · rw [hlow i (by omega)]
    by_cases hi' : E.degree i = N
    · rw [show y' i = (towerMap F h').hom.toAlgHom (y i) + c i hi' from dif_pos hi', map_add,
        hcd i hi', map_sub, hpush, ← (towerMap F h').hom.map_d]
      exact add_sub_cancel _ _
    · rw [show y' i = (towerMap F h').hom.toAlgHom (y i) from dif_neg hi']
      exact hd₂ i (by omega)

include hF hsurj in
/-- A chain of stages gives a partial lift up to its length. -/
theorem exists_isPartialLift (hG : E.incl ≫ G = φ.app (op m)) {K : ℕ}
    (hc : HasChain φ K n m) : ∀ h : n ≤ m, ∃ y, IsPartialLift φ G h K y := by
  induction K generalizing n with
  | zero =>
    obtain rfl : n = m := hc
    intro h
    have hT : ∀ z, (towerMap C h).hom.toAlgHom z = z := fun z =>
      congrArg (fun f : C.obj (op n) ⟶ C.obj (op n) => f.hom.toAlgHom z) (C.map_id (op n))
    choose y hy hφy using fun i => hsurj n (E.degree i : ℤ) (G.hom.toAlgHom (E.gen i))
      (G.hom.map_mem (E.gen_mem i))
    exact ⟨y, hy, fun i => (hφy i).trans (hT _).symm, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨l, hc', h', hker⟩ := hc
    intro h
    obtain ⟨y, hy⟩ := ih hc' (hc'.le φ)
    obtain ⟨y', hy', -⟩ := hy.exists_step φ hF hG h' hker
    exact ⟨y', hy'⟩

end

include hF hsurj in
/-- **Eventual lifting.** For every stage `n` there is a stage `m` from which every map of a cell
extension to `C m` over `φ` lifts to a map to `F n` over the transition maps. -/
theorem exists_eventual_lift {r : ℕ} (hφ : ∀ q : ℕ, q ≤ r → IsKernelProZero φ ((q : ℤ) - 1))
    (htop : ∀ (n q : ℕ), r < q → ∀ z ∈ homogeneousCycles (F.obj (op n)) ((q : ℤ) - 1),
      (φ.app (op n)).hom.toAlgHom z = 0 → ∃ c ∈ (F.obj (op n)).obj.deg (q : ℤ),
        (φ.app (op n)).hom.toAlgHom c = 0 ∧ (F.obj (op n)).obj.d c = z) (n : ℕ) :
    ∃ m, ∃ h : n ≤ m, ∀ (E : CellExtension (F.obj (op m))) (G : E.total ⟶ C.obj (op m)),
      E.incl ≫ G = φ.app (op m) → ∃ γ : E.total ⟶ F.obj (op n),
        E.incl ≫ γ = towerMap F h ∧ γ ≫ φ.app (op n) = G ≫ towerMap C h := by
  obtain ⟨m, h, hc⟩ := exists_hasChain φ (K := r + 1) (fun q hq => hφ q (Nat.lt_succ_iff.1 hq)) n
  refine ⟨m, h, fun E G hG => ?_⟩
  obtain ⟨y₀, hy₀⟩ := exists_isPartialLift φ hF hsurj hG hc h
  have hid : ∀ z, (towerMap F (le_refl n)).hom.toAlgHom z = z := fun z =>
    congrArg (fun f : F.obj (op n) ⟶ F.obj (op n) => f.hom.toAlgHom z) (F.map_id (op n))
  have step : ∀ N y, IsPartialLift φ G h (r + 1 + N) y →
      ∃ y', IsPartialLift φ G h (r + 1 + (N + 1)) y' ∧
        ∀ i, E.degree i < r + 1 + N → y' i = y i := by
    intro N y hy
    obtain ⟨y', hy', heq⟩ := hy.exists_step φ hF hG (le_refl n) fun z hz hz₀ => by
      obtain ⟨c, h₁, h₂, h₃⟩ := htop n (r + 1 + N) (by omega) z hz hz₀
      exact ⟨c, h₁, h₂, h₃.trans (hid z).symm⟩
    exact ⟨y', hy', fun i hi => (heq i (by omega)).trans (hid _)⟩
  choose next hnext hstable using step
  let seq : ∀ N, {y // IsPartialLift φ G h (r + 1 + N) y} := fun N => Nat.rec
    (motive := fun N => {y // IsPartialLift φ G h (r + 1 + N) y}) ⟨y₀, hy₀⟩
    (fun N y => ⟨next N y.1 y.2, hnext N y.1 y.2⟩) N
  have stable : ∀ i M, E.degree i ≤ M → (seq M).1 i = (seq (E.degree i)).1 i := by
    intro i M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => exact (hstable M (seq M).1 (seq M).2 i (by omega)).trans ih
  let y : E.Index → (F.obj (op n)).obj.carrier := fun i => (seq (E.degree i)).1 i
  have hy : ∀ i, y i ∈ (F.obj (op n)).obj.deg (E.degree i : ℤ) := fun i => (seq _).2.choose i
  have hd : ∀ i, (F.obj (op n)).obj.d (y i) =
      CellExtension.extend (towerMap F h) hy (E.val i) := by
    intro i
    obtain ⟨hy₁, -, h₁⟩ := (seq (E.degree i)).2
    rw [CellExtension.extend_congr E (towerMap F h) hy (hF m) hy₁
      (fun j hj => (stable j (E.degree i) (by omega)).symm) (E.val_mem i)]
    exact h₁ i (by omega)
  refine ⟨CellExtension.lift (towerMap F h) hy hd, CellExtension.incl_lift _ hy hd,
    CellExtension.hom_ext ?_ fun i => ?_⟩
  · rw [← Category.assoc, CellExtension.incl_lift _ hy hd, ← Category.assoc, hG]
    exact φ.naturality (homOfLE h).op
  · show (φ.app (op n)).hom.toAlgHom ((CellExtension.lift _ hy hd).hom.toAlgHom (E.gen i)) = _
    rw [CellExtension.lift_gen _ hy hd]
    exact (seq _).2.choose_spec.1 i

end CommDGAlgCat
