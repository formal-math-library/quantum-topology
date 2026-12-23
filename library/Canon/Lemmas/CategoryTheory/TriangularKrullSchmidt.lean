/-
Indecomposable objects of a family with scalar endomorphisms and triangular morphisms.
-/
import Canon.Lemmas.Bicategory.Indecomposable
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A triangular family of objects with scalar endomorphisms

Let `R` be a principal ideal domain, `X i` a family of objects of an `R`-linear category and
`d i` an integer for every index such that

* every endomorphism of `X i` is a scalar multiple of the identity, and no nonzero multiple of
  the identity of `X i` vanishes;
* for `i ≠ j` with `d j ≤ d i` there is no nonzero morphism from `X i` to `X j`.

When `R` is a field the Krull–Schmidt theorem describes the direct summands of the finite direct
sums of such objects.  In general the endomorphism rings are not local, for example over the
integers, and the triangular shape of the morphisms takes the place of that theorem.

* `CategoryTheory.indecomposable_of_end_eq_smul_id`: an object whose endomorphisms are the
  scalar multiples of the identity, without torsion, is indecomposable.
* `CategoryTheory.eq_of_iso_of_triangular`: two isomorphic members of the family have the same
  index.
* `CategoryTheory.exists_iso_of_indecomposable_of_sum_comp_eq_id`: in a category in which
  idempotents split, an indecomposable object whose identity is a finite sum of morphisms through
  members of the family is isomorphic to one of these members.
-/

universe v u

namespace CategoryTheory

open Limits Idempotents

variable {R : Type*} [CommRing R] [IsDomain R]

/-- For a nonzero idempotent matrix `M` over a principal ideal domain there are vectors `x` and
`y` with `xᵀ M y = 1`: the image of `M` is a free module, and `y` is a member of a basis of it and
`x` the coordinate of `M z` along `y`. -/
theorem exists_dotProduct_mulVec_eq_one [IsPrincipalIdealRing R] {T : Type*} [Fintype T]
    [DecidableEq T] (M : Matrix T T R) (hM : M * M = M) (h0 : M ≠ 0) :
    ∃ x y : T → R, x ⬝ᵥ M.mulVec y = 1 := by
  obtain ⟨n, bL⟩ := Submodule.basisOfPid (Pi.basisFun R T) (LinearMap.range M.mulVecLin)
  have hfix : ∀ z ∈ LinearMap.range M.mulVecLin, M.mulVec z = z := by
    rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM]
  have hn : n ≠ 0 := by
    rintro rfl
    apply h0
    ext s t
    have h1 : (⟨M.mulVec (Pi.single t 1), ⟨_, rfl⟩⟩ : LinearMap.range M.mulVecLin) = 0 := by
      rw [← bL.sum_repr ⟨M.mulVec (Pi.single t 1), ⟨_, rfl⟩⟩]
      exact Finset.sum_eq_zero fun i _ => i.elim0
    have h2 := congrFun (congrArg Subtype.val h1) s
    simpa using h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let φ : (T → R) →ₗ[R] R := (bL.coord 0).comp M.mulVecLin.rangeRestrict
  refine ⟨fun s => φ (Pi.single s 1), (bL 0 : T → R), ?_⟩
  have h1 : ∀ z : T → R, (fun s => φ (Pi.single s 1)) ⬝ᵥ z = φ z := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ φ z]
    simp only [dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [h1, hfix _ (bL 0).2]
  have h2 : M.mulVecLin.rangeRestrict (bL 0 : T → R) = bL 0 :=
    Subtype.ext (hfix _ (bL 0).2)
  simp [φ, h2]

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D]

section

variable [HasBinaryBiproducts D]

/-- An object all of whose endomorphisms are scalar multiples of the identity, no nonzero
multiple of the identity being zero, is indecomposable. -/
theorem indecomposable_of_end_eq_smul_id {Y : D} (hEnd : ∀ φ : Y ⟶ Y, ∃ r : R, φ = r • 𝟙 Y)
    (htors : ∀ r : R, r • 𝟙 Y = 0 → r = 0) : Indecomposable Y := by
  refine indecomposable_of_forall_idempotent Y (fun h => ?_) fun e he => ?_
  · exact one_ne_zero (htors 1 (by rw [one_smul, h]))
  · obtain ⟨r, rfl⟩ := hEnd e
    have h1 : (r * r - r) • 𝟙 Y = 0 := by
      rw [sub_smul, mul_smul, sub_eq_zero]
      simpa using he
    have h2 : r * (r - 1) = 0 := by rw [mul_sub, mul_one, htors _ h1]
    rcases mul_eq_zero.mp h2 with h | h
    · left
      rw [h, zero_smul]
    · right
      rw [sub_eq_zero.mp h, one_smul]

end

variable {ι : Type*} {X : ι → D} {d : ι → ℤ}

/-- Two isomorphic members of a triangular family have the same index. -/
theorem eq_of_iso_of_triangular
    (hvan : ∀ i j, i ≠ j → d j ≤ d i → ∀ φ : X i ⟶ X j, φ = 0)
    (htors : ∀ i (r : R), r • 𝟙 (X i) = 0 → r = 0) {i j : ι} (e : X i ≅ X j) : i = j := by
  by_contra hij
  rcases le_total (d j) (d i) with h | h
  · refine one_ne_zero (htors i 1 ?_)
    rw [one_smul, ← e.hom_inv_id, hvan i j hij h e.hom, zero_comp]
  · refine one_ne_zero (htors j 1 ?_)
    rw [one_smul, ← e.inv_hom_id, hvan j i (Ne.symm hij) h e.inv, zero_comp]

/-- In a category in which idempotents split, linear over a principal ideal domain, let `X` be a
triangular family of objects whose endomorphisms are the scalar multiples of the identity, without
torsion. An indecomposable object `P` whose identity is a finite sum of morphisms through members
of the family is isomorphic to one of these members. -/
theorem exists_iso_of_indecomposable_of_sum_comp_eq_id [IsPrincipalIdealRing R]
    [HasBinaryBiproducts D] [IsIdempotentComplete D]
    (hvan : ∀ i j, i ≠ j → d j ≤ d i → ∀ φ : X i ⟶ X j, φ = 0)
    (hEnd : ∀ i (φ : X i ⟶ X i), ∃ r : R, φ = r • 𝟙 (X i))
    (htors : ∀ i (r : R), r • 𝟙 (X i) = 0 → r = 0) {P : D} (hP : Indecomposable P)
    {τ : Type*} [Fintype τ] (σ : τ → ι) (u : ∀ t, P ⟶ X (σ t)) (v : ∀ t, X (σ t) ⟶ P)
    (huv : ∑ t, u t ≫ v t = 𝟙 P) : ∃ t, Nonempty (P ≅ X (σ t)) := by
  classical
  have hP0 : 𝟙 P ≠ 0 := fun h => hP.1 ((IsZero.iff_id_eq_zero P).2 h)
  -- some `u t` is not zero; take one with `d (σ t)` minimal
  have hex : ∃ t, u t ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (by rw [← huv]; exact Finset.sum_eq_zero fun t _ => by rw [h t, zero_comp])
  obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun t => u t ≠ 0)
    (fun t => d (σ t)) (by obtain ⟨t, ht⟩ := hex; exact ⟨t, by simpa using ht⟩)
  replace ht₀ : u t₀ ≠ 0 := by simpa using ht₀
  replace hmin : ∀ s, u s ≠ 0 → d (σ t₀) ≤ d (σ s) := fun s hs => hmin s (by simpa using hs)
  -- the members of the sum with the index of `t₀`, brought to the object `X (σ t₀)`
  let uh : {s // σ s = σ t₀} → (P ⟶ X (σ t₀)) := fun s => u s.1 ≫ eqToHom (congrArg X s.2)
  let vh : {s // σ s = σ t₀} → (X (σ t₀) ⟶ P) := fun s => eqToHom (congrArg X s.2.symm) ≫ v s.1
  -- a composite through `P` is the sum of the composites through these members
  have K : ∀ (a : X (σ t₀) ⟶ P) (b : P ⟶ X (σ t₀)),
      a ≫ b = ∑ s : {s // σ s = σ t₀}, (a ≫ uh s) ≫ (vh s ≫ b) := by
    intro a b
    have h1 : a ≫ b = ∑ s, (a ≫ u s) ≫ (v s ≫ b) := by
      calc a ≫ b = a ≫ 𝟙 P ≫ b := by rw [Category.id_comp]
        _ = ∑ s, (a ≫ u s) ≫ (v s ≫ b) := by
          rw [← huv, Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun s _ => by simp only [Category.assoc]
    rw [h1, ← Fintype.sum_subtype_add_sum_subtype (fun s => σ s = σ t₀)
      fun s => (a ≫ u s) ≫ (v s ≫ b)]
    have h2 : ∑ s : {s // ¬σ s = σ t₀}, (a ≫ u s.1) ≫ (v s.1 ≫ b) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases le_total (d (σ s.1)) (d (σ t₀)) with h | h
      · rw [hvan (σ t₀) (σ s.1) (fun e => s.2 e.symm) h (a ≫ u s.1), zero_comp]
      · rw [hvan (σ s.1) (σ t₀) s.2 h (v s.1 ≫ b), comp_zero]
    rw [h2, add_zero]
    exact Finset.sum_congr rfl fun s _ => by simp [uh, vh]
  -- one of the composites `vh s ≫ uh s'` is not zero
  have hne : ∃ s, vh s ≫ uh ⟨t₀, rfl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply ht₀
    rw [← Category.id_comp (u t₀), ← huv, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Category.assoc]
    by_cases hs : σ s = σ t₀
    · have h1 := congrArg (fun f => eqToHom (congrArg X hs) ≫ f) (h ⟨s, hs⟩)
      have h2 : v s ≫ u t₀ = 0 := by simpa [uh, vh] using h1
      rw [h2, comp_zero]
    · rcases le_or_gt (d (σ t₀)) (d (σ s)) with hd | hd
      · rw [hvan (σ s) (σ t₀) hs hd (v s ≫ u t₀), comp_zero]
      · have h3 : u s = 0 := by
          by_contra hu
          exact absurd (hmin s hu) (not_le.mpr hd)
        rw [h3, zero_comp]
  -- the matrix of these composites is a nonzero idempotent
  have hinj : ∀ n n' : R, n • 𝟙 (X (σ t₀)) = n' • 𝟙 (X (σ t₀)) → n = n' := fun n n' h =>
    sub_eq_zero.mp (htors (σ t₀) (n - n') (by rw [sub_smul, h, sub_self]))
  choose m hm using fun s s' => hEnd (σ t₀) (vh s ≫ uh s')
  have hmm : Matrix.of m * Matrix.of m = Matrix.of m := by
    ext s s'
    apply hinj
    rw [Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply, ← hm, K (vh s) (uh s')]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hm, hm, Matrix.of_apply, Matrix.of_apply, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, mul_smul]
  have hm0 : Matrix.of m ≠ 0 := by
    obtain ⟨s, hs⟩ := hne
    intro h
    apply hs
    rw [hm, show m s ⟨t₀, rfl⟩ = 0 from congrFun (congrFun h s) _, zero_smul]
  -- a member of the family splits off
  obtain ⟨x, y, hxy⟩ := exists_dotProduct_mulVec_eq_one _ hmm hm0
  have hab : (∑ s, x s • vh s) ≫ (∑ s, y s • uh s) = 𝟙 (X (σ t₀)) := by
    rw [Preadditive.sum_comp]
    have h1 : ∀ s, (x s • vh s) ≫ (∑ s', y s' • uh s') =
        (x s * ∑ s', m s s' * y s') • 𝟙 (X (σ t₀)) := by
      intro s
      rw [Preadditive.comp_sum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [Linear.smul_comp, Linear.comp_smul, hm, smul_smul, smul_smul]
      congr 1
      ring
    simp only [h1]
    rw [← Finset.sum_smul]
    have h2 : ∑ s, x s * ∑ s', m s s' * y s' = 1 := by
      simpa [dotProduct, Matrix.mulVec] using hxy
    rw [h2, one_smul]
  obtain ⟨a, b, hab⟩ : ∃ (a : X (σ t₀) ⟶ P) (b : P ⟶ X (σ t₀)), a ≫ b = 𝟙 _ := ⟨_, _, hab⟩
  -- the complement is zero, since `P` is indecomposable
  have hq : (𝟙 P - b ≫ a) ≫ (𝟙 P - b ≫ a) = 𝟙 P - b ≫ a := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hab]
  obtain ⟨P', j, r, hjr, hrj⟩ := IsIdempotentComplete.idempotents_split P _ hq
  have har : a ≫ r = 0 := by
    have h1 : a ≫ r = a ≫ (r ≫ j) ≫ r := by rw [Category.assoc, hjr, Category.comp_id]
    rw [h1, hrj]
    simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hab]
  have hjb : j ≫ b = 0 := by
    have h1 : j ≫ b = j ≫ (r ≫ j) ≫ b := by
      rw [Category.assoc, ← Category.assoc j r, hjr, Category.id_comp]
    rw [h1, hrj]
    simp [Preadditive.sub_comp, hab]
  let e : P ≅ X (σ t₀) ⊞ P' :=
    { hom := biprod.lift b r
      inv := biprod.desc a j
      hom_inv_id := by rw [biprod.lift_desc, hrj]; abel
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hab, har, hjb, hjr] }
  have hX : ¬IsZero (X (σ t₀)) := fun h =>
    one_ne_zero (htors (σ t₀) 1 (by rw [one_smul]; exact h.eq_of_src _ _))
  have hP' : IsZero P' := (hP.2 _ _ e).resolve_left hX
  have hba : b ≫ a = 𝟙 P := by
    have h1 : 𝟙 P - b ≫ a = 0 := by rw [← hrj, hP'.eq_of_tgt r 0, zero_comp]
    exact (sub_eq_zero.mp h1).symm
  exact ⟨t₀, ⟨⟨b, a, hba, hab⟩⟩⟩

end CategoryTheory
