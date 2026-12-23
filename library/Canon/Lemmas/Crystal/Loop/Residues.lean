/-
Kashiwara's theorem on crystal bases, read in the quotients `L / q L`.
-/
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.Loop.InfinityBasis
import Canon.Lemmas.Crystal.Loop.Uniqueness
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# Kashiwara's theorem in the quotients `L / q L`

The results of the grand loop are proved for classes in the quotient of the whole space by
`q L`.  This file reads them in `L(∞) / q L(∞)` and `L(λ) / q L(λ)`.

## Main results

* `Crystal.mk_mem_iff_of_image_toAmbient`: two sets of classes in `L / q L` and `L' / q L'` with
  the same members in the quotients of the whole space have the same representatives.
* `QuantumGroup.LusztigAlgebraB.eq_crystalLattice_of_image_toAmbient`,
  `QuantumGroup.IntegrableModule.RootForm.eq_crystalLattice_of_image_toAmbient`: the uniqueness of the
  crystal bases `(L(∞), B(∞))` and `(L(λ), B(λ))`, for sets of classes in `L / q L`.
* `QuantumGroup.LusztigAlgebraB.eq_crystalLattice_of_stable`: `(L(∞), B(∞))` is the only pair
  `(L, B)` with `1` in `L` and the class of `1` in `B` among all pairs of a submodule `L` stable
  under Kashiwara's operators and a linearly independent subset `B` of `L / q L` that the `f̃_i`
  send into `B ∪ {0}`.
* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_inducedMap`: the map
  `L(∞) / q L(∞) → L(λ) / q L(λ)` induced by `P ↦ P • v_λ`, with its properties: it sends `B(∞)`
  into `B(λ) ∪ {0}` and onto `B(λ)`, it is injective on the members with nonzero image, and it
  commutes with `f̃_i`, and with `ẽ_i` on the members of `B(∞)` with nonzero image.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- If two sets of classes, in `L / q L` and in `L' / q L'`, have images in the quotients of the
whole space with the same representatives, then an element of `L` and an element of `L'` that
are equal in `V` have their classes in the two sets together. -/
theorem mk_mem_iff_of_image_toAmbient {L L' : Submodule regularAtZero V}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    {B' : Set (↥L' ⧸ Submodule.comap L'.subtype ((RatFunc.X : RatFunc ℚ) • L'))}
    (h : ∀ x : V, (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ toAmbient L '' B ↔
      (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • L') ∈ toAmbient L' '' B')
    (x : L) (y : L') (hxy : (x : V) = y) :
    Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ B' := by
  rw [← mk_mem_image_toAmbient_iff x, ← mk_mem_image_toAmbient_iff y, hxy]
  exact h y

end Crystal

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- **Uniqueness of `(L(∞), B(∞))`, for classes in `L / q L`.**  Let `B` be a set of classes in
`L / q L` whose image in the quotient of the negative part by `q L` makes `(L, B)` a crystal
basis for Kashiwara's operators.  If `1` lies in `L` and its class is in `B`, then `L = L(∞)`
and an element has its class in `B` exactly when it has its class in `B(∞)`. -/
theorem eq_crystalLattice_of_image_toAmbient {ω ω' : Type*}
    {W : ω → Submodule (RatFunc ℚ) (LusztigAlgebraB C)}
    {W' : ω' → Submodule (RatFunc ℚ) (LusztigAlgebraB C)}
    (h : Crystal.IsCrystalBasis W (kashiwaraE C) (kashiwaraF C) (crystalLattice C)
      (crystalImage C))
    {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (hLB : Crystal.IsCrystalBasis W' (kashiwaraE C) (kashiwaraF C) L (Crystal.toAmbient L '' B))
    (hB : ∃ x : L, (x : LusztigAlgebraB C) = 1 ∧ Submodule.Quotient.mk x ∈ B) :
    L = crystalLattice C ∧ ∀ (x : L) (y : crystalLattice C), (x : LusztigAlgebraB C) = y →
      (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ crystal C) := by
  obtain ⟨x1, hx1, hx1B⟩ := hB
  have h1 : (1 : LusztigAlgebraB C) ∈ L := hx1 ▸ x1.2
  have hB' : (Submodule.Quotient.mk (1 : LusztigAlgebraB C) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ Crystal.toAmbient L '' B := by
    rw [← hx1]
    exact (Crystal.mk_mem_image_toAmbient_iff x1).mpr hx1B
  obtain ⟨hL, hBB⟩ := eq_crystalLattice_of_isCrystalBasis C h hLB h1 hB'
  refine ⟨hL, Crystal.mk_mem_iff_of_image_toAmbient fun x => ?_⟩
  rw [image_toAmbient_crystal]
  exact hBB x

/-- **Uniqueness of `(L(∞), B(∞))` among all pairs with the plain properties.**  Let `L` be an
`A₀`-submodule of the negative part stable under Kashiwara's operators `ẽ_i` and `f̃_i`, and `B`
a linearly independent subset of `L / q L` that the `f̃_i` send into `B ∪ {0}`.  If `1` lies in
`L` and its class is in `B`, then `L = L(∞)` and an element has its class in `B` exactly when it
has its class in `B(∞)`.  Every crystal basis of the negative part is such a pair, whether or
not a weight decomposition is asked of it. -/
theorem eq_crystalLattice_of_stable {ω : Type*}
    {W : ω → Submodule (RatFunc ℚ) (LusztigAlgebraB C)}
    (h : Crystal.IsCrystalBasis W (kashiwaraE C) (kashiwaraF C) (crystalLattice C)
      (crystalImage C))
    {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (hLe : ∀ i, ∀ x ∈ L, kashiwaraE C i x ∈ L) (hLf : ∀ i, ∀ x ∈ L, kashiwaraF C i x ∈ L)
    (hBind : LinearIndependent ℚ
      (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))))
    (hBf : ∀ (i : I) (x y : L), (y : LusztigAlgebraB C) = kashiwaraF C i x →
      Submodule.Quotient.mk x ∈ B → Submodule.Quotient.mk y ∈ B ∨
        (Submodule.Quotient.mk y :
          ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0)
    (hB : ∃ x : L, (x : LusztigAlgebraB C) = 1 ∧ Submodule.Quotient.mk x ∈ B) :
    L = crystalLattice C ∧ ∀ (x : L) (y : crystalLattice C), (x : LusztigAlgebraB C) = y →
      (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ crystal C) := by
  obtain ⟨x1, hx1, hx1B⟩ := hB
  have h1 : (1 : LusztigAlgebraB C) ∈ L := hx1 ▸ x1.2
  have hB' : (Submodule.Quotient.mk (1 : LusztigAlgebraB C) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ Crystal.toAmbient L '' B := by
    rw [← hx1]
    exact (Crystal.mk_mem_image_toAmbient_iff x1).mpr hx1B
  have hBL : ∀ b ∈ Crystal.toAmbient L '' B, ∃ x ∈ L,
      (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) = b := by
    rintro _ ⟨c, -, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨x, x.2, rfl⟩
  have hBf' : ∀ i, ∀ x ∈ L,
      (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈
        Crystal.toAmbient L '' B →
      (Submodule.Quotient.mk (kashiwaraF C i x) :
          LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ Crystal.toAmbient L '' B ∨
        (Submodule.Quotient.mk (kashiwaraF C i x) :
          LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) = 0 := by
    intro i x hx hxB
    rcases hBf i ⟨x, hx⟩ ⟨kashiwaraF C i x, hLf i x hx⟩ rfl
      ((Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB) with h2 | h2
    · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mpr h2)
    · exact Or.inr ((Crystal.mk_eq_zero_iff _).mp h2)
  obtain ⟨hL, hBB⟩ := Crystal.IsCrystalBasis.eq_monomialSpan_of_stable h (kashiwaraE_one C) hLe
    hLf (Crystal.linearIndependent_image_toAmbient_iff.mpr hBind) hBL hBf' h1 hB'
  refine ⟨hL, Crystal.mk_mem_iff_of_image_toAmbient fun x => ?_⟩
  rw [image_toAmbient_crystal]
  exact hBB x

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- **Uniqueness of `(L(λ), B(λ))`, for classes in `L / q L`.**  Let `B` be a set of classes in
`L / q L` whose image in the quotient of `V(λ)` by `q L` makes `(L, B)` a crystal basis for
Kashiwara's operators.  If `v_λ` lies in `L` and its class is in `B`, then `L = L(λ)` and a
vector has its class in `B` exactly when it has its class in `B(λ)`. -/
theorem eq_crystalLattice_of_image_toAmbient (n : I → ℕ) {ω ω' : Type*}
    {W : ω → Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    {W' : ω' → Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    (h : Crystal.IsCrystalBasis W (kashiwaraE C n) (kashiwaraF C n) (crystalLattice C n)
      (crystalImage C n))
    {L : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (hLB : Crystal.IsCrystalBasis W' (kashiwaraE C n) (kashiwaraF C n) L
      (Crystal.toAmbient L '' B))
    (hB : ∃ x : L, (x : IntegrableModule.RootForm C n) = vector C n ∧ Submodule.Quotient.mk x ∈ B) :
    L = crystalLattice C n ∧ ∀ (x : L) (y : crystalLattice C n),
      (x : IntegrableModule.RootForm C n) = y →
        (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ crystal C n) := by
  obtain ⟨x1, hx1, hx1B⟩ := hB
  have h1 : vector C n ∈ L := hx1 ▸ x1.2
  have hB' : (Submodule.Quotient.mk (vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ Crystal.toAmbient L '' B := by
    rw [← hx1]
    exact (Crystal.mk_mem_image_toAmbient_iff x1).mpr hx1B
  obtain ⟨hL, hBB⟩ := eq_crystalLattice_of_isCrystalBasis C n h hLB h1 hB'
  refine ⟨hL, Crystal.mk_mem_iff_of_image_toAmbient fun x => ?_⟩
  rw [image_toAmbient_crystal]
  exact hBB x

/-- **The map induced by `P ↦ P • v_λ` on the classes.**  There is a map `π` from
`L(∞) / q L(∞)` to `L(λ) / q L(λ)` sending the class of `P` to the class of `P • v_λ`.  It sends
`B(∞)` into `B(λ) ∪ {0}`, every member of `B(λ)` is the image of a member of `B(∞)`, some member
of `B(∞)` is sent to `0` exactly when `I` is not empty, two members of `B(∞)` with the same
nonzero image are equal, `π` commutes with the operators `f̃_i`, and it commutes with `ẽ_i` on
the members of `B(∞)` with nonzero image. -/
theorem LoopOutput.exists_inducedMap (h : LoopOutput C) (n : I → ℕ) :
    ∃ π : (↥(LusztigAlgebraB.crystalLattice C) ⧸
        Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) →
        (↥(crystalLattice C n) ⧸
          Submodule.comap (crystalLattice C n).subtype
            ((RatFunc.X : RatFunc ℚ) • crystalLattice C n)),
      (∀ (P : LusztigAlgebraB.crystalLattice C) (y : crystalLattice C n),
        (y : IntegrableModule.RootForm C n) = (P : LusztigAlgebraB C) • vector C n →
          π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y) ∧
      (∀ b ∈ LusztigAlgebraB.crystal C, π b ∈ crystal C n ∨ π b = 0) ∧
      (∀ b' ∈ crystal C n, ∃ b ∈ LusztigAlgebraB.crystal C, π b = b') ∧
      ((∃ b ∈ LusztigAlgebraB.crystal C, π b = 0) ↔ Nonempty I) ∧
      (∀ b ∈ LusztigAlgebraB.crystal C, ∀ b' ∈ LusztigAlgebraB.crystal C,
        π b ≠ 0 → π b = π b' → b = b') ∧
      (∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C) (y y' : crystalLattice C n),
        (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraF C i P →
        (y' : IntegrableModule.RootForm C n) = kashiwaraF C n i y →
        π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
        π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y') ∧
      ∀ (i : I) (P Q : LusztigAlgebraB.crystalLattice C) (y y' : crystalLattice C n),
        Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystal C →
        π (Submodule.Quotient.mk P) ≠ 0 →
        (Q : LusztigAlgebraB C) = LusztigAlgebraB.kashiwaraE C i P →
        (y' : IntegrableModule.RootForm C n) = kashiwaraE C n i y →
        π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y →
        π (Submodule.Quotient.mk Q) = Submodule.Quotient.mk y' := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := (h.crystal_basis_existence_uniqueness.2.2 n).2.2
  have hmem : ∀ P : LusztigAlgebraB.crystalLattice C,
      (P : LusztigAlgebraB C) • vector C n ∈ crystalLattice C n :=
    fun P => (ha _).mpr ⟨P, P.2, rfl⟩
  have hsurj := Submodule.Quotient.mk_surjective
    (Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
      ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C))
  have key : ∀ P P' : LusztigAlgebraB.crystalLattice C,
      (Submodule.Quotient.mk P : ↥(LusztigAlgebraB.crystalLattice C) ⧸
        Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) =
        Submodule.Quotient.mk P' →
      (P : LusztigAlgebraB C) • vector C n - (P' : LusztigAlgebraB C) • vector C n ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro P P' hPP'
    have h2 := (Crystal.mk_eq_mk_iff P P').mp hPP'
    rw [Submodule.Quotient.eq] at h2
    have h3 := h.smul_vector_mem_X_smul h2 n
    rwa [sub_smul] at h3
  obtain ⟨π, hπ⟩ : ∃ π : (↥(LusztigAlgebraB.crystalLattice C) ⧸
        Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) →
        (↥(crystalLattice C n) ⧸
          Submodule.comap (crystalLattice C n).subtype
            ((RatFunc.X : RatFunc ℚ) • crystalLattice C n)),
      ∀ (P : LusztigAlgebraB.crystalLattice C) (y : crystalLattice C n),
        (y : IntegrableModule.RootForm C n) = (P : LusztigAlgebraB C) • vector C n →
          π (Submodule.Quotient.mk P) = Submodule.Quotient.mk y := by
    refine ⟨fun b => Submodule.Quotient.mk
      ⟨((Function.surjInv hsurj b : LusztigAlgebraB.crystalLattice C) : LusztigAlgebraB C) •
        vector C n, hmem _⟩, fun P y hy => ?_⟩
    refine (Crystal.mk_eq_mk_iff _ _).mpr ?_
    rw [Submodule.Quotient.eq]
    have h3 := key _ P (Function.surjInv_eq hsurj (Submodule.Quotient.mk P))
    rw [← hy] at h3
    exact h3
  refine ⟨π, hπ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    obtain ⟨P, rfl⟩ := hsurj b
    rw [hπ P ⟨_, hmem P⟩ rfl]
    rcases hc P P.2 ((LusztigAlgebraB.mk_mem_crystal_iff C P).mp hb') with h1 | h1
    · exact Or.inl ((mk_mem_crystal_iff C n ⟨_, hmem P⟩).mpr h1)
    · exact Or.inr ((Crystal.mk_eq_zero_iff _).mpr h1)
  · intro b' hb'
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b'
    obtain ⟨P, hP, hPb, hPy⟩ := hd _ ((mk_mem_crystal_iff C n y).mp hb')
    refine ⟨Submodule.Quotient.mk ⟨P, hP⟩,
      (LusztigAlgebraB.mk_mem_crystal_iff C ⟨P, hP⟩).mpr hPb, ?_⟩
    rw [hπ ⟨P, hP⟩ ⟨_, hmem ⟨P, hP⟩⟩ rfl]
    exact (Crystal.mk_eq_mk_iff _ _).mpr hPy
  · constructor
    · rintro ⟨b, hb', h0⟩
      obtain ⟨P, rfl⟩ := hsurj b
      rw [hπ P ⟨_, hmem P⟩ rfl] at h0
      exact he.mp ⟨P, P.2, (LusztigAlgebraB.mk_mem_crystal_iff C P).mp hb',
        (Crystal.mk_eq_zero_iff _).mp h0⟩
    · intro hI
      obtain ⟨P, hP, hPb, h0⟩ := he.mpr hI
      refine ⟨Submodule.Quotient.mk ⟨P, hP⟩,
        (LusztigAlgebraB.mk_mem_crystal_iff C ⟨P, hP⟩).mpr hPb, ?_⟩
      rw [hπ ⟨P, hP⟩ ⟨_, hmem ⟨P, hP⟩⟩ rfl]
      exact (Crystal.mk_eq_zero_iff _).mpr h0
  · intro b hb1 b' hb1' h0 heq
    obtain ⟨P, rfl⟩ := hsurj b
    obtain ⟨P', rfl⟩ := hsurj b'
    rw [hπ P ⟨_, hmem P⟩ rfl] at h0 heq
    rw [hπ P' ⟨_, hmem P'⟩ rfl] at heq
    exact (Crystal.mk_eq_mk_iff _ _).mpr (hf P P.2 P' P'.2
      ((LusztigAlgebraB.mk_mem_crystal_iff C P).mp hb1)
      ((LusztigAlgebraB.mk_mem_crystal_iff C P').mp hb1')
      (fun h1 => h0 ((Crystal.mk_eq_zero_iff _).mpr h1)) ((Crystal.mk_eq_mk_iff _ _).mp heq))
  · intro i P Q y y' hQ hy' hPy
    rw [hπ P ⟨_, hmem P⟩ rfl] at hPy
    have h1 := (Crystal.mk_eq_mk_iff _ _).mp hPy
    rw [Submodule.Quotient.eq] at h1
    have h2 := Crystal.apply_mem_X_smul (kashiwaraF C n i) ((h.basis n).stable_f i) h1
    rw [map_sub] at h2
    have h3 := add_mem (hb i P P.2) h2
    rw [hπ Q ⟨_, hmem Q⟩ rfl]
    refine (Crystal.mk_eq_mk_iff _ _).mpr ?_
    rw [Submodule.Quotient.eq]
    change (Q : LusztigAlgebraB C) • vector C n - (y' : IntegrableModule.RootForm C n) ∈ _
    rw [hQ, hy']
    convert h3 using 1
    abel
  · intro i P Q y y' hPb h0 hQ hy' hPy
    rw [hπ P ⟨_, hmem P⟩ rfl] at hPy h0
    have h1 := (Crystal.mk_eq_mk_iff _ _).mp hPy
    rw [Submodule.Quotient.eq] at h1
    have h2 := Crystal.apply_mem_X_smul (kashiwaraE C n i) ((h.basis n).stable_e i) h1
    rw [map_sub] at h2
    have h3 := hg i P P.2 ((LusztigAlgebraB.mk_mem_crystal_iff C P).mp hPb)
      (fun h4 => h0 ((Crystal.mk_eq_zero_iff _).mpr h4))
    rw [Submodule.Quotient.eq] at h3
    have h4 := sub_mem h2 h3
    rw [hπ Q ⟨_, hmem Q⟩ rfl]
    refine (Crystal.mk_eq_mk_iff _ _).mpr ?_
    rw [Submodule.Quotient.eq]
    change (Q : LusztigAlgebraB C) • vector C n - (y' : IntegrableModule.RootForm C n) ∈ _
    rw [hQ, hy']
    convert h4 using 1
    abel

end IntegrableModule.RootForm

end QuantumGroup
