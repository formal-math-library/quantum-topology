/-
The categorical part of Blanchet's reduced `SU(N)` theory for coprime rank and level.
-/
import Canon.Homfly.SUNReduced.Statements
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.PointedFactorization
import Canon.Lemmas.VerlindeSL.DegreeZero

/-!
# The category `H^{N,K}` for coprime `N` and `K`

* `Homfly.sunSkein_reduced_category`: for coprime `N` and `K` Blanchet's category with direct
  sums is modular, its invertible simple objects are the rectangles of width `K`, every orbit of
  their action has one member of degree `0` modulo `N`, and it is the Deligne product of its
  part of degree `0` and its pointed part.

Everything is read in the Verlinde category along the equivalence
`Homfly.SUNSkeinCategory.exists_verlindeEquivalence`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl YoungDiagram VerlindeSL

noncomputable section

namespace Homfly

private theorem rowLen_replicate (j a : ℕ) (h : (List.replicate j a).SortedGE) (i : ℕ) :
    (ofRowLens (List.replicate j a) h).rowLen i = if i < j then a else 0 := by
  refine eq_of_forall_lt_iff fun b => ?_
  rw [← mem_iff_lt_rowLen, mem_ofRowLens]
  simp only [List.length_replicate, List.getElem_replicate, exists_prop]
  split_ifs with hi <;> simp [hi]

private theorem colLen_replicate (j a : ℕ) (h : (List.replicate j a).SortedGE) (c : ℕ) :
    (ofRowLens (List.replicate j a) h).colLen c = if c < a then j else 0 := by
  refine eq_of_forall_lt_iff fun b => ?_
  rw [← mem_iff_lt_colLen, mem_ofRowLens]
  simp only [List.length_replicate, List.getElem_replicate, exists_prop]
  split_ifs with hc <;> simp [hc]

private theorem iterate_tensor_unit {C : Type*} [Category C] [MonoidalCategory C] (X : C) :
    ∀ j : ℕ, (fun Z => X ⊗ Z)^[j] (𝟙_ C) = BraidRep.tensorPow X j
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', iterate_tensor_unit X j]
    rfl

/-- **The categorical part of the reduced `SU(N)` theory.**  For coprime `N ≥ 2` and `K ≥ 1`,
`H^{N,K}` with direct sums is modular and is the Deligne product of its part of degree `0`
modulo `N`, the centralizer of the object of the row of length `K`, and its pointed part. -/
theorem sunSkein_reduced_category (N K : ℕ) (x s : ℂˣ)
    (hNK : 2 ≤ N ∧ 1 ≤ K ∧ Nat.Coprime N K ∧
      (s : ℂ) = Complex.exp (Real.pi * Complex.I / (N + K)) ∧
      (x : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (N * (N + K)))) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := TensorCat.additiveTwist (SUNSkeinCategory.twist x s)
    let V : YoungDiagram → H := fun μ =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
        (SUNSkeinCategory.young x s μ)
    let rect : ℕ → ℕ → YoungDiagram := fun j a =>
      YoungDiagram.ofRowLens (List.replicate j a)
        (by simp [List.sortedGE_iff_pairwise, List.pairwise_replicate])
    let Γ : Set YoungDiagram := YoungDiagram.admissible N K
    let Γ₀ : Set YoungDiagram := {μ | μ ∈ Γ ∧ N ∣ μ.cells.card}
    let P₀ : ObjectProperty H := fun X => ∃ (n : ℕ) (f : Fin n → Γ₀),
      ∃ b : Limits.Bicone fun i => V (f i).1, Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X)
    TensorCat.IsModular ℂ θ ∧
    (Nonempty (V (rect N 1) ≅ 𝟙_ H) ∧
      TensorCat.ribbonScalarDim ℂ θ (V (rect 1 1)) = QuantumGroup.qInt s N ∧
      TensorCat.twistScalar ℂ θ (V (rect 1 1)) =
        Complex.exp (Real.pi * Complex.I * (N - 1 / (N : ℂ)) / (N + K))) ∧
    ∃ _ : TensorCat.IsFusion ℂ H,
      ((TensorCat.IsRibbon θ ∧
          ∃ e : Γ ≃ TensorCat.SimpleClass H, ∀ μ : Γ, Nonempty ((e μ).out ≅ V μ.1)) ∧
        (∀ μ ∈ Γ, TensorCat.IsInvertible (V μ) ↔ ∃ j, j < N ∧ μ = rect j K) ∧
        (∀ j < N, Nonempty (BraidRep.tensorPow (V (rect 1 K)) j ≅ V (rect j K))) ∧
        Nonempty (BraidRep.tensorPow (V (rect 1 K)) N ≅ 𝟙_ H)) ∧
      -- (1), (2), (3)
      ((∀ μ ∈ Γ, ∀ j < N, Nonempty (V (rect j K) ⊗ V μ ≅ V μ) → j = 0) ∧
        (∀ μ ∈ Γ, ∃! ν : YoungDiagram, ν ∈ Γ₀ ∧
          ∃ j, j < N ∧ Nonempty (V (rect j K) ⊗ V μ ≅ V ν)) ∧
        (∀ X : H, Simple X → P₀ X → ∃! μ : YoungDiagram, μ ∈ Γ₀ ∧ Nonempty (X ≅ V μ))) ∧
      (TensorCat.IsModularSubcategory ℂ θ P₀ ∧
        TensorCat.IsModularSubcategory ℂ θ (TensorCat.maximalPointedSubcategory ℂ H)) ∧
      ∃ (_ : P₀.IsMonoidal) (_ : RightRigidCategory P₀.FullSubcategory)
        (_ : (TensorCat.maximalPointedSubcategory ℂ H).IsMonoidal)
        (_ : RightRigidCategory (TensorCat.maximalPointedSubcategory ℂ H).FullSubcategory)
        (_ : Limits.HasFiniteBiproducts P₀.FullSubcategory)
        (_ : Finite (TensorCat.SimpleClass P₀.FullSubcategory)),
        let θ₀ := TensorCat.restrictTwist P₀ θ
        let θP := TensorCat.restrictTwist (TensorCat.maximalPointedSubcategory ℂ H) θ
        (∃ (T : P₀.FullSubcategory × (TensorCat.maximalPointedSubcategory ℂ H).FullSubcategory ⥤
              H)
            (_ : T.Monoidal),
          TensorCat.IsModularDeligneProduct ℂ T θ₀ θP θ) ∧
        ∀ X, P₀ X ↔ TensorCat.centralizer (ObjectProperty.singleton (V (rect 1 K))) X := by
  intro H θ V rect Γ Γ₀ P₀
  obtain ⟨hN, hK, hcop, hs, hx⟩ := hNK
  have hnl : N < N + K := by omega
  have hKl : N + K - N = K := Nat.add_sub_cancel_left N K
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNK0 : (N : ℂ) + K ≠ 0 := by exact_mod_cast (show N + K ≠ 0 by omega)
  have hxprim : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := by
    have h := (Complex.isPrimitiveRoot_exp (2 * N * (N + K)) (by positivity)).inv
    rwa [← Complex.exp_neg, show -(2 * (Real.pi : ℂ) * Complex.I / ↑(2 * N * (N + K))) =
      -((Real.pi : ℂ) * Complex.I) / (N * (N + K)) by push_cast; field_simp, ← hx] at h
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [hx, hs, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hxprim hq
  let _ := Ver.braided hc
  have hFV : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hRig⟩ := hFV.rigid
  let hR : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  have := hFV.monoidalPreadditiveB
  have := Ver.isIdempotentComplete s N
  obtain ⟨P, hP, hidem, F, hFb, hFa, hFl, hFe, hFt, hFy, hFcol, hFbox⟩ :=
    SUNSkeinCategory.exists_verlindeEquivalence hN hK hxprim hc
  have hθV := Ver.isModular_twist hN hnl hxprim hq hc hR
  have hθ : TensorCat.IsModular ℂ θ := (TensorCat.isModular_iff_of_preservesTwist ℂ F hFt).2 hθV
  have hH : TensorCat.IsFusion ℂ H := hθ.1.1
  have h1 : 1 + (s : ℂ) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_orderOf hl (by omega)
  have hβ := Ver.braiding_vectorObj hc h1
  have hγ : (x : ℂ) * (↑s⁻¹ : ℂ) ≠ 0 := mul_ne_zero x.ne_zero (Units.ne_zero _)
  have hγx : (x : ℂ) * (↑s⁻¹ : ℂ) * s = x := by rw [mul_assoc, Units.inv_mul, mul_one]
  have hcop' : Nat.Coprime N (N + K - N) := by rwa [hKl]
  -- rectangles
  have hmemΓ : ∀ j < N, rect j K ∈ Γ := fun j hj => by
    refine ⟨?_, ?_⟩
    · rw [rowLen_replicate]; split_ifs <;> omega
    · rw [colLen_replicate]; split_ifs <;> omega
  have hVT : ∀ μ, μ ∈ Γ → ∀ {m : ℕ} (κ : Alc N (N + K) m), κ.1.1 = μ →
      Nonempty (F.obj (V μ) ≅ P.T m κ) := fun μ hμ m κ hκ => by
    obtain ⟨e⟩ := hFy μ hμ
    obtain ⟨e'⟩ := Ver.nonempty_iso_of_rowLen (P := P)
      (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1 (mem_reduced_of_admissible hμ).2) κ
      (by rw [← hκ]; exact κ.1.2.1) fun i => by rw [hκ]; rfl
    exact ⟨e ≪≫ e'⟩
  have hrectT : ∀ j < N, ∀ {m : ℕ} (κ : Alc N (N + K) m),
      (∀ i, κ.1.1.rowLen i = if i < j then N + K - N else 0) →
        Nonempty (F.obj (V (rect j K)) ≅ P.T m κ) := fun j hj m κ hκ =>
    hVT _ (hmemΓ j hj) κ (eq_of_forall_rowLen fun i => by rw [hκ, rowLen_replicate, hKl])
  have hroot : ∀ i, P.root.1.1.rowLen i = 0 := fun i => by
    by_contra h
    have h2 : P.root.1.1 = ⊥ := eq_bot_of_card_eq_zero P.root.1.2.1
    exact notMem_bot _ (h2 ▸ mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  obtain ⟨eJ⟩ : Nonempty (F.obj (V (rect 1 K)) ≅ Ver.current P hN) :=
    hrectT 1 (by omega) _ fun i => by
      rw [Alc.rowLen_rotate, hroot, hroot]
      split_ifs <;> omega
  -- powers of the current
  have hshift : ∀ j < N, ∀ Z : (Ver s N).1,
      Nonempty (F.obj (V (rect j K)) ⊗ Z ≅ (fun W => Ver.current P hN ⊗ W)^[j] Z) := by
    intro j hj Z
    obtain ⟨κ, hκ⟩ := Alc.exists_rotate_iterate_root hN P.root j hj.le
    obtain ⟨e⟩ := hrectT j hj κ hκ
    obtain ⟨f⟩ := Ver.nonempty_current_power_iso_rect hN hl hnl hidem _ hγ hβ Z j hj.le κ hκ
    exact ⟨whiskerRightIso e Z ≪≫ f.symm⟩
  have hpow : ∀ j, Nonempty (F.obj (BraidRep.tensorPow (V (rect 1 K)) j) ≅
      (fun W => Ver.current P hN ⊗ W)^[j] (𝟙_ _)) := fun j => by
    rw [iterate_tensor_unit]
    exact ⟨(BraidRep.tensorPowIso F _ j).symm ≪≫ BraidRep.tensorPowCongr eJ j⟩
  have hpowJ : ∀ j < N, Nonempty (BraidRep.tensorPow (V (rect 1 K)) j ≅ V (rect j K)) := by
    intro j hj
    obtain ⟨e⟩ := hpow j
    obtain ⟨f⟩ := hshift j hj (𝟙_ _)
    exact ⟨F.preimageIso (e ≪≫ f.symm ≪≫ ρ_ _)⟩
  have hpowN : Nonempty (BraidRep.tensorPow (V (rect 1 K)) N ≅ 𝟙_ H) := by
    obtain ⟨κ, hκ⟩ := Alc.exists_rotate_iterate_root hN P.root N le_rfl
    obtain ⟨f⟩ := Ver.nonempty_current_power_iso_rect hN hl hnl hidem _ hγ hβ
      (𝟙_ (Ver s N).1) N le_rfl κ hκ
    obtain ⟨u⟩ := Ver.nonempty_fullRect_iso_unit hN hl hnl hidem hP κ hκ
    obtain ⟨e⟩ := hpow N
    exact ⟨F.preimageIso (e ≪≫ f ≪≫ ρ_ _ ≪≫ u ≪≫ Functor.Monoidal.εIso F)⟩
  -- simple objects
  have hsimpT : ∀ μ ∈ Γ, Simple (F.obj (V μ)) := fun μ hμ => by
    obtain ⟨e⟩ := hFy μ hμ
    have := P.simple_T _ (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1
      (mem_reduced_of_admissible hμ).2)
    exact Simple.of_iso e
  have hsimp : ∀ μ ∈ Γ, Simple (V μ) := fun μ hμ => by
    have := hsimpT μ hμ
    have : Simple ((F.asEquivalence.functor ⋙ F.asEquivalence.inverse).obj (V μ)) :=
      simple_obj F.inv (F.obj (V μ))
    exact Simple.of_iso (F.asEquivalence.unitIso.app (V μ))
  have hinj : ∀ μ ∈ Γ, ∀ ν ∈ Γ, Nonempty (V μ ≅ V ν) → μ = ν := fun μ hμ ν hν ⟨e⟩ => by
    obtain ⟨a⟩ := hFy μ hμ
    obtain ⟨b⟩ := hFy ν hν
    exact Ver.eq_of_iso_reduced hN hl hnl hP hidem (mem_reduced_of_admissible hμ).1
      (mem_reduced_of_admissible hμ).2 (mem_reduced_of_admissible hν).1
      (mem_reduced_of_admissible hν).2 (a.symm ≪≫ F.mapIso e ≪≫ b)
  have hsurj : ∀ X : H, Simple X → ∃ μ ∈ Γ, Nonempty (X ≅ V μ) := fun X hX => by
    obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ := Ver.exists_reduced_of_simple hN hl hnl hP hidem (F.obj X)
      (@simple_obj _ _ _ _ _ _ F _ X hX)
    have hμ : μ ∈ Γ := ⟨h₂.trans hKl.le, h₁⟩
    obtain ⟨a⟩ := hFy μ hμ
    exact ⟨μ, hμ, ⟨F.preimageIso (e ≪≫ a.symm)⟩⟩
  have hclass : ∃ e : Γ ≃ TensorCat.SimpleClass H, ∀ μ : Γ, Nonempty ((e μ).out ≅ V μ.1) := by
    let f : Γ → TensorCat.SimpleClass H := fun μ =>
      @TensorCat.SimpleClass.mk H _ _ (V μ.1) (hsimp μ.1 μ.2)
    have hf : ∀ μ : Γ, Nonempty ((f μ).out ≅ V μ.1) := fun μ =>
      @TensorCat.SimpleClass.nonempty_out_mk_iso H _ _ (V μ.1) (hsimp μ.1 μ.2)
    refine ⟨Equiv.ofBijective f ⟨fun μ ν h => Subtype.ext (hinj μ.1 μ.2 ν.1 ν.2 ?_), fun a => ?_⟩,
      hf⟩
    · obtain ⟨a⟩ := hf μ
      obtain ⟨b⟩ := hf ν
      exact ⟨a.symm ≪≫ eqToIso (by rw [h]) ≪≫ b⟩
    · obtain ⟨μ, hμ, ⟨e⟩⟩ := hsurj a.out inferInstance
      have := hsimp μ hμ
      exact ⟨⟨μ, hμ⟩, ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩).trans
        (TensorCat.SimpleClass.mk_out a)⟩
  have hrefl : ∀ {X : H}, TensorCat.IsInvertible (F.obj X) → TensorCat.IsInvertible X := fun h => by
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff _).1 h
    refine TensorCat.IsInvertible.of_tensorIso (Y := F.objPreimage Y) (F.preimageIso ?_)
      (F.preimageIso ?_)
    · exact (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerLeftIso _ (F.objObjPreimageIso Y) ≪≫
        e₁ ≪≫ Functor.Monoidal.εIso F
    · exact (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerRightIso (F.objObjPreimageIso Y) _ ≪≫
        e₂ ≪≫ Functor.Monoidal.εIso F
  have hinv : ∀ μ ∈ Γ, TensorCat.IsInvertible (V μ) ↔ ∃ j, j < N ∧ μ = rect j K := by
    intro μ hμ
    obtain ⟨a⟩ := hFy μ hμ
    constructor
    · intro h
      have h0 : μ.rowLen (N - 1) = 0 := by
        by_contra hne
        have h3 : (N - 1, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
        rw [mem_iff_lt_colLen] at h3
        have := hμ.2
        omega
      obtain ⟨j, hj, hrow⟩ := Ver.exists_rect_of_isInvertible hN hl hnl
        (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1 (mem_reduced_of_admissible hμ).2) h0
        ((h.map F).of_iso a)
      exact ⟨j, hj, eq_of_forall_rowLen fun i => by
        rw [rowLen_replicate, ← hKl]; exact hrow i⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨κ, hκ⟩ := Alc.exists_rotate_iterate_root hN P.root j hj.le
      obtain ⟨e⟩ := hrectT j hj κ hκ
      exact hrefl ((Ver.isInvertible_rect hN hl hnl hidem _ hγ hβ hP j hj.le κ hκ).of_iso e.symm)
  -- the orbits
  have h2 : ∀ μ ∈ Γ, ∀ ν ∈ Γ, ∀ j < N, Nonempty (V (rect j K) ⊗ V μ ≅ V ν) →
      ∃ κ : Alc N (N + K) (j * (N + K - N) + μ.card),
        Nonempty (F.obj (V ν) ≅ P.T _ κ) := fun μ hμ ν hν j hj ⟨e⟩ => by
    obtain ⟨a⟩ := hFy μ hμ
    obtain ⟨f⟩ := hshift j hj (Ver.reducedObj P ⟨μ, mem_reduced_of_admissible hμ⟩)
    obtain ⟨κ, ⟨g⟩⟩ := Ver.exists_current_power hN hl hnl hidem _ hγ hβ
      (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1 (mem_reduced_of_admissible hμ).2) j
    exact ⟨κ, ⟨(F.mapIso e).symm ≪≫ (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerLeftIso _ a ≪≫
      f ≪≫ g⟩⟩
  have hfree : ∀ μ ∈ Γ, ∀ j < N, Nonempty (V (rect j K) ⊗ V μ ≅ V μ) → j = 0 := by
    rintro μ hμ j hj ⟨e⟩
    obtain ⟨a⟩ := hFy μ hμ
    obtain ⟨f⟩ := hshift j hj (Ver.reducedObj P ⟨μ, mem_reduced_of_admissible hμ⟩)
    exact Nat.eq_zero_of_dvd_of_lt (Ver.dvd_of_current_power_iso hN hl hnl hidem _ hγ hβ hP hcop'
      (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1 (mem_reduced_of_admissible hμ).2)
      (f.symm ≪≫ whiskerLeftIso _ a.symm ≪≫ Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso e ≪≫ a)) hj
  have hlevel : ∀ {ν : YoungDiagram} (hν : ν ∈ Γ) {m : ℕ} (κ : Alc N (N + K) m),
      Nonempty (F.obj (V ν) ≅ P.T m κ) → (N ∣ ν.card ↔ N ∣ m) := by
    rintro ν hν m κ ⟨e⟩
    obtain ⟨b⟩ := hFy ν hν
    have hne : (e.symm ≪≫ b).hom ≠ 0 := fun h => P.ne_zero _ κ (by
      rw [← (e.symm ≪≫ b).hom_inv_id, h, zero_comp])
    have h := hP.level _ _ κ (Alc.ofReduced ν (mem_reduced_of_admissible hν).1
      (mem_reduced_of_admissible hν).2) _ hne
    exact ⟨fun hd => (Nat.modEq_zero_iff_dvd).1 (h.trans (Nat.modEq_zero_iff_dvd.2 hd)),
      fun hd => (Nat.modEq_zero_iff_dvd).1 (h.symm.trans (Nat.modEq_zero_iff_dvd.2 hd))⟩
  have horbit : ∀ μ ∈ Γ, ∃! ν : YoungDiagram, ν ∈ Γ₀ ∧
      ∃ j, j < N ∧ Nonempty (V (rect j K) ⊗ V μ ≅ V ν) := by
    intro μ hμ
    obtain ⟨j, ⟨hj, hd⟩, huniq⟩ := existsUnique_shift (by omega : 0 < N) hcop' μ.card
    obtain ⟨a⟩ := hFy μ hμ
    obtain ⟨f⟩ := hshift j hj (Ver.reducedObj P ⟨μ, mem_reduced_of_admissible hμ⟩)
    obtain ⟨κ, ⟨g⟩⟩ := Ver.exists_current_power hN hl hnl hidem _ hγ hβ
      (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1 (mem_reduced_of_admissible hμ).2) j
    let u : F.obj (V (rect j K) ⊗ V μ) ≅ P.T _ κ :=
      (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerLeftIso _ a ≪≫ f ≪≫ g
    have hs : Simple (F.obj (V (rect j K) ⊗ V μ)) := by
      have := P.simple_T _ κ
      exact Simple.of_iso u
    have : Simple ((F.asEquivalence.functor ⋙ F.asEquivalence.inverse).obj
        (V (rect j K) ⊗ V μ)) := simple_obj F.inv (F.obj (V (rect j K) ⊗ V μ))
    obtain ⟨ν, hν, ⟨e⟩⟩ := hsurj (V (rect j K) ⊗ V μ)
      (Simple.of_iso (F.asEquivalence.unitIso.app _))
    refine ⟨ν, ⟨⟨hν, (hlevel hν κ ⟨F.mapIso e.symm ≪≫ u⟩).2 hd⟩, j, hj, ⟨e⟩⟩, ?_⟩
    rintro ν' ⟨⟨hν', hd'⟩, j', hj', ⟨e'⟩⟩
    obtain ⟨κ', hκ'⟩ := h2 μ hμ ν' hν' j' hj' ⟨e'⟩
    obtain rfl := huniq j' ⟨hj', (hlevel hν' κ' hκ').1 hd'⟩
    exact hinj ν' hν' ν hν ⟨e'.symm ≪≫ e⟩
  -- the centralizer of the current
  have hcen : ∀ ν ∈ Γ, (TensorCat.centralizer (ObjectProperty.singleton (V (rect 1 K))) (V ν) ↔
      N ∣ ν.cells.card) := fun ν hν => by
    obtain ⟨a⟩ := hFy ν hν
    refine Iff.trans ?_ (Ver.centralizer_current_iff hN hl hnl hidem _ hβ hxprim hγx hq
      (Alc.ofReduced ν (mem_reduced_of_admissible hν).1 (mem_reduced_of_admissible hν).2))
    rw [Ver.centralizer_singleton_iff]
    refine ⟨fun h => ?_, fun h Y hY => ?_⟩
    · exact (TensorCat.centralize_congr a eJ).1
        ((TensorCat.centralize_map_iff F).2 (h _ ((ObjectProperty.singleton_iff _ _).2 rfl)))
    · obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
      exact (TensorCat.centralize_map_iff F).1 ((TensorCat.centralize_congr a eJ).2 h)
  have hP₀ : ∀ X, P₀ X ↔
      TensorCat.centralizer (ObjectProperty.singleton (V (rect 1 K))) X := fun X => by
    constructor
    · rintro ⟨n, f, b, ⟨hb⟩, ⟨e⟩⟩
      exact TensorCat.centralizer_of_iso e
        (TensorCat.centralizer_of_isBilimit hb fun i => (hcen _ (f i).2.1).2 (f i).2.2)
    · intro hX
      obtain ⟨D⟩ := TensorCat.nonempty_decomposition_out ℂ X
      choose μ hμ hiso using fun j => hsurj (D.idx j).out inferInstance
      have hd : ∀ j, μ j ∈ Γ₀ := fun j => ⟨hμ j, (hcen _ (hμ j)).1
        (TensorCat.centralizer_of_iso (hiso j).some
          (TensorCat.centralizer_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ hX))⟩
      let b₀ : Bicone fun j => (D.idx j).out :=
        { pt := X
          π := D.π
          ι := D.ι
          ι_π := fun j j' => by
            split_ifs with h
            · subst h; simp [D.ι_π]
            · exact D.ι_π_ne j j' h }
      obtain ⟨b, hb, hpt⟩ := TensorCat.exists_bicone_of_iso (fun j => (hiso j).some) b₀
        (isBilimitOfTotal b₀ D.total)
      exact ⟨D.n, fun j => ⟨μ j, hd j⟩, b, hb, ⟨eqToIso hpt⟩⟩
  have hP₀eq : P₀ = TensorCat.centralizer (ObjectProperty.singleton (V (rect 1 K))) :=
    funext fun X => propext (hP₀ X)
  have hsingle : ∀ X : H, Simple X → P₀ X →
      ∃! μ : YoungDiagram, μ ∈ Γ₀ ∧ Nonempty (X ≅ V μ) := fun X hX h => by
    obtain ⟨μ, hμ, ⟨e⟩⟩ := hsurj X hX
    refine ⟨μ, ⟨⟨hμ, (hcen μ hμ).1 (TensorCat.centralizer_of_iso e ((hP₀ X).1 h))⟩, ⟨e⟩⟩, ?_⟩
    rintro ν ⟨⟨hν, -⟩, ⟨e'⟩⟩
    exact hinj ν hν μ hμ ⟨e'.symm ≪≫ e⟩
  -- the two factors, in the Verlinde category
  have hmap : ∀ X : H, P₀ X ↔
      TensorCat.centralizer (ObjectProperty.singleton (Ver.current P hN)) (F.obj X) := fun X => by
    rw [hP₀, Ver.centralizer_singleton_iff]
    refine ⟨fun h => ?_, fun h Y hY => ?_⟩
    · exact (TensorCat.centralize_congr (Iso.refl _) eJ).1
        ((TensorCat.centralize_map_iff F).2 (h _ ((ObjectProperty.singleton_iff _ _).2 rfl)))
    · obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
      exact (TensorCat.centralize_map_iff F).1
        ((TensorCat.centralize_congr (Iso.refl _) eJ).2 h)
  have hmap' : ∀ X : H, TensorCat.centralizer P₀ X ↔ TensorCat.centralizer
      (TensorCat.centralizer (ObjectProperty.singleton (Ver.current P hN))) (F.obj X) := fun X => by
    refine ⟨fun h Y hY => ?_, fun h Y hY => (TensorCat.centralize_map_iff F).1
      (h _ ((hmap Y).1 hY))⟩
    refine TensorCat.Centralize.of_iso_right (F.objObjPreimageIso Y)
      ((TensorCat.centralize_map_iff F).2 (h _ ((hmap _).2 ?_)))
    exact TensorCat.centralizer_of_iso (F.objObjPreimageIso Y).symm hY
  have hmodP₀ : TensorCat.IsModularSubcategory ℂ θ P₀ := by
    rw [hP₀eq]
    refine TensorCat.isModularSubcategory_of_centralizer_simple_iso_unit hθ _
      (fun X hX => TensorCat.centralizer_of_exactPairing hX) fun X hX h₀ hc₀ => ?_
    rw [← hP₀eq] at h₀ hc₀
    obtain ⟨u⟩ := Ver.nonempty_iso_unit_of_degreeZero hN hl hnl hidem _ hγ hβ hP hcop' hxprim hγx
      hq (@simple_obj _ _ _ _ _ _ F _ X hX) ((hmap X).1 h₀) ((hmap' X).1 hc₀)
    exact ⟨F.preimageIso (u ≪≫ Functor.Monoidal.εIso F)⟩
  have hQ : TensorCat.maximalPointedSubcategory ℂ H = TensorCat.centralizer P₀ :=
    TensorCat.centralizer_eq_maximalPointedSubcategory_of_forall_simple ℂ P₀ fun X hX => by
      rw [hmap', Ver.centralizer_degreeZero_iff_isInvertible hN hl hnl hidem _ hγ hβ hP hcop'
        hxprim hγx hq (@simple_obj _ _ _ _ _ _ F _ X hX)]
      exact ⟨hrefl, fun h => h.map F⟩
  have hmodQ : TensorCat.IsModularSubcategory ℂ θ
      (TensorCat.maximalPointedSubcategory ℂ H) := by
    rw [hQ]
    exact hmodP₀.centralizer ℂ θ hθ
      (fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ X) P₀
  -- one strand and the column
  obtain ⟨eU⟩ := hFcol (rect N 1) (by rw [colLen_replicate]; simp)
    (by rw [colLen_replicate]; simp)
  have hbox1 : (rect 1 1).colLen 1 = 0 := by rw [colLen_replicate]; simp
  obtain ⟨eX⟩ := hFbox (rect 1 1) hbox1 (by
    rw [cells_of_column hbox1, colLen_replicate]; simp)
  have hvec : 𝟙 (Ver.vectorObj s N) ≠ 0 := by
    have : Simple (Ver.vectorObj s N) := Ver.simple_vector
      (sq_ne_one_of_one_lt_orderOf (by omega)) fun h => by
        have h' : (s ^ 2) ^ N = 1 := Units.ext (by
          push_cast
          exact ((sum_pivotWeight_eq_zero_iff s (by omega)).1 h).2)
        have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h')
        omega
    exact id_nonzero _
  have : Simple (𝟙_ (Ver s N).1) := TensorCat.simple_unit_of_isSemisimple ℂ
  obtain ⟨-, -, hdim⟩ := Ver.skein_data (x := x) hc hN (by omega) hR
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, T, hTm, hT⟩ :=
    TensorCat.exists_isModularDeligneProduct_of_isModularSubcategory ℂ hθ hQ hmodP₀
  refine ⟨hθ, ⟨⟨F.preimageIso (eU ≪≫ Functor.Monoidal.εIso F)⟩, ?_, ?_⟩, hH,
    ⟨⟨hθ.1.2, hclass⟩, hinv, hpowJ, hpowN⟩, ⟨hfree, horbit, hsingle⟩, ⟨hmodP₀, hmodQ⟩,
    i₁, i₂, i₃, i₄, i₅, i₆, ⟨T, hTm, hT⟩, hP₀⟩
  · rw [← TensorCat.ribbonScalarDim_map ℂ F hFt, TensorCat.ribbonScalarDim_eq_of_iso ℂ _ eX,
      TensorCat.ribbonScalarDim, hdim]
    exact TensorCat.endScalar_smul_id ℂ (id_nonzero (𝟙_ (Ver s N).1)) _
  · rw [← TensorCat.twistScalar_map ℂ F hFt, TensorCat.twistScalar_eq_of_iso ℂ _ eX,
      TensorCat.twistScalar, Ver.twist_app_vectorObj hc]
    refine (TensorCat.endScalar_smul_id ℂ hvec _).trans ?_
    rw [hx, hs, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    field_simp
    ring

end Homfly

end
