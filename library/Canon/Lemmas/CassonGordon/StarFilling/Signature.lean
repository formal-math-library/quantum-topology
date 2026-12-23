/-
The classes of a centre with three legs.
-/
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.CassonGordon.StarFilling.Connecting
import Canon.Lemmas.CassonGordon.StarFilling.PlaneForm
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen

/-!
# The classes of a centre with three legs

In a closed oriented 4-manifold let a star have ends beyond every compact set with periods
`t' i = f i * γ i`.  A class with compact support in the star vanishes near an end, so it pairs with
the connecting class of a leg as a multiple of its period round that leg; as the sum of the three
connecting classes is zero the multiple is one for all legs, and the form is that multiple of
`∑ f i * y i ^ 2` on the periods of sum zero.  For `f 0 f 1 + f 1 f 2 + f 2 f 0 < 0` its signature
is zero, whatever the multiple.  A map which keeps centre, legs and periods fixes all classes.

## Main results

* `CassonGordon.IsStarCover.cupPairing_connecting_eq_zero`: the pairing is local.
* `CassonGordon.IsStarCover.signatureOn_classesIn_eq_zero`: the signature.
* `CassonGordon.IsStarCover.cohomologyRep_eq_self`: the classes are invariant.
-/

open Set Module AlgebraicTopology

noncomputable section

namespace CassonGordon.IsStarCover

variable {X : Type} [TopologicalSpace X] [T2Space X] {O : singularChain X 4 → X → Prop}
  {A : Set X} {B : Fin 3 → Set X} {Θ : singularCochain X ℚ 1}
  {t : Fin 3 → singularCochain X ℚ 1 →ₗ[ℚ] ℚ}

open Classical in
/-- **A class which dies on a leg near the end is orthogonal to the class of that leg.** -/
theorem cupPairing_connecting_eq_zero [LocallyCompactSpace X] (hO : IsOrientation O)
    (h : IsStarCover A B Θ t) (i : Fin 3) {E : Set X} (hE : IsOpen E)
    (hEc : IsCompact ((A ∪ ⋃ j, B j) \ E)) {φ : singularCochain X ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (A ∪ ⋃ j, B j) 2)
    {β : singularCochain X ℚ 1}
    (hβ : IsVanishingOn (φ - singularCoboundary ℚ X ℚ 1 β) (B i))
    (hex : β ∈ coboundariesOn (E ∩ B i) 1) :
    Oriented.cupPairing O (A ∪ ⋃ j, B j) (h.connecting i) φ = 0 := by
  obtain ⟨u, hu⟩ := mem_coboundariesOn_succ.1 hex
  set γ := β - singularCoboundary ℚ X ℚ 0 u with hγdef
  have hγ : IsVanishingOn (φ - singularCoboundary ℚ X ℚ 1 γ) (B i) := by
    rwa [hγdef, map_sub, singularCoboundary_sq_apply, sub_zero]
  have hBV : B i ⊆ A ∪ ⋃ j, B j := (subset_iUnion B i).trans subset_union_right
  -- the core of the leg off the end, and a compact neighbourhood of it in the leg
  have hC : IsCompact (((A ∪ ⋃ j, B j) \ E) \ others A B i) := hEc.diff (h.isOpen_others i)
  have hCB : ((A ∪ ⋃ j, B j) \ E) \ others A B i ⊆ B i := fun x hx =>
    ((leg_union_others (A := A) (B := B) i).symm ▸ hx.1.1 : x ∈ B i ∪ others A B i).resolve_right
      hx.2
  obtain ⟨K₁, hK₁, hCK₁, hK₁B⟩ := exists_compact_between hC (h.isOpen_leg i) hCB
  obtain ⟨hφc, hφd⟩ := mem_compactSupportCocycles.1 hφ
  obtain ⟨K, hK, hKV, hφK⟩ := hφc
  -- the primitive cut off outside the neighbourhood
  let γ' : singularCochain X ℚ 1 := fun σ =>
    if ∃ s, SingularSimplex.toMap σ s ∈ K₁ then γ σ else 0
  have hγ'K : IsVanishingOn γ' K₁ᶜ := fun σ hσ => if_neg fun ⟨s, hs⟩ => hσ s hs
  set U₁ := interior K₁ ∪ E ∩ B i with hU₁def
  have hU₁B : U₁ ⊆ B i := union_subset (interior_subset.trans hK₁B) inter_subset_right
  have hU₁ : IsOpen U₁ := isOpen_interior.union (hE.inter (h.isOpen_leg i))
  have hγγ' : IsVanishingOn (γ' - γ) U₁ := fun σ hσ => by
    rw [Pi.sub_apply, sub_eq_zero]
    show (if _ then _ else _) = _
    split_ifs with hex'
    · rfl
    · have hQ : ∀ s, SingularSimplex.toMap σ s ∈ E ∩ B i := fun s =>
        (hσ s).resolve_left fun hs => hex' ⟨s, interior_subset hs⟩
      exact (hu σ hQ).symm
  set φ₁ := φ - singularCoboundary ℚ X ℚ 1 γ' with hφ₁
  have hφ₁U : IsVanishingOn φ₁ U₁ := fun σ hσ => by
    have h1 := hγ.mono hU₁B σ hσ
    have h2 := hγγ'.singularCoboundary ℚ σ hσ
    rw [map_sub (singularCoboundary ℚ X ℚ 1) γ' γ] at h2
    simp only [hφ₁, Pi.sub_apply] at h1 h2 ⊢
    linarith
  have hO₁ : IsOpen ((K ∪ K₁)ᶜ) := (hK.union hK₁).isClosed.isOpen_compl
  have hφ₁O : IsVanishingOn φ₁ (K ∪ K₁)ᶜ :=
    (hφK.mono (compl_subset_compl.2 subset_union_left)).sub
      ((hγ'K.mono (compl_subset_compl.2 subset_union_right)).singularCoboundary ℚ)
  have hd : singularCoboundary ℚ X ℚ 2 φ₁ = 0 := by
    rw [hφ₁, map_sub, hφd, singularCoboundary_sq_apply, sub_zero]
  obtain ⟨ζ, -, hζO, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℚ) hU₁ hO₁ φ₁ hφ₁U
    hφ₁O (by rw [hd]; exact isVanishingOn_zero _ _)
  -- what is left lives off the leg's core
  set φ₂ := φ₁ - singularCoboundary ℚ X ℚ 1 ζ with hφ₂
  have hφ₂c : φ₂ ∈ compactSupportCocycles (others A B i) 2 := by
    refine mem_compactSupportCocycles.2 ⟨⟨(K ∪ K₁) \ U₁, (hK.union hK₁).diff hU₁,
      fun x ⟨hx, hxU⟩ => ?_, hζ.mono fun x hx => ?_⟩, ?_⟩
    · have hxV : x ∈ A ∪ ⋃ j, B j := hx.elim (fun h' => hKV h') fun h' => hBV (hK₁B h')
      by_contra hxo
      have hxB : x ∈ B i :=
        ((leg_union_others (A := A) (B := B) i).symm ▸ hxV :
          x ∈ B i ∪ others A B i).resolve_right hxo
      exact hxU (Or.inl (hCK₁ ⟨⟨hxV, fun hxE => hxU (Or.inr ⟨hxE, hxB⟩)⟩, hxo⟩))
    · by_cases hxK : x ∈ K ∪ K₁
      · exact Or.inl (not_not.1 fun hxU => hx ⟨hxK, hxU⟩)
      · exact Or.inr hxK
    · rw [hφ₂, map_sub, hd, singularCoboundary_sq_apply, sub_zero]
  have hcob : singularCoboundary ℚ X ℚ 1 (γ' + ζ) ∈
      compactSupportCoboundaries (A ∪ ⋃ j, B j) 2 :=
    mem_compactSupportCoboundaries_succ.2 ⟨γ' + ζ, ⟨K ∪ K₁, hK.union hK₁,
      union_subset hKV (hK₁B.trans hBV),
      (hγ'K.mono (compl_subset_compl.2 subset_union_right)).add hζO⟩, rfl⟩
  have hsub : others A B i ⊆ A ∪ ⋃ j, B j :=
    subset_union_right.trans (leg_union_others (A := A) (B := B) i).subset
  have hφeq : φ = φ₂ + singularCoboundary ℚ X ℚ 1 (γ' + ζ) := by
    rw [hφ₂, hφ₁, map_add]
    abel
  rw [hφeq, Oriented.cupPairing_add_right hO h.isOpen_star rfl (h.connecting_mem i)
      (compactSupportCocycles_mono hsub 2 hφ₂c)
      (compactSupportCoboundaries_le_compactSupportCocycles _ _ hcob),
    Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO h.isOpen_star rfl
      (h.connecting_mem i) hcob, add_zero,
    ← Oriented.cupPairing_eq_of_subset hO rfl (h.isOpen_others i) h.isOpen_star hsub
      (h.connecting_mem i) hφ₂c]
  exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO (h.isOpen_others i) rfl
    (mem_coboundariesOn_of_isVanishingOn (h.connecting_isVanishingOn i)) hφ₂c

variable [CompactSpace X]

/-- A class of the closed manifold pairs with a class of the star through its periods. -/
theorem selfPairing_eq_sum (hO : IsOrientation O) (h : IsStarCover A B Θ t)
    {ψ φ : singularCochain X ℚ 2} (hψ : ψ ∈ singularCocyclesB ℚ X ℚ 2)
    (hφ : φ ∈ compactSupportCocycles (A ∪ ⋃ j, B j) 2) {α : singularCochain X ℚ 1}
    (hα : IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 α) A)
    {β : Fin 3 → singularCochain X ℚ 1}
    (hβ : ∀ j, IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 (β j)) (B j)) :
    Oriented.selfPairing hO (k := 2) rfl (cocycleClass hψ)
        (cocycleClass (show φ ∈ singularCocyclesB ℚ X ℚ 2 from hφ.2)) =
      ∑ i, t i (β i - α) * Oriented.cupPairing O (A ∪ ⋃ j, B j) (h.connecting i) φ := by
  have hψV : ψ ∈ cocyclesOn (A ∪ ⋃ j, B j) 2 :=
    cocyclesOn_anti (subset_univ _) 2 (by rw [cocyclesOn_univ]; exact hψ)
  have hmem := h.sub_sum_connecting_mem hψV hα hβ
  have h0 := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO h.isOpen_star rfl hmem hφ
  have hc : ∀ i, ∀ r : ℚ, r • h.connecting i ∈ cocyclesOn (A ∪ ⋃ j, B j) 2 := fun i r =>
    Submodule.smul_mem _ r (h.connecting_mem i)
  rw [Fin.sum_univ_three, Oriented.cupPairing_sub_left hO h.isOpen_star rfl hψV
      (Submodule.add_mem _ (Submodule.add_mem _ (hc _ _) (hc _ _)) (hc _ _)) hφ,
    Oriented.cupPairing_add_left hO h.isOpen_star rfl
      (Submodule.add_mem _ (hc _ _) (hc _ _)) (hc _ _) hφ,
    Oriented.cupPairing_add_left hO h.isOpen_star rfl (hc _ _) (hc _ _) hφ,
    Oriented.cupPairing_smul_left hO h.isOpen_star rfl _ (h.connecting_mem _) hφ,
    Oriented.cupPairing_smul_left hO h.isOpen_star rfl _ (h.connecting_mem _) hφ,
    Oriented.cupPairing_smul_left hO h.isOpen_star rfl _ (h.connecting_mem _) hφ,
    sub_eq_zero] at h0
  rw [Oriented.selfPairing_mk, ← Oriented.cupPairing_eq_of_subset hO rfl h.isOpen_star isOpen_univ
    (subset_univ _) (by rw [cocyclesOn_univ]; exact hψ) hφ, h0, Fin.sum_univ_three]

/-- **The classes of the star are fixed** by a map which keeps the centre, the legs and the
periods of the regions. -/
theorem selfPairing_map_eq (hO : IsOrientation O) (h : IsStarCover A B Θ t) (g : C(X, X))
    (hA : MapsTo g A A) (hB : ∀ i, MapsTo g (B i) (B i))
    (hper : ∀ i, ∀ η ∈ cocyclesOn (A ∩ B i) 1, t i (singularCochainMap ℚ ℚ 1 g η) = t i η)
    (x : singularCohomologyB ℚ X ℚ 2) {y : singularCohomologyB ℚ X ℚ 2}
    (hy : y ∈ classesIn (A ∪ ⋃ j, B j) 2) :
    Oriented.selfPairing hO (k := 2) rfl (singularCohomologyB.map ℚ ℚ 2 g x) y =
      Oriented.selfPairing hO (k := 2) rfl x y := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hy
  have hψ' : ψ ∈ cocyclesOn (univ : Set X) 2 := by rw [cocyclesOn_univ]; exact hψ
  obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1
    (h.centre_two (cocyclesOn_anti (subset_univ _) 2 hψ'))
  choose β hβ using fun j => mem_coboundariesOn_succ.1
    (h.leg_two j (cocyclesOn_anti (subset_univ _) 2 hψ'))
  have hpull : ∀ {S : Set X} {η : singularCochain X ℚ 1}, MapsTo g S S →
      IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 η) S →
      IsVanishingOn (singularCochainMap ℚ ℚ 2 g ψ -
        singularCoboundary ℚ X ℚ 1 (singularCochainMap ℚ ℚ 1 g η)) S := fun {S η} hS hη => by
    have := (hη.singularCochainMap ℚ g).mono hS
    rwa [map_sub, singularCochainMap_singularCoboundary] at this
  have hclass : singularCohomologyB.map ℚ ℚ 2 g (cocycleClass hψ) =
      cocycleClass (singularCocycleMap ℚ ℚ 2 g ⟨ψ, hψ⟩).2 := rfl
  rw [hclass]
  refine (h.selfPairing_eq_sum hO _ hφ (hpull hA hα) (fun j => hpull (hB j) (hβ j))).trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans (h.selfPairing_eq_sum hO hψ hφ hα hβ).symm)
  congr 1
  rw [← map_sub]
  refine hper i _ fun σ hσ => ?_
  have h1 := hα σ fun s => (hσ s).1
  have h2 := hβ i σ fun s => (hσ s).2
  rw [map_sub]
  simp only [Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- The classes of the star are invariant under a group which keeps centre, legs and periods. -/
theorem cohomologyRep_eq_self {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (h : IsStarCover A B Θ t) (hA : ∀ g : G, MapsTo (g • ·) A A)
    (hB : ∀ (g : G) i, MapsTo (g • ·) (B i) (B i))
    (hper : ∀ (g : G) i, ∀ η ∈ cocyclesOn (A ∩ B i) 1,
      t i (singularCochainMap ℚ ℚ 1 ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) η) = t i η)
    (g : G) {x : singularCohomologyB ℚ X ℚ 2} (hx : x ∈ classesIn (A ∪ ⋃ j, B j) 2) :
    cohomologyRep G X 2 g x = x := by
  refine sub_eq_zero.1 (Oriented.eq_zero_of_selfPairing hO (by norm_num) (k := 2) rfl fun y => ?_)
  have hsymm := Oriented.selfPairing_isSymm hO (k := 2) rfl even_two
  have h1 := h.selfPairing_map_eq hO ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) (hA g) (hB g)
    (hper g) y hx
  have h2 : cohomologyRep G X 2 g⁻¹ y =
      singularCohomologyB.map ℚ ℚ 2 ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) y := by
    show singularCohomologyB.map ℚ ℚ 2 ((Homeomorph.smul g⁻¹⁻¹ : X ≃ₜ X) : C(X, X)) y = _
    rw [inv_inv]
  rw [← h2, ← Oriented.selfPairing_cohomologyRep hO hg rfl g, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply] at h1
  rw [map_sub, LinearMap.sub_apply, hsymm.eq, hsymm.eq x y, h1, sub_self]

omit [CompactSpace X] in
/-- **The classes of the star separate two of the connecting classes.** -/
theorem exists_cupPairing_connecting_eq (hO : IsOrientation O) (h : IsStarCover A B Θ t)
    (x y : ℚ) :
    ∃ φ ∈ compactSupportCocycles (A ∪ ⋃ j, B j) 2,
      Oriented.cupPairing O (A ∪ ⋃ j, B j) (h.connecting 0) φ = x ∧
        Oriented.cupPairing O (A ∪ ⋃ j, B j) (h.connecting 1) φ = y := by
  set V := A ∪ ⋃ j, B j with hVdef
  let l : compactSupportCocycles V 2 →ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun φ => (Oriented.cupPairing O V (h.connecting 0) (φ : singularCochain X ℚ 2),
        Oriented.cupPairing O V (h.connecting 1) (φ : singularCochain X ℚ 2))
      map_add' := fun φ φ' => Prod.ext
        (Oriented.cupPairing_add_right hO h.isOpen_star rfl (h.connecting_mem 0) φ.2 φ'.2)
        (Oriented.cupPairing_add_right hO h.isOpen_star rfl (h.connecting_mem 1) φ.2 φ'.2)
      map_smul' := fun r φ => Prod.ext
        (Oriented.cupPairing_smul_right hO h.isOpen_star rfl r (h.connecting_mem 0) φ.2)
        (Oriented.cupPairing_smul_right hO h.isOpen_star rfl r (h.connecting_mem 1) φ.2) }
  suffices hl : LinearMap.range l = ⊤ by
    obtain ⟨φ, hφ⟩ := LinearMap.range_eq_top.1 hl (x, y)
    exact ⟨φ, φ.2, congrArg Prod.fst hφ, congrArg Prod.snd hφ⟩
  by_contra hne
  obtain ⟨F, hF, hFl⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  set a : Fin 3 → ℚ := ![F (1, 0), F (0, 1), 0] with ha
  have hmem : ∑ i, a i • h.connecting i ∈ coboundariesOn V 2 := by
    refine (Oriented.isPoincareDualityOn_of_isOpen hO (by norm_num) h.isOpen_star
      ).mem_coboundariesOn (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (h.connecting_mem i)) fun q hq φ hφ => ?_
    obtain rfl : q = 2 := by omega
    have h0 : F (l ⟨φ, hφ⟩) = 0 := by
      have : F (l ⟨φ, hφ⟩) ∈ (LinearMap.range l).map F :=
        Submodule.mem_map_of_mem ⟨_, rfl⟩
      rwa [hFl, Submodule.mem_bot] at this
    rw [show l ⟨φ, hφ⟩ = Oriented.cupPairing O V (h.connecting 0) φ • ((1, 0) : ℚ × ℚ) +
        Oriented.cupPairing O V (h.connecting 1) φ • ((0, 1) : ℚ × ℚ) by simp [l], map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    rw [Fin.sum_univ_three, show a 2 = 0 from rfl, zero_smul, add_zero,
      Oriented.cupPairing_add_left hO h.isOpen_star rfl
        (Submodule.smul_mem _ _ (h.connecting_mem _))
        (Submodule.smul_mem _ _ (h.connecting_mem _)) hφ,
      Oriented.cupPairing_smul_left hO h.isOpen_star rfl _ (h.connecting_mem _) hφ,
      Oriented.cupPairing_smul_left hO h.isOpen_star rfl _ (h.connecting_mem _) hφ,
      show a 0 = F (1, 0) from rfl, show a 1 = F (0, 1) from rfl]
    linarith
  have h02 := h.eq_of_sum_connecting_mem hmem 0 2
  have h12 := h.eq_of_sum_connecting_mem hmem 1 2
  refine hF (LinearMap.ext fun z => ?_)
  rw [show z = z.1 • ((1, 0) : ℚ × ℚ) + z.2 • ((0, 1) : ℚ × ℚ) by simp, map_add, map_smul,
    map_smul]
  simp only [ha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02 h12
  simp [h02, h12]

/-- **The signature of a star with ends of periods `f`.** -/
theorem signatureOn_classesIn_eq_zero (hO : IsOrientation O) (h : IsStarCover A B Θ t)
    {f : Fin 3 → ℚ} (hf : f 0 * f 1 + f 1 * f 2 + f 2 * f 0 < 0)
    (hends : ∀ K, IsCompact K → K ⊆ A ∪ ⋃ j, B j →
      ∃ E, Disjoint E K ∧ IsStarEnd A B E t f) :
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (A ∪ ⋃ j, B j) 2) = 0 := by
  classical
  have := Oriented.finiteDimensional_middle hO (by norm_num : (4 : ℕ) ≠ 0) (k := 2) rfl
  set V := A ∪ ⋃ j, B j with hVdef
  have hlin : ∀ i, ∀ φ ∈ compactSupportCocycles V 2, ∀ φ' ∈ compactSupportCocycles V 2,
      Oriented.cupPairing O V (h.connecting i) (φ + φ') =
        Oriented.cupPairing O V (h.connecting i) φ + Oriented.cupPairing O V (h.connecting i) φ' :=
    fun i φ hφ φ' hφ' =>
      Oriented.cupPairing_add_right hO h.isOpen_star rfl (h.connecting_mem i) hφ hφ'
  let L₀ : compactSupportCocycles V 2 →ₗ[ℚ] Fin 3 → ℚ :=
    { toFun := fun φ i => Oriented.cupPairing O V (h.connecting i) (φ : singularCochain X ℚ 2)
      map_add' := fun φ φ' => funext fun i => hlin i _ φ.2 _ φ'.2
      map_smul' := fun r φ => funext fun i => by
        simpa using Oriented.cupPairing_smul_right hO h.isOpen_star rfl r (h.connecting_mem i)
          φ.2 }
  obtain ⟨φa, hφa, hφa0, hφa1⟩ := h.exists_cupPairing_connecting_eq hO 1 0
  obtain ⟨φb, hφb, hφb0, hφb1⟩ := h.exists_cupPairing_connecting_eq hO 0 1
  -- finitely many cocycles, and an end off their supports
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (classesIn (M := X) V 2))
  have hrep : ∀ s : S, ∃ (φ : singularCochain X ℚ 2) (hφ : φ ∈ compactSupportCocycles V 2),
      (s : singularCohomologyB ℚ X ℚ 2) =
        cocycleClass (show φ ∈ singularCocyclesB ℚ X ℚ 2 from hφ.2) := fun s =>
    exists_mk_eq_of_mem_classesIn (hS ▸ Submodule.subset_span s.2)
  choose φs hφs hs using hrep
  obtain ⟨Ka, hKa, hKaV, hφaK⟩ := hφa.1
  obtain ⟨Kb, hKb, hKbV, hφbK⟩ := hφb.1
  choose Ks hKs hKsV hφsK using fun s => (hφs s).1
  obtain ⟨E, hEK, hEnd⟩ := hends (Ka ∪ Kb ∪ ⋃ s, Ks s)
    ((hKa.union hKb).union (isCompact_iUnion hKs))
    (union_subset (union_subset hKaV hKbV) (iUnion_subset hKsV))
  have hoff : ∀ {φ : singularCochain X ℚ 2} {K : Set X}, IsVanishingOn φ Kᶜ →
      K ⊆ Ka ∪ Kb ∪ (⋃ s, Ks s) → IsVanishingOn φ E := fun hv hK =>
    hv.mono fun x hx hxK => disjoint_left.1 hEK hx (hK hxK)
  -- the cocycles vanishing on the end
  let Z : Submodule ℚ (compactSupportCocycles V 2) :=
    { carrier := {φ | IsVanishingOn (φ : singularCochain X ℚ 2) E}
      zero_mem' := isVanishingOn_zero _ _
      add_mem' := fun hφ hφ' => IsVanishingOn.add hφ hφ'
      smul_mem' := fun r _ hφ => IsVanishingOn.smul r hφ }
  let p : Z →ₗ[ℚ] singularCohomologyB ℚ X ℚ 2 :=
    ((singularCoboundariesB ℚ X ℚ 2).submoduleOf (singularCocyclesB ℚ X ℚ 2)).mkQ.comp
      ((Submodule.inclusion (inf_le_right : compactSupportCocycles V 2 ≤
        singularCocyclesB ℚ X ℚ 2)).comp Z.subtype)
  have hpr : LinearMap.range p = classesIn V 2 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨φ, rfl⟩
      exact mk_mem_classesIn φ.1.2
    · rw [← hS, Submodule.span_le]
      intro x hx
      exact ⟨⟨⟨φs ⟨x, hx⟩, hφs _⟩, hoff (hφsK _)
        ((subset_iUnion Ks ⟨x, hx⟩).trans subset_union_right)⟩, (hs ⟨x, hx⟩).symm⟩
  rw [← hpr]
  obtain ⟨γ, t', hγA, hγB, hγS⟩ := hEnd.periods
  have hlegs := LinearMap.BilinForm.signatureOn_eq_zero_of_legs (M := Z)
    (Oriented.selfPairing hO (k := 2) rfl) p hf (L₀.comp Z.subtype)
  refine hlegs (fun m => ?_) (fun x y => ?_)
    (fun m y => ∃ (α : singularCochain X ℚ 1) (β : Fin 3 → singularCochain X ℚ 1),
      IsVanishingOn ((m.1 : singularCochain X ℚ 2) - singularCoboundary ℚ X ℚ 1 α) A ∧
      (∀ i, IsVanishingOn ((m.1 : singularCochain X ℚ 2) - singularCoboundary ℚ X ℚ 1 (β i))
        (B i)) ∧ y = fun i => γ i (β i)) (fun m => ?_) ?_ ?_ ?_ ?_
  · -- the three functionals sum to zero
    have h0 := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO h.isOpen_star rfl
      h.sum_connecting_mem m.1.2
    rw [Fin.sum_univ_three, Oriented.cupPairing_add_left hO h.isOpen_star rfl
        (Submodule.add_mem _ (h.connecting_mem _) (h.connecting_mem _)) (h.connecting_mem _) m.1.2,
      Oriented.cupPairing_add_left hO h.isOpen_star rfl (h.connecting_mem _) (h.connecting_mem _)
        m.1.2] at h0
    rw [Fin.sum_univ_three]
    exact h0
  · have ha : (⟨φa, hφa⟩ : compactSupportCocycles V 2) ∈ Z := hoff hφaK (subset_union_left.trans subset_union_left)
    have hb : (⟨φb, hφb⟩ : compactSupportCocycles V 2) ∈ Z := hoff hφbK (subset_union_right.trans subset_union_left)
    refine ⟨x • ⟨⟨φa, hφa⟩, ha⟩ + y • ⟨⟨φb, hφb⟩, hb⟩, ?_, ?_⟩
    · have e := (congrArg (fun w => w 0) (map_add (L₀.comp Z.subtype) (x • ⟨⟨φa, hφa⟩, ha⟩)
        (y • ⟨⟨φb, hφb⟩, hb⟩)))
      simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
      refine e.trans ?_
      show x * Oriented.cupPairing O V (h.connecting 0) φa +
        y * Oriented.cupPairing O V (h.connecting 0) φb = x
      rw [hφa0, hφb0, mul_one, mul_zero, add_zero]
    · have e := (congrArg (fun w => w 1) (map_add (L₀.comp Z.subtype) (x • ⟨⟨φa, hφa⟩, ha⟩)
        (y • ⟨⟨φb, hφb⟩, hb⟩)))
      simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
      refine e.trans ?_
      show x * Oriented.cupPairing O V (h.connecting 1) φa +
        y * Oriented.cupPairing O V (h.connecting 1) φb = y
      rw [hφa1, hφb1, mul_one, mul_zero, zero_add]
  · obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1 (h.centre_two
      (cocyclesOn_anti (subset_univ A) 2 (by rw [cocyclesOn_univ]; exact m.1.2.2)))
    choose β hβ using fun i => mem_coboundariesOn_succ.1 (h.leg_two i
      (cocyclesOn_anti (subset_univ (B i)) 2 (by rw [cocyclesOn_univ]; exact m.1.2.2)))
    exact ⟨_, α, β, hα, hβ, rfl⟩
  · rintro m y m' y' r ⟨α, β, hα, hβ, rfl⟩ ⟨α', β', hα', hβ', rfl⟩
    refine ⟨α - r • α', fun i => β i - r • β' i, fun σ hσ => ?_, fun i σ hσ => ?_,
      funext fun i => by simp⟩
    · have h1 := hα σ hσ
      have h2 := hα' σ hσ
      simp only [map_sub, map_smul, Pi.sub_apply, Submodule.coe_sub, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h1 h2 ⊢
      rw [h1, h2]
    · have h1 := hβ i σ hσ
      have h2 := hβ' i σ hσ
      simp only [map_sub, map_smul, Pi.sub_apply, Submodule.coe_sub, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h1 h2 ⊢
      rw [h1, h2]
  · rintro m y i ⟨α, β, hα, hβ, rfl⟩ hi
    have hclosed : β i ∈ cocyclesOn (E ∩ B i) 1 := fun σ hσ => by
      have h1 := hβ i σ fun s => (hσ s).2
      have h2 := m.2 σ fun s => (hσ s).1
      simp only [Pi.sub_apply] at h1
      linarith
    exact h.cupPairing_connecting_eq_zero hO i hEnd.isOpen_end hEnd.isCompact_diff m.1.2
      (hβ i) ((hγB i _ hclosed).2 hi)
  · rintro m y ⟨α, β, hα, hβ, rfl⟩
    have hαE : α ∈ cocyclesOn (E ∩ A) 1 := fun σ hσ => by
      have h1 := hα σ fun s => (hσ s).2
      have h2 := m.2 σ fun s => (hσ s).1
      simp only [Pi.sub_apply] at h1
      linarith
    rw [← (hγA α hαE).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : α - β i ∈ cocyclesOn (A ∩ B i) 1 := fun σ hσ => by
      have h1 := hα σ fun s => (hσ s).1
      have h2 := hβ i σ fun s => (hσ s).2
      rw [map_sub]
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith
    have h0 := (hγS i _ hS).1
    rw [map_sub] at h0
    linarith
  · rintro m y ⟨α, β, hα, hβ, rfl⟩
    have hαE : α ∈ cocyclesOn (E ∩ A) 1 := fun σ hσ => by
      have h1 := hα σ fun s => (hσ s).2
      have h2 := m.2 σ fun s => (hσ s).1
      simp only [Pi.sub_apply] at h1
      linarith
    refine ⟨t' 0 α, fun m' => (h.selfPairing_eq_sum hO m.1.2.2 m'.1.2 hα hβ).trans
      (Finset.sum_congr rfl fun i _ => ?_)⟩
    have hS : α - β i ∈ cocyclesOn (A ∩ B i) 1 := fun σ hσ => by
      have h1 := hα σ fun s => (hσ s).1
      have h2 := hβ i σ fun s => (hσ s).2
      rw [map_sub]
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith
    have hclosed : β i ∈ cocyclesOn (E ∩ B i) 1 := fun σ hσ => by
      have h1 := hβ i σ fun s => (hσ s).2
      have h2 := m.2 σ fun s => (hσ s).1
      simp only [Pi.sub_apply] at h1
      linarith
    have h0 := (hγS i _ hS).2
    rw [map_sub] at h0
    rw [← neg_sub α (β i), map_neg, ← h0, neg_sub, (hγB i _ hclosed).1,
      (hγA α hαE).2 i 0]
    rfl

end CassonGordon.IsStarCover
