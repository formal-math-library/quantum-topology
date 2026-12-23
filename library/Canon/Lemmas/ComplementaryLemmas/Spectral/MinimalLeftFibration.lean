/-
Minimal left fibrations of simplicial sets.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Minimal
import Canon.Lemmas.InfinityCat.CompactObjects.Transport

/-!
# Minimal left fibrations

Every left fibration of simplicial sets has a subfibration which is a deformation retract over the
base and in which simplices are equal when they are homotopic over the base relative to their
boundaries. The argument is that for Kan fibrations: it extends homotopies from their start and
fills the horns `Λ[2, 0]` and `Λ[2, 1]`, which left fibrations allow as well.

## Main results

* `ComplementaryLemmas.LeftFibration.exists_minimal_retract`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet

noncomputable section

namespace ComplementaryLemmas.LeftFibration

variable {X E B : SSet.{u}} {p : E ⟶ B} {A : X.Subcomplex} {a b c : X ⟶ E}

/-- Two maps that are homotopic to one map over the base of a left fibration, relative to a
subcomplex, are homotopic to each other. -/
theorem homotopicRel_of_common (hp : leftFibrations p) (h : HomotopicRel p A a b)
    (h' : HomotopicRel p A a c) : HomotopicRel p A b c := by
  have hab := h.comp_right
  have hAab := h.ι_comp
  obtain ⟨H, h₀, h₁, hA, hB⟩ := h
  obtain ⟨H', h₀', h₁', hA', hB'⟩ := h'
  obtain ⟨L, hL, hLA, hL₂, hL₁⟩ := hp.exists_triangle_lift A.ι (fst X Δ[2] ≫ a ≫ p) H H'
    (fst _ _ ≫ A.ι ≫ a) (by rw [hB, whiskerLeft_fst_assoc]) (by rw [hB', whiskerLeft_fst_assoc])
    (h₀.trans h₀'.symm) (by simp only [Category.assoc, whiskerRight_fst_assoc])
    (by rw [whiskerLeft_fst_assoc, hA]) (by rw [whiskerLeft_fst_assoc, hA'])
  refine ⟨X ◁ stdSimplex.δ 0 ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [← h₁, ← hL₂, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₀_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [← h₁', ← hL₁, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [← whisker_exchange_assoc, hLA, whiskerLeft_fst_assoc, hAab]
  · rw [Category.assoc, hL, whiskerLeft_fst_assoc, hab]

/-- A homotopy into a left fibration can be followed by a homotopy that is constant on a subcomplex
and over the base, without changing its restriction to the subcomplex or its projection. -/
theorem exists_homotopy_trans (hp : leftFibrations p) (A : X.Subcomplex) (H K : X ⊗ Δ[1] ⟶ E)
    (h : ι₁ ≫ H = ι₀ ≫ K) (hA : A.ι ▷ Δ[1] ≫ K = fst _ _ ≫ A.ι ≫ ι₁ ≫ H)
    (hB : K ≫ p = fst _ _ ≫ ι₁ ≫ H ≫ p) :
    ∃ L : X ⊗ Δ[1] ⟶ E, ι₀ ≫ L = ι₀ ≫ H ∧ ι₁ ≫ L = ι₁ ≫ K ∧
      A.ι ▷ Δ[1] ≫ L = A.ι ▷ Δ[1] ≫ H ∧ L ≫ p = H ≫ p := by
  have e (Z : SSet.{u}) : Z ◁ stdSimplex.δ (2 : Fin 3) ≫ Z ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
    rw [← whiskerLeft_comp, stdSimplex_δ_two_comp_σ_one, whiskerLeft_id]
  have e₁ (Z : SSet.{u}) : Z ◁ stdSimplex.δ (1 : Fin 3) ≫ Z ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
    rw [← whiskerLeft_comp, stdSimplex_δ_one_comp_σ_one, whiskerLeft_id]
  have e₀ (Z : SSet.{u}) :
      Z ◁ stdSimplex.δ (0 : Fin 3) ≫ Z ◁ stdSimplex.σ (1 : Fin 2) = fst _ _ ≫ ι₁ := by
    rw [← whiskerLeft_comp, stdSimplex_δ_comp_σ_one, whiskerLeft_σ_δ_zero]
  have i₂ (Z : SSet.{u}) : Z ◁ horn₂₁.ι₀₁ ≫ Z ◁ Λ[2, 1].ι = Z ◁ stdSimplex.δ 2 := by
    rw [← whiskerLeft_comp, horn.ι_ι]
  have i₀ (Z : SSet.{u}) : Z ◁ horn₂₁.ι₁₂ ≫ Z ◁ Λ[2, 1].ι = Z ◁ stdSimplex.δ 0 := by
    rw [← whiskerLeft_comp, horn.ι_ι]
  have sqX := isPushout_whiskerLeft.{u} horn₂₁.isPushout X
  have sqA := isPushout_whiskerLeft.{u} horn₂₁.isPushout (A : SSet.{u})
  let v : X ⊗ (Λ[2, 1] : SSet.{u}) ⟶ E := sqX.desc H K (by
    rw [whiskerLeft_δ_zero_eq, whiskerLeft_δ_one_eq, Category.assoc, Category.assoc, h])
  have hv₂ : X ◁ horn₂₁.ι₀₁ ≫ v = H := sqX.inl_desc _ _ _
  have hv₀ : X ◁ horn₂₁.ι₁₂ ≫ v = K := sqX.inr_desc _ _ _
  obtain ⟨L, hL, hLA, hLv⟩ := hp.exists_lift_pushoutProduct A.ι Λ[2, (1 : Fin 3)].ι
    (leftAnodyne_pushoutObjObjι _
      (leftHornInclusions_le_leftAnodyne _ (leftHornInclusions.intro (1 : Fin 3) (by decide))))
    (X ◁ stdSimplex.σ 1 ≫ H ≫ p) ((A : SSet.{u}) ◁ stdSimplex.σ 1 ≫ A.ι ▷ Δ[1] ≫ H) v
    (by simp only [Category.assoc, whisker_exchange_assoc])
    (sqX.hom_ext (by rw [reassoc_of% hv₂, reassoc_of% (i₂ X), reassoc_of% (e X)])
      (by rw [reassoc_of% hv₀, reassoc_of% (i₀ X), reassoc_of% (e₀ X), hB]))
    (sqA.hom_ext (by rw [whisker_exchange_assoc, hv₂, reassoc_of% (i₂ A), reassoc_of% (e A)])
      (by rw [whisker_exchange_assoc, hv₀, reassoc_of% (i₀ A), reassoc_of% (e₀ A), hA,
        ι₁_comp_assoc]))
  have hL₂ : X ◁ stdSimplex.δ 2 ≫ L = H := by rw [← hv₂, ← hLv, reassoc_of% (i₂ X)]
  have hL₀ : X ◁ stdSimplex.δ 0 ≫ L = K := by rw [← hv₀, ← hLv, reassoc_of% (i₀ X)]
  refine ⟨X ◁ stdSimplex.δ 1 ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [← hL₂, ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₀_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [← hL₀, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [← whisker_exchange_assoc, hLA, reassoc_of% (e₁ (A : SSet.{u}))]
  · rw [Category.assoc, hL, reassoc_of% (e₁ X)]

/-- Homotopic simplices of a left fibration have the same representative. -/
theorem minimalRep_eq (hp : leftFibrations p) {n : ℕ} {a b : Δ[n] ⟶ E}
    (h : HomotopicRel p ∂Δ[n] a b) : minimalRep p a = minimalRep p b := by
  have h' : HomotopicRel p ∂Δ[n] b a := homotopicRel_of_common hp h (.refl p _ a)
  have (c : Δ[n] ⟶ E) : HomotopicRel p ∂Δ[n] a c ↔ HomotopicRel p ∂Δ[n] b c :=
    ⟨homotopicRel_of_common hp h, homotopicRel_of_common hp h'⟩
  simp only [minimalRep, this]

/-- The starting point of homotopies over the base whose end is minimal has the right lifting
property with respect to monomorphisms. -/
theorem rlp_pathsIntoStart (hp : leftFibrations p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pathsIntoStart (p := p) (M := minimalSubcomplex p)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {ψ a} sq => ?_⟩
  have hψ : ι₀ ≫ pathsIntoUncurry ψ = ∂Δ[n].ι ≫ a := (comp_pathsIntoStart ψ).symm.trans sq.w
  obtain ⟨H, hB, hA, h₀⟩ := hp.exists_homotopy_lift ∂Δ[n].ι (fst _ _ ≫ a ≫ p)
    (pathsIntoUncurry ψ) a
    (by rw [pathsIntoUncurry_comp_proj, reassoc_of% hψ, whiskerRight_fst_assoc])
    (by rw [ι₀_fst_assoc]) hψ.symm
  obtain ⟨⟨K, k₀, k₁, kA, kB⟩, -⟩ := minimalRep_spec p (ι₁ ≫ H)
  obtain ⟨L, l₀, l₁, lA, lB⟩ := exists_homotopy_trans hp ∂Δ[n] H K k₀.symm kA
    (by rw [kB, Category.assoc])
  rw [k₁] at l₁
  rw [h₀] at l₀
  rw [hA] at lA
  rw [hB] at lB
  let el : (pathsInto p (minimalSubcomplex p)) _⦋n⦌ := ⟨L, by
    change L ≫ p = fst Δ[n] Δ[1] ≫ ι₀ ≫ L ≫ p
    rw [lB, ι₀_fst_assoc], by
    refine range_le_minimalSubcomplex p ?_ ?_
    · rw [l₁]
      exact (minimalRep_eq hp (minimalRep_spec p _).1).symm
    · rw [← ι₁_comp_assoc, lA]
      exact range_ι₁_pathsIntoUncurry ψ⟩
  have hl : pathsIntoUncurry (yonedaEquiv.symm el) = L := by
    have := val_app_eq (yonedaEquiv.symm el) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    rw [show SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = 𝟙 (Δ[n] : SSet.{u}) from
      SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl), id_whiskerRight,
      Category.id_comp] at this
    rw [← this]
    change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm el)).1 = _
    rw [Equiv.apply_symm_apply]
  exact ⟨⟨{ l := yonedaEquiv.symm el
            fac_left := pathsIntoUncurry_injective (by rw [pathsIntoUncurry_comp, hl, lA])
            fac_right := by rw [comp_pathsIntoStart, hl, l₀] }⟩⟩

/-- A left fibration has a subfibration onto which its total space retracts over the base, by a
deformation over the base that is constant on the subfibration, and in which simplices are equal
when they are homotopic over the base relative to their boundaries. -/
theorem exists_minimal_retract (hp : leftFibrations p) :
    ∃ (M : E.Subcomplex) (r : E ⟶ M) (G : E ⊗ Δ[1] ⟶ E),
      M.ι ≫ r = 𝟙 _ ∧ r ≫ M.ι ≫ p = p ∧ leftFibrations (M.ι ≫ p) ∧
      (∀ {n : ℕ} {a b : Δ[n] ⟶ M}, HomotopicRel p ∂Δ[n] (a ≫ M.ι) (b ≫ M.ι) → a = b) ∧
      ι₀ ≫ G = 𝟙 _ ∧ ι₁ ≫ G = r ≫ M.ι ∧ M.ι ▷ Δ[1] ≫ G = fst _ _ ≫ M.ι ∧
      G ≫ p = fst _ _ ≫ p := by
  let M := minimalSubcomplex p
  have := rlp_pathsIntoStart hp M.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (pathsIntoConst (p := p) (M := M)) M.ι pathsIntoStart (𝟙 E) :=
    ⟨by rw [comp_pathsIntoStart, pathsIntoUncurry_const, ι₀_fst_assoc, Category.comp_id]⟩
  let G := pathsIntoUncurry sq.lift
  have g₀ : ι₀ ≫ G = 𝟙 _ := (comp_pathsIntoStart sq.lift).symm.trans sq.fac_right
  have gM : M.ι ▷ Δ[1] ≫ G = fst _ _ ≫ M.ι := by
    rw [← pathsIntoUncurry_comp, sq.fac_left, pathsIntoUncurry_const]
  have gB : G ≫ p = fst _ _ ≫ p := by
    rw [pathsIntoUncurry_comp_proj, ← Category.assoc ι₀, g₀, Category.id_comp]
  let r : E ⟶ M := Subcomplex.lift (ι₁ ≫ G) (range_ι₁_pathsIntoUncurry sq.lift)
  have hr : r ≫ M.ι = ι₁ ≫ G := Subcomplex.lift_ι _ _
  have hMr : M.ι ≫ r = 𝟙 _ := by
    rw [← cancel_mono M.ι, Category.assoc, hr, Category.id_comp, ← ι₁_comp_assoc, gM,
      ι₁_fst_assoc]
  have hrp : r ≫ M.ι ≫ p = p := by
    rw [reassoc_of% hr, gB, ι₁_fst_assoc]
  refine ⟨M, r, G, hMr, hrp, ?_, fun {n a b} h => ?_, g₀, hr.symm, gM, gB⟩
  · exact MorphismProperty.of_retract (P := leftHornInclusions.{u}.rlp)
      ({ i := Arrow.homMk M.ι (𝟙 B) (by simp)
         r := Arrow.homMk r (𝟙 B) (by simpa using hrp)
         retract := by ext <;> simp [hMr] } : RetractArrow (M.ι ≫ p) p) hp
  · have key (c : Δ[n] ⟶ M) : minimalRep p (c ≫ M.ι) = c ≫ M.ι := by
      refine minimalRep_of_range_le p ?_
      rw [Subcomplex.range_comp]
      exact le_trans (Subcomplex.image_le_range _ _) (Subfunctor.range_ι M).le
    rw [← cancel_mono M.ι, ← key a, ← key b]
    exact minimalRep_eq hp h

end ComplementaryLemmas.LeftFibration
