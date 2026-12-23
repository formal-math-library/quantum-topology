/-
Lemmas only: finger models double the groups of all levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.CrossingSigns
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.FingerCounts
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.LevelGroups
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison

/-!
# A finger model adds one copy

At the complex structures the signed complex of a finger model over a nice diagram is, up to
signs of the generators, two copies of that of the smaller diagram, one with the point `x₀` one
level above the one with `y₀`.  So, as regular paths of nice diagrams have the groups of the complex
structures and appending a straight crossing keeps signs, finger models with straight crossings
double the groups of all levels.

## Main results

* `FarFloer.Signs.nonempty_lineGroup_finger`: the groups of a finger model.
* `FarFloer.Signs.isDoubledByFingers_hasLevelGroups`: the doubling.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

variable {α β : Type*}

/-- A signed copy of the basis: an injection of the bases and signs that carry the entries of one
endomorphism to those of another give isomorphic homologies on corresponding supports, when the
second has no entries leaving the copy. -/
theorem nonempty_supportedHomology_addEquiv_signedCopy (d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ))
    (d' : (β →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) {ι : α → β} (hι : Injective ι) (σ : α → ℤˣ)
    (hin : ∀ x y, d' (single (ι x) 1) (ι y) = (σ x * σ y : ℤˣ) * d (single x 1) y)
    (hout : ∀ x, ∀ y ∉ range ι, d' (single (ι x) 1) y = 0) (s t : Set α) :
    Nonempty (supportedHomology d s t ≃+ supportedHomology d' (ι '' s) (ι '' t)) := by
  let f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ) := linearCombination ℤ fun x => single (ι x) (σ x : ℤ)
  have hf : ∀ x a, f (single x a) = single (ι x) (a * σ x) := fun x a => by
    simp [f, linearCombination_single, smul_single]
  have hsq : ∀ x, (σ x : ℤ) * σ x = 1 := fun x => by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  have happ : ∀ v y, f v (ι y) = v y * σ y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, add_mul]
    | single x a =>
      rcases eq_or_ne x y with rfl | h
      · simp [hf]
      · simp [hf, h, hι.ne h]
  have happ₀ : ∀ v, ∀ y ∉ range ι, f v y = 0 := fun v y hy => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq, add_zero]
    | single x a => simp [hf, show ι x ≠ y from fun h => hy ⟨x, h⟩]
  have hinj : Injective f := fun v w h => Finsupp.ext fun y => by
    have := congr($h (ι y) * σ y)
    rwa [happ, happ, mul_assoc, mul_assoc, hsq, mul_one, mul_one] at this
  have hmap : ∀ t : Set α, (supported ℤ ℤ t).map f = supported ℤ ℤ (ι '' t) := fun t => by
    simp only [supported_eq_span_single, Submodule.map_span, Set.image_image, hf, one_mul]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
      rintro _ ⟨x, hx, rfl⟩
    · change single (ι x) (σ x : ℤ) ∈ Submodule.span ℤ _
      rw [show single (ι x) (σ x : ℤ) = (σ x : ℤ) • single (ι x) (1 : ℤ) by simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · have := Submodule.smul_mem _ (σ x : ℤ) (Submodule.subset_span (R := ℤ)
        (show single (ι x) (σ x : ℤ) ∈ (fun x => single (ι x) (σ x : ℤ)) '' t from ⟨x, hx, rfl⟩))
      rwa [smul_single, smul_eq_mul, hsq] at this
  have hcomm : ∀ v, d' (f v) = f (d v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single x a =>
      refine Finsupp.ext fun y => ?_
      rw [hf, ← smul_single_one (ι x) (a * (σ x : ℤ)), ← smul_single_one x a, map_smul, map_smul,
        map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hy : y ∈ range ι
      · obtain ⟨y, rfl⟩ := hy
        rw [hin, happ, Units.val_mul]
        linear_combination (a * d (single x 1) y * σ y) * hsq x
      · rw [hout x y hy, happ₀ _ y hy, mul_zero, mul_zero]
  obtain ⟨e⟩ := Grid.nonempty_cyclesModBoundaries_map_equiv d d' f hinj hcomm (supported ℤ ℤ s)
    (supported ℤ ℤ t)
  have e' := e.toAddEquiv
  rw [hmap s, hmap t] at e'
  exact ⟨e'⟩

/-- An endomorphism whose entries stay in each of two disjoint sets has on their union the sum of
the homologies. -/
theorem nonempty_supportedHomology_union_prod (d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) {s t : Set α}
    (hst : Disjoint s t) (hs : ∀ x ∈ s, d (single x 1) ∈ supported ℤ ℤ s)
    (ht : ∀ x ∈ t, d (single x 1) ∈ supported ℤ ℤ t) :
    Nonempty (supportedHomology d (s ∪ t) (s ∪ t) ≃+
      supportedHomology d s s × supportedHomology d t t) := by
  have key : ∀ {s : Set α}, (∀ x ∈ s, d (single x 1) ∈ supported ℤ ℤ s) →
      ∀ v ∈ supported ℤ ℤ s, d v ∈ supported ℤ ℤ s := fun {s} h => by
    have hle : supported ℤ ℤ s ≤ (supported ℤ ℤ s).comap d := by
      nth_rw 1 [supported_eq_span_single]
      exact Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
    exact fun v hv => hle hv
  exact (nonempty_supportedHomology_equiv_prod (B := fun _ => s) (N := fun _ => t) (D := d)
    (fun _ => hst) (fun _ => key hs) (fun _ => key ht) 0).map fun e => e.symm.toAddEquiv

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ zn q : D.Surface} {z : Finset D.Surface}

open Classical in
/-- **The groups of a finger model at the complex structures**: in each level those of the smaller
diagram in this level and in the one below. -/
theorem nonempty_lineGroup_finger (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) (hnice : IsNiceForW D)
    (hnice' : IsNiceForW P.addPair) (hR : IsRigid D z) (hR' : IsRigid P.addPair (insert zn z))
    (hsign : ∀ u, HasAppendedSigns P u) {A : AnalyticData D} (A' : AnalyticData P.addPair)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (o' : CoherentOrientation {J | A'.IsPath J} (torus (range ∘ P.addPair.lower))
      (torus (range ∘ P.addPair.upper)))
    {l : D.Generator → ℤ} (hl : D.IsLevel z l) (b : ℤ) :
    Nonempty (lineGroup P.addPair (insert zn z) o' (complexStructurePath (d := P.addPair.d)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d))
        (fun g => l (P.generatorEquiv.symm g).1 +
          height x₀ ((P.generatorEquiv.symm g).2 : D.Surface)) b ≃+
      lineGroup D z o (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) l b ×
        lineGroup D z o (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)) l
          (b - 1)) := by
  set J' := complexStructurePath (d := P.addPair.d)
    (SymmetricProductSpace P.addPair.Surface P.addPair.d)
  set J := complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)
  set l' : P.addPair.Generator → ℤ := fun g => l (P.generatorEquiv.symm g).1 +
    height x₀ ((P.generatorEquiv.symm g).2 : D.Surface)
  obtain ⟨σ, hσ⟩ := exists_signs_signedCount_finger h hz hd2 hnice hnice' hR hR' hsign A' o o'
  have hl' := h.level_eq hd2 (hasIndexFormula P.addPair) hz hl
  have hmem : ∀ u : ↥(range P.a ∩ range P.b), u = ⟨y₀, h.mem_inter.2⟩ ∨ u = ⟨x₀, h.mem_inter.1⟩ :=
    fun u => by
    have := h.range_inter.le u.2
    rcases this with e | e
    exacts [.inr (Subtype.ext e), .inl (Subtype.ext e)]
  set δ := blockedDifferential (D := P.addPair) (insert zn z) o' J'
  -- the copy at a common point
  have hblock : ∀ (u : ↥(range P.a ∩ range P.b)) (t : D.Generator),
      ∀ y ∉ range (fun t => P.generatorEquiv (t, u)),
      δ (single (P.generatorEquiv (t, u)) 1) y = 0 := fun u t y hy => by
    obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
    rw [blockedDifferential_single_apply, hσ, if_neg]
    rintro rfl
    exact hy ⟨t', rfl⟩
  have hcopy : ∀ (u : ↥(range P.a ∩ range P.b)) (c : ℤ),
      Nonempty (supportedHomology δ ((fun t => P.generatorEquiv (t, u)) '' {t | l t = c})
        ((fun t => P.generatorEquiv (t, u)) '' {t | l t = c}) ≃+ lineGroup D z o J l c) :=
    fun u c => by
    obtain ⟨e⟩ := nonempty_supportedHomology_addEquiv_signedCopy (blockedDifferential z o J) δ
      (ι := fun t => P.generatorEquiv (t, u))
      (fun t t' ht => congrArg Prod.fst (P.generatorEquiv.injective ht)) (fun t => σ t u)
      (fun t t' => by
        rw [blockedDifferential_single_apply, blockedDifferential_single_apply, hσ, if_pos rfl])
      (hblock u) {t | l t = c} {t | l t = c}
    exact ⟨e.symm.trans (nonempty_lineGroup_addEquiv o J hl c).some⟩
  have hstay : ∀ (u : ↥(range P.a ∩ range P.b)) (c : ℤ),
      ∀ x ∈ (fun t => P.generatorEquiv (t, u)) '' {t | l t = c},
      δ (single x 1) ∈ supported ℤ ℤ ((fun t => P.generatorEquiv (t, u)) '' {t | l t = c}) := by
    rintro u c _ ⟨t, ht, rfl⟩
    rw [mem_supported']
    intro y hy
    by_cases hyr : y ∈ range fun t => P.generatorEquiv (t, u)
    · obtain ⟨t', rfl⟩ := hyr
      rw [blockedDifferential_single_apply, hσ, if_pos rfl,
        signedCount_eq_zero_of_level_ne o J hl fun e => hy ⟨t', e.symm.trans ht, rfl⟩, mul_zero]
    · exact hblock u t y hyr
  have hset : {g | l' g = b} =
      (fun t => P.generatorEquiv (t, ⟨y₀, h.mem_inter.2⟩)) '' {t | l t = b} ∪
        (fun t => P.generatorEquiv (t, ⟨x₀, h.mem_inter.1⟩)) '' {t | l t = b - 1} := by
    ext g
    obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective g
    simp only [l', mem_ofPred_eq, mem_union, mem_image, Equiv.symm_apply_apply,
      P.generatorEquiv.injective.eq_iff, Prod.mk.injEq]
    rcases hmem u with rfl | rfl
    · simp [h.height_eq.2, h.ne]
    · simp [h.height_eq.1, h.ne.symm, eq_sub_iff_add_eq]
  have hdisj : Disjoint ((fun t => P.generatorEquiv (t, ⟨y₀, h.mem_inter.2⟩)) '' {t | l t = b})
      ((fun t => P.generatorEquiv (t, ⟨x₀, h.mem_inter.1⟩)) '' {t | l t = b - 1}) :=
    Set.disjoint_left.2 fun g ⟨t, _, ht⟩ ⟨t', _, ht'⟩ => h.ne
      (congrArg (fun p => (p.2 : D.Surface)) (P.generatorEquiv.injective (ht'.trans ht.symm)))
  obtain ⟨e⟩ := nonempty_supportedHomology_union_prod δ hdisj (hstay _ _) (hstay _ _)
  rw [← hset] at e
  exact ⟨(nonempty_lineGroup_addEquiv o' J' hl' b).some.symm.trans
    (e.trans (AddEquiv.prodCongr (hcopy _ _).some (hcopy _ _).some))⟩

/-- **Finger models double the groups of all levels.** -/
theorem isDoubledByFingers_hasLevelGroups {M : ℤ → Type} [∀ a, AddCommGroup (M a)] :
    IsDoubledByFingers (HasLevelGroups M) := by
  classical
  intro G P H V L j x₀ y₀ zn q h hz _ hd2 hnice hnice' hcross hR _ hR' n hG A'
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨A⟩ := Diag.nonempty_analyticData G.1
  obtain ⟨J, ⟨o, l, hl, hgroup⟩, hJ, hJr⟩ :=
    Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData (hG A)
      (A.holdsForGenericPath_isMinusRegular hp hp')
  obtain ⟨o'⟩ := nonempty_pointedOrientation A'
  obtain ⟨T', hT', hd', hreg'⟩ := A'.holdsForGenericPath_isMinusRegular hp hp'
  refine ⟨T', hT', hd', fun J' hJT => ?_⟩
  have hl' := h.level_eq hd2 (hasIndexFormula P.addPair) hz hl
  refine ⟨o', _, hl', fun b => ?_⟩
  have hat : ∀ c, Nonempty (lineGroup G.1 G.2 o
      (complexStructurePath (d := G.1.d) (SymmetricProductSpace G.1.Surface G.1.d)) l c ≃+
      copiedGroup M n c) := fun c =>
    ⟨(nonempty_lineGroup_addEquiv_complexStructurePath A hR hnice hJ hp hp' hJr.isHatRegular o hl
      c).some.symm
      |>.trans (hgroup c).some⟩
  exact ⟨(nonempty_lineGroup_addEquiv_complexStructurePath (D := P.addPair) A' hR' hnice'
      (hreg' J' hJT).1 hp
      hp' (hreg' J' hJT).2.isHatRegular o' hl' b).some.trans
    ((nonempty_lineGroup_finger h hz hd2 hnice hnice' hR hR'
        (hasAppendedSigns_of_straight h hcross) A' o o' hl b).some.trans
      ((AddEquiv.prodCongr (hat b).some (hat (b - 1)).some).trans
        (nonempty_copiedGroup_succ M n b).some.symm))⟩

end FarFloer.Signs

end
