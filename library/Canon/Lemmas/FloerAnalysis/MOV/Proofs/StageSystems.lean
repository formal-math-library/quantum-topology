/-
Stages made from systems of circles on the surface of a stage.
-/
import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages
import Canon.Lemmas.Manifold3.Handlebody

/-!
# Systems on a placed surface

Systems of circles on the surface of a stage which bound singular discs on the two sides give a
stage on the same surface.  Bounding is kept by isotopies, whose trace is an annulus, and by
handleslides, whose pair of pants is capped by two discs, so it is kept by joined systems.

## Main definitions

* `FloerAnalysis.MOV.Stage.BoundsIn T γ`: the circles bound singular discs in `T`.
* `FloerAnalysis.MOV.Stage.IsSystemPair`, `FloerAnalysis.MOV.Stage.IsSystemPair.stage`: two
  systems fit to be the circles of a stage on the same surface, and that stage.

## Main results

* `FloerAnalysis.MOV.Stage.BoundsIn.of_isSystemStep`, `FloerAnalysis.MOV.Stage.BoundsIn.of_joined`.
* `FloerAnalysis.MOV.Stage.isSystemPair_self`: the circles of a stage.
-/

noncomputable section

open Set Function Topology Canon Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Bridge (BoundsSingularDisc)
open HeegaardFloer.CurveFamily

/-- The trace of a moving circle added to a singular disc. -/
theorem boundsSingularDisc_of_path {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {ι : X → M} (hι : IsEmbedding ι) {T : Set M} {F : ℝ × Circle → X}
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ι (F (t, u)) ∈ T) (hF : Continuous F) (h0 : IsEmbedding fun u => F (0, u))
    (h1 : IsEmbedding fun u => F (1, u))
    (h : BoundsSingularDisc T (ι '' range fun u => F (0, u))) :
    BoundsSingularDisc T (ι '' range fun u => F (1, u)) := by
  classical
  obtain ⟨G, hG, hGT, hGe⟩ := h (ι ∘ fun u => F (0, u)) (hι.comp h0) (range_comp _ _)
  let dir : closedBall (0 : ℂ) 1 → Circle := fun z =>
    if hz : (z : ℂ) = 0 then 1 else ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hz])⟩
  let twice : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨(max ‖(z : ℂ)‖ (1 / 2))⁻¹ • (z : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg (le_max_of_le_right (by norm_num)), inv_mul_le_iff₀
          (lt_max_of_lt_right (by norm_num)), mul_one]
      exact le_max_left _ _⟩
  have htwice : Continuous twice :=
    (((continuous_norm.comp continuous_subtype_val).max continuous_const).inv₀
      fun z => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul
        continuous_subtype_val |>.subtype_mk _
  have hne : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ → (z : ℂ) ≠ 0 := fun z hz h0 => by
    rw [h0, norm_zero] at hz
    norm_num at hz
  have hdir : ContinuousOn dir {z | 1 / 2 ≤ ‖(z : ℂ)‖} := by
    have hval : IsInducing fun u : Circle => (u : ℂ) := IsEmbedding.subtypeVal.isInducing
    rw [hval.continuousOn_iff]
    refine (continuous_subtype_val.continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousOn
      fun z hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z hz))).congr fun z hz => ?_
    exact congrArg (fun v : Circle => (v : ℂ)) (dif_neg (hne z hz))
  refine .of_disc (e := ι ∘ fun u => F (1, u)) (hι.comp h1) (range_comp _ _)
    (F := fun z => if ‖(z : ℂ)‖ ≤ 1 / 2 then G (twice z)
      else ι (F (2 * ‖(z : ℂ)‖ - 1, dir z))) ?_ (fun z => ?_) fun z u hzu => ?_
  · refine continuous_if_le (continuous_norm.comp continuous_subtype_val) continuous_const
      (hG.comp htwice).continuousOn
      (hι.continuous.comp_continuousOn (hF.comp_continuousOn
        ((by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 => 2 * ‖(z : ℂ)‖ - 1)
          |>.continuousOn.prodMk hdir))) fun z hz => ?_
    have hz' : (z : ℂ) ≠ 0 := hne z hz.ge
    rw [hGe (twice z) (dir z) ?_, comp_apply, show 2 * ‖(z : ℂ)‖ - 1 = 0 by rw [hz]; norm_num]
    show (max ‖(z : ℂ)‖ (1 / 2))⁻¹ • (z : ℂ) = _
    rw [show (dir z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) by simp [dir, hz'], hz, max_self,
      Complex.real_smul]
    push_cast
    ring
  · split_ifs with hz
    · exact hGT _
    · exact hT _ ⟨by linarith [not_le.1 hz], by linarith [mem_closedBall_zero_iff.1 z.2]⟩ _
  · have hn : ‖(z : ℂ)‖ = 1 := by rw [hzu, Circle.norm_coe]
    have hd : dir z = u := Circle.ext (by simp [dir, hzu, Circle.norm_coe])
    simp [hn, hd]; norm_num

variable {M : ClosedOrientedManifold 3}

namespace Stage

variable {A : Stage M} {n : ℕ} {γ γ' : Fin n → Circle → A.diagram.Surface} {T : Set M.carrier}

/-- The circles bound singular discs in `T`. -/
def BoundsIn (A : Stage M) (T : Set M.carrier) (γ : Fin n → Circle → A.diagram.Surface) : Prop :=
  ∀ i, BoundsSingularDisc T (A.map '' range (γ i))

/-- The placed surface lies in both closed sides. -/
theorem map_mem (A : Stage M) (x : A.diagram.Surface) :
    A.map x ∈ closure A.side ∧ A.map x ∈ A.sideᶜ := by
  have h : A.map x ∈ frontier A.side := A.placed.range_eq ▸ mem_range_self x
  rw [A.isOpen_side.frontier_eq] at h
  exact h

/-- The lower circles of a stage bound in the closed side. -/
theorem boundsIn_lower (A : Stage M) : A.BoundsIn (closure A.side) A.diagram.lower := by
  intro i
  obtain ⟨F, hF, hFe⟩ := A.placed.lower_null i
  exact .of_disc (e := A.map ∘ A.diagram.lower i) (A.placed.isEmbedding.comp
    (A.diagram.lower_isSmoothEmbedding i).isEmbedding) (range_comp _ _) F.continuous
    (fun z => (hF (mem_range_self z)).1) hFe

/-- The upper circles of a stage bound in the other side. -/
theorem boundsIn_upper (A : Stage M) : A.BoundsIn A.sideᶜ A.diagram.upper := by
  intro i
  obtain ⟨F, hF, hFe⟩ := A.placed.upper_null i
  exact .of_disc (e := A.map ∘ A.diagram.upper i) (A.placed.isEmbedding.comp
    (A.diagram.upper_isSmoothEmbedding i).isEmbedding) (range_comp _ _) F.continuous
    (fun z => (hF (mem_range_self z)).1) hFe

/-- Isotopies keep bounding in a set which holds what they may pass through. -/
theorem BoundsIn.of_isotopy {avoid : Set A.diagram.Surface} (hT : ∀ x ∉ avoid, A.map x ∈ T)
    (hi : IsSmoothCircleIsotopy avoid γ γ') (h : A.BoundsIn T γ) : A.BoundsIn T γ' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := hi
  intro i
  obtain ⟨j, hj⟩ : range (γ' i) ∈ range fun j => range fun u => F j (1, u) :=
    h1.ge ⟨i, rfl⟩
  obtain ⟨l, hl⟩ : (range fun u => F j (0, u)) ∈ range (range ∘ γ) := h0.le ⟨j, rfl⟩
  rw [← hj]
  exact boundsSingularDisc_of_path A.placed.isEmbedding
    (fun t ht' u => hT _ (disjoint_left.1 ((ht t ht').1 j).2 (mem_range_self u)))
    (hF j).continuous
    ((ht 0 ⟨le_rfl, zero_le_one⟩).1 j).1.isEmbedding
    ((ht 1 ⟨zero_le_one, le_rfl⟩).1 j).1.isEmbedding (hl ▸ h l)

/-- Handleslides keep bounding. -/
theorem BoundsIn.of_handleslide {avoid : Set A.diagram.Surface} (hT : ∀ x, A.map x ∈ T)
    (hs : IsSmoothHandleslide avoid γ γ') (h : A.BoundsIn T γ) : A.BoundsIn T γ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, -, hsub, hinj, hP, -, -, -, hbd⟩ := hs
  intro l
  obtain ⟨l, rfl⟩ := σ.surjective l
  rcases ne_or_eq l j with hlj | hlj
  · rw [hl l hlj]
    exact h l
  rw [hlj]
  have hc : IsCompact (Manifold3.discWithHoles 2) := Manifold3.isCompact_discWithHoles 2
  have := isCompact_iff_compactSpace.1 hc
  let Q : C(Manifold3.discWithHoles 2, M.carrier) :=
    ⟨fun z => A.map (P z), A.placed.isEmbedding.continuous.comp
      (hP.continuousOn.comp_continuous continuous_subtype_val fun z => hsub z.2)⟩
  have hQ : IsEmbedding Q := (Q.continuous.isClosedEmbedding fun a b hab =>
    Subtype.ext (hinj (hsub a.2) (hsub b.2) (A.placed.isEmbedding.injective hab))).isEmbedding
  obtain ⟨g₁, g₂, g₃⟩ := BoundsSingularDisc.of_pants (T := T) Q hQ fun z => hT _
  have hmem : ∀ z : ℂ, ‖z‖ = 3 ∨ ‖z‖ = 1 / 4 ∨ ‖z - 1‖ = 1 / 4 →
      z ∈ Manifold3.discWithHoles 2 := fun z hz => by
    have h1 := norm_le_norm_add_norm_sub' z 1
    have h2 := norm_sub_le z 1
    have h3 := norm_sub_norm_le z (z - 1)
    rw [sub_sub_cancel, norm_one] at h3
    rw [norm_one] at h1 h2
    refine ⟨by rcases hz with h | h | h <;> push_cast <;> linarith, fun k hk => ?_⟩
    have h4 := norm_sub_norm_le z 1
    have h5 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h4 h5
    rw [norm_sub_rev] at h5
    interval_cases k <;> simp <;> rcases hz with h | h | h <;> linarith
  have himg : ∀ (c : ℂ) (r : ℝ), (∀ z : ℂ, ‖z - c‖ = r → z ∈ Manifold3.discWithHoles 2) →
      A.map '' (P '' Metric.sphere c r) = Q '' {z | ‖(z : ℂ) - c‖ = r} := fun c r hr => by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_sphere_iff_norm] at hz
      exact ⟨⟨z, hr z hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ ⟨z, mem_sphere_iff_norm.2 hz, rfl⟩
  have e₀ := himg 0 3 fun z hz => hmem z (.inl (by simpa using hz))
  have e₁ := himg 0 (1 / 4) fun z hz => hmem z (.inr (.inl (by simpa using hz)))
  have e₂ := himg 1 (1 / 4) fun z hz => hmem z (.inr (.inr hz))
  simp only [sub_zero] at e₀ e₁
  -- the old circles are distinct, and the new one is none of the boundary circles of both
  set s := range (γ' (σ j))
  have hs : s ∈ ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} :
      Set (Set A.diagram.Surface)) := by rw [hbd]; simp [s]
  have hold : ∀ t ∈ ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} :
      Set (Set A.diagram.Surface)), t ≠ s → BoundsSingularDisc T (A.map '' t) := fun t ht hts => by
    rw [hbd] at ht
    rcases ht with rfl | rfl | rfl
    · exact h i
    · exact h j
    · exact absurd rfl hts
  have hdis : ∀ {a b : ℂ} {r r' : ℝ}, (∀ z, ‖z - a‖ = r → z ∈ Manifold3.discWithHoles 2) →
      (∀ z, ‖z - b‖ = r' → z ∈ Manifold3.discWithHoles 2) → 0 ≤ r →
      (∀ z, ‖z - a‖ = r → ‖z - b‖ ≠ r') → P '' sphere a r ≠ P '' sphere b r' := by
    intro a b r r' ha hb hr hsep heq
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := a)).2 hr
    obtain ⟨z', hz', he⟩ := heq.le (mem_image_of_mem P hz)
    rw [mem_sphere_iff_norm] at hz hz'
    obtain rfl := hinj (hsub (hb z' hz')) (hsub (ha z hz)) he
    exact hsep z' hz hz'
  have m₀ : ∀ z : ℂ, ‖z - 0‖ = 3 → z ∈ Manifold3.discWithHoles 2 := fun z hz =>
    hmem z (.inl (by simpa using hz))
  have m₁ : ∀ z : ℂ, ‖z - 0‖ = 1 / 4 → z ∈ Manifold3.discWithHoles 2 := fun z hz =>
    hmem z (.inr (.inl (by simpa using hz)))
  have m₂ : ∀ z : ℂ, ‖z - 1‖ = 1 / 4 → z ∈ Manifold3.discWithHoles 2 := fun z hz =>
    hmem z (.inr (.inr hz))
  have d₀₁ : P '' sphere 0 3 ≠ P '' sphere 0 (1 / 4) :=
    hdis m₀ m₁ (by norm_num) fun z hz hz' => by linarith
  have d₀₂ : P '' sphere 0 3 ≠ P '' sphere 1 (1 / 4) :=
    hdis m₀ m₂ (by norm_num) fun z hz hz' => by
      have := norm_le_norm_add_norm_sub' z 1
      rw [sub_zero] at hz
      rw [norm_one] at this
      linarith
  have d₁₂ : P '' sphere 0 (1 / 4) ≠ P '' sphere 1 (1 / 4) :=
    hdis m₁ m₂ (by norm_num) fun z hz hz' => by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [sub_zero] at hz
      rw [norm_sub_rev, norm_one] at this
      linarith
  show BoundsSingularDisc T (A.map '' s)
  rcases hs with hs | hs | hs <;> rw [hs] at hold ⊢
  · rw [e₀]
    exact g₁ (e₁ ▸ hold _ (by simp) d₀₁.symm) (e₂ ▸ hold _ (by simp) d₀₂.symm)
  · rw [e₁]
    exact g₂ (e₀ ▸ hold _ (by simp) d₀₁) (e₂ ▸ hold _ (by simp) d₁₂.symm)
  · rw [e₂]
    exact g₃ (e₀ ▸ hold _ (by simp) d₀₂) (e₁ ▸ hold _ (by simp) d₁₂)

/-- A step of systems keeps bounding. -/
theorem BoundsIn.of_isSystemStep {avoid : Set A.diagram.Surface} (hT : ∀ x, A.map x ∈ T)
    (hs : IsSystemStep avoid γ γ') (h : A.BoundsIn T γ) : A.BoundsIn T γ' :=
  hs.2.2.elim (fun hi => h.of_isotopy (fun x _ => hT x) hi) fun hs' => h.of_handleslide hT hs'

/-- Joined systems bound together. -/
theorem BoundsIn.of_joined {avoid : Set A.diagram.Surface} (hT : ∀ x, A.map x ∈ T)
    (hs : SystemsJoined avoid γ γ') (h : A.BoundsIn T γ) : A.BoundsIn T γ' := by
  induction hs with
  | refl => exact h
  | tail _ hstep ih => exact ih.of_isSystemStep hT hstep

/-- Two crossing systems off the basepoint, the first bounding in the closed side and the second
in the other side. -/
structure IsSystemPair (A : Stage M) (a b : Fin n → Circle → A.diagram.Surface) : Prop where
  /-- As many circles as the stage has. -/
  card_eq : n = A.diagram.d
  /-- The first is a system. -/
  lower : IsSystem (range A.diagram.w) a
  /-- The second is a system. -/
  upper : IsSystem (range A.diagram.w) b
  /-- They cross. -/
  crosses : Crosses a b
  /-- The first bounds in the closed side. -/
  lower_bounds : A.BoundsIn (closure A.side) a
  /-- The second bounds in the other side. -/
  upper_bounds : A.BoundsIn A.sideᶜ b

variable {a b : Fin n → Circle → A.diagram.Surface}

/-- The diagram of the pair. -/
def IsSystemPair.diagram (h : A.IsSystemPair a b) : PointedDiagram :=
  ofSystems A.k_eq_one h.card_eq subset_rfl h.lower h.upper h.crosses

/-- The stage of the pair, on the surface of `A`. -/
def IsSystemPair.stage (h : A.IsSystemPair a b) : Stage M where
  diagram := h.diagram
  k_eq_one := A.k_eq_one
  side := A.side
  isOpen_side := A.isOpen_side
  map := A.map
  placed :=
    { isEmbedding := A.placed.isEmbedding
      contMDiff := A.placed.contMDiff
      injective_mfderiv := A.placed.injective_mfderiv
      range_eq := A.placed.range_eq
      oriented := A.placed.oriented
      lower_null := fun i => by
        obtain ⟨F, hF, hFT, hFe⟩ := h.lower_bounds i (A.map ∘ a i)
          (A.placed.isEmbedding.comp (h.lower.isSmoothEmbedding i).isEmbedding) (range_comp _ _)
        exact ⟨⟨F, hF⟩, range_subset_iff.2 fun z => ⟨hFT z, notMem_empty _⟩, hFe⟩
      upper_null := fun i => by
        obtain ⟨F, hF, hFT, hFe⟩ := h.upper_bounds i (A.map ∘ b i)
          (A.placed.isEmbedding.comp (h.upper.isSmoothEmbedding i).isEmbedding) (range_comp _ _)
        exact ⟨⟨F, hF⟩, range_subset_iff.2 fun z => ⟨hFT z, notMem_empty _⟩, hFe⟩ }

/-- The circles of a stage make a pair. -/
theorem isSystemPair_self (A : Stage M) : A.IsSystemPair A.diagram.lower A.diagram.upper where
  card_eq := rfl
  lower := ⟨A.diagram.lower_isSmoothEmbedding, A.diagram.lower_disjoint,
    fun i => disjoint_right.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact A.diagram.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hm⟩))),
    isPreconnected_of_component A.k_eq_one A.diagram.lower_component⟩
  upper := ⟨A.diagram.upper_isSmoothEmbedding, A.diagram.upper_disjoint,
    fun i => disjoint_right.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact A.diagram.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, hm⟩))),
    isPreconnected_of_component A.k_eq_one A.diagram.upper_component⟩
  crosses := A.diagram.transverse
  lower_bounds := A.boundsIn_lower
  upper_bounds := A.boundsIn_upper

end Stage

end FloerAnalysis.MOV

end
