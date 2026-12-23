/-
Filtered spaces whose steps are attached along half spaces.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.DefectTQFT.Polyhedral.SideAt

/-!
# Filtered spaces with sides

A filtered space has sides at a point when near it each step is a manifold that is attached to the
earlier steps, and to the ends of the space, along half spaces.  This is kept by open embeddings and
by products with a line or a half line; the corner that the half line makes is made straight.

## Main definition

* `CutOpen.IsSidedAt E F x`: the space with the steps `F` and the ends `E` has sides at `x`.

## Main results

* `CutOpen.IsSidedAt.map`, `CutOpen.IsSidedAt.prodLine`, `CutOpen.IsSidedAt.prodHalf`
-/

open Set Filter Topology OrientedStratified

noncomputable section

namespace CutOpen

/-- What step `i` of the filtration `F` of a space with ends `E` is attached to: its points in the
ends and in earlier steps. -/
def base {X : Type*} (E : Set X) (F : ℕ → Set X) (i : ℕ) : Set (F i) :=
  {x | x.1 ∈ E ∨ ∃ j < i, x.1 ∈ F j}

/-- The strata of this base, in the ends and off them. -/
def baseStratum {X : Type*} (E : Set X) (F : ℕ → Set X) (i : ℕ) (q : Bool × ℕ) : Set (F i) :=
  {x | x ∈ base E F i ∧ (x.1 ∈ E ↔ q.1 = true) ∧ x.1 ∈ stratumOf F q.2}

/-- The product of Euclidean space with the half line. -/
abbrev HalfEuc (i : ℕ) : Type := Euc i × (Ici 0 : Set ℝ)

/-- Its boundary. -/
def edge (i : ℕ) : Set (HalfEuc i) := {p | p.2.1 = 0}

/-- Half spaces, the first coordinate being the one that is not negative. -/
def halfSpaceHomeomorph (i : ℕ) : EuclideanHalfSpace (i + 1) ≃ₜ HalfEuc i where
  toFun h := (WithLp.toLp 2 (Fin.tail h.1), ⟨h.1 0, h.2⟩)
  invFun p := ⟨WithLp.toLp 2 (Fin.cons p.2.1 p.1 : Fin (i + 1) → ℝ), p.2.2⟩
  left_inv h := Subtype.ext (congrArg (WithLp.toLp 2) (Fin.cons_self_tail h.1))
  right_inv p := rfl
  continuous_toFun := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
      (Continuous.subtype_mk ?_ _)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (i + 1))).continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    refine Fin.cases ?_ (fun j => ?_) j
    · exact continuous_subtype_val.comp continuous_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : Set X}
  {F : ℕ → Set X}

/-- Near `x` the steps of the filtration `F` are manifolds that are attached to the earlier steps
and the ends `E` along half spaces. -/
structure IsSidedAt (E : Set X) (F : ℕ → Set X) (x : X) : Prop where
  notMem : x ∈ E → x ∉ F 0
  exists_chart : ∀ i (hx : x ∈ F i), (⟨x, hx⟩ : F i) ∉ base E F i →
    ∃ φ : Euc i → F i, IsOpenEmbedding φ ∧ ⟨x, hx⟩ ∈ range φ ∧ ∀ v, φ v ∉ base E F i
  hasSidesAt : ∀ i (hx : x ∈ F (i + 1)), (⟨x, hx⟩ : F (i + 1)) ∈ base E F (i + 1) →
    HasSidesAt (base E F (i + 1)) (baseStratum E F (i + 1)) (edge i) (⟨x, hx⟩ : F (i + 1))

/-- Open embeddings carry sides along. -/
theorem IsSidedAt.map {x : X} (h : IsSidedAt E F x) {f : X → Y} (hf : IsOpenEmbedding f)
    {E' : Set Y} (hE : ∀ x, f x ∈ E' ↔ x ∈ E) {G : ℕ → Set Y} (hG : ∀ j x, f x ∈ G j ↔ x ∈ F j) :
    IsSidedAt E' G (f x) := by
  obtain rfl : f ⁻¹' E' = E := Set.ext hE
  obtain rfl : (fun j => f ⁻¹' G j) = F := funext fun j => Set.ext (hG j)
  refine ⟨h.notMem, fun i hx hb => ?_, fun i hx hb =>
    HasSidesAt.map (hf.restrictPreimage (G (i + 1))) (A := base E' G (i + 1))
      (S := baseStratum E' G (i + 1)) (h.hasSidesAt i hx hb)⟩
  obtain ⟨φ, hφ, ⟨v, hv⟩, hφb⟩ := h.exists_chart i hx hb
  exact ⟨(G i).restrictPreimage f ∘ φ, (hf.restrictPreimage _).comp hφ,
    ⟨v, congrArg ((G i).restrictPreimage f) hv⟩, hφb⟩

open OrientedStratified.Stratification in
/-- A step of a product with a subset of the line. -/
def stepHomeomorph (F : ℕ → Set X) (K : Set ℝ) (i : ℕ) : F i × K ≃ₜ prodSkeleton F K (i + 1) where
  toFun p := ⟨(p.1, p.2), p.1.2⟩
  invFun p := (⟨p.1.1, p.2⟩, p.1.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Half spaces times a line. -/
def halfEucLine (i : ℕ) : HalfEuc (i + 1) ≃ₜ HalfEuc i × (univ : Set ℝ) :=
  ((eucProdHomeomorph i).prodCongr (.refl _)).trans ((Homeomorph.prodAssoc _ _ _).trans
    (((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).trans
      (Homeomorph.prodAssoc _ _ _).symm))

/-- The corner of the quadrant made straight. -/
def quadrant : ↥(Ici 0 : Set ℝ) × ↥(Ici 0 : Set ℝ) ≃ₜ ↥(univ : Set ℝ) × ↥(Ici 0 : Set ℝ) where
  toFun p := (⟨p.1.1 - p.2.1, trivial⟩, ⟨min p.1.1 p.2.1, mem_Ici.2 (le_min p.1.2 p.2.2)⟩)
  invFun p := (⟨p.2.1 + max p.1.1 0, mem_Ici.2 (add_nonneg p.2.2 (le_max_right _ _))⟩,
    ⟨p.2.1 + max (-p.1.1) 0, mem_Ici.2 (add_nonneg p.2.2 (le_max_right _ _))⟩)
  left_inv p := by
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := p
    rcases le_total s t with h | h
    · ext <;> simp [h]
    · ext <;> simp [h]
  right_inv p := by
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := p
    rcases le_total 0 s with h | h
    · ext <;> simp [h]
    · ext <;> simp [h]
  continuous_toFun := (Continuous.subtype_mk (by fun_prop) _).prodMk
    (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := (Continuous.subtype_mk (by fun_prop) _).prodMk
    (Continuous.subtype_mk (by fun_prop) _)

/-- Half spaces times a half line. -/
def halfEucCorner (i : ℕ) : HalfEuc (i + 1) ≃ₜ HalfEuc i × (Ici 0 : Set ℝ) :=
  ((eucProdHomeomorph i).prodCongr (.refl _)).trans ((Homeomorph.prodAssoc _ _ _).trans
    (((Homeomorph.refl _).prodCongr quadrant.symm).trans (Homeomorph.prodAssoc _ _ _).symm))

theorem halfEucCorner_mem_edge {i : ℕ} {p : HalfEuc (i + 1)} :
    (halfEucCorner i p).1 ∈ edge i ∨ (halfEucCorner i p).2.1 = 0 ↔ p ∈ edge (i + 1) := by
  have h : ∀ q : ↥(univ : Set ℝ) × ↥(Ici 0 : Set ℝ),
      (quadrant.symm q).1.1 = 0 ∨ (quadrant.symm q).2.1 = 0 ↔ q.2.1 = 0 := by
    intro q
    obtain ⟨p, rfl⟩ := quadrant.surjective q
    rw [quadrant.symm_apply_apply]
    change p.1.1 = 0 ∨ p.2.1 = 0 ↔ min p.1.1 p.2.1 = 0
    have h1 : 0 ≤ p.1.1 := p.1.2
    have h2 : 0 ≤ p.2.1 := p.2.2
    rcases le_total p.1.1 p.2.1 with h | h
    · rw [min_eq_left h]
      exact ⟨fun h' => h'.elim id fun h' => le_antisymm (h.trans h'.le) h1, Or.inl⟩
    · rw [min_eq_right h]
      exact ⟨fun h' => h'.elim (fun h' => le_antisymm (h.trans h'.le) h2) id, Or.inr⟩
  exact h _

open OrientedStratified.Stratification

theorem mem_base_step {K : Set ℝ} {i : ℕ} {p : F i × K} :
    stepHomeomorph F K i p ∈ base (Prod.fst ⁻¹' E) (prodSkeleton F K) (i + 1) ↔
      p.1 ∈ base E F i := by
  refine or_congr Iff.rfl ⟨fun ⟨j, hj, hp⟩ => ?_, fun ⟨j, hj, hp⟩ => ⟨j + 1, by omega, hp⟩⟩
  cases j with
  | zero => exact hp.elim
  | succ j => exact ⟨j, by omega, hp⟩

theorem mem_baseStratum_step {K : Set ℝ} {i j : ℕ} {b : Bool} {p : F i × K} :
    stepHomeomorph F K i p ∈ baseStratum (Prod.fst ⁻¹' E) (prodSkeleton F K) (i + 1) (b, j + 1) ↔
      p.1 ∈ baseStratum E F i (b, j) :=
  and_congr mem_base_step (and_congr Iff.rfl mem_stratumOf_prodSkeleton)

/-- The product with a line has sides. -/
theorem IsSidedAt.prodLine {x : X} (h : IsSidedAt E F x) (t : (univ : Set ℝ)) :
    IsSidedAt (Prod.fst ⁻¹' E) (prodSkeleton F univ) (x, t) where
  notMem _ := id
  exists_chart i hx hb := by
    cases i with
    | zero => exact hx.elim
    | succ i =>
      have hb' : (⟨x, hx⟩ : F i) ∉ base E F i :=
        fun h' => hb (mem_base_step (p := (⟨x, hx⟩, t)).2 h')
      obtain ⟨φ, hφ, ⟨v, hv⟩, hφb⟩ := h.exists_chart i hx hb'
      refine ⟨fun w => stepHomeomorph F univ i (Prod.map φ id (eucProdHomeomorph i w)),
        (stepHomeomorph F univ i).isOpenEmbedding.comp ((hφ.prodMap .id).comp
          (eucProdHomeomorph i).isOpenEmbedding), ⟨(eucProdHomeomorph i).symm (v, t), ?_⟩,
        fun w hw => hφb _ (mem_base_step.1 hw)⟩
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hv) rfl)
  hasSidesAt i hx hb := by
    have hb' : (⟨x, hx⟩ : F i) ∈ base E F i := mem_base_step (p := (⟨x, hx⟩, t)).1 hb
    cases i with
    | zero => exact hb'.elim (fun hE => (h.notMem hE hx).elim) fun ⟨j, hj, _⟩ => by omega
    | succ i =>
      have : LocallyCompactSpace (univ : Set ℝ) := isClosed_univ.locallyCompactSpace
      refine HasSidesAt.map (stepHomeomorph F univ (i + 1)).isOpenEmbedding (x := (⟨x, hx⟩, t))
        (((h.hasSidesAt i hx hb').prod (D' := Prod.fst ⁻¹' edge i) isOpen_univ ?_ ?_ ?_
          t).comp_homeomorph (halfEucLine i))
      · ext p
        simp [mem_base_step]
      · ext p
        simp
      · rintro q hq ⟨b, j⟩
        cases j with
        | zero => exact ⟨∅, univ, by ext p; simp [baseStratum, stratumOf, prodSkeleton],
            isLocalHomeomorph_restrictPreimage_empty _⟩
        | succ j =>
          exact ⟨_, univ, by ext p; simp [mem_baseStratum_step], hq.isLocalHomeomorph (b, j)⟩

/-- Over a stratum of a step that has no ends a side is a local homeomorphism. -/
theorem IsSide.isLocalHomeomorph_stratum {G : Type*} [TopologicalSpace G] {D : Set G} {i : ℕ}
    {r : G → F i} (hr : IsSide (base ∅ F i) (baseStratum ∅ F i) D r) (j : ℕ) :
    IsLocalHomeomorph ((Subtype.val ⁻¹' stratumOf F j).restrictPreimage r) := by
  rcases lt_trichotomy j i with hj | rfl | hj
  · have h : (Subtype.val ⁻¹' stratumOf F j : Set (F i)) = baseStratum ∅ F i (false, j) := by
      ext y
      exact ⟨fun hy => ⟨Or.inr ⟨j, hj, hy.1⟩, by simp, hy⟩, fun hy => hy.2.2⟩
    rw [h]
    exact hr.isLocalHomeomorph _
  · have h : (Subtype.val ⁻¹' stratumOf F j : Set (F j)) = (base ∅ F j)ᶜ := by
      ext y
      exact ⟨fun hy h => h.elim id fun ⟨k, hk, hyk⟩ => hy.2 k hk hyk,
        fun hy => ⟨y.2, fun k hk hyk => hy (Or.inr ⟨k, hk, hyk⟩)⟩⟩
    rw [h]
    exact hr.isLocalHomeomorph_compl
  · have h : (Subtype.val ⁻¹' stratumOf F j : Set (F i)) = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hy.2 i hj y.2
    rw [h]
    exact isLocalHomeomorph_restrictPreimage_empty _

/-- The end of a product with the half line. -/
def bottom (X : Type*) : Set (X × (Ici 0 : Set ℝ)) := {p | p.2.1 = 0}

theorem mem_base_half {i : ℕ} {p : F i × (Ici 0 : Set ℝ)} :
    stepHomeomorph F (Ici 0) i p ∈ base (bottom X) (prodSkeleton F (Ici 0)) (i + 1) ↔
      p.1 ∈ base ∅ F i ∨ p.2.1 = 0 := by
  refine or_comm.trans (or_congr ⟨fun ⟨j, hj, hp⟩ => ?_, fun h => h.elim False.elim
    fun ⟨j, hj, hp⟩ => ⟨j + 1, by omega, hp⟩⟩ Iff.rfl)
  cases j with
  | zero => exact hp.elim
  | succ j => exact Or.inr ⟨j, by omega, hp⟩

/-- The product with a half line whose end is an end. -/
theorem hasSidesAt_prodHalf {i : ℕ} {x : F i} {G : Type*} [TopologicalSpace G] {D : Set G}
    (h : HasSidesAt (base ∅ F i) (baseStratum ∅ F i) D x) (γ : HalfEuc i ≃ₜ G × (Ici 0 : Set ℝ))
    (hγ : ∀ p, (γ p).1 ∈ D ∨ (γ p).2.1 = 0 ↔ p ∈ edge i) (t : (Ici 0 : Set ℝ)) :
    HasSidesAt (base (bottom X) (prodSkeleton F (Ici 0)) (i + 1))
      (baseStratum (bottom X) (prodSkeleton F (Ici 0)) (i + 1)) (edge i)
      (stepHomeomorph F (Ici 0) i (x, t)) := by
  have : LocallyCompactSpace (Ici 0 : Set ℝ) := isClosed_Ici.locallyCompactSpace
  have hγD : edge i = γ ⁻¹' {p | p.1 ∈ D ∨ p.2.1 = 0} := Set.ext fun p => (hγ p).symm
  rw [hγD]
  refine HasSidesAt.map (stepHomeomorph F (Ici 0) i).isOpenEmbedding
    ((h.prod (V := {t | t.1 ≠ 0}) ?_ ?_ ?_ ?_ t).comp_homeomorph γ)
  · exact isOpen_ne_fun continuous_subtype_val continuous_const
  · ext p
    simp [mem_base_half]
  · ext p
    simp
  · rintro q hq ⟨b, j⟩
    cases j with
    | zero => exact ⟨∅, univ, by ext p; simp [baseStratum, stratumOf, prodSkeleton],
        isLocalHomeomorph_restrictPreimage_empty _⟩
    | succ j =>
      cases b
      · refine ⟨baseStratum ∅ F i (false, j), {t | t.1 ≠ 0}, Set.ext fun p => ?_,
          hq.isLocalHomeomorph (false, j)⟩
        refine ⟨fun ⟨hb, hE, hs⟩ => ?_, fun ⟨⟨hb, _, hs⟩, hp⟩ => ⟨mem_base_half.2 (Or.inl hb),
          iff_of_false hp (by simp), mem_stratumOf_prodSkeleton.2 hs⟩⟩
        have hp : p.2.1 ≠ 0 := fun h => by simpa using hE.1 h
        exact ⟨⟨(mem_base_half.1 hb).resolve_right hp, by simp,
          mem_stratumOf_prodSkeleton.1 hs⟩, hp⟩
      · refine ⟨Subtype.val ⁻¹' stratumOf F j, {t | t.1 = 0}, Set.ext fun p => ?_,
          hq.isLocalHomeomorph_stratum j⟩
        exact ⟨fun ⟨hb, hE, hs⟩ => ⟨mem_stratumOf_prodSkeleton.1 hs, hE.2 rfl⟩, fun ⟨hs, hp⟩ =>
          ⟨mem_base_half.2 (Or.inr hp), iff_of_true hp rfl, mem_stratumOf_prodSkeleton.2 hs⟩⟩

/-- A chart of a step off its base is a side without a wall. -/
theorem isSide_of_isOpenEmbedding {i : ℕ} {φ : Euc i → F i} (hφ : IsOpenEmbedding φ)
    (h : ∀ v, φ v ∉ base E F i) : IsSide (base E F i) (baseStratum E F i) ∅ φ where
  continuous := hφ.continuous
  mem_iff v := iff_of_false (h v) id
  isOpenEmbedding := hφ.comp isClosed_empty.isOpen_compl.isOpenEmbedding_subtypeVal
  finite_fibre _ _ := (Set.subsingleton_singleton.preimage hφ.injective).finite
  isLocalHomeomorph _ := fun v => (h v v.2.1).elim

/-- The product with a half line has sides, at its end too. -/
theorem IsSidedAt.prodHalf {x : X} (h : IsSidedAt ∅ F x) (t : (Ici 0 : Set ℝ)) :
    IsSidedAt (bottom X) (prodSkeleton F (Ici 0)) (x, t) := by
  by_cases ht : t.1 = 0
  · refine ⟨fun _ => id, fun i hx hb => (hb (Or.inl ht)).elim, fun i hx hb => ?_⟩
    have hxi : x ∈ F i := hx
    by_cases hb' : (⟨x, hxi⟩ : F i) ∈ base ∅ F i
    · cases i with
      | zero => exact hb'.elim False.elim fun ⟨j, hj, _⟩ => (Nat.not_lt_zero j hj).elim
      | succ i =>
        exact hasSidesAt_prodHalf (h.hasSidesAt i hxi hb') (halfEucCorner i)
          (fun _ => halfEucCorner_mem_edge) t
    · obtain ⟨φ, hφ, ⟨v, hv⟩, hφb⟩ := h.exists_chart i hxi hb'
      obtain ⟨C, hC, hCv⟩ := exists_compact_mem_nhds v
      refine hasSidesAt_prodHalf (x := ⟨x, hxi⟩) (hasSidesAt_of_finite (κ := Unit) hC
        (fun _ => isSide_of_isOpenEmbedding hφ hφb) ?_) (.refl _) (fun p => by simp [edge]) t
      rw [← hv, ← hφ.map_nhds_eq, eventually_map]
      filter_upwards [hCv] with w hw _
      exact ⟨(), w, hw, rfl⟩
  · have he : Real.exp ⁻¹' Ici 0 = univ := eq_univ_of_forall fun s => (Real.exp_pos s).le
    let g : ↥(univ : Set ℝ) → ↥(Ici 0 : Set ℝ) := fun s => ⟨Real.exp s, (Real.exp_pos s).le⟩
    have hg : IsOpenEmbedding g := (Real.isOpenEmbedding_exp.restrictPreimage (Ici 0)).comp
      (Homeomorph.setCongr he.symm).isOpenEmbedding
    have h := (h.prodLine ⟨Real.log t, trivial⟩).map ((IsOpenEmbedding.id (X := X)).prodMap hg)
      (E' := bottom X) (fun p => iff_of_false (Real.exp_pos p.2.1).ne' id)
      (G := prodSkeleton F (Ici 0)) fun j p => by cases j <;> rfl
    convert h using 1
    refine Prod.ext rfl (Subtype.ext ?_)
    exact (Real.exp_log (lt_of_le_of_ne t.2 (Ne.symm ht))).symm

end CutOpen
