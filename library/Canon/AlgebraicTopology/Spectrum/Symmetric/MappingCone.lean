import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.Topology.Category.CompactlyGenerated.Diagonal


open CategoryTheory OnePoint

universe u

noncomputable section

namespace ContinuousMap

variable {A B A' B' : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

def mappingConeMap (f : C(A, B)) (a₀ : A) (f' : C(A', B')) (a₀' : A') (g : C(A, A'))
    (h : C(B, B')) (hg : g a₀ = a₀') (hsq : ∀ a, h (f a) = f' (g a)) :
    C(ReducedCone f a₀, ReducedCone f' a₀') :=
  ⟨Quot.map (Sum.map (Prod.map id g) h) (by
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') r
      all_goals try exact r.elim
      rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by simp [hsq, hg]⟩
      · exact .inr (.inl ⟨hg, by simp [hsq, hg]⟩)
      · exact .inr (.inr ⟨rfl, hsq a⟩)),
    continuous_quot_map _ ((continuous_id.prodMap g.continuous).sumMap h.continuous)⟩

end ContinuousMap

theorem compactlyGeneratedSpace_prod_of_locallyCompactSpace.{v, w} {X : Type v} {L : Type w}
    [TopologicalSpace X] [TopologicalSpace L] [CompactlyGeneratedSpace X] [LocallyCompactSpace L]
    [T2Space L] : CompactlyGeneratedSpace (X × L) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ F hF => ?_
  let π : (Σ i : (S : CompHaus.{v}) × C(S, X), i.1) → X := fun p => p.1.2 p.2
  have hq : Topology.IsQuotientMap π :=
    ⟨⟨eq_compactlyGenerated (X := X)⟩,
      fun x => ⟨⟨⟨CompHaus.of PUnit.{v + 1}, ContinuousMap.const _ x⟩, PUnit.unit⟩, rfl⟩⟩
  refine hq.continuous_lift_prod_left ?_
  have h : Continuous fun p : Σ i : (S : CompHaus.{v}) × C(S, X), i.1 × L =>
      F (p.1.2 p.2.1, p.2.2) := by
    refine continuous_sigma fun i => ?_
    refine continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg => ?_
    exact hF (CompHaus.of K) ⟨fun k => (i.2 (g k).1, (g k).2),
      (i.2.continuous.comp hg.fst).prodMk hg.snd⟩
  exact h.comp Homeomorph.sigmaProdDistrib.continuous

namespace ContinuousMap

open Topology Set

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

theorem exists_isOpen_sep_of_wh {Z : Type u} [TopologicalSpace Z]
    (hZ : ∀ (K : CompHaus.{u}) (g : C(K, Z)), IsClosed (range g))
    (M : CompHaus.{u}) (v : C(M, Z)) {z z' : Z} (h : z ≠ z') :
    ∃ O O' : Set Z, IsOpen O ∧ IsOpen O' ∧ z ∈ O ∧ z' ∈ O' ∧ ∀ m, v m ∈ O → v m ∉ O' := by
  have : WeakHausdorffSpace.{u} Z := ⟨hZ⟩
  have himg : ∀ U : Set M, IsOpen U → IsClosed (v '' Uᶜ) := fun U hU =>
    KTop.isClosed_image_of_wh M v hU.isClosed_compl
  obtain ⟨U, U', hU, hU', hFU, hFU', hUU'⟩ := normal_separation
    ((KTop.isClosed_singleton_of_wh z).preimage v.continuous)
    ((KTop.isClosed_singleton_of_wh z').preimage v.continuous)
    (Set.disjoint_left.2 fun m (h1 : v m = z) (h2 : v m = z') => h (h1.symm.trans h2))
  refine ⟨(v '' Uᶜ)ᶜ, (v '' U'ᶜ)ᶜ, (himg U hU).isOpen_compl, (himg U' hU').isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨m, hm, hmz⟩
    exact hm (hFU hmz)
  · rintro ⟨m, hm, hmz⟩
    exact hm (hFU' hmz)
  · intro m h1 h2
    have hmU : m ∈ U := by
      by_contra hm
      exact h1 ⟨m, hm, rfl⟩
    have hmU' : m ∈ U' := by
      by_contra hm
      exact h2 ⟨m, hm, rfl⟩
    exact Set.disjoint_left.1 hUU' hmU hmU'

theorem exists_nhds_sep_of_coord {Q Z : Type u} [TopologicalSpace Q] [TopologicalSpace Z]
    (hZ : ∀ (K : CompHaus.{u}) (g : C(K, Z)), IsClosed (range g))
    {M : CompHaus.{u}} (w : C(M, Q)) {D U : Set Q} (hD : IsClosed D) (hU : IsOpen U)
    (hUD : U ⊆ D) (κ : Q → Z) (hκ : ∀ C : Set Z, IsClosed C → IsClosed {x | x ∈ D ∧ κ x ∈ C})
    {m m' : M} (hm : w m ∈ U) (hne : κ (w m) ≠ κ (w m')) :
    ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
  have hMD : IsClosed (w ⁻¹' D) := hD.preimage w.continuous
  have : CompactSpace (w ⁻¹' D) := isCompact_iff_compactSpace.mp hMD.isCompact
  let v : C(CompHaus.of (w ⁻¹' D), Z) := ⟨fun p => κ (w p.1), by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have := ((hκ C hC).preimage w.continuous).preimage
      (continuous_subtype_val (p := fun z => z ∈ w ⁻¹' D))
    convert this using 1
    ext p
    exact ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩⟩
  obtain ⟨O, O', hO, hO', hxO, hyO', hOO'⟩ := exists_isOpen_sep_of_wh hZ _ v hne
  refine ⟨w ⁻¹' (U ∩ {x | x ∈ D ∧ κ x ∈ Oᶜ}ᶜ),
    ((hU.inter (hκ _ hO.isClosed_compl).isOpen_compl).preimage w.continuous).mem_nhds
      ⟨hm, fun h => h.2 hxO⟩,
    w ⁻¹' {x | x ∈ D ∧ κ x ∈ O'ᶜ}ᶜ,
    ((hκ _ hO'.isClosed_compl).isOpen_compl.preimage w.continuous).mem_nhds
      fun h => h.2 hyO', ?_⟩
  rintro z ⟨hzU, hz⟩ z' hz' hzz
  have hzD : w z ∈ D := hUD hzU
  have h1 : κ (w z) ∈ O := by
    by_contra h
    exact hz ⟨hzD, h⟩
  have h2 : κ (w z) ∈ O' := by
    by_contra h
    rw [hzz] at hzD h
    exact hz' ⟨hzD, h⟩
  exact hOO' ⟨z, hzD⟩ h1 h2

variable (f : C(A, B)) (a₀ : A)

theorem mappingCone_cases (x : ReducedCone f a₀) :
    (∃ b, x = Quot.mk _ (.inr b)) ∨
      ∃ (t : unitInterval) (a : A), 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ a ≠ a₀ ∧
        x = Quot.mk _ (.inl (t, a)) := by
  induction x using Quot.ind with
  | mk w =>
    rcases w with ⟨t, a⟩ | b
    · by_cases h0 : t = 0
      · exact .inl ⟨f a₀, Quot.sound (.inl ⟨h0, rfl⟩)⟩
      by_cases ha : a = a₀
      · exact .inl ⟨f a₀, Quot.sound (.inr (.inl ⟨ha, rfl⟩))⟩
      by_cases h1 : t = 1
      · exact .inl ⟨f a, Quot.sound (.inr (.inr ⟨h1, rfl⟩))⟩
      exact .inr ⟨t, a, lt_of_le_of_ne t.2.1 (fun h => h0 (Subtype.ext h.symm)),
        lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h)), ha, rfl⟩
    · exact .inl ⟨b, rfl⟩

theorem mappingCone_exists_isOpen_strip (hA1 : IsClosed ({a₀} : Set A)) (lo hi : ℝ)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) :
    ∃ U : Set (ReducedCone f a₀), IsOpen U ∧
      (∀ (t : unitInterval) a, lo < t → (t : ℝ) < hi → a ≠ a₀ → Quot.mk _ (.inl (t, a)) ∈ U) ∧
      (∀ (t : unitInterval) a, Quot.mk _ (.inl (t, a)) ∈ U → lo < t ∧ (t : ℝ) < hi) ∧
      ∀ x ∈ U, ∃ (t : unitInterval) (a : A), x = Quot.mk _ (.inl (t, a)) := by
  classical
  let χ : unitInterval × A ⊕ B → Prop :=
    Sum.elim (fun p => lo < p.1 ∧ (p.1 : ℝ) < hi ∧ p.2 ≠ a₀) fun _ => False
  have hχ : ∀ w w', ReducedConeRel f a₀ w w' → χ w = χ w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [χ, Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_false]
      rintro ⟨h, -⟩
      simp at h
      linarith
    · simp [χ]
    · simp only [χ, Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_false]
      rintro ⟨-, h, -⟩
      simp at h
      linarith
  refine ⟨{x | Quot.lift χ hχ x}, ?_, fun t a h1 h2 h3 => ⟨h1, h2, h3⟩,
    fun t a h => ⟨h.1, h.2.1⟩, ?_⟩
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
    · exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          (hA1.isOpen_compl.preimage continuous_snd))
    · exact isOpen_empty
  · intro x hx
    induction x using Quot.ind with
    | mk w =>
      rcases w with ⟨t, a⟩ | b
      · exact ⟨t, a, rfl⟩
      · exact hx.elim

theorem mappingCone_exists_isOpen_tail (hB1 : IsClosed ({f a₀} : Set B)) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∃ U : Set (ReducedCone f a₀), IsOpen U ∧
      (∀ (t : unitInterval) a, Quot.mk _ (.inl (t, a)) ∈ U → r < t) ∧
      ∀ b, b ≠ f a₀ → Quot.mk _ (.inr b) ∈ U := by
  let χ : unitInterval × A ⊕ B → Prop :=
    Sum.elim (fun p => r < p.1 ∧ f p.2 ≠ f a₀) fun b => b ≠ f a₀
  have hχ : ∀ w w', ReducedConeRel f a₀ w w' → χ w = χ w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [χ, Sum.elim_inl, Sum.elim_inr, eq_iff_iff]
      constructor
      · rintro ⟨h, -⟩
        simp at h
        linarith
      · intro h
        exact (h rfl).elim
    · simp [χ]
    · simp only [χ, Sum.elim_inl, Sum.elim_inr, eq_iff_iff]
      exact ⟨fun h => h.2, fun h => ⟨by simpa using hr1, h⟩⟩
  refine ⟨{x | Quot.lift χ hχ x}, ?_, fun t a h => h.1, fun b hb => hb⟩
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (hB1.isOpen_compl.preimage (f.continuous.comp continuous_snd))
  · exact hB1.isOpen_compl

theorem mappingCone_exists_coord_target (hA1 : IsClosed ({a₀} : Set A)) (hB1 : ∀ b : B,
    IsClosed ({b} : Set B)) :
    ∃ (D U : Set (ReducedCone f a₀)) (ρ : ReducedCone f a₀ → B), IsClosed D ∧ IsOpen U ∧
      U ⊆ D ∧ (∀ C : Set B, IsClosed C → IsClosed {x | x ∈ D ∧ ρ x ∈ C}) ∧
      (∀ b, Quot.mk _ (.inr b) ∈ D ∧ ρ (Quot.mk _ (.inr b)) = b) ∧
      ∀ b, b ≠ f a₀ → Quot.mk _ (.inr b) ∈ U := by
  classical
  have h10 : (1 : unitInterval) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp at this
  let χD : unitInterval × A ⊕ B → Prop :=
    Sum.elim (fun p => (1 / 3 : ℝ) ≤ p.1 ∨ p.1 = 0 ∨ p.2 = a₀) fun _ => True
  have hχD : ∀ w w', ReducedConeRel f a₀ w w' → χD w = χD w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [χD]
    · simp [χD]
    · simp only [χD, Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_true]
      left
      simp
      norm_num
  let χU : unitInterval × A ⊕ B → Prop :=
    Sum.elim (fun p => (1 / 3 : ℝ) < p.1 ∧ f p.2 ≠ f a₀) fun b => b ≠ f a₀
  have hχU : ∀ w w', ReducedConeRel f a₀ w w' → χU w = χU w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [χU, Sum.elim_inl, Sum.elim_inr, eq_iff_iff]
      constructor
      · rintro ⟨h, -⟩
        simp at h
        linarith
      · intro h
        exact (h rfl).elim
    · simp [χU]
    · simp only [χU, Sum.elim_inl, Sum.elim_inr, eq_iff_iff]
      exact ⟨fun h => h.2, fun h => ⟨by norm_num, h⟩⟩
  let ρ' : unitInterval × A ⊕ B → B := Sum.elim (fun p => if p.1 = 0 then f a₀ else f p.2) id
  have hρ : ∀ w w', ReducedConeRel f a₀ w w' → ρ' w = ρ' w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [ρ']
    · simp [ρ']
    · simp [ρ', h10]
  refine ⟨{x | Quot.lift χD hχD x}, {x | Quot.lift χU hχU x}, Quot.lift ρ' hρ, ?_, ?_, ?_, ?_,
    fun b => ⟨trivial, rfl⟩, fun b hb => hb⟩
  · refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, isClosed_univ⟩)
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).union
      ((isClosed_singleton.preimage continuous_fst).union (hA1.preimage continuous_snd))
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
    · exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        ((hB1 (f a₀)).isOpen_compl.preimage (f.continuous.comp continuous_snd))
    · exact (hB1 (f a₀)).isOpen_compl
  · intro x hx
    induction x using Quot.ind with
    | mk w =>
      rcases w with ⟨t, a⟩ | b
      · exact Or.inl hx.1.le
      · trivial
  · intro C hC
    refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
    · have : (Sum.inl ⁻¹' (Quot.mk (ReducedConeRel f a₀) ⁻¹'
          {x | x ∈ {x | Quot.lift χD hχD x} ∧ Quot.lift ρ' hρ x ∈ C}) : Set (unitInterval × A)) =
          ({p | (1 / 3 : ℝ) ≤ p.1} ∩ {p | f p.2 ∈ C}) ∪
            ({p | p.1 = 0 ∨ p.2 = a₀} ∩ {_p | f a₀ ∈ C}) := by
        ext ⟨t, a⟩
        simp only [mem_preimage, mem_ofPred_eq, mem_union, mem_inter_iff, χD, ρ', Sum.elim_inl]
        by_cases ht : t = 0
        · subst ht
          simp
        · by_cases ha : a = a₀
          · subst ha
            simp [ht]
          · simp [ht, ha]
      rw [this]
      exact ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (hC.preimage (f.continuous.comp continuous_snd))).union
        (((isClosed_singleton.preimage continuous_fst).union
          (hA1.preimage continuous_snd)).inter isClosed_const)
    · have : (Sum.inr ⁻¹' (Quot.mk (ReducedConeRel f a₀) ⁻¹'
          {x | x ∈ {x | Quot.lift χD hχD x} ∧ Quot.lift ρ' hρ x ∈ C}) : Set B) = C := by
        ext b
        simp [χD, ρ']
      rw [this]
      exact hC

theorem mappingCone_exists_coord_source (hA1 : IsClosed ({a₀} : Set A))
    (hB1 : IsClosed ({f a₀} : Set B)) (c d : ℝ) (hc : 0 < c) (hd : d < 1) :
    ∃ (D U : Set (ReducedCone f a₀)) (α : ReducedCone f a₀ → A), IsClosed D ∧ IsOpen U ∧
      U ⊆ D ∧ (∀ C : Set A, IsClosed C → IsClosed {x | x ∈ D ∧ α x ∈ C}) ∧
      (Quot.mk _ (.inr (f a₀)) ∈ D ∧ α (Quot.mk _ (.inr (f a₀))) = a₀) ∧
      ∀ (t : unitInterval) a, c < t → (t : ℝ) < d → a ≠ a₀ →
        Quot.mk _ (.inl (t, a)) ∈ U ∧ α (Quot.mk _ (.inl (t, a))) = a := by
  classical
  have h10 : (1 : unitInterval) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp at this
  let χD : unitInterval × A ⊕ B → Prop :=
    Sum.elim (fun p => (c ≤ p.1 ∧ (p.1 : ℝ) ≤ d) ∨ p.1 = 0 ∨ p.2 = a₀ ∨ (p.1 = 1 ∧ f p.2 = f a₀))
      fun b => b = f a₀
  have hχD : ∀ w w', ReducedConeRel f a₀ w w' → χD w = χD w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [χD]
    · simp [χD]
    · simp only [χD, Sum.elim_inl, Sum.elim_inr, eq_iff_iff]
      constructor
      · rintro (⟨-, h⟩ | h | rfl | ⟨-, h⟩)
        · simp at h
          linarith
        · exact (h10 h).elim
        · rfl
        · exact h
      · intro h
        exact Or.inr (Or.inr (Or.inr ⟨by trivial, h⟩))
  let χU : unitInterval × A ⊕ B → Prop :=
    Sum.elim (fun p => c < p.1 ∧ (p.1 : ℝ) < d ∧ p.2 ≠ a₀) fun _ => False
  have hχU : ∀ w w', ReducedConeRel f a₀ w w' → χU w = χU w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [χU, Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_false]
      rintro ⟨h, -⟩
      simp at h
      linarith
    · simp [χU]
    · simp only [χU, Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_false]
      rintro ⟨-, h, -⟩
      simp at h
      linarith
  let α' : unitInterval × A ⊕ B → A :=
    Sum.elim (fun p => if c ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ d then p.2 else a₀) fun _ => a₀
  have hα : ∀ w w', ReducedConeRel f a₀ w w' → α' w = α' w' := by
    rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') h
    all_goals try exact h.elim
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : ¬ (c ≤ ((0 : unitInterval) : ℝ) ∧ ((0 : unitInterval) : ℝ) ≤ d) := fun h => by
        simp at h
        linarith
      simp only [α', Sum.elim_inl, Sum.elim_inr, if_neg this]
    · simp [α']
    · have : ¬ (c ≤ ((1 : unitInterval) : ℝ) ∧ ((1 : unitInterval) : ℝ) ≤ d) := fun h => by
        simp at h
        linarith
      simp only [α', Sum.elim_inl, Sum.elim_inr, if_neg this]
  refine ⟨{x | Quot.lift χD hχD x}, {x | Quot.lift χU hχU x}, Quot.lift α' hα, ?_, ?_, ?_, ?_,
    ⟨rfl, rfl⟩, fun t a h1 h2 h3 => ⟨⟨h1, h2, h3⟩, if_pos ⟨h1.le, h2.le⟩⟩⟩
  · refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, hB1⟩)
    exact ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)).union
      ((isClosed_singleton.preimage continuous_fst).union ((hA1.preimage continuous_snd).union
        ((isClosed_singleton.preimage continuous_fst).inter
          (hB1.preimage (f.continuous.comp continuous_snd)))))
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, isOpen_empty⟩)
    exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (hA1.isOpen_compl.preimage continuous_snd))
  · intro x hx
    induction x using Quot.ind with
    | mk w =>
      rcases w with ⟨t, a⟩ | b
      · exact Or.inl ⟨hx.1.le, hx.2.1.le⟩
      · exact hx.elim
  · intro C hC
    refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
    · have : (Sum.inl ⁻¹' (Quot.mk (ReducedConeRel f a₀) ⁻¹'
          {x | x ∈ {x | Quot.lift χD hχD x} ∧ Quot.lift α' hα x ∈ C}) : Set (unitInterval × A)) =
          ({p | c ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ d} ∩ {p | p.2 ∈ C}) ∪
            ({p | p.1 = 0 ∨ p.2 = a₀ ∨ (p.1 = 1 ∧ f p.2 = f a₀)} ∩ {_p | a₀ ∈ C}) := by
        ext ⟨t, a⟩
        simp only [mem_preimage, mem_ofPred_eq, mem_union, mem_inter_iff, χD, α', Sum.elim_inl]
        by_cases h : c ≤ (t : ℝ) ∧ (t : ℝ) ≤ d
        · rw [if_pos h]
          constructor
          · rintro ⟨-, ha⟩
            exact Or.inl ⟨h, ha⟩
          · rintro (⟨-, ha⟩ | ⟨h0 | rfl | ⟨h1, -⟩, hC'⟩)
            · exact ⟨Or.inl h, ha⟩
            · subst h0
              simp at h
              linarith
            · exact ⟨Or.inl h, hC'⟩
            · subst h1
              simp at h
              linarith
        · rw [if_neg h]
          constructor
          · rintro ⟨h' | h', hC'⟩
            · exact absurd h' h
            · exact Or.inr ⟨h', hC'⟩
          · rintro (⟨h', -⟩ | ⟨h', hC'⟩)
            · exact absurd h' h
            · exact ⟨Or.inr h', hC'⟩
      rw [this]
      exact (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)).inter
        (hC.preimage continuous_snd)).union
        (((isClosed_singleton.preimage continuous_fst).union ((hA1.preimage continuous_snd).union
        ((isClosed_singleton.preimage continuous_fst).inter
          (hB1.preimage (f.continuous.comp continuous_snd))))).inter isClosed_const)
    · exact hB1.inter (show IsClosed {_b : B | a₀ ∈ C} from isClosed_const)

theorem mappingCone_sep (hA : ∀ (K : CompHaus.{u}) (g : C(K, A)), IsClosed (range g))
    (hB : ∀ (K : CompHaus.{u}) (g : C(K, B)), IsClosed (range g)) {M : CompHaus.{u}}
    (w : C(M, ReducedCone f a₀)) {m m' : M} (h : w m ≠ w m') :
    ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
  have : WeakHausdorffSpace.{u} A := ⟨hA⟩
  have : WeakHausdorffSpace.{u} B := ⟨hB⟩
  have hA1 : IsClosed ({a₀} : Set A) := KTop.isClosed_singleton_of_wh a₀
  have hB1 : ∀ b : B, IsClosed ({b} : Set B) := KTop.isClosed_singleton_of_wh
  have swap : ∀ {m m' : M}, (∃ N ∈ 𝓝 m', ∃ N' ∈ 𝓝 m, ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z') →
      ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
    rintro m m' ⟨N, hN, N', hN', H⟩
    exact ⟨N', hN', N, hN, fun z hz z' hz' e => H z' hz' z hz e.symm⟩
  have disj : ∀ {m m' : M} (U₁ U₂ : Set (ReducedCone f a₀)), IsOpen U₁ → IsOpen U₂ →
      w m ∈ U₁ → w m' ∈ U₂ → (∀ x ∈ U₁, x ∉ U₂) →
      ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
    intro m m' U₁ U₂ h₁ h₂ hm hm' hd
    refine ⟨w ⁻¹' U₁, (h₁.preimage w.continuous).mem_nhds hm, w ⁻¹' U₂,
      (h₂.preimage w.continuous).mem_nhds hm', fun z hz z' hz' e => hd _ hz ?_⟩
    rw [e]
    exact hz'
  have coneTarget : ∀ {m m' : M} (t : unitInterval) (a : A) (b : B), 0 < (t : ℝ) → (t : ℝ) < 1 →
      a ≠ a₀ → b ≠ f a₀ → w m = Quot.mk _ (.inl (t, a)) → w m' = Quot.mk _ (.inr b) →
      ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
    intro m m' t a b ht0 ht1 ha hb hx hy
    obtain ⟨U₂, hU₂, hU₂t, hU₂b⟩ :=
      mappingCone_exists_isOpen_tail f a₀ (hB1 (f a₀)) (((t : ℝ) + 1) / 2) (by linarith)
        (by linarith)
    obtain ⟨U₁, hU₁, hU₁in, hU₁t, hU₁x⟩ :=
      mappingCone_exists_isOpen_strip f a₀ hA1 0 (((t : ℝ) + 1) / 2) le_rfl (by linarith)
    refine disj U₁ U₂ hU₁ hU₂ ?_ ?_ ?_
    · rw [hx]
      exact hU₁in t a ht0 (by linarith) ha
    · rw [hy]
      exact hU₂b b hb
    · intro x hx₁ hx₂
      obtain ⟨t', a', rfl⟩ := hU₁x x hx₁
      have h1 := (hU₁t t' a' hx₁).2
      have h2 := hU₂t t' a' hx₂
      linarith
  have cone : ∀ {m m' : M} (t : unitInterval) (a : A), 0 < (t : ℝ) → (t : ℝ) < 1 → a ≠ a₀ →
      w m = Quot.mk _ (.inl (t, a)) → w m ≠ w m' →
      ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
    intro m m' t a ht0 ht1 ha hx hne
    obtain ⟨D, U, α, hD, hU, hUD, hα, hbase, hin⟩ :=
      mappingCone_exists_coord_source f a₀ hA1 (hB1 (f a₀)) ((t : ℝ) / 2) (((t : ℝ) + 1) / 2)
        (by linarith) (by linarith)
    have hxU := hin t a (by linarith) (by linarith) ha
    rcases mappingCone_cases f a₀ (w m') with ⟨b, hy⟩ | ⟨t', a', ht0', ht1', ha', hy⟩
    · by_cases hb : b = f a₀
      · subst hb
        refine exists_nhds_sep_of_coord hA w hD hU hUD α hα (by rw [hx]; exact hxU.1) ?_
        rw [hx, hy, hxU.2, hbase.2]
        exact ha
      · exact coneTarget t a b ht0 ht1 ha hb hx hy
    · by_cases htt : (t : ℝ) = t'
      · have hyU := hin t' a' (by linarith) (by linarith) ha'
        refine exists_nhds_sep_of_coord hA w hD hU hUD α hα (by rw [hx]; exact hxU.1) ?_
        rw [hx, hy, hxU.2, hyU.2]
        intro haa
        subst haa
        have : t = t' := Subtype.ext htt
        subst this
        exact hne (hx.trans hy.symm)
      · rcases lt_or_gt_of_ne htt with hlt | hlt
        · obtain ⟨U₁, hU₁, hU₁in, hU₁t, hU₁x⟩ :=
            mappingCone_exists_isOpen_strip f a₀ hA1 0 (((t : ℝ) + t') / 2) le_rfl (by linarith)
          obtain ⟨U₂, hU₂, hU₂in, hU₂t, -⟩ :=
            mappingCone_exists_isOpen_strip f a₀ hA1 (((t : ℝ) + t') / 2) 1 (by linarith) le_rfl
          refine disj U₁ U₂ hU₁ hU₂ ?_ ?_ ?_
          · rw [hx]
            exact hU₁in t a ht0 (by linarith) ha
          · rw [hy]
            exact hU₂in t' a' (by linarith) ht1' ha'
          · intro x hx₁ hx₂
            obtain ⟨s, b, rfl⟩ := hU₁x x hx₁
            have h1 := (hU₁t s b hx₁).2
            have h2 := (hU₂t s b hx₂).1
            linarith
        · obtain ⟨U₁, hU₁, hU₁in, hU₁t, hU₁x⟩ :=
            mappingCone_exists_isOpen_strip f a₀ hA1 (((t : ℝ) + t') / 2) 1 (by linarith) le_rfl
          obtain ⟨U₂, hU₂, hU₂in, hU₂t, -⟩ :=
            mappingCone_exists_isOpen_strip f a₀ hA1 0 (((t : ℝ) + t') / 2) le_rfl (by linarith)
          refine disj U₁ U₂ hU₁ hU₂ ?_ ?_ ?_
          · rw [hx]
            exact hU₁in t a (by linarith) ht1 ha
          · rw [hy]
            exact hU₂in t' a' ht0' (by linarith) ha'
          · intro x hx₁ hx₂
            obtain ⟨s, b, rfl⟩ := hU₁x x hx₁
            have h1 := (hU₁t s b hx₁).1
            have h2 := (hU₂t s b hx₂).2
            linarith
  have target : ∀ {m m' : M} (b b' : B), b ≠ f a₀ → b ≠ b' → w m = Quot.mk _ (.inr b) →
      w m' = Quot.mk _ (.inr b') →
      ∃ N ∈ 𝓝 m, ∃ N' ∈ 𝓝 m', ∀ z ∈ N, ∀ z' ∈ N', w z ≠ w z' := by
    intro m m' b b' hb hbb hx hy
    obtain ⟨D, U, ρ, hD, hU, hUD, hρ, hinr, hU'⟩ := mappingCone_exists_coord_target f a₀ hA1 hB1
    refine exists_nhds_sep_of_coord hB w hD hU hUD ρ hρ (by rw [hx]; exact hU' b hb) ?_
    rw [hx, hy, (hinr b).2, (hinr b').2]
    exact hbb
  rcases mappingCone_cases f a₀ (w m) with ⟨b, hx⟩ | ⟨t, a, ht0, ht1, ha, hx⟩
  · rcases mappingCone_cases f a₀ (w m') with ⟨b', hy⟩ | ⟨t', a', ht0', ht1', ha', hy⟩
    · have hbb : b ≠ b' := by
        rintro rfl
        exact h (hx.trans hy.symm)
      by_cases hb : b = f a₀
      · subst hb
        exact swap (target b' (f a₀) (Ne.symm hbb) (Ne.symm hbb) hy hx)
      · exact target b b' hb hbb hx hy
    · exact swap (cone t' a' ht0' ht1' ha' hy (Ne.symm h))
  · exact cone t a ht0 ht1 ha hx h

theorem mappingCone_wh [CompactlyGeneratedSpace (unitInterval × A ⊕ B)]
    (hA : ∀ (K : CompHaus.{u}) (g : C(K, A)), IsClosed (range g))
    (hB : ∀ (K : CompHaus.{u}) (g : C(K, B)), IsClosed (range g))
    (K : CompHaus.{u}) (g : C(K, ReducedCone f a₀)) : IsClosed (range g) := by
  refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
  refine CompactlyGeneratedSpace.isClosed' fun L _ _ _ c hc => ?_
  have hE : IsClosed {p : L × K | Quot.mk (ReducedConeRel f a₀) (c p.1) = g p.2} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    let w : C(CompHaus.of (L ⊕ K), ReducedCone f a₀) :=
      ⟨Sum.elim (fun l => Quot.mk _ (c l)) g, (continuous_quot_mk.comp hc).sumElim g.continuous⟩
    obtain ⟨N, hN, N', hN', hNN'⟩ :=
      mappingCone_sep f a₀ hA hB w (m := .inl p.1) (m' := .inr p.2) hp
    refine Filter.mem_of_superset (prod_mem_nhds (continuous_inl.continuousAt.preimage_mem_nhds hN)
      (continuous_inr.continuousAt.preimage_mem_nhds hN')) ?_
    rintro ⟨l, k⟩ ⟨hl, hk⟩ e
    exact hNN' _ hl _ hk e
  convert isClosedMap_fst_of_compactSpace _ hE using 1
  ext l
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(l, k), hk.symm, rfl⟩
  · rintro ⟨⟨l', k⟩, hk, rfl⟩
    exact ⟨k, hk.symm⟩

end ContinuousMap

namespace SymmetricSpectrum

variable {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y)

def mappingConeAct (n : ℕ) : Equiv.Perm (Fin n) →*
    (ContinuousMap.ReducedCone (f.app n) (X.base n) ≃ₜ
      ContinuousMap.ReducedCone (f.app n) (X.base n)) where
  toFun γ :=
    { toFun := ContinuousMap.mappingConeMap (f.app n) (X.base n) (f.app n) (X.base n)
        (X.act n γ : C(X.X n, X.X n)) (Y.act n γ : C(Y.X n, Y.X n)) (X.act_base n γ)
        fun a => (f.act n γ a).symm
      invFun := ContinuousMap.mappingConeMap (f.app n) (X.base n) (f.app n) (X.base n)
        (X.act n γ⁻¹ : C(X.X n, X.X n)) (Y.act n γ⁻¹ : C(Y.X n, Y.X n)) (X.act_base n γ⁻¹)
        fun a => (f.act n γ⁻¹ a).symm
      left_inv := Quot.ind <| by
        rintro (⟨t, a⟩ | b)
        · show Quot.mk _ (Sum.inl (t, X.act n γ⁻¹ (X.act n γ a))) = _
          rw [map_inv]
          exact congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) ((X.act n γ).symm_apply_apply a)
        · show Quot.mk _ (Sum.inr (Y.act n γ⁻¹ (Y.act n γ b))) = _
          rw [map_inv]
          exact congrArg (fun b => Quot.mk _ (Sum.inr b)) ((Y.act n γ).symm_apply_apply b)
      right_inv := Quot.ind <| by
        rintro (⟨t, a⟩ | b)
        · show Quot.mk _ (Sum.inl (t, X.act n γ (X.act n γ⁻¹ a))) = _
          rw [map_inv]
          exact congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) ((X.act n γ).apply_symm_apply a)
        · show Quot.mk _ (Sum.inr (Y.act n γ (Y.act n γ⁻¹ b))) = _
          rw [map_inv]
          exact congrArg (fun b => Quot.mk _ (Sum.inr b)) ((Y.act n γ).apply_symm_apply b)
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  map_one' := Homeomorph.ext <| Quot.ind <| by
    rintro (⟨t, a⟩ | b)
    · show Quot.mk _ (Sum.inl (t, X.act n 1 a)) = _
      rw [map_one]
      rfl
    · show Quot.mk _ (Sum.inr (Y.act n 1 b)) = _
      rw [map_one]
      rfl
  map_mul' γ δ := Homeomorph.ext <| Quot.ind <| by
    rintro (⟨t, a⟩ | b)
    · show Quot.mk _ (Sum.inl (t, X.act n (γ * δ) a)) = _
      rw [map_mul]
      rfl
    · show Quot.mk _ (Sum.inr (Y.act n (γ * δ) b)) = _
      rw [map_mul]
      rfl

def mappingConeσ (n : ℕ) (c : ContinuousMap.ReducedCone (f.app n) (X.base n)) (s : sphere 1) :
    ContinuousMap.ReducedCone (f.app (n + 1)) (X.base (n + 1)) :=
  Quot.lift (Sum.elim (fun p => Quot.mk _ (.inl (p.1, X.σ n p.2 s)))
    fun y => Quot.mk _ (.inr (Y.σ n y s))) (by
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') r
      all_goals try exact r.elim
      refine Quot.sound ?_
      rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by simp [Hom.base, Y.σ_base]⟩
      · exact .inr (.inl ⟨X.σ_base n s, by simp [Hom.base, Y.σ_base]⟩)
      · exact .inr (.inr ⟨rfl, (f.σ n a s).symm⟩)) c

def mappingConeBase (n : ℕ) : ContinuousMap.ReducedCone (f.app n) (X.base n) :=
  Quot.mk _ (.inr (Y.base n))

theorem mappingCone_mk_inl_base (n : ℕ) (t : unitInterval) :
    (Quot.mk _ (.inl (t, X.base n)) : ContinuousMap.ReducedCone (f.app n) (X.base n)) =
      mappingConeBase f n :=
  Quot.sound (.inr (.inl ⟨rfl, (f.base n).symm⟩))

theorem mappingConeAct_base (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    mappingConeAct f n γ (mappingConeBase f n) = mappingConeBase f n :=
  congrArg (fun y => Quot.mk _ (Sum.inr y)) (Y.act_base n γ)

theorem mappingConeσ_base (n : ℕ) (s : sphere 1) :
    mappingConeσ f n (mappingConeBase f n) s = mappingConeBase f (n + 1) :=
  congrArg (fun y => Quot.mk _ (Sum.inr y)) (Y.σ_base n s)

theorem mappingConeσ_infty (n : ℕ) (c : ContinuousMap.ReducedCone (f.app n) (X.base n)) :
    mappingConeσ f n c ∞ = mappingConeBase f (n + 1) := by
  induction c using Quot.ind with
  | mk c =>
    rcases c with ⟨t, a⟩ | b
    · show Quot.mk _ (Sum.inl (t, X.σ n a ∞)) = _
      rw [X.σ_infty]
      exact mappingCone_mk_inl_base f (n + 1) t
    · show Quot.mk _ (Sum.inr (Y.σ n b ∞)) = _
      rw [Y.σ_infty]
      rfl

theorem iterStructureMap_mappingCone_inl (n : ℕ) (t : unitInterval) :
    ∀ (m : ℕ) (a : X.X n) (p : sphere m),
      iterStructureMap (mappingConeBase f) (mappingConeσ f) n m (Quot.mk _ (.inl (t, a))) p =
        Quot.mk _ (.inl (t, iterStructureMap X.base X.σ n m a p))
  | 0, a, p => by
    induction p using OnePoint.rec with
    | infty => exact (mappingCone_mk_inl_base f n t).symm
    | coe v => rfl
  | m + 1, a, p => by
    induction p using OnePoint.rec with
    | infty => exact (mappingCone_mk_inl_base f (n + m + 1) t).symm
    | coe v =>
      show mappingConeσ f (n + m) (iterStructureMap (mappingConeBase f) (mappingConeσ f) n m
        (Quot.mk _ (.inl (t, a))) _) _ = _
      rw [iterStructureMap_mappingCone_inl n t m a]
      rfl

theorem iterStructureMap_mappingCone_inr (n : ℕ) :
    ∀ (m : ℕ) (b : Y.X n) (p : sphere m),
      iterStructureMap (mappingConeBase f) (mappingConeσ f) n m (Quot.mk _ (.inr b)) p =
        Quot.mk _ (.inr (iterStructureMap Y.base Y.σ n m b p))
  | 0, b, p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v => rfl
  | m + 1, b, p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show mappingConeσ f (n + m) (iterStructureMap (mappingConeBase f) (mappingConeσ f) n m
        (Quot.mk _ (.inr b)) _) _ = _
      rw [iterStructureMap_mappingCone_inr n m b]
      rfl

theorem mappingCone_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (c : ContinuousMap.ReducedCone (f.app n) (X.base n)) (p : sphere m) :
    iterStructureMap (mappingConeBase f) (mappingConeσ f) n m (mappingConeAct f n γ c)
        (sphereAct m τ p) =
      mappingConeAct f (n + m) (Equiv.Perm.blockSum n m (γ, τ))
        (iterStructureMap (mappingConeBase f) (mappingConeσ f) n m c p) := by
  induction c using Quot.ind with
  | mk c =>
    rcases c with ⟨t, a⟩ | b
    · show iterStructureMap (mappingConeBase f) (mappingConeσ f) n m
        (Quot.mk _ (.inl (t, X.act n γ a))) (sphereAct m τ p) = _
      rw [iterStructureMap_mappingCone_inl, iterStructureMap_mappingCone_inl, X.equivariant]
      rfl
    · show iterStructureMap (mappingConeBase f) (mappingConeσ f) n m
        (Quot.mk _ (.inr (Y.act n γ b))) (sphereAct m τ p) = _
      rw [iterStructureMap_mappingCone_inr, iterStructureMap_mappingCone_inr, Y.equivariant]
      rfl

theorem continuous_σ (X : SymmetricSpectrum.{u}) (n : ℕ) :
    Continuous fun p : X.X n × sphere 1 => X.σ n p.1 p.2 := by
  have := X.cg n
  have : CompactlyGeneratedSpace (X.X n × sphere 1) :=
    compactlyGeneratedSpace_prod_of_locallyCompactSpace
  exact continuous_from_uCompactlyGeneratedSpace _ fun _ g => X.kcont_σ n g

theorem mappingCone_compactlyGeneratedSpace (n : ℕ) :
    CompactlyGeneratedSpace (ContinuousMap.ReducedCone (f.app n) (X.base n)) := by
  have := X.cg n
  have := Y.cg n
  have : CompactlyGeneratedSpace (X.X n × unitInterval) :=
    compactlyGeneratedSpace_prod_of_locallyCompactSpace
  have : CompactlyGeneratedSpace (unitInterval × X.X n) :=
    compactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm (X.X n) unitInterval).continuous
      (Homeomorph.prodComm (X.X n) unitInterval).isQuotientMap.eq_coinduced
  have : CompactlyGeneratedSpace (unitInterval × X.X n ⊕ Y.X n) := inferInstance
  exact compactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

theorem continuous_mappingConeσ (n : ℕ) :
    Continuous fun p : ContinuousMap.ReducedCone (f.app n) (X.base n) × sphere 1 =>
      mappingConeσ f n p.1 p.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  have h1 := continuous_σ X n
  have h2 := continuous_σ Y n
  have hc : Continuous (Sum.elim
      (fun q : (unitInterval × X.X n) × sphere 1 => (Quot.mk _ (.inl (q.1.1, X.σ n q.1.2 q.2)) :
        ContinuousMap.ReducedCone (f.app (n + 1)) (X.base (n + 1))))
      (fun q : Y.X n × sphere 1 => (Quot.mk _ (.inr (Y.σ n q.1 q.2)) :
        ContinuousMap.ReducedCone (f.app (n + 1)) (X.base (n + 1))))) :=
    (continuous_quot_mk.comp (continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
      (h1.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).sumElim
      (continuous_quot_mk.comp (continuous_inr.comp h2))
  convert hc.comp Homeomorph.sumProdDistrib.continuous using 1
  funext ⟨c, s⟩
  rcases c with ⟨t, a⟩ | b <;> rfl

theorem kcont_mappingConeσ (n : ℕ) :
    Topology.KContinuous.{u}
      fun p : ContinuousMap.ReducedCone (f.app n) (X.base n) × sphere 1 =>
        mappingConeσ f n p.1 p.2 :=
  fun _ g => (continuous_mappingConeσ f n).comp g.continuous

theorem mappingCone_wh (n : ℕ) (K : CompHaus.{u})
    (g : C(K, ContinuousMap.ReducedCone (f.app n) (X.base n))) : IsClosed (Set.range g) := by
  have := X.cg n
  have := Y.cg n
  have : CompactlyGeneratedSpace (X.X n × unitInterval) :=
    compactlyGeneratedSpace_prod_of_locallyCompactSpace
  have : CompactlyGeneratedSpace (unitInterval × X.X n) :=
    compactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm (X.X n) unitInterval).continuous
      (Homeomorph.prodComm (X.X n) unitInterval).isQuotientMap.eq_coinduced
  exact ContinuousMap.mappingCone_wh (f.app n) (X.base n) (X.wh n) (Y.wh n) K g

def mappingCone : SymmetricSpectrum.{u} where
  X n := ContinuousMap.ReducedCone (f.app n) (X.base n)
  cg := mappingCone_compactlyGeneratedSpace f
  wh := mappingCone_wh f
  base := mappingConeBase f
  act := mappingConeAct f
  act_base := mappingConeAct_base f
  σ := mappingConeσ f
  kcont_σ := kcont_mappingConeσ f
  σ_base := mappingConeσ_base f
  σ_infty := mappingConeσ_infty f
  equivariant := mappingCone_equivariant f

def mappingConeInclusion : Y ⟶ mappingCone f where
  app n := ContinuousMap.mappingConeIncl (f.app n) (X.base n)
  base _ := rfl
  act _ _ _ := rfl
  σ _ _ _ := rfl

end SymmetricSpectrum
