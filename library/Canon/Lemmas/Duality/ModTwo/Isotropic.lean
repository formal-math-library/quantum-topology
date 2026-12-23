/-
The matrix modulo two of a level system whose circle map extends over a spin 4-manifold.
-/
import Canon.Lemmas.Duality.ModTwo.Extension
import Canon.Lemmas.Duality.ModTwo.FiniteCohomology
import Canon.Lemmas.Duality.ModTwo.LevelSystem
import Canon.Lemmas.Duality.ModTwo.OrientedFilling
import Canon.Lemmas.Duality.StepCocycle

/-!
# Level systems that bound a spin manifold

Let a map of a 3-manifold `V` to the circle with a level system extend over a compact spin
4-manifold with boundary `V`.  Then the quadratic form modulo two of the matrix of the level system
is zero on a subspace of at least half the dimension.

The subspace consists of the combinations of the cycles which read the restrictions of the cocycles
of the 4-manifold with their support over an arc that is as short as necessary.  By duality it is
large, and the form is zero on it since a class of this subspace has representatives over disjoint
arcs.

## Main results

* `AlgebraicTopology.ModTwo.exists_isotropic`.
-/

open Matrix Module Set TopManifold Topology

noncomputable section

namespace AlgebraicTopology.ModTwo

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {r : ℕ}

/-- The combinations of the cycles which read the restrictions of the cocycles of `W` with their
support over an arc. -/
def bandClasses (i : C(V, W)) (f : C(W, Circle)) (γ : ℝ → Fin r → singularChain V 1)
    (S : Matrix (Fin r) (Fin r) (ZMod 2)) (a b : ℝ) : Submodule (ZMod 2) (Fin r → ZMod 2) where
  carrier := {y | ∃ ω : singularCochain W (ZMod 2) 2,
    singularCoboundary (ZMod 2) W (ZMod 2) 2 ω = 0 ∧
      (∃ C, IsClosed C ∧ C ⊆ levelBand f a b ∧ IsVanishingOn ω Cᶜ) ∧
      ∃ η, singularCoboundary (ZMod 2) V (ZMod 2) 1 η =
          singularCochainMap (ZMod 2) (ZMod 2) 2 i ω ∧
        (∀ j, Finsupp.linearCombination ℤ η (γ (3 / 4) j) = (S *ᵥ y) j) ∧
        ∀ j, Finsupp.linearCombination ℤ η (γ (-3 / 4) j) = (Sᵀ *ᵥ y) j}
  zero_mem' := ⟨0, map_zero _, ⟨∅, isClosed_empty, empty_subset _, fun _ _ => rfl⟩, 0, by
    rw [map_zero, map_zero], fun j => by rw [linearCombination_zero_cochain, mulVec_zero]; rfl,
    fun j => by rw [linearCombination_zero_cochain, mulVec_zero]; rfl⟩
  add_mem' := by
    rintro y y' ⟨ω, hω, ⟨C, hC, hCb, hωC⟩, η, hη, h1, h2⟩
      ⟨ω', hω', ⟨C', hC', hCb', hωC'⟩, η', hη', h1', h2'⟩
    refine ⟨ω + ω', by rw [map_add, hω, hω', add_zero],
      ⟨C ∪ C', hC.union hC', union_subset hCb hCb',
        (hωC.mono (compl_subset_compl.2 subset_union_left)).add
          (hωC'.mono (compl_subset_compl.2 subset_union_right))⟩, η + η', by
      rw [map_add, map_add, hη, hη'], fun j => ?_, fun j => ?_⟩
    · rw [linearCombination_add_cochain, h1, h1', mulVec_add]; rfl
    · rw [linearCombination_add_cochain, h2, h2', mulVec_add]; rfl
  smul_mem' := by
    rintro c y ⟨ω, hω, ⟨C, hC, hCb, hωC⟩, η, hη, h1, h2⟩
    refine ⟨c • ω, by rw [map_smul, hω, smul_zero], ⟨C, hC, hCb, hωC.smul c⟩, c • η, by
      rw [map_smul, map_smul, hη], fun j => ?_, fun j => ?_⟩
    · rw [linearCombination_smul_cochain, h1, mulVec_smul]; rfl
    · rw [linearCombination_smul_cochain, h2, mulVec_smul]; rfl

variable {i : C(V, W)} {f : C(W, Circle)} {p : C(V, Circle)} {γ : ℝ → Fin r → singularChain V 1}
  {S : Matrix (Fin r) (Fin r) (ZMod 2)}

/-- A shorter arc has fewer classes. -/
theorem bandClasses_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    bandClasses i f γ S a' b' ≤ bandClasses i f γ S a b := by
  rintro y ⟨ω, hω, ⟨C, hC, hCb, hωC⟩, h⟩
  exact ⟨ω, hω, ⟨C, hC, hCb.trans (levelBand_mono f ha hb), hωC⟩, h⟩

/-- A class of an arc reads the restriction of the cocycle that gives it. -/
theorem IsLevelSystem.isReading [CompactSpace V] (hS : IsLevelSystem p γ S)
    (hN : ∀ y, (S - Sᵀ) *ᵥ y = 0 → y = 0) (hf : ∀ v, f (i v) = p v)
    {O : singularChain V 3 → V → Prop} (hO : IsOrientation O) {a b : ℝ} (ha : -(3 / 4) < a)
    (hab : a < b) (hb : b < 3 / 4) {ω : singularCochain W (ZMod 2) 2}
    (hω : singularCoboundary (ZMod 2) W (ZMod 2) 2 ω = 0) {C : Set W} (hC : IsClosed C)
    (hCb : C ⊆ levelBand f a b) (hωC : IsVanishingOn ω Cᶜ) {η : singularCochain V (ZMod 2) 1}
    (hη : singularCoboundary (ZMod 2) V (ZMod 2) 1 η = singularCochainMap (ZMod 2) (ZMod 2) 2 i ω)
    {y : Fin r → ZMod 2} (h1 : ∀ j, Finsupp.linearCombination ℤ η (γ (3 / 4) j) = (S *ᵥ y) j)
    (h2 : ∀ j, Finsupp.linearCombination ℤ η (γ (-3 / 4) j) = (Sᵀ *ᵥ y) j) :
    IsReading O p γ S a b (i ⁻¹' C) (singularCochainMap (ZMod 2) (ZMod 2) 2 i ω) y := by
  obtain ⟨y', hy'⟩ := (hS.2.2 O hO a b (by linarith) hab (by linarith)).1 (i ⁻¹' C)
    (hC.preimage i.continuous).isCompact (fun v hv => by
      have h := hCb hv
      rwa [levelBand, mem_preimage, hf] at h) (singularCochainMap (ZMod 2) (ZMod 2) 2 i ω)
    (by rw [← singularCochainMap_singularCoboundary, hω, map_zero])
    (hωC.singularCochainMap (ZMod 2) i)
  obtain ⟨η', hη', h1', h2'⟩ := hy'.2
  suffices h : y = y' from h ▸ hy'
  refine sub_eq_zero.1 (hN _ (funext fun j => ?_))
  obtain ⟨w, -, hw⟩ := hS.2.1 (-1) 1 (by norm_num) le_rfl (-3 / 4) (by norm_num) (3 / 4)
    (by norm_num) j
  have hwη : ∀ θ : singularCochain V (ZMod 2) 1, singularCoboundary (ZMod 2) V (ZMod 2) 1 θ =
      singularCochainMap (ZMod 2) (ZMod 2) 2 i ω → Finsupp.linearCombination ℤ
        (singularCochainMap (ZMod 2) (ZMod 2) 2 i ω) w = Finsupp.linearCombination ℤ θ (γ (3 / 4) j)
          - Finsupp.linearCombination ℤ θ (γ (-3 / 4) j) := fun θ hθ => by
    rw [← hθ, linearCombination_singularCoboundary_eq (R := ZMod 2), hw, map_sub]
  have h3 := hwη η hη
  rw [hwη η' hη', h1, h2, h1' _ ⟨hb, by norm_num⟩, h2' _ ⟨by norm_num, by linarith⟩] at h3
  rw [sub_mulVec, mulVec_sub, mulVec_sub]
  simp only [Pi.sub_apply, Pi.zero_apply]
  linear_combination -h3

/-- The values of a cocycle over an arc on the cycles come from a class of the arc. -/
theorem IsLevelSystem.exists_mem_bandClasses [CompactSpace V] (hS : IsLevelSystem p γ S)
    (hf : ∀ v, f (i v) = p v) {O : singularChain V 3 → V → Prop} (hO : IsOrientation O) {a b : ℝ}
    (ha : -(3 / 4) < a) (hab : a < b) (hb : b < 3 / 4) {Ξ : singularCochain W (ZMod 2) 1}
    (hΞ : IsVanishingOn (singularCoboundary (ZMod 2) W (ZMod 2) 1 Ξ) (levelBand f a b)) :
    ∃ y ∈ bandClasses i f γ S a b, ∀ s ∈ Ioo a b, ∀ j, Finsupp.linearCombination ℤ
      (singularCochainMap (ZMod 2) (ZMod 2) 1 i Ξ) (γ s j) = ((S - Sᵀ) *ᵥ y) j := by
  set e := (b - a) / 8 with he
  set c := a + 4 * e
  obtain ⟨ω, hω, hωc, hωΞ⟩ := exists_stepCocycle f (show -1 ≤ a by linarith)
    (show b ≤ 1 by linarith) (c := c) ⟨by linarith, by linarith⟩ hΞ
  have hC : IsClosed (f ⁻¹' {Circle.exp c}) := isClosed_singleton.preimage f.continuous
  have hpb : ∀ a b, i ⁻¹' levelBand f a b = levelBand p a b := fun a b => Set.ext fun v => by
    rw [mem_preimage, levelBand, levelBand, mem_preimage, mem_preimage, hf]
  have hCb : ∀ {a b : ℝ}, c ∈ Ioo a b → f ⁻¹' {Circle.exp c} ⊆ levelBand f a b := fun h x hx =>
    ⟨c, h, (mem_singleton_iff.1 hx).symm⟩
  obtain ⟨y, hy⟩ := (hS.2.2 O hO (c - e) (c + e) (by linarith) (by linarith) (by linarith)).1
    (i ⁻¹' (f ⁻¹' {Circle.exp c})) (hC.preimage i.continuous).isCompact
    ((preimage_mono (hCb ⟨by linarith, by linarith⟩)).trans (hpb _ _).le)
    (singularCochainMap (ZMod 2) (ZMod 2) 2 i ω)
    (by rw [← singularCochainMap_singularCoboundary, hω, map_zero])
    (hωc.singularCochainMap (ZMod 2) i)
  obtain ⟨η, hη, h1, h2⟩ := hy.2
  refine ⟨y, ⟨ω, hω, ⟨_, hC, hCb ⟨by linarith, by linarith⟩, hωc⟩, η, hη,
    h1 _ ⟨by linarith, by norm_num⟩, h2 _ ⟨by norm_num, by linarith⟩⟩, fun s hs j => ?_⟩
  have hs₁ : c - 2 * e ∈ Ioo a c := ⟨by linarith, by linarith⟩
  have hs₂ : c + 2 * e ∈ Ioo c b := ⟨by linarith, by linarith⟩
  have hs₂' : c + 2 * e ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hlev : ∀ {s : ℝ}, s ∈ Ioo a b → singularChainPush 1 i (γ s j) ∈
      singularChainsIn W (f ⁻¹' {Circle.exp s}) 1 := fun {s} hs =>
    singularChainPush_mem_singularChainsIn 1 i (fun v hv => (hf v).trans hv)
      (hS.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ j).1
  have hband : ∀ {w}, w ∈ singularChainsIn V (levelBand p a b) 2 →
      singularChainPush 2 i w ∈ singularChainsIn W (levelBand f a b) 2 :=
    singularChainPush_mem_singularChainsIn 2 i fun v hv => (hpb a b).ge hv
  obtain ⟨w, hw, hwd⟩ := hS.2.1 a b (by linarith) (by linarith) _ ⟨hs₁.1, by linarith⟩ _ hs₂' j
  have h3 := hωΞ _ hs₁ _ hs₂ _ (hlev ⟨hs₁.1, by linarith⟩) _ (hlev hs₂') _ (hband hw) (by
    rw [singularChainBoundary_singularChainPush, hwd, map_sub])
  obtain ⟨w', hw', hwd'⟩ := hS.2.1 a b (by linarith) (by linarith) s hs _ hs₂' j
  have h4 := hΞ.linearCombination_eq_zero (hband hw')
  rw [linearCombination_singularCoboundary_eq (R := ZMod 2),
    singularChainBoundary_singularChainPush, hwd', map_sub, map_sub, sub_eq_zero] at h4
  rw [linearCombination_singularCochainMap_eq, ← h4, ← h3,
    ← linearCombination_singularCochainMap_eq (R := ZMod 2), ← hη,
    linearCombination_singularCoboundary_eq (R := ZMod 2), hwd, map_sub,
    h1 _ ⟨by linarith, by linarith⟩, h2 _ ⟨by linarith, by linarith⟩, sub_mulVec]
  rfl

/-- **The classes of an arc are at least half of all.** -/
theorem IsLevelSystem.le_two_mul_finrank [CompactSpace V] [T2Space V] [CompactSpace W]
    (hS : IsLevelSystem p γ S) (hW : IsTopologicalManifold 4 W) (o : Orientation 4 W)
    (hi : IsEmbedding i) (hir : range i = boundary 4 W) {c : C(Ico (0 : ℝ) 1 × V, W)}
    (hc : IsOpenEmbedding c) (hci : ∀ v, c (⟨0, left_mem_Ico.2 one_pos⟩, v) = i v)
    (hf : ∀ t v, f (c (t, v)) = p v) {a b : ℝ} (ha : -(3 / 4) < a) (hab : a < b) (hb : b < 3 / 4) :
    r ≤ 2 * finrank (ZMod 2) (bandClasses i f γ S a b) := by
  have := hW.t2Space
  have hfi : ∀ v, f (i v) = p v := fun v => by rw [← hci, hf]
  obtain ⟨O, O', w, m, hO, hO', hw, hm, hmO, hwO⟩ := exists_orientedFilling hW o hi hir
  set K := bandClasses i f γ S a b
  set R := K.map (S - Sᵀ).mulVecLin
  set D : Submodule (ZMod 2) (Fin r → ZMod 2) :=
    R.dualAnnihilator.comap (dotProductEquiv (ZMod 2) (Fin r)).toLinearMap
  have hDR : finrank (ZMod 2) D + finrank (ZMod 2) R = r := by
    have h1 : finrank (ZMod 2) D = finrank (ZMod 2) R.dualAnnihilator := by
      rw [← LinearEquiv.finrank_map_eq (dotProductEquiv (ZMod 2) (Fin r)) D]
      exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _
        (Submodule.map_comap_eq_of_surjective (dotProductEquiv (ZMod 2) (Fin r)).surjective _))
    rw [h1, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq R, finrank_fin_fun]
  have hDK : D ≤ K := fun y hy => by
    replace hy : ∀ v ∈ R, y ⬝ᵥ v = 0 := fun v hv => by
      simpa using (Submodule.mem_dualAnnihilator _).1 hy v hv
    obtain ⟨L, hL, hLb, β, hβ, hβL, h1, η, hη, h2, h3⟩ :=
      (hS.2.2 O hO a b (by linarith) hab (by linarith)).2 y
    obtain ⟨ω, hω, hωi, C, hC, hCb, hωC⟩ := exists_extension (n := 3) (p := 1) (q := 2) rfl hc hci
      (M := manifoldInterior 4 W) (hir ▸ Set.ext fun x => ⟨fun h => h, fun h _ => h⟩) hO hO' hw hm
      hmO hwO (isOpen_levelBand f a b) (S := levelBand p a b)
      (fun t v => by rw [levelBand, levelBand, mem_preimage, mem_preimage, hf]) hL hLb hβ hβL
      fun Ξ hΞ μ hμ hμO => by
        obtain ⟨y', hy', hΞy⟩ := hS.exists_mem_bandClasses hfi hO ha hab hb hΞ
        rw [h1 μ hμ hμO _ (by
          rw [← singularCochainMap_singularCoboundary]
          exact (hΞ.singularCochainMap (ZMod 2) i).mono fun v hv => by
            rwa [levelBand, mem_preimage, mem_preimage, hfi]) ((a + b) / 2)
          ⟨by linarith, by linarith⟩]
        simp only [hΞy ((a + b) / 2) ⟨by linarith, by linarith⟩]
        exact hy _ ⟨y', hy', rfl⟩
    exact ⟨ω, hω, ⟨C, hC, hCb, hωC⟩, η, hη.trans hωi.symm, h2 _ ⟨by linarith, by norm_num⟩,
      h3 _ ⟨by norm_num, by linarith⟩⟩
  have h1 := Submodule.finrank_mono hDK
  have h2 : finrank (ZMod 2) R ≤ finrank (ZMod 2) K := Submodule.finrank_map_le _ K
  omega

/-- **The form of a class of disjoint arcs is zero.** -/
theorem IsLevelSystem.dotProduct_mulVec_eq_zero [CompactSpace V] [T2Space V]
    (hS : IsLevelSystem p γ S) (hN : ∀ y, (S - Sᵀ) *ᵥ y = 0 → y = 0) (hW : IsSpinFourManifold W)
    (hi : IsEmbedding i) (hir : range i = boundary 4 W) (hf : ∀ v, f (i v) = p v) {x : ℕ → ℝ}
    (hx : StrictAnti x) (hx' : ∀ n, x n ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)) {y : Fin r → ZMod 2}
    (hy : ∀ n, y ∈ bandClasses i f γ S (x (n + 1)) (x n)) : y ⬝ᵥ S *ᵥ y = 0 := by
  obtain ⟨hW4, hWc, ⟨o⟩, hsq⟩ := hW
  obtain ⟨O, O', w, m, hO, hO', hw, hm, hmO, hwO⟩ := exists_orientedFilling hW4 o hi hir
  choose ω hω h using (fun n => hy n : ∀ n, ∃ ω : singularCochain W (ZMod 2) 2, _ ∧ _)
  choose hC' η hη h1 h2 using h
  choose C hC hCb hωC using hC'
  have hread := fun n => hS.isReading hN hf hO (hx' (n + 1)).1 (hx n.lt_succ_self) (hx' n).2 (hω n)
    (hC n) (hCb n) (hωC n) (hη n) (h1 n) (h2 n)
  obtain ⟨k, l, hkl, θ, hθ⟩ := exists_lt_sub_eq_coboundary hW4 ω hω
  have hlk : x l ≤ x (k + 1) := hx.antitone hkl
  have hdisj : Disjoint (levelBand f (x (l + 1)) (x l)) (levelBand f (x (k + 1)) (x k)) :=
    disjoint_levelBand (δ := 3 / 4) (by linarith [Real.pi_gt_three]) f (hx' (l + 1)).1.le hlk
      (hx' k).2.le
  obtain ⟨η', hη', h3, h4⟩ := (hread l).2
  obtain ⟨m₁, hm₁, m₂, hm₂, e, he, h5⟩ := exists_cup_eq_zero hsq hi hir hw hm (hω l) (hω k) hθ
    (isOpen_levelBand f (x (k + 1)) (x k)) (hC k) (hCb k)
    ((hωC l).mono fun v hv h => hdisj.le_bot ⟨hCb l h, hv⟩) (hωC k) hη'
  have hpb : ∀ v, v ∈ levelBand p (x (k + 1)) (x k) ↔ i v ∈ levelBand f (x (k + 1)) (x k) :=
    fun v => by rw [levelBand, levelBand, mem_preimage, mem_preimage, hf]
  have hxk := hx k.lt_succ_self
  have hs : (x (k + 1) + x k) / 2 ∈ Ioo (x (k + 1)) (x k) := ⟨by linarith, by linarith⟩
  have h6 := (hread k).1 m₁ (singularChainsIn_mono (fun v hv => (hpb v).2 hv) _ hm₁)
    ((hmO.mono (subset_univ _)).of_homologousRel hO
      ⟨-e, -m₂, Submodule.neg_mem _ hm₂, by rw [map_neg, he]; abel⟩) η'
    (by
      rw [hη']
      exact ((hωC l).singularCochainMap (ZMod 2) i).mono fun v hv h =>
        hdisj.le_bot ⟨hCb l h, (hpb v).1 hv⟩) _ hs
  rw [h5] at h6
  simp only [h3 _ ⟨hlk.trans_lt hs.1, by linarith [(hx' k).2, hs.2]⟩] at h6
  exact h6.symm

/-- **The form of a level system that bounds a spin manifold.**  If a map to the circle with a level
system extends over a spin 4-manifold, as the given map along a collar, the quadratic form modulo
two of its matrix is zero on a subspace of at least half the dimension. -/
theorem exists_isotropic [CompactSpace V] [T2Space V] (hS : IsLevelSystem p γ S)
    (hN : ∀ y, (S - Sᵀ) *ᵥ y = 0 → y = 0) (hW : IsSpinFourManifold W) (hi : IsEmbedding i)
    (hir : range i = boundary 4 W) {c : C(Ico (0 : ℝ) 1 × V, W)} (hc : IsOpenEmbedding c)
    (hci : ∀ v, c (⟨0, left_mem_Ico.2 one_pos⟩, v) = i v) (hf : ∀ t v, f (c (t, v)) = p v) :
    ∃ K : Submodule (ZMod 2) (Fin r → ZMod 2), r ≤ 2 * finrank (ZMod 2) K ∧
      ∀ y ∈ K, y ⬝ᵥ S *ᵥ y = 0 := by
  have := hW.2.1
  obtain ⟨o⟩ := hW.2.2.1
  -- an arc whose classes are those of every shorter arc
  let P : ℕ → Prop := fun d => ∃ a b : ℝ, -(3 / 4) < a ∧ a < b ∧ b < 3 / 4 ∧
    finrank (ZMod 2) (bandClasses i f γ S a b) = d
  have hP : ∃ d, P d := ⟨_, 0, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  classical
  obtain ⟨a, b, ha, hab, hb, hd⟩ := Nat.find_spec hP
  have hle : ∀ a' b', a ≤ a' → a' < b' → b' ≤ b →
      bandClasses i f γ S a b ≤ bandClasses i f γ S a' b' := fun a' b' ha' hab' hb' =>
    (Submodule.eq_of_le_of_finrank_le (bandClasses_mono ha' hb') (hd.trans_le
      (Nat.find_min' hP ⟨a', b', by linarith, hab', by linarith, rfl⟩))).ge
  refine ⟨bandClasses i f γ S a b, hS.le_two_mul_finrank hW.1 o hi hir hc hci hf ha hab hb,
    fun y hy => ?_⟩
  have h0 : 0 < b - a := sub_pos.2 hab
  have hx : StrictAnti fun n : ℕ => a + (b - a) / (n + 1) := fun k l h => by
    have h' : (k : ℝ) < l := by exact_mod_cast h
    change a + (b - a) / (l + 1) < a + (b - a) / (k + 1)
    gcongr
  have hx' : ∀ n : ℕ, a < a + (b - a) / (n + 1) ∧ a + (b - a) / (n + 1) ≤ b := fun n =>
    ⟨lt_add_of_pos_right a (by positivity), by
      have := div_le_self h0.le (show (1 : ℝ) ≤ n + 1 by simp)
      linarith⟩
  exact hS.dotProduct_mulVec_eq_zero hN hW hi hir (fun v => by rw [← hci, hf]) hx
    (fun n => ⟨ha.trans (hx' n).1, (hx' n).2.trans_lt hb⟩) fun n =>
      hle _ _ (hx' (n + 1)).1.le (hx n.lt_succ_self) (hx' n).2 hy

end AlgebraicTopology.ModTwo
