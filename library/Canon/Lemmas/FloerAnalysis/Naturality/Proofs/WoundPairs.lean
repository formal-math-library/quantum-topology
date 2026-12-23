/-
Wound systems and moves off witnesses on the surface of a stage.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.SurfaceSteps
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundSystem
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame

/-!
# Wound systems on the surface of a stage

A system on the surface of a stage is isotopic off finitely many points to one that is wound round
finitely many given systems: it makes strongly admissible pairs with them and admissible triples
with each two of them.  A pair admitted by the flavour has a finite witness, and a move of its
second system off the witness makes an admissible triple.

## Main definitions

* `FloerAnalysis.MOV.Stage.pairing A s a b`: the pairings of the domains of two families.
* `FloerAnalysis.MOV.Stage.IsWoundRound A f s L c`: the system `c` is wound round those of `L`.

## Main results

* `FloerAnalysis.MOV.Stage.exists_isWoundRound`: wound systems.
* `FloerAnalysis.MOV.Stage.IsSystemPair.exists_witness`: moves off a witness.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MOV.Stage

open HeegaardFloer.CurveFamily SpinAdmissible Isotopy

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The pairings of the class with the periodic domains of two families on the surface of a
stage. -/
def pairing (A : Stage X.toClosed) (s : X.SpinClass) {n : ℕ}
    (a b : Fin n → Circle → A.diagram.Surface) : (X.carrier → ℤ) → ℤ → Prop :=
  fun P k => HasChernPairing X.orientation (closure A.side) A.sideᶜ
    (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) P s k

/-- A triple on the surface of a stage is admissible, the pairings of the first and third pair
given and that of the second zero. -/
def IsAdmissibleTriple (A : Stage X.toClosed) (f : Flavour) {n : ℕ}
    (a b c : Fin n → Circle → A.diagram.Surface) (c₁ c₃ : (X.carrier → ℤ) → ℤ → Prop) : Prop :=
  IsAdmissibleForPairings (closure A.side ∩ A.sideᶜ) (fun i => A.map ∘ a i)
    (fun i => A.map ∘ b i) (fun i => A.map ∘ c i) X.basepoint c₁ (fun _ k => k = 0) c₃ f

/-- The system `c` is wound round the systems in `L`: with each of them it makes admissible and
strongly admissible pairs and with two of them that form an admissible diagram admissible
triples. -/
structure IsWoundRound (A : Stage X.toClosed) (f : Flavour) (s : X.SpinClass)
    (L : Set (Fin A.diagram.d → Circle → A.diagram.Surface))
    (c : Fin A.diagram.d → Circle → A.diagram.Surface) : Prop where
  /-- It crosses them. -/
  crosses : ∀ a ∈ L, Crosses a c
  /-- The pairs are admissible diagrams. -/
  admissible : ∀ a ∈ L, Manifold3.IsAdmissibleDiagram univ a c (range A.diagram.w) ∧
    Manifold3.IsAdmissibleDiagram univ c a (range A.diagram.w)
  /-- The pairs are strongly admissible. -/
  strong : ∀ a ∈ L, ∀ m, IsStronglyAdmissible X.orientation (closure A.side) A.sideᶜ
      (fun i => A.map ∘ a i) (fun i => A.map ∘ c i) (A.map (A.diagram.w m)) s ∧
    IsStronglyAdmissible X.orientation (closure A.side) A.sideᶜ
      (fun i => A.map ∘ c i) (fun i => A.map ∘ a i) (A.map (A.diagram.w m)) s
  /-- With it as the lower system, changes among them are admissible. -/
  upper_triple : ∀ a ∈ L, ∀ b ∈ L, Crosses a b →
    Manifold3.IsAdmissibleDiagram univ a b (range A.diagram.w) →
    A.IsAdmissibleTriple f c a b (A.pairing s c a) (A.pairing s c b)
  /-- With it as the upper system, changes among them are admissible. -/
  lower_triple : ∀ a ∈ L, ∀ b ∈ L, Crosses a b →
    Manifold3.IsAdmissibleDiagram univ a b (range A.diagram.w) →
    A.IsAdmissibleTriple f c a b (A.pairing s a c) (A.pairing s b c)

variable {A : Stage X.toClosed}

/-- The basepoints are one point. -/
theorem range_w_eq (m : Fin A.diagram.k) : range A.diagram.w = {A.diagram.w m} := by
  have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  exact Subset.antisymm
    (range_subset_iff.2 fun m' => congrArg A.diagram.w (Subsingleton.elim m' m))
    (singleton_subset_iff.2 (mem_range_self _))

/-- The circles of a system are a family of closed curves. -/
theorem isCurveFamily_of_isSystem {n : ℕ} {a : Fin n → Circle → A.diagram.Surface}
    {S : Set A.diagram.Surface} (ha : IsSystem S a) : IsCurveFamily a :=
  Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint

/-- **The pairing is a function of the coefficients**, with a bound. -/
theorem exists_pairingFunction (hside : IsSide A.side) {n : ℕ}
    (F : CutFamily A.diagram.Surface (Fin n)) (s : X.SpinClass) :
    ∃ (h : (Fin n → ℤ) →+ ℝ) (C : ℕ),
      IsPairingFunction X.orientation (closure A.side) A.sideᶜ A.map F s h ∧
      ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)| := by
  obtain ⟨h, hh⟩ := exists_forall_chernPairing_eq
    (liftsFromSurface_of_isHeegaardSplitting
      (A.isComplexHeegaardDiagram hside).isPointed.isHeegaardSplitting A.placed.isEmbedding
      A.closure_inter_compl.symm) F X.orientation s
  obtain ⟨C, hC⟩ := exists_nat_forall_abs_le h
  exact ⟨h, C, fun {_ _ _ _ _} hk hc => hh hk hc, hC⟩

/-- **Wound systems.** -/
theorem exists_isWoundRound (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {avoid : Set A.diagram.Surface}
    (hfin : avoid.Finite) (hwa : range A.diagram.w ⊆ avoid)
    {β : Fin A.diagram.d → Circle → A.diagram.Surface} (hβ : IsSystem avoid β) {κ : Type*}
    [Finite κ] {α : κ → Fin A.diagram.d → Circle → A.diagram.Surface}
    (hα : ∀ k, IsSystem (range A.diagram.w) (α k)) {P : Set A.diagram.Surface} (hP : P.Finite)
    (f : Flavour) (s : X.SpinClass) :
    ∃ β', IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧
      Disjoint P (Manifold3.circleSet β') ∧ A.IsWoundRound f s (range α) β' := by
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w_eq (A := A) m₀
  rw [hw₀] at hwa hα
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  obtain ⟨h, C, hh, hC⟩ := exists_pairingFunction hside F s
  obtain ⟨β', F', Q, hsys, hiso, hF', hcombo, hcross, hPd, -, hQU, hQF, hpath⟩ :=
    exists_wound hfin (hwa rfl) hβ hα hP hF (C * A.diagram.d + 1)
  refine ⟨β', hsys, hiso, hPd, ?_⟩
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hz : A.map (A.diagram.w m₀) = X.basepoint := by
    have h' := hw
    rwa [hw₀, image_singleton, singleton_eq_singleton_iff] at h'
  have hb : IsSystem {A.diagram.w m₀} β' := hsys.mono hwa
  have hh' : IsPairingFunction X.orientation (closure A.side) A.sideᶜ A.map F' s h :=
    hh.congr hcombo
  have hF'u : F'.union = Manifold3.circleSet β' := by
    simp only [CutFamily.union, Manifold3.circleSet, hF']
  have hN : C * A.diagram.d < C * A.diagram.d + 1 := Nat.lt_succ_self _
  choose G hG using fun k =>
    exists_cutFamily_of_circles (hα k).isSmoothEmbedding (hα k).disjoint
  have hGu : ∀ k, (G k).union = Manifold3.circleSet (α k) := fun k => by
    simp only [CutFamily.union, Manifold3.circleSet, hG k]
  have hU : ∀ k, Disjoint (⋃ k, Manifold3.circleSet (α k))ᶜ (Manifold3.circleSet (α k)) :=
    fun k => disjoint_left.2 fun x hx hx' => hx (mem_iUnion.2 ⟨k, hx'⟩)
  have hwu : ∀ k, A.diagram.w m₀ ∉ F'.union ∪ (G k).union := by
    intro k
    rw [hF'u, hGu]
    rintro (h' | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact disjoint_left.1 (hb.disjoint_avoid i) hi rfl
    · exact disjoint_left.1 ((hα k).disjoint_avoid i) hi rfl
  have hQ : ∀ k, Q ⊆ (F'.union ∪ (G k).union)ᶜ := fun k q hq h' => by
    rcases h' with h' | h'
    · exact disjoint_left.1 hQF hq h'
    · exact disjoint_left.1 (hU k) (hQU hq) (hGu k ▸ h')
  have hfam := fun k => isCurveFamily_of_isSystem (hα k)
  have hfb := isCurveFamily_of_isSystem hb
  -- the triple with the pairing of either orientation
  have htri : ∀ k l, Crosses (α k) (α l) →
      Manifold3.IsAdmissibleDiagram univ (α k) (α l) {A.diagram.w m₀} →
      A.IsAdmissibleTriple f β' (α k) (α l) (A.pairing s β' (α k)) (A.pairing s β' (α l)) ∧
      A.IsAdmissibleTriple f β' (α k) (α l) (A.pairing s (α k) β') (A.pairing s (α l) β') := by
    intro k l hkl hadm
    have hw3 : A.diagram.w m₀ ∉ F'.union ∪ (G k).union ∪ (G l).union := fun h' =>
      h'.elim (hwu k) fun h' => hwu l (.inr h')
    have hQ3 : Q ⊆ (F'.union ∪ (G k).union ∪ (G l).union)ᶜ := fun q hq h' =>
      h'.elim (hQ k hq) fun h' => hQ l hq (.inr h')
    unfold IsAdmissibleTriple
    rw [hS, ← hz]
    constructor
    · refine isAdmissibleForPairings_of_windingPaths
        (h := h.comp (-AddMonoidHom.id (Fin A.diagram.d → ℤ))) hι hfb (hfam k) (hfam l)
        (crosses_symm (hcross k)) hkl (crosses_symm (hcross l)) hF'u (hGu k) (hGu l)
        ((hGu k).symm ▸ hU k) ((hGu l).symm ▸ hU l) hw3 hQ3 (fun φ j v u L hL hv hk => ?_)
        (fun _ _ hk => hk) (fun φ j v u L hL hv hk => ?_) hadm
        (fun v => by simpa using hC (-v)) hN hpath
      · simpa using (hh'.eq_of_lift hι hS hfb (hfam k) (crosses_symm (hcross k)) hF'u (hGu k)
          hL hv).1 hk
      · simpa using (hh'.eq_of_lift hι hS hfb (hfam l) (crosses_symm (hcross l)) hF'u (hGu l)
          hL hv).1 hk
    · exact isAdmissibleForPairings_of_windingPaths (h := h) hι hfb (hfam k) (hfam l)
        (crosses_symm (hcross k)) hkl (crosses_symm (hcross l)) hF'u (hGu k) (hGu l)
        ((hGu k).symm ▸ hU k) ((hGu l).symm ▸ hU l) hw3 hQ3
        (fun φ j v u L hL hv hk => (hh'.eq_of_lift hι hS hfb (hfam k) (crosses_symm (hcross k))
          hF'u (hGu k) hL hv).2 hk)
        (fun _ _ hk => hk)
        (fun φ j v u L hL hv hk => (hh'.eq_of_lift hι hS hfb (hfam l) (crosses_symm (hcross l))
          hF'u (hGu l) hL hv).2 hk) hadm hC hN hpath
  refine ⟨forall_mem_range.2 hcross, forall_mem_range.2 fun k => ?_,
    forall_mem_range.2 fun k m => ?_, forall_mem_range.2 fun k => forall_mem_range.2 fun l h₁ h₂ =>
      (htri k l h₁ (hw₀ ▸ h₂)).1, forall_mem_range.2 fun k => forall_mem_range.2 fun l h₁ h₂ =>
      (htri k l h₁ (hw₀ ▸ h₂)).2⟩
  · rw [hw₀]
    exact hpath.isAdmissibleDiagram (hα k) hb (hcross k) hF' (hU k) hQU hQF (Nat.succ_pos _)
  · refine MOV.isStronglyAdmissible_of_isWindingWitness hι hS (hα k) hb
      (w := A.diagram.w m) ?_ (hcross k) (hG k) hF' (F₀ := F') (fun v => ⟨0, fun x => by simp⟩)
      (C := C) (fun {_ _ _ _ v} hk hc => ?_) (hQ k) hN ?_
    · rw [← hw₀]
      exact mem_range_self m
    · rw [hh' hk hc]
      exact hC v
    · rw [← range_w_eq m, hw₀]
      exact hpath.isWindingWitness (hα k) (hGu k) (hU k)

/-- Periodic domains of a pair on the surface of a stage have pairings. -/
theorem IsSystemPair.exists_pairing (hside : IsSide A.side)
    {a b : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a b)
    {z : X.carrier} {φ : X.carrier → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (range A.map) (Manifold3.circleSet fun i => A.map ∘ a i)
      (Manifold3.circleSet fun i => A.map ∘ b i) {z} φ) (s : X.SpinClass) :
    ∃ k, A.pairing s a b φ k := by
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame
    X.orientation
  suffices key : ∀ {k : ℕ}, k = 1 → ∀ (hk : A.diagram.genus + k - 1 = A.diagram.d)
      {w : Fin k → X.carrier}, Manifold3.IsPointedHeegaardDiagram A.diagram.genus k
        (closure A.side) A.sideᶜ (fun i => A.map ∘ a (Fin.cast hk i))
        (fun i => A.map ∘ b (Fin.cast hk i)) w →
      ∃ θ : C(X.carrier, Circle), HasChernPairing.IsDual (closure A.side) A.sideᶜ
        (fun i => A.map ∘ a i) (fun i => A.map ∘ b i) φ fun y => (θ y : ℂ) by
    obtain ⟨θ, hθ⟩ := key A.k_eq_one g.stage.diagram.genus_add_k_sub_one
      (g.stage.isComplexHeegaardDiagram hside).isPointed
    exact FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.exists_hasChernPairing
      X.orientation he ho
      (continuous_subtype_val.comp θ.continuous) (fun y => Circle.norm_coe _) hθ s
  rintro k rfl hk w hp
  have hcast : ∀ γ : Fin A.diagram.d → Circle → A.diagram.Surface,
      Manifold3.circleSet (fun i => A.map ∘ γ (Fin.cast hk i)) =
        Manifold3.circleSet fun i => A.map ∘ γ i :=
    fun γ => (finCongr hk).surjective.iUnion_comp fun i => range (A.map ∘ γ i)
  obtain ⟨θ, hθ⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain
      X.orientation hp (b := {z})
    (φ := φ) (by rwa [hcast, hcast, A.closure_inter_compl])
  exact ⟨θ, isDual_reindex hk hθ⟩

/-- **An admitted pair has a witness**: moves of the second system off finitely many points make
admissible triples. -/
theorem IsSystemPair.exists_witness (hw : A.map '' range A.diagram.w = {X.basepoint})
    {a b : Fin A.diagram.d → Circle → A.diagram.Surface} (g : A.IsSystemPair a b)
    (hg : g.stage.IsAdmissibleFor X.orientation f s) :
    ∃ Q : Set A.diagram.Surface, Q.Finite ∧
      Disjoint Q (Manifold3.circleSet a ∪ Manifold3.circleSet b) ∧
      ∀ c, IsSystem (range A.diagram.w) c → Crosses a c → Crosses b c →
        IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) b c →
        Manifold3.IsAdmissibleDiagram univ b c (range A.diagram.w) →
        A.IsAdmissibleTriple f a b c (A.pairing s a b) (A.pairing s a c) := by
  have hlc : LocallyConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyConnectedSpace ℂ A.diagram.Surface
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w_eq (A := A) m₀
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hz : A.map (A.diagram.w m₀) = X.basepoint := by
    have h' := hw
    rwa [hw₀, image_singleton, singleton_eq_singleton_iff] at h'
  have hfa := isCurveFamily_of_isSystem g.lower
  have hfb := isCurveFamily_of_isSystem g.upper
  obtain ⟨Q, hQf, -, hQd, hmeet⟩ := Diag.exists_finite_meetsEveryRegion hfa hfb g.crosses
    (W := ∅) finite_empty (empty_disjoint _)
  rw [iUnion_union_distrib] at hQd
  refine ⟨Q, hQf, hQd, fun c hc hac hbc hiso hadm => ?_⟩
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles g.lower.isSmoothEmbedding g.lower.disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles g.upper.isSmoothEmbedding g.upper.disjoint
  have hFu : F.union = Manifold3.circleSet a := by
    simp only [CutFamily.union, Manifold3.circleSet, hF]
  have hGu : G.union = Manifold3.circleSet b := by
    simp only [CutFamily.union, Manifold3.circleSet, hG]
  obtain ⟨h, -, hh, -⟩ := exists_pairingFunction (A := A) hg.1 F s
  obtain ⟨e, he, he0, hfix, hrange⟩ :=
    exists_homeomorphs_of_isotopy ((finite_range A.diagram.w).union hQf).isClosed hiso
  have hHu : (G.comap (e 1)).union = Manifold3.circleSet c := by
    show ⋃ i, e 1 ⁻¹' G.curve i = ⋃ i, range (c i)
    rw [← sUnion_range, ← sUnion_range, show (fun i => range (c i)) = range ∘ c from rfl, ← hrange]
    simp only [hG]
  have hfc := isCurveFamily_of_isSystem hc
  have hwn : A.diagram.w m₀ ∉ F.union ∪ G.union ∪ (G.comap (e 1)).union := by
    rw [hFu, hGu, hHu]
    rintro ((h' | h') | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact disjoint_left.1 (g.lower.disjoint_avoid i) hi (mem_range_self _)
    · exact disjoint_left.1 (g.upper.disjoint_avoid i) hi (mem_range_self _)
    · exact disjoint_left.1 (hc.disjoint_avoid i) hi (mem_range_self _)
  have hQn : Q ⊆ (F.union ∪ G.union ∪ (G.comap (e 1)).union)ᶜ := by
    rw [hFu, hGu, hHu]
    rintro q hq (h' | h')
    · exact disjoint_left.1 hQd hq h'
    · exact disjoint_left.1 (disjoint_of_isotopy hiso) (Or.inr hq) h'
  let h' : (Fin A.diagram.d → ℤ) →+ ℝ := h.comp (-AddMonoidHom.id (Fin A.diagram.d → ℤ))
  have h₁ : ∀ φ k v u L, IsPeriodicLift F G {A.diagram.w m₀} v u L →
      (∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (A.map x)) →
        A.pairing s a b φ k → (k : ℝ) = h' v := fun φ k v u L hL hv hk => by
    simpa [h'] using (hh.eq_of_lift hι hS hfa hfb g.crosses hFu hGu hL hv).1 hk
  unfold IsAdmissibleTriple
  rw [hS, ← hz]
  refine isAdmissibleForPairings_of_witness (h := h') (Q := Q) hι hfa hfb hfc g.crosses hbc hac
    hFu hGu he he0 (fun y hy t => hfix y
      (hy.imp (fun (hy' : y = _) => hy' ▸ mem_range_self _) id) t)
    hHu hwn hQn h₁ (fun _ _ hk => hk) (fun φ k v u L hL hv hk => ?_) (hw₀ ▸ hadm) ?_
  · simpa [h'] using (hh.eq_of_lift hι hS hfa hfc hac hFu hHu hL hv).1 hk
  have hR : (closure A.side ∩ A.sideᶜ) \ (Manifold3.circleSet (fun i => A.map ∘ a i) ∪
      Manifold3.circleSet fun i => A.map ∘ b i) = A.map '' (F.union ∪ G.union)ᶜ := by
    rw [hS, Manifold3.circleSet_comp, Manifold3.circleSet_comp, hFu, hGu, compl_eq_univ_sdiff,
      image_sdiff hι.injective, image_univ, image_union]
  refine isPairingWitness_of_admissible hι hfa hfb g.crosses hFu hGu (fun x hx => ?_) hR
    h₁ (fun φ hφ => g.exists_pairing (A := A) hg.1 hφ s) fun φ hφ hne k hk => ?_
  · obtain ⟨q, hq, hq'⟩ := hmeet x (by
      rw [iUnion_union_distrib]
      rw [hFu, hGu] at hx
      exact hx)
    refine ⟨q, hq, ?_⟩
    rw [← compl_eq_univ_sdiff, hFu, hGu]
    rw [iUnion_union_distrib] at hq'
    exact hq'
  have hφ' : Manifold3.IsPeriodicDomain (closure A.side ∩ A.sideᶜ)
      (Manifold3.circleSet fun i => A.map ∘ a i) (Manifold3.circleSet fun i => A.map ∘ b i)
      {A.map (A.diagram.w m₀)} φ := by rwa [hS]
  refine ⟨fun hf m hm => ?_, fun hf h0 => ?_⟩
  · subst hm
    exact hg.2.1 hf m₀ φ hφ' hne m hk
  · subst h0
    exact hg.2.2 hf m₀ φ hφ' hne hk

end FloerAnalysis.MOV.Stage

end
