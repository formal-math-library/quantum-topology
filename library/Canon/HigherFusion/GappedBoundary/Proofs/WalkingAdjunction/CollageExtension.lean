import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollagePairing
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedHorns
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedMarking

/-!
# Mixed maps on the collage extend from the word of no letters

For an adjunction of complete Segal spaces, restriction to the word of no letters of the mixed maps
on the collage of words, with invertible values at unit arrows and universal values at counit
arrows, is a trivial fibration: on each horn of the pairing it is one.

## Main results

* `HigherFusion.rlp_collageExtension`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.stdSimplex (face)
open SSet.Subcomplex (range homOfLE)
open Canon.NerveChain (step map_arrow)

namespace HigherFusion

open WordCollage

variable {s : Bool}

/-- The chains of left words. -/
def leftWords (s : Bool) : (nerve (WordCollage s)).Subcomplex where
  obj _ := {x | ∀ i, (x.obj i).right = false}
  map _ _ hx _ := hx _

/-- The unit arrows as edges of the nerve. -/
def unitEdges (s : Bool) : Set ((nerve (WordCollage s)) _⦋1⦌) :=
  {x | IsUnitArrow (step x 0).hom}

/-- The counit arrows as edges of the nerve. -/
def counitEdges (s : Bool) : Set ((nerve (WordCollage s)) _⦋1⦌) :=
  {x | IsCounitArrow (step x 0).hom}

variable (t : Top s)

/-- The simplex of a chain with a basic step. -/
noncomputable abbrev topMap : Δ[t.dim + 1] ⟶ nerve (WordCollage s) :=
  SSet.yonedaEquiv.symm t.chain

/-- The left vertices of a chain with a basic step. -/
abbrev leftVertices : Finset (Fin (t.dim + 2)) :=
  Finset.univ.filter fun i ↦ (i : ℕ) ≤ t.p

theorem preimage_leftWords : (leftWords s).preimage (topMap t) = face (leftVertices t) := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  rw [SSet.stdSimplex.mem_face_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact t.obj_left_iff (x i)

/-- An edge of a simplex is given by two vertices. -/
theorem exists_edgeAt {n : ℕ} (f : Δ[1] ⟶ Δ[n]) :
    ∃ (a b : Fin (n + 1)) (h : a ≤ b), f = SSet.stdSimplex.map (edgeAt h) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, f = SSet.stdSimplex.map θ :=
    ⟨SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f), by
      refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_)
      exact (Category.id_comp _).symm⟩
  refine ⟨θ.toOrderHom 0, θ.toOrderHom 1, θ.toOrderHom.monotone (by simp), congrArg _ ?_⟩
  ext i
  fin_cases i <;> rfl

/-- The arrow at an edge of a chain with a basic step. -/
theorem step_edgeAt {a b : Fin (t.dim + 2)} (h : a ≤ b) :
    step (SSet.yonedaEquiv (SSet.stdSimplex.map (edgeAt h) ≫ topMap t) :
        ComposableArrows (WordCollage s) 1) 0 =
      Arrow.mk (t.chain.map (homOfLE h)) := by
  refine (congrArg (fun x : ComposableArrows (WordCollage s) 1 ↦ step x 0)
    ((congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_naturality_left _ _)).trans
      (Equiv.apply_symm_apply _ _))).trans ?_
  exact map_arrow t.chain rfl rfl _ _

variable {t}

/-- A marked edge of a chain with a basic step crosses from left to right. -/
theorem crossing_of_marked {a b : Fin (t.dim + 2)} (h : a ≤ b)
    (hm : SSet.yonedaEquiv (SSet.stdSimplex.map (edgeAt h) ≫ topMap t) ∈
      unitEdges s ∪ counitEdges s) :
    (a : ℕ) ≤ t.p ∧ (t.p : ℕ) < b ∧ IsBasic (Arrow.mk (t.chain.map (homOfLE h))) := by
  have hb : IsBasic (Arrow.mk (t.chain.map (homOfLE h))) := step_edgeAt t h ▸ hm
  exact ⟨(t.obj_left_iff a).1 hb.left, (t.obj_right_iff b).1 hb.right, hb⟩

/-- In dimension two or more the marked edges of a chain lie in its horn. -/
theorem marked_le_horn (hd : 1 ≤ t.dim) (f : Δ[1] ⟶ Δ[t.dim + 1])
    (hm : SSet.yonedaEquiv (f ≫ topMap t) ∈ unitEdges s ∪ counitEdges s) :
    range f ≤ SSet.horn (t.dim + 1) t.index := by
  obtain ⟨a, b, h, rfl⟩ := exists_edgeAt f
  obtain ⟨ha, hb, hbasic⟩ := crossing_of_marked h hm
  by_cases hj : ∃ j : Fin (t.dim + 2), j ≠ t.index ∧ j ≠ a ∧ j ≠ b
  · obtain ⟨j, hj, hja, hjb⟩ := hj
    rw [SSet.horn_eq_iSup]
    refine le_iSup_of_le ⟨j, hj⟩ (range_map_le_face _ fun i ↦ ?_)
    rw [Finset.mem_compl, Finset.mem_singleton]
    fin_cases i
    exacts [hja.symm, hjb.symm]
  · -- then the edge is the face omitting the chosen vertex
    exfalso
    simp only [not_exists, not_and, not_not] at hj
    have hab : a < b := Fin.lt_def.2 (lt_of_le_of_lt ha hb)
    have hi : t.index ≠ a ∧ t.index ≠ b := by
      by_contra hne
      have hle : (Finset.univ : Finset (Fin (t.dim + 2))) ⊆ {a, b} := fun j _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h₁ : j = t.index
        · exact (not_and_or.1 hne).imp (fun h ↦ h₁.trans (not_not.1 h))
            fun h ↦ h₁.trans (not_not.1 h)
        · exact or_iff_not_imp_left.2 (hj j h₁)
      have := (Finset.card_le_card hle).trans Finset.card_le_two
      simp at this
      omega
    obtain ⟨k, hk⟩ : ∃ k, t.dim = k + 1 := ⟨t.dim - 1, by omega⟩
    have hle : (Finset.univ : Finset (Fin (t.dim + 2))) ⊆ {t.index, a, b} := fun j _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.2 fun h₁ ↦ or_iff_not_imp_left.2 (hj j h₁)
    have h3 := (Finset.card_le_card hle).trans Finset.card_le_three
    simp at h3
    obtain rfl : k = 0 := by omega
    have r : (0 : ℕ) < t.dim := hd
    refine t.not_isBasic_face ⟨0, r⟩ ?_
    have e : ∀ i : Fin t.dim, (t.index.succAbove i.castSucc = a) ∧
        t.index.succAbove i.succ = b := by
      intro i
      have h₁ := Fin.succAbove_ne t.index i.castSucc
      have h₂ := Fin.succAbove_ne t.index i.succ
      have h₃ : t.index.succAbove i.castSucc < t.index.succAbove i.succ :=
        Fin.strictMono_succAbove _ (Fin.castSucc_lt_succ)
      grind
    have : step t.face ⟨0, r⟩ = Arrow.mk (t.chain.map (homOfLE h)) :=
      map_arrow t.chain (e ⟨0, r⟩).1 (e ⟨0, r⟩).2 _ _
    exact this.symm ▸ hbasic

/-- A marked edge of an edge is the edge. -/
theorem eq_edgeAt_of_marked (hd : t.dim = 0) (f : Δ[1] ⟶ Δ[t.dim + 1])
    (hm : SSet.yonedaEquiv (f ≫ topMap t) ∈ unitEdges s ∪ counitEdges s) :
    f = SSet.stdSimplex.map (edgeAt (Fin.zero_le (Fin.last (t.dim + 1)))) := by
  obtain ⟨a, b, h, rfl⟩ := exists_edgeAt f
  obtain ⟨ha, hb, -⟩ := crossing_of_marked h hm
  have := b.isLt
  obtain rfl : a = 0 := Fin.ext (show (a : ℕ) = 0 by omega)
  obtain rfl : b = Fin.last (t.dim + 1) := Fin.ext (show (b : ℕ) = t.dim + 1 by omega)
  rfl

variable (t) {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁)

/-- A trivial restriction of the mixed maps good at a chosen part gives one of the marked ones. -/
theorem rlp_markedRestrict_of_good {P Q G : (Δ[t.dim + 1] : SSet.{0}).Subcomplex} (h : P ≤ Q)
    (hG : G ≤ P) {S : Set (SSet.π₀ (mixedMaps A.left ((leftWords s).preimage (topMap t)) G))}
    (hgood : GoodRestricts A.left ((leftWords s).preimage (topMap t)) S P Q)
    (hS : markedClasses A (leftWords s) (unitEdges s) (counitEdges s) (topMap t) P ⊆
      goodClasses A.left _ S hG)
    (heq : markedClasses A (leftWords s) (unitEdges s) (counitEdges s) (topMap t) Q =
      SSet.mapπ₀ (mixedRestrict A.left ((leftWords s).preimage (topMap t)) h) ⁻¹'
        markedClasses A (leftWords s) (unitEdges s) (counitEdges s) (topMap t) P) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (markedRestrict A (leftWords s) (unitEdges s) (counitEdges s) (topMap t) h) := by
  obtain ⟨_, _, hh⟩ := hgood
  let j : (componentsSubcomplex _ (markedClasses A (leftWords s) (unitEdges s) (counitEdges s)
      (topMap t) P) : SSet.{0}) ⟶ goodMaps A.left _ S hG :=
    SSet.Subcomplex.homOfLE fun l x hx i ↦ hS (hx i)
  let k : (componentsSubcomplex _ (markedClasses A (leftWords s) (unitEdges s) (counitEdges s)
      (topMap t) Q) : SSet.{0}) ⟶ goodMaps A.left _ S (hG.trans h) :=
    SSet.Subcomplex.homOfLE fun l x hx i ↦ by
      have := heq.le (hx i)
      rw [goodClasses_eq A.left _ hG h]
      exact hS this
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet).rlp)
    (IsPullback.flip (IsPullback.of_bot (v₁₁ := k) (v₂₁ := (componentsSubcomplex _ _).ι)
      (v₁₂ := j) (v₂₂ := (componentsSubcomplex _ (goodClasses A.left _ S hG)).ι) ?_ ?_
      (isPullback_goodRestrict A.left _ hG h))) hh
  · exact isPullback_componentsRestrict _ heq
  · refine (cancel_mono (componentsSubcomplex _ (goodClasses A.left _ S hG)).ι).1 ?_
    simp only [j, k, Category.assoc, goodRestrict_ι]
    exact componentsRestrict_ι _ _

variable (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

/-- A unit step is a marked edge. -/
theorem unit_marked (hu : IsUnitArrow (step t.chain t.p).hom) :
    SSet.yonedaEquiv (SSet.stdSimplex.map (edgeAt (Fin.castSucc_le_succ t.p)) ≫ topMap t) ∈
      unitEdges s :=
  hu.of_eq (step_edgeAt t _).symm

/-- A counit step is a marked edge. -/
theorem counit_marked (hc : IsCounitArrow (step t.chain t.p).hom) :
    SSet.yonedaEquiv (SSet.stdSimplex.map (edgeAt (Fin.castSucc_le_succ t.p)) ≫ topMap t) ∈
      counitEdges s :=
  hc.of_eq (step_edgeAt t _).symm

include h₀ h₁ hF₀ hF₁

/-- On a horn of the pairing in dimension two or more restriction of marked mixed maps is a trivial
fibration. -/
theorem rlp_markedRestrict_horn {m : ℕ} (hm : t.dim = m + 1) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (markedRestrict A (leftWords s) (unitEdges s) (counitEdges s) (topMap t)
        (le_top : SSet.horn (t.dim + 1) t.index ≤ ⊤)) := by
  have heq := markedClasses_eq A (leftWords s) (unitEdges s) (counitEdges s) (g := topMap t)
    (le_top : SSet.horn (t.dim + 1) t.index ≤ ⊤)
    fun f _ hf ↦ marked_le_horn (show 1 ≤ t.dim by omega) f hf
  obtain ⟨dim, chain, p, nd, basic⟩ := t
  obtain rfl : dim = m + 1 := hm
  let t : Top s := ⟨m + 1, chain, p, nd, basic⟩
  have hL : (leftWords s).preimage (topMap t) = face (leftVertices t) := preimage_leftWords t
  by_cases hi : 0 < t.index ∧ t.index < Fin.last _
  · have hΛ : Fin.last _ ∉ leftVertices t := fun h ↦ by
      have := (Finset.mem_filter.1 h).2
      have := p.isLt
      simp only [Fin.val_last, t] at *
      omega
    obtain ⟨_, hh⟩ : PlainRestricts A.left ((leftWords s).preimage (topMap t))
        (SSet.horn (t.dim + 1) t.index) ⊤ :=
      hL ▸ plainRestricts_innerHorn A.left hF₁ h₁.toIsSegalSpace hi.1 hi.2 hΛ
    exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet).rlp)
      (isPullback_componentsRestrict _ heq).flip hh
  rcases t.index_cases with ⟨hu, e⟩ | ⟨hc, e⟩
  · obtain rfl : p = 0 := by
      by_contra hne
      exact hi (e ▸ ⟨Fin.castSucc_pos_iff.2 (Fin.pos_iff_ne_zero.2 hne), Fin.castSucc_lt_last _⟩)
    have hΛ : leftVertices t = {0} := Finset.ext fun i ↦ by
      simp only [leftVertices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, t]
      exact ⟨fun h ↦ Fin.ext (Nat.le_zero.1 h), fun h ↦ by subst h; rfl⟩
    have key : ∀ (L'' : (Δ[m + 2] : SSet.{0}).Subcomplex)
        (J : Fin (m + 3)) (_ : J = 0), L'' = face (leftVertices t) →
        GoodRestricts A.left L''
          (invertibleAt A.left L'' _ (range_edgeAt (Fin.succ_pos (0 : Fin (m + 2)))).le)
          (SSet.horn (m + 2) J) ⊤ := by
      rintro _ _ rfl rfl
      exact goodRestricts_unitHorn A.left h₀.toIsSegalSpace h₁ hF₀ hF₁ hΛ
    have hgood := key _ t.index e hL
    refine rlp_markedRestrict_of_good t A _ hgood.1 hgood (fun c hc ↦ ?_) heq
    exact (mapπ₀_mem_invertibleAt_iff A (leftWords s) hgood.1 _ _ c).2
      (hc.1 _ _ (unit_marked (t := t) hu))
  · obtain rfl : p = Fin.last _ := by
      by_contra hne
      refine hi (e ▸ ⟨Fin.succ_pos _, ?_⟩)
      rw [← Fin.succ_last, Fin.succ_lt_succ_iff]
      exact lt_of_le_of_ne (Fin.le_last _) hne
    have hΛ : leftVertices t = {Fin.last (m + 2)}ᶜ := Finset.ext fun (i : Fin (m + 3)) ↦ by
      rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton]
      have := i.isLt
      refine ⟨fun h e ↦ ?_, fun h ↦ ⟨Finset.mem_univ _, show (i : ℕ) ≤ m + 1 from ?_⟩⟩
      · subst e
        exact Nat.not_succ_le_self (m + 1) h.2
      · have : (i : ℕ) ≠ m + 2 := fun e ↦ h (Fin.ext e)
        omega
    have hy : (Fin.last (m + 1)).castSucc ∈ leftVertices t := by
      simp [leftVertices, t]
    have key : ∀ (L'' : (Δ[m + 2] : SSet.{0}).Subcomplex)
        (J : Fin (m + 3)) (_ : J = Fin.last (m + 2)) (hu : _ ≤ L'' ⊓ _),
        L'' = face (leftVertices t) →
        GoodRestricts A.left L'' (universalAt A L'' _
          (range_edgeAt (Fin.castSucc_lt_succ (i := Fin.last (m + 1)))).le hu)
          (SSet.horn (m + 2) J) ⊤ := by
      rintro _ _ rfl hu rfl
      exact goodRestricts_counitHorn A h₀ h₁ hF₀ hF₁ hΛ hy
    have hgood := key _ t.index (e.trans (Fin.succ_last _))
      (hL ▸ source_le (Fin.castSucc_le_succ _) hy) hL
    refine rlp_markedRestrict_of_good t A _ hgood.1 hgood (fun c hc' ↦ ?_) heq
    exact (mapπ₀_mem_universalAt_iff A (leftWords s) hgood.1 _ _ _ c).2
      (hc'.2 _ _ _ (counit_marked (t := t) hc))

/-- On a horn of the pairing in dimension one restriction of marked mixed maps is a trivial
fibration. -/
theorem rlp_markedRestrict_edge (hd : t.dim = 0) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (markedRestrict A (leftWords s) (unitEdges s) (counitEdges s) (topMap t)
        (le_top : SSet.horn (t.dim + 1) t.index ≤ ⊤)) := by
  have hmarked := eq_edgeAt_of_marked (t := t) hd
  obtain ⟨dim, chain, p, nd, basic⟩ := t
  obtain rfl : dim = 0 := hd
  obtain rfl : p = 0 := Fin.fin_one_eq_zero p
  let t : Top s := ⟨0, chain, 0, nd, basic⟩
  let f : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
    SSet.stdSimplex.map (edgeAt (Fin.castSucc_le_succ (0 : Fin 1)))
  have hL : (leftWords s).preimage (topMap t) = face (leftVertices t) := preimage_leftWords t
  have h01 : (0 : Fin 2) < 1 := by decide
  have hΛ : (0 : Fin 2) ∈ leftVertices t ∧ (1 : Fin 2) ∉ leftVertices t := by
    simp [leftVertices, t]
  have htop : (⊤ : (Δ[1] : SSet.{0}).Subcomplex) = face {0, 1} := by
    rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide, SSet.stdSimplex.face_univ]
  have hhorn : ∀ j : Fin 2, SSet.horn 1 j = (face {j} : (Δ[1] : SSet.{0}).Subcomplex) := fun j ↦ by
    have h : ∀ i, i ≠ j → ({i}ᶜ : Finset (Fin 2)) = {j} := by revert j; decide
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (iSup_le fun i ↦ (congrArg face (h _ i.2)).le) ?_
    obtain ⟨i, hi⟩ := exists_ne j
    exact le_iSup_of_le ⟨i, hi⟩ (congrArg face (h i hi)).ge
  -- restriction on marked maps is trivial when it is so before restricting the target
  suffices h : (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((componentsSubcomplex _ (markedClasses A (leftWords s) (unitEdges s) (counitEdges s)
        (topMap t) ⊤)).ι ≫ mixedRestrict A.left _
          (le_top : SSet.horn (t.dim + 1) t.index ≤ ⊤)) by
    intro U V i hi
    refine ⟨fun {a b} sq ↦ ?_⟩
    have := h i hi
    have sq' : CommSq a i _ (b ≫ (componentsSubcomplex _ _).ι) :=
      ⟨by rw [← sq.w_assoc, componentsRestrict_ι]⟩
    exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left,
      (cancel_mono (componentsSubcomplex _ _).ι).1 (by
        rw [Category.assoc, componentsRestrict_ι, sq'.fac_right])⟩
  rcases t.index_cases with ⟨hu, e⟩ | ⟨hc, e⟩
  · have hT : markedClasses A (leftWords s) (unitEdges s) (counitEdges s) (topMap t) ⊤ =
        invertibleAt A.left _ f le_top := by
      refine subset_antisymm (fun c hc ↦ hc.1 _ _ (unit_marked (t := t) hu))
        fun c hc ↦ ⟨fun f' _ hf ↦ ?_, fun f' _ _ hf ↦ ?_⟩
      · obtain rfl := hmarked f' (Or.inl hf)
        exact hc
      · obtain rfl := hmarked f' (Or.inr hf)
        exact (hf.not_misses (unit_marked (t := t) hu).misses).elim
    have key : ∀ (L'' Q P : (Δ[1] : SSet.{0}).Subcomplex) (h : P ≤ Q) (hf : range f ≤ Q),
        L'' = face (leftVertices t) → Q = face {0, 1} → P = face {0} →
        (MorphismProperty.monomorphisms SSet.{0}).rlp
          ((componentsSubcomplex _ (invertibleAt A.left L'' f hf)).ι ≫
            mixedRestrict A.left L'' h) := by
      rintro _ _ P h _ rfl rfl hP
      exact rlp_unitEdge A.left hF₁ h₁ h01 hΛ.1 hΛ.2 hP h
    rw [hT]
    exact key _ _ _ le_top le_top hL htop ((hhorn _).trans (congrArg (fun j ↦ face {j}) e))
  · have hs := (hL ▸ htop ▸ source_le h01.le hΛ.1 :
      range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f) ≤
        (leftWords s).preimage (topMap t) ⊓ ⊤)
    have hT : markedClasses A (leftWords s) (unitEdges s) (counitEdges s) (topMap t) ⊤ =
        universalAt A _ f le_top hs := by
      refine subset_antisymm (fun c hc' ↦ hc'.2 _ _ _ (counit_marked (t := t) hc))
        fun c hc' ↦ ⟨fun f' _ hf ↦ ?_, fun f' _ _ hf ↦ ?_⟩
      · obtain rfl := hmarked f' (Or.inl hf)
        exact ((counit_marked (t := t) hc).not_misses hf.misses).elim
      · obtain rfl := hmarked f' (Or.inr hf)
        exact hc'
    have key : ∀ (L'' Q P : (Δ[1] : SSet.{0}).Subcomplex) (h : P ≤ Q) (hf : range f ≤ Q)
        (hu : _ ≤ L'' ⊓ Q), L'' = face (leftVertices t) → Q = face {0, 1} → P = face {1} →
        (MorphismProperty.monomorphisms SSet.{0}).rlp
          ((componentsSubcomplex _ (universalAt A L'' f hf hu)).ι ≫
            mixedRestrict A.left L'' h) := by
      rintro _ _ _ h _ _ rfl rfl rfl
      exact (goodRestricts_counitEdge A h₀ h₁ hF₀ hF₁ h01 hΛ.1 hΛ.2).2
    rw [hT]
    exact key _ _ _ le_top le_top hs hL htop ((hhorn _).trans (congrArg (fun j ↦ face {j}) e))

omit h₀ h₁ hF₀ hF₁

variable (s)

/-- **Extension from the word of no letters.** For an adjunction of complete Segal spaces,
restriction to the word of no letters of the mixed maps on the collage, invertible at unit arrows
and universal at counit arrows, is a trivial fibration. -/
theorem rlp_collageExtension (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
    (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (markedRestrict A (leftWords s) (unitEdges s) (counitEdges s) (𝟙 (nerve (WordCollage s)))
        (le_top : freeSubcomplex s ≤ ⊤)) := by
  refine rlp_markedClasses A _ _ _ (pairingCore s) fun t ↦ ?_
  rcases Nat.eq_zero_or_eq_succ_pred ((t : Top s).dim) with hd | hd
  · exact rlp_markedRestrict_edge t A h₀ h₁ hF₀ hF₁ hd
  · exact rlp_markedRestrict_horn t A h₀ h₁ hF₀ hF₁ hd

end HigherFusion
