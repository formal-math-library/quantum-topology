/-
Removing a tube commutes with gluing horizontally.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.TubeBordism
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique

/-!
# Tubes and horizontal gluings

When a tube lies in the first piece of a horizontal gluing, the complement of the tube in the
piece and the second piece glue to the complement of the tube in the whole.

## Main results

* `BordismB.TwoBordism.HandleCalculus.Tube.isHorizontalGluing_bordism`: this statement.
* `BordismB.TwoBordism.HandleCalculus.Tube.isHorizontalGluing_bordism_right`: the same for the
  second piece.
* `BordismB.TwoBordism.HandleCalculus.isHorizontalGluing_cylinder`: cylinders glue to the cylinder over a gluing.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

open Manifold

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The cylinders over the pieces of a gluing glue to the cylinder over the gluing. -/
theorem HandleCalculus.isHorizontalGluing_cylinder {S : BordismB M N} {S' : BordismB N P} {A : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} (h : IsGluing S S' A a₁ a₂) :
    IsHorizontalGluing (cylinder S) (cylinder S') (cylinder A) a₁ a₂ a₁ a₂
      (Prod.map id a₁) (Prod.map id a₂) :=
  ⟨h, h,
    ⟨⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
      ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
      ⟨h.range_prodMap_union, h.prodMap_eq_prodMap_iff⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_left q hq, h.preservesAt_prodMap_left q hq⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_right q hq, h.preservesAt_prodMap_right q hq⟩,
      h.isLocalDiffeomorphAt_cylinder_bicollar,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩,
    h.exists_cylinder_inCollar, h.exists_cylinder_outCollar,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

namespace HandleCalculus.Tube

variable {S T : BordismB M N} {W : TwoBordism S T}
  {y : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
  (D : HandleCalculus.Tube W y)

/-- A point outside the closed set around the tube is outside the closure of the tube. -/
theorem notMem_closure_of_notMem_core {x : W.carrier} (hx : x ∉ D.core) :
    x ∉ closure D.inside := fun h => hx (closure_mono subset_union_left h)

/-- A point of a face avoids the tube. -/
theorem boundaryPoint_notMem {F : Type} {c : EuclideanHalfSpace 1 × F → W.carrier}
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) (z : F) :
    c (halfLineMk 0, z) ∉ closure D.inside :=
  D.notMem_closure_of_notMem_core (hc _ (by
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact D.room_pos))

/-- At height zero a squeezed collar is the collar. -/
theorem squeeze_zero {F : Type} (c : EuclideanHalfSpace 1 × F → W.carrier) (z : F) :
    D.squeeze c (halfLineMk 0, z) = c (halfLineMk 0, z) :=
  D.squeeze_of_le c (by
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    linarith [D.room_pos])

/-- A squeezed collar with compact face is a collar of the face. -/
theorem isFaceCollar_avoiding {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F]
    [ChartedSpace H' F] [CompactSpace F] {c : EuclideanHalfSpace 1 × F → W.carrier}
    (hl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (hi : Injective c) (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) :
    IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ (m + 1))) J (D.avoiding c hc) :=
  ⟨((D.isLocalDiffeomorph_avoiding hl hc).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).isClosedEmbedding fun _ _ h =>
        (Prod.ext_iff.1 (D.injective_avoiding hi hc h)).2,
    univ, isOpen_univ, fun _ => mem_univ _, (D.injective_avoiding hi hc).injOn,
    fun p => D.isLocalDiffeomorph_avoiding hl hc p.1⟩

/-- A collar followed by a map commutes with squeezing near zero. -/
theorem squeeze_eq_of_le {M' N' : ClosedOrientedManifold m} {A B : BordismB M' N'}
    {X : TwoBordism A B} (D' : HandleCalculus.Tube X y) {F G : Type} (j : W.carrier → X.carrier)
    {c : EuclideanHalfSpace 1 × F → W.carrier} {c' : EuclideanHalfSpace 1 × G → X.carrier}
    {p : EuclideanHalfSpace 1 × F} {q : EuclideanHalfSpace 1 × G}
    (hp : halfLineCoord p.1 ≤ D.room / 4) (hq : halfLineCoord q.1 ≤ D'.room / 4)
    (h : j (c p) = c' q) : j (D.squeeze c p) = D'.squeeze c' q := by
  rw [D.squeeze_of_le _ hp, D'.squeeze_of_le _ hq, h]

/-- Off the end of a squeezed collar a point lies off the end of the collar. -/
theorem notMem_end {F : Type} {c : EuclideanHalfSpace 1 × F → W.carrier}
    (hc : ∀ p, halfLineCoord p.1 < D.room → c p ∉ D.core) {x : D.Carrier}
    (hx : x ∉ D.avoiding c hc '' {p | p.1.1 0 = 0}) : D.incl x ∉ c '' {p | p.1.1 0 = 0} := by
  rintro ⟨⟨t, z⟩, ht, e⟩
  refine hx ⟨(t, z), ht, D.injective_incl (Eq.trans ?_ e)⟩
  exact D.squeeze_of_le c (by
    show t.1 0 ≤ _
    rw [show t.1 0 = 0 from ht]
    linarith [D.room_pos])

section Restrict

variable {M' N' : ClosedOrientedManifold m} {A B : BordismB M' N'} {X : TwoBordism A B}
  (D' : HandleCalculus.Tube X y) {j : W.carrier → X.carrier} (hi : Injective j)
  (hinside : D'.inside = j '' D.inside)

include hinside in
/-- The closures of the removed parts correspond. -/
theorem closure_inside_eq (hc : Continuous j) : closure D'.inside = j '' closure D.inside := by
  rw [hinside]
  exact hc.isClosedMap.closure_image_eq_of_continuous hc D.inside

/-- The map of the complements. -/
def restrict (x : D.Carrier) : D'.Carrier :=
  D'.point (j (D.incl x)) fun hx => D.incl_notMem x (by
    rw [hinside] at hx
    exact hi.mem_set_image.1 hx)

/-- The map of the complements is injective. -/
theorem injective_restrict : Injective (D.restrict D' hi hinside) := fun _ _ e =>
  D.injective_incl (hi (congrArg D'.incl e))

/-- The map of the complements is continuous. -/
theorem continuous_restrict (hc : Continuous j) : Continuous (D.restrict D' hi hinside) :=
  D'.continuous_of_incl (hc.comp D.continuous_incl)

/-- The map of the complements carries band to band and is an orientation-preserving local
diffeomorphism where the map of the bordisms is. -/
theorem restrict_spec (hband : D'.band = j ∘ D.band) (hc : Continuous j) {x : D.Carrier}
    (hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j
      (D.incl x))
    (ho : W.orientation.PreservesAt X.orientation j (D.incl x)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (D.restrict D' hi hinside) x ∧
      D.orientation.PreservesAt D'.orientation (D.restrict D' hi hinside) x := by
  have hkd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (D.restrict D' hi hinside) x := by
    by_cases hcl : D.incl x ∈ closure D.inside
    · rcases D.closure_inside hcl with h' | ⟨p, hp, e⟩
      · exact absurd h' (D.incl_notMem x)
      · have hb : D.bandMap (halfLineMk 0, p.2) = x := D.injective_incl (by
          show D.band (halfLineCoord (halfLineMk 0), p.2) = D.incl x
          rw [halfLineCoord_mk_of_nonneg le_rfl, ← show p.1 = 0 from hp]
          exact e)
        rw [← hb]
        refine isLocalDiffeomorphAt_of_comp_right (j := D.bandMap)
          (D.isLocalDiffeomorph_bandMap _) ?_
        rw [show D.restrict D' hi hinside ∘ D.bandMap = D'.bandMap from funext fun q =>
          D'.injective_incl (congrFun hband (halfLineCoord q.1, q.2)).symm]
        exact D'.isLocalDiffeomorph_bandMap _
    · refine isLocalDiffeomorphAt_of_comp_left D'.injective_incl
        (D'.isLocalDiffeomorphAt_incl fun hm => hcl ?_)
        (IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorphAt_incl hcl) hd)
      rw [D.closure_inside_eq D' hinside hc] at hm
      exact hi.mem_set_image.1 hm
  exact ⟨hkd, Orientation.PreservesAt.of_comp_left (g := D'.incl) (D'.preserves_incl _)
    (Orientation.PreservesAt.comp (g := j) ho (D.preserves_incl x)
      (hd.mdifferentiableAt (by simp)) ((D.contMDiff_incl x).mdifferentiableAt (by simp)))
    ((D'.contMDiff_incl _).mdifferentiableAt (by simp)) (hkd.mdifferentiableAt (by simp))⟩

/-- A map into the bordism which avoids the closure of the tube, into the complement. -/
def away {α : Type} {f : α → X.carrier} (hf : ∀ q, f q ∉ closure D'.inside) (q : α) :
    D'.Carrier :=
  D'.point (f q) fun hq => hf q (subset_closure hq)

/-- Such a map is an orientation-preserving local diffeomorphism where the given map is. -/
theorem away_spec {M₂ N₂ : ClosedOrientedManifold m} {C E : BordismB M₂ N₂} {V : TwoBordism C E}
    {f : V.carrier → X.carrier} (hf : ∀ q, f q ∉ closure D'.inside) {q : V.carrier}
    (hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f q)
    (ho : V.orientation.PreservesAt X.orientation f q) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (D'.away hf) q ∧
      V.orientation.PreservesAt D'.orientation (D'.away hf) q := by
  have hkd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (D'.away hf) q :=
    isLocalDiffeomorphAt_of_comp_left D'.injective_incl (D'.isLocalDiffeomorphAt_incl (hf q)) hd
  exact ⟨hkd, Orientation.PreservesAt.of_comp_left (g := D'.incl) (D'.preserves_incl _) ho
    ((D'.contMDiff_incl _).mdifferentiableAt (by simp)) (hkd.mdifferentiableAt (by simp))⟩

include hinside in
/-- The complements cover as the bordisms do. -/
theorem cover_of_cover {α : Type} {f : α → X.carrier} (hcov : range j ∪ range f = univ)
    (hf : ∀ q, f q ∉ closure D'.inside) :
    range (D.restrict D' hi hinside) ∪ range (D'.away hf) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases (hcov.symm ▸ mem_univ (D'.incl x) : D'.incl x ∈ range j ∪ range f) with
    ⟨w, hw⟩ | ⟨q, hq⟩
  · refine Or.inl ⟨D.point w fun hw' => D'.incl_notMem x ?_, D'.injective_incl hw⟩
    rw [hinside]
    exact ⟨w, hw', hw⟩
  · exact Or.inr ⟨q, D'.injective_incl hq⟩

end Restrict

variable {S₂ T₂ : BordismB N P} {A B : BordismB M P} {W' : TwoBordism S₂ T₂}
  {X : TwoBordism A B} {a₁ : S.carrier → A.carrier} {a₂ : S₂.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T₂.carrier → B.carrier}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- **The complement of a tube in the first piece glues to the complement in the whole.** -/
theorem isHorizontalGluing_bordism (D' : HandleCalculus.Tube X y)
    (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') (hband : D'.band = j ∘ D.band)
    (hinside : D'.inside = j '' D.inside) {S' : BordismB M N} {A' : BordismB M P}
    (Φ : HandleCalculus.SourceSplit y S S') (Φ' : HandleCalculus.SourceSplit y A A') {a₁' :
        S'.carrier → A'.carrier}
    {a₂' : S₂.carrier → A'.carrier} (hA' : IsGluing S' S₂ A' a₁' a₂')
    (hl : ∀ l, a₁' (Φ.toDiffeomorph (Sum.inl l)) = Φ'.toDiffeomorph (Sum.inl l))
    (hr : ∀ s, a₁' (Φ.toDiffeomorph (Sum.inr s)) = Φ'.toDiffeomorph (Sum.inr (a₁ s)))
    (hr' : ∀ q, a₂' q = Φ'.toDiffeomorph (Sum.inr (a₂ q))) :
    ∃ (k : (D.bordism Φ).carrier → (D'.bordism Φ').carrier)
      (k' : W'.carrier → (D'.bordism Φ').carrier),
      IsHorizontalGluing (D.bordism Φ) W' (D'.bordism Φ') a₁' a₂' b₁ b₂ k k' := by
  obtain ⟨-, hB, hseam, hin, hout, hsrc, htgt⟩ := h
  obtain ⟨⟨hc, hc'⟩, ⟨hi, hi'⟩, ⟨hcov, hmeet⟩, hd, hd', hbi, -, hf'⟩ := hseam
  have hclo := D.closure_inside_eq D' hinside hc
  have hout' := D.exists_room.choose_spec.2.2.2.2
  have hj' : ∀ q, j' q ∉ closure D'.inside := fun q hq => by
    rw [hclo] at hq
    obtain ⟨w, hw, e⟩ := hq
    obtain ⟨z, rfl, -⟩ := (hmeet w q).1 e
    exact D.boundaryPoint_notMem hout' z hw
  refine ⟨D.restrict D' hi hinside, D'.away hj', hA', hB, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨D.continuous_restrict D' hi hinside hc, D'.continuous_of_incl hc'⟩,
      ⟨D.injective_restrict D' hi hinside, fun _ _ e => hi' (congrArg D'.incl e)⟩,
      ⟨D.cover_of_cover D' hi hinside hcov hj', fun x q => ?_⟩, ?_,
      fun q hq => D'.away_spec hj' (hd' q hq).1 (hd' q hq).2, ?_,
      D.isFaceCollar_avoiding W.isLocalDiffeomorph_outCollar W.injective_outCollar hout', hf'⟩
    · constructor
      · intro e
        obtain ⟨z, hz, hz'⟩ := (hmeet (D.incl x) q).1 (congrArg D'.incl e)
        exact ⟨z, D.injective_incl (hz.trans (D.squeeze_zero W.outCollar z).symm), hz'⟩
      · rintro ⟨z, rfl, rfl⟩
        exact D'.injective_incl ((hmeet _ _).2 ⟨z, D.squeeze_zero W.outCollar z, rfl⟩)
    · intro x hx
      exact D.restrict_spec D' hi hinside hband hc (hd _ (D.notMem_end hout' hx)).1
        (hd _ (D.notMem_end hout' hx)).2
    · intro z
      have h0 : D'.incl (seamBicollar (D.avoiding W.outCollar hout') W'.inCollar
          (D.restrict D' hi hinside) (D'.away hj') (0, z)) =
            j (W.outCollar (halfLineMk 0, z)) := by
        simp only [seamBicollar, le_refl, if_true, neg_zero]
        exact congrArg j (D.squeeze_zero W.outCollar z)
      refine isLocalDiffeomorphAt_of_comp_left D'.injective_incl
        (D'.isLocalDiffeomorphAt_incl fun hm => ?_) ?_
      · rw [hclo] at hm
        obtain ⟨w, hw, e⟩ := hm
        exact D.boundaryPoint_notMem hout' z (hi (e.trans h0) ▸ hw)
      · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hbi z) ?_
        have hev : ∀ᶠ p : ℝ × (BordismB.cylinder N).carrier in 𝓝 (0, z),
            |p.1| < D.room / 4 :=
          (continuous_abs.comp continuous_fst).continuousAt.eventually
            (gt_mem_nhds (show |(0 : ℝ)| < D.room / 4 by
              rw [abs_zero]
              linarith [D.room_pos]))
        filter_upwards [hev] with p hp
        show seamBicollar W.outCollar W'.inCollar j j' p = D'.incl (seamBicollar
          (D.avoiding W.outCollar hout') W'.inCollar (D.restrict D' hi hinside) (D'.away hj') p)
        simp only [seamBicollar]
        split_ifs with hs
        · exact (congrArg j (D.squeeze_of_le W.outCollar
            (p := (halfLineMk (-p.1), p.2)) (by
            rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs)]
            exact (neg_le_abs _).trans hp.le))).symm
        · rfl
  · obtain ⟨ε, hε, e⟩ := hin
    exact ⟨min ε (min (D.room / 4) (D'.room / 4)),
      lt_min hε (lt_min (by linarith [D.room_pos]) (by linarith [D'.room_pos])),
      fun p hp => D'.injective_incl (D.squeeze_eq_of_le D' j
        (hp.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hp.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (e p (hp.trans_le (min_le_left _ _))))⟩
  · obtain ⟨ε, hε, e⟩ := hout
    refine ⟨min ε (D'.room / 4), lt_min hε (by linarith [D'.room_pos]), fun p hp => ?_⟩
    refine D'.injective_incl ?_
    show j' (W'.outCollar p) = D'.squeeze X.outCollar p
    rw [D'.squeeze_of_le _ (hp.le.trans (min_le_right _ _))]
    exact e p (hp.trans_le (min_le_left _ _))
  · obtain ⟨ε, hε, e⟩ := hsrc
    refine ⟨min ε (min (D.room / 4) (D'.room / 4)),
      lt_min hε (lt_min (by linarith [D.room_pos]) (by linarith [D'.room_pos])), fun t ht => ?_⟩
    have ht₂ : halfLineCoord t ≤ D'.room / 4 :=
      ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨fun p => D'.injective_incl ?_, fun q => D'.injective_incl ?_⟩
    · obtain ⟨p, rfl⟩ := Φ.toDiffeomorph.surjective p
      show j (D.incl (D.sourcePair (t, Φ.toDiffeomorph.symm (Φ.toDiffeomorph p)))) =
        D'.incl (D'.sourcePair (t, Φ'.toDiffeomorph.symm (a₁' (Φ.toDiffeomorph p))))
      rcases p with l | s
      · rw [Diffeomorph.symm_apply_apply, hl, Diffeomorph.symm_apply_apply]
        exact (congrFun hband (halfLineCoord t, l)).symm
      · rw [Diffeomorph.symm_apply_apply, hr, Diffeomorph.symm_apply_apply]
        exact D.squeeze_eq_of_le D' j (c := W.sourceCollar) (c' := X.sourceCollar) (p := (t, s))
          (q := (t, a₁ s)) (ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht₂
          ((e t (ht.trans_le (min_le_left _ _))).1 s)
    · show j' (W'.sourceCollar (t, q)) = D'.incl (D'.sourcePair (t, Φ'.toDiffeomorph.symm _))
      rw [hr', Diffeomorph.symm_apply_apply]
      show _ = D'.squeeze X.sourceCollar (t, a₂ q)
      rw [D'.squeeze_of_le _ ht₂]
      exact (e t (ht.trans_le (min_le_left _ _))).2 q
  · obtain ⟨ε, hε, e⟩ := htgt
    refine ⟨min ε (min (D.room / 4) (D'.room / 4)),
      lt_min hε (lt_min (by linarith [D.room_pos]) (by linarith [D'.room_pos])), fun t ht => ?_⟩
    have ht₂ : halfLineCoord t ≤ D'.room / 4 :=
      ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨fun p => D'.injective_incl ?_, fun q => D'.injective_incl ?_⟩
    · exact D.squeeze_eq_of_le D' j (c := W.targetCollar) (c' := X.targetCollar) (p := (t, p))
        (q := (t, b₁ p)) (ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht₂
        ((e t (ht.trans_le (min_le_left _ _))).1 p)
    · show j' (W'.targetCollar (t, q)) = D'.squeeze X.targetCollar (t, b₂ q)
      rw [D'.squeeze_of_le _ ht₂]
      exact (e t (ht.trans_le (min_le_left _ _))).2 q

end HandleCalculus.Tube

section Right

variable {S T : BordismB M N} {S₁ T₁ : BordismB P M} {A B : BordismB P N}
  {W : TwoBordism S T} {y : BordismB (ClosedOrientedManifold.empty m)
    (ClosedOrientedManifold.empty m)}
  {W₁ : TwoBordism S₁ T₁} {X : TwoBordism A B} {a₁ : S₁.carrier → A.carrier}
  {a₂ : S.carrier → A.carrier} {b₁ : T₁.carrier → B.carrier} {b₂ : T.carrier → B.carrier}
  {j' : W₁.carrier → X.carrier} {j : W.carrier → X.carrier}

open HandleCalculus.Tube in
/-- **The complement of a tube in the second piece glues to the complement in the whole.** -/
theorem HandleCalculus.Tube.isHorizontalGluing_bordism_right (D : HandleCalculus.Tube W y) (D' :
    HandleCalculus.Tube X y)
    (h : IsHorizontalGluing W₁ W X a₁ a₂ b₁ b₂ j' j) (hband : D'.band = j ∘ D.band)
    (hinside : D'.inside = j '' D.inside) {S' : BordismB M N} {A' : BordismB P N}
    (Φ : HandleCalculus.SourceSplit y S S') (Φ' : HandleCalculus.SourceSplit y A A') {a₁' :
        S₁.carrier → A'.carrier}
    {a₂' : S'.carrier → A'.carrier} (hA' : IsGluing S₁ S' A' a₁' a₂')
    (hl : ∀ l, a₂' (Φ.toDiffeomorph (Sum.inl l)) = Φ'.toDiffeomorph (Sum.inl l))
    (hr : ∀ s, a₂' (Φ.toDiffeomorph (Sum.inr s)) = Φ'.toDiffeomorph (Sum.inr (a₂ s)))
    (hr' : ∀ q, a₁' q = Φ'.toDiffeomorph (Sum.inr (a₁ q))) :
    ∃ (k' : W₁.carrier → (D'.bordism Φ').carrier)
      (k : (D.bordism Φ).carrier → (D'.bordism Φ').carrier),
      IsHorizontalGluing W₁ (D.bordism Φ) (D'.bordism Φ') a₁' a₂' b₁ b₂ k' k := by
  obtain ⟨-, hB, hseam, hin, hout, hsrc, htgt⟩ := h
  obtain ⟨⟨hc', hc⟩, ⟨hi', hi⟩, ⟨hcov, hmeet⟩, hd', hd, hbi, hf', -⟩ := hseam
  have hclo := D.closure_inside_eq D' hinside hc
  have hin' := D.exists_room.choose_spec.2.2.2.1
  have hj' : ∀ q, j' q ∉ closure D'.inside := fun q hq => by
    rw [hclo] at hq
    obtain ⟨w, hw, e⟩ := hq
    obtain ⟨z, -, rfl⟩ := (hmeet q w).1 e.symm
    exact D.boundaryPoint_notMem hin' z hw
  refine ⟨D'.away hj', D.restrict D' hi hinside, hA', hB, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨D'.continuous_of_incl hc', D.continuous_restrict D' hi hinside hc⟩,
      ⟨fun _ _ e => hi' (congrArg D'.incl e), D.injective_restrict D' hi hinside⟩,
      ⟨(union_comm _ _).trans (D.cover_of_cover D' hi hinside ((union_comm _ _).trans hcov) hj'),
        fun q x => ?_⟩, fun q hq => D'.away_spec hj' (hd' q hq).1 (hd' q hq).2, ?_, ?_, hf',
      D.isFaceCollar_avoiding W.isLocalDiffeomorph_inCollar W.injective_inCollar hin'⟩
    · constructor
      · intro e
        obtain ⟨z, hz, hz'⟩ := (hmeet q (D.incl x)).1 (congrArg D'.incl e)
        exact ⟨z, hz, D.injective_incl (hz'.trans (D.squeeze_zero W.inCollar z).symm)⟩
      · rintro ⟨z, rfl, rfl⟩
        exact D'.injective_incl ((hmeet _ _).2 ⟨z, rfl, D.squeeze_zero W.inCollar z⟩)
    · intro x hx
      exact D.restrict_spec D' hi hinside hband hc (hd _ (D.notMem_end hin' hx)).1
        (hd _ (D.notMem_end hin' hx)).2
    · intro z
      refine isLocalDiffeomorphAt_of_comp_left D'.injective_incl
        (D'.isLocalDiffeomorphAt_incl ?_) ?_
      · simp only [seamBicollar, le_refl]
        exact hj' _
      · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hbi z) ?_
        have hev : ∀ᶠ p : ℝ × (BordismB.cylinder M).carrier in 𝓝 (0, z),
            |p.1| < D.room / 4 :=
          (continuous_abs.comp continuous_fst).continuousAt.eventually
            (gt_mem_nhds (show |(0 : ℝ)| < D.room / 4 by
              rw [abs_zero]
              linarith [D.room_pos]))
        filter_upwards [hev] with p hp
        show seamBicollar W₁.outCollar W.inCollar j' j p = D'.incl (seamBicollar
          W₁.outCollar (D.avoiding W.inCollar hin') (D'.away hj') (D.restrict D' hi hinside) p)
        simp only [seamBicollar]
        split_ifs with hs
        · rfl
        · exact (congrArg j (D.squeeze_of_le W.inCollar (p := (halfLineMk p.1, p.2)) (by
            rw [halfLineCoord_mk_of_nonneg (not_le.1 hs).le]
            exact (le_abs_self _).trans hp.le))).symm
  · obtain ⟨ε, hε, e⟩ := hin
    refine ⟨min ε (D'.room / 4), lt_min hε (by linarith [D'.room_pos]), fun p hp => ?_⟩
    refine D'.injective_incl ?_
    show j' (W₁.inCollar p) = D'.squeeze X.inCollar p
    rw [D'.squeeze_of_le _ (hp.le.trans (min_le_right _ _))]
    exact e p (hp.trans_le (min_le_left _ _))
  · obtain ⟨ε, hε, e⟩ := hout
    exact ⟨min ε (min (D.room / 4) (D'.room / 4)),
      lt_min hε (lt_min (by linarith [D.room_pos]) (by linarith [D'.room_pos])),
      fun p hp => D'.injective_incl (D.squeeze_eq_of_le D' j
        (hp.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hp.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (e p (hp.trans_le (min_le_left _ _))))⟩
  · obtain ⟨ε, hε, e⟩ := hsrc
    refine ⟨min ε (min (D.room / 4) (D'.room / 4)),
      lt_min hε (lt_min (by linarith [D.room_pos]) (by linarith [D'.room_pos])), fun t ht => ?_⟩
    have ht₂ : halfLineCoord t ≤ D'.room / 4 :=
      ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨fun q => D'.injective_incl ?_, fun p => D'.injective_incl ?_⟩
    · show j' (W₁.sourceCollar (t, q)) = D'.incl (D'.sourcePair (t, Φ'.toDiffeomorph.symm _))
      rw [hr', Diffeomorph.symm_apply_apply]
      show _ = D'.squeeze X.sourceCollar (t, a₁ q)
      rw [D'.squeeze_of_le _ ht₂]
      exact (e t (ht.trans_le (min_le_left _ _))).1 q
    · obtain ⟨p, rfl⟩ := Φ.toDiffeomorph.surjective p
      show j (D.incl (D.sourcePair (t, Φ.toDiffeomorph.symm (Φ.toDiffeomorph p)))) =
        D'.incl (D'.sourcePair (t, Φ'.toDiffeomorph.symm (a₂' (Φ.toDiffeomorph p))))
      rcases p with l | s
      · rw [Diffeomorph.symm_apply_apply, hl, Diffeomorph.symm_apply_apply]
        exact (congrFun hband (halfLineCoord t, l)).symm
      · rw [Diffeomorph.symm_apply_apply, hr, Diffeomorph.symm_apply_apply]
        exact D.squeeze_eq_of_le D' j (c := W.sourceCollar) (c' := X.sourceCollar) (p := (t, s))
          (q := (t, a₂ s)) (ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht₂
          ((e t (ht.trans_le (min_le_left _ _))).2 s)
  · obtain ⟨ε, hε, e⟩ := htgt
    refine ⟨min ε (min (D.room / 4) (D'.room / 4)),
      lt_min hε (lt_min (by linarith [D.room_pos]) (by linarith [D'.room_pos])), fun t ht => ?_⟩
    have ht₂ : halfLineCoord t ≤ D'.room / 4 :=
      ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨fun q => D'.injective_incl ?_, fun p => D'.injective_incl ?_⟩
    · show j' (W₁.targetCollar (t, q)) = D'.squeeze X.targetCollar (t, b₁ q)
      rw [D'.squeeze_of_le _ ht₂]
      exact (e t (ht.trans_le (min_le_left _ _))).1 q
    · exact D.squeeze_eq_of_le D' j (c := W.targetCollar) (c' := X.targetCollar) (p := (t, p))
        (q := (t, b₂ p)) (ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht₂
        ((e t (ht.trans_le (min_le_left _ _))).2 p)

end Right

end TwoBordism

end BordismB
