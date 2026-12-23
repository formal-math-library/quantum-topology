/-
Maps of labelled states given by a single entry over a disc.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer

/-!
# Columns with a single crossing

Over the disc of a column let the diagram have one crossing at one end and none at the other, and
no closed curve in any smoothing.  A map of degree zero over the disc then has room for one entry
only, which is a multiple of an isomorphism, so the map of the formal complexes of the diagrams is
known on labelled states: if the column removes a positive crossing, the map loses only states with
this crossing and is onto; if it adds a negative crossing, the map is injective and its image is
that of the states with the crossing; all this up to a factor.

## Main results

* `StatementNotions.SingleEntry.exists_smul_iso_of_mem_homDegree`: morphisms of degree zero.
* `StatementNotions.SingleEntry.exists_labelMap_map_slot`: maps in one piece with a single entry.
* `StatementNotions.SingleEntry.exists_labelMap_of_positive`,
  `StatementNotions.SingleEntry.exists_labelMap_of_negative`: columns with one crossing.
-/

noncomputable section

open CategoryTheory
open Canon (ArcCode DrawnDiagram Link LinkCobordism PlanarMatching closureUnder)
open Canon (VirtualTangleDiagram)
open Canon.BarNatan
open Canon.LinkCobordism (drawnBracket)
open Canon.UnorientedVirtualTangleDiagram (stateSmoothing)
open Canon.VirtualTangleDiagram (castState castState_self)
open TopologicalFour.BallSurfaces (labelMap LabelFamily labelMap_apply)

namespace StatementNotions.SingleEntry

/-! ### Morphisms of degree zero between smoothings without circles -/

section smoothing

open UndottedCob

variable {n : ℕ} {k : Type*} [CommRing k] {S T : Smoothing n}

/-- If the arcs of two smoothings make as many curves as the first has arcs, they agree. -/
theorem arc_eq_of_numArcs_le
    (h : S.numArcs ≤ (Finset.univ.image (closureUnder S.arc T.arc)).card) : T.arc = S.arc := by
  classical
  set A := Finset.univ.filter fun x => x < S.arc x
  have hA : (A.image (closureUnder S.arc T.arc)).card = A.card :=
    le_antisymm Finset.card_image_le (by rw [← image_closureUnder_eq]; exact h)
  have hinj := Finset.card_image_iff.1 hA
  let first : Fin n → Fin n := fun x => min x (S.arc x)
  have hfirst : ∀ x, first x ∈ A := fun x => by
    rcases lt_or_gt_of_ne (S.arc_ne x).symm with h | h
    · simp [A, first, h, h.le]
    · simp [A, first, h, h.le, S.arc_arc]
  have hclass : ∀ x, closureUnder S.arc T.arc (first x) = closureUnder S.arc T.arc x := fun x => by
    rcases min_choice x (S.arc x) with h | h
    · rw [show first x = x from h]
    · rw [show first x = S.arc x from h, ← Cobordism.orbitSet_pair, orbitSet_eq_iff]
      exact .symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩)
  refine Equiv.ext fun i => ?_
  have he : closureUnder S.arc T.arc (first i) = closureUnder S.arc T.arc (first (T.arc i)) := by
    rw [hclass, hclass, ← Cobordism.orbitSet_pair, orbitSet_eq_iff]
    exact .rel _ _ ⟨T.arc, by simp, rfl⟩
  have h1 := hinj (hfirst i) (hfirst _) he
  rcases min_choice i (S.arc i) with e | e <;>
    rcases min_choice (T.arc i) (S.arc (T.arc i)) with e' | e' <;>
    simp only [first, e, e'] at h1
  · exact absurd h1.symm (T.arc_ne i)
  · exact (S.arc_arc _).symm.trans (congrArg S.arc h1.symm)
  · exact h1.symm
  · exact absurd (S.arc.injective h1).symm (T.arc_ne i)

/-- Smoothings with the same arcs have the same matching. -/
theorem matching_eq_of_arc_eq (h : T.arc = S.arc) : T.matching = S.matching :=
  PlanarMatching.ext (funext fun
    | .inl i => i.elim0
    | .inr i => (Smoothing.inr_otherEnd _ i).symm.trans
        ((congrArg Sum.inr (Equiv.congr_fun h i)).trans (Smoothing.inr_otherEnd _ i)))

/-- **A morphism of degree zero between smoothings without circles** that is not zero is a multiple
of an isomorphism. -/
theorem exists_smul_iso_of_mem_homDegree [IsEmpty S.Circle] [IsEmpty T.Circle]
    {x : (⟨S⟩ : UndottedCob k n) ⟶ ⟨T⟩} (hx : x ∈ homDegree k 0 ⟨S⟩ ⟨T⟩) (hne : x ≠ 0) :
    ∃ (e : (⟨S⟩ : UndottedCob k n) ≅ ⟨T⟩) (c : k), x = c • e.hom := by
  obtain ⟨φ, hφ, hd⟩ := Cobordism.exists_isDiscs S T
  have hle := (le_of_mem_homDegree hφ hx hne).1
  have hm : T.matching = S.matching := matching_eq_of_arc_eq (arc_eq_of_numArcs_le (by
    rw [hd, Fintype.card_sum, Fintype.card_sum, Fintype.card_eq_zero, Fintype.card_eq_zero,
      Fintype.card_coe] at hle
    omega))
  let e : (⟨S⟩ : UndottedCob k n) ≅ ⟨T⟩ := relabelIso (Equiv.equivOfIsEmpty _ _) hm
  obtain ⟨c, hc⟩ : ∃ c : k, x ≫ e.inv = c • 𝟙 _ :=
    exists_smul_of_mem_homDegree (Cobordism.isDiscs_id (S := S)) (by
      rw [Cobordism.degree_id, ← zero_add (0 : ℤ)]
      exact comp_mem_homDegree hx (relabelIso_mem_homDegree _ hm).2)
  refine ⟨e, c, ?_⟩
  rw [← Category.comp_id x, ← e.inv_hom_id, ← Category.assoc, hc, Linear.smul_comp,
    Category.id_comp]

end smoothing

/-! ### Matrices with at most one entry in each row and column -/

/-- The action of a formal cobordism on labellings. -/
def entryMap {O O' : UndottedCob ℤ 0} (u : O ⟶ O') :
    ((O.smoothing.Circle → Canon.LinkHomology.KhovanovLabel) → ℤ) →ₗ[ℤ]
      (O'.smoothing.Circle → Canon.LinkHomology.KhovanovLabel) → ℤ :=
  dottedHomMap ℤ _ _ (localToDotted _ _ u.1)

theorem entryMap_comp {O O' O'' : UndottedCob ℤ 0} (u : O ⟶ O') (v : O' ⟶ O'') :
    entryMap (u ≫ v) = entryMap v ∘ₗ entryMap u := by
  unfold entryMap
  rw [← dottedHomMap_comp, ← localToDotted_comp]
  rfl

theorem entryMap_smul_id (m : ℤ) (O : UndottedCob ℤ 0) :
    entryMap (m • 𝟙 O) = m • LinearMap.id := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ (m • (localClass _ (Cobordism.id _)))) = _
  rw [map_zsmul, map_zsmul, localToDotted_localClass, dottedHomMap_localClass]
  exact congrArg (m • ·) (cobordismMap_id (k := ℤ) _)

theorem entryMap_zero (O O' : UndottedCob ℤ 0) : entryMap (0 : O ⟶ O') = 0 := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ 0) = 0
  rw [map_zero, map_zero]

/-- **Matrices with at most one entry in each row and column**, invertible up to the factor `m`:
their kernel on labellings lives on the empty rows, and up to `m` their image is everything on the
other columns. -/
theorem labelMap_of_matching {M N : Mat_ (UndottedCob ℤ 0)} {g : M ⟶ N} {m : ℤ} (hm : m ≠ 0)
    {R : M.ι → N.ι → Prop} (hfun : ∀ x y y', R x y → R x y' → y = y')
    (hinj : ∀ x x' y, R x y → R x' y → x = x') (h0 : ∀ x y, ¬ R x y → g x y = 0)
    (h1 : ∀ x y, R x y → ∃ g' : N.X y ⟶ M.X x, g x y ≫ g' = m • 𝟙 _ ∧ g' ≫ g x y = m • 𝟙 _) :
    (∀ w, labelMap g w = 0 → ∀ x y, R x y → w x = 0) ∧
      ∀ v : LabelFamily N, (∀ y, (∀ x, ¬ R x y) → v y = 0) → ∃ w, labelMap g w = m • v := by
  classical
  have key : ∀ w x y, R x y → labelMap g w y = entryMap (g x y) (w x) := fun w x y h =>
    (labelMap_apply g w y).trans (Finset.sum_eq_single x (fun x' _ hx' => by
      have h' : g x' y = 0 := h0 x' y fun h' => hx' (hinj _ _ _ h' h)
      exact (congrArg (fun u => entryMap u (w x')) h').trans
        (LinearMap.congr_fun (entryMap_zero _ _) _)) fun h => absurd (Finset.mem_univ _) h)
  choose g' hg hg' using h1
  refine ⟨fun w hw x y h => ?_, fun v hv => ?_⟩
  · have e := congrArg (entryMap (g' x y h)) ((key w x y h).symm.trans (congrFun hw y))
    rw [← LinearMap.comp_apply, ← entryMap_comp, hg, entryMap_smul_id] at e
    exact (smul_eq_zero.1 (e.trans (map_zero _))).resolve_left hm
  · refine ⟨fun x => if h : ∃ y, R x y then entryMap (g' x _ h.choose_spec) (v h.choose) else 0,
      funext fun y => ?_⟩
    by_cases h : ∃ x, R x y
    · obtain ⟨x, hx⟩ := h
      have hex : ∃ y, R x y := ⟨y, hx⟩
      refine (key _ x y hx).trans ?_
      rw [dif_pos hex]
      have hy : ∀ y' (hy' : R x y'),
          entryMap (g x y) (entryMap (g' x y' hy') (v y')) = (m • v) y := fun y' hy' => by
        obtain rfl := hfun x y' y hy' hx
        rw [← LinearMap.comp_apply, ← entryMap_comp, hg', entryMap_smul_id]
        rfl
      exact hy _ hex.choose_spec
    · rw [labelMap_apply]
      refine (Finset.sum_eq_zero fun x _ => ?_).trans
        (by rw [Pi.smul_apply, hv y fun x hx => h ⟨x, hx⟩, smul_zero])
      exact (congrArg (fun u => entryMap u _) (h0 x y fun hx => h ⟨x, hx⟩)).trans
        (LinearMap.congr_fun (entryMap_zero _ _) _)

/-! ### Maps in one piece -/

section cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
  {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram 0}
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) {i₀ : Fin d}

/-- The identity of a piece gives the identity of a state. -/
theorem slotEntry_id (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    c.slotEntry c hD hD (i₀ := i₀) B B
      (𝟙 (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob ℤ (k i₀))) = 𝟙 _ := by
  unfold Cut.slotEntry
  have h : Function.update (sameEntry ℤ hT hT B B) i₀
      (𝟙 (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob ℤ (k i₀))) =
        𝟙 (fun i => (⟨ArcCode.stateFamily c.pieces hT B i⟩ : UndottedCob ℤ (k i))) :=
    funext fun i => by
      rcases eq_or_ne i i₀ with rfl | hi
      · exact Function.update_self ..
      · rw [Function.update_of_ne hi, sameEntry, dif_pos ⟨rfl, (castState_self _).symm⟩]
        exact eqToHom_refl _ _
  refine (congrArg (fun u => _ ≫ u ≫ _) ((congrArg (A.cobFunctor ℤ).map h).trans
    ((A.cobFunctor ℤ).map_id _))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  exact Iso.inv_hom_id _

/-- Morphisms of a piece which are inverse up to the factor `m` give such morphisms of states. -/
theorem slotEntry_comp_eq_smul (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
    (hB : ∀ i (hi : i ≠ i₀), B' i = castState (hsame i hi) (B i)) {m : ℤ}
    {u : (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob ℤ (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) (B' i₀)⟩}
    {v : (⟨stateSmoothing (hT' i₀) (B' i₀)⟩ : UndottedCob ℤ (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (B i₀)⟩} (huv : u ≫ v = m • 𝟙 _) :
    c.slotEntry c' hD hD' B B' u ≫ c'.slotEntry c hD' hD B' B v = m • 𝟙 _ := by
  rw [c.slotEntry_comp c' c hD hD' hD hsame (fun i hi => (hsame i hi).symm) hB fun i hi => by
    rw [hB i hi, castState_castState, castState_self], huv]
  refine (map_zsmul (c.slotEntryHom c hD hD B B) m _).trans ?_
  exact congrArg (m • ·) (slotEntry_id c hD B)

/-- **A map in one piece with a single entry**, invertible up to a factor, as a map of labelled
states. -/
theorem labelMap_map_slot (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
    {a₀ : Σ s, (((T i₀).bracket ℤ (hT i₀)).X s).ι} {b₀ : Σ s, (((T' i₀).bracket ℤ (hT' i₀)).X s).ι}
    (hdeg : a₀.1 = b₀.1)
    (hE : ∀ a b, HomologicalComplex.homEntry E a b ≠ 0 → a = a₀ ∧ b = b₀) {m : ℤ} (hm : m ≠ 0)
    {v : (⟨stateSmoothing (hT' i₀) (summandState b₀)⟩ : UndottedCob ℤ (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (summandState a₀)⟩}
    (huv : (HomologicalComplex.homEntry E a₀ b₀ :
      (⟨stateSmoothing (hT i₀) (summandState a₀)⟩ : UndottedCob ℤ (k i₀)) ⟶
        ⟨stateSmoothing (hT' i₀) (summandState b₀)⟩) ≫ v = m • 𝟙 _)
    (hvu : v ≫ (HomologicalComplex.homEntry E a₀ b₀ :
      (⟨stateSmoothing (hT i₀) (summandState a₀)⟩ : UndottedCob ℤ (k i₀)) ⟶
        ⟨stateSmoothing (hT' i₀) (summandState b₀)⟩) = m • 𝟙 _) (r : ℤ) :
    (∀ w : LabelFamily ((D.bracket ℤ hD).X r),
      labelMap ((c.map c' hD hD' (slotFamily i₀ E)).f r) w = 0 →
        ∀ x : TensorLayer ℤ T hT r, x.1 i₀ = a₀ → w (c.layerEquiv hT r x) = 0) ∧
      ∀ v : LabelFamily ((D'.bracket ℤ hD').X r),
        (∀ y : TensorLayer ℤ T' hT' r, y.1 i₀ ≠ b₀ → v (c'.layerEquiv hT' r y) = 0) →
          ∃ w, labelMap ((c.map c' hD hD' (slotFamily i₀ E)).f r) w = m • v := by
  let Agree : TensorLayer ℤ T hT r → TensorLayer ℤ T' hT' r → Prop := fun x y =>
    x.1 i₀ = a₀ ∧ y.1 i₀ = b₀ ∧
      ∀ i (hi : i ≠ i₀), summandState (y.1 i) = castState (hsame i hi) (summandState (x.1 i))
  have hex : ∀ x : TensorLayer ℤ T hT r, x.1 i₀ = a₀ → ∃ y, Agree x y := fun x hx => by
    obtain ⟨ζ, -, hζ, -⟩ := Cut.exists_layers_agreeing (hT' := hT') hsame x
    obtain ⟨s, a⟩ := b₀
    obtain rfl : (x.1 i₀).1 = s := (congrArg Sigma.fst hx).trans hdeg
    exact ⟨ζ a, hx, (hζ a).2, (hζ a).1⟩
  have hex' : ∀ y : TensorLayer ℤ T' hT' r, y.1 i₀ = b₀ → ∃ x, Agree x y := fun y hy => by
    obtain ⟨ζ, -, hζ, -⟩ := Cut.exists_layers_agreeing (hT' := hT) (fun i hi => (hsame i hi).symm) y
    obtain ⟨s, a⟩ := a₀
    obtain rfl : (y.1 i₀).1 = s := (congrArg Sigma.fst hy).trans hdeg.symm
    exact ⟨ζ a, (hζ a).2, hy, fun i hi => by
      rw [(hζ a).1 i hi, castState_castState, castState_self]⟩
  have hinv : ∀ a b, a = a₀ → b = b₀ →
      ∃ v' : (⟨stateSmoothing (hT' i₀) (summandState b)⟩ : UndottedCob ℤ (k i₀)) ⟶
        ⟨stateSmoothing (hT i₀) (summandState a)⟩,
        (HomologicalComplex.homEntry E a b :
          (⟨stateSmoothing (hT i₀) (summandState a)⟩ : UndottedCob ℤ (k i₀)) ⟶
            ⟨stateSmoothing (hT' i₀) (summandState b)⟩) ≫ v' = m • 𝟙 _ ∧
        v' ≫ (HomologicalComplex.homEntry E a b :
          (⟨stateSmoothing (hT i₀) (summandState a)⟩ : UndottedCob ℤ (k i₀)) ⟶
            ⟨stateSmoothing (hT' i₀) (summandState b)⟩) = m • 𝟙 _ := by
    rintro _ _ rfl rfl
    exact ⟨v, huv, hvu⟩
  have key := labelMap_of_matching (g := (c.map c' hD hD' (slotFamily i₀ E)).f r) hm
    (R := fun B B' => Agree ((c.layerEquiv hT r).symm B) ((c'.layerEquiv hT' r).symm B'))
    (fun B B' B'' h h' => (c'.layerEquiv hT' r).symm.injective (Subtype.ext (funext fun i => by
      by_cases hi : i = i₀
      · rw [hi]
        exact h.2.1.trans h'.2.1.symm
      · exact summandState_injective ((h.2.2 i hi).trans (h'.2.2 i hi).symm))))
    (fun B B' B'' h h' => (c.layerEquiv hT r).symm.injective (Subtype.ext (funext fun i => by
      by_cases hi : i = i₀
      · rw [hi]
        exact h.1.trans h'.1.symm
      · refine summandState_injective ?_
        have e := congrArg (castState (hsame i hi).symm) ((h.2.2 i hi).symm.trans (h'.2.2 i hi))
        rwa [castState_castState, castState_castState, castState_self, castState_self] at e)))
    (fun B B' h => ?_) fun B B' h => ?_
  · refine ⟨fun w hw x hx => ?_, fun v hv => key.2 v fun B' hB' => ?_⟩
    · obtain ⟨y, hy⟩ := hex x hx
      exact key.1 w hw (c.layerEquiv hT r x) (c'.layerEquiv hT' r y) (by
        rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
    · obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective B'
      refine hv y fun hy => ?_
      obtain ⟨x, hx⟩ := hex' y hy
      exact hB' (c.layerEquiv hT r x) (by rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  · obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective B'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    refine c.map_slot_entry_eq_zero hsame c' hD hD' E x y ?_
    by_contra! hne
    obtain ⟨hx, hy⟩ := hE _ _ hne.2
    exact h ⟨hx, hy, hne.1⟩
  · obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective B'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    obtain ⟨u', hu', hu''⟩ := hinv _ _ h.1 h.2.1
    have hsgn : ∀ e : ℕ, ((-1) ^ e : ℤ) * (-1) ^ e = 1 := fun e => by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hg := c.map_slot_entry c' hD hD' hsame E x y
    refine ⟨((-1) ^ (c.exponent (fun i => summandState (x.1 i)) +
      c'.exponent fun i => summandState (y.1 i)) : ℤ) • c'.slotEntry c hD' hD
        (fun i => summandState (y.1 i)) (fun i => summandState (x.1 i)) u', ?_, ?_⟩
    · refine (congrArg (· ≫ _) hg).trans ((Linear.smul_comp _ _ _ _ _ _).trans
        ((congrArg (_ • ·) (Linear.comp_smul _ _ _ _ _ _)).trans ?_))
      rw [smul_smul, hsgn, one_smul]
      exact slotEntry_comp_eq_smul c c' hD hD' hsame h.2.2 hu'
    · refine (congrArg (_ ≫ ·) hg).trans ((Linear.smul_comp _ _ _ _ _ _).trans
        ((congrArg (_ • ·) (Linear.comp_smul _ _ _ _ _ _)).trans ?_))
      rw [smul_smul, hsgn, one_smul]
      exact slotEntry_comp_eq_smul c' c hD' hD (fun i hi => (hsame i hi).symm) (fun i hi => by
        rw [h.2.2 i hi, castState_castState, castState_self]) hu''

/-- **A map of degree zero in one piece with room for a single entry**, the smoothings having no
circles: what it does to labelled states, up to a factor. -/
theorem exists_labelMap_map_slot (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    {E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)} (hE : IsHomogeneousMap 0 E)
    (hE₀ : E ≠ 0) (a₀ : Σ s, (((T i₀).bracket ℤ (hT i₀)).X s).ι)
    (b₀ : Σ s, (((T' i₀).bracket ℤ (hT' i₀)).X s).ι)
    (huniq : ∀ a b, a.1 = b.1 → a = a₀ ∧ b = b₀)
    (hcirc : ∀ B, IsEmpty (stateSmoothing (hT i₀) B).Circle)
    (hcirc' : ∀ B, IsEmpty (stateSmoothing (hT' i₀) B).Circle) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ r : ℤ,
      (∀ w : LabelFamily ((D.bracket ℤ hD).X r),
        labelMap ((c.map c' hD hD' (slotFamily i₀ E)).f r) w = 0 →
          ∀ x : TensorLayer ℤ T hT r, x.1 i₀ = a₀ → w (c.layerEquiv hT r x) = 0) ∧
      ∀ v : LabelFamily ((D'.bracket ℤ hD').X r),
        (∀ y : TensorLayer ℤ T' hT' r, y.1 i₀ ≠ b₀ → v (c'.layerEquiv hT' r y) = 0) →
          ∃ w, labelMap ((c.map c' hD hD' (slotFamily i₀ E)).f r) w = m • v := by
  obtain ⟨r, i, j, hij⟩ : ∃ r i j, E.f r i j ≠ 0 := by
    by_contra! h
    exact hE₀ (HomologicalComplex.hom_ext _ _ fun r => by ext i j; exact h r i j)
  obtain ⟨rfl, rfl⟩ := huniq ⟨r, i⟩ ⟨r, j⟩ rfl
  have := hcirc (summandState (T := T i₀) (hT := hT i₀) (R := ℤ) ⟨r, i⟩)
  have := hcirc' (summandState (T := T' i₀) (hT := hT' i₀) (R := ℤ) ⟨r, j⟩)
  have hentry : HomologicalComplex.homEntry E ⟨r, i⟩ ⟨r, j⟩ = E.f r i j :=
    congrFun (congrFun (HomologicalComplex.degreeMatrix_self E r) i) j
  obtain ⟨e, m, hem⟩ := exists_smul_iso_of_mem_homDegree (hE r i j) hij
  have hm : m ≠ 0 := by
    rintro rfl
    exact hij (hem.trans (zero_smul _ _))
  refine ⟨m, hm, labelMap_map_slot c c' hD hD' hsame E rfl (fun a b hab => huniq a b ?_) hm
    (v := e.inv) ?_ ?_⟩
  · by_contra h
    exact hab (HomologicalComplex.homEntry_of_ne E h)
  · exact (congrArg (· ≫ e.inv) (hentry.trans hem)).trans
      ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (m • ·) e.hom_inv_id))
  · exact (congrArg (e.inv ≫ ·) (hentry.trans hem)).trans
      ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (m • ·) e.inv_hom_id))

end cut

/-! ### Columns with one crossing -/

section state

variable {n : ℕ} {T : VirtualTangleDiagram n} {hT : T.IsPlanar}

/-- The degree of a summand of the bracket. -/
theorem degree_eq_card_sub (a : Σ s, ((T.bracket ℤ hT).X s).ι) :
    a.1 = ((summandState a).card : ℤ) - T.numNegative :=
  a.2.2.symm

/-- The summand of a state. -/
def stateSummand (hT : T.IsPlanar) (B : Finset (Fin T.numCrossings)) :
    Σ s, ((T.bracket ℤ hT).X s).ι :=
  ⟨(B.card : ℤ) - T.numNegative, ⟨B, rfl⟩⟩

theorem eq_stateSummand_iff {a : Σ s, ((T.bracket ℤ hT).X s).ι} {B : Finset (Fin T.numCrossings)} :
    a = stateSummand hT B ↔ summandState a = B :=
  ⟨fun h => h ▸ rfl, fun h => summandState_injective h⟩

end state

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : ℝ × ℝ} {ρ a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut p ρ a b X.drawing Y.drawing)

/-- **A column that removes one positive crossing** by a map of degree zero: on labelled states it
loses only states with the crossing, and up to a factor it is onto. -/
theorem exists_labelMap_of_positive {x₀ : Fin (K.tangle K.discHole).numCrossings}
    (hx₀ : ∀ x, x = x₀) (hpos : (K.tangle K.discHole).isPositive x₀ = true)
    (hnone : IsEmpty (Fin (K.tangle' K.discHole).numCrossings))
    (hcirc : ∀ B, IsEmpty (stateSmoothing (K.isPlanar K.discHole) B).Circle)
    (hcirc' : ∀ B, IsEmpty (stateSmoothing (K.isPlanar' K.discHole) B).Circle)
    {f : K.discBracket ⟶ K.discBracket'} (hf : IsHomogeneousMap 0 f) (hne : f ≠ 0) :
    ∃ (ψ : drawnBracket X ⟶ drawnBracket Y) (m : ℤ),
      (toKobUpToSign ℤ).map ψ = K.map f ∧ m ≠ 0 ∧
      (∀ r w, labelMap (ψ.f r) w = 0 →
        ∀ B : (VirtualTangleDiagram.ofLinkDiagram X.diagram).Layer r,
          K.cut.crossing ⟨K.discHole, x₀⟩ ∉ B.1 → w B = 0) ∧
      ∀ r (v : LabelFamily ((drawnBracket Y).X r)), ∃ w, labelMap (ψ.f r) w = m • v := by
  have hn : (K.tangle K.discHole).numNegative = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => by rw [hx₀ x, hpos]; simp)
  have hn' : (K.tangle' K.discHole).numNegative = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  obtain ⟨m, hm, hmap⟩ := exists_labelMap_map_slot K.cut K.cut' X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram (fun i hi => K.tangle_eq_of_ne hi) hf hne
    (stateSummand _ ∅) (stateSummand _ ∅) (fun x y hxy => by
      have hy : summandState y = ∅ := Finset.eq_empty_of_isEmpty _
      refine ⟨eq_stateSummand_iff.2 ?_, eq_stateSummand_iff.2 hy⟩
      rw [degree_eq_card_sub, degree_eq_card_sub, hn, hn', hy] at hxy
      simpa using hxy) hcirc hcirc'
  refine ⟨_, m, rfl, hm, fun r w hw B hB => ?_, fun r v => (hmap r).2 v fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := (K.cut.layerEquiv (R := ℤ) K.isPlanar r).surjective B
    refine (hmap r).1 w hw x (eq_stateSummand_iff.2 ?_)
    refine Finset.eq_empty_of_forall_notMem fun z hz => hB (K.cut.crossing_mem_state.2 ?_)
    rwa [← hx₀ z]
  · exact absurd (eq_stateSummand_iff.2 (Finset.eq_empty_of_isEmpty _)) hy

/-- **A column that adds one negative crossing** by a map of degree zero: on labelled states it is
injective, and up to a factor its image is that of the states with the crossing. -/
theorem exists_labelMap_of_negative {x₀ : Fin (K.tangle' K.discHole).numCrossings}
    (hx₀ : ∀ x, x = x₀) (hneg : (K.tangle' K.discHole).isPositive x₀ = false)
    (hnone : IsEmpty (Fin (K.tangle K.discHole).numCrossings))
    (hcirc : ∀ B, IsEmpty (stateSmoothing (K.isPlanar K.discHole) B).Circle)
    (hcirc' : ∀ B, IsEmpty (stateSmoothing (K.isPlanar' K.discHole) B).Circle)
    {f : K.discBracket ⟶ K.discBracket'} (hf : IsHomogeneousMap 0 f) (hne : f ≠ 0) :
    ∃ (ψ : drawnBracket X ⟶ drawnBracket Y) (m : ℤ),
      (toKobUpToSign ℤ).map ψ = K.map f ∧ m ≠ 0 ∧
      (∀ r w, labelMap (ψ.f r) w = 0 → w = 0) ∧
      ∀ r (v : LabelFamily ((drawnBracket Y).X r)),
        (∀ B : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).Layer r,
          K.cut'.crossing ⟨K.discHole, x₀⟩ ∉ B.1 → v B = 0) →
            ∃ w, labelMap (ψ.f r) w = m • v := by
  have hn : (K.tangle K.discHole).numNegative = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  have hn' : (K.tangle' K.discHole).numNegative = 1 :=
    Finset.card_eq_one.2 ⟨x₀, Finset.eq_singleton_iff_unique_mem.2
      ⟨by simpa using hneg, fun x _ => hx₀ x⟩⟩
  have hstate : ∀ B : Finset (Fin (K.tangle' K.discHole).numCrossings), x₀ ∈ B → B = {x₀} :=
    fun B hB => Finset.eq_singleton_iff_unique_mem.2 ⟨hB, fun x _ => hx₀ x⟩
  obtain ⟨m, hm, hmap⟩ := exists_labelMap_map_slot K.cut K.cut' X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram (fun i hi => K.tangle_eq_of_ne hi) hf hne
    (stateSummand _ ∅) (stateSummand _ {x₀}) (fun x y hxy => by
      have hx : summandState x = ∅ := Finset.eq_empty_of_isEmpty _
      refine ⟨eq_stateSummand_iff.2 hx, eq_stateSummand_iff.2 (hstate _ ?_)⟩
      rw [degree_eq_card_sub, degree_eq_card_sub, hn, hn', hx] at hxy
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < (summandState y).card by
        rw [Finset.card_empty] at hxy
        omega)
      rwa [hx₀ z] at hz) hcirc hcirc'
  refine ⟨_, m, rfl, hm, fun r w hw => funext fun B => ?_, fun r v hv =>
    (hmap r).2 v fun y hy => hv _ fun h => hy (eq_stateSummand_iff.2 (hstate _
      (K.cut'.crossing_mem_state.1 h)))⟩
  obtain ⟨x, rfl⟩ := (K.cut.layerEquiv (R := ℤ) K.isPlanar r).surjective B
  exact (hmap r).1 w hw x (eq_stateSummand_iff.2 (Finset.eq_empty_of_isEmpty _))

end StatementNotions.SingleEntry
