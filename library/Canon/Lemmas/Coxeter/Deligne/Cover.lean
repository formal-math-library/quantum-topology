import Canon.Coxeter.ArtinOrbitSpace
import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.Deligne.Arrangement
import Mathlib.Topology.Covering.Quotient

/-!
# The covering space of the orbit space of a finite Coxeter group

For a finite Coxeter group with Artin group `A` the space `A × D`, `D` the fundamental domain of
pairs, is topologised by the maps `p ↦ (a ũ, u⁻¹ p)` on the star of the chamber, where `u` is the
element of `p` and `ũ` its lift. These maps are open embeddings, and the projection to the orbit
space of the arrangement is a quotient covering map with group `A`.

* `CoxeterMatrix.positiveLift`: the lift `ũ`.
* `CoxeterMatrix.CoverSpace`, `CoxeterMatrix.sheet`: the space and its open pieces.
* `CoxeterMatrix.isOpenEmbedding_sheet`: the pieces are open.
* `CoxeterMatrix.isQuotientCoveringMap_coverProj`: the covering.
* `CoxeterMatrix.exists_sheet_eq_of_pos`: where two neighbouring pieces meet.
-/

open Filter Topology

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The generators of the Artin group satisfy the braid relations. -/
theorem braidGenerator_braidRelationsHold : M.BraidRelationsHold M.braidGenerator :=
  M.braidGenerator_braidWord

/-- The positive lift of an element of the Coxeter group to the Artin group. -/
noncomputable def positiveLift (u : M.Group) : M.BraidGroup := M.liftElement M.braidGenerator u

/-- The positive lift of the identity is the identity. -/
theorem positiveLift_one : M.positiveLift 1 = 1 := M.liftElement_one _

variable [Fintype B] [DecidableEq B]

/-- The positive lift is multiplicative when the lengths add. -/
theorem positiveLift_mul {u v : M.Group}
    (h : M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    M.positiveLift (u * v) = M.positiveLift u * M.positiveLift v :=
  M.liftElement_mul M.braidGenerator_braidRelationsHold h

/-- The positive lift of a simple reflection is the generator. -/
theorem positiveLift_simple (s : B) : M.positiveLift (M.simple s) = M.braidGenerator s :=
  M.liftElement_simple M.braidGenerator_braidRelationsHold s

/-- The positive lift is a section of the projection to the Coxeter group. -/
theorem toCoxeterGroup_positiveLift (u : M.Group) :
    BraidGroup.toCoxeterGroup M (M.positiveLift u) = u := by
  induction hn : M.toCoxeterSystem.length u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = 1
    · subst hu; rw [positiveLift_one, map_one]
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hu
    have h := M.toCoxeterSystem.isLeftDescent_iff.1 hs
    rw [M.toCoxeterSystem_simple] at h
    rw [positiveLift, M.liftElement_of_isLeftDescent M.braidGenerator_braidRelationsHold hs,
      map_mul, BraidGroup.toCoxeterGroup_braidGenerator, ← positiveLift, ih _ (by omega) _ rfl,
      ← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_cancel_left]

omit [DecidableEq B] in
/-- The points of the covering space of the orbit space: an element of the Artin group and a
point of the fundamental domain. -/
structure CoverSpace where
  /-- The element of the Artin group. -/
  deck : M.BraidGroup
  /-- The point of the fundamental domain. -/
  base : fundamentalPairs (B := B)

variable [Finite M.Group]

/-- The piece of the covering space labelled by `a`. -/
noncomputable def sheet (a : M.BraidGroup) (p : M.chamberStar) : M.CoverSpace :=
  ⟨a * M.positiveLift (M.chamberOf p.1),
    ⟨M.pairAct (M.chamberOf p.1)⁻¹ p.1, M.pairAct_chamberOf_mem (M.chamberStar_subset p.2)⟩⟩

/-- The topology of the covering space: the finest for which all the pieces are continuous. -/
@[implicit_reducible]
noncomputable def coverTopology : TopologicalSpace M.CoverSpace :=
  ⨆ a, TopologicalSpace.coinduced (M.sheet a) inferInstance

noncomputable instance : TopologicalSpace M.CoverSpace := M.coverTopology

/-- The Artin group acts on the covering space by left multiplication. -/
instance : MulAction M.BraidGroup M.CoverSpace where
  smul g e := ⟨g * e.deck, e.base⟩
  one_smul e := congrArg (CoverSpace.mk · e.base) (one_mul e.deck)
  mul_smul g h e := congrArg (CoverSpace.mk · e.base) (mul_assoc g h e.deck)

/-- The action moves the pieces to one another. -/
theorem smul_sheet (g a : M.BraidGroup) (p : M.chamberStar) :
    g • M.sheet a p = M.sheet (g * a) p :=
  congrArg (CoverSpace.mk · _) (mul_assoc g a _).symm

/-- A set is open exactly when all its preimages in the pieces are. -/
theorem isOpen_coverSpace_iff {U : Set M.CoverSpace} :
    IsOpen U ↔ ∀ a, IsOpen (M.sheet a ⁻¹' U) := by
  rw [isOpen_iSup_iff]
  exact forall_congr' fun a => isOpen_coinduced

/-- The pieces are continuous. -/
theorem continuous_sheet (a : M.BraidGroup) : Continuous (M.sheet a) :=
  continuous_def.2 fun _ hU => M.isOpen_coverSpace_iff.1 hU a

/-- When two pieces give one point. -/
theorem sheet_eq_sheet_iff {a a' : M.BraidGroup} {p p' : M.chamberStar} :
    M.sheet a p = M.sheet a' p' ↔
      M.pairAct (BraidGroup.toCoxeterGroup M (a⁻¹ * a')) p'.1 = p.1 ∧
      a * M.positiveLift (BraidGroup.toCoxeterGroup M (a⁻¹ * a') * M.chamberOf p'.1) =
        a' * M.positiveLift (M.chamberOf p'.1) := by
  simp only [sheet, CoverSpace.mk.injEq, Subtype.mk.injEq]
  set w := BraidGroup.toCoxeterGroup M (a⁻¹ * a') with hw
  constructor
  · rintro ⟨h1, h2⟩
    have hc : M.chamberOf p.1 = w * M.chamberOf p'.1 := by
      have h := congrArg (fun g => BraidGroup.toCoxeterGroup M (a⁻¹ * g)) h1
      simpa [hw, M.toCoxeterGroup_positiveLift, ← mul_assoc] using h
    refine ⟨?_, by rw [← hc]; exact h1⟩
    calc M.pairAct w p'.1
        = M.pairAct (M.chamberOf p.1) (M.pairAct (M.chamberOf p'.1)⁻¹ p'.1) := by
          rw [← pairAct_mul, hc, mul_assoc, mul_inv_cancel, mul_one]
      _ = p.1 := by rw [← h2, ← pairAct_mul, mul_inv_cancel, pairAct_one]
  · rintro ⟨h1, h2⟩
    have hc : M.chamberOf p.1 = w * M.chamberOf p'.1 := by
      rw [← h1]
      exact M.chamberOf_pairAct (M.chamberStar_subset p'.2) w
    refine ⟨hc ▸ h2, ?_⟩
    rw [hc, ← h1, mul_inv_rev, pairAct_mul, pairAct_inv_self]

/-- The pieces are injective. -/
theorem sheet_injective (a : M.BraidGroup) : Function.Injective (M.sheet a) := fun p p' h => by
  obtain ⟨h1, -⟩ := M.sheet_eq_sheet_iff.1 h
  rw [inv_mul_cancel, map_one, pairAct_one] at h1
  exact Subtype.ext h1.symm

/-- The pieces are open maps. -/
theorem isOpenMap_sheet (a : M.BraidGroup) : IsOpenMap (M.sheet a) := by
  intro U hU
  refine M.isOpen_coverSpace_iff.2 fun a' => isOpen_iff_mem_nhds.2 fun p' hp' => ?_
  obtain ⟨p, hpU, hpp'⟩ := hp'
  obtain ⟨h1, h2⟩ := M.sheet_eq_sheet_iff.1 hpp'
  set w := BraidGroup.toCoxeterGroup M (a⁻¹ * a')
  have hU' : IsOpen ((Subtype.val : M.chamberStar → _) '' U) :=
    M.isOpen_chamberStar.isOpenMap_subtype_val U hU
  have hev1 : ∀ᶠ r : M.chamberStar in 𝓝 p',
      M.pairAct w r.1 ∈ (Subtype.val : M.chamberStar → _) '' U :=
    ((M.continuous_pairAct w).comp continuous_subtype_val).continuousAt.eventually
      (hU'.mem_nhds ⟨p, hpU, h1.symm⟩)
  have hev2 : ∀ᶠ r : M.chamberStar in 𝓝 p', r.1 ∈ M.arrangementComplementDual → ∃ v,
      M.chamberOf r.1 = M.chamberOf p'.1 * v ∧ ∀ w, M.pairAct w p'.1 ∈ M.chamberStar →
        M.toCoxeterSystem.length (w * M.chamberOf p'.1 * v) =
          M.toCoxeterSystem.length (w * M.chamberOf p'.1) + M.toCoxeterSystem.length v :=
    continuous_subtype_val.continuousAt.eventually (M.eventually_chamberOf p'.2)
  filter_upwards [hev1, hev2] with r hr hr'
  obtain ⟨r₀, hr₀, hr₀'⟩ := hr
  obtain ⟨v, hv, hlen⟩ := hr' (M.chamberStar_subset r.2)
  refine ⟨r₀, hr₀, M.sheet_eq_sheet_iff.2 ⟨hr₀'.symm, ?_⟩⟩
  have hl1 := hlen w (h1 ▸ p.2)
  have hl2 := hlen 1 (by rw [pairAct_one]; exact p'.2)
  rw [one_mul] at hl2
  rw [hv, ← mul_assoc w, M.positiveLift_mul hl1, M.positiveLift_mul hl2, ← mul_assoc, h2,
    mul_assoc]

/-- The pieces are open embeddings. -/
theorem isOpenEmbedding_sheet (a : M.BraidGroup) : IsOpenEmbedding (M.sheet a) :=
  .of_continuous_injective_isOpenMap (M.continuous_sheet a) (M.sheet_injective a)
    (M.isOpenMap_sheet a)

/-- Every point lies in the piece of its own element, at its own base point. -/
theorem sheet_deck_base (e : M.CoverSpace) :
    M.sheet e.deck ⟨e.base.1, M.fundamentalPairs_subset e.base.2⟩ = e := by
  have hc : M.chamberOf e.base.1 = 1 :=
    M.chamberOf_eq (M.chamberStar_subset (M.fundamentalPairs_subset e.base.2))
      (by rw [inv_one, pairAct_one]; exact e.base.2)
  obtain ⟨b, q, hq⟩ := e
  simp only [sheet, CoverSpace.mk.injEq, Subtype.mk.injEq]
  exact ⟨by rw [hc, positiveLift_one, mul_one], by rw [hc, inv_one, pairAct_one]⟩

/-- The action on the covering space is continuous. -/
instance : ContinuousConstSMul M.BraidGroup M.CoverSpace where
  continuous_const_smul g := continuous_def.2 fun U hU => M.isOpen_coverSpace_iff.2 fun a => by
    simpa [← Set.preimage_comp, Function.comp_def, M.smul_sheet] using
      M.isOpen_coverSpace_iff.1 hU (g * a)

/-- For a finite Coxeter group `V` is identified with the coordinates of `V*`. -/
noncomputable def dualCoordsEquiv : (B → ℝ) ≃L[ℝ] (B → ℝ) :=
  (LinearEquiv.ofInjectiveEndo M.toDualCoords M.toDualCoords_injective).toContinuousLinearEquiv

/-- The identification is equivariant. -/
theorem dualCoordsEquiv_titsRepresentation (w : M.Group) (v : B → ℝ) :
    M.dualCoordsEquiv (M.titsRepresentation w v) =
      M.dualTitsRepresentation w (M.dualCoordsEquiv v) :=
  M.toDualCoords_titsRepresentation w v

/-- The inverse of the identification is equivariant. -/
theorem dualCoordsEquiv_symm_dual (w : M.Group) (f : B → ℝ) :
    M.dualCoordsEquiv.symm (M.dualTitsRepresentation w f) =
      M.titsRepresentation w (M.dualCoordsEquiv.symm f) :=
  M.dualCoordsEquiv.injective <| by simp [dualCoordsEquiv_titsRepresentation]

/-- A simple reflection fixes a vector exactly when the coordinate of its image vanishes. -/
theorem titsRepresentation_simple_eq_self_iff (s : B) (v : B → ℝ) :
    M.titsRepresentation (M.simple s) v = v ↔ M.dualCoordsEquiv v s = 0 := by
  constructor
  · intro h
    have h' := congrFun h s
    rw [M.titsRepresentation_simple_apply', if_pos rfl] at h'
    change M.toDualCoords v s = 0
    rw [M.toDualCoords_apply]
    linarith
  · intro h
    change M.toDualCoords v s = 0 at h
    rw [M.toDualCoords_apply] at h
    funext r
    simp [M.titsRepresentation_simple_apply', h]

/-- The identification carries the complement of the arrangement onto its form in coordinates
of `V*`. -/
theorem mem_complexArrangementComplement_iff (v : (B → ℝ) × (B → ℝ)) :
    v ∈ M.complexArrangementComplement ↔
      (M.dualCoordsEquiv v.1, M.dualCoordsEquiv v.2) ∈ M.arrangementComplementDual := by
  have key : ∀ (g : M.Group) (i : B) (x : B → ℝ),
      M.titsRepresentation (g * M.toCoxeterSystem.simple i * g⁻¹) x = x ↔
        M.dualTitsRepresentation g⁻¹ (M.dualCoordsEquiv x) i = 0 := fun g i x => by
    rw [← M.dualCoordsEquiv_titsRepresentation, ← M.titsRepresentation_simple_eq_self_iff,
      M.toCoxeterSystem_simple, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    constructor
    · intro h
      have := congrArg (M.titsRepresentation g⁻¹) h
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
    · intro h
      rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  simp only [complexArrangementComplement, Set.mem_ofPred_eq,
    arrangementComplementDual, pairAct]
  constructor
  · intro h w s hws
    have := h (w⁻¹ * M.toCoxeterSystem.simple s * w⁻¹⁻¹) ⟨w⁻¹, s, rfl⟩
    rw [key, key, inv_inv] at this
    exact this hws
  · rintro h _ ⟨g, i, rfl⟩
    rw [key, key]
    exact h g⁻¹ i

/-- A point in coordinates of `V*` as a point of the complement in `V`. -/
noncomputable def toComplement (q : M.arrangementComplementDual) :
    M.complexArrangementComplement :=
  ⟨(M.dualCoordsEquiv.symm q.1.1, M.dualCoordsEquiv.symm q.1.2),
    (M.mem_complexArrangementComplement_iff _).2 (by simp)⟩

/-- The projection of the covering space to the orbit space. -/
noncomputable def coverProj (e : M.CoverSpace) :
    M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement :=
  Quotient.mk _ (M.toComplement
    ⟨e.base.1, M.chamberStar_subset (M.fundamentalPairs_subset e.base.2)⟩)

/-- On a piece the projection is the quotient map. -/
theorem coverProj_sheet (a : M.BraidGroup) (p : M.chamberStar) :
    M.coverProj (M.sheet a p) =
      Quotient.mk _ (M.toComplement ⟨p.1, M.chamberStar_subset p.2⟩) := by
  refine Quotient.sound ⟨M.chamberOf p.1, ?_⟩
  simp only [toComplement, sheet, pairAct, Prod.mk.injEq]
  simp [← dualCoordsEquiv_symm_dual, ← Module.End.mul_apply, ← map_mul]

omit [DecidableEq B] [Finite M.Group] in
/-- Two points of the complement in one orbit give one point of the orbit space. -/
theorem orbitMap_eq
    {x y : M.complexArrangementComplement} (w : M.Group)
    (h1 : M.titsRepresentation w x.1.1 = y.1.1) (h2 : M.titsRepresentation w x.1.2 = y.1.2) :
    (Quotient.mk _ x : M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement) =
      Quotient.mk _ y :=
  Quotient.sound ⟨w, Prod.ext h1 h2⟩

/-- The quotient map of the complement is open. -/
theorem isOpenMap_orbitMap :
    IsOpenMap (Quotient.mk (M.titsRepresentation.diagonalOrbitSetoid M.complexArrangementComplement)) := by
  intro U hU
  let π := Quotient.mk (M.titsRepresentation.diagonalOrbitSetoid M.complexArrangementComplement)
  change IsOpen (π ⁻¹' (π '' U))
  have hcont : ∀ w : M.Group, Continuous fun v : (B → ℝ) × (B → ℝ) =>
      (M.titsRepresentation w v.1, M.titsRepresentation w v.2) := fun w =>
    ((M.titsRepresentation w).continuous_of_finiteDimensional.comp continuous_fst).prodMk
      ((M.titsRepresentation w).continuous_of_finiteDimensional.comp continuous_snd)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  have h : π ⁻¹' (π '' (Subtype.val ⁻¹' O)) =
      ⋃ w : M.Group, (fun v : M.complexArrangementComplement => (M.titsRepresentation w v.1.1, M.titsRepresentation w v.1.2)) ⁻¹' O := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxv⟩
      obtain ⟨w, hw⟩ : (M.titsRepresentation.diagonalOrbitSetoid M.complexArrangementComplement).r v x := Quotient.exact hxv.symm
      exact ⟨w, hw.symm ▸ hx⟩
    · rintro ⟨w, hw⟩
      have hact := M.pairAct_mem_arrangementComplementDual w
        ((M.mem_complexArrangementComplement_iff _).1 v.2)
      simp only [pairAct, ← dualCoordsEquiv_titsRepresentation] at hact
      have hmem := (M.mem_complexArrangementComplement_iff
        (M.titsRepresentation w v.1.1, M.titsRepresentation w v.1.2)).2 hact
      exact ⟨⟨_, hmem⟩, hw, (M.orbitMap_eq w rfl rfl).symm⟩
  rw [h]
  exact isOpen_iUnion fun w => hO.preimage ((hcont w).comp continuous_subtype_val)

/-- The points in dual coordinates map continuously and openly to the complement in `V`. -/
theorem isOpenEmbedding_toComplement :
    IsOpenEmbedding fun p : M.chamberStar => M.toComplement ⟨p.1, M.chamberStar_subset p.2⟩ := by
  refine IsOpenEmbedding.of_comp (g := (Subtype.val : M.complexArrangementComplement → _)) _ ?_
    ((M.dualCoordsEquiv.symm.toHomeomorph.prodCongr
      M.dualCoordsEquiv.symm.toHomeomorph).isOpenEmbedding.comp
        M.isOpen_chamberStar.isOpenEmbedding_subtypeVal)
  refine IsOpen.isOpenEmbedding_subtypeVal ?_
  have h : M.complexArrangementComplement =
      ⋂ (w : M.Group) (s : B), {v : (B → ℝ) × (B → ℝ) |
        ¬((M.pairAct w (M.dualCoordsEquiv v.1, M.dualCoordsEquiv v.2)).1 s = 0 ∧
          (M.pairAct w (M.dualCoordsEquiv v.1, M.dualCoordsEquiv v.2)).2 s = 0)} := by
    ext v
    rw [M.mem_complexArrangementComplement_iff]
    simp [arrangementComplementDual]
  rw [h]
  have hc : ∀ w, Continuous fun v : (B → ℝ) × (B → ℝ) =>
      M.pairAct w (M.dualCoordsEquiv v.1, M.dualCoordsEquiv v.2) := fun w =>
    (M.continuous_pairAct w).comp
      ((M.dualCoordsEquiv.continuous.comp continuous_fst).prodMk
        (M.dualCoordsEquiv.continuous.comp continuous_snd))
  refine isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun s => ?_
  simp only [not_and_or, Set.ofPred_or]
  exact (isOpen_ne_fun ((continuous_apply s).comp (continuous_fst.comp (hc w)))
    continuous_const).union
    (isOpen_ne_fun ((continuous_apply s).comp (continuous_snd.comp (hc w))) continuous_const)

/-- The projection to the orbit space is a quotient covering map with the Artin group. -/
theorem isQuotientCoveringMap_coverProj : IsQuotientCoveringMap M.coverProj M.BraidGroup := by
  have hloc : ∀ a, IsOpenMap (M.coverProj ∘ M.sheet a) ∧ Continuous (M.coverProj ∘ M.sheet a) :=
    fun a => by
      rw [show M.coverProj ∘ M.sheet a = Quotient.mk _ ∘ fun p : M.chamberStar =>
        M.toComplement ⟨p.1, M.chamberStar_subset p.2⟩ from funext (M.coverProj_sheet a)]
      exact ⟨M.isOpenMap_orbitMap.comp M.isOpenEmbedding_toComplement.isOpenMap,
        continuous_quotient_mk'.comp M.isOpenEmbedding_toComplement.continuous⟩
  have hcont : Continuous M.coverProj := continuous_def.2 fun U hU =>
    M.isOpen_coverSpace_iff.2 fun a => hU.preimage (hloc a).2
  have hopen : IsOpenMap M.coverProj := fun U hU => by
    have h : M.coverProj '' U = ⋃ a, (M.coverProj ∘ M.sheet a) '' (M.sheet a ⁻¹' U) := by
      ext z
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Function.comp_apply]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e.deck, _, by rw [M.sheet_deck_base]; exact he, by rw [M.sheet_deck_base]⟩
      · rintro ⟨a, p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [h]
    exact isOpen_iUnion fun a => (hloc a).1 _ ((hU.preimage (M.continuous_sheet a)))
  have hsurj : Function.Surjective M.coverProj := by
    intro z
    induction z using Quotient.inductionOn with
    | _ v =>
      set q := (M.dualCoordsEquiv v.1.1, M.dualCoordsEquiv v.1.2)
      have hq : q ∈ M.arrangementComplementDual := (M.mem_complexArrangementComplement_iff _).1 v.2
      refine ⟨⟨1, ⟨_, M.pairAct_chamberOf_mem hq⟩⟩,
        (M.orbitMap_eq (M.chamberOf q)⁻¹ ?_ ?_).symm⟩ <;>
      simp [toComplement, pairAct, q, dualCoordsEquiv_symm_dual]
  refine
    { toIsQuotientMap := (IsOpenQuotientMap.mk hsurj hcont hopen).isQuotientMap
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    constructor
    · intro h
      obtain ⟨w, hw⟩ := Quotient.exact h
      obtain ⟨b₁, q₁, hq₁⟩ := e₁
      obtain ⟨b₂, q₂, hq₂⟩ := e₂
      simp only [toComplement, Prod.mk.injEq, ← dualCoordsEquiv_symm_dual,
        EmbeddingLike.apply_eq_iff_eq] at hw
      have hact : M.pairAct w q₁ = q₂ := Prod.ext hw.1 hw.2
      obtain rfl := M.eq_one_of_pairAct_mem hq₁ (hact ▸ hq₂)
      rw [pairAct_one] at hact
      subst hact
      exact ⟨b₁ * b₂⁻¹, congrArg (CoverSpace.mk · _) (inv_mul_cancel_right b₁ b₂)⟩
    · rintro ⟨g, rfl⟩
      rfl
  · intro e
    have hq : e.base.1 ∈ M.arrangementComplementDual :=
      M.chamberStar_subset (M.fundamentalPairs_subset e.base.2)
    have hsep : ∀ w : M.Group, ∃ G : Set ((B → ℝ) × (B → ℝ)), IsOpen G ∧ e.base.1 ∈ G ∧
        ∀ x ∈ G, M.pairAct w x ∈ G → w = 1 := by
      intro w
      by_cases hw : w = 1
      · exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => hw⟩
      obtain ⟨G, H, hG, hH, hpG, hpH, hGH⟩ :=
        t2_separation fun h => hw (M.eq_one_of_pairAct_eq hq h.symm)
      exact ⟨G ∩ M.pairAct w ⁻¹' H, hG.inter (hH.preimage (M.continuous_pairAct w)),
        ⟨hpG, hpH⟩, fun x hx hwx => absurd hwx.1 fun h => Set.disjoint_left.1 hGH h hx.2⟩
    choose G hG hGmem hGsep using hsep
    let U : Set M.chamberStar := Subtype.val ⁻¹' ⋂ w, G w
    have hU : IsOpen U := (isOpen_iInter_of_finite hG).preimage continuous_subtype_val
    refine ⟨M.sheet e.deck '' U, (M.isOpenMap_sheet _ U hU).mem_nhds
      ⟨⟨e.base.1, M.fundamentalPairs_subset e.base.2⟩, Set.mem_iInter.2 hGmem,
        M.sheet_deck_base e⟩, ?_⟩
    rintro g ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨p', hp', heq⟩⟩
    have heq' : M.sheet e.deck p' = M.sheet (g * e.deck) p := heq.trans (M.smul_sheet _ _ _)
    obtain ⟨h1, h2⟩ := M.sheet_eq_sheet_iff.1 heq'
    have hw := hGsep _ p.1 (Set.mem_iInter.1 hp _) (by rw [h1]; exact Set.mem_iInter.1 hp' _)
    rw [hw, one_mul] at h2
    exact mul_eq_right.1 (mul_right_cancel h2).symm

/-- A point `(x, y)` of the piece of `a` with `x_s > 0` lies in the piece of `a σ_s⁻¹`. -/
theorem exists_sheet_eq_of_pos {p : M.chamberStar} {s : B} (hs : 0 < p.1.1 s)
    (a : M.BraidGroup) : ∃ p', M.sheet (a * (M.braidGenerator s)⁻¹) p' = M.sheet a p := by
  have hmem : M.pairAct (M.simple s) p.1 ∈ M.chamberStar := by
    intro w t hd
    rw [← pairAct_mul]
    by_cases hd' : M.toCoxeterSystem.IsLeftDescent (w * M.simple s) t
    swap
    · exact p.2 _ t hd'
    have hnn := M.root_nonneg w t hd
    have hnp := M.root_nonpos (w * M.simple s) t hd'
    have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
    have hz : ∀ r, r ≠ s → M.root w t r = 0 := fun r hr => by
      have h := hnp r
      rw [M.root_mul, hinv, M.titsRepresentation_simple_apply', if_neg hr, sub_zero] at h
      exact le_antisymm h (hnn r)
    refine Or.inl ?_
    rw [pairAct_mul]
    change M.dualTitsRepresentation w (M.dualTitsRepresentation (M.simple s) p.1.1) t ≠ 0
    rw [M.dualTitsRepresentation_apply, Finset.sum_eq_single s (fun r _ hr => by simp [hz r hr])
      (by simp), M.dualTitsRepresentation_simple_apply', geometricCartanMatrix_self]
    refine mul_ne_zero (fun h0 => M.root_ne_zero w t (funext fun r => ?_)) (by linarith)
    by_cases hr : r = s
    · exact hr ▸ h0
    · exact hz r hr
  refine ⟨⟨_, hmem⟩, M.sheet_eq_sheet_iff.2 ?_⟩
  have hw : BraidGroup.toCoxeterGroup M ((a * (M.braidGenerator s)⁻¹)⁻¹ * a) = M.simple s := by
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right, BraidGroup.toCoxeterGroup_braidGenerator]
  rw [hw]
  refine ⟨rfl, ?_⟩
  have hd := (M.lexPos_iff_chamberOf (M.chamberStar_subset p.2) s).1 (Or.inl hs)
  have hl := M.toCoxeterSystem.not_isLeftDescent_iff.1 hd
  rw [M.toCoxeterSystem_simple] at hl
  rw [M.positiveLift_mul (by
    rw [← M.toCoxeterSystem_simple, M.toCoxeterSystem.length_simple, M.toCoxeterSystem_simple]
    omega), M.positiveLift_simple, ← mul_assoc, inv_mul_cancel_right]

end CoxeterMatrix
