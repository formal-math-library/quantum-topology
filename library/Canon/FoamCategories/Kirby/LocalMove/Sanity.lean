/-
Tests of the local moves of towers.
-/
import Canon.BarNatan.CobordismDegree.Sanity
import Canon.FoamCategories.Kirby.LocalMove
import Canon.Lemmas.FoamCategories.Kirby.Moves.CircleMoves
import Canon.Lemmas.FoamCategories.Kirby.Moves.MoveLifts
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.CircleDots

/-!
# Tests of local moves

* Straight strands are not zero, and there are no classes between them in different degrees.
* A cup and a cap have degree `1` and are not zero, the saddle of a crossing has degree `-1`.
* Between shifted straight strands the classes vanish unless the shift grows by an even number.
* A handle has the degree of a dot and is twice a dot; a dot on a straight strand is not zero, two
  dots on a strand are zero, and a dot slides through a crossing with a minus sign.
* The dot map is determined by its strand, place and towers, raises one shift by two and needs a
  strand to sit on.
* The associativity isomorphism of stacking is the natural rebracketing by isotopies.
* A chain map of a block gives exactly one local move, which depends on its homotopy class alone.
  Local moves respect identities and composites, a local move in a block is one of the tower, and
  moves of two blocks, one above the other, commute.
* A dot is a local move.  The second Reidemeister move inside a tower is one and an isomorphism.
* Not every map is a local move at a given stage.
-/

noncomputable section

namespace FoamCat.LocalMove.Sanity

open CategoryTheory CategoryTheory.Limits BarNatan

variable {k : Type} [CommRing k]

/-- Straight strands with a shift, as a stage. -/
abbrev straightStage (a q : ℤ) : TowerStage := (a, q, [])

/-- The endomorphisms of straight strands in one degree are those of the smoothing, so they are
not zero. -/
theorem straight_ne_zero [Nontrivial k] (n : ℕ) (a q : ℤ) :
    ¬ IsZero (towerObj k n [straightStage a q] rfl) := fun h => by
  refine id_shiftedDotted_ne_zero
    (ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q)
    ((map_oneSummandHom_bijective a).1 ?_)
  exact h.eq_of_src _ _

/-- The classes between straight strands in different degrees vanish. -/
theorem straight_hom_eq_zero (n : ℕ) {a a' : ℤ} (ha : a ≠ a') (q q' : ℤ)
    (f : towerObj k n [straightStage a q] rfl ⟶ towerObj k n [straightStage a' q'] rfl) : f = 0 :=
  eq_zero_of_oneSummand ha f

/-- **Degree zero between shifted straight strands**: the classes vanish unless the shift grows
by an even number. -/
theorem straight_hom_eq_zero_shift (n : ℕ) (a q q' : ℤ) (h : Odd (q' - q) ∨ q' < q)
    (f : towerObj k n [straightStage a q] rfl ⟶ towerObj k n [straightStage a q'] rfl) : f = 0 := by
  obtain ⟨g, rfl⟩ := (map_oneSummandHom_bijective
    (P := ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q)
    (P' := ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q') a).2 f
  have : IsEmpty (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)).Loop :=
    Fintype.card_eq_zero_iff.1 (Smoothing.loopCount_ofDiagram _)
  have hg : g = 0 := eq_zero_of_deg_bareDisks_sub _ _ (fun d e => by
    have hb : (bareDisks (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
        (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))).deg = 0 := by
      have h1 := two_mul_arcCircles_of_pair_eq
        (O := Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
        (O' := Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) rfl
      have h2 := two_mul_card_even (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
      rw [deg_bareDisks, Fintype.card_eq_zero]
      omega
    have e' : (0 : ℤ) - 2 * d = q - q' := hb ▸ e
    rcases h with ⟨c, hc⟩ | h <;> omega) g
  rw [hg]
  exact (congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)).trans
    (Functor.map_zero _ _ _)

/-- **The dot on a strand of straight strands is a dot map**, from the shift `q` to `q + 2`. -/
theorem isDotMap_strandDot (n p : ℕ) (hp : p < n) (a q : ℤ) :
    IsDotMap (k := k) p 0 [straightStage a q] [straightStage a (q + 2)] (b := n) rfl rfl
      ((HomotopyCategory.quotient _ _).map (oneSummandHom a (strandDot k n ⟨p, hp⟩ q))) :=
  ⟨[], [], a, q, hp, rfl, rfl, rfl, rfl, rfl,
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- **A dot may sit inside a tower**, on a strand that a cup below has made: no strand enters
at the bottom. -/
theorem exists_isDotMap_inner :
    ∃ f, IsDotMap (k := k) 1 1 [((0 : ℤ), (0 : ℤ), [.cup 0]), straightStage 0 0, straightStage 0 0]
      [((0 : ℤ), (0 : ℤ), [.cup 0]), straightStage 0 2, straightStage 0 0]
      (n := 0) (b := 2) rfl rfl f :=
  ⟨_, [((0 : ℤ), (0 : ℤ), [.cup 0])], [straightStage 0 0], 0, 0, Nat.one_lt_two, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- A handle on straight strands has the degree of a dot, `-2`. -/
theorem deg_addHandle_id {n : ℕ} (O : Smoothing n) (x : Port O O) :
    ((DottedCobordism.id O).addHandle x).deg = -2 := by
  rw [← deg_id_addDots O x, DottedCobordism.deg_eq_degree, DottedCobordism.deg_eq_degree]
  simp [DottedCobordism.degree, DottedCobordism.weigh, DottedCobordism.addHandle,
    DottedCobordism.addDots, add_assoc, add_comm, add_left_comm]

/-- **Twice the dot on a strand is a handle on its curtain.** -/
theorem strandDot_hom_add_self (n : ℕ) (p : Fin n) (q : ℤ) :
    (strandDot k n p q).hom + (strandDot k n p q).hom = Cob3Dotl.homMk k
      ((DottedCobordism.id (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))).addHandle
        (Sum.inl (Fin.castAdd n p))) :=
  ((Cob3Dotl.homMk_addHandle k _ _).trans (two_smul k _)).symm

/-- A dot map is determined by its strand, its place and the towers. -/
theorem isDotMap_unique {n b p pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f f' : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (h : IsDotMap p pos S S' hS hS' f) (h' : IsDotMap p pos S S' hS hS' f') : f = f' := by
  obtain ⟨pre, post, a, q, hp, rfl, eS', h₁, h₂, hpre, rfl⟩ := h
  obtain ⟨pre', post', a', q', hp', eS, eS'', h₁', h₂', hpre', rfl⟩ := h'
  obtain ⟨rfl, e⟩ := List.append_inj eS (hpre.trans hpre'.symm)
  simp only [List.cons.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := e
  rfl

/-- A dot map raises one quantum shift by two and changes nothing else. -/
theorem isDotMap_shifts {n b p pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (h : IsDotMap p pos S S' hS hS' f) :
    ∃ a q : ℤ, S[pos]? = some (a, q, []) ∧ S' = S.set pos (a, q + 2, []) := by
  obtain ⟨pre, post, a, q, -, rfl, rfl, -, -, rfl, -⟩ := h
  refine ⟨a, q, by simp, ?_⟩
  rw [List.set_append_right pre.length (a, q + 2, []) le_rfl, Nat.sub_self]
  rfl

/-- So there is no dot map from a tower to itself. -/
theorem not_isDotMap_self {n b p pos : ℕ} {S : List TowerStage} {hS : towerAfter n S = b}
    (f : towerObj k n S hS ⟶ towerObj k n S hS) : ¬ IsDotMap p pos S S hS hS f := fun h => by
  obtain ⟨a, q, h1, h2⟩ := isDotMap_shifts h
  have h3 := congrArg (fun L : List TowerStage => L[pos]?) h2
  simp only [List.getElem?_set_self', h1] at h3
  simp at h3

/-- A dot needs a strand to sit on. -/
theorem not_isDotMap_outside {n b p : ℕ} (hp : n ≤ p) {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    (f : towerObj k n S hS ⟶ towerObj k n S' hS') : ¬ IsDotMap p 0 S S' hS hS' f := by
  rintro ⟨pre, post, a, q, hp', -, -, -, -, hpre, -⟩
  obtain rfl := List.length_eq_zero_iff.1 hpre
  exact absurd hp' (not_lt.2 hp)

/-- **Two dots on one strand vanish.** -/
theorem isDotMap_sq {n b p pos : ℕ} {S S' S'' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {hS'' : towerAfter n S'' = b}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} {f' : towerObj k n S' hS' ⟶ towerObj k n S'' hS''}
    (h : IsDotMap p pos S S' hS hS' f) (h' : IsDotMap p pos S' S'' hS' hS'' f') : f ≫ f' = 0 :=
  (IsDotMap.isPointDot h).comp_self (IsDotMap.isPointDot h')

/-- **The dot on a straight strand is not zero.** -/
theorem strandDot_ne_zero [Nontrivial k] (n : ℕ) (p : Fin n) (a q : ℤ) :
    (HomotopyCategory.quotient (Mat_ (ShiftedDotted k (n + n))) (ComplexShape.up ℤ)).map
      (oneSummandHom a (strandDot k n p q)) ≠ 0 := by
  intro h
  have hz : toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) a (0 :
      ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q ⟶
        ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) (q + 2))) = 0 :=
    (congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)).trans
      (Functor.map_zero _ _ _)
  have h0 : strandDot k n p q = 0 := (map_oneSummandHom_bijective a).1 (h.trans hz.symm)
  have h1 : Cob3Dotl.homMk k (dotAt (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
      (Sum.inl (Fin.castAdd n p))) = 0 := congrArg InducedWideCategory.Hom.hom h0
  have : IsEmpty (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)).Loop :=
    Fintype.card_eq_zero_iff.1 (Smoothing.loopCount_ofDiagram _)
  rw [← disksDotAt_self] at h1
  refine one_ne_zero (smul_homMk_disks_eq_zero _ _ k ?_ (r := (1 : k))
    (((one_smul k _).trans h1)))
  intro y
  split_ifs <;> omega

/-- So a dot map of straight strands is not zero. -/
theorem isDotMap_ne_zero [Nontrivial k] {n p : ℕ} (hp : p < n) (a q : ℤ)
    {f : towerObj k n [straightStage a q] rfl ⟶ towerObj k n [straightStage a (q + 2)] rfl}
    (h : IsDotMap (b := n) p 0 [straightStage a q] [straightStage a (q + 2)] rfl rfl f) : f ≠ 0 :=
  fun e => strandDot_ne_zero (k := k) n ⟨p, hp⟩ a q
    ((isDotMap_unique h (isDotMap_strandDot n p hp a q)).symm.trans e)

/-- **A dot slides along its strand through a crossing, changing sign**: at the bottom `i` it is
minus the dot at the other end of the strand, the top `i + 1`. -/
theorem dot_slides_cross {n i : ℕ} (hi : i + 1 < n) (o : Bool) (a q : ℤ) :
    toHtpy.map (movedDot (pieceComplex k n (.cross i o))
        (boundaryEquiv n n (Sum.inl ⟨i, Nat.lt_of_succ_lt hi⟩)) a q) =
      (-1 : ℤ) • toHtpy.map (movedDot (pieceComplex k n (.cross i o))
        (boundaryEquiv n n (Sum.inr ⟨i + 1, hi⟩)) a q) :=
  dotSlides_cross k o hi a q

/-- **The dot map is the dot at both ends of its strand.** -/
theorem isDotMap_both_ends {n b p pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (h : IsDotMap p pos S S' hS hS' f) :
    IsPointDot (k := k) pos (Sum.inl p) f ∧ IsPointDot (k := k) pos (Sum.inr p) f := by
  have h' := h
  obtain ⟨pre, post, a, q, hp, eS, -, -, -, hl, -⟩ := h'
  exact ⟨IsDotMap.isPointDot h, (IsPointDot.of_strand (w := []) (h := a) (q := q) eS hl trivial hp
    rfl).1 (IsDotMap.isPointDot h)⟩

/-- **The degrees of the elementary cobordisms are those of the source**: a cap and a cup have
degree `1` and are nonzero classes from the empty smoothing shifted by `q + 1` to a circle shifted
by `q` and on to the empty smoothing shifted by `q - 1`; the saddle of a crossing has degree `-1`
and goes from the shift `q` to the shift `q + 1`. -/
theorem elementary_degrees [Nontrivial k] (q : ℤ) :
    ((DottedCobordism.cup 0).deg = 1 ∧ (DottedCobordism.cap 0).deg = 1) ∧
    ((tangleClass k 0).map (oneSummandHom 0 (ShiftedDotted.circleSummands (R := k) q).inr) ≠ 0 ∧
      (tangleClass k 0).map (oneSummandHom 0 (ShiftedDotted.circleSummands (R := k) q).fst) ≠ 0) ∧
    ∀ (o : Bool), ∃ C : Cobordism (crossingObj k 0 Nat.one_lt_two o false q).smoothing
        (crossingObj k 0 Nat.one_lt_two o true (q + 1)).smoothing,
      (crossingEdge k 0 Nat.one_lt_two o q).hom =
          Cob3Dotl.homMk k (DottedCobordism.ofCobordism C) ∧ C.deg = -1 ∧
        (crossingObj k 0 Nat.one_lt_two o false q).shift = q ∧
        (crossingObj k 0 Nat.one_lt_two o true (q + 1)).shift = q + 1 := by
  have zero : ∀ {X Y : ShiftedDotted k 0} (f : X ⟶ Y),
      (tangleClass k 0).map (oneSummandHom 0 f) = 0 → f = 0 := fun {X Y} f h => by
    refine (map_oneSummandHom_bijective 0).1 (h.trans ?_)
    exact ((congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)).trans
      (Functor.map_zero _ _ _)).symm
  refine ⟨⟨DottedCobordism.deg_cup_zero, DottedCobordism.deg_cap_zero⟩, ⟨fun h => ?_, fun h => ?_⟩,
    fun o => ?_⟩
  · have e := (ShiftedDotted.circleSummands (R := k) q).inr_snd
    rw [zero _ h, zero_comp] at e
    exact id_shiftedDotted_ne_zero _ e.symm
  · have e := (ShiftedDotted.circleSummands (R := k) q).inl_fst
    rw [zero _ h, comp_zero] at e
    exact id_shiftedDotted_ne_zero _ e.symm
  · obtain ⟨C, hC, -, hd, -⟩ := ShiftedDotted.isSaddleHom_crossingEdge (R := k) 0 Nat.one_lt_two o q
    exact ⟨C, hC, (CobordismDegreeSanity.deg_eq_degree C).trans hd, shift_crossingObj _ _ _ _ _,
      shift_crossingObj _ _ _ _ _⟩

/-- **The associativity isomorphism of stacking** is the natural rebracketing by isotopies. -/
theorem stackAssociator_eq_symm {a b c d : ℕ} (P : TangleKom k (c + d)) (Q : TangleKom k (b + c))
    (R : TangleKom k (a + b)) :
    stackAssociator k a b c d P Q R = (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 R.2).symm :=
  eq_stackComplexAssocIso_symm (existsUnique_rebracketing k).choose_spec.1.1
    (existsUnique_rebracketing k).choose_spec.1.2 P Q R

section Move

variable {n b : ℕ} {pre post : List TowerStage} {s s' s'' : TowerStage} {B B' B'' : List TowerStage}
  {q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B)}
  {S S' S'' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {hS'' : towerAfter n S'' = b}

/-- A local move is a lift, whatever the name of the number of strands above the block. -/
theorem isLift_of_isLocalMove {c : ℕ} {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (h : IsLocalMove pre post Ψ f)
    (hB : towerAfter (towerAfter n pre) (s :: B) = c)
    (hB' : towerAfter (towerAfter n pre) (s' :: B') = c) :
    IsLift pre.length (blockClass hB hB' q Ψ) f := by
  subst hB
  exact h.isLift

/-- A lift is a local move. -/
theorem isLocalMove_of_isLift {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (eS : S = pre ++ (s :: B ++ post))
    {c : ℕ} (hB : towerAfter (towerAfter n pre) (s :: B) = c)
    (hB' : towerAfter (towerAfter n pre) (s' :: B') = c)
    (h : IsLift pre.length (blockClass hB hB' q Ψ) f) : IsLocalMove pre post Ψ f := by
  subst hB
  obtain ⟨pre', post', hpre, hpost, eS', eT, hl, hf⟩ := h
  obtain ⟨rfl, rfl⟩ := cut_unique (eS.symm.trans eS') hl.symm
  exact isLocalMove_iff.2 ⟨hpost, eS, eT, hf⟩

/-- **Homotopic maps of the block give one map of the tower.** -/
theorem eq_of_homotopy {Ψ Ψ' : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {f f' : towerObj k n S hS ⟶ towerObj k n S' hS'} (h : IsLocalMove pre post Ψ f)
    (h' : IsLocalMove pre post Ψ' f') (H : Homotopy Ψ Ψ') : f = f' := by
  have e : blockClass (k := k) rfl q q Ψ = blockClass rfl q q Ψ' := by
    rw [blockClass_rfl, blockClass_rfl]
    exact HomotopyCategory.eq_of_homotopy _ _ H
  exact h.isLift.eq (e ▸ h'.isLift)

/-- **The identity of a block gives the identity.** -/
theorem isLocalMove_id (hS : towerAfter n (pre ++ (s :: B ++ post)) = b) :
    IsLocalMove pre post (s := s) (s' := s) (B := B) (B' := B) (q := rfl) (𝟙 _)
      (𝟙 (towerObj k n (pre ++ (s :: B ++ post)) hS)) := by
  have h : towerAfter (towerAfter (towerAfter n pre) (s :: B)) post = b := by
    rw [← towerAfter_append, ← towerAfter_append, hS]
  refine isLocalMove_of_isLift (q := rfl) rfl rfl rfl ?_
  have e : blockClass (k := k) rfl rfl rfl (𝟙 (towerComplex k (towerAfter n pre) (s :: B)).1) =
      𝟙 _ := (blockClass_rfl rfl _).trans (CategoryTheory.Functor.map_id _ _)
  rw [e]
  exact IsLift.id_lift rfl rfl h

/-- **Local moves of one block compose.** -/
theorem isLocalMove_comp {q' : towerAfter (towerAfter n pre) (s'' :: B'') =
      towerAfter (towerAfter n pre) (s' :: B')}
    {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {Ψ' : (towerComplex k (towerAfter n pre) (s' :: B')).1 ⟶
      (castTop q' (towerComplex k (towerAfter n pre) (s'' :: B''))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} {f' : towerObj k n S' hS' ⟶ towerObj k n S'' hS''}
    (h : IsLocalMove pre post Ψ f) (h' : IsLocalMove pre post Ψ' f') :
    IsLocalMove pre post (q := q'.trans q) (Ψ ≫ castTopMap q (q'.trans q) q' Ψ') (f ≫ f') := by
  obtain ⟨-, eS, -, -⟩ := isLocalMove_iff.1 h
  refine isLocalMove_of_isLift eS rfl (q'.trans q) ?_
  have e : blockClass rfl (q'.trans q) (q'.trans q) (Ψ ≫ castTopMap q (q'.trans q) q' Ψ') =
      blockClass rfl q q Ψ ≫ blockClass q (q'.trans q) q' Ψ' := by
    rw [blockClass_rfl, blockClass_rfl]
    exact toHtpy.map_comp _ _
  rw [e]
  exact h.isLift.comp (isLift_of_isLocalMove h' q (q'.trans q))

/-- **A local move at the bottom of a block is one of the tower.** -/
theorem isLocalMove_trans_bottom {post' : List TowerStage} {t t' : TowerStage}
    {D D' : List TowerStage} {q' : towerAfter (towerAfter n pre) (t' :: D') =
      towerAfter (towerAfter n pre) (t :: D)}
    {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {Φ : (towerComplex k (towerAfter n pre) (t :: D)).1 ⟶
      (castTop q' (towerComplex k (towerAfter n pre) (t' :: D'))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (h : IsLocalMove pre post Ψ f)
    (hΨ : IsLocalMove [] post' (S := s :: B) (S' := s' :: B') (hS := rfl) (hS' := q) Φ
      ((tangleClass k _).map Ψ)) : IsLocalMove pre (post' ++ post) Φ f := by
  obtain ⟨-, eS, -, -⟩ := isLocalMove_iff.1 h
  obtain ⟨-, eB, -, -⟩ := isLocalMove_iff.1 hΨ
  have h₁ : IsLift pre.length (toHtpy.map Ψ : towerArrow k (towerAfter n pre) (s :: B) rfl ⟶
      towerArrow k (towerAfter n pre) (s' :: B') q) f := blockClass_rfl q Ψ ▸ h.isLift
  refine isLocalMove_of_isLift ?_ rfl q' (h₁.trans hΨ.isLift)
  rw [eS, eB]
  simp

/-- **A local move in the lowest stages is one of the tower.** -/
theorem isLocalMove_trans_top {pre' post' : List TowerStage} {t t' : TowerStage}
    {D D' : List TowerStage} {r : towerAfter n (s' :: B') = towerAfter n (s :: B)}
    {q' : towerAfter (towerAfter n pre') (t' :: D') = towerAfter (towerAfter n pre') (t :: D)}
    {Ψ : (towerComplex k n (s :: B)).1 ⟶ (castTop r (towerComplex k n (s' :: B'))).1}
    {Φ : (towerComplex k (towerAfter n pre') (t :: D)).1 ⟶
      (castTop q' (towerComplex k (towerAfter n pre') (t' :: D'))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (h : IsLocalMove [] post (q := r) Ψ f)
    (hΨ : IsLocalMove pre' post' (S := s :: B) (S' := s' :: B') (hS := rfl) (hS' := r) Φ
      ((tangleClass k _).map Ψ)) : IsLocalMove pre' (post' ++ post) Φ f := by
  obtain ⟨-, eS, -, -⟩ := isLocalMove_iff.1 h
  obtain ⟨-, eB, -, -⟩ := isLocalMove_iff.1 hΨ
  have h₁ : IsLift 0 (toHtpy.map Ψ : towerArrow k n (s :: B) rfl ⟶ towerArrow k n (s' :: B') r) f :=
    blockClass_rfl r Ψ ▸ h.isLift
  have h₂ := h₁.trans hΨ.isLift
  rw [Nat.zero_add] at h₂
  refine isLocalMove_of_isLift ?_ rfl q' h₂
  rw [eS, eB]
  simp

/-- **Maps of two blocks, one above the other, commute.** -/
theorem isLocalMove_comm {mid : List TowerStage} {t : TowerStage} {D : List TowerStage}
    {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (towerComplex k (towerAfter n pre) (s :: B)).1}
    {Φ : (towerComplex k (towerAfter n (pre ++ (s :: B ++ mid))) (t :: D)).1 ⟶
      (towerComplex k (towerAfter n (pre ++ (s :: B ++ mid))) (t :: D)).1}
    {f g : towerObj k n S hS ⟶ towerObj k n S hS}
    (hf : IsLocalMove pre (mid ++ (t :: D ++ post)) (q := rfl) Ψ f)
    (hg : IsLocalMove (pre ++ (s :: B ++ mid)) post (q := rfl) Φ g) : f ≫ g = g ≫ f :=
  hf.isLift.comm hg.isLift hg.isLift hf.isLift rfl (by simp)

/-- **A chain map of a block gives exactly one map of the tower around it.** -/
theorem existsUnique_isLocalMove (Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1)
    (hS : towerAfter n (pre ++ (s :: B ++ post)) = b)
    (hS' : towerAfter n (pre ++ (s' :: B' ++ post)) = b) :
    ∃! f : towerObj k n _ hS ⟶ towerObj k n _ hS', IsLocalMove pre post Ψ f := by
  have h : towerAfter (towerAfter (towerAfter n pre) (s :: B)) post = b := by
    rw [← towerAfter_append, ← towerAfter_append, hS]
  exact ⟨_, isLocalMove_iff.2 ⟨h, rfl, rfl, rfl⟩, fun f hf => by
    obtain ⟨-, -, -, rfl⟩ := isLocalMove_iff.1 hf
    rfl⟩

/-- **A homotopy equivalence of a block gives an isomorphism.** -/
theorem isIso_of_homotopyEquiv (Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) (s :: B)).1
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1)
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (h : IsLocalMove pre post Ψ.hom f) : IsIso f := by
  let i : towerArrow k (towerAfter n pre) (s :: B) rfl ≅
      towerArrow k (towerAfter n pre) (s' :: B') q :=
    tangleKomIso (HomotopyCategory.isoOfHomotopyEquiv Ψ)
  have : IsIso (blockClass rfl q q Ψ.hom) := by
    rw [blockClass_rfl]
    exact i.isIso_hom
  obtain ⟨g, h₁, h₂⟩ := h.isLift.isIso.out
  exact ⟨g, h₁, h₂⟩

end Move

/-- **The map of a dot is the local move of the dot** on the strands of one stage. -/
theorem isDotMap_iff_isLocalMove {n b p pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerObj k n S hS ⟶ towerObj k n S' hS'} :
    IsDotMap p pos S S' hS hS' f ↔ ∃ (pre post : List TowerStage) (a q : ℤ)
      (hp : p < towerAfter n pre), pre.length = pos ∧
        IsLocalMove pre post (s := (a, q, [])) (s' := (a, q + 2, [])) (B := []) (B' := [])
          (q := rfl) (oneSummandHom a (strandDot k (towerAfter n pre) ⟨p, hp⟩ q)) f := by
  constructor
  · intro h
    obtain ⟨pre, post, a, q, hp, eS, eS', hpost, -, -, hl, -⟩ := h.eq_extend
    obtain ⟨hp', hf⟩ := h.isLift_strandsDot (pre := pre) (post := post) eS hl rfl
    subst hl
    exact ⟨pre, post, a, q, hp, rfl, isLocalMove_of_isLift eS rfl rfl hf⟩
  · rintro ⟨pre, post, a, q, hp, hl, h⟩
    obtain ⟨hpost, eS, eS', -⟩ := isLocalMove_iff.1 h
    have e : towerAfter (towerAfter n pre) ((a, q + 2, []) :: post) =
        towerAfter (towerAfter n pre) ((a, q, []) :: post) :=
      (towerAfter_append _ [(a, q + 2, [])] post).trans (towerAfter_append _ [(a, q, [])] post).symm
    obtain ⟨f', hf'⟩ : ∃ f', IsDotMap (k := k) p pos S S' hS hS' f' :=
      ⟨_, pre, post, a, q, hp, eS, eS', e, by rw [towerAfter_append, e, ← towerAfter_append], hl,
        rfl⟩
    obtain ⟨hp', h'⟩ := hf'.isLift_strandsDot (pre := pre) (post := post) eS hl rfl
    subst hl
    rwa [h.isLift.eq h']

/-- The endomorphisms of straight strands are the scalars. -/
theorem exists_eq_smul_id_straight [Nontrivial k] (n : ℕ) (a q : ℤ)
    (f : towerArrow k n [(a, q, [])] rfl ⟶ towerArrow k n [(a, q, [])] rfl) :
    (∃ c : k, f = c • 𝟙 _) ∧
      ∀ c : k, c • 𝟙 (towerArrow k n [(a, q, [])] rfl) = 0 → c = 0 := by
  have hs : HasSmoothing k n [] (TemperleyLiebB.Diagram.id n) 0 := HasSmoothing.nil n
  have ht : IsTopPair (planarObj k (isPlanarWord_nil n) q) (planarObj k (isPlanarWord_nil n) q) :=
    isTopPair_planarObj hs hs (isApart_birth _ 0 0) (by simp)
  have e := topClass_self a hs ht
  refine ⟨?_, fun c hc => eq_zero_of_smul_topClass a ht (e ▸ hc)⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_topClass a ht f
  exact ⟨c, e ▸ hc⟩

/-- If the projection onto one of two summands without maps between them is a scalar, then the
summand is zero. -/
theorem id_eq_zero_of_scalar {C : Type*} [Category C] [Preadditive C] [Linear k C] {X Y Z : C}
    {f : X ⟶ Z} {r : Z ⟶ X} (h : f ≫ r = 𝟙 X) {f' : Y ⟶ Z} {r' : Z ⟶ Y} (h' : f' ≫ r' = 𝟙 Y)
    (h0 : f ≫ r' = 0) (hY : ∀ c : k, c • 𝟙 Y = 0 → c = 0) {c : k} (hc : r ≫ f = c • 𝟙 Z) :
    𝟙 X = 0 := by
  obtain rfl : c = 0 := hY c (by
    rw [← h', ← Linear.smul_comp, ← Category.comp_id f', ← Linear.comp_smul, ← hc]
    simp [h0])
  calc 𝟙 X = (f ≫ r) ≫ f ≫ r := by rw [h, Category.id_comp]
    _ = f ≫ (r ≫ f) ≫ r := by simp only [Category.assoc]
    _ = 0 := by rw [hc]; simp

/-- **Not every map is local.**  At a stage without strands a move multiplies by a scalar, so the
map onto one of the two copies of the empty diagram in a circle is no move there. -/
theorem exists_not_isLocalMove [Nontrivial k] :
    ∃ f : towerObj k 0 [(0, 0, []), (0, -1, [.cup 0, .cap 0])] rfl ⟶
        towerObj k 0 [(0, 0, []), (0, -1, [.cup 0, .cap 0])] rfl,
      ∀ Ψ : (towerComplex k 0 [(0, 0, [])]).1 ⟶ (towerComplex k 0 [(0, 0, [])]).1,
        ¬ IsLocalMove (n := 0) [] [(0, -1, [.cup 0, .cap 0])] (q := rfl) Ψ f := by
  have key : ∀ q : ℤ, q = 0 ∨ q = -2 → ∃ (f : towerArrow k 0 [(0, q, [])] rfl ⟶
      towerArrow k 0 [(0, 0, []), (0, -1, [.cup 0, .cap 0])] rfl)
      (r : towerArrow k 0 [(0, 0, []), (0, -1, [.cup 0, .cap 0])] rfl ⟶
        towerArrow k 0 [(0, q, [])] rfl), f ≫ r = 𝟙 _ := fun q hq =>
    exists_retraction_circles (C := []) le_rfl
      (CirclesIn.insert (v := []) (x := []) (j := 0) CirclesIn.refl le_rfl)
      (S := [(0, q, [])]) (S' := [(0, 0, []), (0, -1, [.cup 0, .cap 0])])
      (.of_wordMove (.of_eq (by simp [stagesWord, TowerStage.word])))
      (.of_wordMove (.of_eq (by simp [stagesWord, TowerStage.word]))) rfl rfl
      (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift,
        PlanarPiece.crossings, wordCrossings])
      (by rcases hq with rfl | rfl <;>
        simp [stagesQShift, stagesHShift, TowerStage.qShift, TowerStage.hShift])
  obtain ⟨f₀, r₀, h₀⟩ := key 0 (Or.inl rfl)
  obtain ⟨f₂, r₂, h₂⟩ := key (-2) (Or.inr rfl)
  refine ⟨r₀ ≫ f₀, fun Ψ h => ?_⟩
  obtain ⟨c, hc⟩ := (exists_eq_smul_id_straight 0 0 0 (blockClass rfl rfl rfl Ψ)).1
  have hF : r₀ ≫ f₀ = c • 𝟙 _ :=
    h.isLift.eq (hc ▸ (IsLift.id_lift (pre := []) rfl rfl rfl).smul c)
  have h0 : f₀ ≫ r₂ = 0 :=
    straight_hom_eq_zero_shift 0 0 0 (-2) (Or.inr (by norm_num)) (f₀ ≫ r₂)
  refine one_ne_zero ((exists_eq_smul_id_straight (k := k) 0 0 0 0).2 1 ?_)
  rw [one_smul]
  exact id_eq_zero_of_scalar h₀ h₂ h0 (exists_eq_smul_id_straight 0 0 (-2) 0).2 hF

/-- **The second Reidemeister move in the middle of a tower is a local move**, and an
isomorphism. -/
theorem exists_isLocalMove_reidemeister {n b i : ℕ} (o : Bool) {pre post : List TowerStage}
    (hi : i + 1 < towerAfter n pre)
    (hS : towerAfter n (pre ++ (0, 0, [.cross i o, .cross i (!o)]) :: post) = b)
    (hS' : towerAfter n (pre ++ (1, 1, []) :: post) = b) :
    ∃ (Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) [(0, 0, [.cross i o, .cross i (!o)])]).1
        (towerComplex k (towerAfter n pre) [(1, 1, [])]).1)
      (f : towerObj k n _ hS ≅ towerObj k n _ hS'),
      IsLocalMove pre post (s := (0, 0, [.cross i o, .cross i (!o)])) (s' := (1, 1, [])) (B := [])
        (B' := []) (q := rfl) Ψ.hom f.hom := by
  obtain ⟨e⟩ := nonempty_iso_stages (k := k) (n := towerAfter n pre) (c := towerAfter n pre)
    (S := [(0, 0, [.cross i o, .cross i (!o)])]) (S' := [(1, 1, [])])
    (by simpa [stagesWord, TowerStage.word] using IsotopyMove.r2 o hi) rfl rfl
    (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift, PlanarPiece.crossings])
    (by simp [stagesQShift, stagesHShift, TowerStage.qShift, TowerStage.hShift])
  let Ψ := HomotopyCategory.homotopyEquivOfIso e
  obtain ⟨f, hf, -⟩ := existsUnique_isLocalMove (k := k) (B := []) (B' := []) (q := rfl)
    (s := (0, 0, [.cross i o, .cross i (!o)])) (s' := (1, 1, [])) (post := post) Ψ.hom hS hS'
  have := isIso_of_homotopyEquiv (s := (0, 0, [.cross i o, .cross i (!o)])) (s' := (1, 1, []))
    (B := []) (B' := []) (q := rfl) Ψ hf
  exact ⟨Ψ, asIso f, hf⟩

end FoamCat.LocalMove.Sanity

end
