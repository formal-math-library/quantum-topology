import Canon.Lemmas.Coxeter.ArtinKPiOne.Amalgam
import Canon.Lemmas.Coxeter.ArtinKPiOne.FCType
import Canon.Lemmas.Coxeter.ArtinKPiOne.ParabolicInjective
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Triangle
import Canon.Lemmas.FundamentalGroup.OpenCover

/-!
# The covering space is simply connected

For every Coxeter matrix the covering space over the interior of the Tits cone is covered by its
pieces over finite parabolic subgroups, which are simply connected.  Chosen paths along the
generators fit together to paths from one chamber point to all the others, since both sides of a
braid relation run in one piece; hence every path is homotopic to the standard one.

* `SimplyConnectedSpace.of_cover_of_paths`: simple connectedness from standard paths.
* `CoxeterMatrix.tubeCosetPiece`: the pieces.
* `CoxeterMatrix.simplyConnectedSpace_tubeCover`: the covering space is simply connected.
-/

open Set Topology unitInterval

namespace SimplyConnectedSpace

/-- A space is simply connected when every path inside a member of an open cover is homotopic to
the standard one through a base point. -/
theorem of_cover_of_paths {X : Type*} [TopologicalSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {w : X} (η : ∀ x, Path w x)
    (hη : ∀ (i : ι) (x y : X) (p : Path x y), (∀ t, p t ∈ U i) →
      p.Homotopic ((η x).symm.trans (η y))) : SimplyConnectedSpace X := by
  have key : ∀ {a b : X} (γ : Path a b),
      (γ.subpath 0 1).Homotopic ((η (γ 0)).symm.trans (η (γ 1))) := by
    intro a b γ
    obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hU i).preimage γ.continuous)
      (fun s _ => mem_iUnion.2 (hcov (γ s)))
    suffices h : ∀ m, (γ.subpath 0 (t m)).Homotopic ((η (γ 0)).symm.trans (η (γ (t m)))) by
      have h' := h n
      rwa [hn n le_rfl] at h'
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact (Path.Homotopic.symm_trans (η (γ 0))).symm
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      have hstep := hη i _ _ (γ.subpath (t m) (t (m + 1))) fun s => by
        have hs := mem_range_self (f := γ.subpath (t m) (t (m + 1))) s
        rw [Path.range_subpath_of_le _ _ _ (htm m.le_succ)] at hs
        obtain ⟨u, hu, hu'⟩ := hs
        rw [← hu']
        exact hi hu
      have h1 : ((γ.subpath 0 (t m)).trans (γ.subpath (t m) (t (m + 1)))).Homotopic
          (γ.subpath 0 (t (m + 1))) := ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩
      refine h1.symm.trans ((ih.hcomp hstep).trans ?_)
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (η (γ (t m)))),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨⟨⟨w⟩, fun x y => ⟨(η x).symm.trans (η y)⟩⟩, fun {x y} p q => ?_⟩
  have canon : ∀ γ : Path x y, γ.Homotopic ((η x).symm.trans (η y)) := by
    intro γ
    have h := key γ
    rw [Path.subpath_zero_one] at h
    have gen : ∀ (a b : X) (ha : a = x) (hb : b = y),
        (γ.cast ha hb).Homotopic ((η a).symm.trans (η b)) →
        γ.Homotopic ((η x).symm.trans (η y)) := by
      intro a b ha hb
      subst ha hb
      simp
    exact gen _ _ γ.source γ.target h
  exact (canon p).trans (canon q).symm

end SimplyConnectedSpace

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {a b c : X} {S T : Set X}

/-- The class has a path inside the set. -/
def IsInside (S : Set X) (q : Path.Homotopic.Quotient a b) : Prop :=
  ∃ p : Path a b, (∀ t, p t ∈ S) ∧ mk p = q

/-- Classes inside a set compose. -/
theorem IsInside.trans {q : Path.Homotopic.Quotient a b} {q' : Path.Homotopic.Quotient b c}
    (h : q.IsInside S) (h' : q'.IsInside S) : (q.trans q').IsInside S := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'
  refine ⟨p.trans p', fun t => ?_, mk_trans p p'⟩
  have ht := mem_range_self (f := p.trans p') t
  rw [Path.trans_range] at ht
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
  · exact hp s
  · exact hp' s

/-- The inverse of a class inside a set is inside. -/
theorem IsInside.symm {q : Path.Homotopic.Quotient a b} (h : q.IsInside S) :
    q.symm.IsInside S := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p.symm, fun t => hp _, mk_symm p⟩

/-- A class inside a set is inside every larger one. -/
theorem IsInside.mono {q : Path.Homotopic.Quotient a b} (h : q.IsInside S) (hST : S ⊆ T) :
    q.IsInside T :=
  h.imp fun _ h => ⟨fun t => hST (h.1 t), h.2⟩

/-- The constant class of a point of the set is inside. -/
theorem isInside_refl (ha : a ∈ S) : (refl a).IsInside S :=
  ⟨Path.refl a, fun _ => ha, mk_refl a⟩

/-- Inside a simply connected set a class is determined by its ends. -/
theorem IsInside.eq_of_isSimplyConnected {q q' : Path.Homotopic.Quotient a b} (h : q.IsInside S)
    (hS : IsSimplyConnected S) (h' : q'.IsInside S) : q = q' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'
  exact eq.2 (Path.Homotopic.of_forall_mem_of_isSimplyConnected hS p p' hp hp')

/-- Two points of a simply connected set are joined by a class inside it. -/
theorem exists_isInside (hS : IsSimplyConnected S) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ q : Path.Homotopic.Quotient a b, q.IsInside S :=
  ⟨_, _, (hS.isPathConnected.joinedIn a ha b hb).somePath_mem, rfl⟩

/-- Composing on the right is a bijection. -/
noncomputable def transRightEquiv (q : Path.Homotopic.Quotient b c) :
    Path.Homotopic.Quotient a b ≃ Path.Homotopic.Quotient a c where
  toFun p := p.trans q
  invFun p := p.trans q.symm
  left_inv p := by simp only [trans_assoc, trans_symm, trans_refl]
  right_inv p := by simp only [trans_assoc, symm_trans, trans_refl]

end Path.Homotopic.Quotient

namespace CoxeterMatrix

open Path.Homotopic (Quotient)

variable {B : Type*} (M : CoxeterMatrix B)

/-- An alternating word has letters among the two. -/
theorem mem_of_mem_alternatingWord {i i' a : B} {m : ℕ}
    (h : a ∈ CoxeterSystem.alternatingWord i i' m) : a ∈ ({i, i'} : Set B) := by
  induction m generalizing i i' with
  | zero => simp [CoxeterSystem.alternatingWord] at h
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | rfl
    · rw [Set.pair_comm]; exact ih h
    · simp

/-- The piece over `J` in the coset of `g`. -/
def tubeCosetPiece (J : Set B) (g : M.BraidGroup) : Set M.TubeCover :=
  {e | g⁻¹ * e.deck ∈ (M.restrictBraidHom J).range ∧ zeroSet e.base.1.1 ⊆ J}

/-- A smaller piece at a point of a piece lies in it. -/
theorem tubeCosetPiece_subset {J' J : Set B} {g h : M.BraidGroup} (hIJ : J' ⊆ J)
    (hgh : g⁻¹ * h ∈ (M.restrictBraidHom J).range) :
    M.tubeCosetPiece J' h ⊆ M.tubeCosetPiece J g := fun e he => by
  refine ⟨?_, he.2.trans hIJ⟩
  simpa [mul_assoc] using mul_mem hgh (M.range_restrictBraidHom_mono hIJ he.1)

/-- Every point lies in its own piece. -/
theorem mem_tubeCosetPiece_self (e : M.TubeCover) :
    e ∈ M.tubeCosetPiece (zeroSet e.base.1.1) e.deck :=
  ⟨by simp, subset_rfl⟩

/-- The chamber point with a given element of the Artin group. -/
def deckPoint (g : M.BraidGroup) : M.TubeCover :=
  ⟨g, ((fun _ => 1), fun _ => 0), fun _ => Or.inl one_pos, by
    have : zeroSet (fun _ : B => (1 : ℝ)) = ∅ := by ext; simp [zeroSet]
    rw [this, CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]
    infer_instance⟩

/-- The chamber points lie in the pieces of their cosets. -/
theorem deckPoint_mem {J : Set B} {g h : M.BraidGroup}
    (hgh : g⁻¹ * h ∈ (M.restrictBraidHom J).range) : M.deckPoint h ∈ M.tubeCosetPiece J g :=
  ⟨hgh, fun _ hs => absurd hs one_ne_zero⟩

variable [Fintype B] [DecidableEq B]

/-- The pieces are open. -/
theorem isOpen_tubeCosetPiece (J : Set B) (g : M.BraidGroup) :
    IsOpen (M.tubeCosetPiece J g) := by
  classical
  exact (M.isOpen_tubePiece J).preimage (continuous_const_smul g⁻¹)

/-- The pieces over finite parabolic subgroups are simply connected. -/
theorem isSimplyConnected_tubeCosetPiece {J : Set B}
    (hJ : Finite (M.toCoxeterSystem.parabolicSubgroup J)) (g : M.BraidGroup) :
    IsSimplyConnected (M.tubeCosetPiece J g) := by
  classical
  have := (M.finite_parabolicSubgroup_iff J).1 hJ
  have h : IsCompactlyNull (M.tubeCosetPiece J g) :=
    M.isCompactlyNull_smul_tubePiece J (M.restrictBraidHom_injective J)
      (M.restrict J).isCompactlyNull_tubeCover_of_finite g
  exact (h.of_homeomorph (Homeomorph.Set.univ (M.tubeCosetPiece J g)).symm).simplyConnectedSpace

omit [DecidableEq B] in
/-- One generator spans a finite subgroup. -/
theorem finite_parabolicSubgroup_self (s : B) :
    Finite (M.toCoxeterSystem.parabolicSubgroup ({s} : Set B)) := by
  rw [← Set.pair_eq_singleton]
  exact M.finite_parabolicSubgroup_pair (s := s) (t := s) (by simp)

/-- The class of the paths along a generator inside its piece. -/
noncomputable def generatorPath (g : M.BraidGroup) (s : B) :
    Quotient (M.deckPoint g) (M.deckPoint (g * M.braidGenerator s)) :=
  (Path.Homotopic.Quotient.exists_isInside
    (M.isSimplyConnected_tubeCosetPiece (M.finite_parabolicSubgroup_self s) g)
    (M.deckPoint_mem (h := g) (by simp))
    (M.deckPoint_mem (by simpa using M.braidGenerator_mem_range (T := {s}) rfl))).choose

/-- The path of a generator lies in every piece containing its two ends. -/
theorem isInside_generatorPath {J : Set B} (g : M.BraidGroup) {s : B} (hs : s ∈ J) :
    (M.generatorPath g s).IsInside (M.tubeCosetPiece J g) :=
  (Path.Homotopic.Quotient.exists_isInside
    (M.isSimplyConnected_tubeCosetPiece (M.finite_parabolicSubgroup_self s) g)
    (M.deckPoint_mem (h := g) (by simp))
    (M.deckPoint_mem (by simpa using M.braidGenerator_mem_range (T := {s}) rfl))).choose_spec.mono
    (M.tubeCosetPiece_subset (Set.singleton_subset_iff.2 hs) (by simp))

/-- The chamber points with the classes of paths to them from the first one. -/
abbrev DeckPaths : Type _ :=
  Σ g : M.BraidGroup, Quotient (M.deckPoint 1) (M.deckPoint g)

/-- Following the path of a generator. -/
noncomputable def followGenerator (s : B) : Equiv.Perm M.DeckPaths :=
  Equiv.sigmaCongr (Equiv.mulRight (M.braidGenerator s)) fun g =>
    Path.Homotopic.Quotient.transRightEquiv (M.generatorPath g s)

/-- Following a generator. -/
theorem followGenerator_apply (s : B) (g : M.BraidGroup)
    (c : Quotient (M.deckPoint 1) (M.deckPoint g)) :
    M.followGenerator s ⟨g, c⟩ = ⟨g * M.braidGenerator s, c.trans (M.generatorPath g s)⟩ := rfl

/-- Following a word stays in the piece of its letters. -/
theorem follow_word {J : Set B} : ∀ (l : List B), (∀ a ∈ l, a ∈ J) → ∀ (g : M.BraidGroup)
    (c : Quotient (M.deckPoint 1) (M.deckPoint g)),
    ∃ (b : M.BraidGroup) (q : Quotient (M.deckPoint g) (M.deckPoint b)),
      b = g * (l.map M.braidGenerator).prod ∧ q.IsInside (M.tubeCosetPiece J g) ∧
        ((l.map fun s => MulOpposite.op (M.followGenerator s)).prod).unop ⟨g, c⟩ =
          ⟨b, c.trans q⟩
  | [], _, g, c => ⟨g, Path.Homotopic.Quotient.refl _, by simp,
      Path.Homotopic.Quotient.isInside_refl (M.deckPoint_mem (by simp)),
      by simp [Path.Homotopic.Quotient.trans_refl]⟩
  | a :: l, hl, g, c => by
    have ha := hl a List.mem_cons_self
    obtain ⟨b, q, hb, hq, he⟩ := follow_word l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (g * M.braidGenerator a) (c.trans (M.generatorPath g a))
    refine ⟨b, (M.generatorPath g a).trans q, by simp [hb, mul_assoc],
      (M.isInside_generatorPath g ha).trans (hq.mono (M.tubeCosetPiece_subset subset_rfl
        (by simpa using M.braidGenerator_mem_range ha))), ?_⟩
    rw [List.map_cons, List.prod_cons, MulOpposite.unop_mul, MulOpposite.unop_op,
      Equiv.Perm.mul_apply, followGenerator_apply, he, Path.Homotopic.Quotient.trans_assoc]

/-- Following generators respects the braid relations. -/
theorem follow_braidWord (i i' : B) :
    ((CoxeterSystem.braidWord M i i').map fun s => MulOpposite.op (M.followGenerator s)).prod =
      ((CoxeterSystem.braidWord M i' i).map fun s =>
        MulOpposite.op (M.followGenerator s)).prod := by
  by_cases h0 : M i i' = 0
  · have h0' : M i' i = 0 := (M.symmetric i' i).trans h0
    simp [CoxeterSystem.braidWord, h0, h0', CoxeterSystem.alternatingWord]
  refine MulOpposite.unop_injective (Equiv.ext fun ⟨g, c⟩ => ?_)
  obtain ⟨b, q, hb, hq, he⟩ := M.follow_word (J := {i, i'}) (CoxeterSystem.braidWord M i i')
    (fun a ha => mem_of_mem_alternatingWord ha) g c
  obtain ⟨b', q', hb', hq', he'⟩ := M.follow_word (J := {i, i'}) (CoxeterSystem.braidWord M i' i)
    (fun a ha => by rw [Set.pair_comm]; exact mem_of_mem_alternatingWord ha) g c
  obtain rfl : b' = b := by rw [hb, hb', M.braidGenerator_braidWord]
  rw [he, he', hq.eq_of_isSimplyConnected
    (M.isSimplyConnected_tubeCosetPiece (M.finite_parabolicSubgroup_pair h0) g) hq']

/-- The Artin group follows paths. -/
noncomputable def followHom : M.BraidGroup →* (Equiv.Perm M.DeckPaths)ᵐᵒᵖ :=
  BraidGroup.lift (fun s => MulOpposite.op (M.followGenerator s)) M.follow_braidWord

/-- Following an element multiplies the chamber by it. -/
theorem followHom_fst (g : M.BraidGroup) (z : M.DeckPaths) :
    ((M.followHom g).unop z).1 = z.1 * g := by
  have hg : g ∈ Subgroup.closure (Set.range M.braidGenerator) := by
    rw [M.closure_range_braidGenerator]; trivial
  induction hg using Subgroup.closure_induction generalizing z with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [followHom, BraidGroup.lift_braidGenerator]
    rfl
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
  | inv x _ hx =>
    have h := hx ((M.followHom x).unop.symm z)
    rw [Equiv.apply_symm_apply] at h
    rw [map_inv, MulOpposite.unop_inv, Equiv.Perm.inv_def, h, mul_inv_cancel_right]

/-- **The covering space is simply connected**, for every Coxeter matrix. -/
theorem simplyConnectedSpace_tubeCover : SimplyConnectedSpace M.TubeCover := by
  let o := M.deckPoint
  let pot : M.BraidGroup → M.DeckPaths :=
    fun g => (M.followHom g).unop ⟨1, Path.Homotopic.Quotient.refl _⟩
  have hfst : ∀ g, (pot g).1 = g := fun g =>
    (M.followHom_fst g _).trans (one_mul g)
  let E : ∀ g, Quotient (o 1) (o g) := fun g => (pot g).2.cast rfl (congrArg o (hfst g).symm)
  have hpot : ∀ g, pot g = ⟨g, E g⟩ := fun g => by
    have key : ∀ (z : M.DeckPaths) (h : z.1 = g),
        z = ⟨g, z.2.cast rfl (congrArg o h.symm)⟩ := by
      rintro ⟨a, c⟩ rfl
      simp
    exact key _ (hfst g)
  have hstep : ∀ g s, E (g * M.braidGenerator s) = (E g).trans (M.generatorPath g s) := by
    intro g s
    have h : pot (g * M.braidGenerator s) = M.followGenerator s (pot g) := by
      simp only [pot, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, followHom,
        BraidGroup.lift_braidGenerator, MulOpposite.unop_op]
    rw [hpot, hpot, followGenerator_apply] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hrange : ∀ J, ∀ r ∈ Subgroup.closure (M.braidGenerator '' J), ∀ g, ∃ b, b = g * r ∧
      ∃ q : Quotient (o g) (o b), q.IsInside (M.tubeCosetPiece J g) ∧ E b = (E g).trans q := by
    intro J r hr
    induction hr using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact fun g => ⟨_, rfl, _, M.isInside_generatorPath g hs, hstep g s⟩
    | one =>
      exact fun g => ⟨g, (mul_one g).symm, _,
        Path.Homotopic.Quotient.isInside_refl (M.deckPoint_mem (by simp)),
        (Path.Homotopic.Quotient.trans_refl _).symm⟩
    | mul x y hx' _ hx hy =>
      intro g
      obtain ⟨b, hb, q, hq, he⟩ := hx g
      obtain ⟨b', hb', q', hq', he'⟩ := hy b
      refine ⟨b', by rw [hb', hb, mul_assoc], q.trans q', hq.trans (hq'.mono
        (M.tubeCosetPiece_subset subset_rfl ?_)),
        by rw [he', he, Path.Homotopic.Quotient.trans_assoc]⟩
      rw [hb, inv_mul_cancel_left, range_restrictBraidHom]
      exact hx'
    | inv x hx' hx =>
      intro g
      obtain ⟨b, hb, q, hq, he⟩ := hx (g * x⁻¹)
      obtain rfl : b = g := by rw [hb, inv_mul_cancel_right]
      refine ⟨_, rfl, q.symm, hq.symm.mono (M.tubeCosetPiece_subset subset_rfl ?_),
        by rw [he, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]⟩
      rw [inv_mul_cancel_left, range_restrictBraidHom]
      exact inv_mem hx'
  have hout : ∀ x : M.TubeCover, ∃ q : Quotient (o x.deck) x,
      q.IsInside (M.tubeCosetPiece (zeroSet x.base.1.1) x.deck) := fun x =>
    Path.Homotopic.Quotient.exists_isInside
      (M.isSimplyConnected_tubeCosetPiece x.base.2.2 x.deck) (M.deckPoint_mem (by simp))
      (M.mem_tubeCosetPiece_self x)
  choose out hout using hout
  have hrep : ∀ x, ∃ p : Path (o 1) x, Path.Homotopic.Quotient.mk p = (E x.deck).trans (out x) :=
    fun x => Path.Homotopic.Quotient.mk_surjective _
  choose η hη using hrep
  refine SimplyConnectedSpace.of_cover_of_paths
    (fun e : M.TubeCover => M.tubeCosetPiece (zeroSet e.base.1.1) e.deck)
    (fun e => M.isOpen_tubeCosetPiece _ _) (fun x => ⟨x, M.mem_tubeCosetPiece_self x⟩) η
    fun e x y p hp => ?_
  set J := zeroSet e.base.1.1
  have hgen : ∀ z ∈ M.tubeCosetPiece J e.deck, ∃ q : Quotient (o e.deck) z,
      q.IsInside (M.tubeCosetPiece J e.deck) ∧
        Path.Homotopic.Quotient.mk (η z) = (E e.deck).trans q := by
    intro z hz
    obtain ⟨b, hb, q, hq, he⟩ :=
      hrange J _ (M.range_restrictBraidHom J ▸ hz.1) e.deck
    rw [mul_inv_cancel_left] at hb
    subst hb
    exact ⟨q.trans (out z), hq.trans ((hout z).mono (M.tubeCosetPiece_subset hz.2 hz.1)),
      by rw [hη, he, Path.Homotopic.Quotient.trans_assoc]⟩
  obtain ⟨qx, hqx, hx⟩ := hgen x (by simpa using hp 0)
  obtain ⟨qy, hqy, hy⟩ := hgen y (by simpa using hp 1)
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, hx, hy]
  have hp' : (Path.Homotopic.Quotient.mk p).IsInside (M.tubeCosetPiece J e.deck) := ⟨p, hp, rfl⟩
  rw [hp'.eq_of_isSimplyConnected (M.isSimplyConnected_tubeCosetPiece e.base.2.2 e.deck)
    (hqx.symm.trans hqy)]
  induction qx using Path.Homotopic.Quotient.ind with | _ u => ?_
  induction E e.deck using Path.Homotopic.Quotient.ind with | _ v => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk v).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end CoxeterMatrix
