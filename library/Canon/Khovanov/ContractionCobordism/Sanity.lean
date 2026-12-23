import Canon.Khovanov.ContractionCobordism

/-!
# Tests for the identity cobordism `Vert` and the contraction cobordism `S(b)`

* The source of `S(b)` is the composite of the flip `W(b)` followed by `b`, in the sense of
  `OneCobordism.IsComposite`, and equals `OneCobordism.capCup`.
* The target of `S(b)` is an identity for the composition of 1-cobordisms, on both sides.
* `S(b)` has one component for each arc and each circle of `b`; for `b` in `Cob_n` it has `n`
  components.
* For `b` without circles every component of `S(b)` is a disc, with Euler characteristic `1`,
  and every boundary circle bounds its own disc.  In general the components of the arcs are
  discs and those of the circles are annuli, with Euler characteristic `0`.
* For `b` without circles, `S(b)` is the only 2-cobordism from `b W(b)` to `Vert` all of whose
  components are discs, up to isomorphism.
* The connected 2-cobordism of genus `0` with the same boundary is not `S(b)`, for `b` a
  `(2, 0)`-cobordism.
* The components of `S(b)` are the connected components of the surface `b × [0, 1]`, and every
  boundary circle lies on the component that contains its points.
-/

namespace OneCobordism.ContractionSanity

open OneCobordism

variable {E N : OrientedZeroManifold} [IsEmpty E.Pt] (b : OneCobordism E N)

/-- The source of a 2-cobordism between two 1-cobordisms. -/
def source {M N : OrientedZeroManifold} {c c' : OneCobordism M N} (_ : TwoCobordism c c') :
    OneCobordism M N :=
  c

/-- The target of a 2-cobordism between two 1-cobordisms. -/
def target {M N : OrientedZeroManifold} {c c' : OneCobordism M N} (_ : TwoCobordism c c') :
    OneCobordism M N :=
  c'

/-! ### The source `b W(b)` and the target `Vert` -/

/-- The source of `S(b)` is the composite `b W(b)`: the flip of `b`, from `N` to the empty
0-manifold, followed by `b`. -/
theorem source_isComposite : IsComposite b.flip b (source b.contractionCobordism) :=
  b.isComposite_flip_capCup

/-- The source of `S(b)` is the 1-cobordism `b.capCup`, whose arcs join the two ends of every
arc of `b` in both directions and which has the circles of `b` twice. -/
theorem source_eq_capCup : source b.contractionCobordism = b.capCup :=
  rfl

/-- The target of `S(b)` is an identity 1-cobordism: gluing it below a 1-cobordism `d` out of
`N` gives `d` back. -/
theorem isComposite_target_left {P : OrientedZeroManifold} (d : OneCobordism N P) :
    IsComposite (target b.contractionCobordism) d d :=
  isComposite_vert_left d

/-- The target of `S(b)` is an identity 1-cobordism: gluing it above a 1-cobordism `c` into
`N` gives `c` back. -/
theorem isComposite_target_right {L : OrientedZeroManifold} (c : OneCobordism L N) :
    IsComposite c (target b.contractionCobordism) c :=
  isComposite_vert_right c

/-! ### Components -/

/-- `S(b)` has one component for each arc of `b`, that is for each minus point of `N`, and one
for each circle of `b`. -/
theorem card_comp : Nat.card b.contractionCobordism.Comp =
    Nat.card {y : N.Pt // N.isPlus y = false} + b.circles := by
  show Nat.card ({y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles) = _
  rw [Nat.card_sum, Nat.card_fin]

/-- For a basic `(n, 0)`-cobordism `b`, an element of `Cob_n`, the contraction cobordism `S(b)`
has `n` components. -/
theorem card_comp_of_mem_cobFromZero {n : ℕ} (b : StdCobordism n 0)
    (hb : b ∈ StdCobordism.cobFromZero n) : Nat.card b.contractionCobordism.Comp = n := by
  rw [card_comp, circles_eq_zero_of_isBasic hb, add_zero,
    OrientedZeroManifold.natCard_minus_std]

/-- For `b` without circles, the boundary circles of `S(b)` correspond to its components: every
boundary circle bounds its own component. -/
theorem comp_bijective (h : b.circles = 0) : Function.Bijective b.contractionCobordism.comp := by
  constructor
  · rintro (j | j | q) (j' | j' | q') hq
    · exact absurd j.2 (by simp [compThroughEmpty, flip, h])
    · exact absurd j.2 (by simp [compThroughEmpty, flip, h])
    · exact absurd j.2 (by simp [compThroughEmpty, flip, h])
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · exact absurd j'.2 (by simp [compThroughEmpty, flip, h])
    · exact j'.elim0
    · induction q using Quotient.inductionOn with | _ s => ?_
      induction q' using Quotient.inductionOn with | _ t => ?_
      have hst : Sum.elim b.cap.symm id s = Sum.elim b.cap.symm id t := Sum.inl.inj hq
      exact congrArg (Sum.inr ∘ Sum.inr)
        (Quotient.sound ((b.closing_capCup_vert_sameCycle_iff s t).2 hst))
  · rintro (y | j)
    · exact ⟨.inr (.inr (Quotient.mk _ (.inr y))), rfl⟩
    · exact absurd j.2 (by simp [h])

/-- For `b` without circles every component of `S(b)` is a disc: its Euler characteristic is
`1`. -/
theorem euler_eq_one (h : b.circles = 0) (k : b.contractionCobordism.Comp) :
    b.contractionCobordism.euler k = 1 := by
  obtain ⟨hinj, hsurj⟩ := comp_bijective b h
  have hcard : Nat.card {c // b.contractionCobordism.comp c = k} = 1 := by
    obtain ⟨c, hc⟩ := hsurj k
    have : Unique {c // b.contractionCobordism.comp c = k} :=
      ⟨⟨⟨c, hc⟩⟩, fun c' => Subtype.ext (hinj (c'.2.trans hc.symm))⟩
    exact Nat.card_unique
  unfold TwoCobordism.euler
  rw [hcard]
  rfl

/-- The component of an arc of `b` in `S(b)` is a disc, whether or not `b` has circles: its
Euler characteristic is `1`. -/
theorem euler_inl (y : {y : N.Pt // N.isPlus y = false}) :
    b.contractionCobordism.euler (Sum.inl y) = 1 := by
  have : Unique {c // b.contractionCobordism.comp c = Sum.inl y} :=
    ⟨⟨⟨.inr (.inr (Quotient.mk _ (.inr y))), rfl⟩⟩, by
      rintro ⟨j | j | q, hq⟩
      · exact absurd hq (by simp [contractionCobordism, contractionComp])
      · exact j.elim0
      · induction q using Quotient.inductionOn with | _ s => ?_
        have hs : Sum.elim b.cap.symm id s = y := Sum.inl.inj hq
        exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inr)
          (Quotient.sound ((b.closing_capCup_vert_sameCycle_iff s (.inr y)).2 hs)))⟩
  unfold TwoCobordism.euler
  rw [Nat.card_unique]
  rfl

/-- The component of a circle of `b` in `S(b)` is an annulus, between the circle and its copy in
the flip of `b`: its Euler characteristic is `0`. -/
theorem euler_inr (j : Fin b.circles) : b.contractionCobordism.euler (Sum.inr j) = 0 := by
  have hcomp : ∀ i : Fin b.circles ⊕ Fin b.circles,
      b.contractionCobordism.comp (.inl (finSumFinEquiv i)) = Sum.inr (i.elim id id) := by
    intro i
    show Sum.inr ((finSumFinEquiv.symm (finSumFinEquiv i)).elim id id) = _
    rw [Equiv.symm_apply_apply]
  have hcard : Nat.card {c // b.contractionCobordism.comp c = Sum.inr j} = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨.inl (finSumFinEquiv (.inl j)), hcomp (.inl j)⟩,
      ⟨.inl (finSumFinEquiv (.inr j)), hcomp (.inr j)⟩, ?_, ?_⟩
    · intro h
      have h' := Sum.inl.inj (congrArg Subtype.val h)
      exact absurd (finSumFinEquiv.injective h') (by simp)
    · refine Set.eq_univ_of_forall ?_
      rintro ⟨j' | j' | q, hq⟩
      · obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := b.circles) (n := b.circles)).surjective j'
        have hi : Sum.inr (i.elim id id) = Sum.inr j := (hcomp i).symm.trans hq
        rcases i with i | i
        · obtain rfl : i = j := Sum.inr.inj hi
          exact Or.inl rfl
        · obtain rfl : i = j := Sum.inr.inj hi
          exact Or.inr rfl
      · exact j'.elim0
      · induction q using Quotient.inductionOn with | _ s => ?_
        exact absurd hq (by simp [contractionCobordism, contractionComp])
  unfold TwoCobordism.euler
  rw [hcard]
  rfl

/-! ### Characterisation and a surface that is not `S(b)` -/

/-- For `b` without circles, `S(b)` is the only 2-cobordism from `b W(b)` to `Vert` made of
discs: a 2-cobordism between them all of whose components have Euler characteristic `1` is
isomorphic to `S(b)`. -/
theorem isomorphic_of_euler_eq_one (h : b.circles = 0)
    (S : TwoCobordism (b.flip.compThroughEmpty b) (vert N)) (hS : ∀ k, S.euler k = 1) :
    S.Isomorphic b.contractionCobordism := by
  obtain ⟨hgenus, hbij⟩ := S.comp_bijective_of_euler_eq_one hS
  refine ⟨(Equiv.ofBijective S.comp hbij).symm.trans
    (Equiv.ofBijective _ (comp_bijective b h)), fun k => (hgenus k).symm, fun c => ?_⟩
  have hc : (Equiv.ofBijective S.comp hbij).symm (S.comp c) = c :=
    (Equiv.ofBijective S.comp hbij).symm_apply_apply c
  simp [hc]

/-- The connected surface of genus `0` with the boundary circles of `S(b)` is not `S(b)`, for a
`(2, 0)`-cobordism `b`: the two arcs of `b` span two discs. -/
theorem not_isomorphic_connected (b : StdCobordism 2 0) :
    ¬ TwoCobordism.Isomorphic ⟨Unit, fun _ => 0, fun _ => ()⟩ b.contractionCobordism := by
  rintro ⟨e, -, -⟩
  have h : (Sum.inl ⟨⟨2, by omega⟩, by decide⟩ : b.contractionCobordism.Comp) =
      Sum.inl ⟨⟨3, by omega⟩, by decide⟩ := e.symm.injective (Subsingleton.elim _ _)
  exact absurd (Fin.mk.inj (congrArg Subtype.val (Sum.inl.inj h))) (by decide)

/-! ### The surface `b × [0, 1]` -/

/-- The components of `S(b)` are the connected components of the surface `b × [0, 1]`, and a
boundary circle of `S(b)` lies on the component that contains its points: the points of an arc
of the source `b W(b)`, of a circle of the source, and of an arc of the target `Vert`. -/
theorem exists_equiv_connectedComponents_contraction :
    ∃ e : ConnectedComponents b.contraction ≃ b.contractionCobordism.Comp,
      (∀ (t : Tail N N) (s : unitInterval),
        e (ConnectedComponents.mk (b.contractionSource (.inl ⟨t, s⟩))) =
          b.contractionCobordism.comp (.inr (.inr (Quotient.mk _ t)))) ∧
      (∀ (j : Fin (b.flip.compThroughEmpty b).circles) (θ : AddCircle (1 : ℝ)),
        e (ConnectedComponents.mk (b.contractionSource (.inr ⟨j, θ⟩))) =
          b.contractionCobordism.comp (.inl j)) ∧
      ∀ (t : Tail N N) (s : unitInterval),
        e (ConnectedComponents.mk (b.contractionTarget (.inl ⟨t, s⟩))) =
          b.contractionCobordism.comp (.inr (.inr (Quotient.mk _ t))) := by
  refine ⟨b.contractionComponentsEquiv, ?_, ?_, ?_⟩
  · rintro (x | y) s <;> rfl
  · intro j θ
    have hsource : b.contractionSource (.inr ⟨j, θ⟩) = (finSumFinEquiv.symm j).elim
        (fun j => (.inr ⟨j, -θ⟩, 0)) (fun j => (.inr ⟨j, θ⟩, 1)) := rfl
    have hcomp : b.contractionCobordism.comp (.inl j) =
        Sum.inr ((finSumFinEquiv.symm j).elim id id) := rfl
    rw [hsource, hcomp]
    generalize finSumFinEquiv.symm j = i
    rcases i with i | i <;> rfl
  · rintro (x | y) s <;> rfl

end OneCobordism.ContractionSanity
