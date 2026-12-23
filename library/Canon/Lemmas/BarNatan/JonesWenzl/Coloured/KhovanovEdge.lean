/-
The field theory on the saddles of the cube of a link code is Khovanov's edge map.
-/
import Canon.BarNatan.KhovanovEntry
import Canon.Lemmas.BarNatan.Genus
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovLoops
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleEdge
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# The saddles of the cube of a link code

The cobordism of an edge of the cube of a code, glued from the saddle at the crossing that
changes and products at the others, merges two circles or splits one.  Its matrix in Khovanov's
field theory is therefore the matrix of the multiplication or of the comultiplication.

## Main results

* `BarNatan.ArcDiagram.prod_stateCobordism_update`: the matrix of the cobordism of an edge in a
  field theory whose matrices are products over the components.
* `BarNatan.ArcDiagram.khovanovEntry_stateCobordism_update`: the matrix of the cobordism of an
  edge.
-/

namespace BarNatan

open Diagram KhovanovB.CubeCommutes

namespace ArcDiagram

variable (Q : PD)

/-- The cobordism between the smoothings of two states of a code: saddles at the crossings where
they differ and products at the others. -/
def stateCobordism (s t : Q.State) :
    Cobordism ((ofPD Q).smoothing (stateSmoothings Q s))
      ((ofPD Q).smoothing (stateSmoothings Q t)) :=
  (ofPD Q).map fun i => crossingCob (Q.oddOver i) (s i) (t i)

/-- The set of loops that carry `x` in a labelling of the circles of a state. -/
noncomputable def labelState (s : Q.State) (ℓ : Q.Circle s → Bool) :
    Finset ((ofPD Q).smoothing (stateSmoothings Q s)).Loop :=
  Finset.univ.filter fun l => ℓ ((circleLoopEquiv Q s).symm l) = true

/-- The ports of a product of a crossing are related along the arcs of the smoothing only. -/
theorem crossingCob_self_rel : ∀ (ov b b' : Bool) (p p' : Fin 4), b = b' →
    (crossingCob ov b b').rel (Sum.inl p) (Sum.inl p') →
      p' = p ∨ p' = (crossingSmoothing ov b).pair p := by
  decide

/-- The four vertical lines of a saddle lie on one component. -/
theorem crossingCob_saddle_rel : ∀ (ov b b' : Bool) (p p' : Fin 4), b ≠ b' →
    (crossingCob ov b b').rel (Sum.inl p) (Sum.inl p') := by
  decide

/-- A saddle has weight minus one, a product weight zero. -/
theorem partWeight_crossingCob : ∀ (ov b b' : Bool) (p : Fin 4),
    partWeight (crossingSmoothing ov b) (crossingSmoothing ov b')
      (((crossingCob ov b b').cls (Sum.inl p)).sup (crossingCob ov b b').genus)
      ((crossingCob ov b b').cls (Sum.inl p)) = if b = b' then 0 else -1 := by
  decide

/-- The cobordisms at a crossing have no closed components. -/
theorem crossingCob_closed : ∀ ov b b' : Bool, (crossingCob ov b b').closed = 0 := by
  decide

/-- An arc on the circle of the place of a surface, for the states of an edge. -/
noncomputable def placeEdge (s t : Q.State) :
    (ofPD Q).MapVertex (stateSmoothings Q s) (stateSmoothings Q t) → Q.Edge
  | Sum.inl (Sum.inl q) => q.elim0
  | Sum.inl (Sum.inr (Sum.inl l)) =>
      Function.surjInv (Q.circleOf_surjective s) ((circleLoopEquiv Q s).symm l)
  | Sum.inl (Sum.inr (Sum.inr l)) =>
      Function.surjInv (Q.circleOf_surjective t) ((circleLoopEquiv Q t).symm l)
  | Sum.inr ⟨i, Sum.inl p⟩ => Q.edgeOf (i, p)
  | Sum.inr ⟨_, Sum.inr (Sum.inl x)⟩ => Fin.elim0 x
  | Sum.inr ⟨_, Sum.inr (Sum.inr x)⟩ => Fin.elim0 x

/-- The bottom loop of an arc is the component of the arc at the bottom of an edge. -/
def edgePlace (s t : Q.State) (e : Q.Edge) :
    (ofPD Q).MapVertex (stateSmoothings Q s) (stateSmoothings Q t) :=
  (ofPD Q).botLoop _ _ (circleLoop Q s (Q.circleOf s e))

/-- The bottom and the top loop through an arc lie on one component. -/
theorem mapGlue_edgePlace_topLoop (s t : Q.State) (e : Q.Edge) :
    ((ofPD Q).mapGlue fun i => crossingCob (Q.oddOver i) (s i) (t i)).r (edgePlace Q s t e)
      ((ofPD Q).topLoop (stateSmoothings Q s) (stateSmoothings Q t)
        (circleLoop Q t (Q.circleOf t e))) := by
  induction e using Q.edge_cases with
  | dart d =>
    have h1 : ((ofPD Q).mapGlue fun i => crossingCob (Q.oddOver i) (s i) (t i)).r
        (edgePlace Q s t (Q.edgeOf d))
        ((ofPD Q).seamVertex (stateSmoothings Q s) (stateSmoothings Q t) (dartEnd Q d)) := by
      unfold edgePlace
      rw [Q.circleOf_edgeOf, circleLoop_dartCircle]
      exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨dartCurve Q s d, dartEnd Q d, rfl, rfl, rfl⟩)
    rw [Q.circleOf_edgeOf, circleLoop_dartCircle]
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨dartCurve Q t d, dartEnd Q d, rfl, rfl, rfl⟩)))
  | loop l => exact Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inl ⟨l, rfl, rfl⟩)

/-- Two arcs on one circle of either state are related. -/
def SameCircleStep (s t : Q.State) (u v : Q.Edge) : Prop :=
  Q.circleOf s u = Q.circleOf s v ∨ Q.circleOf t u = Q.circleOf t v

/-- The vertical line over a dart lies on the component of its arc. -/
theorem mapGlue_holePort_edgePlace (s t : Q.State) (c : Q.Crossing) (p : Fin 4) :
    ((ofPD Q).mapGlue fun i => crossingCob (Q.oddOver i) (s i) (t i)).r
      ((ofPD Q).holePort (stateSmoothings Q s) (stateSmoothings Q t) c (Sum.inl p))
      (edgePlace Q s t (Q.edgeOf (c, p))) := by
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)
  unfold edgePlace
  rw [Q.circleOf_edgeOf, circleLoop_dartCircle]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨dartCurve Q s (c, p), dartEnd Q (c, p), rfl, rfl, rfl⟩

/-- The components of the surface of an edge are generated by the circles at its two ends. -/
theorem mapGlue_edgePlace_iff (s t : Q.State) (x y : Q.Edge) :
    ((ofPD Q).mapGlue fun i => crossingCob (Q.oddOver i) (s i) (t i)).r (edgePlace Q s t x)
        (edgePlace Q s t y) ↔
      Relation.EqvGen (SameCircleStep Q s t) x y := by
  have hbot : ∀ e, Relation.EqvGen (SameCircleStep Q s t) e
      (placeEdge Q s t ((ofPD Q).botLoop _ _ (circleLoop Q s (Q.circleOf s e)))) := fun e =>
    Relation.EqvGen.rel _ _ (Or.inl ((Function.surjInv_eq (Q.circleOf_surjective s) _).trans
        ((circleLoopEquiv Q s).symm_apply_apply _)).symm)
  have htop : ∀ e, Relation.EqvGen (SameCircleStep Q s t) e
      (placeEdge Q s t ((ofPD Q).topLoop _ _ (circleLoop Q t (Q.circleOf t e)))) := fun e =>
    Relation.EqvGen.rel _ _ (Or.inr ((Function.surjInv_eq (Q.circleOf_surjective t) _).trans
        ((circleLoopEquiv Q t).symm_apply_apply _)).symm)
  constructor
  · intro h
    suffices key : ∀ u v, ((ofPD Q).mapGlue fun i => crossingCob (Q.oddOver i) (s i) (t i)).r
        u v → Relation.EqvGen (SameCircleStep Q s t) (placeEdge Q s t u) (placeEdge Q s t v) from
      Relation.EqvGen.trans _ _ _ (hbot x)
        (Relation.EqvGen.trans _ _ _ (key _ _ h) (Relation.EqvGen.symm _ _ (hbot y)))
    intro u v huv
    induction huv with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel u v huv =>
      rcases huv with ⟨i, p, p', rfl, rfl, hr⟩ | ⟨z, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ |
        ⟨i, l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ |
        ⟨q, -, -⟩ | ⟨q, -, -⟩
      · rcases p with p | x | x
        · rcases p' with p' | x' | x'
          · show Relation.EqvGen (SameCircleStep Q s t) (Q.edgeOf (i, p)) (Q.edgeOf (i, p'))
            have hpair : ∀ (r : Q.State) (q : Fin 4),
                Q.circleOf r (Q.edgeOf (i, (crossingSmoothing (Q.oddOver i) (r i)).pair q)) =
                  Q.circleOf r (Q.edgeOf (i, q)) := fun r q =>
              (congrArg (fun d => Q.circleOf r (Q.edgeOf d))
                (stateSmoothings_pair Q r i q)).trans (Q.dartCircle_smooth r (i, q))
            by_cases hi : s i = t i
            · rcases crossingCob_self_rel (Q.oddOver i) (s i) (t i) p p' hi hr with rfl | rfl
              · exact Relation.EqvGen.refl _
              · exact Relation.EqvGen.rel _ _ (Or.inl (hpair s p).symm)
            · have hsucc : ∀ q : Fin 4, Relation.EqvGen (SameCircleStep Q s t)
                  (Q.edgeOf (i, q)) (Q.edgeOf (i, (q + 1 : Fin 4))) := by
                intro q
                have key : ∀ (ov b b' : Bool) (q : Fin 4), b ≠ b' →
                    (crossingSmoothing ov b).pair q = q + 1 ∨
                      (crossingSmoothing ov b').pair q = q + 1 := by decide
                rcases key (Q.oddOver i) _ _ q hi with e | e
                · exact Relation.EqvGen.rel _ _ (Or.inl (e ▸ (hpair s q).symm))
                · exact Relation.EqvGen.rel _ _ (Or.inr (e ▸ (hpair t q).symm))
              have h0 : ∀ q : Fin 4, Relation.EqvGen (SameCircleStep Q s t)
                  (Q.edgeOf (i, (0 : Fin 4))) (Q.edgeOf (i, q)) := by
                intro q
                fin_cases q
                · exact Relation.EqvGen.refl _
                · exact hsucc 0
                · exact Relation.EqvGen.trans _ _ _ (hsucc 0) (hsucc 1)
                · exact Relation.EqvGen.trans _ _ _
                    (Relation.EqvGen.trans _ _ _ (hsucc 0) (hsucc 1)) (hsucc 2)
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h0 p)) (h0 p')
          all_goals exact Fin.elim0 x'
        all_goals exact Fin.elim0 x
      · rcases z with q | ⟨i, p⟩
        · exact q.elim0
        · refine Relation.EqvGen.rel _ _ (Or.inl (congrArg (Q.circleOf s) ?_))
          exact congrArg Sum.inl (Quotient.sound ((Q.edgeSetoid_iff _ _).2 (Or.inr rfl)))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (hbot (Sum.inr l))) (htop (Sum.inr l))
      · exact Fin.elim0 l
      · exact Fin.elim0 l
      · have e : placeEdge Q s t ((ofPD Q).seamVertex _ _ z) = Q.edgeOf (seamDart Q z) := by
          rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
          · exact q.elim0
          · rfl
          · rfl
          · exact y.1.elim0
        rw [e, ← dartCurve_seamDart Q s γ z hz, ← circleLoop_dartCircle, ← Q.circleOf_edgeOf]
        exact Relation.EqvGen.symm _ _ (hbot _)
      · have e : placeEdge Q s t ((ofPD Q).seamVertex _ _ z) = Q.edgeOf (seamDart Q z) := by
          rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
          · exact q.elim0
          · rfl
          · rfl
          · exact y.1.elim0
        rw [e, ← dartCurve_seamDart Q t γ z hz, ← circleLoop_dartCircle, ← Q.circleOf_edgeOf]
        exact Relation.EqvGen.symm _ _ (htop _)
      · exact q.elim0
      · exact q.elim0
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel u v huv =>
      rcases huv with huv | huv
      · unfold edgePlace
        rw [huv]
      · refine Setoid.trans' _ (mapGlue_edgePlace_topLoop Q s t u) ?_
        rw [huv]
        exact Setoid.symm' _ (mapGlue_edgePlace_topLoop Q s t v)

/-- The cobordism between the smoothings of two states has no closed components. -/
theorem closed_stateCobordism (s t : Q.State) : (stateCobordism Q s t).closed = 0 := by
  show (∑ i, (crossingCob (Q.oddOver i) (s i) (t i)).closed) = 0
  exact Finset.sum_eq_zero fun i _ => crossingCob_closed (Q.oddOver i) (s i) (t i)

/-- **The matrix of an edge** in a field theory for which a component of genus `g` with `m` marked
circles has the factor `φ g m`, which is one for a sphere with one mark and zero for a sphere with
none or two.  The cobordism of an edge of the cube has the multiplication or the comultiplication
that `φ` gives, on the circles through the changed crossing. -/
theorem prod_stateCobordism_update {φ : ℕ → ℕ → ℤ} (hφ0 : φ 0 0 = 0) (hφ1 : φ 0 1 = 1)
    (hφ2 : φ 0 2 = 0) {s t : Q.State} {c : Q.Crossing} (hc : s c = false)
    (ht : t = Function.update s c true) (ℓ : Q.Circle s → Bool) (ℓ' : Q.Circle t → Bool) :
    ∏ r ∈ Finset.univ.image (stateCobordism Q s t).cls, φ (r.sup (stateCobordism Q s t).genus)
        (Cobordism.markCount (labelState Q s ℓ) (labelState Q t ℓ') r) =
      edgeCoeff (Q.circleOf s) (Q.circleOf t) (Q.edgeOf (c, 0)) (Q.edgeOf (c, 2))
        (fun a b d => φ 0 (a.toNat + b.toNat + (!d).toNat))
        (fun a b d => φ 0 ((!b).toNat + (!d).toNat + a.toNat)) ℓ ℓ' := by
  set C := stateCobordism Q s t with hC
  have hms : MergeOrSplit (Q.circleOf s) (Q.circleOf t) (Q.edgeOf (c, 0)) (Q.edgeOf (c, 2)) := by
    subst ht
    exact KhovanovB.isMergeSplit_of_isPlanar Q.isPlanar s c hc
  let bot : Q.Circle s → Port ((ofPD Q).smoothing (stateSmoothings Q s))
      ((ofPD Q).smoothing (stateSmoothings Q t)) := fun a =>
    Sum.inr (Sum.inl (circleLoopEquiv Q s a))
  let top : Q.Circle t → Port ((ofPD Q).smoothing (stateSmoothings Q s))
      ((ofPD Q).smoothing (stateSmoothings Q t)) := fun b =>
    Sum.inr (Sum.inr (circleLoopEquiv Q t b))
  have hcls : ∀ x y, C.cls x = C.cls y ↔ C.rel.r x y := fun x y =>
    filter_eq_filter_iff_of_equivalence C.rel.iseqv
  let ι : Q.Circle s → {r // r ∈ Finset.univ.image C.cls} := fun a =>
    ⟨C.cls (bot a), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let ο : Q.Circle t → {r // r ∈ Finset.univ.image C.cls} := fun b =>
    ⟨C.cls (top b), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let π : Q.Edge → {r // r ∈ Finset.univ.image C.cls} := fun e => ι (Q.circleOf s e)
  have hο : ∀ e, ο (Q.circleOf t e) = π e := fun e => Subtype.ext ((hcls _ _).2
    (C.rel.symm (mapGlue_edgePlace_topLoop Q s t e)))
  have hπs : Function.Surjective π := by
    rintro ⟨r, hr⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
    rcases x with q | l | l
    · exact q.elim0
    · obtain ⟨e, he⟩ := Q.circleOf_surjective s ((circleLoopEquiv Q s).symm l)
      refine ⟨e, Subtype.ext (congrArg C.cls ?_)⟩
      show bot (Q.circleOf s e) = _
      rw [he]
      exact congrArg (fun l => Sum.inr (Sum.inl l)) ((circleLoopEquiv Q s).apply_symm_apply l)
    · obtain ⟨e, he⟩ := Q.circleOf_surjective t ((circleLoopEquiv Q t).symm l)
      refine ⟨e, (hο e).symm.trans (Subtype.ext (congrArg C.cls ?_))⟩
      show top (Q.circleOf t e) = _
      rw [he]
      exact congrArg (fun l => Sum.inr (Sum.inr l)) ((circleLoopEquiv Q t).apply_symm_apply l)
  have hπ : ∀ x y, π x = π y ↔
      Relation.EqvGen (fun u v => Q.circleOf s u = Q.circleOf s v ∨
        Q.circleOf t u = Q.circleOf t v) x y := fun x y =>
    (Subtype.ext_iff.trans (hcls _ _)).trans (mapGlue_edgePlace_iff Q s t x y)
  refine Eq.trans ?_ (KhovanovArc.prod_factor_eq_edgeCoeff hφ0 hφ1 hφ2 (π := π) (ι := ι) (ο := ο)
    hms (Q.circleOf_surjective s) (Q.circleOf_surjective t) hπs hπ (fun _ => rfl) hο ℓ ℓ')
  rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨e, rfl⟩ := hπs k
  have hmemι : ∀ a, ι a = π e ↔ bot a ∈ (π e).1 := fun a =>
    Subtype.ext_iff.trans ((hcls _ _).trans
      ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, C.rel.symm h⟩,
        fun h => C.rel.symm (Finset.mem_filter.1 h).2⟩)
  have hmemο : ∀ b, ο b = π e ↔ top b ∈ (π e).1 := fun b =>
    Subtype.ext_iff.trans ((hcls _ _).trans
      ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, C.rel.symm h⟩,
        fun h => C.rel.symm (Finset.mem_filter.1 h).2⟩)
  -- the marks
  have hmark : Cobordism.markCount (labelState Q s ℓ) (labelState Q t ℓ') (π e).1 =
      (Finset.univ.filter fun a => ι a = π e ∧ ℓ a = true).card +
        (Finset.univ.filter fun b => ο b = π e ∧ ℓ' b = false).card := by
    refine congrArg₂ (· + ·) (Finset.card_equiv (circleLoopEquiv Q s).symm fun l => ?_)
      (Finset.card_equiv (circleLoopEquiv Q t).symm fun l => ?_)
    · simp only [labelState, Finset.mem_filter, Finset.mem_univ, true_and, hmemι, bot,
        Equiv.apply_symm_apply]
      exact and_comm
    · simp only [labelState, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        hmemο, top, Equiv.apply_symm_apply, Bool.not_eq_true]
      exact and_comm
  -- the genus
  set K := (ofPD Q).mapCls (fun i => crossingCob (Q.oddOver i) (s i) (t i))
    (edgePlace Q s t e) with hK
  have hsup : (π e).1.sup C.genus = C.genus (bot (Q.circleOf s e)) := by
    refine le_antisymm (Finset.sup_le fun y hy => ?_) (Finset.le_sup ?_)
    · exact (C.genus_congr _ _ (Finset.mem_filter.1 hy).2).ge
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, C.rel.refl _⟩
  obtain ⟨χ, hχ⟩ := (isDrawable_ofPD Q).exists_isCheckerboard fun _ => ⟨2, rfl⟩
  have h2g := (ofPD Q).two_mul_mapGenus (O := stateSmoothings Q s) (O' := stateSmoothings Q t)
    χ hχ (fun q => q.elim0) (fun q => q.elim0)
    (fun i => crossingCob (Q.oddOver i) (s i) (t i)) (edgePlace Q s t e)
  have hweight : (ofPD Q).mapWeight (fun i => crossingCob (Q.oddOver i) (s i) (t i)) K =
      -(if π (Q.edgeOf (c, 0)) = π e then 1 else 0 : ℕ) := by
    have hport : ∀ p : Fin 4,
        (ofPD Q).holePort (stateSmoothings Q s) (stateSmoothings Q t) c (Sum.inl p) ∈ K ↔
          π (Q.edgeOf (c, 0)) = π e := by
      intro p
      rw [hK, mem_mapCls, Subtype.ext_iff]
      refine Iff.trans ?_ (hcls _ _).symm
      have h1 : ((ofPD Q).mapGlue fun i => crossingCob (Q.oddOver i) (s i) (t i)).r
          ((ofPD Q).holePort (stateSmoothings Q s) (stateSmoothings Q t) c (Sum.inl p))
          (edgePlace Q s t (Q.edgeOf (c, (0 : Fin 4)))) :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl ⟨c, Sum.inl p,
          Sum.inl (0 : Fin 4), rfl, rfl, crossingCob_saddle_rel _ _ _ _ _ (by simp [ht, hc])⟩))
          (mapGlue_holePort_edgePlace Q s t c 0)
      exact ⟨fun h => Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h h1),
        fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h)
          (Relation.EqvGen.symm _ _ h1)⟩
    unfold mapWeight
    rw [Finset.sum_eq_single c]
    · have hval : ∀ r ∈ (Finset.univ.filter fun p =>
          (ofPD Q).holePort (stateSmoothings Q s) (stateSmoothings Q t) c p ∈ K).image
            (crossingCob (Q.oddOver c) (s c) (t c)).cls,
          r = Finset.univ ∧ partWeight (stateSmoothings Q s c) (stateSmoothings Q t c)
            (r.sup (crossingCob (Q.oddOver c) (s c) (t c)).genus) r = -1 := by
        intro r hr
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
        rcases x with p | x | x
        · refine ⟨Finset.eq_univ_iff_forall.2 fun y => Finset.mem_filter.2
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rcases y with p' | x | x
            · exact crossingCob_saddle_rel _ _ _ _ _ (by simp [ht, hc])
            · exact Fin.elim0 x
            · exact Fin.elim0 x
          · refine (partWeight_crossingCob (Q.oddOver c) (s c) (t c) p).trans ?_
            simp [ht, hc]
        · exact Fin.elim0 x
        · exact Fin.elim0 x
      rw [Finset.sum_congr rfl fun r hr => (hval r hr).2, Finset.sum_const, smul_neg, nsmul_one]
      congr 2
      by_cases hπe : π (Q.edgeOf (c, 0)) = π e
      · rw [if_pos hπe, Finset.card_eq_one]
        refine ⟨Finset.univ, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun r hr => (hval r hr).1⟩⟩
        have h0 : (Sum.inl (0 : Fin 4) : Port (stateSmoothings Q s c) (stateSmoothings Q t c)) ∈
            Finset.univ.filter fun p => (ofPD Q).holePort (stateSmoothings Q s)
              (stateSmoothings Q t) c p ∈ K :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (hport 0).2 hπe⟩
        have h0' := Finset.mem_image_of_mem (crossingCob (Q.oddOver c) (s c) (t c)).cls h0
        rwa [(hval _ h0').1] at h0'
      · rw [if_neg hπe, Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro x _ hx
        rcases x with p | x | x
        · exact hπe ((hport p).1 hx)
        · exact Fin.elim0 x
        · exact Fin.elim0 x
    · intro i _ hi
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
      rcases x with p | x | x
      · refine (partWeight_crossingCob (Q.oddOver i) (s i) (t i) p).trans ?_
        simp [ht, Function.update_of_ne hi]
      · exact Fin.elim0 x
      · exact Fin.elim0 x
    · exact fun h => absurd (Finset.mem_univ _) h
  have hcircles : circleCount ((ofPD Q).smoothing (stateSmoothings Q s))
      ((ofPD Q).smoothing (stateSmoothings Q t))
      (Finset.univ.filter fun x => (ofPD Q).outPort _ _ x ∈ K) =
      (Finset.univ.filter fun a => ι a = π e).card +
        (Finset.univ.filter fun b => ο b = π e).card := by
    have hr : (Finset.univ.filter fun x =>
        (ofPD Q).outPort (stateSmoothings Q s) (stateSmoothings Q t) x ∈ K) = (π e).1 :=
      ((ofPD Q).cls_map (fun i => crossingCob (Q.oddOver i) (s i) (t i))
        (bot (Q.circleOf s e))).symm
    rw [hr]
    unfold circleCount
    rw [Finset.univ_eq_empty (α := Fin 0), Finset.filter_empty, Finset.image_empty,
      Finset.card_empty,
     
      Nat.zero_add, card_filter_sum]
    exact congrArg₂ (· + ·)
      (Finset.card_equiv (circleLoopEquiv Q s).symm fun l => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemι, bot,
          Equiv.apply_symm_apply])
      (Finset.card_equiv (circleLoopEquiv Q t).symm fun l => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemο, top,
          Equiv.apply_symm_apply])
  have hgenus : C.genus (bot (Q.circleOf s e)) =
      KhovanovArc.genusOfSaddles ι ο (fun k => if π (Q.edgeOf (c, 0)) = k then 1 else 0) (π e) := by
    show (ofPD Q).mapGenus _ K = _
    have hpoint : pointCount (Finset.univ.filter fun x =>
        (ofPD Q).outPort (stateSmoothings Q s) (stateSmoothings Q t) x ∈ K) = 0 := by
      unfold pointCount
      rw [Finset.univ_eq_empty (α := Fin 0), Finset.filter_empty, Finset.card_empty]
    rw [hweight, hcircles, hpoint, ← hK] at h2g
    unfold KhovanovArc.genusOfSaddles
    dsimp only
    omega
  rw [hsup, hgenus, hmark]

/-- **The matrix of an edge.**  The field theory gives the cobordism of an edge of the cube the
multiplication or the comultiplication on the circles through the changed crossing. -/
theorem khovanovEntry_stateCobordism_update {s t : Q.State} {c : Q.Crossing} (hc : s c = false)
    (ht : t = Function.update s c true) (ℓ : Q.Circle s → Bool) (ℓ' : Q.Circle t → Bool) :
    (stateCobordism Q s t).khovanovEntry (labelState Q s ℓ) (labelState Q t ℓ') =
      edgeCoeff (Q.circleOf s) (Q.circleOf t) (Q.edgeOf (c, 0)) (Q.edgeOf (c, 2))
        mulCoeff comulCoeff ℓ ℓ' := by
  have hm : mulCoeff = fun a b d => Cobordism.markFactor 0 (a.toNat + b.toNat + (!d).toNat) := by
    funext a b d
    revert a b d
    decide
  have hΔ : comulCoeff =
      fun a b d => Cobordism.markFactor 0 ((!b).toNat + (!d).toNat + a.toNat) := by
    funext a b d
    revert a b d
    decide
  unfold Cobordism.khovanovEntry
  rw [closed_stateCobordism, Multiset.map_zero, Multiset.prod_zero, mul_one, hm, hΔ]
  exact prod_stateCobordism_update Q rfl rfl rfl hc ht ℓ ℓ'

end ArcDiagram

end BarNatan
