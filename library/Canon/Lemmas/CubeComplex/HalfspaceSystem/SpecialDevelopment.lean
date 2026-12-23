/-
Groups with special quotient of a median graph sit in right-angled Artin groups.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Graph
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.ConvexOrbit
import Canon.Lemmas.GroupTheory.RFRS.RightAngledArtin
import Canon.Lemmas.GroupTheory.SubgroupSeparable.Basic

/-!
# Special actions on median graphs

Let a group act freely on the vertices of a locally finite median graph with finitely many
orbits, so that two hyperplanes at one vertex in one orbit are equal and keep their sides, and
two hyperplanes at one vertex cross when their orbits contain crossing ones. Reading the orbit
and the direction of the hyperplanes along geodesics maps the vertices onto a convex set of the
right-angled Artin group of the crossing graph of the orbits, equivariantly for an injective
homomorphism (Haglund–Wise). So for a word-hyperbolic group the quasiconvex subgroups are virtual
retracts of a residually finite group, hence separable.

## Main results

* `CubeComplex.HalfspaceSystem.IsSpecialAction.exists_convex_orbit`
* `CubeComplex.HalfspaceSystem.IsSpecialAction.isSeparable_of_isQuasiconvex`
-/

open MulAction SimpleGraph.RightAngledArtinGroup

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P]

/-- The conditions of Haglund and Wise, read on the median graph above the quotient. -/
structure IsSpecialAction (G : Type*) [Group G] [MulAction G V] [MulAction G P]
    (X : HalfspaceSystem V P) : Prop where
  /-- The group acts on the graph. -/
  smul_step : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)
  /-- No vertex is fixed. -/
  free : ∀ (g : G) (v : V), g • v = v → g = 1
  /-- Identified hyperplanes at one vertex are equal and keep their sides. -/
  sameOrbit : ∀ (g : G) (u : V) (p q : P), (∃ w, X.Step u p w) → (∃ w, X.Step u q w) →
    g • p = q → p = q ∧ ∀ v, X.side p (g • v) = X.side p v
  /-- Two hyperplanes at one vertex cross when translates of them cross. -/
  crosses : ∀ (g : G) (u : V) (p q : P), (∃ w, X.Step u p w) → (∃ w, X.Step u q w) →
    X.Crosses (g • p) q → X.Crosses p q
  /-- Each hyperplane is dual to an edge. -/
  used : ∀ p : P, ∃ v w, X.Step v p w

variable (G) in
/-- An element that carries the chosen member of its orbit to a hyperplane. -/
noncomputable def orbitShift (p : P) : G :=
  Classical.epsilon fun g => g • (Quotient.mk (orbitRel G P) p).out = p

/-- The chosen element does so. -/
theorem orbitShift_smul (p : P) :
    orbitShift G p • (Quotient.mk (orbitRel G P) p).out = p := by
  refine Classical.epsilon_spec (p := fun g : G => g • (Quotient.mk (orbitRel G P) p).out = p) ?_
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G P) p))
  exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩

variable {X : HalfspaceSystem V P}

variable (G X) in
/-- The crossing graph of the orbits of hyperplanes. -/
def orbitCrossingGraph : SimpleGraph (orbitRel.Quotient G P) where
  Adj i j := i ≠ j ∧ ∃ p q : P, Quotient.mk _ p = i ∧ Quotient.mk _ q = j ∧ X.Crosses p q
  symm := ⟨fun _ _ ⟨h, p, q, hp, hq, hc⟩ => ⟨h.symm, q, p, hq, hp, hc.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (G X) in
/-- The letter of the step from a vertex across a hyperplane: the orbit of the hyperplane and
the side of the far end. -/
noncomputable def stepLetter (v : V) (p : P) : orbitRel.Quotient G P × Bool :=
  (Quotient.mk _ p, !X.side (Quotient.mk (orbitRel G P) p).out ((orbitShift G p)⁻¹ • v))

variable (G X) in
/-- The word read along a path without repetitions. -/
noncomputable def pathWord (v : V) (l : List P) : List (orbitRel.Quotient G P × Bool) :=
  l.map (stepLetter G X v)

namespace IsSpecialAction

variable (h : IsSpecialAction G X)
include h

/-- Crossing hyperplanes lie in different orbits. -/
theorem mk_ne_of_crosses {p q : P} (hpq : X.Crosses p q) :
    (Quotient.mk (orbitRel G P) p) ≠ Quotient.mk _ q := by
  intro e
  obtain ⟨g, hg⟩ := Quotient.exact e
  obtain ⟨u, hu, hu'⟩ := hpq.exists_nextTo
  exact hpq.ne (h.sameOrbit g u q p hu' hu hg).1.symm

/-- Crossing hyperplanes have adjacent orbits. -/
theorem adj_of_crosses {p q : P} (hpq : X.Crosses p q) :
    (orbitCrossingGraph G X).Adj (Quotient.mk _ p) (Quotient.mk _ q) :=
  ⟨h.mk_ne_of_crosses hpq, p, q, rfl, rfl, hpq⟩

/-- At a common vertex hyperplanes with adjacent orbits cross. -/
theorem crosses_of_adj {u : V} {p q : P} (hp : ∃ w, X.Step u p w) (hq : ∃ w, X.Step u q w)
    (ha : (orbitCrossingGraph G X).Adj (Quotient.mk _ p) (Quotient.mk _ q)) : X.Crosses p q := by
  obtain ⟨-, p', q', hp', hq', hc⟩ := ha
  obtain ⟨a, ha⟩ := Quotient.exact hp'
  obtain ⟨b, hb⟩ := Quotient.exact hq'
  subst ha hb
  refine h.crosses (b⁻¹ * a) u p q hp hq ?_
  have := hc.smul (G := G) h.smul_step b⁻¹
  rwa [smul_smul, inv_smul_smul] at this

/-- An element fixing a hyperplane keeps its sides. -/
theorem side_smul_of_smul_eq {g : G} {p : P} (hg : g • p = p) (v : V) :
    X.side p (g • v) = X.side p v := by
  obtain ⟨u, hu⟩ := h.used p
  exact (h.sameOrbit g u p p hu hu hg).2 v

/-- The side of a translated vertex can be read with any element carrying the chosen member of
the orbit to the hyperplane. -/
theorem stepLetter_smul (g : G) (v : V) (p : P) :
    stepLetter G X (g • v) (g • p) = stepLetter G X v p := by
  have e : Quotient.mk (orbitRel G P) (g • p) = Quotient.mk _ p := Quotient.sound ⟨g, rfl⟩
  refine Prod.ext e ?_
  have h₁ := orbitShift_smul (G := G) (g • p)
  rw [e] at h₁
  have h₂ := orbitShift_smul (G := G) p
  have hfix : ((orbitShift G (g • p))⁻¹ * g * orbitShift G p) •
      (Quotient.mk (orbitRel G P) p).out = (Quotient.mk (orbitRel G P) p).out := by
    rw [mul_smul, mul_smul, h₂, inv_smul_eq_iff, h₁]
  have := h.side_smul_of_smul_eq hfix ((orbitShift G p)⁻¹ • v)
  rw [mul_smul, smul_inv_smul, mul_smul] at this
  simp only [stepLetter, e, this]

/-- The letters of one hyperplane from two vertices agree when these are on one side of it. -/
theorem stepLetter_eq_iff {v w : V} {p : P} :
    stepLetter G X v p = stepLetter G X w p ↔ X.side p v = X.side p w := by
  simp only [stepLetter, Prod.mk.injEq, true_and, Bool.not_inj_iff]
  have := side_smul_eq_iff h.smul_step (orbitShift G p)⁻¹ p v w
  rwa [inv_smul_eq_iff.2 (orbitShift_smul (G := G) p).symm] at this

/-- The letters of one hyperplane from opposite sides are inverse. -/
theorem stepLetter_of_side_ne {v w : V} {p : P} (hne : X.side p v ≠ X.side p w) :
    stepLetter G X v p = letterInv (stepLetter G X w p) := by
  refine Prod.ext rfl ?_
  have := mt (h.stepLetter_eq_iff (v := v) (w := w) (p := p)).1 hne
  simp only [stepLetter, Prod.mk.injEq, true_and] at this
  simp only [stepLetter, letterInv]
  revert this
  generalize X.side (Quotient.mk (orbitRel G P) p).out ((orbitShift G p)⁻¹ • v) = a
  generalize X.side (Quotient.mk (orbitRel G P) p).out ((orbitShift G p)⁻¹ • w) = b
  cases a <;> cases b <;> simp

/-- A step changes only the letters of its own hyperplane. -/
theorem stepLetter_of_step {u v : V} {p q : P} (hs : X.Step u p v) (hq : q ≠ p) :
    stepLetter G X v q = stepLetter G X u q :=
  h.stepLetter_eq_iff.2 (hs.side_eq hq).symm

/-- The word of a path does not change across a step that it avoids. -/
theorem pathWord_of_step {u v : V} {p : P} (hs : X.Step u p v) {l : List P} (hl : p ∉ l) :
    pathWord G X v l = pathWord G X u l :=
  List.map_congr_left fun _ hq => h.stepLetter_of_step hs fun e => hl (e ▸ hq)

/-- The word of a path without repetitions, read step by step. -/
theorem pathWord_cons {u v : V} {p : P} {l : List P} (hs : X.Step u p v) (hl : p ∉ l) :
    pathWord G X u (p :: l) = stepLetter G X u p :: pathWord G X v l := by
  rw [h.pathWord_of_step hs hl]
  rfl

/-- The word of a translated path. -/
theorem pathWord_smul (g : G) (v : V) (l : List P) :
    pathWord G X (g • v) (l.map (g • ·)) = pathWord G X v l := by
  simp only [pathWord, List.map_map]
  exact List.map_congr_left fun p _ => h.stepLetter_smul g v p

/-- Geodesics with the same ends have words that differ by shuffles. -/
theorem shuffle_pathWord {v w : V} {l l' : List P} (hl : X.IsPath v l w) (hnd : l.Nodup)
    (hl' : X.IsPath v l' w) (hnd' : l'.Nodup) :
    Shuffle (orbitCrossingGraph G X) (pathWord G X v l) (pathWord G X v l') := by
  induction l' generalizing v l with
  | nil =>
    have : l = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq =>
      hl.side_ne_of_mem hnd hq (hl'.side_eq_of_notMem List.not_mem_nil)
    subst this
    rfl
  | cons p l' ih =>
    cases hl' with
    | @cons _ u _ _ _ hvu hu =>
      have hp : p ∈ l :=
        hl.mem_of_side_ne ((IsPath.cons hvu hu).side_ne_of_mem hnd' List.mem_cons_self)
      obtain ⟨m, m₂, rfl⟩ := List.append_of_mem hp
      obtain ⟨c, hm, hc⟩ := hl.split
      cases hc with
      | @cons _ d _ _ _ hcd hd =>
        obtain ⟨hmnd, hpm₂, hdisj⟩ := List.nodup_append.1 hnd
        have hpm : p ∉ m := fun hq => hdisj p hq p List.mem_cons_self rfl
        have hcr : ∀ q ∈ m, X.Crosses p q := fun q hq =>
          crosses_of_step_path_step hvu.symm hm hcd hpm hmnd hq
        -- carry the step at `p` back along `m`
        have hmove : ∀ {a z : V} {k : List P}, X.IsPath a k z → (∀ q ∈ k, X.Crosses p q) →
            ∀ {b y : V}, X.Step a p b → X.Step z p y → X.IsPath b k y := by
          intro a z k hk
          induction hk with
          | nil => intro _ b y hb hy; exact (hb.right_unique hy) ▸ IsPath.nil _
          | @cons a a' _ q k hs _ ihk =>
            intro hcross b y hb hy
            obtain ⟨x, hbx, hx⟩ :=
              exists_step_square hb.symm hs (hcross q List.mem_cons_self)
            exact IsPath.cons hbx
              (ihk (fun q hq => hcross q (List.mem_cons_of_mem _ hq)) hx.symm hy)
        have hnd₂ : (m ++ m₂).Nodup := List.nodup_append.2
          ⟨hmnd, (List.nodup_cons.1 hpm₂).2, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem _ hy)⟩
        have hshuf : Shuffle (orbitCrossingGraph G X) (pathWord G X v (m ++ p :: m₂))
            (pathWord G X v (p :: (m ++ m₂))) := by
          simp only [pathWord, List.map_append, List.map_cons]
          clear hl hd hnd hdisj hnd₂ hm hpm hmnd hmove hp
          induction m with
          | nil => exact .refl _
          | cons q m ihm =>
            refine (Shuffle.cons _ (ihm fun r hr => hcr r (List.mem_cons_of_mem _ hr))).trans ?_
            exact .swap _ _ _ (h.adj_of_crosses (hcr q List.mem_cons_self).symm)
        refine hshuf.trans ?_
        have hpn : p ∉ m ++ m₂ := by simp [hpm, (List.nodup_cons.1 hpm₂).1]
        rw [h.pathWord_cons hvu hpn, h.pathWord_cons hvu (List.nodup_cons.1 hnd').1]
        exact .cons _ (ih ((hmove hm hcr hvu hcd).append hd) hnd₂ hu (List.nodup_cons.1 hnd').2)

/-- Along hyperplanes whose orbits are adjacent to that of a hyperplane at the start, that
hyperplane stays next to the path. -/
theorem exists_step_of_adj {u : V} {p : P} {m : List P} {z : V} (hm : X.IsPath u m z)
    (hu : ∃ w, X.Step u p w)
    (hadj : ∀ r ∈ m, (orbitCrossingGraph G X).Adj (Quotient.mk _ r) (Quotient.mk _ p)) :
    ∃ w, X.Step z p w := by
  induction hm with
  | nil => exact hu
  | @cons a b _ r m hs _ ih =>
    obtain ⟨w, hw⟩ := hu
    have hc := h.crosses_of_adj ⟨b, hs⟩ ⟨w, hw⟩ (hadj r List.mem_cons_self)
    obtain ⟨x, -, hx⟩ := exists_step_square hw.symm hs hc.symm
    exact ih ⟨x, hx.symm⟩ fun r hr => hadj r (List.mem_cons_of_mem _ hr)

/-- The word of a geodesic is reduced. -/
theorem reduced_pathWord {v w : V} {l : List P} (hl : X.IsPath v l w) (hnd : l.Nodup) :
    Reduced (orbitCrossingGraph G X) (pathWord G X v l) := by
  induction hl with
  | nil => exact reduced_nil
  | @cons v u w p l hs hu ih =>
    obtain ⟨hpl, hndl⟩ := List.nodup_cons.1 hnd
    rw [h.pathWord_cons hs hpl]
    refine reduced_cons.2 ⟨ih hndl, ?_⟩
    rcases e : takeLetter (orbitCrossingGraph G X) (letterInv (stepLetter G X v p))
      (pathWord G X u l) with _ | w'
    · rfl
    exfalso
    obtain ⟨a, b, hab, -, ha⟩ := exists_of_takeLetter e
    obtain ⟨m, m', rfl, rfl, hm'⟩ := List.map_eq_append_iff.1 hab
    obtain ⟨q, m₂, rfl, hq, rfl⟩ := List.map_eq_cons_iff.1 hm'
    have hqp : Quotient.mk (orbitRel G P) q = Quotient.mk _ p := congrArg Prod.fst hq
    obtain ⟨z, hz, hz'⟩ := hu.split
    cases hz' with
    | @cons _ y _ _ _ hzy _ =>
      obtain ⟨g, hg⟩ := Quotient.exact hqp
      have := h.sameOrbit g z p q
        (h.exists_step_of_adj hz ⟨v, hs.symm⟩ fun r hr => ha _ (List.mem_map_of_mem hr))
        ⟨y, hzy⟩ hg
      exact hpl (List.mem_append_right _ (this.1 ▸ List.mem_cons_self))

/-- A shuffle of the word of a geodesic is the word of a geodesic with the same ends. -/
theorem exists_path_of_shuffle {a b : List (orbitRel.Quotient G P × Bool)}
    (hab : Shuffle (orbitCrossingGraph G X) a b) :
    ∀ {v w : V} {l : List P}, X.IsPath v l w → l.Nodup → pathWord G X v l = a →
      ∃ l', X.IsPath v l' w ∧ l'.Nodup ∧ l'.Perm l ∧ pathWord G X v l' = b := by
  induction hab with
  | refl a => exact fun {v w l} hl hnd e => ⟨l, hl, hnd, .refl _, e⟩
  | @cons x a b _ ih =>
    intro v w l hl hnd e
    cases hl with
    | nil => simp [pathWord] at e
    | @cons _ u _ p l hs hu =>
      obtain ⟨hpl, hndl⟩ := List.nodup_cons.1 hnd
      rw [h.pathWord_cons hs hpl, List.cons.injEq] at e
      obtain ⟨l', hl', hnd', hperm, hw⟩ := ih hu hndl e.2
      have hpl' : p ∉ l' := fun hp => hpl (hperm.subset hp)
      exact ⟨p :: l', IsPath.cons hs hl', List.nodup_cons.2 ⟨hpl', hnd'⟩, hperm.cons p,
        by rw [h.pathWord_cons hs hpl', hw, e.1]⟩
  | swap x y a hxy =>
    intro v w l hl hnd e
    simp only [pathWord, List.map_eq_cons_iff] at e
    obtain ⟨p, l, rfl, hp, q, l₂, rfl, hq, rfl⟩ := e
    cases hl with
    | @cons _ u _ _ _ hvu hu =>
      cases hu with
      | @cons _ z _ _ _ huz hz =>
        subst hp hq
        have hc := h.crosses_of_adj ⟨v, hvu.symm⟩ ⟨z, huz⟩ hxy
        obtain ⟨y, hvy, hyz⟩ := exists_step_square hvu huz hc
        exact ⟨q :: p :: l₂, .cons hvy (.cons hyz hz), (List.Perm.swap q p l₂).nodup_iff.1 hnd,
          .swap p q l₂, rfl⟩
  | trans _ _ ih₁ ih₂ =>
    intro v w l hl hnd e
    obtain ⟨l₁, h₁, hnd₁, hp₁, e₁⟩ := ih₁ hl hnd e
    obtain ⟨l₂, h₂, hnd₂, hp₂, e₂⟩ := ih₂ h₁ hnd₁ e₁
    exact ⟨l₂, h₂, hnd₂, hp₂.trans hp₁, e₂⟩

/-- The developing map: the vertices go onto a convex set of the right-angled Artin group of the
orbit crossing graph, equivariantly for an injective homomorphism. -/
theorem exists_convex_orbit (o : V) :
    ∃ (f : G →* (orbitCrossingGraph G X).RightAngledArtinGroup)
      (φ : V → (orbitCrossingGraph G X).RightAngledArtinGroup), Function.Injective f ∧
      φ o = 1 ∧ (∀ (g : G) v, φ (g • v) = f g * φ v) ∧
      ∀ a ∈ Set.range φ, ∀ b ∈ Set.range φ, ∀ m, Between a m b → m ∈ Set.range φ := by
  classical
  choose geo hgeo hgnd using fun v => X.exists_geodesic o v
  let φ : V → (orbitCrossingGraph G X).RightAngledArtinGroup := fun v =>
    wordProd _ (pathWord G X o (geo v))
  have hval : ∀ {v : V} {l : List P}, X.IsPath o l v → l.Nodup →
      φ v = wordProd _ (pathWord G X o l) := fun {v l} hl hnd =>
    (h.shuffle_pathWord (hgeo v) (hgnd v) hl hnd).wordProd_eq
  have hstep : ∀ {v p w}, X.Step v p w → φ w = φ v * letterVal _ (stepLetter G X v p) := by
    intro v p w hs
    by_cases hp : p ∈ geo v
    · have hne := (hgeo v).side_ne_of_mem (hgnd v) hp
      have hpw : p ∉ geo w := fun hpw => by
        have := (hgeo w).side_ne_of_mem (hgnd w) hpw
        have := hs.side_ne
        revert hne
        revert this
        cases hx : X.side p o <;> cases hy : X.side p v <;> cases hz : X.side p w <;> simp_all
      have := hval ((hgeo w).append (IsPath.cons hs.symm (IsPath.nil v)))
        (List.nodup_append.2 ⟨hgnd w, List.nodup_singleton _, by
          intro a ha b hb
          rw [List.mem_singleton.1 hb]
          exact fun e => hpw (e ▸ ha)⟩)
      rw [pathWord, List.map_append, wordProd_append, List.map_singleton, wordProd_cons,
        wordProd_nil, mul_one, h.stepLetter_of_side_ne (w := v) hne, letterVal_letterInv] at this
      rw [this, inv_mul_cancel_right]
      rfl
    · have := hval ((hgeo v).append (IsPath.cons hs (IsPath.nil w)))
        (List.nodup_append.2 ⟨hgnd v, List.nodup_singleton _, by
          intro a ha b hb
          rw [List.mem_singleton.1 hb]
          exact fun e => hp (e ▸ ha)⟩)
      rw [pathWord, List.map_append, wordProd_append, List.map_singleton, wordProd_cons,
        wordProd_nil, mul_one,
        h.stepLetter_eq_iff.2 ((hgeo v).side_eq_of_notMem hp)] at this
      exact this
  have hpath : ∀ {v w : V} {l : List P}, X.IsPath v l w → l.Nodup →
      φ w = φ v * wordProd _ (pathWord G X v l) := by
    intro v w l hl
    induction hl with
    | nil => simp [pathWord]
    | @cons v u w p l hs _ ih =>
      intro hnd
      rw [ih (List.nodup_cons.1 hnd).2, hstep hs, h.pathWord_cons hs (List.nodup_cons.1 hnd).1,
        wordProd_cons, mul_assoc]
  have ho : φ o = 1 := by
    rw [hval (IsPath.nil o) List.nodup_nil]
    rfl
  have hequiv : ∀ (g : G) v, φ (g • v) = φ (g • o) * φ v := fun g v => by
    rw [hpath ((hgeo v).smul h.smul_step g) ((hgnd v).map (MulAction.injective g)),
      h.pathWord_smul g]
  refine ⟨MonoidHom.mk' (fun g => φ (g • o)) (fun a b => ?_), φ, ?_, ho,
    fun g v => hequiv g v, ?_⟩
  · rw [mul_smul]
    exact hequiv a _
  · refine (injective_iff_map_eq_one _).2 fun g hg => h.free g o ?_
    change φ (g • o) = 1 at hg
    have hlen := (h.reduced_pathWord (hgeo (g • o)) (hgnd _)).length_eq
    rw [show wordProd _ (pathWord G X o (geo (g • o))) = 1 from hg, length_one, pathWord,
      List.length_map] at hlen
    have hp := hgeo (g • o)
    rw [List.length_eq_zero_iff.1 hlen.symm] at hp
    generalize g • o = z at hp ⊢
    cases hp
    rfl
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ m hm
    obtain ⟨l, hl, hnd⟩ := X.exists_geodesic v w
    have hr := h.reduced_pathWord hl hnd
    have hd : (φ v)⁻¹ * φ w = wordProd _ (pathWord G X v l) := by
      rw [hpath hl hnd, inv_mul_cancel_left]
    set s := normalWord ((φ v)⁻¹ * m)
    set t := normalWord (m⁻¹ * φ w)
    have hst : wordProd (orbitCrossingGraph G X) (pathWord G X v l) =
        wordProd (orbitCrossingGraph G X) (s ++ t) := by
      simp [s, t, ← hd, mul_assoc]
    have hred : Reduced _ (s ++ t) := reduced_of_length_eq (by
      rw [← hst, ← hd, List.length_append]
      exact Eq.symm hm)
    obtain ⟨l', hl', hnd', -, hw'⟩ :=
      h.exists_path_of_shuffle ((wordProd_eq_iff_shuffle hr hred).1 hst) hl hnd rfl
    obtain ⟨l₁, l₂, rfl, hs, -⟩ := List.map_eq_append_iff.1 hw'
    obtain ⟨x, hx, -⟩ := hl'.split
    refine ⟨x, ?_⟩
    rw [hpath hx (List.nodup_append.1 hnd').1, pathWord, hs]
    simp [s]

/-- In a word-hyperbolic group with a special cocompact action on a locally finite median graph
every quasiconvex subgroup is a virtual retract of a residually finite group, hence separable. -/
theorem isSeparable_of_isQuasiconvex [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (hG : Group.IsWordHyperbolic G)
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {H : Subgroup G}
    (hH : H.IsQuasiconvex S) : H.IsSeparable := by
  classical
  have : Finite (orbitRel.Quotient G P) := by
    refine Set.finite_univ_iff.1 ((Set.finite_iUnion fun ω : orbitRel.Quotient G V =>
      (hnext ω.out).image (Quotient.mk (orbitRel G P))).subset fun c _ => ?_)
    obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    obtain ⟨v, w, hvw⟩ := h.used p
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G V) v))
    refine Set.mem_iUnion.2 ⟨Quotient.mk _ v, g • p, ⟨g • w, ?_⟩, Quotient.sound ⟨g, rfl⟩⟩
    rw [← hg]
    exact h.smul_step g hvw
  obtain ⟨f, φ, hf, hφo, hφ, hconv⟩ := h.exists_convex_orbit (Classical.arbitrary V)
  have hG' : Group.HasRationalChain G :=
    (SimpleGraph.RightAngledArtinGroup.hasRationalChain (G := orbitCrossingGraph G X)).of_injective hf
  have : Group.ResiduallyFinite G := Group.residuallyFinite_iff_exists_finiteIndex.2 fun g hg => by
    obtain ⟨N, -, -, hnormal, hfin, hsep, -⟩ := hG'
    obtain ⟨n, hn⟩ := not_forall.1 (mt (hsep g) hg)
    have := hfin n
    exact ⟨N n, hfin n, hn⟩
  refine (isVirtualRetract_of_convex hf (C := Set.range φ)
    (fun g => ⟨g • Classical.arbitrary V, by rw [hφ, hφo, mul_one]⟩) hconv
    (F := Set.range fun ω : orbitRel.Quotient G V => φ ω.out) (Set.finite_range _) ?_
    hG hS hgen hH).isSeparable
  rintro _ ⟨v, rfl⟩
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G V) v))
  refine ⟨g⁻¹, _, ⟨Quotient.mk _ v, rfl⟩, ?_⟩
  change φ v = f g⁻¹ * φ (Quotient.mk (orbitRel G V) v).out
  rw [← hg, hφ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

end IsSpecialAction

end CubeComplex.HalfspaceSystem
