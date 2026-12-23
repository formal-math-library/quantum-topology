/-
The closed components in the interchange law of planar and vertical composition of cobordisms.
-/
import Canon.Lemmas.BarNatan.PlanarMapComp

/-!
# Planar composition and vertical composition: the closed components

Cobordisms `C i : O i → O' i` and `C' i : O' i → O'' i` placed into the holes of an arc diagram
`D` can be composed hole by hole first, or level by level first.  The closed components of the
first result are those of the `C i`, those of the `C' i` and the components that the gluing in a
hole closes off; the closed components of the second are those of the `C i`, those of the `C' i`
and the components that the gluing of the two levels closes off.  A component closed off by a
gluing consists of loops of the middle smoothing, and this file shows that the components
closed off by the gluing of the levels are exactly those closed off in the holes
(`BarNatan.ArcDiagram.mem_closedClasses_iff`, `BarNatan.ArcDiagram.midLoops_glueCls`), so that
the two lists of genera agree as soon as the genera of corresponding components do
(`BarNatan.ArcDiagram.map_comp_closed_of_glueGenus`).  With the additivity of the weight under
planar composition this gives the interchange law `BarNatan.ArcDiagram.map_comp`.
-/

namespace Relation

variable {V : Type*} {J : Type*} {W : J → Type*} {P : J → Type*}
  (T : V → V → Prop) (R : ∀ j, W j → W j → Prop) (κ : ∀ j, P j → W j) (ι : ∀ j, P j → V)

/-- A point of a larger piece that the first stage connects to no port is connected in the whole
only to points of the same larger piece, and to those the first stage connects it to. -/
theorem sigma_mk_eq_of_eqvGen_totalRel {j j' : J} {w : W j} {w' : W j'}
    (hw : ¬ ∃ p, EqvGen (R j) (κ j p) w)
    (h : EqvGen (totalRel T R κ ι) (Sum.inr ⟨j, w⟩) (Sum.inr ⟨j', w'⟩)) :
    (⟨j, Quotient.mk (EqvGen.setoid (R j)) w⟩ : Σ j, Quotient (EqvGen.setoid (R j))) =
      ⟨j', Quotient.mk (EqvGen.setoid (R j')) w'⟩ := by
  have h1 := EqvGen.eq_of_forall_eq (stageLabel T R κ ι)
    (fun _ _ => stageLabel_eq_of_totalRel T R κ ι) h
  by_cases hex : ∃ p, EqvGen (R j') (κ j' p) w'
  · simp only [stageLabel, dif_neg hw, dif_pos hex] at h1
    exact absurd h1 Sum.inr_ne_inl
  · simp only [stageLabel, dif_neg hw, dif_neg hex] at h1
    exact Sum.inr_injective h1

end Relation

namespace Finset

/-- The multiset of the values of a function over a finite set is the sum of the singletons of
these values. -/
theorem map_val_eq_sum_singleton {δ γ : Type*} (u : Finset δ) (e : δ → γ) :
    u.val.map e = ∑ a ∈ u, ({e a} : Multiset γ) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.bind_singleton]
  rfl

/-- A sum of multisets of values over finite sets is the multiset of values over a finite set
that the summed sets parametrize bijectively with the same values. -/
theorem sum_map_val_eq_map_val_of_bij {ι β γ : Type*} [Fintype ι] {α : ι → Type*}
    (s : ∀ i, Finset (α i)) (t : Finset β) (f : ∀ i, α i → γ) (g : β → γ) (φ : ∀ i, α i → β)
    (hφ : ∀ i, ∀ a ∈ s i, φ i a ∈ t)
    (hinj : ∀ i, ∀ a ∈ s i, ∀ i', ∀ a' ∈ s i', φ i a = φ i' a' →
      (⟨i, a⟩ : Sigma α) = ⟨i', a'⟩)
    (hsurj : ∀ b ∈ t, ∃ i, ∃ a ∈ s i, φ i a = b)
    (h : ∀ i, ∀ a ∈ s i, f i a = g (φ i a)) :
    ∑ i, (s i).val.map (f i) = t.val.map g := by
  rw [map_val_eq_sum_singleton t g,
    Finset.sum_congr rfl fun i _ => map_val_eq_sum_singleton (s i) (f i),
    ← Finset.sum_sigma Finset.univ s fun x => ({f x.1 x.2} : Multiset γ)]
  refine Finset.sum_bij (fun x _ => φ x.1 x.2) ?_ ?_ ?_ ?_
  · rintro ⟨i, a⟩ hx
    exact hφ i a (Finset.mem_sigma.1 hx).2
  · rintro ⟨i, a⟩ hx ⟨i', a'⟩ hx' hxx
    exact hinj i a (Finset.mem_sigma.1 hx).2 i' a' (Finset.mem_sigma.1 hx').2 hxx
  · intro b hb
    obtain ⟨i, a, ha, rfl⟩ := hsurj b hb
    exact ⟨⟨i, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i, ha⟩, rfl⟩
  · rintro ⟨i, a⟩ hx
    exact congrArg _ (h i a (Finset.mem_sigma.1 hx).2)

end Finset

namespace BarNatan

namespace Cobordism

variable {k : ℕ} {O' : Smoothing k}

/-- A loop of the middle smoothing, as a port of the stack of two cobordisms. -/
abbrev midLoop (O O'' : Smoothing k) (l : O'.Loop) : Mid O O' O'' :=
  Sum.inr (Sum.inr (Sum.inl l))

/-- The glued components through two glued ports of a stack are the same. -/
theorem glueCls_eq_of_glue {O O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'')
    {z z' : Mid O O' O''} (h : (C.glue C').r z z') : C.glueCls C' z = C.glueCls C' z' :=
  Finset.filter_congr fun _ _ =>
    ⟨fun hz => (C.glue C').trans ((C.glue C').symm h) hz, fun hz => (C.glue C').trans h hz⟩

/-- A port of a stack is a port of the composite or a loop of the middle smoothing. -/
theorem exists_eq_keepPort_or_midLoop {O O'' : Smoothing k} (z : Mid O O' O'') :
    (∃ x, z = keepPort O' x) ∨ ∃ l, z = midLoop O O'' l := by
  rcases z with a | l | l | l
  · exact Or.inl ⟨Sum.inl a, rfl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
  · exact Or.inr ⟨l, rfl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr l), rfl⟩

/-- The glued components of a stack that contain no port of the composite: the components that
the gluing closes off. -/
def closedClasses {O O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'') :
    Finset (Finset (Mid O O' O'')) :=
  (Finset.univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K

/-- The components that a gluing closes off are the glued components through the loops of the
middle smoothing that are glued to no port of the composite. -/
theorem mem_closedClasses_iff {O O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'')
    (K : Finset (Mid O O' O'')) :
    K ∈ C.closedClasses C' ↔ ∃ l : O'.Loop,
      (∀ x, ¬ (C.glue C').r (midLoop O O'' l) (keepPort O' x)) ∧
        K = C.glueCls C' (midLoop O O'' l) := by
  simp only [closedClasses, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, rfl⟩, hK⟩
    rcases exists_eq_keepPort_or_midLoop z with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · exact absurd ((mem_glueCls C C').2 ((C.glue C').refl _)) (hK x)
    · exact ⟨l, fun x hx => hK x ((mem_glueCls C C').2 hx), rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨_, rfl⟩, fun x hx => hl x ((mem_glueCls C C').1 hx)⟩

end Cobordism

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {O O' O'' : ∀ i, Smoothing (ks i)}

/-- A loop of the middle smoothing in the hole `i`, as a port of the stack of the two levels. -/
abbrev midLoop (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) (i : ι)
    (l : (O' i).Loop) : Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O'') :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))))

/-- The ports of the stack of the two levels that are loops of the middle smoothing in the hole
`i` belonging to the set `K` of ports of the stack in that hole. -/
def midLoops (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) (i : ι)
    (K : Finset (Cobordism.Mid (O i) (O' i) (O'' i))) :
    Finset (Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O'')) :=
  (Finset.univ.filter fun l : (O' i).Loop => Cobordism.midLoop (O i) (O'' i) l ∈ K).image
    (D.midLoop O O' O'' i)

variable (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
  (C' : ∀ i, Cobordism (O' i) (O'' i))

/-- A loop of the middle smoothing in a hole, seen in the stack of the two levels and in the
stack of that hole, lies on one component of the surface with two levels. -/
theorem levelGlue_levelMid_midLoop (i : ι) (l : (O' i).Loop) :
    (D.levelGlue C C').r (D.levelMid O O' O'' (D.midLoop O O' O'' i l))
      (D.totalLevel O O' O'' (Sum.inr ⟨i, Cobordism.midLoop (O i) (O'' i) l⟩)) :=
  D.levelGlue_inl C C' (Relation.EqvGen.rel _ _
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))

/-- A loop of the middle smoothing in a hole is glued to a port of the composite of the two
levels exactly when, in the surface of the stacks, it lies on the component of that port. -/
theorem glue_midLoop_keepPort_iff (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (i : ι) (l : (O' i).Loop) (x : Port (D.smoothing O) (D.smoothing O'')) :
    ((D.map C).glue (D.map C')).r (D.midLoop O O' O'' i l)
        (Cobordism.keepPort (D.smoothing O') x) ↔
      (D.holeGlue C C').r (Sum.inr ⟨i, Cobordism.midLoop (O i) (O'' i) l⟩)
        (Sum.inl (D.outPort O O'' x)) := by
  rw [glue_iff_levelGlue, holeGlue_iff_levelGlue D C C' hO']
  exact ⟨fun h => (D.levelGlue C C').trans
      ((D.levelGlue C C').symm (D.levelGlue_levelMid_midLoop C C' i l)) h,
    fun h => (D.levelGlue C C').trans (D.levelGlue_levelMid_midLoop C C' i l) h⟩

/-- Two loops of the middle smoothing in holes are glued in the stack of the two levels exactly
when they lie on one component of the surface of the stacks. -/
theorem glue_midLoop_midLoop_iff (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (i : ι) (l : (O' i).Loop) (i' : ι) (l' : (O' i').Loop) :
    ((D.map C).glue (D.map C')).r (D.midLoop O O' O'' i l) (D.midLoop O O' O'' i' l') ↔
      (D.holeGlue C C').r (Sum.inr ⟨i, Cobordism.midLoop (O i) (O'' i) l⟩)
        (Sum.inr ⟨i', Cobordism.midLoop (O i') (O'' i') l'⟩) := by
  rw [glue_iff_levelGlue, holeGlue_iff_levelGlue D C C' hO']
  exact ⟨fun h => (D.levelGlue C C').trans
      ((D.levelGlue C C').symm (D.levelGlue_levelMid_midLoop C C' i l))
      ((D.levelGlue C C').trans h (D.levelGlue_levelMid_midLoop C C' i' l')),
    fun h => (D.levelGlue C C').trans (D.levelGlue_levelMid_midLoop C C' i l)
      ((D.levelGlue C C').trans h
        ((D.levelGlue C C').symm (D.levelGlue_levelMid_midLoop C C' i' l')))⟩

/-- A port of the stack of the two levels is glued to a port of their composite, or is a loop of
the middle smoothing in a hole. -/
theorem exists_glue_keepPort_or_eq_midLoop
    (z : Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O'')) :
    (∃ x, ((D.map C).glue (D.map C')).r z (Cobordism.keepPort (D.smoothing O') x)) ∨
      ∃ i l, z = D.midLoop O O' O'' i l := by
  rcases z with q | l | (l0 | ⟨i, l⟩ | γ) | l
  · exact Or.inl ⟨Sum.inl q, ((D.map C).glue (D.map C')).refl _⟩
  · exact Or.inl ⟨Sum.inr (Sum.inl l), ((D.map C).glue (D.map C')).refl _⟩
  · refine Or.inl ⟨Sum.inr (Sum.inl (Sum.inl l0)), ((D.map C).glue (D.map C')).symm ?_⟩
    exact Cobordism.glue_lowPort (D.map C) (D.map C') (p := Sum.inr (Sum.inl (Sum.inl l0)))
      (q := Sum.inr (Sum.inr (Sum.inl l0)))
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l0, rfl, rfl⟩))))
  · exact Or.inr ⟨i, l, rfl⟩
  · left
    obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    have h1 : (D.mapGlue C).r (D.topLoop O O' (Sum.inr (Sum.inr γ))) (D.seamVertex O O' z) :=
      Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨γ, z, hz, rfl, rfl⟩)
    rcases D.exists_mapGlue_seamVertex C z with ⟨q, hq⟩ | ⟨γ₀, hγ₀⟩
    · exact ⟨Sum.inl q, ((D.map C).glue (D.map C')).symm
        (Cobordism.glue_lowPort (D.map C) (D.map C') (p := Sum.inl q)
          (q := Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))
          ((D.mapGlue C).trans hq ((D.mapGlue C).symm h1)))⟩
    · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr γ₀))), ((D.map C).glue (D.map C')).symm
        (Cobordism.glue_lowPort (D.map C) (D.map C') (p := Sum.inr (Sum.inl (Sum.inr (Sum.inr γ₀))))
          (q := Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))
          ((D.mapGlue C).trans hγ₀ ((D.mapGlue C).symm h1)))⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr l), ((D.map C).glue (D.map C')).refl _⟩

/-- A loop of the middle smoothing in a hole that is glued, in the stack of that hole, to no port
of the composite is glued, in the stack of the two levels, to no port of their composite. -/
theorem not_glue_midLoop_keepPort (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    {i : ι} {l : (O' i).Loop}
    (hl : ∀ p, ¬ ((C i).glue (C' i)).r (Cobordism.midLoop (O i) (O'' i) l)
      (Cobordism.keepPort (O' i) p))
    (x : Port (D.smoothing O) (D.smoothing O'')) :
    ¬ ((D.map C).glue (D.map C')).r (D.midLoop O O' O'' i l)
      (Cobordism.keepPort (D.smoothing O') x) := by
  intro hx
  rw [D.glue_midLoop_keepPort_iff C C' hO'] at hx
  obtain ⟨p, hp, -⟩ := (Relation.eqvGen_totalRel_inr_inl_iff _ _ _ _ _ _).1 hx
  exact hl p (((C i).glue (C' i)).symm hp)

/-- A loop of the middle smoothing in a hole that is glued, in the stack of the two levels, to no
port of their composite is glued, in the stack of that hole, to no port of the composite. -/
theorem not_glue_holeMidLoop_keepPort
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q) {i : ι} {l : (O' i).Loop}
    (hl : ∀ x, ¬ ((D.map C).glue (D.map C')).r (D.midLoop O O' O'' i l)
      (Cobordism.keepPort (D.smoothing O') x))
    (p : Port (O i) (O'' i)) :
    ¬ ((C i).glue (C' i)).r (Cobordism.midLoop (O i) (O'' i) l)
      (Cobordism.keepPort (O' i) p) := by
  intro hp
  obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort (fun i => (C i).comp (C' i)) (D.holePort O O'' i p)
  have h1 := (D.mapGlue_comp_iff_holeGlue C C' _ _).1 ((D.mapGlue _).symm hx)
  refine hl x ((D.glue_midLoop_keepPort_iff C C' hO' i l x).2 ?_)
  exact (D.holeGlue C C').trans (D.holeGlue_inr C C' hp)
    ((D.holeGlue C C').trans ((D.holeGlue C C').symm (D.holeGlue_port C C' i p))
      ((D.holeGlue C C').symm h1))

/-- Loops of the middle smoothing in holes that are glued in the stack of the two levels, the
first being glued to no port of the composite in its hole, lie in the same hole and are glued in
the stack of that hole. -/
theorem sigma_mk_eq_of_glue_midLoop (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    {i : ι} {l : (O' i).Loop} {i' : ι} {l' : (O' i').Loop}
    (hl : ∀ p, ¬ ((C i).glue (C' i)).r (Cobordism.midLoop (O i) (O'' i) l)
      (Cobordism.keepPort (O' i) p))
    (h : ((D.map C).glue (D.map C')).r (D.midLoop O O' O'' i l) (D.midLoop O O' O'' i' l')) :
    (⟨i, Quotient.mk ((C i).glue (C' i)) (Cobordism.midLoop (O i) (O'' i) l)⟩ :
        Σ i, Quotient ((C i).glue (C' i))) =
      ⟨i', Quotient.mk ((C i').glue (C' i')) (Cobordism.midLoop (O i') (O'' i') l')⟩ :=
  Relation.sigma_mk_eq_of_eqvGen_totalRel _ _ _ _
    (fun ⟨p, hp⟩ => hl p (((C i).glue (C' i)).symm hp))
    ((D.glue_midLoop_midLoop_iff C C' hO' i l i' l').1 h)

/-- **The components closed off by the gluing of the levels.**  The component through a loop of
the middle smoothing in a hole that is glued to no port of the composite in that hole consists,
in the stack of the two levels, of the loops of its component in the stack of the hole. -/
theorem midLoops_glueCls (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    {i : ι} {l : (O' i).Loop}
    (hl : ∀ p, ¬ ((C i).glue (C' i)).r (Cobordism.midLoop (O i) (O'' i) l)
      (Cobordism.keepPort (O' i) p)) :
    D.midLoops O O' O'' i ((C i).glueCls (C' i) (Cobordism.midLoop (O i) (O'' i) l)) =
      (D.map C).glueCls (D.map C') (D.midLoop O O' O'' i l) := by
  ext w
  simp only [midLoops, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Cobordism.mem_glueCls]
  constructor
  · rintro ⟨l', h, rfl⟩
    exact (D.glue_midLoop_midLoop_iff C C' hO' i l i l').2 (D.holeGlue_inr C C' h)
  · intro h
    rcases D.exists_glue_keepPort_or_eq_midLoop C C' w with ⟨x, hx⟩ | ⟨i', l', rfl⟩
    · exact absurd (((D.map C).glue (D.map C')).trans h hx)
        (D.not_glue_midLoop_keepPort C C' hO' hl x)
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (D.sigma_mk_eq_of_glue_midLoop C C' hO' hl h)
      exact ⟨l', Quotient.exact (eq_of_heq h2), rfl⟩

/-- The components that the gluing of the two levels closes off are the components through the
loops of the middle smoothing in the holes that are glued to no port of the composite in their
hole. -/
theorem mem_closedClasses_iff (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (K : Finset (Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O''))) :
    K ∈ (D.map C).closedClasses (D.map C') ↔ ∃ (i : ι) (l : (O' i).Loop),
      (∀ p, ¬ ((C i).glue (C' i)).r (Cobordism.midLoop (O i) (O'' i) l)
        (Cobordism.keepPort (O' i) p)) ∧
        K = (D.map C).glueCls (D.map C') (D.midLoop O O' O'' i l) := by
  simp only [Cobordism.closedClasses, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨z, rfl⟩, hK⟩
    rcases D.exists_glue_keepPort_or_eq_midLoop C C' z with ⟨x, hx⟩ | ⟨i, l, rfl⟩
    · exact absurd ((Cobordism.mem_glueCls _ _).2 hx) (hK x)
    · exact ⟨i, l, D.not_glue_holeMidLoop_keepPort C C' hO'
        (fun x hx => hK x ((Cobordism.mem_glueCls _ _).2 hx)), rfl⟩
  · rintro ⟨i, l, hl, rfl⟩
    exact ⟨⟨_, rfl⟩, fun x hx => D.not_glue_midLoop_keepPort C C' hO' hl x
      ((Cobordism.mem_glueCls _ _).1 hx)⟩

/-- **The interchange law, on closed components.**  Composing hole by hole and composing level by
level give the same closed components, provided that each component closed off by the gluing in a
hole has the same genus as the component it forms in the gluing of the levels. -/
theorem map_comp_closed_of_glueGenus (D : ArcDiagram ι ks k)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (C' : ∀ i, Cobordism (O' i) (O'' i))
    (hg : ∀ (i : ι) (l : (O' i).Loop),
      (∀ x, ¬ ((C i).glue (C' i)).r (Sum.inr (Sum.inr (Sum.inl l))) (Cobordism.keepPort (O' i) x)) →
      (D.map C).glueGenus (D.map C') ((D.map C).glueCls (D.map C')
          (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) =
        (C i).glueGenus (C' i) ((C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l))))) :
    (D.map fun i => (C i).comp (C' i)).closed = ((D.map C).comp (D.map C')).closed := by
  change ∑ i, ((C i).closed + (C' i).closed +
      ((C i).closedClasses (C' i)).val.map ((C i).glueGenus (C' i))) =
    ∑ i, (C i).closed + ∑ i, (C' i).closed +
      ((D.map C).closedClasses (D.map C')).val.map ((D.map C).glueGenus (D.map C'))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_map_val_eq_map_val_of_bij _ _ _ _ (D.midLoops O O' O'') ?_ ?_ ?_ ?_
  · intro i K hK
    obtain ⟨l, hl, rfl⟩ := (Cobordism.mem_closedClasses_iff _ _ _).1 hK
    rw [D.midLoops_glueCls C C' hO' hl]
    exact (D.mem_closedClasses_iff C C' hO' _).2 ⟨i, l, hl, rfl⟩
  · intro i K hK i' K' hK' hKK
    obtain ⟨l, hl, rfl⟩ := (Cobordism.mem_closedClasses_iff _ _ _).1 hK
    obtain ⟨l', hl', rfl⟩ := (Cobordism.mem_closedClasses_iff _ _ _).1 hK'
    rw [D.midLoops_glueCls C C' hO' hl, D.midLoops_glueCls C C' hO' hl'] at hKK
    have h1 : ((D.map C).glue (D.map C')).r (D.midLoop O O' O'' i l)
        (D.midLoop O O' O'' i' l') := by
      rw [← Cobordism.mem_glueCls, hKK, Cobordism.mem_glueCls]
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (D.sigma_mk_eq_of_glue_midLoop C C' hO' hl h1)
    rw [Cobordism.glueCls_eq_of_glue _ _ (Quotient.exact (eq_of_heq h2))]
  · intro K hK
    obtain ⟨i, l, hl, rfl⟩ := (D.mem_closedClasses_iff C C' hO' _).1 hK
    exact ⟨i, _, (Cobordism.mem_closedClasses_iff _ _ _).2 ⟨l, hl, rfl⟩,
      D.midLoops_glueCls C C' hO' hl⟩
  · intro i K hK
    obtain ⟨l, hl, rfl⟩ := (Cobordism.mem_closedClasses_iff _ _ _).1 hK
    rw [D.midLoops_glueCls C C' hO' hl]
    exact (hg i l hl).symm

/-- **The interchange law of planar and vertical composition.**  In an arc diagram with a
checkerboard typing, placing the composites of the cobordisms `C i` and `C' i` into the holes
gives the composite of the cobordism with the `C i` in the holes and the cobordism with the
`C' i` in the holes, as soon as the smoothings placed into the holes give crossingless results
at the three levels. -/
theorem map_comp (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool) (ht : D.IsCheckerboard t)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (hO'' : ∀ q, (D.smoothing O'').pair q = D.smoothingPair O'' q)
    (C : ∀ i, Cobordism (O i) (O' i)) (C' : ∀ i, Cobordism (O' i) (O'' i)) :
    D.map (fun i => (C i).comp (C' i)) = (D.map C).comp (D.map C') :=
  D.map_comp_of_weight C C' (D.weight_map t ht hO hO' C) (D.weight_map t ht hO' hO'' C')
    (D.weight_map t ht hO hO'' fun i => (C i).comp (C' i)) hO'
    (D.map_comp_closed_of_glueGenus hO' C C' fun i l hl =>
      D.glueGenus_map_of_hole C C' (D.weight_map t ht hO hO' C) (D.weight_map t ht hO' hO'' C')
        hO' i l hl)

end ArcDiagram

end BarNatan
