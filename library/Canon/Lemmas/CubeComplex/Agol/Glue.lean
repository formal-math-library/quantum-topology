/-
Gluing two copies of an assembly along a pairing of its facets.
-/
import Canon.Lemmas.CubeComplex.Agol.FacetType

/-!
# Gluing one colour

An equivariant bijection of the facets of colour `j` that reverses types glues two copies of an
assembly at level `j + 1`, each facet of the first to its image in the second, into an assembly
at level `j`. As every new edge changes the copy and the group keeps it, no cube is mapped to
itself.
-/

open MulAction

universe u

namespace CubeComplex.Agol

/-- Two copies of a set. -/
@[ext]
structure Double (S : Type u) : Type u where
  /-- The point. -/
  block : S
  /-- The copy. -/
  copy : Bool

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]
  {D : GluingSetting G V P W} {n j : ℕ} {S : Type u} [MulAction G S]

instance doubleMulAction : MulAction G (Double S) where
  smul g x := ⟨g • x.block, x.copy⟩
  one_smul x := Double.ext (one_smul G x.block) rfl
  mul_smul g h x := Double.ext (mul_smul g h x.block) rfl

namespace Assembly

variable (A : Assembly D n (j + 1) S) (F : A.Facet ≃ A.Facet)

/-- The facet glued to the facet through `e` of the copy `b`. -/
def partner (e : A.FacetElem) (b : Bool) : A.Facet :=
  if b then F.symm (A.facetOf e) else F (A.facetOf e)

/-- A new edge: it joins the two copies, from a facet to its partner. -/
def Glued (x : Double S) (p : P) (y : Double S) : Prop :=
  x.copy ≠ y.copy ∧ D.X.Step (A.proj x.block) p (A.proj y.block) ∧
    ∃ e e' : A.FacetElem, e.1 = (x.block, p) ∧ e'.1 = (y.block, p) ∧
      A.facetOf e' = A.partner F e x.copy

/-- An edge of the glued assembly. -/
def GlueNext (x : Double S) (p : P) (y : Double S) : Prop :=
  (x.copy = y.copy ∧ A.next x.block p y.block) ∨ A.Glued F x p y

variable {A F}

theorem Glued.symm {x y : Double S} {p : P} (h : A.Glued F x p y) : A.Glued F y p x := by
  obtain ⟨hne, hstep, e, e', he, he', hp⟩ := h
  refine ⟨hne.symm, hstep.symm, e', e, he', he, ?_⟩
  have hy : y.copy = !x.copy := Bool.eq_not_of_ne hne.symm
  revert hp
  rw [hy, partner, partner]
  cases x.copy <;> intro hp <;> simp [hp]

theorem GlueNext.symm {x y : Double S} {p : P} (h : A.GlueNext F x p y) :
    A.GlueNext F y p x :=
  h.imp (fun h => ⟨h.1.symm, A.next_symm h.2⟩) Glued.symm

theorem Glued.col_eq {x y : Double S} {p : P} (h : A.Glued F x p y) :
    (A.col x.block (D.wall p) : ℕ) = j := by
  obtain ⟨-, -, e, -, he, -, -⟩ := h
  have := e.2.2
  rwa [he] at this

theorem Glued.right_unique {x y y' : Double S} {p : P} (h : A.Glued F x p y)
    (h' : A.Glued F x p y') : y = y' := by
  obtain ⟨hne, hstep, e, e₁, he, he₁, hp⟩ := h
  obtain ⟨hne', hstep', e₀, e₂, he₀, he₂, hp'⟩ := h'
  obtain rfl : e = e₀ := Subtype.ext (he.trans he₀.symm)
  have := A.elem_eq_of_facetOf_eq (hp.trans hp'.symm)
    (by rw [he₁, he₂]; exact hstep.right_unique hstep')
  refine Double.ext ?_ ((Bool.eq_not_of_ne hne.symm).trans (Bool.eq_not_of_ne hne'.symm).symm)
  exact (Prod.ext_iff.1 (he₁.symm.trans ((congrArg Subtype.val this).trans he₂))).1

variable (hFG : ∀ (g : G) φ, F (g • φ) = g • F φ)
  (hFτ : ∀ φ, A.facetType (F φ) = flipType D (A.facetType φ))

include hFτ

theorem exists_partner (e : A.FacetElem) (b : Bool) :
    ∃ e', A.facetOf e' = A.partner F e b ∧ e'.1.2 = e.1.2 ∧
      D.X.Step (A.proj e.1.1) e.1.2 (A.proj e'.1.1) ∧
      LowerAgree D.Γ (D.wall e.1.2) (A.col e.1.1) (A.col e'.1.1) := by
  have hsymm : ∀ φ, A.facetType (F.symm φ) = flipType D (A.facetType φ) := fun φ => by
    conv_rhs => rw [← F.apply_symm_apply φ, hFτ, flipType_involutive]
  have htype : A.facetType (A.partner F e b) =
      moveType (D := D) true (A.facetType (A.facetOf e)) := by
    cases b <;> simp [partner, moveType_true, hFτ, hsymm]
  obtain ⟨e', he', hp, hproj, hag⟩ := A.exists_elem_of_facetType_eq true htype
  obtain ⟨w, hw⟩ := e.2.1
  refine ⟨e', he', hp, ?_, hag⟩
  rw [hproj]
  simpa [GluingSetting.sideMove, GluingSetting.flipVertex_eq hw] using hw

theorem Glued.agree {x y : Double S} {p : P} (h : A.Glued F x p y) :
    LowerAgree D.Γ (D.wall p) (A.col x.block) (A.col y.block) := by
  obtain ⟨-, hstep, e, e', he, he', hp⟩ := h
  obtain ⟨e₁, he₁, -, hstep₁, hag⟩ := exists_partner hFτ e x.copy
  have hproj : A.proj e'.1.1 = A.proj e₁.1.1 :=
    Eq.trans (by rw [he'])
      (hstep.right_unique (by simpa [he] using hstep₁) : A.proj y.block = A.proj e₁.1.1)
  rw [← A.elem_eq_of_facetOf_eq (hp.trans he₁.symm) hproj] at hag
  simpa [he, he'] using hag

theorem exists_glueNext_iff (x : Double S) (p : P) :
    (∃ y, A.GlueNext F x p y) ↔
      (∃ w, D.X.Step (A.proj x.block) p w) ∧ j ≤ (A.col x.block (D.wall p) : ℕ) := by
  constructor
  · rintro ⟨y, ⟨-, h⟩ | h⟩
    · exact ⟨⟨_, A.step h⟩, le_trans (Nat.le_succ j) (A.le_col_of_next h)⟩
    · exact ⟨⟨_, h.2.1⟩, h.col_eq.ge⟩
  · rintro ⟨hnext, hle⟩
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨t, ht⟩ := (A.next_iff x.block p).2 ⟨hnext, hlt⟩
      exact ⟨⟨t, x.copy⟩, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨e', he', hp, hstep, -⟩ :=
        exists_partner hFτ (⟨(x.block, p), hnext, heq.symm⟩ : A.FacetElem) x.copy
      exact ⟨⟨e'.1.1, !x.copy⟩, Or.inr ⟨by simp, hstep, _, e', rfl, Prod.ext rfl hp, he'⟩⟩

/-- A new edge followed by an old edge with crossing hyperplanes spans a square. -/
theorem Glued.square {a b c : Double S} {p q : P} (h : A.Glued F a p b)
    (hcopy : b.copy = c.copy) (hbc : A.next b.block q c.block) (hpq : D.X.Crosses p q) :
    ∃ d : Double S, (a.copy = d.copy ∧ A.next a.block q d.block) ∧ A.Glued F d p c := by
  have hag := h.symm.agree hFτ
  obtain ⟨hne, hstep, e, e', he, he', hp⟩ := h
  have hb : (A.col b.block (D.wall p) : ℕ) = j := by simpa [he'] using e'.2.2
  have hcr : ∀ r ∈ [q], D.X.Crosses p r := fun r hr => List.mem_singleton.1 hr ▸ hpq
  have hpath : A.IsPath b.block [q] c.block :=
    HalfspaceSystem.LiftSystem.IsPath.cons hbc (HalfspaceSystem.LiftSystem.IsPath.nil _)
  have hmove : A.proj a.block = D.sideMove true p (A.proj b.block) := by
    simp [GluingSetting.sideMove, GluingSetting.flipVertex_eq hstep.symm]
  obtain ⟨hc, hcol, -⟩ := A.carry hpath hcr ⟨_, hstep.symm⟩ (by omega)
  obtain ⟨t, hat, hproj, hagt⟩ :=
    A.exists_parallel (b := true) hpath hcr ⟨_, hstep.symm⟩ hb hmove hag
  obtain ⟨hst, -⟩ := GluingSetting.sideMove_step true ⟨_, hstep.symm⟩ (A.step hbc) hpq
  rw [← hmove, ← hproj] at hst
  have hnext : A.next a.block q t := by
    have := hat.exists_lift_geodesic
      (HalfspaceSystem.IsPath.cons hst (HalfspaceSystem.IsPath.nil _)) (List.nodup_singleton q)
    cases this with
    | cons h₁ h₂ => cases h₂; exact h₁
  obtain ⟨w, hw⟩ := hc
  have hflip : A.proj t = w := by
    rw [hproj]; simp [GluingSetting.sideMove, GluingSetting.flipVertex_eq hw]
  have htp : D.X.Step (A.proj t) p (A.proj c.block) := hflip.symm ▸ hw.symm
  let d : A.FacetElem := ⟨(t, p), ⟨_, htp⟩, by rw [← hagt.apply_eq, hcol]; exact hb⟩
  let c' : A.FacetElem := ⟨(c.block, p), ⟨_, hw⟩, by rw [hcol]; exact hb⟩
  have hc' : A.facetOf c' = A.facetOf e' :=
    A.facetOf_eq_iff.2 ⟨by simp [c', he'],
      A.joined_equivalence.symm ⟨[q], by simpa [c', he'] using hpath⟩⟩
  have hd : A.facetOf d = A.facetOf e :=
    A.facetOf_eq_iff.2 ⟨by simp [d, he], A.joined_equivalence.symm
      (by simpa [d, he] using hat)⟩
  refine ⟨⟨t, a.copy⟩, ⟨rfl, hnext⟩, hcopy ▸ hne, htp, d, c', rfl, rfl, ?_⟩
  rw [hc', hp, partner, partner, hd]

/-- The lifts of edges in the glued assembly. -/
def glueLift : D.X.LiftSystem (Double S) where
  proj x := A.proj x.block
  next := A.GlueNext F
  step h := h.elim (fun h => A.step h.2) fun h => h.2.1
  next_symm := GlueNext.symm
  right_unique := by
    rintro x p y y' (⟨hc, h⟩ | h) (⟨hc', h'⟩ | h')
    · exact Double.ext (A.right_unique h h') (hc.symm.trans hc')
    · exact absurd (A.le_col_of_next h) (by rw [h'.col_eq]; omega)
    · exact absurd (A.le_col_of_next h') (by rw [h.col_eq]; omega)
    · exact h.right_unique h'
  next_square := by
    rintro a b c p q (⟨hc, h⟩ | h) (⟨hc', h'⟩ | h') hpq
    · obtain ⟨d, h₁, h₂⟩ := A.next_square h h' hpq
      exact ⟨⟨d, a.copy⟩, Or.inl ⟨rfl, h₁⟩, Or.inl ⟨hc.trans hc', h₂⟩⟩
    · obtain ⟨d, ⟨h₀, h₁⟩, h₂⟩ := h'.symm.square hFτ hc.symm (A.next_symm h) hpq.symm
      exact ⟨d, Or.inr h₂.symm, Or.inl ⟨h₀.symm, A.next_symm h₁⟩⟩
    · obtain ⟨d, hd, h₂⟩ := h.square hFτ hc' h' hpq
      exact ⟨d, Or.inl hd, Or.inr h₂⟩
    · exfalso
      have hadj := D.adj_of_nextTo ⟨_, h.symm.2.1⟩ ⟨_, h'.2.1⟩ hpq.ne
      exact A.col_ne b.block hadj (Fin.ext (h.symm.col_eq.trans h'.col_eq.symm))

omit hFτ

include hFG in
/-- Two copies of an assembly glued along a pairing of its facets form an assembly one level
down. -/
def glue : Assembly D n j (Double S) where
  toLiftSystem := glueLift hFτ
  free h := A.free (congrArg Double.block h)
  finite_orbits := by
    have := A.finite_orbits
    refine Finite.of_surjective
      (fun o : orbitRel.Quotient G S × Bool => Quotient.map (fun s => (⟨s, o.2⟩ : Double S))
        (fun a b h => by
          obtain ⟨g, hg⟩ := (h : a ∈ orbit G b)
          exact ⟨g, Double.ext hg rfl⟩) o.1) ?_
    exact fun o => Quotient.inductionOn o fun x => ⟨(Quotient.mk'' x.block, x.copy), rfl⟩
  proj_smul g x := A.proj_smul g x.block
  next_smul := by
    rintro g x p y (⟨hc, h⟩ | ⟨hne, hstep, e, e', he, he', hp⟩)
    · exact Or.inl ⟨hc, A.next_smul g h⟩
    refine Or.inr ⟨hne, ?_, g • e, g • e', ?_, ?_, ?_⟩
    · rw [show (g • x).block = g • x.block from rfl, show (g • y).block = g • y.block from rfl,
        A.proj_smul, A.proj_smul]
      exact D.smul_step g hstep
    · exact congrArg (fun z : S × P => (g • z.1, g • z.2)) he
    · exact congrArg (fun z : S × P => (g • z.1, g • z.2)) he'
    · rw [← A.smul_facetOf, hp, show (g • x).copy = x.copy from rfl, partner, partner,
        ← A.smul_facetOf]
      cases x.copy
      · exact (hFG g _).symm
      · exact (F.symm_apply_eq.2 (by simp [hFG])).symm
  col x := A.col x.block
  col_smul g x := A.col_smul g x.block
  col_ne x := A.col_ne x.block
  next_iff x p := exists_glueNext_iff hFτ x p
  agree h := h.elim (fun h => A.agree h.2) (·.agree hFτ)
  balanced {v p w} hvw c hc := by
    have hdouble : ∀ u, Nat.card {x : Double S // A.proj x.block = u ∧
        LowerAgree D.Γ (D.wall p) c (A.col x.block)} =
        Nat.card {s : S // A.proj s = u ∧ LowerAgree D.Γ (D.wall p) c (A.col s)} * 2 := fun u => by
      rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
      exact Nat.card_congr ⟨fun x => (⟨x.1.block, x.2⟩, x.1.copy),
        fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩, fun x => rfl, fun y => rfl⟩
    change Nat.card {x : Double S // A.proj x.block = v ∧ _} =
      Nat.card {x : Double S // A.proj x.block = w ∧ _}
    rw [hdouble, hdouble, A.balanced hvw c (Nat.lt_succ_of_lt hc)]
  no_cube_fix {g x Q l} hQ hcr hgQ hl hlQ := by
    classical
    let L := glueLift hFτ
    have hkeep : ∀ {a b : Double S} {m : List P}, L.IsPath a m b → (∀ q ∈ m, q ∈ Q) →
        ∀ r ∈ Q, (A.col a.block (D.wall r) : ℕ) = j → D.NextTo (A.proj a.block) r →
          (A.col b.block (D.wall r) : ℕ) = j := by
      intro a b m hm
      induction hm with
      | nil => exact fun _ _ _ h _ => h
      | @cons a c b q m hac _ ih =>
        intro hmQ r hr hrj hnext
        have hle := ((exists_glueNext_iff hFτ a q).1 ⟨c, hac⟩).2
        have hag : LowerAgree D.Γ (D.wall q) (A.col a.block) (A.col c.block) :=
          hac.elim (fun h => A.agree h.2) (·.agree hFτ)
        by_cases hqr : q = r
        · subst hqr
          refine ih (fun _ h => hmQ _ (List.mem_cons_of_mem _ h)) q hr ?_ ⟨_, (L.step hac).symm⟩
          rw [← hag.apply_eq]; exact hrj
        have hcross : D.X.Crosses r q := hcr hr (hmQ q List.mem_cons_self) (Ne.symm hqr)
        have hadj := D.adj_of_nextTo ⟨_, L.step hac⟩ hnext hqr
        have hlt : A.col a.block (D.wall r) < A.col a.block (D.wall q) := Fin.lt_def.2 <| by
          have := Fin.val_ne_of_ne (A.col_ne a.block hadj)
          omega
        obtain ⟨w, hw⟩ := hnext
        obtain ⟨z, hz, -⟩ :=
          HalfspaceSystem.exists_step_square (L.step hac).symm hw hcross.symm
        refine ih (fun _ h => hmQ _ (List.mem_cons_of_mem _ h)) r hr ?_ ⟨z, hz⟩
        rw [← (hag.of_adj D.Γ hadj hlt).apply_eq]; exact hrj
    have hnextQ : ∀ q ∈ Q, D.NextTo (A.proj x.block) q ∧ j ≤ (A.col x.block (D.wall q) : ℕ) :=
      fun q hq => (exists_glueNext_iff hFτ x q).1 (hQ q hq)
    by_cases hmin : ∃ q₀ ∈ Q, (A.col x.block (D.wall q₀) : ℕ) = j
    · -- the hyperplane of colour `j` is fixed, and a straight path avoids it
      obtain ⟨q₀, hq₀, hj₀⟩ := hmin
      have hnext' : D.NextTo (A.proj (g • x).block) (g • q₀) := by
        rw [show (g • x).block = g • x.block from rfl, A.proj_smul]
        exact D.nextTo_smul g (hnextQ q₀ hq₀).1
      have hgx : (A.col x.block (D.wall (g • q₀)) : ℕ) = j := by
        refine hkeep hl.reverse (fun q hq => hlQ q (List.mem_reverse.1 hq)) _ (hgQ q₀ hq₀) ?_ hnext'
        rw [show (g • x).block = g • x.block from rfl, D.wall_smul, A.col_smul]
        exact hj₀
      have hgq₀ : g • q₀ = q₀ := by
        by_contra hne
        exact A.col_ne x.block
          (D.adj_of_nextTo (hnextQ _ (hgQ q₀ hq₀)).1 (hnextQ q₀ hq₀).1 hne)
          (Fin.ext (hgx.trans hj₀.symm))
      obtain ⟨m, hm, hnd, hsub⟩ := hl.exists_nodup
      have hmQ : ∀ q ∈ m, q ∈ Q := fun q hq => hlQ q (hsub hq)
      have hglued : ∀ {a b : Double S} {q : P} {pre : List P}, L.IsPath x pre a →
          (∀ r ∈ pre, r ∈ Q) → q ∈ Q → A.Glued F a q b → q = q₀ := by
        intro a b q pre hpre hpreQ hq hglue
        by_contra hne
        have hq₀a := hkeep hpre hpreQ q₀ hq₀ hj₀ (hnextQ q₀ hq₀).1
        have hcross : D.X.Crosses q q₀ := hcr hq hq₀ hne
        have hqx : (A.col x.block (D.wall q) : ℕ) = j :=
          hkeep hpre.reverse (fun r hr => hpreQ r (List.mem_reverse.1 hr)) q hq hglue.col_eq
            ⟨_, hglue.2.1⟩
        exact A.col_ne x.block (D.adj_of_nextTo (hnextQ q hq).1 (hnextQ q₀ hq₀).1 hne)
          (Fin.ext (hqx.trans hj₀.symm))
      have hsplit : ∀ {a b : Double S} {m' pre : List P}, L.IsPath a m' b → L.IsPath x pre a →
          (∀ r ∈ pre, r ∈ Q) → (∀ r ∈ m', r ∈ Q) →
          (q₀ ∉ m' → a.copy = b.copy ∧ A.IsPath a.block m' b.block) ∧
          (m'.Nodup → q₀ ∈ m' → a.copy ≠ b.copy) := by
        intro a b m' pre hm'
        induction hm' generalizing pre with
        | nil => exact fun _ _ _ =>
            ⟨fun _ => ⟨rfl, HalfspaceSystem.LiftSystem.IsPath.nil _⟩, fun _ h => by simp at h⟩
        | @cons a c b q m' hac _ ih =>
          intro hpre hpreQ hm'Q
          obtain ⟨ih₁, ih₂⟩ := ih (hpre.append (HalfspaceSystem.LiftSystem.IsPath.cons hac
            (HalfspaceSystem.LiftSystem.IsPath.nil c)))
            (fun r hr => by
              rcases List.mem_append.1 hr with h | h
              · exact hpreQ r h
              · exact List.mem_singleton.1 h ▸ hm'Q q List.mem_cons_self)
            (fun r hr => hm'Q r (List.mem_cons_of_mem _ hr))
          rcases hac with ⟨hc', hn⟩ | hglue
          · refine ⟨fun hq => ?_, fun hnd hq => ?_⟩
            · obtain ⟨h₁, h₂⟩ := ih₁ fun h => hq (List.mem_cons_of_mem _ h)
              exact ⟨hc'.trans h₁, HalfspaceSystem.LiftSystem.IsPath.cons hn h₂⟩
            · rcases List.mem_cons.1 hq with rfl | hq
              · exact absurd (A.le_col_of_next hn)
                  (by rw [hkeep hpre hpreQ q₀ hq₀ hj₀ (hnextQ q₀ hq₀).1]; omega)
              · exact hc' ▸ ih₂ (List.nodup_cons.1 hnd).2 hq
          · obtain rfl := hglued hpre hpreQ (hm'Q q List.mem_cons_self) hglue
            refine ⟨fun hq => absurd List.mem_cons_self hq, fun hnd _ => ?_⟩
            exact (ih₁ (List.nodup_cons.1 hnd).1).1 ▸ hglue.1
      obtain ⟨h₁, h₂⟩ :=
        hsplit hm (HalfspaceSystem.LiftSystem.IsPath.nil x) (by simp) hmQ
      have hq₀m : q₀ ∉ m := fun h => h₂ hnd h rfl
      refine A.no_cube_fix (Q := Q.erase q₀) (fun q hq => ?_) (hcr.mono (by simp))
        (fun q hq => ?_) (h₁ hq₀m).2 fun q hq =>
          Finset.mem_erase.2 ⟨fun h => hq₀m (h ▸ hq), hmQ q hq⟩
      · obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
        refine (A.next_iff _ q).2 ⟨(hnextQ q hq).1, ?_⟩
        have := Fin.val_ne_of_ne
          (A.col_ne x.block (D.adj_of_nextTo (hnextQ q hq).1 (hnextQ q₀ hq₀).1 hne))
        have := (hnextQ q hq).2
        omega
      · obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
        exact Finset.mem_erase.2 ⟨fun h => hne (smul_left_cancel g (h.trans hgq₀.symm)), hgQ q hq⟩
    · push Not at hmin
      have hglued : ∀ {a b : Double S} {m : List P}, L.IsPath a m b → ∀ pre, L.IsPath x pre a →
          (∀ r ∈ pre, r ∈ Q) → (∀ r ∈ m, r ∈ Q) →
          a.copy = b.copy ∧ A.IsPath a.block m b.block := by
        intro a b m hm
        induction hm with
        | nil => exact fun _ _ _ _ => ⟨rfl, HalfspaceSystem.LiftSystem.IsPath.nil _⟩
        | @cons a c b q m hac _ ih =>
          intro pre hpre hpreQ hmQ
          have hq := hmQ q List.mem_cons_self
          rcases hac with ⟨hc', hn⟩ | hglue
          · obtain ⟨h₁, h₂⟩ := ih (pre ++ [q])
              (hpre.append (HalfspaceSystem.LiftSystem.IsPath.cons (Or.inl ⟨hc', hn⟩)
                (HalfspaceSystem.LiftSystem.IsPath.nil c)))
              (fun r hr => by
                rcases List.mem_append.1 hr with h | h
                · exact hpreQ r h
                · exact List.mem_singleton.1 h ▸ hq)
              (fun r hr => hmQ r (List.mem_cons_of_mem _ hr))
            exact ⟨hc'.trans h₁, HalfspaceSystem.LiftSystem.IsPath.cons hn h₂⟩
          · exact absurd (hkeep hpre.reverse (fun r hr => hpreQ r (List.mem_reverse.1 hr)) q hq
              hglue.col_eq ⟨_, hglue.2.1⟩) (hmin q hq)
      obtain ⟨-, h⟩ := hglued hl [] (HalfspaceSystem.LiftSystem.IsPath.nil x) (by simp) hlQ
      exact A.no_cube_fix
        (fun q hq => (A.next_iff _ q).2
          ⟨(hnextQ q hq).1, lt_of_le_of_ne (hnextQ q hq).2 (Ne.symm (hmin q hq))⟩)
        hcr hgQ h hlQ

end Assembly

end CubeComplex.Agol
