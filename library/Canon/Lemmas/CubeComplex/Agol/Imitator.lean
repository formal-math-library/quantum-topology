/-
Imitator involutions on pairs of facet blocks.
-/
import Canon.Lemmas.CubeComplex.Agol.FacetType
import Canon.Lemmas.CubeComplex.Agol.Twist
import Mathlib.Algebra.Group.End

/-!
# Imitators on pairs of facets

A pair is a hyperplane of colour `j` with two blocks next to it that agree below its wall and lie
over one vertex or over the two ends of the edge there. A label moves a pair along the edge with
that label crossing the hyperplane, when there is one, and fixes it otherwise. These involutions
of the finite set of orbits of pairs twist the assembly into one in which related facets have the
same stabiliser (after Haglund–Wise's canonical completion, in Shepherd's imitator form).
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]
  {D : GluingSetting G V P W} {n j : ℕ} {S : Type u} [MulAction G S]

namespace Assembly

variable (A : Assembly D n (j + 1) S)

/-- A hyperplane of colour `j` with two agreeing blocks over one vertex or over one edge. -/
def IsFacetPair (p : P) (s r : S) : Prop :=
  D.NextTo (A.proj s) p ∧ (A.col s (D.wall p) : ℕ) = j ∧
    (∃ b, A.proj r = D.sideMove b p (A.proj s)) ∧
      LowerAgree D.Γ (D.wall p) (A.col s) (A.col r)

/-- The pairs of facet blocks. -/
abbrev FacetPair : Type u :=
  {e : P × S × S // A.IsFacetPair e.1 e.2.1 e.2.2}

variable {A}

theorem IsFacetPair.smul {p : P} {s r : S} (h : A.IsFacetPair p s r) (g : G) :
    A.IsFacetPair (g • p) (g • s) (g • r) := by
  obtain ⟨hp, hj, ⟨b, hb⟩, hag⟩ := h
  refine ⟨A.proj_smul g s ▸ D.nextTo_smul g hp, ?_, ⟨b, ?_⟩, ?_⟩
  · rw [D.wall_smul, A.col_smul]; exact hj
  · rw [A.proj_smul, A.proj_smul, hb]
    cases b
    · rfl
    · exact (GluingSetting.flipVertex_smul g p _).symm
  · rw [D.wall_smul]
    exact A.lowerAgree_smul g hag

variable (A) in
instance facetPairMulAction : MulAction G A.FacetPair where
  smul g e := ⟨(g • e.1.1, g • e.1.2.1, g • e.1.2.2), e.2.smul g⟩
  one_smul e := Subtype.ext (one_smul G e.1)
  mul_smul g h e := Subtype.ext (mul_smul g h e.1)

/-- A pair follows an edge that crosses its hyperplane, with one label on both sides. -/
theorem IsFacetPair.exists_next (hD : D.IsCrossingSeparated) {p q : P} {s r t : S}
    (h : A.IsFacetPair p s r) (hst : A.next s q t) (hpq : D.X.Crosses p q) :
    ∃ u, A.next r q u ∧ A.IsFacetPair p t u ∧ A.edgeLabel s q = A.edgeLabel r q := by
  obtain ⟨hp, hj, ⟨b, hb⟩, hag⟩ := h
  have hpath : A.IsPath s [q] t :=
    HalfspaceSystem.LiftSystem.IsPath.cons hst (HalfspaceSystem.LiftSystem.IsPath.nil t)
  have hcr : ∀ r ∈ [q], D.X.Crosses p r := fun r hr => List.mem_singleton.1 hr ▸ hpq
  obtain ⟨u, hru, hu, hag'⟩ := A.exists_parallel hpath hcr hp hj hb hag
  obtain ⟨ht, hcol, -⟩ := A.carry hpath hcr hp (by omega)
  obtain ⟨hstep, -⟩ := GluingSetting.sideMove_step b hp (A.step hst) hpq
  rw [← hb, ← hu] at hstep
  refine ⟨u, ?_, ⟨ht, by rw [hcol]; exact hj, ⟨b, hu⟩, hag'⟩,
    D.crossLabel_eq_of_lowerAgree hD hp (A.nextTo_of_next hst) hag⟩
  have := hru.exists_lift_geodesic
    (HalfspaceSystem.IsPath.cons hstep (HalfspaceSystem.IsPath.nil _)) (List.nodup_singleton q)
  cases this with
  | cons h₁ h₂ => cases h₂; exact h₁

variable (A) in
/-- The label `a` moves the pair `x` to `y`. -/
def Move (a : Fin n × Set (Fin n)) (x y : A.FacetPair) : Prop :=
  ∃ q, D.X.Crosses x.1.1 q ∧ A.edgeLabel x.1.2.1 q = a ∧ y.1.1 = x.1.1 ∧
    A.next x.1.2.1 q y.1.2.1 ∧ A.next x.1.2.2 q y.1.2.2

theorem Move.symm (hD : D.IsCrossingSeparated) {a : Fin n × Set (Fin n)} {x y : A.FacetPair}
    (h : A.Move a x y) : A.Move a y x := by
  obtain ⟨q, hq, ha, hp, hs, hr⟩ := h
  exact ⟨q, hp.symm ▸ hq,
    (A.edgeLabel_eq_of_next hD hs (A.nextTo_of_next hs)).symm.trans ha, hp.symm, A.next_symm hs,
    A.next_symm hr⟩

theorem Move.right_unique {a : Fin n × Set (Fin n)} {x y y' : A.FacetPair}
    (h : A.Move a x y) (h' : A.Move a x y') : y = y' := by
  obtain ⟨q, -, ha, hp, hs, hr⟩ := h
  obtain ⟨q', -, ha', hp', hs', hr'⟩ := h'
  obtain rfl : q = q' :=
    A.eq_of_edgeLabel_eq (A.nextTo_of_next hs) (A.nextTo_of_next hs') (by rw [ha, ha'])
  exact Subtype.ext (Prod.ext (hp.trans hp'.symm)
    (Prod.ext (A.right_unique hs hs') (A.right_unique hr hr')))

theorem Move.smul {a : Fin n × Set (Fin n)} {x y : A.FacetPair} (h : A.Move a x y) (g : G) :
    A.Move a (g • x) (g • y) := by
  obtain ⟨q, hq, ha, hp, hs, hr⟩ := h
  exact ⟨g • q, hq.smul D.smul_step g, (A.edgeLabel_smul g _ q).trans ha,
    congrArg (g • ·) hp, A.next_smul g hs, A.next_smul g hr⟩

/-- Two moves of labels of which one allows the colour of the other span a square. -/
theorem Move.square (hD : D.IsCrossingSeparated) {a b : Fin n × Set (Fin n)}
    {x y z : A.FacetPair} (hne : a ≠ b) (hab : a.1 ∈ b.2 ∨ b.1 ∈ a.2) (hy : A.Move a x y)
    (hz : A.Move b x z) : ∃ w, A.Move b y w ∧ A.Move a z w := by
  obtain ⟨q₁, hq₁, ha, hyp, hys, hyr⟩ := hy
  obtain ⟨q₂, hq₂, hb, hzp, hzs, hzr⟩ := hz
  have h₁ := A.nextTo_of_next hys
  have h₂ := A.nextTo_of_next hzs
  have hq : q₁ ≠ q₂ := fun h => hne (by rw [← ha, ← hb, h])
  have hcross : D.X.Crosses q₁ q₂ := hab.elim
    (fun h => A.crosses_of_mem_edgeLabel hD h₁ h₂ hq (by rw [ha, hb]; exact h))
    (fun h => (A.crosses_of_mem_edgeLabel hD h₂ h₁ hq.symm (by rw [ha, hb]; exact h)).symm)
  obtain ⟨d, hd₁, hd₂⟩ := A.next_square (A.next_symm hys) hzs hcross
  obtain ⟨d', hd₁', hd₂'⟩ := A.next_square (A.next_symm hyr) hzr hcross
  obtain ⟨u, hu, hpair, -⟩ := y.2.exists_next hD hd₁ (by rw [hyp]; exact hq₂)
  obtain rfl : u = d' := A.right_unique hu hd₁'
  refine ⟨⟨(y.1.1, d, u), hpair⟩, ⟨q₂, hyp.symm ▸ hq₂, ?_, rfl, hd₁, hd₁'⟩,
    ⟨q₁, hzp.symm ▸ hq₁, ?_, hyp.trans hzp.symm, A.next_symm hd₂, A.next_symm hd₂'⟩⟩
  · rw [← A.edgeLabel_eq_of_next hD hys h₂, hb]
  · rw [← A.edgeLabel_eq_of_next hD hzs h₁, ha]

variable (A) in
/-- The pair to which a label moves a pair. -/
noncomputable def move (a : Fin n × Set (Fin n)) (x : A.FacetPair) : A.FacetPair :=
  open scoped Classical in if h : ∃ y, A.Move a x y then h.choose else x

theorem Move.move_eq {a : Fin n × Set (Fin n)} {x y : A.FacetPair} (h : A.Move a x y) :
    A.move a x = y := by
  have hex : ∃ y, A.Move a x y := ⟨y, h⟩
  rw [move, dif_pos hex]
  exact hex.choose_spec.right_unique h

theorem move_eq_self {a : Fin n × Set (Fin n)} {x : A.FacetPair} (h : ¬∃ y, A.Move a x y) :
    A.move a x = x :=
  dif_neg h

theorem move_involutive (hD : D.IsCrossingSeparated) (a : Fin n × Set (Fin n)) :
    Function.Involutive (A.move a) := fun x => by
  by_cases h : ∃ y, A.Move a x y
  · obtain ⟨y, hy⟩ := h
    rw [hy.move_eq, (hy.symm hD).move_eq]
  · rw [move_eq_self h, move_eq_self h]

theorem move_smul (g : G) (a : Fin n × Set (Fin n)) (x : A.FacetPair) :
    A.move a (g • x) = g • A.move a x := by
  by_cases h : ∃ y, A.Move a x y
  · obtain ⟨y, hy⟩ := h
    rw [hy.move_eq, (hy.smul g).move_eq]
  · rw [move_eq_self h, move_eq_self]
    rintro ⟨y, hy⟩
    exact h ⟨g⁻¹ • y, by simpa using hy.smul g⁻¹⟩

/-- Moves of labels of which one allows the colour of the other commute. -/
theorem move_comm (hD : D.IsCrossingSeparated) {a b : Fin n × Set (Fin n)} (hab : a.1 ∈ b.2)
    (x : A.FacetPair) : A.move a (A.move b x) = A.move b (A.move a x) := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  by_cases ha : ∃ y, A.Move a x y
  · obtain ⟨y, hy⟩ := ha
    rw [hy.move_eq]
    by_cases hb : ∃ z, A.Move b x z
    · obtain ⟨z, hz⟩ := hb
      obtain ⟨w, hw, hw'⟩ := hy.square hD hne (Or.inl hab) hz
      rw [hz.move_eq, hw.move_eq, hw'.move_eq]
    · rw [move_eq_self hb, hy.move_eq, move_eq_self]
      rintro ⟨w, hw⟩
      obtain ⟨z, hz, -⟩ := (hy.symm hD).square hD hne (Or.inl hab) hw
      exact hb ⟨z, hz⟩
  · rw [move_eq_self ha]
    by_cases hb : ∃ z, A.Move b x z
    · obtain ⟨z, hz⟩ := hb
      rw [hz.move_eq, move_eq_self]
      rintro ⟨w, hw⟩
      obtain ⟨y, hy, -⟩ := (hz.symm hD).square hD hne.symm (Or.inr hab) hw
      exact ha ⟨y, hy⟩
    · rw [move_eq_self hb, move_eq_self ha]

variable (A) in
/-- There are finitely many orbits of pairs. -/
theorem finite_facetPair_orbits : Finite (orbitRel.Quotient G A.FacetPair) := by
  classical
  have := A.finite_orbits
  let I := {x : orbitRel.Quotient G S × P × S // A.IsFacetPair x.2.1 x.1.out x.2.2}
  have : Finite I := by
    have hfin := Set.finite_univ.biUnion fun (o : orbitRel.Quotient G S) (_ : o ∈ Set.univ) =>
      ((D.finite_next (A.proj o.out)).biUnion fun p _ => Set.finite_univ.biUnion
        fun (b : Bool) (_ : b ∈ Set.univ) =>
          ((A.finite_fibre (D.sideMove b p (A.proj o.out))).image (Prod.mk p))).image (Prod.mk o)
    refine (hfin.subset (?_ : {x : orbitRel.Quotient G S × P × S |
      A.IsFacetPair x.2.1 x.1.out x.2.2} ⊆ _)).to_subtype
    rintro ⟨o, p, r⟩ ⟨hp, -, ⟨b, hb⟩, -⟩
    exact Set.mem_iUnion₂.2 ⟨o, Set.mem_univ o, (p, r), Set.mem_iUnion₂.2
      ⟨p, hp, Set.mem_iUnion₂.2 ⟨b, Set.mem_univ b, r, hb, rfl⟩⟩, rfl⟩
  refine Finite.of_surjective (fun x : I =>
    (Quotient.mk'' ⟨(x.1.2.1, x.1.1.out, x.1.2.2), x.2⟩ : orbitRel.Quotient G A.FacetPair)) ?_
  intro o
  refine Quotient.inductionOn' o fun e => ?_
  obtain ⟨g, hg⟩ := Quotient.mk_out' (s₁ := orbitRel G S) e.1.2.1
  change g • e.1.2.1 = _ at hg
  refine ⟨⟨(Quotient.mk'' e.1.2.1, g • e.1.1, g • e.1.2.2), ?_⟩, Quotient.sound' ⟨g, ?_⟩⟩
  · have := e.2.smul g
    rwa [hg] at this
  · exact Subtype.ext (Prod.ext rfl (Prod.ext hg rfl))

variable (A) in
/-- The imitator of a label: its action on the orbits of pairs. -/
noncomputable def imitator (hD : D.IsCrossingSeparated) (a : Fin n × Set (Fin n)) :
    Equiv.Perm (orbitRel.Quotient G A.FacetPair) :=
  Function.Involutive.toPerm
    (Quotient.map (A.move a) fun x y h => by
      obtain ⟨g, rfl⟩ := (h : x ∈ orbit G y)
      exact ⟨g, (move_smul g a y).symm⟩)
    fun o => Quotient.inductionOn' o fun x => congrArg _ (move_involutive hD a x)

theorem imitator_mk (hD : D.IsCrossingSeparated) (a : Fin n × Set (Fin n)) (x : A.FacetPair) :
    A.imitator hD a (Quotient.mk'' x) = Quotient.mk'' (A.move a x) :=
  rfl

theorem imitator_mul_self (hD : D.IsCrossingSeparated) (a : Fin n × Set (Fin n)) :
    A.imitator hD a * A.imitator hD a = 1 :=
  Equiv.ext fun o => Quotient.inductionOn' o fun x => congrArg _ (move_involutive hD a x)

theorem commute_imitator (hD : D.IsCrossingSeparated) (a b : Fin n × Set (Fin n))
    (hab : a.1 ∈ b.2) : Commute (A.imitator hD a) (A.imitator hD b) :=
  Equiv.ext fun o => Quotient.inductionOn' o fun x => congrArg _ (move_comm hD hab x)

variable (A) in
/-- The assembly twisted by the imitators. -/
noncomputable def imitate (hD : D.IsCrossingSeparated) :
    Assembly D n (j + 1) (Twisted S (Equiv.Perm (orbitRel.Quotient G A.FacetPair))) :=
  haveI := A.finite_facetPair_orbits
  A.twist hD (imitator_mul_self hD) (commute_imitator hD)

/-- Along a path of the twisted assembly crossing the hyperplane of a pair the pair follows, and
the moving element undoes the moves of the pair. -/
theorem exists_pair_along (hD : D.IsCrossingSeparated)
    {x y : Twisted S (Equiv.Perm (orbitRel.Quotient G A.FacetPair))} {l : List P}
    (hl : (A.imitate hD).IsPath x l y) :
    ∀ (e : A.FacetPair), e.1.2.1 = x.block → (∀ q ∈ l, D.X.Crosses e.1.1 q) →
      ∀ z : Equiv.Perm (orbitRel.Quotient G A.FacetPair),
        ∃ e' : A.FacetPair, e'.1.1 = e.1.1 ∧ e'.1.2.1 = y.block ∧
          y.value (Quotient.mk'' e') = x.value (Quotient.mk'' e) ∧
          (A.imitate hD).IsPath ⟨e.1.2.2, z⟩ l ⟨e'.1.2.2, z * x.value⁻¹ * y.value⟩ := by
  induction hl with
  | nil x =>
    exact fun e he _ z => ⟨e, rfl, he, rfl, by
      rw [inv_mul_cancel_right]; exact HalfspaceSystem.LiftSystem.IsPath.nil _⟩
  | @cons x w y q l hxw _ ih =>
    intro e he hcr z
    have hpq := hcr q List.mem_cons_self
    obtain ⟨hn, hv⟩ : A.next x.block q w.block ∧
        w.value = x.value * A.imitator hD (A.edgeLabel x.block q) := hxw
    obtain ⟨u, hu, hpair, hlab⟩ := e.2.exists_next hD (he.symm ▸ hn) hpq
    let e₁ : A.FacetPair := ⟨(e.1.1, w.block, u), hpair⟩
    have hmove : A.Move (A.edgeLabel x.block q) e e₁ :=
      ⟨q, hpq, by rw [he], rfl, he.symm ▸ hn, hu⟩
    obtain ⟨e', hp', hs', hω, hpath⟩ := ih e₁ rfl
      (fun r hr => hcr r (List.mem_cons_of_mem _ hr))
      (z * A.imitator hD (A.edgeLabel x.block q))
    refine ⟨e', hp', hs', hω.trans ?_, HalfspaceSystem.LiftSystem.IsPath.cons
      (s := ⟨u, z * A.imitator hD (A.edgeLabel x.block q)⟩) ⟨hu, ?_⟩ ?_⟩
    · rw [hv, Equiv.Perm.mul_apply, imitator_mk, (hmove.symm hD).move_eq]
    · exact congrArg (fun a => z * A.imitator hD a) (he ▸ hlab)
    · have hz : z * A.imitator hD (A.edgeLabel x.block q) * w.value⁻¹ = z * x.value⁻¹ := by
        rw [hv, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      rw [hz] at hpath
      exact hpath

/-- In the assembly twisted by the imitators related facets have the same stabiliser. -/
theorem stabilizer_imitate_eq (hD : D.IsCrossingSeparated) {φ ψ : (A.imitate hD).Facet}
    (h : (A.imitate hD).facetType ψ = (A.imitate hD).facetType φ ∨
      (A.imitate hD).facetType ψ = flipType D ((A.imitate hD).facetType φ)) :
    stabilizer G φ = stabilizer G ψ := by
  suffices key : ∀ φ ψ : (A.imitate hD).Facet, (∃ b, (A.imitate hD).facetType ψ =
      moveType (D := D) b ((A.imitate hD).facetType φ)) → stabilizer G φ ≤ stabilizer G ψ by
    rcases h with h | h
    · exact le_antisymm (key φ ψ ⟨false, by rw [moveType_false, h]⟩)
        (key ψ φ ⟨false, by rw [moveType_false, h]⟩)
    · exact le_antisymm (key φ ψ ⟨true, h⟩)
        (key ψ φ ⟨true, by rw [moveType_true, h, flipType_involutive]⟩)
  rintro φ ψ ⟨b, hb⟩ g hg
  obtain ⟨e, rfl⟩ := (A.imitate hD).facetOf_surjective φ
  let B := A.imitate hD
  obtain ⟨e', rfl, hp, hproj, hag⟩ := B.exists_elem_of_facetType_eq b hb
  obtain ⟨hgp, hgc⟩ := (B.smul_facetOf_eq_iff g e).1 hg
  obtain ⟨l, hl, -, hcr⟩ := B.exists_path_crosses e.2.1 (by rw [e.2.2]; omega)
    (show D.NextTo (B.proj (g • e.1.1)) e.1.2 by
      rw [B.proj_smul, ← hgp]; exact D.nextTo_smul g e.2.1) hgc
  let c : A.FacetPair :=
    ⟨(e.1.2, e.1.1.block, e'.1.1.block), e.2.1, e.2.2, ⟨b, hproj⟩, hag⟩
  obtain ⟨c', hc₁, hc₂, hω, hpath⟩ := exists_pair_along hD hl c rfl hcr e'.1.1.value
  rw [show (g • e.1.1).value = e.1.1.value from rfl, EmbeddingLike.apply_eq_iff_eq] at hω
  obtain ⟨k, hk⟩ := Quotient.exact' (s₁ := orbitRel G A.FacetPair) hω
  obtain ⟨-, hk⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 hk)
  obtain ⟨hk₁, hk₂⟩ := Prod.ext_iff.1 hk
  obtain rfl : g = k := by
    refine inv_mul_eq_one.1 (A.free (s := e.1.1.block) ?_)
    rw [mul_smul, show k • e.1.1.block = g • e.1.1.block from hk₁.trans hc₂, inv_smul_smul]
  rw [mem_stabilizer_iff, B.smul_facetOf_eq_iff, hp]
  refine ⟨hgp, l, ?_⟩
  rw [show e'.1.1.value * e.1.1.value⁻¹ * (g • e.1.1).value = e'.1.1.value from
    inv_mul_cancel_right _ _] at hpath
  rwa [show g • e'.1.1 = ⟨c'.1.2.2, e'.1.1.value⟩ from Twisted.ext hk₂ rfl]

end Assembly

end CubeComplex.Agol
