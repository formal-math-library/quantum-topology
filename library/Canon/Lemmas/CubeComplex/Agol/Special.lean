/-
Agol's gluing ends in a special action.
-/
import Canon.Lemmas.CubeComplex.Agol.Glue
import Canon.Lemmas.CubeComplex.Agol.Imitator
import Canon.Lemmas.CubeComplex.Agol.Initial
import Canon.Lemmas.CubeComplex.Agol.Pairing
import Canon.Lemmas.CubeComplex.HalfspaceSystem.SpecialDevelopment
import Mathlib.Data.ZMod.Basic

/-!
# A special subgroup of finite index from a graph of walls

A group acts properly with finitely many orbits of vertices on a median graph with a graph of
walls of bounded degree in which crossing walls do not osculate. Gluing coloured blocks from the
highest colour down, twisting by imitators before each step so that facets can be paired, gives a
subgroup of finite index. After one more twist by the parities of labels it acts specially.

## Main results

* `CubeComplex.Agol.exists_finiteIndex_isSpecialAction`
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]
  {D : GluingSetting G V P W}

/-- One step of the gluing. -/
theorem exists_glue_step_imitate (hD : D.IsCrossingSeparated) {n j : ℕ} {S : Type u}
    [MulAction G S] (A : Assembly D n (j + 1) S) [Nonempty S] :
    ∃ (T : Type u) (_ : MulAction G T) (_ : Assembly D n j T), Nonempty T := by
  let B := A.imitate hD
  obtain ⟨F, hFG, hFτ⟩ := exists_equivariant_pairing B.facetType B.facetType_smul
    (Assembly.flipType D) Assembly.flipType_involutive Assembly.flipType_smul
    B.finite_facetType B.nat_card_facetType_flip fun _ _ h => Assembly.stabilizer_imitate_eq hD h
  obtain ⟨s⟩ := ‹Nonempty S›
  exact ⟨Double (Twisted S _), inferInstance, Assembly.glue hFG hFτ, ⟨⟨⟨s, 1⟩, true⟩⟩⟩

/-- The group of parities, one for each label. -/
abbrev LabelParity (n : ℕ) : Type u :=
  ULift.{u} (Fin n × Set (Fin n) → Multiplicative (ZMod 2))

/-- The parity that counts one label. -/
noncomputable def labelParity {n : ℕ} (a : Fin n × Set (Fin n)) : LabelParity.{u} n :=
  open scoped Classical in ⟨Pi.mulSingle a (Multiplicative.ofAdd (1 : ZMod 2))⟩

theorem labelParity_apply_self {n : ℕ} (a : Fin n × Set (Fin n)) :
    (labelParity.{u} a).down a = Multiplicative.ofAdd 1 :=
  Pi.mulSingle_eq_same a _

theorem labelParity_apply_of_ne {n : ℕ} {a b : Fin n × Set (Fin n)} (h : b ≠ a) :
    (labelParity.{u} a).down b = 1 :=
  Pi.mulSingle_eq_of_ne h _

theorem labelParity_mul_self {n : ℕ} (a : Fin n × Set (Fin n)) :
    labelParity.{u} a * labelParity a = 1 :=
  ULift.ext _ _ <| funext fun b => by
    change (labelParity.{u} a).down b * (labelParity.{u} a).down b = 1
    rcases eq_or_ne b a with rfl | h
    · rw [labelParity_apply_self]; decide
    · rw [labelParity_apply_of_ne h, mul_one]

namespace Assembly

variable {n j : ℕ} {S : Type u} [MulAction G S] (A : Assembly D n j S)

/-- The assembly twisted by the parities of labels. -/
noncomputable def withParity (hD : D.IsCrossingSeparated) :
    Assembly D n j (Twisted S (LabelParity.{u} n)) :=
  A.twist hD labelParity_mul_self fun a b _ => Commute.all (labelParity a) (labelParity b)

variable {A}

/-- Along a path crossing the hyperplane `p` the label of `p` is kept and not counted. -/
theorem parity_eq_of_crosses (hD : D.IsCrossingSeparated) {x y : Twisted S (LabelParity.{u} n)}
    {p : P} {m : List P} (hm : (A.withParity hD).IsPath x m y) (hp : D.NextTo (A.proj x.block) p)
    (hcr : ∀ q ∈ m, D.X.Crosses p q) :
    D.NextTo (A.proj y.block) p ∧ A.edgeLabel y.block p = A.edgeLabel x.block p ∧
      y.value.down (A.edgeLabel x.block p) = x.value.down (A.edgeLabel x.block p) := by
  classical
  induction hm with
  | nil => exact ⟨hp, rfl, rfl⟩
  | @cons x w y q m hxw _ ih =>
    obtain ⟨hn, hv⟩ : A.next x.block q w.block ∧
        w.value = x.value * labelParity (A.edgeLabel x.block q) := hxw
    have hpq := hcr q List.mem_cons_self
    have hlab := A.edgeLabel_eq_of_next hD hn hp
    obtain ⟨v, hv'⟩ := hp
    obtain ⟨z, hz, -⟩ := HalfspaceSystem.exists_step_square (A.step hn).symm hv' hpq.symm
    obtain ⟨h₁, h₂, h₃⟩ := ih ⟨z, hz⟩ fun r hr => hcr r (List.mem_cons_of_mem _ hr)
    refine ⟨h₁, h₂.trans hlab.symm, ?_⟩
    rw [← hlab] at h₃
    rw [h₃, hv]
    have hne : A.edgeLabel x.block p ≠ A.edgeLabel x.block q := fun h =>
      hpq.ne (A.eq_of_edgeLabel_eq ⟨v, hv'⟩ (A.nextTo_of_next hn) (congrArg Prod.fst h))
    change x.value.down _ * (labelParity (A.edgeLabel x.block q)).down _ = _
    rw [labelParity_apply_of_ne hne, mul_one]

/-- A hyperplane next to two blocks of one component has one label at both, which is counted
when it separates them. -/
theorem parity_of_joined (hD : D.IsCrossingSeparated) {x y : Twisted S (LabelParity.{u} n)}
    {p : P} (h : (A.withParity hD).Joined x y) (hx : D.NextTo (A.proj x.block) p)
    (hy : D.NextTo (A.proj y.block) p) :
    A.edgeLabel y.block p = A.edgeLabel x.block p ∧
      (x.value = y.value → D.X.side p (A.proj x.block) = D.X.side p (A.proj y.block)) := by
  classical
  obtain ⟨l, hl⟩ := h
  obtain ⟨l, hl, hnd, -⟩ := hl.exists_nodup
  have hlX : D.X.IsPath (A.proj x.block) l (A.proj y.block) := hl.proj
  obtain ⟨w, hw⟩ := hx
  obtain ⟨w', hw'⟩ := hy
  by_cases hmem : p ∈ l
  · obtain ⟨m, m₂, rfl⟩ := List.append_of_mem hmem
    obtain ⟨c, h₁, h₂⟩ := hl.split
    obtain ⟨hm, hpm₂, hdisj⟩ := List.nodup_append.1 hnd
    have hpm : p ∉ m := fun hm' => hdisj p hm' p List.mem_cons_self rfl
    cases h₂ with
    | @cons _ d _ _ _ hcd h₂ =>
      obtain ⟨hn, hv⟩ : A.next c.block p d.block ∧
          d.value = c.value * labelParity (A.edgeLabel c.block p) := hcd
      obtain ⟨-, l₁, v₁⟩ := parity_eq_of_crosses hD h₁ ⟨w, hw⟩ fun q hq =>
        HalfspaceSystem.crosses_of_step_path_step hw.symm h₁.proj (A.step hn) hpm hm hq
      obtain ⟨hpm₂, hm₂⟩ := List.nodup_cons.1 hpm₂
      have h₂X : D.X.IsPath (A.proj d.block) m₂ (A.proj y.block) := h₂.proj
      obtain ⟨-, l₂, v₂⟩ := parity_eq_of_crosses hD h₂ ⟨_, (A.step hn).symm⟩ fun q hq =>
        HalfspaceSystem.crosses_of_step_path_step (A.step hn) h₂X hw' hpm₂ hm₂ hq
      have hcd := A.edgeLabel_eq_of_next hD hn (A.nextTo_of_next hn)
      refine ⟨l₂.trans (hcd.symm.trans l₁), fun hxy => ?_⟩
      rw [← hcd, l₁, hv, l₁, ← hxy] at v₂
      change x.value.down _ =
        c.value.down _ * (labelParity (A.edgeLabel x.block p)).down _ at v₂
      rw [v₁, labelParity_apply_self, left_eq_mul] at v₂
      exact absurd v₂ (by decide)
  · have hside := hlX.side_eq_of_notMem hmem
    exact ⟨(parity_eq_of_crosses hD hl ⟨w, hw⟩ fun q hq =>
      HalfspaceSystem.crosses_of_carrier hw hw' hside hlX hnd hq).2.1, fun _ => hside⟩

end Assembly

/-- An assembly glued along all edges has a finite-index component stabiliser with special
action. -/
theorem isSpecialAction_of_level_zero [Finite (orbitRel.Quotient G V)]
    (hD : D.IsCrossingSeparated) (hused : ∀ p, ∃ v w, D.X.Step v p w) {n : ℕ} {S : Type u}
    [MulAction G S] (A : Assembly D n 0 S) [Nonempty S] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ HalfspaceSystem.IsSpecialAction H D.X := by
  classical
  let B := A.withParity hD
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let s : Twisted S (LabelParity.{u} n) := ⟨s₀, 1⟩
  -- at level zero every edge lifts, so the component of `s` is the whole graph
  have hlift : ∀ {v w : V} {l : List P}, D.X.IsPath v l w → ∀ t, B.proj t = v →
      ∃ t', B.Joined t t' ∧ B.proj t' = w := by
    intro v w l hl
    induction hl with
    | nil => exact fun t ht => ⟨t, B.joined_equivalence.refl t, ht⟩
    | @cons u v w p l hs _ ih =>
      intro t ht
      obtain ⟨t₁, ht₁⟩ := (B.next_iff t p).2 ⟨⟨v, ht ▸ hs⟩, Nat.zero_le _⟩
      obtain ⟨t', h₁, h₂⟩ := ih t₁ ((B.step ht₁).right_unique (ht ▸ hs))
      exact ⟨t', B.joined_equivalence.trans ⟨[p], HalfspaceSystem.LiftSystem.IsPath.cons ht₁
        (HalfspaceSystem.LiftSystem.IsPath.nil t₁)⟩ h₁, h₂⟩
  have hover : ∀ v : V, ∃ t, B.Joined s t ∧ B.proj t = v := fun v => by
    obtain ⟨l, hl, -⟩ := HalfspaceSystem.exists_geodesic (X := D.X) (B.proj s) v
    exact hlift hl s rfl
  have e := B.joined_equivalence
  have hmove : ∀ {g : G} {t}, g ∈ B.compStab s → B.Joined s t → B.Joined t (g • t) :=
    fun hg ht => e.trans (e.symm ht) (e.trans (B.mem_compStab.1 hg) (B.joined_smul _ ht))
  refine ⟨B.compStab s, ?_, ⟨fun g _ _ _ h => D.smul_step (g : G) h, fun g v hv => ?_,
    fun g u p q hp hq hgp => ?_, fun g u p q hp hq hcr => ?_, hused⟩⟩
  · -- finitely many cosets, as finitely many orbits of vertices
    have := B.finite_orbits
    let rep : orbitRel.Quotient G (Twisted S (LabelParity.{u} n)) → V := fun o =>
      if h : ∃ t, B.Joined s t ∧ Quotient.mk'' t = o then B.proj h.choose else B.proj s
    have hfinE : {x : G | x • B.proj s ∈ Set.range rep}.Finite := by
      refine ((Set.finite_range rep).biUnion fun w (_ : w ∈ Set.range rep) =>
        (?_ : {x : G | x • B.proj s = w}.Finite)).subset
          fun x hx => Set.mem_iUnion₂.2 ⟨_, hx, rfl⟩
      rcases Set.eq_empty_or_nonempty {x : G | x • B.proj s = w} with h | ⟨x₀, hx₀⟩
      · simp [h]
      refine ((D.finite_stabilizer (B.proj s)).image (x₀ * ·)).subset fun x hx => ?_
      refine ⟨x₀⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
      rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact hx.trans hx₀.symm
    have := hfinE.to_subtype
    have : Finite (G ⧸ B.compStab s) := by
      refine Finite.of_surjective
        (fun x : {x : G | x • B.proj s ∈ Set.range rep} => ((x.1⁻¹ : G) : G ⧸ B.compStab s)) ?_
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨t, ht, htv⟩ := hover (g⁻¹ • B.proj s)
        have hex : ∃ t', B.Joined s t' ∧
            (Quotient.mk'' t' : orbitRel.Quotient G _) = Quotient.mk'' t := ⟨t, ht, rfl⟩
        obtain ⟨h, hh⟩ : ∃ h : G, h • t = hex.choose := Quotient.exact' hex.choose_spec.2
        have hmem : h ∈ B.compStab s := by
          refine B.mem_compStab.2 (e.trans ?_ (B.joined_smul h (e.symm ht)))
          rw [hh]
          exact hex.choose_spec.1
        refine ⟨⟨h * g⁻¹, Quotient.mk'' t, ?_⟩, QuotientGroup.eq.2 (by simpa [mul_assoc] using hmem)⟩
        simp only [rep, dif_pos hex]
        rw [← hh, B.proj_smul, htv, mul_smul]
    exact Subgroup.finiteIndex_of_finite_quotient
  · obtain ⟨t, ht, rfl⟩ := hover v
    refine Subtype.ext (B.free (s := t) ((hmove g.2 ht).eq_of_proj_eq ?_).symm)
    exact ((B.proj_smul _ t).trans hv).symm
  · obtain ⟨t, ht, rfl⟩ := hover u
    have hgp' : (g : G) • p = q := hgp
    have hgt : D.NextTo (B.proj ((g : G) • t)) q := by
      rw [B.proj_smul, ← hgp']; exact D.nextTo_smul _ hp
    obtain ⟨hlab, hside⟩ := Assembly.parity_of_joined hD (hmove g.2 ht) hq hgt
    obtain rfl : p = q := by
      refine A.eq_of_edgeLabel_eq (s := t.block) hp hq (congrArg Prod.fst ?_)
      rw [← hlab, ← hgp', smul_twisted, A.edgeLabel_smul]
    have hside₀ : D.X.side p (B.proj t) = D.X.side p ((g : G) • B.proj t) := by
      rw [← B.proj_smul]; exact hside rfl
    refine ⟨rfl, fun v => ?_⟩
    have := HalfspaceSystem.side_smul_eq_iff (X := D.X) D.smul_step (g : G) p v (B.proj t)
    rw [hgp', ← hside₀] at this
    change D.X.side p ((g : G) • v) = D.X.side p v
    revert this
    cases D.X.side p ((g : G) • v) <;> cases D.X.side p v <;> cases D.X.side p (B.proj t) <;> simp
  · obtain ⟨t, ht, rfl⟩ := hover u
    obtain ⟨u', hu', hu''⟩ := hcr.exists_nextTo
    obtain ⟨t', ht', rfl⟩ := hover u'
    have htt : B.Joined t t' := e.trans (e.symm ht) ht'
    have hgt : D.NextTo (B.proj ((g : G) • t)) ((g : G) • p) := by
      rw [B.proj_smul]; exact D.nextTo_smul _ hp
    have hlp : A.edgeLabel t'.block ((g : G) • p) = A.edgeLabel t.block p := by
      rw [(Assembly.parity_of_joined hD (e.trans (e.symm (hmove g.2 ht)) htt) hgt hu').1,
        smul_twisted, A.edgeLabel_smul]
    have hlq := (Assembly.parity_of_joined hD htt hq hu'').1
    have hpq : p ≠ q := fun h => hcr.ne (A.eq_of_edgeLabel_eq (s := t'.block) hu' hu''
      (congrArg Prod.fst (hlp.trans (by rw [h, hlq]))))
    have hmem := D.mem_crossLabel (A.col t'.block) hcr
    refine A.crosses_of_mem_edgeLabel hD (s := t.block) hp hq hpq ?_
    rw [← hlp, ← hlq]
    exact hmem

/-- **Agol's gluing theorem**: a graph of walls of bounded degree in which crossing walls do not
osculate gives a subgroup of finite index with special action. -/
theorem exists_finiteIndex_isSpecialAction [Nonempty V] [Finite (orbitRel.Quotient G V)]
    [Countable W] [D.Γ.LocallyFinite] {k : ℕ} (hdeg : ∀ U, D.Γ.degree U ≤ k)
    (hD : D.IsCrossingSeparated) (hused : ∀ p, ∃ v w, D.X.Step v p w) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ HalfspaceSystem.IsSpecialAction H D.X := by
  have hlevel : ∀ i ≤ k + 1, ∃ (S : Type u) (_ : MulAction G S)
      (_ : Assembly D (k + 1) (k + 1 - i) S), Nonempty S := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨S, hS, A, hne, -⟩ := exists_initial (D := D) hdeg
      exact ⟨S, hS, A, hne⟩
    | succ i ih =>
      have hprev := ih (by omega)
      rw [show k + 1 - i = k + 1 - (i + 1) + 1 by omega] at hprev
      obtain ⟨S, hS, A, hne⟩ := hprev
      exact exists_glue_step_imitate hD A
  have hzero := hlevel (k + 1) le_rfl
  rw [Nat.sub_self] at hzero
  obtain ⟨S, hS, A, hne⟩ := hzero
  exact isSpecialAction_of_level_zero hD hused A

end CubeComplex.Agol
