/-
Loops in a union of two closed sets which meet along several pieces.
-/
import Canon.Lemmas.FundamentalGroup.ClosedCoverGenerators

/-!
# Loops in a union of two closed sets, with given crossings

`FundamentalGroup.exists_closure_eq_top_of_closed_cover` says that one unknown crossing is enough
when two closed sets cover the space and meet in at most two pieces.  Here the crossings are
given by their paths, there may be any number of them, and the two sets need not cover the space.

## Main results

* `DefectTQFT.AGS.fromPath_mem_of_closed_cover`
-/

noncomputable section

open Set Topology unitInterval FundamentalGroup

namespace DefectTQFT.AGS

variable {X : Type*} [TopologicalSpace X]

/-- Let two closed path-connected sets be given, with a path in each from `b` to each point of
a family such that every common point is joined inside both to `b` or to a point of the family,
and near each common point paths be homotopic and join to it inside either set. A subgroup of
the group at `b` that holds the classes of the loops in either set and, for each point of the
family, of the loop out along the path in the first set and back along that in the second,
holds the class of every loop in the union. -/
theorem fromPath_mem_of_closed_cover {A₁ A₂ : Set X} (h₁ : IsClosed A₁) (h₂ : IsClosed A₂)
    (hp₁ : IsPathConnected A₁) (hp₂ : IsPathConnected A₂) {b : X} (hb₁ : b ∈ A₁) (hb₂ : b ∈ A₂)
    {ι : Type*} {r : ι → X} (c' e' : ∀ i, Path b (r i)) (hc' : ∀ i t, c' i t ∈ A₁)
    (he' : ∀ i t, e' i t ∈ A₂)
    (hC : ∀ x ∈ A₁ ∩ A₂, JoinedIn (A₁ ∩ A₂) b x ∨ ∃ i, JoinedIn (A₁ ∩ A₂) (r i) x)
    (hloc : ∀ x ∈ A₁ ∩ A₂, ∃ V W : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      (∀ (u v : X) (p q : Path u v), (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q) ∧
      (∀ y ∈ V ∩ A₁, JoinedIn (W ∩ A₁) y x) ∧ ∀ y ∈ V ∩ A₂, JoinedIn (W ∩ A₂) y x)
    {S : Subgroup (FundamentalGroup X b)}
    (hin₁ : ∀ ℓ : Path b b, (∀ t, ℓ t ∈ A₁) → fromPath (Path.Homotopic.Quotient.mk ℓ) ∈ S)
    (hin₂ : ∀ ℓ : Path b b, (∀ t, ℓ t ∈ A₂) → fromPath (Path.Homotopic.Quotient.mk ℓ) ∈ S)
    (hS : ∀ i, fromPath (Path.Homotopic.Quotient.mk ((c' i).trans (e' i).symm)) ∈ S)
    (γ : Path b b) (hγu : ∀ t, γ t ∈ A₁ ∪ A₂) :
    fromPath (Path.Homotopic.Quotient.mk γ) ∈ S := by
  classical
  -- connecting paths from the base point
  have hsel : ∀ x : ↥(A₁ ∪ A₂), ∃ p : Path b (x : X),
      ((x : X) ∈ A₁ → ∀ t, p t ∈ A₁) ∧ ((x : X) ∉ A₁ → ∀ t, p t ∈ A₂) := fun x => by
    by_cases hx : (x : X) ∈ A₁
    · obtain ⟨p, hp⟩ := hp₁.joinedIn b hb₁ x hx
      exact ⟨p, fun _ => hp, fun h => absurd hx h⟩
    · obtain ⟨p, hp⟩ := hp₂.joinedIn b hb₂ x (x.2.resolve_left hx)
      exact ⟨p, fun h => absurd h hx, fun _ => hp⟩
  choose c hc₁ hc₂ using hsel
  have hsel₂ : ∀ x : A₂, ∃ p : Path b (x : X), ∀ t, p t ∈ A₂ := fun x =>
    ⟨_, (hp₂.joinedIn b hb₂ x x.2).somePath_mem⟩
  choose e he using hsel₂
  have hmul : ∀ P Q : Path.Homotopic.Quotient b b, fromPath P ∈ S → fromPath Q ∈ S →
      fromPath (P.trans Q) ∈ S := fun P Q hP hQ => by
    rw [show fromPath (P.trans Q) = fromPath Q * fromPath P from rfl]
    exact S.mul_mem hQ hP
  have hinv : ∀ P : Path.Homotopic.Quotient b b, fromPath P ∈ S → fromPath P.symm ∈ S :=
    fun _ hP => S.inv_mem hP
  -- the crossing at a common point
  have hcross : ∀ x : A₂,
      fromPath ((Path.Homotopic.Quotient.mk (c ⟨x, Or.inr x.2⟩)).trans
        (Path.Homotopic.Quotient.mk (e x)).symm) ∈ S := by
    rintro ⟨x, hx₂⟩
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    by_cases hx₁ : x ∈ A₁
    swap
    · exact hin₂ _ (Path.trans_mem (hc₂ _ hx₁) fun t => he _ _)
    have key : ∀ (s : X) (p q : Path b s), (∀ t, p t ∈ A₁) → (∀ t, q t ∈ A₂) →
        JoinedIn (A₁ ∩ A₂) s x →
        fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm)) ∈ S →
        fromPath (Path.Homotopic.Quotient.mk
          ((c ⟨x, Or.inr hx₂⟩).trans (e ⟨x, hx₂⟩).symm)) ∈ S := by
      intro s p q hp hq hj hs
      obtain ⟨γ, hγ⟩ := hj
      have h₁' := hin₁ (((c ⟨x, Or.inr hx₂⟩).trans γ.symm).trans p.symm) (Path.trans_mem
        (Path.trans_mem (hc₁ _ hx₁) fun t => (hγ _).1) fun t => hp _)
      have h₂' := hin₂ ((q.trans γ).trans (e ⟨x, hx₂⟩).symm) (Path.trans_mem
        (Path.trans_mem hq fun t => (hγ _).2) fun t => he _ _)
      convert hmul _ _ (hmul _ _ h₁' hs) h₂' using 2
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q).symm,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ).symm]
    rcases hC x ⟨hx₁, hx₂⟩ with h | ⟨i, h⟩
    · exact key b (Path.refl b) (Path.refl b) (fun _ => hb₁) (fun _ => hb₂) h
        (hin₁ _ (Path.trans_mem (fun _ => hb₁) fun _ => hb₁))
    · exact key _ _ _ (hc' i) (he' i) h (hS i)
  -- paths between arbitrary points, closed up by the connecting paths
  let Good : ∀ {u v : ↥(A₁ ∪ A₂)}, Path.Homotopic.Quotient (u : X) v → Prop := fun {u v} P =>
    fromPath (((Path.Homotopic.Quotient.mk (c u)).trans P).trans
      (Path.Homotopic.Quotient.mk (c v)).symm) ∈ S
  have hgtrans : ∀ {u v w : ↥(A₁ ∪ A₂)} (P : Path.Homotopic.Quotient (u : X) v)
      (Q : Path.Homotopic.Quotient (v : X) w), Good P → Good Q → Good (P.trans Q) := by
    intro u v w P Q hP hQ
    show fromPath _ ∈ S
    convert hmul _ _ hP hQ using 2
    simp only [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c v)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hgood₁ : ∀ {u v : ↥(A₁ ∪ A₂)} (p : Path (u : X) v), (∀ t, p t ∈ A₁) →
      Good (Path.Homotopic.Quotient.mk p) := by
    intro u v p hp
    show fromPath _ ∈ S
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    exact hin₁ _ (Path.trans_mem (Path.trans_mem (hc₁ u (p.source ▸ hp 0)) hp)
      fun t => hc₁ v (p.target ▸ hp 1) _)
  have hgood₂ : ∀ {u v : ↥(A₁ ∪ A₂)} (p : Path (u : X) v), (∀ t, p t ∈ A₂) →
      Good (Path.Homotopic.Quotient.mk p) := by
    intro u v p hp
    let u' : A₂ := ⟨(u : X), p.source ▸ hp 0⟩
    let v' : A₂ := ⟨(v : X), p.target ▸ hp 1⟩
    show fromPath _ ∈ S
    have hmid := hin₂ (((e u').trans p).trans (e v').symm)
      (Path.trans_mem (Path.trans_mem (he _) hp) fun t => he _ _)
    convert hmul _ _ (hmul _ _ (hcross u') hmid) (hinv _ (hcross v')) using 2
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
      Path.Homotopic.Quotient.trans_assoc]
    simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (e u')).symm,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (e v')).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rfl
  choose V W hV hxV hVW hWhom hj₁ hj₂ using hloc
  let cov : (↥(A₁ ∩ A₂)) ⊕ Bool → Set I := fun i =>
    γ ⁻¹' Sum.elim (fun x => V x.1 x.2) (fun s => if s then A₁ᶜ else A₂ᶜ) i
  have hcov₁ : ∀ i, IsOpen (cov i) := by
    rintro (x | s)
    · exact (hV x.1 x.2).preimage γ.continuous
    · cases s
      exacts [h₂.isOpen_compl.preimage γ.continuous, h₁.isOpen_compl.preimage γ.continuous]
  have hcov₂ : (univ : Set I) ⊆ ⋃ i, cov i := fun t _ => by
    by_cases ht₁ : γ t ∈ A₁
    · by_cases ht₂ : γ t ∈ A₂
      · exact mem_iUnion.2 ⟨Sum.inl ⟨γ t, ht₁, ht₂⟩, hxV _ _⟩
      · exact mem_iUnion.2 ⟨Sum.inr false, ht₂⟩
    · exact mem_iUnion.2 ⟨Sum.inr true, ht₁⟩
  obtain ⟨s, hs0, hsm, ⟨n, hn⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcov₁ hcov₂
  let P : I → ↥(A₁ ∪ A₂) := fun t => ⟨γ t, hγu t⟩
  have key : ∀ m, Good (u := P 0) (v := P (s m))
      (Path.Homotopic.Quotient.mk (γ.subpath 0 (s m))) := fun m => by
    induction m with
    | zero =>
      show fromPath _ ∈ S
      rw [hs0, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
      exact S.one_mem
    | succ m ih =>
      have hstep : Good (u := P (s m)) (v := P (s (m + 1)))
          (Path.Homotopic.Quotient.mk (γ.subpath (s m) (s (m + 1)))) := by
        obtain ⟨i, hi⟩ := hs m
        set p := γ.subpath (s m) (s (m + 1)) with hpdef
        have hr' : ∀ t, p t ∈ Sum.elim (fun x : ↥(A₁ ∩ A₂) => V x.1 x.2)
            (fun s => if s then A₁ᶜ else A₂ᶜ) i := fun t => by
          have hm : p t ∈ range p := mem_range_self t
          rw [hpdef, Path.range_subpath_of_le _ _ _ (hsm (Nat.le_succ m))] at hm
          obtain ⟨u, hu', hu''⟩ := hm
          exact hu'' ▸ hi hu'
        have hpu : ∀ t, p t ∈ A₁ ∪ A₂ := fun t => hγu _
        rcases i with x | _ | _
        · have hside : ∀ y ∈ V x.1 x.2, y ∈ A₁ ∪ A₂ → ∃ q : Path y x.1, (∀ t, q t ∈ W x.1 x.2) ∧
              ((∀ t, q t ∈ A₁) ∨ ∀ t, q t ∈ A₂) := fun y hy hyu => by
            rcases hyu with h | h
            · obtain ⟨q, hq⟩ := hj₁ x.1 x.2 y ⟨hy, h⟩
              exact ⟨q, fun t => (hq t).1, Or.inl fun t => (hq t).2⟩
            · obtain ⟨q, hq⟩ := hj₂ x.1 x.2 y ⟨hy, h⟩
              exact ⟨q, fun t => (hq t).1, Or.inr fun t => (hq t).2⟩
          obtain ⟨q₁, hq₁, hq₁'⟩ := hside (γ (s m)) (by simpa [hpdef] using hr' 0) (hγu _)
          obtain ⟨q₂, hq₂, hq₂'⟩ := hside (γ (s (m + 1))) (by simpa [hpdef] using hr' 1)
            (hγu _)
          have hhom : p.Homotopic (q₁.trans q₂.symm) := hWhom x.1 x.2 _ _ p _
            (fun t => hVW _ _ (hr' t)) (Path.trans_mem hq₁ fun t => hq₂ _)
          rw [Path.Homotopic.Quotient.eq.2 hhom, Path.Homotopic.Quotient.mk_trans]
          let x' : ↥(A₁ ∪ A₂) := ⟨x.1, Or.inl x.2.1⟩
          refine hgtrans (v := x') _ _ ?_ ?_
          · exact hq₁'.elim (hgood₁ (u := P (s m)) (v := x') q₁)
              (hgood₂ (u := P (s m)) (v := x') q₁)
          · exact hq₂'.elim (fun h => hgood₁ (u := x') (v := P (s (m + 1))) q₂.symm fun t => h _)
              fun h => hgood₂ (u := x') (v := P (s (m + 1))) q₂.symm fun t => h _
        · exact hgood₁ (u := P (s m)) (v := P (s (m + 1))) p fun t => (hpu t).resolve_right (hr' t)
        · exact hgood₂ (u := P (s m)) (v := P (s (m + 1))) p fun t => (hpu t).resolve_left (hr' t)
      have e1 : Path.Homotopic.Quotient.mk (γ.subpath 0 (s (m + 1))) =
          (Path.Homotopic.Quotient.mk (γ.subpath 0 (s m))).trans
            (Path.Homotopic.Quotient.mk (γ.subpath (s m) (s (m + 1)))) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact (Path.Homotopic.Quotient.eq.2
          ⟨Path.Homotopy.subpathTransSubpath γ 0 (s m) (s (m + 1))⟩).symm
      rw [e1]
      exact hgtrans (u := P 0) (v := P (s m)) (w := P (s (m + 1))) _ _ ih hstep
  have hfull := key n
  have hext : ∀ {u v u' v' : ↥(A₁ ∪ A₂)} (p : Path (u : X) v)
      (q : Path (u' : X) v'), (∀ t, p t = q t) →
      Good (Path.Homotopic.Quotient.mk p) → Good (Path.Homotopic.Quotient.mk q) := by
    intro u v u' v' p q hpq hp
    obtain rfl : u = u' := Subtype.ext (by rw [← p.source, ← q.source, hpq])
    obtain rfl : v = v' := Subtype.ext (by rw [← p.target, ← q.target, hpq])
    rwa [← Path.ext (funext hpq)]
  have hgood : Good (u := ⟨b, Or.inl hb₁⟩) (v := ⟨b, Or.inl hb₁⟩)
      (Path.Homotopic.Quotient.mk γ) :=
    hext (u := P 0) (v := P (s n)) (u' := ⟨b, Or.inl hb₁⟩) (v' := ⟨b, Or.inl hb₁⟩) _ γ
      (fun t => by rw [hn n le_rfl]; simp [Path.subpath]) hfull
  have hcb := hin₁ (c ⟨b, Or.inl hb₁⟩) (hc₁ _ hb₁)
  have := hmul _ _ (hmul _ _ (hinv _ hcb) hgood) hcb
  have heq : (((Path.Homotopic.Quotient.mk (c ⟨b, Or.inl hb₁⟩)).symm).trans
      (((Path.Homotopic.Quotient.mk (c ⟨b, Or.inl hb₁⟩)).trans (Path.Homotopic.Quotient.mk γ)).trans
        (Path.Homotopic.Quotient.mk (c ⟨b, Or.inl hb₁⟩)).symm)).trans
          (Path.Homotopic.Quotient.mk (c ⟨b, Or.inl hb₁⟩)) =
      Path.Homotopic.Quotient.mk γ := by
    simp only [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c ⟨b, Or.inl hb₁⟩)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [heq] at this
  exact this

end DefectTQFT.AGS
