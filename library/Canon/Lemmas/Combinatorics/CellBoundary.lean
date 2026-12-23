import Canon.Lemmas.Combinatorics.PictureOfEntries

/-!
# The triangles of chambers, lines and cells have no cycles

Over a geometry of cells a triangle is a chamber `g`, an edge `(g, s)` of the Cayley graph, which
stands for the line through `g` of direction `s`, and a cell containing it. A chain of triangles
whose boundary is divisible by `n` along all three kinds of sides is divisible by `n`; with
`n = 0`, the boundary map is injective.

* `PictureCurvature.divergence`: the divergence of a flow.
* `PictureCurvature.exists_fill`: a flow in a cell with divisible divergence comes from entries.
* `PictureCurvature.dvd_of_dvd_boundary`: the statement.
-/

open CayleyFlow CombinatorialMapB

namespace PictureCurvature

variable {β G C : Type*} [Group G] {ν : β → G}

/-- The divergence of a flow. -/
noncomputable def divergence (ν : β → G) : (G × β →₀ ℤ) →+ (G →₀ ℤ) :=
  Finsupp.liftAddHom fun e => Finsupp.singleAddHom e.1 - Finsupp.singleAddHom (e.1 * ν e.2)

/-- The divergence of an edge. -/
theorem divergence_single (e : G × β) (k : ℤ) :
    divergence ν (Finsupp.single e k) =
      Finsupp.single e.1 k - Finsupp.single (e.1 * ν e.2) k := by
  simp [divergence]

/-- The divergence of the flow of a word. -/
theorem divergence_wordFlow (g : G) (L : List (β × Bool)) :
    divergence ν (wordFlow ν g L) =
      Finsupp.single g 1 - Finsupp.single (g * wordValue ν L) 1 := by
  induction L generalizing g with
  | nil => simp [wordFlow]
  | cons x L ih =>
    obtain ⟨a, _ | _⟩ := x <;>
      simp [wordFlow, map_add, map_neg, ih, divergence_single, letterValue, mul_assoc]

variable (𝒢 : Geometry ν C)

/-- The flows of entries in the cells and in all. -/
noncomputable def entryFlows (ν : β → G) (L : List (Entry β C)) :
    (C → G × β →₀ ℤ) × (G × β →₀ ℤ) :=
  (fun d => cellSum ν d L, (L.map fun e => wordFlow ν (wordValue ν e.1) e.2.2).sum)

/-- The possible flows of entries in the cells of `S` form a group. -/
noncomputable def entryGroup (S : Set C) : AddSubgroup ((C → G × β →₀ ℤ) × (G × β →₀ ℤ)) where
  carrier := {p | ∃ L, (∀ e ∈ L, IsEntry 𝒢 e ∧ e.2.1 ∈ S) ∧ entryFlows ν L = p}
  zero_mem' := ⟨[], by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    refine ⟨A ++ B, List.forall_mem_append.2 ⟨hA, hB⟩, Prod.ext (funext fun d => ?_) ?_⟩
    · exact cellSum_append d A B
    · simp [entryFlows]
  neg_mem' := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨h1, h2, h3⟩ := revEntries_spec 𝒢 A fun e he => (hA e he).1
    refine ⟨revEntries A, fun e he => ⟨h1 e he, ?_⟩, Prod.ext (funext h3) ?_⟩
    · simp only [revEntries, List.mem_reverse, List.mem_map] at he
      obtain ⟨z, hz, rfl⟩ := he
      exact (hA z hz).2
    · obtain ⟨ha, hb⟩ := flow_mk_flatMap 𝒢 A fun e he => (hA e he).1
      simp only [entryFlows, Prod.snd_neg]
      rw [← (flow_mk_flatMap 𝒢 _ h1).2, h2, flow_inv, ha, inv_one, mul_one, hb]

variable (hverts : ∀ c g a, a ∈ 𝒢.gens c → (g * ν a ∈ 𝒢.verts c ↔ g ∈ 𝒢.verts c))
  (hsurj : Function.Surjective (FreeGroup.lift ν))
  (hconn : ∀ c g g', g ∈ 𝒢.verts c → g' ∈ 𝒢.verts c →
    ∃ L : List (β × Bool), (∀ x ∈ L, x.1 ∈ 𝒢.gens c) ∧ g * wordValue ν L = g')

include hverts hsurj hconn in
/-- A flow in a cell whose divergence is divisible by `n` is, up to multiples of `n`, the flow of
entries in that cell. -/
theorem exists_fill (c : C) {g₀ : G} (hg₀ : g₀ ∈ 𝒢.verts c) (z : G × β →₀ ℤ)
    (hz : ∀ e ∈ z.support, e.2 ∈ 𝒢.gens c ∧ e.1 ∈ 𝒢.verts c) (n : ℤ) {y : G →₀ ℤ}
    (hy : divergence ν z = n • y) :
    ∃ p ∈ entryGroup 𝒢 {c}, ∃ w, p.2 = z + n • w := by
  classical
  choose T hT using fun g : G => (show ∃ L : List (β × Bool), g ∈ 𝒢.verts c →
      (∀ x ∈ L, x.1 ∈ 𝒢.gens c) ∧ g₀ * wordValue ν L = g from
    if h : g ∈ 𝒢.verts c then (hconn c g₀ g hg₀ h).imp fun _ h' _ => h'
    else ⟨[], fun h' => absurd h' h⟩)
  obtain ⟨u, hu⟩ := hsurj g₀
  let u₀ := u.toWord
  have hu₀ : wordValue ν u₀ = g₀ := by rw [← lift_mk_eq, FreeGroup.mk_toWord, hu]
  let S : (G →₀ ℤ) →+ (G × β →₀ ℤ) :=
    Finsupp.liftAddHom fun g => zmultiplesHom _ (wordFlow ν g₀ (T g))
  have hS : ∀ g, S (Finsupp.single g 1) = wordFlow ν g₀ (T g) := fun g => by simp [S]
  let π₂ := AddMonoidHom.snd (C → G × β →₀ ℤ) (G × β →₀ ℤ)
  have hedge : ∀ e : G × β, e.2 ∈ 𝒢.gens c → e.1 ∈ 𝒢.verts c →
      S (divergence ν (Finsupp.single e 1)) + Finsupp.single e 1 ∈
        (entryGroup 𝒢 {c}).map π₂ := by
    intro e ha hg
    have hg' : e.1 * ν e.2 ∈ 𝒢.verts c := (hverts c _ _ ha).2 hg
    obtain ⟨h1, h2⟩ := hT _ hg
    obtain ⟨h3, h4⟩ := hT _ hg'
    set w := T e.1 ++ [(e.2, true)] ++ FreeGroup.invRev (T (e.1 * ν e.2)) with hw
    have hv : wordValue ν w = 1 := by
      rw [hw, wordValue_append, wordValue_append, wordValue_invRev,
        eq_inv_mul_of_mul_eq h2, eq_inv_mul_of_mul_eq h4]
      simp [letterValue, mul_assoc]
    refine ⟨entryFlows ν [(u₀, c, w)], ⟨_, ?_, rfl⟩, ?_⟩
    · simp only [List.mem_singleton, forall_eq, Set.mem_singleton_iff, and_true]
      refine ⟨fun x hx => ?_, hv, show wordValue ν u₀ ∈ 𝒢.verts c from hu₀.symm ▸ hg₀⟩
      simp only [hw, List.mem_append, List.mem_singleton, FreeGroup.invRev, List.mem_reverse,
        List.mem_map] at hx
      rcases hx with (hx | rfl) | ⟨x, hx, rfl⟩
      exacts [h1 x hx, ha, h3 x hx]
    · change (entryFlows ν [(u₀, c, w)]).2 = _
      simp only [entryFlows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hu₀, hw]
      rw [wordFlow_append, wordFlow_append, h2, wordValue_append, ← mul_assoc, h2,
        ← flow_mk ν _ (FreeGroup.invRev _), ← FreeGroup.inv_mk, flow_inv, lift_mk_eq,
        eq_inv_mul_of_mul_eq h4, divergence_single, flow_mk, map_sub, hS, hS]
      simp [wordFlow, letterValue, mul_assoc, sub_eq_add_neg, add_comm, add_left_comm]
      abel
  have hmem : S (divergence ν z) + z ∈ (entryGroup 𝒢 {c}).map π₂ := by
    rw [← Finsupp.sum_single z]
    simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine sum_mem fun e he => ?_
    rw [show Finsupp.single e (z e) = z e • Finsupp.single e (1 : ℤ) by simp, map_zsmul,
      map_zsmul, ← zsmul_add]
    exact zsmul_mem (hedge e (hz e he).1 (hz e he).2) _
  obtain ⟨p, hp, hpz⟩ := hmem
  refine ⟨p, hp, S y, hpz.trans ?_⟩
  rw [hy, map_zsmul, add_comm]

/-- The shift along the edges of triangles, `t ↦ t - t s`. -/
noncomputable def shiftDiff (ν : β → G) : (G × β × C →₀ ℤ) →+ (G × β × C →₀ ℤ) :=
  AddMonoidHom.id _ - Finsupp.mapDomain.addMonoidHom fun t => (t.1 * ν t.2.1, t.2.1, t.2.2)

/-- The values of the shift. -/
theorem shiftDiff_apply (b : G × β × C →₀ ℤ) (t : G × β × C) :
    shiftDiff ν b t = b t - b (t.1 * (ν t.2.1)⁻¹, t.2.1, t.2.2) := by
  have hinj : Function.Injective fun t : G × β × C => (t.1 * ν t.2.1, t.2.1, t.2.2) := by
    rintro ⟨g, s, c⟩ ⟨g', s', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    rw [mul_left_inj] at h1
    rw [h1]
  simp only [shiftDiff, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, Finsupp.sub_apply]
  congr 1
  conv_lhs => rw [show t = (fun t : G × β × C => (t.1 * ν t.2.1, t.2.1, t.2.2))
    (t.1 * (ν t.2.1)⁻¹, t.2.1, t.2.2) by simp]
  exact Finsupp.mapDomain_apply hinj _ _

/-- A finitely supported function with values divisible by `n` is a multiple of `n`. -/
theorem exists_eq_zsmul {α : Type*} {n : ℤ} {f : α →₀ ℤ} (h : ∀ a, n ∣ f a) :
    ∃ y : α →₀ ℤ, f = n • y := by
  choose k hk using h
  refine ⟨Finsupp.onFinset f.support (fun a => if f a = 0 then 0 else k a) fun a ha => ?_,
    Finsupp.ext fun a => ?_⟩
  · simp only [ne_eq, ite_eq_left_iff, Classical.not_imp] at ha
    exact Finsupp.mem_support_iff.2 ha.1
  · by_cases ha : f a = 0 <;> simp [ha, ← hk]

include hverts hsurj hconn in
/-- **The boundary of triangles is injective**, also modulo every `n`. -/
theorem dvd_of_dvd_boundary
    (hgen : ∀ w, FreeGroup.lift ν w = 1 →
      ∃ L : List (Entry β C), (∀ e ∈ L, IsEntry 𝒢 e) ∧ FreeGroup.mk (L.flatMap entryWord) = w)
    (hinf : ∀ a : β, Function.Injective fun k : ℕ => ν a ^ k)
    {Λ : Type*} (q : G × β → Λ)
    (hq : ∀ g s g' s', q (g, s) = q (g', s') ↔ s = s' ∧ ∃ k : ℤ, g' = g * ν s ^ k)
    (n : ℤ) (b : G × β × C →₀ ℤ)
    (hb : ∀ t ∈ b.support, t.2.1 ∈ 𝒢.gens t.2.2 ∧ t.1 ∈ 𝒢.verts t.2.2)
    (h1 : ∀ p, n ∣ b.mapDomain (fun t => (t.1, t.2.1)) p)
    (h2 : ∀ p, n ∣ b.mapDomain (fun t => (t.1, t.2.2)) p)
    (h3 : ∀ p, n ∣ b.mapDomain (fun t => (q (t.1, t.2.1), t.2.2)) p) (t : G × β × C) :
    n ∣ b t := by
  classical
  let pr : G × β × C → Λ × C := fun t => (q (t.1, t.2.1), t.2.2)
  let edgeOf : G × β × C → G × β := fun t => (t.1, t.2.1)
  let valid : G × β × C → Prop := fun t => t.2.1 ∈ 𝒢.gens t.2.2 ∧ t.1 ∈ 𝒢.verts t.2.2
  have hshift : ∀ (g : G) (s : β) (c : C) (k : ℤ),
      Finsupp.single (g, s, c) (1 : ℤ) - Finsupp.single (g * ν s ^ k, s, c) 1 ∈
        (shiftDiff (C := C) ν).range := by
    intro g s c k
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Finsupp.single (g * ν s ^ (k : ℤ), s, c) (1 : ℤ) -
          Finsupp.single (g * ν s ^ ((k : ℤ) + 1), s, c) 1 ∈ (shiftDiff (C := C) ν).range :=
        ⟨Finsupp.single (g * ν s ^ (k : ℤ), s, c) 1, by simp [shiftDiff, zpow_add_one, mul_assoc]⟩
      simpa using add_mem ih h
    | pred k ih =>
      have h : Finsupp.single (g * ν s ^ (-(k : ℤ) - 1), s, c) (1 : ℤ) -
          Finsupp.single (g * ν s ^ (-(k : ℤ)), s, c) 1 ∈ (shiftDiff (C := C) ν).range :=
        ⟨Finsupp.single (g * ν s ^ (-(k : ℤ) - 1), s, c) 1, by
          simp [shiftDiff, zpow_sub_one, mul_assoc]⟩
      simpa using sub_mem ih h
  -- the chain is a shift difference modulo `n`
  obtain ⟨e, he, hev⟩ : ∃ e : G × β × C →₀ ℤ, (∀ t, n ∣ b t - shiftDiff ν e t) ∧
      ∀ t ∈ e.support, valid t := by
    have : ∀ p : Λ × C, ∃ t : G × β × C, ∀ t', pr t' = p → pr t = p := fun p => by
      by_cases hp : ∃ t', pr t' = p
      · exact hp.imp fun t ht _ _ => ht
      · by_cases hne : Nonempty (G × β × C)
        · exact hne.elim fun t => ⟨t, fun t' ht' => absurd ⟨t', ht'⟩ hp⟩
        · exact absurd ⟨t⟩ hne
    choose r hr using this
    obtain ⟨y, hy⟩ := exists_eq_zsmul h3
    have hdiff : b - b.mapDomain (r ∘ pr) ∈ (shiftDiff (C := C) ν).range := by
      clear hb h1 h2 h3 hy
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [Finsupp.mapDomain_add, add_sub_add_comm]
        exact add_mem hx hy
      | single t k =>
        have ht : pr (r (pr t)) = pr t := hr (pr t) t rfl
        obtain ⟨hq', hc⟩ := Prod.ext_iff.1 ht
        obtain ⟨hs, j, hj⟩ := (hq _ _ _ _).1 hq'
        have h := zsmul_mem (hshift (r (pr t)).1 (r (pr t)).2.1 (r (pr t)).2.2 j) (-k)
        rw [← hj, hs, hc] at h
        have e1 : ((r (pr t)).1, t.2.1, (pr t).2) = r (pr t) :=
          Prod.ext rfl (Prod.ext hs.symm hc.symm)
        have e2 : (t.1, t.2.1, (pr t).2) = t := rfl
        rw [e1, e2] at h
        simpa [Finsupp.mapDomain_single, sub_eq_add_neg, add_comm, smul_add] using h
    obtain ⟨e, he⟩ := hdiff
    have hcong : ∀ t, n ∣ b t - shiftDiff ν e t := fun t => by
      rw [he, Finsupp.sub_apply, sub_sub_cancel, Finsupp.mapDomain_comp,
        show b.mapDomain pr = n • y from hy, Finsupp.mapDomain_smul]
      exact Dvd.intro _ rfl
    refine ⟨e.filter valid, fun t => ?_, fun t ht => (Finset.mem_filter.1
      (Finsupp.support_filter valid e ▸ ht)).2⟩
    have hiff : valid (t.1 * (ν t.2.1)⁻¹, t.2.1, t.2.2) ↔ valid t := by
      refine and_congr_right fun hs => ?_
      conv_rhs => rw [← inv_mul_cancel_right t.1 (ν t.2.1)]
      exact (hverts _ _ _ hs).symm
    rw [shiftDiff_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hv : valid t
    · rw [if_pos hv, if_pos (hiff.2 hv)]
      simpa [shiftDiff_apply] using hcong t
    · rw [if_neg hv, if_neg (mt hiff.1 hv),
        Finsupp.notMem_support_iff.1 fun h => hv (hb t h)]
      simp
  -- on every edge the functions `e` sum to a multiple of `n`
  have hE : ∀ p, n ∣ e.mapDomain edgeOf p := by
    have hcomm : ∀ x : G × β × C →₀ ℤ, ∀ g s, (shiftDiff ν x).mapDomain edgeOf (g, s) =
        x.mapDomain edgeOf (g, s) - x.mapDomain edgeOf (g * (ν s)⁻¹, s) := by
      intro x g s
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, Finsupp.mapDomain_add, Finsupp.add_apply, hu, hv]; ring
      | single t k =>
        simp only [shiftDiff, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
          Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_sub,
          Finsupp.sub_apply, Finsupp.single_apply, edgeOf, Prod.mk.injEq]
        congr 1
        refine if_congr ⟨fun ⟨ha, hs⟩ => ⟨?_, hs⟩, fun ⟨ha, hs⟩ => ⟨?_, hs⟩⟩ rfl rfl
        · rw [← ha, ← hs, mul_inv_cancel_right]
        · rw [ha, ← hs, inv_mul_cancel_right]
    have hstep : ∀ g s, n ∣ e.mapDomain edgeOf (g, s) - e.mapDomain edgeOf (g * (ν s)⁻¹, s) := by
      intro g s
      rw [← hcomm]
      obtain ⟨y, hy⟩ := exists_eq_zsmul (n := n) (f := b - shiftDiff ν e)
        fun t => by simpa using he t
      rw [show shiftDiff ν e = b - n • y by rw [← hy, sub_sub_cancel], Finsupp.mapDomain_sub,
        Finsupp.sub_apply, Finsupp.mapDomain_smul]
      exact dvd_sub (h1 _) (Dvd.intro _ rfl)
    rintro ⟨g, s⟩
    have hk : ∀ k : ℕ, n ∣ e.mapDomain edgeOf (g, s) -
        e.mapDomain edgeOf (g * (ν s ^ k)⁻¹, s) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := dvd_add ih (hstep (g * (ν s ^ k)⁻¹) s)
        rw [sub_add_sub_cancel, mul_assoc, ← mul_inv_rev, ← pow_succ'] at this
        exact this
    have hinj : Function.Injective fun k : ℕ => ((g * (ν s ^ k)⁻¹, s) : G × β) := fun i j h =>
      hinf s (inv_injective (mul_left_cancel (congrArg Prod.fst h)))
    obtain ⟨k, hk'⟩ := ((e.mapDomain edgeOf).support.finite_toSet.preimage hinj.injOn).exists_notMem
    simpa [Finsupp.notMem_support_iff.1 hk'] using hk k
  let z : C → G × β →₀ ℤ := fun c => (e.filter fun t => t.2.2 = c).mapDomain edgeOf
  let Cs := e.support.image fun t => t.2.2
  have hz0 : ∀ c, c ∉ Cs → z c = 0 := fun c hc => by
    have : e.filter (fun t => t.2.2 = c) = 0 := Finsupp.filter_eq_zero_iff _ _ |>.2 fun t ht => by
      by_contra h
      exact hc (Finset.mem_image.2 ⟨t, Finsupp.mem_support_iff.2 h, ht⟩)
    simp [z, this]
  have hzsum : ∑ c ∈ Cs, z c = e.mapDomain edgeOf := by
    simp only [z, ← Finsupp.mapDomain_finsetSum]
    congr 1
    ext t
    simp only [Finsupp.finsetSum_apply, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 fun ht => h (Finset.mem_image_of_mem _ ht)).symm
  have hdiv : ∀ c g, n ∣ divergence ν (z c) g := by
    intro c g
    have hkey : ∀ x : G × β × C →₀ ℤ,
        divergence ν ((x.filter fun t => t.2.2 = c).mapDomain edgeOf) g =
          (shiftDiff ν x).mapDomain (fun t => (t.1, t.2.2)) (g, c) := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => rw [Finsupp.filter_zero]; simp
      | add u v hu hv =>
        simp only [map_add, Finsupp.filter_add, Finsupp.mapDomain_add, Finsupp.add_apply, hu, hv]
      | single t k =>
        simp only [shiftDiff, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
          Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_sub,
          Finsupp.sub_apply, Finsupp.single_apply]
        by_cases ht : t.2.2 = c
        · rw [Finsupp.filter_single_of_pos (p := fun t : G × β × C => t.2.2 = c) ht,
            Finsupp.mapDomain_single, divergence_single]
          simp [edgeOf, ht, Finsupp.single_apply]
        · rw [Finsupp.filter_single_of_neg (p := fun t : G × β × C => t.2.2 = c) ht]
          simp [ht]
    obtain ⟨y, hy⟩ := exists_eq_zsmul (n := n) (f := b - shiftDiff ν e)
      fun t => by simpa using he t
    rw [hkey, show shiftDiff ν e = b - n • y by rw [← hy, sub_sub_cancel], Finsupp.mapDomain_sub,
      Finsupp.sub_apply, Finsupp.mapDomain_smul]
    exact dvd_sub (h2 _) (Dvd.intro _ rfl)
  -- fill each cell
  have hfill : ∀ c, ∃ p ∈ entryGroup 𝒢 {c}, ∃ w, p.2 = z c + n • w := by
    intro c
    by_cases hc : c ∈ Cs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨y, hy⟩ := exists_eq_zsmul (hdiv t.2.2)
      refine exists_fill 𝒢 hverts hsurj hconn _ (hev t ht).2 _ (fun p hp => ?_) n hy
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
      rw [Finsupp.support_filter, Finset.mem_filter] at ht'
      obtain ⟨h1, h2⟩ := hev t' ht'.1
      rw [ht'.2] at h1 h2
      exact ⟨h1, h2⟩
    · exact ⟨0, zero_mem _, 0, by simp [hz0 c hc]⟩
  choose p hp w hw using hfill
  have hsub : ∀ c, entryGroup 𝒢 {c} ≤ entryGroup 𝒢 Set.univ := by
    rintro c _ ⟨L, hL, rfl⟩
    exact ⟨L, fun e he => ⟨(hL e he).1, trivial⟩, rfl⟩
  have hsingle : ∀ c d, (p c).1 d = if d = c then (p c).2 else 0 := by
    intro c d
    obtain ⟨L, hL, hLp⟩ := hp c
    rw [← hLp]
    simp only [entryFlows, cellSum]
    split_ifs with h
    · subst h
      exact congrArg List.sum (List.map_congr_left fun e he => if_pos (hL e he).2)
    · refine List.sum_eq_zero fun f hf => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
      exact if_neg fun h' => h (h'.symm.trans (hL e he).2)
  have hP : ∑ c ∈ Cs, p c ∈ entryGroup 𝒢 Set.univ := sum_mem fun c _ => hsub c (hp c)
  obtain ⟨y, hy⟩ := exists_eq_zsmul hE
  obtain ⟨y', hy'0, hy'⟩ : ∃ y', divergence ν y' = 0 ∧ (∑ c ∈ Cs, p c).2 = n • y' := by
    have htot : (∑ c ∈ Cs, p c).2 = n • (y + ∑ c ∈ Cs, w c) := by
      rw [Prod.snd_sum, Finset.sum_congr rfl fun c _ => hw c, Finset.sum_add_distrib, hzsum, hy,
        zsmul_add, Finset.smul_sum]
    by_cases hn : n = 0
    · exact ⟨0, map_zero _, by simp [htot, hn]⟩
    refine ⟨_, ?_, htot⟩
    obtain ⟨L, hL, hLp⟩ := hP
    have : divergence ν (∑ c ∈ Cs, p c).2 = 0 := by
      rw [← hLp]
      change divergence ν (L.map fun e => wordFlow ν (wordValue ν e.1) e.2.2).sum = 0
      rw [map_list_sum]
      refine List.sum_eq_zero fun f hf => ?_
      obtain ⟨_, hm, rfl⟩ := List.mem_map.1 hf
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      rw [divergence_wordFlow, (hL e he).1.2.1, mul_one, sub_self]
    rw [htot, map_zsmul] at this
    exact (smul_eq_zero.1 this).resolve_left hn
  obtain ⟨v, hv1, hv2⟩ := exists_flow_eq hsurj (z := y') hy'0
  obtain ⟨L', hL', hLv⟩ := hgen v hv1
  have hQ : entryFlows ν L' ∈ entryGroup 𝒢 Set.univ := ⟨L', fun e he => ⟨hL' e he, trivial⟩, rfl⟩
  have hLv' : (entryFlows ν L').2 = y' := by
    rw [← hv2, ← hLv, (flow_mk_flatMap 𝒢 L' hL').2]; rfl
  obtain ⟨M, hM, hMp⟩ := sub_mem hP (zsmul_mem hQ n)
  have hzero := cellSum_eq_zero 𝒢 hverts hsurj hgen M (fun e he => (hM e he).1)
    ((congrArg Prod.snd hMp).trans (by simp [hy', hLv']))
  have hcell : ∀ c u, n ∣ z c u := by
    intro c u
    by_cases hc : c ∈ Cs
    · have h := congrFun (congrArg Prod.fst hMp) c
      rw [show (entryFlows ν M).1 c = 0 from hzero c] at h
      simp only [Prod.fst_sub, Prod.fst_sum, Pi.sub_apply, Finset.sum_apply, Prod.smul_fst,
        Pi.smul_apply, hsingle, Finset.sum_ite_eq, if_pos hc, hw] at h
      have h' := DFunLike.congr_fun h u
      simp only [Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul] at h'
      exact ⟨(entryFlows ν L').1 c u - w c u, by rw [mul_sub]; linarith⟩
    · simp [hz0 c hc]
  have het : ∀ t, n ∣ e t := fun t => by
    have h : z t.2.2 (t.1, t.2.1) = e t := by
      have hinj : Set.InjOn edgeOf {x : G × β × C | x.2.2 = t.2.2} := fun a ha a' ha' h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext h1 (Prod.ext h2 (ha.trans ha'.symm))
      have h0 := Finsupp.mapDomain_apply' {x : G × β × C | x.2.2 = t.2.2}
        (e.filter fun x => x.2.2 = t.2.2) (f := edgeOf) (fun x hx => by
          rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
          exact hx.2) hinj (a := t) rfl
      exact h0.trans (Finsupp.filter_apply_pos _ _ rfl)
    exact h ▸ hcell _ _
  have hfinal := dvd_add (he t) (dvd_sub (het t) (het (t.1 * (ν t.2.1)⁻¹, t.2.1, t.2.2)))
  rwa [← shiftDiff_apply, sub_add_cancel] at hfinal

end PictureCurvature
