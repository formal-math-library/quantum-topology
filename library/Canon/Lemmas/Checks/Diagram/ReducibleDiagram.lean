/-
Reducible diagrams: what is left of the picture outside a small disc about a crossing.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Diagram.Reduced

/-!
# Reducible diagrams in the plane

The definition `Diagram.PD.IsReducible` counts pieces of a code.  Chmutov, Duzhin and Mostovoy,
1.3.3, take the drawn diagram, a set of points of the plane, and cut a small neighbourhood of a
crossing out of it.  Here the two are compared: if the code is read off a plane diagram, then it is
reducible exactly when some crossing has the property that for all sufficiently small discs about
it the points of the curves outside the disc form a disconnected set.

## Main statements

* `Checks.ReducibleDiagram.eventually_isConnected_iff`: the comparison at one crossing.
* `Checks.ReducibleDiagram.isReducible_iff`: the comparison for the whole diagram.
-/

open Set Filter Topology

namespace Checks.ReducibleDiagram

open Diagram Diagram.PD

/-! ### A curve outside a small disc -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Points of a closed set that does not contain `p` are not near `p`. -/
theorem eventually_le_dist {X : Type*} [PseudoMetricSpace X] {F : Set X} (hF : IsClosed F) {p : X}
    (hp : p ∉ F) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ F, r ≤ dist q p := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hF.isOpen_compl.mem_nhds hp)
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr q hq
  by_contra hlt
  exact hb (Metric.mem_ball.2 ((not_le.1 hlt).trans_le hr.2)) hq

/-- Near a parameter with a nonzero derivative, a curve moves away from the point with this
parameter in both directions. -/
theorem exists_dist_le_dist {γ : ℝ → E} {a : ℝ} {v : E} (hγ : HasStrictDerivAt γ v a)
    (hv : v ≠ 0) : ∃ δ > 0, ∀ s t, |s - a| < δ → |t - a| < δ → 0 ≤ (s - a) * (t - s) →
      dist (γ s) (γ a) ≤ dist (γ t) (γ a) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
    (hγ.isLittleO.def (c := ‖v‖ / 4) (by positivity))
  refine ⟨δ, hδ, fun s t hs ht hst => ?_⟩
  have key : ∀ u w : ℝ, |u - a| < δ → |w - a| < δ →
      ∃ z : E, γ u - γ w = (u - w) • (v + z) ∧ ‖z‖ ≤ ‖v‖ / 4 := fun u w hu hw => by
    have h := hb (y := (u, w)) (max_lt hu hw)
    rcases eq_or_ne u w with rfl | hne
    · exact ⟨0, by simp, by simpa using by positivity⟩
    · have h0 : u - w ≠ 0 := sub_ne_zero.2 hne
      refine ⟨(u - w)⁻¹ • (γ u - γ w - (u - w) • v), ?_, ?_⟩
      · rw [smul_add, smul_inv_smul₀ h0]
        abel
      · rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h0), mul_comm]
        simpa using h
  obtain ⟨x, hx, hxv⟩ := key s a hs (by simpa using hδ)
  obtain ⟨y, hy, hyv⟩ := key t s ht hs
  have hi : 0 ≤ inner ℝ (v + x) (v + y) := by
    have h1 := abs_le.1 (abs_real_inner_le_norm x v)
    have h2 := abs_le.1 (abs_real_inner_le_norm v y)
    have h3 := abs_le.1 (abs_real_inner_le_norm x y)
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x, norm_nonneg y, mul_le_mul hxv hyv (norm_nonneg y) (by positivity)]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    show γ t - γ a = (γ s - γ a) + (γ t - γ s) by abel, norm_add_sq_real, hx, hy,
    inner_smul_left, inner_smul_right]
  have := mul_nonneg hst hi
  simp only [RCLike.conj_to_real]
  nlinarith [sq_nonneg ‖(t - s) • (v + y)‖]

/-- Let a curve not meet `p` between the parameters `e` and `m`, except perhaps at `e`.  Then
outside every small disc about `p` lies, with each parameter, the whole way from it to `m`. -/
theorem eventually_le_dist_of_uIcc {γ : ℝ → E} {e m : ℝ} {v p : E} (hγ : HasStrictDerivAt γ v e)
    (hv : v ≠ 0) (hc : Continuous γ) (hp : ∀ t ∈ uIcc e m, t ≠ e → γ t ≠ p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ uIcc e m, r ≤ dist (γ x) p → ∀ z ∈ uIcc x m,
      r ≤ dist (γ z) p := by
  by_cases he : γ e = p
  · subst he
    obtain ⟨δ, hδ, hmono⟩ := exists_dist_le_dist hγ hv
    have hK : IsCompact (uIcc e m ∩ {t | δ ≤ |t - e|}) :=
      isCompact_uIcc.inter_right (isClosed_le continuous_const (by fun_prop))
    filter_upwards [eventually_le_dist (hK.image hc).isClosed (p := γ e) (by
      rintro ⟨t, ⟨ht, htδ⟩, hte⟩
      refine hp t ht ?_ hte
      rintro rfl
      simp at htδ
      linarith)] with r hr x hx hxr z hz
    have hz' : z ∈ uIcc e m := uIcc_subset_uIcc_right hx hz
    rcases le_or_gt δ |z - e| with hle | hlt
    · exact hr _ ⟨z, ⟨hz', hle⟩, rfl⟩
    · have hxz : 0 ≤ (x - e) * (z - x) := by
        rcases le_total e m with h | h
        · rw [uIcc_of_le h] at hx
          rw [uIcc_of_le hx.2] at hz
          exact mul_nonneg (by linarith [hx.1]) (by linarith [hz.1])
        · rw [uIcc_of_ge h] at hx
          rw [uIcc_of_ge hx.1] at hz
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hz.2])
      have hxe : |x - e| < δ := by
        rcases le_total e m with h | h
        · rw [uIcc_of_le h] at hx
          rw [uIcc_of_le hx.2] at hz
          rw [abs_lt] at hlt ⊢
          constructor <;> linarith [hx.1, hz.1]
        · rw [uIcc_of_ge h] at hx
          rw [uIcc_of_ge hx.1] at hz
          rw [abs_lt] at hlt ⊢
          constructor <;> linarith [hx.2, hz.2]
      exact hxr.trans (hmono x z hxe hlt hxz)
  · filter_upwards [eventually_le_dist (isCompact_uIcc.image hc).isClosed (p := p) (by
      rintro ⟨t, ht, rfl⟩
      by_cases hte : t = e
      · exact he (by rw [hte])
      · exact hp t ht hte rfl)] with r hr x hx _ z hz
    exact hr _ ⟨z, uIcc_subset_uIcc_right hx hz, rfl⟩

/-- An immersed arc that meets `p` at most in its ends stays connected when a small disc about
`p` is cut out of it. -/
theorem eventually_isConnected_diff_ball {γ : ℝ → E} {a b : ℝ} {p : E} (hab : a < b)
    (hγ : ContDiff ℝ 1 γ) (hd : ∀ t, deriv γ t ≠ 0) (hp : ∀ t ∈ Ioo a b, γ t ≠ p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsConnected (γ '' Icc a b \ Metric.ball p r) := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hs : ∀ t, HasStrictDerivAt γ (deriv γ t) t := fun t =>
    hγ.contDiffAt.hasStrictDerivAt (by simp)
  filter_upwards [eventually_le_dist_of_uIcc (m := m) (hs a) (hd a) hγ.continuous (fun t ht hta =>
      hp t (by
        rw [uIcc_of_le ham.le] at ht
        exact ⟨lt_of_le_of_ne ht.1 hta.symm, ht.2.trans_lt hmb⟩)),
    eventually_le_dist_of_uIcc (m := m) (hs b) (hd b) hγ.continuous (fun t ht htb =>
      hp t (by
        rw [uIcc_of_ge hmb.le] at ht
        exact ⟨ham.trans_le ht.1, lt_of_le_of_ne ht.2 htb⟩)),
    eventually_le_dist (isClosed_singleton (x := γ m)) (p := p) (fun h => hp m ⟨ham, hmb⟩ h.symm)]
    with r h1 h2 h3
  have e : γ '' Icc a b \ Metric.ball p r = γ '' {t ∈ Icc a b | r ≤ dist (γ t) p} := by
    ext q
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hq⟩
      exact ⟨t, ⟨ht, not_lt.1 hq⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hq⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, not_lt.2 hq⟩
  rw [e]
  have hsub : ∀ x ∈ {t ∈ Icc a b | r ≤ dist (γ t) p},
      uIcc x m ⊆ {t ∈ Icc a b | r ≤ dist (γ t) p} := by
    rintro x ⟨hx, hxr⟩ z hz
    refine ⟨uIcc_subset_Icc hx ⟨ham.le, hmb.le⟩ hz, ?_⟩
    rcases le_total x m with h | h
    · exact h1 x (by rw [uIcc_of_le ham.le]; exact ⟨hx.1, h⟩) hxr z hz
    · exact h2 x (by rw [uIcc_of_ge hmb.le]; exact ⟨h, hx.2⟩) hxr z hz
  have hcon : IsConnected {t ∈ Icc a b | r ≤ dist (γ t) p} :=
    ⟨⟨m, ⟨ham.le, hmb.le⟩, h3 _ rfl⟩, isPreconnected_of_forall m fun x hx =>
      ⟨uIcc x m, hsub x hx, right_mem_uIcc, left_mem_uIcc, isPreconnected_uIcc⟩⟩
  exact hcon.image γ hγ.continuous.continuousOn

end Curve

/-! ### Chains of arcs -/

section Chains

variable {P : PD}

/-- The crossing `c` is an end of the arc of the dart `d`. -/
def IsEnd (c : P.Crossing) (d : P.Dart) : Prop := c = d.1 ∨ c = (P.edge d).1

/-- The ends of an arc are equal or neighbours. -/
theorem IsEnd.eq_or_adj {c c' : P.Crossing} {d : P.Dart} (h : IsEnd c d) (h' : IsEnd c' d) :
    c = c' ∨ P.Adj c c' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨d.2, rfl⟩
  · exact Or.inr (P.adj_symm ⟨d.2, rfl⟩)
  · exact Or.inl rfl

/-- Of the two darts of a strand through a crossing one leaves the crossing. -/
theorem exists_out (o : P.Orientation) (c : P.Crossing) (i : ZMod 4) :
    ∃ j, (j = i ∨ j = i + 2) ∧ o.out (c, j) = true := by
  by_cases h : o.out (c, i) = true
  · exact ⟨i, Or.inl rfl, h⟩
  · refine ⟨i + 2, Or.inr rfl, ?_⟩
    have := o.out_opp (c, i)
    rw [Bool.not_eq_true] at h
    rwa [h] at this

/-- Neighbouring crossings are the ends of an arc that leaves one of them. -/
theorem exists_isEnd_of_adj (o : P.Orientation) {c c' : P.Crossing} (h : P.Adj c c') :
    ∃ d, o.out d = true ∧ IsEnd c d ∧ IsEnd c' d := by
  obtain ⟨i, rfl⟩ := h
  by_cases hi : o.out (c, i) = true
  · exact ⟨(c, i), hi, Or.inl rfl, Or.inr rfl⟩
  · refine ⟨P.edge (c, i), ?_, Or.inr ?_, Or.inl rfl⟩
    · rw [o.out_edge]
      simpa using hi
    · rw [P.edge_edge]

/-- Let two arcs be neighbours when they are equal or have a common end other than `c`, and let
the components without crossings be on their own.  Then any two of all these can be joined by a
chain exactly when cutting out `c` leaves one piece. -/
theorem forall_reflTransGen_iff (o : P.Orientation) (c : P.Crossing) {L : Type*}
    (hL : 0 < P.loops ↔ Nonempty L)
    {R : {d // o.out d = true} ⊕ L → {d // o.out d = true} ⊕ L → Prop}
    (hd : ∀ d e, R (.inl d) (.inl e) ↔ d = e ∨ ∃ x, x ≠ c ∧ IsEnd x d.1 ∧ IsEnd x e.1)
    (hl : ∀ d l, ¬ R (.inl d) (.inr l)) :
    (∀ x y, Relation.ReflTransGen R x y) ↔ ¬ 1 < P.numPiecesWithout c := by
  have hcount : 1 < P.numPiecesWithout c ↔ 0 < P.loops ∨ (∃ k, (P.edge (c, k)).1 = c) ∨
      ∃ c' c'', c' ≠ c ∧ c'' ≠ c ∧
        ¬ Relation.ReflTransGen (fun x y => y ≠ c ∧ P.Adj x y) c' c'' := by
    have h1 := P.card_search_pos c (P.ballAvoiding c)
    rw [← P.one_lt_card_search_iff (fun _ => rfl) (P.mem_ballAvoiding_succ c), numPiecesWithout]
    omega
  rw [hcount]
  constructor
  · rintro h (h0 | ⟨i, hi⟩ | ⟨c', c'', hc', hc'', hn⟩)
    · obtain ⟨l⟩ := hL.1 h0
      obtain ⟨j, -, hj⟩ := exists_out o c 0
      have : ∀ y, Relation.ReflTransGen R (.inl ⟨(c, j), hj⟩) y → ∃ e, y = .inl e := by
        intro y hy
        induction hy with
        | refl => exact ⟨_, rfl⟩
        | @tail b y _ hby ih =>
          obtain ⟨e, rfl⟩ := ih
          rcases y with y | y
          · exact ⟨y, rfl⟩
          · exact absurd hby (hl e y)
      obtain ⟨e, he⟩ := this _ (h _ (.inr l))
      cases he
    · obtain ⟨d, hdo, hdc, hdc'⟩ : ∃ d : P.Dart, o.out d = true ∧ d.1 = c ∧ (P.edge d).1 = c := by
        by_cases ho : o.out (c, i) = true
        · exact ⟨_, ho, rfl, hi⟩
        · exact ⟨P.edge (c, i), by rw [o.out_edge]; simpa using ho, hi, by rw [P.edge_edge]⟩
      have : ∀ y, Relation.ReflTransGen R (.inl ⟨d, hdo⟩) y → y = .inl ⟨d, hdo⟩ := by
        intro y hy
        induction hy with
        | refl => rfl
        | @tail b y _ hby ih =>
          subst ih
          rcases y with y | y
          · rcases (hd _ _).1 hby with rfl | ⟨x, hx, hxd, -⟩
            · rfl
            · exact absurd (hxd.elim (fun e => e.trans hdc) fun e => e.trans hdc') hx
          · exact absurd hby (hl _ y)
      obtain ⟨j, hj, hjo⟩ := exists_out o c (d.2 + 1)
      have he := this _ (h _ (.inl ⟨(c, j), hjo⟩))
      have he' : j = d.2 := congrArg Prod.snd (Subtype.ext_iff.1 (Sum.inl_injective he))
      revert hj
      rw [he']
      exact (by decide : ∀ i : ZMod 4, ¬ (i = i + 1 ∨ i = i + 1 + 2)) _
    · obtain ⟨i, -, hi⟩ := exists_out o c' 0
      obtain ⟨j, -, hj⟩ := exists_out o c'' 0
      have : ∀ y, Relation.ReflTransGen R (.inl ⟨(c', i), hi⟩) y → ∃ e, y = .inl e ∧ ∀ x, x ≠ c →
          IsEnd x e.1 → Relation.ReflTransGen (fun x y => y ≠ c ∧ P.Adj x y) c' x := by
        intro y hy
        induction hy with
        | refl =>
          refine ⟨_, rfl, fun x hx hxe => ?_⟩
          rcases IsEnd.eq_or_adj (Or.inl rfl) hxe with h1 | h1
          · rw [← h1]
          · exact .single ⟨hx, h1⟩
        | @tail b y _ hby ih =>
          obtain ⟨b, rfl, ih⟩ := ih
          rcases y with e | l
          · refine ⟨e, rfl, fun x hx hxe => ?_⟩
            rcases (hd _ _).1 hby with rfl | ⟨z, hz, hzb, hze⟩
            · exact ih x hx hxe
            · rcases hze.eq_or_adj hxe with h2 | h2
              · exact h2 ▸ ih z hz hzb
              · exact (ih z hz hzb).tail ⟨hx, h2⟩
          · exact absurd hby (hl b l)
      obtain ⟨e, he, hx⟩ := this _ (h _ (.inl ⟨(c'', j), hj⟩))
      cases he
      exact hn (hx _ hc'' (Or.inl rfl))
  · intro h
    push Not at h
    obtain ⟨h0, hself, hjoin⟩ := h
    have hend : ∀ d : P.Dart, ∃ x, x ≠ c ∧ IsEnd x d := fun ⟨c', i⟩ => by
      by_cases hdc : c' = c
      · exact ⟨_, hdc ▸ hself i, Or.inr rfl⟩
      · exact ⟨_, hdc, Or.inl rfl⟩
    have hchain : ∀ x y, Relation.ReflTransGen (fun x y => y ≠ c ∧ P.Adj x y) x y → x ≠ c →
        ∀ d e : {d // o.out d = true}, IsEnd x d.1 → IsEnd y e.1 →
          Relation.ReflTransGen R (.inl d) (.inl e) := by
      intro x y hxy hx
      induction hxy with
      | refl => exact fun d e hxd hxe => .single ((hd d e).2 (Or.inr ⟨x, hx, hxd, hxe⟩))
      | @tail b y _ hby ih =>
        intro d e hxd hye
        obtain ⟨f, hf, hbf, hyf⟩ := exists_isEnd_of_adj o hby.2
        exact (ih d ⟨f, hf⟩ hxd hbf).tail ((hd _ e).2 (Or.inr ⟨y, hby.1, hyf, hye⟩))
    have hL' : IsEmpty L := not_nonempty_iff.1 fun h1 => absurd (hL.2 h1) (by omega)
    rintro (d | l) (e | l')
    · obtain ⟨x, hx, hxd⟩ := hend d.1
      obtain ⟨y, hy, hye⟩ := hend e.1
      exact hchain x y (hjoin x y hx hy) hx d e hxd hye
    · exact hL'.elim l'
    · exact hL'.elim l
    · exact hL'.elim l

end Chains

/-! ### The picture of the code -/

section Picture

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **One crossing.**  Outside every sufficiently small disc about a crossing, the points of the
curves form a connected set exactly when cutting the crossing out of the code leaves one piece. -/
theorem eventually_isConnected_iff (h : P.IsMarking o D comp par) (c : P.Crossing) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (IsConnected ((⋃ i, range (D i)) \ Metric.ball (D (comp (c, 0)) (par (c, 0))) r) ↔
        ¬ 1 < P.numPiecesWithout c) := by
  choose! b hab hb hfree using fun (d : P.Dart) (hd : o.out d = true) => h.exists_free_of_out hd
  set pt : P.Crossing → EuclideanSpace ℝ (Fin 2) := fun x => D (comp (x, 0)) (par (x, 0))
  have hcr : ∀ x, pt x ∈ D.crossings := fun x => h.mem_crossings (x, 0)
  have hinj : ∀ {x y}, pt x = pt y → x = y := fun hxy => h.bijOn.injOn (mem_univ _) (mem_univ _) hxy
  have hleft : ∀ d, D (comp d) (par d) = pt d.1 := fun d => h.apply_dart_eq d
  have hright : ∀ d, o.out d = true → D (comp d) (b d) = pt (P.edge d).1 := fun d hd => by
    rw [← D.apply_eq_of_sameParam (hb d hd), hleft]
  have hper : ∀ {i j s t}, SameParam i j s t → D i s = D j t := fun hs => D.apply_eq_of_sameParam hs
  -- the arcs and the closed curves without crossings
  let A : {d // o.out d = true} ⊕ {i // ∀ t, D i t ∉ D.crossings} →
    Set (EuclideanSpace ℝ (Fin 2)) :=
    Sum.elim (fun d => D (comp d.1) '' Icc (par d.1) (b d.1)) fun i => range (D i.1)
  have hA : ⋃ i, range (D i) = ⋃ x, A x := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset ?_)
    · rintro _ ⟨t, rfl⟩
      rw [mem_iUnion]
      by_cases hi : ∃ t, D i t ∈ D.crossings
      · by_cases ht : D i t ∈ D.crossings
        · obtain ⟨d, ⟨hd, hdo⟩, -⟩ := h.existsUnique_dart ht true
          exact ⟨.inl ⟨d, hdo⟩, par d, left_mem_Icc.2 (hab d hdo).le, hper hd⟩
        · obtain ⟨d, a', b', hat, htb, hdo, hda, -, hfr⟩ := h.exists_free_Ioo ht hi
          have hs := hper (hda.add_right (t - a'))
          rw [add_sub_cancel] at hs
          refine ⟨.inl ⟨d, hdo⟩, _, ⟨by linarith, ?_⟩, hs⟩
          by_contra hlt
          rw [not_le] at hlt
          refine hfr (a' + (b d - par d)) ⟨by linarith [hab d hdo], by linarith⟩ ?_
          rw [← hper (hda.add_right (b d - par d)), add_sub_cancel, hright d hdo]
          exact hcr _
      · exact ⟨.inr ⟨i, not_exists.1 hi⟩, t, rfl⟩
    · rintro (d | i)
      · exact (image_subset_range _ _).trans (subset_iUnion (fun i => range (D i)) _)
      · exact subset_iUnion (fun i => range (D i)) _
  have hend : ∀ d : {d // o.out d = true}, ∀ x, pt x ∈ A (.inl d) ↔ IsEnd x d.1 := by
    rintro ⟨d, hd⟩ x
    constructor
    · rintro ⟨t, ht, hx⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inl (hinj (hx.symm.trans (hleft d)))
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr (hinj (hx.symm.trans (hright d hd)))
        · exact absurd (hx ▸ hcr x) (hfree d hd t ⟨h1, h2⟩)
    · rintro (rfl | rfl)
      · exact ⟨_, left_mem_Icc.2 (hab d hd).le, hleft d⟩
      · exact ⟨_, right_mem_Icc.2 (hab d hd).le, hright d hd⟩
  have hclosed : ∀ x, IsClosed (A x) := by
    rintro (d | i)
    · exact (isCompact_Icc.image (D.contDiff _).continuous).isClosed
    · change IsClosed (range (D i.1))
      rw [← (D.periodic i.1).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
      exact (isCompact_Icc.image (D.contDiff _).continuous).isClosed
  have hloop : ∀ i : {i // ∀ t, D i t ∉ D.crossings}, pt c ∉ A (.inr i) := by
    rintro i ⟨t, ht⟩
    exact i.2 t (ht ▸ hcr c)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d : {d // o.out d = true},
      IsConnected (A (.inl d) \ Metric.ball (pt c) r) :=
    eventually_all.2 fun d => eventually_isConnected_diff_ball (hab _ d.2)
      ((D.contDiff _).of_le (by simp)) (D.deriv_ne_zero _) fun t ht he =>
        hfree _ d.2 t ht (he ▸ hcr c)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : {i // ∀ t, D i t ∉ D.crossings},
      ∀ q ∈ A (.inr i), r ≤ dist q (pt c) :=
    eventually_all.2 fun i => eventually_le_dist (hclosed _) (hloop i)
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ pt '' {c}ᶜ, r ≤ dist q (pt c) :=
    eventually_le_dist (toFinite _).isClosed (by
      rintro ⟨x, hx, hxc⟩
      exact hx (hinj hxc))
  have hle : ∀ d e : {d // o.out d = true}, ∀ s ∈ Icc (par d.1) (b d.1),
      ∀ t ∈ Icc (par e.1) (b e.1), SameParam (comp d.1) (comp e.1) s t →
        D (comp d.1) s ∉ D.crossings → t - par e.1 ≤ s - par d.1 := by
    intro d e s hs t ht hst hsc
    by_contra hlt
    rw [not_le] at hlt
    have hsd : par d.1 < s := lt_of_le_of_ne hs.1 fun he => hsc (he ▸ h.mem_crossings d.1)
    refine hfree e.1 e.2 (t + (par d.1 - s)) ⟨by linarith, by linarith [ht.2]⟩ ?_
    rw [← hper (hst.add_right (par d.1 - s)), add_sub_cancel]
    exact h.mem_crossings d.1
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with r h1 h2 h3 hr
  have hconn : ∀ x, IsConnected (A x \ Metric.ball (pt c) r) := by
    rintro (d | i)
    · exact h1 d
    · have hdis : Disjoint (A (.inr i)) (Metric.ball (pt c) r) :=
        disjoint_left.2 fun q hq hqb => (h2 i q hq).not_gt hqb
      rw [hdis.sdiff_eq_left]
      exact isConnected_range (D.contDiff _).continuous
  rw [hA, iUnion_sdiff, isConnected_iUnion_iff_reflTransGen hconn
    fun x => (hclosed x).sdiff Metric.isOpen_ball]
  obtain ⟨j, -, hj⟩ := exists_out o c 0
  rw [and_iff_right ⟨.inl ⟨_, hj⟩⟩]
  refine forall_reflTransGen_iff o c ?_ (fun d e => ⟨?_, ?_⟩) ?_
  · rw [h.loops_eq, Nat.card_pos_iff]
    exact and_iff_left inferInstance
  · rintro ⟨q, ⟨hqd, hq⟩, hqe, -⟩
    by_cases hqc : q ∈ D.crossings
    · obtain ⟨x, -, rfl⟩ := h.bijOn.surjOn hqc
      refine Or.inr ⟨x, ?_, (hend d x).1 hqd, (hend e x).1 hqe⟩
      rintro rfl
      exact hq (Metric.mem_ball_self hr)
    · obtain ⟨s, hs, hsq⟩ := hqd
      obtain ⟨t, ht, htq⟩ := hqe
      have hst : SameParam (comp d.1) (comp e.1) s t := by
        by_contra hne
        exact hqc ⟨_, _, s, t, hsq, htq, hne⟩
      have he : par e.1 = t + (par d.1 - s) := by
        have e1 := hle d e s hs t ht hst (hsq ▸ hqc)
        have e2 := hle e d t ht s hs hst.symm (htq ▸ hqc)
        linarith
      refine Or.inl (Subtype.ext (h.dart_ext ?_ (d.2.trans e.2.symm)))
      have := hst.add_right (par d.1 - s)
      rwa [add_sub_cancel, ← he] at this
  · rintro (rfl | ⟨x, hx, hxd, hxe⟩)
    · simpa using (h1 d).nonempty
    · have hxr : pt x ∉ Metric.ball (pt c) r := not_lt.2 (h3 _ ⟨x, hx, rfl⟩)
      exact ⟨pt x, ⟨(hend d x).2 hxd, hxr⟩, (hend e x).2 hxe, hxr⟩
  · rintro d i ⟨q, ⟨⟨t, -, ht⟩, -⟩, ⟨u, hu⟩, -⟩
    by_cases hs : SameParam (comp d.1) i.1 t u
    · exact i.2 (par d.1) (hs.1 ▸ h.mem_crossings d.1)
    · exact i.2 u (hu.symm ▸ ⟨_, _, t, u, ht, hu, hs⟩)

/-- **Reducible diagrams.**  Let a code be read off a plane diagram.  It is reducible exactly when
for some crossing of the diagram the curves become disconnected by cutting out any sufficiently
small disc about the crossing. -/
theorem isReducible_iff (h : P.Presents o D) :
    P.IsReducible ↔ ∃ p ∈ D.crossings, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ¬ IsConnected ((⋃ i, range (D i)) \ Metric.ball p r) := by
  obtain ⟨comp, par, h⟩ := h
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨_, h.mem_crossings (c, 0), ?_⟩
    filter_upwards [eventually_isConnected_iff h c] with r hr hcon
    exact hr.1 hcon hc
  · rintro ⟨p, hp, hr⟩
    obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn hp
    obtain ⟨r, h1, h2⟩ := (hr.and (eventually_isConnected_iff h c)).exists
    exact ⟨c, not_not.1 fun hc => h1 (h2.2 hc)⟩

end Picture

end Checks.ReducibleDiagram
