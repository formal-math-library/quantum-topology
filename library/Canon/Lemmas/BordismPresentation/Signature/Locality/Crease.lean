/-
Moving the piece of a gluing off itself in a closed union of two gluings.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Moving a piece with a crease off itself

Let a compact space `V` be made of four collared quarters: `a ε : W ε → V` with collars of `P`
and `b ε : Y ε → V` with collars of `Q`, for two values of `ε`.  The first two meet along the
part of `P` outside a closed set `S`, the last two along the part of `Q` outside a closed set
`T`, and each of the first meets each of the last only over `S` and `T`.  If `T` is, within `Q`,
a deformation retract of a neighbourhood, keeping the rest, and `P` can be moved so that the
closure of `Sᶜ` leaves `S`, then a neighbourhood of the piece can be moved within `V` into the
first two quarters off the piece.  Nothing is asked of `V` along the crease.

## Main results

* `BordismPresentation.SignatureLayer.exists_homotopy_off_piece`.
-/

open Set Topology Manifold

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- A homotopy defined on a compact space and compatible with a map to a Hausdorff space descends
to the image of the map. -/
theorem exists_homotopy_of_compatible {X V Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace V] [T2Space V] [TopologicalSpace Z] (π : C(X, V))
    (f : C(unitInterval × X, Z)) (hf : ∀ τ x x', π x = π x' → f (τ, x) = f (τ, x')) :
    ∃ G : C(unitInterval × range π, Z), ∀ τ x, G (τ, ⟨π x, mem_range_self x⟩) = f (τ, x) := by
  let q : C(X, range π) :=
    ⟨fun x => ⟨π x, mem_range_self x⟩, π.continuous.subtype_mk _⟩
  let Q : C(unitInterval × X, unitInterval × range π) := (ContinuousMap.id _).prodMap q
  have hs : Function.Surjective Q := by
    rintro ⟨τ, _, x, rfl⟩
    exact ⟨(τ, x), rfl⟩
  have hq : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hs
  have hff : Function.FactorsThrough f Q := fun p p' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact (hf p.1 p.2 p'.2 (congrArg Subtype.val h₂)).trans (congrArg (fun τ => f (τ, p'.2)) h₁)
  exact ⟨hq.lift f hff, fun τ x => DFunLike.congr_fun (hq.lift_comp f hff) (τ, x)⟩

variable {V : Type} [TopologicalSpace V] [T2Space V]
  {W Y : Bool → Type} [∀ ε, TopologicalSpace (W ε)] [∀ ε, CompactSpace (W ε)]
  [∀ ε, TopologicalSpace (Y ε)] [∀ ε, CompactSpace (Y ε)]
  {P Q : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
  {S : Set P} {T : Set Q} {a : ∀ ε, C(W ε, V)} {b : ∀ ε, C(Y ε, V)}
  {c : ∀ ε, EuclideanHalfSpace 1 × P → W ε} {d : ∀ ε, EuclideanHalfSpace 1 × Q → Y ε}

omit [T2Space V] in
/-- The point of a collar at a height, in the ambient space. -/
theorem continuous_collar_point {A R : Type} [TopologicalSpace A] [TopologicalSpace R]
    (a : C(A, V)) {c : EuclideanHalfSpace 1 × R → A} (hc : Continuous c) {X : Type}
    [TopologicalSpace X] {t : X → ℝ} (ht : Continuous t) {r : X → R} (hr : Continuous r) :
    Continuous fun x => a (c (halfLineMk (t x), r x)) :=
  a.continuous.comp (hc.comp ((continuous_halfLineMk.comp ht).prodMk hr))

/-- Points of a collar at nonnegative heights agree only at equal heights. -/
theorem halfLineMk_injective_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : halfLineMk s = halfLineMk t) : s = t := by
  rw [← halfLineCoord_mk_of_nonneg hs, h, halfLineCoord_mk_of_nonneg ht]

/-- **A piece with a crease can be moved off itself.** -/
theorem exists_homotopy_off_piece (hS : IsClosed S) (hT : IsClosed T)
    (hai : ∀ ε, Function.Injective (a ε)) (hbi : ∀ ε, Function.Injective (b ε))
    (hcov : ∀ v, (∃ ε w, a ε w = v) ∨ ∃ ε y, b ε y = v)
    (hc : ∀ ε, IsOpenEmbedding (c ε)) (hd : ∀ ε, IsOpenEmbedding (d ε))
    (haa : ∀ ε η w w', ε ≠ η → a ε w = a η w' →
      ∃ x ∈ closure Sᶜ, w = c ε (halfLineMk 0, x) ∧ w' = c η (halfLineMk 0, x))
    (haa' : ∀ ε η, ∀ x ∈ closure Sᶜ, a ε (c ε (halfLineMk 0, x)) = a η (c η (halfLineMk 0, x)))
    (hab : ∀ ε η w y, a ε w = b η y →
      ∃ x ∈ S, ∃ q ∈ T, w = c ε (halfLineMk 0, x) ∧ y = d η (halfLineMk 0, q))
    (hba : ∀ ε, ∀ q ∈ T, ∃ η w, a η w = b ε (d ε (halfLineMk 0, q)))
    (hbb : ∀ ε η y y', ε ≠ η → b ε y = b η y' →
      ∃ q, y = d ε (halfLineMk 0, q) ∧ y' = d η (halfLineMk 0, q))
    (hbb' : ∀ ε η, ∀ q ∈ closure Tᶜ,
      b ε (d ε (halfLineMk 0, q)) = b η (d η (halfLineMk 0, q)))
    (Φ : C(unitInterval × P, P)) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦ : ∀ τ, ∀ x ∈ closure Sᶜ, Φ (τ, x) ∈ closure Sᶜ)
    (hΦ1 : ∀ x ∈ closure Sᶜ, Φ (1, x) ∉ S)
    {M : Set Q} (hM : IsOpen M) (hTM : T ⊆ M) (Ψ : C(unitInterval × M, Q))
    (hΨ0 : ∀ x : M, Ψ (0, x) = x) (hΨT : ∀ τ (x : M), (x : Q) ∈ T → Ψ (τ, x) = x)
    (hΨ : ∀ τ (x : M), (x : Q) ∈ closure Tᶜ → Ψ (τ, x) ∈ closure Tᶜ)
    (hΨ1 : ∀ x : M, Ψ (1, x) ∈ T) :
    ∃ N : Set V, IsOpen N ∧ (∀ ε, ∀ x ∈ S, a ε (c ε (halfLineMk 0, x)) ∈ N) ∧
      ∃ G : C(unitInterval × N, V), (∀ v : N, G (0, v) = v) ∧
        ∀ v : N, ∃ ε w, a ε w = G (1, v) ∧ ∀ x ∈ S, w ≠ c ε (halfLineMk 0, x) := by
  obtain ⟨M₀, hM₀, hTM₀, hM₀M⟩ := normal_exists_closure_subset hT hM hTM
  let K : Set Q := closure M₀
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let inK : C(K, M) := ⟨fun q => ⟨q.1, hM₀M q.2⟩, continuous_subtype_val.subtype_mk _⟩
  let πA : C(Bool × unitInterval × P, V) :=
    ⟨fun p => a p.1 (c p.1 (halfLineMk p.2.1, p.2.2)), continuous_prod_of_discrete_left.2
      fun ε => continuous_collar_point (a ε) (hc ε).continuous (by fun_prop) (by fun_prop)⟩
  let π : C((Bool × unitInterval × P) ⊕ (Bool × unitInterval × K), V) :=
    ⟨Sum.elim πA fun p => b p.1 (d p.1 (halfLineMk p.2.1, (p.2.2 : Q))),
      πA.continuous.sumElim (continuous_prod_of_discrete_left.2 fun ε =>
        continuous_collar_point (b ε) (hd ε).continuous (by fun_prop) (by fun_prop))⟩
  let f₁ : C(unitInterval × ((Bool × unitInterval × P) ⊕ (Bool × unitInterval × K)), V) :=
    ⟨fun q => Sum.elim πA (fun p => b p.1 (d p.1
      (halfLineMk ((1 - (q.1 : ℝ)) * p.2.1), Ψ (q.1, inK p.2.2)))) q.2, by
      refine (Continuous.sumElim (f := fun p : unitInterval × (Bool × unitInterval × P) => πA p.2)
        (g := fun p : unitInterval × (Bool × unitInterval × K) => b p.2.1 (d p.2.1
          (halfLineMk ((1 - (p.1 : ℝ)) * p.2.2.1), Ψ (p.1, inK p.2.2.2))))
        (by fun_prop) ?_).comp Homeomorph.prodSumDistrib.continuous |>.congr ?_
      · refine (continuous_prod_of_discrete_left (α := Bool)
          (f := fun p : Bool × (unitInterval × unitInterval × K) => b p.1 (d p.1
            (halfLineMk ((1 - (p.2.1 : ℝ)) * p.2.2.1), Ψ (p.2.1, inK p.2.2.2))))).2
          (fun ε => continuous_collar_point (b ε) (hd ε).continuous (by fun_prop) (by fun_prop))
          |>.comp (f := fun p : unitInterval × (Bool × unitInterval × K) =>
            (p.2.1, (p.1, p.2.2.1, p.2.2.2))) (by fun_prop)
      · rintro ⟨τ, p | p⟩ <;> rfl⟩
  -- where the collar coordinates are read off
  have hA : ∀ {ε η : Bool} {t t' : unitInterval} {x x' : P}, πA (ε, t, x) = πA (η, t', x') →
      (ε = η ∧ t = t' ∧ x = x') ∨ (t = 0 ∧ t' = 0 ∧ x = x' ∧ x ∈ closure Sᶜ) := by
    intro ε η t t' x x' h
    by_cases he : ε = η
    · subst he
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((hc ε).injective (hai ε h))
      exact Or.inl ⟨rfl, Subtype.ext (halfLineMk_injective_of_nonneg t.2.1 t'.2.1 h₁), h₂⟩
    · obtain ⟨y, hy, h₁, h₂⟩ := haa ε η _ _ he h
      obtain ⟨e₁, x₁⟩ := Prod.ext_iff.1 ((hc ε).injective h₁)
      obtain ⟨e₂, x₂⟩ := Prod.ext_iff.1 ((hc η).injective h₂)
      obtain rfl : x = y := x₁
      exact Or.inr ⟨Subtype.ext (halfLineMk_injective_of_nonneg t.2.1 le_rfl e₁),
        Subtype.ext (halfLineMk_injective_of_nonneg t'.2.1 le_rfl e₂), x₂.symm, hy⟩
  have hfix : ∀ (τ : unitInterval) {ε η : Bool} {w : W ε} {t : unitInterval} {q : K},
      a ε w = b η (d η (halfLineMk t, (q : Q))) →
      b η (d η (halfLineMk ((1 - (τ : ℝ)) * t), Ψ (τ, inK q))) =
        b η (d η (halfLineMk t, (q : Q))) := by
    intro τ ε η w t q h
    obtain ⟨x, -, q', hq', -, h₂⟩ := hab ε η _ _ h
    obtain ⟨e₁, q₁⟩ := Prod.ext_iff.1 ((hd η).injective h₂)
    obtain rfl : (q : Q) = q' := q₁
    have ht := halfLineMk_injective_of_nonneg t.2.1 le_rfl e₁
    rw [hΨT τ (inK q) hq', ht, mul_zero]
    rfl
  have hf₁ : ∀ τ p p', π p = π p' → f₁ (τ, p) = f₁ (τ, p') := by
    rintro τ (p | ⟨ε, t, q⟩) (p' | ⟨η, t', q'⟩) h
    · exact h
    · exact h.trans (hfix τ (h : a p.1 _ = _)).symm
    · exact (hfix τ (h.symm : a p'.1 _ = _)).trans h
    · show b ε _ = b η _
      have h' : b ε (d ε (halfLineMk t, (q : Q))) = b η (d η (halfLineMk t', (q' : Q))) := h
      by_cases he : ε = η
      · subst he
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((hd ε).injective (hbi ε h'))
        rw [show t = t' from Subtype.ext (halfLineMk_injective_of_nonneg t.2.1 t'.2.1 h₁),
          show q = q' from Subtype.ext h₂]
      · obtain ⟨r, h₁, h₂⟩ := hbb ε η _ _ he h'
        obtain ⟨e₁, q₁⟩ := Prod.ext_iff.1 ((hd ε).injective h₁)
        obtain ⟨e₂, q₂⟩ := Prod.ext_iff.1 ((hd η).injective h₂)
        have ht := halfLineMk_injective_of_nonneg t.2.1 le_rfl e₁
        have ht' := halfLineMk_injective_of_nonneg t'.2.1 le_rfl e₂
        obtain rfl : q = q' := Subtype.ext (q₁.trans q₂.symm)
        rw [ht, ht', mul_zero]
        by_cases hq : (q : Q) ∈ T
        · rw [hΨT τ (inK q) hq]
          rw [ht, ht'] at h'
          exact h'
        · exact hbb' ε η _ (hΨ τ (inK q) (subset_closure hq))
  obtain ⟨G₁, hG₁⟩ := exists_homotopy_of_compatible π f₁ hf₁
  -- the push of the first two quarters
  have hcl : IsClosed {x | Φ (1, x) ∈ S} := hS.preimage (by fun_prop)
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure hcl
    (disjoint_left.2 fun x hx hx' => hΦ1 x hx hx')
  let f₂ : C(unitInterval × (Bool × unitInterval × P), V) :=
    ⟨fun q => a q.2.1 (c q.2.1 (halfLineMk ((q.2.2.1 : ℝ) + q.1 * ρ q.2.2.2),
      Φ (q.1, q.2.2.2))), by
      refine (continuous_prod_of_discrete_left (α := Bool)
        (f := fun p : Bool × (unitInterval × unitInterval × P) => a p.1 (c p.1
          (halfLineMk ((p.2.2.1 : ℝ) + p.2.1 * ρ p.2.2.2), Φ (p.2.1, p.2.2.2))))).2
        (fun ε => continuous_collar_point (a ε) (hc ε).continuous (by fun_prop) (by fun_prop))
        |>.comp (f := fun p : unitInterval × (Bool × unitInterval × P) =>
          (p.2.1, (p.1, p.2.2.1, p.2.2.2))) (by fun_prop)⟩
  have hf₂ : ∀ τ p p', πA p = πA p' → f₂ (τ, p) = f₂ (τ, p') := by
    rintro τ ⟨ε, t, x⟩ ⟨η, t', x'⟩ h
    rcases hA h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hx⟩
    · rfl
    · simp only [f₂, ContinuousMap.coe_mk, hρ0 hx, Pi.zero_apply, mul_zero, add_zero,
        Set.Icc.coe_zero]
      exact haa' ε η _ (hΦ τ x hx)
  obtain ⟨G₂, hG₂⟩ := exists_homotopy_of_compatible πA f₂ hf₂
  -- the neighbourhood
  let far : Set V := (⋃ ε, a ε '' (c ε '' {p | halfLineCoord p.1 < 1})ᶜ) ∪
    ⋃ ε, b ε '' (d ε '' {p | halfLineCoord p.1 < 1 ∧ p.2 ∈ M₀})ᶜ
  have hfar : IsClosed far := by
    refine (isClosed_iUnion_of_finite fun ε => ?_).union (isClosed_iUnion_of_finite fun ε => ?_)
    · exact (((hc ε).isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        continuous_const)).isClosed_compl.isCompact.image (a ε).continuous).isClosed
    · exact (((hd ε).isOpenMap _ ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        continuous_const).inter (hM₀.preimage continuous_snd))).isClosed_compl.isCompact.image
          (b ε).continuous).isClosed
  have hI : ∀ {t : EuclideanHalfSpace 1}, halfLineCoord t < 1 →
      ∃ s : unitInterval, halfLineMk s = t :=
    fun {t} ht => ⟨⟨halfLineCoord t, halfLineCoord_nonneg t, ht.le⟩, halfLineMk_coord t⟩
  let N : Set V := farᶜ
  have hnear : N ⊆ range π := fun v hv => by
    rcases hcov v with ⟨ε, w, rfl⟩ | ⟨ε, y, rfl⟩
    · obtain ⟨⟨t, x⟩, ht, rfl⟩ := not_not.1 fun h' => hv (Or.inl (mem_iUnion.2 ⟨ε, w, h', rfl⟩))
      obtain ⟨s, rfl⟩ := hI ht
      exact ⟨Sum.inl (ε, s, x), rfl⟩
    · obtain ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩ :=
        not_not.1 fun h' => hv (Or.inr (mem_iUnion.2 ⟨ε, y, h', rfl⟩))
      obtain ⟨s, rfl⟩ := hI ht
      exact ⟨Sum.inr (ε, s, ⟨q, subset_closure hq⟩), rfl⟩
  have hzero : ∀ x : P, halfLineCoord (halfLineMk 0, x).1 < 1 := fun x => by
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact zero_lt_one
  refine ⟨N, hfar.isOpen_compl, fun ε x hx => ?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨η, w, hw, h'⟩ := mem_iUnion.1 h
      by_cases he : η = ε
      · subst he
        exact hw ⟨_, hzero x, (hai η h').symm⟩
      · obtain ⟨y, -, rfl, -⟩ := haa η ε _ _ he h'
        exact hw ⟨_, hzero y, rfl⟩
    · obtain ⟨η, y, hy, h'⟩ := mem_iUnion.1 h
      obtain ⟨x', -, q, hq, -, rfl⟩ := hab ε η _ _ h'.symm
      exact hy ⟨_, ⟨by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact zero_lt_one, hTM₀ hq⟩, rfl⟩
  -- after the squeeze the points are in the first two quarters
  let jn : C(N, range π) := ⟨fun v => ⟨v.1, hnear v.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hend : ∀ v : range π, G₁ (1, v) ∈ range πA := by
    rintro ⟨_, p | ⟨ε, t, q⟩, rfl⟩ <;> rw [hG₁]
    · exact ⟨p, rfl⟩
    · obtain ⟨η, w, hw⟩ := hba ε _ (hΨ1 (inK q))
      obtain ⟨x, -, q', -, rfl, -⟩ := hab η ε _ _ hw
      refine ⟨(η, 0, x), hw.trans ?_⟩
      show b ε _ = b ε _
      simp
  let g : C(N, range πA) :=
    ⟨fun v => ⟨G₁ (1, jn v), hend _⟩, (G₁.continuous.comp (by fun_prop)).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy ⟨fun v : N => (v : V), continuous_subtype_val⟩
      ⟨fun v => (g v : V), continuous_subtype_val.comp g.continuous⟩ :=
    { toFun := fun p => G₁ (p.1, jn p.2)
      continuous_toFun := G₁.continuous.comp (by fun_prop)
      map_zero_left := fun v => by
        obtain ⟨p, hp⟩ := (jn v).2
        show G₁ (0, jn v) = (jn v).1
        rw [show jn v = ⟨π p, mem_range_self p⟩ from Subtype.ext hp.symm, hG₁]
        rcases p with p | ⟨ε, t, q⟩
        · rfl
        · show b ε _ = b ε _
          simp [hΨ0, inK]
      map_one_left := fun v => rfl }
  let H₂ : ContinuousMap.Homotopy ⟨fun v : N => (g v : V),
      continuous_subtype_val.comp g.continuous⟩
      ⟨fun v => G₂ (1, g v), G₂.continuous.comp (by fun_prop)⟩ :=
    { toFun := fun p => G₂ (p.1, g p.2)
      continuous_toFun := G₂.continuous.comp (by fun_prop)
      map_zero_left := fun v => by
        obtain ⟨⟨ε, t, x⟩, hp⟩ := (g v).2
        show G₂ (0, g v) = (g v).1
        rw [show g v = ⟨πA (ε, t, x), mem_range_self _⟩ from Subtype.ext hp.symm, hG₂]
        show a ε _ = a ε _
        simp [hΦ0]
      map_one_left := fun v => rfl }
  refine ⟨(H₁.trans H₂).toContinuousMap, (H₁.trans H₂).map_zero_left, fun v => ?_⟩
  rw [show (H₁.trans H₂).toContinuousMap (1, v) = G₂ (1, g v) from
    (H₁.trans H₂).map_one_left v]
  obtain ⟨⟨ε, t, x⟩, hp⟩ := (g v).2
  rw [show g v = ⟨πA (ε, t, x), mem_range_self _⟩ from Subtype.ext hp.symm, hG₂]
  refine ⟨ε, _, rfl, fun x' hx' h => ?_⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((hc ε).injective h)
  have hρ : 0 ≤ ρ x := (hρI x).1
  have h0 := halfLineMk_injective_of_nonneg (by
    simp only [Set.Icc.coe_one, one_mul]; linarith [t.2.1]) le_rfl e₁
  have he : Φ (1, x) = x' := e₂
  have h1 : ρ x = 1 := hρ1 (show Φ (1, x) ∈ S from he ▸ hx')
  simp only [Set.Icc.coe_one, one_mul, h1] at h0
  linarith [t.2.1]

end BordismPresentation.SignatureLayer
