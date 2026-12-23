import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Normal.SquareGlue
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Unique

/-!
# Columns and rows of a square

A value in a square with no corner on the graph has a form on the four sides, and this form is
unique.  A vertical line in general position splits it into two columns, a horizontal one into
two rows, and the value is that of the two glued.

## Main results

* `BordismPresentation.StringNets.exists_isSquareValue`, `IsSquareValue.eq`.
* `BordismPresentation.StringNets.IsSquareValue.vcomp`: two squares one above the other.
* `BordismPresentation.StringNets.IsSquareValue.exists_columns`, `exists_rows`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- The vertical affine map `y ↦ c + a y` of the plane. -/
noncomputable def stretchIm (a c : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (Complex.reLm.smulRight (1 : ℂ) + (a • Complex.imLm).smulRight Complex.I).toAffineMap +
    AffineMap.const ℝ ℂ (c * Complex.I)

theorem stretchIm_apply (a c : ℝ) (z : ℂ) : stretchIm a c z = ⟨z.re, c + a * z.im⟩ := by
  apply Complex.ext <;> simp [stretchIm, add_comm]

theorem stretchIm_comp_quarterTurn (a c : ℝ) :
    (stretchIm a c : ℂ → ℂ) ∘ quarterTurn = quarterTurn ∘ stretchRe a c :=
  funext fun z => by simp [stretchIm_apply, stretchRe_apply, quarterTurn_apply]

variable {C : Type u}

/-- The sides of a list along the sides are read off by the position. -/
theorem IsSideLegs.filter {b r t l : List (Leg C)} (H : IsSideLegs b r t l) :
    (b ++ (r ++ (t ++ l))).filter (fun x => decide (x.point.im = 0)) = b ∧
    (b ++ (r ++ (t ++ l))).filter (fun x => decide (x.point.re = 1)) = r ∧
    (b ++ (r ++ (t ++ l))).filter (fun x => decide (x.point.im = 1)) = t ∧
    (b ++ (r ++ (t ++ l))).filter (fun x => decide (x.point.re = 0)) = l := by
  have hb := H.bottom
  have hr := H.right
  have ht := H.top
  have hl := H.left
  have keep : ∀ {L : List (Leg C)} {p : Leg C → Prop} [DecidablePred p], (∀ x ∈ L, p x) →
      L.filter (fun x => decide (p x)) = L :=
    fun {L p} _ h => List.filter_eq_self.2 fun x hx => decide_eq_true (h x hx)
  have drop : ∀ {L : List (Leg C)} {p : Leg C → Prop} [DecidablePred p], (∀ x ∈ L, ¬ p x) →
      L.filter (fun x => decide (p x)) = [] :=
    fun {L p} _ h => List.filter_eq_nil_iff.2 fun x hx => by simpa using h x hx
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.filter_append]
  · rw [keep fun x hx => (hb x hx).1, drop fun x hx => ?_, drop fun x hx => ?_,
      drop fun x hx => ?_]
    · simp
    · linarith [(hl x hx).2.1]
    · linarith [(ht x hx).1]
    · linarith [(hr x hx).2.1]
  · rw [keep fun x hx => (hr x hx).1, drop fun x hx => ?_, drop fun x hx => ?_,
      drop fun x hx => ?_]
    · simp
    · linarith [(hl x hx).1]
    · linarith [(ht x hx).2.2]
    · linarith [(hb x hx).2.2]
  · rw [keep fun x hx => (ht x hx).1, drop fun x hx => ?_, drop fun x hx => ?_,
      drop fun x hx => ?_]
    · simp
    · linarith [(hl x hx).2.2]
    · linarith [(hr x hx).2.2]
    · linarith [(hb x hx).1]
  · rw [keep fun x hx => (hl x hx).1, drop fun x hx => ?_, drop fun x hx => ?_,
      drop fun x hx => ?_]
    · simp
    · linarith [(ht x hx).2.1]
    · linarith [(hr x hx).1]
    · linarith [(hb x hx).2.1]

/-- A list along the rim off the corners falls into the four sides. -/
theorem IsRimList.exists_isSideLegs {L : List (Leg C)} (h : IsRimList L)
    (hc : ∀ x ∈ L, (x.point.re = 0 ∨ x.point.re = 1) → ¬ (x.point.im = 0 ∨ x.point.im = 1))
    (hf : ∀ x ∈ L, x.point ∈ frontier unitSquare) :
    ∃ b r t l, IsSideLegs b r t l ∧ L = b ++ (r ++ (t ++ l)) := by
  classical
  have ps : ∀ x ∈ L, (x.point.im = 0 ∧ x.point.re ∈ Ioo (0 : ℝ) 1) ∨
      (x.point.re = 1 ∧ x.point.im ∈ Ioo (0 : ℝ) 1) ∨
      (x.point.im = 1 ∧ x.point.re ∈ Ioo (0 : ℝ) 1) ∨
      (x.point.re = 0 ∧ x.point.im ∈ Ioo (0 : ℝ) 1) := fun x hx => by
    obtain ⟨⟨⟨a, a'⟩, b, b'⟩, ho⟩ := frontier_unitSquare_subset (hf x hx)
    rcases b.eq_or_lt with e | b
    · exact .inl ⟨e.symm, a.lt_of_ne fun u => hc x hx (.inl u.symm) (.inl e.symm),
        a'.lt_of_ne fun u => hc x hx (.inr u) (.inl e.symm)⟩
    rcases b'.eq_or_lt with e | b'
    · exact .inr (.inr (.inl ⟨e, a.lt_of_ne fun u => hc x hx (.inl u.symm) (.inr e),
        a'.lt_of_ne fun u => hc x hx (.inr u) (.inr e)⟩))
    rcases a.eq_or_lt with e | a
    · exact .inr (.inr (.inr ⟨e.symm, b, b'⟩))
    rcases a'.eq_or_lt with e | a'
    · exact .inr (.inl ⟨e, b, b'⟩)
    · exact absurd ⟨⟨a, a'⟩, b, b'⟩ ho
  -- points of one side come in the order of the side
  have ord : ∀ (p : Leg C → Prop) [DecidablePred p] (τ : Leg C → ℝ),
      (∀ x ∈ L, p x → AtTime x.point (τ x)) →
      (L.filter fun x => decide (p x)).Pairwise fun x y => τ x < τ y := fun p _ τ hτ =>
    (h.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy hxy => by
      obtain ⟨hx, px⟩ := List.mem_filter.1 hx
      obtain ⟨hy, py⟩ := List.mem_filter.1 hy
      obtain ⟨s, t, hs, hst, ht, es, et⟩ := hxy
      obtain ⟨u, eu⟩ := hτ x hx (of_decide_eq_true px)
      obtain ⟨v, ev⟩ := hτ y hy (of_decide_eq_true py)
      rw [rim_injOn u ⟨hs, hst.trans ht⟩ (eu.trans es.symm),
        rim_injOn v ⟨hs.trans hst.le, ht⟩ (ev.trans et.symm)]
      exact hst
  set b := L.filter fun x => decide (x.point.im = 0) with hb
  set r := L.filter fun x => decide (x.point.re = 1) with hr
  set t := L.filter fun x => decide (x.point.im = 1) with ht
  set l := L.filter fun x => decide (x.point.re = 0) with hl
  have hbm : ∀ x ∈ L, x.point.im = 0 → x.point.re ∈ Ioo (0 : ℝ) 1 := fun x hx e => by
    rcases ps x hx with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨e', -⟩ | ⟨-, h, -⟩
    exacts [h, by linarith, by linarith, by linarith]
  have hrm : ∀ x ∈ L, x.point.re = 1 → x.point.im ∈ Ioo (0 : ℝ) 1 := fun x hx e => by
    rcases ps x hx with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨e', -⟩
    exacts [by linarith, h, by linarith, by linarith]
  have htm : ∀ x ∈ L, x.point.im = 1 → x.point.re ∈ Ioo (0 : ℝ) 1 := fun x hx e => by
    rcases ps x hx with ⟨e', -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    exacts [by linarith, by linarith, h, by linarith]
  have hlm : ∀ x ∈ L, x.point.re = 0 → x.point.im ∈ Ioo (0 : ℝ) 1 := fun x hx e => by
    rcases ps x hx with ⟨-, h, -⟩ | ⟨e', -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
    exacts [by linarith, by linarith, by linarith, h]
  have mem : ∀ {p : Leg C → Prop} [DecidablePred p] {x : Leg C},
      x ∈ L.filter (fun x => decide (p x)) → x ∈ L ∧ p x := fun {p} _ {x} hx =>
    ⟨(List.mem_filter.1 hx).1, of_decide_eq_true (p := p x) (List.mem_filter.1 hx).2⟩
  have H : IsSideLegs b r t l := by
    refine ⟨?_, ?_, ?_, ?_, fun x hx => ⟨(mem hx).2, hbm x (mem hx).1 (mem hx).2⟩,
      fun x hx => ⟨(mem hx).2, hrm x (mem hx).1 (mem hx).2⟩,
      fun x hx => ⟨(mem hx).2, htm x (mem hx).1 (mem hx).2⟩,
      fun x hx => ⟨(mem hx).2, hlm x (mem hx).1 (mem hx).2⟩⟩
    · exact (ord _ (fun x => x.point.re / 4) fun x hx e =>
        atTime_bottom e (Ioo_subset_Ico_self (hbm x hx e))).imp fun h => by linarith
    · exact (ord _ (fun x => (1 + x.point.im) / 4) fun x hx e =>
        atTime_right e (Ioo_subset_Ioc_self (hrm x hx e))).imp fun h => by linarith
    · exact (ord _ (fun x => (3 - x.point.re) / 4) fun x hx e =>
        atTime_top e (Ioo_subset_Ico_self (htm x hx e))).imp fun h => by linarith
    · exact (ord _ (fun x => (4 - x.point.im) / 4) fun x hx e =>
        atTime_left e (hlm x hx e)).imp fun h => by linarith
  refine ⟨b, r, t, l, H, h.eq H.isRimList fun x => ?_⟩
  simp only [hb, hr, ht, hl, List.mem_append, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun hx => ?_, fun hx => by rcases hx with h | h | h | h <;> exact h.1⟩
  rcases ps x hx with h | h | h | h
  exacts [.inl ⟨hx, h.1⟩, .inr (.inl ⟨hx, h.1⟩), .inr (.inr (.inl ⟨hx, h.1⟩)),
    .inr (.inr (.inr ⟨hx, h.1⟩))]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s}

/-- **The square read after three quarter turns.** -/
theorem IsSquareValue.unquarter {G : GraphData C S} {h : ℂ → S} {b r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))} (H : IsSquareValue G h b r t l c) :
    IsSquareValue G (h ∘ quarterTurn) r t l b
      (linePairing.turn b (r ++ (t ++ l)) rfl
        (show r ++ (t ++ (l ++ b)) = (r ++ (t ++ l)) ++ b by simp) c) := by
  obtain ⟨b', r', t', l', hs, rfl, rfl, rfl, rfl, hv⟩ := H
  obtain ⟨A, hA, hd⟩ := exists_affineEquiv quarterTurn (by simp [det_quarterTurn])
  have eA : (A : ℂ → ℂ) = quarterTurn := congrArg DFunLike.coe hA
  have eI : quarterTurn '' unitSquare = unitSquare := by
    ext z
    refine ⟨fun ⟨y, ⟨⟨a, a'⟩, d, d'⟩, e⟩ => e ▸ ?_, fun hz => ⟨⟨z.im, 1 - z.re⟩, ?_, ?_⟩⟩
    · rw [quarterTurn_apply]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, a, a'⟩
    · exact ⟨hz.2, by simp; linarith [hz.1.2], by simp; linarith [hz.1.1]⟩
    · rw [quarterTurn_apply]
      apply Complex.ext <;> simp
  rw [← eI, ← eA] at hv
  have w := hasValue_of_image_affine A hd hv
  rw [eA] at w
  set f : Leg C → Leg C := moveLeg A.symm with hf
  have hp : ∀ x, (f x).point = ⟨x.point.im, 1 - x.point.re⟩ := fun x => by
    refine A.injective ((A.apply_symm_apply _).trans ?_)
    rw [eA, quarterTurn_apply]
    apply Complex.ext <;> simp
  refine ⟨r'.map f, t'.map f, l'.map f, b'.map f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by simp [f, Function.comp_def], by simp [f, Function.comp_def],
    by simp [f, Function.comp_def], by simp [f, Function.comp_def], ?_⟩
  · exact List.pairwise_map.2 (hs.right_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.pairwise_map.2 (hs.top_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.pairwise_map.2 (hs.left_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.pairwise_map.2 (hs.bottom_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.right x hx
      simp [hp, e, u, v]
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.top x hx
      simp [hp, e, u, v]
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.left x hx
      simp [hp, e, u, v]
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.bottom x hx
      simp [hp, e, u, v]
  have v := hasValue_turn (U := b'.map f) (V := r'.map f ++ (t'.map f ++ l'.map f))
    (a := b'.map Leg.colour)
    (b := r'.map Leg.colour ++ (t'.map Leg.colour ++ l'.map Leg.colour))
    (by simp [f, Function.comp_def]) (by simp [f, Function.comp_def]) (x := c)
    (hasValue_congr w (by simp [f]) _ _ ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _)))
  refine hasValue_congr v (by simp) _ _ ((comp_castLine_heq _ _).trans ?_)
  have := turn_castLine_heq (U := b'.map Leg.colour)
    (V := r'.map Leg.colour ++ (t'.map Leg.colour ++ l'.map Leg.colour))
    (M := r'.map Leg.colour ++ (t'.map Leg.colour ++ (l'.map Leg.colour ++ b'.map Leg.colour)))
    c rfl rfl (by simp)
  simpa [castLine] using this

/-- **Two squares one above the other.** -/
theorem IsSquareValue.vcomp [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
    (G : ColouredGraph C σ U') {h : ℂ → S} (hd : IsEmbeddedDisc σ U (h ∘ quarterTurn)) {y₀ : ℝ}
    (h0 : 0 < y₀) (h1 : y₀ < 1) {b r₁ X l₁ X' r₂ t l₂ : List (C × Bool)}
    {c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁)))}
    {c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t ++ l₂)))}
    (H₁ : IsSquareValue G.toGraphData (h ∘ stretchIm y₀ 0) b r₁ X l₁ c₁)
    (H₂ : IsSquareValue G.toGraphData (h ∘ stretchIm (1 - y₀) y₀) X' r₂ t l₂ c₂) :
    ∃ eX : X' = oppositeLine X,
      IsSquareValue G.toGraphData h b (r₁ ++ r₂) t (l₂ ++ l₁) (vGlue eX c₁ c₂) := by
  have e₁ := H₁.unquarter
  have e₂ := H₂.unquarter
  rw [Function.comp_assoc, stretchIm_comp_quarterTurn, ← Function.comp_assoc] at e₁ e₂
  obtain ⟨eX, H⟩ := IsSquareValue.hcomp G hd h0 h1 e₁ e₂
  refine ⟨eX, ?_⟩
  have Hq := H.quarter
  have key : linePairing.turn ((r₁ ++ r₂) ++ (t ++ (l₂ ++ l₁))) b
      (show (r₁ ++ r₂) ++ (t ++ ((l₂ ++ l₁) ++ b)) = ((r₁ ++ r₂) ++ (t ++ (l₂ ++ l₁))) ++ b by simp)
      rfl (linePairing.turn b (r₁ ++ (X ++ l₁)) rfl
        (show r₁ ++ (X ++ (l₁ ++ b)) = (r₁ ++ (X ++ l₁)) ++ b by simp) c₁ ≫
        inWord (o := lineLetter) r₁ (l₁ ++ b) rfl
          (show (r₁ ++ r₂) ++ (t ++ ((l₂ ++ l₁) ++ b)) =
            r₁ ++ ((r₂ ++ (t ++ l₂)) ++ (l₁ ++ b)) by simp)
          (linePairing.bend X (show X' ++ (r₂ ++ (t ++ l₂)) =
            revFlip opposite X ++ (r₂ ++ (t ++ l₂)) by rw [eX]; rfl)
            (linePairing.turn (r₂ ++ (t ++ l₂)) X' (show r₂ ++ (t ++ (l₂ ++ X')) =
              (r₂ ++ (t ++ l₂)) ++ X' by simp) rfl
              (linePairing.turn X' (r₂ ++ (t ++ l₂)) rfl
                (show r₂ ++ (t ++ (l₂ ++ X')) = (r₂ ++ (t ++ l₂)) ++ X' by simp) c₂)))) =
      vGlue eX c₁ c₂ ≫ castLine (by simp) := by
    rw [linePairing_isCyclic X' (r₂ ++ (t ++ l₂)),
      LetterPairing.turn_comp_left linePairing_isCyclic (U := r₁ ++ (X ++ l₁)) (V := b)
        (L' := b ++ (r₁ ++ (X ++ l₁))) (A := r₁) (B := b ++ r₁) (S := l₁)
        (by simp) rfl _ _ _ _ rfl (by simp) (by simp) rfl (by simp) (by simp),
      linePairing_isCyclic b (r₁ ++ (X ++ l₁)), vGlue, Category.assoc]
    congr 1
    simp [castLine]
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := Hq
  refine ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, ?_⟩
  exact hasValue_congr hv rfl _ _ ((comp_castLine_heq _ _).trans
    ((heq_of_eq key).trans (comp_castLine_heq _ _)))

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- A value of a square with no corner on the graph has a form on the sides. -/
theorem exists_isSquareValue (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c)
    (hc : ∀ z : ℂ, (z.re = 0 ∨ z.re = 1) → (z.im = 0 ∨ z.im = 1) → h z ∉ G.support) :
    ∃ b r t l c', IsSquareValue G.toGraphData h b r t l c' := by
  have H := hasLegs_of_hasValue G hd hv isPiece_unitSquare
  obtain ⟨L', hL', hrot⟩ := H.exists_isRimList
  obtain ⟨b, r, t, l, hs, rfl⟩ := hL'.exists_isSideLegs
    (fun x hx hre him => hc x.point hre him
      (mem_support_of_isLegAt (H.isLegAt x (hrot.mem_iff.2 hx))))
    (fun x hx => H.mem_frontier x (hrot.mem_iff.2 hx))
  obtain ⟨c', ht⟩ := exists_turned hrot c
  refine ⟨_, _, _, _, c' ≫ castLine (by simp), b, r, t, l, hs, rfl, rfl, rfl, rfl, ?_⟩
  exact hasValue_congr (ht.hasValue hv) rfl _ _ (comp_castLine_heq _ _).symm

/-- **The form on the sides is unique.** -/
theorem IsSquareValue.eq (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {b r t l b' r' t' l' : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))} {c' : 𝟙_ C ⟶ lineObj (b' ++ (r' ++ (t' ++ l')))}
    (H : IsSquareValue G.toGraphData h b r t l c)
    (H' : IsSquareValue G.toGraphData h b' r' t' l' c') :
    b = b' ∧ r = r' ∧ t = t' ∧ l = l' ∧ HEq c c' := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, rfl, rfl, rfl, rfl, hv⟩ := H
  obtain ⟨Lb', Lr', Lt', Ll', hs', rfl, rfl, rfl, rfl, hv'⟩ := H'
  have e := isRimList_unique G (hasLegs_of_hasValue G hd hv isPiece_unitSquare)
    (hasLegs_of_hasValue G hd hv' isPiece_unitSquare) hs.isRimList hs'.isRimList
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hs.filter
  obtain ⟨e₁', e₂', e₃', e₄'⟩ := hs'.filter
  rw [e] at e₁ e₂ e₃ e₄
  obtain rfl := e₁.symm.trans e₁'
  obtain rfl := e₂.symm.trans e₂'
  obtain rfl := e₃.symm.trans e₃'
  obtain rfl := e₄.symm.trans e₄'
  exact ⟨rfl, rfl, rfl, rfl, heq_of_eq ((cancel_mono (castLine _)).1
    (HasValue.eq hC G hd isPiece_unitSquare hv hv'))⟩

/-- No corner of a square with a form on the sides is on the graph. -/
theorem IsSquareValue.corner_notMem (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {b r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))} (H : IsSquareValue G.toGraphData h b r t l c)
    {z : ℂ} (hre : z.re = 0 ∨ z.re = 1) (him : z.im = 0 ∨ z.im = 1) : h z ∉ G.support := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, _, _, _, _, hv⟩ := H
  intro hz
  have hzQ : z ∈ unitSquare :=
    ⟨by rcases hre with e | e <;> simp [e], by rcases him with e | e <;> simp [e]⟩
  obtain ⟨x, hx, rfl⟩ := (hasLegs_of_hasValue G hd hv isPiece_unitSquare).exists_leg z
    ⟨subset_closure hzQ, fun hi => by
      rw [interior_unitSquare] at hi
      rcases hre with e | e <;> linarith [hi.1.1, hi.1.2]⟩ hz
  simp only [List.mem_append] at hx
  rcases hx with hx | hx | hx | hx
  · rcases hre with e | e <;> linarith [(hs.bottom x hx).2.1, (hs.bottom x hx).2.2]
  · rcases him with e | e <;> linarith [(hs.right x hx).2.1, (hs.right x hx).2.2]
  · rcases hre with e | e <;> linarith [(hs.top x hx).2.1, (hs.top x hx).2.2]
  · rcases him with e | e <;> linarith [(hs.left x hx).2.1, (hs.left x hx).2.2]

/-- **Columns.**  All but finitely many vertical lines split a square value. -/
theorem IsSquareValue.exists_columns (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {b r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))} (H : IsSquareValue G.toGraphData h b r t l c) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ x₀ ∉ B, 0 < x₀ → x₀ < 1 →
      ∃ (b₁ X t₁ l₁ b₂ r₂ t₂ X' : List (C × Bool))
        (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l₁))))
        (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r₂ ++ (t₂ ++ X')))) (eX : X' = oppositeLine X),
        IsSquareValue G.toGraphData (h ∘ stretchRe x₀ 0) b₁ X t₁ l₁ c₁ ∧
        IsSquareValue G.toGraphData (h ∘ stretchRe (1 - x₀) x₀) b₂ r₂ t₂ X' c₂ ∧
        b = b₁ ++ b₂ ∧ r = r₂ ∧ t = t₂ ++ t₁ ∧ l = l₁ ∧ HEq c (hGlue eX c₁ c₂) := by
  have hcor := fun z h1 h2 => H.corner_notMem G hd (z := z) h1 h2
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  have H : IsSquareValue G.toGraphData h b r t l c := ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩
  obtain ⟨B₀, hB₀, hsides⟩ := exists_badPoints G hd
  have ht₀ := isTransverse_of_hasLegs G hd isPiece_unitSquare ⟨_, squareCentre_mem_interior⟩
    (hasLegs_of_hasValue G hd hv isPiece_unitSquare)
  refine ⟨Complex.re '' (B₀ ∪ {z ∈ frontier unitSquare | h z ∈ G.support}),
    (hB₀.union (finite_frontier_support G hd isPiece_unitSquare ht₀)).image _,
    fun x₀ hx h0 h1 => ?_⟩
  simp only [mem_image, not_exists, not_and] at hx
  have hre : ∀ z : ℂ, (conj (1 : ℂ) * z).re = z.re := fun z => by simp
  obtain ⟨hlo, hup⟩ := hsides unitSquare isPiece_unitSquare ht₀ 1 x₀ one_ne_zero
    ⟨⟨x₀, 1 / 2⟩, by rw [interior_unitSquare]; exact ⟨⟨h0, h1⟩, by norm_num, by norm_num⟩,
      hre _⟩ (fun z hz => hre z ▸ hx z (.inl hz))
    (fun z hz hzG => hre z ▸ hx z (.inr ⟨hz, hzG⟩))
  -- the value of one column
  have piece : ∀ (a e : ℝ) (Q : Set ℂ), 0 < a → stretchRe a e '' unitSquare = Q →
      Q ⊆ unitSquare → IsPiece Q → IsTransverse G.toGraphData h Q →
      (∀ z : ℂ, (z.re = 0 ∨ z.re = 1) → stretchRe a e z = ⟨x₀, z.im⟩ ∨
        stretchRe a e z = ⟨0, z.im⟩ ∨ stretchRe a e z = ⟨1, z.im⟩) →
      ∃ b r t l c', IsSquareValue G.toGraphData (h ∘ stretchRe a e) b r t l c' := by
    intro a e Q ha hQ hQs hpQ htQ hend
    obtain ⟨A, hA, hdA⟩ := exists_affineEquiv (stretchRe a e) (by rwa [det_stretchRe])
    have eA : (A : ℂ → ℂ) = stretchRe a e := congrArg DFunLike.coe hA
    obtain ⟨L₁, w₁, hw⟩ := exists_hasValue G hd hpQ htQ
    have v := hasValue_of_image_affine A hdA (show HasValue _ h (A '' unitSquare) L₁ w₁ by
      rw [eA, hQ]; exact hw)
    rw [eA] at v
    refine exists_isSquareValue G (isEmbeddedDisc_comp_affine hd _ (by rwa [det_stretchRe])
      (mapsTo_iff_image_subset.2 (hQ ▸ hQs)))
      v fun z hzr hzi => ?_
    rcases hend z hzr with e' | e' | e' <;> rw [Function.comp_apply, e']
    · refine fun hs' => hx ⟨x₀, z.im⟩ (.inr ⟨⟨subset_closure ⟨⟨h0.le, h1.le⟩, ?_⟩, ?_⟩, hs'⟩) rfl
      · rcases hzi with e'' | e'' <;> simp [e'']
      · rw [interior_unitSquare]
        rintro ⟨-, i1, i2⟩
        rcases hzi with e'' | e'' <;> simp [e''] at i1 i2
    · exact hcor _ (.inl rfl) hzi
    · exact hcor _ (.inr rfl) hzi
  obtain ⟨b₁, X, t₁, l₁, c₁, H₁⟩ := piece x₀ 0 _ h0 (image_stretchRe h0 h1).1 inter_subset_left
    (isPiece_unitSquare.inter_lowerSide 1 x₀) hlo fun z hz => by
      rw [stretchRe_apply]
      rcases hz with e | e <;> simp [e]
  obtain ⟨b₂, r₂, t₂, X', c₂, H₂⟩ := piece (1 - x₀) x₀ _ (by linarith) (image_stretchRe h0 h1).2
    inter_subset_left (isPiece_unitSquare.inter_upperSide 1 x₀) hup fun z hz => by
      rw [stretchRe_apply]
      rcases hz with e | e <;> simp [e]
  obtain ⟨eX, H₁₂⟩ := IsSquareValue.hcomp G hd h0 h1 H₁ H₂
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := H.eq hC G hd H₁₂
  exact ⟨b₁, X, t₁, l₁, b₂, r₂, t₂, X', c₁, c₂, eX, H₁, H₂, e₁, e₂, e₃, e₄, e₅⟩

/-- **Rows.**  All but finitely many horizontal lines split a square value. -/
theorem IsSquareValue.exists_rows (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {b r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))} (H : IsSquareValue G.toGraphData h b r t l c) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ y₀ ∉ B, 0 < y₀ → y₀ < 1 →
      ∃ (b₁ r₁ X l₁ X' r₂ t₂ l₂ : List (C × Bool))
        (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (r₁ ++ (X ++ l₁))))
        (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t₂ ++ l₂)))) (eX : X' = oppositeLine X),
        IsSquareValue G.toGraphData (h ∘ stretchIm y₀ 0) b₁ r₁ X l₁ c₁ ∧
        IsSquareValue G.toGraphData (h ∘ stretchIm (1 - y₀) y₀) X' r₂ t₂ l₂ c₂ ∧
        b = b₁ ∧ r = r₁ ++ r₂ ∧ t = t₂ ∧ l = l₂ ++ l₁ ∧ HEq c (vGlue eX c₁ c₂) := by
  have hq : IsEmbeddedDisc σ U (h ∘ quarterTurn) :=
    isEmbeddedDisc_comp_affine hd _ (by simp [det_quarterTurn]) (by
      rintro z ⟨⟨a, a'⟩, e, e'⟩
      rw [quarterTurn_apply]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, a, a'⟩)
  obtain ⟨B, hB, hcol⟩ := H.unquarter.exists_columns hC G hq
  refine ⟨B, hB, fun y₀ hy h0 h1 => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, K₁, K₂, -⟩ := hcol y₀ hy h0 h1
  rw [Function.comp_assoc, ← stretchIm_comp_quarterTurn, ← Function.comp_assoc] at K₁ K₂
  have H₁ := K₁.quarter
  have H₂ := K₂.quarter
  obtain ⟨eX, H₁₂⟩ := IsSquareValue.vcomp G hq h0 h1 H₁ H₂
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := H.eq hC G hd H₁₂
  exact ⟨_, _, _, _, _, _, _, _, _, _, eX, H₁, H₂, e₁, e₂, e₃, e₄, e₅⟩

end BordismPresentation.StringNets
