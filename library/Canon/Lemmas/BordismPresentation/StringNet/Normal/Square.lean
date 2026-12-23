import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimList
import Canon.Lemmas.BordismPresentation.StringNet.Value.Ends

/-!
# Values on the four sides of a square

A value in a square with legs inside its sides, listed side by side from the bottom; two squares
side by side give a value of the square they fill, the bent value of the right one applied to the
legs on the common side in the middle of the left one's.

## Main definitions and results

* `BordismPresentation.StringNets.IsSideLegs`, `IsSquareValue`.
* `BordismPresentation.StringNets.IsSquareValue.hcomp`: two squares side by side.
* `BordismPresentation.StringNets.IsSquareValue.quarter`: a quarter turn.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- The horizontal affine map `x ↦ c + a x` of the plane. -/
noncomputable def stretchRe (a c : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  ((a • Complex.reLm).smulRight (1 : ℂ) + Complex.imLm.smulRight Complex.I).toAffineMap +
    AffineMap.const ℝ ℂ (c : ℂ)

theorem stretchRe_apply (a c : ℝ) (z : ℂ) : stretchRe a c z = ⟨c + a * z.re, z.im⟩ := by
  apply Complex.ext <;> simp [stretchRe, add_comm]

theorem det_stretchRe (a c : ℝ) : LinearMap.det (stretchRe a c).linear = a := by
  rw [det_eq_cross]
  simp [stretchRe, cross]

/-- The quarter turn of the square. -/
noncomputable def quarterTurn : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ Complex.I).toAffineMap + AffineMap.const ℝ ℂ (1 : ℂ)

theorem quarterTurn_apply (z : ℂ) : quarterTurn z = ⟨1 - z.im, z.re⟩ := by
  apply Complex.ext <;> simp [quarterTurn]
  ring

theorem det_quarterTurn : LinearMap.det quarterTurn.linear = 1 := by
  rw [det_eq_cross]
  simp [quarterTurn, cross]

variable {C : Type u}

/-- Legs inside the four sides of the square, each listed counterclockwise. -/
structure IsSideLegs (b r t l : List (Leg C)) : Prop where
  bottom_order : b.Pairwise fun x y => x.point.re < y.point.re
  right_order : r.Pairwise fun x y => x.point.im < y.point.im
  top_order : t.Pairwise fun x y => y.point.re < x.point.re
  left_order : l.Pairwise fun x y => y.point.im < x.point.im
  bottom : ∀ x ∈ b, x.point.im = 0 ∧ x.point.re ∈ Ioo (0 : ℝ) 1
  right : ∀ x ∈ r, x.point.re = 1 ∧ x.point.im ∈ Ioo (0 : ℝ) 1
  top : ∀ x ∈ t, x.point.im = 1 ∧ x.point.re ∈ Ioo (0 : ℝ) 1
  left : ∀ x ∈ l, x.point.re = 0 ∧ x.point.im ∈ Ioo (0 : ℝ) 1

/-- The time of a point of a side on the rim. -/
theorem rim_bottom {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : rim (x / 4) = ⟨x, 0⟩ := by
  rw [rim, if_pos (by linarith [hx.2])]
  apply Complex.ext <;> simp
  ring

theorem rim_right {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) : rim ((1 + y) / 4) = ⟨1, y⟩ := by
  rw [rim, if_neg (by linarith [hy.1]), if_pos (by linarith [hy.2])]
  apply Complex.ext <;> simp
  ring

theorem rim_top {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : rim ((3 - x) / 4) = ⟨x, 1⟩ := by
  rw [rim, if_neg (by linarith [hx.2]), if_neg (by linarith [hx.2]), if_pos (by linarith [hx.1])]
  apply Complex.ext <;> simp
  ring

theorem rim_left {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : rim ((4 - y) / 4) = ⟨0, y⟩ := by
  rw [rim, if_neg (by linarith [hy.2]), if_neg (by linarith [hy.2]), if_neg (by linarith [hy.2])]
  apply Complex.ext <;> simp
  ring

/-- A time on the rim of a point. -/
def AtTime (z : ℂ) (t : ℝ) : Prop :=
  t ∈ Ico (0 : ℝ) 1 ∧ rim t = z

theorem AtTime.rimBefore {z w : ℂ} {s t : ℝ} (h : AtTime z s) (h' : AtTime w t) (hst : s < t) :
    RimBefore z w :=
  ⟨s, t, h.1.1, hst, h'.1.2, h.2, h'.2⟩

theorem atTime_bottom {z : ℂ} (h : z.im = 0) (h' : z.re ∈ Ico (0 : ℝ) 1) :
    AtTime z (z.re / 4) :=
  ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩,
    (rim_bottom ⟨h'.1, h'.2.le⟩).trans (Complex.ext rfl h.symm)⟩

theorem atTime_right {z : ℂ} (h : z.re = 1) (h' : z.im ∈ Ioc (0 : ℝ) 1) :
    AtTime z ((1 + z.im) / 4) :=
  ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, (rim_right h').trans (Complex.ext h.symm rfl)⟩

theorem atTime_top {z : ℂ} (h : z.im = 1) (h' : z.re ∈ Ico (0 : ℝ) 1) :
    AtTime z ((3 - z.re) / 4) :=
  ⟨⟨by linarith [h'.2], by linarith [h'.1]⟩, (rim_top h').trans (Complex.ext rfl h.symm)⟩

theorem atTime_left {z : ℂ} (h : z.re = 0) (h' : z.im ∈ Ioo (0 : ℝ) 1) :
    AtTime z ((4 - z.im) / 4) :=
  ⟨⟨by linarith [h'.2], by linarith [h'.1]⟩,
    (rim_left ⟨h'.1.le, h'.2⟩).trans (Complex.ext h.symm rfl)⟩

/-- The sides follow each other along the rim. -/
theorem IsSideLegs.isRimList {b r t l : List (Leg C)} (H : IsSideLegs b r t l) :
    IsRimList (b ++ (r ++ (t ++ l))) := by
  have hb := fun x hx => atTime_bottom (H.bottom x hx).1 (Ioo_subset_Ico_self (H.bottom x hx).2)
  have hr := fun x hx => atTime_right (H.right x hx).1 (Ioo_subset_Ioc_self (H.right x hx).2)
  have ht := fun x hx => atTime_top (H.top x hx).1 (Ioo_subset_Ico_self (H.top x hx).2)
  have hl := fun x hx => atTime_left (H.left x hx).1 (H.left x hx).2
  refine List.pairwise_append.2 ⟨H.bottom_order.imp_of_mem fun {x y} hx hy h =>
      (hb x hx).rimBefore (hb y hy) (by linarith), List.pairwise_append.2
    ⟨H.right_order.imp_of_mem fun {x y} hx hy h =>
      (hr x hx).rimBefore (hr y hy) (by linarith), List.pairwise_append.2
      ⟨H.top_order.imp_of_mem fun {x y} hx hy h =>
        (ht x hx).rimBefore (ht y hy) (by linarith), H.left_order.imp_of_mem fun {x y} hx hy h =>
        (hl x hx).rimBefore (hl y hy) (by linarith),
        fun x hx y hy => (ht x hx).rimBefore (hl y hy) ?_⟩, fun x hx y hy => ?_⟩,
    fun x hx y hy => ?_⟩
  · linarith [(H.top x hx).2.1, (H.left y hy).2.2]
  · rcases List.mem_append.1 hy with hy | hy
    · exact (hr x hx).rimBefore (ht y hy) (by linarith [(H.right x hx).2.2, (H.top y hy).2.2])
    · exact (hr x hx).rimBefore (hl y hy) (by linarith [(H.right x hx).2.2, (H.left y hy).2.2])
  · rcases List.mem_append.1 hy with hy | hy
    · exact (hb x hx).rimBefore (hr y hy) (by linarith [(H.bottom x hx).2.2, (H.right y hy).2.1])
    rcases List.mem_append.1 hy with hy | hy
    · exact (hb x hx).rimBefore (ht y hy) (by linarith [(H.bottom x hx).2.2, (H.top y hy).2.2])
    · exact (hb x hx).rimBefore (hl y hy) (by linarith [(H.bottom x hx).2.2, (H.left y hy).2.2])

/-- The order condition of a vertical cut. -/
theorem vCut_order {x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ < 1) {b₁ b₂ r t₂ t₁ l : List (Leg C)}
    (hb₁ : ∀ x ∈ b₁, x.point.re < x₀) (hb₂ : ∀ x ∈ b₂, x₀ < x.point.re)
    (ht₁ : ∀ x ∈ t₁, x.point.re < x₀) (ht₂ : ∀ x ∈ t₂, x₀ < x.point.re)
    (H : IsSideLegs (b₁ ++ b₂) r (t₂ ++ t₁) l) :
    IsCcwList squareCentre id ((⟨x₀, 1⟩ : ℂ) :: (((t₁ ++ (l ++ b₁)).map Leg.point) ++
      (⟨x₀, 0⟩ : ℂ) :: (b₂ ++ (r ++ t₂)).map Leg.point)) := by
  obtain ⟨Hbo, Hro, Hto, Hlo, Hb, Hr, Ht, Hl⟩ := H
  -- the two ends of the cut as marks among the legs
  rcases isEmpty_or_nonempty (C × Bool) with hC | ⟨⟨a⟩⟩
  · have : IsEmpty (Leg C) := ⟨fun x => hC.false x.colour⟩
    simp [List.eq_nil_iff_forall_not_mem.2 fun x : Leg C => (this.false x).elim, IsCcwList,
      List.triplewise_cons]
  set S₀ : Leg C := ⟨⟨x₀, 1⟩, a⟩
  set T₀ : Leg C := ⟨⟨x₀, 0⟩, a⟩
  have hside : IsSideLegs (b₁ ++ T₀ :: b₂) r (t₂ ++ S₀ :: t₁) l := by
    obtain ⟨ho₁, ho₂, ho₁₂⟩ := List.pairwise_append.1 Hbo
    obtain ⟨to₂, to₁, to₂₁⟩ := List.pairwise_append.1 Hto
    refine ⟨List.pairwise_append.2 ⟨ho₁, List.pairwise_cons.2 ⟨hb₂, ho₂⟩, fun x hx y hy => ?_⟩,
      Hro, List.pairwise_append.2 ⟨to₂, List.pairwise_cons.2 ⟨ht₁, to₁⟩, fun x hx y hy => ?_⟩,
      Hlo, fun x hx => ?_, Hr, fun x hx => ?_, Hl⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [hb₁ x hx, ho₁₂ x hx y hy]
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [ht₂ x hx, to₂₁ x hx y hy]
    · simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      exacts [Hb x (List.mem_append_left _ hx), ⟨rfl, h0, h1⟩, Hb x (List.mem_append_right _ hx)]
    · simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      exacts [Ht x (List.mem_append_left _ hx), ⟨rfl, h0, h1⟩, Ht x (List.mem_append_right _ hx)]
  have h := IsCcwList.append_comm (U := (b₁ ++ T₀ :: b₂) ++ (r ++ t₂)) (V := S₀ :: (t₁ ++ l))
    (pos := Leg.point) (z := squareCentre) (by
      have := hside.isRimList.isCcwList
      simpa [List.append_assoc] using this)
  have h' := (List.triplewise_map (f := Leg.point)
    (p' := fun p q r => Ccw squareCentre (id p) (id q) (id r))).2 h
  simpa [IsCcwList, List.append_assoc, S₀, T₀] using h'

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s}

/-- The value in the square with the lines `b`, `r`, `t`, `l` of legs on its sides is `c`. -/
def IsSquareValue (G : GraphData C S) (h : ℂ → S) (b r t l : List (C × Bool))
    (c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))) : Prop :=
  ∃ Lb Lr Lt Ll : List (Leg C), IsSideLegs Lb Lr Lt Ll ∧
    ∃ (eb : Lb.map Leg.colour = b) (er : Lr.map Leg.colour = r) (et : Lt.map Leg.colour = t)
      (el : Ll.map Leg.colour = l),
      HasValue G h unitSquare (Lb ++ (Lr ++ (Lt ++ Ll)))
        (c ≫ castLine (by simp [eb, er, et, el]))

/-- A turned value. -/
theorem hasValue_turn {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {U V : List (Leg C)}
    {a b : List (C × Bool)} (ea : U.map Leg.colour = a) (eb : V.map Leg.colour = b)
    {x : 𝟙_ C ⟶ lineObj (a ++ b)}
    (hv : HasValue G h Q (U ++ V) (x ≫ castLine (by simp [ea, eb]))) :
    HasValue G h Q (V ++ U)
      (linePairing.turn a b rfl rfl x ≫ castLine (by simp [ea, eb])) := by
  subst ea eb
  refine Eq.mp ?_ (hasValue_rot U V hv)
  congr 1
  show lineCalculus.cast _ (rotateBy (U.map Leg.colour) (V.map Leg.colour)
    (lineCalculus.cast _ _)) = _
  rw [lineCalculus_cast, lineCalculus_cast, ← rotateBy_eq]
  simp [castLine]
  rfl

omit [PivotalCategoryB C] in
/-- An identity of lines after a value does not change it. -/
theorem comp_castLine_heq {a a' : List (C × Bool)} (x : 𝟙_ C ⟶ lineObj a) (e : a = a') :
    HEq (x ≫ castLine e) x := by
  subst e
  simp [castLine]

/-- Turning does not see identities of lines. -/
theorem turn_castLine_heq {U V L M : List (C × Bool)} (x : 𝟙_ C ⟶ lineObj L) (e : L = U ++ V)
    (h : L = U ++ V) (h' : M = V ++ U) :
    HEq (linePairing.turn U V rfl rfl (x ≫ castLine e)) (linePairing.turn U V h h' x) := by
  subst e h'
  simp [castLine]

/-- Composition along legs does not see identities of lines. -/
theorem glueLines_heq {U U' X X' W W' : List (C × Bool)} (eU : U = U') (eX : X = X') (eW : W = W')
    {f : 𝟙_ C ⟶ lineObj (U ++ X)} {g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)}
    {f' : 𝟙_ C ⟶ lineObj (U' ++ X')} {g' : 𝟙_ C ⟶ lineObj (oppositeLine X' ++ W')}
    (hf : HEq f f') (hg : HEq g g') : HEq (glueLines U X W f g) (glueLines U' X' W' f' g') := by
  subst eU eX eW
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

omit [PivotalCategoryB C] in
/-- The list of the target of a morphism inside a word can be rewritten. -/
theorem inWord_target_heq {U W X Y L L' M : List (C × Bool)} (e : L = L') (h : M = U ++ (X ++ W))
    (h' : L = U ++ (Y ++ W)) (k' : L' = U ++ (Y ++ W)) (c : 𝟙_ C ⟶ lineObj M)
    (g : lineObj X ⟶ lineObj Y) :
    HEq (c ≫ inWord U W h h' g) (c ≫ inWord U W h k' g) := by
  subst e
  rfl

/-- A value on an equal list of legs. -/
theorem hasValue_congr {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {L L' : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G h Q L c) (eL : L = L')
    {a : List (C × Bool)} (x : 𝟙_ C ⟶ lineObj a) (e : a = L'.map Leg.colour) (hx : HEq c x) :
    HasValue G h Q L' (x ≫ castLine e) := by
  subst eL e
  obtain rfl := eq_of_heq hx
  simpa [castLine] using hv

/-- A value glued at the end of a turned one and turned back is glued in the middle. -/
theorem turn_glueLines (b X J R : List (C × Bool)) (a : 𝟙_ C ⟶ lineObj (b ++ (X ++ J)))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ R)) :
    linePairing.turn J (b ++ R) (show (J ++ b) ++ R = J ++ (b ++ R) by simp) rfl
        (glueLines (J ++ b) X R (linePairing.turn (b ++ X) J (List.append_assoc b X J).symm
          (show (J ++ b) ++ X = J ++ (b ++ X) by simp) a) g) =
      a ≫ inWord b J rfl (show (b ++ R) ++ J = b ++ (R ++ J) by simp)
        (linePairing.bend X rfl g) := by
  rw [glueLines_eq (J ++ b) X R _ g rfl (by simp) (by simp)]
  exact LetterPairing.glue_middle linePairing_isCyclic _ _ _ _ _ _ _ _ rfl rfl rfl a _

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- The left and the right part of the square. -/
theorem image_stretchRe {x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ < 1) :
    stretchRe x₀ 0 '' unitSquare = unitSquare ∩ {z | (conj (1 : ℂ) * z).re ≤ x₀} ∧
      stretchRe (1 - x₀) x₀ '' unitSquare = unitSquare ∩ {z | x₀ ≤ (conj (1 : ℂ) * z).re} := by
  constructor <;> ext z
  · constructor
    · rintro ⟨w, ⟨⟨a, b⟩, c, d⟩, rfl⟩
      rw [stretchRe_apply]
      refine ⟨⟨⟨?_, ?_⟩, c, d⟩, ?_⟩ <;> simp <;> nlinarith
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, e⟩
      simp only [map_one, one_mul, mem_ofPred_eq] at e
      refine ⟨⟨z.re / x₀, z.im⟩, ⟨⟨div_nonneg a h0.le, (div_le_one h0).2 e⟩, c, d⟩, ?_⟩
      rw [stretchRe_apply]
      apply Complex.ext <;> simp
      field_simp
  · constructor
    · rintro ⟨w, ⟨⟨a, b⟩, c, d⟩, rfl⟩
      rw [stretchRe_apply]
      refine ⟨⟨⟨?_, ?_⟩, c, d⟩, ?_⟩ <;> simp <;> nlinarith
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, e⟩
      simp only [map_one, one_mul, mem_ofPred_eq] at e
      have : 0 < 1 - x₀ := by linarith
      refine ⟨⟨(z.re - x₀) / (1 - x₀), z.im⟩,
        ⟨⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩, c, d⟩, ?_⟩
      rw [stretchRe_apply]
      apply Complex.ext <;> simp
      field_simp
      ring

/-- **Two squares side by side.** -/
theorem IsSquareValue.hcomp (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) {x₀ : ℝ}
    (h0 : 0 < x₀) (h1 : x₀ < 1) {b₁ X t₁ l b₂ r t₂ X' : List (C × Bool)}
    {c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l)))}
    {c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))}
    (H₁ : IsSquareValue G.toGraphData (h ∘ stretchRe x₀ 0) b₁ X t₁ l c₁)
    (H₂ : IsSquareValue G.toGraphData (h ∘ stretchRe (1 - x₀) x₀) b₂ r t₂ X' c₂) :
    ∃ (eX : X' = oppositeLine X),
      IsSquareValue G.toGraphData h (b₁ ++ b₂) r (t₂ ++ t₁) l
        (c₁ ≫ inWord (o := lineLetter) b₁ (t₁ ++ l) rfl
          (show (b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l)) =
            b₁ ++ ((b₂ ++ (r ++ t₂)) ++ (t₁ ++ l)) by simp)
          (linePairing.bend X (show X' ++ (b₂ ++ (r ++ t₂)) =
            revFlip opposite X ++ (b₂ ++ (r ++ t₂)) by rw [eX]; rfl)
            (linePairing.turn (b₂ ++ (r ++ t₂)) X' (show b₂ ++ (r ++ (t₂ ++ X')) =
              (b₂ ++ (r ++ t₂)) ++ X' by simp) rfl c₂))) := by
  obtain ⟨b₁', X₀, t₁', l', hs₁, rfl, rfl, rfl, rfl, hv₁⟩ := H₁
  obtain ⟨b₂', r', t₂', X₀', hs₂, rfl, rfl, rfl, rfl, hv₂⟩ := H₂
  have h1x : 0 < 1 - x₀ := by linarith
  obtain ⟨B₁, hB₁, hd₁⟩ := exists_affineEquiv (stretchRe x₀ 0) (by rwa [det_stretchRe])
  obtain ⟨B₂, hB₂, hd₂⟩ := exists_affineEquiv (stretchRe (1 - x₀) x₀) (by rwa [det_stretchRe])
  have eB₁ : (B₁ : ℂ → ℂ) = stretchRe x₀ 0 := congrArg DFunLike.coe hB₁
  have eB₂ : (B₂ : ℂ → ℂ) = stretchRe (1 - x₀) x₀ := congrArg DFunLike.coe hB₂
  rw [← eB₁] at hv₁
  rw [← eB₂] at hv₂
  have w₁ := hasValue_image_affine B₁ hd₁ hv₁
  have w₂ := hasValue_image_affine B₂ hd₂ hv₂
  rw [eB₁, (image_stretchRe h0 h1).1] at w₁
  rw [eB₂, (image_stretchRe h0 h1).2] at w₂
  set f₁ : Leg C → Leg C := moveLeg (stretchRe x₀ 0) with hf₁
  set f₂ : Leg C → Leg C := moveLeg (stretchRe (1 - x₀) x₀) with hf₂
  have p₁ : ∀ x, (f₁ x).point = ⟨x₀ * x.point.re, x.point.im⟩ := fun x => by
    simp [f₁, stretchRe_apply]
  have p₂ : ∀ x, (f₂ x).point = ⟨x₀ + (1 - x₀) * x.point.re, x.point.im⟩ := fun x => by
    simp [f₂, stretchRe_apply]
  -- where the moved legs are
  have hb₁ : ∀ x ∈ b₁'.map f₁, (x.point.im = 0 ∧ x.point.re ∈ Ioo (0 : ℝ) 1) ∧
      x.point.re < x₀ := List.forall_mem_map.2 fun x hx => by
    obtain ⟨e, u, v⟩ := hs₁.bottom x hx
    rw [p₁]
    exact ⟨⟨e, mul_pos h0 u, by nlinarith⟩, by nlinarith⟩
  have ht₁ : ∀ x ∈ t₁'.map f₁, (x.point.im = 1 ∧ x.point.re ∈ Ioo (0 : ℝ) 1) ∧
      x.point.re < x₀ := List.forall_mem_map.2 fun x hx => by
    obtain ⟨e, u, v⟩ := hs₁.top x hx
    rw [p₁]
    exact ⟨⟨e, mul_pos h0 u, by nlinarith⟩, by nlinarith⟩
  have hl : ∀ x ∈ l'.map f₁, x.point.re = 0 ∧ x.point.im ∈ Ioo (0 : ℝ) 1 :=
    List.forall_mem_map.2 fun x hx => by
    rw [p₁]
    exact ⟨by simp [(hs₁.left x hx).1], (hs₁.left x hx).2⟩
  have hX : ∀ x ∈ X₀.map f₁, x.point.re = x₀ ∧ x.point.im ∈ Ioo (0 : ℝ) 1 :=
    List.forall_mem_map.2 fun x hx => by
    rw [p₁]
    exact ⟨by simp [(hs₁.right x hx).1], (hs₁.right x hx).2⟩
  have hb₂ : ∀ x ∈ b₂'.map f₂, (x.point.im = 0 ∧ x.point.re ∈ Ioo (0 : ℝ) 1) ∧
      x₀ < x.point.re := List.forall_mem_map.2 fun x hx => by
    obtain ⟨e, u, v⟩ := hs₂.bottom x hx
    rw [p₂]
    exact ⟨⟨e, by nlinarith, by nlinarith⟩, by nlinarith⟩
  have ht₂ : ∀ x ∈ t₂'.map f₂, (x.point.im = 1 ∧ x.point.re ∈ Ioo (0 : ℝ) 1) ∧
      x₀ < x.point.re := List.forall_mem_map.2 fun x hx => by
    obtain ⟨e, u, v⟩ := hs₂.top x hx
    rw [p₂]
    exact ⟨⟨e, by nlinarith, by nlinarith⟩, by nlinarith⟩
  have hr : ∀ x ∈ r'.map f₂, x.point.re = 1 ∧ x.point.im ∈ Ioo (0 : ℝ) 1 :=
    List.forall_mem_map.2 fun x hx => by
    rw [p₂]
    exact ⟨by simp [(hs₂.right x hx).1], (hs₂.right x hx).2⟩
  have hX' : ∀ x ∈ X₀'.map f₂, x.point.re = x₀ ∧ x.point.im ∈ Ioo (0 : ℝ) 1 :=
    List.forall_mem_map.2 fun x hx => by
    rw [p₂]
    exact ⟨by simp [(hs₂.left x hx).1], (hs₂.left x hx).2⟩
  have mono₁ : ∀ {x y : Leg C}, x.point.re < y.point.re → (f₁ x).point.re < (f₁ y).point.re :=
    fun {x y} h => by rw [p₁, p₁]; exact mul_lt_mul_of_pos_left h h0
  have mono₂ : ∀ {x y : Leg C}, x.point.re < y.point.re → (f₂ x).point.re < (f₂ y).point.re :=
    fun {x y} h => by rw [p₂, p₂]; exact add_lt_add_right (mul_lt_mul_of_pos_left h h1x) x₀
  have hside : IsSideLegs (b₁'.map f₁ ++ b₂'.map f₂) (r'.map f₂) (t₂'.map f₂ ++ t₁'.map f₁)
      (l'.map f₁) := by
    refine ⟨List.pairwise_append.2 ⟨List.pairwise_map.2 (hs₁.bottom_order.imp mono₁),
        List.pairwise_map.2 (hs₂.bottom_order.imp mono₂),
        fun x hx y hy => (hb₁ x hx).2.trans (hb₂ y hy).2⟩,
      List.pairwise_map.2 (hs₂.right_order.imp fun {x y} h => by rwa [p₂, p₂]),
      List.pairwise_append.2 ⟨List.pairwise_map.2 (hs₂.top_order.imp mono₂),
        List.pairwise_map.2 (hs₁.top_order.imp mono₁),
        fun x hx y hy => (ht₁ y hy).2.trans (ht₂ x hx).2⟩,
      List.pairwise_map.2 (hs₁.left_order.imp fun {x y} h => by rwa [p₁, p₁]),
      List.forall_mem_append.2 ⟨fun x hx => (hb₁ x hx).1, fun x hx => (hb₂ x hx).1⟩, hr,
      List.forall_mem_append.2 ⟨fun x hx => (ht₂ x hx).1, fun x hx => (ht₁ x hx).1⟩, hl⟩
  have hre : ∀ z : ℂ, (conj (1 : ℂ) * z).re = z.re := fun z => by simp
  have hline : ∀ {x : Leg C}, x.point.re = x₀ ∧ x.point.im ∈ Ioo (0 : ℝ) 1 →
      x.point ∈ interior unitSquare ∧ (conj (1 : ℂ) * x.point).re = x₀ := fun {x} hx => by
    refine ⟨?_, (hre _).trans hx.1⟩
    rw [interior_unitSquare]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.1]⟩, hx.2⟩
  have L₁ := hasLegs_of_hasValue G hd w₁ (isPiece_unitSquare.inter_lowerSide 1 x₀)
  have L₂ := hasLegs_of_hasValue G hd w₂ (isPiece_unitSquare.inter_upperSide 1 x₀)
  simp only [List.map_append, ← hf₁, ← hf₂] at L₁ L₂
  -- on the line the two squares have the same legs
  have hflip : X₀'.map f₂ = revFlip flipLeg (X₀.map f₁) := by
    have hmem : ∀ x, x ∈ X₀'.map f₂ ↔ x ∈ revFlip flipLeg (X₀.map f₁) := fun x => by
      simp only [revFlip, List.mem_reverse, List.mem_map (f := flipLeg)]
      constructor
      · intro hx
        obtain ⟨hi, hb⟩ := hline (hX' x hx)
        have hx₂ := L₂.isLegAt x (by simp [hx])
        obtain ⟨y, hy, hyx⟩ := L₁.exists_leg x.point
          (mem_frontier_inter_lowerSide one_ne_zero (interior_subset hi) hb)
          (mem_support_of_isLegAt hx₂)
        refine ⟨y, ?_, (IsLegAt.eq_flipLeg G hd isPiece_unitSquare (L₁.isLegAt y hy) hx₂
          hyx.symm (hyx ▸ hi)).symm⟩
        have hne : ∀ z : Leg C, z.point.re ≠ x₀ → z ≠ y := fun z hz e =>
          hz (by rw [e, hyx]; exact (hX' x hx).1)
        simp only [List.mem_append] at hy
        rcases hy with hy | hy | hy | hy
        · exact absurd rfl (hne y (hb₁ y hy).2.ne)
        · exact hy
        · exact absurd rfl (hne y (ht₁ y hy).2.ne)
        · exact absurd rfl (hne y (by rw [(hl y hy).1]; exact h0.ne))
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hi, hb⟩ := hline (hX y hy)
        have hy₁ := L₁.isLegAt y (by simp [hy])
        obtain ⟨z, hz, hzy⟩ := L₂.exists_leg y.point
          (mem_frontier_inter_upperSide one_ne_zero (interior_subset hi) hb)
          (mem_support_of_isLegAt hy₁)
        rw [← IsLegAt.eq_flipLeg G hd isPiece_unitSquare hy₁ (L₂.isLegAt z hz) hzy hi]
        have hne : ∀ w : Leg C, w.point.re ≠ x₀ → w ≠ z := fun w hw e =>
          hw (by rw [e, hzy]; exact (hX y hy).1)
        simp only [List.mem_append] at hz
        rcases hz with hz | hz | hz | hz
        · exact absurd rfl (hne z (hb₂ z hz).2.ne')
        · exact absurd rfl (hne z (by rw [(hr z hz).1]; exact h1.ne'))
        · exact absurd rfl (hne z (ht₂ z hz).2.ne')
        · exact hz
    have o₂ : (X₀'.map f₂).Pairwise fun x y => y.point.im < x.point.im :=
      List.pairwise_map.2 (hs₂.left_order.imp fun {x y} h => by rwa [p₂, p₂])
    have o₁ : (revFlip flipLeg (X₀.map f₁)).Pairwise fun x y => y.point.im < x.point.im := by
      rw [revFlip, List.pairwise_reverse, List.pairwise_map, List.pairwise_map]
      exact hs₁.right_order.imp fun {x y} h => by simpa [flipLeg, p₁] using h
    exact List.Perm.eq_of_pairwise (fun x y _ _ a b => absurd a b.not_gt) o₂ o₁
      ((List.perm_ext_iff_of_nodup (o₂.imp fun {x y} h e => h.ne' (by rw [e]))
        (o₁.imp fun {x y} h e => h.ne' (by rw [e]))).2 hmem)
  have eX : X₀'.map Leg.colour = oppositeLine (X₀.map Leg.colour) := by
    have := congrArg (List.map Leg.colour) hflip
    simpa [f₁, f₂, moveLeg, revFlip, oppositeLine, Function.comp_def] using this
  refine ⟨eX, b₁'.map f₁ ++ b₂'.map f₂, r'.map f₂, t₂'.map f₂ ++ t₁'.map f₁, l'.map f₁, hside,
    by simp [f₁, f₂, Function.comp_def], by simp [f₂, Function.comp_def],
    by simp [f₁, f₂, Function.comp_def], by simp [f₁, Function.comp_def], ?_⟩
  -- both values turned to the cut, glued, and turned back
  have u₁ := hasValue_turn (U := b₁'.map f₁ ++ X₀.map f₁) (V := t₁'.map f₁ ++ l'.map f₁)
    (a := b₁'.map Leg.colour ++ X₀.map Leg.colour) (b := t₁'.map Leg.colour ++ l'.map Leg.colour)
    (by simp [f₁, Function.comp_def]) (by simp [f₁, Function.comp_def])
    (x := c₁ ≫ castLine (List.append_assoc _ _ _).symm)
    (hasValue_congr w₁ (by simp [f₁]) _ _ ((comp_castLine_heq _ _).trans
      ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _).symm)))
  have u₂ := hasValue_turn (U := b₂'.map f₂ ++ (r'.map f₂ ++ t₂'.map f₂)) (V := X₀'.map f₂)
    (a := b₂'.map Leg.colour ++ (r'.map Leg.colour ++ t₂'.map Leg.colour))
    (b := X₀'.map Leg.colour) (by simp [f₂, Function.comp_def]) (by simp [f₂, Function.comp_def])
    (x := c₂ ≫ castLine (by simp))
    (hasValue_congr w₂ (by simp [f₂]) _ _ ((comp_castLine_heq _ _).trans
      ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _).symm)))
  have hc : IsCutLegs unitSquare 1 x₀ ((t₁'.map f₁ ++ l'.map f₁) ++ b₁'.map f₁) (X₀.map f₁)
      (b₂'.map f₂ ++ (r'.map f₂ ++ t₂'.map f₂)) := by
    have hoff : ∀ x : Leg C, x.point ∈ unitSquare → (x.point.im = 0 ∨ x.point.im = 1 ∨
        x.point.re = 0 ∨ x.point.re = 1) → x.point.re ≠ x₀ →
        x.point ∈ frontier unitSquare ∧ (conj (1 : ℂ) * x.point).re ≠ x₀ := fun x hx he hne => by
      refine ⟨⟨subset_closure hx, ?_⟩, by rwa [hre]⟩
      rw [interior_unitSquare]
      rintro ⟨⟨u, u'⟩, v, v'⟩
      rcases he with e | e | e | e <;> linarith
    refine IsCutLegs.of_isCcwList isPiece_unitSquare one_ne_zero (interior_unitSquare ▸
      (by constructor <;> constructor <;> norm_num : squareCentre ∈ openUnitSquare))
      (s := ⟨x₀, 1⟩) (t := ⟨x₀, 0⟩) ?_ ?_ (by simp) (by simp) (by simp)
      (fun x hx => hline (hX x hx)) (fun x hx => ?_) ?_ ?_
    · exact ⟨subset_closure ⟨⟨h0.le, h1.le⟩, zero_le_one, le_rfl⟩, by
        rw [interior_unitSquare]; exact fun h => lt_irrefl _ h.2.2⟩
    · exact ⟨subset_closure ⟨⟨h0.le, h1.le⟩, le_rfl, zero_le_one⟩, by
        rw [interior_unitSquare]; exact fun h => lt_irrefl _ h.2.1⟩
    · simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx | hx | hx
      · obtain ⟨⟨e, u, v⟩, k⟩ := ht₁ x hx
        exact hoff x ⟨⟨u.le, v.le⟩, by simp [e]⟩ (.inr (.inl e)) k.ne
      · obtain ⟨e, u, v⟩ := hl x hx
        exact hoff x ⟨by simp [e], ⟨u.le, v.le⟩⟩ (.inr (.inr (.inl e))) (e ▸ h0.ne)
      · obtain ⟨⟨e, u, v⟩, k⟩ := hb₁ x hx
        exact hoff x ⟨⟨u.le, v.le⟩, by simp [e]⟩ (.inl e) k.ne
      · obtain ⟨⟨e, u, v⟩, k⟩ := hb₂ x hx
        exact hoff x ⟨⟨u.le, v.le⟩, by simp [e]⟩ (.inl e) k.ne'
      · obtain ⟨e, u, v⟩ := hr x hx
        exact hoff x ⟨by simp [e], ⟨u.le, v.le⟩⟩ (.inr (.inr (.inr e))) (e ▸ h1.ne')
      · obtain ⟨⟨e, u, v⟩, k⟩ := ht₂ x hx
        exact hoff x ⟨⟨u.le, v.le⟩, by simp [e]⟩ (.inr (.inl e)) k.ne'
    · exact List.pairwise_map.2 (hs₁.right_order.imp fun {x y} h => by simpa [p₁] using h)
    · have := vCut_order h0 h1 (fun x hx => (hb₁ x hx).2) (fun x hx => (hb₂ x hx).2)
        (fun x hx => (ht₁ x hx).2) (fun x hx => (ht₂ x hx).2) hside
      simpa [List.append_assoc] using this
  have u₁' := hasValue_congr u₁ (L' := ((t₁'.map f₁ ++ l'.map f₁) ++ b₁'.map f₁) ++ X₀.map f₁)
    (by simp) (linePairing.turn (b₁'.map Leg.colour ++ X₀.map Leg.colour)
      (t₁'.map Leg.colour ++ l'.map Leg.colour) (List.append_assoc _ _ _).symm (L' :=
        ((t₁'.map Leg.colour ++ l'.map Leg.colour) ++ b₁'.map Leg.colour) ++ X₀.map Leg.colour)
      (by simp) c₁) (by simp [f₁, Function.comp_def])
    ((comp_castLine_heq _ _).trans (turn_castLine_heq _ _ _ _))
  have u₂' := hasValue_congr u₂ (congrArg (· ++ _) hflip)
    (linePairing.turn (b₂'.map Leg.colour ++ (r'.map Leg.colour ++ t₂'.map Leg.colour))
      (X₀'.map Leg.colour) (by simp) (L' := oppositeLine (X₀.map Leg.colour) ++
        (b₂'.map Leg.colour ++ (r'.map Leg.colour ++ t₂'.map Leg.colour))) (by rw [eX]) c₂)
    (by simp [f₁, f₂, revFlip, oppositeLine, Function.comp_def])
    ((comp_castLine_heq _ _).trans (turn_castLine_heq _ _ _ _))
  have u := HasValue.cut (1 : ℂ) x₀ rfl rfl hc.ne_zero hc.interior_line hc.off_line hc.ascending
    hc.order u₁' u₂'
  have v := hasValue_turn (U := t₁'.map f₁ ++ l'.map f₁)
    (V := b₁'.map f₁ ++ (b₂'.map f₂ ++ (r'.map f₂ ++ t₂'.map f₂)))
    (a := t₁'.map Leg.colour ++ l'.map Leg.colour)
    (b := b₁'.map Leg.colour ++ (b₂'.map Leg.colour ++ (r'.map Leg.colour ++ t₂'.map Leg.colour)))
    (by simp [f₁, Function.comp_def]) (by simp [f₁, f₂, Function.comp_def])
    (x := glueLines ((t₁'.map Leg.colour ++ l'.map Leg.colour) ++ b₁'.map Leg.colour)
      (X₀.map Leg.colour) (b₂'.map Leg.colour ++ (r'.map Leg.colour ++ t₂'.map Leg.colour))
      (linePairing.turn (b₁'.map Leg.colour ++ X₀.map Leg.colour)
        (t₁'.map Leg.colour ++ l'.map Leg.colour) (List.append_assoc _ _ _).symm (by simp) c₁)
      (linePairing.turn (b₂'.map Leg.colour ++ (r'.map Leg.colour ++ t₂'.map Leg.colour))
        (X₀'.map Leg.colour) (by simp) (by rw [eX]) c₂) ≫ castLine (List.append_assoc _ _ _))
    (hasValue_congr u (List.append_assoc _ _ _) _ _ ((comp_castLine_heq _ _).trans
      ((glueLines_heq (by simp [f₁, Function.comp_def]) (by simp [f₁, Function.comp_def])
        (by simp [f₂, Function.comp_def])
        ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))
        ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))).trans
      (comp_castLine_heq _ _).symm)))
  refine hasValue_congr v (by simp) _ _ ((comp_castLine_heq _ _).trans
    ((turn_castLine_heq _ _ (by simp) rfl).trans
        ((heq_of_eq (turn_glueLines _ _ _ _ _ _)).trans ?_)))
  have bend_eq : ∀ {R X Y L L' : List (C × Bool)} (e : L' = L) (h : L = revFlip opposite X ++ R)
      (h' : L' = revFlip opposite X ++ R) {M : List (C × Bool)}
      (hM : M = R ++ Y) (g : L = Y ++ R) (g' : L' = Y ++ R) (c : 𝟙_ C ⟶ lineObj M),
      linePairing.bend X h (linePairing.turn R Y hM g c) =
        linePairing.bend X h' (linePairing.turn R Y hM g' c) := by
    intro R X Y L L' e h h' M hM g g' c
    subst e
    rfl
  refine (inWord_target_heq (by simp) _ _ ?_ _ _).trans (heq_of_eq (congrArg (c₁ ≫ ·)
    (congrArg (inWord _ _ _ _) (bend_eq ?_ _ _ _ _ _ c₂))))
  · simp
  · rw [eX]
    rfl

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- **The square read after a quarter turn.** -/
theorem IsSquareValue.quarter {G : GraphData C S} {b r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}
    (H : IsSquareValue G (h ∘ quarterTurn) b r t l c) :
    IsSquareValue G h l b r t (linePairing.turn (b ++ (r ++ t)) l
      (show b ++ (r ++ (t ++ l)) = (b ++ (r ++ t)) ++ l by simp) rfl c) := by
  obtain ⟨b', r', t', l', hs, rfl, rfl, rfl, rfl, hv⟩ := H
  obtain ⟨A, hA, hd⟩ := exists_affineEquiv quarterTurn (by simp [det_quarterTurn])
  have eA : (A : ℂ → ℂ) = quarterTurn := congrArg DFunLike.coe hA
  rw [← eA] at hv
  have w := hasValue_image_affine A hd hv
  have eI : quarterTurn '' unitSquare = unitSquare := by
    ext z
    refine ⟨fun ⟨y, ⟨⟨a, a'⟩, d, d'⟩, e⟩ => e ▸ ?_, fun hz => ⟨⟨z.im, 1 - z.re⟩, ?_, ?_⟩⟩
    · rw [quarterTurn_apply]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, a, a'⟩
    · exact ⟨hz.2, by simp; linarith [hz.1.2], by simp; linarith [hz.1.1]⟩
    · rw [quarterTurn_apply]
      apply Complex.ext <;> simp
  rw [eA, eI] at w
  set f : Leg C → Leg C := moveLeg quarterTurn with hf
  have hp : ∀ x, (f x).point = ⟨1 - x.point.im, x.point.re⟩ := fun x => by
    simp [f, quarterTurn_apply]
  refine ⟨l'.map f, b'.map f, r'.map f, t'.map f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by simp [f, Function.comp_def], by simp [f, Function.comp_def],
    by simp [f, Function.comp_def], by simp [f, Function.comp_def], ?_⟩
  · exact List.pairwise_map.2 (hs.left_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.pairwise_map.2 (hs.bottom_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.pairwise_map.2 (hs.right_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.pairwise_map.2 (hs.top_order.imp fun {x y} h => by simpa [hp] using h)
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.left x hx
      simp [hp, e, u, v]
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.bottom x hx
      simp [hp, e, u, v]
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.right x hx
      simp [hp, e, u, v]
  · exact List.forall_mem_map.2 fun x hx => by
      obtain ⟨e, u, v⟩ := hs.top x hx
      simp [hp, e, u, v]
  have v := hasValue_turn (U := b'.map f ++ (r'.map f ++ t'.map f)) (V := l'.map f)
    (a := b'.map Leg.colour ++ (r'.map Leg.colour ++ t'.map Leg.colour))
    (b := l'.map Leg.colour) (by simp [f, Function.comp_def]) (by simp [f, Function.comp_def])
    (x := c ≫ castLine (by simp))
    (hasValue_congr w (by simp [f]) _ _ ((comp_castLine_heq _ _).trans
      ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _).symm)))
  exact hasValue_congr v rfl _ _ ((comp_castLine_heq _ _).trans (turn_castLine_heq _ _ _ rfl))

end BordismPresentation.StringNets
