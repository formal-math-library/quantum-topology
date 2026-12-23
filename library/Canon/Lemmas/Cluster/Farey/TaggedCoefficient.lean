/-
The change of coefficients in a flip of arcs on a Farey set.
-/
import Canon.Lemmas.Cluster.Farey.TaggedSeed
import Canon.Lemmas.FareySet.ArcSquare

/-!
# The mutation of coefficients

When the diagonal of a square is exchanged, the coefficient at another arc that is enclosed by no
loop, before or after, changes by one factor for each corner of the square at that arc.  These
factors multiply to that of the mutation rule.

* `Cluster.Farey.CuspModel.IsArcCoefficient.flip`.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey.CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ₀ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [IsFareyAction G C] {label : Sym2 C → Option κ₀} {π : C × C × C → D}
  {M : CuspModel H G label π} [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F]
  {E : H.Evaluation P F}
  {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {V V' : FareySet.IdealTriangulation G p cusp ι} {σ : Set (CuspOrbit C G)}

omit [Finite D] [CircularOrder C] [IsFareyAction G C] in
/-- Marked cusps of a translate. -/
theorem mark_smul_fst (g : G) (c : C) : mark σ (g • c) = (g • (mark σ c).1, (mark σ c).2) := by
  rw [mark_smul, mark_fst]

/-- The factor by which the coefficient at a side of a square changes when the diagonal with the
coefficient `K` is exchanged, at each of the four corners. -/
noncomputable def sideFactor (K : P) : Fin 4 → P :=
  ![K + 1, K / (K + 1), K + 1, K / (K + 1)]

open Classical in
/-- A face at an edge other than the exchanged one keeps or changes its third cusp, and the
coefficient at the edge changes by the factor of the corner of the square over the face. -/
theorem exists_corner_change {k : ι} (hf : V.IsFlip V' k) {s₁ p₁ q₁ r₁ : C}
    (hq : V.IsLiftedSquare s₁ p₁ q₁ r₁) (hk : V.label s(p₁, r₁) = some k) {v x y₀ : C}
    (hc : IdealTriangulation.IsCorner V.label v x y₀) (hvx : V.label s(v, x) ≠ some k) :
    ∃ y, IdealTriangulation.IsCorner V'.label v x y ∧ ∀ z : C × Bool,
      M.coefficient E (mark σ x) (mark σ y) (mark σ v) z =
        M.coefficient E (mark σ x) (mark σ y₀) (mark σ v) z *
          ∏ j, if ∃ g : G, g • (![(p₁, q₁, r₁), (q₁, r₁, p₁), (r₁, s₁, p₁), (s₁, p₁, r₁)] j) =
              (v, x, y₀) then
            sideFactor (M.coefficient E (mark σ p₁) (mark σ q₁) (mark σ r₁) (mark σ s₁)) j
          else 1 := by
  set c := ![(p₁, q₁, r₁), (q₁, r₁, p₁), (r₁, s₁, p₁), (s₁, p₁, r₁)] with hcdef
  set K := M.coefficient E (mark σ p₁) (mark σ q₁) (mark σ r₁) (mark σ s₁) with hK
  have hinj := (hf.square_corners hq hk).1
  obtain ⟨F1, -, F2, -⟩ := hq.corners
  obtain ⟨F1', -, F2', -⟩ := (hf.isLiftedSquare hq hk).corners
  have hsmul : ∀ (g : G) {v x y : C}, IdealTriangulation.IsCorner V'.label v x y →
      IdealTriangulation.IsCorner V'.label (g • v) (g • x) (g • y) := fun g _ _ _ h =>
    (isCorner_smul_iff (fun g x y => V'.label_smul_mk g x y) g).2 h
  have hKg : ∀ g : G, M.coefficient E (mark σ (g • p₁)) (mark σ (g • q₁)) (mark σ (g • r₁))
      (mark σ (g • s₁)) = K := fun g => by
    simp only [mark_smul_fst]
    exact M.coefficient_smul E g (IsEdge.ne (T := V) F1.2.1) (IsEdge.ne (T := V) F2.2.1)
      (IsEdge.ne (T := V) F2.2.2.1).symm (IsEdge.ne (T := V) F1.2.2.1)
  have hsb : ∀ g : G, sbtw (g • p₁) (g • q₁) (g • r₁) ∧ sbtw (g • r₁) (g • s₁) (g • p₁) :=
    fun g => ⟨((isCorner_smul_iff (fun g x y => V.label_smul_mk g x y) g).2 F1).1,
      ((isCorner_smul_iff (fun g x y => V.label_smul_mk g x y) g).2 F2).1⟩
  have hone : ∀ j (g : G), g • c j = (v, x, y₀) →
      (∏ i, if ∃ g : G, g • c i = (v, x, y₀) then sideFactor K i else 1) = sideFactor K j := by
    intro j g hg
    have h : ∀ i, (∃ g : G, g • c i = (v, x, y₀)) → i = j := fun i ⟨g', hg'⟩ =>
      hinj i j (g⁻¹ * g') (by rw [mul_smul, hg', ← hg, inv_smul_smul])
    rw [Finset.prod_eq_single j (fun i _ hij => if_neg (mt (h i) hij)) (by simp), if_pos ⟨g, hg⟩]
  rcases hf.symm.corner_cases (hf.isLiftedSquare hq hk)
      (show V'.label s(q₁, s₁) = some k by rw [Sym2.eq_swap]; exact hf.label_diagonal hq hk)
      (s₁ := p₁) (p₁ := q₁) (q₁ := r₁) (r₁ := s₁) hc hvx with h | ⟨g, h | h | h | h⟩
  · refine ⟨y₀, h, fun z => ?_⟩
    rw [Finset.prod_eq_one fun j _ => if_neg ?_, mul_one]
    rintro ⟨g, hg⟩
    have hd := V'.isEdge_of_label_eq_some (hf.label_diagonal hq hk)
    have hpr : V'.IsEdge s(p₁, r₁) := by
      have hh := (isCorner_smul_iff (fun g x y => V'.label_smul_mk g x y) g⁻¹).2 h
      have e := congrArg (g⁻¹ • ·) hg
      simp only [inv_smul_smul, Prod.smul_mk, hcdef] at e
      fin_cases j <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at e <;>
        obtain ⟨rfl, rfl, rfl⟩ := e
      exacts [V'.isEdge_comm.1 hh.2.2.2, V'.isEdge_comm.1 hh.2.2.1, V'.isEdge_comm.1 hh.2.2.2 |>
        V'.isEdge_comm.1, hh.2.2.1]
    refine V'.not_crosses _ _ hd hpr ?_
    exact ⟨s₁, q₁, p₁, r₁, rfl, rfl, F2'.1, F1'.1⟩
  · -- the corner at the side after the first cusp of the new diagonal
    simp only [Prod.smul_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨g • s₁, hsmul g F1', fun z => ?_⟩
    rw [hone 1 g (by simp [hcdef]), show sideFactor K 1 = K / (K + 1) from rfl,
      M.coefficient_change_next E z (x := mark σ (g • r₁)) (w := mark σ (g • s₁))
        (y := mark σ (g • p₁)) (v := mark σ (g • q₁)) (hsb g).2 (hsb g).1,
      M.coefficient_half_turn E (mark σ (g • p₁)) (mark σ (g • q₁)) (mark σ (g • r₁))
        (mark σ (g • s₁)), hKg]
  · simp only [Prod.smul_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨g • q₁, hsmul g (IsCorner.rotate F1'), fun z => ?_⟩
    rw [hone 2 g (by simp [hcdef]), show sideFactor K 2 = K + 1 from rfl,
      M.coefficient_change_prev E z (x := mark σ (g • s₁)) (w := mark σ (g • q₁))
        (y := mark σ (g • p₁)) (v := mark σ (g • r₁)) (hsb g).1 (hsb g).2, hKg]
  · simp only [Prod.smul_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨g • q₁, hsmul g F2', fun z => ?_⟩
    rw [hone 3 g (by simp [hcdef]), show sideFactor K 3 = K / (K + 1) from rfl,
      M.coefficient_change_next E z (x := mark σ (g • p₁)) (w := mark σ (g • q₁))
        (y := mark σ (g • r₁)) (v := mark σ (g • s₁)) (hsb g).1 (hsb g).2, hKg]
  · simp only [Prod.smul_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨g • s₁, hsmul g (IsCorner.rotate F2'), fun z => ?_⟩
    rw [hone 0 g (by simp [hcdef]), show sideFactor K 0 = K + 1 from rfl,
      M.coefficient_change_prev E z (x := mark σ (g • q₁)) (w := mark σ (g • s₁))
        (y := mark σ (g • r₁)) (v := mark σ (g • p₁)) (hsb g).2 (hsb g).1,
      M.coefficient_half_turn E (mark σ (g • p₁)) (mark σ (g • q₁)) (mark σ (g • r₁))
        (mark σ (g • s₁)), hKg]

/-- The factors of the corners at the sides of a square that are over one edge, no two of them
neighbours, make the factor of the mutation rule. -/
private theorem factor_eq (K : P) {h1 h2 h3 h4 : Prop} [Decidable h1] [Decidable h2] [Decidable h3]
    [Decidable h4] (x12 : h1 → ¬ h2) (x34 : h3 → ¬ h4) (x14 : h1 → ¬ h4) (x32 : h3 → ¬ h2) :
    K ^ max (((if h2 then 1 else 0) + (if h4 then 1 else 0)) -
          ((if h1 then 1 else 0) + (if h3 then 1 else 0)) : ℤ) 0 *
        (K + 1) ^ (-(((if h2 then 1 else 0) + (if h4 then 1 else 0)) -
          ((if h1 then 1 else 0) + (if h3 then 1 else 0)) : ℤ)) =
      (if h1 then sideFactor K 0 else 1) * (if h2 then sideFactor K 1 else 1) *
        (if h3 then sideFactor K 2 else 1) * (if h4 then sideFactor K 3 else 1) := by
  have e0 : sideFactor K 0 = K + 1 := rfl
  have e1 : sideFactor K 1 = K / (K + 1) := rfl
  have e2 : sideFactor K 2 = K + 1 := rfl
  have e3 : sideFactor K 3 = K / (K + 1) := rfl
  rw [e0, e1, e2, e3]
  by_cases a1 : h1 <;> by_cases a2 : h2 <;> by_cases a3 : h3 <;> by_cases a4 : h4 <;>
    first
    | exact absurd a2 (x12 a1)
    | exact absurd a4 (x34 a3)
    | exact absurd a4 (x14 a1)
    | exact absurd a2 (x32 a3)
    | simp [a1, a2, a3, a4, div_eq_mul_inv, pow_two, mul_assoc, mul_comm, mul_left_comm]

variable {κ : Type*} [DecidableEq κ] [DecidableEq ι] {Y : κ → ArcOrbit C G} {e : κ ↪ ι}

/-- **The mutation of coefficients** at an arc that no loop encloses before or after the
exchange. -/
theorem IsArcCoefficient.flip (hVι : V.HasEnoughEdges) {k : κ} {x' : ArcOrbit C G}
    (hV : V.ArcsAt Y e) (hV' : V'.ArcsAt (Function.update Y k x') e) (hf : V.IsFlip V' (e k))
    {s₁ p₁ q₁ r₁ : C} (hq : V.IsLiftedSquare s₁ p₁ q₁ r₁)
    (hk : V.label s(p₁, r₁) = some (e k)) {B : Matrix κ κ ℤ} (hB : IsArcMatrix ι p cusp Y B)
    {K : P} (hK : K = M.coefficient E (mark σ p₁) (mark σ q₁) (mark σ r₁) (mark σ s₁)) {i : κ}
    (hik : i ≠ k) (hi : ∀ l o, ¬ IsLoopAround (Y l) (Y i) o)
    (hi' : ∀ o, ¬ IsLoopAround x' (Y i) o) {y : P} (hy : M.IsArcCoefficient E σ Y i y) :
    M.IsArcCoefficient E σ (Function.update Y k x') i
      (y * K ^ max (B k i) 0 * (K + 1) ^ (-B k i)) := by
  classical
  set c := ![(p₁, q₁, r₁), (q₁, r₁, p₁), (r₁, s₁, p₁), (s₁, p₁, r₁)] with hcdef
  obtain ⟨t, hti, hts, hYi⟩ := (Y i).exists_mk
  have ht : Quotient.mk _ t = (Y i).1 := by rw [← hYi]; rfl
  induction t using Sym2.ind with
  | _ a₀ b₀ =>
  have hab : V.label s(a₀, b₀) = some (e i) := hV.label_eq_iff.2 ht
  have hne : e i ≠ e k := fun h => hik (e.injective h)
  obtain ⟨u, hu⟩ := hti a₀ b₀ rfl
  obtain ⟨w, hw⟩ := hti b₀ a₀ Sym2.eq_swap
  obtain ⟨u₀, hu₀, eu1, eu2⟩ := V.exists_face (V.isEdge_of_label_eq_some hab) hu
  obtain ⟨w₀, hw₀, ew1, ew2⟩ :=
    V.exists_face (V.isEdge_comm.1 (V.isEdge_of_label_eq_some hab)) hw
  have d1 : IdealTriangulation.IsCorner V.label b₀ a₀ u₀ :=
    IsCorner.rotate
      (IsCorner.rotate ⟨hu₀, eu1, eu2, V.isEdge_comm.1 (V.isEdge_of_label_eq_some hab)⟩)
  have d2 : IdealTriangulation.IsCorner V.label a₀ b₀ w₀ :=
    IsCorner.rotate (IsCorner.rotate ⟨hw₀, ew1, ew2, V.isEdge_of_label_eq_some hab⟩)
  have hba : V.label s(b₀, a₀) = some (e i) := by rwa [Sym2.eq_swap]
  obtain ⟨u₁, c1, f1⟩ := exists_corner_change (M := M) (E := E) (σ := σ) hf hq hk d1
    (fun h => hne (Option.some_injective _ (hba.symm.trans h)))
  obtain ⟨w₁, c2, f2⟩ := exists_corner_change (M := M) (E := E) (σ := σ) hf hq hk d2
    (fun h => hne (Option.some_injective _ (hab.symm.trans h)))
  have hy₀ := hy a₀ u₀ b₀ w₀ hu₀ hw₀ ht
    ((isSideOf_iff hV (IsEdge.ne (T := V) eu1)).2 eu1)
    ((isSideOf_iff hV (IsEdge.ne (T := V) eu2)).2 eu2)
    ((isSideOf_iff hV (IsEdge.ne (T := V) ew1)).2 ew1)
    ((isSideOf_iff hV (IsEdge.ne (T := V) ew2)).2 ew2)
  refine IsArcCoefficient.of_square hV' (IsCorner.rotate c1) (IsCorner.rotate c2)
    (by rw [Function.update_of_ne hik]; exact ht) ?_
  rw [f1, M.coefficient_half_turn E (mark σ b₀) (mark σ w₁), f2,
    M.coefficient_half_turn E (mark σ a₀) (mark σ u₀), ← hy₀, ← hK, mul_assoc,
    mul_assoc y, ← Finset.prod_mul_distrib, ← hcdef]
  -- the corners of the square at the arc
  have hlab : ∀ (g : G) j, V.label s((g • c j).1, (g • c j).2.1) =
      V.label s((c j).1, (c j).2.1) := fun g j => V.label_smul_mk g _ _
  have hcor : ∀ j, IdealTriangulation.IsCorner V.label (c j).1 (c j).2.1 (c j).2.2 := by
    obtain ⟨h1, h2, h3, h4⟩ := hq.corners
    intro j
    fin_cases j
    exacts [h1, h2, h3, h4]
  have hJ : ∀ j, (V.label s((c j).1, (c j).2.1) = some (e i) ↔
      (∃ g : G, g • c j = (b₀, a₀, u₀)) ∨ ∃ g : G, g • c j = (a₀, b₀, w₀)) ∧
      ¬ ((∃ g : G, g • c j = (b₀, a₀, u₀)) ∧ ∃ g : G, g • c j = (a₀, b₀, w₀)) := by
    refine fun j => ⟨⟨fun h => ?_, ?_⟩, ?_⟩
    · obtain ⟨g, hg⟩ := V.exists_smul_eq _ _ _ h hab
      have hgc := (isCorner_smul_iff (fun g x y => V.label_smul_mk g x y) g).2 (hcor j)
      rw [Sym2.map_mk, Sym2.eq_iff] at hg
      rcases hg with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb] at hgc
        exact Or.inr ⟨g, Prod.ext ha (Prod.ext hb (IsCorner.unique V.not_crosses hgc d2))⟩
      · rw [ha, hb] at hgc
        exact Or.inl ⟨g, Prod.ext ha (Prod.ext hb (IsCorner.unique V.not_crosses hgc d1))⟩
    · rintro (⟨g, hg⟩ | ⟨g, hg⟩) <;> rw [← hlab g, hg]
      exacts [hba, hab]
    · rintro ⟨⟨g, hg⟩, g', hg'⟩
      have hh : (g' * g⁻¹) • ((b₀, a₀, u₀) : C × C × C) = (a₀, b₀, w₀) := by
        rw [← hg, mul_smul, inv_smul_smul, hg']
      simp only [Prod.smul_mk, Prod.mk.injEq] at hh
      exact (IsEdge.ne (T := V) d1.2.1).symm (eq_of_smul_eq_of_smul_eq hh.2.1 hh.1)
  rw [Finset.prod_congr rfl fun j _ => show _ =
      (if V.label s((c j).1, (c j).2.1) = some (e i) then sideFactor K j else 1) from by
    obtain ⟨h1, h2⟩ := hJ j
    by_cases hu' : ∃ g : G, g • c j = (b₀, a₀, u₀)
    · have hw' : ¬ ∃ g : G, g • c j = (a₀, b₀, w₀) := fun h => h2 ⟨hu', h⟩
      rw [if_pos hu', if_neg hw', if_pos (h1.2 (Or.inl hu')), one_mul]
    · by_cases hw' : ∃ g : G, g • c j = (a₀, b₀, w₀)
      · rw [if_neg hu', if_pos hw', if_pos (h1.2 (Or.inr hw')), mul_one]
      · rw [if_neg hu', if_neg hw', if_neg (fun h => (h1.1 h).elim hu' hw'), one_mul],
    Fin.prod_univ_four]
  -- the entry of the matrix
  obtain ⟨n, T₀, hT₀⟩ := V.exists_liesOver
  have hBki : B k i = ((if V.label s(q₁, r₁) = some (e i) then 1 else 0) +
      (if V.label s(s₁, p₁) = some (e i) then 1 else 0)) -
      ((if V.label s(p₁, q₁) = some (e i) then 1 else 0) +
      (if V.label s(r₁, s₁) = some (e i) then 1 else 0)) := by
    rw [isArcMatrix_unique hB ⟨V, n, T₀.side, e, hT₀, hV, rfl⟩, Matrix.submatrix_apply,
      Surface.signedCount_apply_eq_neg, hT₀.signedCount_square hf hq hk
        (hT₀.enclosingEdges_of_forall_not_isLoopAround hVι hab ht fun l hl o => ?_)]
    · ring
    · rw [hV.arcs_eq] at hl
      obtain ⟨l, rfl⟩ := hl
      exact hi l o
  obtain ⟨h1, h2, h3, h4⟩ := hq.corners
  obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hk
  have loopV : ∀ {v x y : C}, IdealTriangulation.IsCorner V.label v x y →
      V.label s(v, x) = some (e i) → V.label s(v, y) = some (e i) →
        Quotient.mk _ s(x, y) = (Y k).1 → False := fun hc e1 e2 hxy => by
    obtain ⟨l, -, a, -, hla, hl, ha⟩ := exists_isLoopAround_of_corner hVι hc (e1.trans e2.symm)
    obtain rfl : l = Y k := Subtype.ext (hl.symm.trans hxy)
    obtain rfl : a = Y i := Subtype.ext (ha.symm.trans (hV.label_eq_iff.1 e1))
    exact hi k _ hla
  obtain ⟨g1, g2, g3, g4⟩ := (hf.isLiftedSquare hq hk).corners
  have loopV' : ∀ {v x y : C}, IdealTriangulation.IsCorner V'.label v x y →
      V'.label s(v, x) = some (e i) → V'.label s(v, y) = some (e i) →
        Quotient.mk _ s(x, y) = x'.1 → False := fun hc e1 e2 hxy => by
    obtain ⟨l, -, a, -, hla, hl, ha⟩ :=
      exists_isLoopAround_of_corner (show V'.HasEnoughEdges from hVι) hc (e1.trans e2.symm)
    obtain rfl : l = x' := Subtype.ext (hl.symm.trans hxy)
    obtain rfl : a = Y i :=
      Subtype.ext (ha.symm.trans (by simpa [hik] using hV'.label_eq_iff.1 e1))
    exact hi' _ hla
  have hx' : Quotient.mk _ s(s₁, q₁) = x'.1 := by
    simpa using hV'.label_eq_iff.1 (hf.label_diagonal hq hk)
  have hx'' : Quotient.mk _ s(q₁, s₁) = x'.1 := by rwa [Sym2.eq_swap]
  have hkr : Quotient.mk _ s(p₁, r₁) = (Y k).1 := hV.label_eq_iff.1 hk
  have hkr' : Quotient.mk _ s(r₁, p₁) = (Y k).1 := by rwa [Sym2.eq_swap]
  have o1 := hf.label_eq_of_label_ne h1.2.1 n2
  have o2 := hf.label_eq_of_label_ne h2.2.1 n3
  have o3 := hf.label_eq_of_label_ne h3.2.1 n4
  have o4 := hf.label_eq_of_label_ne h4.2.1 n1
  have x12 : V.label s(p₁, q₁) = some (e i) → V.label s(q₁, r₁) ≠ some (e i) := fun e1 e2 =>
    loopV h2 e2 (by rwa [Sym2.eq_swap]) hkr'
  have x34 : V.label s(r₁, s₁) = some (e i) → V.label s(s₁, p₁) ≠ some (e i) := fun e1 e2 =>
    loopV h4 e2 (by rwa [Sym2.eq_swap]) hkr
  have x14 : V.label s(p₁, q₁) = some (e i) → V.label s(s₁, p₁) ≠ some (e i) := fun e1 e2 =>
    loopV' g4 (o1.trans e1) (by rw [Sym2.eq_swap]; exact o4.trans e2) hx''
  have x32 : V.label s(r₁, s₁) = some (e i) → V.label s(q₁, r₁) ≠ some (e i) := fun e1 e2 =>
    loopV' g2 (o3.trans e1) (by rw [Sym2.eq_swap]; exact o2.trans e2) hx'
  rw [hBki]
  exact congrArg (y * ·) (factor_eq K x12 x34 x14 x32)

end Cluster.Farey.CuspModel
