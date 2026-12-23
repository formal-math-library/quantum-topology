/-
The modified integral of a tree of meridians as a wheeled symmetrisation.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainClosure
import Canon.Lemmas.Aarhus.ForestPairing
import Canon.Lemmas.Aarhus.TreeMatrix

/-!
# Trees close like wheeled symmetrisations

In a tree of meridians every component but the first is a meridian of an earlier one. By
induction along the tree the series of the tree closes like `exp (Λ/2)` times the product of
`Ω_v ^ (2 - deg v)` over the vertices `v`.

## Main definitions and results

* `Aarhus.treeSeries`: the series of a tree.
* `Aarhus.openTreeSeries`: `exp (Λ/2)` times two wheels elements at every vertex and an inverse
  at both ends of every edge.
* `Aarhus.connSum_of_mul_eq_one`: the rule for the inverse of a factor on a strand.
* `Aarhus.closesLikeSeries_tree`: the induction.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Jacobi.TangleSpace Kontsevich

variable {m : ℕ}

/-- The series of open diagrams at one colour, wheeled and symmetrised onto a strand. -/
abbrev onStrand (i : Fin m)
    (b : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))) (e : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  placeAt ℂ _ i rfl (lineSymmetrization ℂ (wheelingMap ℂ () (Or.inl rfl)
    (GradedCompletion.component _ e b)))

/-- Products go to sums of products. -/
theorem onStrand_mul (i : Fin m)
    (b c : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)))
    (e : ℕ) :
    onStrand i (b * c) e =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal e, onStrand i b q.1 * onStrand i c q.2 := by
  simp only [onStrand, GradedCompletion.component_mul, map_sum,
    lineSymmetrization_wheelingMap_mul]
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s = SiteKind.interval ∨
      (fun _ : Fin m => SiteKind.interval) s = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  exact Finset.sum_congr rfl fun q _ => placeAt_mul _ _ _ _ _ _

/-- The unit goes to the unit. -/
theorem onStrand_one (i : Fin m) (e : ℕ) :
    onStrand i 1 e = if e = 0 then 1 else 0 := by
  rw [onStrand, GradedCompletion.component_one]
  split_ifs with h
  · rw [wheelingMap_one, lineSymmetrization_one, placeAt_one_eq]
  · rw [map_zero, map_zero, map_zero]

/-- **The rule for an inverse**: if a factor on a strand is a series at one colour, its inverse
is the inverse series. -/
theorem connSum_of_mul_eq_one (i : Fin m) {x x' : ChordDiagram.Space.Completed ℂ 1}
    {b b' : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hx : ∀ (e : ℕ) (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)),
      TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1)) y = onStrand i b e * y)
    (h0 : GradedCompletion.component _ 0 b = 1) (h : x * x' = 1) (hb : b * b' = 1) (e : ℕ)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (ofChordSpace ℂ (x' e : ChordDiagram.Space ℂ 1)) y = onStrand i b' e * y := by
  set op := fun z : ChordDiagram.Space ℂ 1 =>
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) (ofChordSpace ℂ z)
    with hop
  have hone : ∀ y, op 1 y = y := fun y => by
    rw [hop]
    simp only [ofChordSpace_one]
    exact connSum_empty_left ℂ _ _ _ _
  induction e using Nat.strong_induction_on generalizing y with
  | _ e ih =>
    have hA : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal e,
        op (x q.1) (op (x' q.2) y) = if e = 0 then y else 0 := by
      have hxx : ((x * x') e : ChordDiagram.Space ℂ 1) =
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal e,
            (x q.1 : ChordDiagram.Space ℂ 1) * (x' q.2 : ChordDiagram.Space ℂ 1) := by
        rw [ChordDiagram.Space.Completed.mul_eq_connectedSum,
          ChordDiagram.Space.Completed.connectedSum_apply]
        exact Finset.sum_congr rfl fun q _ => (ChordDiagram.Space.mul_eq_connectedSum _ _).symm
      have e1 : op ((x * x') e) y = if e = 0 then y else 0 := by
        rw [h, ChordDiagram.Space.Completed.one_apply]
        split_ifs
        · exact hone y
        · simp [hop]
      rw [← e1, hxx]
      simp only [hop, map_sum, LinearMap.sum_apply, ofChordSpace_mul]
      exact Finset.sum_congr rfl fun q _ => (connSum_connSum ℂ _ i (Or.inl rfl) _ _ _).symm
    have hB : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal e,
        onStrand i b q.1 * (onStrand i b' q.2 * y) = if e = 0 then y else 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul, ← onStrand_mul, hb, onStrand_one]
      split_ifs <;> simp
    have hsum := hA.trans hB.symm
    have hmem : ((0, e) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal e :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.zero_add e)
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
      Finset.sum_congr rfl fun q hq => ?_, add_left_inj] at hsum
    · simp only [hop] at hsum
      rw [hx] at hsum
      have h1 : onStrand i b 0 = 1 := by
        rw [onStrand, h0, wheelingMap_one, lineSymmetrization_one, placeAt_one_eq]
      rwa [h1, one_mul, one_mul] at hsum
    · obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
      have hlt : q.2 < e := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
        rcases Nat.eq_zero_or_pos q.1 with h0' | h0'
        · exact absurd (Prod.ext h0' (by omega)) hne
        · omega
      simp only [hop]
      rw [ih q.2 hlt y, hx]

/-- The series `ν⁻¹` on a strand is the inverse of the wheels element. -/
theorem connSum_inverse_finalFramedIntegral_hump (i : Fin m) (e : ℕ)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ
          ((Ring.inverse (finalFramedIntegral hump 0)) e : ChordDiagram.Space ℂ 1)) y =
      onStrand i (Ring.inverse (wheelsElement ℂ)) e * y :=
  connSum_of_mul_eq_one i (fun e y => connSum_finalFramedIntegral_hump i y e)
    (Jacobi.component_zero_wheelsElement ℂ)
    (Ring.mul_inverse_cancel _ isUnit_finalFramedIntegral_hump)
    (Ring.mul_inverse_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _
      (Jacobi.component_zero_wheelsElement ℂ))) e y

/-! ### Trees -/

/-- The series of a tree with framings `a` on a knot: every vertex but the first grafts `H` at
its parent, and every vertex joins the exponential of its framing. -/
def treeSeries (H : ChordDiagram.Space.Completed ℂ 2) :
    {N : ℕ} → ((j : Fin N) → Fin (j.val + 1)) → (Fin (N + 1) → ℤ) →
      ChordDiagram.Space.Completed ℂ 1 → ChordDiagram.Space.Completed ℂ (N + 1)
  | 0, _, a, x => ChordDiagram.Space.Completed.connectedSum 0
      (framedIntegral.expTheta ((a 0 : ℂ) / 2)) x
  | N + 1, par, a, x => ChordDiagram.Space.Completed.connectedSum (Fin.last (N + 1))
      (framedIntegral.expTheta ((a (Fin.last (N + 1)) : ℂ) / 2))
      (ChordDiagram.Space.Completed.graft (lastParent par) H
        (treeSeries H (initTree par) (Fin.init a) x))

variable {N : ℕ}

/-- The matrix of a tree over the complex numbers. -/
abbrev complexTree (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    Matrix (Colour (N + 1)) (Colour (N + 1)) ℂ :=
  (treeMatrix par a).map (Int.cast : ℤ → ℂ)

/-- Every colour twice. -/
def treePos (N : ℕ) : List (Colour (N + 1)) :=
  List.finRange (N + 1) ++ List.finRange (N + 1)

/-- Both ends of every edge. -/
def treeNeg (par : (j : Fin N) → Fin (j.val + 1)) : List (Colour (N + 1)) :=
  (List.finRange N).map Fin.succ ++ (List.finRange N).map (parentOf par)

/-- The series `exp (Λ/2) ∏ Ω_v ^ (2 - deg v)` of a tree. -/
def openTreeSeries (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (N + 1))) :=
  quadraticExp (complexTree par a) * signedWheels (treePos N) (treeNeg par)

/-- The matrix of a tree, one vertex larger. -/
theorem complexTree_succ (par : (j : Fin (N + 1)) → Fin (j.val + 1)) (a : Fin (N + 2) → ℤ) :
    complexTree par a =
      Matrix.single (Fin.last (N + 1)) (Fin.last (N + 1)) (a (Fin.last (N + 1)) : ℂ) +
        (Matrix.single (lastParent par).castSucc (lastParent par).castSucc (-1) +
          (Matrix.single (Fin.last (N + 1)) (Fin.last (N + 1)) (-1) +
            (∑ x, ∑ y, Matrix.single (![(lastParent par).castSucc, Fin.last (N + 1)] x)
                (![(lastParent par).castSucc, Fin.last (N + 1)] y)
                ((!![1, 1; 1, 1] : Matrix (Colour 2) (Colour 2) ℂ) x y) +
              ∑ x, ∑ y, Matrix.single x.castSucc y.castSucc
                (complexTree (initTree par) (Fin.init a) x y)))) := by
  set w := lastParent par
  have hsym : ∀ u v, complexTree par a u v = complexTree par a v u := fun u v =>
    congrArg (Int.cast : ℤ → ℂ) ((treeMatrix_isSymm par a).apply v u)
  have hrow : ∀ v : Fin (N + 1), complexTree par a (Fin.last (N + 1)) v.castSucc =
      if v = w then 1 else 0 := fun v => by
    change ((treeMatrix par a (Fin.last (N + 1)) v.castSucc : ℤ) : ℂ) = _
    rw [treeMatrix_last_castSucc]
    split_ifs <;> simp
  ext u v
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_two]
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last =>
      simp [treeMatrix_apply_self, (Fin.castSucc_lt_last w).ne, Fin.castSucc_ne_last]
    | cast v =>
      rw [hrow]
      by_cases hv : v = w <;> simp [hv, eq_comm, Fin.castSucc_ne_last]
  | cast u =>
    induction v using Fin.lastCases with
    | last =>
      rw [hsym, hrow]
      by_cases hu : u = w <;> simp [hu, eq_comm, Fin.castSucc_ne_last]
    | cast v =>
      rw [show complexTree par a u.castSucc v.castSucc = complexTree (initTree par) (Fin.init a) u v
        from congrArg (Int.cast : ℤ → ℂ) (treeMatrix_castSucc_castSucc par a u v)]
      by_cases hu : u = w <;> by_cases hv : v = w <;>
        simp [hu, hv, eq_comm, Fin.castSucc_ne_last, Finset.sum_ite_eq, ite_and]

/-- The wheels factors of a tree, one vertex larger. -/
theorem signedWheels_tree_succ (par : (j : Fin (N + 1)) → Fin (j.val + 1)) :
    signedWheels (treePos (N + 1)) (treeNeg par) =
      wheelsColour ℂ (Fin.last (N + 1)) * (invWheelsColour ℂ (lastParent par).castSucc *
        signedWheels ((treePos N).map Fin.castSucc) ((treeNeg (initTree par)).map Fin.castSucc)) := by
  set w := (lastParent par).castSucc
  set k := Fin.last (N + 1)
  have hpos : (treePos (N + 1)).Perm (k :: k :: (treePos N).map Fin.castSucc) := by
    simp only [treePos, List.finRange_succ_last (n := N + 1), List.map_append]
    rw [List.perm_iff_count]
    intro c
    simp [List.count_cons, k]
    omega
  have hneg : (treeNeg par).Perm (k :: w :: (treeNeg (initTree par)).map Fin.castSucc) := by
    simp only [treeNeg, List.finRange_succ_last (n := N), List.map_append, List.map_map,
      List.map_cons, List.map_nil, Fin.succ_last, parentOf_last,
      show Fin.succ ∘ Fin.castSucc = Fin.castSucc ∘ (Fin.succ : Fin N → Fin (N + 1)) from
        funext Fin.succ_castSucc,
      show parentOf par ∘ Fin.castSucc = Fin.castSucc ∘ parentOf (initTree par) from rfl]
    rw [List.perm_iff_count]
    intro c
    simp [List.count_cons, w, k]
    omega
  have hprod : ∀ {l l' : List (Colour (N + 2))}
      (f : Colour (N + 2) → GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (N + 2)))),
      l.Perm l' → (l.map f).prod = (l'.map f).prod := fun f h =>
    (h.map f).prod_eq' (List.pairwise_of_forall fun _ _ => commute_coloured _ _)
  rw [signedWheels, hprod _ hpos, hprod _ hneg, signedWheels]
  simp only [List.map_cons, List.prod_cons]
  set P := ((((treePos N).map Fin.castSucc)).map (wheelsColour ℂ)).prod
  set Q := ((((treeNeg (initTree par)).map Fin.castSucc)).map (invWheelsColour ℂ)).prod
  calc wheelsColour ℂ k * (wheelsColour ℂ k * P) * (invWheelsColour ℂ k * (invWheelsColour ℂ w * Q))
      = wheelsColour ℂ k * (wheelsColour ℂ k * invWheelsColour ℂ k *
          (invWheelsColour ℂ w * (P * Q))) := by
        simp only [mul_assoc]
        rw [(commute_coloured P (invWheelsColour ℂ k * (invWheelsColour ℂ w * Q))).eq]
        simp only [mul_assoc]
        rw [(commute_coloured Q P).eq]
    _ = _ := by rw [wheelsColour_mul_invWheelsColour, one_mul]

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)

include hH in
/-- **The series of a tree closes like `exp (Λ/2) ∏ Ω_v ^ (2 - deg v)`.** -/
theorem closesLikeSeries_tree (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    ClosesLikeSeries (openTreeSeries par a)
      ((List.finRange (N + 1)).foldr
        (fun i x => ChordDiagram.Space.Completed.connectedSum i (finalFramedIntegral hump 0) x)
        (treeSeries (ChordDiagram.Space.Completed.connectedSum 0
          (Ring.inverse (finalFramedIntegral hump 0)) H₀) par a (finalFramedIntegral hump 0))) := by
  set ν := finalFramedIntegral hump 0 with hν
  induction N with
  | zero =>
    have h1 := (closesLikeSeries_one.connectedSum 0
      (b := wheelsElement ℂ) (x := ν) fun e y => connSum_finalFramedIntegral_hump 0 y e)
    have h2 := h1.connectedSum 0 (b := strutExp ((a 0 : ℂ) / 2))
      (x := framedIntegral.expTheta ((a 0 : ℂ) / 2)) fun e y => connSum_expTheta 0 y _ e
    have h3 := h2.connectedSum 0 (b := wheelsElement ℂ) (x := ν)
      fun e y => connSum_finalFramedIntegral_hump 0 y e
    rw [mul_one, map_atColour_wheelsElement, map_atColour_strutExp,
      ← ChordDiagram.Space.Completed.mul_eq_connectedSum ν 1, mul_one] at h3
    convert h3 using 1
    · rw [openTreeSeries, signedWheels]
      simp only [treePos, treeNeg, List.finRange_succ, List.finRange_zero, List.map_nil,
        List.nil_append, List.cons_append, List.map_cons, List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc (wheelsColour ℂ (0 : Colour 1)) (quadraticExp _),
        (commute_coloured (wheelsColour ℂ (0 : Colour 1)) (quadraticExp _)).eq, mul_assoc]
      congr 2
      ext u v
      fin_cases u
      fin_cases v
      simp [treeMatrix]
      ring
    · simp [List.finRange_succ, treeSeries]
  | succ N ih =>
    set k' := Fin.last (N + 1)
    set w := lastParent par with hw
    have hT : ∀ d, (wheeledSymmetrization ℂ 2 (GradedCompletion.component _ d
        (quadraticExp (!![1, 1; 1, 1] : Matrix (Colour 2) (Colour 2) ℂ))),
        (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
          (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
            ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 := fun d =>
      doubledColours_halfStrutPower d ▸ hH d
    have h1 := (ih (initTree par) (Fin.init a)).graft w hT
    have h2 := h1.connectedSum k' (b := strutExp (-1 / 2))
      (x := framedIntegral.expTheta (-1 / 2)) fun e y => connSum_expTheta k' y _ e
    have h3 := h2.connectedSum w.castSucc (b := strutExp (-1 / 2))
      (x := framedIntegral.expTheta (-1 / 2)) fun e y => connSum_expTheta w.castSucc y _ e
    have h4 := h3.connectedSum k' (b := strutExp ((a k' : ℂ) / 2))
      (x := framedIntegral.expTheta ((a k' : ℂ) / 2)) fun e y => connSum_expTheta k' y _ e
    have hzero : (-1 / 2 : ℂ) + 1 / 2 = 0 := by ring
    rw [ChordDiagram.Space.Completed.connectedSum_last_graft,
      ChordDiagram.Space.Completed.connectedSum_castSucc_self_graft,
      ChordDiagram.Space.Completed.connectedSum_connectedSum_comm (1 : Fin 2) 0,
      ← ChordDiagram.Space.Completed.connectedSum_mul,
      ← framedIntegral.expTheta_add, hzero, framedIntegral.expTheta_zero,
      ChordDiagram.Space.Completed.connectedSum_one,
      ← ChordDiagram.Space.Completed.connectedSum_mul, ← framedIntegral.expTheta_add, hzero,
      framedIntegral.expTheta_zero, ChordDiagram.Space.Completed.connectedSum_one] at h4
    have h5 := h4.connectedSum w.castSucc (b := Ring.inverse (wheelsElement ℂ))
      (x := Ring.inverse ν) fun e y => connSum_inverse_finalFramedIntegral_hump w.castSucc e y
    have h6 := h5.connectedSum k' (b := wheelsElement ℂ) (x := ν)
      fun e y => connSum_finalFramedIntegral_hump k' y e
    rw [openTreeSeries, map_mul, map_recolourHom_quadraticExp, map_recolourHom_quadraticExp,
      map_recolourHom_signedWheels, map_atColour_strutExp, map_atColour_strutExp,
      map_atColour_strutExp, map_atColour_wheelsElement, map_atColour_inverse_wheelsElement,
      show (2 : ℂ) * (-1 / 2) = -1 by ring,
      show (2 : ℂ) * ((a k' : ℂ) / 2) = (a k' : ℂ) by ring] at h6
    simp only [← mul_assoc (quadraticExp _) (quadraticExp _), ← quadraticExp_add,
      hw] at h6
    convert h6 using 1
    · rw [openTreeSeries, signedWheels_tree_succ, (commute_coloured (quadraticExp _) _).eq]
      simp only [mul_assoc]
      rw [(commute_coloured _ (quadraticExp (complexTree par a))).eq, complexTree_succ par a]
    · rw [ChordDiagram.Space.Completed.foldr_connectedSum_perm (fun _ => ν)
        (List.Perm.of_eq (List.finRange_succ_last (n := N + 1))),
        List.foldr_append, List.foldr_cons, List.foldr_nil, treeSeries,
        ChordDiagram.Space.Completed.foldr_connectedSum_comm,
        ChordDiagram.Space.Completed.foldr_connectedSum_comm, foldr_connectedSum_graft,
        ← ChordDiagram.Space.Completed.connectedSum_castSucc_self_graft,
        ChordDiagram.Space.Completed.connectedSum_connectedSum_comm k' w.castSucc]

include hH in
/-- **A link with the series of a tree closes like the tree.** -/
theorem jMap_modifiedIntegral_of_treeSeries (par : (j : Fin N) → Fin (j.val + 1))
    (a : Fin (N + 1) → ℤ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1))
    (hL : framedLinkIntegral L =
      treeSeries (ChordDiagram.Space.Completed.connectedSum 0
        (Ring.inverse (finalFramedIntegral hump 0)) H₀) par a (finalFramedIntegral hump 0))
    (δ : ℂ) (n d : ℕ) :
    LMO.jMap ℂ (fun _ : Fin (N + 1) => SiteKind.interval) δ n (fun _ => Or.inl rfl)
        (wheeledSymmetrization ℂ (N + 1) (GradedCompletion.component _ d (openTreeSeries par a))) =
      LMO.iota.withLoop ℂ δ n (N + 1) (LMO.modifiedIntegral L d) := by
  have hν : LMO.modifiedIntegral.nu = finalFramedIntegral hump 0 := by
    rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed]
    rfl
  rw [(closesLikeSeries_tree hH par a).jMap_eq δ n d, LMO.modifiedIntegral, hL, hν]

end Aarhus

end
