import Canon.CobordismSingularities.Collar.Proofs.ProductSimplex

/-!
# Products of doubles with links

The product of a double of a bordism, symmetric in its first `g` coordinates and framed over their
orthant, with a link, symmetric in its first `h` coordinates, is a double symmetric in the first
`g + h` coordinates.  Over their orthant it is framed, and the graph of this framing is the product
of the two graphs.

## Main results

* `CobordismSingularities.Collar.exists_linkProduct`: the product of a double and a link piece.
* `CobordismSingularities.Collar.toInf_image_sumSet`: the points of the product in `ℝ^∞`.
-/

open Bundle Function Set Filter Topology HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

section SumPoints

variable {d l r₁ r₂ B : ℕ} {ι L : ℕ → ℕ}

/-- The points of a sum in `ℝ^∞`: the sums of the pushed points, with the times of the first. -/
theorem toInf_image_sumSet (hι : Injective ι) (hL : Injective L) (hB : ∀ q, q < r₁ → ι q < B)
    (hB' : ∀ q, q < r₂ → L q < B) (M : Set (Total r₁ d l)) (P : Set (Total r₂ 0 0)) :
    Total.toInf '' sumSet ι L B M P =
      {z | ∃ a ∈ M, ∃ b ∈ P,
        z = (push ι (extendZero r₁ a.1) + push L (extendZero r₂ b.1), a.2)} := by
  have hN : ∀ q, q < r₁ → ι q < B + 1 := fun q hq ↦ (hB q hq).trans B.lt_succ_self
  have hN' : ∀ q, q < r₂ → L q < B + 1 := fun q hq ↦ (hB' q hq).trans B.lt_succ_self
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, Prod.ext (extendZero_place_add hι hL hN hN' _ _) rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, Prod.ext (extendZero_place_add hι hL hN hN' _ _) rfl⟩

end SumPoints

/-- A family symmetric in its first `h` coordinates contains the mirror of each of its points in
each of them, read in `ℝ^∞`; a coordinate beyond `r` is zero. -/
theorem IsSymmetric.exists_update {d l r : ℕ} {M : Set (Total r d l)} {h : ℕ}
    (hM : IsSymmetric M h) {x : Total r d l} (hx : x ∈ M) {q : ℕ} (hq : q < h) :
    ∃ y ∈ M, y.2 = x.2 ∧
      extendZero r y.1 = Function.update (extendZero r x.1) q (-(extendZero r x.1 q)) := by
  by_cases hr : q < r
  · refine ⟨_, hM x hx ⟨q, hr⟩ hq, rfl, funext fun i ↦ ?_⟩
    rcases eq_or_ne i q with rfl | hne
    · simp [extendZero, hr]
    · rw [Function.update_of_ne hne]
      simp only [extendZero]
      split_ifs with hi
      · exact Function.update_of_ne (fun e ↦ hne (congrArg Fin.val e)) _ _
      · rfl
  · refine ⟨x, hx, rfl, funext fun i ↦ ?_⟩
    rcases eq_or_ne i q with rfl | hne
    · simp [extendZero, hr]
    · rw [Function.update_of_ne hne]

variable {d m l r₁ r₂ g h e B N c : ℕ} {Z : Type} [TopologicalSpace Z] {X : Type}
  [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  {K : Fin d → ℕ}

/-- **The product of a double and a link piece.** The double `D` is symmetric in its first `g`
coordinates with framed part `GW` over their orthant; `ι` keeps these coordinates and `L` moves the
first `h` coordinates of the link behind them. -/
theorem exists_linkProduct (D : PBordSimplex r₁ (m + 1) d K l)
    {GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l)}
    (hDs : IsSymmetric D.M g) (hD : IsFramedPart D g GW) (P : LinkPiece F E r₂ h e m)
    {ι L : ℕ → ℕ} (hι : Injective ι) (hL : Injective L) (hd : Disjoint (range ι) (range L))
    (hιg : ∀ q, q < g → ι q = q) (hLh : ∀ q, q < h → L q = g + q)
    (hB : ∀ q, q < r₁ → ι q < B) (hB' : ∀ q, q < r₂ → L q < B)
    (hc : c + (m + 1) ≤ d) (hN : e + (m + 1) = N) :
    ∃ τ : PBordSimplex (B + 1) N d K l, τ.I = D.I ∧ τ.M = sumSet ι L B D.M P.toPBord.M ∧
      IsSymmetric τ.M (g + h) ∧ IsFramedPart τ (g + h) (linkProduct ι L c GW (P.graph c)) := by
  subst hN
  have hN : ∀ q, q < r₁ → ι q < B + 1 := fun q hq ↦ (hB q hq).trans B.lt_succ_self
  have hN' : ∀ q, q < r₂ → L q < B + 1 := fun q hq ↦ (hB' q hq).trans B.lt_succ_self
  let A := place ι r₁ (B + 1)
  let A' := place L r₂ (B + 1)
  let R := readBack ι r₁ (B + 1)
  let R' := readBack L r₂ (B + 1)
  have hRA : ∀ a b, R (A a + A' b) = a := readBack_add hι hd hN
  have hR'A : ∀ a b, R' (A a + A' b) = b := fun a b ↦
    (congrArg R' (add_comm _ _)).trans (readBack_add hL hd.symm hN' b a)
  have hext : ∀ a b, extendZero (B + 1) (A a + A' b) =
      push ι (extendZero r₁ a) + push L (extendZero r₂ b) := extendZero_place_add hι hL hN hN'
  have hatι : ∀ (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) (q : ℕ),
      extendZero (B + 1) (A a + A' b) (ι q) = extendZero r₁ a q := fun a b q ↦ by
    rw [hext, Pi.add_apply, push, push, hι.extend_apply, extend_apply' _ _ _ fun ⟨p, hp⟩ ↦
      Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨p, hp⟩, Pi.zero_apply, add_zero]
  have hatL : ∀ (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) (q : ℕ),
      extendZero (B + 1) (A a + A' b) (L q) = extendZero r₂ b q := fun a b q ↦ by
    rw [hext, Pi.add_apply, push, push, hL.extend_apply, extend_apply' _ _ _ fun ⟨p, hp⟩ ↦
      Set.disjoint_left.1 hd ⟨p, hp⟩ ⟨q, rfl⟩, Pi.zero_apply, zero_add]
  have hidx : ∀ q, q < g + h → (∃ q' < g, ι q' = q) ∨ ∃ q' < h, L q' = q := fun q hq ↦ by
    rcases lt_or_ge q g with hqg | hqg
    · exact Or.inl ⟨q, hqg, hιg q hqg⟩
    · exact Or.inr ⟨q - g, by omega, by rw [hLh _ (by omega)]; omega⟩
  -- the orthant of the sum is the product of the orthants
  have horth : ∀ (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ),
      (∀ p : Fin (B + 1), (p : ℕ) < g + h → 0 ≤ (A a + A' b) p) ↔
        (∀ p : Fin r₁, (p : ℕ) < g → 0 ≤ a p) ∧ ∀ p : Fin r₂, (p : ℕ) < h → 0 ≤ b p := by
    intro a b
    constructor
    · intro H
      refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · have h1 := H ⟨ι p, hN p p.2⟩ (lt_of_eq_of_lt (hιg p hp) (by omega))
        have h2 := hatι a b p
        simp only [extendZero, dif_pos (hN p p.2), dif_pos p.2] at h2
        exact h2 ▸ h1
      · have h1 := H ⟨L p, hN' p p.2⟩ (lt_of_eq_of_lt (hLh p hp) (by omega))
        have h2 := hatL a b p
        simp only [extendZero, dif_pos (hN' p p.2), dif_pos p.2] at h2
        exact h2 ▸ h1
    · rintro ⟨ha, hb⟩ p hp
      have h0 : (A a + A' b) p = extendZero (B + 1) (A a + A' b) p := by simp [extendZero, p.2]
      rw [h0]
      rcases hidx p hp with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
      · rw [← hqp, hatι, extendZero]
        split_ifs with hr
        · exact ha ⟨q, hr⟩ hq
        · rfl
      · rw [← hqp, hatL, extendZero]
        split_ifs with hr
        · exact hb ⟨q, hr⟩ hq
        · rfl
  obtain ⟨τ, hτI, hτM, hvert⟩ :=
    exists_pBordSimplex_sum D P.toPBord P.isCompact hι hL hd hB hB'
  refine ⟨τ, hτI, hτM, ?_, ?_⟩
  -- symmetry
  · intro x hx p hp
    rw [hτM] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have hup : ∀ v : Fin (B + 1) → ℝ, ∀ t, extendZero (B + 1) (Function.update v p t) =
        Function.update (extendZero (B + 1) v) p t := fun v t ↦ funext fun i ↦ by
      rcases eq_or_ne i (p : ℕ) with rfl | hne
      · simp [extendZero, p.2]
      · rw [Function.update_of_ne hne]
        simp only [extendZero]
        split_ifs
        · exact Function.update_of_ne (fun e ↦ hne (congrArg Fin.val e)) _ _
        · rfl
    have hval : (A a.1 + A' b.1) p = extendZero (B + 1) (A a.1 + A' b.1) p := by
      simp [extendZero, p.2]
    rcases hidx p hp with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
    · obtain ⟨a', ha', ha2, ha1⟩ := hDs.exists_update ha hq
      refine ⟨a', ha', b, hb, Prod.ext (extendZero_injective _ ?_) ha2.symm⟩
      show extendZero (B + 1) (Function.update (A a.1 + A' b.1) p (-((A a.1 + A' b.1) p))) =
        extendZero (B + 1) (A a'.1 + A' b.1)
      rw [hup, hval, hext a'.1, ha1, ← hqp, hatι, push_update hι, hext]
      funext i
      rcases eq_or_ne i (ι q) with rfl | hne
      · rw [Function.update_self, Pi.add_apply, Function.update_self]
        rw [push, extend_apply' _ _ _ fun ⟨p', hp'⟩ ↦
          Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨p', hp'⟩, Pi.zero_apply, add_zero]
      · rw [Function.update_of_ne hne, Pi.add_apply, Pi.add_apply, Function.update_of_ne hne]
    · obtain ⟨b', hb', -, hb1⟩ := P.isSymmetric.exists_update hb hq
      refine ⟨a, ha, b', hb', Prod.ext (extendZero_injective _ ?_) rfl⟩
      show extendZero (B + 1) (Function.update (A a.1 + A' b.1) p (-((A a.1 + A' b.1) p))) =
        extendZero (B + 1) (A a.1 + A' b'.1)
      rw [hup, hval, hext a.1 b'.1, hb1, ← hqp, hatL, push_update hL, hext]
      funext i
      rcases eq_or_ne i (L q) with rfl | hne
      · rw [Function.update_self, Pi.add_apply, Function.update_self]
        rw [push, extend_apply' _ _ _ fun ⟨p', hp'⟩ ↦
          Set.disjoint_left.1 hd ⟨p', hp'⟩ ⟨q, rfl⟩, Pi.zero_apply, zero_add]
      · rw [Function.update_of_ne hne, Pi.add_apply, Pi.add_apply, Function.update_of_ne hne]
  -- the framing
  obtain ⟨ΦW, hΦW, hΦWequiv, hGW⟩ := hD
  have hfac : ∀ {x}, x ∈ τ.M → ((R x.1, x.2) : Total r₁ d l) ∈ D.M ∧
      ((R' x.1, Fin.elim0, ExtSimplex.vertex 0) : Total r₂ 0 0) ∈ P.toPBord.M ∧
        x = (A (R x.1) + A' (R' x.1), x.2) := by
    intro x hx
    rw [hτM] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨by simpa only [hRA, A, A'] using ha, ?_, ?_⟩
    · rwa [total_ext_zero (a := (R' (A a.1 + A' b.1), Fin.elim0, ExtSimplex.vertex 0)) (b := b)
        (hR'A _ _)]
    · rw [hRA, hR'A]
  let xW : τ.M → Total r₁ d l := fun x ↦ (R x.1.1, x.1.2)
  let xE : τ.M → Total r₂ 0 0 := fun x ↦ (R' x.1.1, Fin.elim0, ExtSimplex.vertex 0)
  have hvx : ∀ (x : τ.M) (v), v ∈ verticalSpace τ.M x.1 ↔
      ∃ vW ∈ verticalSpace D.M (xW x), ∃ vE ∈ verticalSpace P.toPBord.M (xE x),
        v = (A vW.1 + A' vE.1, vW.2) := fun x v ↦ by
    rw [(hfac x.2).2.2]
    exact hvert _ (hfac x.2).1 _ (hfac x.2).2.1 v
  have hv₁ : ∀ {x : τ.M} {v}, v ∈ verticalSpace τ.M x.1 →
      ((R v.1, v.2) : (Fin r₁ → ℝ) × (Fin d → ℝ)) ∈ verticalSpace D.M (xW x) ∧
        ((R' v.1, Fin.elim0) : (Fin r₂ → ℝ) × (Fin 0 → ℝ)) ∈
          verticalSpace P.toPBord.M (xE x) := fun {x v} hv ↦ by
    obtain ⟨vW, hW, vE, hE, rfl⟩ := (hvx x v).1 hv
    rw [hRA, hR'A, Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) vE.2]
    exact ⟨hW, hE⟩
  have horth' : ∀ {x : τ.M}, (∀ p : Fin (B + 1), (p : ℕ) < g + h → 0 ≤ x.1.1 p) →
      (∀ p : Fin r₁, (p : ℕ) < g → 0 ≤ (xW x).1 p) ∧
        ∀ p : Fin r₂, (p : ℕ) < h → 0 ≤ (xE x).1 p := fun {x} hx ↦ by
    rw [congrArg Prod.fst (hfac x.2).2.2] at hx
    exact (horth _ _).1 hx
  let fE : orthantBundle τ.M (g + h) → orthantBundle P.toPBord.M h := fun q ↦
    ⟨((R' q.1.1.1, Fin.elim0, ExtSimplex.vertex 0), (R' q.1.2.1, Fin.elim0)),
      ⟨(hfac q.2.1.1).2.1, (hv₁ (x := ⟨q.1.1, q.2.1.1⟩) q.2.1.2).2⟩,
      (horth' (x := ⟨q.1.1, q.2.1.1⟩) q.2.2).2⟩
  let fW : orthantBundle τ.M (g + h) → orthantBundle D.M g := fun q ↦
    ⟨((R q.1.1.1, q.1.1.2), (R q.1.2.1, q.1.2.2)),
      ⟨(hfac q.2.1.1).1, (hv₁ (x := ⟨q.1.1, q.2.1.1⟩) q.2.1.2).1⟩,
      (horth' (x := ⟨q.1.1, q.2.1.1⟩) q.2.2).1⟩
  let uW : orthantBundle τ.M (g + h) → EuclideanSpace ℝ (Fin (m + 1)) := fun q ↦
    (TotalSpace.toProd Z (EuclideanSpace ℝ (Fin (m + 1))) (ΦW (fW q))).2
  refine ⟨fun q ↦ P.total (fE q) (uW q), ?_, ?_, ?_⟩
  · have hRc : Continuous R := continuous_readBack _ _ _
    have hR'c : Continuous R' := continuous_readBack _ _ _
    have hfE : Continuous fE :=
      Continuous.subtype_mk (((hR'c.comp (continuous_fst.comp (continuous_fst.comp
        continuous_subtype_val))).prodMk continuous_const).prodMk
        ((hR'c.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          continuous_const)) _
    have hfW : Continuous fW :=
      Continuous.subtype_mk (((hRc.comp (continuous_fst.comp (continuous_fst.comp
        continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_fst.comp
          continuous_subtype_val))).prodMk
        ((hRc.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _
    have hu : Continuous uW :=
      continuous_snd.comp ((Bundle.Trivial.isInducing_toProd Z
        (EuclideanSpace ℝ (Fin (m + 1)))).continuous.comp (hΦW.comp hfW))
    exact P.continuous_total.comp (hfE.prodMk hu)
  · intro x hx hxo
    let x' : τ.M := ⟨x, hx⟩
    obtain ⟨a, f, hf⟩ := P.exists_equiv (xE x') (hfac hx).2.1 (horth' (x := x') hxo).2
    obtain ⟨z, fw, hfw⟩ := hΦWequiv (xW x') (hfac hx).1 (horth' (x := x') hxo).1
    let fw' : verticalSpace D.M (xW x') ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := fw
    let Θ : verticalSpace τ.M x ≃ₗ[ℝ]
        verticalSpace P.toPBord.M (xE x') × verticalSpace D.M (xW x') :=
      { toFun := fun v ↦ (⟨(R' v.1.1, Fin.elim0), (hv₁ (x := x') v.2).2⟩,
          ⟨(R v.1.1, v.1.2), (hv₁ (x := x') v.2).1⟩)
        map_add' := fun v w ↦ Prod.ext
          (Subtype.ext (Prod.ext (readBack_map_add _ _ _ _ _) (Subsingleton.elim _ _)))
          (Subtype.ext (Prod.ext (readBack_map_add _ _ _ _ _) rfl))
        map_smul' := fun s v ↦ Prod.ext
          (Subtype.ext (Prod.ext (readBack_map_smul _ _ _ _ _) (Subsingleton.elim _ _)))
          (Subtype.ext (Prod.ext (readBack_map_smul _ _ _ _ _) rfl))
        invFun := fun w ↦ ⟨(A w.2.1.1 + A' w.1.1.1, w.2.1.2),
          (hvx x' _).2 ⟨w.2.1, w.2.2, w.1.1, w.1.2, rfl⟩⟩
        left_inv := fun v ↦ by
          obtain ⟨vW, hW, vE, hE, hv⟩ := (hvx x' v.1).1 v.2
          refine Subtype.ext ?_
          change (A (R v.1.1) + A' (R' v.1.1), v.1.2) = v.1
          rw [hv, hRA, hR'A]
        right_inv := fun w ↦ Prod.ext
          (Subtype.ext (Prod.ext (hR'A _ _) (Subsingleton.elim _ _)))
          (Subtype.ext (Prod.ext (hRA _ _) rfl)) }
    refine ⟨a, (Θ.trans ((LinearEquiv.refl ℝ _).prodCongr fw')).trans f, fun q hq ↦ ?_⟩
    subst hq
    have h1 : uW q = fw' ⟨(R q.1.2.1, q.1.2.2), (hv₁ (x := ⟨q.1.1, q.2.1.1⟩) q.2.1.2).1⟩ := by
      change (TotalSpace.toProd Z (EuclideanSpace ℝ (Fin (m + 1))) (ΦW (fW q))).2 = _
      rw [hfw (fW q) rfl]
      rfl
    show P.total (fE q) (uW q) = _
    rw [hf (fE q) rfl, h1]
    rfl
  · subst hGW
    ext z
    constructor
    · rintro ⟨zW, ⟨qW, rfl⟩, zE, ⟨qE, u, hEx, hEv, hEt, hEval⟩, hz1, hz2, hu, hz3⟩
      have huW : u = (ΦW qW).snd := slots_injective hc (hEt.symm.trans hu)
      have hx₀ : ((A qW.1.1.1 + A' qE.1.1.1, qW.1.1.2) : Total (B + 1) d l) ∈ τ.M := by
        rw [hτM]
        exact ⟨qW.1.1, qW.2.1.1, qE.1.1, qE.2.1.1, rfl⟩
      let q : orthantBundle τ.M (g + h) :=
        ⟨((A qW.1.1.1 + A' qE.1.1.1, qW.1.1.2), (A qW.1.2.1 + A' qE.1.2.1, qW.1.2.2)),
          ⟨hx₀, (hvert _ qW.2.1.1 _ qE.2.1.1 _).2
            ⟨qW.1.2, qW.2.1.2, qE.1.2, qE.2.1.2, rfl⟩⟩,
          (horth _ _).2 ⟨qW.2.2, qE.2.2⟩⟩
      have h1 : fE q = qE := Subtype.ext (Prod.ext (total_ext_zero (hR'A _ _))
        (Prod.ext (hR'A _ _) (Subsingleton.elim _ _)))
      have h2 : fW q = qW := Subtype.ext (Prod.ext (Prod.ext (hRA _ _) rfl)
        (Prod.ext (hRA _ _) rfl))
      refine ⟨q, Prod.ext (Prod.ext ?_ ?_) ?_⟩
      · rw [hz1, hEx]
        exact Prod.ext (hext _ _) rfl
      · rw [hz2, hEv]
        exact Prod.ext (hext _ _) rfl
      · rw [hz3, hEval, huW]
        change P.total (fE q) (uW q) = _
        simp only [uW, h1, h2]
        rfl
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨fW q, rfl⟩,
        (((extendZero r₂ (fE q).1.1.1, (0 : Fin d → ℝ), ExtSimplex.vertex 0),
          (extendZero r₂ (fE q).1.2.1, slots c (uW q))), P.total (fE q) (uW q)),
        ⟨fE q, _, rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
      · change (extendZero (B + 1) q.1.1.1, q.1.1.2) =
          (push ι (extendZero r₁ (R q.1.1.1)) + push L (extendZero r₂ (R' q.1.1.1)), q.1.1.2)
        rw [← hext]
        exact Prod.ext (congrArg (fun p ↦ extendZero (B + 1) p.1) (hfac q.2.1.1).2.2) rfl
      · obtain ⟨vW, hW, vE, hE, hvv⟩ := (hvx ⟨q.1.1, q.2.1.1⟩ _).1 q.2.1.2
        change (extendZero (B + 1) q.1.2.1, q.1.2.2) =
          (push ι (extendZero r₁ (R q.1.2.1)) + push L (extendZero r₂ (R' q.1.2.1)), q.1.2.2)
        rw [hvv, hRA, hR'A, hext]

end CobordismSingularities.Collar
