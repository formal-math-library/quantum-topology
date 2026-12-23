/-
Polygons that deletions of vertices contract in an open set.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun
import Canon.Lemmas.BranchedCover.AxisComplement
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Knot.CurveLoop

/-!
# Contractible polygons

A closed polygon may lose a vertex by a homotopy in any set that contains the triangle at that
vertex; the polygon may meet itself on the way.  So a list of deletions down to one vertex, each
triangle passing a test, shows that the components of the links near the polygon are
null-homotopic in the set.

## Main definitions and results

* `FarFloer.HaydenSundberg.contractsTo`: the checked list of deletions.
* `FarFloer.HaydenSundberg.IsRoundedWithin.exists_nullhomotopic`: the component is null-homotopic.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open Knot Knot.PolygonChain PolyLink

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vertex of number `k`, counted round the list. -/
def cycleAt (l : List Point) (k : ℕ) : Point := l.getD (k % l.length) (0, 0, 0)

/-- Deleting in turn the vertices after the listed ones leaves one vertex, and the triangle at
each deleted vertex passes the test. -/
def contractsTo (safe : Point → Point → Point → Bool) : List ℕ → List Point → Bool
  | [], l => decide (l.length = 1)
  | k :: ks, l => decide (k + 1 < l.length) &&
      safe (cycleAt l k) (cycleAt l (k + 2)) (cycleAt l (k + 1)) &&
        contractsTo safe ks (l.eraseIdx (k + 1))

variable {s : ℝ} {X : Set E3}

/-- A triangle is convex. -/
theorem convex_triangle_of_points (A B C : E3) : Convex ℝ (triangle A B C) := by
  rintro _ ⟨a, b, c, ha, hb, hc, h, rfl⟩ _ ⟨a', b', c', ha', hb', hc', h', rfl⟩ u v hu hv huv
  exact ⟨u * a + v * a', u * b + v * b', u * c + v * c', by positivity, by positivity,
    by positivity, by linear_combination u * h + v * h' + huv, by module⟩

/-- The vertices of a list with one erased. -/
theorem cycleAt_eraseIdx {l : List Point} {k j : ℕ} (hk : k + 1 < l.length)
    (hj : j ≤ l.length - 1) :
    cycleAt (l.eraseIdx (k + 1)) j = cycleAt l (if j ≤ k then j else j + 1) := by
  have hlen : (l.eraseIdx (k + 1)).length = l.length - 1 := List.length_eraseIdx_of_lt hk
  unfold cycleAt
  rw [hlen]
  rcases hj.eq_or_lt with rfl | hlt
  · rw [Nat.mod_self, if_neg (by omega), show l.length - 1 + 1 = l.length by omega, Nat.mod_self,
      List.getD_eq_getElem _ _ (show 0 < (l.eraseIdx (k + 1)).length by omega),
      List.getD_eq_getElem _ _ (show 0 < l.length by omega), List.getElem_eraseIdx]
    simp
  · rw [Nat.mod_eq_of_lt hlt, List.getD_eq_getElem _ _ (hlen ▸ hlt), List.getElem_eraseIdx]
    by_cases hjk : j ≤ k
    · rw [dif_pos (by omega), if_pos hjk, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem]
    · rw [dif_neg (by omega), if_neg hjk, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem]

/-- The path passes the vertices of the list at the given times and keeps to the edges between. -/
def FollowsList {x : X} (p : Path x x) (s : ℝ) (l : List Point) (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ t l.length = 1 ∧ (∀ k < l.length, t k ≤ t (k + 1)) ∧
    (∀ k ≤ l.length, (p.extend (t k) : E3) = point s (cycleAt l k)) ∧
    ∀ k < l.length, ∀ u ∈ Icc (t k) (t (k + 1)),
      (p.extend u : E3) ∈ segment ℝ (point s (cycleAt l k)) (point s (cycleAt l (k + 1)))

/-- **Checked deletions contract a path that follows the list.** -/
theorem homotopic_refl_of_contractsTo {safe : Point → Point → Point → Bool}
    (hsafe : ∀ A B C, safe A B C → triangle (point s A) (point s B) (point s C) ⊆ X) {x : X} :
    ∀ (ks : List ℕ) (l : List Point), contractsTo safe ks l → ∀ (p : Path x x) (t : ℕ → ℝ),
      FollowsList p s l t → p.Homotopic (Path.refl x) := by
  intro ks
  induction ks with
  | nil =>
    rintro l hl p t ⟨h0, hN, -, hv, hseg⟩
    have h1 : l.length = 1 := by simpa [contractsTo] using hl
    rw [h1] at hN
    have hx : (x : E3) = point s (cycleAt l 0) := by rw [← hv 0 (by omega), h0]; simp
    refine Path.homotopic_of_segment_subset p _ fun u => ?_
    have := hseg 0 (by omega) u ⟨h0.trans_le u.2.1, u.2.2.trans_eq hN.symm⟩
    simp only [cycleAt, h1, Nat.mod_one, segment_same, mem_singleton_iff, Path.extend_apply,
      u.2] at this hx
    rw [this, Path.refl_apply, hx, segment_same, singleton_subset_iff, ← hx]
    exact x.2
  | cons k ks ih =>
    rintro l hl p t ⟨h0, hN, hmono, hv, hseg⟩
    simp only [contractsTo, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨hk, hsafe'⟩, hrest⟩ := hl
    have hle : ∀ i j, i ≤ j → j ≤ l.length → t i ≤ t j := fun i j hij hj => by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ihj => exact (ihj (by omega)).trans (hmono j (by omega))
    set a := t k
    set b := t (k + 2)
    set A := point s (cycleAt l k)
    set B := point s (cycleAt l (k + 2))
    set C := point s (cycleAt l (k + 1))
    have hA : (p.extend a : E3) = A := hv k (by omega)
    have hB : (p.extend b : E3) = B := hv (k + 2) (by omega)
    have htri : triangle A B C ⊆ X := hsafe _ _ _ hsafe'
    have hABT : segment ℝ A B ⊆ triangle A B C := segment_subset_triangle A B C
    have hab : a ≤ b := hle k (k + 2) (by omega) (by omega)
    have hmid : ∀ u ∈ Icc a b, (p.extend u : E3) ∈ triangle A B C := fun u hu => by
      rcases le_total u (t (k + 1)) with h | h
      · exact segment_left_subset_triangle _ _ _ (hseg k (by omega) u ⟨hu.1, h⟩)
      · exact segment_right_subset_triangle _ _ _ (hseg (k + 1) (by omega) u ⟨h, hu.2⟩)
    -- straight from the one vertex to the other
    let g : ℝ → E3 := fun u =>
      if u ≤ a then p.extend u else if b ≤ u then p.extend u else A + ((u - a) / (b - a)) • (B - A)
    have hbranch : ∀ u, a < u → u < b → g u = A + ((u - a) / (b - a)) • (B - A) :=
      fun u h₁ h₂ => by simp only [g, if_neg h₁.not_ge, if_neg h₂.not_ge]
    have hline : ∀ u ∈ Icc a b, g u ∈ segment ℝ A B := fun u hu => by
      rcases hu.1.eq_or_lt with rfl | h₁
      · simp only [g, le_refl, if_true, hA]
        exact left_mem_segment ℝ A B
      rcases hu.2.eq_or_lt with rfl | h₂
      · simp only [g, if_neg h₁.not_ge, le_refl, if_true, hB]
        exact right_mem_segment ℝ A B
      rw [hbranch u h₁ h₂, segment_eq_image']
      exact ⟨_, ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, rfl⟩
    have hout : ∀ u, u ∉ Ioo a b → g u = p.extend u := fun u hu => by
      rcases le_or_gt u a with h | h
      · simp only [g, if_pos h]
      · simp only [g, if_neg h.not_ge, if_pos (not_lt.1 fun h' => hu ⟨h, h'⟩)]
    have hgX : ∀ u, g u ∈ X := fun u => by
      by_cases hu : u ∈ Ioo a b
      · exact htri (hABT (hline u (Ioo_subset_Icc_self hu)))
      · rw [hout u hu]
        exact (p.extend u).2
    have hgc : Continuous g := by
      have he : Continuous fun u => (p.extend u : E3) :=
        continuous_subtype_val.comp p.continuous_extend
      rcases hab.eq_or_lt with h | h
      · have : g = fun u => (p.extend u : E3) := funext fun u =>
          hout u fun hu => absurd (hu.1.trans hu.2) (by rw [h]; exact lt_irrefl _)
        rw [this]
        exact he
      refine Continuous.if_le he (Continuous.if_le he ?_ continuous_const continuous_id ?_)
        continuous_id continuous_const ?_
      · fun_prop
      · intro u hu
        subst hu
        simp [hB, (sub_pos.2 h).ne']
      · intro u hu
        subst hu
        simp [h.not_ge, hA]
    have h01 : a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 :=
      ⟨⟨h0 ▸ hle 0 k (by omega) (by omega), hN ▸ hle k l.length (by omega) le_rfl⟩,
        ⟨h0 ▸ hle 0 (k + 2) (by omega) (by omega), hN ▸ hle (k + 2) l.length (by omega) le_rfl⟩⟩
    let p' : Path x x :=
      { toFun := fun u => ⟨g u, hgX u⟩
        continuous_toFun := (hgc.comp continuous_subtype_val).subtype_mk _
        source' := Subtype.ext (by
          show g ((0 : I) : ℝ) = x
          rw [hout _ fun hu => by linarith [hu.1, h01.1.1, show ((0 : I) : ℝ) = 0 from rfl]]
          simp)
        target' := Subtype.ext (by
          show g ((1 : I) : ℝ) = x
          rw [hout _ fun hu => by linarith [hu.2, h01.2.2, show ((1 : I) : ℝ) = 1 from rfl]]
          simp) }
    have hp' : ∀ u ∈ Icc (0 : ℝ) 1, (p'.extend u : E3) = g u := fun u hu => by
      rw [Path.extend_apply _ hu]
      rfl
    have hhom : p.Homotopic p' := Path.homotopic_of_segment_subset p p' fun u => by
      show segment ℝ (p u : E3) (g u) ⊆ X
      rw [show (p u : E3) = p.extend u by rw [Path.extend_apply _ u.2]]
      by_cases hu : (u : ℝ) ∈ Ioo a b
      · refine ((convex_triangle_of_points A B C).segment_subset
          (hmid _ (Ioo_subset_Icc_self hu)) (hABT (hline _ (Ioo_subset_Icc_self hu)))).trans htri
      · rw [hout _ hu, segment_same, singleton_subset_iff]
        exact (p.extend (u : ℝ)).2
    refine hhom.trans (ih _ hrest p' (fun j => if j ≤ k then t j else t (j + 1)) ?_)
    have hlen : (l.eraseIdx (k + 1)).length = l.length - 1 := List.length_eraseIdx_of_lt hk
    have hin : ∀ j ≤ l.length, t j ∈ Icc (0 : ℝ) 1 := fun j hj =>
      ⟨h0 ▸ hle 0 j (by omega) hj, hN ▸ hle j l.length hj le_rfl⟩
    have hvert : ∀ j ≤ l.length, j ≠ k + 1 → g (t j) = point s (cycleAt l j) := fun j hj hne => by
      rw [hout _ fun hu => ?_, hv j hj]
      rcases le_or_gt j k with h | h
      · linarith [hle j k h (by omega), hu.1]
      · linarith [hle (k + 2) j (by omega) hj, hu.2]
    refine ⟨by simp [h0], ?_, fun j hj => ?_, fun j hj => ?_, fun j hj u hu => ?_⟩ <;>
      beta_reduce at *
    · rw [hlen, if_neg (by omega), show l.length - 1 + 1 = l.length by omega]
      exact hN
    · rw [hlen] at hj
      rcases lt_trichotomy j k with h | rfl | h
      · rw [if_pos h.le, if_pos (by omega)]
        exact hmono j (by omega)
      · rw [if_pos le_rfl, if_neg (by omega)]
        exact hle _ _ (by omega) (by omega)
      · rw [if_neg (by omega), if_neg (by omega)]
        exact hmono _ (by omega)
    · rw [hlen] at hj
      rw [cycleAt_eraseIdx hk hj, hp' _ (by split_ifs <;> exact hin _ (by omega))]
      split_ifs with h
      · exact hvert j (by omega) (by omega)
      · exact hvert (j + 1) (by omega) (by omega)
    · rw [hlen] at hj
      rw [cycleAt_eraseIdx hk (by omega), cycleAt_eraseIdx hk (by omega)]
      rcases lt_trichotomy j k with h | rfl | h
      · rw [if_pos h.le, if_pos (show j + 1 ≤ k by omega)] at hu ⊢
        rw [hp' u ⟨(hin j (by omega)).1.trans hu.1, hu.2.trans (hin _ (by omega)).2⟩,
          hout u fun h' => by linarith [h'.1, hu.2, hle (j + 1) k (by omega) (by omega)]]
        exact hseg j (by omega) u hu
      · rw [if_pos le_rfl, if_neg (by omega), show j + 1 + 1 = j + 2 from rfl] at hu ⊢
        rw [hp' u ⟨(hin j (by omega)).1.trans hu.1, hu.2.trans (hin _ (by omega)).2⟩]
        exact hline u hu
      · rw [if_neg (by omega), if_neg (by omega)] at hu ⊢
        rw [hp' u ⟨(hin (j + 1) (by omega)).1.trans hu.1, hu.2.trans (hin _ (by omega)).2⟩,
          hout u fun h' => by linarith [h'.2, hu.1, hle (k + 2) (j + 1) (by omega) (by omega)]]
        exact hseg (j + 1) (by omega) u hu

/-- The vertices of a polygonal link, counted round. -/
theorem listCycle_polyLink {n : ℕ} {S : List (List Point)} {i : Fin n}
    (h : 0 < (S.getD i []).length) (k : ℕ) :
    listCycle (polyLink n s S i) (k : ℤ) = point s (cycleAt (S.getD i []) k) := by
  have hlen : (polyLink n s S i).length = (S.getD i []).length := by simp [polyLink]
  have hlt : k % (S.getD i []).length < (S.getD i []).length := Nat.mod_lt _ h
  rw [listCycle, cycleAt, hlen, ← Int.natCast_mod, Int.toNat_natCast,
    List.getD_eq_getElem _ _ (hlen ▸ hlt), List.getD_eq_getElem _ _ hlt]
  simp [polyLink]

/-- **A component of a link near a polygon that deletions contract is null-homotopic.** -/
theorem IsRoundedWithin.exists_nullhomotopic {n : ℕ} {U : Set E3} (hU : IsOpen U)
    {S : List (List Point)} (hP : (polyLink n s S).Embedded)
    (hc : (polyLink n s S).carrier ⊆ U) {L : Link 𝓘(ℝ, E3) E3 n}
    (hL : IsRoundedWithin U (polyLink n s S) L) (i : Fin n)
    {safe : Point → Point → Point → Bool}
    (hsafe : ∀ A B C, safe A B C → triangle (point s A) (point s B) (point s C) ⊆ U)
    {ks : List ℕ} (hks : contractsTo safe ks (S.getD i [])) :
    ∃ ℓ : C(Circle, U), (∀ t, (ℓ (Circle.exp t) : E3) = L i t) ∧ ℓ.Nullhomotopic := by
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := hL
  have hγ : 0 < γ := hR.pos i
  have hinj := hR.injective hP
  have hq : ∀ j t, q j t ∈ U := realises_mem hR hc
  obtain ⟨ε₂, hε₂, hroom⟩ := exists_room (K := Unit) hU (f := fun _ => q)
    (fun j => (hR.continuous j).comp continuous_snd) (fun _ => hR.periodic) fun _ => hq
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun j => hR.continuous j) hR.periodic (half_pos hγ) hinj
    (fun j => (hR.pl j).locDir hγ hR.lt_pi fun s t hst => (hinj j j s t hst).2) hρ
    (lt_min hε hε₂)
  obtain ⟨F, hF, hF0, hF1, hFU⟩ := H M (hM.mono le_rfl (min_le_left _ _))
  have hLU : ∀ t, L i t ∈ U := fun t => hF1 ▸ hFU 1 i t
  let ℓ : C(Circle, U) := curveLoop (fun t => (⟨L i t, hLU t⟩ : U))
    ((L.contDiff i).continuous.subtype_mk _) fun t => Subtype.ext (L.periodic i t)
  have hl : 0 < (S.getD i []).length := by
    have := hP.three_le i
    simp [polyLink] at this ⊢
    omega
  obtain ⟨e, heB, heN, heq, -⟩ := hR.exists_enumeration (i := i)
    (by simpa [polyLink] using hl) (hP.nodup i)
  have hlen : (polyLink n s S i).length = (S.getD i []).length := by simp [polyLink]
  rw [hlen] at heN
  -- the loop of the realisation, starting at the first vertex
  let g : ℝ → U := fun t => ⟨q i (e 0 + t), hq i _⟩
  have hgc : Continuous g :=
    ((hR.continuous i).comp (continuous_const.add continuous_id)).subtype_mk _
  have hgp : Function.Periodic g (2 * Real.pi) := fun t => Subtype.ext (by
    show q i (e 0 + (t + 2 * Real.pi)) = _
    rw [← add_assoc, hR.periodic i])
  refine ⟨ℓ, fun t => congrArg Subtype.val (curveLoop_exp _ _ _ t), ?_⟩
  -- the homotopy from the link to it
  have hhom : ℓ.Homotopic (curveLoop g hgc hgp) := by
    have hFc : Continuous fun p : ℝ × ℝ => F p.1 i p.2 :=
      (Link.contMDiff_prod_iff_contDiff.1 (hF i)).continuous
    have hM0 : ∀ t, F 0 i t = M i t := fun t => by rw [hF0]
    let f₁ : I → ℝ → U := fun u t => ⟨F (1 - u) i t, hFU _ i t⟩
    let f₂ : I → ℝ → U := fun u t => ⟨(1 - (u : ℝ)) • M i t + (u : ℝ) • q i t, hroom () i t _ (by
      rw [show (1 - (u : ℝ)) • M i t + (u : ℝ) • q i t - q i t =
        (1 - (u : ℝ)) • (M i t - q i t) by module, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 u.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ u.2.1)).trans
        ((hM.1 i t).trans (min_le_right _ _)))⟩
    let f₃ : I → ℝ → U := fun u t => ⟨q i ((u : ℝ) * e 0 + t), hq i _⟩
    have mk : ∀ (f : I → ℝ → U), Continuous (fun p : I × ℝ => f p.1 p.2) →
        (∀ u, Function.Periodic (f u) (2 * Real.pi)) → ∀ (γ₀ γ₁ : C(Circle, U)),
        (∀ t, γ₀ (Circle.exp t) = f 0 t) → (∀ t, γ₁ (Circle.exp t) = f 1 t) →
          γ₀.Homotopic γ₁ := by
      intro f hf hper γ₀ γ₁ h0 h1
      let K : ∀ u, C(Circle, U) := fun u =>
        curveLoop (f u) (hf.comp (Continuous.prodMk_right u)) (hper u)
      have hKe : ∀ u t, K u (Circle.exp t) = f u t := fun u t => curveLoop_exp _ _ _ t
      have hq' : Topology.IsQuotientMap (Prod.map id Circle.exp : I × ℝ → I × Circle) :=
        (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
          isLocalHomeomorph_circleExp.isOpenMap⟩).isQuotientMap
      have hKc : Continuous fun p : I × Circle => K p.1 p.2 := hq'.continuous_iff.2 (by
        refine hf.congr fun p => ?_
        exact (hKe p.1 p.2).symm)
      refine ⟨⟨⟨fun p => K p.1 p.2, hKc⟩, fun z => ?_, fun z => ?_⟩⟩ <;>
        obtain ⟨t, rfl⟩ := exists_exp_eq z
      · exact (hKe 0 t).trans (h0 t).symm
      · exact (hKe 1 t).trans (h1 t).symm
    let γ₁ : C(Circle, U) := curveLoop (fun t => (⟨M i t, hF0 ▸ hFU 0 i t⟩ : U))
      ((M.contDiff i).continuous.subtype_mk _) fun t => Subtype.ext (M.periodic i t)
    let γ₂ : C(Circle, U) := curveLoop (fun t => (⟨q i t, hq i t⟩ : U))
      ((hR.continuous i).subtype_mk _) fun t => Subtype.ext (hR.periodic i t)
    refine ((mk f₁ ?_ (fun u t => Subtype.ext ((F _).periodic i t)) ℓ γ₁ ?_ ?_).trans
      (mk f₂ ?_ (fun u t => Subtype.ext ?_) γ₁ γ₂ ?_ ?_)).trans
      (mk f₃ ?_ (fun u t => Subtype.ext ?_) γ₂ _ ?_ ?_)
    · exact (hFc.comp (by fun_prop : Continuous fun p : I × ℝ => (1 - (p.1 : ℝ), p.2))).subtype_mk _
    · exact fun t => (curveLoop_exp _ _ _ t).trans (Subtype.ext (by simp [f₁, hF1]))
    · exact fun t => (curveLoop_exp _ _ _ t).trans (Subtype.ext (by simp [f₁, hM0]))
    · refine Continuous.subtype_mk ?_ _
      have := (M.contDiff i).continuous
      have := hR.continuous i
      fun_prop
    · show _ • _ + _ • _ = _
      simp only [M.periodic i t, hR.periodic i t]
      rfl
    · exact fun t => (curveLoop_exp _ _ _ t).trans (Subtype.ext (by simp [f₂]))
    · exact fun t => (curveLoop_exp _ _ _ t).trans (Subtype.ext (by simp [f₂]))
    · refine Continuous.subtype_mk ((hR.continuous i).comp ?_) _
      fun_prop
    · show q i _ = q i _
      rw [← add_assoc, hR.periodic i]
    · exact fun t => (curveLoop_exp _ _ _ t).trans (Subtype.ext (by simp [f₃]))
    · exact fun t => (curveLoop_exp _ _ _ t).trans (Subtype.ext (by simp [f₃, g]))
  obtain ⟨c, hc'⟩ : (curveLoop g hgc hgp).Nullhomotopic := by
    set γc := curveLoop g hgc hgp
    rw [← FundamentalGroup.circleLoop_homotopic_refl_iff]
    have hπ := Real.two_pi_pos
    have hemono : ∀ k : ℕ, e k ≤ e (k + 1 : ℕ) := fun k => by
      push_cast
      exact (heB k).2.2.1.le
    have hrange : ∀ k : ℕ, k ≤ (S.getD i []).length →
        (e k - e 0) / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := fun k hk => by
      have h0 : e 0 ≤ e k := by exact_mod_cast monotone_nat_of_le_succ hemono (Nat.zero_le k)
      have hN : e k ≤ e 0 + 2 * Real.pi := by
        rw [← heN 0, zero_add]
        exact monotone_nat_of_le_succ hemono hk
      exact ⟨div_nonneg (by linarith) hπ.le, (div_le_one hπ).2 (by linarith)⟩
    have hext : ∀ u ∈ Icc (0 : ℝ) 1,
        ((FundamentalGroup.circleLoop γc).extend u : E3) = q i (e 0 + 2 * Real.pi * u) :=
      fun u hu => by
        rw [Path.extend_apply _ hu]
        show (γc (Circle.exp (2 * Real.pi * u)) : E3) = _
        rw [curveLoop_exp]
    refine homotopic_refl_of_contractsTo hsafe ks _ hks _
      (fun k => (e k - e 0) / (2 * Real.pi)) ⟨by simp, ?_, fun k hk => ?_, fun k hk => ?_,
        fun k hk u hu => ?_⟩
    · show (e ((S.getD i []).length : ℤ) - e 0) / _ = 1
      have := heN 0
      rw [zero_add] at this
      rw [this]
      field_simp
      ring
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (hemono k) _) hπ.le
    · rw [hext _ (hrange k hk), show e 0 + 2 * Real.pi * ((e k - e 0) / (2 * Real.pi)) = e k by
        field_simp; ring, heq, listCycle_polyLink hl]
    · have hg := heB k
      have h0 := hrange k hk.le
      have h1 := hrange (k + 1) hk
      rw [hext u ⟨h0.1.trans hu.1, hu.2.trans h1.2⟩]
      have hu' : e 0 + 2 * Real.pi * u ∈ Icc (e k) (e ((k : ℤ) + 1)) := by
        obtain ⟨h₁, h₂⟩ := hu
        rw [div_le_iff₀ hπ] at h₁
        rw [le_div_iff₀ hπ] at h₂
        push_cast at h₂
        constructor <;> linarith
      have hd := sub_pos.2 hg.2.2.1
      rw [hR.apply_of_gap hg hu'.1 hu'.2, heq, heq, ← listCycle_polyLink hl,
        ← listCycle_polyLink hl, segment_eq_image']
      push_cast
      exact ⟨_, ⟨div_nonneg (by linarith [hu'.1]) hd.le,
        (div_le_one hd).2 (by linarith [hu'.2])⟩, rfl⟩
  exact ⟨c, hhom.trans hc'⟩

end FarFloer.HaydenSundberg

end
