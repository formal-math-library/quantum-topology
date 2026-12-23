/-
Every regular vertical projection of a polygonal link has a diagram, and a shear as small as
wanted makes the projection of every polygonal link regular.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.Diagram.PolygonRounding
import Canon.Lemmas.Diagram.PresentsUnique

/-!
# Polygonal links with regular projection

The vertical projection of a polygonal link is regular when two points of the link with the same
shadow lie inside two edges whose shadows cross, and no three points have the same shadow.

* `Diagram.exists_isDiagramOfPolygons_of_regular`: a polygonal link with regular projection has a
  diagram.  The corners are rounded, and the code of the plane diagram of the smooth link is
  carried back to the polygons.
* `Diagram.exists_isDiagramOfPolygons_iff`: the polygonal links with a diagram are those in regular
  position.  That the shadows of two edges cross follows when only finitely many points share
  their shadow with another point (`Diagram.polygonTurn_ne_zero_of_finite`).
* `Diagram.exists_shear_isDiagramOfPolygons`: every polygonal link has a diagram after a horizontal
  shear, as small as wanted.  The direction that the shear makes vertical is regular for the lines
  through the edges and for the vertices, in the sense of
  `Knot.RegularProjection.dense_regular_directions`.
* `Diagram.exists_near_isDiagramOfPolygons`: hence the vertices of every polygonal link can be
  moved by less than any given distance, through an ambient isotopy, to get a link with a diagram.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- If `y` comes next after `x` in one direction, then `x` comes next after `y` in the opposite
direction. -/
theorem IsNextOnCircle.symm {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y : ℝ} (h : IsNextOnCircle S T τ x y) :
    IsNextOnCircle S T (-τ) y x := by
  obtain ⟨z, hz, hS⟩ := h
  refine ⟨-z, ?_, fun s hs w hw => hS s hs (w + z) ⟨?_, ?_⟩⟩
  · push_cast
    linarith
  · have := hw.2
    push_cast at this ⊢
    linarith
  · have := hw.1
    push_cast at this ⊢
    linarith

section Regular

variable {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- If two points of a polygonal link with the same shadow always lie inside two edges with
crossing shadows, then such points keep a distance from the vertices. -/
theorem exists_pos_forall_mem_Ioo_of_shadow_eq
    (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0) :
    ∃ r₀, 0 < r₀ ∧ ∀ r ≤ r₀,
      ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        p.2 ∈ Ioo (2 * r) (1 - 2 * r) := by
  have hpair : ∀ e : (Σ j : Fin k, Fin (m j + 1)) × (Σ j : Fin k, Fin (m j + 1)), ∃ x : ℝ, 0 < x ∧
      ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, (e.1, s) ≠ (e.2, t) →
        polygonShadow (polygonPoint v (e.1, s)) = polygonShadow (polygonPoint v (e.2, t)) →
          x ≤ s ∧ x ≤ 1 - s := by
    rintro ⟨e, f⟩
    by_cases h : ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, (e, s) ≠ (f, t) ∧
        polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (f, t))
    · obtain ⟨s, hs, t, ht, hne, hst⟩ := h
      obtain ⟨h0, hturn⟩ := hreg (e, s) ⟨mem_univ _, hs⟩ (f, t) ⟨mem_univ _, ht⟩ hne hst
      refine ⟨min s (1 - s), lt_min h0 (by linarith [hs.2]), fun s' _ t' _ _ hst' => ?_⟩
      obtain ⟨rfl, -⟩ := eq_of_polygonShadow_eq hturn hst hst'
      exact ⟨min_le_left _ _, min_le_right _ _⟩
    · push Not at h
      exact ⟨1, one_pos, fun s hs t ht hne hst => absurd hst (h s hs t ht hne)⟩
  choose x hx hxle using hpair
  obtain ⟨y, hy, hyle⟩ := Knot.exists_pos_forall_le_of_finite x hx
  refine ⟨y / 3, by positivity, fun r hr p hp q hq hne h => ?_⟩
  obtain ⟨h1, h2⟩ := hxle (p.1, q.1) p.2 hp.2 q.2 hq.2 hne h
  have h3 := hyle (p.1, q.1)
  exact ⟨by linarith, by linarith⟩

/-- **Regular projections have diagrams.**  Let the vertical projection of a polygonal link be
regular: two points with the same shadow lie inside two edges whose shadows cross, and no three
points have the same shadow.  Then the link has a diagram. -/
theorem exists_isDiagramOfPolygons_of_regular
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)
    (htri : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q' ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q → p ≠ q' →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q') → q = q') :
    ∃ D : PD, D.IsDiagramOfPolygons v := by
  classical
  obtain ⟨r₀, hr₀, hdbl⟩ := exists_pos_forall_mem_Ioo_of_shadow_eq hreg
  obtain ⟨r, hr, hrr, L, hL, -⟩ := exists_isRounding hv hreg hr₀ one_pos one_pos
  replace hdbl := hdbl r hrr
  have hκ : ∀ i, (0 : ℝ) < ((m i : ℝ) + 1) / (2 * Real.pi) := fun i => by positivity
  have htime : ∀ (i : Fin k) (θ : ℝ),
      polygonAngle (m i) (θ * ((m i : ℝ) + 1) / (2 * Real.pi)) = θ := fun i θ =>
    polygonAngle_mul_div (m i) θ
  -- the shadow of the rounding is a plane diagram
  have htrans : ∀ i j θ φ, vertProj (L i θ) = vertProj (L j φ) → ¬ SameParam i j θ φ →
      LinearIndependent ℝ ![vertProj (deriv (L i) θ), vertProj (deriv (L j) φ)] := by
    intro i j θ φ h hne
    obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = θ := ⟨_, htime i θ⟩
    obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = φ := ⟨_, htime j φ⟩
    have hne' : polygonPosition m i s ≠ polygonPosition m j t := fun e =>
      hne (sameParam_polygonAngle_iff.2 e)
    obtain ⟨hs, ht⟩ := hL.fract_mem_of_vertProj_eq h hne'
    have d1 := (hL.hasDerivAt i (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv
    have d2 := (hL.hasDerivAt j (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv
    apply linearIndependent_of_planeDet_ne_zero
    rw [d1, d2, planeDet_vertProj_smul_edge v ⟨i, polygonEdgeAt (m i) s⟩
      ⟨j, polygonEdgeAt (m j) t⟩]
    exact mul_ne_zero (mul_pos (hκ i) (hκ j)).ne'
      (hreg _ (polygonPosition_mem i s) _ (polygonPosition_mem j t) hne'
        (hL.polygonShadow_eq_of_vertProj_eq h hne').2.2).2
  have htriple : ∀ i j l θ φ ψ, vertProj (L i θ) = vertProj (L j φ) →
      vertProj (L j φ) = vertProj (L l ψ) →
      SameParam i j θ φ ∨ SameParam j l φ ψ ∨ SameParam i l θ ψ := by
    intro i j l θ φ ψ h h'
    obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = θ := ⟨_, htime i θ⟩
    obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = φ := ⟨_, htime j φ⟩
    obtain ⟨u, rfl⟩ : ∃ u, polygonAngle (m l) u = ψ := ⟨_, htime l ψ⟩
    simp only [sameParam_polygonAngle_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    exact n2 (htri _ (polygonPosition_mem i s) _ (polygonPosition_mem j t) _
      (polygonPosition_mem l u) n1 n3 (hL.polygonShadow_eq_of_vertProj_eq h n1).2.2
      (hL.polygonShadow_eq_of_vertProj_eq (h.trans h') n3).2.2)
  -- the code of this plane diagram
  have hP := PlaneDiagram.isProjectionOf_ofLink L hL.vertProj_deriv_ne htrans htriple
  obtain ⟨D, o, comp, par, hopp, hcr, hov, hdet, hbij, harc, hloops⟩ :=
    PD.exists_marking (PlaneDiagram.ofLink L hL.vertProj_deriv_ne htrans htriple)
  generalize PlaneDiagram.ofLink L hL.vertProj_deriv_ne htrans htriple = P at *
  -- the darts on the polygons
  obtain ⟨time, hτ⟩ : ∃ time : D.Dart → ℝ, ∀ d,
      time d = par d * ((m (comp d) : ℝ) + 1) / (2 * Real.pi) := ⟨_, fun _ => rfl⟩
  have hang : ∀ d, polygonAngle (m (comp d)) (time d) = par d := fun d => by rw [hτ, htime]
  obtain ⟨pos, hpos⟩ : ∃ pos : D.Dart → (Σ j : Fin k, Fin (m j + 1)) × ℝ, ∀ d,
      pos d = polygonPosition m (comp d) (time d) := ⟨_, fun _ => rfl⟩
  have hposmem : ∀ d, pos d ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 :=
    fun d => by
      rw [hpos]
      exact polygonPosition_mem _ _
  have hposopp : ∀ d, pos (D.opp d) = pos d := fun d => by
    rw [hpos, hpos, hτ, hτ, (hopp d).1, (hopp d).2]
  obtain ⟨a, ha⟩ : ∃ a : D.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ, ∀ c, a c = pos (c, 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : D.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ, ∀ c, b c = pos (c, 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : D.Crossing → ℤˣ, ∀ c, ε c = if o.out (c, 0) = true then 1 else -1 :=
    ⟨_, fun _ => rfl⟩
  have hpass : ∀ d, dartPassage a b d = pos d := by
    refine forall_dart_iff.2 fun c => ⟨?_, ?_, ?_, ?_⟩
    · rw [dartPassage_zero, ha]
    · rw [dartPassage_one, hb]
    · rw [dartPassage_two, ha]
      exact (hposopp (c, 0)).symm
    · rw [dartPassage_three, hb]
      exact (hposopp (c, 1)).symm
  -- the two passages of a crossing
  have hab : ∀ c, a c ≠ b c := fun c e => (hcr c).2 (by
    rw [← hang (c, 0), ← hang (c, 1), sameParam_polygonAngle_iff, ← hpos, ← hpos, ← ha, ← hb]
    exact e)
  have hdouble : ∀ c, vertProj (L (comp (c, 0)) (polygonAngle (m (comp (c, 0))) (time (c, 0)))) =
      vertProj (L (comp (c, 1)) (polygonAngle (m (comp (c, 1))) (time (c, 1)))) := fun c => by
    rw [hang, hang, ← hP.1, ← hP.1]
    exact (hcr c).1
  have hab' : ∀ c, polygonPosition m (comp (c, 0)) (time (c, 0)) ≠
      polygonPosition m (comp (c, 1)) (time (c, 1)) := fun c => by
    rw [← hpos, ← hpos, ← ha, ← hb]
    exact hab c
  have hLa : ∀ c, L (comp (c, 0)) (par (c, 0)) = polygonPoint v (a c) := fun c => by
    rw [ha, hpos, ← (hL.polygonShadow_eq_of_vertProj_eq (hdouble c) (hab' c)).1, hang]
  have hLb : ∀ c, L (comp (c, 1)) (par (c, 1)) = polygonPoint v (b c) := fun c => by
    rw [hb, hpos, ← (hL.polygonShadow_eq_of_vertProj_eq (hdouble c) (hab' c)).2.1, hang]
  have hshadow : ∀ c, polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) :=
    fun c => by
      rw [ha, hb, hpos, hpos]
      exact (hL.polygonShadow_eq_of_vertProj_eq (hdouble c) (hab' c)).2.2
  have hama : ∀ c, a c ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 := fun c => by
    rw [ha]
    exact hposmem _
  have hbmb : ∀ c, b c ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 := fun c => by
    rw [hb]
    exact hposmem _
  have hafr := fun c => hdbl _ (hama c) _ (hbmb c) (hab c) (hshadow c)
  have hbfr := fun c => hdbl _ (hbmb c) _ (hama c) (hab c).symm (hshadow c).symm
  have hturn := fun c => (hreg _ (hama c) _ (hbmb c) (hab c) (hshadow c)).2
  have hPa : ∀ c, P (comp (c, 0)) (par (c, 0)) = vertProj (polygonPoint v (a c)) := fun c => by
    rw [hP.1, hLa]
  have hPb : ∀ c, P (comp (c, 0)) (par (c, 0)) = vertProj (polygonPoint v (b c)) := fun c => by
    rw [(hcr c).1, hP.1, hLb]
  have hinj : Function.Injective (Sum.elim a b) := by
    have key : ∀ c c', P (comp (c, 0)) (par (c, 0)) = P (comp (c', 0)) (par (c', 0)) → c = c' :=
      fun c c' h => hbij.injOn (mem_univ c) (mem_univ c') h
    rintro (c | c) (c' | c') h
    · have h' : a c = a c' := h
      rw [key c c' (by rw [hPa, hPa, h'])]
    · have h' : a c = b c' := h
      have hcc := key c c' (by rw [hPa, hPb, h'])
      subst hcc
      exact absurd h' (hab c)
    · have h' : b c = a c' := h
      have hcc := key c c' (by rw [hPb, hPa, h'])
      subst hcc
      exact absurd h'.symm (hab c)
    · have h' : b c = b c' := h
      rw [key c c' (by rw [hPb, hPb, h'])]
  -- the diagram at the points of the polygons that share their shadow with another point
  have hPpt : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        P p.1.1 (polygonAngle (m p.1.1) (polygonPlace p)) = vertProj (polygonPoint v p) := by
    intro p hp q hq hne h
    have hfr := hdbl p hp q hq hne h
    rw [hP.1, hL.apply_polygonPlace ⟨by linarith [hfr.1], by linarith [hfr.2]⟩]
  have hsh : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c) := by
    intro p hp q hq hne h
    have hpq : P p.1.1 (polygonAngle (m p.1.1) (polygonPlace p)) =
        P q.1.1 (polygonAngle (m q.1.1) (polygonPlace q)) := by
      rw [hPpt p hp q hq hne h, hPpt q hq p hp hne.symm h.symm]
      exact (polygonShadow_eq_iff_vertProj_eq _ _).1 h
    have hns : ¬ SameParam p.1.1 q.1.1 (polygonAngle (m p.1.1) (polygonPlace p))
        (polygonAngle (m q.1.1) (polygonPlace q)) := by
      rw [sameParam_polygonAngle_iff, polygonPosition_polygonPlace hp.2,
        polygonPosition_polygonPlace hq.2]
      exact hne
    obtain ⟨c, -, hc⟩ := hbij.surjOn (P.mem_crossings hpq hns)
    have hpa : polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v (a c)) := by
      rw [polygonShadow_eq_iff_vertProj_eq, ← hPa, ← hPpt p hp q hq hne h]
      exact hc.symm
    refine ⟨c, ?_⟩
    by_cases hpac : p = a c
    · subst hpac
      exact Or.inl ⟨rfl, htri _ hp _ hq _ (hbmb c) hne (hab c) h (hshadow c)⟩
    · have hqac := htri _ hp _ hq _ (hama c) hne hpac h hpa
      subst hqac
      exact Or.inr ⟨htri _ hq _ hp _ (hbmb c) hne.symm (hab c) h.symm (hshadow c), rfl⟩
  -- the directions of the darts
  have hderiv : ∀ i θ, deriv (P i) θ = vertProj (deriv (L i) θ) := by
    intro i θ
    have e : P i = fun t => vertProj (L i t) := funext (hP.1 i)
    rw [e]
    exact deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) θ)
  have hsign : ∀ c, o.out (c, 0) = o.out (c, 1) ↔ 0 < polygonTurn v (a c).1 (b c).1 := by
    intro c
    have h0 : Int.fract (time (c, 0)) ∈ Ioo (2 * r) (1 - 2 * r) := by
      have := hafr c
      rwa [ha, hpos] at this
    have h1 : Int.fract (time (c, 1)) ∈ Ioo (2 * r) (1 - 2 * r) := by
      have := hbfr c
      rwa [hb, hpos] at this
    have d0 := (hL.hasDerivAt (comp (c, 0)) (t := time (c, 0))
      ⟨by linarith [h0.1], by linarith [h0.2]⟩).deriv
    have d1 := (hL.hasDerivAt (comp (c, 1)) (t := time (c, 1))
      ⟨by linarith [h1.1], by linarith [h1.2]⟩).deriv
    rw [hang] at d0 d1
    rw [hdet, hderiv, hderiv, d0, d1,
      planeDet_vertProj_smul_edge v ⟨comp (c, 0), polygonEdgeAt (m (comp (c, 0))) (time (c, 0))⟩
        ⟨comp (c, 1), polygonEdgeAt (m (comp (c, 1))) (time (c, 1))⟩,
      mul_pos_iff_of_pos_left (mul_pos (hκ _) (hκ _)), ha, hb, hpos, hpos]
    exact Iff.rfl
  have hdir : ∀ d, dartDirection v a b ε d = if o.out d = true then 1 else -1 := by
    have hε0 : ∀ c, ((ε c : ℤˣ) : ℤ) = if o.out (c, 0) = true then 1 else -1 := by
      intro c
      rw [hε]
      split_ifs <;> rfl
    have hε1 : ∀ c, ((ε c : ℤˣ) : ℤ) * SignType.sign (polygonTurn v (a c).1 (b c).1) =
        if o.out (c, 1) = true then 1 else -1 := by
      intro c
      rcases lt_or_gt_of_ne (hturn c) with h | h
      · have h1 : o.out (c, 0) ≠ o.out (c, 1) := fun e =>
          absurd ((hsign c).1 e) (not_lt.2 h.le)
        rw [sign_neg h, hε0]
        revert h1
        cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
      · rw [sign_pos h, hε0, (hsign c).2 h]
        simp
    refine forall_dart_iff.2 fun c => ⟨?_, ?_, ?_, ?_⟩
    · rw [dartDirection_zero, hε0]
    · rw [dartDirection_one, hε1]
    · have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
      rw [dartDirection_two, hε0, h2]
      cases o.out (c, 0) <;> simp
    · have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
      rw [dartDirection_three, hε1, h3]
      cases o.out (c, 1) <;> simp
  -- the arcs, followed in the direction of the polygons
  have hcross : ∀ p, (∃ c, p = a c ∨ p = b c) →
      P p.1.1 (polygonAngle (m p.1.1) (polygonPlace p)) ∈ P.crossings := by
    rintro p ⟨c, hc⟩
    have h := hbij.mapsTo (mem_univ c)
    rcases hc with rfl | rfl
    · rw [hPpt _ (hama c) _ (hbmb c) (hab c) (hshadow c), ← hPa]
      exact h
    · rw [hPpt _ (hbmb c) _ (hama c) (hab c).symm (hshadow c).symm, ← hPb]
      exact h
  have hnext : ∀ d, o.out d = true → comp (D.edge d) = comp d ∧
      IsNextOnCircle (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = comp d})
        ((m (comp d) : ℝ) + 1) 1 (polygonPlace (pos d)) (polygonPlace (pos (D.edge d))) := by
    intro d hd
    obtain ⟨δ, hδ, ⟨hcomp, z, hz⟩, hfree⟩ := harc d hd
    refine ⟨hcomp, ?_⟩
    have hT : (0 : ℝ) < (m (comp d) : ℝ) + 1 := by positivity
    have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
    obtain ⟨z₁, hz₁⟩ := exists_polygonPlace_polygonPosition (m := m) (comp d) (time d)
    obtain ⟨z₂, hz₂⟩ :=
      exists_polygonPlace_polygonPosition (m := m) (comp (D.edge d)) (time (D.edge d))
    rw [← hpos] at hz₁ hz₂
    have htime₂ : time (D.edge d) = time d + δ * ((m (comp d) : ℝ) + 1) / (2 * Real.pi) +
        z * ((m (comp d) : ℝ) + 1) := by
      have e : par (D.edge d) = par d + δ + z * (2 * Real.pi) := by linarith
      rw [hτ, hτ, hcomp, e]
      field_simp
    rw [hcomp, htime₂] at hz₂
    have hgap : polygonPlace (pos (D.edge d)) + ((z₁ - z - z₂ : ℤ) : ℝ) * ((m (comp d) : ℝ) + 1) -
        polygonPlace (pos d) = δ * ((m (comp d) : ℝ) + 1) / (2 * Real.pi) := by
      rw [hz₁, hz₂]
      push_cast
      ring
    refine ⟨z₁ - z - z₂, ?_, ?_⟩
    · rw [hgap]
      push_cast
      positivity
    · rintro s ⟨p, ⟨hpc, hpd⟩, rfl⟩ w ⟨h1, h2⟩
      push_cast at h1 h2 hgap
      simp only [one_mul] at h1 h2
      refine hfree ((polygonPlace p + w * ((m (comp d) : ℝ) + 1) - polygonPlace (pos d)) *
        (2 * Real.pi) / ((m (comp d) : ℝ) + 1)) ⟨by positivity, ?_⟩ ?_
      · rw [div_lt_iff₀ hT]
        have h3 : polygonPlace p + w * ((m (comp d) : ℝ) + 1) - polygonPlace (pos d) <
            δ * ((m (comp d) : ℝ) + 1) / (2 * Real.pi) := by linarith
        rwa [lt_div_iff₀ (by positivity)] at h3
      · have e : par d + (polygonPlace p + w * ((m (comp d) : ℝ) + 1) - polygonPlace (pos d)) *
            (2 * Real.pi) / ((m (comp d) : ℝ) + 1) =
            polygonAngle (m (comp d)) (polygonPlace p) + ((w - z₁ : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hz₁, ← hang d]
          unfold polygonAngle
          push_cast
          field_simp
          ring
        rw [e, (P.periodic (comp d)).int_mul (w - z₁) _, ← hpd]
        exact hcross p hpc
  have hcomp : ∀ d, (pos d).1.1 = comp d := fun d => by rw [hpos, polygonPosition]
  refine ⟨D, hv, a, b, ε, hinj, fun c =>
    ⟨⟨by linarith [(hafr c).1], by linarith [(hafr c).2]⟩,
      ⟨by linarith [(hbfr c).1], by linarith [(hbfr c).2]⟩, hshadow c, hturn c, ?_⟩,
    hsh, fun d => ?_, ?_⟩
  · rw [hov c, hP.2 _ _ _ _ (hcr c).1.symm (fun hs => (hcr c).2 hs.symm), hLa, hLb]
  · simp only [hpass, hdir, hcomp, o.out_edge]
    cases hd : o.out d
    · obtain ⟨h1, h2⟩ := hnext (D.edge d) (by rw [o.out_edge, hd]; rfl)
      rw [D.edge_edge] at h1 h2
      rw [← h1] at h2
      exact ⟨h1.symm, by simp, by simpa using h2.symm⟩
    · obtain ⟨h1, h2⟩ := hnext d hd
      exact ⟨h1, by simp, by simpa using h2⟩
  · rw [hloops, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h c
      constructor
      · rintro rfl
        exact h _ (hcross _ ⟨c, Or.inl rfl⟩)
      · rintro rfl
        exact h _ (hcross _ ⟨c, Or.inr rfl⟩)
    · intro h t ht
      obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = t := ⟨_, htime i t⟩
      obtain ⟨c, hc⟩ := hL.exists_passage_of_mem_crossings hsh hP.1 ht
      rcases hc with hc | hc
      · exact (h c).1 (congrArg (fun p => p.1.1) hc).symm
      · exact (h c).2 (congrArg (fun p => p.1.1) hc).symm

/-- If only finitely many points of a polygonal link share their shadow with another point, then
the shadows of two edges are not parallel when two different points inside them have the same
shadow: otherwise the shadows would overlap in a segment. -/
theorem polygonTurn_ne_zero_of_finite
    (hfin : {p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 |
      ∃ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q ∧
        polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)}.Finite)
    {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) (hq : q.2 ∈ Ioo (0 : ℝ) 1)
    (hpq : p ≠ q) (h : polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)) :
    polygonTurn v p.1 q.1 ≠ 0 := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain ⟨⟨j', i'⟩, t⟩ := q
  intro hturn
  simp only at hp hq
  simp only [polygonTurn] at hturn
  -- multiples of the two edge vectors with the same shadow
  obtain ⟨α, β, hαβ, h0, h1⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * (v j (i + 1) 0 - v j i 0) = β * (v j' (i' + 1) 0 - v j' i' 0) ∧
      α * (v j (i + 1) 1 - v j i 1) = β * (v j' (i' + 1) 1 - v j' i' 1) := by
    by_cases h0 : v j' (i' + 1) 0 - v j' i' 0 ≠ 0 ∨ v j (i + 1) 0 - v j i 0 ≠ 0
    · exact ⟨_, _, h0, by ring, by linear_combination -hturn⟩
    · push Not at h0
      by_cases h1 : v j' (i' + 1) 1 - v j' i' 1 ≠ 0 ∨ v j (i + 1) 1 - v j i 1 ≠ 0
      · exact ⟨_, _, h1, by rw [h0.1, h0.2]; ring, by ring⟩
      · push Not at h1
        exact ⟨1, 0, Or.inl one_ne_zero, by rw [h0.1, h0.2]; ring, by rw [h1.1, h1.2]; ring⟩
  have hsh : ∀ x : ℝ, polygonShadow (polygonPoint v (⟨j, i⟩, s + x * α)) =
      polygonShadow (polygonPoint v (⟨j', i'⟩, t + x * β)) := by
    intro x
    have e0 := congrArg Prod.fst h
    have e1 := congrArg Prod.snd h
    simp only [polygonShadow, polygonPoint_apply] at e0 e1 ⊢
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination e0 + x * h0
    · simp only
      linear_combination e1 + x * h1
  -- for small `x` these are different points of the link
  have hev : ∀ᶠ x in nhds (0 : ℝ), s + x * α ∈ Ioo (0 : ℝ) 1 ∧ t + x * β ∈ Ioo (0 : ℝ) 1 ∧
      (((⟨j, i⟩, s + x * α) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) ≠ (⟨j', i'⟩, t + x * β)) := by
    have c1 : Filter.Tendsto (fun x : ℝ => s + x * α) (nhds 0) (nhds s) := by
      have : Continuous fun x : ℝ => s + x * α := by fun_prop
      simpa using this.tendsto 0
    have c2 : Filter.Tendsto (fun x : ℝ => t + x * β) (nhds 0) (nhds t) := by
      have : Continuous fun x : ℝ => t + x * β := by fun_prop
      simpa using this.tendsto 0
    refine (c1.eventually (isOpen_Ioo.mem_nhds hp)).and
      ((c2.eventually (isOpen_Ioo.mem_nhds hq)).and ?_)
    by_cases he : (⟨j, i⟩ : Σ j : Fin k, Fin (m j + 1)) = ⟨j', i'⟩
    · have hst : s ≠ t := fun hst => hpq (Prod.ext he hst)
      filter_upwards [(c1.sub c2).eventually_ne (sub_ne_zero.2 hst)] with x hx hx'
      exact hx (sub_eq_zero.2 (congrArg Prod.snd hx'))
    · exact Filter.Eventually.of_forall fun x hx => he (congrArg Prod.fst hx)
  have hinf : {x : ℝ | s + x * α ∈ Ioo (0 : ℝ) 1 ∧ t + x * β ∈ Ioo (0 : ℝ) 1 ∧
      (((⟨j, i⟩, s + x * α) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) ≠
        (⟨j', i'⟩, t + x * β))}.Infinite := infinite_of_mem_nhds 0 hev
  rcases hαβ with hα | hβ
  · refine infinite_of_injOn_mapsTo (f := fun x : ℝ =>
      (((⟨j, i⟩, s + x * α) : (Σ j : Fin k, Fin (m j + 1)) × ℝ))) ?_ ?_ hinf hfin
    · intro x _ y _ hxy
      have := congrArg Prod.snd hxy
      simp only at this
      exact mul_right_cancel₀ hα (by linarith)
    · rintro x ⟨hx, hx', hne⟩
      exact ⟨⟨mem_univ _, hx.1.le, hx.2⟩, _, ⟨mem_univ _, hx'.1.le, hx'.2⟩, hne, hsh x⟩
  · refine infinite_of_injOn_mapsTo (f := fun x : ℝ =>
      (((⟨j', i'⟩, t + x * β) : (Σ j : Fin k, Fin (m j + 1)) × ℝ))) ?_ ?_ hinf hfin
    · intro x _ y _ hxy
      have := congrArg Prod.snd hxy
      simp only at this
      exact mul_right_cancel₀ hβ (by linarith)
    · rintro x ⟨hx, hx', hne⟩
      exact ⟨⟨mem_univ _, hx'.1.le, hx'.2⟩, _, ⟨mem_univ _, hx.1.le, hx.2⟩, hne.symm,
        (hsh x).symm⟩

/-- **Regular position.**  A polygonal link has a diagram exactly when it is in regular position:
its polygons are simple and pairwise disjoint, only finitely many points of the link share their
shadow with another point, none of them is a vertex, and no three points have the same shadow. -/
theorem exists_isDiagramOfPolygons_iff :
    (∃ D : PD, D.IsDiagramOfPolygons v) ↔
      InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      {p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 |
        ∃ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q ∧
          polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)}.Finite ∧
      ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
        ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
        polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
          p.2 ≠ 0 ∧ ∀ q' ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
            polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q') →
              q' = p ∨ q' = q := by
  constructor
  · rintro ⟨D, hv, a, b, ε, hinj, hc, hsh, -, -⟩
    refine ⟨hv, ?_, fun p hp q hq hpq h => ⟨?_, fun q' hq' h' => ?_⟩⟩
    · refine ((finite_range a).union (finite_range b)).subset ?_
      rintro p ⟨hp, q, hq, hpq, h⟩
      obtain ⟨c, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hsh p hp q hq hpq h
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr ⟨c, rfl⟩
    · obtain ⟨c, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hsh p hp q hq hpq h
      · exact (hc c).1.1.ne'
      · exact (hc c).2.1.1.ne'
    · by_cases hpq' : p = q'
      · exact Or.inl hpq'.symm
      · exact Or.inr (eq_of_polygonShadow_eq_of_ne hinj hsh hp hq hq' hpq hpq' h h').symm
  · rintro ⟨hv, hfin, hdbl⟩
    refine exists_isDiagramOfPolygons_of_regular hv (fun p hp q hq hpq h => ?_)
      fun p hp q hq q' hq' hpq hpq' h h' => ?_
    · have hp0 := lt_of_le_of_ne hp.2.1 (hdbl p hp q hq hpq h).1.symm
      have hq0 := lt_of_le_of_ne hq.2.1 (hdbl q hq p hp hpq.symm h.symm).1.symm
      exact ⟨hp0, polygonTurn_ne_zero_of_finite hfin ⟨hp0, hp.2.2⟩ ⟨hq0, hq.2.2⟩ hpq h⟩
    · exact (((hdbl p hp q hq hpq h).2 q' hq' h').resolve_left (Ne.symm hpq')).symm

/-- The shear that moves every point `x` by the multiple `x 2 • w` of a horizontal vector `w`
carries the point at a parameter of a polygonal link to the point of the sheared link at this
parameter. -/
theorem polygonPoint_shear (w : EuclideanSpace ℝ (Fin 3))
    (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) :
    polygonPoint (fun j i => v j i + v j i 2 • w) p =
      polygonPoint v p + polygonPoint v p 2 • w := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  rw [polygonPoint_apply, polygonPoint_eq, polygonPoint_eq]
  module

/-- **Every polygonal link has a diagram after a small shear.**  For every polygonal link there is
a horizontal vector `w`, as small as wanted, such that the link has a diagram after the shear that
moves each point `x` by `x 2 • w`. -/
theorem exists_shear_isDiagramOfPolygons
    (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧ ‖w‖ < δ ∧
      ∃ D : PD, D.IsDiagramOfPolygons fun j i => v j i + v j i 2 • w := by
  classical
  -- the lines through the edges, and the vertices as constant curves
  obtain ⟨G, hG₁, hG₂⟩ : ∃ G : (Σ j : Fin k, Fin (m j + 1)) ⊕ (Σ j : Fin k, Fin (m j + 1)) →
      ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ e, G (Sum.inl e) = fun t => v e.1 e.2 + t • (v e.1 (e.2 + 1) - v e.1 e.2)) ∧
      ∀ e, G (Sum.inr e) = fun _ => v e.1 e.2 :=
    ⟨Sum.elim (fun e t => v e.1 e.2 + t • (v e.1 (e.2 + 1) - v e.1 e.2)) fun e _ => v e.1 e.2,
      fun _ => rfl, fun _ => rfl⟩
  have hGd : ∀ x, ContDiff ℝ 2 (G x) := by
    rintro (e | e)
    · rw [hG₁]
      fun_prop
    · rw [hG₂]
      fun_prop
  set eq := Fintype.equivFin ((Σ j : Fin k, Fin (m j + 1)) ⊕ (Σ j : Fin k, Fin (m j + 1))) with heq
  have hdense := Knot.RegularProjection.dense_regular_directions
    (γ := fun i => G (eq.symm i)) fun i => hGd _
  have hopen : IsOpen {d : EuclideanSpace ℝ (Fin 3) |
      |d 0| < δ / 2 * |d 2| ∧ |d 1| < δ / 2 * |d 2|} := by
    have hc : ∀ c : Fin 3, Continuous fun d : EuclideanSpace ℝ (Fin 3) => |d c| := fun c => by
      fun_prop
    exact (isOpen_lt (hc 0) (continuous_const.mul (hc 2))).inter
      (isOpen_lt (hc 1) (continuous_const.mul (hc 2)))
  have hne : {d : EuclideanSpace ℝ (Fin 3) |
      |d 0| < δ / 2 * |d 2| ∧ |d 1| < δ / 2 * |d 2|}.Nonempty :=
    ⟨EuclideanSpace.single 2 1, by simp [hδ], by simp [hδ]⟩
  obtain ⟨d, ⟨hd0, hd1⟩, -, hd, hd'⟩ := hdense.inter_open_nonempty _ hopen hne
  replace hd : ∀ x y s t, ∀ r : ℝ, r ≠ 0 → G x s - G y t = r • d →
      LinearIndependent ℝ ![deriv (G x) s, deriv (G y) t, d] := by
    intro x y s t r hr h
    have := hd (eq x) (eq y) s t r hr
    simp only [Equiv.symm_apply_apply] at this
    exact this h
  replace hd' : ∀ x y z s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → G x s - G y t = a • d →
      G y t - G z u ≠ b • d := by
    intro x y z s t u a b ha hb hab h
    have := hd' (eq x) (eq y) (eq z) s t u a b ha hb hab
    simp only [Equiv.symm_apply_apply] at this
    exact this h
  have hd2 : 0 < |d 2| := by
    by_contra h
    have h0 : |d 2| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
    rw [h0, mul_zero] at hd0
    exact absurd hd0 (not_lt.2 (abs_nonneg _))
  have hd2' : d 2 ≠ 0 := abs_pos.1 hd2
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), w = !₂[-(d 0 / d 2), -(d 1 / d 2), 0] :=
    ⟨_, rfl⟩
  have hw0 : w 0 = -(d 0 / d 2) := by simp [hw]
  have hw1 : w 1 = -(d 1 / d 2) := by simp [hw]
  have hw2 : w 2 = 0 := by simp [hw]
  have hnorm : ‖w‖ < δ := by
    have h0 : |w 0| < δ / 2 := by
      rw [hw0, abs_neg, abs_div, div_lt_iff₀ hd2]
      exact hd0
    have h1 : |w 1| < δ / 2 := by
      rw [hw1, abs_neg, abs_div, div_lt_iff₀ hd2]
      exact hd1
    have h2 := Knot.RegularProjection.norm_le_sum_abs w
    rw [hw2, abs_zero] at h2
    linarith
  refine ⟨w, hw2, hnorm, ?_⟩
  -- two points with the same shadow after the shear differ by a multiple of `d`
  have key : ∀ x y : EuclideanSpace ℝ (Fin 3),
      polygonShadow (x + x 2 • w) = polygonShadow (y + y 2 • w) →
        x - y = ((x 2 - y 2) / d 2) • d := by
    intro x y h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    simp only [polygonShadow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0, hw1] at h0 h1
    have e : ∀ c, x c + x 2 * -(d c / d 2) = y c + y 2 * -(d c / d 2) →
        x c - y c = (x 2 - y 2) / d 2 * d c := by
      intro c hc
      have e1 : (x 2 - y 2) / d 2 * d c = x 2 * (d c / d 2) - y 2 * (d c / d 2) := by ring
      linarith
    ext c
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases c
    · exact e 0 h0
    · exact e 1 h1
    · exact (div_mul_cancel₀ _ hd2').symm
  have hdiff : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (fun j i => v j i + v j i 2 • w) p) =
        polygonShadow (polygonPoint (fun j i => v j i + v j i 2 • w) q) →
        ∃ r : ℝ, r ≠ 0 ∧ polygonPoint v p - polygonPoint v q = r • d := by
    intro p hp q hq hpq h
    rw [polygonPoint_shear, polygonPoint_shear] at h
    have h1 := key _ _ h
    refine ⟨_, fun h0 => ?_, h1⟩
    rw [h0, zero_smul, sub_eq_zero] at h1
    exact hpq (hv hp hq h1)
  have hG : ∀ p, G (Sum.inl p.1) p.2 = polygonPoint v p := by
    rintro ⟨⟨j, i⟩, s⟩
    rw [hG₁, polygonPoint_eq]
    module
  have hderiv : ∀ e t, deriv (G (Sum.inl e)) t = v e.1 (e.2 + 1) - v e.1 e.2 := by
    intro e t
    rw [hG₁]
    simpa using (((hasDerivAt_id t).smul_const (v e.1 (e.2 + 1) - v e.1 e.2)).const_add
      (v e.1 e.2)).deriv
  refine exists_isDiagramOfPolygons_of_regular ?_ ?_ ?_
  · -- the shear is injective
    intro p hp q hq h
    rw [polygonPoint_shear, polygonPoint_shear] at h
    have h2 : polygonPoint v p 2 = polygonPoint v q 2 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      simpa [hw2] using this
    rw [h2] at h
    exact hv hp hq (add_right_cancel h)
  · intro p hp q hq hpq h
    obtain ⟨r, hr, hrd⟩ := hdiff p hp q hq hpq h
    constructor
    · -- no vertex lies over or under another point
      by_contra hcon
      have h0 : p.2 = 0 := le_antisymm (not_lt.1 hcon) hp.2.1
      have hp0 : polygonPoint v p = v p.1.1 p.1.2 := by
        obtain ⟨⟨j, i⟩, s⟩ := p
        obtain rfl : s = 0 := h0
        rw [polygonPoint_eq]
        simp
      have h1 := hd (Sum.inr p.1) (Sum.inl q.1) 0 q.2 r hr (by rw [hG₂, hG, ← hp0, hrd])
      apply h1.ne_zero 0
      rw [hG₂]
      simp
    · -- the shadows of the two edges cross
      intro hturn
      have h1 := hd (Sum.inl p.1) (Sum.inl q.1) p.2 q.2 r hr (by rw [hG, hG, hrd])
      rw [hderiv, hderiv, Fintype.linearIndependent_iff] at h1
      set A := v p.1.1 (p.1.2 + 1) - v p.1.1 p.1.2 with hA
      set B := v q.1.1 (q.1.2 + 1) - v q.1.1 q.1.2 with hB
      have hturn' : (A 0 + A 2 * w 0) * (B 1 + B 2 * w 1) -
          (A 1 + A 2 * w 1) * (B 0 + B 2 * w 0) = 0 := by
        rw [← hturn, hA, hB]
        simp only [polygonTurn, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      -- a combination of the two edge vectors with shadow zero after the shear is trivial
      have hcomb : ∀ α β : ℝ, α * (A 0 + A 2 * w 0) + β * (B 0 + B 2 * w 0) = 0 →
          α * (A 1 + A 2 * w 1) + β * (B 1 + B 2 * w 1) = 0 → α = 0 ∧ β = 0 := by
        intro α β e0 e1
        have h2 := key (α • A + β • B) 0 (by
          simp only [polygonShadow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          refine Prod.ext ?_ ?_
          · simp only
            linarith
          · simp only
            linarith)
        have h3 := h1 ![α, β, -(((α • A + β • B) 2 - (0 : EuclideanSpace ℝ (Fin 3)) 2) / d 2)] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
          rw [← h2]
          abel)
        exact ⟨h3 0, h3 1⟩
      obtain ⟨hB0, hA0⟩ := hcomb (B 0 + B 2 * w 0) (-(A 0 + A 2 * w 0)) (by ring)
        (by linear_combination -hturn')
      obtain ⟨hB1, hA1⟩ := hcomb (B 1 + B 2 * w 1) (-(A 1 + A 2 * w 1))
        (by linear_combination hturn') (by ring)
      exact one_ne_zero (hcomb 1 0 (by linarith) (by linarith)).1
  · intro p hp q hq q' hq' hpq hpq' h h'
    by_contra hqq'
    obtain ⟨r, hr, hrd⟩ := hdiff p hp q hq hpq h
    obtain ⟨r', hr', hrd'⟩ := hdiff q hq q' hq' hqq' (h.symm.trans h')
    obtain ⟨r'', hr'', hrd''⟩ := hdiff p hp q' hq' hpq' h'
    refine hd' (Sum.inl p.1) (Sum.inl q.1) (Sum.inl q'.1) p.2 q.2 q'.2 r r' hr hr' ?_
      (by rw [hG, hG, hrd]) (by rw [hG, hG, hrd'])
    intro h0
    have h1 : polygonPoint v p - polygonPoint v q' = (r + r') • d := by
      rw [add_smul, ← hrd, ← hrd']
      abel
    rw [h0, zero_smul, sub_eq_zero] at h1
    exact hpq' (hv hp hq' h1)

/-- The shear that moves every point `x` by the multiple `x 2 • w` of a horizontal vector `w` is
reached from the identity through shears, so the sheared polygonal link is ambient isotopic to the
given one. -/
theorem ambientIsotopic_polygonCarrier_shear {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) :
    Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier fun j i => v j i + v j i 2 • w) := by
  refine ⟨fun u =>
    { toFun := fun x => x + (u : ℝ) • (x 2 • w)
      invFun := fun x => x - (u : ℝ) • (x 2 • w)
      left_inv := fun x => by simp [hw]
      right_inv := fun x => by simp [hw]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin 3) =>
      p.2 + (p.1 : ℝ) • (p.2 2 • w)
    fun_prop
  · ext x
    simp
  · show (fun x : EuclideanSpace ℝ (Fin 3) => x + ((1 : unitInterval) : ℝ) • (x 2 • w)) ''
      polygonCarrier v = _
    unfold polygonCarrier
    rw [image_image]
    refine image_congr fun p _ => ?_
    rw [polygonPoint_shear, Set.Icc.coe_one, one_smul]

/-- **Every polygonal link has a diagram after a small move.**  The vertices of a polygonal link
can be moved by less than any given distance, through an ambient isotopy of the link, so that the
new polygonal link has a diagram. -/
theorem exists_near_isDiagramOfPolygons (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v' : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) (D : PD),
      (∀ j i, ‖v' j i - v j i‖ < δ) ∧
        Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v') ∧ D.IsDiagramOfPolygons v' := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ j i, |v j i 2| ≤ M := by
    refine ⟨1 + ∑ j, ∑ i, |v j i 2|, by positivity, fun j i => ?_⟩
    have h1 : |v j i 2| ≤ ∑ i, |v j i 2| :=
      Finset.single_le_sum (f := fun i => |v j i 2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |v j i 2| ≤ ∑ j, ∑ i, |v j i 2| :=
      Finset.single_le_sum (f := fun j => ∑ i, |v j i 2|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  obtain ⟨w, hw, hwδ, D, hD⟩ := exists_shear_isDiagramOfPolygons hv (div_pos hδ hM0)
  refine ⟨_, D, fun j i => ?_, ambientIsotopic_polygonCarrier_shear hw, hD⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [lt_div_iff₀ hM0] at hwδ
  calc |v j i 2| * ‖w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hM j i) (norm_nonneg w)
    _ = ‖w‖ * M := mul_comm _ _
    _ < δ := hwδ

end Regular

end Diagram
