/-
Closed ribbons of a diagram with new parametrisations.
-/
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# Closed ribbons with new parametrisations

When the figure of a closed diagram consists of some framed closed curves and a part that stays
away from them, each curve is one annulus of the diagram, and this annulus may be given the
parametrisation and the framing of the curve without changing the figure.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.exists_reparametrised`: the reparametrised diagram.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A morphism between transported objects is the same arrow. -/
private theorem arrow_eqToHom {P P' Q Q' : C} (h : P' = P) (h' : Q = Q') (f : P ⟶ Q) :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

/-- The union of the figures of framed curves, each directed along its parameter. -/
def curvesFigure {n : ℕ} (γ ν : Fin n → ℝ → ℝ × ℝ × ℝ) (X : Fin n → C) : Figure C :=
  (⋃ i, (curveFigure (γ i) (ν i) 1 (X i)).1, ∅)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_range_of_mem_curvesFigure {n : ℕ} {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} {X : Fin n → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (curvesFigure γ ν X).1) :
    ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = γ i s := by
  obtain ⟨i, s, hs, a, -, b, -, c, rfl⟩ := mem_iUnion.1 hz
  exact ⟨i, s, hs, rfl⟩

variable {Γ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {m : ℕ}
  {S N : Fin m → ℝ → ℝ × ℝ × ℝ} {X : Fin m → C} {F : Figure C} {K : Set (ℝ × ℝ × ℝ)}

private theorem not_free (b : Fin Γ.graph.ribbons × Bool) : ¬ Γ.graph.IsFree b := fun h => by
  obtain ⟨top, a, ha, -⟩ := Γ.free_end b h
  cases top <;> simp [Boundary.empty] at ha

/-- **Each curve is one annulus** of the diagram. -/
theorem exists_annulus_eq (hS : IsLoopSystem S N) (hΓ : Γ.figure = curvesFigure S N X ⊔ F)
    (hK : IsClosed K) (hFK : ∀ z ∈ F.1, z.1 ∈ K) (hKS : ∀ i s, S i s ∉ K)
    (hF₂ : ∀ w ∈ F.2, ∀ q i s, w.1 q ≠ S i s) (i : Fin m) :
    ∃ r, Γ.graph.annular r = true ∧ Γ.strand r '' Icc 0 1 = S i '' Icc 0 1 ∧
      Γ.colouring.ribbon r = X i := by
  have hcl : ∀ j, IsClosed (S j '' Icc 0 1) := fun j =>
    (isCompact_Icc.image (hS.strand_contDiff j).continuous).isClosed
  have hpts : ∀ r, Γ.strand r '' Icc 0 1 ⊆
      S i '' Icc 0 1 ∪ (K ∪ ⋃ j, ⋃ _ : j ≠ i, S j '' Icc 0 1) := by
    rintro r _ ⟨s, hs, rfl⟩
    have hz : (Γ.strand r s, (1 * outward (Γ.graph.dir r)) • deriv (Γ.strand r) s,
        (1 : ℝ) • Γ.framing r s + (0 : ℝ) • deriv (Γ.strand r) s, Γ.colouring.ribbon r) ∈
        Γ.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hΓ] at hz
    rcases hz with hz | hz
    · obtain ⟨j, t, ht, e⟩ := mem_range_of_mem_curvesFigure hz
      by_cases hj : j = i
      · exact Or.inl ⟨t, ht, by subst hj; exact e.symm⟩
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hj, t, ht, e.symm⟩))
    · exact Or.inr (Or.inl (hFK _ hz))
  have hsep : ∀ p ∈ S i '' Icc 0 1, p ∉ K ∪ ⋃ j, ⋃ _ : j ≠ i, S j '' Icc 0 1 := by
    rintro _ ⟨s, hs, rfl⟩ (h | h)
    · exact hKS i s h
    · obtain ⟨j, hj, t, ht, e⟩ := mem_iUnion₂.1 h
      exact hj (hS.injective j i t ht s hs e).1
  have hinside : ∀ r, (∃ s ∈ Icc (0 : ℝ) 1, Γ.strand r s ∈ S i '' Icc 0 1) →
      Γ.strand r '' Icc 0 1 ⊆ S i '' Icc 0 1 := by
    rintro r ⟨s, hs, hmem⟩
    have hd : Γ.strand r '' Icc 0 1 ∩
        (S i '' Icc 0 1 ∩ (K ∪ ⋃ j, ⋃ _ : j ≠ i, S j '' Icc 0 1)) = ∅ :=
      eq_empty_of_forall_notMem fun p hp => hsep p hp.2.1 hp.2.2
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image _ (Γ.strand_contDiff r).continuous.continuousOn)) _ _ (hcl i)
      (hK.union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hcl j))
      (hpts r) hd).resolve_right fun h => ?_
    exact hsep _ hmem (h (mem_image_of_mem _ hs))
  have hz : (S i 0, (1 * (1 : ℝ)) • deriv (S i) 0, (1 : ℝ) • N i 0 + (0 : ℝ) • deriv (S i) 0, X i)
      ∈ Γ.figure.1 := by
    rw [hΓ]
    exact Or.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩)
  obtain ⟨r, s, hs, a, -, b, -, c, e⟩ := hz
  have e₁ : S i 0 = Γ.strand r s := congrArg Prod.fst e
  have hr := hinside r ⟨s, hs, e₁ ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩
  refine ⟨r, ?_, ?_, (congrArg (fun z => z.2.2.2) e).symm⟩
  · by_contra h
    have hann : Γ.graph.annular r = false := by simpa using h
    have hleg := not_free (r, false)
    simp only [RibbonGraphB.IsFree, hann, true_and, not_forall, not_not] at hleg
    obtain ⟨d, top, hd⟩ := hleg
    obtain ⟨xs, -, hxs, hfor⟩ := Γ.legs_attached d top
    obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hd
    have hlen := hfor.length_eq
    have hat := List.Forall₂.get hfor hk (hlen ▸ hk)
    simp only [List.get_eq_getElem, hk'] at hat
    have hq : (xs[k]'(hlen ▸ hk), level top) ∈ unitSquare := by
      have h₁ := hxs _ (List.getElem_mem (hlen ▸ hk))
      refine ⟨⟨h₁.1.le, h₁.2.le⟩, ?_⟩
      cases top <;> simp [level]
    have hw : (unitSquare.domRestrict (Γ.plaque d), Arrow.mk (Γ.colouring.coupon d)) ∈ F.2 := by
      have h₀ : (unitSquare.domRestrict (Γ.plaque d), Arrow.mk (Γ.colouring.coupon d)) ∈
          Γ.figure.2 := ⟨d, rfl⟩
      rw [hΓ] at h₀
      exact h₀.resolve_left id
    obtain ⟨t, -, et⟩ := hr (mem_image_of_mem _ (show level false ∈ Icc (0 : ℝ) 1 by simp [level]))
    exact hF₂ _ hw ⟨_, hq⟩ i t (hat.1.symm.trans et.symm)
  · refine hr.antisymm ?_
    have hP : S i '' Icc 0 1 ⊆
        Γ.strand r '' Icc 0 1 ∪ ⋃ r', ⋃ _ : r' ≠ r, Γ.strand r' '' Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      have hz' : (S i t, (1 * (1 : ℝ)) • deriv (S i) t,
          (1 : ℝ) • N i t + (0 : ℝ) • deriv (S i) t, X i) ∈ Γ.figure.1 := by
        rw [hΓ]
        exact Or.inl (mem_iUnion.2 ⟨i, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩)
      obtain ⟨r', s', hs', a', -, b', -, c', e'⟩ := hz'
      by_cases h : r' = r
      · exact Or.inl ⟨s', hs', by subst h; exact (congrArg Prod.fst e').symm⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨r', h, s', hs', (congrArg Prod.fst e').symm⟩)
    have hd : S i '' Icc 0 1 ∩ (Γ.strand r '' Icc 0 1 ∩
        ⋃ r', ⋃ _ : r' ≠ r, Γ.strand r' '' Icc 0 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨-, ⟨s₁, hs₁, rfl⟩, h₂⟩ := hp
      obtain ⟨r', h', s₂, hs₂, e'⟩ := mem_iUnion₂.1 h₂
      exact h' (Γ.strand_injective r' r s₂ s₁ hs₂ hs₁ e').1
    have hclΓ : ∀ r', IsClosed (Γ.strand r' '' Icc 0 1) := fun r' =>
      (isCompact_Icc.image (Γ.strand_contDiff r').continuous).isClosed
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image _ (hS.strand_contDiff i).continuous.continuousOn)) _ _ (hclΓ r)
      (isClosed_iUnion_of_finite fun r' => isClosed_iUnion_of_finite fun _ => hclΓ r') hP
      hd).resolve_right fun h => ?_
    obtain ⟨r', h', s', hs', e'⟩ :=
      mem_iUnion₂.1 (h (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))
    exact h' (Γ.strand_injective r' r s' s hs' hs (e'.trans e₁)).1

/-- **Annuli with new parametrisations.** A closed diagram whose figure is that of framed closed
curves and a part off them has the figure of a diagram with these curves as annuli. -/
theorem exists_reparametrised (hS : IsLoopSystem S N) (hΓ : Γ.figure = curvesFigure S N X ⊔ F)
    (hK : IsClosed K) (hFK : ∀ z ∈ F.1, z.1 ∈ K) (hKS : ∀ i s, S i s ∉ K)
    (hF₂ : ∀ w ∈ F.2, ∀ q i s, w.1 q ≠ S i s) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin m → Fin Λ.graph.ribbons), Function.Injective κ ∧
      (∀ i, Λ.graph.annular (κ i) = true ∧ Λ.graph.dir (κ i) = true ∧ Λ.strand (κ i) = S i ∧
        Λ.framing (κ i) = N i) ∧
      Λ.figure = Γ.figure ∧
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) = F := by
  classical
  choose κ hann himg hcol using exists_annulus_eq hS hΓ hK hFK hKS hF₂
  have hP : ∀ {i j s}, s ∈ Icc (0 : ℝ) 1 → S i s ∈ S j '' Icc 0 1 → i = j := by
    rintro i j s hs ⟨t, ht, e⟩
    exact (hS.injective j i t ht s hs e).1.symm
  have hκ : Function.Injective κ := fun i j h => by
    refine hP (left_mem_Icc.2 zero_le_one) ?_
    rw [← himg j, ← h, himg i]
    exact mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
  set G : RibbonGraphB := { Γ.graph with dir := fun r => decide (r ∈ range κ) || Γ.graph.dir r }
  set S' : Fin Γ.graph.ribbons → ℝ → ℝ × ℝ × ℝ := Function.extend κ S Γ.strand with hS'
  set N' : Fin Γ.graph.ribbons → ℝ → ℝ × ℝ × ℝ := Function.extend κ N Γ.framing with hN'
  have hκ₁ : ∀ i, S' (κ i) = S i ∧ N' (κ i) = N i ∧ G.dir (κ i) = true := fun i =>
    ⟨hκ.extend_apply _ _ i, hκ.extend_apply _ _ i, by simp [G]⟩
  have hκ₂ : ∀ r, r ∉ range κ →
      S' r = Γ.strand r ∧ N' r = Γ.framing r ∧ G.dir r = Γ.graph.dir r :=
    fun r hr => ⟨Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr, by
      simp [G, hr]⟩
  have hleg : ∀ {r e c top}, (r, e) ∈ Γ.graph.legs c top → r ∉ range κ := by
    rintro _ e c top h ⟨i, rfl⟩
    exact Γ.graph.annular_not_leg _ e c top (hann i) h
  have himg' : ∀ r, S' r '' Icc 0 1 = Γ.strand r '' Icc 0 1 := fun r => by
    by_cases hr : r ∈ range κ
    · obtain ⟨i, rfl⟩ := hr
      rw [(hκ₁ i).1, himg i]
    · rw [(hκ₂ r hr).1]
  have hbase : ∀ c top, G.baseColour Γ.colouring.ribbon c top =
      Γ.graph.baseColour Γ.colouring.ribbon c top := fun c top => by
    unfold RibbonGraphB.baseColour
    refine congrArg _ (List.map_congr_left fun b hb => ?_)
    simp only [RibbonGraphB.legColour, RibbonGraphB.upward, (hκ₂ b.1 (hleg hb)).2.2]
    rfl
  let Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    { graph := G
      colouring := ⟨Γ.colouring.ribbon,
        fun c => eqToHom (hbase c false) ≫ Γ.colouring.coupon c ≫ eqToHom (hbase c true).symm⟩
      strand := S'
      framing := N'
      plaque := Γ.plaque
      boundary_covered := fun top a ha => by cases top <;> simp [Boundary.empty] at ha
      plaque_upward := Γ.plaque_upward
      strand_contDiff := fun r => by
        by_cases hr : r ∈ range κ
        · obtain ⟨i, rfl⟩ := hr
          rw [(hκ₁ i).1]
          exact hS.strand_contDiff i
        · rw [(hκ₂ r hr).1]
          exact Γ.strand_contDiff r
      framing_contDiff := fun r => by
        by_cases hr : r ∈ range κ
        · obtain ⟨i, rfl⟩ := hr
          rw [(hκ₁ i).2.1]
          exact hS.framing_contDiff i
        · rw [(hκ₂ r hr).2.1]
          exact Γ.framing_contDiff r
      plaque_contDiff := Γ.plaque_contDiff
      framing_independent := fun r s hs => by
        by_cases hr : r ∈ range κ
        · obtain ⟨i, rfl⟩ := hr
          rw [(hκ₁ i).1, (hκ₁ i).2.1]
          exact hS.independent i s hs
        · rw [(hκ₂ r hr).1, (hκ₂ r hr).2.1]
          exact Γ.framing_independent r s hs
      plaque_immersion := Γ.plaque_immersion
      annular_periodic := fun r h => by
        by_cases hr : r ∈ range κ
        · obtain ⟨i, rfl⟩ := hr
          rw [(hκ₁ i).1, (hκ₁ i).2.1]
          exact hS.periodic i
        · rw [(hκ₂ r hr).1, (hκ₂ r hr).2.1]
          exact Γ.annular_periodic r h
      strand_injective := fun r r' s s' hs hs' h => by
        have hrr : r = r' := by
          have h₁ := himg' r ▸ mem_image_of_mem (S' r) hs
          have h₂ := himg' r' ▸ mem_image_of_mem (S' r') hs'
          obtain ⟨t, ht, et⟩ := h₁
          obtain ⟨t', ht', et'⟩ := h₂
          exact (Γ.strand_injective r r' t t' ht ht' (by rw [et, et', h])).1
        subst hrr
        refine ⟨rfl, ?_⟩
        by_cases hr : r ∈ range κ
        · obtain ⟨i, rfl⟩ := hr
          rw [(hκ₁ i).1] at h
          exact (hS.injective i i s hs s' hs' h).2.imp id fun h₁ => ⟨hann i, h₁⟩
        · rw [(hκ₂ r hr).1] at h
          exact (Γ.strand_injective r r s s' hs hs' h).2
      plaque_injective := Γ.plaque_injective
      strand_plaque := fun r c s q hs hq h => by
        by_cases hr : r ∈ range κ
        · obtain ⟨i, rfl⟩ := hr
          have h₁ := himg' (κ i) ▸ mem_image_of_mem (S' (κ i)) hs
          obtain ⟨t, ht, et⟩ := h₁
          obtain ⟨e, top, hmem, -⟩ := Γ.strand_plaque (κ i) c t q ht hq (et.trans h)
          exact absurd ⟨i, rfl⟩ (hleg hmem)
        · rw [(hκ₂ r hr).1] at h
          exact Γ.strand_plaque r c s q hs hq h
      legs_attached := fun c top => by
        obtain ⟨xs, h₁, h₂, h₃⟩ := Γ.legs_attached c top
        refine ⟨xs, h₁, h₂, ?_⟩
        have hmem : ∀ b ∈ Γ.graph.legs c top, b.1 ∉ range κ := fun b hb => hleg hb
        change List.Forall₂ _ (Γ.graph.legs c top) xs
        clear h₁ h₂
        revert h₃ hmem
        generalize Γ.graph.legs c top = l
        intro h₃ hmem
        induction h₃ with
        | nil => exact List.Forall₂.nil
        | cons hbx _ ih =>
          refine List.Forall₂.cons ?_ (ih fun b' hb' => hmem b' (List.mem_cons_of_mem _ hb'))
          rw [(hκ₂ _ (hmem _ List.mem_cons_self)).1, (hκ₂ _ (hmem _ List.mem_cons_self)).2.1]
          exact hbx
      strand_mem_openCube := fun r s hs _ => by
        obtain ⟨t, ht, et⟩ := himg' r ▸ mem_image_of_mem (S' r) hs
        rw [← et]
        exact Γ.strand_mem_openCube r t ht fun e he => absurd he (not_free _)
      plaque_mem_openCube := Γ.plaque_mem_openCube
      free_end := fun b hb => absurd hb (not_free b) }
  have hpiece : ∀ i z, z ∈ Γ.figure.1 → z.1 ∈ S i '' Icc 0 1 →
      z ∈ (curveFigure (S i) (N i) 1 (X i)).1 := by
    intro i z hz hzi
    rw [hΓ] at hz
    rcases hz with hz | hz
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      obtain ⟨s, hs, a, ha, b, hb, c, rfl⟩ := hj
      obtain rfl := hP hs hzi
      exact ⟨s, hs, a, ha, b, hb, c, rfl⟩
    · obtain ⟨t, -, et⟩ := hzi
      exact absurd (et ▸ hFK _ hz) (hKS i t)
  have hfig₁ : Λ.figure.1 = Γ.figure.1 := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      by_cases hr : r ∈ range κ
      · obtain ⟨i, rfl⟩ := hr
        rw [hΓ]
        refine Or.inl (mem_iUnion.2 ⟨i, s, hs, a, ha, b, hb, c, ?_⟩)
        simp only [Λ, hκ₁, hcol, outward, if_true, mul_one]
      · exact ⟨r, s, hs, a, ha, b, hb, c, by simp only [Λ, hκ₂ r hr]⟩
    · intro z hz
      obtain ⟨r, s, hs, a, ha, b, hb, c, e⟩ := hz
      by_cases hr : r ∈ range κ
      · obtain ⟨i, rfl⟩ := hr
        have hzi : z.1 ∈ S i '' Icc 0 1 := by
          rw [← himg i, e]
          exact mem_image_of_mem _ hs
        obtain ⟨s', hs', a', ha', b', hb', c', rfl⟩ :=
          hpiece i z ⟨κ i, s, hs, a, ha, b, hb, c, e⟩ hzi
        exact ⟨κ i, s', hs', a', ha', b', hb', c', by
          simp only [Λ, hκ₁, hcol, outward, if_true, mul_one]⟩
      · exact ⟨r, s, hs, a, ha, b, hb, c, by simp only [Λ, hκ₂ r hr]; exact e⟩
  have hfig : Λ.figure = Γ.figure := Prod.ext hfig₁ (congrArg range (funext fun c =>
    Prod.ext rfl (arrow_eqToHom (hbase c false) (hbase c true).symm (Γ.colouring.coupon c))))
  refine ⟨Λ, κ, hκ, fun i => ⟨hann i, (hκ₁ i).2.2, (hκ₁ i).1, (hκ₁ i).2.1⟩, hfig, ?_⟩
  have hper : ∀ i s, S i s = S i (Int.fract s) := fun i s => by
    conv_lhs => rw [← Int.fract_add_floor s]
    simpa using (hS.periodic i).1.int_mul ⌊s⌋ (Int.fract s)
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨?_, fun i s e => ?_⟩⟩) ?_
  · rintro ⟨hz, hne⟩
    rw [hfig, hΓ] at hz
    rcases hz with hz | hz
    · obtain ⟨i, s, -, e⟩ := mem_range_of_mem_curvesFigure hz
      exact absurd (e.trans (congrFun (hκ₁ i).1 s).symm) (hne i s)
    · exact hz
  · rw [hfig, hΓ]
    exact Or.inr hz
  · exact hKS i s ((show z.1 = S i s from e.trans (congrFun (hκ₁ i).1 s)) ▸ hFK _ hz)
  · rw [hfig, hΓ]
    exact empty_union _

end DefectTQFT.SurgeryHQFT.OpenBook

end
