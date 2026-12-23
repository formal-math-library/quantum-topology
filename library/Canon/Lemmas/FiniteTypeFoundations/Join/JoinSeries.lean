import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAComp
import Canon.Lemmas.FiniteTypeFoundations.Join.KernelSeries

/-!
# Joining is pairing with the series that joins

Among diagrams with coloured legs, joining intervals one or two at a time is the pairing, along
the colours of the pieces, with the series that joins.

## Main definitions and results

* `FiniteTypeFoundations.joinPlainSeries`: joining of series, read among open diagrams.
* `FiniteTypeFoundations.ofOpenSeries_joinPlainSeries`: it is this pairing.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram

variable {S Y : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] {c : S → List Y}
  (hc : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : S => false) c)

omit [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] in
/-- Gluing into a combination that reaches the skeleton everywhere is a pairing. -/
theorem ofOpenSpace_kernelGluing_of
    {x : TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ Submodule.span ℚ {x | ∃ E : TangleDiagram (S ⊕ Y),
      SkeletonReach E ∧ x = TangleSpace.of ℚ _ E}) (D : TangleDiagram Y) :
    ofOpenSpace S (kernelGluing Y (fun _ : S => SiteKind.asterisk) x (TangleSpace.of ℚ _ D)) =
      DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
        (DiagramSpace.pairing ℚ S Empty Y (openKernelHom S Y x)
          (DiagramSpace.of ℚ D.graph (gluedSite D))) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    rw [show openKernelHom S Y (TangleSpace.of ℚ _ E) = DiagramSpace.of ℚ E.graph E.site from
      openKernelLinear_of E]
    exact ofOpenSpace_kernelGluing_of_of hE D
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- A joined diagram is the pairing with the product of the factors of the components. -/
theorem ofOpenSpace_joinPlain_of (hlen : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, c s = [x, y])
    (D : TangleDiagram Y) :
    ofOpenSpace S (joinPlain hc (TangleSpace.of ℚ _ D)) =
      DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
        (DiagramSpace.pairing ℚ S Empty Y
          (openKernelHom S Y
            ((Finset.univ : Finset S).toList.map fun s => sitePiece D.numLegs s (c s)).prod)
          (DiagramSpace.of ℚ D.graph (gluedSite D))) := by
  rw [joinPlain_of, map_smul,
    ofOpenSpace_kernelGluing_of (kernelPreimage_mem_span_skeletonReach hc D),
    ← smul_kernelPreimage_eq_prod hc hlen D]
  simp only [map_smul, LinearMap.smul_apply]

omit [Fintype S] [DecidableEq S] in
/-- Mixed diagrams with `n y` legs of every colour `y`. -/
abbrev colourLegs {κ : S ⊕ Y → SiteKind} (n : Y → ℕ) : Submodule ℚ (TangleSpace ℚ κ) :=
  TangleSpace.legSpan κ fun m => ∀ y, m (Sum.inr y) = n y

omit [Fintype S] [Fintype Y] in
/-- A power of a chord has its feet. -/
theorem chordClass_pow_mem_colourLegs {κ : S ⊕ Y → SiteKind}
    [Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] (p : S × Y) :
    ∀ m : ℕ, chordClass ℚ κ p ^ m ∈ colourLegs (κ := κ) (Pi.single p.2 m)
  | 0 => by
    rw [pow_zero, TangleSpace.stack_one_def]
    exact TangleSpace.of_mem_legSpan _ fun y => by simp [TangleDiagram.numLegs, TangleDiagram.empty]
  | m + 1 => by
    rw [pow_succ]
    refine TangleSpace.mul_mem_legSpan (chordClass_pow_mem_colourLegs p m)
      (TangleSpace.of_mem_legSpan (P := fun m => ∀ y, m (Sum.inr y) = (Pi.single p.2 1 : Y → ℕ) y)
        (chordTo p) fun y => ?_) fun a b ha hb y => by
          rw [Pi.add_apply, ha, hb, Pi.single_add, Pi.add_apply]
    change (((if (Sum.inr y : S ⊕ Y) = Sum.inr p.2 then [0] else []) ++
      if (Sum.inr y : S ⊕ Y) = Sum.inl p.1 then [1] else [] : List (Fin 2))).length = _
    rw [if_neg (Sum.inr_ne_inl (a := p.1) (b := y))]
    by_cases h : y = p.2
    · subst h
      simp
    · simp [h]

omit [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y] in
/-- A product of such combinations has the sum of the numbers. -/
theorem list_prod_mem_colourLegs {κ : S ⊕ Y → SiteKind}
    [Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] {ι : Type} (l : List ι)
    (f : ι → TangleSpace ℚ κ) (v : ι → Y → ℕ) (h : ∀ i ∈ l, f i ∈ colourLegs (κ := κ) (v i)) :
    (l.map f).prod ∈ colourLegs (κ := κ) (l.map v).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    rw [TangleSpace.stack_one_def]
    exact TangleSpace.of_mem_legSpan _ fun y => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact TangleSpace.mul_mem_legSpan (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) fun a b ha hb y => by
        rw [Pi.add_apply, Pi.add_apply, ha, hb]

include hc in
/-- The product of the factors has `n y` legs of every colour `y`. -/
theorem prod_sitePiece_mem_colourLegs (hlen : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, c s = [x, y])
    (n : Y → ℕ) :
    ((Finset.univ : Finset S).toList.map fun s => sitePiece n s (c s)).prod ∈ colourLegs n := by
  set P := ((Finset.univ : Finset S).toList.map fun s => sitePiece n s (c s)).prod with hP
  have hlen' : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, x ≠ y ∧ c s = [x, y] := fun s => by
    rcases hlen s with h | ⟨x, y, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, y, ?_, h⟩
      have := hc.toIsCutting.nodup s
      simpa [h] using this
  have hmem : kernelSymmetrization P ∈
      colourLegs (κ := kernelKinds (skeletonKinds fun _ : S => false)) n := by
    rw [hP, (kernelSymmetrization_prod_sitePiece n c _ (Finset.nodup_toList _)).2]
    have hsum : (((Finset.univ : Finset S).toList.map fun s =>
        ((c s).map fun y => (Pi.single y (n y) : Y → ℕ)).sum)).sum = n := by
      refine Eq.trans ?_ (Finset.univ_sum_single n)
      rw [← Finset.sum_map_toList _ fun y => (Pi.single y (n y) : Y → ℕ),
        ← ((perm_flatMap_univ hc).map _).sum_eq, List.map_flatMap, List.flatMap_def,
        List.sum_flatten, List.map_map]
      rfl
    conv => arg 1; arg 1; rw [← hsum]
    refine list_prod_mem_colourLegs _ _ _ fun s _ => ?_
    rw [kernelSymmetrization_sitePiece n s (c s) (hlen' s)]
    exact Submodule.smul_mem _ _ (list_prod_mem_colourLegs _ _ _ fun y _ =>
      chordClass_pow_mem_colourLegs (s, y) (n y))
  rw [← (kernelEquiv S Y).symm_apply_apply P, kernelEquiv_apply]
  exact symmetrizationEquiv_symm_mem_span _ _ _ _
    (P := fun E : TangleDiagram (S ⊕ Y) => ∀ y, E.numLegs (Sum.inr y) = n y)
    (fun E t p q hpq hE ht _ hq y => by
      refine (numLegs_fuse_of_notMem E p q hpq (Sum.inr y) fun hy => ?_).trans (hE y)
      exact E.legs_disjoint t (Sum.inr y) (fun e => by simp [e, skeletonSites] at ht) hq hy)
    hmem

omit [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] in
/-- Only diagrams with the same numbers of glued legs pair. -/
theorem pairing_openKernelHom_eq_zero {n : Y → ℕ} {D : TangleDiagram Y} (h : n ≠ D.numLegs)
    {x : TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk)}
    (hx : x ∈ colourLegs n) :
    DiagramSpace.pairing ℚ S Empty Y (openKernelHom S Y x)
      (DiagramSpace.of ℚ D.graph (gluedSite D)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    have := Fintype.ofFinite (DiagramSpace.ColourBijection E.site (gluedSite D))
    rw [show openKernelHom S Y (TangleSpace.of ℚ _ E) = DiagramSpace.of ℚ E.graph E.site from
      openKernelLinear_of E, DiagramSpace.pairing_of_of]
    refine Finset.sum_eq_zero fun ψ _ => absurd (funext fun y => ?_) h
    rw [← hE y]
    refine (List.Perm.length_eq ?_).trans (List.length_map (bijectionEmb ψ))
    refine (List.perm_ext_iff_of_nodup (E.legs_nodup _)
      ((D.legs_nodup y).map (bijectionEmb ψ).injective)).mpr fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hr : (E.site z).isRight := by rw [E.site_eq_of_mem hz]; rfl
      refine List.mem_map.mpr ⟨_, ?_, exists_bijectionEmb_eq ψ hr⟩
      have hs := site_bijectionEmb ψ (ψ.1 ⟨z, hr⟩).1
      rw [exists_bijectionEmb_eq ψ hr, E.site_eq_of_mem hz] at hs
      exact Sum.inr_injective hs ▸ D.mem_legs_site _
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
      exact mem_bijectionEmb ψ y l hl
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- The pairing with one term of the series that joins. -/
theorem recolour_pairing_component_kernelSeries
    (hlen : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, c s = [x, y]) (D : TangleDiagram Y) (i : ℕ) :
    DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
      (DiagramSpace.pairing ℚ S Empty Y (GradedCompletion.component _ i (kernelSeries c))
        (DiagramSpace.of ℚ D.graph (gluedSite D))) =
      if i = ∑ y, D.numLegs y then ofOpenSpace S (joinPlain hc (TangleSpace.of ℚ _ D)) else 0 := by
  rw [component_kernelSeries hc hlen, map_sum, LinearMap.sum_apply, map_sum]
  split_ifs with hi
  · rw [Finset.sum_eq_single D.numLegs]
    · exact (ofOpenSpace_joinPlain_of hc hlen D).symm
    · intro n _ hne
      rw [pairing_openKernelHom_eq_zero hne (prod_sitePiece_mem_colourLegs hc hlen n), map_zero]
    · intro h
      exact absurd (Finset.mem_piAntidiag.mpr ⟨hi.symm, fun y _ => Finset.mem_univ y⟩) h
  · refine Finset.sum_eq_zero fun n hn => ?_
    rw [pairing_openKernelHom_eq_zero (fun e => ?_) (prod_sitePiece_mem_colourLegs hc hlen n),
      map_zero]
    exact hi (e ▸ (Finset.mem_piAntidiag.mp hn).1).symm

/-- Joining of series, read among open diagrams. -/
def joinPlainSeries
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))) :
    GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : S => SiteKind.asterisk)) :=
  ⟨fun d => joinPlain hc (G.1 d), fun d => joinPlain_mem_degreePart hc (G.2 d)⟩

/-- **Joining is pairing with the series that joins.** -/
theorem ofOpenSeries_joinPlainSeries (hlen : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, c s = [x, y])
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))) :
    ofOpenSeries S (joinPlainSeries hc G) =
      JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
        (JacobiSeries.pairing ℚ S Empty Y (kernelSeries c)
          (JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries Y G))) := by
  have hterm : ∀ (j : ℕ) (x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)),
      x ∈ TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk) j →
      (∀ i, DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
          (DiagramSpace.pairing ℚ S Empty Y (GradedCompletion.component _ i (kernelSeries c))
            (DiagramSpace.recolour ℚ Sum.inr (ofOpenSpace Y x))) ∈
          DiagramSpace.degreePart ℚ S j) ∧
        ∑ i ∈ Finset.range (7 * j + 1), DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
          (DiagramSpace.pairing ℚ S Empty Y (GradedCompletion.component _ i (kernelSeries c))
            (DiagramSpace.recolour ℚ Sum.inr (ofOpenSpace Y x))) =
          ofOpenSpace S (joinPlain hc x) := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      simp only [ofOpenSpace_of, DiagramSpace.recolour_of]
      simp only [recolour_pairing_component_kernelSeries hc hlen D]
      refine ⟨fun i => ?_, ?_⟩
      · split_ifs
        · exact ofOpenSpace_mem_degreePart
            (joinPlain_mem_degreePart hc (Submodule.subset_span ⟨D, hD, rfl⟩))
        · exact Submodule.zero_mem _
      · rw [Finset.sum_ite_eq', if_pos]
        obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices D.graph
        rw [TangleDiagram.degree] at hD
        rw [Finset.mem_range, TangleSpace.sum_numLegs_eq_card]
        omega
    | zero => exact ⟨fun i => by simp, by simp⟩
    | add a b _ _ ha hb =>
      refine ⟨fun i => ?_, ?_⟩
      · simp only [map_add]
        exact add_mem (ha.1 i) (hb.1 i)
      · simp only [map_add, Finset.sum_add_distrib, ha.2, hb.2]
    | smul r a _ ha =>
      refine ⟨fun i => ?_, ?_⟩
      · simp only [map_smul]
        exact Submodule.smul_mem _ r (ha.1 i)
      · simp only [map_smul, ← Finset.smul_sum, ha.2]
  refine GradedCompletion.ext fun n => ?_
  rw [component_ofOpenSeries, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing, ← DiagramSpace.degreeProj_recolour, map_sum, map_sum]
  simp only [map_sum, JacobiSeries.recolour, GradedCompletion.component_map,
    component_ofOpenSeries]
  rw [Finset.sum_comm, Finset.sum_eq_single n]
  · rw [← map_sum, (hterm n (G.1 n) (G.2 n)).2]
    exact (DiagramSpace.degreeProj_eq_self
      (ofOpenSpace_mem_degreePart (joinPlain_mem_degreePart hc (G.2 n)))).symm
  · intro j _ hj
    exact Finset.sum_eq_zero fun i _ =>
      DiagramSpace.degreeProj_eq_zero hj ((hterm j (G.1 j) (G.2 j)).1 i)
  · intro hn
    exact absurd (Finset.mem_range.mpr (by omega)) hn

end FiniteTypeFoundations

end
