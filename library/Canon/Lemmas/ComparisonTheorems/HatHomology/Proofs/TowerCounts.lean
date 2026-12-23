/-
The classes of a grid with tubes and belts are rectangles of the grid.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltTower
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.GridCounts
import Canon.Lemmas.ComparisonTheorems.HatHomology.TubeClasses
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# The classes of a grid with tubes and belts

Let tubes join squares with an `O` of the torus diagram of a grid, and let belt pairs be added, with
fingers to the squares with an `X`.  Then the nonnegative classes off the basepoints of the larger
diagram are those of the grid diagram.

## Main results

* `ComparisonTheorems.HatHomology.BeltTower.hasGridClasses`: the classes are those of the grid.
* `ComparisonTheorems.HatHomology.BeltTower.isAdmissible`: the larger diagram is admissible.
-/

noncomputable section

open Set Filter Topology Equiv Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Grid
  FloerAnalysis.BP FurtherNotions.KnotFloer
open Grid (EmptyRectB)

namespace ComparisonTheorems.HatHomology

/-- The complement of the circles of a diagram is dense. -/
theorem dense_offCurves (D : PointedDiagram) :
    Dense (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  rw [offCurves, compl_union]
  exact (dense_compl_iUnion_range D.isCurveFamily_lower).inter_of_isOpen_left
    (dense_compl_iUnion_range D.isCurveFamily_upper) (PairData.isClosed_circleSet D).1.isOpen_compl

variable {n : ℕ} (G : Grid.Diagram n) (hn : n ≠ 0)

/-- The nonnegative classes of index one of the torus diagram are empty rectangles. -/
theorem exists_rect_of_hasClass {x y : Perm (Fin n)} {g : AngleTorus → ℤ}
    (hg : HasClass (torusDiagram G hn) (gridGenerators n x).1 (gridGenerators n y).1 g 1)
    (h0 : ∀ p, 0 ≤ cellValue n g p) :
    ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = cellValue n g := by
  obtain ⟨φ, hφ, hμ⟩ := hg
  have h4 : 4 * (1 : ℤ) = pointSum (cellValue n g) x + pointSum (cellValue n g) y :=
    index_eq_pointSum (G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩) (fun x y φ μ f hμ hf =>
      (torusDiagram G hn).maslovIndex_eq_measures (gridGenerators n x) (gridGenerators n y) hμ hf)
      hμ hφ
  have h5 : pointSum (cellValue n g) x + pointSum (cellValue n g) y = 4 := by omega
  exact (existsUnique_emptyRectB_chain_eq (cornerDiff_cellValue_eq hφ) h0 h5).exists

/-- Every empty rectangle is a class of index one of the torus diagram. -/
theorem exists_hasClass_of_rect (r : EmptyRectB n) : ∃ g : AngleTorus → ℤ,
    HasClass (torusDiagram G hn) (gridGenerators n r.src).1 (gridGenerators n r.tgt).1 g 1 ∧
      cellValue n g = r.rect.chain := by
  obtain ⟨φ, hφ⟩ := exists_class_cellValue_eq_chain r
  obtain ⟨g, hg⟩ := exists_isDomain φ
  exact ⟨g, ⟨φ, hg, FarFloer.Signs.isMaslovIndex_one_of_chain G hn r hg (hφ g hg)⟩, hφ g hg⟩

variable {G hn}

/-- The domain of a class of the torus diagram is constant on the squares. -/
theorem eq_cellValue_of_hasClass {x y : Perm (Fin n)} {g : AngleTorus → ℤ} {μ : ℤ}
    (hg : HasClass (torusDiagram G hn) (gridGenerators n x).1 (gridGenerators n y).1 g μ)
    {i j : Fin n} {q : AngleTorus} (hq : q ∈ openSquare n i j) : g q = cellValue n g (i, j) := by
  obtain ⟨φ, hφ, -⟩ := hg
  exact eq_cellValue_of_isDomain hφ i j q hq

variable {E R : PointedDiagram} {Z : Set R.Surface}
  {f : OpenPartialHomeomorph (torusDiagram G hn).Surface E.Surface}

/-- The squares without an `O` stay when tubes join squares with an `O`. -/
theorem IsTubeSum.openSquare_subset_source (hf : IsTubeSum f) {p : Fin n × Fin n}
    (hp : G.O p.1 ≠ p.2) : openSquare n p.1 p.2 ⊆ f.source := fun q hq => by_contra fun hqs => by
  obtain ⟨m, rfl⟩ := hf.compl_source_subset hqs
  obtain ⟨h1, h2⟩ := eq_of_mem_openSquare (squareCentre_mem_openSquare m (G.O m)) hq
  exact hp (h1 ▸ h2)

/-- A point off the circles of the diagram with tubes comes from a square or lies on a tube. -/
theorem IsTubeSum.exists_mem_openSquare (hf : IsTubeSum f) {q : E.Surface} (hqt : q ∈ f.target)
    (hq : q ∈ offCurves (range ∘ E.lower) (range ∘ E.upper)) :
    ∃ i j, f.symm q ∈ openSquare n i j := by
  have hqs := f.map_target hqt
  refine FloerAnalysis.Grid.exists_mem_openSquare hn fun h => hq (h.imp (fun h => ?_) fun h => ?_)
  · exact f.right_inv hqt ▸ (hf.lower.mem_iff hqs).1 h
  · exact f.right_inv hqt ▸ (hf.upper.mem_iff hqs).1 h

namespace BeltTower

variable (T : BeltTower E R Z)

/-- Points of the larger diagram over the squares without an `O`, the given ones over the squares
with an `X`. -/
theorem exists_cell (hf : IsTubeSum f) (hZ : ∀ i, T.surface (f (squareCentre n i (G.X i))) ∈ Z) :
    ∃ cell : Fin n × Fin n → R.Surface,
      (∀ p, G.O p.1 ≠ p.2 → cell p ∈ offCurves (range ∘ R.lower) (range ∘ R.upper) ∧
        ∃ q ∈ openSquare n p.1 p.2, q ∈ f.source ∧ T.surface (f q) = cell p) ∧
      ∀ i, cell (i, G.X i) = T.surface (f (squareCentre n i (G.X i))) := by
  have key : ∀ p : Fin n × Fin n, ∃ c, (G.O p.1 ≠ p.2 →
      c ∈ offCurves (range ∘ R.lower) (range ∘ R.upper) ∧
        ∃ q ∈ openSquare n p.1 p.2, q ∈ f.source ∧ T.surface (f q) = c) ∧
      (G.X p.1 = p.2 → c = T.surface (f (squareCentre n p.1 (G.X p.1)))) := by
    rintro ⟨i, j⟩
    by_cases hX : G.X i = j
    · subst hX
      have hm := squareCentre_mem_openSquare i (G.X i)
      exact ⟨_, fun hp => ⟨T.subset_offCurves (hZ i), _, hm, hf.openSquare_subset_source hp hm,
        rfl⟩, fun _ => rfl⟩
    by_cases hp : G.O i = j
    · exact ⟨R.nonemptySurface.some, fun h => absurd hp h, fun h => absurd h hX⟩
    have hs := hf.openSquare_subset_source (p := (i, j)) hp
    have hopen : IsOpen (T.surface '' (f '' openSquare n i j)) :=
      T.surface.isOpenMap _ (f.isOpen_image_of_subset_source (isOpen_openSquare hn _ _) hs)
    obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hoff⟩ := (dense_offCurves R).inter_open_nonempty _ hopen
      ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (squareCentre_mem_openSquare i j))⟩
    exact ⟨_, fun _ => ⟨hoff, q, hq, hs hq, rfl⟩, fun h => absurd h hX⟩
  choose cell h1 h2 using key
  exact ⟨cell, h1, fun i => h2 (i, G.X i) rfl⟩

/-- **The classes off the basepoints of the larger diagram**: a nonnegative class lowers the choice
and passes a point of `Z`, or keeps it and comes from the torus. -/
theorem exists_torus_class (hf : IsTubeSum f) {e₀ : Perm (Fin n) ≃ E.Generator}
    (he : ∀ x, IsImage (D := torusDiagram G hn) f (gridGenerators n x) (e₀ x)) {x y : Perm (Fin n)}
    {a b : Finset (Fin T.belts)} {φ : DiscClass R (T.gen (e₀ x, a)) (T.gen (e₀ y, b))}
    {F : R.Surface → ℤ} (hF : IsFreeDomain φ F) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ μ) :
    (a = b ∧ ∃ g : AngleTorus → ℤ,
      HasClass (torusDiagram G hn) (gridGenerators n x).1 (gridGenerators n y).1 g μ ∧
        (∀ i, cellValue n g (i, G.O i) = 0) ∧ (∀ p, 0 ≤ cellValue n g p) ∧
        ∀ q ∈ offCurves (range ∘ R.lower) (range ∘ R.upper),
          (∀ p ∈ f.source, T.surface (f p) = q → F q = g p) ∧
            (T.surface.symm q ∉ f.target → F q = 0)) ∨
      T.height b < T.height a ∧ ∃ z ∈ Z, F z ≠ 0 := by
  refine (T.down ⟨φ, hF.isDomain, hμ⟩ hF.nonneg hF.apply_w).imp_left ?_
  rintro ⟨rfl, g, hg, hg0, hgw, hFg⟩
  obtain ⟨hg₀, hw₀⟩ := hf.hasClass_symm (G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩) (he x)
    (he y) hg hgw
  refine ⟨rfl, _, hg₀, hw₀, fun p => ?_, fun q hq => ⟨?_, fun hqt => ?_⟩⟩
  · refine indicator_apply_nonneg fun hp => hg0 _ fun h => squareCentre_notMem p.1 p.2 ?_
    exact h.imp (hf.lower.mem_iff hp).2 (hf.upper.mem_iff hp).2
  · rintro p hp rfl
    rw [indicator_of_mem hp, hFg hq, Function.comp_apply, T.surface.symm_apply_apply]
    rfl
  · obtain ⟨ψ, hψ, -⟩ := hg
    have hc : T.surface.symm q ∉ circleSet E.lower ∪ circleSet E.upper := fun h =>
      hqt (h.elim (fun h => hf.symm.lower.subset_source h) fun h => hf.symm.upper.subset_source h)
    rw [hFg hq]
    exact eq_zero_of_not_disjoint (eventually_domain_eq E hψ) hgw hc fun hd =>
      hqt (hf.disjoint_symm _ hc hd).1

/-- **The class of a rectangle without an `O`.** -/
theorem exists_class_of_rect (hf : IsTubeSum f) {e₀ : Perm (Fin n) ≃ E.Generator}
    (he : ∀ x, IsImage (D := torusDiagram G hn) f (gridGenerators n x) (e₀ x)) (r : EmptyRectB n)
    (hr : ∀ i, r.rect.chain (i, G.O i) = 0) (a : Finset (Fin T.belts)) :
    ∃ (φ : DiscClass R (T.gen (e₀ r.src, a)) (T.gen (e₀ r.tgt, a))) (F : R.Surface → ℤ),
      IsFreeDomain φ F ∧
      (∀ i j, ∀ q ∈ openSquare n i j, q ∈ f.source → F (T.surface (f q)) = r.rect.chain (i, j)) ∧
      IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ 1 ∧ Cells.HasNoFlatDomainsBelow R F ∧
      (IsPolygonDomain (range ∘ R.lower) (range ∘ R.upper) 1 (T.gen (e₀ r.src, a)).1
          (T.gen (e₀ r.tgt, a)).1 F ∨
        IsPolygonDomain (range ∘ R.lower) (range ∘ R.upper) 2 (T.gen (e₀ r.src, a)).1
          (T.gen (e₀ r.tgt, a)).1 F) := by
  have hnice := hf.isNiceForW (isNiceDiagram_torusDiagram G hn)
  obtain ⟨g₀, hg₀, hval⟩ := exists_hasClass_of_rect G hn r
  obtain ⟨g, hg, hgw, hsq, hout⟩ : ∃ g : E.Surface → ℤ,
      HasClass E (e₀ r.src).1 (e₀ r.tgt).1 g 1 ∧ (∀ m, g (E.w m) = 0) ∧
      (∀ q ∈ f.target, ∀ i j, f.symm q ∈ openSquare n i j → g q = r.rect.chain (i, j)) ∧
      ∀ q ∉ f.target, g q = 0 := by
    obtain ⟨h1, h2⟩ := hf.hasClass (G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩) (he r.src)
      (he r.tgt) hg₀ fun i => (congrFun hval (i, G.O i)).trans (hr i)
    refine ⟨_, h1, h2, fun q hq i j hij => ?_, fun q hq => indicator_of_notMem hq _⟩
    exact (indicator_of_mem hq _).trans
      ((eq_cellValue_of_hasClass hg₀ hij).trans (congrFun hval (i, j)))
  have hpos : ∀ q ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ g q := fun q hq => by
    by_cases hqt : q ∈ f.target
    · obtain ⟨i, j, hij⟩ := hf.exists_mem_openSquare hqt hq
      exact (r.rect.chain_nonneg _).trans_eq (hsq q hqt i j hij).symm
    · exact (hout q hqt).ge
  obtain ⟨⟨φ, hφ, hμ⟩, hw, hflat, hpoly⟩ := T.up a hg hgw
  obtain ⟨ψ, hψ, hν⟩ := hg
  refine ⟨φ, _, ⟨hφ, fun q hq => ?_, hw⟩, fun i j q hq hqs => ?_, hμ,
    hflat ((Cells.hasNoFlatDomains_of_isNiceDiagram hnice).below g), ?_⟩
  · obtain ⟨q', hq', hoff⟩ := ((dense_offCurves E).preimage T.surface.symm.isOpenMap
      ).inter_nhds_nonempty (eventually_domain_eq R hφ q hq)
    exact (hpos _ hq').trans_eq hoff
  · rw [Function.comp_apply, T.surface.symm_apply_apply]
    exact hsq _ (f.map_source hqs) i j (by rwa [f.left_inv hqs])
  · exact (Cells.isEmptyPolygon_of_index_one hnice hψ hpos hgw
      (E.maslovIndex_eq_measures _ _ hν hψ)).imp (hpoly 1) (hpoly 2)

/-- **The classes of a grid with tubes and belts are those of the grid.** -/
theorem hasGridClasses (hf : IsTubeSum f)
    (hZ : Z = range fun i => T.surface (f (squareCentre n i (G.X i))))
    (hR : ¬ (R.genus = 2 ∧ R.k = 1)) {e₀ : Perm (Fin n) ≃ E.Generator}
    (he : ∀ x, IsImage (D := torusDiagram G hn) f (gridGenerators n x) (e₀ x))
    {cell : Fin n × Fin n → R.Surface}
    (hcell : ∀ p, G.O p.1 ≠ p.2 → cell p ∈ offCurves (range ∘ R.lower) (range ∘ R.upper) ∧
      ∃ q ∈ openSquare n p.1 p.2, q ∈ f.source ∧ T.surface (f q) = cell p)
    (hX : ∀ i, cell (i, G.X i) = T.surface (f (squareCentre n i (G.X i)))) :
    HasGridClasses G R T.height ((e₀.prodCongr (Equiv.refl _)).trans T.gen) cell := by
  have hex : ∀ {x y : R.Generator} (φ : DiscClass R x y),
      ∃ μ, IsMaslovIndex (range ∘ R.lower) (range ∘ R.upper) φ μ := fun φ =>
    (DiagramClasses.existsUnique_hasClassMaslovIndex R.isCurveFamily_lower R.isCurveFamily_upper
      R.crosses φ).exists
  refine ⟨fun p hp => (hcell p hp).1, fun x y a b φ F hF => ?_, fun x y a b φ F hF h0 => ?_,
    fun x y a φ F hF hμ => ?_, fun x y a φ ψ F F' hF hF' h => ?_, fun r hr a => ?_⟩
  · obtain ⟨μ, hμ⟩ := hex φ
    exact (T.exists_torus_class hf he hF hμ).imp And.left And.left
  · obtain ⟨μ, hμ⟩ := hex φ
    rcases T.exists_torus_class hf he hF hμ with h | ⟨-, z, hz, hne⟩
    · exact h.1
    · obtain ⟨i, rfl⟩ := hZ.le hz
      exact absurd ((congrArg F (hX i)).symm.trans (h0 i)) hne
  · rcases T.exists_torus_class hf he hF hμ with ⟨-, g, hg, hgO, hg0, hFg⟩ | h
    · obtain ⟨r, hs, ht, hr⟩ := exists_rect_of_hasClass G hn hg hg0
      refine ⟨r, hs, ht, fun i => by rw [hr, hgO], fun p hp => ?_⟩
      obtain ⟨hoff, q, hq, hqs, hqc⟩ := hcell p hp
      rw [(hFg _ hoff).1 q hqs hqc, eq_cellValue_of_hasClass hg hq, hr]
    · exact absurd h.1 (lt_irrefl _)
  · obtain ⟨μ, hμ⟩ := hex φ
    obtain ⟨ν, hν⟩ := hex ψ
    obtain ⟨-, g, hg, hgO, -, hFg⟩ :=
      (T.exists_torus_class hf he hF hμ).resolve_right fun h' => lt_irrefl _ h'.1
    obtain ⟨-, g', hg', hgO', -, hFg'⟩ :=
      (T.exists_torus_class hf he hF' hν).resolve_right fun h' => lt_irrefl _ h'.1
    have hgg' : ∀ i j, cellValue n g (i, j) = cellValue n g' (i, j) := fun i j => by
      by_cases hO : G.O i = j
      · rw [← hO, hgO, hgO']
      · obtain ⟨hoff, q, hq, hqs, hqc⟩ := hcell (i, j) hO
        rw [← eq_cellValue_of_hasClass hg hq, ← eq_cellValue_of_hasClass hg' hq,
          ← (hFg _ hoff).1 q hqs hqc, ← (hFg' _ hoff).1 q hqs hqc]
        exact h (i, j) hO
    refine PointedDiagram.eq_of_isDomain R hR hF.isDomain (hF'.isDomain.congr fun q hq => ?_)
    obtain ⟨q', hq', h1, h2, hoff⟩ := ((dense_offCurves E).preimage T.surface.symm.isOpenMap
      ).inter_nhds_nonempty ((eventually_domain_eq R hF.isDomain q hq).and
        ((eventually_domain_eq R hF'.isDomain q hq).and
          (((PairData.isClosed_circleSet R).1.union
            (PairData.isClosed_circleSet R).2).isOpen_compl.mem_nhds hq)))
    rw [← h1, ← h2]
    by_cases hqt : T.surface.symm q' ∈ f.target
    · have hqs := f.map_target hqt
      have hqc : T.surface (f (f.symm (T.surface.symm q'))) = q' := by
        rw [f.right_inv hqt, T.surface.apply_symm_apply]
      obtain ⟨i, j, hij⟩ := hf.exists_mem_openSquare hqt hq'
      rw [(hFg _ hoff).1 _ hqs hqc, (hFg' _ hoff).1 _ hqs hqc, eq_cellValue_of_hasClass hg hij,
        eq_cellValue_of_hasClass hg' hij, hgg']
    · rw [(hFg _ hoff).2 hqt, (hFg' _ hoff).2 hqt]
  · obtain ⟨φ, F, hF, hval, hrest⟩ := T.exists_class_of_rect hf he r hr a
    refine ⟨φ, F, hF, fun p hp => ?_, hrest⟩
    obtain ⟨-, q, hq, hqs, hqc⟩ := hcell p hp
    rw [← hqc, hval _ _ q hq hqs]

/-- **A grid with tubes and belts is admissible.** -/
theorem isAdmissible (hf : IsTubeSum f)
    (hZ : Z = range fun i => T.surface (f (squareCentre n i (G.X i))))
    (hR : ¬ (R.genus = 2 ∧ R.k = 1)) : R.IsAdmissible := by
  intro F hF h0
  obtain ⟨e, he⟩ := hf.exists_equiv
  obtain ⟨cell, hcell, hX⟩ := T.exists_cell hf fun i => hZ.ge (mem_range_self i)
  have H := T.hasGridClasses hf hZ hR (e₀ := (gridGenerators n).trans e) (fun x => he _) hcell hX
  obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain T.two_le
    (T.gen (e (gridGenerators n 1), ∅)) hF
  obtain ⟨ψ, hψ⟩ := PointedDiagram.exists_isDomain_const T.two_le
    (T.gen (e (gridGenerators n 1), ∅)) 0
  have hφF : IsFreeDomain φ F :=
    ⟨hφ, fun q hq => h0 q ⟨mem_univ _, hq⟩, fun m => hF.2.1 _ (mem_range_self m)⟩
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex R.isCurveFamily_lower
    R.isCurveFamily_upper R.crosses φ).exists
  obtain ⟨-, g, hg, hgO, hg0, hFg⟩ := (T.exists_torus_class hf
    (e₀ := (gridGenerators n).trans e) (fun x => he _) hφF hμ).resolve_right
      fun h' => lt_irrefl _ h'.1
  have hg' : cellValue n g = 0 := by
    obtain ⟨χ, hχ, -⟩ := hg
    exact eq_zero_of_cornerDiff_eq_zero G
      (fun i j => (cornerDiff_cellValue_eq hχ i j).trans (sub_self _)) hgO hg0
  obtain rfl : φ = ψ := H.eq_of_apply_cell 1 1 ∅ φ ψ F _ hφF ⟨hψ, fun _ _ => le_rfl, fun _ => rfl⟩
    fun p hp => by
      obtain ⟨hoff, q, hq, hqs, hqc⟩ := hcell p hp
      rw [(hFg _ hoff).1 q hqs hqc, eq_cellValue_of_hasClass hg hq, hg']
      rfl
  exact fun q hq => hφ.eqOn hψ hq.2

end BeltTower

end ComparisonTheorems.HatHomology
