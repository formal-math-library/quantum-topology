import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Comparison
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.ClassLocalisation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff

/-!
# Classes of degree two along maps of charts

On a derived scheme almost of finite type whose charts are quasi-smooth, maps of charts with the
same ends relate the same classes, and near every prime of its target a map of charts becomes a
localisation: there is a chart under both ends that localises each of them.

* `DerivedGeometry.Prestack.IsChartMap.congr_classes`: maps with the same ends;
* `DerivedGeometry.Prestack.exists_basicChart`: localisations are charts;
* `DerivedGeometry.Prestack.IsChartMap.exists_refinement`: maps of charts near a prime.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry.DG MonoidalCategory
  CartesianMonoidalCategory SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Z : Prestack k}
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hqs : ∀ y : AffineChart Z, IsQuasiSmoothAlgebra y.algebra)

include hfin hqs in
/-- The algebra of a chart has generators with the amplitude conditions, finitely many cycles
generating `H₀`, and contractions. -/
theorem exists_chart_data (y : AffineChart Z) :
    IsNoetherianRing y.algebra.1.zeroHomology ∧
      ∃ (G : FreeGenerators y.algebra.1) (n : ℕ) (x : Fin n → y.algebra.1.zeroCycles),
        Function.Surjective (Presentation.classMap x) ∧ Amplitude.IsExactAfterTensor G ∧
          Amplitude.IsFiniteDegreeOne G ∧
            ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[y.algebra.1.zeroHomology] G.linearPiece (d + 2),
              ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z := by
  have := y.finiteType_zeroHomology hfin
  have hN : IsNoetherianRing y.algebra.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := y.algebra.1)
  obtain ⟨hexact, hf⟩ := (isQuasiSmoothAlgebra_iff G).1 (hqs y)
  exact ⟨hN, G, n, x, hx, hexact, hf, Amplitude.exists_contraction G x hx hexact hf⟩

include hfin hqs in
/-- Related classes along the identity of a chart are equal. -/
theorem isRelatedClass_id_chart {y : AffineChart Z} (c c' : DegreeTwoClass y.algebra.1) :
    IsRelatedClass (𝟙 y.algebra.1) c c' ↔ c = c' := by
  obtain ⟨-, G, n, x, -, hexact, -, hc⟩ := exists_chart_data hfin hqs y
  exact isRelatedClass_id_iff G hexact hc c c'

include hfin hqs in
/-- Related classes compose along maps of algebras of charts. -/
theorem isRelatedClass_comp_chart {x y z : AffineChart Z} {f : x.algebra.1 ⟶ y.algebra.1}
    {g : y.algebra.1 ⟶ z.algebra.1} {c : DegreeTwoClass x.algebra.1}
    {c' : DegreeTwoClass y.algebra.1} {c'' : DegreeTwoClass z.algebra.1}
    (h : IsRelatedClass f c c') (h' : IsRelatedClass g c' c'') :
    IsRelatedClass (f ≫ g) c c'' := by
  obtain ⟨-, GA, _, _, -, hA, -, hcA⟩ := exists_chart_data hfin hqs x
  obtain ⟨-, GB, _, _, -, hB, -, hcB⟩ := exists_chart_data hfin hqs y
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree z.algebra.2
  exact isRelatedClass_comp GA GB hA hcA hB hcB GC h h'

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hfin hqs hT in
/-- Maps of charts with the same ends agree on `H₀` and relate the same classes. -/
theorem IsChartMap.congr_classes {y y' : AffineChart Z} {f g : y.algebra.1 ⟶ y'.algebra.1}
    (hf : IsChartMap y y' f) (hg : IsChartMap y y' g) :
    zeroHomologyMap f = zeroHomologyMap g ∧
      ∀ c c', IsRelatedClass f c c' ↔ IsRelatedClass g c c' := by
  obtain ⟨H, rfl, rfl⟩ := IsChartMap.exists_path hT hf hg
  obtain ⟨-, GA, _, _, -, hA, -, hcA⟩ := exists_chart_data hfin hqs y
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree y'.algebra.2
  refine ⟨?_, isRelatedClass_eval_iff GA hA hcA GB H 0 1⟩
  rw [← mapZeroHomology_eq_zeroHomologyMap, ← mapZeroHomology_eq_zeroHomologyMap]
  exact (mapZeroHomology_eval GB GA H).symm

include hfin hqs hT in
/-- A pair of maps of charts in both directions identifies `H₀` and the classes. -/
theorem IsChartMap.inverse_classes {z w : AffineChart Z} {s : z.algebra.1 ⟶ w.algebra.1}
    {u : w.algebra.1 ⟶ z.algebra.1} (hs : IsChartMap z w s) (hu : IsChartMap w z u) :
    (∀ v, zeroHomologyMap u (zeroHomologyMap s v) = v) ∧
      (∀ v, zeroHomologyMap s (zeroHomologyMap u v) = v) ∧
      (∀ d, ∃! e, IsRelatedClass s d e) ∧
      ∀ d e, IsRelatedClass s d e → IsRelatedClass u e d := by
  obtain ⟨hA₁, hA₂⟩ :=
    IsChartMap.congr_classes hfin hqs hT (hs.comp hu) (IsChartMap.refl z)
  obtain ⟨hB₁, -⟩ := IsChartMap.congr_classes hfin hqs hT (hu.comp hs) (IsChartMap.refl w)
  have hex : ∀ {z w : AffineChart Z} {s : z.algebra.1 ⟶ w.algebra.1}
      {u : w.algebra.1 ⟶ z.algebra.1}, IsChartMap z w s → IsChartMap w z u →
        ∀ d, ∃! e, IsRelatedClass s d e := fun {z w s u} hs hu d => by
    obtain ⟨-, GA, _, _, -, hA, -, hcA⟩ := exists_chart_data hfin hqs z
    obtain ⟨-, GB, _, _, -, hB, -, hcB⟩ := exists_chart_data hfin hqs w
    obtain ⟨HA, hA₀, hA₁⟩ := IsChartMap.exists_path hT (hs.comp hu) (IsChartMap.refl z)
    obtain ⟨HB, hB₀, hB₁⟩ := IsChartMap.exists_path hT (hu.comp hs) (IsChartMap.refl w)
    exact existsUnique_isRelatedClass_of_homotopyInverse GA GB hA hcA hB hcB hA₀ hA₁ hB₀ hB₁ d
  refine ⟨fun v => ?_, fun v => ?_, hex hs hu, fun d e h => ?_⟩
  · rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp, hA₁, zeroHomologyMap_id, AlgHom.id_apply]
  · rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp, hB₁, zeroHomologyMap_id, AlgHom.id_apply]
  · obtain ⟨d', hd', -⟩ := hex hu hs e
    obtain rfl : d = d' := (isRelatedClass_id_chart hfin hqs _ _).1
      ((hA₂ _ _).1 (isRelatedClass_comp_chart hfin hqs h hd'))
    exact hd'

include hfin hqs hT in
/-- Localising and then identifying localises. -/
theorem IsClassLocalisation.comp_inverse {y w z : AffineChart Z} {j : y.algebra.1 ⟶ w.algebra.1}
    {a : y.algebra.1.zeroHomology} (hj : IsClassLocalisation j a)
    {u : w.algebra.1 ⟶ z.algebra.1} {s : z.algebra.1 ⟶ w.algebra.1} (hjc : IsChartMap y w j)
    (hu : IsChartMap w z u) (hs : IsChartMap z w s) : IsClassLocalisation (j ≫ u) a := by
  obtain ⟨hsu, hus, hu₁, hu₂⟩ := IsChartMap.inverse_classes hfin hqs hT hu hs
  obtain ⟨-, -, hs₁, hs₂⟩ := IsChartMap.inverse_classes hfin hqs hT hs hu
  obtain ⟨-, hjus⟩ := IsChartMap.congr_classes hfin hqs hT ((hjc.comp hu).comp hs) hjc
  have hdown : ∀ {c d d'}, IsRelatedClass (j ≫ u) c d' → IsRelatedClass s d' d →
      IsRelatedClass j c d := fun {c d d'} h h' =>
    (hjus _ _).1 (isRelatedClass_comp_chart hfin hqs h h')
  refine ⟨?_, fun v => ?_, fun v hv => ?_, fun c => ?_, fun d => ?_, fun c hc => ?_⟩
  · rw [zeroHomologyMap_comp, AlgHom.comp_apply]
    exact hj.isUnit.map _
  · obtain ⟨N, x, hx⟩ := hj.exists_pow_mul_eq (zeroHomologyMap s v)
    refine ⟨N, x, ?_⟩
    simp only [zeroHomologyMap_comp, AlgHom.comp_apply, ← hx, map_mul, map_pow, hus]
  · refine hj.exists_pow_mul_eq_zero v ?_
    rw [zeroHomologyMap_comp, AlgHom.comp_apply] at hv
    rw [← hsu (zeroHomologyMap j v), hv, map_zero]
  · obtain ⟨e, he, huniq⟩ := hj.existsUnique_class c
    obtain ⟨d, hd, -⟩ := hu₁ e
    refine ⟨d, isRelatedClass_comp_chart hfin hqs he hd, fun d' hd' => ?_⟩
    obtain ⟨e', he', -⟩ := hs₁ d'
    obtain rfl : e' = e := huniq _ (hdown hd' he')
    exact (hu₁ e').unique (hs₂ _ _ he') hd
  · obtain ⟨e, he, -⟩ := hs₁ d
    obtain ⟨N, c, hc⟩ := hj.exists_pow_smul_class e
    refine ⟨N, c, ?_⟩
    have h := isRelatedClass_smul (zeroHomologyMap j a ^ N) (hs₂ _ _ he)
    rw [mapZeroHomology_eq_zeroHomologyMap, map_pow] at h
    rw [zeroHomologyMap_comp, AlgHom.comp_apply]
    exact isRelatedClass_comp_chart hfin hqs hc h
  · refine hj.exists_pow_smul_eq_zero c ?_
    obtain ⟨e, he, -⟩ := hs₁ (0 : DegreeTwoClass z.algebra.1)
    have h0 := isRelatedClass_smul (0 : z.algebra.1.zeroHomology) he
    rw [smul_zero, map_zero, zero_smul w.algebra.1.zeroHomology e] at h0
    exact hdown hc h0

variable (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
  ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
    IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
    ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
      IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
        (y.piZeroEquiv (toZeroHomology _ a))))

omit [IsNoetherianRing k] in
/-- A class becomes invertible at the point of a chart along a map of charts that inverts it. -/
theorem IsChartMap.exists_edge_isUnit {y y' : AffineChart Z} {g : y.algebra.1 ⟶ y'.algebra.1}
    (hg : IsChartMap y y' g) {a : y.algebra.1.zeroHomology}
    (ha : IsUnit (zeroHomologyMap g a)) :
    ∃ e : Edge y.1.1.1 y'.1.1.1,
      IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom (y.piZeroEquiv a)) := by
  obtain ⟨E, hE⟩ := hg
  refine ⟨Edge.mk E.edge.1.1
    (congrArg (fun w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.src_eq)
    (congrArg (fun w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.tgt_eq), ?_⟩
  rw [AffineChart.pointMap_piZeroEquiv E hE _ rfl]
  exact ha.map y'.piZeroEquiv

include hfin hqs hT hbasic in
/-- **Localisations are charts.** At every class there is a chart that localises at it, under
which lie all charts that invert it. -/
theorem exists_basicChart (y : AffineChart Z) (a : y.algebra.1.zeroHomology) :
    ∃ (z : AffineChart Z) (i : y.algebra.1 ⟶ z.algebra.1),
      IsChartMap y z i ∧ IsClassLocalisation i a ∧
        ∀ (y' : AffineChart Z) (g : y.algebra.1 ⟶ y'.algebra.1), IsChartMap y y' g →
          IsUnit (zeroHomologyMap g a) → ∃ s, IsChartMap z y' s := by
  obtain ⟨b, rfl⟩ : ∃ b, y.algebra.1.toZeroHomology b = a := Ideal.Quotient.mk_surjective a
  obtain ⟨hN, G, n, x, hx, hexact, hf, -⟩ := exists_chart_data hfin hqs y
  obtain ⟨z, h, hi, hz⟩ := hbasic y b
  refine ⟨z, _, hi, isClassLocalisation_incl G hx hexact hf b h, fun y' g hg hu => ?_⟩
  exact exists_isChartMap hT ((hz _).2 (hg.exists_edge_isUnit hu))

include hfin hqs hT hbasic in
/-- **Maps of charts near a prime.** Near each prime of `H₀` of the target, a map of charts has a
chart under both ends that localises them at corresponding classes, and under which lie all
charts under the source that invert the class. -/
theorem IsChartMap.exists_refinement {y y' : AffineChart Z} {f : y.algebra.1 ⟶ y'.algebra.1}
    (hf : IsChartMap y y' f) (p : Ideal y'.algebra.1.zeroHomology) [p.IsPrime] :
    ∃ (a : y.algebra.1.zeroHomology) (z : AffineChart Z) (i : y.algebra.1 ⟶ z.algebra.1)
      (r : y'.algebra.1 ⟶ z.algebra.1), zeroHomologyMap f a ∉ p ∧ IsChartMap y z i ∧
        IsChartMap y' z r ∧ IsClassLocalisation i a ∧
        IsClassLocalisation r (zeroHomologyMap f a) ∧
          ∀ (y'' : AffineChart Z) (g : y.algebra.1 ⟶ y''.algebra.1), IsChartMap y y'' g →
            IsUnit (zeroHomologyMap g a) → ∃ s, IsChartMap z y'' s := by
  obtain ⟨x, e', hx, hunit⟩ := y'.exists_field_point p
  obtain ⟨P', hP', hmem', -⟩ := y'.exists_open hT
  obtain ⟨P, hP, hmem, -⟩ := y.exists_open hT
  obtain ⟨E, hE⟩ := id hf
  obtain ⟨e⟩ := (hmem x).1 (hP.mem_of_edge e' ((hmem _).2 ⟨E.map ((dgPoints Z).ι ≫ fst _ _)⟩))
  obtain ⟨b, hb, hall⟩ := y.exists_cycle_of_mem hP' hx e ((hmem' x).2 ⟨e'⟩)
  obtain ⟨z, i, hi, hiloc, hiuniv⟩ :=
    exists_basicChart hfin hqs hT hbasic y (toZeroHomology _ b)
  obtain ⟨d, hd⟩ := hi.exists_edge_isUnit hiloc.isUnit
  obtain ⟨r, hr⟩ := exists_isChartMap hT ((hmem' _).1 (hall _ d hd))
  obtain ⟨hfr, -⟩ := IsChartMap.congr_classes hfin hqs hT (hf.comp hr) hi
  obtain ⟨w, j, hj, hjloc, hjuniv⟩ :=
    exists_basicChart hfin hqs hT hbasic y' (zeroHomologyMap f (toZeroHomology _ b))
  obtain ⟨u, hu⟩ := hjuniv z r hr (by
    rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp, hfr]
    exact hiloc.isUnit)
  obtain ⟨s, hs⟩ := hiuniv w (f ≫ j) (hf.comp hj) (by
    rw [zeroHomologyMap_comp, AlgHom.comp_apply]
    exact hjloc.isUnit)
  refine ⟨_, z, i, j ≫ u, ?_, hi, hj.comp hu, hiloc,
    IsClassLocalisation.comp_inverse hfin hqs hT hjloc hj hu hs, hiuniv⟩
  rw [← hunit, ← hf.pointMap_eq e' e]
  exact hb

end DerivedGeometry.Prestack
