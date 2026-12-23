/-
Lemmas only: the signed hat counts of a finger model near the complex structures.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.FingerSystems
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.LowerSigns

/-!
# The hat counts of a finger model

Near the complex structure every system counts the hat classes of a nice diagram by the signs of
its polygons.  For the continued system of a finger model the half moon and the finger cancel, so
the counts keep the new point, and then they are those of the smaller diagram, up to signs of the
generators and one sign for each new point.

## Main results

* `ComparisonTheorems.HatHomology.eventually_signedCount_eq_sum`: the counts of a nice diagram.
* `ComparisonTheorems.HatHomology.exists_signs_signedCount`: the counts of a finger model.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.BP.PairData
open FarFloer.Based (Systems IsHatClass isHatClass_of_isDomain)
open FarFloer.Signs (toBasedDiagram toBasedData)
open FarFloer.Sutured (polygonSign)
open scoped Topology Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **The counts of a nice diagram** near the complex structure, by a list of its polygons. -/
theorem eventually_signedCount_eq_sum {E : PointedDiagram} (A : AnalyticData E)
    (hnice : IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w)) {x y : E.Generator}
    {κ : Type*} [Fintype κ] {dom : κ → E.Surface → ℤ} (hdom : IsPolygonList x y dom) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := E.d) (SymmetricProductSpace E.Surface E.d),
      ∀ o : Systems (toBasedData A), o.signedCount K x y (IsHatClass (toBasedDiagram E) x y) =
        ∑ k, polygonSign (toBasedData A) o x y (dom k) := by
  have hinj : Injective dom := fun k k' e => hdom.injective k k' fun _ _ => by rw [e]
  refine (FarFloer.Sutured.eventually_signedCount_eq_polygonSigns (toBasedData A) (x := x)
    (y := y) (finite_range dom) ?_ ?_ ?_).mono fun K hK o => by
      rw [hK o, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ he
    rw [hdom.injective k k' he]
  · rintro _ ⟨k, rfl⟩
    obtain ⟨⟨φ, hφ, hμ⟩, hw, hp⟩ := hdom.isPolygonClass k
    exact ⟨⟨φ, isHatClass_of_isDomain (D := toBasedDiagram E) hφ hμ hw hφ, hφ⟩, hp,
      FarFloer.Based.Cells.hasNoFlatDomainsBelow_of_isNiceDiagram (D := toBasedDiagram E) hnice _⟩
  · intro φ hφ F hF hpos
    have hμ := (hφ.1 1).2 rfl
    have hw : ∀ m, F (E.w m) = 0 := fun m =>
      ((hF _ (E.w_notMem m) 0).1 ((hφ.2 m 0).2 rfl)).symm
    obtain ⟨k, hk⟩ := hdom.surjective F ⟨⟨φ, hF, hμ⟩, hw,
      FarFloer.Based.Cells.isEmptyPolygon_of_index_one (D := toBasedDiagram E) hnice hF hw hpos
        (E.maslovIndex_eq_measures x y hμ hF) rfl⟩
    exact ⟨_, mem_range_self k, hk⟩

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- **The polygons of a finger model** between two generators with one new point are those of the
smaller diagram. -/
theorem isPolygonList_append (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) {t t' : D.Generator}
    (u : ↥(range P.a ∩ range P.b)) {κ : Type*} {dom : κ → D.Surface → ℤ}
    (hdom : IsPolygonList t t' dom) :
    IsPolygonList (E := P.addPair) (P.generatorEquiv (t, u)) (P.generatorEquiv (t', u)) dom := by
  refine ⟨fun k => h.isPolygonClass_append u (hdom.isPolygonClass k), fun k k' he => ?_,
    fun f hf => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := (hdom.isPolygonClass k).1
    obtain ⟨φ', hφ', -⟩ := (hdom.isPolygonClass k').1
    exact hdom.injective k k'
      (P.eqOn_offCurves_of_eqOn (eventually_domain_eq D hφ) (eventually_domain_eq D hφ') he)
  · obtain ⟨-, g, hg, heq⟩ | ⟨⟨-, hu, hv⟩, -⟩ :=
      h.polygonClass_cases hd2 (hasIndexFormula D) (hasIndexFormula P.addPair) hnice hf
    · obtain ⟨k, hk⟩ := hdom.surjective g hg
      exact ⟨k, fun x hx => (heq hx).trans (hk (P.offCurves_subset hx))⟩
    · exact absurd (hu.symm.trans hv) h.ne

/-- From the upper to the lower new point over one generator the polygons are the half moon and the
finger. -/
theorem isPolygonList_bigons (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hbigon : ∀ t : D.Generator, ∀ E ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (E.indicator 1))
    {u v : ↥(range P.a ∩ range P.b)} (hu : (u : D.Surface) = x₀) (hv : (v : D.Surface) = y₀)
    (t : D.Generator) :
    IsPolygonList (E := P.addPair) (P.generatorEquiv (t, u)) (P.generatorEquiv (t, v))
      fun k : Bool => if k then H.indicator 1 else V.indicator 1 := by
  obtain ⟨hH, hV, hne⟩ := h.isPolygonClass_bigons hu hv t (hbigon t H (Or.inl rfl))
    (hbigon t V (Or.inr rfl))
  refine ⟨fun k => ?_, fun k k' he => ?_, fun f hf => ?_⟩
  · cases k <;> simp [hH, hV]
  · cases k <;> cases k' <;> simp at he ⊢
    · exact hne fun x hx => (he hx).symm
    · exact hne he
  · obtain ⟨e, -⟩ | ⟨-, e | e⟩ :=
      h.polygonClass_cases hd2 (hasIndexFormula D) (hasIndexFormula P.addPair) hnice hf
    · exact absurd (hu.symm.trans ((congrArg Subtype.val e).trans hv)) h.ne
    · exact ⟨true, by simpa using e⟩
    · exact ⟨false, by simpa using e⟩

open Classical in
/-- **The counts of a finger model** near the complex structures, for the continued system: they
keep the new point and are then those of the smaller diagram, up to signs. -/
theorem exists_signs_signedCount (h : P.IsFingerModel H V L j x₀ y₀) (hd2 : 2 ≤ D.d)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hnice' : IsNiceDiagram (univ : Set D.Surface) P.addPair.lower P.addPair.upper
      (range P.addPair.w)) (hadm : P.addPair.IsAdmissible)
    (hbigon : ∀ t : D.Generator, ∀ E ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (E.indicator 1))
    {A : AnalyticData D} {A' : AnalyticData P.addPair} {o : Systems (toBasedData A)}
    {o' : Systems (toBasedData A')} (hcont : ContinuesAt ⟨x₀, h.mem_inter.1⟩ o o')
    (hopp : IsOppositeAt H V ⟨x₀, h.mem_inter.1⟩ ⟨y₀, h.mem_inter.2⟩ o') :
    ∃ (N : D.Generator → D.Generator → ℤ) (ε : ↥(range P.a ∩ range P.b) → ℤˣ)
      (σ : ↥(range P.a ∩ range P.b) → D.Generator → ℤˣ),
      (∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        ∀ t t', o.signedCount J t t' (IsHatClass (toBasedDiagram D) t t') = N t t') ∧
      ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin P.addPair.d → ℂ)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d)) in
        𝓝[{J | A'.IsPath J}] complexStructurePath (d := P.addPair.d)
          (SymmetricProductSpace P.addPair.Surface P.addPair.d),
        ∀ t t' u v, o'.signedCount J (P.generatorEquiv (t, u)) (P.generatorEquiv (t', v))
            (IsHatClass (toBasedDiagram P.addPair) (P.generatorEquiv (t, u))
              (P.generatorEquiv (t', v))) =
          if u = v then ε u * (σ u t * σ u t' : ℤˣ) * N t t' else 0 := by
  set a : ↥(range P.a ∩ range P.b) := ⟨x₀, h.mem_inter.1⟩
  set b : ↥(range P.a ∩ range P.b) := ⟨y₀, h.mem_inter.2⟩
  have hab : a ≠ b := fun e => h.ne (congrArg Subtype.val e)
  have hmem : ∀ u : ↥(range P.a ∩ range P.b), u = a ∨ u = b := fun u => by
    rcases h.range_inter.le u.2 with e | e
    exacts [Or.inl (Subtype.ext e), Or.inr (Subtype.ext e)]
  have hbig := fun t : D.Generator => h.isPolygonClass_bigons (u := a) (v := b) rfl rfl t
    (hbigon t H (Or.inl rfl)) (hbigon t V (Or.inr rfl))
  have hunit := fun t => isUnit_polygonSign A' o' (hbig t).1
  choose n dom hdom using exists_isPolygonList hnice
  have := (toBasedDiagram D).finite_generator
  have : Finite ↥(range P.a ∩ range P.b) := by
    rw [h.range_inter]
    exact (toFinite _).to_subtype
  refine ⟨fun t t' => ∑ k, polygonSign (toBasedData A) o t t' (dom t t' k),
    fun u => if u = a then 1 else -1, fun u t => if u = a then 1 else (hunit t).unit,
    eventually_all.2 fun t => eventually_all.2 fun t' =>
      (eventually_signedCount_eq_sum A hnice (hdom t t')).mono fun K hK => hK o,
    eventually_all.2 fun t => eventually_all.2 fun t' => eventually_all.2 fun u =>
      eventually_all.2 fun v => ?_⟩
  by_cases huv : u = v
  · subst huv
    refine (eventually_signedCount_eq_sum A' hnice'
      (isPolygonList_append h hd2 hnice u (hdom t t'))).mono fun K hK => ?_
    rw [hK o', if_pos rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := (hdom t t').isPolygonClass k
    rcases hmem u with rfl | rfl
    · simpa using hcont t t' _ hk
    · have hlow := polygonSign_lower h hd2 hnice hnice' hadm hbigon A' o' (u := a) (v := b) rfl rfl
        hk
      rw [hcont t t' _ hk] at hlow
      simp only [hab.symm, if_false, Units.val_neg, Units.val_one, Units.val_mul, IsUnit.unit_spec]
      linear_combination polygonSign (toBasedData A') o' (P.generatorEquiv (t, a))
          (P.generatorEquiv (t, b)) (H.indicator 1) * hlow -
        polygonSign (toBasedData A') o' (P.generatorEquiv (t, b)) (P.generatorEquiv (t', b))
          (dom t t' k) * Int.isUnit_mul_self (hunit t)
  · rw [if_neg huv]
    by_cases hxy : t = t' ∧ u = a ∧ v = b
    · obtain ⟨rfl, rfl, rfl⟩ := hxy
      refine (eventually_signedCount_eq_sum A' hnice' (isPolygonList_bigons h hd2 hnice hbigon
        (u := a) (v := b) rfl rfl t)).mono fun K hK => ?_
      rw [hK o', Fintype.sum_bool]
      simpa using add_eq_zero_iff_eq_neg.2 (hopp t)
    · refine (eventually_signedCount_eq_sum A' hnice' (κ := Empty) (dom := fun k => k.elim)
        ⟨fun k => k.elim, fun k => k.elim, fun f hf => ?_⟩).mono fun K hK => by
          rw [hK o', Finset.univ_eq_empty, Finset.sum_empty]
      obtain ⟨e, -⟩ | ⟨⟨e, hu, hv⟩, -⟩ :=
        h.polygonClass_cases hd2 (hasIndexFormula D) (hasIndexFormula P.addPair) hnice hf
      · exact absurd e huv
      · exact absurd ⟨e, Subtype.ext hu, Subtype.ext hv⟩ hxy

end ComparisonTheorems.HatHomology

end
