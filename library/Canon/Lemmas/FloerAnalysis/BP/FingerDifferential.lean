/-
The hat differential of a finger model.
-/
import Canon.Lemmas.FloerAnalysis.BP.PairPolygon
import Canon.Lemmas.FloerAnalysis.BP.PolygonDifferential

/-!
# The differential of a finger model

For paths that count discs as in nice diagrams the differential of a finger model over a nice
diagram keeps the new point and is then that of the smaller diagram: the counted domains between
generators with one new point are the same, and from `x₀` to `y₀` there are exactly the two new
bigons, which cancel modulo two.

## Main results

* `FloerAnalysis.BP.PairData.IsFingerModel.hatDifferential_apply`: the coefficients.
-/

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP.PairData

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ : D.Surface}

/-- The two functions agree off the old circles when they do off all and both are constant near
the points off the old ones. -/
theorem eqOn_offCurves_of_eqOn (P : PairData D) {f g : D.Surface → ℤ}
    (hf : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, f y = f x)
    (hg : ∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x)
    (h : EqOn f g (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper))) :
    EqOn f g (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  intro x hx
  obtain ⟨y, ⟨hfy, hgy⟩, hy⟩ := mem_closure_iff_nhds.1 (P.old_compl_subset_closure hx) _
    (inter_mem (hf x hx) (hg x hx))
  rw [← show f y = f x from hfy, ← show g y = g x from hgy]
  exact h hy

/-- A counted domain of the smaller diagram is one of the larger with the new point appended, and
it vanishes at that point. -/
theorem IsFingerModel.isPolygonClass_append (h : P.IsFingerModel H V L j x₀ y₀)
    {t t' : D.Generator} (u : ↥(range P.a ∩ range P.b)) {g : D.Surface → ℤ}
    (hg : IsPolygonClass D t t' g) :
    IsPolygonClass P.addPair (P.generatorEquiv (t, u)) (P.generatorEquiv (t', u)) g := by
  obtain ⟨hc, hw, hp⟩ := hg
  obtain ⟨φ, hφ, hμ⟩ := hc
  have hgc := eventually_domain_eq D hφ
  obtain ⟨hgp, hgj⟩ := h.toIsFinger.apply_eq u.2 hgc
  have hgu : g u = 0 := by rw [← hgj, hw j]
  have hbig := h.hasClass_append u.2 ⟨φ, hφ, hμ⟩
  simp only [hgu, mul_zero, add_zero] at hbig
  obtain ⟨ψ, hψ, hψμ⟩ := id hbig
  refine ⟨hbig, fun m => ?_, hp.imp
    (P.isEmptyPolygon_iff hgc u.2 hgu ⟨ψ, hψ⟩ ⟨φ, hφ⟩).2
    (P.isEmptyPolygon_iff hgc u.2 hgu ⟨ψ, hψ⟩ ⟨φ, hφ⟩).2⟩
  induction m using Fin.cases with
  | zero => exact hgp.trans hgu
  | succ m => exact hw m

/-- **The counted domains of a finger model**: with one new point they are those of the smaller
diagram, otherwise they are the two bigons from `x₀` to `y₀` over one old generator. -/
theorem IsFingerModel.polygonClass_cases (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hfD : HasIndexFormula D) (hfF : HasIndexFormula P.addPair)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    {t t' : D.Generator} {u v : ↥(range P.a ∩ range P.b)} {f : D.Surface → ℤ}
    (hf : IsPolygonClass P.addPair (P.generatorEquiv (t, u)) (P.generatorEquiv (t', v)) f) :
    (u = v ∧ ∃ g, IsPolygonClass D t t' g ∧
        EqOn f g (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper))) ∨
      (t = t' ∧ (u : D.Surface) = x₀ ∧ (v : D.Surface) = y₀) ∧
        (EqOn f (H.indicator 1) (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)) ∨
          EqOn f (V.indicator 1)
            (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper))) := by
  obtain ⟨hc, hw, hp⟩ := hf
  have hf0 : ∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper), 0 ≤ f x :=
    fun x hx => by rcases IsPolygonClass.nonneg ⟨hc, hw, hp⟩ x hx with e | e <;> simp [e]
  rcases h.classes_of_noIndexZero hd2 hfF.indexDeterminedByDomain (hfD.noIndexZero hnice) u.2 v.2
      hc hf0 hw with ⟨g, huv, -, hgu, -, hgw, hg, heq⟩ | hbig
  · obtain rfl : u = v := Subtype.ext huv
    refine Or.inl ⟨rfl, g, ⟨hg, hgw, ?_⟩, heq⟩
    obtain ⟨φ, hφ, hμ⟩ := hg
    have hgc := eventually_domain_eq D hφ
    obtain ⟨ψ, hψ, -⟩ := hc.congr heq
    exact hp.imp
      (fun hp => (P.isEmptyPolygon_iff hgc u.2 hgu ⟨ψ, hψ⟩ ⟨φ, hφ⟩).1
        (isEmptyPolygon_congr heq hp))
      (fun hp => (P.isEmptyPolygon_iff hgc u.2 hgu ⟨ψ, hψ⟩ ⟨φ, hφ⟩).1
        (isEmptyPolygon_congr heq hp))
  · exact Or.inr hbig

/-- The half moon and the finger are counted from `x₀` to `y₀` when they are empty bigons, and
they are two different domains. -/
theorem IsFingerModel.isPolygonClass_bigons (h : P.IsFingerModel H V L j x₀ y₀)
    {u v : ↥(range P.a ∩ range P.b)} (hu : (u : D.Surface) = x₀) (hv : (v : D.Surface) = y₀)
    (t : D.Generator)
    (hH : IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (H.indicator 1))
    (hV : IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (V.indicator 1)) :
    IsPolygonClass P.addPair (P.generatorEquiv (t, u)) (P.generatorEquiv (t, v))
        (H.indicator 1) ∧
      IsPolygonClass P.addPair (P.generatorEquiv (t, u)) (P.generatorEquiv (t, v))
        (V.indicator 1) ∧
      ¬ EqOn (H.indicator 1 : D.Surface → ℤ) (V.indicator 1)
        (offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper)) := by
  obtain ⟨u, hu'⟩ := u
  obtain ⟨v, hv'⟩ := v
  dsimp only at hu hv
  subst hu hv
  have hnot : ∀ {G : Set D.Surface}, G ⊆ H ∪ V → ∀ m, (G.indicator 1 : D.Surface → ℤ)
      (P.addPair.w m) = 0 := by
    intro G hG m
    induction m using Fin.cases with
    | zero => exact indicator_of_notMem (fun hm => h.p_notMem (hG hm)) _
    | succ m => exact indicator_of_notMem (fun hm => h.w_notMem m (hG hm)) _
  refine ⟨⟨h.half t, hnot subset_union_left, Or.inl hH⟩,
    ⟨h.finger t, hnot subset_union_right, Or.inl hV⟩, fun he => ?_⟩
  obtain ⟨⟨q, -, hq, hqoff⟩, -⟩ := h.toIsFinger.exists_mem_near h.mem_inter.1 univ_mem
  have := he hqoff
  simp [hq, disjoint_left.1 h.disjoint hq] at this

open Classical in
/-- **The differential of a finger model** keeps the new point and is then the differential of
the smaller diagram. -/
theorem IsFingerModel.hatDifferential_apply (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hfD : HasIndexFormula D) (hfF : HasIndexFormula P.addPair)
    (hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hbigon : ∀ t : D.Generator, ∀ G ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (G.indicator 1))
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : CountsAsNice D J)
    {J' : ℝ → ∀ p : SymmetricProductSpace P.addPair.Surface P.addPair.d,
      TangentSpace 𝓘(ℝ, Fin P.addPair.d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin P.addPair.d → ℂ) p}
    (hJ' : CountsAsNice P.addPair J') (t t' : D.Generator) (u v : ↥(range P.a ∩ range P.b)) :
    P.addPair.hatDifferential J' (Finsupp.single (P.generatorEquiv (t, u)) 1)
        (P.generatorEquiv (t', v)) =
      if u = v then D.hatDifferential J (Finsupp.single t 1) t' else 0 := by
  by_cases huv : u = v
  · subst huv
    obtain ⟨n, dom, hdom⟩ := exists_isPolygonList hnice t t'
    rw [if_pos rfl, hatDifferential_eq_card hfD hJ hdom]
    refine hatDifferential_eq_card hfF hJ' (dom := dom) ⟨fun k => ?_, fun k k' he => ?_,
      fun f hf => ?_⟩
    · exact h.isPolygonClass_append u (hdom.isPolygonClass k)
    · obtain ⟨φ, hφ, -⟩ := (hdom.isPolygonClass k).1
      obtain ⟨φ', hφ', -⟩ := (hdom.isPolygonClass k').1
      exact hdom.injective k k'
        (P.eqOn_offCurves_of_eqOn (eventually_domain_eq D hφ) (eventually_domain_eq D hφ') he)
    · obtain ⟨-, g, hg, heq⟩ | ⟨⟨-, hu, hv⟩, -⟩ := h.polygonClass_cases hd2 hfD hfF hnice hf
      · obtain ⟨k, hk⟩ := hdom.surjective g hg
        exact ⟨k, fun x hx => (heq hx).trans (hk (P.offCurves_subset hx))⟩
      · exact absurd (hu.symm.trans hv) h.ne
  · rw [if_neg huv]
    by_cases hxy : t = t' ∧ (u : D.Surface) = x₀ ∧ (v : D.Surface) = y₀
    · obtain ⟨rfl, hu, hv⟩ := hxy
      obtain ⟨hH, hV, hne⟩ := h.isPolygonClass_bigons hu hv t (hbigon t H (Or.inl rfl))
        (hbigon t V (Or.inr rfl))
      rw [hatDifferential_eq_card hfF hJ' (κ := Bool)
        (dom := fun k => if k then H.indicator 1 else V.indicator 1) ⟨fun k => ?_, fun k k' he => ?_,
          fun f hf => ?_⟩]
      · rw [Fintype.card_bool]; rfl
      · cases k <;> simp [hH, hV]
      · cases k <;> cases k' <;> simp at he ⊢
        · exact hne fun x hx => (he hx).symm
        · exact hne he
      · obtain ⟨e, -⟩ | ⟨-, e | e⟩ := h.polygonClass_cases hd2 hfD hfF hnice hf
        · exact absurd e huv
        · exact ⟨true, by simpa using e⟩
        · exact ⟨false, by simpa using e⟩
    · rw [hatDifferential_eq_card hfF hJ' (κ := Empty) (dom := fun k => k.elim)
        ⟨fun k => k.elim, fun k => k.elim, fun f hf => ?_⟩]
      · simp
      · obtain ⟨e, -⟩ | ⟨e, -⟩ := h.polygonClass_cases hd2 hfD hfF hnice hf
        · exact absurd e huv
        · exact absurd e hxy

end FloerAnalysis.BP.PairData
