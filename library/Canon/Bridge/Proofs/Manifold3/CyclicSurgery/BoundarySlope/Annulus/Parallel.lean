/-
An annulus whose arcs on one side are homotopic into it is boundary parallel.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.NullCurve
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Product
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Region
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.SolidCoordinates
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SideTorus

/-!
# An annulus with homotopically trivial arcs on one side

A separating annulus in an irreducible orientable manifold with tori as boundary, whose core has
infinite order, is boundary parallel if on one of its sides the paths of the boundary with ends
on the annulus are homotopic into it with their ends fixed: the torus of the annulus and the
boundary on that side compresses, so it bounds a solid torus in which the annulus winds once.

## Main results

* `CyclicSurgery.exists_sideTorus_halves`: the side of a band as the upper half of its torus.
* `CyclicSurgery.isBoundaryParallel_of_band`
-/

open Set Metric Function Topology Real
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

open NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}

/-- **The halves of a side torus.**  In suitable coordinates of a boundary torus of the cut
manifold that holds a side, with its two corners as circles of the coordinates, the side is the
upper half. -/
theorem exists_sideTorus_halves (hc : IsBand c)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) (Φ : C(Circle × Circle, X))
    (hΦ : Injective Φ) (hsub : range Φ ⊆ cut c) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hside : side c s ⊆ range Φ)
    (hbd : ∀ x : cut c, (x : X) ∈ range Φ → x ∈ Canon.manifoldBoundary 3 (cut c))
    (hcor : ∀ i, ∃ u, (range fun z => Φ (u, z)) = corner c i s) :
    ∃ Φ' : C(Circle × Circle, X), Injective Φ' ∧ range Φ' = range Φ ∧
      side c s = Φ' '' {q | 0 ≤ (q.1 : ℂ).im} ∧ (range fun z => Φ' (1, z)) = corner c 0 s ∧
      (range fun z => Φ' (Circle.exp π, z)) = corner c 1 s := by
  have := hM.t2Space
  have hΦe := (Φ.continuous.isClosedEmbedding hΦ).isEmbedding
  have hci := hc.isOpenEmbedding.injective
  obtain ⟨u₀, hu₀⟩ := hcor 0
  obtain ⟨u₁, hu₁⟩ := hcor 1
  have hu : u₀ ≠ u₁ := fun h => by
    obtain ⟨z, hz⟩ : c ((1, 0), s) ∈ corner c 1 s := by
      rw [← hu₁, ← h, hu₀]; exact ⟨1, rfl⟩
    exact absurd (congrArg (fun q => q.1.2) (hci hz)) one_ne_zero
  -- the side without its corners
  let t' : Set I := {t | t ≠ 0 ∧ t ≠ 1}
  have ht' : IsPreconnected t' := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e : Subtype.val '' t' = Ioo (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨t.2.1.lt_of_ne fun e => ht0 (Subtype.ext e.symm),
          t.2.2.lt_of_ne fun e => ht1 (Subtype.ext e)⟩
      · intro ht
        exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨fun e => ht.1.ne' (congrArg Subtype.val e),
          fun e => ht.2.ne (congrArg Subtype.val e)⟩, rfl⟩
    rw [e]
    exact isPreconnected_Ioo
  let So : Set X := (fun p => c (p, s)) '' (univ ×ˢ t')
  let P₀ : Set (Circle × Circle) := Φ ⁻¹' So
  have hSo : IsPreconnected So := by
    let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (isPreconnected_univ.prod ht').image _
      (hc.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
  have hP₀ : IsPreconnected P₀ := by
    refine hΦe.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset ((image_subset_range _ _).trans hside)]
    exact hSo
  have hP₀ne : P₀.Nonempty := by
    obtain ⟨q, hq⟩ := hside ⟨((1 : Circle), (⟨1 / 2, by norm_num⟩ : I)), rfl⟩
    exact ⟨q, ((1 : Circle), (⟨1 / 2, by norm_num⟩ : I)),
      ⟨mem_univ _, fun h => by norm_num [Subtype.ext_iff] at h,
        fun h => by norm_num [Subtype.ext_iff] at h⟩, hq.symm⟩
  have hnc : ∀ q ∈ P₀, q.1 ≠ u₀ ∧ q.1 ≠ u₁ := by
    rintro ⟨u, z⟩ ⟨p, ⟨-, hp0, hp1⟩, hp⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : u = u₀ := h
      obtain ⟨z', hz'⟩ := hu₀.subset ⟨z, rfl⟩
      exact hp0 (congrArg (fun q => q.1.2) (hci (hp.trans hz'.symm)))
    · obtain rfl : u = u₁ := h
      obtain ⟨z', hz'⟩ := hu₁.subset ⟨z, rfl⟩
      exact hp1 (congrArg (fun q => q.1.2) (hci (hp.trans hz'.symm)))
  obtain ⟨ρ₀, h0, h1⟩ := Manifold3.SeifertIsotopy.exists_homeomorph_circle_apply hu
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : Circle ≃ₜ Circle, ρ u₀ = 1 ∧ ρ u₁ = Circle.exp π ∧
      ∀ q ∈ P₀, 0 < (ρ q.1 : ℂ).im := by
    have hne : ∀ q ∈ P₀, (ρ₀ q.1 : ℂ).im ≠ 0 := fun q hq h => by
      rcases eq_one_or_eq_exp_pi h with e | e
      · exact (hnc q hq).1 (ρ₀.injective (e.trans h0.symm))
      · exact (hnc q hq).2 (ρ₀.injective (e.trans h1.symm))
    rcases SolidTorusExtension.lt_or_gt_of_isPreconnected hP₀
        (f := fun q => (ρ₀ q.1 : ℂ).im) (Complex.continuous_im.comp
          (continuous_subtype_val.comp (ρ₀.continuous.comp continuous_fst))).continuousOn hne
      with h | h
    · refine ⟨ρ₀.trans (Homeomorph.inv Circle), ?_, ?_, fun q hq => ?_⟩
      · simp [h0]
      · rw [Homeomorph.trans_apply, h1, Homeomorph.coe_inv, ← Circle.exp_neg]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      · simpa [Circle.coe_inv_eq_conj] using h q hq
    · exact ⟨ρ₀, h0, h1, h⟩
  let Φ' : C(Circle × Circle, X) :=
    Φ.comp (ρ.symm.prodCongr (Homeomorph.refl Circle) : C(Circle × Circle, Circle × Circle))
  have hΦ'i : Injective Φ' := hΦ.comp (ρ.symm.prodCongr (Homeomorph.refl Circle)).injective
  have hr' : range Φ' = range Φ :=
    (ρ.symm.prodCongr (Homeomorph.refl Circle)).surjective.range_comp Φ
  have e0 : (range fun z => Φ' (1, z)) = corner c 0 s := by
    rw [← hu₀]
    exact congrArg range (funext fun z => congrArg Φ (Prod.ext (ρ.symm_apply_eq.2 hρ0.symm) rfl))
  have e1 : (range fun z => Φ' (Circle.exp π, z)) = corner c 1 s := by
    rw [← hu₁]
    exact congrArg range (funext fun z => congrArg Φ (Prod.ext (ρ.symm_apply_eq.2 hρ1.symm) rfl))
  -- the side without corners is open in the torus
  let P₁ : Set (Circle × Circle) := Φ' ⁻¹' So
  have hopen : IsOpen P₁ := by
    let O : Set X := c '' {q | (q.1.2 ≠ 0 ∧ q.1.2 ≠ 1) ∧ |q.2 - s| < 1 / 2}
    have hO : IsOpen O := hc.isOpenEmbedding.isOpenMap _
      (((isOpen_ne.inter isOpen_ne).preimage
        (continuous_snd.comp continuous_fst : Continuous fun q : (Circle × I) × ℝ => q.1.2)).inter
        (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const))
    have : P₁ = Φ' ⁻¹' O := by
      ext q
      constructor
      · rintro ⟨p, hp, hpq⟩
        exact ⟨(p, s), ⟨hp.2, by simp⟩, hpq⟩
      · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, hpq⟩
        have hmem : (Φ' q : X) ∈ range Φ := hr' ▸ mem_range_self q
        rcases (hc.mem_boundary_cut_iff hM).1 (hbd ⟨_, hsub hmem⟩ hmem) with h | ⟨r, hr, hrq⟩
        · replace h : Φ' q ∈ Canon.manifoldBoundary 3 X := h
          rw [← hpq] at h
          exact absurd ((hc.mem_boundary _).1 h) (not_or.2 hp)
        · obtain rfl : r = (p, t) := hci (hrq.trans hpq.symm)
          have hts : t = s := by
            rcases (abs_eq zero_le_one).1 (show |t| = 1 from hr) with rfl | rfl <;>
              rcases hs with rfl | rfl <;> first | rfl | (norm_num at ht)
          exact ⟨p, ⟨mem_univ _, hp⟩, hts ▸ hpq⟩
    rw [this]
    exact hO.preimage Φ'.continuous
  -- hence all of the upper half
  let U : Set (Circle × Circle) := {q | 0 < (q.1 : ℂ).im}
  have hP₁U : P₁ ⊆ U := fun q hq => by
    have h := hρ (ρ.symm.prodCongr (Homeomorph.refl Circle) q) hq
    show 0 < (q.1 : ℂ).im
    simpa using h
  have hU : IsPreconnected U := by
    let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have e : U = (fun p : ℝ × Circle => (Circle.exp p.1, p.2)) '' (Ioo 0 π ×ˢ univ) := by
      ext ⟨u, z⟩
      constructor
      · intro h
        have h' : 0 < (u : ℂ).im := h
        refine ⟨(Complex.arg u, z), ⟨⟨(Complex.arg_nonneg_iff.2 h'.le).lt_of_ne fun ha => ?_,
          (Complex.arg_le_pi _).lt_of_ne fun ha => ?_⟩, mem_univ _⟩,
          Prod.ext (Circle.exp_arg u) rfl⟩
        · rw [← Circle.exp_arg u, ← ha] at h'
          simp at h'
        · rw [← Circle.exp_arg u, ha] at h'
          simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h'
      · rintro ⟨⟨t, w⟩, ⟨ht, -⟩, h⟩
        rw [← h]
        show 0 < (Circle.exp t : ℂ).im
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        exact sin_pos_of_mem_Ioo ht
    rw [e]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have hcl : IsClosed (side c s) :=
    (isCompact_range (hc.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  have hbad : ∀ q ∈ U, Φ' q ∈ side c s → q ∈ P₁ := fun q hq ⟨p, hp⟩ => by
    have hq' : 0 < (q.1 : ℂ).im := hq
    refine ⟨p, ⟨mem_univ _, fun h => ?_, fun h => ?_⟩, hp⟩
    · obtain ⟨z, hz⟩ := e0.symm.subset ⟨p.1, rfl⟩
      have : q = (1, z) := hΦ'i (hp.symm.trans ((by rw [← h] :
        c (p, s) = c ((p.1, 0), s)).trans hz.symm))
      rw [this] at hq'
      simp at hq'
    · obtain ⟨z, hz⟩ := e1.symm.subset ⟨p.1, rfl⟩
      have : q = (Circle.exp π, z) := hΦ'i (hp.symm.trans ((by rw [← h] :
        c (p, s) = c ((p.1, 1), s)).trans hz.symm))
      rw [this] at hq'
      simp [Circle.coe_exp, Complex.exp_pi_mul_I] at hq'
  have hUP : U ⊆ P₁ := by
    rcases IsPreconnected.subset_or_subset hopen (hcl.preimage Φ'.continuous).isOpen_compl
      (disjoint_left.2 fun q ⟨p, _, hp⟩ h' => h' ⟨p, hp⟩)
      (fun q hq => (em (Φ' q ∈ side c s)).imp (hbad q hq) id) hU with h | h
    · exact h
    · obtain ⟨q, hq⟩ := hP₀ne
      obtain ⟨q', rfl⟩ := (ρ.symm.prodCongr (Homeomorph.refl Circle)).surjective q
      have hq' : q' ∈ P₁ := hq
      obtain ⟨p, -, hp⟩ := hq
      exact absurd ⟨p, hp⟩ (h (hP₁U hq'))
  refine ⟨Φ', hΦ'i, hr', Subset.antisymm ?_ ?_, e0, e1⟩
  · rintro _ ⟨⟨w, t⟩, rfl⟩
    by_cases ht0 : t = 0
    · obtain ⟨z, hz⟩ := e0.symm.subset ⟨w, rfl⟩
      exact ⟨(1, z), by simp, hz.trans (by rw [ht0])⟩
    by_cases ht1 : t = 1
    · obtain ⟨z, hz⟩ := e1.symm.subset ⟨w, rfl⟩
      exact ⟨(Circle.exp π, z), by simp [Circle.coe_exp, Complex.exp_pi_mul_I],
        hz.trans (by rw [ht1])⟩
    obtain ⟨q, hq⟩ := (hside.trans hr'.ge) ⟨(w, t), rfl⟩
    exact ⟨q, (show (0 : ℝ) < _ from hP₁U ⟨(w, t), ⟨mem_univ _, ht0, ht1⟩, hq.symm⟩).le, hq⟩
  · rintro _ ⟨⟨u, z⟩, hu', rfl⟩
    rcases (show (0 : ℝ) ≤ (u : ℂ).im from hu').lt_or_eq with h | h
    · obtain ⟨p, -, hp⟩ := hUP (show (u, z) ∈ U from h)
      exact ⟨p, hp⟩
    · rcases eq_one_or_eq_exp_pi h.symm with rfl | rfl
      · obtain ⟨w, hw⟩ := e0.subset ⟨z, rfl⟩
        exact ⟨(w, 0), hw⟩
      · obtain ⟨w, hw⟩ := e1.subset ⟨z, rfl⟩
        exact ⟨(w, 1), hw⟩

/-- **The annulus is boundary parallel.** -/
theorem isBoundaryParallel_of_band [CompactSpace X] (hirr : Canon.IsIrreducible X)
    (hXo : Manifold3.IsOrientableManifold X)
    (htori : ∀ x ∈ Canon.manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle))
    (hc : IsBand c) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ)
    (hAB : A ∩ B = range fun p => c (p, 0)) {g : X} (hg : g ∈ range fun p => c (p, 0))
    (hgA : g ∈ closure Aᶜ) (hgB : g ∈ closure Bᶜ)
    (hcore : ∀ d : ℤ, d ≠ 0 → ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => c ((z ^ d, 0), 0), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩ :
        C(Circle, X)))
    (harc : ∀ {a b : X} (η : Path a b), a ∈ range (fun p => c (p, 0)) →
      b ∈ range (fun p => c (p, 0)) → (∀ t, η t ∈ A ∩ Canon.manifoldBoundary 3 X) →
      ∃ ρ : Path a b, (∀ t, ρ t ∈ range fun p => c (p, 0)) ∧ η.Homotopic ρ) :
    Manifold3.IsBoundaryParallel (range fun p => c (p, 0)) := by
  have hM := hirr.1
  have := hM.t2Space
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hn : ∀ i : I, i = 0 ∨ i = 1 → ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => c ((z, i), 0), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩ :
        C(Circle, X)) := fun i _ ⟨y, hy⟩ => hcore 1 one_ne_zero ⟨y, .trans ?_ hy⟩
  swap
  · exact ⟨{ toFun := fun q => c ((q.2, ⟨(q.1 : ℝ) * i, by
               exact ⟨mul_nonneg q.1.2.1 i.2.1, mul_le_one₀ q.1.2.2 i.2.1 i.2.2⟩⟩), 0)
             continuous_toFun := hc.isOpenEmbedding.continuous.comp (by fun_prop)
             map_zero_left := fun z => by simp
             map_one_left := fun z => by simp }⟩
  obtain ⟨c', hc', hc0, G₁, H₁, hG, hH, hGH, hU, hG0, hends⟩ := exists_outerAnnuli hc
    (fun i hi => htori _ ((hc.mem_boundary _).2 hi)) hn
  set G := range fun p => c (p, 0) with hGdef
  have hG' : (range fun p => c' (p, 0)) = G := congrArg range (funext hc0)
  have hoff : ∀ p t, c' (p, t) ∈ G → t = 0 := fun p t h => by
    obtain ⟨p', hp'⟩ := hG'.ge h
    exact (Prod.mk.inj (hc'.isOpenEmbedding.injective hp')).2.symm
  have hside : ∀ K : Set X, IsPreconnected K → Disjoint K G → K ⊆ Bᶜ ∨ K ⊆ Aᶜ := fun K hK hd =>
    IsPreconnected.subset_or_subset hB.isOpen_compl hA.isOpen_compl
      (disjoint_left.2 fun y h1 h2 => (hcov.ge (mem_univ y)).elim h2 h1)
      (fun y hy => (em (y ∈ B)).elim (fun h => .inr fun hA' => disjoint_left.1 hd hy
        (hAB.subset ⟨hA', h⟩)) .inl) hK
  -- the sign of the side in `A`
  obtain ⟨s, hs, hsA, hsB⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ p r, 0 < r → c' (p, s * r) ∈ Bᶜ) ∧ ∀ p r, 0 < r → c' (p, -s * r) ∈ Aᶜ := by
    have hhalf : ∀ ε : ℝ, ε ≠ 0 →
        (∀ p r, 0 < r → c' (p, ε * r) ∈ Bᶜ) ∨ ∀ p r, 0 < r → c' (p, ε * r) ∈ Aᶜ := fun ε hε => by
      let f : (Circle × I) × ℝ → X := fun q => c' (q.1, ε * q.2)
      have hK : IsPreconnected (f '' (univ ×ˢ Ioi 0)) := (isPreconnected_univ.prod
        isPreconnected_Ioi).image _ (hc'.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
      refine (hside _ hK (disjoint_left.2 ?_)).imp (fun h p r hr => h ⟨(p, r), ⟨mem_univ _, hr⟩,
        rfl⟩) fun h p r hr => h ⟨(p, r), ⟨mem_univ _, hr⟩, rfl⟩
      rintro _ ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩ h
      exact mul_ne_zero hε (ne_of_gt hr) (hoff _ _ h)
    -- `range c'` lies on neither side
    have hboth : ∀ K : Set X, g ∈ closure Kᶜ → ¬ range c' ⊆ K := fun K hgK hK => by
      obtain ⟨p, hp⟩ := hg
      obtain ⟨y, hy, hyK⟩ := _root_.mem_closure_iff.1 hgK _ hc'.isOpenEmbedding.isOpen_range
        ⟨(p, 0), (hc0 p).trans hp⟩
      exact hyK (hK hy)
    have hA1 : (∀ p r, 0 < r → c' (p, (1 : ℝ) * r) ∈ Bᶜ) → (∀ p r, 0 < r →
        c' (p, (-1 : ℝ) * r) ∈ Bᶜ) → False := fun h h' => by
      refine hboth A hgA (range_subset_iff.2 fun ⟨p, t⟩ => ?_)
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact (hcov.ge (mem_univ _)).resolve_right (by simpa using h' p (-t) (by linarith))
      · exact (hAB.ge (hG' ▸ mem_range_self p)).1
      · exact (hcov.ge (mem_univ _)).resolve_right (by simpa using h p t ht)
    have hB1 : (∀ p r, 0 < r → c' (p, (1 : ℝ) * r) ∈ Aᶜ) → (∀ p r, 0 < r →
        c' (p, (-1 : ℝ) * r) ∈ Aᶜ) → False := fun h h' => by
      refine hboth B hgB (range_subset_iff.2 fun ⟨p, t⟩ => ?_)
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact (hcov.ge (mem_univ _)).resolve_left (by simpa using h' p (-t) (by linarith))
      · exact (hAB.ge (hG' ▸ mem_range_self p)).2
      · exact (hcov.ge (mem_univ _)).resolve_left (by simpa using h p t ht)
    rcases hhalf 1 one_ne_zero with h | h <;> rcases hhalf (-1) (by norm_num) with h' | h'
    · exact (hA1 h h').elim
    · exact ⟨1, .inl rfl, h, h'⟩
    · exact ⟨-1, .inr rfl, h', by rw [neg_neg]; exact h⟩
    · exact (hB1 h h').elim
  have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  -- the side torus
  obtain ⟨Φ₀, hΦ₀, hsub₀, hside₀, hcomp₀, hcor₀⟩ :=
    exists_sideTori hc' hXo hM hG hH hGH hU hG0 hends hs
  have hbd : ∀ x : cut c', (x : X) ∈ range Φ₀ → x ∈ Canon.manifoldBoundary 3 (cut c') :=
    fun x hx => by
      obtain ⟨z, hz, hzx⟩ := (hcomp₀ x hx).subset hx
      rw [← Subtype.ext hzx]
      exact connectedComponentIn_subset _ _ hz
  obtain ⟨Φ, hΦ, hr, hsideΦ, hcor0, hcor1⟩ :=
    exists_sideTorus_halves hc' hM Φ₀ hΦ₀ hsub₀ hs hside₀ hbd fun i =>
      hcor₀ i s hs ⟨c' ((1, i), s), ⟨1, rfl⟩, hside₀ ⟨(1, i), rfl⟩⟩
  rw [← hr] at hsub₀ hside₀ hcomp₀ hbd
  have hΦA : range Φ ⊆ Bᶜ := by
    have hd : Disjoint (range Φ) G := disjoint_left.2 fun y hy ⟨p, hp⟩ => by
      have h1 := hc'.mem_cut_iff.1 (show c' (p, 0) ∈ cut c' from
        ((hc0 p).trans hp) ▸ hsub₀ hy)
      norm_num at h1
    refine (hside _ (isPreconnected_range Φ.continuous) hd).resolve_right fun h => ?_
    exact h (hside₀ ⟨((1 : Circle), (0 : I)), rfl⟩) ((hcov.ge (mem_univ _)).resolve_right
      (by simpa using hsA ((1 : Circle), (0 : I)) 1 one_pos))
  have hlow : ∀ q : Circle × Circle, (q.1 : ℂ).im ≤ 0 →
      Φ q ∈ A ∩ Canon.manifoldBoundary 3 X := fun q hq => by
    refine ⟨(hcov.ge (mem_univ _)).resolve_right (hΦA (mem_range_self q)), ?_⟩
    rcases hq.lt_or_eq with hlt | h0
    · rcases (hc'.mem_boundary_cut_iff hM).1 (hbd ⟨_, hsub₀ (mem_range_self q)⟩
        (mem_range_self q)) with h | ⟨⟨p, t⟩, ht, hpq⟩
      · exact h
      have hts : t = s ∨ t = -s := by
        rcases (abs_eq zero_le_one).1 (show |t| = 1 from ht) with rfl | rfl <;>
          rcases hs with rfl | rfl <;> simp
      rcases hts with rfl | rfl
      · obtain ⟨q', hq', hqq⟩ := hsideΦ.subset ⟨p, rfl⟩
        rw [hΦ (hqq.trans hpq)] at hq'
        exact absurd hq' (not_le.2 hlt)
      · have h1 : c' (p, -s * 1) ∈ Aᶜ := hsB p 1 one_pos
        rw [mul_one] at h1
        exact absurd ((hcov.ge (mem_univ _)).resolve_right (hΦA ⟨q, hpq.symm⟩)) h1
    · rcases eq_one_or_eq_exp_pi h0 with h | h
      · obtain ⟨w, hw : _ = Φ (1, q.2)⟩ := hcor0.subset ⟨q.2, rfl⟩
        rw [show q = (1, q.2) from Prod.ext h rfl, ← hw]
        exact (hc'.mem_boundary _).2 (.inl rfl)
      · obtain ⟨w, hw : _ = Φ (Circle.exp π, q.2)⟩ := hcor1.subset ⟨q.2, rfl⟩
        rw [show q = (Circle.exp π, q.2) from Prod.ext h rfl, ← hw]
        exact (hc'.mem_boundary _).2 (.inr rfl)
  -- the null curve and the core
  obtain ⟨x₀, hx₀⟩ := hcor0.subset ⟨1, rfl⟩
  obtain ⟨x₁, hx₁⟩ := hcor1.subset ⟨1, rfl⟩
  obtain ⟨γ, hγ, hnull⟩ := exists_null_curve hc'.isOpenEmbedding s Φ
    (Φ.continuous.isClosedEmbedding hΦ).isEmbedding hsideΦ hx₀.symm hx₁.symm
    (A := A ∩ Canon.manifoldBoundary 3 X) hlow (fun z e he r => by
      refine ⟨?_, (hc'.mem_boundary _).2 he⟩
      rcases r.2.1.lt_or_eq with hr | hr
      · exact (hcov.ge (mem_univ _)).resolve_right (by rw [mul_comm]; exact hsA _ _ hr)
      · rw [← hr, zero_mul, hc0]
        exact (hAB.ge (mem_range_self _)).1)
    (by rw [hG']; exact fun η => harc η)
  have hΦcore : ∀ d : ℤ, d ≠ 0 →
      ¬ (Φ.comp ⟨fun z => (1, z ^ d), by fun_prop⟩ : C(Circle, X)).Nullhomotopic := by
    intro d hd hnull'
    obtain ⟨η, hη⟩ := exists_reparam (f := fun z => Φ (1, z)) (g := fun z => c' ((z, 0), s))
      (Φ.continuous.comp (by fun_prop)) (hc'.isOpenEmbedding.continuous.comp (by fun_prop))
      (fun a b h => (Prod.mk.inj (hΦ h)).2)
      (fun a b h => (Prod.mk.inj (Prod.mk.inj (hc'.isOpenEmbedding.injective h)).1).1) hcor0
    let zp : ℤ → C(Circle, Circle) := fun k => ⟨fun z => z ^ k, continuous_zpow k⟩
    let f : C(Circle, Circle) := (η : C(Circle, Circle)).comp (zp d)
    obtain ⟨e, he, hfe⟩ : ∃ e : ℤ, e ≠ 0 ∧ f.Homotopic (zp e) := by
      refine ⟨Circle.degree f, ?_, Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm⟩
      rw [Circle.degree_comp, Circle.degree_zpow]
      rcases Circle.degree_homeomorph η with h | h <;> simp [h, hd]
    let k : C(Circle, X) :=
      ⟨fun w => c' ((w, 0), s), hc'.isOpenEmbedding.continuous.comp (by fun_prop)⟩
    obtain ⟨y, hy⟩ := hnull'
    refine hcore e he ⟨y, .trans (.trans ?_ (.comp (.refl k) hfe.symm)) (.trans ?_ hy)⟩
    · exact ⟨{ toFun := fun q => c' ((q.2 ^ e, 0), (q.1 : ℝ) * s)
               continuous_toFun := hc'.isOpenEmbedding.continuous.comp (by fun_prop)
               map_zero_left := fun z => by simp [hc0]
               map_one_left := fun z => by simp [k, zp] }⟩
    · rw [show k.comp f = Φ.comp ⟨fun z => (1, z ^ d), by fun_prop⟩ from
        ContinuousMap.ext fun z => hη _]
  -- the solid torus behind the side torus
  have hγ' : ¬ γ.Nullhomotopic := fun h => by
    have := Circle.degree_eq_zero_iff_nullhomotopic.2 (h.comp_right ContinuousMap.fst)
    omega
  obtain ⟨-, V, F, hmodel, H, hH⟩ := exists_homeomorph_region hM hc' Φ hΦ hsub₀ hs hside₀ hcomp₀
    (x := Φ (1, 1)) (mem_range_self _)
    (fun V F => ∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ V,
      ∀ p, (φ p : X) ∈ F ↔ ‖(p.1 : ℂ)‖ = 1) fun e he hei hhom => by
      obtain ⟨V, hV, hVint, hFV, hVo, hVc, hFcl, hφ⟩ := exists_solidTorus_region hirr he hei γ
        ⟨fun z => (1, z), by fun_prop⟩ hγ'
        (by
          obtain ⟨y, hy⟩ := hnull
          exact ⟨y, (hhom.comp (.refl γ)).trans hy⟩)
        (fun ⟨y, hy⟩ => hΦcore 1 one_ne_zero ⟨y, by
          have h := (hhom.symm.comp
            (.refl ⟨fun z : Circle => ((1 : Circle), z), by fun_prop⟩)).trans hy
          convert h using 1
          ext z
          simp⟩)
      refine ⟨V, hV, hFV, hVo, hVc, hFcl, fun h => ?_, hφ⟩
      exact (hc'.mem_boundary (((1 : Circle), (0 : I)), 0)).2 (.inl rfl)
        (hVint (h ⟨((1 : Circle), (0 : I)), rfl⟩))
  obtain ⟨φ₀, hφ₀⟩ := hmodel
  let Y := connectedComponentIn (cut c') (Φ (1, 1))
  let φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ Y := φ₀.trans H.symm
  have hφ : ∀ p, (φ p : X) ∈ range Φ ↔ ‖(p.1 : ℂ)‖ = 1 := fun p => by
    refine (hH _).symm.trans (Iff.trans ?_ (hφ₀ p))
    rw [show φ p = H.symm (φ₀ p) from rfl, H.apply_symm_apply]
  have hΦY : range Φ ⊆ Y := (isPreconnected_range Φ.continuous).subset_connectedComponentIn
    (mem_range_self _) hsub₀
  obtain ⟨n, Fs, hFs⟩ := exists_homeomorph_sheared φ Φ hΦ hΦY hφ γ hγ hnull hΦcore
  obtain ⟨P, hP0, hPlow, hPedge⟩ := exists_product_of_sheared hΦ Fs hFs
  -- the product region: across the band, then through the solid torus
  have hPc : ∀ t : I, Continuous fun a => (P (a, t) : X) := fun t =>
    continuous_subtype_val.comp (P.continuous.comp (by fun_prop))
  have hP0e : IsEmbedding fun a => (P (a, 0) : X) :=
    ((hPc 0).isClosedEmbedding fun a b h =>
      (Prod.mk.inj (P.injective (Subtype.ext h))).1).isEmbedding
  choose Q hQ using fun p : Circle × I =>
    (hP0.symm.subset (hsideΦ.subset (mem_range_self p)) :
      c' (p, s) ∈ range fun a => (P (a, 0) : X))
  have hQc : Continuous Q := hP0e.continuous_iff.2
    ((hc'.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).congr
      fun p => (hQ p).symm)
  let k : (Circle × I) × I → X := fun q => if (q.2 : ℝ) ≤ 1 / 2 then c' (q.1, s * (2 * q.2))
    else P (Q q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1))
  have hk : Continuous k := by
    refine Continuous.if_le (hc'.isOpenEmbedding.continuous.comp (by fun_prop))
      (continuous_subtype_val.comp (P.continuous.comp ((hQc.comp continuous_fst).prodMk
        (continuous_projIcc.comp (by fun_prop))))) (by fun_prop) continuous_const
      fun q hq => ?_
    rw [hq]
    norm_num [← hQ]
  have hcut : ∀ (p : Circle × I) (r : ℝ), 0 ≤ r → r ≤ 1 → c' (p, s * r) ∈ cut c' → r = 1 :=
    fun p r h0 h1 h => by
      have := hc'.mem_cut_iff.1 h
      rw [abs_mul, hs', one_mul, abs_of_nonneg h0] at this
      linarith
  have hki : Injective k := by
    have hmix : ∀ (p p' : Circle × I) (t : I) (u : I), (t : ℝ) ≤ 1 / 2 →
        c' (p, s * (2 * t)) = P (Q p', u) → (t : ℝ) = 1 / 2 ∧ p = p' ∧ u = 0 :=
          fun p p' t u ht h => by
      have hr := hcut p (2 * t) (by linarith [t.2.1]) (by linarith)
        (h ▸ connectedComponentIn_subset _ _ (P (Q p', u)).2)
      rw [hr, mul_one, ← hQ] at h
      obtain ⟨hQQ, hu⟩ := Prod.mk.inj (P.injective (Subtype.ext h))
      refine ⟨by linarith, ?_, hu.symm⟩
      exact (Prod.mk.inj (hc'.isOpenEmbedding.injective (by rw [← hQ p, ← hQ p', hQQ]))).1
    have hproj : ∀ t : I, 1 / 2 < (t : ℝ) →
        (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) : ℝ) = 2 * t - 1 := fun t ht => by
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]
    rintro ⟨p, t⟩ ⟨p', t'⟩ h
    simp only [k] at h
    split_ifs at h with ht ht' ht'
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (hc'.isOpenEmbedding.injective h)
      have : (t : ℝ) = t' := by
        have := mul_left_cancel₀ (show s ≠ 0 by rintro rfl; simp at hs') h2
        linarith
      exact Prod.ext h1 (Subtype.ext this)
    · obtain ⟨-, -, hu⟩ := hmix p p' t _ ht h
      have := congrArg Subtype.val hu
      rw [hproj t' (not_le.1 ht'), Icc.coe_zero] at this
      linarith [not_le.1 ht']
    · obtain ⟨-, -, hu⟩ := hmix p' p t' _ ht' h.symm
      have := congrArg Subtype.val hu
      rw [hproj t (not_le.1 ht), Icc.coe_zero] at this
      linarith [not_le.1 ht]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (P.injective (Subtype.ext h))
      have h3 := congrArg Subtype.val h2
      rw [hproj t (not_le.1 ht), hproj t' (not_le.1 ht')] at h3
      have h4 : p = p' := (Prod.mk.inj (hc'.isOpenEmbedding.injective
        (by rw [← hQ p, ← hQ p', h1]))).1
      exact Prod.ext h4 (Subtype.ext (by linarith))
  have he : IsEmbedding fun p : Circle × I => c (p, 0) :=
    hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e₀ := he.toHomeomorph
  refine ⟨fun q => k (e₀.symm q.1, q.2), (hk.isClosedEmbedding hki).isEmbedding.comp
    ((e₀.symm.prodCongr (Homeomorph.refl I)).isEmbedding), fun g => ?_, fun g => ?_,
    fun g hg t => ?_⟩
  · obtain ⟨p, rfl⟩ := e₀.surjective g
    simp [k, hc0, e₀]
  · have : k (e₀.symm g, 1) = P (Q (e₀.symm g), 1) := by
      norm_num [k, projIcc_of_mem]
    rw [TopManifold.boundary_eq_other_of_other hM]
    show k (e₀.symm g, 1) ∈ _
    obtain ⟨q, hq, hqP⟩ := hPlow (Q (e₀.symm g)) 1 (.inr (.inr rfl))
    rw [this, ← hqP]
    exact (hlow q hq).2
  · obtain ⟨p, rfl⟩ := e₀.surjective g
    rw [TopManifold.boundary_eq_other_of_other hM] at hg ⊢
    have hp : p.2 = 0 ∨ p.2 = 1 := (hc.mem_boundary (p, 0)).1 hg
    show k (e₀.symm (e₀ p), t) ∈ _
    rw [e₀.symm_apply_apply]
    simp only [k]
    split_ifs
    · exact (hc'.mem_boundary _).2 hp
    · have hQ2 : (Q p).2 = 0 ∨ (Q p).2 = 1 := hPedge _ (by
        rw [show (P (Q p, 0) : X) = c' (p, s) from hQ p]
        rcases hp with h | h
        · obtain ⟨z, hz⟩ := hcor0.symm.subset ⟨p.1, rfl⟩
          exact ⟨(1, z), by simp, hz.trans (by rw [← h])⟩
        · obtain ⟨z, hz⟩ := hcor1.symm.subset ⟨p.1, rfl⟩
          exact ⟨(Circle.exp π, z), by simp [Circle.coe_exp, Complex.exp_pi_mul_I],
            hz.trans (by rw [← h])⟩)
      obtain ⟨q, hq, hqP⟩ := hPlow (Q p) _ (hQ2.imp id .inl)
      rw [← hqP]
      exact (hlow q hq).2

end CyclicSurgery
