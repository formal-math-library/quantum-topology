/-
Matched bands from annuli with product collars.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.BandStraightening

/-!
# Matched bands from annuli with collars

An annulus of a level with a product collar gives a band: the strip at a rim is about a circle in
the class of the fibre, so it is straight in a chart of its torus.  A bounded map of two annuli
that is the given map on the rims carries one band to the other with boundedly many pieces, when
the given map carries the collar to the collar at the rims.

## Main definitions

* `LowDimensionalTopology.Tower.IsAnnulusCollar`: a product collar with bounded pieces both ways.

## Main results

* `LowDimensionalTopology.Tower.IsAnnulusCollar.isSeifertBand`: the band of an annulus.
* `LowDimensionalTopology.Tower.exists_bands_of_collars`: matched bands.
-/

open Set Real Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A product collar `c` of the set `A` in `X`, open there, that meets the frontier over the rims
alone, with `K` pieces both ways, off whose open middle `X` is a polyhedron. -/
structure IsAnnulusCollar (K : ℕ) (X A : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  continuousOn : ContinuousOn c (A ×ˢ Icc (-3) 3)
  injOn : InjOn c (A ×ˢ Icc (-3) 3)
  mapsTo : MapsTo c (A ×ˢ Icc (-3) 3) X
  apply_zero : ∀ x ∈ A, c (x, 0) = x
  mem_frontier_iff : ∀ p ∈ A ×ˢ Icc (-3 : ℝ) 3, c p ∈ frontier X ↔ p.1 ∈ frontier X
  exists_isOpen : ∃ O, IsOpen O ∧ O ∩ X = c '' (A ×ˢ Ioo (-3) 3)
  hasPiecesOn : HasPiecesOn K c (A ×ˢ Icc (-3) 3)
  exists_inverse : ∃ ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ,
    HasPiecesOn K ci (c '' (A ×ˢ Icc (-3) 3)) ∧ LeftInvOn ci c (A ×ˢ Icc (-3) 3)
  polyhedron : IsPolyhedronWith K (X \ c '' (A ×ˢ Ioo (-1) 1))

variable {t : ℕ} {X X' A A' : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {h' : ∀ x : X', FundamentalGroup X' x} {K : ℕ}
  {c c' : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a a' : Circle × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3)}

/-- The map of the boxes given by a parametrisation of an annulus and a collar. -/
def annulusBand (a : Circle × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) (p : Circle × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c (a (p.1, projIcc 0 1 zero_le_one p.2.1), p.2.2)

/-- A middle of the band of an annulus is the middle of its collar. -/
theorem image_annulusBand (s : Set ℝ) (hr : range a = A) :
    annulusBand a c '' (univ ×ˢ Icc 0 1 ×ˢ s) = c '' (A ×ˢ s) := by
  subst hr
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨mem_range_self _, hp.2.2⟩, rfl⟩
  · rintro ⟨⟨_, r⟩, ⟨⟨⟨z, u⟩, rfl⟩, hr⟩, rfl⟩
    exact ⟨(z, u, r), ⟨trivial, u.2, hr⟩, by simp [annulusBand]⟩

/-- A loop in the class of the fibre is not null-homotopic. -/
theorem IsFibreClass.not_nullhomotopic (hh : IsFibreClass X h) (f : C(Circle, X))
    {l : Path (f 1) (f 1)} (hl : ∀ s : unitInterval, l s = f (Circle.exp (2 * π * (s : ℝ))))
    (hc : fromPath (qmk l) = h (f 1)) : ¬ f.Nullhomotopic := by
  intro hf
  refine hh.infinite (f 1) ?_
  let turn : Path (1 : Circle) 1 :=
    { toFun := fun s => Circle.exp (2 * π * (s : ℝ))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  rw [← hc, show l = turn.map f.continuous from Path.ext (funext hl)]
  rw [show fromPath (qmk (turn.map f.continuous)) = FundamentalGroup.map f 1 (fromPath (qmk turn))
    from rfl, FundamentalGroup.map_eq_one_of_nullhomotopic f hf]
  exact IsOfFinOrder.one

/-- **The band of an annulus with a collar.** -/
theorem IsAnnulusCollar.isSeifertBand (hX : IsSeifertLevel t X h) (hc : IsAnnulusCollar K X A c)
    (hac : Continuous a) (hai : Function.Injective a) (hr : range a = A)
    (hrim : ∀ p, a p ∈ frontier X ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)
    (hne : connectedComponentIn (frontier X) (a (1, 0)) ≠
      connectedComponentIn (frontier X) (a (1, 1)))
    (hcore : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = a (1, 0) → ∃ l : Path x x,
      (∀ s : unitInterval,
        (l s : EuclideanSpace ℝ (Fin 3)) = a (Circle.exp (2 * π * (s : ℝ)), 0)) ∧
      fromPath (qmk l) = h x) :
    IsSeifertBand X h (annulusBand a c) := by
  have hmem : ∀ q, a q ∈ A := fun q => hr ▸ mem_range_self q
  have hbox : ∀ p ∈ seifertBandBox 2,
      (a (p.1, projIcc 0 1 zero_le_one p.2.1), p.2.2) ∈ A ×ˢ Icc (-3 : ℝ) 3 := fun p hp =>
    ⟨hmem _, Icc_subset_Icc (by norm_num) (by norm_num) hp.2.2⟩
  have hend0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 := projIcc_left _
  have hend1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 := projIcc_right _
  refine
    { continuousOn := hc.continuousOn.comp ((hac.comp (continuous_fst.prodMk
        (continuous_projIcc.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd)).continuousOn hbox
      injOn := fun p hp q hq e => ?_
      mapsTo := fun p hp => hc.mapsTo (hbox p hp)
      mem_frontier_iff := fun p hp => ?_
      exists_isOpen := ?_
      core := fun x hx => ?_
      components_ne := ?_
      exists_chart := fun e he => ?_ }
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.injOn (hbox p hp) (hbox q hq) e)
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hai e₁)
    exact Prod.ext e₃ (Prod.ext (by
      simpa [projIcc_of_mem zero_le_one hp.2.1, projIcc_of_mem zero_le_one hq.2.1] using e₄) e₂)
  · rw [show annulusBand a c p = c (a (p.1, projIcc 0 1 zero_le_one p.2.1), p.2.2) from rfl,
      hc.mem_frontier_iff _ (hbox p hp), hrim]
    simp [projIcc_of_mem zero_le_one hp.2.1]
  · obtain ⟨O, hO, hOX⟩ := hc.exists_isOpen
    have hA : IsCompact A := hr ▸ isCompact_range hac
    refine ⟨O \ c '' (A ×ˢ (Icc (-3) (-2) ∪ Icc 2 3)), hO.sdiff ?_, ?_⟩
    · refine ((hA.prod (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn
        (hc.continuousOn.mono (prod_mono subset_rfl ?_))).isClosed
      exact union_subset (Icc_subset_Icc le_rfl (by norm_num))
        (Icc_subset_Icc (by norm_num) le_rfl)
    · rw [image_annulusBand _ hr]
      ext y
      constructor
      · rintro ⟨⟨hyO, hy⟩, hyX⟩
        obtain ⟨⟨x, s⟩, hp, rfl⟩ := hOX.subset ⟨hyO, hyX⟩
        refine ⟨(x, s), ⟨hp.1, ?_, ?_⟩, rfl⟩ <;> by_contra hle <;>
          refine hy ⟨(x, s), ⟨hp.1, ?_⟩, rfl⟩
        · exact Or.inl ⟨hp.2.1.le, not_lt.1 hle⟩
        · exact Or.inr ⟨not_lt.1 hle, hp.2.2.le⟩
      · rintro ⟨⟨x, s⟩, hp, rfl⟩
        have hp3 : (x, s) ∈ A ×ˢ Ioo (-3 : ℝ) 3 :=
          ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
        obtain ⟨hO', hX'⟩ := hOX.superset (mem_image_of_mem c hp3)
        refine ⟨⟨hO', ?_⟩, hX'⟩
        rintro ⟨q, hq, e⟩
        have hq3 : q.2 ∈ Icc (-3 : ℝ) 3 := by
          rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
        rw [hc.injOn ⟨hq.1, hq3⟩ ⟨hp.1, Ioo_subset_Icc_self hp3.2⟩ e] at hq
        rcases hq.2 with h | h <;> linarith [h.1, h.2, hp.2.1, hp.2.2]
  · simp only [annulusBand, hend0, hc.apply_zero _ (hmem _)] at hx ⊢
    exact hcore x hx
  · simpa only [annulusBand, hend0, hend1, hc.apply_zero _ (hmem _)] using hne
  -- a strip at a rim is straight in a chart of its torus
  set u : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one e with hu
  have hue : (u : ℝ) = e := by rcases he with rfl | rfl <;> simp [u]
  have hfr : ∀ z, ∀ s ∈ Icc (-3 : ℝ) 3, c (a (z, u), s) ∈ frontier X := fun z s hs =>
    (hc.mem_frontier_iff _ ⟨hmem _, hs⟩).2 ((hrim _).2 (by rw [hue]; exact he))
  have hsub : ∀ s ∈ Icc (-2 : ℝ) 3, s ∈ Icc (-3 : ℝ) 3 := fun s hs =>
    ⟨by linarith [hs.1], hs.2⟩
  set T := connectedComponentIn (frontier X) (a (1, u))
  have hstripc : ContinuousOn (fun p : Circle × ℝ => c (a (p.1, u), p.2)) (univ ×ˢ Icc (-2) 3) :=
    hc.continuousOn.comp ((hac.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd).continuousOn fun p hp => ⟨hmem _, hsub _ hp.2⟩
  have hstrip : (fun p : Circle × ℝ => c (a (p.1, u), p.2)) '' (univ ×ˢ Icc (-2) 3) ⊆ T := by
    have hcon : ConnectedSpace Circle :=
      Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine ((isPreconnected_univ.prod isPreconnected_Icc).image _
      hstripc).subset_connectedComponentIn ⟨(1, 0), ⟨trivial, by norm_num⟩,
      hc.apply_zero _ (hmem _)⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hfr _ _ (hsub _ hp.2)
  obtain ⟨ψ⟩ := hX.tori (a (1, u)) ((hrim _).2 (by rw [hue]; exact he))
  classical
  have hTm : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3, c (a (p.1, u), p.2) ∈ T := fun p hp =>
    hstrip ⟨p, hp, rfl⟩
  let η : Circle × ℝ → Circle × Circle := fun p =>
    if hp : p ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3 then ψ ⟨_, hTm p hp⟩ else 1
  have hη : ∀ p (hp : p ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3), η p = ψ ⟨_, hTm p hp⟩ :=
    fun p hp => dif_pos hp
  have hηc : ContinuousOn η (univ ×ˢ Icc (-2) 3) := continuousOn_iff_continuous_domRestrict.2
    ((ψ.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hstripc).subtype_mk
      fun p => hTm p.1 p.2)).congr fun p => (hη p.1 p.2).symm)
  have hηi : InjOn η (univ ×ˢ Icc (-2) 3) := fun p hp q hq e => by
    rw [hη p hp, hη q hq] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.injOn ⟨hmem _, hsub _ hp.2⟩ ⟨hmem _, hsub _ hq.2⟩
      (congrArg Subtype.val (ψ.injective e)))
    exact Prod.ext (Prod.ext_iff.1 (hai e₁)).1 e₂
  have hess : ∀ γ : C(Circle, Circle × Circle), (∀ z, γ z = η (z, -2)) → ¬ γ.Nullhomotopic := by
    intro γ hγ hnull
    -- the circle at the side is the rim, and that is the core
    let ι : C(T, X) := ⟨fun y => ⟨y.1, hX.polyhedron.isClosed.frontier_subset
      (connectedComponentIn_subset _ _ y.2)⟩, by fun_prop⟩
    let f : C(Circle, X) := ⟨fun z => ⟨a (z, 0), by
      have := hc.mapsTo (show (a (z, 0), (0 : ℝ)) ∈ A ×ˢ Icc (-3 : ℝ) 3 from ⟨hmem _, by norm_num⟩)
      rwa [hc.apply_zero _ (hmem _)] at this⟩, by fun_prop⟩
    obtain ⟨l, hl, hlc⟩ := hcore (f 1) rfl
    refine hX.isFibreClass.not_nullhomotopic f (fun s => Subtype.ext (hl s)) hlc ?_
    obtain ⟨x₀, hx₀⟩ := hnull.comp_right (ι.comp (ψ.symm : C(Circle × Circle, T)))
    refine ⟨x₀, ContinuousMap.Homotopic.trans ?_ hx₀⟩
    have hmemA : ∀ (z : Circle) (v : Icc (0 : ℝ) 1) {s : ℝ}, s ∈ Icc (-3 : ℝ) 3 →
        c (a (z, v), s) ∈ X := fun z v s hs => hc.mapsTo ⟨hmem _, hs⟩
    let v : unitInterval → Icc (0 : ℝ) 1 := fun r =>
      ⟨(r : ℝ) * u, mul_nonneg r.2.1 u.2.1, mul_le_one₀ r.2.2 u.2.1 u.2.2⟩
    have hs2 : ∀ r : unitInterval, -2 * (r : ℝ) ∈ Icc (-3 : ℝ) 3 := fun r =>
      ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
    refine ⟨⟨⟨fun q => ⟨c (a (q.2, v q.1), -2 * (q.1 : ℝ)), hmemA _ _ (hs2 q.1)⟩,
      (hc.continuousOn.comp_continuous (by fun_prop) fun q => ⟨hmem _, hs2 q.1⟩).subtype_mk _⟩,
      fun z => ?_, fun z => ?_⟩⟩
    · refine Subtype.ext ?_
      show c (a (z, v 0), -2 * (0 : ℝ)) = a (z, 0)
      rw [mul_zero, show v 0 = 0 from Subtype.ext (zero_mul _), hc.apply_zero _ (hmem _)]
    · refine Subtype.ext ?_
      have hs' : ((z, -2) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3 :=
        ⟨trivial, by norm_num⟩
      show c (a (z, v 1), -2 * (1 : ℝ)) = ((ψ.symm (γ z) : T) : EuclideanSpace ℝ (Fin 3))
      rw [hγ, hη _ hs', ψ.symm_apply_apply, mul_one, show v 1 = u from Subtype.ext (one_mul _)]
  obtain ⟨τ, hτ⟩ := exists_band_straightening hηc hηi hess
  refine ⟨fun q => (ψ.symm (τ q) : EuclideanSpace ℝ (Fin 3)), by fun_prop,
    Subtype.val_injective.comp (ψ.symm.injective.comp τ.injective), ?_, fun z s hs => ?_⟩
  · have hT : T = connectedComponentIn (frontier X) (annulusBand a c (1, e, 0)) := by
      show T = connectedComponentIn (frontier X) (c (a (1, u), 0))
      rw [hc.apply_zero _ (hmem _)]
    rw [← hT, show (fun q => ((ψ.symm (τ q) : T) : EuclideanSpace ℝ (Fin 3))) =
      Subtype.val ∘ (τ.trans ψ.symm) from rfl, range_comp, (τ.trans ψ.symm).surjective.range_eq,
      image_univ, Subtype.range_coe]
  · have hs' : ((z, s) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 3 :=
      ⟨trivial, hs.1, by linarith [hs.2]⟩
    show (ψ.symm (τ (z, Circle.exp (s * (π / 3)))) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hτ z s hs, hη _ hs', ψ.symm_apply_apply]
    rfl

/-- **Matched bands of two annuli.**  `φ` is a map of the annuli with `N` pieces that is `g` on the
rims, where `g` carries the collar of the one to that of the other.  Then the levels have matched
bands, and the map of the bands has `K * N * K` pieces. -/
theorem exists_bands_of_collars {t' N : ℕ}
    {g φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h') (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hc : IsAnnulusCollar K X A c) (hc' : IsAnnulusCollar K X' A' c')
    (hrimc : ∀ x ∈ A, x ∈ frontier X → ∀ s ∈ Icc (-2 : ℝ) 2, g (c (x, s)) = c' (g x, s))
    (e : Circle × Icc (0 : ℝ) 1 ≃ₜ A)
    (he : ∀ p, (e p : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)
    (hne : connectedComponentIn (frontier X) (e (1, 0) : EuclideanSpace ℝ (Fin 3)) ≠
      connectedComponentIn (frontier X) (e (1, 1) : EuclideanSpace ℝ (Fin 3)))
    (hcore : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = e (1, 0) → ∃ l : Path x x,
      (∀ s : unitInterval,
        (l s : EuclideanSpace ℝ (Fin 3)) = e (Circle.exp (2 * π * (s : ℝ)), 0)) ∧
      fromPath (qmk l) = h x)
    (hcore' : ∀ x : X', (x : EuclideanSpace ℝ (Fin 3)) = g (e (1, 0)) → ∃ l : Path x x,
      (∀ s : unitInterval,
        (l s : EuclideanSpace ℝ (Fin 3)) = g (e (Circle.exp (2 * π * (s : ℝ)), 0))) ∧
      fromPath (qmk l) = h' x)
    (hφ : HasPiecesOn N φ A) (hφc : ContinuousOn φ A) (hφb : BijOn φ A A')
    (hφg : EqOn φ g (A ∩ frontier X)) (hrims : g '' (A ∩ frontier X) = A' ∩ frontier X') :
    ∃ (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertBand X h β ∧ IsSeifertBand X' h' β' ∧
      (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
      (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
      IsPolyhedronWith K (seifertCut X β) ∧ IsPolyhedronWith K (seifertCut X' β') ∧
      HasPiecesOn (K * (N * K)) G (β '' seifertBandBox 1) := by
  let a : Circle × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun p => e p
  let a' : Circle × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun p => φ (a p)
  have hac : Continuous a := by fun_prop
  have hai : Function.Injective a := Subtype.val_injective.comp e.injective
  have hr : range a = A := by
    show range (Subtype.val ∘ e) = A
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  have hmem : ∀ p, a p ∈ A := fun p => (e p).2
  have hrim' : ∀ p, a' p ∈ frontier X' ↔ a p ∈ frontier X := fun p => by
    constructor
    · intro hp
      obtain ⟨y, hy, hyp⟩ := hrims.superset ⟨hφb.mapsTo (hmem p), hp⟩
      rw [hφb.injOn (hmem p) hy.1 (by rw [hφg hy]; exact hyp.symm)]
      exact hy.2
    · intro hp
      show φ (a p) ∈ frontier X'
      rw [hφg ⟨hmem p, hp⟩]
      exact hgb.mapsTo hp
  have hend : ∀ z : Circle, a (z, 0) ∈ frontier X := fun z => (he _).2 (Or.inl rfl)
  have hend1 : ∀ z : Circle, a (z, 1) ∈ frontier X := fun z => (he _).2 (Or.inr rfl)
  have hb : IsSeifertBand X h (annulusBand a c) := hc.isSeifertBand hX hac hai hr he hne hcore
  have hb' : IsSeifertBand X' h' (annulusBand a' c') := by
    refine hc'.isSeifertBand hX' (hφc.comp_continuous hac hmem)
      (fun p q h => hai (hφb.injOn (hmem p) (hmem q) h)) ?_ (fun p => (hrim' p).trans (he p)) ?_
      fun x hx => ?_
    · rw [show a' = φ ∘ a from rfl, range_comp, hr, hφb.image_eq]
    · show connectedComponentIn _ (φ (a (1, 0))) ≠ connectedComponentIn _ (φ (a (1, 1)))
      rw [hφg ⟨hmem _, hend 1⟩, hφg ⟨hmem _, hend1 1⟩]
      intro heq
      refine hne (connectedComponentIn_eq ?_)
      -- `g` is a homeomorphism of the compact frontiers
      have : CompactSpace (frontier X) := isCompact_iff_compactSpace.1
        (hX.polyhedron.isCompact.of_isClosed_subset isClosed_frontier
          hX.polyhedron.isClosed.frontier_subset)
      let G : frontier X ≃ₜ frontier X' := Continuous.homeoOfEquivCompactToT2
        (f := hgb.equiv g) (hgc.mapsToRestrict hgb.mapsTo)
      have hG : (⟨_, hgb.mapsTo (hend1 1)⟩ : frontier X') ∈
          connectedComponent (⟨_, hgb.mapsTo (hend 1)⟩ : frontier X') := by
        have h1 := mem_connectedComponentIn (hgb.mapsTo (hend1 1))
        rw [← heq, connectedComponentIn_eq_image (hgb.mapsTo (hend 1))] at h1
        obtain ⟨y, hy, hye⟩ := h1
        rwa [show (⟨_, hgb.mapsTo (hend1 1)⟩ : frontier X') = y from Subtype.ext hye.symm]
      rw [connectedComponentIn_eq_image (hend 1)]
      refine ⟨⟨_, hend1 1⟩, ?_, rfl⟩
      have h2 := G.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hG)
      rwa [show G.symm ⟨_, hgb.mapsTo (hend1 1)⟩ = ⟨_, hend1 1⟩ from G.symm_apply_eq.2 rfl,
        show G.symm ⟨_, hgb.mapsTo (hend 1)⟩ = ⟨_, hend 1⟩ from G.symm_apply_eq.2 rfl] at h2
    · have h0 : ∀ z, φ (a (z, 0)) = g (a (z, 0)) := fun z => hφg ⟨hmem _, hend z⟩
      simp only [a', h0] at hx ⊢
      exact hcore' x hx
  obtain ⟨ci, hci, hleft⟩ := hc.exists_inverse
  let mid : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (φ q.1, q.2)
  have hmidK : HasPiecesOn N mid (A ×ˢ Icc (-3) 3) := by
    obtain ⟨L, hL⟩ := hφ
    refine ⟨fun i => ((L i).comp AffineMap.fst).prod AffineMap.snd, fun q hq => ?_⟩
    obtain ⟨i, hi⟩ := hL q.1 hq.1
    exact ⟨i, Prod.ext hi rfl⟩
  have hmidm : MapsTo mid (A ×ˢ Icc (-3) 3) (A' ×ˢ Icc (-3) 3) := fun q hq =>
    ⟨hφb.mapsTo hq.1, hq.2⟩
  have hbox : ∀ {r : ℝ}, r ≤ 3 → ∀ p ∈ seifertBandBox r,
      (a (p.1, projIcc 0 1 zero_le_one p.2.1), p.2.2) ∈ A ×ˢ Icc (-3 : ℝ) 3 := fun hr p hp =>
    ⟨hmem _, Icc_subset_Icc (by linarith) hr hp.2.2⟩
  refine ⟨annulusBand a c, annulusBand a' c', fun y => c' (mid (ci y)), hb, hb',
    fun p hp hpe => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · have hfr : a (p.1, projIcc 0 1 zero_le_one p.2.1) ∈ frontier X :=
      (he _).2 (by rcases hpe with h | h <;> simp [h])
    show g (c (_, p.2.2)) = c' (φ _, p.2.2)
    rw [hrimc _ (hmem _) hfr _ hp.2.2, hφg ⟨hmem _, hfr⟩]
  · show c' (mid (ci (c _))) = c' (φ _, p.2.2)
    rw [hleft (hbox (by norm_num) p hp)]
  · rw [seifertCut, image_annulusBand _ hr]
    exact hc.polyhedron
  · rw [seifertCut, image_annulusBand _
      (by rw [show a' = φ ∘ a from rfl, range_comp, hr, hφb.image_eq])]
    exact hc'.polyhedron
  · have hci' : MapsTo ci (c '' (A ×ˢ Icc (-3) 3)) (A ×ˢ Icc (-3) 3) := by
      rintro _ ⟨q, hq, rfl⟩
      rwa [hleft hq]
    refine ((hc'.hasPiecesOn.comp (hmidK.comp hci hci') (hmidm.comp hci'))).mono_set ?_
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem c (hbox (by norm_num) p hp)

end LowDimensionalTopology.Tower
