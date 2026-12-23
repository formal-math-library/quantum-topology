import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossExists
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossNormal
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossScalar
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Inclusion
import Canon.Lemmas.BordismPresentation.StringNet.Marked.NormalEquiv
import Canon.Lemmas.BordismPresentation.StringNet.Marked.PullAcross
import Canon.Lemmas.StringNet.ExtendedCrossKernel

/-!
# The string nets of an extended surface in normal form are the drawn ones

On a surface with marked points and a cell decomposition that has them among its vertices, the
space of coloured dual graphs modulo the relations that fill the vertices in is the space of all
coloured graphs that end at the marked points, modulo the relations in discs.

## Main results

* `BordismPresentation.StringNets.exists_extendedClosedEquiv`: the isomorphism.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (extendedSpace extendedMk extendedLoops extendedPlaquette loopAt
  extendedCrossRelations extendedClosedSpace discSource boundaryWord)
open scoped Manifold

universe w s v u t

section Local

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type*} {P : Set S} {v : A → ℝ → S} {V : A → C}

/-- **A local function is a linear function** of the string nets with marked points. -/
theorem IsLocalIn.exists_markedMap {N : Type*} [AddCommGroup N] [Module k N]
    {f : ColouredGraph C σ univ → N} (hf : IsLocalIn k Pᶜ f) :
    ∃ φ : MarkedSpace k σ P v V →ₗ[k] N, ∀ G : MarkedGraph σ P v V, φ (markedMk k G) = f G.1 := by
  refine ⟨(markedNull k σ P v V).liftQ (Finsupp.linearCombination k fun G => f G.1)
    (Submodule.span_le.2 ?_), fun G => (Submodule.liftQ_apply _ _ _).trans (by simp)⟩
  rintro _ ⟨n, x, G, L, h, y, hd, hy, ha, hs, rfl⟩
  simpa using hf.kills hd x (fun i => (G i).1) L y ha hy hs

end Local

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)

/-- **The string nets of an extended surface in normal form are the drawn ones.**  The class of a
coloured graph goes to the class of the marked dual graph with these colours. -/
theorem exists_extendedClosedEquiv
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (hC : IsUnitCentral C) :
    ∃ Ψ : extendedClosedSpace k C M o base Y ≃ₗ[k]
        ExtendedSpace k σ (markedArc Δ) fun f : {f | (Y f).isSome} => (Y f).get f.2,
      ∀ (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
        (L : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
          fun f : {f | (Y f).isSome} => ((Y f).get f.2).1),
        L.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ) →
          Ψ ((extendedCrossRelations k C M o base.1 Y).mkQ (extendedMk k M o base.1 Y X ψ)) =
            Submodule.Quotient.mk (markedMk k L) := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hQ := finite_range Δ.point
  set P := range fun f : {f | (Y f).isSome} => markedArc Δ f 0 with hPdef
  have hPQ : P ⊆ range Δ.point := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (markedArc_zero Δ f).symm⟩
  have hP := hQ.subset hPQ
  have hv : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ P := mem_range_self
  have hvQ : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ range Δ.point := fun f => hPQ (hv f)
  have hR := markedRealise_bijective (o := o) (k := k) (Δ := Δ) hΦ hC
  set R := markedRealise (o := o) k Δ hΦ with hRdef
  set I := markedInclusion k σ (markedArc Δ) (discColour Y) hPQ with hIdef
  have hI : Function.Surjective I := markedInclusion_surjective hQ hPQ hv
  let N := Submodule.span k {x | ∃ (f : {f | (Y f).isSome})
    (H H' : MarkedGraph σ P (markedArc Δ) (discColour Y)), IsPullAcross σ P ((Y f).get f.2)
      (markedArc Δ f 0) H.1.toGraphData H'.1.toGraphData ∧ x = markedMk k H - markedMk k H'}
  -- the dual graphs
  let G : (X : E → C) → (∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) →
      MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y) := fun X ψ =>
    ⟨(markedDualGraph Δ o X (discColour Y) (centreColour ψ) hΦ).ofSubset (subset_univ _),
      isMarkedGraph_markedDualData Δ o X _ _⟩
  have hG : ∀ X ψ, R (extendedMk k M o base.1 Y X ψ) = markedMk k (G X ψ) := fun X ψ =>
    markedRealise_mk Δ hΦ X ψ
  have hspan := _root_.StringNet.span_range_extendedMk (k := k) (M := M) (o := o) (base := base.1)
    (Y := Y)
  -- the small loops round a marked point
  have hex : ∀ {Q : Set S}, Q.Finite → (∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ Q) →
      ∀ {f : {f | (Y f).isSome}} {h : ℂ → S} {time place : D → ℝ} {τ q : ℝ},
      IsLegSquare Δ f h time place τ q → ∀ A (H : MarkedGraph σ Q (markedArc Δ) (discColour Y)),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ L : MarkedGraph σ Q (markedArc Δ) (discColour Y),
        IsCrossLoop h τ r ((Y f).get f.2) A H.1.toGraphData L.1.toGraphData :=
    fun {Q} hQ hvQ {f h time place τ q} hh A H => exists_isCrossLoop hQ hh.disc
      (hh.centre.trans (markedArc_zero Δ f).symm) hh.leg_place.1 hh.leg_time.choose_spec
      (fun s hs => hh.leg s ⟨hs.1, by linarith [hs.2]⟩) (by simp [discColour]) A H
  have hmark : ∀ (f : {f | (Y f).isSome}) (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ),
      IsLegSquare Δ f h time place τ q → ∀ A X ψ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ L : MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y),
        IsCrossLoop h τ r ((Y f).get f.2) A (G X ψ).1.toGraphData L.1.toGraphData ∧
        markedMk k L = R (extendedLoops k M o base.1 Y (loopAt (M.vert (base.1 f)) A)
          (extendedMk k M o base.1 Y X ψ)) := fun f h time place τ q hh A X ψ => by
    filter_upwards [hex hQ hvQ hh A (G X ψ), markedMk_crossLoop (k := k) (o := o) hΦ hC hh]
      with r ⟨L, hL⟩ h2 using ⟨L, hL, h2 A X ψ L hL⟩
  -- the map to the drawn string nets
  let T : extendedSpace k C M o base.1 Y →ₗ[k] MarkedSpace k σ P (markedArc Δ) (discColour Y) ⧸ N :=
    N.mkQ ∘ₗ I ∘ₗ R
  have hT : ∀ p A x, T (extendedLoops k M o base.1 Y (loopAt p A) x) =
      PivotalCategoryB.scalarDim k A • T x := fun p A x => by
    suffices h : T ∘ₗ extendedLoops k M o base.1 Y (loopAt p A) =
        PivotalCategoryB.scalarDim k A • T from LinearMap.congr_fun h x
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨⟨X, ψ⟩, rfl⟩
    show N.mkQ (I (R (extendedLoops k M o base.1 Y (loopAt p A)
        (extendedMk k M o base.1 Y X ψ)))) = PivotalCategoryB.scalarDim k A •
      N.mkQ (I (R (extendedMk k M o base.1 Y X ψ)))
    rw [hG]
    by_cases hp : ∃ f : {f | (Y f).isSome}, M.vert (base.1 f) = p
    · obtain ⟨f, rfl⟩ := hp
      obtain ⟨h, time, place, τ, q, hh, h4⟩ := exists_crossLoop_eq_smul Δ (f := f) N.mkQ
        (fun H H' h => (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨f, H, H', h, rfl⟩))
        hC hP hv A
      obtain ⟨r, ⟨L, hL, hL'⟩, h3⟩ := ((hmark f h time place τ q hh A X ψ).and
        (h4 ⟨_, (G X ψ).2.mono hPQ⟩)).exists
      rw [← hL', hIdef, markedInclusion_markedMk, markedInclusion_markedMk]
      exact h3 ⟨_, L.2.mono hPQ⟩ hL
    · push Not at hp
      rw [hRdef, ← roundValue_markedDual hΦ hC hp A X ψ (G := (G X ψ).1) rfl, hIdef,
        markedInclusion_roundValue hC hQ hPQ hv ⟨⟨p, rfl⟩, ?_⟩ A (G X ψ), map_smul]
      rintro ⟨f, hf⟩
      exact hp f (Δ.point_injective ((markedArc_zero Δ f).symm.trans hf))
  -- the map back
  let e := LinearEquiv.ofBijective R hR
  let Z := (extendedCrossRelations k C M o base.1 Y).mkQ
  let B := Z ∘ₗ e.symm.toLinearMap
  have hB : ∀ x, B (R x) = Z x := fun x => congrArg Z (e.symm_apply_apply x)
  obtain ⟨B', hB'⟩ := exists_comp_markedInclusion hC hQ hPQ hv B (by
    rintro _ ⟨⟨p, rfl⟩, hp⟩ i H
    obtain ⟨φ, hφ⟩ := (isLocalIn_roundValue (isLocalIn_markedClass (k := k) (V := discColour Y)
      hQ hvQ) hC isOpen_univ hQ (subset_univ _) ⟨p, rfl⟩ i.out).exists_markedMap
      (v := markedArc Δ) (V := discColour Y)
    have key : φ ∘ₗ R = R ∘ₗ extendedLoops k M o base.1 Y (loopAt p i.out) := by
      refine LinearMap.ext_on hspan ?_
      rintro _ ⟨⟨X, ψ⟩, rfl⟩
      show φ (R (extendedMk k M o base.1 Y X ψ)) = _
      rw [hG, hφ]
      exact roundValue_markedDual hΦ hC
        (fun f hf => hp ⟨f, (markedArc_zero Δ f).trans (congrArg _ hf)⟩) _ X ψ rfl
    obtain ⟨x, hx⟩ := hR.2 (markedMk k H)
    rw [← hφ H, ← hx, hB, ← _root_.StringNet.mkQ_extendedLoops_loopAt]
    exact (congrArg B (LinearMap.congr_fun key x)).trans (hB _))
  have hBI : ∀ x, B' (I (R x)) = Z x := fun x => (LinearMap.congr_fun hB' (R x)).trans (hB x)
  have hker : N ≤ LinearMap.ker B' := Submodule.span_le.2 (by
    rintro _ ⟨f, H, H', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine eq_of_isPullAcross Δ B' (by simp [discColour]) hP hv
      (fun h time place τ q hh A H => ?_) h
    refine eventually_crossLoop_of_span hP hv hh.disc (hh.centre.trans (markedArc_zero Δ f).symm)
      (hex hP hv hh A) B' (PivotalCategoryB.scalarDim k A • B')
      (W := range fun X : _root_.StringNet.ExtendedGraph C M o base.1 Y =>
        ⟨(G X.1 X.2).1, (G X.1 X.2).2.mono hPQ⟩) ?_ ?_ H
    · rw [eq_top_iff, ← (LinearMap.range_eq_top (f := I ∘ₗ R)).2 (hI.comp hR.2),
        LinearMap.range_eq_map, ← hspan, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨⟨X, ψ⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨X, ψ⟩, rfl⟩,
        (markedInclusion_markedMk hPQ (G X ψ)).symm.trans (congrArg I (hG X ψ).symm)⟩
    · rintro _ ⟨⟨X, ψ⟩, rfl⟩
      filter_upwards [hmark f h time place τ q hh A X ψ] with r ⟨L, hL, hL'⟩
      refine ⟨⟨L.1, L.2.mono hPQ⟩, hL, ?_⟩
      rw [← markedInclusion_markedMk hPQ L, hL', LinearMap.smul_apply]
      refine (hBI _).trans ((_root_.StringNet.mkQ_extendedLoops_loopAt _ A _).trans ?_)
      rw [← markedInclusion_markedMk hPQ (G X ψ), ← hG, hBI])
  refine ⟨LinearEquiv.ofBijective
    (Submodule.liftQ _ T (_root_.StringNet.extendedCrossRelations_le_ker T hT))
    ⟨Function.LeftInverse.injective (g := Submodule.liftQ _ B' hker) fun y => ?_, fun z => ?_⟩,
    fun X ψ L hL => ?_⟩
  · obtain ⟨x, rfl⟩ := (extendedCrossRelations k C M o base.1 Y).mkQ_surjective y
    exact hBI x
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨z, rfl⟩ := hI z
    obtain ⟨x, rfl⟩ := hR.2 z
    exact ⟨(extendedCrossRelations k C M o base.1 Y).mkQ x, rfl⟩
  · have hL' : L = ⟨(G X ψ).1, (G X ψ).2.mono hPQ⟩ := by
      obtain ⟨⟨L⟩, _⟩ := L
      obtain rfl : L = _ := hL
      rfl
    rw [hL']
    exact congrArg N.mkQ ((congrArg I (hG X ψ)).trans (markedInclusion_markedMk hPQ (G X ψ)))

end BordismPresentation.StringNets
