/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Pushforward
import Canon.KTheory.ThomClass.ThomHomomorphism.Sanity
import Canon.Lemmas.KTheory.PushForward.IdentityOrientation
import Canon.Lemmas.KTheory.PushForward.MoritaPullback
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.KTheory.PushForward.Stabilise
import Canon.Lemmas.KTheory.PushForward.Tubular
import Canon.Lemmas.KTheory.PushForward.TwoCopies
import Canon.Models.InvarianceOfDomain.Dimension
import Canon.Models.InvarianceOfDomain.Final
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for `Canon.KTheory.ThomClass.Pushforward`

The inclusion of a point in the unit interval is `K`-oriented exactly when the point is an interior
one, and the two degrees then differ in parity.  The push-forward is the extension by zero along an
open embedding, the Thom homomorphism along a zero section, and the sum along the projection of two
copies of a space.  It changes its sign with the orientation of the normal bundle, and one more
representation does not change it.  Nor does an isotopy of the tubular neighbourhood or a homotopy of
the identification of the twistings, which matters only over the zero section.  Without thickening it
is `tubularPushforward`.
-/

noncomputable section

open Topology

namespace KTheory.PushforwardSanity

open CompactOperatorBundle KOrientation TwoCopies

section euclidean

open Set unitInterval

/-- **Invariance of domain** for the product of an interval and a vector space. -/
theorem finrank_eq_of_isOpenEmbedding {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → I × F} (hg : IsOpenEmbedding g) :
    Module.finrank ℝ E = 1 + Module.finrank ℝ F ∧ ∀ x, 0 < (g x).1 ∧ (g x).1 < 1 := by
  let ι : I × F → ℝ × F := Prod.map Subtype.val id
  have hι : IsEmbedding ι := .prodMap .subtypeVal .id
  have hfin : Module.finrank ℝ (ℝ × F) = 1 + Module.finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × F) := by
    have hd : Dense (Prod.fst ⁻¹' Ioo (0 : I) 1 : Set (I × F)) := by
      refine Dense.preimage (dense_iff_closure_eq.2 ?_) isOpenMap_fst
      rw [closure_Ioo zero_ne_one]
      exact Icc_bot_top
    obtain ⟨y, ⟨x, rfl⟩, hx⟩ := hd.inter_open_nonempty _ hg.isOpen_range (range_nonempty g)
    obtain ⟨O, hO, hOr⟩ := hι.isOpen_iff.1 hg.isOpen_range
    have himage : ι ∘ g '' (g ⁻¹' (Prod.fst ⁻¹' Ioo (0 : I) 1)) =
        O ∩ Prod.fst ⁻¹' Ioo (0 : ℝ) 1 := by
      ext r
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hOr.ge ⟨z, rfl⟩, hz⟩
      · rintro ⟨h, h'⟩
        obtain ⟨z, hz⟩ : ((⟨r.1, h'.1.le, h'.2.le⟩, r.2) : I × F) ∈ range g := hOr ▸ h
        exact ⟨z, by rw [mem_preimage, hz]; exact h', by rw [Function.comp_apply, hz]; rfl⟩
    exact InvarianceOfDomain.finrank_eq_of_homeomorph
      ((isOpen_Ioo.preimage continuous_fst).preimage hg.continuous)
      (himage ▸ hO.inter (isOpen_Ioo.preimage continuous_fst)) ⟨x, hx⟩
      ((hι.comp hg.isEmbedding).homeomorphImage (g ⁻¹' (Prod.fst ⁻¹' Ioo (0 : I) 1)))
  refine ⟨hdim.trans hfin, fun x => ?_⟩
  have ho : IsOpenMap fun y => ι (g y) := InvarianceOfDomain.isOpenMap_of_injective hdim
    (hι.continuous.comp hg.continuous) (hι.injective.comp hg.injective)
  have hr := ho.isOpen_range.preimage (f := fun r : ℝ => (r, (g x).2)) (by fun_prop)
  have hx : ((g x).1 : ℝ) ∈ interior (Icc (0 : ℝ) 1) := by
    refine mem_interior.2 ⟨_, ?_, hr, x, rfl⟩
    rintro r ⟨y, hy⟩
    have h : ((g y).1 : ℝ) = r := congrArg Prod.fst hy
    exact h ▸ (g y).1.2
  rwa [interior_Icc] at hx

/-- A continuous injection of a vector space in such a product of the same dimension is an open
embedding. -/
theorem isOpenEmbedding_of_finrank_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → I × F} (hc : Continuous g) (hi : Function.Injective g)
    (h : Module.finrank ℝ E = 1 + Module.finrank ℝ F) : IsOpenEmbedding g := by
  have hι : IsEmbedding (Prod.map Subtype.val id : I × F → ℝ × F) := .prodMap .subtypeVal .id
  have hfin : Module.finrank ℝ (ℝ × F) = 1 + Module.finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_self]
  have ho : IsOpenMap (Prod.map Subtype.val id ∘ g : E → ℝ × F) :=
    InvarianceOfDomain.isOpenMap_of_injective (h.trans hfin.symm) (hι.continuous.comp hc)
      (hι.injective.comp hi)
  refine .of_continuous_injective_isOpenMap hc hi fun U hU => ?_
  have := (ho U hU).preimage hι.continuous
  rwa [Set.image_comp, Set.preimage_image_eq _ hι.injective] at this

/-- A finite-dimensional real topological vector space is a Euclidean space. -/
theorem nonempty_homeomorph_euclideanSpace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] {n : ℕ} (h : Module.finrank ℝ V = n) :
    Nonempty (V ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  ⟨(ContinuousLinearEquiv.ofFinrankEq (h.trans finrank_euclideanSpace_fin.symm)).toHomeomorph⟩

/-- A representation with spinors is a Euclidean space of even dimension. -/
theorem nonempty_homeomorph_of_spinorModule {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ}
    (S : SpinorModule G V q) : Nonempty (V ≃ₜ EuclideanSpace ℝ (Fin (2 * S.m))) := by
  have hS := S.isClosedEmbedding_clifford
  have := hS.isEmbedding.t2Space
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  have := S.finiteDimensional
  exact nonempty_homeomorph_euclideanSpace S.finrank_eq

end euclidean

section interval

open Set unitInterval

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Over a point the total space of a `K`-oriented bundle is a Euclidean space of even dimension. -/
theorem exists_homeomorph_total [Unique X] (N : KOrientedBundle G X) :
    ∃ m, Nonempty (N.Total ≃ₜ EuclideanSpace ℝ (Fin (2 * m))) := by
  obtain ⟨q, S, -⟩ := N.isThomClass default
  obtain ⟨e⟩ := nonempty_homeomorph_of_spinorModule S
  let e' : N.Fibre default ≃ₜ N.Total := Equiv.toHomeomorphOfIsInducing
    ⟨fun v => ⟨default, v⟩, fun v => N.vector v (Subsingleton.elim _ _),
      fun _ => Bundle.TotalSpace.mk_injective (F := ℝ) _ (N.mk_vector _ _),
      fun v => N.mk_vector v _⟩ ⟨rfl⟩
  exact ⟨S.m, ⟨e'.symm.trans e⟩⟩

variable (G) in
/-- The inclusion of a point in the unit interval. -/
def intervalPoint (s : unitInterval) :
    EquivariantMap G (WithTrivialAction G PUnit.{1}) (WithTrivialAction G unitInterval) :=
  ⟨⟨fun _ => .mk s, continuous_const⟩, fun _ _ => rfl⟩

/-- The image of a tubular neighbourhood of a point of the interval, in coordinates. -/
theorem exists_coordinates {s : unitInterval} {a b : ℕ} (O : KOrientation (intervalPoint G s) a b) :
    ∃ (m m' : ℕ) (g : EuclideanSpace ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin a) →
        (unitInterval × EuclideanSpace ℝ (Fin b)) × EuclideanSpace ℝ (Fin (2 * m'))),
      IsOpenEmbedding g ∧ ∃ x, (g x).1.1 = s := by
  obtain ⟨m, ⟨e⟩⟩ := exists_homeomorph_total O.normal
  obtain ⟨e'⟩ := nonempty_homeomorph_of_spinorModule O.spinors
  refine ⟨m, O.spinors.m, fun x => (((O.tube.1 (e.symm x.1, .mk x.2)).1.1.out,
    (O.tube.1 (e.symm x.1, .mk x.2)).1.2.out), e' (O.tube.1 (e.symm x.1, .mk x.2)).2), ?_,
    (e (O.normal.zeroAt default), 0), ?_⟩
  · exact (((Homeomorph.refl (unitInterval × EuclideanSpace ℝ (Fin b))).prodCongr
      e').isOpenEmbedding.comp O.isOpenEmbedding_tube).comp
        (e.symm.prodCongr (Homeomorph.refl (EuclideanSpace ℝ (Fin a)))).isOpenEmbedding
  · simp only [Homeomorph.symm_apply_apply]
    exact O.tube_zeroAt default

/-- A point of the interval whose inclusion is `K`-oriented is an interior point, and the degrees
have different parity. -/
theorem odd_and_mem_Ioo {s : unitInterval} {a b : ℕ} (O : KOrientation (intervalPoint G s) a b) :
    Odd (a + b) ∧ 0 < s ∧ s < 1 := by
  obtain ⟨m, m', g, hg, x, rfl⟩ := exists_coordinates O
  obtain ⟨h, h'⟩ := finrank_eq_of_isOpenEmbedding (F := EuclideanSpace ℝ (Fin b) ×
    EuclideanSpace ℝ (Fin (2 * m'))) (g := fun x => ((g x).1.1, (g x).1.2, (g x).2))
    ((Homeomorph.prodAssoc I (EuclideanSpace ℝ (Fin b))
      (EuclideanSpace ℝ (Fin (2 * m')))).isOpenEmbedding.comp hg)
  refine ⟨?_, h' x⟩
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin] at h
  exact Nat.odd_iff.2 (by omega)

end interval

section positive

open Set unitInterval

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
/-- **The inclusion of an interior point of the interval** is `K`-oriented. -/
theorem nonempty_kOrientation (s : I) (hs : 0 < s ∧ s < 1) :
    Nonempty (KOrientation (intervalPoint G s) 0 1) := by
  obtain ⟨c, hc⟩ : s ∈ range sigmoid := by rwa [range_sigmoid]
  have hj : IsOpenEmbedding fun z : ℂ => (sigmoid (z.re + c), !₂[z.im]) := by
    refine isOpenEmbedding_of_finrank_eq (by fun_prop) (fun z w h => ?_) ?_
    · refine Complex.ext (add_right_cancel (sigmoid_injective (congrArg Prod.fst h))) ?_
      exact congrFun (congrArg (fun q : I × EuclideanSpace ℝ (Fin 1) => q.2.ofLp) h) 0
    · rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  have : Unique (Suspended G (WithTrivialAction G PUnit.{1}) 0) :=
    .mk' (PUnit.{1} × EuclideanSpace ℝ (Fin 0))
  exact ⟨KOrientation.ofEmbedding (trivialPlane G)
    (zeroSpinors fun _ => rfl : SpinorModule G (WithTrivialAction G PUnit.{1}) fun _ => 0)
    ⟨⟨fun w => ((.mk (sigmoid (w.2.out.re + c)), .mk !₂[w.2.out.im]), .mk ⟨⟩),
      ((hj.continuous.comp continuous_snd).prodMk continuous_const)⟩, fun _ _ => rfl⟩
    (((Homeomorph.prodPUnit (I × EuclideanSpace ℝ (Fin 1))).symm.isOpenEmbedding.comp hj).comp
      (Homeomorph.uniqueProd (Suspended G (WithTrivialAction G PUnit.{1}) 0) ℂ).isOpenEmbedding)
    fun x t => (congrArg sigmoid (zero_add c)).trans hc⟩

end positive

section openEmbedding

variable {G V X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)
  {i : EquivariantMap G X Y} (hi : IsOpenEmbedding i.1) (a : ℕ) {H P Q : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q} {F : P → Q}
  (hF : IsBundleMap σ τ i.1 F)

/-- **The push-forward along an open embedding is the extension by zero**, for every representation
as normal bundle. -/
theorem pushforward_eq_push (x : σ.TwistedKDegree a) :
    (openOrientation S hi a).pushforward σ τ (openMorita S hi a hF) x =
      ⟨(isBundleMap_pullbackFrames hF EquivariantMap.fst EquivariantMap.fst
        (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) fun _ => rfl).push
          (hi.prodMap .id) x.1, IsBundleMap.push_mem_twistedK _ _ x.2⟩ := by
  with_reducible_and_instances exact pushforward_openEmbedding S hi a hF x

end openEmbedding

section identity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The identity map** is `K`-oriented by the zero section of a trivial plane bundle, and its
push-forward is the identity. -/
theorem exists_pushforward_eq_self {X H P : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) (a : ℕ) :
    ∃ (O : KOrientation (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X) a a)
      (θ : MoritaEquivalence (τ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)),
      Nontrivial O.Thickening ∧ ∀ x, O.pushforward τ τ θ x = x := by
  have hi : IsOpenEmbedding (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X).1 := .id
  have hF : IsBundleMap τ τ (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X).1 id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨_, _, ?_, fun x => (KOrientation.pushforward_openEmbedding (trivialPlane G) hi a hF
    x).trans (Subtype.ext (IsBundleMap.push_eq_self _ _ (fun _ => rfl) x.1))⟩
  exact inferInstanceAs (Nontrivial ℂ)

end identity

section exchange

/-- The exchange of factors in the product with a representation. -/
def exchange (G N W X : Type) [Group G] [TopologicalSpace N] [MulAction G N] [TopologicalSpace W]
    [MulAction G W] [TopologicalSpace X] [MulAction G X] (a : ℕ) :
    EquivariantMap G (Suspended G X a × (N × W)) (Suspended G (X × N) a × W) :=
  ⟨⟨fun w => (((w.1.1, w.2.1), w.1.2), w.2.2), by fun_prop⟩, fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem isHomeomorph_exchange (G N W X : Type) [Group G] [TopologicalSpace N] [MulAction G N]
    [TopologicalSpace W] [MulAction G W] [TopologicalSpace X] [MulAction G X] (a : ℕ) :
    IsHomeomorph (exchange G N W X a).1 :=
  Homeomorph.isHomeomorph
    { toFun := (exchange G N W X a).1
      invFun := fun w => ((w.1.1.1, w.1.2), (w.1.1.2, w.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (exchange G N W X a).1.continuous
      continuous_invFun := by fun_prop }

variable {G N W X H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace N] [MulAction G N] [ContinuousSMul G N]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] (a : ℕ) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (σ : CompactOperatorBundle G X H P)

variable (N) in
/-- The pull-back of a twisting to the product with a representation. -/
abbrev pulled : CompactOperatorBundle G (X × N) H
    (σ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (X × N) X)) :=
  σ.pullback (EquivariantMap.fst : EquivariantMap G (X × N) X)

variable (N W) in
/-- The exchange of factors as a map of twistings. -/
theorem isBundleMap_exchange : IsBundleMap
    (σ.pullback (compFst (V := N × W) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    ((pulled N σ).pullback (compFst (V := W)
      (EquivariantMap.fst : EquivariantMap G (Suspended G (X × N) a) (X × N))))
    (exchange G N W X a).1
    fun p => ⟨((exchange G N W X a).1 p.1.1, ⟨((p.1.1.1.1, p.1.1.2.1), p.1.2), p.2⟩), rfl⟩ where
  continuous_map := by
    refine Continuous.subtype_mk (((exchange G N W X a).1.continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)) _
    fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

variable (N) in
/-- The exchange of the last two factors as a map of twistings. -/
theorem isBundleMap_swap : IsBundleMap
    (σ.pullback (compFst (V := N) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    ((pulled N σ).suspension a)
    (EquivariantMap.swapRight G X (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) N).1
    fun p => ⟨(((p.1.1.1.1, p.1.1.2), p.1.1.1.2), ⟨((p.1.1.1.1, p.1.1.2), p.1.2), p.2⟩), rfl⟩ where
  continuous_map := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) _ <;> fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

end exchange

section zeroSection

variable {G N W X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [T2Space N]
  [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [LocallyCompactSpace N] [MulAction G N]
  [ContinuousSMul G N] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyCompactSpace W] [MulAction G W]
  [ContinuousSMul G W] {q : N → ℝ} {r : W → ℝ} (S : SpinorModule G N q) (T : SpinorModule G W r)
  (a : ℕ) {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (σ : CompactOperatorBundle G X H P)

variable (X) in
/-- The zero section of the product with a representation. -/
def zeroSection : EquivariantMap G X (X × N) :=
  ⟨⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩,
    fun g _ => Prod.ext rfl (ThomClassTests.smul_zero_of_spinors S g).symm⟩

/-- **The push-forward along the zero section is the Thom homomorphism.** -/
theorem pushforward_zeroSection (x : σ.TwistedKDegree a) :
    (ofEmbedding (S.prod T) T (exchange G N W X a) (isHomeomorph_exchange G N W X a).isOpenEmbedding
      (fun _ _ => rfl) :
      KOrientation (zeroSection X S) a a).pushforward σ (pulled N σ)
        (.ofIsBundleMap (isBundleMap_tubeFrames _ (KOrientedBundle.productCoordinate (S.prod T))
          (exchange G N W X a) (fun _ => rfl) σ (pulled N σ) (isBundleMap_exchange N W a σ))) x =
      ⟨(isBundleMap_swap N a σ).push EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding
        (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x).1,
        IsBundleMap.push_mem_twistedK _ _ (Subtype.prop _)⟩ := by
  refine (pushforward_ofEmbedding_eq_iff σ (pulled N σ) (S.prod T) T _ _ _ x _).2 ?_
  have e := congrArg Subtype.val (ThomHomomorphismTests.thomHom_prod σ
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S T x)
  let f := (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
  let u := σ.thomHom f S x
  have hM := isBundleMap_swap N a σ
  have hE := isBundleMap_exchange N W a σ
  have hA := σ.isBundleMap_frameMap (compFst (V := W) (compFst (V := N) f)) (compFst (V := N × W) f)
    (EquivariantMap.prodAssoc G (Suspended G X a) N W) fun _ => rfl
  have hAo := EquivariantMap.isHomeomorph_prodAssoc (G := G) (A := Suspended G X a) (B := N)
    (C := W) |>.isOpenEmbedding
  have hEo := (isHomeomorph_exchange G N W X a).isOpenEmbedding
  have hid : IsBundleMap (trivialTwisting G W ℂ) (trivialTwisting G W ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h : (σ.scalarPairing (V := W) (compFst (V := N) f)).IsProduct u.1 T.thomClass
      (σ.thomHom (compFst (V := N) f) T u).1 :=
    (Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id u T.compactThomClass _).1 rfl
  have h' := h.push (μ' := (pulled N σ).scalarPairing (V := W) (EquivariantMap.fst :
      EquivariantMap G (Suspended G (X × N) a) (X × N))) hM hid (hE.comp hA)
    EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding .id (hEo.comp hAo) rfl rfl
    (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [hid.push_eq_self .id (fun _ => rfl)] at h'
  have e' := (Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id
    ⟨hM.push EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding u.1,
      hM.push_mem_twistedK _ u.2⟩ T.compactThomClass
    ⟨(hE.comp hA).push (hEo.comp hAo) (σ.thomHom (compFst (V := N) f) T u).1,
      (hE.comp hA).push_mem_twistedK _ (Subtype.prop _)⟩).2 h'
  have e'' := congrArg Subtype.val e'
  have e₁ := hE.push_push hEo hA hAo (σ.thomHom (compFst (V := N) f) T u).1
  have e₂ := e₁.symm.trans (congrArg (hE.push hEo) e)
  exact e''.trans e₂

end zeroSection

section tubular

variable {G V X Y H P Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q} {a b : ℕ}
  {f : EquivariantMap G X Y} {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b)}
  (hj : IsOpenEmbedding j.1) (h₀ : ∀ x t, (j.1 ((x, t), 0)).1 = f.1 x)
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) j.1 F)

/-- **Without thickening** the push-forward is the push-forward `tubularPushforward` along the zero
section of a trivialised tubular neighbourhood. -/
theorem pushforward_eq_tubularPushforward (x : σ.TwistedKDegree a) :
    (ofEmbedding S (originSpinors G) (originTube j) (isOpenEmbedding_originTube hj)
        h₀).pushforward σ τ (.ofIsBundleMap ((ofEmbedding S (originSpinors G) (originTube j)
          (isOpenEmbedding_originTube hj) h₀).isBundleMap_tubeFrames
            (KOrientedBundle.productCoordinate S) (originTube j) (fun _ => rfl) σ τ
            (isBundleMap_originTube hF))) x =
      τ.tubularPushforward (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) j hj
        ((σ.scalarPairing (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).mapTarget
          (isBundleMap_tubeFrame hF) fun _ => rfl) S x := by
  let f₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
  let f₂ := (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
  have hE := isBundleMap_tubeFrame hF
  have hP : (σ.scalarPairing (V := V) f₁).IsProduct x.1 S.thomClass (σ.thomHom f₁ S x).1 :=
    (Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id x S.compactThomClass _).1 rfl
  refine Eq.trans (α := τ.TwistedKDegree b) (pushforward_originTube hF S hj h₀ x) (Eq.symm ?_)
  refine (ThomHomomorphismTests.tubularPushforward_eq_iff τ f₂ j hj _ S x _).2
    ⟨hE.push .id (σ.thomHom f₁ S x).1, hP.mapTarget hE (fun _ => rfl) .id IsHomeomorph.id, ?_⟩
  refine (τ.pushOpen_eq_push (tubeBase j) f₂ j (fun _ => rfl) hj _).trans ?_
  refine ((τ.isBundleMap_frameMap (tubeBase j) f₂ j fun _ => rfl).push_push hj hE .id _).trans ?_
  exact IsBundleMap.push_congr _ _ hF hj (frameMap_tubeFrame hF) _

end tubular

section twoCopies

variable (G : Type) {Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (a : ℕ) {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G Y H P)

/-- **The push-forward along the projection of two copies of a space is the sum**: on the classes of
each copy it is the identity. -/
theorem pushforward_extendCopy (k : Bool) (x : τ.TwistedKDegree a) :
    (foldOrientation G Y a).pushforward (onCopies G τ) τ (foldMorita G a (isBundleMap_fold G τ))
      (pushCopy G a (isBundleMap_copy G τ k) x) = x :=
  pushforward_pushCopy G a (isBundleMap_fold G τ) (isBundleMap_copy G τ k) (fun _ => rfl) x

end twoCopies

section opposite

variable {G V W X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ}
  (S : SpinorModule G V q) (T : SpinorModule G W r) {f : EquivariantMap G X Y} {a b : ℕ}
  {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X H P) (τ : CompactOperatorBundle G Y H Q)
  {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)} (hj : IsOpenEmbedding j.1)
  (h₀ : ∀ x t, (j.1 ((x, t), 0)).1.1 = f.1 x)
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
    j.1 F)

/-- **With the opposite orientation of the normal bundle** the push-forward changes its sign. -/
theorem pushforward_opposite (x : σ.TwistedKDegree a) :
    (ofEmbedding S.opposite T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S.opposite T j hj h₀).isBundleMap_tubeFrames
          (KOrientedBundle.productCoordinate S.opposite) j (fun _ => rfl) σ τ hF)) x =
      -(ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF)) x := by
  let f₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
  let f₂ := (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
  obtain ⟨y, hy⟩ : ∃ y, (ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF)) x = y := ⟨_, rfl⟩
  have h := (pushforward_ofEmbedding_eq_iff σ τ S T hj h₀ hF x y).1 hy
  have h₁ := congrArg Subtype.val (τ.thomHom f₂ T |>.map_neg y)
  have h₂ := congrArg Subtype.val (σ.thomHom_opposite S f₁ x)
  have e : (τ.thomHom f₂ T (-y)).1 = hF.push hj (σ.thomHom f₁ S.opposite x).1 := by
    refine h₁.trans ?_
    refine Eq.trans ?_ (congrArg (hF.push hj) h₂).symm
    exact (congrArg Neg.neg h).trans ((hF.push hj).map_neg _).symm
  have h₃ := (pushforward_ofEmbedding_eq_iff σ τ S.opposite T hj h₀ hF x (-y)).2 e
  with_reducible_and_instances exact h₃.trans (congrArg Neg.neg hy).symm

end opposite

/-- **The identity map with the opposite orientation** of the trivial plane bundle has push-forward
`-1`. -/
theorem exists_pushforward_eq_neg {G X H P : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) (a : ℕ) :
    ∃ (O : KOrientation (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X) a a)
      (θ : MoritaEquivalence (τ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)),
      ∀ x, O.pushforward τ τ θ x = -x := by
  have hj : IsOpenEmbedding
      (⟨.id (Suspended G X a × Plane G), fun _ _ => rfl⟩ :
        EquivariantMap G (Suspended G X a × Plane G) (Suspended G X a × Plane G)).1 := .id
  have hB : IsBundleMap
      (τ.pullback (compFst (V := Plane G)
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (τ.pullback (compFst (V := Plane G)
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (⟨.id (Suspended G X a × Plane G), fun _ _ => rfl⟩ :
        EquivariantMap G (Suspended G X a × Plane G) (Suspended G X a × Plane G)).1 id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := fun x => pushforward_ofEmbedding_eq_iff
    (f := (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X)) τ τ (trivialPlane G).opposite
    (trivialPlane G) hj (fun _ _ => rfl) hB x (-x)
  have h' := fun x => (h x).2 <| by
    have h₁ := congrArg Subtype.val (map_neg (τ.thomHom
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) (trivialPlane G)) x)
    have h₂ := congrArg Subtype.val (τ.thomHom_opposite (trivialPlane G)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) x)
    exact h₁.trans (h₂.symm.trans (hB.push_eq_self hj (fun _ => rfl) _).symm)
  with_reducible_and_instances exact ⟨_, _, h'⟩

section stable

variable {G U V W X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyCompactSpace V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
  [MulAction G W] [ContinuousSMul G W]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U] [IsTopologicalAddGroup U]
  [ContinuousSMul ℝ U] [LocallyCompactSpace U] [MulAction G U] [ContinuousSMul G U]
  {q : V → ℝ} {r : W → ℝ} {s : U → ℝ}
  (S : SpinorModule G V q) (T : SpinorModule G W r) (R : SpinorModule G U s)
  {f : EquivariantMap G X Y} {a b : ℕ}
  {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X H P) (τ : CompactOperatorBundle G Y H Q)
  {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)} (hj : IsOpenEmbedding j.1)
  (h₀ : ∀ x t, (j.1 ((x, t), 0)).1.1 = f.1 x)
  {F : σ.PullbackFrames
      (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    τ.PullbackFrames (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
  (hF : IsBundleMap
    (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
    j.1 F)

/-- **One more representation**, in the normal bundle and in the thickening, does not change the
push-forward. -/
theorem pushforward_stabilise (x : σ.TwistedKDegree a) :
    (ofEmbedding (S.prod R) (T.prod R) (stabilise U j) (isOpenEmbedding_stabilise U hj)
        h₀).pushforward σ τ (.ofIsBundleMap ((ofEmbedding (S.prod R) (T.prod R) (stabilise U j)
          (isOpenEmbedding_stabilise U hj) h₀).isBundleMap_tubeFrames
            (KOrientedBundle.productCoordinate (S.prod R)) (stabilise U j) (fun _ => rfl) σ τ
            (isBundleMap_stabilise U hF))) x =
      (ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF)) x := by
  let f₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
  let f₂ := (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)
  obtain ⟨y, hy⟩ : ∃ y, (ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF)) x = y := ⟨_, rfl⟩
  have h := (pushforward_ofEmbedding_eq_iff σ τ S T hj h₀ hF x y).1 hy
  have e₁ := congrArg Subtype.val (ThomHomomorphismTests.thomHom_prod σ f₁ S R x)
  have e₂ := congrArg Subtype.val (ThomHomomorphismTests.thomHom_prod τ f₂ T R y)
  let u := σ.thomHom f₁ S x
  have hid : IsBundleMap (trivialTwisting G U ℂ) (trivialTwisting G U ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hT := isBundleMap_stabilise U hF
  have hTo := isOpenEmbedding_stabilise U hj
  have hU := isBundleMap_timesFrames U hF
  have hUo : IsOpenEmbedding (timesMap j U).1 := hj.prodMap .id
  have h₁ : (σ.scalarPairing (V := U) (compFst (V := V) f₁)).IsProduct u.1 R.thomClass
      (σ.thomHom (compFst (V := V) f₁) R u).1 :=
    (Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id u R.compactThomClass _).1 rfl
  have hfr (p) (c) : (τ.scalarPairing (V := U) (compFst (V := W) f₂)).frame (F p) (id c) =
      timesFrames U hF ((σ.scalarPairing (V := U) (compFst (V := V) f₁)).frame p c) :=
    Subtype.ext (Prod.ext (Prod.ext (hF.proj_map p) rfl) rfl)
  have h₂ := h₁.push (μ' := τ.scalarPairing (V := U) (compFst (V := W) f₂)) hF hid hU hj .id hUo
    rfl rfl hfr IsHomeomorph.id fun _ => rfl
  rw [hid.push_eq_self .id (fun _ => rfl)] at h₂
  have e₃ := (Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id
    ⟨hF.push hj u.1, hF.push_mem_twistedK _ u.2⟩ R.compactThomClass
    ⟨hU.push hUo (σ.thomHom (compFst (V := V) f₁) R u).1,
      hU.push_mem_twistedK _ (Subtype.prop _)⟩).2 h₂
  let z := (σ.thomHom (compFst (V := V) f₁) R u).1
  have hA₁ := σ.isBundleMap_frameMap (compFst (V := U) (compFst (V := V) f₁))
    (compFst (V := V × U) f₁) (EquivariantMap.prodAssoc G (Suspended G X a) V U) fun _ => rfl
  have hA₂ := τ.isBundleMap_frameMap (compFst (V := U) (compFst (V := W) f₂))
    (compFst (V := W × U) f₂) (EquivariantMap.prodAssoc G (Suspended G Y b) W U) fun _ => rfl
  have ho₁ := (EquivariantMap.isHomeomorph_prodAssoc (G := G) (A := Suspended G X a) (B := V)
    (C := U)).isOpenEmbedding
  have ho₂ := (EquivariantMap.isHomeomorph_prodAssoc (G := G) (A := Suspended G Y b) (B := W)
    (C := U)).isOpenEmbedding
  have e₄ : (τ.thomHom (compFst (V := W) f₂) R (τ.thomHom f₂ T y)).1 = hU.push hUo z :=
    (congrArg (fun w => (τ.thomHom (compFst (V := W) f₂) R w).1) (Subtype.ext h)).trans
      (congrArg Subtype.val e₃)
  have e₅ : (τ.thomHom f₂ (T.prod R) y).1 = hA₂.push ho₂ (hU.push hUo z) :=
    e₂.symm.trans (congrArg (hA₂.push ho₂) e₄)
  have e₆ : hT.push hTo (σ.thomHom f₁ (S.prod R) x).1 = hT.push hTo (hA₁.push ho₁ z) :=
    congrArg (hT.push hTo) e₁.symm
  have e₇ : hA₂.push ho₂ (hU.push hUo z) = hT.push hTo (hA₁.push ho₁ z) :=
    (hA₂.push_push ho₂ hU hUo z).trans (((hA₂.comp hU).push_congr _ (hT.comp hA₁)
      (hTo.comp ho₁) (fun _ => rfl) z).trans (hT.push_push hTo hA₁ ho₁ z).symm)
  have e₈ := (pushforward_ofEmbedding_eq_iff σ τ (S.prod R) (T.prod R) hTo h₀ hT x y).2
    (e₅.trans (e₇.trans e₆.symm))
  with_reducible_and_instances exact e₈.trans hy.symm

end stable

section isotopy

variable {G V W X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ}
  (S : SpinorModule G V q) (T : SpinorModule G W r) {a b : ℕ}
  {H P Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X H P) (τ : CompactOperatorBundle G Y H Q)

/-- **Isotopic embeddings have one push-forward.**  The embedding, the tubular neighbourhood, the
identification of the twistings and the map itself may move continuously. -/
theorem pushforward_eq_of_isotopy {f : unitInterval → EquivariantMap G X Y}
    {j : unitInterval → EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)}
    (hj : ∀ t, IsOpenEmbedding (j t).1)
    (hJ : IsOpenEmbedding fun z : (Suspended G X a × V) × unitInterval => ((j z.2).1 z.1, z.2))
    (h₀ : ∀ t x s, ((j t).1 ((x, s), 0)).1.1 = (f t).1 x)
    {F : unitInterval → σ.PullbackFrames
        (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
      τ.PullbackFrames
        (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
    (hF : ∀ t, IsBundleMap
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
      (j t).1 (F t))
    (hFc : Continuous fun z : σ.PullbackFrames (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) × unitInterval => F z.2 z.1)
    (x : σ.TwistedKDegree a) (s t : unitInterval) :
    (ofEmbedding S T (j s) (hj s) (h₀ s)).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T (j s) (hj s) (h₀ s)).isBundleMap_tubeFrames
          (KOrientedBundle.productCoordinate S) (j s) (fun _ => rfl) σ τ (hF s))) x =
      (ofEmbedding S T (j t) (hj t) (h₀ t)).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T (j t) (hj t) (h₀ t)).isBundleMap_tubeFrames
          (KOrientedBundle.productCoordinate S) (j t) (fun _ => rfl) σ τ (hF t))) x := by
  obtain ⟨y, hy⟩ : ∃ y, (ofEmbedding S T (j t) (hj t) (h₀ t)).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T (j t) (hj t) (h₀ t)).isBundleMap_tubeFrames
          (KOrientedBundle.productCoordinate S) (j t) (fun _ => rfl) σ τ (hF t))) x = y := ⟨_, rfl⟩
  have h := (pushforward_ofEmbedding_eq_iff σ τ S T (hj t) (h₀ t) (hF t) x y).1 hy
  have h' := (pushforward_ofEmbedding_eq_iff σ τ S T (hj s) (h₀ s) (hF s) x y).2
    (h.trans (IsBundleMap.push_eq_of_isotopy hF hj hFc hJ (σ.thomHom
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x).2 t s))
  with_reducible_and_instances exact h'.trans hy.symm

omit [CompactSpace X] [IsTopologicalAddGroup V] [T2Space Y] [ContinuousSMul G Y] in
include S in
/-- An automorphism of the pull-back of a twisting to the product of `X × ℝᵃ` with a representation
that is the identity over `X` fixes the classes. -/
theorem push_eq_self_of_eq_over_base {D : σ.PullbackFrames (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
    σ.PullbackFrames (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))}
    (hD : IsBundleMap
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      id D) (h : ∀ p, p.1.1.1.2.out = 0 → p.1.1.2 = 0 → D p = p)
    {z} (hz : z ∈ (σ.pullback (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))).twistedK) :
    hD.push .id z = z := by
  let A := compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
  let L (s : ℝ) (p : σ.PullbackFrames A) : σ.PullbackFrames A :=
    ⟨(((p.1.1.1.1, .mk (s • p.1.1.1.2.out)), s • p.1.1.2), p.1.2), p.2⟩
  have hb (s p) : (D (L s p)).1.1 = (L s p).1.1 := hD.proj_map (L s p)
  let E (s : ℝ) (p : σ.PullbackFrames A) : σ.PullbackFrames A :=
    ⟨(p.1.1, (D (L s p)).1.2), (congrArg A.1 (hb s p)).symm.trans (D (L s p)).2⟩
  have hv : Continuous fun p : σ.PullbackFrames A => (p.1.1.1.2.out : EuclideanSpace ℝ (Fin a)) :=
    continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have hs : Continuous fun w : σ.PullbackFrames A × unitInterval =>
      (w.2 : ℝ) • (w.1.1.1.1.2.out : EuclideanSpace ℝ (Fin a)) :=
    (continuous_subtype_val.comp continuous_snd).smul (hv.comp continuous_fst)
  have hL : Continuous fun w : σ.PullbackFrames A × unitInterval => L w.2 w.1 := by
    refine Continuous.subtype_mk (.prodMk (.prodMk (.prodMk ?_ hs) ?_) ?_) _ <;> fun_prop
  have hE : Continuous fun w : σ.PullbackFrames A × unitInterval => E w.2 w.1 :=
    Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (hD.continuous_map.comp hL)))) _
  have hEb (t : unitInterval) : IsBundleMap (σ.pullback A) (σ.pullback A) id (E t) :=
    { continuous_map := hE.comp (continuous_id.prodMk continuous_const)
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext rfl
        (congrArg (fun w => w.1.2) (hD.map_act (L t p) u)))
      map_smul := fun g p => by
        have e : L t (g • p) = g • L t p := Subtype.ext (Prod.ext (Prod.ext rfl
          (ThomClassTests.smul_comm_of_spinors (S := S) g t p.1.1.2).symm) rfl)
        exact Subtype.ext (Prod.ext rfl ((congrArg (fun w => (D w).1.2) e).trans
          (congrArg (fun w => w.1.2) (hD.map_smul g (L t p))))) }
  have h₁ (p) : E (1 : unitInterval) p = D p := by
    have e : L (1 : unitInterval) p = p := Subtype.ext (Prod.ext (Prod.ext (Prod.ext rfl
      (one_smul ℝ p.1.1.1.2.out)) (one_smul ℝ p.1.1.2)) rfl)
    exact Subtype.ext (Prod.ext (hD.proj_map p).symm (congrArg (fun w => (D w).1.2) e))
  have h₀ (p) : E (0 : unitInterval) p = p :=
    Subtype.ext (Prod.ext rfl (congrArg (fun w => w.1.2) (h (L (0 : unitInterval) p)
      (zero_smul ℝ p.1.1.1.2.out) (zero_smul ℝ p.1.1.2))))
  refine (IsBundleMap.push_congr hD .id (hEb 1) .id (fun p => (h₁ p).symm) z).trans ?_
  refine (IsBundleMap.push_eq_of_isotopy hEb (fun _ => .id) hE .id hz 1 0).trans ?_
  exact (hEb 0).push_eq_self .id h₀ z

/-- **The identification of the twistings matters only over `X`**: two of them that agree there have
one push-forward. -/
theorem pushforward_eq_of_eq_over_base {f : EquivariantMap G X Y}
    {j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, (j.1 ((x, t), 0)).1.1 = f.1 x)
    {F F' : σ.PullbackFrames
        (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) →
      τ.PullbackFrames
        (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y))}
    (hF : IsBundleMap
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
      j.1 F)
    (hF' : IsBundleMap
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (τ.pullback (compFst (V := W) (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)))
      j.1 F')
    (h : ∀ p, p.1.1.1.2.out = 0 → p.1.1.2 = 0 → F p = F' p) (x : σ.TwistedKDegree a) :
    (ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF)) x =
      (ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF')) x := by
  have hFo := hF.isOpenEmbedding hj
  have hr (p) : ∃ p', F p' = F' p := by
    have : F' p ∈ Set.range F := by
      rw [hF.range_eq]
      exact ⟨_, (hF'.proj_map p).symm⟩
    exact this
  choose D hD using hr
  have hDb : IsBundleMap
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      (σ.pullback (compFst (V := V) (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
      id D :=
    { continuous_map := hFo.isInducing.continuous_iff.2
        (hF'.continuous_map.congr fun p => (hD p).symm)
      proj_map := fun p => hj.injective ((hF.proj_map (D p)).symm.trans
        ((congrArg _ (hD p)).trans (hF'.proj_map p)))
      map_act := fun p u => hFo.injective (by rw [hD, hF.map_act, hD, hF'.map_act])
      map_smul := fun g p => hFo.injective (by rw [hD, hF.map_smul, hD, hF'.map_smul]) }
  obtain ⟨y, hy⟩ : ∃ y, (ofEmbedding S T j hj h₀).pushforward σ τ (.ofIsBundleMap
        ((ofEmbedding S T j hj h₀).isBundleMap_tubeFrames (KOrientedBundle.productCoordinate S) j
          (fun _ => rfl) σ τ hF')) x = y := ⟨_, rfl⟩
  have e := (pushforward_ofEmbedding_eq_iff σ τ S T hj h₀ hF' x y).1 hy
  let z := σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x
  have e₁ : hF.push hj (hDb.push .id z.1) = hF'.push hj z.1 :=
    (hF.push_push hj hDb .id z.1).trans (IsBundleMap.push_congr _ _ hF' hj hD z.1)
  have e₂ : hDb.push .id z.1 = z.1 := push_eq_self_of_eq_over_base S σ hDb
    (fun p h₁ h₂ => hFo.injective ((hD p).trans (h p h₁ h₂).symm)) z.2
  have h' := (pushforward_ofEmbedding_eq_iff σ τ S T hj h₀ hF x y).2
    (e.trans (e₁.symm.trans (congrArg (hF.push hj) e₂)))
  with_reducible_and_instances exact h'.trans hy.symm

end isotopy

section homotopy

open FurtherNotions.TwistedDegree

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- A copy of a space in its product with the unit interval. -/
def slice (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] (s : unitInterval) :
    EquivariantMap G X (X × WithTrivialAction G unitInterval) :=
  ⟨⟨fun x => (x, .mk s), by fun_prop⟩, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (τ) in
/-- The copy of a twisting. -/
theorem isBundleMap_slice (s : unitInterval) :
    IsBundleMap τ (τ.prodSpace (WithTrivialAction G unitInterval)) (slice G X s).1
      fun p => (p, .mk s) :=
  ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
variable (τ) in
/-- The copy of a twisting, as a map along the identity of the group. -/
theorem isBundleMap_slice_along (s : unitInterval) :
    IsBundleMap τ ((τ.prodSpace (WithTrivialAction G unitInterval)).along (.id G)) (slice G X s).1
      fun p => (p, .mk s) :=
  ⟨(isBundleMap_slice τ s).continuous_map, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- The inclusion of a copy is proper. -/
theorem isProperMap_slice (s : unitInterval) : IsProperMap (slice G X s).1 := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have : Set.range (slice G X s).1 = Prod.snd ⁻¹' {WithTrivialAction.mk s} := by
    ext ⟨x, t⟩
    simp [slice, eq_comm]
  rw [this]
  exact isClosed_singleton.preimage continuous_snd

/-- **A class on the product with the interval has one restriction.** -/
theorem k0Map_slice_eq {z}
    (hz : z ∈ (τ.prodSpace (WithTrivialAction G unitInterval)).twistedK) (s t : unitInterval) :
    (isBundleMap_slice_along τ s).k0Map (isProperMap_slice s) z =
      (isBundleMap_slice_along τ t).k0Map (isProperMap_slice t) z := by
  let κ := τ.prodSpace (WithTrivialAction G unitInterval)
  have h (s) := isBundleMapAlong_out (isBundleMap_slice_along τ s)
  let u := κ.twistedKEquiv.symm ⟨z, hz⟩
  have hu (s) : (isBundleMap_slice_along τ s).k0Map (isProperMap_slice s) z = _ :=
    (k0Map_eq_pullClass _ _ z).trans <|
      (congrArg ((h s).pullClass (isProperMap_slice s) (ContinuousMonoidHom.id G).continuous)
        (congrArg Subtype.val (κ.twistedKEquiv.apply_symm_apply ⟨z, hz⟩))).symm.trans
          ((h s).pullClass_coe (isProperMap_slice s) (ContinuousMonoidHom.id G).continuous u)
  refine (hu s).trans (Eq.trans ?_ (hu t).symm)
  have e := AlgAction.k0Map_eq_of_homotopy (fun s => (h s).pullback (isProperMap_slice s))
    (fun a => continuous_fibreSection a) (fun s => (h s).isEquivariant_pullback
      (ContinuousMonoidHom.id G).continuous (isProperMap_slice s)) s t
  exact congrArg (fun φ => (τ.twistedKEquiv (φ (κ.sectionsAction.k0Restrict _
    (ContinuousMonoidHom.id G).continuous u)) : equivariantK0 τ.action)) e

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Products with a class of a point commute with pull-back. -/
theorem isProduct_k0Map {Y H Q₁ R R' A : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace R] [MulAction G R]
    [TopologicalSpace R'] [MulAction G R'] [TopologicalSpace A] [MulAction G A]
    {σ' : CompactOperatorBundle G Y H₁ Q₁} {ρ : CompactOperatorBundle G X H R}
    {ρ' : CompactOperatorBundle G Y H R'}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ A}
    {μ : Pairing σ κ ρ EquivariantMap.fst} {μ' : Pairing σ' κ ρ' EquivariantMap.fst} {x u z}
    (h : μ.IsProduct x u z) {f : EquivariantMap G Y X} (hf : IsProperMap f.1) {F₁ : Q₁ → P₁}
    (h₁ : IsBundleMap σ' (σ.along (.id G)) f.1 F₁) {F₀ : R' → R}
    (h₀ : IsBundleMap ρ' (ρ.along (.id G)) f.1 F₀) (hl : μ'.left = μ.left) (hr : μ'.right = μ.right)
    (hF : ∀ p q, F₀ (μ'.frame p q) = μ.frame (F₁ p) q) :
    μ'.IsProduct (h₁.k0Map hf x) u (h₀.k0Map hf z) := by
  have hid : IsBundleMap κ (κ.along (.id G)) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h' := h.k0Map (μ' := μ') isHomeomorph_fst_punit h₁ hf hid isProperMap_id h₀ hf hl hr hF
  rwa [k0Map_id] at h'

/-- A class goes to the one with the same multiple. -/
theorem equiv_eq_of_isProduct (e : MoritaEquivalence σ τ) {x : σ.twistedK} {y : τ.twistedK}
    {z : e.stable.twistedK}
    (hx : e.left.pairing.IsProduct x.1 e.left.unit.1 z.1)
    (hy : e.pairing.IsProduct y.1 e.left.unit.1 z.1) : e.equiv x = y :=
  (AddEquiv.symm_apply_eq e.right.equiv).2 <|
    ((e.left.equiv_eq_iff x z).2 hx).trans ((e.right.equiv_eq_iff y z).2 hy).symm

/-- **The isomorphism of a Morita equivalence commutes with pull-back.** -/
theorem equiv_pullbackAlong {Y Q₁ Q₂ : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂]
    [MulAction G Q₂] {σ' : CompactOperatorBundle G Y H₁ Q₁} {τ' : CompactOperatorBundle G Y H₂ Q₂}
    (e : MoritaEquivalence σ τ) {f : EquivariantMap G Y X} (hf : IsProperMap f.1) {F₁ : Q₁ → P₁}
    (h₁ : IsBundleMap σ' σ f.1 F₁) (h₁' : IsBundleMap σ' (σ.along (.id G)) f.1 F₁) {F₂ : Q₂ → P₂}
    (h₂ : IsBundleMap τ' τ f.1 F₂) (h₂' : IsBundleMap τ' (τ.along (.id G)) f.1 F₂) (x : σ.twistedK) :
    (e.pullbackAlong h₁ h₂).equiv (h₁'.twistedMap hf x) = h₂'.twistedMap hf (e.equiv x) := by
  have h₀ : IsBundleMap (e.stable.pullback f) (e.stable.along (.id G)) f.1 fun q => q.1.2 :=
    ⟨continuous_snd.comp continuous_subtype_val, fun q => q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  exact equiv_eq_of_isProduct (e.pullbackAlong h₁ h₂) (z := h₀.twistedMap hf (e.left.equiv x))
    (isProduct_k0Map ((e.left.equiv_eq_iff x _).1 rfl) hf h₁' h₀ rfl rfl fun _ _ => rfl)
    (isProduct_k0Map ((e.right.equiv_eq_iff (e.equiv x) _).1
      (e.right.equiv.apply_symm_apply (e.left.equiv x))) hf h₂' h₀ rfl rfl fun _ _ => rfl)

/-- **Homotopic Morita equivalences have one isomorphism.** -/
theorem equiv_eq_of_homotopy
    (Θ : MoritaEquivalence (σ.prodSpace (WithTrivialAction G unitInterval))
      (τ.prodSpace (WithTrivialAction G unitInterval))) (s t : unitInterval) :
    (Θ.pullbackAlong (isBundleMap_slice σ s) (isBundleMap_slice τ s)).equiv =
      (Θ.pullbackAlong (isBundleMap_slice σ t) (isBundleMap_slice τ t)).equiv := by
  have : CompactSpace (WithTrivialAction G unitInterval) := compactSpace_Icc (0 : ℝ) 1
  have hp : IsBundleMap (σ.prodSpace (WithTrivialAction G unitInterval)) (σ.along (.id G)) Prod.fst
      Prod.fst := ⟨continuous_fst, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp' : IsProperMap (Prod.fst : X × WithTrivialAction G unitInterval → X) :=
    isProperMap_fst_of_compactSpace
  refine AddEquiv.ext fun x => ?_
  let x' := hp.twistedMap hp' x
  have hx (s) : (isBundleMap_slice_along σ s).twistedMap (isProperMap_slice s) x' = x :=
    (IsBundleMap.twistedMap_twistedMap hp hp' (isBundleMap_slice_along σ s)
      (isProperMap_slice s) (f₀ := Along.mk _) (F₀ := Along.mk _)
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ isProperMap_id rfl rfl
      x).trans (Subtype.ext (k0Map_id _ x.1))
  have key (s) := equiv_pullbackAlong Θ (isProperMap_slice s) (isBundleMap_slice σ s)
    (isBundleMap_slice_along σ s) (isBundleMap_slice τ s) (isBundleMap_slice_along τ s) x'
  simp only [hx] at key
  exact (key s).trans ((Subtype.ext (k0Map_slice_eq (Θ.equiv x').2 s t)).trans (key t).symm)

variable {Y : Type} [T2Space X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
  [ContinuousSMul G Y] {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  {υ : CompactOperatorBundle G Y H₂ P₂}

/-- The identification of the twistings matters only by its isomorphism of twisted groups. -/
theorem pushforward_eq_of_equiv_eq
    {θ θ' : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (υ.pullback O.tubeToBase)}
    (h : θ.equiv = θ'.equiv) : O.pushforward σ υ θ = O.pushforward σ υ θ' := by
  unfold KOrientation.pushforward
  congr 3
  exact congrArg (fun e => e.toAddMonoidHom) h

/-- **Homotopic identifications of the twistings have one push-forward**, for all Morita
equivalences. -/
theorem pushforward_eq_of_homotopy
    (Θ : MoritaEquivalence
      ((σ.pullback (O.normal.toBase a)).prodSpace (WithTrivialAction G unitInterval))
      ((υ.pullback O.tubeToBase).prodSpace (WithTrivialAction G unitInterval))) (s t : unitInterval) :
    O.pushforward σ υ (Θ.pullbackAlong (isBundleMap_slice _ s) (isBundleMap_slice _ s)) =
      O.pushforward σ υ (Θ.pullbackAlong (isBundleMap_slice _ t) (isBundleMap_slice _ t)) :=
  pushforward_eq_of_equiv_eq O (equiv_eq_of_homotopy Θ s t)

end homotopy

end KTheory.PushforwardSanity

end
