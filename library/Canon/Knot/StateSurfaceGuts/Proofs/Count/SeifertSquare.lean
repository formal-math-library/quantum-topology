/-
A non-separating disc with a product neighbourhood lies in no Seifert piece.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.WordInjective
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Characteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.SeifertWord
import Canon.Lemmas.Manifold3.AnnulusBoundaryIncompressible
import Canon.Lemmas.SkeinStructure.Guts.CrossCount
import Canon.Lemmas.Topology.CircleMaps

/-!
# No non-separating disc in a Seifert piece

Let a Seifert piece `W` of a fibred submanifold have frontier and contain in its interior a disc
with a product neighbourhood that does not separate the manifold.  The fibres on the frontier are
the circles of essential annuli, whose words are not trivial, so the words of the loops of `W`
are powers of one element and every loop crosses the disc zero times: the disc cuts `W` in two
sides, each with a frontier annulus, as the disc does not separate.  Retract `W` onto one side.
The words read through the retraction are non-trivial on the fibres of this side and trivial on
those of the other, against the invariance of this property along `W`.

## Main results

* `SkeinStructure.Guts.DiscSystem.word_circle_ne_one`: the circles of an essential annulus.
* `SkeinStructure.Guts.DiscSystem.not_isSeifertPiece_of_core`: no such disc in a Seifert piece.
-/

open Set Topology Filter Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

universe u

/-- A circle in finitely many disjoint circles is one of them. -/
theorem exists_range_eq_of_subset_circles {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    (K : ι → C(Circle, Y)) (hK : ∀ i, Function.Injective (K i))
    (hd : Pairwise fun i j => Disjoint (range (K i)) (range (K j))) (f : C(Circle, Y))
    (hf : Function.Injective f) (hsub : range f ⊆ ⋃ i, range (K i)) :
    ∃ i, range f = range (K i) := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (mem_range_self 1))
  have hcl : ∀ j, IsClosed (range (K j)) := fun j =>
    (isCompact_range (K j).continuous).isClosed
  have hrest : IsClosed (⋃ j ∈ ({i}ᶜ : Set ι), range (K j)) :=
    (toFinite _).isClosed_biUnion fun j _ => hcl j
  have hdis : Disjoint (range (K i)) (⋃ j ∈ ({i}ᶜ : Set ι), range (K j)) :=
    disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
  have hfi : range f ⊆ range (K i) := by
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range f.continuous))
      _ _ (hcl i) hrest (fun y hy => ?_) ?_).resolve_right fun h =>
        disjoint_left.1 hdis hi (h (mem_range_self 1))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    · rw [disjoint_iff_inter_eq_empty.1 hdis, inter_empty]
  refine ⟨i, hfi.antisymm ?_⟩
  let e := ((K i).continuous.isClosedEmbedding (hK i)).isEmbedding.toHomeomorph
  let g : Circle → Circle := fun z => e.symm ⟨f z, hfi (mem_range_self z)⟩
  have hg : ∀ z, K i (g z) = f z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨f z, hfi (mem_range_self z)⟩)
  have hsurj := Circle.surjective_of_continuous_of_injective (g := g) (by fun_prop)
    fun z z' h => hf (by rw [← hg z, ← hg z', h])
  rintro _ ⟨w, rfl⟩
  obtain ⟨z, rfl⟩ := hsurj w
  exact ⟨z, (hg z).symm⟩

/-- Crossing numbers are carried by continuous maps that carry the neighbourhoods along. -/
theorem crossCount_map {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {c : Z × ℝ → X} {c' : Z × ℝ → Y} (hc : IsOpenEmbedding c)
    (hm : IsClosed (core c)) (hc' : IsOpenEmbedding c') (hm' : IsClosed (core c')) (φ : C(Y, X))
    (h : ∀ p, φ (c' p) = c p) (hpre : ∀ y, φ y ∈ range c → y ∈ range c') {a b : Y}
    (γ : Path a b) : crossCount hc hm (γ.map φ.continuous) = crossCount hc' hm' γ := by
  refine congrArg Multiplicative.toAdd (eq_of_multiplicative_of_local
    (U := fun i : Bool => if i then range c' else (core c')ᶜ) ?_ ?_
    (fun γ => (crossPrimitives hc hm).hol (γ.map φ.continuous))
    (fun γ => (crossPrimitives hc' hm').hol γ) ?_
    (crossPrimitives hc' hm').hol_trans ?_ (crossPrimitives hc' hm').hol_eq_of_homotopic ?_ γ)
  · exact (crossPrimitives hc' hm').isOpen_U
  · exact (crossPrimitives hc' hm').exists_mem_U
  · intro x y z γ δ
    rw [Path.map_trans]
    exact (crossPrimitives hc hm).hol_trans _ _
  · exact fun h => (crossPrimitives hc hm).hol_eq_of_homotopic (h.map φ)
  · rintro (_ | _) x y γ hγ
    · refine (congrArg Multiplicative.ofAdd (crossCount_of_forall_notMem (hc := hc) (hm := hm) _
        fun t => ?_)).trans (congrArg Multiplicative.ofAdd
          (crossCount_of_forall_notMem (hc := hc') (hm := hm') γ hγ).symm)
      rintro ⟨p, hp, e⟩
      obtain ⟨p', hp'⟩ := hpre (γ t) ⟨p, e⟩
      obtain rfl : p' = p := hc.injective (by rw [← h, hp', e]; rfl)
      exact hγ t ⟨p', hp, hp'⟩
    · refine (congrArg Multiplicative.ofAdd (crossCount_of_forall_mem_range (hc := hc) (hm := hm) _
        fun t => ?_)).trans (congrArg Multiplicative.ofAdd ?_)
      · obtain ⟨p, hp⟩ := hγ t
        exact ⟨p, by rw [Path.map_coe, Function.comp_apply, ← hp, h]⟩
      · obtain ⟨⟨z, t⟩, hp⟩ : x ∈ range c' := γ.source ▸ hγ 0
        obtain ⟨⟨z', t'⟩, hq⟩ : y ∈ range c' := γ.target ▸ hγ 1
        refine Eq.trans ?_
          (crossCount_of_forall_mem_range (hc := hc') (hm := hm') γ hγ).symm
        rw [← hp, ← hq, h, h, upperCount_apply hc, upperCount_apply hc, upperCount_apply hc',
          upperCount_apply hc']

/-- Of two closed sides of a closed piece meeting in the core of a disc that does not separate
the manifold, each holds an annulus of the frontier. -/
theorem exists_annulus_subset_side {X : Type*} [TopologicalSpace X] [T2Space X] {W : Set X} (hWcl : IsClosed W)
    {𝒜 : Finset (Set X)} (hWfr : frontier W ⊆ ⋃ A ∈ 𝒜, A)
    (hAW : ∀ A ∈ 𝒜, ∀ y ∈ A, y ∈ W → A ⊆ W) (hconn : ∀ A ∈ 𝒜, IsPreconnected A)
    {K : Set X} (hmiss : ∀ A ∈ 𝒜, Disjoint A K) (hsep : IsPreconnected Kᶜ) {A B : Set ↥W}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hABc : A ∩ B = Subtype.val ⁻¹' K) (hAne : (A \ Subtype.val ⁻¹' K).Nonempty)
    (hBne : (B \ Subtype.val ⁻¹' K).Nonempty) :
    ∃ A₂ ∈ 𝒜, A₂ ⊆ W ∧ ∀ y : ↥W, (y : X) ∈ A₂ → y ∈ A \ Subtype.val ⁻¹' K := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hin : ∀ y : ↥W, y ∈ A → (y : X) ∉ K → (y : X) ∉ frontier W := by
    intro y hyA hyc hy
    obtain ⟨A₂, hA₂, hyA₂⟩ := mem_iUnion₂.1 (hWfr hy)
    have hA₂W := hAW A₂ hA₂ _ hyA₂ y.2
    refine hno A₂ hA₂ hA₂W fun z hz => ?_
    have hoff : ∀ w : ↥W, (w : X) ∈ A₂ → (w : X) ∉ K := fun w hw =>
      disjoint_left.1 (hmiss A₂ hA₂) hw
    have hpre : IsPreconnected {w : ↥W | (w : X) ∈ A₂} :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        convert hconn A₂ hA₂
        ext w
        exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun hw => ⟨⟨w, hA₂W hw⟩, hw, rfl⟩⟩)
    by_contra hzA
    obtain ⟨w, hw, hwAB⟩ := isPreconnected_closed_iff.1 hpre A B hA hB (by simp [hAB])
      ⟨y, hyA₂, hyA⟩ ⟨z, hz, (hAB.symm.subset (mem_univ z)).resolve_left fun h =>
        hzA ⟨h, hoff z hz⟩⟩
    exact hoff w hw (hABc.subset hwAB)
  have hopen : IsOpen (Subtype.val '' (A \ Subtype.val ⁻¹' K) : Set X) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, ⟨hyA, hyc⟩, rfl⟩
    have hyB : y ∉ B := fun h => hyc (hABc.subset ⟨hyA, h⟩)
    obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 hB.isOpen_compl
    have hWn : W ∈ 𝓝 (y : X) := by
      by_contra h
      exact hin y hyA hyc
        (hWcl.frontier_eq ▸ ⟨y.2, fun hi => h (mem_interior_iff_mem_nhds.1 hi)⟩)
    filter_upwards [hWn, hU.mem_nhds (show y ∈ Subtype.val ⁻¹' U from e ▸ hyB)] with z hzW hzU
    have hzB : (⟨z, hzW⟩ : ↥W) ∉ B := by
      show (⟨z, hzW⟩ : ↥W) ∈ Bᶜ
      rw [← e]
      exact hzU
    exact ⟨⟨z, hzW⟩, ⟨(hAB.symm.subset (mem_univ _)).resolve_right hzB,
      fun h => hzB (hABc.symm.subset h).2⟩, rfl⟩
  have hclosed : IsClosed (Subtype.val '' A : Set X) :=
    hWcl.isClosedEmbedding_subtypeVal.isClosedMap _ hA
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨x, hx, hx₁, hx₂⟩ := hsep _ _ hopen hclosed.isOpen_compl (fun x hx => by
      by_cases h : x ∈ Subtype.val '' A
      · obtain ⟨y, hy, rfl⟩ := h
        exact Or.inl ⟨y, ⟨hy, hx⟩, rfl⟩
      · exact Or.inr h)
    ⟨a, ha.2, a, ha, rfl⟩
    ⟨b, hb.2, fun ⟨y, hy, e⟩ => hb.2 (hABc.subset ⟨(Subtype.ext e : y = b) ▸ hy, hb.1⟩)⟩
  exact hx₂ ((image_mono sdiff_subset) hx₁)

namespace DiscSystem

variable {X : Type u} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **The circles of an essential annulus have non-trivial words.** -/
theorem word_circle_ne_one [PathConnectedSpace X] {c : Circle × I → X}
    (hemb : IsEmbedding c) (hA : IsPi1Injective (range c)) (b : I)
    (δ : Path (c (1, b)) (c (1, b)))
    (hδ : ∀ t : I, δ t = c (Circle.exp (2 * π * t), b)) : D.word δ ≠ 1 := by
  intro h
  set A := range c
  let e : Circle × I ≃ₜ A := hemb.toHomeomorph
  let x : A := e (1, b)
  let loop : Path x x :=
    { toFun := fun t => e (Circle.exp (2 * π * t), b)
      continuous_toFun := by fun_prop
      source' := by simp [x]
      target' := by simp [x] }
  have hnull : (loop.map continuous_subtype_val).Homotopic (Path.refl (x : X)) := by
    refine D.homotopic_of_word_eq ?_
    rw [D.crossings.hol_refl (x : X) |> fun e => (show D.word (Path.refl (x : X)) = 1 from e),
      ← h]
    exact word_congr fun t => (hδ t).symm
  have hA' : loop.Homotopic (Path.refl x) := by
    have : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
      hA x (by
        exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hnull))
    exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath this)
  have hcirc := hA'.map ⟨fun a => (e.symm a).1, by fun_prop⟩
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hcirc 0
    (by simp [loop, x]) (by simp [x])
  rw [← Circle.isCoveringMap_exp.eq_liftPath_iff (γ_0 := by simp [loop, x]) |>.2
      ⟨(by fun_prop : Continuous fun t : I => 2 * π * (t : ℝ)),
        funext fun t => by simp [loop], by simp⟩,
    ← Circle.isCoveringMap_exp.eq_liftPath_iff (γ_0 := by simp [x]) |>.2
      ⟨(continuous_const : Continuous fun _ : I => (0 : ℝ)), funext fun t => by simp [x], rfl⟩]
    at key
  simp [Real.pi_ne_zero] at key

omit [T2Space X] in
/-- An essential annulus has a point. -/
theorem _root_.Manifold3.IsEssentialAnnulus.nonempty {A : Set X} (hA : IsEssentialAnnulus P A) :
    A.Nonempty := by
  obtain ⟨c, -, rfl, -⟩ := hA
  exact range_nonempty _

/-- The fibre through a boundary circle of an annulus of the frontier of a Seifert piece is that
circle, so it has a loop with a non-trivial word. -/
theorem exists_loop_of_annulus [PathConnectedSpace X] (hX : IsPared P) {W : Set X}
    (S : SeifertFibration ↥W)
    (hS : ∀ x y : ↥W, S.fibres.r x y → ((x : X) ∈ P → (y : X) ∈ P) ∧
      ((x : X) ∈ frontier W → (y : X) ∈ frontier W) ∧
      ((x : X) ∈ TopManifold.boundary 3 X → (y : X) ∈ TopManifold.boundary 3 X))
    {𝒜 : Finset (Set X)} (h𝒜 : ∀ A ∈ 𝒜, IsEssentialAnnulus P A)
    (hdis : (𝒜 : Set (Set X)).PairwiseDisjoint id) (hWfr : frontier W ⊆ ⋃ A ∈ 𝒜, A)
    {A : Set X} (hA : A ∈ 𝒜) (hAfr : A ⊆ frontier W) (hAW : A ⊆ W) :
    ∃ y : ↥W, (y : X) ∈ A ∧ (∀ b, S.fibres.r y b → (b : X) ∈ A) ∧
      ∃ δ : Path y y, (∀ t, S.fibres.r y (δ t)) ∧
        D.word (δ.map continuous_subtype_val) ≠ 1 := by
  classical
  let val : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  choose! ac hac harange hends hinj hpar using h𝒜
  let K : {A // A ∈ 𝒜} × Bool → C(Circle, X) := fun i =>
    ⟨fun z => ac i.1 ((z, if i.2 then 1 else 0), 0),
      (hac _ i.1.2).continuous.comp (by fun_prop)⟩
  have hKA : ∀ i, range (K i) ⊆ (i.1 : Set X) := fun i => by
    rintro _ ⟨z, rfl⟩
    exact (harange _ i.1.2).subset (mem_range_self ((z, if i.2 then 1 else 0) : Circle × I))
  have hKd : Pairwise fun i j => Disjoint (range (K i)) (range (K j)) := by
    intro i j hij
    by_cases h : i.1 = j.1
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      obtain ⟨⟨A, hA⟩, b⟩ := i
      obtain ⟨A', b'⟩ := j
      obtain rfl : (⟨A, hA⟩ : {A // A ∈ 𝒜}) = A' := h
      have := congrArg (fun p : (Circle × I) × ℝ => p.1.2) ((hac A hA).injective hw)
      refine hij (Prod.ext rfl ?_)
      cases b <;> cases b'
      exacts [rfl, absurd this one_ne_zero, absurd this zero_ne_one, rfl]
    · exact (hdis i.1.2 j.1.2 fun e => h (Subtype.ext e)).mono (hKA i) (hKA j)
  have hk : ∀ z : Circle, ac A ((z, 0), 0) ∈ A := fun z =>
    (harange A hA).subset (mem_range_self ((z, 0) : Circle × I))
  let y : ↥W := ⟨ac A ((1, 0), 0), hAW (hk 1)⟩
  have hyfr : (y : X) ∈ frontier W := hAfr (hk 1)
  have hyP : (y : X) ∈ P := ((hends A hA) 1).1.1
  have hclass : {b | S.fibres.r y b} ∈ S.fibres.classes := by
    convert S.fibres.mem_classes y using 1
    ext b
    exact ⟨S.fibres.symm', S.fibres.symm'⟩
  obtain ⟨ρ⟩ := S.isCircle _ hclass
  let f : C(Circle, X) := ⟨fun z => ((ρ.symm z).1 : X), by fun_prop⟩
  have hf : Function.Injective f := fun z z' e =>
    ρ.symm.injective (Subtype.ext (Subtype.ext e))
  have hsub : range f ⊆ ⋃ i, range (K i) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨hbP, hbfr, -⟩ := hS y _ (ρ.symm z).2
    obtain ⟨A', hA', hzA'⟩ := mem_iUnion₂.1 (hWfr (hbfr hyfr))
    obtain ⟨⟨w, s⟩, hp⟩ := (harange A' hA').symm.subset hzA'
    have hs := (mem_boundary_annulus_iff (hac A' hA') w s).1
      (by
          have hb := hX.subset_boundary (hbP hyP)
          rwa [← show ac A' ((w, s), 0) = _ from hp] at hb)
    rcases hs with rfl | rfl
    exacts [mem_iUnion.2 ⟨(⟨A', hA'⟩, false), w, hp⟩,
      mem_iUnion.2 ⟨(⟨A', hA'⟩, true), w, hp⟩]
  obtain ⟨i, hi⟩ := exists_range_eq_of_subset_circles K (fun i z z' e => by
    simpa using congrArg (fun p : (Circle × I) × ℝ => p.1.1) ((hac _ i.1.2).injective e)) hKd f
    hf hsub
  have hyf : (y : X) ∈ range f := ⟨ρ ⟨y, S.fibres.refl' y⟩, by simp [f]⟩
  obtain rfl : i = (⟨A, hA⟩, false) := by
    by_contra hne'
    exact disjoint_left.1 (hKd hne') (hi ▸ hyf)
      ⟨1, rfl⟩
  have hmem : ∀ z : Circle, ∃ b : ↥W, S.fibres.r y b ∧ (b : X) = ac A ((z, 0), 0) := fun z => by
    obtain ⟨w, hw⟩ : K (⟨A, hA⟩, false) z ∈ range f := hi.symm ▸ mem_range_self z
    exact ⟨(ρ.symm w).1, (ρ.symm w).2, hw⟩
  refine ⟨y, hk 1, fun b hb => hKA (⟨A, hA⟩, false) (hi ▸ ⟨ρ ⟨b, hb⟩, by simp [f]⟩), ?_⟩
  let δ : Path y y :=
    { toFun := fun t => ⟨ac A ((Circle.exp (2 * π * t), 0), 0), hAW (hk _)⟩
      continuous_toFun := ((hac A hA).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [y])
      target' := Subtype.ext (by simp [y]) }
  refine ⟨δ, fun t => ?_, word_circle_ne_one ((hac A hA).isEmbedding.comp (isEmbedding_prodMkLeft 0))
    ((harange A hA).symm ▸ hinj A hA) 0 _ fun t => rfl⟩
  obtain ⟨b, hb, e⟩ := hmem (Circle.exp (2 * π * t))
  exact (Subtype.ext e : b = δ t) ▸ hb

/-- If the words of the loops of a space mapped to the manifold are powers of one element and a
loop with a non-trivial word crosses a disc zero times, every loop does. -/
theorem crossCount_eq_zero_of_mem_zpowers [PathConnectedSpace X] {Z : Type*} [TopologicalSpace Z]
    {c : Z × ℝ → X} (hc : IsOpenEmbedding c) (hm : IsClosed (core c)) {x : X}
    {g : FreeGroup (Fin m)} {γ δ : Path x x} (hγ : D.word γ ∈ Subgroup.zpowers g)
    (hδ : D.word δ ∈ Subgroup.zpowers g) (hδ1 : D.word δ ≠ 1)
    (hδ0 : crossCount hc hm δ = 0) : crossCount hc hm γ = 0 := by
  let Φ := D.crossings.holHom x
  let Ψ := (crossPrimitives hc hm).holHom x
  have hΦ : Function.Injective Φ := by
    refine fun u v e => ?_
    induction u using MulOpposite.rec' with | _ u => ?_
    induction v using MulOpposite.rec' with | _ v => ?_
    induction u using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk q => ?_
    exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 (D.homotopic_of_word_eq e)))
  let u : (FundamentalGroup X x)ᵐᵒᵖ := MulOpposite.op
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  let v : (FundamentalGroup X x)ᵐᵒᵖ := MulOpposite.op
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hγ
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hδ
  have hk0 : k ≠ 0 := by rintro rfl; exact hδ1 (by rw [← hk, zpow_zero])
  have huv : u ^ k = v ^ a := hΦ (by
    rw [map_zpow, map_zpow]
    show D.word γ ^ k = D.word δ ^ a
    rw [← ha, ← hk, ← zpow_mul, ← zpow_mul, mul_comm])
  have h := congrArg (fun w => (Ψ w).toAdd) huv
  simp only [map_zpow, toAdd_zpow] at h
  change k • crossCount hc hm γ = a • crossCount hc hm δ at h
  rw [hδ0, smul_zero, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hk0

/-- **No non-separating disc in a Seifert piece with frontier.** -/
theorem not_isSeifertPiece_of_core (hX : IsPared P) (D : DiscSystem P m) {C : Set X}
    (hC : IsFibredSubmanifold P C) {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [ContractibleSpace Z] [TietzeExtension.{u, 0} Z] {c : Z × ℝ → X} (hc : IsOpenEmbedding c)
    (hcC : range c ⊆ interior C) (hsep : IsPreconnected (core c)ᶜ) (z₀ : Z)
    (hne : connectedComponentIn C (c (z₀, 0)) ≠ univ) :
    ¬ IsSeifertPiece P (connectedComponentIn C (c (z₀, 0))) := by
  classical
  intro hpiece
  have := hX.compactSpace
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  have := pathConnectedSpace_iff_connectedSpace (X := X) |>.2 hX.connectedSpace
  obtain ⟨hcl, -, -, 𝒜, h𝒜, hdis, hfr⟩ := hC
  set W := connectedComponentIn C (c (z₀, 0)) with hW
  obtain ⟨S, hS⟩ := hpiece
  have hWC : W ⊆ C := connectedComponentIn_subset _ _
  have hWcl : IsClosed W := isClosed_component hcl _
  have hrange : range c ⊆ W := (isPreconnected_range hc.continuous).subset_connectedComponentIn
    (mem_range_self _) (hcC.trans interior_subset)
  have hWint : ∀ y ∈ W, y ∈ interior C → y ∈ interior W := fun y hy hyC =>
    interior_maximal ((connectedComponentIn_mono y interior_subset).trans
      (connectedComponentIn_eq hy).symm.subset) isOpen_interior.connectedComponentIn
      (mem_connectedComponentIn hyC)
  have hWfr : frontier W ⊆ ⋃ A ∈ 𝒜, A := fun y hy => by
    rw [hWcl.frontier_eq] at hy
    exact hfr ▸ hcl.frontier_eq ▸ ⟨hWC hy.1, fun h => hy.2 (hWint y hy.1 h)⟩
  have hAC : ∀ A ∈ 𝒜, A ⊆ C := fun A hA y hy =>
    hcl.frontier_subset (hfr ▸ mem_iUnion₂.2 ⟨A, hA, hy⟩)
  have hAW : ∀ A ∈ 𝒜, ∀ y ∈ A, y ∈ W → A ⊆ frontier W := by
    intro A hA y hy hyW z hz
    have hzW := subset_component_of_mem (isPreconnected_of_isEssentialAnnulus (h𝒜 A hA))
      (hAC A hA) hy hyW hz
    rw [hWcl.frontier_eq]
    refine ⟨hzW, fun h => ?_⟩
    have : z ∈ frontier C := hfr ▸ mem_iUnion₂.2 ⟨A, hA, hz⟩
    rw [hcl.frontier_eq] at this
    exact this.2 (interior_mono hWC h)
  have hmiss : ∀ A ∈ 𝒜, ∀ y ∈ A, y ∉ range c := fun A hA y hy h => by
    have : y ∈ frontier C := hfr ▸ mem_iUnion₂.2 ⟨A, hA, hy⟩
    rw [hcl.frontier_eq] at this
    exact this.2 (hcC h)
  have hAW' : ∀ A ∈ 𝒜, ∀ y ∈ A, y ∈ W → A ⊆ W := fun A hA y hy hyW =>
    (hAW A hA y hy hyW).trans hWcl.frontier_subset
  have hconn : ∀ A ∈ 𝒜, IsPreconnected A := fun A hA =>
    isPreconnected_of_isEssentialAnnulus (h𝒜 A hA)
  have hdisc : ∀ A ∈ 𝒜, Disjoint A (core c) := fun A hA => disjoint_left.2 fun y hy h =>
    hmiss A hA y hy (image_subset_range _ _ h)
  -- the space `W`
  obtain ⟨hT2, -, hch, -⟩ := S.isOrientableManifold
  have : LocallyPathConnectedSpace ↥W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) ↥W
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.1
    ⟨⟨_, mem_connectedComponentIn (interior_subset (hcC (mem_range_self _)))⟩,
      isPreconnected_connectedComponentIn⟩
  have : PathConnectedSpace ↥W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 hWcl.isCompact
  let val : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let c' : Z × ℝ → ↥W := fun p => ⟨c p, hrange (mem_range_self p)⟩
  have hc' : IsOpenEmbedding c' := by
    refine ⟨hc.isEmbedding.codRestrict _ _, ?_⟩
    convert hc.isOpen_range.preimage (continuous_subtype_val : Continuous (Subtype.val : W → X))
    ext y
    exact ⟨fun ⟨p, e⟩ => ⟨p, congrArg Subtype.val e⟩, fun ⟨p, e⟩ => ⟨p, Subtype.ext e⟩⟩
  have hm : IsClosed (core c) := isClosed_core hc.continuous
  have hm' : IsClosed (core c') := isClosed_core hc'.continuous
  have hexA : ∃ A ∈ 𝒜, A ⊆ W := by
    obtain ⟨y, hy⟩ : (frontier W).Nonempty := nonempty_frontier_iff.2
      ⟨⟨_, hrange (mem_range_self (z₀, 0))⟩, hne⟩
    obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1 (hWfr hy)
    exact ⟨A, hA, (hAW A hA y hyA (hWcl.frontier_subset hy)).trans hWcl.frontier_subset⟩
  obtain ⟨A₁, hA₁, hA₁W⟩ := hexA
  have hfib : ∀ A ∈ 𝒜, A ⊆ W → ∃ y : ↥W, (y : X) ∈ A ∧ (∀ b, S.fibres.r y b → (b : X) ∈ A) ∧
      ∃ δ : Path y y, (∀ t, S.fibres.r y (δ t)) ∧ D.word (δ.map val.continuous) ≠ 1 :=
    fun A hA hAW' => exists_loop_of_annulus hX S hS h𝒜 hdis hWfr hA (by
      obtain ⟨y, hy⟩ := (h𝒜 A hA).nonempty
      exact hAW A hA y hy (hAW' hy)) hAW'
  obtain ⟨x₁, hx₁, hx₁A, δ₁, hδ₁, hδ₁w⟩ := hfib A₁ hA₁ hA₁W
  obtain ⟨⟨g, hg⟩, -⟩ := exists_word_mem_zpowers_of_seifertFibration S val δ₁ hδ₁ hδ₁w
  have hzero₁ : crossCount hc hm (δ₁.map val.continuous) = 0 :=
    crossCount_of_forall_notMem _ fun t h =>
      hmiss A₁ hA₁ _ (hx₁A _ (hδ₁ t)) (image_subset_range _ _ h)
  have hloop : ∀ γ : Path x₁ x₁, crossCount hc' hm' γ = 0 := fun γ => by
    rw [← crossCount_map hc hm hc' hm' val (fun p => rfl) (fun y ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩)]
    exact crossCount_eq_zero_of_mem_zpowers hc hm (hg γ) (hg δ₁) hδ₁w hzero₁
  have hloop' : ∀ (y : ↥W) (γ : Path y y), crossCount hc' hm' γ = 0 := fun y γ => by
    have h := hloop (((PathConnectedSpace.somePath x₁ y).trans γ).trans
      (PathConnectedSpace.somePath x₁ y).symm)
    rw [crossCount_trans, crossCount_trans, crossCount_symm] at h
    omega
  obtain ⟨A, B, hAcl, hBcl, hAB, hABc, hup, hdown⟩ :=
    exists_sides_of_crossCount_eq_zero hc' hm' hloop'
  -- each side holds an annulus of the frontier
  have hcore : core c' = Subtype.val ⁻¹' core c := Set.ext fun y =>
    ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, congrArg Subtype.val e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, hp, Subtype.ext e⟩⟩
  have hz : ∀ t : ℝ, t ≠ 0 → c' (z₀, t) ∉ core c' := fun t ht ⟨p, hp, e⟩ =>
    ht ((congrArg Prod.snd (hc'.injective e)).symm.trans hp)
  have hAne : (A \ core c').Nonempty := ⟨_, hup z₀ 1 one_pos, hz 1 one_ne_zero⟩
  have hBne : (B \ core c').Nonempty := ⟨_, hdown z₀ (-1) (by norm_num), hz _ (by norm_num)⟩
  obtain ⟨A₂, hA₂, hA₂W, hA₂A⟩ := exists_annulus_subset_side hWcl hWfr
    hAW' hconn hdisc hsep hAcl hBcl hAB (hABc.trans hcore) (hcore ▸ hAne) (hcore ▸ hBne)
  obtain ⟨A₃, hA₃, hA₃W, hA₃B⟩ := exists_annulus_subset_side hWcl hWfr
    hAW' hconn hdisc hsep hBcl hAcl (union_comm A B ▸ hAB)
    ((inter_comm B A).trans (hABc.trans hcore)) (hcore ▸ hBne) (hcore ▸ hAne)
  -- retract onto the first side
  let e : ↥(A ∩ B) ≃ₜ Z := (Homeomorph.setCongr hABc).trans
    (((hc'.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr (by
        ext y
        exact ⟨fun ⟨z, e⟩ => ⟨(z, 0), rfl, e⟩, fun ⟨⟨z, t⟩, (ht : t = 0), e⟩ =>
          ⟨z, by rw [← e, ← ht]; rfl⟩⟩))).symm)
  obtain ⟨r, hrA, hrB⟩ := exists_retraction_of_isClosed_cover hAcl hBcl hAB e
  obtain ⟨x₂, hx₂, hx₂A, δ₂, hδ₂, hδ₂w⟩ := hfib A₂ hA₂ hA₂W
  obtain ⟨x₃, hx₃, hx₃A, -⟩ := hfib A₃ hA₃ hA₃W
  have hδ₂r : D.word (δ₂.map (val.comp r).continuous) ≠ 1 := by
    refine fun h => hδ₂w (h ▸ word_congr fun t => ?_)
    simp [hrA _ (hA₂A _ (hx₂A _ (hδ₂ t))).1, val]
  obtain ⟨δ₃, hδ₃, hδ₃w⟩ := (exists_word_mem_zpowers_of_seifertFibration S (val.comp r) δ₂ hδ₂
    hδ₂r).2 x₃ (PathConnectedSpace.joined x₂ x₃)
  refine hδ₃w ?_
  have hin : ∀ t, r (δ₃ t) ∈ A ∩ B := fun t => hrB _ (hA₃B _ (hx₃A _ (hδ₃ t))).1
  have : ContractibleSpace ↥(A ∩ B) := e.contractibleSpace
  let η : Path (⟨r x₃, by simpa using hin 0⟩ : ↥(A ∩ B)) ⟨r x₃, by simpa using hin 0⟩ :=
    { toFun := fun t => ⟨r (δ₃ t), hin t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let incl : C(↥(A ∩ B), X) := val.comp ⟨Subtype.val, continuous_subtype_val⟩
  exact (word_congr (γ' := η.map incl.continuous) fun t => rfl).trans
    ((D.word_eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic η (Path.refl _)).map incl)).trans
      ((word_congr (γ' := Path.refl _) fun t => rfl).trans (D.crossings.hol_refl _)))

end DiscSystem

end SkeinStructure.Guts

end
