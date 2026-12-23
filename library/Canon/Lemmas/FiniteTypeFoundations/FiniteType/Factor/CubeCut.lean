/-
A cube of Y-surgeries with one graph inside an embedded lower cobordism splits along it.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.EmbeddingCut
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.WindowSurgery

/-!
# Cutting a cube of Y-surgeries

If the last of `k + 1` disjoint Y-graphs of a cobordism lies in an embedded lower cobordism `N`
and the others lie off it, then the surgeries along them are the composites of a cube of
surgeries on the part above `N` with `N` and with the surgery of `N` along that graph.

## Main results

* `FiniteTypeFoundations.IsYGraphTubes.restrictOpens`: Y-graphs in an open part of a piece.
* `FiniteTypeFoundations.exists_upperCut`: the cobordism above, with its embedding.
* `FiniteTypeFoundations.exists_isYGraphCube_comp`: the cube above.
-/

open Set Metric Topology TopManifold Clasper TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- The inverse of an orientation-preserving open embedding of an open set preserves the
orientations on the image. -/
theorem preservesOn_inverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {o : TopManifold.Orientation 3 X} {o' : TopManifold.Orientation 3 Y}
    (hX : IsTopologicalManifold 3 X) (hY : IsTopologicalManifold 3 Y) {A : Set X} (hA : IsOpen A)
    {ψ : X → Y} (hψ : IsOpenEmbedding (A.domRestrict ψ)) (ho : o.PreservesOn o' ψ A) {φ : Y → X}
    (hφ : ∀ x ∈ A, φ (ψ x) = x) :
    IsOpen (ψ '' A) ∧ IsOpenEmbedding ((ψ '' A).domRestrict φ) ∧
      o'.PreservesOn o φ (ψ '' A) := by
  have := hX.t2Space
  have := hY.t2Space
  have hC : IsOpen (ψ '' A) := by
    rw [← range_domRestrict]; exact hψ.isOpen_range
  let e := hψ.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict ψ A : _ = ψ '' A))
  have he : (ψ '' A).domRestrict φ = Subtype.val ∘ e.symm := funext fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact hφ x x.2
  have hemb : IsOpenEmbedding ((ψ '' A).domRestrict φ) := by
    rw [he]; exact hA.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  refine ⟨hC, hemb, (preservesOn_iff hY hX hC hemb).2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hi
  have hxi := (mem_manifoldInterior_iff_of_embedding hA hψ hx).1 hi
  refine ((preservesOn_iff hX hY hA hψ).1 ho x hx hxi).of_comp hA hx hψ ?_
  refine (Carries.self (localClass o) x).congr ?_
  filter_upwards [hA.mem_nhds hx] with a ha
  exact (hφ a ha).symm

/-- **Y-graphs in an open part**: their solid tori are those of Y-graphs there. -/
theorem IsYGraphTubes.restrictOpens {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {U : Set W}
    {κ : Bool × Fin 3 → ℝ × ℂ → W} (h : IsYGraphTubes o U κ) {O : Opens W} [Nonempty O]
    (hU : U ⊆ (O : Set W)) :
    IsYGraphTubes (o.restrictOpens O) (Subtype.val ⁻¹' U) fun c => opensLift O (κ c) := by
  obtain ⟨G, σ, ⟨h1, h2, h3, h4⟩, hκ⟩ := h
  refine ⟨G.restrictOpens O (hκ.exists_isAtlas_of_subset hU), σ, ⟨h1, h2, h3, ?_⟩,
    hκ.restrictOpens hU⟩
  rw [GraphClasper.carrier_restrictOpens]
  exact h4.preimage_of_isOpenMap Subtype.val_injective O.isOpen.isOpenMap_subtype_val
    fun y hy => ⟨⟨y, hU (hκ.carrier_subset_tube hy)⟩, rfl⟩

/-- Surgery carried by homeomorphisms of the two spaces which match the parametrisations. -/
theorem IsSurgeryRelBoundary.transport {ι X X' M M' N N' : Type} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N'] {κ : ι → ℝ × ℂ → M}
    {m : X → M} {m' : X → M'} (h : IsSurgeryRelBoundary κ m m') (F : M ≃ₜ N) (e : M' ≃ₜ N')
    {n : X' → N} {n' : X' → N'} (hn : ∀ z, ∃ w, n z = F (m w) ∧ n' z = e (m' w)) :
    IsSurgeryRelBoundary (fun x => F ∘ κ x) n n' := by
  obtain ⟨hκ, hoff, φ, ν, ⟨hφ, hν, hcore, hcov, hglue⟩, hm⟩ := h
  have hc : GraphClasper.tubeCores (fun x => F ∘ κ x) = F '' GraphClasper.tubeCores κ :=
    GraphClasper.tubeCores_comp κ F
  have himg : (fun y => e (φ (F.symm y))) '' (F '' GraphClasper.tubeCores κ)ᶜ =
      e '' (φ '' (GraphClasper.tubeCores κ)ᶜ) := by
    rw [← image_compl_eq F.bijective, image_image, image_image]
    simp
  refine ⟨⟨fun x => ⟨F.continuous.comp_continuousOn (hκ.1 x).1, F.isOpenMap.comp (hκ.1 x).2⟩,
      fun x x' q hq q' hq' => F.injective.eq_iff.trans (hκ.2 x x' q hq q' hq')⟩,
    fun z => ?_, fun y => e (φ (F.symm y)), fun x => e ∘ ν x,
    ⟨?_, ⟨fun x => ⟨e.continuous.comp_continuousOn (hν.1 x).1, e.isOpenMap.comp (hν.1 x).2⟩,
      fun x x' q hq q' hq' => e.injective.eq_iff.trans (hν.2 x x' q hq q' hq')⟩,
    fun x s => ?_, ?_, fun x t θ r hr => ?_⟩, fun z => ?_⟩
  · obtain ⟨w, hw, -⟩ := hn z
    rw [hc, hw, F.injective.mem_set_image]
    exact hoff w
  · rw [hc]
    exact e.isOpenEmbedding.comp <| hφ.comp (f := fun y : ↥(F '' GraphClasper.tubeCores κ)ᶜ =>
      (⟨F.symm y, fun hy => y.2 ⟨_, hy, F.apply_symm_apply y⟩⟩ :
        ↥(GraphClasper.tubeCores κ)ᶜ))
      (F.symm.subtype fun y => by simp [F.image_eq_preimage_symm]).isOpenEmbedding
  · rw [hc, himg]
    exact fun hx => hcore x s (e.injective.mem_set_image.1 hx)
  · rw [hc, himg, show (⋃ x, (e ∘ ν x) '' (univ ×ˢ ball (0 : ℂ) 1)) =
      e '' ⋃ x, ν x '' (univ ×ˢ ball (0 : ℂ) 1) by simp only [image_iUnion, image_comp],
      ← image_union, hcov, image_univ, e.surjective.range_eq]
  · simp only [Function.comp_apply, F.symm_apply_apply]
    exact congrArg e (hglue x t θ r hr)
  · obtain ⟨w, hw, hw'⟩ := hn z
    show e (φ (F.symm (n z))) = n' z
    rw [hw, hw', F.symm_apply_apply, hm w]

variable {W : Type} [TopologicalSpace W] [ChartedSpace Space W] [IsManifold (𝓡 3) 1 W]
  {o : Manifold.Orientation (𝓡 3) W} {U : Set W} {κ : Bool × Fin 3 → ℝ × ℂ → W}

/-- The solid tori of a Y-graph lie in its set. -/
theorem IsYGraphTubes.mem (h : IsYGraphTubes o U κ) (c : Bool × Fin 3) {q : ℝ × ℂ}
    (hq : q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) : κ c q ∈ U := by
  obtain ⟨G, σ, -, hκ⟩ := h
  have := hκ.apply_mem (σ.symm c) q.1 (mem_closedBall_zero_iff.1 hq.2)
  rwa [σ.apply_symm_apply] at this

/-- The set of a Y-graph has a point. -/
theorem IsYGraphTubes.nonempty (h : IsYGraphTubes o U κ) : U.Nonempty :=
  ⟨_, h.mem (false, 0) (q := (0, 0)) ⟨trivial, mem_closedBall_self zero_le_one⟩⟩

/-- The solid tori of disjoint Y-graphs are framed solid tori. -/
theorem isFramedTubes_of_isYGraphTubes [T2Space W] {β : Type} [Finite β] {U : β → Set W}
    {κ : β × (Bool × Fin 3) → ℝ × ℂ → W} (h : ∀ a, IsYGraphTubes o (U a) fun c => κ (a, c))
    (hd : Pairwise fun a b => Disjoint (U a) (U b)) : IsFramedTubes o κ := by
  choose G σ hG hκ using h
  obtain ⟨_, hc, hor, hinj⟩ := isFramedTubes_sigma (κ := fun a x => κ (a, σ a x)) hκ hd
  let e := (Equiv.sigmaCongrRight σ).trans (Equiv.sigmaEquivProd β (Bool × Fin 3))
  refine ⟨Finite.of_equiv _ e, e.forall_congr_right.1 hc, e.forall_congr_right.1 hor, ?_⟩
  refine e.forall_congr_right.1 fun x => e.forall_congr_right.1 fun x' q hq q' hq' => ?_
  exact (hinj x x' q hq q' hq').trans (and_congr_left' e.apply_eq_iff_eq.symm)

variable {g h f k : ℕ}

/-- **The part above a lower cobordism**: if `J` embeds `N` at the bottom of `X₀` and carries a
compact part `K` of its inside, where the last graph of a family lies, to that graph, and the other
graphs lie off the image, then there is a cobordism above, embedded with the other graphs in an
open part of the piece, such that surgeries on `X₀` are composites of surgeries on it with `N` or
`N₁`.  Its bottom goes back to the top of `N` through the image of a collar off `K`. -/
theorem exists_upperCut {X₀ : Cobordism g f} (Q : X₀.InteriorPiece)
    {U : Fin (k + 1) → Set Q.space.carrier}
    {κ : Fin (k + 1) × (Bool × Fin 3) → ℝ × ℂ → Q.space.carrier}
    (hY : haveI : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
      ∀ a, IsYGraphTubes Q.space.orientation (U a) fun c => κ (a, c))
    (hd : Pairwise fun a b => Disjoint (U a) (U b))
    (N N₁ : Cobordism h f) {τ : Bool × Fin 3 → ℝ × ℂ → N.carrier}
    (hN₁ : IsSurgeryRelBoundary τ N.param N₁.param)
    (J : C(N.carrier, X₀.carrier)) (hJ : IsEmbedding J)
    (hb : ∀ x, J (N.bottom x) = X₀.bottom x)
    (hs : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → X₀.side p = J (N.side q))
    (hi : ∀ a, J a ∈ range X₀.param → a ∈ range N.bottom ∪ range N.side)
    {K : Set N.carrier} (hK : IsCompact K) (hKi : K ⊆ manifoldInterior 3 N.carrier)
    (hτ : ∀ c, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      τ c q ∈ K ∧ J (τ c q) = Q.map (κ (Fin.last k, c) q))
    (hoff : ∀ a : Fin k, Disjoint (Q.map '' U a.castSucc) (range J)) :
    ∃ (M' : Cobordism g h) (O : Opens Q.space.carrier) (φ : O → M'.carrier)
      (hφ : IsOrientedPiece (Q.space.orientation.restrictOpens O) M'.orientation φ)
      (i' : C(M'.carrier, X₀.carrier)),
      IsEmbedding i' ∧ (∀ w : O, i' (φ w) = Q.map w) ∧
      (∀ a : Fin k, U a.castSucc ⊆ (O : Set Q.space.carrier)) ∧
      (∀ a ∈ K, J a ∉ range i') ∧ (∀ x, i' (M'.top x) = X₀.top x) ∧
      (∃ H : C(standardSurface h × Icc (-1 : ℝ) 1, N.carrier),
        (∀ x, i' (M'.bottom x) = J (H (x, ⟨-1, by norm_num⟩))) ∧
        (∀ x, H (x, ⟨1, by norm_num⟩) = N.top x) ∧ ∀ u, H u ∉ K) ∧
      ∀ (κ' : Fin k × (Bool × Fin 3) → ℝ × ℂ → O),
        (∀ a c, ∀ t ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
          (κ' (a, c) t : Q.space.carrier) = κ (a.castSucc, c) t) →
        ∀ (p : Finset (Fin (k + 1))) (S : Cobordism g f),
          X₀.IsSurgeryAlong Q (fun x : p × (Bool × Fin 3) => κ (x.1, x.2)) S →
          ∀ R : Cobordism g h,
            M'.IsSurgeryAlong ⟨⟨O, Q.space.orientation.restrictOpens O⟩, φ, hφ⟩
              (fun x : (Finset.univ.filter fun i => i.castSucc ∈ p : Finset (Fin k)) ×
                (Bool × Fin 3) => κ' (x.1, x.2)) R →
            (Quot.mk _ S : CobordismClass g f) = CobordismClass.comp (Quot.mk _ R)
              (if Fin.last k ∈ p then Quot.mk _ N₁ else Quot.mk _ N) := by
  classical
  obtain ⟨M', X, i, j, F, hie, hje, hcov, hm, ht, hbo, hu, hdn, hR, hFo, hFK, hFJ, hFt, H, hH, hH',
    hHK⟩ := Cobordism.exists_isComposite_of_embedding_collar X₀ N J hJ hb hs hi hK hKi
  have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hM' := M'.isTopologicalManifold
  have hX := X.isTopologicalManifold
  have hX₀ := X₀.isTopologicalManifold
  have := hM'.t2Space
  have := hX.t2Space
  have := hX₀.t2Space
  have := N.compactSpace
  have hIM := hM'.isOpen_manifoldInterior
  obtain ⟨hiO, hio⟩ := Cobordism.preservesOn_upper hie hcov hm ht
  have hψo : IsOpenEmbedding ((manifoldInterior 3 M'.carrier).domRestrict (F ∘ i)) :=
    F.isOpenEmbedding.comp hiO
  have := M'.connectedSpace
  have hFe : IsOpenEmbedding ((univ : Set X.carrier).domRestrict F) :=
    F.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨hCo, hφo, hφp⟩ := preservesOn_inverse hM' hX₀ hIM hψo
    ((preservesOn_iff hM' hX₀ hIM hψo).2 fun x hx hxi =>
      ((preservesOn_iff hM' hX hIM hiO).1 hio x hx hxi).comp
        ((preservesOn_iff hX hX₀ isOpen_univ hFe).1 hFo _ trivial
          ((mem_manifoldInterior_iff_of_embedding hIM hiO hx).2 hxi)))
    (φ := Function.invFun (F ∘ i))
    fun x _ => Function.leftInverse_invFun (F.injective.comp hie.injective) x
  set φ := Function.invFun (F ∘ i)
  set D := F ∘ i '' manifoldInterior 3 M'.carrier with hD
  let O : Opens Q.space.carrier := ⟨Q.map ⁻¹' D, hCo.preimage Q.isOrientedPiece.1.continuous⟩
  have hOD : ∀ w ∈ O, Q.map w ∈ D := fun w hw => hw
  let Q' : M'.InteriorPiece :=
    { space := { carrier := O, orientation := Q.space.orientation.restrictOpens O }
      map := fun w => φ (Q.map (w : Q.space.carrier))
      isOrientedPiece := Q.isOrientedPiece.push hX₀ hM' hCo hφo hφp hOD }
  have hUO : ∀ a : Fin k, U a.castSucc ⊆ (O : Set Q.space.carrier) := fun a w hw => by
    have hw' : Q.map w ∉ range J := disjoint_left.1 (hoff a) ⟨w, hw, rfl⟩
    rcases hcov.symm.subset (mem_univ (F.symm (Q.map w))) with ⟨x, hx⟩ | ⟨y, hy⟩
    · refine ⟨x, ?_, ?_⟩
      · have hjc : IsClosed (range j) := (isCompact_range j.continuous).isClosed
        have hA : IsOpen (i ⁻¹' range j)ᶜ := (hjc.preimage i.continuous).isOpen_compl
        have hAe : IsOpenEmbedding ((i ⁻¹' range j)ᶜ.domRestrict (F ∘ i)) := by
          refine F.isOpenEmbedding.comp (f := (i ⁻¹' range j)ᶜ.domRestrict i)
            ⟨hie.comp IsEmbedding.subtypeVal, ?_⟩
          rw [Set.range_domRestrict]
          exact isOpen_image_of_disjoint_range hie hjc hcov hA
            (disjoint_left.2 fun p ⟨z, hz, e⟩ hp => hz (e ▸ hp : i z ∈ range j))
        have hxA : x ∈ (i ⁻¹' range j)ᶜ := fun ⟨y, hy⟩ => hw'
          (hFJ ⟨y, by simp [hy, hx]⟩)
        have hint : (F ∘ i) x ∈ manifoldInterior 3 X₀.carrier := by
          rw [show (F ∘ i) x = Q.map w by simp [hx]]
          exact Q.map_mem_interior w
        intro _
        exact (mem_manifoldInterior_iff_of_embedding hA hAe hxA).1 hint
      · simp [hx]
    · exact absurd (hFJ ⟨y, by simp [hy]⟩) hw'
  refine ⟨M', O, Q'.map, Q'.isOrientedPiece,
    (F : C(X.carrier, X₀.carrier)).comp i, F.isEmbedding.comp hie, fun w => ?_, hUO, fun a ha => ?_,
    fun x => (congrArg F (ht x)).symm.trans (hFt x), ⟨H, fun x => ?_, hH', hHK⟩,
    fun κ' hκ p S hSs R hRs => ?_⟩
  · obtain ⟨x, -, hx⟩ := w.2
    exact Function.invFun_eq (f := F ∘ i) ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have e : i x = j a := F.injective (hx.trans (hFK a ha).symm)
    obtain ⟨y, -, rfl⟩ := (hm _ _).1 e
    exact hKi ha (N.param_mem_boundary _)
  · exact (congrArg F ((hm _ _).2 ⟨x, rfl, rfl⟩)).trans (hH x)
  -- both are surgeries of `X` along the pulled back family
  obtain ⟨S', e, hS', hSp⟩ := hR S
  have hQX : IsOpenEmbedding ((manifoldInterior 3 X₀.carrier).domRestrict F.symm) :=
    F.symm.isOpenEmbedding.comp hX₀.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hFs : X₀.orientation.PreservesOn X.orientation F.symm
      (manifoldInterior 3 X₀.carrier) := by
    obtain ⟨ho, he, h⟩ := preservesOn_inverse hX hX₀ isOpen_univ hFe hFo (φ := F.symm)
      fun x _ => F.symm_apply_apply x
    exact (preservesOn_iff hX₀ hX hX₀.isOpen_manifoldInterior hQX).2 fun x _ hx =>
      (preservesOn_iff hX₀ hX ho he).1 h x
        (by rw [image_univ, F.surjective.range_eq]; trivial) hx
  let QX : X.InteriorPiece := Q.comp hQX hFs
  have h1 : X.IsSurgeryAlong QX (fun x : p × (Bool × Fin 3) => κ (x.1, x.2)) S' := by
    refine IsSurgeryRelBoundary.transport hSs F.symm e.symm fun z => ?_
    obtain ⟨w, hw, hw'⟩ := hSp z
    exact ⟨w, (F.symm_apply_eq.2 hw.symm).symm, (e.symm_apply_eq.2 hw'.symm).symm⟩
  have hq : ∀ {a : Fin k} {c : Bool × Fin 3} {t : ℝ × ℂ},
      t ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 →
      i (Q'.map (κ' (a, c) t)) = F.symm (Q.map (κ (a.castSucc, c) t)) := fun {a c t} ht' => by
    have hO : κ (a.castSucc, c) t ∈ O :=
      hUO a ((hY a.castSucc).mem c (prod_mono Subset.rfl ball_subset_closedBall ht'))
    obtain ⟨x, -, hx⟩ := id (show Q.map (κ (a.castSucc, c) t) ∈ D from hO)
    show i (φ (Q.map (κ' (a, c) t : Q.space.carrier))) = _
    rw [hκ a c t ht', eq_comm, F.symm_apply_eq]
    exact (Function.invFun_eq (f := F ∘ i) ⟨x, hx⟩).symm
  have hoffA : ∀ x : (Finset.univ.filter fun i : Fin k => i.castSucc ∈ p : Finset (Fin k)) ×
      (Bool × Fin 3), ∀ t ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      (Q'.map ∘ κ' (x.1, x.2)) t ∉ range M'.param := fun x t _ => Q'.map_notMem_range _
  obtain ⟨hp, hp'⟩ := exists_renumbering p (Bool × Fin 3)
  have hfr : IsFramedTubes QX.space.orientation fun x : p × (Bool × Fin 3) => κ (x.1, x.2) :=
    isFramedTubes_of_isYGraphTubes (fun a => hY a.1) fun a b hab => hd fun e => hab (Subtype.ext e)
  have fin : ∀ (L : Cobordism h f) (P : Cobordism g f),
      Cobordism.IsComposite R L P →
      X.IsSurgeryAlong QX (fun x : p × (Bool × Fin 3) => κ (x.1, x.2)) P →
      (Quot.mk _ S : CobordismClass g f) = CobordismClass.comp (Quot.mk _ R)
        (Quot.mk _ L) := fun L P hP h2 => by
    rw [← Quot.sound hS', Quot.sound (h1.equivalent_of_isFramedTubes hfr h2)]
    exact (CobordismClass.comp_mk hP).symm
  by_cases hl : Fin.last k ∈ p
  · obtain ⟨u, hu'⟩ := hp' hl
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite R N₁
    refine Eq.trans ?_ (congrArg (CobordismClass.comp _) (if_pos hl).symm)
    refine fin _ P hP (((Cobordism.isSurgeryRelBoundary_composite hie hje hcov hm ht hbo hu hdn hP
      hRs hN₁ hoffA fun c t ht' hm' => ?_).reindex u).congr fun x t ht' => ?_)
    · exact hKi (hτ c t (prod_mono Subset.rfl ball_subset_closedBall ht')).1
        (N.range_param.subset hm')
    · show F.symm (Q.map (κ ((x.1 : Fin (k + 1)), x.2) t)) = _
      rw [show κ ((x.1 : Fin (k + 1)), x.2) = κ _ from congrArg κ (hu' x).symm]
      rcases u x with y | c
      · exact (hq ht').symm
      · obtain ⟨hcK, hcJ⟩ := hτ c t (prod_mono Subset.rfl ball_subset_closedBall ht')
        show F.symm (Q.map (κ (Fin.last k, c) t)) = j (τ c t)
        rw [F.symm_apply_eq, hFK _ hcK, hcJ]
  · obtain ⟨u, hu'⟩ := hp hl
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite R N
    refine Eq.trans ?_ (congrArg (CobordismClass.comp _) (if_neg hl).symm)
    refine fin _ P hP (((Cobordism.isSurgeryRelBoundary_composite hie hje hcov hm ht hbo hu hdn hP
      hRs (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → N.carrier) _)
      hoffA fun y => y.elim).reindex u).congr fun x t ht' => ?_)
    show F.symm (Q.map (κ ((x.1 : Fin (k + 1)), x.2) t)) = _
    rw [show κ ((x.1 : Fin (k + 1)), x.2) = κ _ from congrArg κ (hu' x).symm]
    rcases u x with y | ⟨⟨⟩⟩
    exact (hq ht').symm


/-- **One Y-graph inside a lower cobordism**: if the last graph of a cube of Y-surgeries on `X₀`
is carried by the embedding `J` of a compact part `K` of the inside of `N`, where the surgery
gives `N₁`, and the other graphs lie off the image of `J`, the cube is the composite of a cube
with `N` or `N₁`. -/
theorem exists_isYGraphCube_comp {X₀ : Cobordism g f} (Q : X₀.InteriorPiece)
    {U : Fin (k + 1) → Set Q.space.carrier}
    {κ : Fin (k + 1) × (Bool × Fin 3) → ℝ × ℂ → Q.space.carrier}
    (hY : haveI : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
      ∀ a, IsYGraphTubes Q.space.orientation (U a) fun c => κ (a, c))
    (hd : Pairwise fun a b => Disjoint (U a) (U b))
    {C : Finset (Fin (k + 1)) → CobordismClass g f}
    (hC : ∀ p, ∃ R : Cobordism g f, Quot.mk _ R = C p ∧
      X₀.IsSurgeryAlong Q (fun x : p × (Bool × Fin 3) => κ (x.1, x.2)) R)
    (N N₁ : Cobordism h f) {τ : Bool × Fin 3 → ℝ × ℂ → N.carrier}
    (hN₁ : IsSurgeryRelBoundary τ N.param N₁.param)
    (J : C(N.carrier, X₀.carrier)) (hJ : IsEmbedding J)
    (hb : ∀ x, J (N.bottom x) = X₀.bottom x)
    (hs : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → X₀.side p = J (N.side q))
    (hi : ∀ a, J a ∈ range X₀.param → a ∈ range N.bottom ∪ range N.side)
    {K : Set N.carrier} (hK : IsCompact K) (hKi : K ⊆ manifoldInterior 3 N.carrier)
    (hτ : ∀ c, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      τ c q ∈ K ∧ J (τ c q) = Q.map (κ (Fin.last k, c) q))
    (hoff : ∀ a : Fin k, Disjoint (Q.map '' U a.castSucc) (range J)) :
    ∃ C' : Finset (Fin k) → CobordismClass g h, IsYGraphCube C' ∧
      ∀ p, C p = CobordismClass.comp (C' (Finset.univ.filter fun i => i.castSucc ∈ p))
        (if Fin.last k ∈ p then Quot.mk _ N₁ else Quot.mk _ N) := by
  classical
  obtain ⟨M', O, φ, hφ, -, -, -, hUO, -, -, -, hcut⟩ :=
    exists_upperCut Q hY hd N N₁ hN₁ J hJ hb hs hi hK hKi hτ hoff
  let Q' : M'.InteriorPiece := ⟨⟨O, Q.space.orientation.restrictOpens O⟩, φ, hφ⟩
  have := M'.isTopologicalManifold.t2Space
  have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  -- the other graphs in `M'`
  let κ' : Fin k × (Bool × Fin 3) → ℝ × ℂ → Q'.space.carrier := fun x =>
    haveI : Nonempty O := ⟨⟨_, hUO x.1 (hY x.1.castSucc).nonempty.some_mem⟩⟩
    opensLift O (κ (x.1.castSucc, x.2))
  have : IsManifold (𝓡 3) 1 Q'.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hY' : ∀ a, IsYGraphTubes Q'.space.orientation (Subtype.val ⁻¹' U a.castSucc)
      fun c => κ' (a, c) := fun a => by
    have : Nonempty O := ⟨⟨_, hUO a (hY a.castSucc).nonempty.some_mem⟩⟩
    exact (hY a.castSucc).restrictOpens (hUO a)
  have hd' : Pairwise fun a b : Fin k => Disjoint
      (Subtype.val ⁻¹' U a.castSucc : Set Q'.space.carrier) (Subtype.val ⁻¹' U b.castSucc) :=
    fun a b hab => (hd fun e => hab (Fin.castSucc_injective k e)).preimage _
  have hκ' : ∀ q : Finset (Fin k), IsFramedTubes Q'.space.orientation
      fun x : q × (Bool × Fin 3) => κ' (x.1, x.2) := fun q =>
    isFramedTubes_of_isYGraphTubes (fun a => hY' a.1) fun a b hab =>
      hd' fun e => hab (Subtype.ext e)
  choose R hRs using fun q => M'.exists_isSurgeryAlong Q' (hκ' q)
  have hR0 : (Quot.mk _ M' : CobordismClass g h) = Quot.mk _ (R ∅) := Quot.sound
    (Cobordism.IsSurgeryAlong.equivalent_of_isFramedTubes (hκ' ∅)
      (isSurgeryRelBoundary_self_of_isEmpty _ _) (hRs ∅))
  refine ⟨fun q => Quot.mk _ (R q),
    ⟨M', Q', _, κ', hR0, hY', hd', fun q => ⟨R q, rfl, hRs q⟩⟩, fun p => ?_⟩
  obtain ⟨S, hS, hSs⟩ := hC p
  rw [← hS]
  refine hcut κ' (fun a c t ht' => ?_) p S hSs _ (hRs _)
  have hO : κ (a.castSucc, c) t ∈ O :=
    hUO a ((hY a.castSucc).mem c (prod_mono Subset.rfl ball_subset_closedBall ht'))
  have : Nonempty O := ⟨⟨_, hO⟩⟩
  exact coe_opensLift (g := κ (a.castSucc, c)) hO

end FiniteTypeFoundations

end
