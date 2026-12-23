/-
Preimages of intervals under product coordinates give locally constant algebras.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.PreimageAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.SlabCoordinate
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.SlabInvertible
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.ContractibleBasis

/-!
# Local constancy of the algebras of preimages

Let `p` be a function on a surface with values in an interval `J` that is, over an open
subinterval, the projection of a product of a curve with an interval.  When an interval of `J`
grows to another one inside the subinterval, it grows by at most two steps on one side each, and
each step adds strips to the preimage.  So a symmetric monoidal functor with descent along discs
that inverts the embeddings of the plane in contractible surfaces gives an algebra on `J`: an
`E₁`-algebra for a product with the line, and an algebra on `[-1, 1]` for a collar-gluing.

## Main results

* `FactorizationHomology.Bridge.isAlgebra_preimage_of_productPart`
* `FactorizationHomology.Bridge.isE1Algebra_preimage_product`
* `FactorizationHomology.Bridge.isE1Algebra_preimage_collar`
* `FactorizationHomology.Bridge.isAlgebra_preimage_collarGluing`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

open Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
  {M : Surface.{u} s} {P : Opens M → Prop} {pts : Set M}
  (hdesc : HasDiscDescent (underlyingMap G hG.1) M P pts)
  (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
    IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom g)))))
  {Y : Type u} [TopologicalSpace Y] (hY : IsManifoldWithCorners 1 Y)
  {J : Set ℝ} {p : C(M, ℝ)} (hp : ∀ x, p x ∈ J)
  {θ : ℝ → ℝ} (hθ : Topology.IsOpenEmbedding θ) (hθJ : range θ ⊆ J)
  {k₀ : Y × ℝ → M} (hk₀ : Topology.IsOpenEmbedding k₀) (hpk₀ : ∀ z, p (k₀ z) = θ z.2)
  (hrange : p ⁻¹' range θ ⊆ range k₀)

/-- A set that is open in an interval containing the values has an open preimage. -/
private theorem isOpen_preimage_of_relative {S : Set ℝ} (hp : ∀ x, p x ∈ J)
    (hS : ∃ O, IsOpen O ∧ S = O ∩ J) : IsOpen (p ⁻¹' S) := by
  obtain ⟨O, hO, rfl⟩ := hS
  have he : p ⁻¹' (O ∩ J) = p ⁻¹' O := Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, hp x⟩
  exact he ▸ hO.preimage p.continuous

include hdesc hplane hY hθ hθJ hk₀ hpk₀ hrange in
/-- One step: the interval grows on one side. -/
private theorem isInvertibleEdge_map_step (hJ : J.OrdConnected) {A B : Set ℝ}
    (hAJ : ∃ O, IsOpen O ∧ A = O ∩ J) (hBJ : ∃ O, IsOpen O ∧ B = O ∩ J) (hA : A.OrdConnected)
    (hB : B.OrdConnected) (hne : A.Nonempty) (hAB : A ⊆ B) (hBA : B \ A ⊆ range θ)
    (hside : (∀ x ∈ B \ A, ∀ a ∈ A, a ≤ x) ∨ ∀ x ∈ B \ A, ∀ a ∈ A, x ≤ a)
    {U W : Opens M} (hU : (U : Set M) = p ⁻¹' A) (hW : (W : Set M) = p ⁻¹' B) (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom (M.homOfLE h))))) := by
  rcases (B \ A).eq_empty_or_nonempty with he | hstep
  · obtain rfl : U = W := SetLike.coe_injective
      (by rw [hU, hW, (hAB.antisymm (sdiff_eq_empty.1 he) : A = B)])
    rw [M.homOfLE_refl U]
    exact isInvertibleEdge_map_id G _
  obtain ⟨σ, hσ, hσr, hσB, hσA, hσC⟩ := IntervalOp.exists_stepCoordinate hJ hAJ hBJ hA hB hne hAB
    hθ.isOpen_range hθJ hBA hstep hside
  choose τ hτ using fun t => (hσr (mem_range_self t)).1
  have hτe : Topology.IsOpenEmbedding τ :=
    .of_comp τ hθ (by simpa only [Function.comp_def, hτ] using hσ)
  have := hY.1
  have := hY.regularSpace
  let k : Y × ℝ → M := fun z => k₀ (z.1, τ z.2)
  have hk : Topology.IsOpenEmbedding k :=
    hk₀.comp (Topology.IsOpenEmbedding.id.prodMap hτe)
  have hpk : ∀ z, p (k z) = σ z.2 := fun z => (hpk₀ _).trans (hτ _)
  have hpre : ∀ x t, p x = σ t → ∃ y, k (y, t) = x := fun x t hx => by
    obtain ⟨⟨y, r⟩, rfl⟩ := hrange ⟨τ t, (hτ t).trans hx.symm⟩
    rw [hpk₀] at hx
    obtain rfl : r = τ t := hθ.injective (hx.trans (hτ t).symm)
    exact ⟨y, rfl⟩
  refine isInvertibleEdge_map_of_slab hG hdesc hplane (k := k) hk h ?_ ?_ ?_ ?_
    fun y O hO hy => hY.exists_isIntervalLike y hO hy
  · rintro _ ⟨z, rfl⟩
    rw [hW, mem_preimage, hpk]
    exact (hσr (mem_range_self _)).2
  · intro x hx
    rw [hW] at hx
    rw [hU]
    rcases hσB hx with h' | ⟨t, ht⟩
    · exact Or.inl h'
    · exact Or.inr ⟨_, (hpre x t ht.symm).choose_spec⟩
  · ext z
    rw [hU, mem_preimage, mem_preimage, hpk]
    exact ⟨fun hz => ⟨mem_univ _, hσA.le hz⟩, fun hz => hσA.ge hz.2⟩
  · intro K hK v hv
    obtain ⟨C, hC, hCB⟩ := hσC v hv
    refine ⟨closure (k₀ '' (K ×ˢ univ)) ∩ p ⁻¹' C,
      isClosed_closure.inter (hC.preimage p.continuous), Subset.antisymm ?_ ?_⟩
    · rintro x ⟨⟨hxK, hxC⟩, hxW⟩
      rw [hW] at hxW
      obtain ⟨t, ht, htx⟩ := hCB.le ⟨hxC, hxW⟩
      obtain ⟨y, rfl⟩ := hpre x t htx.symm
      have hyK : ((y, τ t) : Y × ℝ) ∈ closure (K ×ˢ (univ : Set ℝ)) := by
        rw [hk₀.isEmbedding.closure_eq_preimage_closure_image]
        exact hxK
      rw [(hK.prod isClosed_univ).closure_eq] at hyK
      exact ⟨(y, t), ⟨hyK.1, ht⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : σ z.2 ∈ C ∩ B := hCB.ge ⟨z.2, hz.2, rfl⟩
      refine ⟨⟨subset_closure ⟨(z.1, τ z.2), ⟨hz.1, mem_univ _⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [mem_preimage, hpk]
        exact hz'.1
      · rw [hW, mem_preimage, hpk]
        exact hz'.2

include hdesc hplane hY hθ hθJ hk₀ hpk₀ hrange in
/-- A symmetric monoidal functor with descent along discs that inverts planes in contractible
surfaces gives an algebra on `J` by the preimages under a function that is a product projection
over an open part of `J` that holds every point other than end points. -/
theorem isAlgebra_preimage_of_productPart (hJ : J.OrdConnected)
    (hends : ∀ x ∈ J, x ∉ range θ → IsLeast J x ∨ IsGreatest J x) :
    IntervalOp.IsAlgebra J q ((Mfld2Op.preimage M J p hp).1.1 ≫ G) := by
  refine isAlgebra_preimage_of_forall_isBasic hG M J p hp fun I I' hI hI' hle hend => ?_
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hΩ : I' \ I ⊆ range θ := fun x hx => by
    by_contra hn
    exact hx.2 (hend x hx.1 (hends x (hI'.1 hx.1) hn))
  obtain ⟨O, hO, hIO⟩ := hI.2.2.2.1
  obtain ⟨O', hO', hIO'⟩ := hI'.2.2.2.1
  let L : Set ℝ := {x | ∃ y ∈ I, x ≤ y}
  let I₁ := I' ∩ L
  have hII₁ : I ⊆ I₁ := fun x hx => ⟨hle hx, x, hx, le_rfl⟩
  have hI₁ : ∃ O, IsOpen O ∧ I₁ = O ∩ J := by
    refine ⟨O' ∩ (O ∪ ⋃ y ∈ I, Iio y),
      hO'.inter (hO.union (isOpen_biUnion fun _ _ => isOpen_Iio)), Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx', y, hy, hxy⟩
      refine ⟨⟨(hIO'.le hx').1, ?_⟩, hI'.1 hx'⟩
      rcases eq_or_lt_of_le hxy with rfl | h
      · exact Or.inl (hIO.le hy).1
      · exact Or.inr (mem_biUnion hy h)
    · rintro x ⟨⟨hxO', hxL⟩, hxJ⟩
      refine ⟨hIO'.ge ⟨hxO', hxJ⟩, ?_⟩
      rcases hxL with h | h
      · exact ⟨x, hIO.ge ⟨h, hxJ⟩, le_rfl⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 h
        exact ⟨y, hy, (show x < y from hxy).le⟩
  have hL : L.OrdConnected := ⟨fun _ _ b hb x hx =>
    let ⟨y, hy, hby⟩ := hb
    ⟨y, hy, hx.2.trans hby⟩⟩
  let W₁ : Opens M := ⟨p ⁻¹' I₁, isOpen_preimage_of_relative hp hI₁⟩
  have h₁ : M.preimageOpens p hp ⟨I, hI.isDiscLike⟩ ≤ W₁ := fun _ hx => hII₁ hx
  have h₂ : W₁ ≤ M.preimageOpens p hp ⟨I', hI'.isDiscLike⟩ :=
    fun _ hx => inter_subset_left hx
  rw [← M.homOfLE_comp h₁ h₂]
  refine (isInvertibleEdge_map_comp_iff G _ _ ?_).2 ?_
  · exact isInvertibleEdge_map_step hG hdesc hplane hY hθ hθJ hk₀ hpk₀ hrange (B := I₁) hJ
      ⟨O, hO, hIO⟩ hI₁ hI.2.2.1 (hI'.2.2.1.inter hL) hI.2.1 hII₁
      (fun x hx => hΩ ⟨hx.1.1, hx.2⟩)
      (Or.inr fun x hx a ha => by
        obtain ⟨⟨-, y, hy, hxy⟩, hxI⟩ := hx
        by_contra hn
        exact hxI (hI.2.2.1.out ha hy ⟨(not_le.1 hn).le, hxy⟩)) rfl rfl h₁
  · exact isInvertibleEdge_map_step hG hdesc hplane hY hθ hθJ hk₀ hpk₀ hrange (A := I₁) hJ
      hI₁ ⟨O', hO', hIO'⟩ (hI'.2.2.1.inter hL) hI'.2.2.1 (hI.2.1.mono hII₁) inter_subset_left
      (fun x hx => hΩ ⟨hx.1, fun h => hx.2 (hII₁ h)⟩)
      (Or.inl fun x hx a ha => by
        obtain ⟨-, y, hy, hay⟩ := ha
        by_contra hn
        exact hx.2 ⟨hx.1, y, hy, (not_le.1 hn).le.trans hay⟩) rfl rfl h₂

omit hdesc in
include hplane hY in
/-- The preimages of intervals under the projection of a product of a curve with the line give an
`E₁`-algebra. -/
theorem isE1Algebra_preimage_product (hdesc : HasDiscDescent (underlyingMap G hG.1) M P pts)
    (h : M ≃ₜ Y × ℝ) :
    IsE1Algebra q ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
      (fun _ => Set.mem_univ _)).1.1 ≫ G) :=
  isAlgebra_preimage_of_productPart hG hdesc hplane hY
    (p := ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
    (fun _ => mem_univ _) (θ := id) Topology.IsOpenEmbedding.id (subset_univ _)
    h.symm.isOpenEmbedding (fun z => congrArg Prod.snd (h.apply_symm_apply z))
    (fun x _ => h.symm.surjective x) ordConnected_univ fun x _ hx => absurd ⟨x, rfl⟩ hx

omit hq in
/-- The curve of a trivialised collar is a curve with end points. -/
theorem isManifoldWithCorners_of_isCollarTrivialization {f : C(M, ℝ)} (hf : M.IsCollarGluing f)
    {g : M.collar hf ≃ₜ Y × ℝ} (hg : M.IsCollarTrivialization f g) :
    IsManifoldWithCorners 1 Y := by
  obtain ⟨ψ, hψ⟩ := hg
  replace hψ : ∀ x : M.collar hf, f x.1 = ψ (g x).2 := hψ
  let c := ψ.symm ⟨0, by norm_num, by norm_num⟩
  have hmem : ∀ y, f (g.symm (y, c)).1 = 0 := fun y => by
    rw [hψ, g.apply_symm_apply, ψ.apply_symm_apply]
  let e : f ⁻¹' {(0 : ℝ)} ≃ₜ Y :=
    { toFun := fun x => (g ⟨x.1, (show f x.1 ∈ Ioo (-1 : ℝ) 1 by
        rw [show f x.1 = 0 from x.2]; norm_num)⟩).1
      invFun := fun y => ⟨(g.symm (y, c)).1, hmem y⟩
      left_inv := fun x => by
        have hx : f x.1 ∈ Ioo (-1 : ℝ) 1 := by rw [show f x.1 = 0 from x.2]; norm_num
        have hc : (g ⟨x.1, hx⟩).2 = c := by
          refine ψ.injective (Subtype.ext ((hψ ⟨x.1, hx⟩).symm.trans ?_))
          rw [ψ.apply_symm_apply]
          exact x.2
        refine Subtype.ext ?_
        show (g.symm ((g ⟨x.1, hx⟩).1, c)).1 = x.1
        rw [← hc]
        exact congrArg Subtype.val (g.symm_apply_apply _)
      right_inv := fun y => congrArg Prod.fst (g.apply_symm_apply (y, c))
      continuous_toFun := continuous_fst.comp (g.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := (continuous_subtype_val.comp (g.symm.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _ }
  obtain ⟨h₁, h₂, h₃⟩ := hf.2.1
  refine ⟨e.t2Space, e.paracompactSpace_iff.1 h₂, fun y => ?_⟩
  obtain ⟨a, b, d, hab, hd⟩ := h₃ (e.symm y)
  exact ⟨a, b, e.symm.toOpenPartialHomeomorph.trans d, hab, by simpa using hd⟩

omit hdesc in
include hplane in
/-- The trivialisation of a collar gives the collar an `E₁`-algebra. -/
theorem isE1Algebra_preimage_collar {f : C(M, ℝ)} (hf : M.IsCollarGluing f)
    {g : M.collar hf ≃ₜ Y × ℝ} (hg : M.IsCollarTrivialization f g)
    {P' : Opens (M.collar hf) → Prop} {pts' : Set (M.collar hf)}
    (hdesc : HasDiscDescent (underlyingMap G hG.1) (M.collar hf) P' pts') :
    IsE1Algebra q ((Mfld2Op.preimage (M.collar hf) Set.univ
      (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ))) (fun _ => Set.mem_univ _)).1.1 ≫ G) :=
  isE1Algebra_preimage_product hG hplane
    (isManifoldWithCorners_of_isCollarTrivialization hf hg) hdesc g

omit hdesc in
include hplane in
/-- At a trivialised collar-gluing the preimages of the disc-like subsets give an algebra on
`[-1, 1]`. -/
theorem isAlgebra_preimage_collarGluing (hdesc : HasDiscDescent (underlyingMap G hG.1) M P pts)
    {f : C(M, ℝ)} (hf : M.IsCollarGluing f) {g : M.collar hf ≃ₜ Y × ℝ}
    (hg : M.IsCollarTrivialization f g) :
    IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q
      ((Mfld2Op.preimage M (Icc (-1) 1) f hf.1).1.1 ≫ G) := by
  have hY := isManifoldWithCorners_of_isCollarTrivialization hf hg
  obtain ⟨ψ, hψ⟩ := hg
  replace hψ : ∀ x : M.collar hf, f x.1 = ψ (g x).2 := hψ
  have hθ : range (fun t => (ψ t : ℝ)) = Ioo (-1 : ℝ) 1 := by
    rw [show (fun t => (ψ t : ℝ)) = Subtype.val ∘ ψ from rfl, ψ.surjective.range_comp,
      Subtype.range_coe]
  refine isAlgebra_preimage_of_productPart hG hdesc hplane hY hf.1 (θ := fun t => (ψ t : ℝ))
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorph.isOpenEmbedding)
    (hθ.trans_subset Ioo_subset_Icc_self) (k₀ := fun z => (g.symm z).1)
    ((isOpen_Ioo.preimage f.continuous).isOpenEmbedding_subtypeVal.comp g.symm.isOpenEmbedding)
    (fun z => ?_) (fun x hx => ?_) ordConnected_Icc fun x hx hn => ?_
  · rw [hψ, g.apply_symm_apply]
  · rw [hθ] at hx
    exact ⟨g ⟨x, hx⟩, congrArg Subtype.val (g.symm_apply_apply _)⟩
  · rw [hθ, mem_Ioo, not_and_or, not_lt, not_lt] at hn
    rcases hn with h | h
    · exact Or.inl ⟨hx, fun y hy => h.trans hy.1⟩
    · exact Or.inr ⟨hx, fun y hy => hy.2.trans h⟩

end FactorizationHomology.Bridge

end
