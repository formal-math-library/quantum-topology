import Canon.AlgebraicTopology.HQFT.Skeleton.Theory
import Canon.Lemmas.ComplementaryLemmas.HQFT.CircleSplitting
import Canon.Lemmas.ComplementaryLemmas.HQFT.SkeletonAmplitude
import Canon.Lemmas.DefectTQFT.HQFT.TrivialTheory
import Canon.Lemmas.HQFT.Cover.Double

noncomputable section

universe u v w

open HQFT Set
open scoped TensorProduct

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  {X : Type v} [TopologicalSpace X] {x : X}

namespace HQFT.SkeletonHQFT

variable [DecidableEq π] {h : IsBiangularAlgebra 𝒜}

/-- For `M = ∅` the inclusion `Â(M) → A(M, s)` is onto: `Â(∅) = K = A(∅)`.
Catalogue: qt-con-the-1-1-dimensional-hqft-built-from-a-biangular-algebra-via-sanity-1. -/
theorem stateMap_surjective_of_isEmpty (H : SkeletonHQFT h X x) (M : XManifold.{u} X x 1)
    (s : M.Splitting) (hM : IsEmpty M.M) : Function.Surjective (H.stateMap M s) := by
  have : IsEmpty s.SplitPoint := ⟨fun p => hM.elim p.1.1⟩
  intro y
  refine ⟨(H.unitIso M hM).symm (PiTensorProduct.isEmptyEquiv s.SplitPoint y), ?_⟩
  rw [H.stateMap_empty M s hM, LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ ((PiTensorProduct.isEmptyEquiv s.SplitPoint).symm_apply_apply y)
  exact congrArg (fun F : (∀ p : s.SplitPoint,
      𝒜 (H.fundamentalGroupEquiv.toMonoidHom (s.label p.1 p.2))) =>
    PiTensorProduct.isEmptyEquiv s.SplitPoint y • PiTensorProduct.tprod K F)
    (Subsingleton.elim _ (isEmptyElim : ∀ p : s.SplitPoint,
      𝒜 (H.fundamentalGroupEquiv.toMonoidHom (s.label p.1 p.2))))

/-- `τ̂(W)` is determined by any skeleton amplitude `⟨g⟩`: vectors of `Â(M₀)` with the same image
under `⟨g⟩` have the same image under `τ̂(W)`.
Catalogue: qt-con-the-1-1-dimensional-hqft-built-from-a-biangular-algebra-via-sanity-2. -/
theorem τ_eq_of_amplitude_eq (H : SkeletonHQFT h X x) (W : XSurface.{u} X x)
    (s₀ : W.xBase₀.Splitting) (s₁ : W.xBase₁.Splitting) {k₀ m k₁ : ℕ}
    (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁) (v v' : H.space W.xBase₀)
    (hv : P.amplitude h H.fundamentalGroupEquiv.toMonoidHom (H.stateMap _ s₀ v) =
      P.amplitude h H.fundamentalGroupEquiv.toMonoidHom (H.stateMap _ s₀ v')) :
    H.τ W v = H.τ W v' := by
  apply H.stateMap_injective _ s₁
  have e1 := LinearMap.congr_fun (H.stateMap_τ W s₀ s₁ k₀ m k₁ P) v
  have e2 := LinearMap.congr_fun (H.stateMap_τ W s₀ s₁ k₀ m k₁ P) v'
  simp only [LinearMap.comp_apply] at e1 e2
  rw [e1, e2, hv]

end HQFT.SkeletonHQFT

namespace ComplementaryLemmas.SkeletonTheory

variable {M N P : XManifold.{u} X x 1} {D : M.DisjointUnion N P} {sM : M.Splitting}
  {sN : N.Splitting} {sP : P.Splitting} {e : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint}

/-- The split points of a curve are different points. -/
theorem splitPoint_injective (s : M.Splitting) :
    Function.Injective fun p : s.SplitPoint => s.point p.1 p.2 := by
  have hm : ∀ (b : M.basepoints) i, s.point b i ∈ connectedComponent (b : M.M) := fun b i => by
    obtain ⟨ℓ, t, -, hr, -, -, ht, -⟩ := s.isSplit b
    exact hr.le ⟨t i, (ht i).2.2⟩
  rintro ⟨b, i⟩ ⟨c, j⟩ (h : s.point b i = s.point c j)
  obtain rfl : b = c := Subtype.ext ((M.existsUnique_basepoint (s.point b i)).unique
    ⟨b.2, connectedComponent_eq (hm b i) ▸ mem_connectedComponent⟩
    ⟨c.2, h ▸ connectedComponent_eq (hm c j) ▸ mem_connectedComponent⟩)
  obtain ⟨ℓ, t, hi, -, -, hm, ht, -⟩ := s.isSplit b
  obtain rfl : i = j := hm.injective (hi (ht i).2.1 (ht j).2.1
    ((ht i).2.2.trans (h.trans (ht j).2.2.symm)))
  rfl

/-- The split points of a disjoint union are matched with those of its pieces in one way only. -/
theorem isSplitUnion_unique {e' : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint}
    (h : IsSplitUnion D sM sN sP e) (h' : IsSplitUnion D sM sN sP e') : e = e' := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun p => splitPoint_injective sP ?_)
  rcases p with p | p
  · exact (h.point_inl p).trans (h'.point_inl p).symm
  · exact (h.point_inr p).trans (h'.point_inr p).symm

/-- Splittings of the two pieces of a disjoint union give a splitting of the union. -/
theorem exists_isSplitUnion (D : M.DisjointUnion N P) (sM : M.Splitting) (sN : N.Splitting) :
    ∃ (sP : P.Splitting) (e : sP.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint),
      IsSplitUnion D sM sN sP e :=
  ⟨SplittingUnion.union D sM sN, SplittingUnion.splitPointEquiv D sM sN,
    { point_inl := fun p =>
        congrArg Prod.fst (SplittingUnion.splitPointEquiv_symm D sM sN (.inl p))
      point_inr := fun p =>
        congrArg Prod.fst (SplittingUnion.splitPointEquiv_symm D sM sN (.inr p))
      label_inl := fun p =>
        congrArg Prod.snd (SplittingUnion.splitPointEquiv_symm D sM sN (.inl p))
      label_inr := fun p =>
        congrArg Prod.snd (SplittingUnion.splitPointEquiv_symm D sM sN (.inr p)) }⟩

/-- The module of a disjoint union sorts the factors of a pure tensor. -/
theorem skeletonSplit_tprod (he : IsSplitUnion D sM sN sP e) (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (v : ∀ p : sP.SplitPoint, 𝒜 (φ (sP.label p.1 p.2)))
    (vM : ∀ p : sM.SplitPoint, 𝒜 (φ (sM.label p.1 p.2)))
    (vN : ∀ p : sN.SplitPoint, 𝒜 (φ (sN.label p.1 p.2)))
    (hM : ∀ p, (vM p : L) = v (e.symm (.inl p))) (hN : ∀ p, (vN p : L) = v (e.symm (.inr p))) :
    skeletonSplit he 𝒜 φ (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K vM ⊗ₜ PiTensorProduct.tprod K vN := by
  refine (splitTensor_tprod _ _ _ _).trans (congrArg₂ _ ?_ ?_)
  · exact congrArg _ (funext fun p => Subtype.ext (hM p).symm)
  · exact congrArg _ (funext fun p => Subtype.ext (hN p).symm)

variable [DecidableEq π] {h : IsBiangularAlgebra 𝒜}

/-- The identification `Â(M) ⊗ Â(N) ≅ Â(M ⊔ N)` of the HQFT is determined by the states: the state
of a product is the product of the states. -/
theorem stateMap_product (H : SkeletonHQFT.{u} h X x) (he : IsSplitUnion D sM sN sP e)
    (a : H.space M) (b : H.space N) :
    H.stateMap P sP ((H.tensorIso D).symm (a ⊗ₜ b)) =
      (skeletonSplit he 𝒜 H.fundamentalGroupEquiv.toMonoidHom).symm
        (H.stateMap M sM a ⊗ₜ H.stateMap N sN b) := by
  have hs := LinearMap.congr_fun (H.stateMap_tensor he) ((H.tensorIso D).symm (a ⊗ₜ b))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul] at hs
  rw [← hs, LinearEquiv.symm_apply_apply]

/-- The product of pure states is computed in `L`: if the states of `a ∈ Â(M)` and `b ∈ Â(N)` are
tensors of elements of `L`, that of `a ⊗ b` is the tensor of all of these elements. -/
theorem stateMap_product_tprod (H : SkeletonHQFT.{u} h X x) (he : IsSplitUnion D sM sN sP e)
    (v : ∀ p : sP.SplitPoint, 𝒜 (H.fundamentalGroupEquiv (sP.label p.1 p.2)))
    (vM : ∀ p : sM.SplitPoint, 𝒜 (H.fundamentalGroupEquiv (sM.label p.1 p.2)))
    (vN : ∀ p : sN.SplitPoint, 𝒜 (H.fundamentalGroupEquiv (sN.label p.1 p.2)))
    (hM : ∀ p, (vM p : L) = v (e.symm (.inl p))) (hN : ∀ p, (vN p : L) = v (e.symm (.inr p)))
    (a : H.space M) (b : H.space N) (ha : H.stateMap M sM a = PiTensorProduct.tprod K vM)
    (hb : H.stateMap N sN b = PiTensorProduct.tprod K vN) :
    H.stateMap P sP ((H.tensorIso D).symm (a ⊗ₜ b)) = PiTensorProduct.tprod K v := by
  rw [stateMap_product H he, ha, hb]
  exact (LinearEquiv.symm_apply_eq _).2
    (skeletonSplit_tprod he H.fundamentalGroupEquiv.toMonoidHom v vM vN hM hN).symm

/-- The product `Â(M) ⊗ Â(N) → Â(M')` of a surface `W` from `M ⊔ N` to `M'`, such as a pair of
pants, is determined by the algebra `L`: it is the amplitude of any skeleton of `W`. -/
theorem stateMap_τ_product (H : SkeletonHQFT.{u} h X x) {W : XSurface.{u} X x}
    {D : M.DisjointUnion N W.xBase₀} {s₀ : W.xBase₀.Splitting}
    {e : s₀.SplitPoint ≃ sM.SplitPoint ⊕ sN.SplitPoint} (he : IsSplitUnion D sM sN s₀ e)
    {s₁ : W.xBase₁.Splitting} {k₀ m k₁ : ℕ} (P : W.SkeletonPresentation s₀ s₁ k₀ m k₁)
    (a : H.space M) (b : H.space N) :
    H.stateMap _ s₁ (H.τ W ((H.tensorIso D).symm (a ⊗ₜ b))) =
      P.amplitude h H.fundamentalGroupEquiv.toMonoidHom
        ((skeletonSplit he 𝒜 H.fundamentalGroupEquiv.toMonoidHom).symm
          (H.stateMap M sM a ⊗ₜ H.stateMap N sN b)) :=
  (LinearMap.congr_fun (H.stateMap_τ W s₀ s₁ k₀ m k₁ P) _).trans
    (congrArg (P.amplitude h _) (stateMap_product H he a b))

section Line

open LineGraded SkeletonAmplitude

variable {g : ∀ α, 𝒜 α ≃ₗ[K] K} (h : IsUnitGraded g)

/-- The theory of a graded algebra whose pieces are lines, such as the group ring, of an abelian
group: `Â(M) = K` is the module of multiples of the tensor of the generators at the split points,
and every `τ(W)` is the identity of `K`. -/
def lineTheory (hc : ∀ a b : π, a * b = b * a) (hX : IsEilenbergMacLaneOne π X)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π) : SkeletonHQFT.{u} h.isBiangularAlgebra X x where
  toHQFT := DefectTQFT.trivialHQFT X x 1 K
  isEilenbergMacLaneOne := hX
  fundamentalGroupEquiv := φ
  stateMap _ s := states g φ.toMonoidHom s
  stateMap_injective _ s := (bijective_states g φ.toMonoidHom s).injective
  range_stateMap _ _ s₁ _ _ _ P _ _ :=
    (LinearMap.range_eq_top.2 (bijective_states g φ.toMonoidHom s₁).surjective).trans
      (range_amplitude φ.toMonoidHom h hc P).symm
  stateMap_τ _ _ _ _ _ _ P := (amplitude_comp_states φ.toMonoidHom h hc P).symm
  stateMap_empty _ _ hM v := congrArg (HSMul.hSMul (show K from v))
    (congrArg (PiTensorProduct.tprod K) (funext fun p => hM.elim p.1.1))
  stateMap_tensor he := splitTensor_comp_states g φ.toMonoidHom _ he.label_inl he.label_inr

/-- The theory of the group ring `K[ℤ]` over the circle, a space `K(ℤ, 1)`. -/
def circleTheory (K : Type w) [CommRing K] :
    SkeletonHQFT.{u} (isUnitGraded_groupRing K ℤ).isBiangularAlgebra Circle 1 :=
  lineTheory (isUnitGraded_groupRing K ℤ) mul_comm CircleSplitting.eilenbergMacLane_circle
    ((MulEquiv.op (Circle.fundamentalGroupEquiv 1)).trans MulOpposite.opMulEquiv.symm)

open Canon.Models.Annulus in
/-- The theory over the circle that counts lifts through the double covering is not the theory of an
algebra whose pieces are lines: its module of the circle wound twice around the target has rank
two, and would embed into a line. -/
theorem toHQFT_ne_dblHQFT [Nontrivial K]
    (H : SkeletonHQFT.{0} h.isBiangularAlgebra Circ (0 : Circ)) :
    H.toHQFT ≠ Model.dblHQFT K := by
  intro hH
  have hE := Model.nonempty_linearEquiv_space_dblHQFT K even_two
  rw [← hH] at hE
  obtain ⟨E⟩ := hE
  let s := CircleSplitting.circleSplitting (Model.windCirc 2) (Model.windCirc_zero 2)
  let F := LinearEquiv.ofBijective _ (bijective_states g H.fundamentalGroupEquiv.toMonoidHom s)
  have hi : Function.Injective (((LinearEquiv.funUnique (Fin 1) K K).symm.toLinearMap ∘ₗ
      F.symm.toLinearMap) ∘ₗ H.stateMap _ s ∘ₗ E.symm.toLinearMap) :=
    ((LinearEquiv.funUnique (Fin 1) K K).symm.injective.comp F.symm.injective).comp
      ((H.stateMap_injective _ s).comp E.symm.injective)
  have := card_le_of_injective K _ hi
  simp at this

end Line

end ComplementaryLemmas.SkeletonTheory

end
