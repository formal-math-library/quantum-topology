/-
Operations between values at families with different index types.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.AtomValue

/-!
# Operations and bijections of indices

Bijections of the index types pass splittings and forgettings, whatever the numberings, and the
operations on one of two families side by side are operations on the joint family.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.opAt_fuse_reindex`, `opAt_unit_reindex`: bijections
  pass the operations.
* `HalfPlane.IsBeside.numbered_fuse_left` and its companions: the joint family of an operation.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {K K' L L' : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
  [TopologicalSpace K'] [DiscreteTopology K'] [Finite K'] [TopologicalSpace L]
  [DiscreteTopology L] [Finite L] [TopologicalSpace L'] [DiscreteTopology L'] [Finite L']
  {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation)

/-- Equal composites of bijections give equal comparisons. -/
theorem reindex_trans_eq {M N : Type} [TopologicalSpace M] [DiscreteTopology M] [Finite M]
    [TopologicalSpace N] [DiscreteTopology N] [Finite N] {u : L ≃ M} {u' : M ≃ K} {v : L ≃ N}
    {v' : N ≃ K} (h : ∀ i, u' (u i) = v' (v i)) {e : Emb K} {eM : Emb M} {eN : Emb N}
    {eL : Emb L} {X : K → A} {XM : M → A} {XN : N → A} {XL : L → A}
    (h₁ : eL = Emb.select u u.injective eM) (k₁ : XL = XM ∘ u)
    (h₂ : eM = Emb.select u' u'.injective e) (k₂ : XM = X ∘ u')
    (h₃ : eL = Emb.select v v.injective eN) (k₃ : XL = XN ∘ v)
    (h₄ : eN = Emb.select v' v'.injective e) (k₄ : XN = X ∘ v') :
    reindex σ u h₁ k₁ ≪≫ reindex σ u' h₂ k₂ = reindex σ v h₃ k₃ ≪≫ reindex σ v' h₄ k₄ :=
  (reindex_trans σ u u' _ _ _ _).trans ((reindex_congr σ (Equiv.ext h) _ _).trans
    (reindex_trans σ v v' _ _ _ _).symm)

variable {s : ℕ}

/-- Bijections pass a splitting of given discs. -/
theorem opAt_fuse_reindex {uL : L ≃ L'} {uR : K ≃ K'} {p' : Fin (s + 2) ≃ L}
    {p : Fin (s + 1) ≃ K} {q' : Fin (s + 2) ≃ L'} {q : Fin (s + 1) ≃ K'}
    (h₀ : uL (p' 0) = q' 0) (h₁ : uL (p' (Fin.succ 0)) = q' (Fin.succ 0))
    {eL : Emb L} {eK : Emb K} {eL' : Emb L'} {eK' : Emb K'}
    {XL : L → A} {XK : K → A} {XL' : L' → A} {XK' : K' → A}
    (he : numbered p' eL = (DiscConfiguration.pair s).precomp (numbered p eK))
    (hX : (DiscTuple.merge A s).obj (XL ∘ p') = XK ∘ p)
    (he' : numbered q' eL' = (DiscConfiguration.pair s).precomp (numbered q eK'))
    (hX' : (DiscTuple.merge A s).obj (XL' ∘ q') = XK' ∘ q)
    (hL : eL = Emb.select uL uL.injective eL') (hLX : XL = XL' ∘ uL)
    (hK : eK = Emb.select uR uR.injective eK') (hKX : XK = XK' ∘ uR) :
    opAt σ (fuseOp σ s).op p' p he hX ≪≫ reindex σ uR hK hKX =
      reindex σ uL hL hLX ≪≫ opAt σ (fuseOp σ s).op q' q he' hX' := by
  have hq : q' = (q'.trans uL.symm).trans uL :=
    Equiv.ext fun i => (uL.apply_symm_apply (q' i)).symm
  have g : numbered ((q'.trans uL.symm).trans uL) eL' =
      (DiscConfiguration.pair s).precomp (numbered q eK') := hq ▸ he'
  have gX : (DiscTuple.merge A s).obj (XL' ∘ (q'.trans uL.symm).trans uL) = XK' ∘ q := hq ▸ hX'
  have A₁ := (congrArg (reindex σ uL hL hLX ≪≫ ·)
    (opAt_congr σ (fuseOp σ s).op hq rfl he' hX')).trans
      (reindex_opAt σ (fuseOp σ s).op (q'.trans uL.symm) uL q hL hLX g gX)
  have A₂ := opAt_reindex σ (fuseOp σ s).op p' p uR he hX hK hKX
  exact A₂.trans ((opAt_fuse_congr σ _ _ _ _
    ((Equiv.eq_symm_apply uL).2 h₀) ((Equiv.eq_symm_apply uL).2 h₁)).trans A₁.symm)

/-- Bijections pass a forgetting. -/
theorem opAt_unit_reindex {uL : L ≃ L'} {uR : K ≃ K'} {p' : Fin s ≃ L}
    {p : Fin (s + 1) ≃ K} {q' : Fin s ≃ L'} {q : Fin (s + 1) ≃ K'}
    {eL : Emb L} {eK : Emb K} {eL' : Emb L'} {eK' : Emb K'}
    {XL : L → A} {XK : K → A} {XL' : L' → A} {XK' : K' → A}
    (he : numbered p' eL = (DiscConfiguration.drop s).precomp (numbered p eK))
    (hX : (DiscTuple.addUnit A s).obj (XL ∘ p') = XK ∘ p)
    (he' : numbered q' eL' = (DiscConfiguration.drop s).precomp (numbered q eK'))
    (hX' : (DiscTuple.addUnit A s).obj (XL' ∘ q') = XK' ∘ q)
    (hL : eL = Emb.select uL uL.injective eL') (hLX : XL = XL' ∘ uL)
    (hK : eK = Emb.select uR uR.injective eK') (hKX : XK = XK' ∘ uR) :
    opAt σ (unitOp σ s).op p' p he hX ≪≫ reindex σ uR hK hKX =
      reindex σ uL hL hLX ≪≫ opAt σ (unitOp σ s).op q' q he' hX' := by
  have hq : q' = (q'.trans uL.symm).trans uL :=
    Equiv.ext fun i => (uL.apply_symm_apply (q' i)).symm
  have g : numbered ((q'.trans uL.symm).trans uL) eL' =
      (DiscConfiguration.drop s).precomp (numbered q eK') := hq ▸ he'
  have gX : (DiscTuple.addUnit A s).obj (XL' ∘ (q'.trans uL.symm).trans uL) = XK' ∘ q :=
    hq ▸ hX'
  have A₁ := (congrArg (reindex σ uL hL hLX ≪≫ ·)
    (opAt_congr σ (unitOp σ s).op hq rfl he' hX')).trans
      (reindex_opAt σ (unitOp σ s).op (q'.trans uL.symm) uL q hL hLX g gX)
  have A₂ := opAt_reindex σ (unitOp σ s).op p' p uR he hX hK hKX
  exact A₂.trans ((opAt_unit_congr σ _ _ _ _).trans A₁.symm)

section Beside

variable {K₀ K₁ L₀ L₁ : Type} [TopologicalSpace K₀] [DiscreteTopology K₀]
  [TopologicalSpace K₁] [DiscreteTopology K₁] [TopologicalSpace L₀] [DiscreteTopology L₀]
  [TopologicalSpace L₁] [DiscreteTopology L₁] {u : K₀ ⊕ K₁ ≃ K} {u' : L₀ ⊕ L₁ ≃ L}
  {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁} {e' : Emb L} {e₀' : Emb L₀} {e₁' : Emb L₁}
  (h : IsBeside u e e₀ e₁) (h' : IsBeside u' e' e₀' e₁') {n₀ n₁ : ℕ}

omit [Finite K] [Finite L] [Finite K'] [Finite L'] in
include h h' in
/-- A splitting on the left is one of the joint family. -/
theorem IsBeside.numbered_fuse_left {p₀' : Fin (s + 2) ≃ L₀} {p₀ : Fin (s + 1) ≃ K₀}
    (he₀ : numbered p₀' e₀' = (DiscConfiguration.pair s).precomp (numbered p₀ e₀))
    {q₁' : Fin n₁ ≃ L₁} {q₁ : Fin n₁ ≃ K₁} (he₁ : numbered q₁' e₁' = numbered q₁ e₁) :
    numbered (besideNumbering u' p₀' q₁') e' = (DiscConfiguration.pair (n₁ + s)).precomp
      (numbered (besideNumbering u p₀ q₁) e) := by
  refine (h'.numbered_eq p₀' q₁').trans ?_
  refine Eq.trans ?_ (congrArg (DiscConfiguration.pair (n₁ + s)).precomp
    (h.numbered_eq p₀ q₁)).symm
  exact (congrArg₂ (fun g f => trailMap (rightHalf n₁ f) (s + 2) g) he₀ he₁).trans
    (appendEmb_pair (rightHalf n₁ (numbered q₁ e₁)) (numbered p₀ e₀))

omit [Finite K] [Finite L] [Finite K'] [Finite L'] in
include h h' in
/-- A forgetting on the left is one of the joint family. -/
theorem IsBeside.numbered_unit_left {p₀' : Fin s ≃ L₀} {p₀ : Fin (s + 1) ≃ K₀}
    (he₀ : numbered p₀' e₀' = (DiscConfiguration.drop s).precomp (numbered p₀ e₀))
    {q₁' : Fin n₁ ≃ L₁} {q₁ : Fin n₁ ≃ K₁} (he₁ : numbered q₁' e₁' = numbered q₁ e₁) :
    numbered (besideNumbering u' p₀' q₁') e' = (DiscConfiguration.drop (n₁ + s)).precomp
      (numbered (besideNumbering u p₀ q₁) e) := by
  refine (h'.numbered_eq p₀' q₁').trans ?_
  refine Eq.trans ?_ (congrArg (DiscConfiguration.drop (n₁ + s)).precomp
    (h.numbered_eq p₀ q₁)).symm
  exact (congrArg₂ (fun g f => trailMap (rightHalf n₁ f) s g) he₀ he₁).trans
    (appendEmb_drop (rightHalf n₁ (numbered q₁ e₁)) (numbered p₀ e₀))

omit [Finite K] [Finite L] [Finite K'] [Finite L'] in
include h h' in
/-- A splitting on the right is one of the joint family. -/
theorem IsBeside.numbered_fuse_right {p₁' : Fin (s + 2) ≃ L₁} {p₁ : Fin (s + 1) ≃ K₁}
    (he₁ : numbered p₁' e₁' = (DiscConfiguration.pair s).precomp (numbered p₁ e₁))
    {q₀' : Fin n₀ ≃ L₀} {q₀ : Fin n₀ ≃ K₀} (he₀ : numbered q₀' e₀' = numbered q₀ e₀) :
    numbered ((backTwo s n₀).trans (besideNumbering u' q₀' p₁')) e' =
      (DiscConfiguration.pair (s + n₀)).precomp
        (numbered ((backFirst s n₀).trans (besideNumbering u q₀ p₁)) e) := by
  have h₀ : ∀ z, (rightHalf (s + 2) (numbered p₁' e₁')).1 (0, z) =
      (rightHalf (s + 1) (numbered p₁ e₁)).1 (0, z) :=
    fun z => (rightHalf_zero _ z).trans (rightHalf_zero _ z).symm
  have hs : Emb.select Fin.succ (Fin.succ_injective _) (rightHalf (s + 2) (numbered p₁' e₁')) =
      (DiscConfiguration.pair s).precomp
        (Emb.select Fin.succ (Fin.succ_injective _) (rightHalf (s + 1) (numbered p₁ e₁))) := by
    rw [he₁]
    exact select_rightHalf_pair _
  refine (congrArg (numbered (backTwo s n₀)) ((h'.numbered_eq q₀' p₁').trans
    (congrArg (trailMap (rightHalf (s + 2) (numbered p₁' e₁')) n₀) he₀))).trans ?_
  exact (numbered_backTwo h₀ hs _).trans (congrArg
    (fun x => (DiscConfiguration.pair (s + n₀)).precomp (numbered (backFirst s n₀) x))
    (h.numbered_eq q₀ p₁).symm)

omit [Finite K] [Finite L] [Finite K'] [Finite L'] in
include h h' in
/-- A forgetting on the right is one of the joint family. -/
theorem IsBeside.numbered_unit_right {p₁' : Fin s ≃ L₁} {p₁ : Fin (s + 1) ≃ K₁}
    (he₁ : numbered p₁' e₁' = (DiscConfiguration.drop s).precomp (numbered p₁ e₁))
    {q₀' : Fin n₀ ≃ L₀} {q₀ : Fin n₀ ≃ K₀} (he₀ : numbered q₀' e₀' = numbered q₀ e₀) :
    numbered ((Equiv.refl (Fin (s + n₀))).trans (besideNumbering u' q₀' p₁')) e' =
      (DiscConfiguration.drop (s + n₀)).precomp
        (numbered ((backFirst s n₀).trans (besideNumbering u q₀ p₁)) e) := by
  have h₀ : ∀ z, (rightHalf s (numbered p₁' e₁')).1 (0, z) =
      (rightHalf (s + 1) (numbered p₁ e₁)).1 (0, z) :=
    fun z => (rightHalf_zero _ z).trans (rightHalf_zero _ z).symm
  have hs : Emb.select Fin.succ (Fin.succ_injective _) (rightHalf s (numbered p₁' e₁')) =
      (DiscConfiguration.drop s).precomp
        (Emb.select Fin.succ (Fin.succ_injective _) (rightHalf (s + 1) (numbered p₁ e₁))) := by
    rw [he₁]
    exact select_rightHalf_drop _
  refine (congrArg (numbered (Equiv.refl (Fin (s + n₀)))) ((h'.numbered_eq q₀' p₁').trans
    (congrArg (trailMap (rightHalf s (numbered p₁' e₁')) n₀) he₀))).trans ?_
  exact (numbered_backFirst h₀ hs _).trans (congrArg
    (fun x => (DiscConfiguration.drop (s + n₀)).precomp (numbered (backFirst s n₀) x))
    (h.numbered_eq q₀ p₁).symm)

end Beside

end FactorizationHomology.Bridge.HalfPlane

end
