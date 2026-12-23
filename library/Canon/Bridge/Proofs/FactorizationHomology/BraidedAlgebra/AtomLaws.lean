/-
Values after a generator commute with generators before.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ReindexOperations

/-!
# A generator before and a generator after

In each target of a generator, the actions of renumbering, splitting and forgetting before a
morphism agree with those before the morphism followed by the generator.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.keep_inert`, `keep_pair`, `keep_drop`: in a kept target.
* `HalfPlane.split_inert`, `split_pair`, `split_drop`: in the target of a splitting.
* `HalfPlane.unitValue_assoc`: in a forgotten target.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {l l' m n r s : ℕ}

/-- The sources in a target of a triple composite, bracketed either way. -/
def assocEquiv (b : Mor l' l) (q : Fin l → Option (Fin m)) (a : Mor m n) (y : Fin n) :
    Fibre (fun i => (b.index i).bind fun j => (q j).bind a.index) y ≃
      Fibre (fun i => ((b.index i).bind q).bind a.index) y :=
  Equiv.subtypeEquivRight fun i =>
    Iff.of_eq (congrArg (· = some y) (Option.bind_assoc (b.index i) q a.index).symm)

/-- The discs in a target of a triple composite, bracketed either way. -/
theorem compAt_postAt (b : Mor l' l) (q : Fin l → Option (Fin m)) (a : Mor m n) (y : Fin n)
    (G : ∀ j, Emb (Fibre q j)) :
    compAt b (fun i => (q i).bind a.index) y (postFibre a q G) =
      Emb.select (assocEquiv b q a y) (assocEquiv b q a y).injective
        (postAt a (fun i => (b.index i).bind q) y (compFibre b q G)) :=
  Emb.ext' fun i z => by
    obtain ⟨j, hj, hjy⟩ := Option.bind_eq_some_iff.1 i.2
    obtain ⟨x, hx, hxy⟩ := Option.bind_eq_some_iff.1 hjy
    have hix : (b.index i.1).bind q = some x := (congrArg (Option.bind · q) hj).trans hx
    refine (compAt_apply b _ y (postFibre a q G) i hj hjy z).trans ?_
    refine ((postAt_apply a q y G ⟨j, hjy⟩ hx hxy _).trans ?_).trans
      (postAt_apply a _ y (compFibre b q G) (assocEquiv b q a y i) (j := x) hix hxy z).symm
    exact congrArg (fun w => a.disc x y hxy (toDisc w))
      (compAt_apply b q x G ⟨i.1, hix⟩ hj hx z).symm

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation)

/-- The comparison of the values bracketed either way. -/
abbrev assocCast (b : Mor l' l) (q : Fin l → Option (Fin m)) (a : Mor m n) (y : Fin n)
    (G : ∀ j, Emb (Fibre q j)) (X : Fin l' → A) :
    valueObj σ (compAt b (fun i => (q i).bind a.index) y (postFibre a q G)) (fun i => X i.1) ≅
      valueObj σ (postAt a (fun i => (b.index i).bind q) y (compFibre b q G)) (fun i => X i.1) :=
  reindex σ (assocEquiv b q a y) (compAt_postAt b q a y G) rfl

section Helpers

variable {K L M N : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
  [TopologicalSpace L] [DiscreteTopology L] [Finite L] [TopologicalSpace M] [DiscreteTopology M]
  [Finite M] [TopologicalSpace N] [DiscreteTopology N] [Finite N]

/-- A comparison is that of a composite. -/
theorem reindex_split {u : L ≃ K} {v : L ≃ M} {v' : M ≃ K} (h : ∀ i, u i = v' (v i))
    {e : Emb K} {eM : Emb M} {eL : Emb L} {X : K → A} {XM : M → A} {XL : L → A}
    (hu : eL = Emb.select u u.injective e) (hX : XL = X ∘ u)
    (h₁ : eL = Emb.select v v.injective eM) (k₁ : XL = XM ∘ v)
    (h₂ : eM = Emb.select v' v'.injective e) (k₂ : XM = X ∘ v') :
    reindex σ u hu hX = reindex σ v h₁ k₁ ≪≫ reindex σ v' h₂ k₂ :=
  ((reindex_trans σ v v' _ _ _ _).trans
    (reindex_congr σ (Equiv.ext fun i => (h i).symm) _ _)).symm

omit [DiscreteTopology K] [Finite K] [DiscreteTopology L] [Finite L] [TopologicalSpace K]
  [TopologicalSpace L] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The joint labels of a splitting on the left. -/
theorem merge_besideNumbering {K₀ K₁ L₀ L₁ : Type} {u : K₀ ⊕ K₁ ≃ K} {u' : L₀ ⊕ L₁ ≃ L}
    {n₁ : ℕ} {p₀' : Fin (s + 2) ≃ L₀} {p₀ : Fin (s + 1) ≃ K₀} {q₁' : Fin n₁ ≃ L₁}
    {q₁ : Fin n₁ ≃ K₁} {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A} {X' : L → A} {X₀' : L₀ → A}
    {X₁' : L₁ → A} (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
    (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i) (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)
    (e₀ : (DiscTuple.merge A s).obj (X₀' ∘ p₀') = X₀ ∘ p₀) (e₁ : X₁' ∘ q₁' = X₁ ∘ q₁) :
    (DiscTuple.merge A (n₁ + s)).obj (X' ∘ besideNumbering (n₀ := s + 2) u' p₀' q₁') =
      X ∘ besideNumbering (n₀ := s + 1) u p₀ q₁ :=
  ((congrArg (DiscTuple.merge A (n₁ + s)).obj (comp_besideNumbering u' p₀' q₁' h₀' h₁')).trans
    (congrArg₂ (fun U V => append (n := s + 1) U V) e₀ e₁)).trans
    (comp_besideNumbering u p₀ q₁ h₀ h₁).symm

omit [DiscreteTopology K] [Finite K] [DiscreteTopology L] [Finite L] [TopologicalSpace K]
  [TopologicalSpace L] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The joint labels of a forgetting on the left. -/
theorem addUnit_besideNumbering {K₀ K₁ L₀ L₁ : Type} {u : K₀ ⊕ K₁ ≃ K} {u' : L₀ ⊕ L₁ ≃ L}
    {n₁ : ℕ} {p₀' : Fin s ≃ L₀} {p₀ : Fin (s + 1) ≃ K₀} {q₁' : Fin n₁ ≃ L₁}
    {q₁ : Fin n₁ ≃ K₁} {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A} {X' : L → A} {X₀' : L₀ → A}
    {X₁' : L₁ → A} (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
    (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i) (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)
    (e₀ : (DiscTuple.addUnit A s).obj (X₀' ∘ p₀') = X₀ ∘ p₀) (e₁ : X₁' ∘ q₁' = X₁ ∘ q₁) :
    (DiscTuple.addUnit A (n₁ + s)).obj (X' ∘ besideNumbering (n₀ := s) u' p₀' q₁') =
      X ∘ besideNumbering (n₀ := s + 1) u p₀ q₁ :=
  ((congrArg (DiscTuple.addUnit A (n₁ + s)).obj (comp_besideNumbering u' p₀' q₁' h₀' h₁')).trans
    (congrArg₂ (fun U V => append (n := s + 1) U V) e₀ e₁)).trans
    (comp_besideNumbering u p₀ q₁ h₀ h₁).symm

omit [DiscreteTopology K] [Finite K] [DiscreteTopology L] [Finite L] [TopologicalSpace K]
  [TopologicalSpace L] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The joint labels of a splitting on the right. -/
theorem merge_besideNumbering_right {K₀ K₁ L₀ L₁ : Type} {u : K₀ ⊕ K₁ ≃ K}
    {u' : L₀ ⊕ L₁ ≃ L} {n₀ : ℕ} {p₁' : Fin (s + 2) ≃ L₁} {p₁ : Fin (s + 1) ≃ K₁}
    {q₀' : Fin n₀ ≃ L₀} {q₀ : Fin n₀ ≃ K₀} {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    {X' : L → A} {X₀' : L₀ → A} {X₁' : L₁ → A} (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i)
    (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j) (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i)
    (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)
    (e₁ : (DiscTuple.merge A s).obj (X₁' ∘ p₁') = X₁ ∘ p₁) (e₀ : X₀' ∘ q₀' = X₀ ∘ q₀) :
    (DiscTuple.merge A (s + n₀)).obj
        (X' ∘ (backTwo s n₀).trans (besideNumbering u' q₀' p₁')) =
      X ∘ (backFirst s n₀).trans (besideNumbering u q₀ p₁) :=
  (congrArg (fun V => (DiscTuple.merge A (s + n₀)).obj (V ∘ backTwo s n₀))
    ((comp_besideNumbering u' q₀' p₁' h₀' h₁').trans
      (congrArg (fun U => append U (X₁' ∘ p₁')) e₀))).trans
    ((merge_append_backTwo (X₀ ∘ q₀) e₁).trans
      (congrArg (fun V => V ∘ backFirst s n₀) (comp_besideNumbering u q₀ p₁ h₀ h₁).symm))

omit [DiscreteTopology K] [Finite K] [DiscreteTopology L] [Finite L] [TopologicalSpace K]
  [TopologicalSpace L] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The joint labels of a forgetting on the right. -/
theorem addUnit_besideNumbering_right {K₀ K₁ L₀ L₁ : Type} {u : K₀ ⊕ K₁ ≃ K}
    {u' : L₀ ⊕ L₁ ≃ L} {n₀ : ℕ} {p₁' : Fin s ≃ L₁} {p₁ : Fin (s + 1) ≃ K₁}
    {q₀' : Fin n₀ ≃ L₀} {q₀ : Fin n₀ ≃ K₀} {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    {X' : L → A} {X₀' : L₀ → A} {X₁' : L₁ → A} (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i)
    (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j) (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i)
    (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)
    (e₁ : (DiscTuple.addUnit A s).obj (X₁' ∘ p₁') = X₁ ∘ p₁) (e₀ : X₀' ∘ q₀' = X₀ ∘ q₀) :
    (DiscTuple.addUnit A (s + n₀)).obj
        (X' ∘ (Equiv.refl (Fin (s + n₀))).trans (besideNumbering u' q₀' p₁')) =
      X ∘ (backFirst s n₀).trans (besideNumbering u q₀ p₁) :=
  (congrArg (fun V => (DiscTuple.addUnit A (s + n₀)).obj (V ∘ Equiv.refl (Fin (s + n₀))))
    ((comp_besideNumbering u' q₀' p₁' h₀' h₁').trans
      (congrArg (fun U => append U (X₁' ∘ p₁')) e₀))).trans
    ((addUnit_append_backFirst (X₀ ∘ q₀) e₁).trans
      (congrArg (fun V => V ∘ backFirst s n₀) (comp_besideNumbering u q₀ p₁ h₀ h₁).symm))

end Helpers

section Keep

variable {a : Mor m n} {j₀ : Fin m} {y : Fin n} (hk : KeepsAt a j₀ y)

/-- A renumbering before, in a kept target. -/
theorem keep_inert (p : Fin l' → Option (Fin l)) (hp : Mor.IsInert p)
    (q : Fin l → Option (Fin m)) (G : ∀ j, Emb (Fibre q j)) (X : Fin l' → A) :
    inertCell σ p hp (fun i => (q i).bind a.index) (postFibre a q G) y X ≪≫
        keepCell σ hk q G ((inertLabel p hp).obj X) =
      assocCast σ (Mor.inert p hp) q a y G X ≪≫
        keepCell σ hk (fun i => (p i).bind q) (compFibre (Mor.inert p hp) q G) X ≪≫
          inertCell σ p hp q G j₀ X := by
  let ve := (keepEquiv (fun i => (p i).bind q) hk).trans (inertEquiv p hp q j₀)
  have hve : postAt a (fun i => (p i).bind q) y (compFibre (Mor.inert p hp) q G) =
      Emb.select ve ve.injective (G j₀) :=
    (postAt_keep (fun i => (p i).bind q) hk (compFibre (Mor.inert p hp) q G)).trans
      (congrArg (Emb.select _ (keepEquiv (fun i => (p i).bind q) hk).injective)
        (compAt_inert p hp q j₀ G))
  have hX : (fun i : Fibre (fun i => ((p i).bind q).bind a.index) y => X i.1) =
      (fun j : Fibre q j₀ => (inertLabel p hp).obj X j.1) ∘ ve :=
    funext fun i => congrFun (inertLabel_eq p hp q j₀ X) (keepEquiv _ hk i)
  refine (reindex_trans_eq σ (v := assocEquiv (Mor.inert p hp) q a y) (v' := ve) (fun i => ?_)
    _ _ _ _ (compAt_postAt (Mor.inert p hp) q a y G) rfl hve hX).trans
    (congrArg (_ ≪≫ ·) (reindex_split σ (fun i => rfl) _ _ _ _ _ _))
  refine Subtype.ext (Option.some_injective _ ?_)
  exact (Mor.mid p (fun j => (q j).bind a.index) y i).2.2.symm.trans
    (Mor.mid p q j₀ (keepEquiv _ hk (assocEquiv (Mor.inert p hp) q a y i))).2.2

/-- A splitting before, in a kept target. -/
theorem keep_pair (q : Fin (r + 1) → Option (Fin m)) (G : ∀ j, Emb (Fibre q j))
    (X : Fin (r + 2) → A) :
    pairCell σ r (fun i => (q i).bind a.index) y (postFibre a q G) X ≪≫
        keepCell σ hk q G ((DiscTuple.merge A r).obj X) =
      assocCast σ (pairMor r) q a y G X ≪≫
        keepCell σ hk (fun i => ((pairMor r).index i).bind q) (compFibre (pairMor r) q G) X ≪≫
          pairCell σ r q j₀ G X := by
  let uL := (assocEquiv (pairMor r) q a y).trans
    (keepEquiv (fun i => ((pairMor r).index i).bind q) hk)
  have hL : compAt (pairMor r) (fun i => (q i).bind a.index) y (postFibre a q G) =
      Emb.select uL uL.injective (compAt (pairMor r) q j₀ G) :=
    (compAt_postAt (pairMor r) q a y G).trans
      (congrArg (Emb.select _ (assocEquiv _ q a y).injective)
      (postAt_keep _ hk (compFibre (pairMor r) q G)))
  have hu : reindex σ uL hL (X := fun i => X i.1) (X' := fun i => X i.1) rfl =
      assocCast σ (pairMor r) q a y G X ≪≫
        keepCell σ hk (fun i => ((pairMor r).index i).bind q) (compFibre (pairMor r) q G) X :=
    reindex_split σ (fun i => rfl) _ _ _ _ _ _
  refine Eq.trans ?_ ((congrArg (· ≪≫ _) hu).trans (Iso.trans_assoc _ _ _))
  by_cases hx : q 0 = some j₀
  · have hy : (q 0).bind a.index = some y := (hk.bind_iff _).2 hx
    let ν' := numbering {j : Fin r // q j.succ = some j₀}
    rw [pairCell_pos σ r (fun i => (q i).bind a.index) y hy
      (ν'.trans (Equiv.subtypeEquivRight fun j : Fin r => (hk.bind_iff (q j.succ)).symm)),
      pairCell_pos σ r q j₀ hx ν']
    refine opAt_fuse_reindex σ (XL' := fun i => X i.1)
      (XK' := fun i => (DiscTuple.merge A r).obj X i.1) ?_ ?_ _ _ _ _ hL rfl (postAt_keep q hk G)
        rfl <;>
      exact Subtype.ext rfl
  · have hy : ¬ (q 0).bind a.index = some y := fun h => hx ((hk.bind_iff _).1 h)
    rw [pairCell_neg σ r _ y hy, pairCell_neg σ r q j₀ hx]
    refine reindex_trans_eq σ ?_ _ _ _ _ _ _ _ _
    exact fun i => Subtype.ext rfl

/-- A forgetting before, in a kept target. -/
theorem keep_drop (q : Fin (r + 1) → Option (Fin m)) (G : ∀ j, Emb (Fibre q j))
    (X : Fin r → A) :
    dropCell σ r (fun i => (q i).bind a.index) y (postFibre a q G) X ≪≫
        keepCell σ hk q G ((DiscTuple.addUnit A r).obj X) =
      assocCast σ (dropMor r) q a y G X ≪≫
        keepCell σ hk (fun i => ((dropMor r).index i).bind q) (compFibre (dropMor r) q G) X ≪≫
          dropCell σ r q j₀ G X := by
  let uL := (assocEquiv (dropMor r) q a y).trans
    (keepEquiv (fun i => ((dropMor r).index i).bind q) hk)
  have hL : compAt (dropMor r) (fun i => (q i).bind a.index) y (postFibre a q G) =
      Emb.select uL uL.injective (compAt (dropMor r) q j₀ G) :=
    (compAt_postAt (dropMor r) q a y G).trans
      (congrArg (Emb.select _ (assocEquiv _ q a y).injective)
      (postAt_keep _ hk (compFibre (dropMor r) q G)))
  have hu : reindex σ uL hL (X := fun i => X i.1) (X' := fun i => X i.1) rfl =
      assocCast σ (dropMor r) q a y G X ≪≫
        keepCell σ hk (fun i => ((dropMor r).index i).bind q) (compFibre (dropMor r) q G) X :=
    reindex_split σ (fun i => rfl) _ _ _ _ _ _
  refine Eq.trans ?_ ((congrArg (· ≪≫ _) hu).trans (Iso.trans_assoc _ _ _))
  by_cases hx : q 0 = some j₀
  · have hy : (q 0).bind a.index = some y := (hk.bind_iff _).2 hx
    let ν' := numbering {j : Fin r // q j.succ = some j₀}
    rw [dropCell_pos σ r (fun i => (q i).bind a.index) y hy
      (ν'.trans (Equiv.subtypeEquivRight fun j : Fin r => (hk.bind_iff (q j.succ)).symm)),
      dropCell_pos σ r q j₀ hx ν']
    exact opAt_unit_reindex σ (XL' := fun i => X i.1)
      (XK' := fun i => (DiscTuple.addUnit A r).obj X i.1) _ _ _ _ hL rfl (postAt_keep q hk G) rfl
  · have hy : ¬ (q 0).bind a.index = some y := fun h => hx ((hk.bind_iff _).1 h)
    rw [dropCell_neg σ r _ y hy, dropCell_neg σ r q j₀ hx]
    refine reindex_trans_eq σ ?_ _ _ _ _ _ _ _ _
    exact fun i => Subtype.ext rfl

end Keep

section Empty

variable {K L M : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K] [IsEmpty K]
  [TopologicalSpace L] [DiscreteTopology L] [Finite L] [IsEmpty L]
  [TopologicalSpace M] [DiscreteTopology M] [Finite M] [IsEmpty M]
  (ψ : σ.oneDisc whole ≅ 𝟭 A)

/-- Comparisons into no disc followed by the unit agree. -/
theorem unitValue_assoc (u : L ≃ K) (v : L ≃ M) {e : Emb K} {eL : Emb L} {eM : Emb M} {X : K → A}
    {XL : L → A} {XM : M → A} (hu : eL = Emb.select u u.injective e) (hX : XL = X ∘ u)
    (hv : eL = Emb.select v v.injective eM) (hM : XL = XM ∘ v) :
    reindex σ u hu hX ≪≫ unitValue σ ψ e X =
      reindex σ v hv hM ≪≫ unitValue σ ψ eM XM ≪≫ Iso.refl (𝟙_ A) :=
  (unitValue_reindex σ ψ u hu hX).trans ((unitValue_reindex σ ψ v hv hM).symm.trans
    (congrArg (_ ≪≫ ·) (Iso.trans_refl _).symm))

end Empty

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] (ψ : σ.oneDisc whole ≅ 𝟭 A)
  {ra : ℕ}

/-- The value in the target of the splitting. -/
abbrev splitCell (q : Fin l → Option (Fin (ra + 2))) (G : ∀ j, Emb (Fibre q j))
    (X : Fin l → A) : valueObj σ (postAt (pairMor ra) q 0 G) (fun i => X i.1) ≅
      fibreObj σ q G X 0 ⊗ fibreObj σ q G X (Fin.succ 0) :=
  besideValue σ ψ (isBeside_split ra q G) (X₀ := fun i => X i.1) (X₁ := fun i => X i.1)
    (fun _ => rfl) fun _ => rfl

/-- A change of both halves, from a change of the joint indices. -/
theorem split_reindex {q : Fin l → Option (Fin (ra + 2))} {q' : Fin l' → Option (Fin (ra + 2))}
    (G : ∀ j, Emb (Fibre q j)) (G' : ∀ j, Emb (Fibre q' j)) (X : Fin l → A) (X' : Fin l' → A)
    {L : Type} [TopologicalSpace L] [DiscreteTopology L] [Finite L]
    (v₀ : Fibre q' 0 ≃ Fibre q 0) (v₁ : Fibre q' (Fin.succ 0) ≃ Fibre q (Fin.succ 0))
    (u : L ≃ Fibre (fun i => (q i).bind (pairMor ra).index) 0)
    (w : L ≃ Fibre (fun i => (q' i).bind (pairMor ra).index) 0)
    (hv₀ : ∀ i, u (w.symm (splitEquiv ra q' (Sum.inl i))) = splitEquiv ra q (Sum.inl (v₀ i)))
    (hv₁ : ∀ i, u (w.symm (splitEquiv ra q' (Sum.inr i))) = splitEquiv ra q (Sum.inr (v₁ i)))
    {eL : Emb L} {XL : L → A}
    (hu : eL = Emb.select u u.injective (postAt (pairMor ra) q 0 G))
    (hX : XL = (fun i => X i.1) ∘ u)
    (hw : eL = Emb.select w w.injective (postAt (pairMor ra) q' 0 G'))
    (hX' : XL = (fun i => X' i.1) ∘ w)
    (he₀ : G' 0 = Emb.select v₀ v₀.injective (G 0))
    (hX₀ : (fun i : Fibre q' 0 => X' i.1) = (fun i : Fibre q 0 => X i.1) ∘ v₀)
    (he₁ : G' (Fin.succ 0) = Emb.select v₁ v₁.injective (G (Fin.succ 0)))
    (hX₁ : (fun i : Fibre q' (Fin.succ 0) => X' i.1) =
      (fun i : Fibre q (Fin.succ 0) => X i.1) ∘ v₁) :
    reindex σ u hu hX ≪≫ splitCell σ ψ q G X =
      reindex σ w hw hX' ≪≫ splitCell σ ψ q' G' X' ≪≫
        (reindex σ v₀ he₀ hX₀ ⊗ᵢ reindex σ v₁ he₁ hX₁) := by
  have hve : postAt (pairMor ra) q' 0 G' =
      Emb.select (w.symm.trans u) (w.symm.trans u).injective (postAt (pairMor ra) q 0 G) :=
    (show postAt (pairMor ra) q' 0 G' = Emb.select w.symm w.symm.injective
        (Emb.select w w.injective (postAt (pairMor ra) q' 0 G')) from
      Emb.ext' fun i z => congrArg (fun p => (postAt (pairMor ra) q' 0 G').1 (p, z))
        (w.apply_symm_apply i).symm).trans
      (congrArg (Emb.select w.symm w.symm.injective) (hw.symm.trans hu))
  have hvX : (fun i : Fibre (fun i => (q' i).bind (pairMor ra).index) 0 => X' i.1) =
      (fun i => X i.1) ∘ w.symm.trans u :=
    funext fun i => (congrArg (fun p => X' p.1) (w.apply_symm_apply i).symm).trans
      ((congrFun hX' (w.symm i)).symm.trans (congrFun hX (w.symm i)))
  rw [reindex_split σ (u := u) (v := w) (v' := w.symm.trans u)
    (fun i => congrArg u (w.symm_apply_apply i).symm) hu hX hw hX' hve hvX]
  exact (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·)
    (besideValueAt_reindex σ ψ _ _ _ _ _ _ (w.symm.trans u) v₀ v₁ hv₀ hv₁ hve hvX he₀ hX₀ he₁ hX₁
      _ _ _ _))

/-- A renumbering before, in the target of the splitting. -/
theorem split_inert (p : Fin l' → Option (Fin l)) (hp : Mor.IsInert p)
    (q : Fin l → Option (Fin (ra + 2))) (G : ∀ j, Emb (Fibre q j)) (X : Fin l' → A) :
    inertCell σ p hp (fun i => (q i).bind (pairMor ra).index) (postFibre (pairMor ra) q G) 0 X ≪≫
        splitCell σ ψ q G ((inertLabel p hp).obj X) =
      assocCast σ (Mor.inert p hp) q (pairMor ra) 0 G X ≪≫
        splitCell σ ψ (fun i => (p i).bind q) (compFibre (Mor.inert p hp) q G) X ≪≫
          (inertCell σ p hp q G 0 X ⊗ᵢ inertCell σ p hp q G (Fin.succ 0) X) := by
  refine split_reindex σ ψ G (compFibre (Mor.inert p hp) q G) _ X (inertEquiv p hp q 0)
    (inertEquiv p hp q (Fin.succ 0)) _ _ (fun i => ?_) (fun i => ?_) _ _ _ _ _ _ _ _
  · exact Subtype.ext (Option.some_injective _ ((Mor.mid p (fun j => (q j).bind (pairMor
    ra).index) 0
      ((assocEquiv (Mor.inert p hp) q (pairMor ra) 0).symm
        (splitEquiv ra (fun i => (p i).bind q) (Sum.inl i)))).2.2.symm.trans
      (Mor.mid p q 0 i).2.2))
  · exact Subtype.ext (Option.some_injective _ ((Mor.mid p (fun j => (q j).bind (pairMor
    ra).index) 0
      ((assocEquiv (Mor.inert p hp) q (pairMor ra) 0).symm
        (splitEquiv ra (fun i => (p i).bind q) (Sum.inr i)))).2.2.symm.trans
      (Mor.mid p q (Fin.succ 0) i).2.2))

section Joint

variable {K K₀ K₁ L L₀ L₁ P : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
  [TopologicalSpace K₀] [DiscreteTopology K₀] [Finite K₀] [TopologicalSpace K₁]
  [DiscreteTopology K₁] [Finite K₁] [TopologicalSpace L] [DiscreteTopology L] [Finite L]
  [TopologicalSpace L₀] [DiscreteTopology L₀] [Finite L₀] [TopologicalSpace L₁]
  [DiscreteTopology L₁] [Finite L₁] [TopologicalSpace P] [DiscreteTopology P] [Finite P]
  {u : K₀ ⊕ K₁ ≃ K} {u' : L₀ ⊕ L₁ ≃ L} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
  {e' : Emb L} {e₀' : Emb L₀} {e₁' : Emb L₁} {eP : Emb P} {X : K → A} {X₀ : K₀ → A}
  {X₁ : K₁ → A} {X' : L → A} {X₀' : L₀ → A} {X₁' : L₁ → A} {XP : P → A}
  (h : IsBeside u e e₀ e₁) (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i)
  (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
  (h' : IsBeside u' e' e₀' e₁') (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i)
  (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)

/-- A splitting of the joint family on the left is one of that side. -/
theorem opAt_fuse_split_left {s' : ℕ} (p' : Fin (s' + 2) ≃ P) (p : Fin (s' + 1) ≃ K)
    (p₀' : Fin (s + 2) ≃ L₀) (p₀ : Fin (s + 1) ≃ K₀) (v₁ : L₁ ≃ K₁) (v : P ≃ L)
    (hp₀ : v (p' 0) = u' (Sum.inl (p₀' 0)))
    (hp₁ : v (p' (Fin.succ 0)) = u' (Sum.inl (p₀' (Fin.succ 0))))
    (heP : numbered p' eP = (DiscConfiguration.pair s').precomp (numbered p e))
    (hXP : (DiscTuple.merge A s').obj (XP ∘ p') = X ∘ p)
    (hv : eP = Emb.select v v.injective e') (hvX : XP = X' ∘ v)
    (he₀ : numbered p₀' e₀' = (DiscConfiguration.pair s).precomp (numbered p₀ e₀))
    (hX₀ : (DiscTuple.merge A s).obj (X₀' ∘ p₀') = X₀ ∘ p₀)
    (he₁ : e₁' = Emb.select v₁ v₁.injective e₁) (hX₁ : X₁' = X₁ ∘ v₁) :
    opAt σ (fuseOp σ s').op p' p heP hXP ≪≫ besideValue σ ψ h h₀ h₁ =
      reindex σ v hv hvX ≪≫ besideValue σ ψ h' h₀' h₁' ≪≫ (opAt σ (fuseOp σ s).op p₀' p₀ he₀ hX₀ ⊗ᵢ
        reindex σ v₁ he₁ hX₁) := by
  obtain rfl : s' = Nat.card L₁ + s := by
    have := Fin.equiv_iff_eq.1
      ⟨p.trans (besideNumbering (n₀ := s + 1) u p₀ ((numbering L₁).trans v₁)).symm⟩
    omega
  have hn := h.numbered_fuse_left h' he₀ (q₁' := numbering L₁)
    (q₁ := (numbering L₁).trans v₁) (congrArg (numbered (numbering L₁)) he₁)
  have hm := merge_besideNumbering (u := u) (u' := u') (q₁' := numbering L₁)
    (q₁ := (numbering L₁).trans v₁) h₀ h₁ h₀' h₁' hX₀ (congrArg (fun V => V ∘ numbering L₁) hX₁)
  have key := opAt_fuse_reindex σ (uL := v) (uR := Equiv.refl K) (p' := p') (p := p)
    (hp₀.trans (besideNumbering_front u' p₀' (numbering L₁) 0).symm)
    (hp₁.trans (besideNumbering_front u' p₀' (numbering L₁) (Fin.succ 0)).symm)
    heP hXP hn hm hv hvX rfl rfl
  replace key := ((congrArg (_ ≪≫ ·) (reindex_refl σ _ _)).trans (Iso.trans_refl _)).symm.trans key
  exact (congrArg (· ≪≫ _) key).trans ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·)
    (besideValue_fuse_left σ ψ h h₀ h₁ h' h₀' h₁' p₀' p₀ (numbering L₁) v₁ he₀ hX₀ he₁ hX₁ hn hm)))

/-- A splitting of the joint family on the right is one of that side. -/
theorem opAt_fuse_split_right {s' : ℕ} (p' : Fin (s' + 2) ≃ P) (p : Fin (s' + 1) ≃ K)
    (p₁' : Fin (s + 2) ≃ L₁) (p₁ : Fin (s + 1) ≃ K₁) (v₀ : L₀ ≃ K₀) (v : P ≃ L)
    (hp₀ : v (p' 0) = u' (Sum.inr (p₁' 0)))
    (hp₁ : v (p' (Fin.succ 0)) = u' (Sum.inr (p₁' (Fin.succ 0))))
    (heP : numbered p' eP = (DiscConfiguration.pair s').precomp (numbered p e))
    (hXP : (DiscTuple.merge A s').obj (XP ∘ p') = X ∘ p)
    (hv : eP = Emb.select v v.injective e') (hvX : XP = X' ∘ v)
    (he₁ : numbered p₁' e₁' = (DiscConfiguration.pair s).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.merge A s).obj (X₁' ∘ p₁') = X₁ ∘ p₁)
    (he₀ : e₀' = Emb.select v₀ v₀.injective e₀) (hX₀ : X₀' = X₀ ∘ v₀) :
    opAt σ (fuseOp σ s').op p' p heP hXP ≪≫ besideValue σ ψ h h₀ h₁ =
      reindex σ v hv hvX ≪≫ besideValue σ ψ h' h₀' h₁' ≪≫ (reindex σ v₀ he₀ hX₀ ⊗ᵢ
        opAt σ (fuseOp σ s).op p₁' p₁ he₁ hX₁) := by
  obtain rfl : s' = s + Nat.card L₀ := by
    have := Fin.equiv_iff_eq.1 ⟨p.trans ((backFirst s (Nat.card L₀)).trans
      (besideNumbering u ((numbering L₀).trans v₀) p₁)).symm⟩
    omega
  have hn := h.numbered_fuse_right h' he₁ (q₀' := numbering L₀)
    (q₀ := (numbering L₀).trans v₀) (congrArg (numbered (numbering L₀)) he₀)
  have hm := merge_besideNumbering_right (u := u) (u' := u') (q₀' := numbering L₀)
    (q₀ := (numbering L₀).trans v₀) h₀ h₁ h₀' h₁' hX₁ (congrArg (fun V => V ∘ numbering L₀) hX₀)
  have key := opAt_fuse_reindex σ (uL := v) (uR := Equiv.refl K) (p' := p') (p := p)
    (hp₀.trans (besideNumbering_back u' (numbering L₀) p₁' 0).symm)
    (hp₁.trans (besideNumbering_back u' (numbering L₀) p₁' (Fin.succ 0)).symm)
    heP hXP hn hm hv hvX rfl rfl
  replace key := ((congrArg (_ ≪≫ ·) (reindex_refl σ _ _)).trans (Iso.trans_refl _)).symm.trans key
  exact (congrArg (· ≪≫ _) key).trans ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·)
    (besideValue_fuse_right σ ψ h h₀ h₁ h' h₀' h₁' p₁' p₁ (numbering L₀) v₀ he₁ hX₁ he₀ hX₀ hn hm)))

/-- A forgetting of the joint family on the left is one of that side. -/
theorem opAt_unit_split_left {s' : ℕ} (p' : Fin (s') ≃ P) (p : Fin (s' + 1) ≃ K)
    (p₀' : Fin (s) ≃ L₀) (p₀ : Fin (s + 1) ≃ K₀) (v₁ : L₁ ≃ K₁) (v : P ≃ L)
    (heP : numbered p' eP = (DiscConfiguration.drop s').precomp (numbered p e))
    (hXP : (DiscTuple.addUnit A s').obj (XP ∘ p') = X ∘ p)
    (hv : eP = Emb.select v v.injective e') (hvX : XP = X' ∘ v)
    (he₀ : numbered p₀' e₀' = (DiscConfiguration.drop s).precomp (numbered p₀ e₀))
    (hX₀ : (DiscTuple.addUnit A s).obj (X₀' ∘ p₀') = X₀ ∘ p₀)
    (he₁ : e₁' = Emb.select v₁ v₁.injective e₁) (hX₁ : X₁' = X₁ ∘ v₁) :
    opAt σ (unitOp σ s').op p' p heP hXP ≪≫ besideValue σ ψ h h₀ h₁ =
      reindex σ v hv hvX ≪≫ besideValue σ ψ h' h₀' h₁' ≪≫ (opAt σ (unitOp σ s).op p₀' p₀ he₀ hX₀ ⊗ᵢ
        reindex σ v₁ he₁ hX₁) := by
  obtain rfl : s' = Nat.card L₁ + s := by
    have := Fin.equiv_iff_eq.1
      ⟨p.trans (besideNumbering (n₀ := s + 1) u p₀ ((numbering L₁).trans v₁)).symm⟩
    omega
  have hn := h.numbered_unit_left h' he₀ (q₁' := numbering L₁)
    (q₁ := (numbering L₁).trans v₁) (congrArg (numbered (numbering L₁)) he₁)
  have hm := addUnit_besideNumbering (u := u) (u' := u') (q₁' := numbering L₁)
    (q₁ := (numbering L₁).trans v₁) h₀ h₁ h₀' h₁' hX₀ (congrArg (fun V => V ∘ numbering L₁) hX₁)
  have key := opAt_unit_reindex σ (uL := v) (uR := Equiv.refl K) (p' := p') (p := p)
    heP hXP hn hm hv hvX rfl rfl
  replace key := ((congrArg (_ ≪≫ ·) (reindex_refl σ _ _)).trans (Iso.trans_refl _)).symm.trans key
  exact (congrArg (· ≪≫ _) key).trans ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·)
    (besideValue_unit_left σ ψ h h₀ h₁ h' h₀' h₁' p₀' p₀ (numbering L₁) v₁ he₀ hX₀ he₁ hX₁ hn hm)))

/-- A forgetting of the joint family on the right is one of that side. -/
theorem opAt_unit_split_right {s' : ℕ} (p' : Fin (s') ≃ P) (p : Fin (s' + 1) ≃ K)
    (p₁' : Fin (s) ≃ L₁) (p₁ : Fin (s + 1) ≃ K₁) (v₀ : L₀ ≃ K₀) (v : P ≃ L)
    (heP : numbered p' eP = (DiscConfiguration.drop s').precomp (numbered p e))
    (hXP : (DiscTuple.addUnit A s').obj (XP ∘ p') = X ∘ p)
    (hv : eP = Emb.select v v.injective e') (hvX : XP = X' ∘ v)
    (he₁ : numbered p₁' e₁' = (DiscConfiguration.drop s).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.addUnit A s).obj (X₁' ∘ p₁') = X₁ ∘ p₁)
    (he₀ : e₀' = Emb.select v₀ v₀.injective e₀) (hX₀ : X₀' = X₀ ∘ v₀) :
    opAt σ (unitOp σ s').op p' p heP hXP ≪≫ besideValue σ ψ h h₀ h₁ =
      reindex σ v hv hvX ≪≫ besideValue σ ψ h' h₀' h₁' ≪≫ (reindex σ v₀ he₀ hX₀ ⊗ᵢ
        opAt σ (unitOp σ s).op p₁' p₁ he₁ hX₁) := by
  obtain rfl : s' = s + Nat.card L₀ := by
    have := Fin.equiv_iff_eq.1 ⟨p.trans ((backFirst s (Nat.card L₀)).trans
      (besideNumbering u ((numbering L₀).trans v₀) p₁)).symm⟩
    omega
  have hn := h.numbered_unit_right h' he₁ (q₀' := numbering L₀)
    (q₀ := (numbering L₀).trans v₀) (congrArg (numbered (numbering L₀)) he₀)
  have hm := addUnit_besideNumbering_right (u := u) (u' := u') (q₀' := numbering L₀)
    (q₀ := (numbering L₀).trans v₀) h₀ h₁ h₀' h₁' hX₁ (congrArg (fun V => V ∘ numbering L₀) hX₀)
  have key := opAt_unit_reindex σ (uL := v) (uR := Equiv.refl K) (p' := p') (p := p)
    heP hXP hn hm hv hvX rfl rfl
  replace key := ((congrArg (_ ≪≫ ·) (reindex_refl σ _ _)).trans (Iso.trans_refl _)).symm.trans key
  exact (congrArg (· ≪≫ _) key).trans ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·)
    (besideValue_unit_right σ ψ h h₀ h₁ h' h₀' h₁' p₁' p₁ (numbering L₀) v₀ he₁ hX₁ he₀ hX₀ hn hm)))

end Joint

/-- A splitting before, in the target of the splitting. -/
theorem split_pair (q : Fin (r + 1) → Option (Fin (ra + 2))) (G : ∀ j, Emb (Fibre q j))
    (X : Fin (r + 2) → A) :
    pairCell σ r (fun i => (q i).bind (pairMor ra).index) 0 (postFibre (pairMor ra) q G) X ≪≫
        splitCell σ ψ q G ((DiscTuple.merge A r).obj X) =
      assocCast σ (pairMor r) q (pairMor ra) 0 G X ≪≫
        splitCell σ ψ (fun i => ((pairMor r).index i).bind q) (compFibre (pairMor r) q G) X ≪≫
          (pairCell σ r q 0 G X ⊗ᵢ pairCell σ r q (Fin.succ 0) G X) := by
  have h' := isBeside_split ra (fun i => ((pairMor r).index i).bind q) (compFibre (pairMor r) q G)
  have h := isBeside_split ra q G
  by_cases hy : (q 0).bind (pairMor ra).index = some 0
  · obtain ⟨j, hj, hjy⟩ := Option.bind_eq_some_iff.1 hy
    rcases (pairMor_index_eq_zero_iff ra j).1 hjy with rfl | rfl
    · have h1 : ¬ q 0 = some (Fin.succ 0) := fun e =>
        Fin.succ_ne_zero 0 (Option.some_injective _ (e.symm.trans hj))
      rw [pairCell_pos σ r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _),
        pairCell_pos σ r q 0 hj (numbering _), pairCell_neg σ r q (Fin.succ 0) h1]
      refine opAt_fuse_split_left σ ψ h (X := fun i => (DiscTuple.merge A r).obj X i.1)
        (X₀ := fun i => (DiscTuple.merge A r).obj X i.1)
          (X₁ := fun i => (DiscTuple.merge A r).obj X i.1)
        (X' := fun i => X i.1) (X₀' := fun i => X i.1) (X₁' := fun i => X i.1)
          (XP := fun i => X i.1)
        (fun _ => rfl) (fun _ => rfl) h' (fun _ => rfl) (fun _ => rfl)
          (pairNumbering r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _))
        (firstNumbering r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _))
          (pairNumbering r q 0 hj (numbering _))
        (firstNumbering r q 0 hj (numbering _)) (pairEquiv r q (Fin.succ 0) h1)
        (assocEquiv (pairMor r) q (pairMor ra) 0) ?_ ?_ _ _
        (compAt_postAt (pairMor r) q (pairMor ra) 0 G) rfl _ _ _ _
      all_goals exact Subtype.ext rfl
    · have h0 : ¬ q 0 = some 0 := fun e =>
        Fin.succ_ne_zero 0 (Option.some_injective _ (hj.symm.trans e))
      rw [pairCell_pos σ r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _),
        pairCell_pos σ r q (Fin.succ 0) hj (numbering _), pairCell_neg σ r q 0 h0]
      refine opAt_fuse_split_right σ ψ h (X := fun i => (DiscTuple.merge A r).obj X i.1)
        (X₀ := fun i => (DiscTuple.merge A r).obj X i.1)
          (X₁ := fun i => (DiscTuple.merge A r).obj X i.1)
        (X' := fun i => X i.1) (X₀' := fun i => X i.1) (X₁' := fun i => X i.1)
          (XP := fun i => X i.1)
        (fun _ => rfl) (fun _ => rfl) h' (fun _ => rfl) (fun _ => rfl)
          (pairNumbering r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _))
        (firstNumbering r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _))
          (pairNumbering r q (Fin.succ 0) hj (numbering _))
        (firstNumbering r q (Fin.succ 0) hj (numbering _)) (pairEquiv r q 0 h0)
        (assocEquiv (pairMor r) q (pairMor ra) 0) ?_ ?_ _ _
        (compAt_postAt (pairMor r) q (pairMor ra) 0 G) rfl _ _ _ _
      all_goals exact Subtype.ext rfl
  · have h0 : ¬ q 0 = some 0 := fun e => hy (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
    have h1 : ¬ q 0 = some (Fin.succ 0) := fun e => hy (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
    rw [pairCell_neg σ r _ 0 hy, pairCell_neg σ r q 0 h0, pairCell_neg σ r q _ h1]
    refine split_reindex σ ψ G (compFibre (pairMor r) q G) _ X (pairEquiv r q 0 h0)
      (pairEquiv r q _ h1) _ _ ?_ ?_ _ _ _ _ _ _ _ _ <;> exact fun i => Subtype.ext rfl

/-- A forgetting before, in the target of the splitting. -/
theorem split_drop (q : Fin (r + 1) → Option (Fin (ra + 2))) (G : ∀ j, Emb (Fibre q j))
    (X : Fin (r) → A) :
    dropCell σ r (fun i => (q i).bind (pairMor ra).index) 0 (postFibre (pairMor ra) q G) X ≪≫
        splitCell σ ψ q G ((DiscTuple.addUnit A r).obj X) =
      assocCast σ (dropMor r) q (pairMor ra) 0 G X ≪≫
        splitCell σ ψ (fun i => ((dropMor r).index i).bind q) (compFibre (dropMor r) q G) X ≪≫
          (dropCell σ r q 0 G X ⊗ᵢ dropCell σ r q (Fin.succ 0) G X) := by
  have h' := isBeside_split ra (fun i => ((dropMor r).index i).bind q) (compFibre (dropMor r) q G)
  have h := isBeside_split ra q G
  by_cases hy : (q 0).bind (pairMor ra).index = some 0
  · obtain ⟨j, hj, hjy⟩ := Option.bind_eq_some_iff.1 hy
    rcases (pairMor_index_eq_zero_iff ra j).1 hjy with rfl | rfl
    · have h1 : ¬ q 0 = some (Fin.succ 0) := fun e =>
        Fin.succ_ne_zero 0 (Option.some_injective _ (e.symm.trans hj))
      rw [dropCell_pos σ r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _),
        dropCell_pos σ r q 0 hj (numbering _), dropCell_neg σ r q (Fin.succ 0) h1]
      exact opAt_unit_split_left σ ψ h (X := fun i => (DiscTuple.addUnit A r).obj X i.1)
        (X₀ := fun i => (DiscTuple.addUnit A r).obj X i.1)
          (X₁ := fun i => (DiscTuple.addUnit A r).obj X i.1)
        (X' := fun i => X i.1) (X₀' := fun i => X i.1) (X₁' := fun i => X i.1)
          (XP := fun i => X i.1)
        (fun _ => rfl) (fun _ => rfl) h' (fun _ => rfl) (fun _ => rfl)
          (dropNumbering r (fun i => (q i).bind (pairMor ra).index) 0 (numbering _))
        (firstNumbering r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _))
          (dropNumbering r q 0 (numbering _))
        (firstNumbering r q 0 hj (numbering _)) (dropEquiv r q (Fin.succ 0) h1)
        (assocEquiv (dropMor r) q (pairMor ra) 0)
        (compAt_drop r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _)
          (postFibre (pairMor ra) q G))
        (dropLabel_eq r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _) X)
        (compAt_postAt (dropMor r) q (pairMor ra) 0 G) rfl
        (compAt_drop r q 0 hj (numbering _) G) (dropLabel_eq r q 0 hj (numbering _) X)
        (compAt_drop_of_ne r q (Fin.succ 0) h1 G) (dropLabel_eq_of_ne r q (Fin.succ 0) h1 X)
    · have h0 : ¬ q 0 = some 0 := fun e =>
        Fin.succ_ne_zero 0 (Option.some_injective _ (hj.symm.trans e))
      rw [dropCell_pos σ r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _),
        dropCell_pos σ r q (Fin.succ 0) hj (numbering _), dropCell_neg σ r q 0 h0]
      exact opAt_unit_split_right σ ψ h (X := fun i => (DiscTuple.addUnit A r).obj X i.1)
        (X₀ := fun i => (DiscTuple.addUnit A r).obj X i.1)
          (X₁ := fun i => (DiscTuple.addUnit A r).obj X i.1)
        (X' := fun i => X i.1) (X₀' := fun i => X i.1) (X₁' := fun i => X i.1)
          (XP := fun i => X i.1)
        (fun _ => rfl) (fun _ => rfl) h' (fun _ => rfl) (fun _ => rfl)
          (dropNumbering r (fun i => (q i).bind (pairMor ra).index) 0 (numbering _))
        (firstNumbering r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _))
          (dropNumbering r q (Fin.succ 0) (numbering _))
        (firstNumbering r q (Fin.succ 0) hj (numbering _)) (dropEquiv r q 0 h0)
        (assocEquiv (dropMor r) q (pairMor ra) 0)
        (compAt_drop r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _)
          (postFibre (pairMor ra) q G))
        (dropLabel_eq r (fun i => (q i).bind (pairMor ra).index) 0 hy (numbering _) X)
        (compAt_postAt (dropMor r) q (pairMor ra) 0 G) rfl
        (compAt_drop r q (Fin.succ 0) hj (numbering _) G)
          (dropLabel_eq r q (Fin.succ 0) hj (numbering _) X)
        (compAt_drop_of_ne r q 0 h0 G) (dropLabel_eq_of_ne r q 0 h0 X)
  · have h0 : ¬ q 0 = some 0 := fun e => hy (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
    have h1 : ¬ q 0 = some (Fin.succ 0) := fun e => hy (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
    rw [dropCell_neg σ r _ 0 hy, dropCell_neg σ r q 0 h0, dropCell_neg σ r q _ h1]
    refine split_reindex σ ψ G (compFibre (dropMor r) q G) _ X (dropEquiv r q 0 h0)
      (dropEquiv r q _ h1) _ _ ?_ ?_ _ _ _ _ _ _ _ _ <;> exact fun i => Subtype.ext rfl

end FactorizationHomology.Bridge.HalfPlane

end
