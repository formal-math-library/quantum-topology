/-
Splittings and forgettings at families indexed by finite types, and their commutation.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Value
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CastLaws
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Append

/-!
# Operations at families indexed by finite types

Splitting a disc is determined by the two discs inside it and forgetting one by the families alone,
whatever the numberings; operations in two discs commute.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.opAt_fuse_congr`, `opAt_unit_congr`: independence of the
  numberings.
* `HalfPlane.opAt_fuse_fuse`, `opAt_fuse_unit`, `opAt_unit_unit`: commutation.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

/-- A point of the disc. -/
abbrev centre : PlaneDisc := ⟨0, Metric.mem_ball_self one_pos⟩

variable {r : ℕ} {K L : Type} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L]

omit [DiscreteTopology K] in
/-- A disc of a family is known from one of its points. -/
theorem index_eq_of_apply_eq {e : Emb K} {i j : K} {z w : PlaneDisc}
    (h : e.1 (i, z) = e.1 (j, w)) : i = j :=
  congrArg Prod.fst (e.2.1.injective h)

/-- The discs of a splitting: the discs after the first two stay. -/
theorem pair_apply_succ {q' : Fin (r + 2) ≃ L} {q : Fin (r + 1) ≃ K} {e : Emb K} {e' : Emb L}
    (he : numbered q' e' = (DiscConfiguration.pair r).precomp (numbered q e)) (i : Fin r)
    (z : PlaneDisc) : e'.1 (q' i.succ.succ, z) = e.1 (q i.succ, z) :=
  (congrArg (fun x : Emb (Fin (r + 2)) => x.1 (i.succ.succ, z)) he).trans
    ((apply_whole_disc (numbered q e) i.succ z
      (by simp)).trans rfl)

/-- The discs of a splitting: the first two lie in the first. -/
theorem pair_apply_first {q' : Fin (r + 2) ≃ L} {q : Fin (r + 1) ≃ K} {e : Emb K} {e' : Emb L}
    (he : numbered q' e' = (DiscConfiguration.pair r).precomp (numbered q e)) (z : PlaneDisc) :
    (∃ w, e'.1 (q' 0, z) = e.1 (q 0, w)) ∧ ∃ w, e'.1 (q' (Fin.succ 0), z) = e.1 (q 0, w) :=
  ⟨⟨_, congrArg (fun x : Emb (Fin (r + 2)) => x.1 (0, z)) he⟩,
    ⟨_, congrArg (fun x : Emb (Fin (r + 2)) => x.1 (Fin.succ 0, z)) he⟩⟩

/-- The discs of a forgetting stay. -/
theorem drop_apply {q' : Fin r ≃ L} {q : Fin (r + 1) ≃ K} {e : Emb K} {e' : Emb L}
    (he : numbered q' e' = (DiscConfiguration.drop r).precomp (numbered q e)) (i : Fin r)
    (z : PlaneDisc) : e'.1 (q' i, z) = e.1 (q i.succ, z) :=
  (congrArg (fun x : Emb (Fin r) => x.1 (i, z)) he).trans
    ((apply_whole_disc (numbered q e) i.succ z (by simp)).trans rfl)

/-- A renumbering that fixes the first disc. -/
theorem exists_eq_fixFirst (π : Equiv.Perm (Fin (r + 1))) (h : π 0 = 0) :
    ∃ β : Equiv.Perm (Fin r), π = fixFirst β := by
  have hs : ∀ (τ : Equiv.Perm (Fin (r + 1))) (_ : τ 0 = 0) (i : Fin r), τ i.succ ≠ 0 :=
    fun τ hτ i hi => Fin.succ_ne_zero i (τ.injective (hi.trans hτ.symm))
  have h' : π.symm 0 = 0 := π.symm_apply_eq.2 h.symm
  refine ⟨⟨fun i => (π i.succ).pred (hs π h i), fun i => (π.symm i.succ).pred (hs π.symm h' i),
    fun i => by simp, fun i => by simp⟩, Equiv.ext fun i => ?_⟩
  induction i using Fin.cases with
  | zero => exact h
  | succ i => exact (Fin.succ_pred _ (hs π h i)).symm

/-- Numberings with the same split disc differ by a renumbering fixing it; with the same two discs
inside, those of the smaller discs differ by the same renumbering. -/
theorem exists_slide_fuse {p' q' : Fin (r + 2) ≃ L} {p q : Fin (r + 1) ≃ K} {e : Emb K}
    {e' : Emb L} (hp : numbered p' e' = (DiscConfiguration.pair r).precomp (numbered p e))
    (hq : numbered q' e' = (DiscConfiguration.pair r).precomp (numbered q e))
    (h₀ : q' 0 = p' 0) (h₁ : q' (Fin.succ 0) = p' (Fin.succ 0)) :
    ∃ β : Equiv.Perm (Fin r),
      q' = (fixFirst (fixFirst β)).trans p' ∧ q = (fixFirst β).trans p := by
  obtain ⟨⟨w, hw⟩, -⟩ := pair_apply_first hp centre
  obtain ⟨⟨w', hw'⟩, -⟩ := pair_apply_first hq centre
  rw [h₀] at hw'
  have h : q 0 = p 0 := index_eq_of_apply_eq (hw'.symm.trans hw)
  obtain ⟨β, hβ⟩ := exists_eq_fixFirst (q.trans p.symm) (p.symm_apply_eq.2 h)
  have hβ' : q = (fixFirst β).trans p := by
    rw [← hβ]
    ext i
    simp
  refine ⟨β, Equiv.ext (Fin.cases h₀ (Fin.cases h₁ fun i => ?_)), hβ'⟩
  refine index_eq_of_apply_eq (e := e') (z := centre) (w := centre)
    ((pair_apply_succ hq i centre).trans ?_)
  rw [hβ']
  exact (pair_apply_succ hp (β i) centre).symm

/-- Numberings of a forgetting differ by a renumbering fixing the forgotten disc. -/
theorem exists_slide_unit {p' q' : Fin r ≃ L} {p q : Fin (r + 1) ≃ K} {e : Emb K}
    {e' : Emb L} (hp : numbered p' e' = (DiscConfiguration.drop r).precomp (numbered p e))
    (hq : numbered q' e' = (DiscConfiguration.drop r).precomp (numbered q e)) :
    ∃ β : Equiv.Perm (Fin r), q' = β.trans p' ∧ q = (fixFirst β).trans p := by
  have h : p.symm (q 0) = 0 := by
    refine Classical.by_contradiction fun hne => ?_
    obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hne
    have h' := (drop_apply hp i centre).trans
      (congrArg (fun x => e.1 (x, centre)) ((p.symm_apply_eq.1 hi).symm))
    obtain ⟨j, hj⟩ := q'.surjective (p' i)
    rw [← hj] at h'
    exact Fin.succ_ne_zero j (q.injective
      (index_eq_of_apply_eq ((drop_apply hq j centre).symm.trans h')))
  obtain ⟨β, hβ⟩ := exists_eq_fixFirst (q.trans p.symm) h
  have hβ' : q = (fixFirst β).trans p := by
    rw [← hβ]
    ext i
    simp
  refine ⟨β, Equiv.ext fun i => ?_, hβ'⟩
  refine index_eq_of_apply_eq (e := e') (z := centre) (w := centre)
    ((drop_apply hq i centre).trans ?_)
  rw [hβ']
  exact (drop_apply hp (β i) centre).symm

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation) [Finite K] [Finite L]

/-- Splitting depends only on the two discs inside the split one. -/
theorem opAt_fuse_congr {p' q' : Fin (r + 2) ≃ L} {p q : Fin (r + 1) ≃ K} {e : Emb K}
    {e' : Emb L} {X : K → A} {X' : L → A}
    (hp : numbered p' e' = (DiscConfiguration.pair r).precomp (numbered p e))
    (hpX : (DiscTuple.merge A r).obj (X' ∘ p') = X ∘ p)
    (hq : numbered q' e' = (DiscConfiguration.pair r).precomp (numbered q e))
    (hqX : (DiscTuple.merge A r).obj (X' ∘ q') = X ∘ q)
    (h₀ : q' 0 = p' 0) (h₁ : q' (Fin.succ 0) = p' (Fin.succ 0)) :
    opAt σ (fuseOp σ r).op q' q hq hqX = opAt σ (fuseOp σ r).op p' p hp hpX := by
  obtain ⟨β, rfl, rfl⟩ := exists_slide_fuse hp hq h₀ h₁
  exact opAt_slide σ _ (σ.fuseOperation_slides β) p' p hp hpX hq hqX

/-- Forgetting does not depend on the numberings. -/
theorem opAt_unit_congr {p' q' : Fin r ≃ L} {p q : Fin (r + 1) ≃ K} {e : Emb K}
    {e' : Emb L} {X : K → A} {X' : L → A}
    (hp : numbered p' e' = (DiscConfiguration.drop r).precomp (numbered p e))
    (hpX : (DiscTuple.addUnit A r).obj (X' ∘ p') = X ∘ p)
    (hq : numbered q' e' = (DiscConfiguration.drop r).precomp (numbered q e))
    (hqX : (DiscTuple.addUnit A r).obj (X' ∘ q') = X ∘ q) :
    opAt σ (unitOp σ r).op q' q hq hqX = opAt σ (unitOp σ r).op p' p hp hpX := by
  obtain ⟨β, rfl, rfl⟩ := exists_slide_unit hp hq
  exact opAt_slide σ _ (σ.unitOperation_slides β) p' p hp hpX hq hqX


omit [Finite K] in
/-- Families numbered with a renumbering. -/
theorem numbered_eq_relabel {τ : Equiv.Perm (Fin r)} {q q' : Fin r ≃ K} (h : q' = τ.trans q)
    (e : Emb K) : numbered q' e = (DiscConfiguration.relabel τ).precomp (numbered q e) := by
  subst h
  exact (relabel_precomp_eq_select τ (numbered q e)).symm

omit [Finite K] [TopologicalSpace K] [DiscreteTopology K] [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Labels numbered with a renumbering. -/
theorem comp_eq_comp_relabel {τ : Equiv.Perm (Fin r)} {q q' : Fin r ≃ K} (h : q' = τ.trans q)
    (X : K → A) : X ∘ q' = (X ∘ q) ∘ τ := by
  subst h
  rfl

/-- Values computed at numberings that differ by a renumbering differ by a move. -/
theorem atNumbering_trans_symm {τ : Equiv.Perm (Fin r)} {q q' : Fin r ≃ K} (h : q' = τ.trans q)
    (e : Emb K) (X : K → A) :
    atNumbering σ q' e X ≪≫ (atNumbering σ q e X).symm =
      σ.move τ (numbered_eq_relabel h e) (comp_eq_comp_relabel h X) := by
  subst h
  rw [← renumber_atNumbering σ τ q e X, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rfl

omit [Finite K] [Finite L] [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L] in
/-- Splittings in two discs commute, at general labels. -/
theorem fuse_fuse_labels {eB eS : DiscEmbeddings orientation (r + 2)}
    {x x₁ : DiscEmbeddings orientation (r + 4)} {y₀ y₁ y₂ z₀ : DiscEmbeddings orientation (r + 3)}
    {Z Z' : Fin (r + 4) → A} {Z₁ Z₂ W₁ W₂ : Fin (r + 3) → A}
    {Z₃ W₃ : Fin (r + 2) → A}
    (hy₀ : y₀ = (DiscConfiguration.pair (r + 1)).precomp eB)
    (hy₁ : y₁ = (DiscConfiguration.relabel (swapOuter r)).precomp y₀)
    (hx : x = (DiscConfiguration.pair (r + 2)).precomp y₁)
    (hS : eS = (DiscConfiguration.relabel (swapFirst r)).precomp eB)
    (hz₀ : z₀ = (DiscConfiguration.pair (r + 1)).precomp eS)
    (hy₂ : y₂ = (DiscConfiguration.relabel (swapOuter r)).precomp z₀)
    (hx₁ : x₁ = (DiscConfiguration.pair (r + 2)).precomp y₂)
    (he : x = (DiscConfiguration.relabel (reverseFour r)).precomp x₁)
    (hZ₁ : (DiscTuple.merge A (r + 2)).obj Z = Z₁) (hm₁ : Z₁ = Z₂ ∘ swapOuter r)
    (hZ₂ : (DiscTuple.merge A (r + 1)).obj Z₂ = Z₃) (hm : Z = Z' ∘ reverseFour r)
    (hW₁ : (DiscTuple.merge A (r + 2)).obj Z' = W₁) (hm₂ : W₁ = W₂ ∘ swapOuter r)
    (hW₂ : (DiscTuple.merge A (r + 1)).obj W₂ = W₃) (hm₃ : W₃ = Z₃ ∘ swapFirst r) :
    (σ.value.cast hx rfl ≪≫ DiscValue.fuseAt σ.fuse y₁ Z ≪≫ σ.value.cast rfl hZ₁) ≪≫
      σ.move (swapOuter r) hy₁ hm₁ ≪≫
        σ.value.cast hy₀ rfl ≪≫ DiscValue.fuseAt σ.fuse eB Z₂ ≪≫ σ.value.cast rfl hZ₂ =
      σ.move (reverseFour r) he hm ≪≫
        (σ.value.cast hx₁ rfl ≪≫ DiscValue.fuseAt σ.fuse y₂ Z' ≪≫ σ.value.cast rfl hW₁) ≪≫
      σ.move (swapOuter r) hy₂ hm₂ ≪≫
        (σ.value.cast hz₀ rfl ≪≫ DiscValue.fuseAt σ.fuse eS W₂ ≪≫ σ.value.cast rfl hW₂) ≪≫
      σ.move (swapFirst r) hS hm₃ := by
  subst hZ₁ hW₁ hZ₂ hW₂
  obtain ⟨a, b, c, d, T, rfl⟩ : ∃ a b c d T,
      Z = Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))) :=
    ⟨Z 0, Z 1, Z (Fin.succ (Fin.succ 0)), Z (Fin.succ (Fin.succ (Fin.succ 0))),
      fun i => Z i.succ.succ.succ.succ,
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))⟩
  obtain rfl : Z₂ = Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) :=
    funext fun i => by
      obtain ⟨j, rfl⟩ := (swapOuter r).surjective i
      exact (congrFun hm₁ j).symm.trans
        (congrFun (DiscTuple.cons_swapOuter (a ⊗ b) c d T) j)
  obtain rfl : Z' = Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) :=
    funext fun i => by
      obtain ⟨j, rfl⟩ := (reverseFour r).surjective i
      exact (congrFun hm j).symm.trans
        (congrFun (DiscTuple.cons_reverseFour a b c d T) j)
  obtain rfl : W₂ = Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) :=
    funext fun i => by
      obtain ⟨j, rfl⟩ := (swapOuter r).surjective i
      exact (congrFun hm₂ j).symm.trans
        (congrFun (DiscTuple.cons_swapOuter (d ⊗ c) b a T) j)
  simp only [DiscCocone.cast_refl, Iso.trans_refl]
  exact σ.fuse_fuse_cast rfl rfl rfl a b c d T hy₀ hy₁ hx hS hz₀ hy₂ hx₁ he hm₁ hm hm₂ hm₃

variable {N K' : Type} [TopologicalSpace N] [DiscreteTopology N] [Finite N] [TopologicalSpace K']
  [DiscreteTopology K'] [Finite K']

/-- Two splittings in two discs, at numberings related as in the standard configurations. -/
theorem opAt_fuse_fuse_standard (ν : Fin (r + 4) ≃ L) (q₁ : Fin (r + 3) ≃ K)
    (q₁' : Fin (r + 3) ≃ K') (q₂ : Fin (r + 2) ≃ N) {e : Emb L} {e₁ : Emb K} {e₁' : Emb K'}
    {e₂ : Emb N} {X : L → A} {X₁ : K → A} {X₁' : K' → A} {X₂ : N → A}
    (h₁ : numbered ν e = (DiscConfiguration.pair (r + 2)).precomp (numbered q₁ e₁))
    (hX₁ : (DiscTuple.merge A (r + 2)).obj (X ∘ ν) = X₁ ∘ q₁)
    (h₂ : numbered (Equiv.trans (swapOuter r) q₁) e₁ =
      (DiscConfiguration.pair (r + 1)).precomp (numbered q₂ e₂))
    (hX₂ : (DiscTuple.merge A (r + 1)).obj (X₁ ∘ Equiv.trans (swapOuter r) q₁) = X₂ ∘ q₂)
    (h₁' : numbered (Equiv.trans (reverseFour r) ν) e =
      (DiscConfiguration.pair (r + 2)).precomp (numbered q₁' e₁'))
    (hX₁' : (DiscTuple.merge A (r + 2)).obj (X ∘ Equiv.trans (reverseFour r) ν) = X₁' ∘ q₁')
    (h₂' : numbered (Equiv.trans (swapOuter r) q₁') e₁' = (DiscConfiguration.pair (r + 1)).precomp
      (numbered (Equiv.trans (swapFirst r) q₂) e₂))
    (hX₂' : (DiscTuple.merge A (r + 1)).obj (X₁' ∘ Equiv.trans (swapOuter r) q₁') =
      X₂ ∘ Equiv.trans (swapFirst r) q₂) :
    opAt σ (fuseOp σ (r + 2)).op ν q₁ h₁ hX₁ ≪≫
        opAt σ (fuseOp σ (r + 1)).op (Equiv.trans (swapOuter r) q₁) q₂ h₂ hX₂ =
      opAt σ (fuseOp σ (r + 2)).op (Equiv.trans (reverseFour r) ν) q₁' h₁' hX₁' ≪≫
        opAt σ (fuseOp σ (r + 1)).op (Equiv.trans (swapOuter r) q₁')
          (Equiv.trans (swapFirst r) q₂) h₂' hX₂' := by
  have tt : ∀ {n : ℕ} {M : Type} (τ : Equiv.Perm (Fin n)) (q : Fin n ≃ M),
      (∀ i, τ (τ i) = i) → q = Equiv.trans τ (Equiv.trans τ q) :=
    fun τ q h => Equiv.ext fun i => (congrArg q (h i)).symm
  have so : ∀ i, swapOuter r (swapOuter r i) = i :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have ro : ∀ i, reverseFour r (reverseFour r i) = i :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  have a := atNumbering_trans_symm σ (tt _ q₁ so) e₁ X₁
  have a' := atNumbering_trans_symm σ (tt _ q₁' so) e₁' X₁'
  have b := atNumbering_trans_symm σ (tt _ ν ro) e X
  have c := atNumbering_trans_symm σ (τ := swapFirst r) (q := q₂) rfl e₂ X₂
  have l := fuse_fuse_labels σ h₂ (numbered_eq_relabel (tt _ q₁ so) e₁) h₁
    (numbered_eq_relabel (q := q₂) (rfl : Equiv.trans (swapFirst r) q₂ = _) e₂) h₂'
    (numbered_eq_relabel (tt _ q₁' so) e₁') h₁' (numbered_eq_relabel (tt _ ν ro) e)
    hX₁ (comp_eq_comp_relabel (tt _ q₁ so) X₁) hX₂ (comp_eq_comp_relabel (tt _ ν ro) X)
    hX₁' (comp_eq_comp_relabel (tt _ q₁' so) X₁') hX₂'
    (comp_eq_comp_relabel (q := q₂) (rfl : Equiv.trans (swapFirst r) q₂ = _) X₂)
  have key : ∀ {Z Z' P₁ P₂ S₁ S₁' P₁' P₂' T T' Q₁ Q₂ U U' Q₁' Q₂' V W₁ W₁' W : E}
      (aν : Z ≅ W) (aν' : Z' ≅ W) (c : Z ≅ P₁) (o : P₁ ≅ P₂) (c' : P₂ ≅ S₁) (b₁ : S₁ ≅ W₁)
      (bτ : S₁' ≅ W₁) (i : S₁' ≅ Q₁) (g : Q₁ ≅ Q₂) (i' : Q₂ ≅ U) (b₂ : U ≅ V)
      (u : Z' ≅ P₁') (f : P₁' ≅ P₂') (u' : P₂' ≅ T) (d₁ : T ≅ W₁') (dτ : T' ≅ W₁')
      (j : T' ≅ Q₁') (g' : Q₁' ≅ Q₂') (j' : Q₂' ≅ U') (d₂ : U' ≅ V)
      (m : S₁ ≅ S₁') (ρ : Z ≅ Z') (m' : T ≅ T') (s : U' ≅ U),
      b₁ ≪≫ bτ.symm = m → d₁ ≪≫ dτ.symm = m' → aν ≪≫ aν'.symm = ρ → d₂ ≪≫ b₂.symm = s →
      (c ≪≫ o ≪≫ c') ≪≫ m ≪≫ i ≪≫ g ≪≫ i' =
        ρ ≪≫ (u ≪≫ f ≪≫ u') ≪≫ m' ≪≫ (j ≪≫ g' ≪≫ j') ≪≫ s →
      (aν.symm ≪≫ c ≪≫ o ≪≫ c' ≪≫ b₁) ≪≫ bτ.symm ≪≫ i ≪≫ g ≪≫ i' ≪≫ b₂ =
        (aν'.symm ≪≫ u ≪≫ f ≪≫ u' ≪≫ d₁) ≪≫ dτ.symm ≪≫ j ≪≫ g' ≪≫ j' ≪≫ d₂ := by
    intro Z Z' P₁ P₂ S₁ S₁' P₁' P₂' T T' Q₁ Q₂ U U' Q₁' Q₂' V W₁ W₁' W aν aν' c o c' b₁ bτ i g i'
      b₂ u f u' d₁ dτ j g' j' d₂ m ρ m' s hm hm' hρ hs h
    subst hm hm' hρ hs
    refine Iso.ext ?_
    replace h := congrArg Iso.hom h
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h ⊢
    rw [reassoc_of% h]
    simp
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a a' b c l

omit [Finite K] [Finite L] in
/-- A splitting at renumbered numberings. -/
theorem numbered_fuse_slide {p' : Fin (r + 2) ≃ L} {p : Fin (r + 1) ≃ K} {e : Emb K} {e' : Emb L}
    (hp : numbered p' e' = (DiscConfiguration.pair r).precomp (numbered p e))
    (β : Equiv.Perm (Fin r)) :
    numbered (Equiv.trans (fixFirst (fixFirst β)) p') e' =
      (DiscConfiguration.pair r).precomp (numbered (Equiv.trans (fixFirst β) p) e) := by
  rw [numbered_eq_relabel (q := p') rfl, numbered_eq_relabel (q := p) rfl, hp]
  exact DiscConfiguration.pair_relabel β _

omit [Finite K] [Finite L] [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels of a splitting at renumbered numberings. -/
theorem merge_comp_slide {p' : Fin (r + 2) ≃ L} {p : Fin (r + 1) ≃ K} {X : K → A} {X' : L → A}
    (hp : (DiscTuple.merge A r).obj (X' ∘ p') = X ∘ p) (β : Equiv.Perm (Fin r)) :
    (DiscTuple.merge A r).obj (X' ∘ Equiv.trans (fixFirst (fixFirst β)) p') =
      X ∘ Equiv.trans (fixFirst β) p :=
  (DiscTuple.merge_fixFirst β (X' ∘ p')).trans (congrArg (fun f => f ∘ fixFirst β) hp)

omit [Finite L] [TopologicalSpace L] [DiscreteTopology L] in
/-- A renumbering between two numberings with the same first two members. -/
theorem exists_eq_fixFirst_twice (q' p' : Fin (r + 2) ≃ L) (h₀ : q' 0 = p' 0)
    (h₁ : q' (Fin.succ 0) = p' (Fin.succ 0)) :
    ∃ β : Equiv.Perm (Fin r), q' = Equiv.trans (fixFirst (fixFirst β)) p' := by
  obtain ⟨γ, hγ⟩ := exists_eq_fixFirst (q'.trans p'.symm) (p'.symm_apply_eq.2 h₀)
  have h : γ 0 = 0 := Fin.succ_injective _ ((congrArg (fun π : Equiv.Perm (Fin (r + 2)) =>
    π (Fin.succ 0)) hγ).symm.trans (p'.symm_apply_eq.2 h₁))
  obtain ⟨β, rfl⟩ := exists_eq_fixFirst γ h
  refine ⟨β, ?_⟩
  rw [← hγ]
  ext i
  simp

/-- Two splittings in two discs commute. -/
theorem opAt_fuse_fuse {p₁' : Fin (r + 4) ≃ L} {p₁ : Fin (r + 3) ≃ K} {p₂' : Fin (r + 3) ≃ K}
    {p₂ : Fin (r + 2) ≃ N} {s₁' : Fin (r + 4) ≃ L} {s₁ : Fin (r + 3) ≃ K'}
    {s₂' : Fin (r + 3) ≃ K'} {s₂ : Fin (r + 2) ≃ N} {e : Emb L} {e₁ : Emb K} {e₁' : Emb K'}
    {e₂ : Emb N} {X : L → A} {X₁ : K → A} {X₁' : K' → A} {X₂ : N → A}
    (h₁ : numbered p₁' e = (DiscConfiguration.pair (r + 2)).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.merge A (r + 2)).obj (X ∘ p₁') = X₁ ∘ p₁)
    (h₂ : numbered p₂' e₁ = (DiscConfiguration.pair (r + 1)).precomp (numbered p₂ e₂))
    (hX₂ : (DiscTuple.merge A (r + 1)).obj (X₁ ∘ p₂') = X₂ ∘ p₂)
    (h₁' : numbered s₁' e = (DiscConfiguration.pair (r + 2)).precomp (numbered s₁ e₁'))
    (hX₁' : (DiscTuple.merge A (r + 2)).obj (X ∘ s₁') = X₁' ∘ s₁)
    (h₂' : numbered s₂' e₁' = (DiscConfiguration.pair (r + 1)).precomp (numbered s₂ e₂))
    (hX₂' : (DiscTuple.merge A (r + 1)).obj (X₁' ∘ s₂') = X₂ ∘ s₂)
    {c d a b : Fin (r + 2)} (hd₀ : p₂' 0 = p₁ d.succ) (hc₁ : p₂' (Fin.succ 0) = p₁ c.succ)
    (hd : s₁' 0 = p₁' d.succ.succ) (hc : s₁' (Fin.succ 0) = p₁' c.succ.succ)
    (ha₀ : s₂' 0 = s₁ a.succ) (hb₁ : s₂' (Fin.succ 0) = s₁ b.succ)
    (ha : s₁' a.succ.succ = p₁' 0) (hb : s₁' b.succ.succ = p₁' (Fin.succ 0)) :
    opAt σ (fuseOp σ (r + 2)).op p₁' p₁ h₁ hX₁ ≪≫ opAt σ (fuseOp σ (r + 1)).op p₂' p₂ h₂ hX₂ =
      opAt σ (fuseOp σ (r + 2)).op s₁' s₁ h₁' hX₁' ≪≫
        opAt σ (fuseOp σ (r + 1)).op s₂' s₂ h₂' hX₂' := by
  have hcd : d ≠ c := fun h => by
    subst h
    exact Fin.succ_ne_zero (0 : Fin (r + 3)) (s₁'.injective (hd.trans hc.symm)).symm
  let σ₁ : Equiv.Perm (Fin (r + 2)) := Equiv.swap 0 c
  let π : Equiv.Perm (Fin (r + 2)) := (Equiv.swap (Fin.succ 0) (σ₁ d)).trans σ₁
  have hπ₀ : π 0 = c := by
    have h : (0 : Fin (r + 2)) ≠ σ₁ d := fun h => hcd
      (σ₁.injective (h.symm.trans (Equiv.swap_apply_right 0 c).symm))
    show σ₁ (Equiv.swap (Fin.succ 0) (σ₁ d) 0) = c
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (0 : Fin (r + 1))).symm h]
    exact Equiv.swap_apply_left 0 c
  have hπ₁ : π (Fin.succ 0) = d := by
    show σ₁ (Equiv.swap (Fin.succ 0) (σ₁ d) (Fin.succ 0)) = d
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_self 0 c d
  let ν : Fin (r + 4) ≃ L := Equiv.trans (fixFirst (fixFirst π)) p₁'
  let q₁ : Fin (r + 3) ≃ K := Equiv.trans (fixFirst π) p₁
  have g₁ : numbered ν e = _ := numbered_fuse_slide h₁ π
  have gX₁ : _ = X₁ ∘ q₁ := merge_comp_slide hX₁ π
  obtain ⟨β, hβ⟩ := exists_eq_fixFirst_twice (Equiv.trans (swapOuter r) q₁) p₂'
    ((congrArg (fun x => p₁ (Fin.succ x)) hπ₁).trans hd₀.symm)
    ((congrArg (fun x => p₁ (Fin.succ x)) hπ₀).trans hc₁.symm)
  let q₂ : Fin (r + 2) ≃ N := Equiv.trans (fixFirst β) p₂
  have g₂ : numbered (Equiv.trans (swapOuter r) q₁) e₁ =
      (DiscConfiguration.pair (r + 1)).precomp (numbered q₂ e₂) := by
    rw [hβ]
    exact numbered_fuse_slide h₂ β
  have gX₂ : (DiscTuple.merge A (r + 1)).obj (X₁ ∘ Equiv.trans (swapOuter r) q₁) = X₂ ∘ q₂ := by
    rw [hβ]
    exact merge_comp_slide hX₂ β
  obtain ⟨β', hβ'⟩ := exists_eq_fixFirst_twice (Equiv.trans (reverseFour r) ν) s₁'
    ((congrArg (fun x => p₁' (Fin.succ (Fin.succ x))) hπ₁).trans hd.symm)
    ((congrArg (fun x => p₁' (Fin.succ (Fin.succ x))) hπ₀).trans hc.symm)
  let q₁' : Fin (r + 3) ≃ K' := Equiv.trans (fixFirst β') s₁
  have g₁' : numbered (Equiv.trans (reverseFour r) ν) e =
      (DiscConfiguration.pair (r + 2)).precomp (numbered q₁' e₁') := by
    rw [hβ']
    exact numbered_fuse_slide h₁' β'
  have gX₁' : (DiscTuple.merge A (r + 2)).obj (X ∘ Equiv.trans (reverseFour r) ν) =
      X₁' ∘ q₁' := by
    rw [hβ']
    exact merge_comp_slide hX₁' β'
  have hS : s₂ 0 = q₂ (Fin.succ 0) := by
    obtain ⟨⟨w, hw⟩, -⟩ := pair_apply_first g₁ centre
    obtain ⟨⟨w', hw'⟩, -⟩ := pair_apply_first h₂' centre
    refine index_eq_of_apply_eq (e := e₂) (z := w') (w := w) (Eq.trans ?_ ((hw.trans
      ((congrArg (fun x => e₁.1 (x, w)) rfl).trans (pair_apply_succ g₂ 0 w)))))
    refine hw'.symm.trans ((congrArg (fun x => e₁'.1 (x, centre)) ha₀).trans ?_)
    exact (pair_apply_succ h₁' a centre).symm.trans (congrArg (fun x => e.1 (x, centre)) ha)
  obtain ⟨β'', hβ''⟩ := exists_eq_fixFirst ((Equiv.trans (swapFirst r) q₂).trans s₂.symm)
    (s₂.symm_apply_eq.2 hS.symm)
  have hS' : Equiv.trans (swapFirst r) q₂ = Equiv.trans (fixFirst β'') s₂ := by
    rw [← hβ'']
    ext i
    simp
  have g₂' := numbered_fuse_slide h₂' β''
  rw [← hS'] at g₂'
  have hQ : Equiv.trans (fixFirst (fixFirst β'')) s₂' = Equiv.trans (swapOuter r) q₁' := by
    have hb' : ∀ i, Equiv.trans (reverseFour r) ν i.succ.succ = s₁' (β' i).succ.succ := fun i =>
      congrArg (fun E : Fin (r + 4) ≃ L => E i.succ.succ) hβ'
    refine Equiv.ext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))
    · exact ha₀.trans (congrArg (fun x => s₁ (Fin.succ x))
        (Fin.succ_injective _ (Fin.succ_injective _ (s₁'.injective
          (ha.trans (hb' (Fin.succ 0)))))))
    · exact hb₁.trans (congrArg (fun x => s₁ (Fin.succ x))
        (Fin.succ_injective _ (Fin.succ_injective _ (s₁'.injective (hb.trans (hb' 0))))))
    · obtain ⟨⟨w, hw⟩, -⟩ := pair_apply_first g₁' centre
      obtain ⟨⟨w', hw'⟩, -⟩ := pair_apply_first g₂ centre
      refine index_eq_of_apply_eq (e := e₁') ((pair_apply_succ g₂' 0 w').trans
        (hw'.symm.trans ((pair_apply_succ g₁ (Fin.succ 0) centre).symm.trans hw)))
    · refine index_eq_of_apply_eq (e := e₁') (z := centre) (w := centre)
        ((pair_apply_succ g₂' i.succ centre).trans ?_)
      exact ((pair_apply_succ g₁ i.succ.succ centre).trans
        (pair_apply_succ g₂ i.succ centre)).symm.trans
          (pair_apply_succ g₁' i.succ.succ centre)
  rw [hQ] at g₂'
  have gX₂' : (DiscTuple.merge A (r + 1)).obj (X₁' ∘ Equiv.trans (swapOuter r) q₁') =
      X₂ ∘ Equiv.trans (swapFirst r) q₂ := by
    rw [← hQ, hS']
    exact merge_comp_slide hX₂' β''
  rw [← opAt_fuse_congr σ h₁ hX₁ g₁ gX₁ rfl rfl,
    ← opAt_fuse_congr σ h₂ hX₂ g₂ gX₂
      ((congrArg (fun E : Fin (r + 3) ≃ K => E 0) hβ).trans rfl)
      ((congrArg (fun E : Fin (r + 3) ≃ K => E (Fin.succ 0)) hβ).trans rfl),
    ← opAt_fuse_congr σ h₁' hX₁' g₁' gX₁'
      ((congrArg (fun E : Fin (r + 4) ≃ L => E 0) hβ').trans rfl)
      ((congrArg (fun E : Fin (r + 4) ≃ L => E (Fin.succ 0)) hβ').trans rfl),
    ← opAt_fuse_congr σ h₂' hX₂' g₂' gX₂'
      ((congrArg (fun E : Fin (r + 3) ≃ K' => E 0) hQ.symm).trans rfl)
      ((congrArg (fun E : Fin (r + 3) ≃ K' => E (Fin.succ 0)) hQ.symm).trans rfl)]
  exact opAt_fuse_fuse_standard σ ν q₁ q₁' q₂ g₁ gX₁ g₂ gX₂ g₁' gX₁' g₂' gX₂'

omit [Finite K] [Finite L] [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L] in
/-- Splitting and forgetting commute, at general labels. -/
theorem fuse_unit_labels {eB eS : DiscEmbeddings orientation (r + 2)}
    {y₀ : DiscEmbeddings orientation (r + 1)} {x x₁ : DiscEmbeddings orientation (r + 2)}
    {z₀ z₁ : DiscEmbeddings orientation (r + 3)} {Z Z' : Fin (r + 2) → A} {Z₁ : Fin (r + 1) → A}
    {Z₂ Z₃ : Fin (r + 2) → A} {W₁ W₂ : Fin (r + 3) → A}
    (hS : eS = (DiscConfiguration.relabel (swapFirst r)).precomp eB)
    (hy₀ : y₀ = (DiscConfiguration.drop (r + 1)).precomp eS)
    (hx : x = (DiscConfiguration.pair r).precomp y₀)
    (hz₀ : z₀ = (DiscConfiguration.pair (r + 1)).precomp eB)
    (hz₁ : z₁ = (DiscConfiguration.relabel (swapOuter r)).precomp z₀)
    (hx₁ : x₁ = (DiscConfiguration.drop (r + 2)).precomp z₁)
    (he : x = (DiscConfiguration.relabel (swapFirst r)).precomp x₁)
    (hZ₁ : (DiscTuple.merge A r).obj Z = Z₁) (hZ₂ : Fin.cons (𝟙_ A) Z₁ = Z₂)
    (hm₁ : Z₂ = Z₃ ∘ swapFirst r) (hm : Z = Z' ∘ swapFirst r)
    (hW₁ : Fin.cons (𝟙_ A) Z' = W₁) (hm₂ : W₁ = W₂ ∘ swapOuter r)
    (hW₂ : (DiscTuple.merge A (r + 1)).obj W₂ = Z₃) :
    (σ.value.cast hx rfl ≪≫ DiscValue.fuseAt σ.fuse y₀ Z ≪≫ σ.value.cast rfl hZ₁) ≪≫
        (σ.value.cast hy₀ rfl ≪≫ DiscValue.unitAt σ.unit eS Z₁ ≪≫ σ.value.cast rfl hZ₂) ≪≫
          σ.move (swapFirst r) hS hm₁ =
      σ.move (swapFirst r) he hm ≪≫
        (σ.value.cast hx₁ rfl ≪≫ DiscValue.unitAt σ.unit z₁ Z' ≪≫ σ.value.cast rfl hW₁) ≪≫
        σ.move (swapOuter r) hz₁ hm₂ ≪≫
          σ.value.cast hz₀ rfl ≪≫ DiscValue.fuseAt σ.fuse eB W₂ ≪≫ σ.value.cast rfl hW₂ := by
  subst hZ₁ hZ₂ hW₁ hW₂
  obtain ⟨a, b, T, rfl⟩ : ∃ a b T, Z = Fin.cons a (Fin.cons b T) :=
    ⟨Z 0, Z 1, fun i => Z i.succ.succ,
      funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
  obtain rfl : Z' = Fin.cons b (Fin.cons a T) :=
    funext fun i => by
      obtain ⟨j, rfl⟩ := (swapFirst r).surjective i
      exact (congrFun hm j).symm.trans (congrFun (DiscTuple.cons_swapFirst a b T) j)
  obtain rfl : W₂ = Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)) :=
    funext fun i => by
      obtain ⟨j, rfl⟩ := (swapOuter r).surjective i
      exact (congrFun hm₂ j).symm.trans (congrFun (DiscTuple.cons_swapOuter (𝟙_ A) b a T) j)
  simp only [DiscCocone.cast_refl, Iso.trans_refl]
  exact σ.fuse_unit_cast rfl rfl a b T hS hy₀ hx hz₀ hz₁ hx₁ he hm₁ hm hm₂

/-- A splitting and a forgetting, at numberings related as in the standard configurations. -/
theorem opAt_fuse_unit_standard (ν : Fin (r + 2) ≃ L) (q₁ : Fin (r + 1) ≃ K)
    (q₁' : Fin (r + 3) ≃ K') (q₂ : Fin (r + 2) ≃ N) {e : Emb L} {e₁ : Emb K} {e₁' : Emb K'}
    {e₂ : Emb N} {X : L → A} {X₁ : K → A} {X₁' : K' → A} {X₂ : N → A}
    (h₁ : numbered ν e = (DiscConfiguration.pair r).precomp (numbered q₁ e₁))
    (hX₁ : (DiscTuple.merge A r).obj (X ∘ ν) = X₁ ∘ q₁)
    (h₂ : numbered q₁ e₁ =
      (DiscConfiguration.drop (r + 1)).precomp (numbered (Equiv.trans (swapFirst r) q₂) e₂))
    (hX₂ : (DiscTuple.addUnit A (r + 1)).obj (X₁ ∘ q₁) = X₂ ∘ Equiv.trans (swapFirst r) q₂)
    (h₁' : numbered (Equiv.trans (swapFirst r) ν) e =
      (DiscConfiguration.drop (r + 2)).precomp (numbered q₁' e₁'))
    (hX₁' : (DiscTuple.addUnit A (r + 2)).obj (X ∘ Equiv.trans (swapFirst r) ν) = X₁' ∘ q₁')
    (h₂' : numbered (Equiv.trans (swapOuter r) q₁') e₁' =
      (DiscConfiguration.pair (r + 1)).precomp (numbered q₂ e₂))
    (hX₂' : (DiscTuple.merge A (r + 1)).obj (X₁' ∘ Equiv.trans (swapOuter r) q₁') = X₂ ∘ q₂) :
    opAt σ (fuseOp σ r).op ν q₁ h₁ hX₁ ≪≫
        opAt σ (unitOp σ (r + 1)).op q₁ (Equiv.trans (swapFirst r) q₂) h₂ hX₂ =
      opAt σ (unitOp σ (r + 2)).op (Equiv.trans (swapFirst r) ν) q₁' h₁' hX₁' ≪≫
        opAt σ (fuseOp σ (r + 1)).op (Equiv.trans (swapOuter r) q₁') q₂ h₂' hX₂' := by
  have tt : ∀ {n : ℕ} {M : Type} (τ : Equiv.Perm (Fin n)) (q : Fin n ≃ M),
      (∀ i, τ (τ i) = i) → q = Equiv.trans τ (Equiv.trans τ q) :=
    fun τ q h => Equiv.ext fun i => (congrArg q (h i)).symm
  have so : ∀ i, swapOuter r (swapOuter r i) = i :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  have fo : ∀ i, swapFirst r (swapFirst r i) = i := Fin.cases rfl (Fin.cases rfl fun _ => rfl)
  have a' := atNumbering_trans_symm σ (tt _ q₁' so) e₁' X₁'
  have b := atNumbering_trans_symm σ (tt _ ν fo) e X
  have c := atNumbering_trans_symm σ (τ := swapFirst r) (q := q₂) rfl e₂ X₂
  have l := fuse_unit_labels σ
    (numbered_eq_relabel (q := q₂) (rfl : Equiv.trans (swapFirst r) q₂ = _) e₂) h₂ h₁ h₂'
    (numbered_eq_relabel (tt _ q₁' so) e₁') h₁' (numbered_eq_relabel (tt _ ν fo) e) hX₁ hX₂
    (comp_eq_comp_relabel (q := q₂) (rfl : Equiv.trans (swapFirst r) q₂ = _) X₂)
    (comp_eq_comp_relabel (tt _ ν fo) X) hX₁' (comp_eq_comp_relabel (tt _ q₁' so) X₁') hX₂'
  have key : ∀ {Z Z' P₁ P₂ S₁ Q₁ Q₂ U U' P₁' P₂' T T' Q₁' Q₂' V W₁ W₁' W : E}
      (aν : Z ≅ W) (aν' : Z' ≅ W) (c : Z ≅ P₁) (o : P₁ ≅ P₂) (c' : P₂ ≅ S₁) (b₁ : S₁ ≅ W₁)
      (i : S₁ ≅ Q₁) (g : Q₁ ≅ Q₂) (i' : Q₂ ≅ U) (b₂ : U ≅ V)
      (u : Z' ≅ P₁') (f : P₁' ≅ P₂') (u' : P₂' ≅ T) (d₁ : T ≅ W₁') (dτ : T' ≅ W₁')
      (j : T' ≅ Q₁') (g' : Q₁' ≅ Q₂') (j' : Q₂' ≅ U') (d₂ : U' ≅ V)
      (ρ : Z ≅ Z') (m' : T ≅ T') (s : U ≅ U'),
      d₁ ≪≫ dτ.symm = m' → aν ≪≫ aν'.symm = ρ → b₂ ≪≫ d₂.symm = s →
      (c ≪≫ o ≪≫ c') ≪≫ (i ≪≫ g ≪≫ i') ≪≫ s =
        ρ ≪≫ (u ≪≫ f ≪≫ u') ≪≫ m' ≪≫ j ≪≫ g' ≪≫ j' →
      (aν.symm ≪≫ c ≪≫ o ≪≫ c' ≪≫ b₁) ≪≫ b₁.symm ≪≫ i ≪≫ g ≪≫ i' ≪≫ b₂ =
        (aν'.symm ≪≫ u ≪≫ f ≪≫ u' ≪≫ d₁) ≪≫ dτ.symm ≪≫ j ≪≫ g' ≪≫ j' ≪≫ d₂ := by
    intro Z Z' P₁ P₂ S₁ Q₁ Q₂ U U' P₁' P₂' T T' Q₁' Q₂' V W₁ W₁' W aν aν' c o c' b₁ i g i' b₂
      u f u' d₁ dτ j g' j' d₂ ρ m' s hm' hρ hs h
    subst hm' hρ hs
    refine Iso.ext ?_
    replace h := congrArg (fun x => aν.inv ≫ x.hom ≫ d₂.hom) h
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] at h ⊢
    exact h
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a' b c l

omit [Finite K] [Finite L] in
/-- A forgetting at renumbered numberings. -/
theorem numbered_unit_slide {p' : Fin r ≃ L} {p : Fin (r + 1) ≃ K} {e : Emb K} {e' : Emb L}
    (hp : numbered p' e' = (DiscConfiguration.drop r).precomp (numbered p e))
    (β : Equiv.Perm (Fin r)) :
    numbered (Equiv.trans β p') e' =
      (DiscConfiguration.drop r).precomp (numbered (Equiv.trans (fixFirst β) p) e) := by
  rw [numbered_eq_relabel (q := p') rfl, numbered_eq_relabel (q := p) rfl, hp]
  exact DiscConfiguration.drop_relabel β _

omit [Finite K] [Finite L] [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels of a forgetting at renumbered numberings. -/
theorem addUnit_comp_slide {p' : Fin r ≃ L} {p : Fin (r + 1) ≃ K} {X : K → A} {X' : L → A}
    (hp : (DiscTuple.addUnit A r).obj (X' ∘ p') = X ∘ p) (β : Equiv.Perm (Fin r)) :
    (DiscTuple.addUnit A r).obj (X' ∘ Equiv.trans β p') = X ∘ Equiv.trans (fixFirst β) p :=
  (DiscTuple.addUnit_fixFirst β (X' ∘ p')).trans (congrArg (fun f => f ∘ fixFirst β) hp)

/-- A splitting and a forgetting commute. -/
theorem opAt_fuse_unit {p₁' : Fin (r + 2) ≃ L} {p₁ : Fin (r + 1) ≃ K} {p₂' : Fin (r + 1) ≃ K}
    {p₂ : Fin (r + 2) ≃ N} {s₁' : Fin (r + 2) ≃ L} {s₁ : Fin (r + 3) ≃ K'}
    {s₂' : Fin (r + 3) ≃ K'} {s₂ : Fin (r + 2) ≃ N} {e : Emb L} {e₁ : Emb K} {e₁' : Emb K'}
    {e₂ : Emb N} {X : L → A} {X₁ : K → A} {X₁' : K' → A} {X₂ : N → A}
    (h₁ : numbered p₁' e = (DiscConfiguration.pair r).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.merge A r).obj (X ∘ p₁') = X₁ ∘ p₁)
    (h₂ : numbered p₂' e₁ = (DiscConfiguration.drop (r + 1)).precomp (numbered p₂ e₂))
    (hX₂ : (DiscTuple.addUnit A (r + 1)).obj (X₁ ∘ p₂') = X₂ ∘ p₂)
    (h₁' : numbered s₁' e = (DiscConfiguration.drop (r + 2)).precomp (numbered s₁ e₁'))
    (hX₁' : (DiscTuple.addUnit A (r + 2)).obj (X ∘ s₁') = X₁' ∘ s₁)
    (h₂' : numbered s₂' e₁' = (DiscConfiguration.pair (r + 1)).precomp (numbered s₂ e₂))
    (hX₂' : (DiscTuple.merge A (r + 1)).obj (X₁' ∘ s₂') = X₂ ∘ s₂)
    {a b : Fin (r + 2)} (ha₀ : s₂' 0 = s₁ a.succ) (hb₁ : s₂' (Fin.succ 0) = s₁ b.succ)
    (ha : s₁' a = p₁' 0) (hb : s₁' b = p₁' (Fin.succ 0)) :
    opAt σ (fuseOp σ r).op p₁' p₁ h₁ hX₁ ≪≫ opAt σ (unitOp σ (r + 1)).op p₂' p₂ h₂ hX₂ =
      opAt σ (unitOp σ (r + 2)).op s₁' s₁ h₁' hX₁' ≪≫
        opAt σ (fuseOp σ (r + 1)).op s₂' s₂ h₂' hX₂' := by
  have tt : ∀ (q : Fin (r + 2) ≃ N), q = Equiv.trans (swapFirst r) (Equiv.trans (swapFirst r) q) :=
    fun q => Equiv.ext fun i => congrArg q
      (Fin.cases rfl (Fin.cases rfl fun _ => rfl) i : i = swapFirst r (swapFirst r i))
  let β : Equiv.Perm (Fin (r + 1)) := p₁.trans p₂'.symm
  have hβ : p₁ = Equiv.trans β p₂' := Equiv.ext fun i => (p₂'.apply_symm_apply (p₁ i)).symm
  let S : Fin (r + 2) ≃ N := Equiv.trans (fixFirst β) p₂
  let q₂ : Fin (r + 2) ≃ N := Equiv.trans (swapFirst r) S
  have g₂ := numbered_unit_slide h₂ β
  have gX₂ := addUnit_comp_slide hX₂ β
  rw [← hβ, tt (Equiv.trans (fixFirst β) p₂)] at g₂ gX₂
  let β' : Equiv.Perm (Fin (r + 2)) := (Equiv.trans (swapFirst r) p₁').trans s₁'.symm
  have hβ' : Equiv.trans (swapFirst r) p₁' = Equiv.trans β' s₁' :=
    Equiv.ext fun i => (s₁'.apply_symm_apply _).symm
  have g₁' := numbered_unit_slide h₁' β'
  have gX₁' := addUnit_comp_slide hX₁' β'
  rw [← hβ'] at g₁' gX₁'
  have hS : s₂ 0 = q₂ 0 := by
    obtain ⟨⟨w, hw⟩, -⟩ := pair_apply_first h₁ centre
    obtain ⟨⟨w', hw'⟩, -⟩ := pair_apply_first h₂' centre
    refine index_eq_of_apply_eq (e := e₂) (z := w') (w := w)
      (Eq.trans ?_ (hw.trans (drop_apply g₂ 0 w)))
    refine hw'.symm.trans ((congrArg (fun x => e₁'.1 (x, centre)) ha₀).trans ?_)
    exact (drop_apply h₁' a centre).symm.trans (congrArg (fun x => e.1 (x, centre)) ha)
  obtain ⟨β'', hβ''⟩ := exists_eq_fixFirst (q₂.trans s₂.symm) (s₂.symm_apply_eq.2 hS.symm)
  have hS' : q₂ = Equiv.trans (fixFirst β'') s₂ := by
    rw [← hβ'']
    ext i
    simp
  have g₂' := numbered_fuse_slide h₂' β''
  have gX₂' := merge_comp_slide hX₂' β''
  rw [← hS'] at g₂' gX₂'
  let Q := Equiv.trans (fixFirst (fixFirst β'')) s₂'
  let Q' := Equiv.trans (swapOuter r) (Equiv.trans (fixFirst β') s₁)
  have hQ : Q = Q' := by
    have h : ∀ i, i ≠ Fin.succ (Fin.succ 0) → Q i = Q' i := by
      refine Fin.cases (fun _ => ?_) (Fin.cases (fun _ => ?_) (Fin.cases (fun h => absurd rfl h)
        fun i _ => ?_))
      · exact ha₀.trans (congrArg (fun x => s₁ (Fin.succ x)) (s₁'.injective (ha.trans
          (congrArg (fun E : Fin (r + 2) ≃ L => E (Fin.succ 0)) hβ'))))
      · exact hb₁.trans (congrArg (fun x => s₁ (Fin.succ x)) (s₁'.injective (hb.trans
          (congrArg (fun E : Fin (r + 2) ≃ L => E 0) hβ'))))
      · refine index_eq_of_apply_eq (e := e₁') (z := centre) (w := centre)
          ((pair_apply_succ g₂' i.succ centre).trans ?_)
        exact ((pair_apply_succ h₁ i centre).trans
          (drop_apply g₂ i.succ centre)).symm.trans (drop_apply g₁' i.succ.succ centre)
    refine Equiv.ext fun i => ?_
    by_cases hi : i = Fin.succ (Fin.succ 0)
    · obtain ⟨j, hj⟩ := Q.surjective (Q' i)
      have hj' : j = i := Classical.by_contradiction fun hne =>
        hne (Q'.injective ((h j fun e => hne (e.trans hi.symm)).symm.trans hj))
      exact hj'.symm ▸ hj
    · exact h i hi
  have hQ' : Equiv.trans (fixFirst (fixFirst β'')) s₂' = Q' := hQ
  rw [hQ'] at g₂' gX₂'
  rw [← opAt_unit_congr σ h₂ hX₂ g₂ gX₂, ← opAt_unit_congr σ h₁' hX₁' g₁' gX₁',
    ← opAt_fuse_congr σ h₂' hX₂' g₂' gX₂'
      ((congrArg (fun E : Fin (r + 3) ≃ K' => E 0) hQ.symm).trans rfl)
      ((congrArg (fun E : Fin (r + 3) ≃ K' => E (Fin.succ 0)) hQ.symm).trans rfl)]
  exact opAt_fuse_unit_standard σ p₁' p₁ _ q₂ h₁ hX₁ g₂ gX₂ g₁' gX₁' g₂' gX₂'

omit [Finite K] [Finite L] [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace L]
  [DiscreteTopology L] in
/-- Two forgettings commute, at general labels. -/
theorem unit_unit_labels {eB eS : DiscEmbeddings orientation (r + 2)}
    {y₀ z₀ : DiscEmbeddings orientation (r + 1)} {x : DiscEmbeddings orientation r}
    {T : Fin r → A} {Z₁ W₁ : Fin (r + 1) → A} {Z₂ W₂ : Fin (r + 2) → A}
    (hy₀ : y₀ = (DiscConfiguration.drop (r + 1)).precomp eB)
    (hx : x = (DiscConfiguration.drop r).precomp y₀)
    (hS : eS = (DiscConfiguration.relabel (swapFirst r)).precomp eB)
    (hz₀ : z₀ = (DiscConfiguration.drop (r + 1)).precomp eS)
    (hx₁ : x = (DiscConfiguration.drop r).precomp z₀)
    (hZ₁ : Fin.cons (𝟙_ A) T = Z₁) (hZ₂ : Fin.cons (𝟙_ A) Z₁ = Z₂)
    (hW₁ : Fin.cons (𝟙_ A) T = W₁) (hW₂ : Fin.cons (𝟙_ A) W₁ = W₂) (hm : W₂ = Z₂ ∘ swapFirst r) :
    (σ.value.cast hx rfl ≪≫ DiscValue.unitAt σ.unit y₀ T ≪≫ σ.value.cast rfl hZ₁) ≪≫
        σ.value.cast hy₀ rfl ≪≫ DiscValue.unitAt σ.unit eB Z₁ ≪≫ σ.value.cast rfl hZ₂ =
      (σ.value.cast hx₁ rfl ≪≫ DiscValue.unitAt σ.unit z₀ T ≪≫ σ.value.cast rfl hW₁) ≪≫
        (σ.value.cast hz₀ rfl ≪≫ DiscValue.unitAt σ.unit eS W₁ ≪≫ σ.value.cast rfl hW₂) ≪≫
          σ.move (swapFirst r) hS hm := by
  subst hZ₁ hZ₂ hW₁ hW₂
  simp only [DiscCocone.cast_refl, Iso.trans_refl]
  exact (σ.unit_unit_cast rfl T hy₀ hx hS hz₀ hx₁ rfl hm).trans
    ((congrArg (fun f => f ≪≫ _) (DiscCocone.cast_refl σ _ _)).trans (Iso.refl_trans _))

/-- Two forgettings, at numberings related as in the standard configurations. -/
theorem opAt_unit_unit_standard (ν : Fin r ≃ L) (q₁ : Fin (r + 1) ≃ K) (q₁' : Fin (r + 1) ≃ K')
    (q₂ : Fin (r + 2) ≃ N) {e : Emb L} {e₁ : Emb K} {e₁' : Emb K'} {e₂ : Emb N} {X : L → A}
    {X₁ : K → A} {X₁' : K' → A} {X₂ : N → A}
    (h₁ : numbered ν e = (DiscConfiguration.drop r).precomp (numbered q₁ e₁))
    (hX₁ : (DiscTuple.addUnit A r).obj (X ∘ ν) = X₁ ∘ q₁)
    (h₂ : numbered q₁ e₁ = (DiscConfiguration.drop (r + 1)).precomp (numbered q₂ e₂))
    (hX₂ : (DiscTuple.addUnit A (r + 1)).obj (X₁ ∘ q₁) = X₂ ∘ q₂)
    (h₁' : numbered ν e = (DiscConfiguration.drop r).precomp (numbered q₁' e₁'))
    (hX₁' : (DiscTuple.addUnit A r).obj (X ∘ ν) = X₁' ∘ q₁')
    (h₂' : numbered q₁' e₁' =
      (DiscConfiguration.drop (r + 1)).precomp (numbered (Equiv.trans (swapFirst r) q₂) e₂))
    (hX₂' : (DiscTuple.addUnit A (r + 1)).obj (X₁' ∘ q₁') = X₂ ∘ Equiv.trans (swapFirst r) q₂) :
    opAt σ (unitOp σ r).op ν q₁ h₁ hX₁ ≪≫ opAt σ (unitOp σ (r + 1)).op q₁ q₂ h₂ hX₂ =
      opAt σ (unitOp σ r).op ν q₁' h₁' hX₁' ≪≫
        opAt σ (unitOp σ (r + 1)).op q₁' (Equiv.trans (swapFirst r) q₂) h₂' hX₂' := by
  have c := atNumbering_trans_symm σ (τ := swapFirst r) (q := q₂) rfl e₂ X₂
  have l := unit_unit_labels σ h₂ h₁
    (numbered_eq_relabel (q := q₂) (rfl : Equiv.trans (swapFirst r) q₂ = _) e₂) h₂' h₁'
    hX₁ hX₂ hX₁' hX₂'
    (comp_eq_comp_relabel (q := q₂) (rfl : Equiv.trans (swapFirst r) q₂ = _) X₂)
  have key : ∀ {Z P₁ P₂ S₁ Q₁ Q₂ U P₁' P₂' T Q₁' Q₂' U' V W₁ W₁' W : E}
      (aν : Z ≅ W) (c : Z ≅ P₁) (o : P₁ ≅ P₂) (c' : P₂ ≅ S₁) (b₁ : S₁ ≅ W₁)
      (i : S₁ ≅ Q₁) (g : Q₁ ≅ Q₂) (i' : Q₂ ≅ U) (b₂ : U ≅ V)
      (u : Z ≅ P₁') (f : P₁' ≅ P₂') (u' : P₂' ≅ T) (d₁ : T ≅ W₁')
      (j : T ≅ Q₁') (g' : Q₁' ≅ Q₂') (j' : Q₂' ≅ U') (d₂ : U' ≅ V) (s : U' ≅ U),
      d₂ ≪≫ b₂.symm = s →
      (c ≪≫ o ≪≫ c') ≪≫ i ≪≫ g ≪≫ i' = (u ≪≫ f ≪≫ u') ≪≫ (j ≪≫ g' ≪≫ j') ≪≫ s →
      (aν.symm ≪≫ c ≪≫ o ≪≫ c' ≪≫ b₁) ≪≫ b₁.symm ≪≫ i ≪≫ g ≪≫ i' ≪≫ b₂ =
        (aν.symm ≪≫ u ≪≫ f ≪≫ u' ≪≫ d₁) ≪≫ d₁.symm ≪≫ j ≪≫ g' ≪≫ j' ≪≫ d₂ := by
    intro Z P₁ P₂ S₁ Q₁ Q₂ U P₁' P₂' T Q₁' Q₂' U' V W₁ W₁' W aν c o c' b₁ i g i' b₂ u f u' d₁
      j g' j' d₂ s hs h
    subst hs
    refine Iso.ext ?_
    replace h := congrArg (fun x => aν.inv ≫ x.hom ≫ b₂.hom) h
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.hom_inv_id_assoc] at h ⊢
    exact h
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c l

/-- Two forgettings commute. -/
theorem opAt_unit_unit {p₁' : Fin r ≃ L} {p₁ : Fin (r + 1) ≃ K} {p₂' : Fin (r + 1) ≃ K}
    {p₂ : Fin (r + 2) ≃ N} {s₁' : Fin r ≃ L} {s₁ : Fin (r + 1) ≃ K'}
    {s₂' : Fin (r + 1) ≃ K'} {s₂ : Fin (r + 2) ≃ N} {e : Emb L} {e₁ : Emb K} {e₁' : Emb K'}
    {e₂ : Emb N} {X : L → A} {X₁ : K → A} {X₁' : K' → A} {X₂ : N → A}
    (h₁ : numbered p₁' e = (DiscConfiguration.drop r).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.addUnit A r).obj (X ∘ p₁') = X₁ ∘ p₁)
    (h₂ : numbered p₂' e₁ = (DiscConfiguration.drop (r + 1)).precomp (numbered p₂ e₂))
    (hX₂ : (DiscTuple.addUnit A (r + 1)).obj (X₁ ∘ p₂') = X₂ ∘ p₂)
    (h₁' : numbered s₁' e = (DiscConfiguration.drop r).precomp (numbered s₁ e₁'))
    (hX₁' : (DiscTuple.addUnit A r).obj (X ∘ s₁') = X₁' ∘ s₁)
    (h₂' : numbered s₂' e₁' = (DiscConfiguration.drop (r + 1)).precomp (numbered s₂ e₂))
    (hX₂' : (DiscTuple.addUnit A (r + 1)).obj (X₁' ∘ s₂') = X₂ ∘ s₂) (hne : p₂ 0 ≠ s₂ 0) :
    opAt σ (unitOp σ r).op p₁' p₁ h₁ hX₁ ≪≫ opAt σ (unitOp σ (r + 1)).op p₂' p₂ h₂ hX₂ =
      opAt σ (unitOp σ r).op s₁' s₁ h₁' hX₁' ≪≫
        opAt σ (unitOp σ (r + 1)).op s₂' s₂ h₂' hX₂' := by
  let β : Equiv.Perm (Fin (r + 1)) := p₁.trans p₂'.symm
  have hβ : p₁ = Equiv.trans β p₂' := Equiv.ext fun i => (p₂'.apply_symm_apply (p₁ i)).symm
  let q₂ : Fin (r + 2) ≃ N := Equiv.trans (fixFirst β) p₂
  have g₂ := numbered_unit_slide h₂ β
  have gX₂ := addUnit_comp_slide hX₂ β
  rw [← hβ] at g₂ gX₂
  let β' : Equiv.Perm (Fin r) := p₁'.trans s₁'.symm
  have hβ' : p₁' = Equiv.trans β' s₁' := Equiv.ext fun i => (s₁'.apply_symm_apply _).symm
  have g₁' := numbered_unit_slide h₁' β'
  have gX₁' := addUnit_comp_slide hX₁' β'
  rw [← hβ'] at g₁' gX₁'
  have hS : s₂ 0 = Equiv.trans (swapFirst r) q₂ 0 := by
    obtain ⟨i, hi⟩ := q₂.surjective (s₂ 0)
    revert hi
    refine Fin.cases (fun hi => absurd hi hne) (Fin.cases (fun hi => hi.symm) fun i hi => ?_) i
    obtain ⟨j, hj⟩ := s₂'.surjective (Equiv.trans (fixFirst β') s₁ i.succ)
    refine absurd (hi.symm.trans ?_) (fun h => Fin.succ_ne_zero j (s₂.injective h).symm)
    refine index_eq_of_apply_eq (e := e₂) (z := centre) (w := centre)
      (((drop_apply g₂ i.succ centre).symm.trans ((drop_apply h₁ i centre).symm.trans
        (drop_apply g₁' i centre))).trans ?_)
    rw [← hj]
    exact drop_apply h₂' j centre
  obtain ⟨β'', hβ''⟩ := exists_eq_fixFirst ((Equiv.trans (swapFirst r) q₂).trans s₂.symm)
    (s₂.symm_apply_eq.2 hS.symm)
  have hS' : Equiv.trans (swapFirst r) q₂ = Equiv.trans (fixFirst β'') s₂ := by
    rw [← hβ'']
    ext i
    simp
  have g₂' := numbered_unit_slide h₂' β''
  have gX₂' := addUnit_comp_slide hX₂' β''
  rw [← hS'] at g₂' gX₂'
  have hQ : Equiv.trans β'' s₂' = Equiv.trans (fixFirst β') s₁ := by
    have h : ∀ i, i ≠ 0 → Equiv.trans β'' s₂' i = Equiv.trans (fixFirst β') s₁ i := by
      refine Fin.cases (fun h => absurd rfl h) fun i _ => ?_
      refine index_eq_of_apply_eq (e := e₁') (z := centre) (w := centre)
        ((drop_apply g₂' i.succ centre).trans ?_)
      exact ((drop_apply h₁ i centre).trans (drop_apply g₂ i.succ centre)).symm.trans
        (drop_apply g₁' i centre)
    refine Equiv.ext fun i => ?_
    by_cases hi : i = 0
    · obtain ⟨j, hj⟩ := (Equiv.trans β'' s₂').surjective (Equiv.trans (fixFirst β') s₁ i)
      have hj' : j = i := Classical.by_contradiction fun hne' =>
        hne' ((Equiv.trans (fixFirst β') s₁).injective
          ((h j fun e => hne' (e.trans hi.symm)).symm.trans hj))
      exact hj'.symm ▸ hj
    · exact h i hi
  rw [hQ] at g₂' gX₂'
  rw [← opAt_unit_congr σ h₂ hX₂ g₂ gX₂, ← opAt_unit_congr σ h₁' hX₁' g₁' gX₁',
    ← opAt_unit_congr σ h₂' hX₂' g₂' gX₂']
  exact opAt_unit_unit_standard σ p₁' p₁ _ _ h₁ hX₁ g₂ gX₂ g₁' gX₁' g₂' gX₂'

end FactorizationHomology.Bridge.HalfPlane

end
