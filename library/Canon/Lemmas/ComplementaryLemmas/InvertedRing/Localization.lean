import Canon.Lemmas.ComplementaryLemmas.InvertedRing.Exists
import Mathlib.GroupTheory.Perm.Fin

/-!
# The map to the ring spectrum with a central map inverted

For a central map `x : Sᵈ → A_b` to a level of an orthogonal ring spectrum `A`, a point `y` of level
`p` gives the map `x ∧ ⋯ ∧ x ∧ y` of level `p` of `A[1/x]`.

## Main definitions

* `ComplementaryLemmas.prodPoint`: the product of a finite sequence of points.
-/

open Equiv.Perm
open scoped unitInterval

namespace ComplementaryLemmas

variable {A : OrthogonalRingSpectrum.{0}} {d b n p q k : ℕ}

/-- The product with the unit on the left. -/
theorem one_mulPoint (y : A.X n) :
    mulPoint A.ι y = permute A (finCongr (Nat.zero_add n).symm) y := by
  have h := (A.μ_unit n y).1
  rw [μ_eq_permute] at h
  conv_rhs => rw [← h]
  rw [permute_permute]
  exact (permute_refl _).symm

/-- The unit is central. -/
theorem isCentralPoint_one : IsCentralPoint A.ι := fun m y => by
  rw [one_mulPoint, show mulPoint y A.ι = y from (A.μ_unit m y).2]
  refine congrArg (permute A · y) (Equiv.ext fun i => ?_)
  induction i using Fin.addCases (n := 0) with
  | left i =>
    exact Fin.ext ((congrArg Fin.val (finAddFlip_apply_castAdd i 0)).trans (Nat.zero_add _)).symm
  | right i => exact i.elim0

/-- The product of a finite sequence of points of level `b`. -/
def prodPoint : ∀ {p : ℕ}, (Fin p → A.X b) → A.X (b * p)
  | 0, _ => A.ι
  | _ + 1, w => mulPoint (prodPoint (Fin.init w)) (w (Fin.last _))

/-- Products of central points are central. -/
theorem isCentralPoint_prodPoint : ∀ {p : ℕ} {w : Fin p → A.X b}, (∀ i, IsCentralPoint (w i)) →
    IsCentralPoint (prodPoint w)
  | 0, _, _ => isCentralPoint_one
  | _ + 1, _, hw => (isCentralPoint_prodPoint fun i => hw i.castSucc).mulPoint (hw (Fin.last _))

/-- The letters of the first blocks. -/
theorem castAdd_blockEquiv (b p : ℕ) (i : Fin p × Fin b) :
    (Fin.castAdd b (blockEquiv b p i) : Fin (b * (p + 1))) =
      blockEquiv b (p + 1) (i.1.castSucc, i.2) :=
  Fin.ext (by simp [blockEquiv_val])

/-- The letters of the last block. -/
theorem natAdd_last (b p : ℕ) (j : Fin b) :
    (Fin.natAdd (b * p) j : Fin (b * (p + 1))) = blockEquiv b (p + 1) (Fin.last p, j) :=
  Fin.ext (by simp [blockEquiv_val, Nat.add_comm])

/-- A permutation of the blocks. -/
theorem blockPerm_blockEquiv (b p : ℕ) (γ : Equiv.Perm (Fin p)) (i : Fin p × Fin b) :
    blockPerm b γ (blockEquiv b p i) = blockEquiv b p (γ i.1, i.2) := by
  simp [blockPerm, blockEquiv]
  rfl

/-- A permutation is determined on the letters of the blocks. -/
theorem equiv_ext_block {N : ℕ} {E F : Fin (b * p) ≃ Fin N}
    (h : ∀ i, E (blockEquiv b p i) = F (blockEquiv b p i)) : E = F := by
  refine Equiv.ext fun i => ?_
  obtain ⟨t, rfl⟩ := (blockEquiv b p).surjective i
  exact h t

/-- The letters of the blocks, with the last block apart. -/
theorem equiv_ext_block_succ {N : ℕ} {E F : Fin (b * (p + 1)) ≃ Fin N}
    (h₁ : ∀ i, E (Fin.castAdd b (blockEquiv b p i)) = F (Fin.castAdd b (blockEquiv b p i)))
    (h₂ : ∀ j, E (Fin.natAdd (b * p) j) = F (Fin.natAdd (b * p) j)) : E = F := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases (m := b * p) with
  | left i =>
    obtain ⟨t, rfl⟩ := (blockEquiv b p).surjective i
    exact h₁ t
  | right i => exact h₂ i

/-- A permutation that fixes the last block. -/
theorem blockPerm_castSucc {γ : Equiv.Perm (Fin (p + 1))} {δ : Equiv.Perm (Fin p)}
    (h : ∀ i, γ (Fin.castSucc i) = Fin.castSucc (δ i)) (h' : γ (Fin.last p) = Fin.last p) :
    blockPerm b γ = sumFin (blockPerm b δ) (Equiv.refl _) := by
  refine equiv_ext_block_succ (fun i => ?_) fun j => ?_
  · rw [sumFin_left, blockPerm_blockEquiv, castAdd_blockEquiv, castAdd_blockEquiv,
      blockPerm_blockEquiv, h]
  · rw [sumFin_right, natAdd_last, blockPerm_blockEquiv, h']
    exact (natAdd_last b p j).symm

/-- The exchange of the last two blocks. -/
theorem exchange_blockPerm {γ : Equiv.Perm (Fin (p + 1 + 1))}
    (h₁ : ∀ i : Fin p, γ i.castSucc.castSucc = i.castSucc.castSucc)
    (h₂ : γ (Fin.last p).castSucc = Fin.last _) (h₃ : γ (Fin.last _) = (Fin.last p).castSucc) :
    (assocFin (b * p) b b).symm.trans ((sumFin (Equiv.refl (Fin (b * p))) finAddFlip).trans
      ((assocFin (b * p) b b).trans (blockPerm b γ))) = Equiv.refl _ := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨i, rfl⟩ := (blockEquiv b p).surjective i
      have h := blockPerm_blockEquiv b _ γ (i.1.castSucc.castSucc, i.2)
      rw [h₁, ← castAdd_blockEquiv b (p + 1) (i.1.castSucc, i.2), ← castAdd_blockEquiv] at h
      simpa using h
    | right j =>
      have h := blockPerm_blockEquiv b _ γ (Fin.last _, j)
      rw [h₃, ← castAdd_blockEquiv b (p + 1) (Fin.last _, j), ← natAdd_last, ← natAdd_last] at h
      simp only [Equiv.trans_apply, assocFin_symm_middle, sumFin_right, finAddFlip_apply_castAdd,
        assocFin_right]
      exact h
  | right j =>
    have h := blockPerm_blockEquiv b _ γ ((Fin.last _).castSucc, j)
    rw [h₂, ← castAdd_blockEquiv b (p + 1) (Fin.last _, j), ← natAdd_last, ← natAdd_last] at h
    simp only [Equiv.trans_apply, assocFin_symm_right, sumFin_right, finAddFlip_apply_natAdd,
      assocFin_middle]
    exact h

/-- A product of central points does not depend on their order, for adjacent transpositions. -/
theorem permute_prodPoint_swap : ∀ {p : ℕ} (i : Fin p) {w : Fin (p + 1) → A.X b}
    (_ : ∀ i, IsCentralPoint (w i)),
    permute A (blockPerm b (Equiv.swap i.castSucc i.succ))
      (prodPoint (w ∘ Equiv.swap i.castSucc i.succ)) = prodPoint w
  | p + 1, i, w, hw => by
    induction i using Fin.lastCases with
    | cast i =>
      have h (j : Fin (p + 1)) : Equiv.swap i.castSucc.castSucc i.castSucc.succ j.castSucc =
          (Equiv.swap i.castSucc i.succ j).castSucc := by
        rw [← Fin.castSucc_succ]
        exact (Fin.castSucc_injective _).swap_apply _ _ _
      have h' : Equiv.swap i.castSucc.castSucc i.castSucc.succ (Fin.last (p + 1)) = Fin.last _ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (by
          rw [← Fin.castSucc_succ]
          exact (Fin.castSucc_lt_last _).ne')
      have ih := permute_prodPoint_swap i (w := Fin.init w) fun i => hw _
      rw [blockPerm_castSucc h h']
      refine (mulPoint_permute _ _ _ _).symm.trans ?_
      rw [permute_refl]
      refine congrArg₂ mulPoint (Eq.trans ?_ ih) (congrArg w h')
      exact congrArg (fun v => permute A _ (prodPoint v)) (funext fun j => congrArg w (h j))
    | last =>
      have h₁ (j : Fin p) : Equiv.swap (Fin.last p).castSucc (Fin.last p).succ
          j.castSucc.castSucc = j.castSucc.castSucc :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h))
          (Fin.castSucc_lt_last _).ne
      have h₂ : Equiv.swap (Fin.last p).castSucc (Fin.last p).succ (Fin.last p).castSucc =
          Fin.last _ := Equiv.swap_apply_left _ _
      have h₃ : Equiv.swap (Fin.last p).castSucc (Fin.last p).succ (Fin.last (p + 1)) =
          (Fin.last p).castSucc := Equiv.swap_apply_right _ _
      generalize Equiv.swap (Fin.last p).castSucc (Fin.last p).succ = τ at h₁ h₂ h₃
      have e : prodPoint (w ∘ τ) = mulPoint (mulPoint (prodPoint (Fin.init (Fin.init w)))
          (w (Fin.last _))) (w (Fin.last p).castSucc) :=
        congrArg₂ mulPoint (congrArg₂ mulPoint
          (congrArg prodPoint (funext fun j => congrArg w (h₁ j))) (congrArg w h₂)) (congrArg w h₃)
      have e' (P : A.X (b * p)) (y : A.X (b + b)) :=
        mulPoint_permute (Equiv.refl _) finAddFlip P y
      simp only [permute_refl] at e'
      rw [e, mulPoint_assoc, hw, e', mulPoint_mulPoint, permute_permute]
      refine (permute_permute _ _ _).trans ?_
      refine (permute_permute _ _ _).trans ?_
      refine Eq.trans ?_ (permute_refl _)
      exact congrArg (fun E => permute A E (mulPoint (mulPoint (prodPoint (Fin.init (Fin.init w)))
        (w (Fin.last p).castSucc)) (w (Fin.last _)))) (exchange_blockPerm h₁ h₂ h₃)

/-- A product of central points does not depend on their order. -/
theorem permute_prodPoint (γ : Equiv.Perm (Fin p)) {w : Fin p → A.X b}
    (hw : ∀ i, IsCentralPoint (w i)) :
    permute A (blockPerm b γ) (prodPoint (w ∘ γ)) = prodPoint w := by
  have h1 (v : Fin p → A.X b) : permute A (blockPerm b 1) (prodPoint v) = prodPoint v := by
    rw [show blockPerm b (1 : Equiv.Perm (Fin p)) = Equiv.refl _ from
      equiv_ext_block fun i => blockPerm_blockEquiv b p 1 i, permute_refl]
  rcases p with _ | p
  · obtain rfl := Subsingleton.elim 1 γ
    exact h1 w
  · have hγ : γ ∈ Submonoid.closure (Set.range fun i : Fin p => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hγ using Submonoid.closure_induction generalizing w with
    | mem γ h =>
      obtain ⟨i, rfl⟩ := h
      exact permute_prodPoint_swap i hw
    | one => exact h1 w
    | mul γ δ _ _ ihγ ihδ =>
      have h : blockPerm b (γ * δ) = (blockPerm b δ).trans (blockPerm b γ) :=
        equiv_ext_block fun i => by simp [blockPerm_blockEquiv]
      rw [h, ← permute_permute]
      exact (congrArg _ (ihδ fun i => hw (γ i))).trans (ihγ hw)

/-- The product of two products. -/
theorem mulPoint_prodPoint (v : Fin p → A.X b) : ∀ {q : ℕ} (w : Fin q → A.X b),
    mulPoint (prodPoint v) (prodPoint w) =
      permute A (finCongr (Nat.mul_add b p q)) (prodPoint (Fin.append v w))
  | 0, w => by
    refine (A.μ_unit _ (prodPoint v)).2.trans ((permute_refl _).symm.trans ?_)
    rw [show Fin.append v w = v from funext fun i => Fin.append_left v w i]
    rfl
  | q + 1, w => by
    have ih := mulPoint_prodPoint v (Fin.init w)
    have h (x : A.X (b * (p + q))) (y : A.X b) :=
      mulPoint_permute (finCongr (Nat.mul_add b p q)) (Equiv.refl _) x y
    simp only [permute_refl] at h
    refine (mulPoint_mulPoint _ _ _).trans ?_
    rw [ih, h, permute_permute]
    let u : Fin (p + (q + 1)) → A.X b := Fin.append v w
    have e : Fin.append v (Fin.init w) = Fin.init (n := p + q) (α := fun _ => A.X b) u := by
      refine funext fun i => ?_
      induction i using Fin.addCases with
      | left i => exact (Fin.append_left v _ i).trans (Fin.append_left v w i).symm
      | right i => exact (Fin.append_right v _ i).trans (Fin.append_right v w i.castSucc).symm
    have e' : w (Fin.last q) = u (Fin.last (p + q)) := (Fin.append_right v w (Fin.last q)).symm
    rw [e, e']
    refine congrArg (fun E => permute A E (prodPoint (p := p + q + 1) u)) ?_
    refine Equiv.ext fun i => Fin.ext ?_
    rw [Equiv.trans_apply]
    induction i using Fin.addCases (m := b * (p + q)) (n := b) with
    | left i =>
      rw [sumFin_left]
      rfl
    | right i =>
      rw [sumFin_right]
      exact congrArg (· + (i : ℕ)) (Nat.mul_add b p q).symm

/-- A product with a base point as one factor. -/
theorem prodPoint_base : ∀ {p : ℕ} {w : Fin p → A.X b} (i : Fin p), w i = A.base b →
    prodPoint w = A.base (b * p)
  | p + 1, w, i, h => by
    induction i using Fin.lastCases with
    | last => exact (congrArg (mulPoint _) h).trans (mulPoint_base _ (A.base _)).2
    | cast i =>
      exact (congrArg (mulPoint · _) (prodPoint_base (w := Fin.init w) i h)).trans
        (mulPoint_base (A.base _) _).1

/-- Products are continuous. -/
theorem continuous_prodPoint {T : Type} [TopologicalSpace T] : ∀ {p : ℕ} {w : Fin p → T → A.X b},
    (∀ i, Continuous (w i)) → Continuous fun t => prodPoint fun i => w i t
  | 0, _, _ => continuous_const
  | _ + 1, _, hw => (A.continuous_μ _ _ _ rfl).comp
      ((continuous_prodPoint fun i => hw i.castSucc).prodMk (hw (Fin.last _)))

/-- The exchange of the two factors in the middle of a product of four factors. -/
theorem mulPoint_middle (P : A.X n) (y : A.X p) {Q : A.X k} (hQ : IsCentralPoint Q) (z : A.X q) :
    mulPoint (mulPoint P Q) (mulPoint y z) = permute A
      ((assocFin n p (k + q)).symm.trans ((sumFin (Equiv.refl _) ((assocFin p k q).trans
        ((sumFin finAddFlip (Equiv.refl _)).trans (assocFin k p q).symm))).trans
          (assocFin n k (p + q)))) (mulPoint (mulPoint P y) (mulPoint Q z)) := by
  have h₁ := mulPoint_permute finAddFlip (Equiv.refl _) (mulPoint y Q) z
  have h₂ : mulPoint Q (mulPoint y z) = permute A ((assocFin p k q).trans
      ((sumFin finAddFlip (Equiv.refl _)).trans (assocFin k p q).symm))
        (mulPoint y (mulPoint Q z)) := by
    rw [permute_refl] at h₁
    rw [mulPoint_mulPoint, hQ, h₁, mulPoint_assoc, permute_permute, permute_permute]
  have h₃ := mulPoint_permute (Equiv.refl _) ((assocFin p k q).trans ((sumFin finAddFlip
    (Equiv.refl _)).trans (assocFin k p q).symm)) P (mulPoint y (mulPoint Q z))
  rw [permute_refl] at h₃
  rw [mulPoint_assoc, h₂, h₃, mulPoint_mulPoint P y, permute_permute, permute_permute]

/-- The map `x ∧ ⋯ ∧ x` is continuous. -/
theorem continuous_power (x : GenLoop (Fin d) (A.X b) (A.base b)) (p : ℕ) :
    Continuous fun s : Fin (d * p) → I => prodPoint fun i => x fun j => s (blockEquiv d p (i, j)) :=
  continuous_prodPoint fun i => x.1.continuous.comp
    (continuous_pi fun j => continuous_apply (blockEquiv d p (i, j)))

/-- The map `x ∧ ⋯ ∧ x ∧ y` of level `p` of `A[1/x]` for a point `y` of level `p`. -/
def localize (x : GenLoop (Fin d) (A.X b) (A.base b)) (y : A.X p) : InvertedLevel A d b p :=
  ⟨⟨fun s => mulPoint (prodPoint fun i => x fun j => s (blockEquiv d p (i, j))) y,
    (A.continuous_μ _ _ _ rfl).comp ((continuous_power x p).prodMk continuous_const)⟩, by
    rintro s ⟨i, hi⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv d p).surjective i
    exact (congrArg (mulPoint · y) (prodPoint_base i (x.2 _ ⟨j, hi⟩))).trans
      (mulPoint_base (A.base _) y).1⟩

/-- The localization map is continuous. -/
theorem continuous_localize (x : GenLoop (Fin d) (A.X b) (A.base b)) :
    Continuous (localize x : A.X p → InvertedLevel A d b p) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact (A.continuous_μ _ _ _ rfl).comp
    (((continuous_power x p).comp continuous_snd).prodMk continuous_fst)

variable {x : GenLoop (Fin d) (A.X b) (A.base b)}

/-- A permutation of the blocks and of the last coordinates. -/
theorem actEquiv_perm (γ : Equiv.Perm (Fin p)) :
    InvertedLevel.actEquiv b γ = sumFin (blockPerm b γ) γ := by
  refine InvertedLevel.equiv_ext_coord fun t => ?_
  rw [InvertedLevel.actEquiv_apply]
  rcases t with i | i
  · simp [coordEquiv, InvertedLevel.blocksMap, blockPerm_blockEquiv]
    rfl
  · simp [coordEquiv, InvertedLevel.blocksMap]

/-- The localization map commutes with the permutations. -/
theorem act_localize (hx : ∀ s, IsCentralPoint (x s)) (γ : Equiv.Perm (Fin p)) (y : A.X p) :
    InvertedLevel.act γ (localize x y) = localize x (permute A γ y) := by
  refine GenLoop.ext _ _ fun s => ?_
  let w (i : Fin p) : A.X b := x fun j => s (blockEquiv d p (i, j))
  have h : (fun i => x fun j => blocksComp d γ s (blockEquiv d p (i, j))) = w ∘ γ :=
    funext fun i => congrArg x (funext fun j => by simp [blocksComp])
  change permute A _ (mulPoint (prodPoint fun i => x fun j =>
    blocksComp d γ s (blockEquiv d p (i, j))) y) = mulPoint (prodPoint w) _
  rw [h, actEquiv_perm, ← mulPoint_permute, permute_prodPoint γ fun i => hx _]

/-- The localization map is multiplicative. -/
theorem mul_localize (hx : ∀ s, IsCentralPoint (x s)) (y : A.X p) (z : A.X q) :
    InvertedLevel.mul (joinEquiv rfl) (localize x y) (localize x z) =
      localize x (mulPoint y z) := by
  refine GenLoop.ext _ _ fun s => ?_
  let P (i : Fin p) : A.X b := x fun j => s (blockEquiv d (p + q) (Fin.castAdd q i, j))
  let Q (i : Fin q) : A.X b := x fun j => s (blockEquiv d (p + q) (Fin.natAdd p i, j))
  have hP : (fun i => x fun j => blocksComp d (joinEquiv (rfl : p + q = p + q) ∘ Sum.inl) s
      (blockEquiv d p (i, j))) = P :=
    funext fun i => congrArg x (funext fun j => by simp [blocksComp, joinEquiv])
  have hQ : (fun i => x fun j => blocksComp d (joinEquiv (rfl : p + q = p + q) ∘ Sum.inr) s
      (blockEquiv d q (i, j))) = Q :=
    funext fun i => congrArg x (funext fun j => by simp [blocksComp, joinEquiv])
  have hW : (fun i => x fun j => s (blockEquiv d (p + q) (i, j))) = Fin.append P Q := by
    refine funext fun i => ?_
    induction i using Fin.addCases with
    | left i => exact (Fin.append_left P Q i).symm
    | right i => exact (Fin.append_right P Q i).symm
  have h := congrArg (permute A (finCongr (Nat.mul_add b p q)).symm) (mulPoint_prodPoint P Q)
  rw [permute_permute, Equiv.self_trans_symm, permute_refl] at h
  have h' := mulPoint_permute (finCongr (Nat.mul_add b p q)).symm (Equiv.refl _)
    (mulPoint (prodPoint P) (prodPoint Q)) (mulPoint y z)
  rw [permute_refl] at h'
  change permute A _ (mulPoint (mulPoint (prodPoint _) y) (mulPoint (prodPoint _) z)) =
    mulPoint (prodPoint _) _
  rw [hP, hQ, hW, ← h, h', mulPoint_middle _ _ (isCentralPoint_prodPoint fun i => hx _),
    permute_permute]
  refine congrArg (fun E => permute A E _)
    (InvertedLevel.equiv_ext_coord₂ (fun t => ?_) fun t => ?_)
  · rw [InvertedLevel.mulEquiv_left]
    rcases t with i | i
    · simp [coordEquiv, InvertedLevel.blocksMap, joinEquiv]
      exact Fin.ext (by simp [blockEquiv_val])
    · simp [coordEquiv, InvertedLevel.blocksMap, joinEquiv]
  · rw [InvertedLevel.mulEquiv_right]
    rcases t with i | i
    · simp [coordEquiv, InvertedLevel.blocksMap, joinEquiv]
      exact Fin.ext (by
        simp [blockEquiv_val]
        ring)
    · simp [coordEquiv, InvertedLevel.blocksMap, joinEquiv]

/-- The localization map preserves the unit. -/
theorem localize_one : localize x A.ι = InvertedLevel.one A d b :=
  GenLoop.ext _ _ fun _ => (A.μ_unit 0 A.ι).1.trans (permute_refl _).symm

/-- The localization map on level one. -/
theorem localize_apply_one (y : A.X 1) (s : Fin (d * 1) → I) :
    localize x y s = A.μ b 1 (b * 1 + 1) (by ring)
      (x fun i => s (Fin.cast (Nat.mul_one d).symm i)) y := by
  have h : (fun j => s (blockEquiv d 1 (0, j))) = fun i => s (Fin.cast (Nat.mul_one d).symm i) :=
    funext fun j => congrArg s (Fin.ext (by simp [blockEquiv_val]))
  have h' (v : A.X b) := mulPoint_permute (finCongr (Nat.zero_add b).symm) (Equiv.refl _) v y
  simp only [permute_refl] at h'
  change mulPoint (mulPoint A.ι (x fun j => s (blockEquiv d 1 (0, j)))) y = _
  rw [h, one_mulPoint, h', μ_eq_permute]
  refine congrArg (permute A · _) (Equiv.ext fun i => Fin.ext ?_)
  induction i using Fin.addCases with
  | left i =>
    rw [sumFin_left]
    rfl
  | right i =>
    rw [sumFin_right]
    simp

namespace InvertedRingSpectrum

variable (R : InvertedRingSpectrum A x)

/-- The action of the permutations on the maps of a level. -/
theorem level_act_eq (γ : Equiv.Perm (Fin p)) (f : R.R p) :
    R.level p (R.act p γ f) = InvertedLevel.act γ (R.level p f) :=
  GenLoop.ext _ _ fun s => (R.level_act p γ f s).trans (act_apply γ (R.level p f) s).symm

/-- The products of the maps of two levels. -/
theorem level_μ_eq (f : R.R p) (g : R.R q) : R.level (p + q) (R.μ p q (p + q) rfl f g) =
    InvertedLevel.mul (joinEquiv rfl) (R.level p f) (R.level q g) :=
  GenLoop.ext _ _ fun s => (R.level_μ p q f g s).trans (mul_apply _ _ s).symm

/-- The unit of level zero is the unit of `A`. -/
theorem level_unit :
    R.level 0 (R.ι₀ ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = InvertedLevel.one A d b := by
  have h := congrArg (R.level 0) (R.μ_unit_left 0 ((R.level 0).symm (InvertedLevel.one A d b)))
  rw [Equiv.apply_symm_apply] at h
  have h' := (R.level_μ_eq (R.ι₀ ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
    ((R.level 0).symm (InvertedLevel.one A d b))).symm.trans h
  rw [Equiv.apply_symm_apply] at h'
  refine Eq.trans ?_ h'
  refine Eq.trans ?_ (InvertedLevel.mul_one _ _).symm
  refine Eq.trans (InvertedLevel.act_refl _).symm ?_
  exact congrArg (InvertedLevel.act · _) (Subsingleton.elim _ _)

end InvertedRingSpectrum

end ComplementaryLemmas
