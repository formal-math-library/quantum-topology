import Canon.Lemmas.ComplementaryLemmas.InvertedRing.Permute

/-!
# The levels of an orthogonal ring spectrum with a central map inverted

Level `p` of `A[1/x]` consists of the based maps from `p` spheres of dimension `d` to `A_{bp+p}`.
Two such maps have a product for every identification `Fin p ⊕ Fin q ≃ Fin k` of the sets of
spheres.

## Main definitions

* `ComplementaryLemmas.InvertedLevel`: the maps of level `p`.
* `ComplementaryLemmas.InvertedLevel.mul`: their products.
* `ComplementaryLemmas.InvertedLevel.act`: the action of the permutations.
-/

open scoped unitInterval

namespace ComplementaryLemmas

/-- The letters of `p` blocks of `b` letters. -/
def blockEquiv (b p : ℕ) : Fin p × Fin b ≃ Fin (b * p) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm p b))

/-- The coordinates of `A_{bp+p}`: there are `p` blocks of `b` coordinates and `p` more. -/
def coordEquiv (b p : ℕ) : (Fin p × Fin b) ⊕ Fin p ≃ Fin (b * p + p) :=
  ((blockEquiv b p).sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- A bijection of the blocks as a bijection of the coordinates. -/
def blocksCongr {α β : Type} (b : ℕ) (e : α ≃ β) : (α × Fin b) ⊕ α ≃ (β × Fin b) ⊕ β :=
  (e.prodCongr (Equiv.refl _)).sumCongr e

/-- The coordinates of two families of blocks. -/
def blocksSum (α β : Type) (b : ℕ) :
    ((α × Fin b) ⊕ α) ⊕ ((β × Fin b) ⊕ β) ≃ ((α ⊕ β) × Fin b) ⊕ (α ⊕ β) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumProdDistrib _ _ _).symm.sumCongr (Equiv.refl _))

/-- The blocks of `s` with the indices `φ`. -/
def blocksComp (d : ℕ) {p k : ℕ} (φ : Fin p → Fin k) (s : Fin (d * k) → I) : Fin (d * p) → I :=
  fun i => s (blockEquiv d k (φ ((blockEquiv d p).symm i).1, ((blockEquiv d p).symm i).2))

/-- Choosing blocks twice. -/
theorem blocksComp_comp (d : ℕ) {p q k : ℕ} (φ : Fin p → Fin q) (ψ : Fin q → Fin k)
    (s : Fin (d * k) → I) : blocksComp d φ (blocksComp d ψ s) = blocksComp d (ψ ∘ φ) s := by
  funext i
  simp [blocksComp]

/-- Choosing all blocks in their order. -/
theorem blocksComp_id (d : ℕ) {k : ℕ} (s : Fin (d * k) → I) : blocksComp d id s = s := by
  funext i
  simp [blocksComp]

/-- The choice of blocks is continuous. -/
theorem continuous_blocksComp (d : ℕ) {p k : ℕ} (φ : Fin p → Fin k) :
    Continuous (blocksComp d φ) := by
  unfold blocksComp
  fun_prop

variable (A : OrthogonalRingSpectrum.{0}) (d b : ℕ)

/-- The based maps from `p` spheres of dimension `d` to `A_{bp+p}`. -/
abbrev InvertedLevel (p : ℕ) : Type :=
  GenLoop (Fin (d * p)) (A.X (b * p + p)) (A.base (b * p + p))

namespace InvertedLevel

variable {A d b} {p q k : ℕ}

/-- The bijection of coordinates of an identification of the sets of blocks. -/
def mulEquiv (b : ℕ) (e : Fin p ⊕ Fin q ≃ Fin k) :
    Fin (b * p + p + (b * q + q)) ≃ Fin (b * k + k) :=
  finSumFinEquiv.symm.trans (((coordEquiv b p).symm.sumCongr (coordEquiv b q).symm).trans
    ((blocksSum _ _ b).trans ((blocksCongr b e).trans (coordEquiv b k))))

/-- The bijection of coordinates of a permutation of the blocks. -/
def actEquiv (b : ℕ) (e : Fin p ≃ Fin k) : Fin (b * p + p) ≃ Fin (b * k + k) :=
  (coordEquiv b p).symm.trans ((blocksCongr b e).trans (coordEquiv b k))

/-- The product of two maps for an identification of the sets of blocks. -/
def mul (e : Fin p ⊕ Fin q ≃ Fin k) (f : InvertedLevel A d b p) (g : InvertedLevel A d b q) :
    InvertedLevel A d b k :=
  ⟨⟨fun s => permute A (mulEquiv b e) (mulPoint (f (blocksComp d (e ∘ Sum.inl) s))
      (g (blocksComp d (e ∘ Sum.inr) s))),
    (continuous_permute _).comp ((A.continuous_μ _ _ _ rfl).comp
      ((f.1.continuous.comp (continuous_blocksComp d _)).prodMk
        (g.1.continuous.comp (continuous_blocksComp d _))))⟩, by
    rintro s ⟨i, hi⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv d k).surjective i
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · have h : f (blocksComp d (e ∘ Sum.inl) s) = A.base _ :=
        f.2 _ ⟨blockEquiv d p (i, j), by simpa [blocksComp] using hi⟩
      exact (congrArg (fun z => permute A (mulEquiv b e) (mulPoint z _)) h).trans
        ((congrArg (permute A (mulEquiv b e)) (mulPoint_base (A.base _) _).1).trans
          (permute_base _))
    · have h : g (blocksComp d (e ∘ Sum.inr) s) = A.base _ :=
        g.2 _ ⟨blockEquiv d q (i, j), by simpa [blocksComp] using hi⟩
      exact (congrArg (fun z => permute A (mulEquiv b e) (mulPoint _ z)) h).trans
        ((congrArg (permute A (mulEquiv b e)) (mulPoint_base _ (A.base _)).2).trans
          (permute_base _))⟩

/-- The action of a bijection of the blocks. -/
def act (e : Fin p ≃ Fin k) (f : InvertedLevel A d b p) : InvertedLevel A d b k :=
  ⟨⟨fun s => permute A (actEquiv b e) (f (blocksComp d e s)),
    (continuous_permute _).comp (f.1.continuous.comp (continuous_blocksComp d _))⟩, by
    rintro s ⟨i, hi⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv d k).surjective i
    obtain ⟨i, rfl⟩ := e.surjective i
    have h : f (blocksComp d e s) = A.base _ :=
      f.2 _ ⟨blockEquiv d p (i, j), by simpa [blocksComp] using hi⟩
    exact (congrArg (permute A (actEquiv b e)) h).trans (permute_base _)⟩

/-- The coordinates of the blocks with the indices `φ`. -/
def blocksMap {α β : Type} (b : ℕ) (φ : α → β) : (α × Fin b) ⊕ α → (β × Fin b) ⊕ β :=
  Sum.map (Prod.map φ id) φ

/-- The coordinates of composed maps of blocks. -/
theorem blocksMap_blocksMap {α β γ : Type} (b : ℕ) (φ : α → β) (ψ : β → γ)
    (t : (α × Fin b) ⊕ α) : blocksMap b ψ (blocksMap b φ t) = blocksMap b (ψ ∘ φ) t := by
  rcases t with ⟨i, j⟩ | i <;> rfl

/-- The identity of the blocks is the identity of the coordinates. -/
theorem blocksMap_id {α : Type} (b : ℕ) (t : (α × Fin b) ⊕ α) : blocksMap b id t = t := by
  rcases t with ⟨i, j⟩ | i <;> rfl

/-- The coordinates of the first factor of a product. -/
theorem mulEquiv_left (e : Fin p ⊕ Fin q ≃ Fin k) (t : (Fin p × Fin b) ⊕ Fin p) :
    mulEquiv b e (Fin.castAdd _ (coordEquiv b p t)) =
      coordEquiv b k (blocksMap b (e ∘ Sum.inl) t) := by
  rcases t with ⟨i, j⟩ | i <;> simp [mulEquiv, blocksSum, blocksCongr, blocksMap]

/-- The coordinates of the second factor of a product. -/
theorem mulEquiv_right (e : Fin p ⊕ Fin q ≃ Fin k) (t : (Fin q × Fin b) ⊕ Fin q) :
    mulEquiv b e (Fin.natAdd _ (coordEquiv b q t)) =
      coordEquiv b k (blocksMap b (e ∘ Sum.inr) t) := by
  rcases t with ⟨i, j⟩ | i <;> simp [mulEquiv, blocksSum, blocksCongr, blocksMap]

/-- The coordinates of moved blocks. -/
theorem actEquiv_apply (e : Fin p ≃ Fin k) (t : (Fin p × Fin b) ⊕ Fin p) :
    actEquiv b e (coordEquiv b p t) = coordEquiv b k (blocksMap b e t) := by
  rcases t with ⟨i, j⟩ | i <;> simp [actEquiv, blocksCongr, blocksMap]

/-- A bijection is determined on the coordinates of the blocks. -/
theorem equiv_ext_coord {N : ℕ} {E F : Fin (b * p + p) ≃ Fin N}
    (h : ∀ t, E (coordEquiv b p t) = F (coordEquiv b p t)) : E = F := by
  refine Equiv.ext fun i => ?_
  obtain ⟨t, rfl⟩ := (coordEquiv b p).surjective i
  exact h t

/-- A bijection is determined on the coordinates of two families of blocks. -/
theorem equiv_ext_coord₂ {N : ℕ} {E F : Fin (b * p + p + (b * q + q)) ≃ Fin N}
    (h₁ : ∀ t, E (Fin.castAdd _ (coordEquiv b p t)) = F (Fin.castAdd _ (coordEquiv b p t)))
    (h₂ : ∀ t, E (Fin.natAdd _ (coordEquiv b q t)) = F (Fin.natAdd _ (coordEquiv b q t))) :
    E = F := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨t, rfl⟩ := (coordEquiv b p).surjective i
    exact h₁ t
  | right i =>
    obtain ⟨t, rfl⟩ := (coordEquiv b q).surjective i
    exact h₂ t

/-- The actions of the bijections of the blocks compose. -/
theorem act_act (e : Fin p ≃ Fin q) (e' : Fin q ≃ Fin k) (f : InvertedLevel A d b p) :
    act e' (act e f) = act (e.trans e') f := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (permute A _ (f (blocksComp d e (blocksComp d e' s)))) = permute A _ (f _)
  rw [permute_permute, blocksComp_comp]
  exact congrArg (fun E => permute A E (f (blocksComp d (e' ∘ e) s)))
    (equiv_ext_coord fun t => by simp [actEquiv_apply, blocksMap_blocksMap])

/-- The identity acts as the identity. -/
theorem act_refl (f : InvertedLevel A d b p) : act (Equiv.refl _) f = f := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (f (blocksComp d id s)) = f s
  have h : actEquiv b (Equiv.refl (Fin p)) = Equiv.refl _ :=
    equiv_ext_coord fun t => (actEquiv_apply _ t).trans (congrArg _ (blocksMap_id b t))
  rw [blocksComp_id, h, permute_refl]

/-- The action on a product changes the identification of the sets of blocks. -/
theorem act_mul {l : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) (e' : Fin k ≃ Fin l)
    (f : InvertedLevel A d b p) (g : InvertedLevel A d b q) :
    act e' (mul e f g) = mul (e.trans e') f g := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (permute A _ (mulPoint (f (blocksComp d _ (blocksComp d e' s)))
    (g (blocksComp d _ (blocksComp d e' s))))) = permute A _ (mulPoint (f _) (g _))
  rw [permute_permute, blocksComp_comp, blocksComp_comp]
  exact congrArg (fun E => permute A E (mulPoint (f (blocksComp d (e' ∘ e ∘ Sum.inl) s))
    (g (blocksComp d (e' ∘ e ∘ Sum.inr) s)))) (equiv_ext_coord₂
      (fun t => by simp [mulEquiv_left, actEquiv_apply, blocksMap_blocksMap, Function.comp_assoc])
      (fun t => by simp [mulEquiv_right, actEquiv_apply, blocksMap_blocksMap,
        Function.comp_assoc]))

/-- The product of moved maps changes the identification of the sets of blocks. -/
theorem mul_act {p' q' : ℕ} (a : Fin p ≃ Fin p') (c : Fin q ≃ Fin q') (e : Fin p' ⊕ Fin q' ≃ Fin k)
    (f : InvertedLevel A d b p) (g : InvertedLevel A d b q) :
    mul e (act a f) (act c g) = mul ((a.sumCongr c).trans e) f g := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (mulPoint (permute A _ (f (blocksComp d a (blocksComp d _ s))))
    (permute A _ (g (blocksComp d c (blocksComp d _ s))))) = permute A _ (mulPoint (f _) (g _))
  rw [mulPoint_permute, permute_permute, blocksComp_comp, blocksComp_comp]
  exact congrArg (fun E => permute A E (mulPoint (f (blocksComp d ((e ∘ Sum.inl) ∘ a) s))
    (g (blocksComp d ((e ∘ Sum.inr) ∘ c) s)))) (equiv_ext_coord₂
      (fun t => by
        simp [mulEquiv_left, actEquiv_apply, blocksMap_blocksMap, Function.comp_assoc]
        rfl)
      (fun t => by
        simp [mulEquiv_right, actEquiv_apply, blocksMap_blocksMap, Function.comp_assoc]
        rfl))

/-- The products are associative. -/
theorem mul_assoc {r m n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin m) (e' : Fin m ⊕ Fin r ≃ Fin k)
    (a : Fin q ⊕ Fin r ≃ Fin n) (a' : Fin p ⊕ Fin n ≃ Fin k)
    (h : (e.sumCongr (Equiv.refl _)).trans e' =
      (Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr a).trans a'))
    (f : InvertedLevel A d b p) (g : InvertedLevel A d b q) (o : InvertedLevel A d b r) :
    mul e' (mul e f g) o = mul a' f (mul a g o) := by
  have h₁ : (e' ∘ Sum.inl) ∘ e ∘ Sum.inl = a' ∘ Sum.inl :=
    funext fun i => congrArg (fun E => E (Sum.inl (Sum.inl i))) h
  have h₂ : (e' ∘ Sum.inl) ∘ e ∘ Sum.inr = (a' ∘ Sum.inr) ∘ a ∘ Sum.inl :=
    funext fun i => congrArg (fun E => E (Sum.inl (Sum.inr i))) h
  have h₃ : e' ∘ Sum.inr = (a' ∘ Sum.inr) ∘ a ∘ Sum.inr :=
    funext fun i => congrArg (fun E => E (Sum.inr i)) h
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (mulPoint (permute A _ (mulPoint (f (blocksComp d _ (blocksComp d _ s)))
    (g (blocksComp d _ (blocksComp d _ s))))) (o (blocksComp d _ s))) =
    permute A _ (mulPoint (f (blocksComp d _ s)) (permute A _ (mulPoint
      (g (blocksComp d _ (blocksComp d _ s))) (o (blocksComp d _ (blocksComp d _ s))))))
  simp only [blocksComp_comp, h₁, h₂, h₃]
  have key₁ (x : A.X (b * p + p + (b * q + q))) (z : A.X (b * r + r)) :=
    mulPoint_permute (mulEquiv b e) (Equiv.refl _) x z
  have key₂ (x : A.X (b * p + p)) (z : A.X (b * q + q + (b * r + r))) :=
    mulPoint_permute (Equiv.refl _) (mulEquiv b a) x z
  simp only [permute_refl] at key₁ key₂
  rw [key₁, key₂, mulPoint_assoc, permute_permute, permute_permute, permute_permute]
  congr 1
  refine Equiv.ext fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨t, rfl⟩ := (coordEquiv b p).surjective i
    simp [mulEquiv_left, blocksMap_blocksMap, h₁]
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨t, rfl⟩ := (coordEquiv b q).surjective i
      simp [mulEquiv_left, mulEquiv_right, blocksMap_blocksMap, h₂]
    | right i =>
      obtain ⟨t, rfl⟩ := (coordEquiv b r).surjective i
      simp [mulEquiv_right, blocksMap_blocksMap, h₃]

/-- A map with central values commutes with all maps. -/
theorem mul_comm_of_central {w : InvertedLevel A d b p} (hw : ∀ s, IsCentralPoint (w s))
    (e : Fin p ⊕ Fin q ≃ Fin k) (f : InvertedLevel A d b q) :
    mul e w f = mul ((Equiv.sumComm _ _).trans e) f w := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (mulPoint (w (blocksComp d _ s)) (f (blocksComp d _ s))) =
    permute A _ (mulPoint (f (blocksComp d (e ∘ Sum.inr) s)) (w (blocksComp d (e ∘ Sum.inl) s)))
  rw [hw, permute_permute]
  congr 1
  exact equiv_ext_coord₂ (fun t => by simp [mulEquiv_left, mulEquiv_right]; rfl)
    (fun t => by simp [mulEquiv_left, mulEquiv_right]; rfl)

variable (A d b) in
/-- The constant map with value the unit of `A`. -/
def one : InvertedLevel A d b 0 :=
  ⟨⟨fun _ => permute A (finCongr (by simp)) A.ι, continuous_const⟩, fun _ ⟨i, _⟩ => i.elim0⟩

/-- The unit is a unit on the left. -/
theorem one_mul (e : Fin 0 ⊕ Fin q ≃ Fin k) (f : InvertedLevel A d b q) :
    mul e (one A d b) f = act ((Equiv.emptySum _ _).symm.trans e) f := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (mulPoint (permute A _ A.ι) (f (blocksComp d (e ∘ Sum.inr) s))) =
    permute A _ (f (blocksComp d (e ∘ Sum.inr) s))
  have h₁ (x : A.X (b * q + q)) := mulPoint_permute (finCongr (show 0 = b * 0 + 0 by simp))
    (Equiv.refl _) A.ι x
  have h₂ (x : A.X (b * q + q)) :
      mulPoint A.ι x = permute A (finCongr (Nat.zero_add _).symm) x := by
    have h := (A.μ_unit _ x).1
    rw [μ_eq_permute] at h
    conv_rhs => rw [← h]
    rw [permute_permute]
    exact (permute_refl _).symm
  simp only [permute_refl] at h₁
  rw [h₁, h₂, permute_permute, permute_permute]
  congr 1
  refine equiv_ext_coord fun t => ?_
  refine Eq.trans ?_ (actEquiv_apply _ t).symm
  refine Eq.trans ?_ (mulEquiv_right e t)
  refine congrArg (mulEquiv b e) ?_
  change sumFin _ _ (Fin.cast (Nat.zero_add _).symm (coordEquiv b q t)) = _
  rw [show Fin.cast (Nat.zero_add _).symm (coordEquiv b q t) = Fin.natAdd 0 (coordEquiv b q t) from
    Fin.ext (Nat.zero_add _).symm, sumFin_right]
  rfl

/-- The unit is a unit on the right. -/
theorem mul_one (e : Fin p ⊕ Fin 0 ≃ Fin k) (f : InvertedLevel A d b p) :
    mul e f (one A d b) = act ((Equiv.sumEmpty _ _).symm.trans e) f := by
  refine GenLoop.ext _ _ fun s => ?_
  change permute A _ (mulPoint (f (blocksComp d (e ∘ Sum.inl) s)) (permute A _ A.ι)) =
    permute A _ (f (blocksComp d (e ∘ Sum.inl) s))
  have h₁ (x : A.X (b * p + p)) := mulPoint_permute (Equiv.refl _)
    (finCongr (show 0 = b * 0 + 0 by simp)) x A.ι
  have h₂ (x : A.X (b * p + p)) : mulPoint x A.ι = x := (A.μ_unit _ x).2
  simp only [permute_refl] at h₁
  rw [h₁, h₂, permute_permute]
  congr 1
  refine equiv_ext_coord fun t => ?_
  refine Eq.trans ?_ (actEquiv_apply _ t).symm
  refine Eq.trans ?_ (mulEquiv_left e t)
  exact congrArg (mulEquiv b e) (sumFin_left (m := 0) (coordEquiv b p t) _ _)

end InvertedLevel

end ComplementaryLemmas
