/-
The laws of a cocone between families given up to equality.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MovedLaws

/-!
# The laws of a cocone at families given by equations

Each law of a cocone holds with every family occurring in it replaced by one equal to it and every
renumbering by one equal to it, the casts being inserted.  In this form the laws apply to families
built in another way whose operations agree with those of configurations.

## Main results

* `Canon.DiscCocone.fuse_fuse_cast`, `unit_unit_cast`, `fuse_unit_cast`: operations commute.
* `Canon.DiscCocone.fuse_assoc_cast`, `grow_left_cast`, `grow_right_cast`, `halfTurn_cast`,
  `fullTurn_cast`: the motions.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscCocone

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (σ : DiscCocone k A E o)
  {r : ℕ}

/-- A renumbering passes splitting. -/
theorem fuse_relabel_cast {eB eB' : DiscEmbeddings o (r + 1)} {x x' x'' : DiscEmbeddings o (r + 2)}
    {τ : Equiv.Perm (Fin r)} {τ₂ : Equiv.Perm (Fin (r + 2))} {τ₁ : Equiv.Perm (Fin (r + 1))}
    (h₂ : τ₂ = fixFirst (fixFirst τ)) (h₁ : τ₁ = fixFirst τ) {X X' : Fin (r + 2) → A}
    (hx : x = (DiscConfiguration.pair r).precomp eB)
    (hx' : x' = (DiscConfiguration.pair r).precomp eB') (hc : x'' = x')
    (he : x'' = (DiscConfiguration.relabel τ₂).precomp x) (hX : X' = X ∘ τ₂)
    (hB : eB' = (DiscConfiguration.relabel τ₁).precomp eB)
    (hm : (DiscTuple.merge A r).obj X' = (DiscTuple.merge A r).obj X ∘ τ₁) :
    σ.move τ₂ he hX ≪≫ σ.value.cast hx rfl ≪≫ DiscValue.fuseAt σ.fuse eB X =
      σ.value.cast hc rfl ≪≫ (σ.value.cast hx' rfl ≪≫ DiscValue.fuseAt σ.fuse eB' X') ≪≫
        σ.move τ₁ hB hm := by
  subst h₂ h₁ hx hc hx'
  simp only [cast_refl, Iso.refl_trans]
  exact σ.move_fuse τ hB hX he hm

/-- A renumbering passes forgetting. -/
theorem unit_relabel_cast {eB eB' : DiscEmbeddings o (r + 1)} {x x' x'' : DiscEmbeddings o r}
    {τ τ₂ : Equiv.Perm (Fin r)} {τ₁ : Equiv.Perm (Fin (r + 1))}
    (h₂ : τ₂ = τ) (h₁ : τ₁ = fixFirst τ) {X X' : Fin r → A}
    (hx : x = (DiscConfiguration.drop r).precomp eB)
    (hx' : x' = (DiscConfiguration.drop r).precomp eB') (hc : x'' = x')
    (he : x'' = (DiscConfiguration.relabel τ₂).precomp x) (hX : X' = X ∘ τ₂)
    (hB : eB' = (DiscConfiguration.relabel τ₁).precomp eB)
    (hm : (Fin.cons (𝟙_ A) X' : Fin (r + 1) → A) = Fin.cons (𝟙_ A) X ∘ τ₁) :
    σ.move τ₂ he hX ≪≫ σ.value.cast hx rfl ≪≫ DiscValue.unitAt σ.unit eB X =
      σ.value.cast hc rfl ≪≫ (σ.value.cast hx' rfl ≪≫ DiscValue.unitAt σ.unit eB' X') ≪≫
        σ.move τ₁ hB hm := by
  subst h₂ h₁ hx hc hx'
  simp only [cast_refl, Iso.refl_trans]
  exact σ.move_unit τ₂ hB hX he hm

/-- Splittings in two discs commute. -/
theorem fuse_fuse_cast {eB eS : DiscEmbeddings o (r + 2)} {x x₁ : DiscEmbeddings o (r + 4)}
    {y₀ y₁ y₂ z₀ : DiscEmbeddings o (r + 3)}
    {τ : Equiv.Perm (Fin (r + 3))} {ρ : Equiv.Perm (Fin (r + 4))} {τ' : Equiv.Perm (Fin (r + 2))}
    (hτ : τ = swapOuter r) (hρ : ρ = reverseFour r) (hτ' : τ' = swapFirst r)
    (a b c d : A) (T : Fin r → A)
    (hy₀ : y₀ = (DiscConfiguration.pair (r + 1)).precomp eB)
    (hy₁ : y₁ = (DiscConfiguration.relabel τ).precomp y₀)
    (hx : x = (DiscConfiguration.pair (r + 2)).precomp y₁)
    (hS : eS = (DiscConfiguration.relabel τ').precomp eB)
    (hz₀ : z₀ = (DiscConfiguration.pair (r + 1)).precomp eS)
    (hy₂ : y₂ = (DiscConfiguration.relabel τ).precomp z₀)
    (hx₁ : x₁ = (DiscConfiguration.pair (r + 2)).precomp y₂)
    (he : x = (DiscConfiguration.relabel ρ).precomp x₁)
    (l₁ : (Fin.cons (a ⊗ b) (Fin.cons c (Fin.cons d T)) : Fin (r + 3) → A) =
      Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) ∘ τ)
    (l₂ : (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))) : Fin (r + 4) → A) =
      Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ ρ)
    (l₃ : (Fin.cons (d ⊗ c) (Fin.cons b (Fin.cons a T)) : Fin (r + 3) → A) =
      Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) ∘ τ)
    (l₄ : (Fin.cons (a ⊗ b) (Fin.cons (d ⊗ c) T) : Fin (r + 2) → A) =
      Fin.cons (d ⊗ c) (Fin.cons (a ⊗ b) T) ∘ τ') :
    (σ.value.cast hx rfl ≪≫
        DiscValue.fuseAt σ.fuse y₁ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))))) ≪≫
      σ.move τ hy₁ l₁ ≪≫ σ.value.cast hy₀ rfl ≪≫
        DiscValue.fuseAt σ.fuse eB (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      σ.move ρ he l₂ ≪≫ (σ.value.cast hx₁ rfl ≪≫
        DiscValue.fuseAt σ.fuse y₂ (Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))))) ≪≫
      σ.move τ hy₂ l₃ ≪≫ (σ.value.cast hz₀ rfl ≪≫
        DiscValue.fuseAt σ.fuse eS (Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)))) ≪≫
      σ.move τ' hS l₄ := by
  subst hτ hρ hτ' hy₀ hy₁ hx hS hz₀ hy₂ hx₁
  have h := σ.fuse_fuse eB a b c d T
  simp only [move, cast_refl, Iso.trans_assoc, Iso.refl_trans] at h ⊢
  exact h

/-- Two forgettings commute. -/
theorem unit_unit_cast {eB eS : DiscEmbeddings o (r + 2)} {y₀ z₀ : DiscEmbeddings o (r + 1)}
    {x x₁ : DiscEmbeddings o r} {τ : Equiv.Perm (Fin (r + 2))} (hτ : τ = swapFirst r)
    (T : Fin r → A) (hy₀ : y₀ = (DiscConfiguration.drop (r + 1)).precomp eB)
    (hx : x = (DiscConfiguration.drop r).precomp y₀)
    (hS : eS = (DiscConfiguration.relabel τ).precomp eB)
    (hz₀ : z₀ = (DiscConfiguration.drop (r + 1)).precomp eS)
    (hx₁ : x₁ = (DiscConfiguration.drop r).precomp z₀) (he : x = x₁)
    (l : (Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) : Fin (r + 2) → A) =
      Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ τ) :
    (σ.value.cast hx rfl ≪≫ DiscValue.unitAt σ.unit y₀ T) ≪≫ σ.value.cast hy₀ rfl ≪≫
        DiscValue.unitAt σ.unit eB _ =
      σ.value.cast he rfl ≪≫ (σ.value.cast hx₁ rfl ≪≫ DiscValue.unitAt σ.unit z₀ T) ≪≫
        (σ.value.cast hz₀ rfl ≪≫ DiscValue.unitAt σ.unit eS _) ≪≫ σ.move τ hS l := by
  subst hτ hy₀ hx hS hz₀ hx₁
  have h := σ.unit_unit eB T
  simp only [cast_refl, Iso.refl_trans] at h ⊢
  exact h

/-- Splitting and forgetting in two discs commute. -/
theorem fuse_unit_cast {eB eS : DiscEmbeddings o (r + 2)} {y₀ : DiscEmbeddings o (r + 1)}
    {x x₁ : DiscEmbeddings o (r + 2)} {z₀ z₁ : DiscEmbeddings o (r + 3)}
    {τ : Equiv.Perm (Fin (r + 3))} {τ' : Equiv.Perm (Fin (r + 2))}
    (hτ : τ = swapOuter r) (hτ' : τ' = swapFirst r) (a b : A) (T : Fin r → A)
    (hS : eS = (DiscConfiguration.relabel τ').precomp eB)
    (hy₀ : y₀ = (DiscConfiguration.drop (r + 1)).precomp eS)
    (hx : x = (DiscConfiguration.pair r).precomp y₀)
    (hz₀ : z₀ = (DiscConfiguration.pair (r + 1)).precomp eB)
    (hz₁ : z₁ = (DiscConfiguration.relabel τ).precomp z₀)
    (hx₁ : x₁ = (DiscConfiguration.drop (r + 2)).precomp z₁)
    (he : x = (DiscConfiguration.relabel τ').precomp x₁)
    (l₁ : (Fin.cons (𝟙_ A) (Fin.cons (a ⊗ b) T) : Fin (r + 2) → A) =
      Fin.cons (a ⊗ b) (Fin.cons (𝟙_ A) T) ∘ τ')
    (l₂ : (Fin.cons a (Fin.cons b T) : Fin (r + 2) → A) = Fin.cons b (Fin.cons a T) ∘ τ')
    (l₃ : (Fin.cons (𝟙_ A) (Fin.cons b (Fin.cons a T)) : Fin (r + 3) → A) =
      Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)) ∘ τ) :
    (σ.value.cast hx rfl ≪≫ DiscValue.fuseAt σ.fuse y₀ (Fin.cons a (Fin.cons b T))) ≪≫
        (σ.value.cast hy₀ rfl ≪≫ DiscValue.unitAt σ.unit eS _) ≪≫ σ.move τ' hS l₁ =
      σ.move τ' he l₂ ≪≫ (σ.value.cast hx₁ rfl ≪≫ DiscValue.unitAt σ.unit z₁ _) ≪≫
        σ.move τ hz₁ l₃ ≪≫ σ.value.cast hz₀ rfl ≪≫
          DiscValue.fuseAt σ.fuse eB (Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T))) := by
  subst hτ hτ' hS hy₀ hx hz₀ hz₁ hx₁
  have h := σ.fuse_unit eB a b T
  simp only [move, cast_refl, Iso.trans_assoc, Iso.refl_trans] at h ⊢
  exact h

/-- The associator is the motion of straightening three discs. -/
theorem fuse_assoc_cast {eB : DiscEmbeddings o (r + 1)} {y₀ z₀ z₁ : DiscEmbeddings o (r + 2)}
    {x x' x₁ : DiscEmbeddings o (r + 3)}
    {τ : Equiv.Perm (Fin (r + 3))} {τ' : Equiv.Perm (Fin (r + 2))}
    (hτ : τ = rotateThree r) (hτ' : τ' = swapFirst r) (a b c : A) (T : Fin r → A)
    (hy₀ : y₀ = (DiscConfiguration.pair r).precomp eB)
    (hx : x = (DiscConfiguration.pair (r + 1)).precomp y₀)
    (hz₀ : z₀ = (DiscConfiguration.pair r).precomp eB)
    (hz₁ : z₁ = (DiscConfiguration.relabel τ').precomp z₀)
    (hx₁ : x₁ = (DiscConfiguration.pair (r + 1)).precomp z₁)
    (q : Path x x') (hq : ∀ t, q t = ((DiscMotion.assoc r).config t).precomp eB)
    (he : x' = (DiscConfiguration.relabel τ).precomp x₁)
    {f : (Fin.cons ((a ⊗ b) ⊗ c) T : Fin (r + 1) → A) ≅ Fin.cons (a ⊗ (b ⊗ c)) T}
    (hf : f = DiscTuple.consIso (α_ a b c) T)
    (l₁ : (Fin.cons a (Fin.cons b (Fin.cons c T)) : Fin (r + 3) → A) =
      Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ τ)
    (l₂ : (Fin.cons (b ⊗ c) (Fin.cons a T) : Fin (r + 2) → A) =
      Fin.cons a (Fin.cons (b ⊗ c) T) ∘ τ') :
    (σ.value.cast hx rfl ≪≫ DiscValue.fuseAt σ.fuse y₀ (Fin.cons a (Fin.cons b (Fin.cons c T)))) ≪≫
        (σ.value.cast hy₀ rfl ≪≫ DiscValue.fuseAt σ.fuse eB (Fin.cons (a ⊗ b) (Fin.cons c T))) ≪≫
        σ.value.mapIso eB f =
      σ.value.transport q (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫ σ.move τ he l₁ ≪≫
        (σ.value.cast hx₁ rfl ≪≫
          DiscValue.fuseAt σ.fuse z₁ (Fin.cons b (Fin.cons c (Fin.cons a T)))) ≪≫
        σ.move τ' hz₁ l₂ ≪≫ σ.value.cast hz₀ rfl ≪≫
          DiscValue.fuseAt σ.fuse eB (Fin.cons a (Fin.cons (b ⊗ c) T)) := by
  subst hτ hτ' hy₀ hx hz₀ hz₁ hx₁ he hf
  obtain rfl : q = (DiscMotion.assoc r).path eB (DiscMotion.assoc_zero eB) (DiscMotion.assoc_one eB) :=
    Path.ext (funext hq)
  have h := σ.fuse_assoc eB a b c T
  simp only [DiscValue.transportMotion, move, cast_refl, Iso.trans_assoc, Iso.refl_trans] at h ⊢
  erw [Iso.refl_trans]
  exact h

/-- The left unitor is the motion growing the second disc. -/
theorem grow_left_cast {eB x' : DiscEmbeddings o (r + 1)} {y₀ : DiscEmbeddings o (r + 2)}
    {x : DiscEmbeddings o (r + 1)} (a : A) (T : Fin r → A)
    (hy₀ : y₀ = (DiscConfiguration.pair r).precomp eB)
    (hx : x = (DiscConfiguration.drop (r + 1)).precomp y₀) (hx' : x' = eB)
    (q : Path x x') (hq : ∀ t, q t = ((DiscMotion.grow r 1 norm_one).config t).precomp eB)
    {f : (Fin.cons (𝟙_ A ⊗ a) T : Fin (r + 1) → A) ≅ Fin.cons a T}
    (hf : f = DiscTuple.consIso (λ_ a) T) :
    (σ.value.cast hx rfl ≪≫ DiscValue.unitAt σ.unit y₀ (Fin.cons a T)) ≪≫
        (σ.value.cast hy₀ rfl ≪≫
          DiscValue.fuseAt σ.fuse eB (Fin.cons (𝟙_ A) (Fin.cons a T))) ≪≫
        σ.value.mapIso eB f =
      σ.value.transport q (Fin.cons a T) ≪≫ σ.value.cast hx' rfl := by
  subst hy₀ hx hx' hf
  obtain rfl : q = (DiscMotion.grow r 1 norm_one).path _ (DiscMotion.grow_one_zero _)
      (DiscMotion.grow_one 1 norm_one _) := Path.ext (funext hq)
  refine Eq.trans ?_ (Iso.trans_refl _).symm
  have h := σ.fuse_unit_left x' a T
  simp only [DiscValue.transportMotion, cast_refl, Iso.refl_trans] at h ⊢
  exact h

/-- The right unitor is the motion growing the first disc. -/
theorem grow_right_cast {eB x' : DiscEmbeddings o (r + 1)} {y₀ y₁ : DiscEmbeddings o (r + 2)}
    {x : DiscEmbeddings o (r + 1)} {τ : Equiv.Perm (Fin (r + 2))} (hτ : τ = swapFirst r)
    (a : A) (T : Fin r → A)
    (hy₀ : y₀ = (DiscConfiguration.pair r).precomp eB)
    (hy₁ : y₁ = (DiscConfiguration.relabel τ).precomp y₀)
    (hx : x = (DiscConfiguration.drop (r + 1)).precomp y₁) (hx' : x' = eB)
    (q : Path x x') (hq : ∀ t, q t = ((DiscMotion.grow r (-1) (by simp)).config t).precomp eB)
    {f : (Fin.cons (a ⊗ 𝟙_ A) T : Fin (r + 1) → A) ≅ Fin.cons a T}
    (hf : f = DiscTuple.consIso (ρ_ a) T)
    (l : (Fin.cons (𝟙_ A) (Fin.cons a T) : Fin (r + 2) → A) =
      Fin.cons a (Fin.cons (𝟙_ A) T) ∘ τ) :
    (σ.value.cast hx rfl ≪≫ DiscValue.unitAt σ.unit y₁ (Fin.cons a T)) ≪≫ σ.move τ hy₁ l ≪≫
        (σ.value.cast hy₀ rfl ≪≫
          DiscValue.fuseAt σ.fuse eB (Fin.cons a (Fin.cons (𝟙_ A) T))) ≪≫
        σ.value.mapIso eB f =
      σ.value.transport q (Fin.cons a T) ≪≫ σ.value.cast hx' rfl := by
  subst hτ hy₀ hy₁ hx hx' hf
  obtain rfl : q = (DiscMotion.grow r (-1) (by simp)).path _ (DiscMotion.grow_neg_one_zero _)
      (DiscMotion.grow_one (-1) (by simp) _) := Path.ext (funext hq)
  refine Eq.trans ?_ (Iso.trans_refl _).symm
  have h := σ.fuse_unit_right x' a T
  simp only [DiscValue.transportMotion, move, cast_refl, Iso.trans_assoc, Iso.refl_trans] at h ⊢
  exact h

/-- The braiding is the half turn. -/
theorem halfTurn_cast {eB : DiscEmbeddings o (r + 1)} {y₀ y₁ x' : DiscEmbeddings o (r + 2)}
    {τ : Equiv.Perm (Fin (r + 2))} (hτ : τ = swapFirst r) (a b : A) (T : Fin r → A)
    (hy₀ : y₀ = (DiscConfiguration.pair r).precomp eB)
    (hy₁ : y₁ = (DiscConfiguration.pair r).precomp eB)
    (q : Path y₀ x') (hq : ∀ t, q t = ((DiscMotion.halfTurn r).config t).precomp eB)
    (he : x' = (DiscConfiguration.relabel τ).precomp y₁)
    {f : (Fin.cons (a ⊗ b) T : Fin (r + 1) → A) ≅ Fin.cons (b ⊗ a) T}
    (hf : f = DiscTuple.consIso (β_ a b) T)
    (l : (Fin.cons a (Fin.cons b T) : Fin (r + 2) → A) = Fin.cons b (Fin.cons a T) ∘ τ) :
    (σ.value.cast hy₀ rfl ≪≫ DiscValue.fuseAt σ.fuse eB (Fin.cons a (Fin.cons b T))) ≪≫
        σ.value.mapIso eB f =
      σ.value.transport q (Fin.cons a (Fin.cons b T)) ≪≫ σ.move τ he l ≪≫
        σ.value.cast hy₁ rfl ≪≫ DiscValue.fuseAt σ.fuse eB (Fin.cons b (Fin.cons a T)) := by
  subst hτ hy₀ hy₁ he hf
  obtain rfl : q = (DiscMotion.halfTurn r).path eB (DiscMotion.halfTurn_zero eB)
      (DiscMotion.halfTurn_one eB) := Path.ext (funext hq)
  have h := σ.fuse_braiding eB a b T
  simp only [DiscValue.transportMotion, move, cast_refl, Iso.trans_assoc, Iso.refl_trans] at h ⊢
  exact h

/-- The twist is the full turn. -/
theorem fullTurn_cast {eB : DiscEmbeddings o (r + 1)} (a : A) (T : Fin r → A)
    (q : Path eB eB) (hq : ∀ t, q t = ((DiscMotion.fullTurn r).config t).precomp eB)
    {f : (Fin.cons a T : Fin (r + 1) → A) ≅ Fin.cons a T}
    (hf : f = DiscTuple.consIso (BalancedBraided.twist a) T) :
    σ.value.transport q (Fin.cons a T) = σ.value.mapIso eB f := by
  subst hf
  obtain rfl : q = (DiscMotion.fullTurn r).path eB (DiscMotion.fullTurn_zero eB)
      (DiscMotion.fullTurn_one eB) := Path.ext (funext hq)
  exact σ.turn_twist eB a T

end Canon.DiscCocone

end
