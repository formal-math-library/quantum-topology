/-
Moving the root of a tree past a letter replaced by a word.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordRoots

/-!
# Rotations of marked words

Let a linear map on a Lie algebra with the infinitesimal braid relations vanish on
`⁅Θ a X + Θ b X, Θ a Y⁆` whenever the words `X`, `Y` share no letter and have all letters but
`a`. Then it takes the same value on the word of a tree read through an edge between the letters
`a` and `b` and on the word in which `b` is replaced by the side of `a` turned round: the tree
cut at that edge and glued at `a`, `b`.

## Main definitions

* `ChordRoot.substLetter`: one letter replaced by a word.

## Main results

* `ChordRoot.Marked.plug`: a marked word in place of the marked letter.
* `ChordRoot.Marked.apply_rotate`: the value of a rotated word.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

variable {R : Type*} [CommRing R] {X : Type*} [DecidableEq X]

/-- The letter `w` replaced by the word `N`. -/
def substLetter (w : X) (N : FreeLieAlgebra R X) :
    FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X :=
  FreeLieAlgebra.lift R (Function.update (FreeLieAlgebra.of R) w N)

@[simp]
theorem substLetter_of_self (w : X) (N : FreeLieAlgebra R X) :
    substLetter w N (FreeLieAlgebra.of R w) = N := by
  rw [substLetter, FreeLieAlgebra.lift_of_apply, Function.update_self]

theorem substLetter_of_ne {w p : X} (h : p ≠ w) (N : FreeLieAlgebra R X) :
    substLetter w N (FreeLieAlgebra.of R p) = FreeLieAlgebra.of R p := by
  rw [substLetter, FreeLieAlgebra.lift_of_apply, Function.update_of_ne h]

/-- Two replacements of one letter are one. -/
theorem substLetter_substLetter (w : X) (M N K : FreeLieAlgebra R X) :
    substLetter w N (substLetter w M K) = substLetter w (substLetter w N M) K := by
  refine LieHom.congr_fun (FreeLieAlgebra.hom_ext fun p => ?_ :
    (substLetter w N).comp (substLetter w M) = substLetter w (substLetter w N M)) K
  rw [LieHom.comp_apply]
  rcases eq_or_ne p w with rfl | h
  · rw [substLetter_of_self, substLetter_of_self]
  · rw [substLetter_of_ne h, substLetter_of_ne h, substLetter_of_ne h]

/-- A map which fixes the letters of a bracketing fixes it. -/
theorem Bracketing.lieHom_apply {S : Finset X} {K : FreeLieAlgebra R X} (hK : Bracketing S K)
    {h : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X}
    (hfix : ∀ p ∈ S, h (FreeLieAlgebra.of R p) = FreeLieAlgebra.of R p) : h K = K := by
  induction hK with
  | of p => exact hfix p (Finset.mem_singleton_self p)
  | lie _ _ _ ihJ ihK =>
    rw [LieHom.map_lie, ihJ fun p hp => hfix p (Finset.mem_union_left _ hp),
      ihK fun p hp => hfix p (Finset.mem_union_right _ hp)]

/-- A bracketing without the letter is not changed by replacing it. -/
theorem Bracketing.substLetter_eq {S : Finset X} {K : FreeLieAlgebra R X} (hK : Bracketing S K)
    {w : X} (hw : w ∉ S) (N : FreeLieAlgebra R X) : substLetter w N K = K :=
  hK.lieHom_apply fun p hp => substLetter_of_ne (fun e : p = w => hw (e ▸ hp)) N

/-- Rerooting commutes with maps which fix the other letters. -/
theorem Marked.lieHom_apply {w : X} {S : Finset X} {J : FreeLieAlgebra R X}
    {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (hJ : Marked w S J ρ)
    {h : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X}
    (hfix : ∀ p ∈ S, p ≠ w → h (FreeLieAlgebra.of R p) = FreeLieAlgebra.of R p)
    (Z : FreeLieAlgebra R X) : h (ρ Z) = ρ (h Z) := by
  induction hJ generalizing Z with
  | of => rfl
  | @left S T J K ρ hST hm hK ih =>
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    rw [ih fun p hp => hfix p (Finset.mem_union_left _ hp), LieHom.map_lie,
      hK.lieHom_apply fun p hp => hfix p (Finset.mem_union_right _ hp)
        (fun e => Finset.disjoint_left.mp hST hm.mem (e ▸ hp))]
  | @right S T J K ρ hST hJ hm ih =>
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, map_neg]
    rw [ih fun p hp => hfix p (Finset.mem_union_right _ hp), LieHom.map_lie,
      hJ.lieHom_apply fun p hp => hfix p (Finset.mem_union_left _ hp)
        (fun e => Finset.disjoint_right.mp hST hm.mem (e ▸ hp))]

/-- **A marked word in place of the marked letter.** -/
theorem Marked.plug {w : X} {S T : Finset X} {K N : FreeLieAlgebra R X}
    {ρ σ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (hK : Marked w S K ρ)
    (hN : Marked w T N σ) (hd : Disjoint (S.erase w) T) :
    Marked w (S.erase w ∪ T) (substLetter w N K) (σ ∘ₗ ρ) := by
  induction hK with
  | of => simpa using hN
  | @left S S' J K ρ hSS hm hK ih =>
    have hw : w ∉ S' := fun h => Finset.disjoint_left.mp hSS hm.mem h
    have he : (S ∪ S').erase w = S.erase w ∪ S' := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hw]
    rw [he, Finset.disjoint_union_left] at hd
    rw [LieHom.map_lie, hK.substLetter_eq hw, he, Finset.union_right_comm, ← LinearMap.comp_assoc]
    exact Marked.left (Finset.disjoint_union_left.mpr
      ⟨hSS.mono_left (Finset.erase_subset _ _), hd.2.symm⟩) (ih hd.1) hK
  | @right S S' J K ρ hSS hJ hm ih =>
    have hw : w ∉ S := fun h => Finset.disjoint_left.mp hSS h hm.mem
    have he : (S ∪ S').erase w = S ∪ S'.erase w := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hw]
    rw [he, Finset.disjoint_union_left] at hd
    rw [LieHom.map_lie, hJ.substLetter_eq hw, he, Finset.union_assoc, LinearMap.comp_neg,
      ← LinearMap.comp_assoc]
    exact Marked.right (Finset.disjoint_union_right.mpr
      ⟨hSS.mono_right (Finset.erase_subset _ _), hd.1⟩) hJ (ih hd.2)

/-- A rerooted word with a marked word at the old root is marked. -/
theorem Marked.reroot {v w : X} {S : Finset X} {J : FreeLieAlgebra R X}
    {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (hJ : Marked v S J ρ)
    {U : Finset X} {Z : FreeLieAlgebra R X} {σ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X}
    (hZ : Marked w U Z σ) (hd : Disjoint (S.erase v) U) :
    ∃ σ', Marked w (S.erase v ∪ U) (ρ Z) σ' := by
  induction hJ generalizing U Z σ with
  | of => exact ⟨σ, by simpa using hZ⟩
  | @left S T J K ρ hST hm hK ih =>
    have hv : v ∉ T := fun h => Finset.disjoint_left.mp hST hm.mem h
    have he : (S ∪ T).erase v = S.erase v ∪ T := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hv]
    rw [he, Finset.disjoint_union_left] at hd
    rw [he, Finset.union_assoc]
    exact ih (Marked.right hd.2 hK hZ)
      (Finset.disjoint_union_right.mpr ⟨hST.mono_left (Finset.erase_subset _ _), hd.1⟩)
  | @right S T J K ρ hST hJ hm ih =>
    have hv : v ∉ S := fun h => Finset.disjoint_left.mp hST h hm.mem
    have he : (S ∪ T).erase v = S ∪ T.erase v := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hv]
    rw [he, Finset.disjoint_union_left] at hd
    rw [he, Finset.union_comm S, Finset.union_assoc, Finset.union_comm S,
      LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, ← map_neg, lie_skew]
    exact ih (Marked.left hd.1.symm hZ hJ)
      (Finset.disjoint_union_right.mpr ⟨hd.2, hST.symm.mono_left (Finset.erase_subset _ _)⟩)

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤] {W : Type*} [AddCommGroup W] [Module R W]
  {t : X → X → 𝔤} [Fintype X]

/-- **A rotated word has the same value**, where exchanges across the letters `a`, `b` vanish. -/
theorem Marked.apply_rotate (ht : IsInfinitesimalBraid t) (ψ : 𝔤 →ₗ[R] W) {a b : X}
    (hx : ∀ (S : Finset X) (U Y : FreeLieAlgebra R X), a ∉ S → b ∉ S → Bracketing S U →
      Bracketing (insert a S)ᶜ Y →
      ψ ⁅fromRoot t a U + fromRoot t b U, fromRoot t a Y⁆ = 0)
    {T : Finset X} {K : FreeLieAlgebra R X} {ρK : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X}
    (hK : Marked b T K ρK) {S : Finset X} {J : FreeLieAlgebra R X}
    {ρJ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (hJ : Marked a S J ρJ)
    (hST : Disjoint S T) (hu : S ∪ T = Finset.univ) :
    ψ (fromRoot t b (ρK J)) =
      ψ (fromRoot t a (substLetter b (ρJ (FreeLieAlgebra.of R b)) K)) := by
  -- one step past the vertex of the side `U` next to `b`
  have step : ∀ {T₁ T₂ S : Finset X} {K U J : FreeLieAlgebra R X}
      {ρ ρJ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X}, Marked b T₁ K ρ →
      Bracketing T₂ U → Marked a S J ρJ → Disjoint T₁ T₂ → Disjoint S (T₁ ∪ T₂) →
      S ∪ (T₁ ∪ T₂) = Finset.univ →
      ψ (fromRoot t a (substLetter b (ρJ ⁅FreeLieAlgebra.of R b, U⁆) K)) =
        ψ (fromRoot t a ⁅substLetter b (ρJ (FreeLieAlgebra.of R b)) K, U⁆) := by
    intro T₁ T₂ S K U J ρ ρJ hK hU hJ hd hS hu
    rw [Finset.disjoint_union_right] at hS
    have haS := hJ.mem
    have hb1 := hK.mem
    have hbS : b ∉ S := Finset.disjoint_right.mp hS.1 hb1
    have ha1 : a ∉ T₁ := Finset.disjoint_left.mp hS.1 haS
    have ha2 : a ∉ T₂ := Finset.disjoint_left.mp hS.2 haS
    have hb2 : b ∉ T₂ := Finset.disjoint_left.mp hd hb1
    have hab : a ≠ b := fun e => ha1 (e ▸ hb1)
    obtain ⟨σ, hσ⟩ := hJ.reroot (Marked.of (w := b))
      (Finset.disjoint_singleton_right.mpr fun h => hbS (Finset.mem_of_mem_erase h))
    have hd' : Disjoint (T₁.erase b) (S.erase a ∪ {b}) := Finset.disjoint_union_right.mpr
      ⟨(hS.1.symm.mono_left (Finset.erase_subset _ _)).mono_right (Finset.erase_subset _ _),
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase b T₁)⟩
    have hY := hK.plug hσ hd'
    set Y := substLetter b (ρJ (FreeLieAlgebra.of R b)) K with hYdef
    have hset : T₁.erase b ∪ (S.erase a ∪ {b}) = (insert a T₂)ᶜ := by
      ext x
      have hx' : x ∈ S ∪ (T₁ ∪ T₂) := hu.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx'
      have h12 : x ∈ T₁ → x ∉ T₂ := fun h => Finset.disjoint_left.mp hd h
      have hs2 : x ∈ S → x ∉ T₂ := fun h => Finset.disjoint_left.mp hS.2 h
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, Finset.mem_compl,
        Finset.mem_insert, not_or]
      constructor
      · rintro (⟨-, h⟩ | ⟨hxa, h⟩ | rfl)
        · exact ⟨fun e => ha1 (e ▸ h), h12 h⟩
        · exact ⟨hxa, hs2 h⟩
        · exact ⟨hab.symm, hb2⟩
      · rintro ⟨hxa, hx2⟩
        rcases eq_or_ne x b with rfl | hxb
        · exact Or.inr (Or.inr rfl)
        rcases hx' with h | h | h
        · exact Or.inr (Or.inl ⟨hxa, h⟩)
        · exact Or.inl ⟨hxb, h⟩
        · exact absurd h hx2
    rw [hset] at hY
    have haY : a ∉ (insert a T₂)ᶜ := by simp
    -- the side next to `b` in place of `b`
    have hN : Marked b ({b} ∪ T₂) ⁅FreeLieAlgebra.of R b, U⁆
        (LinearMap.id ∘ₗ LieAlgebra.ad R (FreeLieAlgebra R X) U) :=
      Marked.left (Finset.disjoint_singleton_left.mpr hb2) Marked.of hU
    have hdN : Disjoint ((insert a T₂)ᶜ.erase b) ({b} ∪ T₂) := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_singleton_right.mpr (Finset.notMem_erase b _),
        Finset.disjoint_left.mpr fun x hx h2 => by simp [h2] at hx⟩
    have hM := hY.plug hN hdN
    have hMeq : substLetter b ⁅FreeLieAlgebra.of R b, U⁆ Y =
        substLetter b (ρJ ⁅FreeLieAlgebra.of R b, U⁆) K := by
      rw [hYdef, substLetter_substLetter, hJ.lieHom_apply (fun p hp _ =>
        substLetter_of_ne (fun e : p = b => hbS (e ▸ hp)) _), substLetter_of_self]
    rw [hMeq] at hM
    have h := hx T₂ U Y ha2 hb2 hU hY.bracketing
    rw [add_lie, map_add, add_eq_zero_iff_eq_neg] at h
    rw [fromRoot_eq_fromRoot ht hM (by simp [hab, ha2]), LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply, LieAlgebra.ad_apply, LieHom.map_lie,
      ← fromRoot_eq_fromRoot ht hY haY, LieHom.map_lie,
      ← lie_skew (fromRoot t a Y) (fromRoot t a U), map_neg, h, neg_neg]
  induction hK generalizing S J ρJ with
  | of =>
    rw [LinearMap.id_apply, substLetter_of_self,
      fromRoot_eq_fromRoot ht hJ (Finset.disjoint_singleton_right.mp hST)]
  | @left T₁ T₂ K U ρ hd hm hU ih =>
    have hS := Finset.disjoint_union_right.mp hST
    have h := ih (Marked.right hS.2.symm hU hJ)
      (Finset.disjoint_union_left.mpr ⟨hd.symm, hS.1⟩)
      (by rw [← hu]; ac_rfl)
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, ← map_neg, lie_skew] at h
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, h, step hm hU hJ hd hST hu,
      (substLetter b _).map_lie,
      hU.substLetter_eq (Finset.disjoint_left.mp hd hm.mem)]
  | @right T₂ T₁ U K ρ hd hU hm ih =>
    have hS := Finset.disjoint_union_right.mp hST
    have h := ih (Marked.right hS.1.symm hU hJ)
      (Finset.disjoint_union_left.mpr ⟨hd, hS.2⟩)
      (by rw [← hu]; ac_rfl)
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, ← map_neg, lie_skew] at h
    rw [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, map_neg, map_neg, h,
      step hm hU hJ hd.symm (Finset.union_comm T₂ T₁ ▸ hST)
        (Finset.union_comm T₂ T₁ ▸ hu), (substLetter b _).map_lie,
      hU.substLetter_eq (Finset.disjoint_right.mp hd hm.mem), ← map_neg, ← map_neg, lie_skew]

end FiniteTypeFoundations.ChordRoot

end
