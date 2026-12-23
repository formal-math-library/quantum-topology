import Canon.Bridge.Proofs.Stendhal.GeneralCorner
import Canon.Bridge.Proofs.Stendhal.GeneralTower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Representation

/-!
# The towers of finitely many colours give representations

The tower of `T^lam` seen by a finite family of colours commutes at the block of a content `ν` as
the tower over a finite set `S` of colours that holds the family and the colours of `ν` does: the
algebras of the contents over `S` are those of their images. So restriction and coinduction form a
representation for an arbitrary set of colours.

## Main definitions

* `Canon.Stendhal.Components.pullback`, `Canon.Stendhal.Components.pushforward`: the two maps
  between the products over `S` and over `I`.

## Main statements

* `Canon.Stendhal.Components.isRepresentation_colourTower`: the representation.
-/

noncomputable section

open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

universe u v w

open scoped Classical
open TensorProductAlgebra (ofStendhal addStrand)

variable {I : Type u} {J : Type w} {D : CartanDatum I} {k : Type v} {ℓ : ℕ}

section maps

variable [CommRing k] (P : KLRParameters D k) (lam : Fin ℓ → I → ℕ) {S : Type u} (g : S ↪ I)

/-- The components at the images of the contents over `S`. -/
def pullback : Components P lam →ₐ[k] Components (P.comap g) (comapLabels g lam) :=
  AlgHom.pi fun ν => (relabel P g lam (ν := ν) rfl).symm.toAlgHom.comp
    (Pi.evalAlgHom k (fun μ => TensorProductAlgebra P lam μ) (ν.mapDomain g))

/-- The components over `S` placed at the images of their contents, zero elsewhere. -/
def pushforward : Components (P.comap g) (comapLabels g lam) →ₙₐ[k] Components P lam where
  toFun b μ := if h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ then
    relabel P g lam h.choose_spec (b h.choose) else 0
  map_smul' c b := funext fun μ => by
    by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ <;> simp [h]
  map_zero' := funext fun μ => by
    by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ <;> simp [h]
  map_add' a b := funext fun μ => by
    by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ <;> simp [h]
  map_mul' a b := funext fun μ => by
    by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ <;> simp [h]

variable {P lam g}

/-- The value of `pullback` at a content. -/
lemma pullback_apply {ν : S →₀ ℕ} {μ : I →₀ ℕ} (h : ν.mapDomain g = μ) (b : Components P lam) :
    pullback P lam g b ν = (relabel P g lam h).symm (b μ) := by
  subst h
  rfl

/-- The value of `pushforward` at the image of a content. -/
lemma pushforward_apply {ν : S →₀ ℕ} {μ : I →₀ ℕ} (h : ν.mapDomain g = μ)
    (b : Components (P.comap g) (comapLabels g lam)) :
    pushforward P lam g b μ = relabel P g lam h (b ν) := by
  have hex : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ := ⟨ν, h⟩
  show dite _ _ _ = _
  rw [dif_pos hex]
  suffices key : ∀ ν' (e : ν'.mapDomain g = μ), relabel P g lam e (b ν') = relabel P g lam h (b ν)
    from key _ _
  intro ν' e
  obtain rfl := Finsupp.mapDomain_injective g.injective (e.trans h.symm)
  rfl

/-- The value of `pushforward` away from the images. -/
lemma pushforward_eq_zero {μ : I →₀ ℕ} (h : ∀ ν : S →₀ ℕ, ν.mapDomain g ≠ μ)
    (b : Components (P.comap g) (comapLabels g lam)) : pushforward P lam g b μ = 0 :=
  dif_neg fun ⟨ν, e⟩ => h ν e

/-- Pushing forward a pullback cuts down to the images. -/
lemma pushforward_pullback (b : Components P lam) :
    pushforward P lam g (pullback P lam g b) = pushforward P lam g 1 * b := funext fun μ => by
  by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ
  · obtain ⟨ν, h⟩ := h
    rw [pushforward_apply h, Pi.mul_apply, pushforward_apply h, pullback_apply h, Pi.one_apply,
      map_one, one_mul, AlgEquiv.apply_symm_apply]
  · push Not at h
    rw [pushforward_eq_zero h, Pi.mul_apply, pushforward_eq_zero h, zero_mul]

/-- The image of a content with a strand added. -/
lemma mapDomain_add_single (ν : S →₀ ℕ) (i : S) :
    (ν + Finsupp.single i 1).mapDomain g = ν.mapDomain g + Finsupp.single (g i) 1 := by
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- Pulling back commutes with adding a strand. -/
lemma pullback_shift (i : S) (b : Components P lam) :
    pullback P lam g (shift P lam (g i) b) =
      shift (P.comap g) (comapLabels g lam) i (pullback P lam g b) := by
  refine ext_shift (i := i) (fun ν hν => ?_) fun ν => ?_
  · rw [shift_apply_eq_zero hν, pullback_apply rfl, shift_apply_eq_zero, map_zero]
    rwa [Finsupp.mapDomain_apply g.injective]
  · rw [pullback_apply (mapDomain_add_single ν i), shift_apply_add, shift_apply_add,
      pullback_apply rfl, AlgEquiv.symm_apply_eq, relabel_addStrand P g lam rfl,
      AlgEquiv.apply_symm_apply]

/-- Pushing forward commutes with adding a strand. -/
lemma pushforward_shift (i : S) (b : Components (P.comap g) (comapLabels g lam)) :
    pushforward P lam g (shift (P.comap g) (comapLabels g lam) i b) =
      shift P lam (g i) (pushforward P lam g b) := by
  refine ext_shift (i := g i) (fun μ hμ => ?_) fun μ => ?_
  · rw [shift_apply_eq_zero hμ]
    by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ
    · obtain ⟨ν, rfl⟩ := h
      rw [Finsupp.mapDomain_apply g.injective] at hμ
      rw [pushforward_apply rfl, shift_apply_eq_zero hμ, map_zero]
    · push Not at h
      rw [pushforward_eq_zero h]
  · rw [shift_apply_add]
    by_cases h : ∃ ν : S →₀ ℕ, ν.mapDomain g = μ
    · obtain ⟨ν, rfl⟩ := h
      rw [pushforward_apply (mapDomain_add_single ν i), shift_apply_add, pushforward_apply rfl,
        relabel_addStrand P g lam rfl]
    · push Not at h
      rw [pushforward_eq_zero h, map_zero]
      refine pushforward_eq_zero (fun ν e => ?_) _
      have hi : 0 < ν i := by
        have := DFunLike.congr_fun e (g i)
        rw [Finsupp.mapDomain_apply g.injective] at this
        simp [this]
      refine h (ν - Finsupp.single i 1) (add_right_cancel (b := Finsupp.single (g i) 1) ?_)
      rw [← mapDomain_add_single, sub_single_add hi, e]

/-- The image of a content has as many strands. -/
lemma size_mapDomain (ν : S →₀ ℕ) : KLR.size (ν.mapDomain g) = KLR.size ν :=
  (KLR.size_eq_of_mapDomain_eq g rfl).symm

/-- Pulling back keeps the dots counted from the right. -/
lemma pullback_lastDot (c : ℕ) :
    pullback P lam g (lastDot P lam c) = lastDot (P.comap g) (comapLabels g lam) c :=
  funext fun ν => by
    rw [pullback_apply rfl, lastDot, lastDot, size_mapDomain]
    split_ifs
    · rw [AlgEquiv.symm_apply_eq, relabel_ofStendhal, stendhalRelabel_x]
    · rw [map_zero]

/-- Pulling back keeps the crossings counted from the right. -/
lemma pullback_lastCross (c : ℕ) :
    pullback P lam g (lastCross P lam c) = lastCross (P.comap g) (comapLabels g lam) c :=
  funext fun ν => by
    rw [pullback_apply rfl, lastCross, lastCross, size_mapDomain]
    split_ifs
    · rw [AlgEquiv.symm_apply_eq, relabel_ofStendhal, stendhalRelabel_tau]
    · rw [map_zero]

/-- Pulling back keeps the dot on an added strand. -/
lemma pullback_dot (i : S) :
    pullback P lam g (dot P lam (g i)) = dot (P.comap g) (comapLabels g lam) i := by
  rw [dot, dot, ← shift_one_eq_tail, ← shift_one_eq_tail, map_mul, pullback_lastDot,
    pullback_shift, map_one]

/-- Pulling back keeps the crossing of two added strands. -/
lemma pullback_cross (i j : S) :
    pullback P lam g (cross P lam (g i) (g j)) = cross (P.comap g) (comapLabels g lam) i j := by
  rw [cross, cross, show [g i, g j] = [g i] ++ [g j] from rfl, ← shift_tail,
    show [i, j] = [i] ++ [j] from rfl, ← shift_tail, ← shift_one_eq_tail, ← shift_one_eq_tail,
    map_mul, pullback_lastCross, pullback_shift, pullback_shift, map_one]

/-- A content whose colours are all in `S` is an image. -/
lemma exists_mapDomain_eq {μ : I →₀ ℕ} (h : ∀ b ∈ μ.support, b ∈ Set.range g) :
    ∃ ν : S →₀ ℕ, ν.mapDomain g = μ :=
  ⟨μ.comapDomain g g.injective.injOn,
    Finsupp.mapDomain_comapDomain g g.injective μ fun b hb => h b hb⟩

variable [Fintype J] {f : J ↪ I}

/-- A block whose contents only have colours in `S` is kept by the images. -/
lemma pushforward_one_mul_block {y : I →₀ ℤ}
    (h : ∀ μ, contentBlock μ = y → ∀ b ∈ μ.support, b ∈ Set.range g) :
    pushforward P lam g 1 * (colourTower P lam f).block y = (colourTower P lam f).block y :=
  funext fun μ => by
    show pushforward P lam g 1 μ * (if contentBlock μ = y then 1 else 0) =
      if contentBlock μ = y then 1 else 0
    split_ifs with hy
    · obtain ⟨ν, rfl⟩ := exists_mapDomain_eq (h μ hy)
      rw [pushforward_apply rfl, Pi.one_apply, map_one, one_mul]
    · rw [mul_zero]

end maps

section commutes

variable [Field k] [Fintype J] {P : KLRParameters D k} {lam : Fin ℓ → I → ℕ} {f : J ↪ I}

/-- The commutation of `u` and `v` at a content is that of the tower over a finite set of colours
that holds them and those of the content. -/
lemma commutes_of_finset (ν : I →₀ ℕ) (u v : J) (n : ℤ)
    (h : ∀ (S : Finset I) (ν₀ : ↥S →₀ ℕ) (i j : ↥S),
      ν₀.mapDomain (Function.Embedding.subtype (· ∈ S)) = ν → (i : I) = f u → (j : I) = f v →
      (tower (P.comap (Function.Embedding.subtype (· ∈ S)))
        (comapLabels (Function.Embedding.subtype (· ∈ S)) lam)
        (coordDatum D (Function.Embedding.subtype (· ∈ S))) 0).Commutes i j
          (contentBlock ν₀) n) :
    (colourTower P lam f).Commutes u v (contentBlock ν) n := by
  let S : Finset I := ν.support ∪ Finset.univ.image f
  let g : ↥S ↪ I := Function.Embedding.subtype (· ∈ S)
  have hS : ∀ b, b ∈ S → b ∈ Set.range g := fun b hb => ⟨⟨b, hb⟩, rfl⟩
  obtain ⟨ν₀, hν₀⟩ := exists_mapDomain_eq (g := g) (μ := ν)
    fun b hb => hS b (Finset.mem_union_left _ hb)
  have hmem : ∀ a, f a ∈ S := fun a =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ a))
  let i : ↥S := ⟨f u, hmem u⟩
  let j : ↥S := ⟨f v, hmem v⟩
  refine TwoKacMoody.Tower.commutes_of_retraction (T := colourTower P lam f)
    (T' := tower (P.comap g) (comapLabels g lam) (coordDatum D g) 0) (i := u) (j := v)
    (i' := i) (j' := j) (x := contentBlock ν) (x' := contentBlock ν₀) (pullback P lam g)
    (pushforward P lam g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h S ν₀ i j hν₀ rfl rfl)
  · exact pushforward_pullback
  · exact pushforward_shift (g := g) i
  · exact pushforward_shift (g := g) j
  · exact pullback_shift (g := g) i
  · exact pullback_shift (g := g) j
  · exact pullback_dot (g := g) i
  · exact pullback_cross (g := g) j i
  rotate_left
  · refine pushforward_one_mul_block ?_
    intro μ e b hb
    obtain rfl := contentBlock_injective e
    exact hS b (Finset.mem_union_left _ hb)
  · refine pushforward_one_mul_block ?_
    intro μ e b hb
    refine hS b (Finset.mem_union_left _ ?_)
    have hμν : ν = μ + Finsupp.single (f u) 1 := contentBlock_injective (add_right_cancel
      (b := Finsupp.single (f u) (1 : ℤ)) (by
        rw [contentBlock_add_single]; exact e.symm))
    rw [Finsupp.mem_support_iff] at hb ⊢
    rw [hμν, Finsupp.add_apply]
    omega
  · funext μ
    rw [pullback_apply rfl]
    dsimp only [colourTower, tower]
    simp only [← hν₀, contentBlock_injective.eq_iff,
      (Finsupp.mapDomain_injective g.injective).eq_iff]
    by_cases hμ : μ = ν₀ <;> simp [hμ]

/-- Two colours of the family pass each other at every content. -/
theorem colourTower_commutes_of_ne (ν : I →₀ ℕ) {u v : J} (huv : u ≠ v) :
    (colourTower P lam f).Commutes u v (contentBlock ν) 0 :=
  commutes_of_finset ν u v 0 fun S ν₀ _ _ _ hi hj =>
    commutes_of_ne (coordDatum D (Function.Embedding.subtype (· ∈ S))) 0 ν₀
      fun e => huv (f.injective (hi.symm.trans ((congrArg Subtype.val e).trans hj)))

/-- One colour of the family passes itself up to `loopIndex` dotted copies. -/
theorem colourTower_commutes_self (ν : I →₀ ℕ) (u : J) :
    (colourTower P lam f).Commutes u u (contentBlock ν) (loopIndex D lam ν (f u)) :=
  commutes_of_finset ν u u _ fun S ν₀ i j hν hi hj => by
    obtain rfl : i = j := Subtype.ext (hi.trans hj.symm)
    have key : loopIndex (D.comap (Function.Embedding.subtype (· ∈ S)))
        (comapLabels (Function.Embedding.subtype (· ∈ S)) lam) ν₀ i =
          loopIndex D lam ν (f u) := by
      rw [loopIndex, loopIndex, ← hν, Finsupp.sum_mapDomain_index (fun b => by simp)
        (fun b a c => by push_cast; ring)]
      simp only [← hi, comapLabels, CartanDatum.comap]
      rfl
    rw [← key]
    exact commutes_self (coordDatum D (Function.Embedding.subtype (· ∈ S))) 0 ν₀ i

omit [Fintype J] in
/-- The coroots read the loop index off the coordinates of a content. -/
lemma coordWeight_contentBlock_fst (ν : I →₀ ℕ) (u : J) :
    (coordWeight D lam f (contentBlock ν)).1 u = loopIndex D lam ν (f u) := by
  simp only [coordWeight, loopIndex, contentBlock]
  rw [Finsupp.sum_neg_index (h := fun b (c : ℤ) => c * D.a (f u) b) (fun b => zero_mul _),
    Finsupp.sum_mapRange_index (h := fun b (c : ℤ) => -c * D.a (f u) b) (fun b => by simp),
    sub_eq_add_neg, ← Finsupp.sum_neg]
  simp only [neg_mul]

/-- Restriction and coinduction along the strands of the family form a representation. -/
theorem isRepresentation_colourTower :
    (colourTower P lam f).action.IsRepresentation (coordDatum D f).toGeneralized (P.comap f).Q
      (colourTower P lam f).HasWeight := by
  have hzero : ∀ y, (∀ ν, contentBlock ν ≠ y) → (colourTower P lam f).block y = 0 :=
    fun y hy => funext fun ν => if_neg (hy ν)
  refine TwoKacMoody.Tower.isRepresentation _ (fun u v huv y => ?_) fun u y => ?_
  · by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      exact colourTower_commutes_of_ne ν huv
    · exact TwoKacMoody.Tower.commutes_of_block_eq_zero _
        (hzero y fun ν e => hy ⟨ν, e⟩) u v 0
  · by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      show TwoKacMoody.Tower.Commutes _ u u _ ((coordWeight D lam f (contentBlock ν)).1 u)
      rw [coordWeight_contentBlock_fst]
      exact colourTower_commutes_self ν u
    · exact TwoKacMoody.Tower.commutes_of_block_eq_zero _
        (hzero y fun ν e => hy ⟨ν, e⟩) u u _

end commutes

end Canon.Stendhal.Components

end
