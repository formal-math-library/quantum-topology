import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

/-!
# Permutations of the sheets of a covering by its automorphisms

The automorphisms `g` of `X` over `S` give a map from one copy of `X` for each `g` to `X ×_S X`, by
`x ↦ (x, g(x))`. If this map is an isomorphism, then `X ×_S X` is the disjoint union of the sections
`y ↦ (g⁻¹(y), y)` of its projection to `X`, and every permutation of these sections comes from an
automorphism of `X ×_S X` over `X`. From three sections on, these are more automorphisms than those
that come from automorphisms of `X` over `S`, and not all of them go down to a quotient of `X`.

## Main results

* `ComplementaryLemmas.Galois.isColimitSheet`, `ComplementaryLemmas.Galois.exists_aut_sheet`
* `ComplementaryLemmas.Galois.exists_aut_ne_one`
* `ComplementaryLemmas.Galois.exists_aut_not_descend`
-/

universe v u

noncomputable section

open CategoryTheory Limits

namespace ComplementaryLemmas.Galois

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X Y S : C} (p : X ⟶ S) {q : Y ⟶ S}

/-- The graph `x ↦ (x, g(x))` of an automorphism `g` of `X` over `S`. -/
abbrev graphMap (g : Aut (Over.mk p)) : X ⟶ pullback p p :=
  pullback.lift (𝟙 X) g.hom.left ((Category.id_comp p).trans (Over.w g.hom).symm)

/-- The section `y ↦ (g⁻¹(y), y)` of the second projection of `X ×_S X`. -/
def sheet (g : Aut (Over.mk p)) : X ⟶ pullback p p :=
  pullback.lift g.inv.left (𝟙 X) ((Over.w g.inv).trans (Category.id_comp p).symm)

/-- The first component of a section. -/
@[reassoc (attr := simp)]
theorem sheet_fst (g : Aut (Over.mk p)) : sheet p g ≫ pullback.fst p p = g.inv.left :=
  pullback.lift_fst _ _ _

/-- The second component of a section. -/
@[reassoc (attr := simp)]
theorem sheet_snd (g : Aut (Over.mk p)) : sheet p g ≫ pullback.snd p p = 𝟙 X :=
  pullback.lift_snd _ _ _

/-- The section of the identity is the diagonal. -/
theorem sheet_one : sheet p 1 = pullback.diagonal p := rfl

variable {p}

/-- An automorphism can be read off from its section. -/
theorem sheet_injective : Function.Injective (sheet p) := by
  intro g h hgh
  refine Iso.ext_inv (Over.OverMorphism.ext ?_)
  rw [← sheet_fst, hgh, sheet_fst]

variable [HasCoproduct fun _ : Aut (Over.mk p) => X] [IsIso (Sigma.desc (graphMap p))]

variable (p) in
/-- If `(g, x) ↦ (x, g(x))` is an isomorphism from the disjoint union of copies of `X` to
`X ×_S X`, then `X ×_S X` is the disjoint union of its sections `y ↦ (g⁻¹(y), y)`. -/
def isColimitSheet : IsColimit (Cofan.mk (pullback p p) (sheet p)) := by
  let s := Sigma.desc (graphMap p)
  have hhom (g : Aut (Over.mk p)) : g.hom.left ≫ g.inv.left = 𝟙 X :=
    congrArg CommaMorphism.left g.hom_inv_id
  have hinv (g : Aut (Over.mk p)) : g.inv.left ≫ g.hom.left = 𝟙 X :=
    congrArg CommaMorphism.left g.inv_hom_id
  have hs (g : Aut (Over.mk p)) :
      Sigma.ι (fun _ : Aut (Over.mk p) => X) g ≫ s = g.hom.left ≫ sheet p g := by
    rw [Sigma.ι_desc]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, sheet_fst, hhom]
    · rw [pullback.lift_snd, Category.assoc, sheet_snd, Category.comp_id]
  refine Cofan.IsColimit.mk _ (fun t => inv s ≫ Sigma.desc fun g => g.hom.left ≫ t.inj g)
    (fun t g => ?_) fun t m hm => ?_
  · have h : sheet p g = g.inv.left ≫ Sigma.ι (fun _ : Aut (Over.mk p) => X) g ≫ s := by
      rw [hs, reassoc_of% hinv]
      exact (Category.id_comp _).symm
    change sheet p g ≫ _ = _
    rw [h, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc, reassoc_of% hinv]
    exact Category.id_comp _
  · rw [IsIso.eq_inv_comp]
    refine Sigma.hom_ext _ _ fun g => ?_
    rw [reassoc_of% hs, Sigma.ι_desc]
    exact congrArg (g.hom.left ≫ ·) (hm g)

/-- If `(g, x) ↦ (x, g(x))` is an isomorphism from the disjoint union of copies of `X` to
`X ×_S X`, then each permutation of the automorphisms of `X` over `S` comes from an automorphism of
`X ×_S X` over `X` that permutes the sections `y ↦ (g⁻¹(y), y)` accordingly. -/
theorem exists_aut_sheet (σ : Equiv.Perm (Aut (Over.mk p))) :
    ∃ Φ : Aut (Over.mk (pullback.snd p p)), ∀ g, sheet p g ≫ Φ.hom.left = sheet p (σ g) := by
  let hc := isColimitSheet p
  let T (τ : Equiv.Perm (Aut (Over.mk p))) : pullback p p ⟶ pullback p p :=
    Cofan.IsColimit.desc hc fun g => sheet p (τ g)
  have hT (τ : Equiv.Perm (Aut (Over.mk p))) (g) : sheet p g ≫ T τ = sheet p (τ g) :=
    Cofan.IsColimit.fac hc _ g
  have hinv (τ τ' : Equiv.Perm (Aut (Over.mk p))) (h : ∀ g, τ' (τ g) = g) : T τ ≫ T τ' = 𝟙 _ :=
    Cofan.IsColimit.hom_ext hc _ _ fun g => by
      change sheet p g ≫ _ = sheet p g ≫ _
      rw [reassoc_of% hT τ, hT, h, Category.comp_id]
  refine ⟨Over.isoMk ⟨T σ, T σ.symm, hinv _ _ σ.symm_apply_apply, hinv _ _ σ.apply_symm_apply⟩ ?_,
    hT σ⟩
  refine Cofan.IsColimit.hom_ext hc _ _ fun g => ?_
  change sheet p g ≫ T σ ≫ pullback.snd p p = sheet p g ≫ pullback.snd p p
  rw [reassoc_of% hT σ, sheet_snd, sheet_snd]

/-- In the situation of `exists_aut_sheet`, let `X` have two different automorphisms over `S`
besides the identity. Then some automorphism of `X ×_S X` over `X` other than the identity keeps the
diagonal fixed. -/
theorem exists_aut_ne_one {g h : Aut (Over.mk p)} (hg : g ≠ 1) (hh : h ≠ 1) (hgh : g ≠ h) :
    ∃ Φ : Aut (Over.mk (pullback.snd p p)), Φ ≠ 1 ∧
      pullback.diagonal p ≫ Φ.hom.left = pullback.diagonal p := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_aut_sheet (Equiv.swap g h)
  refine ⟨Φ, ?_, ?_⟩
  · rintro rfl
    have e := hΦ g
    rw [Equiv.swap_apply_left] at e
    exact hgh (sheet_injective ((Category.comp_id _).symm.trans e))
  · have e := hΦ 1
    rwa [Equiv.swap_apply_of_ne_of_ne hg.symm hh.symm, sheet_one] at e

/-- In the situation of `exists_aut_sheet`, let `π : X ⟶ Y` be a map over `S`, `h` an automorphism
of `X` over `Y` other than the identity and `k` an automorphism of `X` over `S` that is not over
`Y`. Then some automorphism of `X ×_S X` over `X` does not go down to `Y ×_S X`. -/
theorem exists_aut_not_descend {π : X ⟶ Y} (hπ : π ≫ q = p) {h k : Aut (Over.mk p)} (hh : h ≠ 1)
    (hhπ : h.hom.left ≫ π = π) (hk : k.hom.left ≫ π ≠ π) :
    ∃ Φ : Aut (Over.mk (pullback.snd p p)), ∀ Ψ : pullback q p ⟶ pullback q p,
      Φ.hom.left ≫ pullback.map p p q p π (𝟙 X) (𝟙 S) (by simp [hπ]) (by simp) ≠
        pullback.map p p q p π (𝟙 X) (𝟙 S) (by simp [hπ]) (by simp) ≫ Ψ := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_aut_sheet (Equiv.swap h k)
  let m : pullback p p ⟶ pullback q p :=
    pullback.map p p q p π (𝟙 X) (𝟙 S) (by simp [hπ]) (by simp)
  have hfst (g : Aut (Over.mk p)) : (sheet p g ≫ m) ≫ pullback.fst q p = g.inv.left ≫ π := by
    rw [Category.assoc, pullback.lift_fst, sheet_fst_assoc]
  have hsnd (g : Aut (Over.mk p)) : (sheet p g ≫ m) ≫ pullback.snd q p = 𝟙 X := by
    rw [Category.assoc, pullback.lift_snd, sheet_snd_assoc]
  have h1 : (1 : Aut (Over.mk p)).inv.left ≫ π = π := Category.id_comp π
  have hinv (g : Aut (Over.mk p)) (hg : g.hom.left ≫ π = π) : g.inv.left ≫ π = π := by
    have e : g.inv.left ≫ g.hom.left = 𝟙 X := congrArg CommaMorphism.left g.inv_hom_id
    conv_lhs => rw [← hg, reassoc_of% e]
    exact Category.id_comp π
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hk (Category.id_comp π)
  have e : sheet p h ≫ m = sheet p 1 ≫ m :=
    pullback.hom_ext (by rw [hfst, hfst, h1, hinv h hhπ]) (by rw [hsnd, hsnd])
  have e1 := hΦ 1
  have e2 := hΦ h
  rw [Equiv.swap_apply_of_ne_of_ne hh.symm hk1.symm] at e1
  rw [Equiv.swap_apply_left] at e2
  refine ⟨Φ, fun Ψ hΨ => hk (hinv k⁻¹ ?_)⟩
  change Φ.hom.left ≫ m = m ≫ Ψ at hΨ
  have e3 : sheet p k ≫ m = sheet p 1 ≫ m := by
    rw [← e2, ← e1]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [hΨ, reassoc_of% e]
  have e4 := congrArg (fun f => f ≫ pullback.fst q p) e3
  exact (hfst k).symm.trans (e4.trans ((hfst 1).trans h1))

end ComplementaryLemmas.Galois
