/-
Cells of the circle for two models of the same pair of pants and disc.
-/
import Canon.Lemmas.Bordism.CircleCellsExist
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Bordism.Oriented.TwoClassSum

/-!
# Change of the models of the circle

Two standard models of one pair of pants differ by an isomorphism of the bordism, and so do two
standard models of one disc.  In the bordism bicategory these isomorphisms are invertible 2-cells
on the multiplication and on the unit, and conjugation by them carries cells of the circle for
the first models to cells of the circle for the second.

## Main results

* `BordismB.IsPantsModel.exists_change`, `BordismB.IsDiscModel.exists_change`: the isomorphisms.
* `BordismB.MonoidalCells.IsCircleCells.conj`: the conjugated cells.
* `BordismB.BordismBicat.exists_isCircleCells_conj`: the invertible 2-cells exist.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff ComplexConjugate CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismB

/-- Two standard models of a pair of pants differ by an isomorphism of the bordism which fixes
the collars of the legs. -/
theorem IsPantsModel.exists_change {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {ι ι' : W.carrier → ℂ} (h : IsPantsModel W ι) (h' : IsPantsModel W ι') :
    ∃ φ : CollarDiffeo W W, (∀ p, ι' (φ p) = ι p) ∧ ∀ q, φ (W.inCollar q) = W.inCollar q := by
  obtain ⟨rfl, rfl, W₀, ι₀, hst, hWW, hιι⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨-, -, W₁, ι₁, hst', hWW', hιι'⟩ := h'
  obtain rfl := eq_of_heq hWW'
  obtain rfl := eq_of_heq hιι'
  obtain ⟨ψ, hψ, hψι⟩ := hst.1.exists_diffeomorph hst'.1 (hst.2.1.trans hst'.2.1.symm)
  have hin : ∀ q, ψ (W.inCollar q) = W.inCollar q := by
    rintro ⟨t, x | x⟩
    · exact hst'.1.1 ((hψι _).trans ((hst.2.2.1 (t, x)).trans (hst'.2.2.1 (t, x)).symm))
    · exact hst'.1.1 ((hψι _).trans ((hst.2.2.2.1 (t, x)).trans (hst'.2.2.2.1 (t, x)).symm))
  have hout : ∀ q, ψ (W.outCollar q) = W.outCollar q := fun q =>
    hst'.1.1 ((hψι _).trans ((hst.2.2.2.2 q).trans (hst'.2.2.2.2 q).symm))
  exact ⟨⟨ψ, hψ, ⟨1, one_pos, fun q _ => hin q⟩, ⟨1, one_pos, fun q _ => hout q⟩⟩, hψι, hin⟩

/-- Two standard models of a disc differ by an isomorphism of the bordism. -/
theorem IsDiscModel.exists_change {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {κ κ' : W.carrier → ℂ} (h : IsDiscModel W κ) (h' : IsDiscModel W κ') :
    ∃ χ : CollarDiffeo W W, ∀ p, κ' (χ p) = κ p := by
  obtain ⟨rfl, rfl, W₀, κ₀, hst, hWW, hκκ⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hκκ
  obtain ⟨-, -, W₁, κ₁, hst', hWW', hκκ'⟩ := h'
  obtain rfl := eq_of_heq hWW'
  obtain rfl := eq_of_heq hκκ'
  obtain ⟨ψ, hψ, hψκ⟩ := hst.1.exists_diffeomorph hst'.1 (hst.2.1.trans hst'.2.1.symm)
  have hout : ∀ q, ψ (W.outCollar q) = W.outCollar q := fun q =>
    hst'.1.1 ((hψκ _).trans ((hst.2.2 q).trans (hst'.2.2 q).symm))
  exact ⟨⟨ψ, hψ, ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩, ⟨1, one_pos, fun q _ => hout q⟩⟩, hψκ⟩

/-- Conjugation of a map made of two maps: if `Q` is `q₁` and `q₂` on the two pieces, then
`Q⁻¹ τ Q` is made of the conjugates of the two maps. -/
theorem IsPiecewiseMap.conj {W₁ W₂ X : Type*} {j₁ : W₁ → X} {j₂ : W₂ → X}
    {R₁ R₁' : (W₁ → W₁) → Prop} {R₂ R₂' : (W₂ → W₂) → Prop} {τ : X → X}
    (h : IsPiecewiseMap j₁ j₂ R₁ R₂ τ) {Q Q' : X → X} {q₁ q₁' : W₁ → W₁} {q₂ q₂' : W₂ → W₂}
    (h₁ : ∀ p, Q (j₁ p) = j₁ (q₁ p)) (h₁' : ∀ p, Q' (j₁ p) = j₁ (q₁' p))
    (h₂ : ∀ p, Q (j₂ p) = j₂ (q₂ p)) (h₂' : ∀ p, Q' (j₂ p) = j₂ (q₂' p))
    (hR₁ : ∀ τ₁, R₁ τ₁ → R₁' (q₁' ∘ τ₁ ∘ q₁)) (hR₂ : ∀ τ₂, R₂ τ₂ → R₂' (q₂' ∘ τ₂ ∘ q₂)) :
    IsPiecewiseMap j₁ j₂ R₁' R₂' (Q' ∘ τ ∘ Q) := by
  obtain ⟨τ₁, τ₂, r₁, r₂, e₁, e₂⟩ := h
  exact ⟨_, _, hR₁ τ₁ r₁, hR₂ τ₂ r₂, fun p => by simp [h₁, h₁', e₁],
    fun p => by simp [h₂, h₂', e₂]⟩

/-- A leg exchange for a model is carried to a leg exchange for a second model by an
isomorphism of the models which fixes the collars of the legs. -/
theorem IsLegExchange.conj {L W X : Type*} {ι ι' : W → ℂ} {collar : EuclideanHalfSpace 1 × L → W}
    {f : L → L} {c : Set.Icc (0 : ℝ) 1 × L → X} {j ψ : W → X}
    (h : IsLegExchange ι collar f c j ψ) {φ φ' : W → W} {Φ : X → X} (hι : ∀ p, ι' (φ p) = ι p)
    (hφ : ∀ p, φ (φ' p) = p) (hcol : ∀ q, φ (collar q) = collar q)
    (hcol' : ∀ q, φ' (collar q) = collar q) (hc : ∀ q, Φ (c q) = c q)
    (hj : ∀ p, Φ (j p) = j (φ p)) : IsLegExchange ι' collar f c j (Φ ∘ ψ ∘ φ') := by
  obtain ⟨b, hb, hoff, hleg⟩ := h
  have hι' : ∀ p, ι' p = ι (φ' p) := fun p => by rw [← hι, hφ]
  refine ⟨b, hb, fun p q h1 h2 h3 => ?_, fun t x => ?_⟩
  · rw [hι', hι' p] at *
    simp [hoff _ _ h1 h2 h3, hj, hφ]
  · rcases hleg t x with ⟨v, hv⟩ | ⟨t', ht⟩
    · exact Or.inl ⟨v, by simp [hcol', hv, hc]⟩
    · exact Or.inr ⟨t', by simp [hcol', ht, hj, hcol]⟩

/-- The inverse of an isomorphism is the inverse on every piece which the isomorphism carries to
itself. -/
theorem CollarDiffeo.symm_apply_of_map {m : ℕ} {M N M₁ N₁ : ClosedOrientedManifold m}
    {X : BordismB M N} {W : BordismB M₁ N₁} (Φ : CollarDiffeo X X) (φ : CollarDiffeo W W)
    {j : W.carrier → X.carrier} (h : ∀ p, Φ (j p) = j (φ p)) (p : W.carrier) :
    Φ.symm (j p) = j (φ.symm p) := by
  rw [show j p = Φ (j (φ.symm p)) by rw [h, φ.apply_symm_apply], Φ.symm_apply_apply]

namespace TwoBordism.Class

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The class of the mapping cylinder of an isomorphism of bordisms is one. -/
theorem isMappingCylinder_ofDiffeo (P : CollarDiffeo S T) :
    (ofDiffeo P).IsMappingCylinder P :=
  ⟨P.toDiffeomorph, P.preserves, P.inCollar, P.outCollar, fun _ => rfl, rfl⟩

/-- A class of a mapping cylinder comes from an isomorphism of bordisms. -/
theorem IsMappingCylinder.exists_eq_ofDiffeo {a : Class S T} {ψ : S.carrier → T.carrier}
    (h : a.IsMappingCylinder ψ) : ∃ P : CollarDiffeo S T, (∀ x, P x = ψ x) ∧ a = ofDiffeo P := by
  obtain ⟨Ψ, hΨ, hin, hout, hψ, ha⟩ := h
  exact ⟨⟨Ψ, hΨ, hin, hout⟩, hψ, ha⟩

/-- Equivariance only depends on the class. -/
theorem IsEquivariant.of_eq {a b : Class S T} {τ : S.carrier → S.carrier}
    {τ' : T.carrier → T.carrier} (h : a.IsEquivariant τ τ') (e : b = a) : b.IsEquivariant τ τ' :=
  e ▸ h

/-- Conjugation by isomorphisms of the source and of the target keeps a class equivariant, for
the conjugated maps. -/
theorem IsEquivariant.conj {a : Class S T} {τ : S.carrier → S.carrier}
    {τ' : T.carrier → T.carrier} (h : a.IsEquivariant τ τ') (Q : CollarDiffeo S S)
    (R : CollarDiffeo T T) :
    (vcomp (ofDiffeo Q) (vcomp a (ofDiffeo R))).IsEquivariant (Q.symm ∘ τ ∘ Q)
      (R ∘ τ' ∘ R.symm) := by
  obtain ⟨ψ, ha, hτ⟩ := h
  obtain ⟨P, hP, rfl⟩ := ha.exists_eq_ofDiffeo
  rw [vcomp_ofDiffeo, vcomp_ofDiffeo]
  exact ⟨_, isMappingCylinder_ofDiffeo _, fun x => by simp [hP, hτ]⟩

end TwoBordism.Class

namespace MonoidalCells

open TwoBordism (Class)

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (cells : MonoidalCells 1 M obj @hom @hom₂)

include cells in
/-- The class of a composite of 2-cells. -/
theorem hom₂_comp {a b : M.carrier} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    hom₂ (η ≫ θ) = Class.vcomp (hom₂ η) (hom₂ θ) :=
  (cells.isVComp η θ).eq_vcomp

include cells in
/-- The class of a composite of three 2-cells with mapping cylinders at the two ends. -/
theorem hom₂_comp₃ {a b : M.carrier} {f g h k : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} {ζ : h ⟶ k}
    {P : Class (hom f) (hom g)} {R : Class (hom h) (hom k)} (hη : hom₂ η = P) (hζ : hom₂ ζ = R) :
    hom₂ (η ≫ θ ≫ ζ) = Class.vcomp P (Class.vcomp (hom₂ θ) R) := by
  rw [cells.hom₂_comp, cells.hom₂_comp, hη, hζ]

include cells in
/-- The class of an identity is the class of the mapping cylinder of the identity. -/
theorem hom₂_id_eq {a b : M.carrier} (f : a ⟶ b) :
    hom₂ (𝟙 f) = Class.ofDiffeo (CollarDiffeo.refl (hom f)) :=
  (cells.hom₂_id f).trans (Class.ofDiffeo_refl _).symm

/-- A horizontal composite of mapping cylinders is a mapping cylinder. -/
theorem exists_hom₂_hcomp {a b c : M.carrier} {f f' : a ⟶ b} {g g' : b ⟶ c} {η : f ⟶ f'}
    {θ : g ⟶ g'} {φ : CollarDiffeo (hom f) (hom f')} {χ : CollarDiffeo (hom g) (hom g')}
    (hη : hom₂ η = Class.ofDiffeo φ) (hθ : hom₂ θ = Class.ofDiffeo χ) :
    ∃ Φ : CollarDiffeo (hom (f ≫ g)) (hom (f' ≫ g')),
      (∀ p, Φ (cells.inl f g p) = cells.inl f' g' (φ p)) ∧
      (∀ p, Φ (cells.inr f g p) = cells.inr f' g' (χ p)) ∧
      hom₂ ((η ▷ g) ≫ (f' ◁ θ)) = Class.ofDiffeo Φ := by
  obtain ⟨Φ, h₁, h₂⟩ := (cells.isGluing f g).exists_collarDiffeo (cells.isGluing f' g') φ χ
  have e := (cells.isHComp η θ).eq_hcomp (cells.isGluing f g) (cells.isGluing f' g')
  rw [hη, hθ] at e
  exact ⟨Φ, h₁, h₂, e.trans (Class.hcomp_ofDiffeo _ _ φ χ Φ h₁ h₂)⟩

/-- A mapping cylinder whiskered on the left is a mapping cylinder. -/
theorem exists_hom₂_whiskerLeft {a b c : M.carrier} (f : a ⟶ b) {g g' : b ⟶ c} {θ : g ⟶ g'}
    {χ : CollarDiffeo (hom g) (hom g')} (hθ : hom₂ θ = Class.ofDiffeo χ) :
    ∃ Φ : CollarDiffeo (hom (f ≫ g)) (hom (f ≫ g')),
      (∀ p, Φ (cells.inl f g p) = cells.inl f g' p) ∧
      (∀ p, Φ (cells.inr f g p) = cells.inr f g' (χ p)) ∧ hom₂ (f ◁ θ) = Class.ofDiffeo Φ := by
  obtain ⟨Φ, h₁, h₂, h⟩ := cells.exists_hom₂_hcomp (cells.hom₂_id_eq f) hθ
  exact ⟨Φ, h₁, h₂, by simpa using h⟩

/-- The class of a disjoint union of mapping cylinders, for bordisms that are only equal to
disjoint unions. -/
theorem exists_sum_ofDiffeo {m : ℕ} {M₁ N₁ M₂ N₂ T₁ T₂ : ClosedOrientedManifold m}
    {S₁ S₁' : BordismB M₁ N₁} {S₂ S₂' : BordismB M₂ N₂} {P P' : BordismB T₁ T₂}
    {il : S₁.carrier → P.carrier} {ir : S₂.carrier → P.carrier} {il' : S₁'.carrier → P'.carrier}
    {ir' : S₂'.carrier → P'.carrier} (hT₁ : T₁ = M₁.sum M₂) (hT₂ : T₂ = N₁.sum N₂)
    (hP : HEq P (S₁.sum S₂) ∧ HEq il (Sum.inl : S₁.carrier → S₁.carrier ⊕ S₂.carrier) ∧
      HEq ir (Sum.inr : S₂.carrier → S₁.carrier ⊕ S₂.carrier))
    (hP' : HEq P' (S₁'.sum S₂') ∧ HEq il' (Sum.inl : S₁'.carrier → S₁'.carrier ⊕ S₂'.carrier) ∧
      HEq ir' (Sum.inr : S₂'.carrier → S₁'.carrier ⊕ S₂'.carrier))
    {φ : CollarDiffeo S₁ S₁'} {χ : CollarDiffeo S₂ S₂'} {a : TwoBordism.Class P P'}
    (ha : HEq a (Class.ofDiffeo (φ.sum χ))) :
    ∃ Φ : CollarDiffeo P P', (∀ p, Φ (il p) = il' (φ p)) ∧ (∀ p, Φ (ir p) = ir' (χ p)) ∧
      a = Class.ofDiffeo Φ := by
  subst hT₁ hT₂
  obtain ⟨hP, hil, hir⟩ := hP
  obtain ⟨hP', hil', hir'⟩ := hP'
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hP'
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain rfl := eq_of_heq hil'
  obtain rfl := eq_of_heq hir'
  exact ⟨φ.sum χ, fun _ => rfl, fun _ => rfl, eq_of_heq ha⟩

/-- A tensor product of mapping cylinders is a mapping cylinder. -/
theorem exists_hom₂_tensor {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η : f ⟶ f'}
    {θ : g ⟶ g'} {φ : CollarDiffeo (hom f) (hom f')} {χ : CollarDiffeo (hom g) (hom g')}
    (hη : hom₂ η = Class.ofDiffeo φ) (hθ : hom₂ θ = Class.ofDiffeo χ) :
    ∃ Φ : CollarDiffeo (hom (M.monoidal.tensorHom f g)) (hom (M.monoidal.tensorHom f' g')),
      (∀ p, Φ (cells.sumInl f g p) = cells.sumInl f' g' (φ p)) ∧
      (∀ p, Φ (cells.sumInr f g p) = cells.sumInr f' g' (χ p)) ∧
      hom₂ (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) = Class.ofDiffeo Φ :=
  exists_sum_ofDiffeo (cells.obj_tensor a b) (cells.obj_tensor a' b') (cells.hom_tensor f g)
    (cells.hom_tensor f' g') ((cells.hom₂_tensor η θ _ _ hη hθ).trans
      (heq_of_eq (Class.sum_ofDiffeo φ χ)))

variable {A : M.carrier} {m : M.monoidal.tensorObj A A ⟶ A}
  {u : M.monoidal.tensorUnit.unit ⟶ A} {ι ι' : (hom m).carrier → ℂ} {κ κ' : (hom u).carrier → ℂ}
  {α : M.monoidal.tensorHom m (𝟙 A) ≫ m ⟶
    M.monoidal.assocApp A A A ≫ M.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : M.monoidal.tensorHom u (𝟙 A) ≫ m ⟶ M.monoidal.tensorUnit.lApp A}
  {r : M.monoidal.tensorHom (𝟙 A) u ≫ m ⟶ M.monoidal.tensorUnit.rApp A}
  {β : m ⟶ M.symmetric.braiding.bApp A A ≫ m} {θ : 𝟙 A ⟶ 𝟙 A}

/-- **Change of models.**  Let `e`, `e'` and `d'` be 2-cells whose classes are the mapping
cylinders of isomorphisms `φ`, `φ⁻¹` and `χ⁻¹` which carry the models `ι` and `κ` to the models
`ι'` and `κ'`.  Conjugation by `e` and `d'` carries cells of the circle for `ι`, `κ` to cells of
the circle for `ι'`, `κ'`; the twist, which does not involve the models, stays. -/
theorem IsCircleCells.conj (h : cells.IsCircleCells m ι κ α l r β θ)
    (hι' : IsPantsModel (hom m) ι') (hκ' : IsDiscModel (hom u) κ')
    {φ : CollarDiffeo (hom m) (hom m)} (hφ : ∀ p, ι' (φ p) = ι p)
    (hφc : ∀ q, φ ((hom m).inCollar q) = (hom m).inCollar q)
    {χ : CollarDiffeo (hom u) (hom u)} (hχ : ∀ p, κ' (χ p) = κ p)
    {e e' : m ⟶ m} {d' : u ⟶ u} (he : hom₂ e = Class.ofDiffeo φ)
        (he' : hom₂ e' = Class.ofDiffeo φ.symm)
    (hd' : hom₂ d' = Class.ofDiffeo χ.symm) :
    cells.IsCircleCells m ι' κ'
      (((M.monoidal.tensor.map₂ (e' ×ₘ 𝟙 (𝟙 A) : (m ×ₘ 𝟙 A) ⟶ (m ×ₘ 𝟙 A)) ▷ m) ≫
          (M.monoidal.tensorHom m (𝟙 A) ◁ e')) ≫ α ≫
        M.monoidal.assocApp A A A ◁
          ((M.monoidal.tensor.map₂ (𝟙 (𝟙 A) ×ₘ e : (𝟙 A ×ₘ m) ⟶ (𝟙 A ×ₘ m)) ▷ m) ≫
            (M.monoidal.tensorHom (𝟙 A) m ◁ e)))
      ((((M.monoidal.tensor.map₂ (d' ×ₘ 𝟙 (𝟙 A) : (u ×ₘ 𝟙 A) ⟶ (u ×ₘ 𝟙 A))) ▷ m) ≫
          (M.monoidal.tensorHom u (𝟙 A) ◁ e')) ≫ l)
      (((M.monoidal.tensor.map₂ (𝟙 (𝟙 A) ×ₘ d' : (𝟙 A ×ₘ u) ⟶ (𝟙 A ×ₘ u)) ▷ m) ≫
          (M.monoidal.tensorHom (𝟙 A) u ◁ e')) ≫ r)
      (e' ≫ β ≫ (M.symmetric.braiding.bApp A A ◁ e)) θ := by
  obtain ⟨-, -, σ, δ, hσ, hδ, ⟨τ, τ', hα, hτ, hτ'⟩, ⟨υ, υ', hl, hυ, hυ'⟩,
    ⟨η, η', hr, hη, hη'⟩, ⟨f, c, ψ, hc, hβ, hψ⟩, hθ⟩ := h
  have id_eq := cells.hom₂_id_eq (𝟙 A)
  have hφ' : ∀ q, φ.symm ((hom m).inCollar q) = (hom m).inCollar q := fun q => by
    conv_lhs => rw [← hφc q]
    simp
  refine ⟨hι', hκ', φ ∘ σ ∘ φ.symm, χ ∘ δ ∘ χ.symm,
    fun p => by simp [hφ, hσ, ← hφ (φ.symm p)], fun p => by simp [hχ, hδ, ← hχ (χ.symm p)],
    ?_, ?_, ?_, ?_, hθ⟩
  · -- the associator
    obtain ⟨P, hP₁, hP₂, hP⟩ := cells.exists_hom₂_tensor he' id_eq
    obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := cells.exists_hom₂_hcomp hP he'
    obtain ⟨P', hP'₁, hP'₂, hP'⟩ := cells.exists_hom₂_tensor id_eq he
    obtain ⟨Q', hQ'₁, hQ'₂, hQ'⟩ := cells.exists_hom₂_hcomp hP' he
    obtain ⟨R, hR₁, hR₂, hR⟩ := cells.exists_hom₂_whiskerLeft (M.monoidal.assocApp A A A) hQ'
    refine ⟨Q.symm ∘ τ ∘ Q, R ∘ τ' ∘ R.symm, ?_, ?_, ?_⟩
    · refine (hα.conj Q R).of_eq ?_
      exact cells.hom₂_comp₃ hQ hR
    · exact hτ.conj hQ₁ (Q.symm_apply_of_map _ hQ₁) hQ₂ (Q.symm_apply_of_map _ hQ₂)
        (fun _ hs => hs.conj hP₁ (P.symm_apply_of_map _ hP₁) hP₂ (P.symm_apply_of_map _ hP₂)
          (fun _ e => by subst e; rfl) fun _ h => h)
        fun _ e => by subst e; rfl
    · exact hτ'.conj (R.symm_apply_of_map (CollarDiffeo.refl _) hR₁) hR₁ (R.symm_apply_of_map _ hR₂)
        hR₂ (fun _ h => h)
        fun _ hs => hs.conj (Q'.symm_apply_of_map _ hQ'₁) hQ'₁ (Q'.symm_apply_of_map _ hQ'₂) hQ'₂
          (fun _ hs => hs.conj (P'.symm_apply_of_map _ hP'₁) hP'₁ (P'.symm_apply_of_map _ hP'₂) hP'₂
            (fun _ h => h) fun _ e => by subst e; rfl)
          fun _ e => by subst e; rfl
  · -- the left unitor
    obtain ⟨P, hP₁, hP₂, hP⟩ := cells.exists_hom₂_tensor hd' id_eq
    obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := cells.exists_hom₂_hcomp hP he'
    refine ⟨Q.symm ∘ υ ∘ Q, υ', ?_, ?_, hυ'⟩
    · have e₀ := hl.conj Q (CollarDiffeo.refl _)
      rw [Class.ofDiffeo_refl, Class.vcomp_id] at e₀
      refine e₀.of_eq ?_
      exact (cells.hom₂_comp _ l).trans (congrArg (fun a => Class.vcomp a _) hQ)
    · exact hυ.conj hQ₁ (Q.symm_apply_of_map _ hQ₁) hQ₂ (Q.symm_apply_of_map _ hQ₂)
        (fun _ hs => hs.conj hP₁ (P.symm_apply_of_map _ hP₁) hP₂ (P.symm_apply_of_map _ hP₂)
          (fun _ e => by subst e; rfl) fun _ h => h)
        fun _ e => by subst e; rfl
  · -- the right unitor
    obtain ⟨P, hP₁, hP₂, hP⟩ := cells.exists_hom₂_tensor id_eq hd'
    obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := cells.exists_hom₂_hcomp hP he'
    refine ⟨Q.symm ∘ η ∘ Q, η', ?_, ?_, hη'⟩
    · have e₀ := hr.conj Q (CollarDiffeo.refl _)
      rw [Class.ofDiffeo_refl, Class.vcomp_id] at e₀
      refine e₀.of_eq ?_
      exact (cells.hom₂_comp _ r).trans (congrArg (fun a => Class.vcomp a _) hQ)
    · exact hη.conj hQ₁ (Q.symm_apply_of_map _ hQ₁) hQ₂ (Q.symm_apply_of_map _ hQ₂)
        (fun _ hs => hs.conj hP₂ (P.symm_apply_of_map _ hP₂) hP₁ (P.symm_apply_of_map _ hP₁)
          (fun _ e => by subst e; rfl) fun _ h => h)
        fun _ e => by subst e; rfl
  · -- the braiding
    obtain ⟨R, hR₁, hR₂, hR⟩ := cells.exists_hom₂_whiskerLeft (M.symmetric.braiding.bApp A A) he
    obtain ⟨B, hB, hBe⟩ := hβ.exists_eq_ofDiffeo
    refine ⟨f, c, R ∘ ψ ∘ φ.symm, hc, ?_,
      hψ.conj hφ φ.apply_symm_apply hφc hφ' (fun q => hR₁ (c q)) hR₂⟩
    rw [cells.hom₂_comp₃ he' hR, hBe, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
    rw [show R ∘ ψ ∘ φ.symm = (φ.symm.trans (B.trans R) : CollarDiffeo _ _).toDiffeomorph from
      funext fun p => by simp [hB]]
    exact Class.isMappingCylinder_ofDiffeo _

end MonoidalCells

namespace BordismBicat

/-- **Any two choices of models give conjugate cells of the circle.**  In the bordism bicategory,
for further models `ι'`, `κ'` of the pair of pants and of the disc of given cells there are
invertible 2-cells `e` and `d` of these two 1-cells whose conjugates of the given cells are cells
of the circle for `ι'`, `κ'`. -/
theorem exists_isCircleCells_conj {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A} {ι ι' : m.carrier → ℂ}
    {κ κ' : u.carrier → ℂ}
    {α : (BordismBicat 1).monoidal.tensorHom m (𝟙 A) ≫ m ⟶
      (BordismBicat 1).monoidal.assocApp A A A ≫ (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m}
    {l : (BordismBicat 1).monoidal.tensorHom u (𝟙 A) ≫ m ⟶
      (BordismBicat 1).monoidal.tensorUnit.lApp A}
    {r : (BordismBicat 1).monoidal.tensorHom (𝟙 A) u ≫ m ⟶
      (BordismBicat 1).monoidal.tensorUnit.rApp A}
    {β : m ⟶ (BordismBicat 1).symmetric.braiding.bApp A A ≫ m} {θ : 𝟙 A ⟶ 𝟙 A}
    (h : (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β θ) (hι' : IsPantsModel m ι')
    (hκ' : IsDiscModel u κ') :
    ∃ (e : m ≅ m) (d : u ≅ u), (BordismBicat.monoidalCells 1).IsCircleCells m ι' κ'
      ((((BordismBicat 1).monoidal.tensor.map₂
            (e.inv ×ₘ 𝟙 (𝟙 A) : (m ×ₘ 𝟙 A) ⟶ (m ×ₘ 𝟙 A)) ▷ m) ≫
          ((BordismBicat 1).monoidal.tensorHom m (𝟙 A) ◁ e.inv)) ≫ α ≫
        (BordismBicat 1).monoidal.assocApp A A A ◁
          (((BordismBicat 1).monoidal.tensor.map₂
              (𝟙 (𝟙 A) ×ₘ e.hom : (𝟙 A ×ₘ m) ⟶ (𝟙 A ×ₘ m)) ▷ m) ≫
            ((BordismBicat 1).monoidal.tensorHom (𝟙 A) m ◁ e.hom)))
      ((((BordismBicat 1).monoidal.tensor.map₂
            (d.inv ×ₘ 𝟙 (𝟙 A) : (u ×ₘ 𝟙 A) ⟶ (u ×ₘ 𝟙 A)) ▷ m) ≫
          ((BordismBicat 1).monoidal.tensorHom u (𝟙 A) ◁ e.inv)) ≫ l)
      ((((BordismBicat 1).monoidal.tensor.map₂
            (𝟙 (𝟙 A) ×ₘ d.inv : (𝟙 A ×ₘ u) ⟶ (𝟙 A ×ₘ u)) ▷ m) ≫
          ((BordismBicat 1).monoidal.tensorHom (𝟙 A) u ◁ e.inv)) ≫ r)
      (e.inv ≫ β ≫ ((BordismBicat 1).symmetric.braiding.bApp A A ◁ e.hom)) θ := by
  obtain ⟨φ, hφ, hφc⟩ := h.1.exists_change hι'
  obtain ⟨χ, hχ⟩ := h.2.1.exists_change hκ'
  exact ⟨Oriented.CobBicat.mapCyl φ, Oriented.CobBicat.mapCyl χ,
    h.conj _ hι' hκ' hφ hφc hχ rfl rfl rfl⟩

end BordismBicat

end BordismB
