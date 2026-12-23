import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.DefectTQFT.Orbifold.Proofs.Family.Operations
import Canon.Lemmas.DefectTQFT.TuraevViro.Proofs.StateSumInvariance
import Canon.Lemmas.FurtherTheory.TuraevViro.BordismUnion

/-!
# The state sums of glued bordisms and of disjoint unions

Triangulations of two bordisms with full ends glue along a common triangulated end, and make a
triangulation of their disjoint union.  The state sum of the gluing is the product of the two
matrices, and that of the disjoint union their tensor product.  As the state sum does not depend on
the triangulation, this is so for all triangulations.

* `DefectTQFT.BordismTriangulation.IsFull.exists_stateSum_eq_mul`: gluing.
* `DefectTQFT.BordismTriangulation.IsFull.sum`: the triangulated disjoint union.
* `DefectTQFT.BordismTriangulation.IsFull.stateSum_sum`: its state sum.
* `DefectTQFT.BordismTriangulation.stateSum_of_comp_eq_mk`: the composite of two classes.
* `DefectTQFT.BordismTriangulation.stateSum_of_tensorHom_eq_mk`: the tensor product of two classes.
-/

open CategoryTheory MonoidalCategory

universe u v u₁

noncomputable section

namespace DefectTQFT.BordismTriangulation

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}} (hC : IsFiniteSemisimpleSpherical k C)
  (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
  (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))

namespace IsFull

include hC hdim hS in
/-- **Gluing.**  Triangulated bordisms with full ends glue to one whose state sum is the product of
theirs. -/
theorem exists_stateSum_eq_mul {X Y Z : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y}
    {W₂ : BordismB Y Z} {W : BordismB X Z} {j₁ : W₁.carrier → W.carrier}
    {j₂ : W₂.carrier → W.carrier} (hW : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}
    {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃} (h₁ : t₁.IsFull)
    (h₂ : t₂.IsFull) :
    ∃ t : BordismTriangulation W τ₁ τ₃,
      t.IsFull ∧ t.stateSum S = t₂.stateSum S * t₁.stateSum S := by
  obtain ⟨t, g₁, g₂, ht, hg, -⟩ := exists_glue hW h₁ h₂
  exact ⟨t, ht, FurtherTheory.stateSum_gluing hW
    ⟨hW.injective_left, hg.strictMono₀, hg.mem₀, hg.apply₀⟩
    ⟨hW.injective_right, hg.strictMono₁, hg.mem₁, hg.apply₁⟩ S hC hdim hS⟩

variable {X Y X' Y' : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {W' : BordismB X' Y'}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₁' : OrderedTriangulation X'}
  {τ₂' : OrderedTriangulation Y'} {t : BordismTriangulation W τ₁ τ₂}
  {t' : BordismTriangulation W' τ₁' τ₂'} (h : t.IsFull) (h' : t'.IsFull)

/-- The disjoint union of two triangulated bordisms with full ends. -/
def sum : BordismTriangulation (W.sum W') (τ₁.sum τ₁') (τ₂.sum τ₂') :=
  FullEndsTriangulation.toBordismTriangulation (h.toFullEnds.sum h'.toFullEnds)

include hC hdim hS in
/-- **Disjoint unions.**  The state sum of a disjoint union is the product of those of the two
bordisms. -/
theorem stateSum_sum {c : (τ₁.sum τ₁').Colouring k S} {a : τ₁.Colouring k S}
    {a' : τ₁'.Colouring k S} {d : (τ₂.sum τ₂').Colouring k S} {b : τ₂.Colouring k S}
    {b' : τ₂'.Colouring k S} (ha : Restricts inlV c a) (ha' : Restricts inrV c a')
    (hb : Restricts inlV d b) (hb' : Restricts inrV d b') :
    (h.sum h').stateSum S d c = t.stateSum S b a * t'.stateSum S b' a' :=
  FurtherTheory.stateSum_sum (s := h.sum h') (f := inlV) (f' := inrV)
    ⟨Sum.inl_injective, strictMono_inlV, fun _ hs => image_inlV_mem.2 hs, sum_apply_inlV⟩
    ⟨Sum.inr_injective, strictMono_inrV, fun _ hs => image_inrV_mem.2 hs, sum_apply_inrV⟩
    OrderedTriangulation.isSum_sum OrderedTriangulation.isSum_sum S hC hdim hS ha ha' hb hb'

end IsFull

include hC hdim hS

/-- **Composition.**  The state sum of a composite of two classes of bordisms is the product of
theirs. -/
theorem stateSum_of_comp_eq_mk {X Y Z : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y}
    {W₂ : BordismB Y Z} {W : BordismB X Z}
    (h : ((BordismB.Hom.mk W₁ : X ⟶ Y) ≫ (BordismB.Hom.mk W₂ : Y ⟶ Z) : X ⟶ Z) =
      BordismB.Hom.mk W)
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}
    (t : BordismTriangulation W τ₁ τ₃) (t₁ : BordismTriangulation W₁ τ₁ τ₂)
    (t₂ : BordismTriangulation W₂ τ₂ τ₃) : t.stateSum S = t₂.stateSum S * t₁.stateSum S := by
  obtain ⟨s₁, h₁⟩ := exists_bordismTriangulation W₁ τ₁ τ₂
  obtain ⟨s₂, h₂⟩ := exists_bordismTriangulation W₂ τ₂ τ₃
  obtain ⟨s, -, hs⟩ := h₁.exists_stateSum_eq_mul hC hdim hS (BordismB.isGluing_glue W₁ W₂) h₂
  rw [stateSum_eq_of_mk_eq t (h.symm.trans (BordismB.Hom.mk_comp_mk W₁ W₂)) hdim s, hs,
    stateSum_eq_of_mk_eq t₁ rfl hdim s₁, stateSum_eq_of_mk_eq t₂ rfl hdim s₂]

/-- **Tensor products.**  The state sum of a tensor product of two classes of bordisms is the
product of theirs. -/
theorem stateSum_of_tensorHom_eq_mk {X Y X' Y' : BordismB.ClosedOrientedManifold 2}
    {W : BordismB X Y} {W' : BordismB X' Y'} {V : BordismB (X ⊗ X') (Y ⊗ Y')}
    (h : (BordismB.Hom.mk W ⊗ₘ BordismB.Hom.mk W' : X ⊗ X' ⟶ Y ⊗ Y') = BordismB.Hom.mk V)
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₁' : OrderedTriangulation X'}
    {τ₂' : OrderedTriangulation Y'} (s : BordismTriangulation V (τ₁.sum τ₁') (τ₂.sum τ₂'))
    (t : BordismTriangulation W τ₁ τ₂) (t' : BordismTriangulation W' τ₁' τ₂')
    {c : (τ₁.sum τ₁').Colouring k S} {a : τ₁.Colouring k S} {a' : τ₁'.Colouring k S}
    {d : (τ₂.sum τ₂').Colouring k S} {b : τ₂.Colouring k S} {b' : τ₂'.Colouring k S}
    (ha : Restricts inlV c a) (ha' : Restricts inrV c a') (hb : Restricts inlV d b)
    (hb' : Restricts inrV d b') : s.stateSum S d c = t.stateSum S b a * t'.stateSum S b' a' := by
  obtain ⟨u, hu⟩ := exists_bordismTriangulation W τ₁ τ₂
  obtain ⟨u', hu'⟩ := exists_bordismTriangulation W' τ₁' τ₂'
  rw [stateSum_eq_of_mk_eq s h.symm hdim (hu.sum hu'),
    hu.stateSum_sum hC hdim hS hu' ha ha' hb hb', stateSum_eq_of_mk_eq t rfl hdim u,
    stateSum_eq_of_mk_eq t' rfl hdim u']

end DefectTQFT.BordismTriangulation

end
