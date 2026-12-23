import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Slice

/-!
# Triangles from their composites

Whiskering with an equivalence and tensoring with the unit object are fully faithful on invertible
2-cells. So a triangle over an object can be recovered from its composite with another one, from the
triangle followed by an equivalence and from its tensor with the unit, and a 2-cell that respects
triangles determines each of them from the other.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.UnitCentre

section Whisker

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Whiskering with an equivalence on the left is full on invertible 2-cells. -/
theorem exists_whiskerLeftIso {f : a ⟶ b} (hf : IsEquivalence f) {x y : b ⟶ c}
    (σ : f ≫ x ≅ f ≫ y) : ∃ τ : x ≅ y, whiskerLeftIso f τ = σ := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence c
  exact ⟨E.fullyFaithfulFunctor.preimageIso σ,
    Iso.ext (E.fullyFaithfulFunctor.map_preimage σ.hom)⟩

/-- Whiskering with an equivalence on the right is full on invertible 2-cells. -/
theorem exists_whiskerRightIso {f : b ⟶ c} (hf : IsEquivalence f) {x y : a ⟶ b}
    (σ : x ≫ f ≅ y ≫ f) : ∃ τ : x ≅ y, whiskerRightIso τ f = σ := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  exact ⟨E.cancelRightIso σ, Iso.ext (E.cancelRightIso_hom_whiskerRight σ)⟩

end Whisker

section Triangles

variable {B : Type u} [Bicategory.{w, v} B] {a b c s t : B} {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ t}
  {q : b ⟶ t} {r : c ⟶ t} {k : t ⟶ s}

/-- The first of two triangles, from the composite. -/
theorem exists_triComp_left (ψ : g ≫ r ≅ q) (χ : (f ≫ g) ≫ r ≅ p) :
    ∃ φ : f ≫ q ≅ p, triComp φ ψ = χ :=
  ⟨whiskerLeftIso f ψ.symm ≪≫ (α_ f g r).symm ≪≫ χ, by ext; simp [triComp]⟩

/-- The second of two triangles, after an equivalence, from the composite. -/
theorem exists_triComp_right (hf : IsEquivalence f) (φ : f ≫ q ≅ p) (χ : (f ≫ g) ≫ r ≅ p) :
    ∃ ψ : g ≫ r ≅ q, triComp φ ψ = χ := by
  obtain ⟨ψ, h⟩ := exists_whiskerLeftIso hf ((α_ f g r).symm ≪≫ χ ≪≫ φ.symm)
  exact ⟨ψ, by simp [triComp, h]⟩

/-- A triangle, from the triangle followed by an equivalence. -/
theorem exists_triPost (hk : IsEquivalence k) (χ : f ≫ q ≫ k ≅ p ≫ k) :
    ∃ φ : f ≫ q ≅ p, triPost φ k = χ := by
  obtain ⟨φ, h⟩ := exists_whiskerRightIso hk (α_ f q k ≪≫ χ)
  exact ⟨φ, by simp [triPost, h]⟩

/-- The first of two triangles is determined by the composite. -/
theorem triComp_left_injective {φ φ' : f ≫ q ≅ p} {ψ : g ≫ r ≅ q}
    (h : triComp φ ψ = triComp φ' ψ) : φ = φ' := by
  ext
  simpa [triComp, cancel_epi] using congrArg Iso.hom h

/-- The second of two triangles, after an equivalence, is determined by the composite. -/
theorem triComp_right_injective (hf : IsEquivalence f) {φ : f ≫ q ≅ p} {ψ ψ' : g ≫ r ≅ q}
    (h : triComp φ ψ = triComp φ ψ') : ψ = ψ' := by
  ext
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hf _ _ ?_
  simpa [triComp] using congrArg Iso.hom h

/-- A triangle is determined by the triangle followed by an equivalence. -/
theorem triPost_injective (hk : IsEquivalence k) {φ φ' : f ≫ q ≅ p}
    (h : triPost φ k = triPost φ' k) : φ = φ' := by
  ext
  refine whiskerRight_injective_of_isEquivalence hk ?_
  simpa [triPost] using congrArg Iso.hom h

/-- A square over an edge is determined by the triangle that it becomes. -/
theorem overEdge_injective {s' : B} {p : a ⟶ s} {q : b ⟶ s'} {e : s ⟶ s'} {h : s ⟶ t}
    {h' : s' ⟶ t} (hh : IsEquivalence h') {n n' : f ≫ q ≅ p ≫ e} {k : e ≫ h' ≅ h}
    (H : overEdge n k = overEdge n' k) : n = n' := by
  refine triPost_injective (φ := n) (φ' := n') hh (Iso.ext ?_)
  exact (cancel_mono (α_ p e h' ≪≫ whiskerLeftIso p k).hom).1 (congrArg Iso.hom H)

variable {g : a ⟶ b} {φ φ' : f ≫ q ≅ p} {ψ ψ' : g ≫ q ≅ p} {σ σ' : f ⟶ g}

/-- The triangle of the source is determined by that of the target. -/
theorem source_eq (h : Respects φ ψ σ) (h' : Respects φ' ψ σ') (e : σ = σ') : φ = φ' := by
  subst e
  exact Iso.ext (h.symm.trans h')

/-- The triangle of the target is determined by that of the source. -/
theorem target_eq (h : Respects φ ψ σ) (h' : Respects φ ψ' σ') (e : σ = σ') : ψ = ψ' := by
  subst e
  unfold Respects at *
  have e : φ.inv ≫ σ ▷ q = ψ.inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, h]
  ext
  rw [← Iso.cancel_iso_inv_left ψ, Iso.inv_hom_id, ← e, Category.assoc, h', Iso.inv_hom_id]

/-- A 2-cell is determined by triangles over equivalences that it respects. -/
theorem cell_eq (hq : IsEquivalence q) (h : Respects φ ψ σ) (h' : Respects φ ψ σ') : σ = σ' :=
  whiskerRight_injective_of_isEquivalence hq ((cancel_mono ψ.hom).1 (h.trans h'.symm))

end Triangles

section Naturality

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' t : B} {u : a ⟶ a'} {v : b ⟶ b'}
  {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y}
  {τ : x' ⟶ y'} {p : a ⟶ t} {q : b ⟶ t} {p' : a' ⟶ t} {q' : b' ⟶ t} {φu φu' : u ≫ p' ≅ p}
  {φv φv' : v ≫ q' ≅ q} {φx : x ≫ q ≅ p} {φx' : x' ≫ q' ≅ p'} {φy : y ≫ q ≅ p} {φy' : y' ≫ q' ≅ p'}

/-- When a natural 2-cell respects triangles, so do its naturality squares: the first triangle. -/
theorem first_eq_of_squareComm (h : SquareComm n m σ τ)
    (hn : Respects (triComp φu φx') (triComp φx φv) n.hom)
    (hm : Respects (triComp φu' φy') (triComp φy φv) m.hom) (hσ : Respects φx φy σ)
    (hτ : Respects φx' φy' τ) : φu' = φu :=
  triComp_left_injective
    (source_eq ((hτ.whiskerLeft φu').comp hm) (hn.comp (hσ.whiskerRight φv)) h)

/-- When a natural 2-cell respects triangles, so do its naturality squares: the last triangle. -/
theorem last_eq_of_squareComm (hy : IsEquivalence y) (h : SquareComm n m σ τ)
    (hn : Respects (triComp φu φx') (triComp φx φv) n.hom)
    (hm : Respects (triComp φu φy') (triComp φy φv') m.hom) (hσ : Respects φx φy σ)
    (hτ : Respects φx' φy' τ) : φv' = φv :=
  triComp_right_injective hy
    (target_eq ((hτ.whiskerLeft φu).comp hm) (hn.comp (hσ.whiskerRight φv)) h)

end Naturality

section Tensor

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)

/-- Tensoring with the unit on the left is full on invertible 2-cells. -/
theorem exists_tensorHomIso {a b : M} {x y : a ⟶ b}
    (σ : S.tensorHom (𝟙 U.unit) x ≅ S.tensorHom (𝟙 U.unit) y) :
    ∃ τ : x ≅ y, S.tensorHomIso (Iso.refl (𝟙 U.unit)) τ = σ := by
  obtain ⟨τ, h⟩ := exists_whiskerLeftIso (isEquivalence_app U.leftUnitor a)
    ((U.lNat x).symm ≪≫ whiskerRightIso σ (U.lApp b) ≪≫ U.lNat y)
  refine ⟨τ, Iso.ext ?_⟩
  refine whiskerRight_injective_of_isEquivalence (isEquivalence_app U.leftUnitor b) ?_
  have n : S.tensor.map₂ (f := 𝟙 _ ×ₘ x) (g := 𝟙 _ ×ₘ y) (𝟙 (𝟙 U.unit) ×ₘ τ.hom) ▷
      U.lApp b ≫ (U.lNat y).hom = (U.lNat x).hom ≫ U.lApp a ◁ τ.hom :=
    U.leftUnitor.hom.naturality_naturality τ.hom
  refine (cancel_mono (U.lNat y).hom).1 (n.trans ?_)
  rw [show U.lApp a ◁ τ.hom = (U.lNat x).inv ≫ σ.hom ▷ U.lApp b ≫ (U.lNat y).hom from
    congrArg Iso.hom h]
  exact Iso.hom_inv_id_assoc _ _

/-- A triangle, from its tensor with the unit. -/
theorem exists_tensorTri {a b t : M} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t}
    (χ : S.tensorHom (𝟙 U.unit) f ≫ S.tensorHom (𝟙 U.unit) q ≅ S.tensorHom (𝟙 U.unit) p) :
    ∃ φ : f ≫ q ≅ p, tensorTri S (λ_ (𝟙 U.unit)) φ = χ := by
  obtain ⟨φ, h⟩ := exists_tensorHomIso U (S.tensorHomIso (λ_ (𝟙 U.unit)).symm (Iso.refl (f ≫ q)) ≪≫
    (tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) f q).symm ≪≫ χ)
  refine ⟨φ, ?_⟩
  have e : S.tensorHomIso (λ_ (𝟙 U.unit)) φ = S.tensorHomIso (λ_ (𝟙 U.unit)) (Iso.refl (f ≫ q)) ≪≫
      S.tensorHomIso (Iso.refl (𝟙 U.unit)) φ := by
    rw [← tensorHomIso_trans, Iso.trans_refl, Iso.refl_trans]
  have e' : S.tensorHomIso (λ_ (𝟙 U.unit)) (Iso.refl (f ≫ q)) ≪≫
      S.tensorHomIso (λ_ (𝟙 U.unit)).symm (Iso.refl (f ≫ q)) = Iso.refl _ := by
    rw [← tensorHomIso_trans, Iso.trans_refl, Iso.self_symm_id, tensorHomIso_refl]
  unfold tensorTri
  rw [e, h, ← Iso.trans_assoc (S.tensorHomIso (λ_ (𝟙 U.unit)) (Iso.refl (f ≫ q))), e',
    Iso.refl_trans, Iso.self_symm_id_assoc]

/-- Tensoring with an endomorphism of the unit on the left is faithful on invertible 2-cells. -/
theorem tensorHomIso_injective {z : U.unit ⟶ U.unit} (i : 𝟙 U.unit ≫ 𝟙 U.unit ≅ z) {a b : M}
    {x y : a ⟶ b} {θ θ' : x ≅ y} (h : S.tensorHomIso i θ = S.tensorHomIso i θ') : θ = θ' := by
  have e (θ : x ≅ y) : S.tensorHomIso i θ =
      S.tensorHomIso (Iso.refl _) θ ≪≫ S.tensorHomIso i (Iso.refl y) := by
    rw [← tensorHomIso_trans, Iso.trans_refl, Iso.refl_trans]
  rw [e, e θ'] at h
  exact Iso.ext (left_faithful U (λ_ (𝟙 U.unit)) ((cancel_mono _).1 (congrArg Iso.hom h)))

/-- A triangle is determined by its tensor with the unit. -/
theorem tensorTri_injective {a b t : M} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ φ' : f ≫ q ≅ p}
    (h : tensorTri S (λ_ (𝟙 U.unit)) φ = tensorTri S (λ_ (𝟙 U.unit)) φ') : φ = φ' :=
  tensorHomIso_injective U _ (Iso.ext ((cancel_epi _).1 (congrArg Iso.hom h)))

/-- A square is determined by its tensor with the unit. -/
theorem tensorNat_injective {a b a' b' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {n n' : u ≫ x' ≅ x ≫ v}
    (h : S.tensorNat (idNat (𝟙 U.unit)) n = S.tensorNat (idNat (𝟙 U.unit)) n') : n = n' := by
  refine tensorHomIso_injective U (idNat (𝟙 U.unit)) (Iso.ext ((cancel_epi
    (tensorator S.tensor _ _ _ _).hom).1 ((cancel_mono (tensorator S.tensor _ _ _ _).inv).1 ?_)))
  simpa [TensorAssociator.tensorNat] using congrArg Iso.hom h

end Tensor

end Supplements.UnitCentre
