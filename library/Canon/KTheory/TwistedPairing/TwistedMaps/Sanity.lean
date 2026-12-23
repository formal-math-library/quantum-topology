/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.ThomHomomorphism
import Canon.KTheory.TwistedPairing.TwistedMaps
import Canon.Lemmas.KTheory.ExteriorProduct
import Canon.Lemmas.KTheory.FHT.FibreProduct
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.FrameCharacters
import Canon.Lemmas.KTheory.OneClassRestriction
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.KTheory.SpinorSum

/-!
# Tests for `Canon.KTheory.TwistedPairing.TwistedMaps`

The product for algebras without unit is the tensor product of modules when they have one.  The
exterior product is symmetric, associative and natural in groups, spaces and twistings.  Over
points it is the tensor product of representations, its ranks are the products of the ranks, and
the Thom class of a direct sum is the product of the Thom classes.  The push-forward of twisted
groups is that of the larger groups; two push-forwards in a row are one.
-/

noncomputable section

open Topology

namespace KTheory.TwistedMapsSanity

open CompactOperatorBundle FurtherNotions.TwistedDegree
open scoped Kronecker TensorProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section nonUnital

variable {A B C D : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [Ring D] [Algebra ℂ D]
  {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
  {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
  {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)} {δ : G →* (D →ₐ[ℂ] D)} {a : G → A →ₙₐ[ℂ] A}
  {b : G → B →ₙₐ[ℂ] B} {c : G → C →ₙₐ[ℂ] C} (ha : ∀ g x, α g (x : A) = (a g x : A))
  (hb : ∀ g y, β g (y : B) = (b g y : B)) (hc : ∀ g z, γ g (z : C) = (c g z : C))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **In an algebra with unit to which the three algebras map, the product is the tensor product of
modules.**  If `A`, `B` and `C` have units themselves, this is the case `D = C`. -/
theorem map_productAlong (m : A ⊗[ℂ] B →ₙₐ[ℂ] C)
    (hm : ∀ g x y, m (a g x ⊗ₜ b g y) = c g (m (x ⊗ₜ y))) (i : CommutingMaps α β δ)
    (k : Unitization ℂ C →ₐ[ℂ] D) (hk : ∀ g z, k (γ g z) = δ g (k z))
    (hi : ∀ (x : A) (y : B), i.left x * i.right y = k (m (x ⊗ₜ y) : C)) (x : nonUnitalK0 ha)
    (y : nonUnitalK0 hb) :
    equivariantK0.map k hk (productAlong ha hb hc m hm x y).1 = equivariantK0.cross i x.1 y.1 :=
  (isProductAlong_productAlong ha hb hc m hm x y).map_eq_cross i k hk hi

end nonUnital

section product

variable {X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The value at two classes is their exterior product, and no other class is. -/
theorem exteriorProduct_eq_iff (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) (x : τ₁.twistedK)
    (y : τ₂.twistedK) (z : τ.twistedK) :
    μ.exteriorProduct hf x y = z ↔ μ.IsProduct x.1 y.1 z.1 :=
  μ.exteriorProduct_eq_iff hf x y z

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The product of two sections has the value `a(p) ⊗ b(q)` at the product of the frames. -/
theorem sectionProduct_tmul (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) (a : τ₁.sectionAlgebra)
    (b : τ₂.sectionAlgebra) (p : P₁) (q : P₂) :
    (μ.sectionProduct hf (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q) :=
  Classical.choose_spec (μ.exists_sectionProduct hf) a b p q

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- No other map of algebras has these values. -/
theorem eq_sectionProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    (t : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra)
    (ht : ∀ a b p q, (t (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q)) :
    t = μ.sectionProduct hf := by
  refine NonUnitalAlgHom.ext fun r => ?_
  induction r with
  | zero => rw [map_zero, map_zero]
  | add r r' h h' => rw [map_add, map_add, h, h']
  | tmul a b => exact μ.section_ext hf.surjective fun p q =>
      (ht a b p q).trans (sectionProduct_tmul μ hf a b p q).symm

/-- Every map of algebras with these values gives the exterior product, so that nothing depends on
the choice of one. -/
theorem exteriorProduct_eq_productAlong (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    (t : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra)
    (ht : ∀ a b p q, (t (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q)) :
    μ.exteriorProduct hf = productAlong τ₁.action_inr τ₂.action_inr τ.action_inr t
      (μ.translate_tensor hf ht) := by
  obtain rfl := eq_sectionProduct μ hf t ht
  rfl

/-- **The exterior product is a tensor product of modules.**  In every algebra with unit to which
the sections of the three twistings map so that products of sections become products, the exterior
product becomes the product of the two classes. -/
theorem map_exteriorProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) {D : Type*} [Ring D]
    [Algebra ℂ D] {δ : G →* (D →ₐ[ℂ] D)} (i : CommutingMaps τ₁.action τ₂.action δ)
    (k : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] D) (hk : ∀ g c, k (τ.action g c) = δ g (k c))
    (hi : ∀ (a : τ₁.sectionAlgebra) (b : τ₂.sectionAlgebra) (c : τ.sectionAlgebra),
      (∀ p q, c.1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q)) → i.left a * i.right b = k c)
    (x : τ₁.twistedK) (y : τ₂.twistedK) :
    equivariantK0.map k hk (μ.exteriorProduct hf x y).1 = equivariantK0.cross i x.1 y.1 :=
  map_productAlong _ _ _ _ _ i k hk (fun a b => hi a b _ (sectionProduct_tmul μ hf a b)) x y

/-- The product does not depend on the order of the factors. -/
theorem exteriorProduct_exchange {f' : EquivariantMap G (X₂ × X₁) X} (μ : Pairing τ₁ τ₂ τ f)
    (hf : IsHomeomorph f.1) (hf' : IsHomeomorph f'.1) (h : ∀ x y, f'.1 (y, x) = f.1 (x, y))
    (x : τ₁.twistedK) (y : τ₂.twistedK) :
    (μ.exchange h).exteriorProduct hf' y x = μ.exteriorProduct hf x y :=
  (exteriorProduct_eq_iff _ hf' y x _).2 <|
    ((exteriorProduct_eq_iff μ hf x y _).1 rfl).comm (fun _ _ => rfl) rfl rfl

/-- Over points the exterior product is the tensor product of representations. -/
theorem isSplitRepresentationClass_exteriorProduct [Unique X₁] [Unique X₂] [Unique X]
    (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) {k l : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {W : G →* Matrix (Fin l) (Fin l) ℂ} {U : G →* Matrix (Fin (k * l)) (Fin (k * l)) ℂ}
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    {x : τ₁.twistedK} {y : τ₂.twistedK} (hx : τ₁.IsSplitRepresentationClass V x.1)
    (hy : τ₂.IsSplitRepresentationClass W y.1) :
    τ.IsSplitRepresentationClass U (μ.exteriorProduct hf x y).1 := by
  obtain ⟨z, hz, hzU⟩ := μ.exists_isProduct_isSplitRepresentationClass hf hU hx hy
  rwa [((exteriorProduct_eq_iff μ hf x y _).1 rfl).unique hz]

end product

section associativity

variable {X₁ X₂ X₃ X₁₂ X₂₃ X H₁ H₂ H₃ H₁₂ H₂₃ H P₁ P₂ P₃ P₁₂ P₂₃ P : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  [TopologicalSpace X₁₂] [MulAction G X₁₂] [ContinuousSMul G X₁₂]
  [TopologicalSpace X₂₃] [MulAction G X₂₃] [ContinuousSMul G X₂₃]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] [Nontrivial H₁₂]
  [NormedAddCommGroup H₂₃] [InnerProductSpace ℂ H₂₃] [CompleteSpace H₂₃] [Nontrivial H₂₃]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] [TopologicalSpace P₁₂] [MulAction G P₁₂]
  [TopologicalSpace P₂₃] [MulAction G P₂₃] [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ₃ : CompactOperatorBundle G X₃ H₃ P₃} {τ₁₂ : CompactOperatorBundle G X₁₂ H₁₂ P₁₂}
  {τ₂₃ : CompactOperatorBundle G X₂₃ H₂₃ P₂₃} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X₁₂} {g : EquivariantMap G (X₁₂ × X₃) X}
  {f' : EquivariantMap G (X₂ × X₃) X₂₃} {g' : EquivariantMap G (X₁ × X₂₃) X}

/-- The exterior product is associative. -/
theorem exteriorProduct_assoc {μ : Pairing τ₁ τ₂ τ₁₂ f} {ν : Pairing τ₁₂ τ₃ τ g}
    {μ' : Pairing τ₂ τ₃ τ₂₃ f'} {ν' : Pairing τ₁ τ₂₃ τ g'}
    (h : Pairing.IsAssociated μ ν μ' ν') (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1)
    (hf' : IsHomeomorph f'.1) (hg' : IsHomeomorph g'.1) (x : τ₁.twistedK) (y : τ₂.twistedK)
    (z : τ₃.twistedK) :
    ν'.exteriorProduct hg' x (μ'.exteriorProduct hf' y z) =
      ν.exteriorProduct hg (μ.exteriorProduct hf x y) z :=
  (exteriorProduct_eq_iff ν' hg' _ _ _).2 <| Pairing.IsProduct.assoc h hg'
    ((exteriorProduct_eq_iff μ hf x y _).1 rfl) ((exteriorProduct_eq_iff μ' hf' y z _).1 rfl)
    ((exteriorProduct_eq_iff ν hg _ z _).1 rfl)

end associativity

section pullback

variable {K X₁ X₂ X X₁' X₂' X' H₁ H₂ H P₁ P₂ P P₁' P₂' P' : Type*}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction K X₁'] [ContinuousSMul K X₁']
  [TopologicalSpace X₂'] [MulAction K X₂'] [ContinuousSMul K X₂']
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction K P₁']
  [TopologicalSpace P₂'] [MulAction K P₂'] [TopologicalSpace P'] [MulAction K P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle K X₁' H₁ P₁'} {τ₂' : CompactOperatorBundle K X₂' H₂ P₂'}
  {τ' : CompactOperatorBundle K X' H P'} {f' : EquivariantMap K (X₁' × X₂') X'}
  {φ : K →ₜ* G} {f₁ : X₁' → Along φ X₁} {F₁ : P₁' → Along φ P₁} {f₂ : X₂' → Along φ X₂}
  {F₂ : P₂' → Along φ P₂} {f₀ : X' → Along φ X} {F₀ : P' → Along φ P}

/-- The product of pulled back classes is the pulled back product, also along homomorphisms of
groups. -/
theorem exteriorProduct_twistedMap (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing τ₁' τ₂' τ' f')
    (hf : IsHomeomorph f.1) (hf' : IsHomeomorph f'.1) (hF₁ : IsBundleMap τ₁' (τ₁.along φ) f₁ F₁)
    (h₁ : IsProperMap f₁) (hF₂ : IsBundleMap τ₂' (τ₂.along φ) f₂ F₂) (h₂ : IsProperMap f₂)
    (hF₀ : IsBundleMap τ' (τ.along φ) f₀ F₀) (h₀ : IsProperMap f₀) (hl : μ'.left = μ.left)
    (hr : μ'.right = μ.right)
    (hF : ∀ p q, (F₀ (μ'.frame p q)).out = μ.frame (F₁ p).out (F₂ q).out) (x : τ₁.twistedK)
    (y : τ₂.twistedK) :
    μ'.exteriorProduct hf' (hF₁.twistedMap h₁ x) (hF₂.twistedMap h₂ y) =
      hF₀.twistedMap h₀ (μ.exteriorProduct hf x y) :=
  (exteriorProduct_eq_iff μ' hf' _ _ _).2 <|
    ((exteriorProduct_eq_iff μ hf x y _).1 rfl).k0Map hf' hF₁ h₁ hF₂ h₂ hF₀ h₀ hl hr hF

end pullback

section scalars

variable {X₁ X₂ X P₁ P₂ P : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ ℂ P₁} {τ₂ : CompactOperatorBundle G X₂ ℂ P₂}
  {τ : CompactOperatorBundle G X ℂ P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The rank of a product is the product of the ranks. -/
theorem rankAt_exteriorProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) (x : τ₁.twistedK)
    (y : τ₂.twistedK) (p : P₁) (q : P₂) :
    τ.rankAt (μ.frame p q) (μ.exteriorProduct hf x y).1 = τ₁.rankAt p x.1 * τ₂.rankAt q y.1 :=
  ((exteriorProduct_eq_iff μ hf x y _).1 rfl).rankAt_eq p q

/-- The product of the classes of the sections one, which exist over compact spaces, is the class
of the section one, so it is not zero. -/
theorem exteriorProduct_oneClass (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    (h₁ : τ₁.IsSection 1) (h₂ : τ₂.IsSection 1) (h : τ.IsSection 1) :
    (μ.exteriorProduct hf ⟨τ₁.oneClass h₁, of_idempotentOfSection_mem_twistedK _ _ _ _⟩
      ⟨τ₂.oneClass h₂, of_idempotentOfSection_mem_twistedK _ _ _ _⟩).1 = τ.oneClass h := by
  have h0 := (exteriorProduct_eq_iff μ hf
    ⟨τ₁.oneClass h₁, of_idempotentOfSection_mem_twistedK _ _ _ _⟩
    ⟨τ₂.oneClass h₂, of_idempotentOfSection_mem_twistedK _ _ _ _⟩
    ⟨τ.oneClass h, of_idempotentOfSection_mem_twistedK _ _ _ _⟩).2
      (μ.isProduct_oneClass h hf h₁ h₂)
  exact congrArg Subtype.val h0

end scalars

section Thom

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction G V] [ContinuousSMul G V] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W] [MulAction G W] [ContinuousSMul G W]
  {q : V → ℝ} {q' : W → ℝ}

/-- The product of the Thom classes of two representations is that of their sum. -/
theorem exteriorProduct_compactThomClass (S : SpinorModule G V q) (T : SpinorModule G W q') :
    (trivialPairing G V W).exteriorProduct IsHomeomorph.id S.compactThomClass T.compactThomClass =
      (S.prod T).compactThomClass :=
  (exteriorProduct_eq_iff _ _ _ _ _).2 (S.isProduct_thomClass T)

end Thom

variable {X Y Z W H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] [T2Space Z] [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [T2Space W] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- The push-forward of a class of the twisted group is its push-forward in the larger group. -/
theorem coe_twistedPushOpen (x : (τ.pullback a).twistedK) :
    (τ.twistedPushOpen a b j hab hj x).1 = τ.pushOpen a b j hab hj x.1 :=
  rfl

/-- Two push-forwards in a row are one. -/
theorem twistedPushOpen_twistedPushOpen (c : EquivariantMap G W X) (k : EquivariantMap G Z W)
    (hbc : ∀ z, c.1 (k.1 z) = b.1 z) (hk : IsOpenEmbedding k.1) (x : (τ.pullback a).twistedK) :
    τ.twistedPushOpen b c k hbc hk (τ.twistedPushOpen a b j hab hj x) =
      τ.twistedPushOpen a c ⟨k.1.comp j.1, fun g y => (congrArg k.1 (j.2 g y)).trans (k.2 g _)⟩
        (fun y => (hbc _).trans (hab y)) (hk.comp hj) x :=
  Subtype.ext (τ.pushOpen_pushOpen a b c j k hab hbc hj hk _ (fun _ => rfl) _ _ x.1)

end KTheory.TwistedMapsSanity

namespace Supplements.TwistedMaps

open KTheory CompactOperatorBundle

section character

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- The **character** of a class at `g` and a frame `p` that `g` fixes has the value `c`.  On the
class of an idempotent matrix of sections it is the trace of `g` on the image of the value at `p`. -/
def HasCharacter (τ : CompactOperatorBundle G X H P) (g : G) (p : P) (x : equivariantK0 τ.action)
    (c : ℂ) : Prop :=
  g • p = p ∧ ∃ χ : equivariantK0 τ.action →+ ℂ, χ x = c ∧
    ∀ E : EquivariantIdempotent τ.action, χ (.of E) = ∑ i, ∑ j, E.rep g i j *
      LinearMap.trace ℂ H ((E.matrix j i).fst • .id + ((E.matrix j i).snd.1 p).toLinearMap)

variable {τ : CompactOperatorBundle G X H P} {g : G} {p : P}

/-- The character of an idempotent, written out. -/
theorem characterAt_of (hp : g • p = p) (E : EquivariantIdempotent τ.action) :
    characterAt hp (.of E) = ∑ i, ∑ j, E.rep g i j *
      LinearMap.trace ℂ H ((E.matrix j i).fst • .id + ((E.matrix j i).snd.1 p).toLinearMap) := by
  rw [characterAt, characterOf_of, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

/-- The character at a frame that the element fixes has one value. -/
theorem hasCharacter_iff (hp : g • p = p) {x : equivariantK0 τ.action} {c : ℂ} :
    HasCharacter τ g p x c ↔ characterAt hp x = c :=
  ⟨fun ⟨_, _, h, hE⟩ => h ▸ DFunLike.congr_fun (equivariantK0.hom_ext fun E =>
    (characterAt_of hp E).trans (hE E).symm) x, fun h => ⟨hp, _, h, characterAt_of hp⟩⟩

end character

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- **Characters multiply.**  For bundles of matrix algebras the character of an element of the
group at a frame that it fixes is multiplicative, so that the group acts on a product through both
factors and the dimensions of the fibres do not enter. -/
theorem characterAt_exteriorProduct [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) {x : τ₁.twistedK} {y : τ₂.twistedK} {g : G}
    {p : P₁} {q : P₂} {a b : ℂ} (ha : HasCharacter τ₁ g p x.1 a) (hb : HasCharacter τ₂ g q y.1 b) :
    HasCharacter τ g (μ.frame p q) (μ.exteriorProduct hf x y).1 (a * b) := by
  have h := (μ.frame_smul g p q).symm.trans (congrArg₂ μ.frame ha.1 hb.1)
  rw [hasCharacter_iff h, ← (hasCharacter_iff ha.1).1 ha, ← (hasCharacter_iff hb.1).1 hb]
  exact ((TwistedMapsSanity.exteriorProduct_eq_iff μ hf x y _).1 rfl).characterAt_eq μ ha.1 hb.1

end Supplements.TwistedMaps

end
