/-
Equivalent type D structures close up to complexes with isomorphic homology.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence
import Canon.Lemmas.BorderedKnot.ShortInputs
import Canon.Lemmas.BorderedKnot.TerminalUV

/-!
# Closing up an equivalence

A matrix over the algebra of the last line gives, through the terminal module, a map of the
closed up complexes; products of matrices give composites and derivatives give zero.  So the map
of a null homotopic cone and the entries of the null homotopy give homotopy inverse maps.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.exists_homologyIso_of_homotopyInverse`: homotopy inverse maps of complexes.
* `BorderedKnot.exists_homologyIso_closeUp`: equivalent type D structures.
* `BorderedKnot.PartialProduct.EquivalentAlong.exists_homologyIso`: equivalent products of rows.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations BigradedUVComplex

attribute [local instance] Classical.propDecidable

set_option maxSynthPendingDepth 3

/-- There is an isomorphism of the homologies as bigraded modules. -/
def HasIsoHomology (C C' : BigradedUVComplex) : Prop :=
  ∃ e : C.homology ≃ₗ[UVRing] C'.homology, IsHomologyIso e

/-- The homology is isomorphic to itself. -/
theorem HasIsoHomology.refl (C : BigradedUVComplex) : HasIsoHomology C C :=
  ⟨LinearEquiv.refl UVRing _, fun _ _ => Set.image_id _⟩

/-- An isomorphism of homologies has an inverse. -/
theorem HasIsoHomology.symm {C C' : BigradedUVComplex} (h : HasIsoHomology C C') :
    HasIsoHomology C' C := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun d s => ?_⟩
  rw [← he d s, Set.image_image]
  simp

/-- Isomorphisms of homologies compose. -/
theorem HasIsoHomology.trans {C C' C'' : BigradedUVComplex} (h : HasIsoHomology C C')
    (h' : HasIsoHomology C' C'') : HasIsoHomology C C'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun d s => ?_⟩
  rw [← he' d s, ← he d s, Set.image_image]
  rfl

/-- Bigraded maps that are inverse up to homotopy induce an isomorphism on homology. -/
theorem exists_homologyIso_of_homotopyInverse {C C' : BigradedUVComplex}
    (φ : (C.Gen →₀ UVRing) →ₗ[UVRing] C'.Gen →₀ UVRing)
    (ψ : (C'.Gen →₀ UVRing) →ₗ[UVRing] C.Gen →₀ UVRing)
    (a : (C.Gen →₀ UVRing) →ₗ[UVRing] C.Gen →₀ UVRing)
    (b : (C'.Gen →₀ UVRing) →ₗ[UVRing] C'.Gen →₀ UVRing)
    (hφ : ∀ v, C'.differential (φ v) = φ (C.differential v))
    (hψ : ∀ v, C.differential (ψ v) = ψ (C'.differential v))
    (ha : ∀ v, ψ (φ v) - v = C.differential (a v) + a (C.differential v))
    (hb : ∀ v, φ (ψ v) - v = C'.differential (b v) + b (C'.differential v))
    (hφp : ∀ d s, ∀ v ∈ C.piece d s, φ v ∈ C'.piece d s)
    (hψp : ∀ d s, ∀ v ∈ C'.piece d s, ψ v ∈ C.piece d s) : HasIsoHomology C C' := by
  have key : ∀ {D D' : BigradedUVComplex} (f : (D.Gen →₀ UVRing) →ₗ[UVRing] D'.Gen →₀ UVRing),
      (∀ v, D'.differential (f v) = f (D.differential v)) →
        ∃ F : D.homology →ₗ[UVRing] D'.homology, ∀ z : LinearMap.ker D.differential,
          ∃ hz : f z ∈ LinearMap.ker D'.differential,
            F (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨f z, hz⟩ := by
    intro D D' f hf
    have hker : ∀ z : LinearMap.ker D.differential, f z ∈ LinearMap.ker D'.differential :=
        fun z => by
      rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.1 z.2, map_zero]
    refine ⟨Submodule.mapQ _ _
      ((f.domRestrict (LinearMap.ker D.differential)).codRestrict _ hker) fun z hz => ?_,
        fun z => ⟨hker z, rfl⟩⟩
    obtain ⟨w, hw⟩ := hz
    refine ⟨f w, ?_⟩
    rw [hf, hw]
    rfl
  obtain ⟨Φ, hΦ⟩ := key φ hφ
  obtain ⟨Ψ, hΨ⟩ := key ψ hψ
  have h1 : Ψ ∘ₗ Φ = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    obtain ⟨h, e⟩ := hΦ z
    obtain ⟨h', e'⟩ := hΨ ⟨φ z, h⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, e, e']
    rw [Submodule.Quotient.eq]
    refine ⟨a z, ?_⟩
    change C.differential (a z) = ψ (φ z) - (z : C.Gen →₀ UVRing)
    rw [ha, LinearMap.mem_ker.1 z.2, map_zero, add_zero])
  have h2 : Φ ∘ₗ Ψ = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    obtain ⟨h, e⟩ := hΨ z
    obtain ⟨h', e'⟩ := hΦ ⟨ψ z, h⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, e, e']
    rw [Submodule.Quotient.eq]
    refine ⟨b z, ?_⟩
    change C'.differential (b z) = φ (ψ z) - (z : C'.Gen →₀ UVRing)
    rw [hb, LinearMap.mem_ker.1 z.2, map_zero, add_zero])
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ h2 h1, fun d s => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨h, e⟩ := hΦ z
    exact ⟨⟨φ z, h⟩, hφp d s _ hz, e.symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, e⟩ := hΨ z
    exact ⟨Ψ (Submodule.Quotient.mk z), ⟨⟨ψ z, h⟩, hψp d s _ hz, e.symm⟩,
      LinearMap.congr_fun h2 _⟩

open Classical in
/-- A homogeneous coefficient at a generator over the last line gives a homogeneous coefficient at
a generator of the complex. -/
theorem single_mem_closeUpUV_piece {S : Finset ℕ} (X : DAOperations 2 1 S 0 0 ∅)
    (q : (closeUpUV X).Gen) {c : UVRing} {d : ℤ} {s : ℚ}
    (hc : Finsupp.single q.1.1 c ∈ uvPiece (fun _ => (0 : ℤ)) (uvAlexander S) d s) :
    Finsupp.single q c ∈ (closeUpUV X).piece (d + X.maslov q.1.2) (s + X.alexander q.1.2) := by
  let f : ({x : IdemState 2 1 // IsTerminalState S x} →₀ UVRing) →ₗ[ZMod 2]
      ((closeUpUV X).Gen →₀ UVRing) :=
    Finsupp.lsingle q ∘ₗ Finsupp.lapply q.1.1
  have hf : ∀ v ∈ uvPiece (fun _ => (0 : ℤ)) (uvAlexander S) d s,
      f v ∈ (closeUpUV X).piece (d + X.maslov q.1.2) (s + X.alexander q.1.2) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g, a, b, hd, hs, rfl⟩ := hw
      by_cases hg : g = q.1.1
      · subst hg
        refine Submodule.subset_span ⟨q, a, b, ?_, ?_, ?_⟩
        · change 0 + X.maslov q.1.2 - 2 * (a : ℤ) = _
          simp only at hd
          omega
        · change uvAlexander S q.1.1 + X.alexander q.1.2 - (a : ℚ) + (b : ℚ) = _
          linarith
        · simp [f]
      · simp [f, Finsupp.single_eq_of_ne (Ne.symm hg)]
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
  simpa [f] using hf _ hc

variable {S : Finset ℕ} {X Y Z : DAOperations 2 1 S 0 0 ∅}

/-- The map of closed up complexes of a matrix over the algebra of the last line. -/
noncomputable def closeMap (X Y : DAOperations 2 1 S 0 0 ∅)
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) :
    ((closeUpUV X).Gen →₀ UVRing) →ₗ[UVRing] (closeUpUV Y).Gen →₀ UVRing :=
  Finsupp.linearCombination UVRing fun p => ∑ q : (closeUpUV Y).Gen,
    Finsupp.single q (uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1)

/-- The differential of a closed up complex is the map of the operations without inputs. -/
theorem closeUpUV_differential (X : DAOperations 2 1 S 0 0 ∅) :
    (closeUpUV X).differential = closeMap X X fun g h => X.op g [] h :=
  rfl

/-- The value of the map on a basis element with a coefficient. -/
theorem closeMap_single (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) (p : (closeUpUV X).Gen)
    (c : UVRing) :
    closeMap X Y R (Finsupp.single p c) = ∑ q : (closeUpUV Y).Gen,
      Finsupp.single q (c * uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1) := by
  rw [closeMap, Finsupp.linearCombination_single, Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]

/-- Maps of matrices add. -/
theorem closeMap_add (R R' : X.Gen → Y.Gen → SliceAlgebra 2 1 S) :
    closeMap X Y (R + R') = closeMap X Y R + closeMap X Y R' := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [LinearMap.add_apply, closeMap_single, closeMap_single, closeMap_single,
    ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, uvActOn, map_add, mul_add, Finsupp.single_add]

/-- The map of the zero matrix. -/
theorem closeMap_zero : closeMap X Y 0 = 0 := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [closeMap_single, LinearMap.zero_apply]
  simp [uvActOn, map_zero]

/-- A product of matrices gives the composite. -/
theorem closeMap_mul (hT : S = {1} ∨ S = {2})
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) (R' : Y.Gen → Z.Gen → SliceAlgebra 2 1 S)
    (hR : ∀ g h, ∀ b, coeff (R g h) b ≠ 0 → b.right = Y.left h) :
    closeMap Y Z R' ∘ₗ closeMap X Y R = closeMap X Z fun g h => ∑ w : Y.Gen, R g w * R' w h := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [LinearMap.comp_apply, closeMap_single, map_sum]
  simp only [closeMap_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finsupp.single_finsetSum]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hout : ∀ (g : X.Gen) (h : Y.Gen) (x y : {x : IdemState 2 1 // IsTerminalState S x}),
      y.1 ≠ Y.left h → uvActOn S x (R g h) y = 0 := by
    intro g h x y hne
    refine (Finsupp.linearCombination_apply _ _).trans (Finset.sum_eq_zero fun b hb => ?_)
    have h0 : uvAct S x b y = 0 := by
      by_contra hne'
      exact hne ((uvAct_idempotents hne').2.symm.trans
        (hR g h b (Finsupp.mem_support_iff.1 hb)))
    simp [h0]
  refine (Finset.sum_subtype
    (p := fun q : {x : IdemState 2 1 // IsTerminalState S x} × Y.Gen => q.1.1 = Y.left q.2)
    (Finset.univ.filter fun q => q.1.1 = Y.left q.2)
    (fun q => by simp) (fun q : {x : IdemState 2 1 // IsTerminalState S x} × Y.Gen =>
      uvActOn S p.1.1 (R p.1.2 q.2) q.1 *
        uvActOn S q.1 (R' q.2 r.1.2) r.1.1)).symm.trans ?_
  rw [Finset.sum_filter_of_ne fun q _ hne => by
      by_contra hq
      exact hne (by rw [hout _ _ _ _ hq, zero_mul]),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [uvActOn_mul hT]
  simp only [uvActOn, ← map_sum]

/-- A matrix of derivatives gives zero. -/
theorem closeMap_differential (hT : S = {1} ∨ S = {2})
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S) :
    (closeMap X Y fun g h => differential (R g h)) = 0 := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [closeMap_single, LinearMap.zero_apply]
  simp [uvActOn_differential hT]

/-- The matrix of idempotents gives the identity. -/
theorem closeMap_idem :
    closeMap X X (fun g h => if g = h then basisElem (PureElement.idem (X.left g)) else 0) =
      LinearMap.id := by
  refine Finsupp.lhom_ext fun p c => ?_
  rw [closeMap_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single p (fun q _ hq => ?_) (fun h => absurd (Finset.mem_univ _) h),
    if_pos rfl, uvActOn, extend_basisElem, ← p.2, uvAct_idem_self, mul_one]
  by_cases h2 : p.1.2 = q.1.2
  · rw [if_pos h2, uvActOn, extend_basisElem, ← p.2, uvAct_idem_other fun h1 =>
      hq (Subtype.ext (Prod.ext h1.symm h2.symm)), mul_zero, Finsupp.single_zero]
  · rw [if_neg h2, uvActOn, map_zero, mul_zero, Finsupp.single_zero]

/-- A matrix of degree zero gives a map of degree zero. -/
theorem closeMap_mem_piece (hT : S = {1} ∨ S = {2})
    (R : X.Gen → Y.Gen → SliceAlgebra 2 1 S)
    (hR : ∀ g h, ∀ b, coeff (R g h) b ≠ 0 →
      b.maslov + Y.maslov h = X.maslov g ∧ b.alexander + Y.alexander h = X.alexander g)
    (d : ℤ) (s : ℚ) (v : (closeUpUV X).Gen →₀ UVRing) (hv : v ∈ (closeUpUV X).piece d s) :
    closeMap X Y R v ∈ (closeUpUV Y).piece d s := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, a, b, hd, hs, rfl⟩ := hw
    rw [closeMap_single]
    refine Submodule.sum_mem _ fun q _ => ?_
    have hq : Finsupp.single q (uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1) ∈
        (closeUpUV Y).piece ((closeUpUV X).maslov p) ((closeUpUV X).alexander p) := by
      rw [show uvActOn S p.1.1 (R p.1.2 q.1.2) q.1.1 =
          (show PureElement 2 1 S →₀ SliceField from R p.1.2 q.1.2).sum fun u r =>
            r • uvAct S p.1.1 u q.1.1 from Finsupp.linearCombination_apply _ _, Finsupp.sum,
        Finsupp.single_finsetSum]
      refine Submodule.sum_mem _ fun u hu => ?_
      rw [← Finsupp.smul_single]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨hM, hA⟩ := hR _ _ u (Finsupp.mem_support_iff.1 hu)
      have := single_mem_closeUpUV_piece Y q (uvAct_graded hT p.1.1 q.1.1 u)
      convert this using 3
      · change 0 + X.maslov p.1.2 = _
        omega
      · change uvAlexander S p.1.1 + X.alexander p.1.2 = _
        linarith
    have := (closeUpUV Y).monomial_smul_mem_piece a b hq
    rw [Finsupp.smul_single, smul_eq_mul] at this
    rw [← hd, ← hs]
    exact this
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ r hu

/-- Addition of maps is its own inverse. -/
theorem linearMap_eq_of_add_eq_zero {α β : Type} {f g : (α →₀ UVRing) →ₗ[UVRing] β →₀ UVRing}
    (h : f + g = 0) : f = g := by
  have hz : ∀ v : β →₀ UVRing, v + v = 0 := fun v => ZModModule.add_self v
  refine LinearMap.ext fun x => ?_
  have := LinearMap.congr_fun h x
  calc f x = f x + (g x + g x) := by rw [hz, add_zero]
    _ = g x := by rw [← add_assoc, ← LinearMap.add_apply, this]; simp

/-- A sum over three copies of a cone. -/
theorem sum_threeCopies {M : Type*} [AddCommMonoid M]
    {F : X.Gen → List (PureElement 0 0 ∅) → Y.Gen → SliceAlgebra 2 1 S}
    {H : (coneOf X Y F).Gen → List (PureElement 0 0 ∅) → (coneOf X Y F).Gen → SliceAlgebra 2 1 S}
    (φ : (threeCopies (coneOf X Y F) H).Gen → M) :
    ∑ z, φ z = (∑ x : X.Gen, (φ (.inl x, 0) + φ (.inl x, 1) + φ (.inl x, 2))) +
      ∑ y : Y.Gen, (φ (.inr y, 0) + φ (.inr y, 1) + φ (.inr y, 2)) := by
  refine (Fintype.sum_prod_type (α₁ := X.Gen ⊕ Y.Gen) (α₂ := Fin 3) φ).trans ?_
  rw [Fintype.sum_sum_type]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _

/-- The closed up complexes of an equivalence have isomorphic homology. -/
theorem exists_homologyIso_closeUp_of_isEquivalentAlong (hT : S = {1} ∨ S = {2})
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : X.IsEquivalentAlong W Y) :
    HasIsoHomology (closeUpUV X) (closeUpUV Y) := by
  obtain ⟨F, H, hD, -⟩ := h
  let T := threeCopies (coneOf X Y F) H
  let δ : ∀ {U : DAOperations 2 1 S 0 0 ∅}, U.Gen → U.Gen → SliceAlgebra 2 1 S :=
    fun {U} g h => if g = h then basisElem (PureElement.idem (U.left g)) else 0
  let dX : X.Gen → X.Gen → SliceAlgebra 2 1 S := fun g h => X.op g [] h
  let dY : Y.Gen → Y.Gen → SliceAlgebra 2 1 S := fun g h => Y.op g [] h
  let p : X.Gen → Y.Gen → SliceAlgebra 2 1 S := fun g h => F g [] h
  let q : Y.Gen → X.Gen → SliceAlgebra 2 1 S := fun g h => H (.inr g) [] (.inl h)
  let α : X.Gen → X.Gen → SliceAlgebra 2 1 S := fun g h => H (.inl g) [] (.inl h)
  let β : Y.Gen → Y.Gen → SliceAlgebra 2 1 S := fun g h => H (.inr g) [] (.inr h)
  have hidem : ∀ x : IdemState 2 1, basisElem (PureElement.idem (S := S) x) *
      basisElem (PureElement.idem x) = basisElem (PureElement.idem x) := fun x => by
    rw [mul_def, mulHom_basisElem, mul_idem,
      if_pos (show (PureElement.idem (S := S) x).right = x from rfl)]
    rfl
  have hp : ((fun g h => differential (p g h)) : X.Gen → Y.Gen → SliceAlgebra 2 1 S) +
      ((fun g h => ∑ w, dX g w * p w h) + fun g h => ∑ w, p g w * dY w h) = 0 := by
    funext g h
    have := (relation_nil T ((.inl g, 0) : T.Gen) ((.inr h, 0) : T.Gen)).symm.trans
      (hD.structure_eq _ _ _)
    rw [sum_threeCopies] at this
    simpa [T, threeCopies, coneOf, p, dX, dY] using this
  have hq : ((fun g h => differential (q g h)) : Y.Gen → X.Gen → SliceAlgebra 2 1 S) +
      ((fun g h => ∑ w, dY g w * q w h) + fun g h => ∑ w, q g w * dX w h) = 0 := by
    funext g h
    have := (relation_nil T ((.inr g, 0) : T.Gen) ((.inl h, 2) : T.Gen)).symm.trans
      (hD.structure_eq _ _ _)
    rw [sum_threeCopies] at this
    simp [T, threeCopies, coneOf] at this
    simp only [Pi.add_apply, Pi.zero_apply, q, dX, dY]
    refine Eq.trans ?_ this
    abel
  have hα : ((fun g h => differential (α g h)) : X.Gen → X.Gen → SliceAlgebra 2 1 S) +
      ((fun g h => ∑ w, dX g w * α w h) + ((fun g h => ∑ w, α g w * dX w h) +
        ((fun g h => ∑ w, p g w * q w h) + δ))) = 0 := by
    funext g h
    have := (relation_nil T ((.inl g, 0) : T.Gen) ((.inl h, 2) : T.Gen)).symm.trans
      (hD.structure_eq _ _ _)
    rw [sum_threeCopies] at this
    simp [T, threeCopies, coneOf] at this
    simp only [Pi.add_apply, Pi.zero_apply, p, q, dX, α, δ]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    by_cases e : g = h
    · subst e
      simp [hidem] at this ⊢
      refine Eq.trans ?_ this
      abel
    · simp [e] at this ⊢
      refine Eq.trans ?_ this
      abel
  have hβ : ((fun g h => differential (β g h)) : Y.Gen → Y.Gen → SliceAlgebra 2 1 S) +
      ((fun g h => ∑ w, dY g w * β w h) + ((fun g h => ∑ w, β g w * dY w h) +
        ((fun g h => ∑ w, q g w * p w h) + δ))) = 0 := by
    funext g h
    have := (relation_nil T ((.inr g, 0) : T.Gen) ((.inr h, 2) : T.Gen)).symm.trans
      (hD.structure_eq _ _ _)
    rw [sum_threeCopies] at this
    simp [T, threeCopies, coneOf] at this
    simp only [Pi.add_apply, Pi.zero_apply, p, q, dY, β, δ]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    by_cases e : g = h
    · subst e
      simp [hidem] at this ⊢
      refine Eq.trans ?_ this
      abel
    · simp [e] at this ⊢
      refine Eq.trans ?_ this
      abel
  have eXX : ∀ g h b, coeff (dX g h) b ≠ 0 → b.right = X.left h := fun g h b hb =>
    (hD.outgoing ((.inl g, 0) : T.Gen) [] (.inl h, 0) b
      (by simpa [T, threeCopies, coneOf, dX] using hb)).2
  have eYY : ∀ g h b, coeff (dY g h) b ≠ 0 → b.right = Y.left h := fun g h b hb =>
    (hD.outgoing ((.inr g, 0) : T.Gen) [] (.inr h, 0) b
      (by simpa [T, threeCopies, coneOf, dY] using hb)).2
  have ep : ∀ g h b, coeff (p g h) b ≠ 0 → b.right = Y.left h ∧
      b.maslov + Y.maslov h = X.maslov g ∧ b.alexander + Y.alexander h = X.alexander g := by
    intro g h b hb
    have hb' : coeff (T.op ((.inl g, 0) : T.Gen) [] (.inr h, 0)) b ≠ 0 := by
      simpa [T, threeCopies, coneOf, p] using hb
    have h1 := hD.maslov_op _ _ _ b hb'
    have h2 := hD.alexander_op _ _ _ b hb'
    simp [threeCopies, coneOf] at h1 h2
    exact ⟨(hD.outgoing _ _ _ b hb').2, by omega, by linarith⟩
  have eq : ∀ g h b, coeff (q g h) b ≠ 0 → b.right = X.left h ∧
      b.maslov + X.maslov h = Y.maslov g ∧ b.alexander + X.alexander h = Y.alexander g := by
    intro g h b hb
    have hb' : coeff (T.op ((.inr g, 0) : T.Gen) [] (.inl h, 2)) b ≠ 0 := by
      simpa [T, threeCopies, coneOf, q] using hb
    have h1 := hD.maslov_op _ _ _ b hb'
    have h2 := hD.alexander_op _ _ _ b hb'
    simp [threeCopies, coneOf] at h1 h2
    exact ⟨(hD.outgoing _ _ _ b hb').2, by omega, by linarith⟩
  have eα : ∀ g h b, coeff (α g h) b ≠ 0 → b.right = X.left h := fun g h b hb =>
    (hD.outgoing ((.inl g, 0) : T.Gen) [] (.inl h, 2) b
      (by simpa [T, threeCopies, coneOf, α] using hb)).2
  have eβ : ∀ g h b, coeff (β g h) b ≠ 0 → b.right = Y.left h := fun g h b hb =>
    (hD.outgoing ((.inr g, 0) : T.Gen) [] (.inr h, 2) b
      (by simpa [T, threeCopies, coneOf, β] using hb)).2
  have m1 := congrArg (closeMap X Y) hp
  have m2 := congrArg (closeMap Y X) hq
  have m3 := congrArg (closeMap X X) hα
  have m4 := congrArg (closeMap Y Y) hβ
  simp only [closeMap_add, closeMap_zero, closeMap_differential hT, zero_add,
    ← closeMap_mul hT dX p eXX, ← closeMap_mul hT p dY fun g h b hb => (ep g h b hb).1] at m1
  simp only [closeMap_add, closeMap_zero, closeMap_differential hT, zero_add,
    ← closeMap_mul hT dY q eYY, ← closeMap_mul hT q dX fun g h b hb => (eq g h b hb).1] at m2
  simp only [closeMap_add, closeMap_zero, closeMap_differential hT, zero_add,
    ← closeMap_mul hT dX α eXX, ← closeMap_mul hT α dX eα,
    ← closeMap_mul hT p q fun g h b hb => (ep g h b hb).1] at m3
  simp only [closeMap_add, closeMap_zero, closeMap_differential hT, zero_add,
    ← closeMap_mul hT dY β eYY, ← closeMap_mul hT β dY eβ,
    ← closeMap_mul hT q p fun g h b hb => (eq g h b hb).1] at m4
  rw [show closeMap X X δ = LinearMap.id from closeMap_idem] at m3
  rw [show closeMap Y Y δ = LinearMap.id from closeMap_idem] at m4
  have n3 := linearMap_eq_of_add_eq_zero ((add_assoc _ _ _).trans m3)
  have n4 := linearMap_eq_of_add_eq_zero ((add_assoc _ _ _).trans m4)
  refine exists_homologyIso_of_homotopyInverse (C := closeUpUV X) (C' := closeUpUV Y)
    (closeMap X Y p) (closeMap Y X q) (closeMap X X α) (closeMap Y Y β)
    (fun v => (LinearMap.congr_fun (linearMap_eq_of_add_eq_zero m1) v).symm)
    (fun v => (LinearMap.congr_fun (linearMap_eq_of_add_eq_zero m2) v).symm) (fun v => ?_)
    (fun v => ?_)
    (closeMap_mem_piece hT p fun g h b hb => (ep g h b hb).2)
    (closeMap_mem_piece hT q fun g h b hb => (eq g h b hb).2)
  · have := LinearMap.congr_fun n3 v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [closeUpUV_differential, ZModModule.sub_eq_add]
    exact this.symm.trans (add_comm _ _)
  · have := LinearMap.congr_fun n4 v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [closeUpUV_differential, ZModModule.sub_eq_add]
    exact this.symm.trans (add_comm _ _)

/-- A renaming does not change the homology of the closed up complex. -/
theorem exists_homologyIso_closeUp_of_isRelabelledTo (h : X.IsRelabelledTo Y) :
    HasIsoHomology (closeUpUV X) (closeUpUV Y) := by
  obtain ⟨e, he⟩ := h
  let e' : (closeUpUV X).Gen ≃ (closeUpUV Y).Gen :=
    { toFun := fun p => ⟨(p.1.1, e p.1.2), p.2.trans (he.left _).symm⟩
      invFun := fun p => ⟨(p.1.1, e.symm p.1.2), by
        have := he.left (e.symm p.1.2)
        rw [e.apply_symm_apply] at this
        exact p.2.trans this⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (e.symm_apply_apply _))
      right_inv := fun p => Subtype.ext (Prod.ext rfl (e.apply_symm_apply _)) }
  let L := Finsupp.domLCongr (R := UVRing) (M := UVRing) e'
  have hL : ∀ v, (closeUpUV Y).differential (L v) = L ((closeUpUV X).differential v) := by
    refine LinearMap.congr_fun (f := (closeUpUV Y).differential ∘ₗ L.toLinearMap)
      (g := L.toLinearMap ∘ₗ (closeUpUV X).differential) (Finsupp.lhom_ext fun p c => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, L, Finsupp.domLCongr_single,
      closeUpUV_differential, closeMap_single, map_sum]
    rw [← e'.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    show Finsupp.single (e' q) (c * uvActOn S p.1.1
      (Y.op (e p.1.2) [] (e q.1.2)) q.1.1) = _
    rw [he.op]
  have hp : ∀ d s, ∀ v ∈ (closeUpUV X).piece d s, L v ∈ (closeUpUV Y).piece d s := by
    intro d s v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, a, b, hd, hs, rfl⟩ := hw
      refine Submodule.subset_span ⟨e' p, a, b, ?_, ?_, by simp [L]⟩
      · change 0 + Y.maslov (e p.1.2) - 2 * (a : ℤ) = d
        rw [he.maslov]
        exact hd
      · change uvAlexander S p.1.1 + Y.alexander (e p.1.2) - (a : ℚ) + b = s
        rw [he.alexander]
        exact hs
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul r u _ hu =>
      change L.toLinearMap (r • u) ∈ _
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r hu
  have hp' : ∀ d s, ∀ v ∈ (closeUpUV Y).piece d s, L.symm v ∈ (closeUpUV X).piece d s := by
    intro d s v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, a, b, hd, hs, rfl⟩ := hw
      refine Submodule.subset_span ⟨e'.symm p, a, b, ?_, ?_,
        by simp [L, Finsupp.domLCongr_symm]⟩
      · obtain ⟨p, rfl⟩ := e'.surjective p
        rw [e'.symm_apply_apply, ← hd]
        change _ = 0 + Y.maslov (e p.1.2) - 2 * (a : ℤ)
        rw [he.maslov]
        rfl
      · obtain ⟨p, rfl⟩ := e'.surjective p
        rw [e'.symm_apply_apply, ← hs]
        change _ = uvAlexander S p.1.1 + Y.alexander (e p.1.2) - (a : ℚ) + b
        rw [he.alexander]
        rfl
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
    | smul r u _ hu =>
      change L.symm.toLinearMap (r • u) ∈ _
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r hu
  refine exists_homologyIso_of_homotopyInverse L.toLinearMap L.symm.toLinearMap 0 0 hL
    (fun v => ?_) (fun v => by simp) (fun v => by simp) hp hp'
  apply L.injective
  simp only [LinearEquiv.coe_coe, L.apply_symm_apply]
  rw [← hL, L.apply_symm_apply]

/-- **Equivalent type D structures over the last line close up to complexes with isomorphic
bigraded homology.** -/
theorem exists_homologyIso_closeUp {f : ℕ → ℕ} (hS : S = {1} ∨ S = {2})
    (h : IsEquivalentD f X Y) : HasIsoHomology (closeUpUV X) (closeUpUV Y) := by
  induction h with
  | rel X Y h =>
    exact h.elim (exists_homologyIso_closeUp_of_isEquivalentAlong hS)
      exists_homologyIso_closeUp_of_isRelabelledTo
  | refl X => exact HasIsoHomology.refl _
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

/-- Equivalent products of rows on the last line, over its middle interval, close up to complexes
with isomorphic bigraded homology. -/
theorem PartialProduct.EquivalentAlong.exists_homologyIso {f : ℕ → ℕ} {A B : PartialProduct}
    (h : PartialProduct.EquivalentAlong f A B) (hm : A.points = 2) (hk : A.occupied = 1)
    (hS : A.upward = {1} ∨ A.upward = {2}) (hA : ∀ g, (A.module.left g).1 = {1})
    (hB : ∀ g, (B.module.left g).1 = {1}) :
    HasIsoHomology A.close.1.restrictToSquare.extendScalars
      B.close.1.restrictToSquare.extendScalars := by
  cases h with
  | mk X Y cX cY dX dY h =>
    dsimp only at hm hk hS hA hB
    subst hm hk
    rw [PartialProduct.close_eq hS, PartialProduct.close_eq hS, closeUpUV_eq hS X hA,
      closeUpUV_eq hS Y hB]
    exact exists_homologyIso_closeUp hS h

end BorderedKnot
