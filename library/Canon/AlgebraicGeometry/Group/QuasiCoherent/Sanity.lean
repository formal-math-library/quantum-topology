import Canon.AlgebraicGeometry.Group.QuasiCoherent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe v w u

noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite LaurentPolynomial Functor
open scoped MonObj ComonObj HopfObj TensorProduct Simplicial

namespace AlgebraicGeometry.AffineGroupScheme.Sanity

/-- `O(G_m) = ℚ[T, T⁻¹]`. -/
abbrev Gm : Type := LaurentPolynomial ℚ

/-- `QCoh^* = 𝟭` on `CommAlgCat ℚ`. -/
abbrev Qid : CommAlgCat.{0} ℚ ⥤ CommAlgCat.{0} ℚ := 𝟭 _

/-- `Δ(T) = T ⊗ T` for the co-monoidal structure of `QCoh(G_m)`: comultiplication is `mult^*`.
Catalogue: rt-con-augmented-co-monoidal-structure-qcoh. -/
theorem qcohAug_comul_T :
    (Δ[(qcohAug Gm Qid).right.X]).hom (T 1) = (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) := by
  change (μ[op (CommAlgCat.of ℚ Gm)].unop ≫ 𝟙 _).hom (T 1) = _
  simp [comul_T]

/-- `ε(T) = 1` for `QCoh(G_m)`: the counit is `e^*`, restriction to the unit `1 ∈ G_m`.
Catalogue: rt-con-augmented-co-monoidal-structure-qcoh. -/
theorem qcohAug_counit_T : (ε[(qcohAug Gm Qid).right.X]).hom (T 1) = 1 := by
  change (η[op (CommAlgCat.of ℚ Gm)].unop ≫ 𝟙 _).hom (T 1) = _
  simp [counit_T]

/-- The counit `e^*` composed with the augmentation `p^*` is the identity of `Vect`
(`e : pt → G` is a section of `p : G → pt`), for every `G` and every `QCoh^*`.
Catalogue: rt-con-augmented-co-monoidal-structure-qcoh. -/
theorem qcohAug_coaug_counit {k : Type u} [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] {O : Type w} [Category.{v} O] [MonoidalCategory O] [SymmetricCategory O]
    (Q : CommAlgCat.{u} k ⥤ O) [Q.Monoidal] :
    Comon.coaug (qcohAug A Q) ≫ ε[(qcohAug A Q).right.X] = 𝟙 _ :=
  IsComonHom.hom_counit (qcohAug A Q).hom.hom

/-- The trivial group `G = pt` (`O(G) = ℚ`, `QCoh^* = 𝟭`): the augmentation `p^* : Vect → QCoh(pt)`
is an isomorphism, `QCoh(pt) = Vect`.
Catalogue: rt-con-augmented-co-monoidal-structure-qcoh. -/
theorem qcohAug_trivial_isIso_coaug : IsIso (Comon.coaug (qcohAug ℚ Qid)) :=
  ⟨CommAlgCat.isInitialSelf.to _, CommAlgCat.isInitialSelf.hom_ext _ _,
    CommAlgCat.isInitialSelf.hom_ext _ _⟩

/-- Any term of `QCohHopf Gm Qid` has antipode `inv^*`: `S(T) = T⁻¹`.
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_antipode_T (h : QCohHopf Gm Qid) : h.hopf.antipode.hom (T 1) = T (-1) := by
  rw [h.antipode_eq]
  simp [antipode_T]

/-- Any term of `QCohHopf Gm Qid` multiplies pointwise (`Δ_G^*`; forced here, ⊗ being the
coproduct): `T · T = T²`.
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_mul_T (h : QCohHopf Gm Qid) :
    h.hopf.mul.hom (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) = T 2 := by
  rw [h.mul_eq]
  change Algebra.TensorProduct.lmul' ℚ (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) = T 2
  simp [← T_add]

/-- Any term of `QCohHopf Gm Qid` extends the co-monoidal one: its
comultiplication is `mult^*`, `Δ(T) = T ⊗ T` (not, e.g., `−T ⊗ T` for `x * y = −xy`).
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_comul_T (h : QCohHopf Gm Qid) :
    h.hopf.comul.hom (T 1) = (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) := by
  rw [h.comul_eq]
  change (μ[op (CommAlgCat.of ℚ Gm)].unop ≫ 𝟙 _).hom (T 1) = _
  simp [comul_T]

/-- Any term of `QCohHopf Gm Qid` extends the co-monoidal one: its counit is
`e^*`, `ε(T) = 1` (not, e.g., `−1` for the identity `−1` of `x * y = −xy`).
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_counit_T (h : QCohHopf Gm Qid) : h.hopf.counit.hom (T 1) = 1 := by
  rw [h.counit_eq]
  change (η[op (CommAlgCat.of ℚ Gm)].unop ≫ 𝟙 _).hom (T 1) = _
  simp [counit_T]

/-- The trivial group `G = pt` (`O(G) = ℚ`, `QCoh^* = 𝟭`): any term of `QCohHopf ℚ Qid`
has antipode `𝟙` (`inv = id` on the point).
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_trivial_antipode (h : QCohHopf ℚ Qid) : h.hopf.antipode = 𝟙 _ :=
  h.antipode_eq.trans (CommAlgCat.isInitialSelf.hom_ext _ _)

/-- `Bar₀(QCoh(G)_conv) = QCoh_*(pt)`: with `QCoh_* = 𝟭`, the zeroth level of `B•G_m` is the point,
a terminal affine scheme.
Catalogue: rt-con-bar-conv-qcoh-vect-qcoh-conv-vect. -/
theorem barConv_zero_subsingleton (B : (classifyingPair ℚ Gm).CoBar)
    (Y : (CommAlgCat.{0} ℚ)ᵒᵖ) :
    Subsingleton (Y ⟶ (barConv Gm (𝟭 (CommAlgCat.{0} ℚ)ᵒᵖ) B).obj (op ⦋0⦌)) :=
  ⟨fun _ _ => Quiver.Hom.unop_inj ((cancel_epi (B.iso 0).inv).1
    ((CommAlgCat.isInitialSelf (R := ℚ)).hom_ext _ _))⟩

/-- The middle face `d₁ : B₂G → B₁G` of `Bar•` is multiplication: on functions `T ⊗ 1 ↦ T ⊗ T ⊗ 1`.
Catalogue: rt-con-bar-conv-qcoh-vect-qcoh-conv-vect. -/
theorem barConv_δ_one_T (B : (classifyingPair ℚ Gm).CoBar) :
    ((B.iso 1).inv ≫ ((barConv Gm (𝟭 (CommAlgCat.{0} ℚ)ᵒᵖ) B).δ (n := 1) 1).unop ≫
      (B.iso 2).hom).hom (T 1 ⊗ₜ[ℚ] (1 : ℚ) : Gm ⊗[ℚ] ℚ) =
      (T 1 ⊗ₜ[ℚ] (T 1 ⊗ₜ[ℚ] (1 : ℚ)) : Gm ⊗[ℚ] (Gm ⊗[ℚ] ℚ)) := by
  change ((B.iso 1).inv ≫ B.obj.δ (n := 1) 1 ≫ (B.iso 2).hom).hom (T 1 ⊗ₜ[ℚ] (1 : ℚ)) = _
  rw [B.δ_eq]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (μ[op (CommAlgCat.of ℚ Gm)].unop ▷ (𝟙_ (CommAlgCat.{0} ℚ)) ≫ (α_ (CommAlgCat.of ℚ Gm)
    (CommAlgCat.of ℚ Gm) (𝟙_ (CommAlgCat.{0} ℚ))).hom).hom (T 1 ⊗ₜ[ℚ] (1 : ℚ)) = _
  simp [comul_T, -MonoidalCategory.whiskerRight_id]

/-- `O(G)` as a comodule over itself, the action of `G` on itself by translation.
Catalogue: rt-con-functor-invg. -/
def regular : (qcohAug Gm Qid).right.Comod where
  X := (qcohAug Gm Qid).right.X
  coact := Δ[(qcohAug Gm Qid).right.X]
  coact_counit := ComonObj.counit_comul _
  coact_assoc := ComonObj.comul_assoc _

/-- `inv_G` of the translation action: `T` is not `G_m`-invariant, i.e. `T` is not in the image
of the inclusion `inv_G(O(G_m)) → O(G_m)`.
Catalogue: rt-con-functor-invg. -/
theorem invG_regular_ne_T (x : (invG Gm Qid).obj regular) :
    (invGι Gm Qid regular).hom x ≠ T 1 := by
  suffices H : ∀ y : (equalizer ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷ regular.X)
      regular.coact : CommAlgCat.{0} ℚ), (equalizer.ι
      ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷ regular.X) regular.coact).hom y ≠ T 1
    from H x
  intro y hx'
  have h1 : ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷ regular.X).hom
      ((equalizer.ι ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷ regular.X)
        regular.coact).hom y) =
      regular.coact.hom ((equalizer.ι ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷
        regular.X) regular.coact).hom y) :=
    congrArg (fun φ => CommAlgCat.Hom.hom φ y) (equalizer.condition
      ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷ regular.X) regular.coact)
  have hc : regular.coact.hom (T 1) = (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) := qcohAug_comul_T
  have hl : (λ_ regular.X).inv.hom (T 1) = ((1 : ↑(𝟙_ (CommAlgCat.{0} ℚ))) ⊗ₜ[ℚ] (T 1 : Gm) :
      ↑(𝟙_ (CommAlgCat.{0} ℚ)) ⊗[ℚ] Gm) := rfl
  have he : (Comon.coaug (qcohAug Gm Qid)).hom 1 = 1 := map_one _
  have hL : ((λ_ regular.X).inv ≫ Comon.coaug (qcohAug Gm Qid) ▷ regular.X).hom (T 1) =
      ((1 : Gm) ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) := by
    change (Comon.coaug (qcohAug Gm Qid) ▷ regular.X).hom ((λ_ regular.X).inv.hom (T 1)) = _
    rw [hl]
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by rw [he]; rfl)
  rw [hx', hL, hc] at h1
  have h2 := congrArg (fun p => (Algebra.TensorProduct.lmul' ℚ (S := Gm) p).coeff 1) h1
  simp [← T_add] at h2

/-- `inv_G` of a trivial comodule is everything: `inv_G(X) → X` is an isomorphism.
Catalogue: rt-con-functor-invg. -/
theorem invG_trivial_isIso {O : Type} [Category.{0} O] [MonoidalCategory O] [SymmetricCategory O]
    [HasEqualizers O] (Q : CommAlgCat.{0} ℚ ⥤ O) [Q.Monoidal] (X : O) :
    IsIso (invGι Gm Q (Comon.Comod.trivialAug (qcohAug Gm Q) X)) :=
  equalizer.ι_of_eq rfl

/-- `(μ ⊗ μ) ∘ tensorμ` on `(O(G) ⊗ O(G)) ⊗ (O(G) ⊗ O(G))` is the product of
`O(G) ⊗ O(G)`, for `μ = lmul'` the pointwise product. -/
theorem tensorμ_lmul'_apply (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] (u v : A ⊗[k] A) :
    (tensorμ (CommAlgCat.of k A) (CommAlgCat.of k A) (CommAlgCat.of k A) (CommAlgCat.of k A) ≫
      (CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k (S := A)) ⊗ₘ
        CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k (S := A)))).hom (u ⊗ₜ v) = u * v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, _root_.map_add, hx, hy, add_mul]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, _root_.map_add, hx, hy, mul_add]
    | tmul c d => simp [tensorμ]

/-- The pointwise product `Δ_G^* = lmul' : O(G) ⊗ O(G) → O(G)`. -/
abbrev lmulHom (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] :
    CommAlgCat.of k A ⊗ CommAlgCat.of k A ⟶ CommAlgCat.of k A :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k (S := A))

/-- The Hopf object `O(G)` of `(CommAlgCat k, ⊗)` of a commutative Hopf algebra: pointwise
product `lmul'`, unit `k → O(G)`, comultiplication `mult^*`, counit `e^*`, antipode `inv^*`. -/
abbrev hopfObjOf (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A] :
    HopfObj (CommAlgCat.of k A) where
  one := CommAlgCat.ofHom (Algebra.ofId k A)
  mul := lmulHom k A
  one_mul := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro (a : k) (b : A)
    change algebraMap k A a * b = Algebra.TensorProduct.lid k A (a ⊗ₜ b)
    simp [Algebra.smul_def]
  mul_one := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro (a : A) (b : k)
    change a * algebraMap k A b = Algebra.TensorProduct.rid k k A (a ⊗ₜ b)
    simp [Algebra.smul_def, mul_comm]
  mul_assoc := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro ab c
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_assoc]
    | add x y hx hy => simp only [TensorProduct.add_tmul, _root_.map_add, hx, hy]
  toComonObj := Comon.MonOpOpToComonObjComon (Mon.mk (op (CommAlgCat.of k A)))
  mul_comul := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro a b
    change Bialgebra.comulAlgHom k A (a * b) =
      (tensorμ _ _ _ _ ≫ (lmulHom k A ⊗ₘ lmulHom k A)).hom
        (Bialgebra.comulAlgHom k A a ⊗ₜ Bialgebra.comulAlgHom k A b)
    rw [tensorμ_lmul'_apply, map_mul]
  one_comul := (CommAlgCat.isInitialSelf (R := k)).hom_ext _ _
  mul_counit := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro a b
    change Bialgebra.counitAlgHom k A (a * b) =
      Algebra.TensorProduct.lid k k
        (Bialgebra.counitAlgHom k A a ⊗ₜ Bialgebra.counitAlgHom k A b)
    simp
  one_counit := (CommAlgCat.isInitialSelf (R := k)).hom_ext _ _
  antipode := CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k A)
  antipode_left := by
    ext : 1; ext x
    change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (HopfAlgebra.antipodeAlgHom k A) (AlgHom.id k A) (Bialgebra.comulAlgHom k A x)) =
      Algebra.ofId k A (Bialgebra.counitAlgHom k A x)
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) x
    rw [← Algebra.TensorProduct.lmul'_toLinearMap] at h
    exact h
  antipode_right := by
    ext : 1; ext x
    change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (AlgHom.id k A) (HopfAlgebra.antipodeAlgHom k A) (Bialgebra.comulAlgHom k A x)) =
      Algebra.ofId k A (Bialgebra.counitAlgHom k A x)
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x
    rw [← Algebra.TensorProduct.lmul'_toLinearMap] at h
    exact h

/-- Any commutative Hopf algebra `O(G)` makes `QCoh(G)` (`QCoh^* = 𝟭`) a commutative Hopf object
with antipode `inv^*`.
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_id_nonempty (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] : Nonempty (QCohHopf A (𝟭 (CommAlgCat.{u} k))) :=
  letI : HopfObj ((𝟭 (CommAlgCat.{u} k)).obj (CommAlgCat.of k A)) := hopfObjOf k A
  ⟨{ mul_eq := (Category.id_comp _).symm
     one_eq := (Category.id_comp _).symm
     comul_eq := (Category.comp_id _).symm
     counit_eq := (Category.comp_id _).symm
     antipode_eq := rfl
     comm := ⟨by
       ext : 1; apply Algebra.TensorProduct.ext'; intro a b
       exact mul_comm b a⟩ }⟩

/-- `QCoh(G_m)` (`QCoh^* = 𝟭`) carries a commutative Hopf structure with antipode `inv^*`. Fails if
the pinned antipode is not an antipode of `(lmul', mult^*)`, e.g. the identity (then `T · T = 1`).
Catalogue: rt-con-commutative-hopf-algebra-structure-qcoh. -/
theorem qcohHopf_gm_nonempty :
    Nonempty (QCohHopf (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))) :=
  qcohHopf_id_nonempty ℚ (LaurentPolynomial ℚ)

/-- `QCoh(μ₂)`, `O(μ₂) = ℚ[ℤ/2]`, is two-dimensional: the co-monoidal structure sits on `O(G)`,
not on `O(G × G)` (dimension 4) or `O(pt)` (dimension 1).
Catalogue: rt-con-augmented-co-monoidal-structure-qcoh. -/
theorem qcohAug_finrank_mu2 : Module.finrank ℚ
    ((qcohAug (AddMonoidAlgebra ℚ (ZMod 2)) (𝟭 (CommAlgCat.{0} ℚ))).right.X) = 2 := by
  change Module.finrank ℚ (AddMonoidAlgebra ℚ (ZMod 2)) = 2
  rw [Module.finrank_eq_card_basis (AddMonoidAlgebra.basis (ZMod 2) ℚ)]
  rfl

/-- The comodule of the pair `(O(G_m), k)` whose co-Bar object is `O(B•G)` is `k`, initial in
`CommAlgCat ℚ`: not the regular comodule `O(G)` (whose co-Bar object is `O(E•G)`).
Catalogue: rt-con-bar-conv-qcoh-vect-qcoh-conv-vect. -/
theorem classifyingPair_comod_initial (Y : CommAlgCat.{0} ℚ) :
    Subsingleton ((classifyingPair ℚ (LaurentPolynomial ℚ)).M.X ⟶ Y) :=
  ⟨fun f g => (CommAlgCat.isInitialSelf (R := ℚ)).hom_ext f g⟩

/-- `invG_regular_ne_T` with the translation comodule `O(G_m)` written out: `T` is not
`G_m`-invariant. Fails if `inv_G` drops the trivial coface `d⁰` (then `inv_G(D) = D`).
Catalogue: rt-con-functor-invg. -/
theorem invG_translation_ne_T (x : (invG (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))).obj
      { X := (qcohAug (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))).right.X
        coact := Δ[(qcohAug (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))).right.X]
        coact_counit := ComonObj.counit_comul _
        coact_assoc := ComonObj.comul_assoc _ }) :
    (invGι (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))
      { X := (qcohAug (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))).right.X
        coact := Δ[(qcohAug (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ))).right.X]
        coact_counit := ComonObj.counit_comul _
        coact_assoc := ComonObj.comul_assoc _ }).hom x ≠ T 1 :=
  invG_regular_ne_T x

/-- The pointwise product `lmul'` of a commutative Hopf algebra `O(G)`, as the
multiplication of the Hopf object `hopfObjOf k A` of `(CommAlgCat k, ⊗)`, is commutative. -/
theorem isCommMonObj (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A] :
    letI : HopfObj (CommAlgCat.of k A) := hopfObjOf k A
    IsCommMonObj (CommAlgCat.of k A) :=
  letI : HopfObj (CommAlgCat.of k A) := hopfObjOf k A
  ⟨by
    ext : 1; apply Algebra.TensorProduct.ext'; intro a b
    exact mul_comm b a⟩

/-- The commutative Hopf algebra `QCoh(G)` for `QCoh^* = 𝟭 (CommAlgCat k)` (`QCoh(Spec R)` read
off on its ring of functions): any commutative Hopf algebra `O(G)`, with pointwise product
`lmul'`, unit `k → O(G)`, comultiplication `mult^*`, counit `e^*` and antipode `inv^*`. -/
def qcohHopfId (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A] :
    QCohHopf A (𝟭 (CommAlgCat.{u} k)) where
  hopf := hopfObjOf k A
  mul_eq := (Category.id_comp _).symm
  one_eq := (Category.id_comp _).symm
  comul_eq := (Category.comp_id _).symm
  counit_eq := (Category.comp_id _).symm
  antipode_eq := rfl
  comm := isCommMonObj k A

/-- The degenerate term: the trivial group `G = pt`, `O(pt) = ℚ`, `QCoh(pt) = Vect`; here every
structure map is forced and the antipode `inv^*` is the identity. -/
def qcohHopfPt : QCohHopf ℚ Qid :=
  qcohHopfId ℚ ℚ

/-- `QCoh(G_m)` as a commutative Hopf algebra, in the shadow `QCoh^* = 𝟭`. The source names no
specific group here and gives no example, so `G = G_m` is an illustrative choice.
Statement instantiated: Gaitsgory, *Sheaves of categories and the notion of 1-affineness*,
§10.1.4, unnumbered, p. 62, which equips `QCoh(G)` with a commutative Hopf algebra structure.
The term: `G = G_m`, `O(G_m) = ℚ[T, T⁻¹]` (Mathlib's Laurent polynomials with their Hopf
algebra structure), `QCoh^* = 𝟭 (CommAlgCat ℚ)`; the product is pointwise, `T · T = T²`, and on
the generator `Δ(T) = T ⊗ T`, `ε(T) = 1`, `S(T) = T⁻¹`.
Collapsed here: the target `CommAlgCat ℚ` is cocartesian (`⊗` is the coproduct) and `Q = 𝟭`, so
the comparison maps of `Q` are identities and `mul_eq`, `one_eq`, `comm` and the bimonoid laws
are forced (they cannot fail here); only `comul_eq`, `counit_eq` and the antipode laws are
tested. `antipode_eq` is redundant everywhere (antipodes are unique; argued informally, not
checked in Lean). -/
def qcohHopfGm : QCohHopf Gm Qid :=
  qcohHopfId ℚ Gm

/-- Read-off (the four `∀ h` statements above, instantiated: true of any term of `QCohHopf Gm Qid`;
the product line is forced) of `qcohHopfGm` on the generator `T` of `O(G_m)`: the product is
pointwise
(`T · T = T²`), `Δ(T) = T ⊗ T`, `ε(T) = 1` and `S(T) = T⁻¹`. -/
theorem qcohHopfGm_on_T :
    qcohHopfGm.hopf.mul.hom (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) = T 2 ∧
      qcohHopfGm.hopf.comul.hom (T 1) = (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm) ∧
      qcohHopfGm.hopf.counit.hom (T 1) = 1 ∧
      qcohHopfGm.hopf.antipode.hom (T 1) = T (-1) :=
  ⟨qcohHopf_mul_T _, qcohHopf_comul_T _, qcohHopf_counit_T _, qcohHopf_antipode_T _⟩

/-- The fields `comul_eq`, `counit_eq`, `comm` read at `qcohHopfGm` (true of every
`h : QCohHopf A Q`; not a first theorem): the Hopf structure extends the augmented
co-monoidal structure `qcohAug` of `QCoh(G_m)` (same comultiplication `mult^*`, same counit
`e^*`), and its pointwise multiplication is commutative (`μ ∘ β = μ`). -/
theorem qcohHopfGm_extends_qcohAug :
    qcohHopfGm.hopf.comul = Δ[(qcohAug Gm Qid).right.X] ∧
      qcohHopfGm.hopf.counit = ε[(qcohAug Gm Qid).right.X] ∧
      (β_ _ _).hom ≫ qcohHopfGm.hopf.mul = qcohHopfGm.hopf.mul :=
  ⟨qcohHopfGm.comul_eq, qcohHopfGm.counit_eq, qcohHopfGm.comm.mul_comm⟩

/-- Separation from the degenerate term `qcohHopfPt` (through `antipode_eq`; says nothing of
the product pin): on `QCoh(pt)` the antipode is the identity, on `QCoh(G_m)` it is not
(`S(T) = T⁻¹ ≠ T`); so the trivial group fails this clause; it tests the group, not
`QCoh^*`. -/
theorem qcohHopfGm_antipode_ne_id :
    qcohHopfPt.hopf.antipode = 𝟙 _ ∧ qcohHopfGm.hopf.antipode ≠ 𝟙 _ := by
  refine ⟨qcohHopf_trivial_antipode _, fun h => ?_⟩
  have h1 := congrArg (fun f => f.hom (T 1)) h
  simp only [qcohHopfGm_on_T.2.2.2] at h1
  change T (-1) = T 1 at h1
  have h2 := congrArg (fun p : Gm => p.coeff 1) h1
  simp at h2

/-- `Δ` is multiplicative), at `T`:
`Δ(T · T) = T² ⊗ T²` for `qcohHopfGm`. It is still an axiom of `HopfObj` (the bimonoid law
`mul_comul`) evaluated, and at this cocartesian target it is forced. -/
theorem qcohHopfGm_comul_mul_T :
    qcohHopfGm.hopf.comul.hom (qcohHopfGm.hopf.mul.hom (T 1 ⊗ₜ[ℚ] T 1 : Gm ⊗[ℚ] Gm)) =
      (T 2 ⊗ₜ[ℚ] T 2 : Gm ⊗[ℚ] Gm) := by
  rw [qcohHopfGm_on_T.1, qcohHopfGm.comul_eq]
  change (μ[op (CommAlgCat.of ℚ Gm)].unop ≫ 𝟙 _).hom (T 2) = _
  simp [comul_T]

end AlgebraicGeometry.AffineGroupScheme.Sanity
