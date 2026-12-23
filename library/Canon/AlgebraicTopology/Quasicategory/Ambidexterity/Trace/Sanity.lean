import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Trace
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Semiadditive.Sanity
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.TraceInvariance
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.TraceValues

universe u

open CategoryTheory Bicategory Limits Simplicial

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`. -/
local instance homCategoryQCatTraceSanity (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

namespace TraceSanity

open SemiadditiveSanity

section Bicat

variable {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- For `A : l ⊣ r` and `E : r ⊣ l` with `E.counit` invertible and `A.counit` inverse
to `E.unit`, the composite adjunction has `unit ≫ counit = 𝟙`. -/
theorem bicat_comp_unit_comp_counit (A : Bicategory.Adjunction l r)
    (E : Bicategory.Adjunction r l) [IsIso E.counit] (h₁ : A.counit ≫ E.unit = 𝟙 _)
    (h₂ : E.unit ≫ A.counit = 𝟙 _) : (A.comp E).unit ≫ (A.comp E).counit = 𝟙 _ := by
  calc (A.comp E).unit ≫ (A.comp E).counit =
        A.unit ⊗≫ l ◁ (E.unit ≫ A.counit) ▷ r ⊗≫ E.counit := by
        simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
          Bicategory.Adjunction.compCounit]
        bicategory
    _ = A.unit ≫ E.counit := by rw [h₂]; bicategory
    _ = 𝟙 _ := bicat_unit_comp_counit A E h₁

variable {m : a ⟶ a} {k : b ⟶ b}

/-- The composite `id ≃ [*] ⟶ [X] ⟶ id` of Notation 5.1.17 applied to the composite of
Notation 5.1.11 is the identity when `φ ≫ μ = 𝟙`. -/
theorem bicat_evalAt_traceAt (l : a ⟶ b) (r : b ⟶ a) (φ : k ⟶ 𝟙 b) (μ : 𝟙 b ⟶ k)
    (h : φ ≫ μ = 𝟙 k) (K : m ≅ l ≫ k ≫ r) (U : m ≅ 𝟙 a) :
    U.inv ≫ (K.hom ≫ l ◁ (φ ▷ r ≫ (λ_ r).hom)) ≫ (l ◁ ((λ_ r).inv ≫ μ ▷ r) ≫ K.inv ≫ U.hom) =
      𝟙 _ := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight, h]
  simp

/-- The composite of Notation 5.1.11 followed by `id ≃ [*] ⟶ [X]` is the identity when
`μ ≫ φ = 𝟙`. -/
theorem bicat_traceAt_comp (l : a ⟶ b) (r : b ⟶ a) (φ : k ⟶ 𝟙 b) (μ : 𝟙 b ⟶ k)
    (h : μ ≫ φ = 𝟙 _) (K : m ≅ l ≫ k ≫ r) (U : m ≅ 𝟙 a) :
    (l ◁ ((λ_ r).inv ≫ μ ▷ r) ≫ K.inv ≫ U.hom) ≫ U.inv ≫ K.hom ≫ l ◁ (φ ▷ r ≫ (λ_ r).hom) =
      𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, h]
  simp

/-- `K.hom ≫ l ◁ (φ ▷ r ≫ λ)` is invertible when `φ` is. -/
theorem bicat_isIso_relTensorMap (l : a ⟶ b) (r : b ⟶ a) (φ : k ⟶ 𝟙 b) [IsIso φ]
    (K : m ≅ l ≫ k ≫ r) : IsIso (K.hom ≫ l ◁ (φ ▷ r ≫ (λ_ r).hom)) :=
  inferInstance

end Bicat

section Generic

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

/-- Characterisation (Proposition 5.1.8, easy direction): if `ν_f` is the counit of an
adjunction `A : f^* ⊣ f_!`, then `TrFm_f` is the counit of the composite adjunction
`[X/Y] = f^* ≫ f_! ⊣ f^* ≫ f_!` (of `A` and `f_! ⊣ f^*`). -/
theorem traceForm_eq_comp_counit (D : BaseChangeData q) {x y : X _⦋0⦌} {f : Edge x y}
    {hf : D.IsWeaklyAmbidextrous f} (A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push)
    (hA : A.counit = D.nu f hf) : D.traceForm f hf = (A.comp (D.adj f).adj).counit := by
  rw [BaseChangeData.traceForm, ← hA]
  exact (ComplementaryLemmas.comp_counit_eq_pairing (D.adj f).adj A).symm

/-- Characterisation (Proposition 5.1.8): `ν_f` is the counit of an adjunction `f^* ⊣ f_!` if and
only if the trace form `TrFm_f` exhibits `[X/Y]` as its own dual. -/
theorem exists_adjunction_relTensor_iff (D : BaseChangeData q) {x y : X _⦋0⦌} {f : Edge x y}
    (hf : D.IsWeaklyAmbidextrous f) :
    (∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push, A.counit = D.nu f hf) ↔
      ∃ E : Bicategory.Adjunction (D.relTensor f) (D.relTensor f), E.counit = D.traceForm f hf :=
  ComplementaryLemmas.exists_adjunction_nu_iff D hf

/-- Independence: the trace form is the same for all kernel pairs with diagonals. -/
theorem traceForm_kernelPair [Quasicategory X] (D : BaseChangeData q)
    (κ : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), KernelPair f) {x y : X _⦋0⦌} {f : Edge x y}
    (hf : D.IsWeaklyAmbidextrous f)
    (hf' : ({ D with kernelPair := κ } : BaseChangeData q).IsWeaklyAmbidextrous f) :
    ({ D with kernelPair := κ } : BaseChangeData q).traceForm f hf' = D.traceForm f hf :=
  ComplementaryLemmas.traceForm_withKernelPair D κ hf hf'

/-- Independence: two base-change data `D` and `D'` of `q`, with any adjunctions `f_! ⊣ f^*` and any
kernel pairs, have the same trace form: an isomorphism `E` between their functors `[X/Y]` that
respects the counits `[X/Y] ⟶ id` carries one trace form to the other. No sign or scalar is free. -/
theorem exists_iso_traceForm [Quasicategory X] (D D' : BaseChangeData q) {x y : X _⦋0⦌}
    {f : Edge x y} (hf : D.IsWeaklyAmbidextrous f) (hf' : D'.IsWeaklyAmbidextrous f) :
    ∃ E : (D.adj f).pull ≫ (D.adj f).push ≅ (D'.adj f).pull ≫ (D'.adj f).push,
      E.hom ≫ (D'.adj f).adj.counit = (D.adj f).adj.counit ∧
        E.hom ▷ _ ≫ _ ◁ E.hom ≫ D'.traceForm f hf' = D.traceForm f hf :=
  ⟨ComplementaryLemmas.choiceTensor D D' f,
    (Category.assoc _ _ _).trans (ComplementaryLemmas.choice_counit D D' f),
    ComplementaryLemmas.choice_traceForm D D' hf hf'⟩

/-- Independence: such an isomorphism `E` also carries the trace `Tr_e : [X] ⟶ id` at a basepoint
`e` for `D'` to that for `D`. -/
theorem exists_iso_traceAt (D D' : BaseChange q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) (he' : D'.IsAmbidextrous e) :
    ∃ E : (D.adj f).pull ≫ (D.adj f).push ≅ (D'.adj f).pull ≫ (D'.adj f).push,
      E.hom ≫ (D'.adj f).adj.counit = (D.adj f).adj.counit ∧
        E.hom ≫ D'.traceAt τ he' = D.traceAt τ he :=
  have := D.quasicategory
  ⟨ComplementaryLemmas.choiceTensor D.toBaseChangeData D'.toBaseChangeData f,
    (Category.assoc _ _ _).trans (ComplementaryLemmas.choice_counit _ _ f),
    ComplementaryLemmas.choice_traceAt D D' τ he he'⟩

/-- The value `TrFm_f(i, j)` of the trace form at two sections `i` and `j` of `f`, on an object `c`:
the composite `c ≅ [*] [*] c ⟶ [X/Y] [X/Y] c ⟶ c` of `α_i`, `α_j` and `TrFm_f`. -/
theorem sectionPairing_eq (D : BaseChangeData q) {x y : X _⦋0⦌} {f : Edge x y}
    (hf : D.IsWeaklyAmbidextrous f) {i j : Edge y x} (σ : Edge.CompStruct i f (.id y))
    (τ : Edge.CompStruct j f (.id y)) {T : QCat.{u}} (c : T ⟶ fiberQCat q y) :
    ComplementaryLemmas.sectionPairing D hf σ τ c = (ρ_ c).inv ≫ c ◁ ((λ_ _).inv ≫
      ((D.relTensorIdIso y).inv ≫ D.relTensorMap σ) ▷ 𝟙 _ ≫
        _ ◁ ((D.relTensorIdIso y).inv ≫ D.relTensorMap τ) ≫ D.traceForm f hf) ≫ (ρ_ c).hom :=
  rfl

/-- Value: if `f : X ⟶ Y` is `0`-truncated (the diagonal of its diagonal is an equivalence), a
section `i` of `f` has length one for the trace form, `TrFm_f(i, i) = id`. -/
theorem traceForm_section_self [Quasicategory X] (D : BaseChangeData q) {x y : X _⦋0⦌}
    {f : Edge x y} (hf : D.IsWeaklyAmbidextrous f)
    (h₀ : Nonempty (Edge.InvStruct (D.kernelPair (D.kernelPair f).diag).diag)) {i : Edge y x}
    (σ : Edge.CompStruct i f (.id y)) {T : QCat.{u}} (c : T ⟶ fiberQCat q y) :
    ComplementaryLemmas.sectionPairing D hf σ σ c = 𝟙 c :=
  ComplementaryLemmas.sectionPairing_self D hf h₀ σ c

/-- Value: two sections `i` and `j` of `f : X ⟶ Y` whose pullback `o` has a trivial fibre (such as
two points of a set) are orthogonal for the trace form, `TrFm_f(i, j) = 0`. So the trace form of a
finite set has the unit matrix. -/
theorem traceForm_section_eq_zero (D : BaseChangeData q) {x y : X _⦋0⦌} {f : Edge x y}
    (hf : D.IsWeaklyAmbidextrous f) {i j : Edge y x} (σ : Edge.CompStruct i f (.id y))
    (τ : Edge.CompStruct j f (.id y)) {o : X _⦋0⦌} {a b : Edge o y} {h : Edge o x}
    {τ₁ : Edge.CompStruct b j h} {τ₂ : Edge.CompStruct a i h} (hp : IsPullbackSquare τ₁ τ₂)
    {T : QCat.{u}} [Preadditive (T ⟶ fiberQCat q y)]
    (ho : ∀ e e' : T ⟶ fiberQCat q o, Subsingleton (e ⟶ e')) (c : T ⟶ fiberQCat q y) :
    ComplementaryLemmas.sectionPairing D hf σ τ c = 0 :=
  ComplementaryLemmas.sectionPairing_eq_zero D hf σ τ hp ho c

/-- The value `Tr_e(e')` of the trace at `e` at another basepoint `e'`, on an object `c`: the
composite `c ≅ [*] c ⟶ [X] c ⟶ c` of `α_{e'}` and `Tr_e`. -/
theorem traceAtSection_eq (D : BaseChange q) {x y : X _⦋0⦌} {e e' : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) (τ' : Edge.CompStruct e' f (.id y))
    {T : QCat.{u}} (c : T ⟶ fiberQCat q y) : ComplementaryLemmas.traceAtSection τ he τ' c =
      (ρ_ c).inv ≫ c ◁ D.evalAt (D.traceAt τ he) τ' ≫ (ρ_ c).hom :=
  rfl

/-- Value: `Tr_e(e) = id` for a basepoint `e : * ⟶ X` that is a monomorphism, such as a point of a
set. -/
theorem traceAt_self (D : BaseChange q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e)
    (h₀ : Nonempty (Edge.InvStruct (D.kernelPair e).diag)) {T : QCat.{u}}
    (c : T ⟶ fiberQCat q y) : ComplementaryLemmas.traceAtSection τ he τ c = 𝟙 c :=
  ComplementaryLemmas.traceAtSection_self τ he h₀ c

/-- Value: `Tr_e(e') = 0` for two basepoints `e` and `e'` whose pullback `o` has a trivial fibre,
such as two points of a set. So `Tr_e` is the coordinate function of `e`. -/
theorem traceAt_eq_zero (D : BaseChange q) {x y : X _⦋0⦌} {e e' : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) (τ' : Edge.CompStruct e' f (.id y))
    {o : X _⦋0⦌} {a b : Edge o y} {h : Edge o x} {τ₁ : Edge.CompStruct b e h}
    {τ₂ : Edge.CompStruct a e' h} (hp : IsPullbackSquare τ₁ τ₂) {T : QCat.{u}}
    [Preadditive (T ⟶ fiberQCat q y)] (ho : ∀ w w' : T ⟶ fiberQCat q o, Subsingleton (w ⟶ w'))
    (c : T ⟶ fiberQCat q y) : ComplementaryLemmas.traceAtSection τ he τ' c = 0 :=
  ComplementaryLemmas.traceAtSection_eq_zero τ he τ' hp ho c

/-- Characterisation (Remark 5.1.12): the composite `[X] ⟶ id ≃ f_! e_! e^* f^* ⟶ [X]` of `Tr_e` and
`φ_e` is the composite `[X] = f_! f^* ⟶ f_! f^* f_! f^* ⟶ f_! f^*` of the unit `ψ_f` and `Tr_e`. -/
theorem traceAt_comp_relTensorMap (D : BaseChange q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) :
    D.traceAt τ he ≫ (D.relTensorIdIso y).inv ≫ D.relTensorMap τ =
      (D.adj f).pull ◁ ((λ_ _).inv ≫ (D.adj f).adj.unit ▷ (D.adj f).push ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ ((D.adj f).pull ≫ (D.adj f).push) ◁ D.traceAt τ he ≫ (ρ_ _).hom :=
  (ComplementaryLemmas.unit_comp_traceAt τ he).symm

/-- Value: the counit `φ_f : [X/Y] ⟶ id` is the identity at every basepoint, `φ_f(e) = id`. -/
theorem evalAt_counit (D : BaseChangeData q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) : D.evalAt (D.adj f).adj.counit τ = 𝟙 _ :=
  ComplementaryLemmas.evalAt_counit D τ

/-- Degenerate case: over an equivalence `f : X ≃ Y`, the counit `φ_f : [X/Y] ⟶ id` is
invertible. -/
theorem isIso_counit_relTensor (D : BaseChangeData q) {x y : X _⦋0⦌} (f : Edge x y)
    (hI : Nonempty (Edge.InvStruct f)) :
    ∀ φ : D.relTensor f ⟶ 𝟙 _, φ = (D.adj f).adj.counit → IsIso φ := by
  rintro φ rfl
  exact D.isIso_counit f hI

/-- Degenerate case: if `g : Y ⟶ X` is an equivalence, `α_g : [Y] ⟶ [X]` is invertible. -/
theorem isIso_relTensorMap (D : BaseChangeData q) {x' x y : X _⦋0⦌} {g : Edge x' x}
    {f : Edge x y} {h : Edge x' y} (τ : Edge.CompStruct g f h)
    (hg : Nonempty (Edge.InvStruct g)) : IsIso (D.relTensorMap τ) :=
  have := D.isIso_counit g hg
  bicat_isIso_relTensorMap (D.adj f).pull (D.adj f).push (D.adj g).adj.counit
    (D.relTensorCompIso τ)

/-- Characterisation: evaluation at a basepoint is postcomposition,
`(β ≫ γ)(e) = β(e) ≫ γ` for `γ : id ⟶ id`. -/
theorem evalAt_comp (D : BaseChangeData q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (β : (D.adj f).pull ≫ (D.adj f).push ⟶ 𝟙 _) (γ : 𝟙 (fiberQCat q y) ⟶ 𝟙 _)
    (τ : Edge.CompStruct e f (.id y)) : D.evalAt (β ≫ γ) τ = D.evalAt β τ ≫ γ := by
  simp only [BaseChangeData.evalAt, Category.assoc]

/-- For an equivalence `e`, `μ_e` is the inverse of the counit `φ_e` (`n = -2`). -/
theorem mu_eq_inv_counit (D : BaseChange q) {x y : X _⦋0⦌} (e : Edge x y)
    (he : D.IsAmbidextrous e) (hI : Nonempty (Edge.InvStruct e))
    [IsIso (D.adj e).adj.counit] : D.mu e he = inv (D.adj e).adj.counit := by
  have h0 : D.unitAux 0 e = some (inv (D.adj e).adj.counit) := by
    simp only [BaseChangeData.unitAux, dif_pos hI]
  have key : ∀ (k : ℕ) (hk : (D.unitAux k e).isSome), k = 0 →
      (D.unitAux k e).get hk = inv (D.adj e).adj.counit := by
    rintro k hk rfl
    exact Option.get_of_eq_some hk h0
  unfold BaseChange.mu
  exact key _ _ ((Nat.find_eq_zero _).2 (by rw [h0]; rfl))

/-- Degenerate case (contractible `X`): if the basepoint `e` is an equivalence, then
`Tr_e(e) = id`. -/
theorem evalAt_traceAt_of_equiv (D : BaseChange q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e)
    (hI : Nonempty (Edge.InvStruct e)) : D.evalAt (D.traceAt τ he) τ = 𝟙 _ := by
  have := D.isIso_counit e hI
  exact bicat_evalAt_traceAt (D.adj f).pull (D.adj f).push (D.adj e).adj.counit (D.mu e he)
    (by rw [mu_eq_inv_counit D e he hI]; exact IsIso.hom_inv_id _) (D.relTensorCompIso τ)
    (D.relTensorIdIso y)

/-- Degenerate case (contractible `X`): if the basepoint `e` is an equivalence, `Tr_e` is a left
inverse of `id ≃ [*] ⟶ [X]` (`α_e`); so `Tr_e` is its inverse. -/
theorem traceAt_comp_of_equiv (D : BaseChange q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e)
    (hI : Nonempty (Edge.InvStruct e)) :
    D.traceAt τ he ≫ (D.relTensorIdIso y).inv ≫ D.relTensorMap τ = 𝟙 _ := by
  have := D.isIso_counit e hI
  exact bicat_traceAt_comp (D.adj f).pull (D.adj f).push (D.adj e).adj.counit (D.mu e he)
    (by rw [mu_eq_inv_counit D e he hI]; exact IsIso.inv_hom_id _) (D.relTensorCompIso τ)
    (D.relTensorIdIso y)

end Generic

section Space

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q] (D : BaseChange q)
  {X : SSet.{u}} {t : kanComplexNerve.{u} _⦋0⦌} (p : SpaceProjection X t)

/-- Characterisation (Proposition 5.1.8, easy direction): for a `C`-ambidextrous Kan complex
`X`, `[X]` is left adjoint to itself with counit `TrFm_X`. -/
theorem exists_adjunction_tensor (hX : IsAmbidextrousSpace D X) :
    ∃ E : Bicategory.Adjunction (p.tensor D) (p.tensor D), E.counit = p.traceForm D hX.choose := by
  obtain ⟨A, hA⟩ := hX.choose_spec ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge
  exact ⟨A.comp (D.adj p.edge).adj, (traceForm_eq_comp_counit D.toBaseChangeData A hA).symm⟩

/-- Characterisation: `dim(X) = c ≫ TrFm_X` for every adjunction `[X] ⊣ [X]` with counit
`TrFm_X`; the dimension does not depend on the coevaluation. -/
theorem eulerChar_eq_unit_comp_counit (hX : IsAmbidextrousSpace D X)
    (E : Bicategory.Adjunction (p.tensor D) (p.tensor D))
    (hE : E.counit = p.traceForm D hX.choose) : p.eulerChar D hX = E.unit ≫ E.counit := by
  have hA := (hX.choose_spec ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge).choose_spec
  have hU := ComplementaryLemmas.unit_eq_of_counit_eq (A' := E)
    ((traceForm_eq_comp_counit D.toBaseChangeData _ hA).symm.trans hE.symm)
  unfold SpaceProjection.eulerChar
  rw [hU, hE]
  rfl

/-- Independence: the Euler characteristic is the same for all base-change data of `q`. -/
theorem eulerChar_eq (D' : BaseChange q) (hX : IsAmbidextrousSpace D X)
    (hX' : IsAmbidextrousSpace D' X) : p.eulerChar D hX = p.eulerChar D' hX' :=
  ComplementaryLemmas.choice_eulerChar D D' p hX hX'

/-- Degenerate case: the Euler characteristic of the point is the identity, `dim(*) = id_C`. -/
theorem eulerChar_point (p : SpaceProjection (Δ[0] : SSet.{u}) t)
    (hX : IsAmbidextrousSpace D (Δ[0] : SSet.{u})) : p.eulerChar D hX = 𝟙 _ := by
  have hs : IsTerminal (kanComplexNerveObj p.src) := stdSimplex.isTerminalObj₀.ofIso p.iso.symm
  have hI := nonempty_invStruct_of_isTerminal hs p.isTerminal p.edge
  have := D.isIso_counit p.edge hI
  have hw := hX.choose.2 ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge
  obtain ⟨A, hA⟩ := hX.choose_spec ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge
  rw [eulerChar_eq_unit_comp_counit D p hX (A.comp (D.adj p.edge).adj)
    (traceForm_eq_comp_counit D.toBaseChangeData A hA).symm]
  exact bicat_comp_unit_comp_counit A (D.adj p.edge).adj
    (by rw [hA]; exact (D.nu_comp_unit_of_invStruct _ hI.some hw).1)
    (by rw [hA]; exact (D.nu_comp_unit_of_invStruct _ hI.some hw).2)

end Space

section Witness

open SpaceSanity ExactFunctorSanity

/-- The point `Δ[0]` as a Kan complex, the vertex `*` of `S`. -/
noncomputable abbrev pointKan : KanComplexCat.{u} :=
  ⟨Δ[0], kanComplex_of_isTerminal stdSimplex.isTerminalObj₀⟩

/-- The projection `S⁰ ⟶ *` of the discrete two-point Kan complex, a 1-simplex of `S`. -/
noncomputable def discreteTwoProjectionEdge : kanComplexNerve.{u} _⦋1⦌ :=
  projectionEdge ⟨discreteTwo, kanComplex_discreteOf _⟩ pointKan stdSimplex.isTerminalObj₀

/-- Example: the projection `f : S⁰ ⟶ *` of the discrete two-point Kan complex `S⁰` (a finite
`0`-type, Notation 5.1.9 with `X = S⁰`), an edge of `S` from `S⁰` to the terminal Kan complex
`Δ[0]`. -/
noncomputable def discreteTwoProjection :
    SpaceProjection discreteTwo.{u} (kanComplexNerve.{u}.δ 0 discreteTwoProjectionEdge) where
  src := kanComplexNerve.{u}.δ 1 discreteTwoProjectionEdge
  iso := Iso.refl _
  isTerminal := stdSimplex.isTerminalObj₀
  edge := Edge.mk' discreteTwoProjectionEdge

/-- Non-degeneracy: the source of `discreteTwoProjection` has two distinct vertices, so it is not
terminal and the edge is not the identity projection of the point. -/
theorem not_isTerminal_discreteTwoProjection_src :
    ¬ Nonempty (IsTerminal (kanComplexNerveObj discreteTwoProjection.{u}.src)) := by
  rintro ⟨h⟩
  have hs : Subsingleton (discreteTwo.{u} _⦋0⦌) := subsingleton_of_isTerminal h
  exact Bool.false_ne_true (congrArg ULift.down (hs.elim ⟨false⟩ ⟨true⟩))

end Witness

end TraceSanity

end SSet
