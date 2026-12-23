/-
The zigzag at the right adjoint of an adjunction of centered bimodule categories, from zigzag
data on balanced functors.
-/
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.LeftZigzag
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InducedDiagram

/-!
# The zigzag at the right adjoint

For centered bimodule categories `M : C → D` and `N : D → C`, a unit and a counit, let a balanced
functor out of `(N, M ⊠ N)` extend `(n, m ⊠ n') ↦ ε (n ⊠ m) ⊙ n'` and send `(n, η c)` to
`n ⊙ c`. It factors through `N ⊠ (M ⊠ N)` by a bimodule functor, which after the unit on the
second factor is the identity of `N` and after the associativity equivalence is the counit on
the first factor. Hence the zigzag at `N` is the identity.

* `BraidedDualizability.nonempty_comp_inv_comp_iso_id`: the statement for bimodule categories.
* `BraidedDualizability.nonempty_right_zigzag`: the statement for centered bimodule categories.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Section 5.4.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open Canon.Bridge.PrTensorCells

attribute [local instance] bimoduleCategory preservesFiniteColimits_tensorLeft_tens
  preservesFiniteColimits_tensorRight_tens

variable {k : Type u} [Field k]

/-- The tensor product of a tensor category is additive. -/
theorem tens_monoidalPreadditive (T : TensCat k) : MonoidalPreadditive T.carrier :=
  T.isPrTensor.monoidalPreadditiveB

attribute [local instance] tens_monoidalPreadditive

/-- The tensor product of a tensor category is linear. -/
theorem tens_monoidalLinear (T : TensCat k) : MonoidalLinear k T.carrier :=
  T.isPrTensor.monoidalLinear

attribute [local instance] tens_monoidalLinear

/-- Bimodule functors induced by the same pair are isomorphic. -/
theorem nonempty_iso_of_inducedFunctor {A B E : TensCat k} {M₁ M₂ : BimodCatB A B}
    {N₁ N₂ : BimodCatB B E} {Q Q' : BimodCatB A E} {c : BimodCatB.Composite M₁ N₁ Q}
    {c' : BimodCatB.Composite M₂ N₂ Q'} {F : M₁ ⟶ M₂} {G : N₁ ⟶ N₂} {H H' : Q ⟶ Q'}
    (h : BimodCatB.IsInducedFunctor c c' F G H) (h' : BimodCatB.IsInducedFunctor c c' F G H') :
    Nonempty (H ≅ H') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨(PrTensorLemmas.exists_bimodCatHom_iso_of_isInducedFunctorIso c c' he he').choose⟩

variable {C D : TensCat k} {M : BimodCatB C D} {N : BimodCatB D C} {MN : BimodCatB C C}
  {NM : BimodCatB D D} {cMN : BimodCatB.Composite M N MN} {cNM : BimodCatB.Composite N M NM}
  {η : BimodCatB.regular C ⟶ MN} {ε : NM ⟶ BimodCatB.regular D}

section Zigzag

variable (z : Canon.BimoduleZigzagRightData (bimodComposite cMN) (bimodComposite cNM)
  (bimodHom η) (bimodHom ε))

/-- The balanced functor of the zigzag data at the right adjoint. -/
private abbrev zigzagFunctor :
    TensorCat.BalancedFunctor k C.carrier N.carrier MN.carrier N.carrier :=
  TensorCat.BalancedFunctor.ofOther z.1.toBalancedFunctor

/-- It is left linear in the first variable. -/
@[implicit_reducible]
private noncomputable def zigzagFunctorLeftLinear (p : MN.carrier) :
    Functor.LeftLinear ((zigzagFunctor z).functor.flip.obj p) D.carrier :=
  balancedLeftLinear z.1 p

/-- It is right linear in the second variable. -/
@[implicit_reducible]
private noncomputable def zigzagFunctorRightLinear (n : N.carrier) :
    Functor.RightLinear ((zigzagFunctor z).functor.obj n) C.carrier :=
  balancedRightLinear z.1 n

attribute [local instance] zigzagFunctorLeftLinear zigzagFunctorRightLinear

variable {P Q : BimodCatB D C} {cP : BimodCatB.Composite N MN P}
  {cQ : BimodCatB.Composite NM N Q} {G : P ⟶ N}
  {ψ : ∀ (n : N.carrier) (p : MN.carrier),
    G.toBimoduleFunctor.toFunctor.obj ((cP.functor.functor.obj n).obj p) ≅
      ((zigzagFunctor z).functor.obj n).obj p}
  (hψ : PrTensorLemmas.IsBalancedComparison cP.functor (zigzagFunctor z)
    G.toBimoduleFunctor.toFunctor ψ)
  (hψl : ∀ (d : D.carrier) (n : N.carrier) (p : MN.carrier),
    G.toBimoduleFunctor.toFunctor.map (δₗ (cP.functor.functor.flip.obj p) d n) ≫
        δₗ G.toBimoduleFunctor.toFunctor d ((cP.functor.functor.obj n).obj p) ≫
          d ⊴ₗ (ψ n p).hom =
      (ψ (d ⊙ₗ n) p).hom ≫ δₗ ((zigzagFunctor z).functor.flip.obj p) d n)
  (hψr : ∀ (n : N.carrier) (p : MN.carrier) (c : C.carrier),
    G.toBimoduleFunctor.toFunctor.map (δᵣ (cP.functor.functor.obj n) p c) ≫
        δᵣ G.toBimoduleFunctor.toFunctor ((cP.functor.functor.obj n).obj p) c ≫
          (ψ n p).hom ⊵ᵣ c =
      (ψ n (p ⊙ᵣ c)).hom ≫ δᵣ ((zigzagFunctor z).functor.obj n) p c)

include hψ hψl hψr in
/-- The functor induced by the unit, followed by the functor of the zigzag data, is the
identity. -/
private theorem nonempty_unit_comp_iso_id {h₁ : N ⟶ P}
    (hh₁ : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofRightAction N) cP (𝟙 N) η h₁) :
    Nonempty (h₁ ≫ G ≅ 𝟙 N) := by
  let R := zigzagFunctor z
  let G₀ := G.toBimoduleFunctor
  have ψ₁ : ∀ {n n' : N.carrier} (f : n ⟶ n') (p : MN.carrier),
      G₀.toFunctor.map ((cP.functor.functor.map f).app p) ≫ (ψ n' p).hom =
        (ψ n p).hom ≫ (R.functor.map f).app p := hψ.1
  have ψ₂ : ∀ (n : N.carrier) {p p' : MN.carrier} (g : p ⟶ p'),
      G₀.toFunctor.map ((cP.functor.functor.obj n).map g) ≫ (ψ n p').hom =
        (ψ n p).hom ≫ (R.functor.obj n).map g := hψ.2.1
  have ψ₃ : ∀ (n : N.carrier) (c : C.carrier) (p : MN.carrier),
      G₀.toFunctor.map (cP.functor.balancing n c p).hom ≫ (ψ n (c ⊙ₗ p)).hom =
        (ψ (n ⊙ᵣ c) p).hom ≫ (R.balancing n c p).hom := hψ.2.2
  let τ : ∀ (n : N.carrier) (c : C.carrier),
      (R.functor.obj n).obj (η.toBimoduleFunctor.toFunctor.obj c) ≅ n ⊙ᵣ c := z.2.2.1
  obtain ⟨e₁, e₁nat, e₁bal, e₁l, e₁r⟩ := hh₁
  obtain ⟨-, -, -, -, -, -, -, tfst', tsnd', tbal', tl', tr'⟩ := z.coherent
  have tfst : ∀ {n n' : N.carrier} (f : n ⟶ n') (c : C.carrier),
      (R.functor.map f).app (η.toBimoduleFunctor.toFunctor.obj c) ≫ (τ n' c).hom =
        (τ n c).hom ≫ f ⊵ᵣ c := tfst'
  have tsnd : ∀ (n : N.carrier) {c c' : C.carrier} (g : c ⟶ c'),
      (R.functor.obj n).map (η.toBimoduleFunctor.toFunctor.map g) ≫ (τ n c').hom =
        (τ n c).hom ≫ n ⊴ᵣ g := tsnd'
  have tbal : ∀ (n : N.carrier) (b c : C.carrier),
      (R.balancing n b (η.toBimoduleFunctor.toFunctor.obj c)).hom ≫
          (R.functor.obj n).map (μₗ η.toBimoduleFunctor.toFunctor b c) ≫
            (τ n (b ⊗ c)).hom ≫ (αᵣ n b c).hom =
        (τ (n ⊙ᵣ b) c).hom := tbal'
  have tl : ∀ (d : D.carrier) (n : N.carrier) (c : C.carrier),
      δₗ (R.functor.flip.obj (η.toBimoduleFunctor.toFunctor.obj c)) d n ≫ d ⊴ₗ (τ n c).hom =
        (τ (d ⊙ₗ n) c).hom ≫ (TensorCat.BimoduleCategory.middleAssocIso d n c).hom := by
    intro d n c
    change (z.1.leftIso d n _).inv ≫ d ⊴ₗ (z.2.2.1 n c).hom = _
    erw [Iso.inv_comp_eq, reassoc_of% (tl' d n c), Iso.inv_hom_id]
    exact (Category.comp_id _).symm
  have tr : ∀ (n : N.carrier) (c x : C.carrier),
      δᵣ (R.functor.obj n) (η.toBimoduleFunctor.toFunctor.obj c) x ≫ (τ n c).hom ⊵ᵣ x =
        (R.functor.obj n).map (μᵣ η.toBimoduleFunctor.toFunctor c x) ≫
          (τ n (c ⊗ x)).hom ≫ (αᵣ n c x).hom := by
    intro n c x
    change (z.1.rightIso n _ x).inv ≫ (z.2.2.1 n c).hom ⊵ᵣ x = _
    erw [Iso.inv_comp_eq]
    exact (tr' n c x).symm
  let f₁ : ∀ (n : N.carrier) (c : C.carrier),
      h₁.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ c) ≅
        (cP.functor.functor.obj n).obj (η.toBimoduleFunctor.toFunctor.obj c) := e₁
  have f₁nat : ∀ {n n' : N.carrier} {c c' : C.carrier} (f : n ⟶ n') (g : c ⟶ c'),
      h₁.toBimoduleFunctor.toFunctor.map (f ⊵ᵣ c ≫ n' ⊴ᵣ g) ≫ (f₁ n' c').hom =
        (f₁ n c).hom ≫ (cP.functor.functor.map f).app _ ≫
          (cP.functor.functor.obj n').map (η.toBimoduleFunctor.toFunctor.map g) :=
    fun f g => e₁nat f g
  have f₁bal : ∀ (n : N.carrier) (b c : C.carrier),
      h₁.toBimoduleFunctor.toFunctor.map (αᵣ n b c).inv ≫ (f₁ n (b ⊗ c)).hom =
        (f₁ (n ⊙ᵣ b) c).hom ≫
          (cP.functor.balancing n b (η.toBimoduleFunctor.toFunctor.obj c)).hom ≫
            (cP.functor.functor.obj n).map (μₗ η.toBimoduleFunctor.toFunctor b c) := by
    intro n b c
    have h : h₁.toBimoduleFunctor.toFunctor.map (αᵣ n b c).inv ≫ (f₁ n (b ⊗ c)).hom ≫
        (cP.functor.functor.obj n).map (δₗ η.toBimoduleFunctor.toFunctor b c) =
        (f₁ (n ⊙ᵣ b) c).hom ≫ (cP.functor.functor.map (𝟙 (n ⊙ᵣ b))).app _ ≫
          (cP.functor.balancing n b (η.toBimoduleFunctor.toFunctor.obj c)).hom :=
      e₁bal n b c
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    erw [← reassoc_of% h, ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have f₁l : ∀ (d : D.carrier) (n : N.carrier) (c : C.carrier),
      h₁.toBimoduleFunctor.toFunctor.map
            (TensorCat.BimoduleCategory.middleAssocIso d n c).hom ≫
          δₗ h₁.toBimoduleFunctor.toFunctor d (n ⊙ᵣ c) ≫ d ⊴ₗ (f₁ n c).hom =
        (f₁ (d ⊙ₗ n) c).hom ≫
          δₗ (cP.functor.functor.flip.obj (η.toBimoduleFunctor.toFunctor.obj c)) d n := by
    intro d n c
    refine (e₁l d n c).trans ?_
    change (f₁ (d ⊙ₗ n) c).hom ≫ (cP.functor.functor.map (𝟙 (d ⊙ₗ n))).app _ ≫
      δₗ (cP.functor.functor.flip.obj (η.toBimoduleFunctor.toFunctor.obj c)) d n = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact congrArg _ (Category.id_comp _)
  have f₁r : ∀ (n : N.carrier) (c x : C.carrier),
      h₁.toBimoduleFunctor.toFunctor.map (αᵣ n c x).hom ≫
          δᵣ h₁.toBimoduleFunctor.toFunctor (n ⊙ᵣ c) x ≫ (f₁ n c).hom ⊵ᵣ x =
        (f₁ n (c ⊗ x)).hom ≫
          (cP.functor.functor.obj n).map (δᵣ η.toBimoduleFunctor.toFunctor c x) ≫
            δᵣ (cP.functor.functor.obj n) (η.toBimoduleFunctor.toFunctor.obj c) x :=
    fun n c x => e₁r n c x
  refine nonempty_iso_of_inducedFunctor (c := BimodCatB.Composite.ofRightAction N)
    (c' := BimodCatB.Composite.ofRightAction N) ?_
    (show BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofRightAction N)
        (BimodCatB.Composite.ofRightAction N) (𝟙 N) (𝟙 (BimodCatB.regular C)) (𝟙 N) from
      TensorCat.isInducedFunctor_id (BimodCatB.Composite.ofRightAction N).functor)
  refine ⟨fun n c => G₀.toFunctor.mapIso (f₁ n c) ≪≫ ψ n _ ≪≫ τ n c,
    fun {n n' c c'} f g => ?_, fun n b c => ?_, fun d n c => ?_, fun n c x => ?_⟩
  · change G₀.toFunctor.map (h₁.toBimoduleFunctor.toFunctor.map (f ⊵ᵣ c ≫ n' ⊴ᵣ g)) ≫
        G₀.toFunctor.map (f₁ n' c').hom ≫ (ψ n' _).hom ≫ (τ n' c').hom =
      (G₀.toFunctor.map (f₁ n c).hom ≫ (ψ n _).hom ≫ (τ n c).hom) ≫
        f ⊵ᵣ c ≫ n' ⊴ᵣ g
    rw [← G₀.toFunctor.map_comp_assoc, f₁nat f g]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (ψ₂ n' (η.toBimoduleFunctor.toFunctor.map g)), reassoc_of% (ψ₁ f _),
      tsnd n' g, reassoc_of% (tfst f c)]
  · change G₀.toFunctor.map (h₁.toBimoduleFunctor.toFunctor.map (αᵣ n b c).inv) ≫
        (G₀.toFunctor.map (f₁ n (b ⊗ c)).hom ≫ (ψ n _).hom ≫ (τ n (b ⊗ c)).hom) ≫
          n ⊴ᵣ 𝟙 (b ⊗ c) =
      (G₀.toFunctor.map (f₁ (n ⊙ᵣ b) c).hom ≫ (ψ (n ⊙ᵣ b) _).hom ≫
          (τ (n ⊙ᵣ b) c).hom) ≫ 𝟙 (n ⊙ᵣ b) ⊵ᵣ c ≫ (αᵣ n b c).inv
    simp only [MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
      Category.comp_id, Category.id_comp]
    rw [← G₀.toFunctor.map_comp_assoc, f₁bal, ← cancel_mono (αᵣ n b c).hom]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [reassoc_of% (ψ₂ n (μₗ η.toBimoduleFunctor.toFunctor b c)), reassoc_of% (ψ₃ n b _),
      tbal n b c]
  · change G₀.toFunctor.map (h₁.toBimoduleFunctor.toFunctor.map
          (TensorCat.BimoduleCategory.middleAssocIso d n c).hom) ≫
        (G₀.toFunctor.map (δₗ h₁.toBimoduleFunctor.toFunctor d (n ⊙ᵣ c)) ≫
          δₗ G₀.toFunctor d (h₁.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ c))) ≫
        d ⊴ₗ (G₀.toFunctor.map (f₁ n c).hom ≫ (ψ n _).hom ≫ (τ n c).hom) =
      (G₀.toFunctor.map (f₁ (d ⊙ₗ n) c).hom ≫ (ψ (d ⊙ₗ n) _).hom ≫
          (τ (d ⊙ₗ n) c).hom) ≫ 𝟙 (d ⊙ₗ n) ⊵ᵣ c ≫
            (TensorCat.BimoduleCategory.middleAssocIso d n c).hom
    simp only [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [← δₗ_naturality_right_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, f₁l, Functor.map_comp, Category.assoc,
      reassoc_of% (hψl d n _), tl]
  · change G₀.toFunctor.map (h₁.toBimoduleFunctor.toFunctor.map (αᵣ n c x).hom) ≫
        (G₀.toFunctor.map (δᵣ h₁.toBimoduleFunctor.toFunctor (n ⊙ᵣ c) x) ≫
          δᵣ G₀.toFunctor (h₁.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ c)) x) ≫
        (G₀.toFunctor.map (f₁ n c).hom ≫ (ψ n _).hom ≫ (τ n c).hom) ⊵ᵣ x =
      (G₀.toFunctor.map (f₁ n (c ⊗ x)).hom ≫ (ψ n _).hom ≫ (τ n (c ⊗ x)).hom) ≫
        n ⊴ᵣ 𝟙 (c ⊗ x) ≫ (αᵣ n c x).hom
    simp only [MonoidalRightAction.actionHomRight_id, Category.id_comp, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← δᵣ_naturality_left_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, f₁r]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hψr n _ x), tr, reassoc_of% (ψ₂ n (δᵣ η.toBimoduleFunctor.toFunctor c x)),
      ← Functor.map_comp_assoc, Functor.RightLinear.δᵣ_comp_μᵣ,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

include hψ hψl hψr in
/-- The associativity equivalence, followed by the functor of the zigzag data, is the functor
induced by the counit. -/
private theorem nonempty_associator_comp_iso_counit {a : Bicategory.Equivalence Q P} {h₂ : Q ⟶ N}
    (ha : TensorCat.IsAssociator cNM.functor cQ.functor cMN.functor cP.functor
      a.hom.toBimoduleFunctor)
    (hh₂ : BimodCatB.IsInducedFunctor cQ (BimodCatB.Composite.ofLeftAction N) ε (𝟙 N) h₂) :
    Nonempty (a.hom ≫ G ≅ h₂) := by
  have := N.isLocallyPresentable
  let R := zigzagFunctor z
  let G₀ := G.toBimoduleFunctor
  have ψ₁ : ∀ {n n' : N.carrier} (f : n ⟶ n') (p : MN.carrier),
      G₀.toFunctor.map ((cP.functor.functor.map f).app p) ≫ (ψ n' p).hom =
        (ψ n p).hom ≫ (R.functor.map f).app p := hψ.1
  have ψ₂ : ∀ (n : N.carrier) {p p' : MN.carrier} (g : p ⟶ p'),
      G₀.toFunctor.map ((cP.functor.functor.obj n).map g) ≫ (ψ n p').hom =
        (ψ n p).hom ≫ (R.functor.obj n).map g := hψ.2.1
  have ψ₃ : ∀ (n : N.carrier) (c : C.carrier) (p : MN.carrier),
      G₀.toFunctor.map (cP.functor.balancing n c p).hom ≫ (ψ n (c ⊙ₗ p)).hom =
        (ψ (n ⊙ᵣ c) p).hom ≫ (R.balancing n c p).hom := hψ.2.2
  obtain ⟨-, -, -, -, e, enat, eB, eC, el, er⟩ := ha
  obtain ⟨sfst', smid', slast', sbalC', sbalD', sl', sr', -⟩ := z.coherent
  let σ : ∀ (n' : N.carrier) (m : M.carrier) (n : N.carrier),
      (R.functor.obj n').obj ((cMN.functor.functor.obj m).obj n) ≅
        ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m) ⊙ₗ n := z.2.1
  have sfst : ∀ {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂) (m : M.carrier) (n : N.carrier),
      (R.functor.map f).app ((cMN.functor.functor.obj m).obj n) ≫ (σ n₂ m n).hom =
        (σ n₁ m n).hom ≫
          ε.toBimoduleFunctor.toFunctor.map ((cNM.functor.functor.map f).app m) ⊵ₗ n := sfst'
  have smid : ∀ (n' : N.carrier) {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) (n : N.carrier),
      (R.functor.obj n').map ((cMN.functor.functor.map f).app n) ≫ (σ n' m₂ n).hom =
        (σ n' m₁ n).hom ≫
          ε.toBimoduleFunctor.toFunctor.map ((cNM.functor.functor.obj n').map f) ⊵ₗ n := smid'
  have slast : ∀ (n' : N.carrier) (m : M.carrier) {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂),
      (R.functor.obj n').map ((cMN.functor.functor.obj m).map f) ≫ (σ n' m n₂).hom =
        (σ n' m n₁).hom ≫
          ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m) ⊴ₗ f := slast'
  have sbalC : ∀ (n' : N.carrier) (c : C.carrier) (m : M.carrier) (n : N.carrier),
      (R.balancing n' c ((cMN.functor.functor.obj m).obj n)).hom ≫
          (R.functor.obj n').map (μₗ (cMN.functor.functor.flip.obj n) c m) ≫
            (σ n' (c ⊙ₗ m) n).hom =
        (σ (n' ⊙ᵣ c) m n).hom ≫
          ε.toBimoduleFunctor.toFunctor.map (cNM.functor.balancing n' c m).hom ⊵ₗ n :=
    fun n' c m n => (sbalC' n' c m n).symm
  have sbalD : ∀ (n' : N.carrier) (m : M.carrier) (d : D.carrier) (n : N.carrier),
      (R.functor.obj n').map (cMN.functor.balancing m d n).hom ≫ (σ n' m (d ⊙ₗ n)).hom =
        (σ n' (m ⊙ᵣ d) n).hom ≫
          (ε.toBimoduleFunctor.toFunctor.map (δᵣ (cNM.functor.functor.obj n') m d) ≫
            δᵣ ε.toBimoduleFunctor.toFunctor
              ((cNM.functor.functor.obj n').obj m) d) ⊵ₗ n ≫
            (αₗ _ d n).hom := by
    intro n' m d n
    have h : (R.functor.obj n').map (cMN.functor.balancing m d n).hom ≫
        (σ n' m (d ⊙ₗ n)).hom ≫ (αₗ _ d n).inv ≫
          (μᵣ ε.toBimoduleFunctor.toFunctor ((cNM.functor.functor.obj n').obj m) d ≫
            ε.toBimoduleFunctor.toFunctor.map
              (μᵣ (cNM.functor.functor.obj n') m d)) ⊵ₗ n =
        (σ n' (m ⊙ᵣ d) n).hom := sbalD' n' m d n
    rw [← reassoc_of% h, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp [← Functor.map_comp_assoc]
  have sl : ∀ (d : D.carrier) (n' : N.carrier) (m : M.carrier) (n : N.carrier),
      δₗ (R.functor.flip.obj ((cMN.functor.functor.obj m).obj n)) d n' ≫
          d ⊴ₗ (σ n' m n).hom =
        (σ (d ⊙ₗ n') m n).hom ≫
          (ε.toBimoduleFunctor.toFunctor.map (δₗ (cNM.functor.functor.flip.obj m) d n') ≫
            δₗ ε.toBimoduleFunctor.toFunctor d
              ((cNM.functor.functor.obj n').obj m)) ⊵ₗ n ≫
            (αₗ d _ n).hom := by
    intro d n' m n
    have h : d ⊴ₗ (σ n' m n).hom ≫ (αₗ d _ n).inv ≫
        (μₗ ε.toBimoduleFunctor.toFunctor d ((cNM.functor.functor.obj n').obj m) ≫
          ε.toBimoduleFunctor.toFunctor.map
            (μₗ (cNM.functor.functor.flip.obj m) d n')) ⊵ₗ n =
        μₗ (R.functor.flip.obj ((cMN.functor.functor.obj m).obj n)) d n' ≫
          (σ (d ⊙ₗ n') m n).hom :=
      sl' d n' m n
    rw [← cancel_epi (μₗ (R.functor.flip.obj ((cMN.functor.functor.obj m).obj n)) d n'),
      Functor.LeftLinear.μₗ_comp_δₗ_assoc, ← reassoc_of% h,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp [← Functor.map_comp_assoc]
  have sr : ∀ (n' : N.carrier) (m : M.carrier) (n : N.carrier) (c : C.carrier),
      (R.functor.obj n').map (δᵣ (cMN.functor.functor.obj m) n c) ≫
          δᵣ (R.functor.obj n') ((cMN.functor.functor.obj m).obj n) c ≫ (σ n' m n).hom ⊵ᵣ c =
        (σ n' m (n ⊙ᵣ c)).hom ≫ (TensorCat.BimoduleCategory.middleAssocIso
          (ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m)) n c).inv := by
    intro n' m n c
    rw [← cancel_mono (TensorCat.BimoduleCategory.middleAssocIso
          (ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m)) n c).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h : (σ n' m n).hom ⊵ᵣ c ≫ (TensorCat.BimoduleCategory.middleAssocIso
          (ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m)) n c).hom =
        μᵣ (R.functor.obj n') ((cMN.functor.functor.obj m).obj n) c ≫
          (R.functor.obj n').map (μᵣ (cMN.functor.functor.obj m) n c) ≫
            (σ n' m (n ⊙ᵣ c)).hom := sr' n' m n c
    rw [h, Functor.RightLinear.δᵣ_comp_μᵣ_assoc, ← Functor.map_comp_assoc]
    simp
  have efst : ∀ {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂) (m : M.carrier) (n : N.carrier),
      a.hom.toBimoduleFunctor.toFunctor.map
            ((cQ.functor.functor.map ((cNM.functor.functor.map f).app m)).app n) ≫
          (e n₂ m n).hom =
        (e n₁ m n).hom ≫ (cP.functor.functor.map f).app _ :=
    fun f m n => by simpa using enat f (𝟙 m) (𝟙 n)
  have emid : ∀ (n' : N.carrier) {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) (n : N.carrier),
      a.hom.toBimoduleFunctor.toFunctor.map
            ((cQ.functor.functor.map ((cNM.functor.functor.obj n').map f)).app n) ≫
          (e n' m₂ n).hom =
        (e n' m₁ n).hom ≫
          (cP.functor.functor.obj n').map ((cMN.functor.functor.map f).app n) :=
    fun n' _ _ f n => by simpa using enat (𝟙 n') f (𝟙 n)
  have elast : ∀ (n' : N.carrier) (m : M.carrier) {n₁ n₂ : N.carrier} (f : n₁ ⟶ n₂),
      a.hom.toBimoduleFunctor.toFunctor.map
            ((cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)).map f) ≫
          (e n' m n₂).hom =
        (e n' m n₁).hom ≫
          (cP.functor.functor.obj n').map ((cMN.functor.functor.obj m).map f) :=
    fun n' m _ _ f => by simpa using enat (𝟙 n') (𝟙 m) f
  let H := (a.hom ≫ G).toBimoduleFunctor
  let R₂ := PrTensorLemmas.restrictBalanced (BimodCatB.Composite.ofLeftAction N).functor
    ε.toBimoduleFunctor (𝟙 N : N ⟶ N).toBimoduleFunctor
  have hR₂ : R₂.IsBimoduleBalanced D.carrier C.carrier :=
    PrTensorLemmas.restrictBalanced_isBimoduleBalanced _ _ _
      (BimodCatB.Composite.ofLeftAction N).bimoduleStructure.2
  have hR₂c : IsCocontinuousBilinear k R₂.functor :=
    have hc := (BimodCatB.Composite.ofLeftAction N).isRelativeDeligneKellyProduct.2
    ⟨fun q => IsCocontinuousLinear.comp k
        (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (𝟙 N : N ⟶ N)) (hc.1 _),
      fun n => IsCocontinuousLinear.comp k
        (PrTensorLemmas.isCocontinuousLinear_bimodCatHom ε) (hc.2 _)⟩
  refine (Associator.exists_comparison_of_triples (bP := cNM.functor)
    (bX := cQ.functor) (R := R₂) (H := H.toFunctor) cNM.isRelativeDeligneKellyProduct
    cQ.isRelativeDeligneKellyProduct.isCocontinuousBilinear hR₂c
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (a.hom ≫ G))
    NM.leftAction_bilinear.1 NM.rightAction_bilinear.1 N.leftAction_bilinear.1
    N.rightAction_bilinear.1 cQ.bimoduleStructure.2.2.1 hR₂.2.1
    (fun n' m n => G₀.toFunctor.mapIso (e n' m n) ≪≫ ψ n' _ ≪≫ σ n' m n)
    (fun {n₁ n₂} f m n => ?_) (fun n' {m₁ m₂} f n => ?_) (fun n' m {n₁ n₂} f => ?_)
    (fun n' c m n => ?_) (fun n' m d n => ?_) (fun d n' m n => ?_) (fun n' m n c => ?_)).elim
    fun E ⟨hE, _, hEl, hEr⟩ => ?_
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.map ((cNM.functor.functor.map f).app m)).app n)) ≫
        G₀.toFunctor.map (e n₂ m n).hom ≫ (ψ n₂ _).hom ≫ (σ n₂ m n).hom =
      (G₀.toFunctor.map (e n₁ m n).hom ≫ (ψ n₁ _).hom ≫ (σ n₁ m n).hom) ≫
        ε.toBimoduleFunctor.toFunctor.map ((cNM.functor.functor.map f).app m) ⊵ₗ n
    rw [← G₀.toFunctor.map_comp_assoc, efst, Functor.map_comp, Category.assoc,
      reassoc_of% (ψ₁ f _), sfst]
    simp only [Category.assoc]
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.map ((cNM.functor.functor.obj n').map f)).app n)) ≫
        G₀.toFunctor.map (e n' m₂ n).hom ≫ (ψ n' _).hom ≫ (σ n' m₂ n).hom =
      (G₀.toFunctor.map (e n' m₁ n).hom ≫ (ψ n' _).hom ≫ (σ n' m₁ n).hom) ≫
        ε.toBimoduleFunctor.toFunctor.map ((cNM.functor.functor.obj n').map f) ⊵ₗ n
    rw [← G₀.toFunctor.map_comp_assoc, emid, Functor.map_comp, Category.assoc,
      reassoc_of% (ψ₂ n' _), smid]
    simp only [Category.assoc]
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)).map f)) ≫
        G₀.toFunctor.map (e n' m n₂).hom ≫ (ψ n' _).hom ≫ (σ n' m n₂).hom =
      (G₀.toFunctor.map (e n' m n₁).hom ≫ (ψ n' _).hom ≫ (σ n' m n₁).hom) ≫
        ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m) ⊴ₗ f
    rw [← G₀.toFunctor.map_comp_assoc, elast, Functor.map_comp, Category.assoc,
      reassoc_of% (ψ₂ n' _), slast]
    simp only [Category.assoc]
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.map (cNM.functor.balancing n' c m).hom).app n)) ≫
        G₀.toFunctor.map (e n' (c ⊙ₗ m) n).hom ≫ (ψ n' _).hom ≫ (σ n' (c ⊙ₗ m) n).hom =
      (G₀.toFunctor.map (e (n' ⊙ᵣ c) m n).hom ≫ (ψ (n' ⊙ᵣ c) _).hom ≫
          (σ (n' ⊙ᵣ c) m n).hom) ≫
        ε.toBimoduleFunctor.toFunctor.map (cNM.functor.balancing n' c m).hom ⊵ₗ n
    have h : a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.map (cNM.functor.balancing n' c m).hom).app n) ≫
          (e n' (c ⊙ₗ m) n).hom =
        (e (n' ⊙ᵣ c) m n).hom ≫ (cP.functor.balancing n' c _).hom ≫
          (cP.functor.functor.obj n').map (μₗ (cMN.functor.functor.flip.obj n) c m) := by
      rw [← reassoc_of% (eB n' c m n), ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← G₀.toFunctor.map_comp_assoc, h]
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% (ψ₂ n' (μₗ (cMN.functor.functor.flip.obj n) c m)),
      reassoc_of% (ψ₃ n' c _), sbalC]
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.map (δᵣ (cNM.functor.functor.obj n') m d)).app n ≫
            (cQ.functor.balancing ((cNM.functor.functor.obj n').obj m) d n).hom)) ≫
        G₀.toFunctor.map (e n' m (d ⊙ₗ n)).hom ≫ (ψ n' _).hom ≫ (σ n' m (d ⊙ₗ n)).hom =
      (G₀.toFunctor.map (e n' (m ⊙ᵣ d) n).hom ≫ (ψ n' _).hom ≫ (σ n' (m ⊙ᵣ d) n).hom) ≫
        ε.toBimoduleFunctor.toFunctor.map (δᵣ (cNM.functor.functor.obj n') m d) ⊵ₗ n ≫
          δᵣ ε.toBimoduleFunctor.toFunctor ((cNM.functor.functor.obj n').obj m) d ⊵ₗ n ≫
            (αₗ _ d n).hom ≫ _ ⊴ₗ 𝟙 (d ⊙ₗ n)
    rw [← G₀.toFunctor.map_comp_assoc, eC]
    simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_id,
      Category.comp_id]
    rw [reassoc_of% (ψ₂ n' _), sbalD, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          ((cQ.functor.functor.map (δₗ (cNM.functor.functor.flip.obj m) d n')).app n ≫
            δₗ (cQ.functor.functor.flip.obj n) d ((cNM.functor.functor.obj n').obj m))) ≫
        (G₀.toFunctor.map (δₗ a.hom.toBimoduleFunctor.toFunctor d
            ((cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)).obj n)) ≫
          δₗ G₀.toFunctor d _) ≫
        d ⊴ₗ (G₀.toFunctor.map (e n' m n).hom ≫ (ψ n' _).hom ≫ (σ n' m n).hom) =
      (G₀.toFunctor.map (e (d ⊙ₗ n') m n).hom ≫ (ψ (d ⊙ₗ n') _).hom ≫
          (σ (d ⊙ₗ n') m n).hom) ≫
        ε.toBimoduleFunctor.toFunctor.map (δₗ (cNM.functor.functor.flip.obj m) d n') ⊵ₗ n ≫
          δₗ ε.toBimoduleFunctor.toFunctor d ((cNM.functor.functor.obj n').obj m) ⊵ₗ n ≫
            (αₗ d _ n).hom
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← δₗ_naturality_right_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, el, Functor.map_comp, Category.assoc,
      reassoc_of% (hψl d n' _), sl, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  · change G₀.toFunctor.map (a.hom.toBimoduleFunctor.toFunctor.map
          (δᵣ (cQ.functor.functor.obj ((cNM.functor.functor.obj n').obj m)) n c)) ≫
        (G₀.toFunctor.map (δᵣ a.hom.toBimoduleFunctor.toFunctor _ c) ≫
          δᵣ G₀.toFunctor _ c) ≫
        (G₀.toFunctor.map (e n' m n).hom ≫ (ψ n' _).hom ≫ (σ n' m n).hom) ⊵ᵣ c =
      (G₀.toFunctor.map (e n' m (n ⊙ᵣ c)).hom ≫ (ψ n' _).hom ≫ (σ n' m (n ⊙ᵣ c)).hom) ≫
        ε.toBimoduleFunctor.toFunctor.obj ((cNM.functor.functor.obj n').obj m) ⊴ₗ 𝟙 (n ⊙ᵣ c) ≫
          (TensorCat.BimoduleCategory.middleAssocIso _ n c).inv
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
      Category.id_comp, Category.assoc]
    rw [← δᵣ_naturality_left_assoc, ← G₀.toFunctor.map_comp_assoc,
      ← G₀.toFunctor.map_comp_assoc, Category.assoc, er]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hψr n' _ c), ← sr, reassoc_of% (ψ₂ n' _)]
  · refine nonempty_iso_of_inducedFunctor ?_ hh₂
    exact ⟨E, PrTensorLemmas.isInducedFunctorIso_of_isBalancedComparison hE hEl hEr⟩

/-- At bimodule level, the zigzag on the right adjoint is the identity. -/
theorem nonempty_comp_inv_comp_iso_id
    (hz : Canon.IsCocontinuousBilinear k z.1.toFunctor)
    (cP : BimodCatB.Composite N MN P) (cQ : BimodCatB.Composite NM N Q)
    {h₁ : N ⟶ P} {a : Bicategory.Equivalence Q P} {h₂ : Q ⟶ N}
    (hh₁ : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofRightAction N) cP (𝟙 N) η h₁)
    (ha : TensorCat.IsAssociator cNM.functor cQ.functor cMN.functor cP.functor
      a.hom.toBimoduleFunctor)
    (hh₂ : BimodCatB.IsInducedFunctor cQ (BimodCatB.Composite.ofLeftAction N) ε (𝟙 N) h₂) :
    Nonempty (h₁ ≫ a.inv ≫ h₂ ≅ 𝟙 N) := by
  have := N.isLocallyPresentable
  obtain ⟨G₀, ψ, hG₀, hψ, hψl, hψr⟩ :=
    PrTensorLemmas.exists_bimoduleFunctor_isBalancedComparison (R := zigzagFunctor z)
      cP.isRelativeDeligneKellyProduct cP.bimoduleStructure.2 (isBimoduleBalanced_ofOther z.1)
      (isCocontinuousBilinear_iff.2 hz) P.leftAction_bilinear.1 P.rightAction_bilinear.1
      N.leftAction_bilinear.1 N.rightAction_bilinear.1
  let G : P ⟶ N := ⟨G₀, hG₀.2.2⟩
  obtain ⟨i₁⟩ := nonempty_unit_comp_iso_id z (G := G) hψ hψl hψr hh₁
  obtain ⟨i₂⟩ := nonempty_associator_comp_iso_counit z (G := G) hψ hψl hψr ha hh₂
  exact ⟨Bicategory.whiskerLeftIso h₁ (Bicategory.whiskerLeftIso a.inv i₂.symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso a.counit G ≪≫
      Bicategory.leftUnitor G) ≪≫ i₁⟩

end Zigzag

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal
  algLeftMonoidal algRightMonoidal

/-- Along the unit, the inverse of associativity and the counit the zigzag on `N` is the
identity. -/
theorem nonempty_right_zigzag {A B : BrTensCat k} {C D : CentralAlg A B} {M : CenteredBimod C D}
    {N : CenteredBimod D C} {MN : CenteredBimod C C} {NM : CenteredBimod D D}
    {cMN : CenteredBimod.Composite M N MN} {cNM : CenteredBimod.Composite N M NM}
    {η : CenteredBimod.regular C ⟶ MN} {ε : NM ⟶ CenteredBimod.regular D}
    (z : Canon.BimoduleZigzagRightData (bimodComposite cMN.toComposite)
      (bimodComposite cNM.toComposite) (bimodHom η.toHom) (bimodHom ε.toHom))
    (hz : Canon.IsCocontinuousBilinear k z.1.toFunctor)
    {P Q : CenteredBimod D C} (cP : CenteredBimod.Composite N MN P)
    (cQ : CenteredBimod.Composite NM N Q) {h₁ : N ⟶ P} {a : Bicategory.Equivalence Q P}
    {h₂ : Q ⟶ N}
    (hh₁ : CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofRightAction N) cP (𝟙 N) η h₁)
    (ha : TensorCat.IsAssociator cNM.toComposite.functor cQ.toComposite.functor
      cMN.toComposite.functor cP.toComposite.functor a.hom.toHom.toBimoduleFunctor)
    (hh₂ : CenteredBimod.IsInducedFunctor cQ (CenteredBimod.Composite.ofLeftAction N) ε (𝟙 N) h₂) :
    Nonempty (h₁ ≫ a.inv ≫ h₂ ≅ 𝟙 N) := by
  let a' : Bicategory.Equivalence Q.toBimodCatB P.toBimodCatB :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨a.unit.hom, a.unit.inv, a.unit.hom_inv_id, a.unit.inv_hom_id⟩
      ⟨a.counit.hom, a.counit.inv, a.counit.hom_inv_id, a.counit.inv_hom_id⟩
  exact (nonempty_comp_inv_comp_iso_id (a := a') z hz cP.toComposite cQ.toComposite hh₁ ha
    hh₂).map fun e => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

end BraidedDualizability
