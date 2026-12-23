import Canon.AlgebraicTopology.Operad.SymmetricSequence
import Canon.AlgebraicTopology.Operad.Augmentation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Mathlib.CategoryTheory.CodiscreteCategory

universe u v w

open CategoryTheory
open scoped BigOperators

namespace UnreducedOperad

/-- The *free `C`-algebra* functor, `CX = ⊔_{k ≥ 0} C(k) ×_{Σₖ} Xᵏ`: `F_C` of the underlying
Σ-object of `C`; the `k = 0` summand is `C(0)` (`C(∅) := C(0)`).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
def freeAlgebra (C : UnreducedOperad.{u}) : TopCat.{u} ⥤ TopCat.{u} :=
  SigmaObject.analytic.obj C.toSigmaObject

/-- A *`C`-space*, an object of `T[C]`: a space `X` with continuous `θₙ : C(n) × Xⁿ → X`, unital,
associative and equivariant (`θ(cσ; y) = θ(c; σy)`); no basepoint beyond `θ₀ : C(0) → X`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
structure Algebra (C : UnreducedOperad.{u}) where
  /-- The underlying space. -/
  X : TopCat.{w}
  /-- The action `θ(c; y₁, …, yₙ)`. -/
  act : ∀ {n : ℕ}, C.ops n → (Fin n → X) → X
  continuous_act : ∀ n, Continuous fun p : C.ops n × (Fin n → X) ↦ act p.1 p.2
  act_one : ∀ y : Fin 1 → X, act C.one y = y 0
  act_comp : ∀ {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (y : Fin (∑ i, js i) → X),
    act (C.comp js c d) y = act c fun i ↦ act (d i) fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩)
  act_relabel : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m) (y : Fin n → X),
    act (C.relabel e c) y = act c (y ∘ e)

/-- A *map of `C`-spaces*: a continuous map commuting with the actions.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
structure Algebra.Hom {C : UnreducedOperad.{u}} (A B : Algebra.{u, w} C) where
  /-- The underlying continuous map. -/
  toFun : C(A.X, B.X)
  map_act : ∀ {n : ℕ} (c : C.ops n) (y : Fin n → A.X), toFun (A.act c y) = B.act c (toFun ∘ y)

/-- The category `T[C]` of `C`-spaces.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
instance (C : UnreducedOperad.{u}) : Category (Algebra.{u, w} C) where
  Hom := Algebra.Hom
  id _ := ⟨.id _, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.toFun.comp f.toFun, fun c y ↦ by
    rw [ContinuousMap.comp_apply, f.map_act, g.map_act]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section Free

variable (C : UnreducedOperad.{u}) (X : TopCat.{u})

/-- The orbit relation `(cσ, y) ~ (c, σy)` on `⊔ₙ C(n) × Xⁿ` defining `CX` is an equivalence
relation.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
private theorem freeAlgebraRel_equivalence :
    Equivalence fun a b : Σ n, C.ops n × (Fin n → X) ↦
      ∃ e : Fin b.1 ≃ Fin a.1, a.2.1 = C.relabel e b.2.1 ∧ b.2.2 = a.2.2 ∘ e where
  refl a := ⟨.refl _, (C.relabel_refl _).symm, rfl⟩
  symm := by
    rintro a b ⟨e, h1, h2⟩
    refine ⟨e.symm, ?_, ?_⟩
    · rw [h1, ← C.relabel_trans, Equiv.self_trans_symm, C.relabel_refl]
    · rw [h2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  trans := by
    rintro a b c ⟨e, h1, h2⟩ ⟨f, h3, h4⟩
    exact ⟨f.trans e, by rw [h1, h3, C.relabel_trans], by rw [h4, h2]; rfl⟩

/-- The orbit relation of `CX` as a setoid on `⊔ₙ C(n) × Xⁿ`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
def freeAlgebraSetoid : Setoid (Σ n, C.ops n × (Fin n → X)) :=
  ⟨_, freeAlgebraRel_equivalence C X⟩

/-- The quotient map `⊔ₙ C(n) × Xⁿ → CX` is open: it is the orbit map of the `Σₙ`-actions by
homeomorphisms.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
private theorem freeAlgebra_isOpenQuotientMap :
    IsOpenQuotientMap fun a : Σ n, C.ops n × (Fin n → X) ↦
      (Quot.mk _ a : C.freeAlgebra.obj X) := by
  refine ⟨Quot.exists_rep, continuous_quot_mk, fun U hU ↦ ?_⟩
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sigma_iff.2 fun n ↦ ?_)
  have hc (e : Equiv.Perm (Fin n)) : Continuous fun p : C.ops n × (Fin n → X) ↦
      (⟨n, C.relabel e p.1, p.2 ∘ e.symm⟩ : Σ n, C.ops n × (Fin n → X)) :=
    continuous_sigmaMk.comp (((C.continuous_relabel e).comp continuous_fst).prodMk
      (continuous_pi fun i ↦ (continuous_apply (e.symm i)).comp continuous_snd))
  have key : Sigma.mk n ⁻¹' ((fun a : Σ n, C.ops n × (Fin n → X) ↦
      (Quot.mk _ a : C.freeAlgebra.obj X)) ⁻¹'
        ((fun a ↦ (Quot.mk _ a : C.freeAlgebra.obj X)) '' U)) =
      ⋃ e : Equiv.Perm (Fin n), (fun p : C.ops n × (Fin n → X) ↦
        (⟨n, C.relabel e p.1, p.2 ∘ e.symm⟩ : Σ n, C.ops n × (Fin n → X))) ⁻¹' U := by
    ext ⟨c, y⟩
    refine ⟨fun ⟨⟨m, c', y'⟩, hb, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨e, h1, h2⟩ := ((freeAlgebraRel_equivalence C X).eqvGen_iff).1 (Quot.eqvGen_exact hq)
      obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
      refine Set.mem_iUnion.2 ⟨e, ?_⟩
      have h1' : C.relabel e c = c' := h1.symm
      have hy : y ∘ e.symm = y' := by
        change y = y' ∘ e at h2
        rw [h2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      change (⟨n, C.relabel e c, y ∘ e.symm⟩ : Σ n, C.ops n × (Fin n → X)) ∈ U
      rwa [h1', hy]
    · obtain ⟨e, he⟩ := Set.mem_iUnion.1 h
      refine ⟨_, he, Quot.sound ⟨e, rfl, ?_⟩⟩
      change y = (y ∘ e.symm) ∘ e
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact (congrArg IsOpen key).mpr (isOpen_iUnion fun e ↦ hU.preimage (hc e))

/-- The operadic composition on representatives, `(c; (dᵢ; yᵢ)ᵢ) ↦ (γ(c; d); y)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
def freeAct {n : ℕ} (c : C.ops n) (w : Fin n → Σ j, C.ops j × (Fin j → X)) :
    Σ n, C.ops n × (Fin n → X) :=
  ⟨_, C.comp (fun i ↦ (w i).1) c (fun i ↦ (w i).2.1),
    fun m ↦ (w (finSigmaFinEquiv.symm m).1).2.2 (finSigmaFinEquiv.symm m).2⟩

/-- `(c; (dᵢ; yᵢ)ᵢ) ↦ (γ(c; d); y)` respects the orbit relation in each block.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
private theorem freeAct_rel {n : ℕ} (c : C.ops n) (w w' : Fin n → Σ j, C.ops j × (Fin j → X))
    (h : ∀ i, (freeAlgebraSetoid C X) (w i) (w' i)) :
    (freeAlgebraSetoid C X) (freeAct C X c w) (freeAct C X c w') := by
  choose e h1 h2 using h
  refine ⟨finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv), ?_, ?_⟩
  · simp only [freeAct]
    rw [← C.comp_relabel_right]
    exact congrArg (C.comp _ c) (funext h1)
  · funext m
    exact (congrFun (h2 _) _).trans (congrArg (fun s : Σ i, Fin (w i).1 ↦ (w s.1).2.2 s.2)
      (finSigmaFinEquiv.symm_apply_apply
      (Equiv.sigmaCongrRight e (finSigmaFinEquiv.symm m)))).symm

/-- The action `θ(c; [d₁; y₁], …, [dₙ; yₙ]) = [γ(c; d); y]` of `C` on `CX`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
def freeAlgebraAct {n : ℕ} (c : C.ops n) (y : Fin n → C.freeAlgebra.obj X) :
    C.freeAlgebra.obj X :=
  letI : Setoid (Σ j, C.ops j × (Fin j → X)) := freeAlgebraSetoid C X
  Quotient.lift (fun w : Fin n → Σ j, C.ops j × (Fin j → X) ↦
      (Quot.mk _ (freeAct C X c w) : C.freeAlgebra.obj X))
    (fun w w' h ↦ Quot.sound (freeAct_rel C X c w w' h))
    (Quotient.finChoice (S := fun _ ↦ freeAlgebraSetoid C X) y)

/-- `θ(c; [d₁; y₁], …, [dₙ; yₙ]) = [γ(c; d₁, …, dₙ); y₁, …, yₙ]`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
private theorem freeAlgebraAct_mk {n : ℕ} (c : C.ops n) (w : Fin n → Σ j, C.ops j × (Fin j → X)) :
    freeAlgebraAct C X c (fun i ↦ (Quot.mk _ (w i) : C.freeAlgebra.obj X)) =
      Quot.mk _ (freeAct C X c w) := by
  let _ : Setoid (Σ j, C.ops j × (Fin j → X)) := freeAlgebraSetoid C X
  exact congrArg (Quotient.lift (fun w : Fin n → Σ j, C.ops j × (Fin j → X) ↦
      (Quot.mk _ (freeAct C X c w) : C.freeAlgebra.obj X))
    (fun w w' h ↦ Quot.sound (freeAct_rel C X c w w' h))) (Quotient.finChoice_eq w)

/-- `(c; (dᵢ; yᵢ)ᵢ) ↦ [γ(c; d); y]` is continuous on `C(n) × (⊔ₖ C(k) × Xᵏ)ⁿ`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
private theorem continuous_freeAct (n : ℕ) :
    Continuous fun p : C.ops n × (Fin n → Σ j, C.ops j × (Fin j → X)) ↦
      (Quot.mk _ (freeAct C X p.1 p.2) : C.freeAlgebra.obj X) := by
  refine continuous_iff_continuousAt.2 fun ⟨c, w⟩ ↦ ?_
  let js : Fin n → ℕ := fun i ↦ (w i).1
  have hι : Topology.IsOpenEmbedding (Prod.map id
      (Pi.map fun i (p : C.ops (js i) × (Fin (js i) → X)) ↦
        (⟨js i, p⟩ : Σ j, C.ops j × (Fin j → X))) :
      C.ops n × (∀ i, C.ops (js i) × (Fin (js i) → X)) → _) :=
    Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.piMap fun i ↦
      Topology.IsOpenEmbedding.sigmaMk (σ := fun j ↦ C.ops j × (Fin j → X)) (i := js i))
  have h : Continuous fun p : C.ops n × (∀ i, C.ops (js i) × (Fin (js i) → X)) ↦
      (Quot.mk _ ⟨_, C.comp js p.1 (fun i ↦ (p.2 i).1),
        fun m ↦ (p.2 (finSigmaFinEquiv.symm m).1).2 (finSigmaFinEquiv.symm m).2⟩ :
        C.freeAlgebra.obj X) :=
    continuous_quot_mk.comp (continuous_sigmaMk.comp (((C.continuous_comp js).comp
      (continuous_fst.prodMk (continuous_pi fun i ↦ continuous_fst.comp
        ((continuous_apply i).comp continuous_snd)))).prodMk
      (continuous_pi fun m ↦ (continuous_apply _).comp (continuous_snd.comp
        ((continuous_apply _).comp continuous_snd)))))
  exact (hι.continuousAt_iff (x := (c, fun i ↦ (w i).2))).1 h.continuousAt

/-- The *free `C`-space* `CX`: the space `F_C(X)` with `θ(c; [dᵢ; yᵢ]) = [γ(c; d); y]`; `θ` is
continuous because `C(n) × (CX)ⁿ` is a quotient of `C(n) × (⊔ₖ C(k) × Xᵏ)ⁿ` (open quotient maps).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
def Algebra.free : Algebra.{u, u} C where
  X := C.freeAlgebra.obj X
  act := freeAlgebraAct C X
  continuous_act n := by
    have hq : IsOpenQuotientMap (Prod.map id (Pi.map fun _ : Fin n ↦
        fun a : Σ j, C.ops j × (Fin j → X) ↦ (Quot.mk _ a : C.freeAlgebra.obj X)) :
        C.ops n × (Fin n → Σ j, C.ops j × (Fin j → X)) → C.ops n × (Fin n → C.freeAlgebra.obj X)) :=
      IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.piMap fun _ ↦
        freeAlgebra_isOpenQuotientMap C X)
    exact hq.isQuotientMap.continuous_iff.2 ((continuous_freeAct C X n).congr fun p ↦
      (freeAlgebraAct_mk C X p.1 p.2).symm)
  act_one y := by
    obtain ⟨w, rfl⟩ : ∃ w : Fin _ → Σ j, C.ops j × (Fin j → X),
        y = fun i ↦ (Quot.mk _ (w i) : C.freeAlgebra.obj X) :=
      ⟨fun i ↦ (y i).out, funext fun i ↦ (Quot.out_eq _).symm⟩
    obtain ⟨a, rfl⟩ : ∃ a, w = fun _ ↦ a := ⟨w 0, funext fun i ↦ congrArg w (Subsingleton.elim _ _)⟩
    refine (freeAlgebraAct_mk C X _ _).trans (Quot.sound ⟨_, C.one_comp a.2.1, ?_⟩)
    funext l
    exact congrArg (fun s : Σ _ : Fin 1, Fin a.1 ↦ a.2.2 s.2)
      (finSigmaFinEquiv.symm_apply_apply ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin a.1).symm l)).symm
  act_comp js c d y := by
    obtain ⟨w, rfl⟩ : ∃ w : Fin _ → Σ j, C.ops j × (Fin j → X),
        y = fun i ↦ (Quot.mk _ (w i) : C.freeAlgebra.obj X) :=
      ⟨fun i ↦ (y i).out, funext fun i ↦ (Quot.out_eq _).symm⟩
    have hR : freeAlgebraAct C X c (fun i ↦ freeAlgebraAct C X (d i) fun l ↦
        (Quot.mk _ (w (finSigmaFinEquiv ⟨i, l⟩)) : C.freeAlgebra.obj X)) =
        Quot.mk _ (freeAct C X c fun i ↦ freeAct C X (d i) fun l ↦ w (finSigmaFinEquiv ⟨i, l⟩)) :=
      (congrArg (freeAlgebraAct C X c) (funext fun i ↦ freeAlgebraAct_mk C X _ _)).trans
        (freeAlgebraAct_mk C X _ _)
    refine (freeAlgebraAct_mk C X _ w).trans ((Quot.sound ⟨_, C.comp_assoc js (fun m ↦ (w m).1)
      c d fun m ↦ (w m).2.1, ?_⟩).trans hR.symm)
    funext p
    exact congrArg (fun s : Σ m, Fin (w m).1 ↦ (w s.1).2.2 s.2)
      (finSigmaFinEquiv.symm_apply_apply (Equiv.sigmaCongrLeft (β := fun m ↦ Fin (w m).1)
        finSigmaFinEquiv ((Equiv.sigmaAssoc fun i l ↦ Fin (w (finSigmaFinEquiv ⟨i, l⟩)).1).symm
          ((Equiv.sigmaCongrRight fun i ↦ (finSigmaFinEquiv
            (n := fun l ↦ (w (finSigmaFinEquiv ⟨i, l⟩)).1)).symm)
            (finSigmaFinEquiv.symm p))))).symm
  act_relabel e c y := by
    obtain ⟨w, rfl⟩ : ∃ w : Fin _ → Σ j, C.ops j × (Fin j → X),
        y = fun i ↦ (Quot.mk _ (w i) : C.freeAlgebra.obj X) :=
      ⟨fun i ↦ (y i).out, funext fun i ↦ (Quot.out_eq _).symm⟩
    refine (freeAlgebraAct_mk C X _ _).trans ((Quot.sound ⟨_, C.comp_relabel_left e
      (fun i ↦ (w i).1) c fun i ↦ (w i).2.1, ?_⟩).trans (freeAlgebraAct_mk C X c (w ∘ e)).symm)
    funext p
    exact congrArg (fun s : Σ i, Fin (w i).1 ↦ (w s.1).2.2 s.2)
      (finSigmaFinEquiv.symm_apply_apply (Equiv.sigmaCongrLeft (β := fun i ↦ Fin (w i).1) e
        (finSigmaFinEquiv.symm p))).symm

/-- The *unit* `η : X → CX`, `x ↦ [1; x]`, natural in `X`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (5.18), p. 30.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-con-free-algebra-over-an-operad. -/
def freeAlgebraUnit : 𝟭 TopCat.{u} ⟶ C.freeAlgebra where
  app _ := TopCat.ofHom ⟨fun x ↦ SigmaObject.analyticMk C.toSigmaObject (n := 1) C.one fun _ ↦ x,
    continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prodMk
      (continuous_pi fun _ ↦ continuous_id)))⟩
  naturality _ _ _ := rfl

end Free

/-- The *coproduct* `X ⊔_C Y` of `C`-spaces as a coequalizer in spaces of the maps
`C(CX ⊔ CY) ⇉ C(X ⊔ Y)` induced by the actions and by the monad product: the quotient space of
`C(X ⊔ Y)` by `[c; θ(d₁; z₁), …, θ(dₖ; zₖ)] ~ [γ(c; d₁, …, dₖ); z₁, …, zₖ]`, each block `zᵢ`
lying wholly in `X` or wholly in `Y` and `θ` the action of that side.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §5.2, unnumbered (proof of
Proposition 5.22), p. 32.
Catalogue: ht-con-coproduct-of-c-algebras-as-a-coequalizer-in-spaces. -/
def Algebra.coprod {C : UnreducedOperad.{u}} (A B : Algebra.{u, u} C) : TopCat.{u} :=
  TopCat.of (Quot fun a b : C.freeAlgebra.obj (TopCat.of (A.X ⊕ B.X)) ↦
    ∃ (k : ℕ) (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
      (z : ∀ i, (Fin (js i) → A.X) ⊕ (Fin (js i) → B.X)),
      a = Quot.mk _ ⟨k, c, fun i ↦
        (z i).elim (fun x ↦ Sum.inl (A.act (d i) x)) fun y ↦ Sum.inr (B.act (d i) y)⟩ ∧
      b = Quot.mk _ ⟨_, C.comp js c d, fun m ↦
        (z (finSigmaFinEquiv.symm m).1).elim (fun x ↦ Sum.inl (x (finSigmaFinEquiv.symm m).2))
          fun y ↦ Sum.inr (y (finSigmaFinEquiv.symm m).2)⟩)

/-- The *operad `oM` of a monoid* `M` in `(Top, ×, ∗)`: `oM(1) = M`, `oM(n) = ∅` for `n ≠ 1`,
every `Σₙ` acting trivially, unit `1 ∈ M`, `γ(m; m') = m m'`; every other structure map has empty
source.
See more: Schwede, Symmetric spectra, §5, Example 5.15, unnumbered.
Catalogue: ht-con-operad-associated-to-a-monoid. -/
def ofMonoid (M : Type u) [TopologicalSpace M] [Monoid M] [ContinuousMul M] :
    UnreducedOperad.{u} where
  ops n := {_m : M // n = 1}
  one := ⟨1, rfl⟩
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  comp js c d := ⟨c.1 * (d ⟨0, by rw [c.2]; exact Nat.one_pos⟩).1, by
    obtain ⟨_, hc⟩ := c; subst hc; simpa only [Fin.sum_univ_one] using (d 0).2⟩
  continuous_relabel _ := continuous_subtype_val.subtype_mk _
  continuous_comp {k} js := by
    by_cases hk : k = 1
    · subst hk
      have h : Continuous fun p : {_m : M // 1 = 1} × (∀ i : Fin 1, {_m : M // js i = 1}) ↦
          p.1.1 * (p.2 0).1 := (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))
      exact h.subtype_mk _
    · exact continuous_of_const fun p _ ↦ (hk p.1.2).elim
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := Subtype.ext (one_mul _)
  comp_one _ := Subtype.ext (mul_one _)
  comp_assoc := by
    rintro k js ls ⟨c, rfl⟩ d e
    have hs : ∑ i, js i = 1 := by simpa only [Fin.sum_univ_one] using (d 0).2
    have : Subsingleton (Fin (∑ i, js i)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    refine Subtype.ext ((mul_assoc _ _ _).trans ?_)
    congr
  comp_relabel_left := by
    rintro k k' e js ⟨c, rfl⟩ d
    obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
    obtain rfl : e = Equiv.refl _ := Subsingleton.elim _ _
    rfl
  comp_relabel_right _ _ _ _ _ := rfl

/-- `D` is a *pushforward of `C` along* `F : Top → Top`: homeomorphisms `e : D(n) ≅ F(C(n))`
carrying the `Σ`-action and unit of `D` to `F` of those of `C`, and `γ_D` to `F(γ_C) ∘ φ⁻¹`,
`φ : F(C(k) × ∏ C(jᵢ)) → F(C(k)) × ∏ F(C(jᵢ))` the comparison map (invertible for `F` strong
monoidal, which then determines `D`).
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
structure Pushforward (F : TopCat.{u} ⥤ TopCat.{v}) (C : UnreducedOperad.{u})
    (D : UnreducedOperad.{v}) where
  /-- The identification `D(n) ≅ F(C(n))`. -/
  e : ∀ n, D.ops n ≃ₜ F.obj (TopCat.of (C.ops n))
  map_one : ∀ p : F.obj (TopCat.of PUnit.{u + 1}),
    e 1 D.one = F.map (TopCat.ofHom (ContinuousMap.const _ C.one)) p
  map_relabel : ∀ {m n : ℕ} (σ : Fin m ≃ Fin n) (x : D.ops m),
    e n (D.relabel σ x) = F.map (TopCat.ofHom ⟨C.relabel σ, C.continuous_relabel σ⟩) (e m x)
  map_comp : ∀ {k : ℕ} (js : Fin k → ℕ) (z : F.obj (TopCat.of (C.ops k × ∀ i, C.ops (js i)))),
    e _ (D.comp js ((e k).symm (F.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) z)) fun i ↦
        (e (js i)).symm (F.map (TopCat.ofHom ⟨fun p ↦ p.2 i, by fun_prop⟩) z)) =
      F.map (TopCat.ofHom ⟨fun p ↦ C.comp js p.1 p.2, C.continuous_comp js⟩) z

section Pushforward

variable (F : TopCat.{u} ⥤ TopCat.{v}) [Limits.PreservesFiniteProducts F]

/-- The comparison `φ : F(A × ∏ Yᵢ) ≅ F(A) × ∏ F(Yᵢ)` of a finite-product-preserving `F`
(`Limits.prodComparison`, `Limits.piComparison`, `TopCat.prodIsoProd`, `TopCat.piIsoPi`).
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private noncomputable def prodPiComparison {n : ℕ} (A : TopCat.{u}) (Y : Fin n → TopCat.{u}) :
    F.obj (TopCat.of (A × ∀ i, Y i)) ≅ TopCat.of (F.obj A × ∀ i, F.obj (Y i)) :=
  F.mapIso (TopCat.prodIsoProd A (TopCat.of (∀ i, Y i))).symm ≪≫
    asIso (Limits.prodComparison F A (TopCat.of (∀ i, Y i))) ≪≫ TopCat.prodIsoProd _ _ ≪≫
    TopCat.isoOfHomeo ((Homeomorph.refl _).prodCongr (TopCat.homeoOfIso
      (F.mapIso (TopCat.piIsoPi Y).symm ≪≫ asIso (Limits.piComparison F Y) ≪≫
        TopCat.piIsoPi _)))

/-- `φ(z) = (F(pr₀)(z), (F(prᵢ)(z))ᵢ)`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private theorem prodPiComparison_hom_apply {n : ℕ} (A : TopCat.{u}) (Y : Fin n → TopCat.{u})
    (z : F.obj (TopCat.of (A × ∀ i, Y i))) :
    (prodPiComparison F A Y).hom z = (F.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) z,
      fun i ↦ F.map (TopCat.ofHom ⟨fun p ↦ p.2 i, by fun_prop⟩) z) := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · change ((TopCat.prodIsoProd _ _).hom (Limits.prodComparison F A (TopCat.of (∀ i, Y i))
      (F.map (TopCat.prodIsoProd A (TopCat.of (∀ i, Y i))).inv z))).1 = _
    rw [TopCat.prodIsoProd_hom_apply, ← ConcreteCategory.comp_apply, Limits.prodComparison_fst,
      ← ConcreteCategory.comp_apply, ← F.map_comp, TopCat.prodIsoProd_inv_fst]
  · change (TopCat.piIsoPi _).hom (Limits.piComparison F Y (F.map (TopCat.piIsoPi Y).inv
      ((TopCat.prodIsoProd _ _).hom (Limits.prodComparison F A (TopCat.of (∀ i, Y i))
        (F.map (TopCat.prodIsoProd A (TopCat.of (∀ i, Y i))).inv z))).2)) i = _
    rw [TopCat.prodIsoProd_hom_apply]
    dsimp only
    rw [← ConcreteCategory.comp_apply (Limits.prodComparison F A (TopCat.of (∀ i, Y i))),
      Limits.prodComparison_snd, TopCat.piIsoPi_hom_apply, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Limits.piComparison_comp_π,
      ← F.map_comp, ← ConcreteCategory.comp_apply, ← F.map_comp]
    simp only [TopCat.piIsoPi_inv_π]
    rw [← F.map_comp, ← Category.assoc, TopCat.prodIsoProd_inv_snd]
    rfl

omit [Limits.PreservesFiniteProducts F] in
/-- `F(g)(F(f)(z)) = F(f ≫ g)(z)`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private theorem map_map {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D) (z : F.obj A) :
    F.map g (F.map f z) = F.map (f ≫ g) z := by
  rw [F.map_comp, ConcreteCategory.comp_apply]

/-- `φ⁻¹(F(f)(z), (F(gᵢ)(z))ᵢ) = F(⟨f, g⟩)(z)`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private theorem prodPiComparison_inv_map {n : ℕ} {A W : TopCat.{u}} {Y : Fin n → TopCat.{u}}
    (f : W ⟶ A) (g : ∀ i, W ⟶ Y i) (z : F.obj W) :
    (prodPiComparison F A Y).inv (F.map f z, fun i ↦ F.map (g i) z) =
      F.map (TopCat.ofHom ⟨fun w ↦ (f w, fun i ↦ g i w), by fun_prop⟩) z := by
  have h : (prodPiComparison F A Y).hom (F.map (TopCat.ofHom ⟨fun w ↦ (f w, fun i ↦ g i w),
      by fun_prop⟩) z) = (F.map f z, fun i ↦ F.map (g i) z) := by
    rw [prodPiComparison_hom_apply, map_map]
    simp only [map_map]
    rfl
  rw [← h, Iso.hom_inv_id_apply]

/-- Every `(a, b) ∈ F(A) × ∏ F(Yᵢ)` is `(F(pr₀)(z), (F(prᵢ)(z))ᵢ)` for some `z ∈ F(A × ∏ Yᵢ)`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private theorem exists_prodPiComparison {n : ℕ} (A : TopCat.{u}) (Y : Fin n → TopCat.{u})
    (a : F.obj A) (b : ∀ i, F.obj (Y i)) : ∃ z : F.obj (TopCat.of (A × ∀ i, Y i)),
      a = F.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) z ∧
      b = fun i ↦ F.map (TopCat.ofHom ⟨fun p ↦ p.2 i, by fun_prop⟩) z := by
  have h := prodPiComparison_hom_apply F A Y ((prodPiComparison F A Y).inv (a, b))
  rw [Iso.inv_hom_id_apply] at h
  exact ⟨_, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- A finite-product-preserving `F` sends the point to a point, `F(∗) ≅ ∗`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private noncomputable def pointIso : F.obj (TopCat.of PUnit.{u + 1}) ≅ TopCat.of PUnit.{v + 1} :=
  F.mapIso (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ (Fin 0 → PUnit.{u + 1}))) ≪≫
    F.mapIso (TopCat.piIsoPi fun _ : Fin 0 ↦ TopCat.of PUnit.{u + 1}).symm ≪≫
    asIso (Limits.piComparison F _) ≪≫ TopCat.piIsoPi _ ≪≫
    TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ _)

/-- `F(const t)(p) = F(const t)(z)` for `p ∈ F(∗)` and any `z ∈ F(W)`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private theorem map_const_eq {T : Type u} [TopologicalSpace T] {W : TopCat.{u}} (t : T)
    (p : F.obj (TopCat.of PUnit.{u + 1})) (z : F.obj W) :
    F.map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} t)) p =
      F.map (TopCat.ofHom (ContinuousMap.const W t)) z := by
  have hp : p = F.map (TopCat.ofHom (ContinuousMap.const W PUnit.unit)) z :=
    (TopCat.homeoOfIso (pointIso F)).injective (Subsingleton.elim _ _)
  rw [hp, ← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

variable (C : UnreducedOperad.{u})

/-- The composition `γ = F(γ_C) ∘ φ⁻¹ : F(C(k)) × ∏ F(C(jᵢ)) → F(C(j₁ + ⋯ + jₖ))`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
noncomputable def pushforwardComp {k : ℕ} (js : Fin k → ℕ) (a : F.obj (TopCat.of (C.ops k)))
    (b : ∀ i, F.obj (TopCat.of (C.ops (js i)))) : F.obj (TopCat.of (C.ops (∑ i, js i))) :=
  F.map (TopCat.ofHom ⟨fun p : C.ops k × ∀ i, C.ops (js i) ↦ C.comp js p.1 p.2,
      C.continuous_comp js⟩)
    ((prodPiComparison F (TopCat.of (C.ops k)) fun i ↦ TopCat.of (C.ops (js i))).inv (a, b))

/-- `γ(F(f)(z); (F(gᵢ)(z))ᵢ) = F(γ_C ∘ ⟨f, g⟩)(z)`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
private theorem pushforwardComp_map {k : ℕ} (js : Fin k → ℕ) {W : TopCat.{u}}
    (f : W ⟶ TopCat.of (C.ops k)) (g : ∀ i, W ⟶ TopCat.of (C.ops (js i))) (z : F.obj W) :
    pushforwardComp F C js (F.map f z) (fun i ↦ F.map (g i) z) =
      F.map (TopCat.ofHom ⟨fun w ↦ C.comp js (f w) fun i ↦ g i w,
        (C.continuous_comp js).comp (f.hom.continuous.prodMk
          (continuous_pi fun i ↦ (g i).hom.continuous))⟩) z := by
  rw [pushforwardComp, prodPiComparison_inv_map, map_map]
  rfl

/-- The *pushforward* `F(C)` of `C` along a finite-product-preserving (strong monoidal for `×`)
`F : Top → Top`: `F(C)(n) = F(C(n))`, `Σₙ` acting by `F(relabel)`, unit `F(1)(∗)` and
`γ = F(γ_C) ∘ φ⁻¹`.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
noncomputable def pushforward : UnreducedOperad.{v} where
  ops n := F.obj (TopCat.of (C.ops n))
  one := F.map (TopCat.ofHom (ContinuousMap.const _ C.one)) ((pointIso F).inv PUnit.unit)
  relabel e x := F.map (TopCat.ofHom ⟨C.relabel e, C.continuous_relabel e⟩) x
  comp js a b := pushforwardComp F C js a b
  continuous_relabel e := (F.map _).hom.continuous
  continuous_comp js := (F.map _).hom.continuous.comp (prodPiComparison F _ _).inv.hom.continuous
  relabel_refl c := by
    refine (congrArg (fun f ↦ F.map f c) (?_ : _ = 𝟙 (TopCat.of (C.ops _)))).trans ?_
    · ext p; exact C.relabel_refl p
    · rw [F.map_id]; rfl
  relabel_trans e f c := by
    rw [map_map]
    exact congrArg (fun g ↦ F.map g c) (by ext p; exact C.relabel_trans e f p)
  one_comp {j} c := by
    have h2 : (fun _ : Fin 1 ↦ c) = fun _ ↦ F.map (𝟙 (TopCat.of (C.ops j))) c :=
      funext fun _ ↦ by rw [F.map_id]; rfl
    rw [map_const_eq F C.one _ c, h2, pushforwardComp_map]
    refine congrArg (fun g ↦ F.map g c) ?_
    ext p
    exact C.one_comp p
  comp_one {k} c := by
    have h2 : c = F.map (𝟙 (TopCat.of (C.ops k))) c := by rw [F.map_id]; rfl
    rw [map_const_eq F C.one _ c]
    conv_lhs => rw [h2]
    rw [map_map, pushforwardComp_map]
    refine congrArg (fun g ↦ F.map g c) ?_
    ext p
    exact C.comp_one p
  comp_assoc js ls c d e := by
    obtain ⟨w, rfl, rfl⟩ := exists_prodPiComparison F _ _ c d
    obtain ⟨z, rfl, rfl⟩ := exists_prodPiComparison F _ (fun m ↦ TopCat.of (C.ops (ls m))) w e
    simp only [map_map, pushforwardComp_map]
    refine congrArg (fun g ↦ F.map g z) ?_
    ext p
    exact C.comp_assoc js ls p.1.1 p.1.2 p.2
  comp_relabel_left e js c d := by
    obtain ⟨z, rfl, rfl⟩ := exists_prodPiComparison F (TopCat.of (C.ops _))
      (fun i ↦ TopCat.of (C.ops (js i))) c d
    simp only [map_map, pushforwardComp_map]
    refine congrArg (fun g ↦ F.map g z) ?_
    ext p
    exact C.comp_relabel_left e js p.1 p.2
  comp_relabel_right js js' τ c d := by
    obtain ⟨z, rfl, rfl⟩ := exists_prodPiComparison F (TopCat.of (C.ops _))
      (fun i ↦ TopCat.of (C.ops (js i))) c d
    simp only [map_map, pushforwardComp_map]
    refine congrArg (fun g ↦ F.map g z) ?_
    ext p
    exact C.comp_relabel_right js js' τ p.1 p.2

/-- `F(C)` is a pushforward of `C` along `F`, with `e` the identity.
See more: Schwede, Symmetric spectra, §5, unnumbered (prose before Example 5.9).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
noncomputable def Pushforward.ofPreservesFiniteProducts : Pushforward F C (pushforward F C) where
  e _ := Homeomorph.refl _
  map_one p := map_const_eq F C.one ((pointIso F).inv PUnit.unit) p
  map_relabel _ _ := rfl
  map_comp {k} js z :=
    (pushforwardComp_map F C js (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
      (fun i ↦ TopCat.ofHom ⟨fun p : C.ops k × ∀ i, C.ops (js i) ↦ p.2 i, by fun_prop⟩) z).trans
      rfl

end Pushforward

end UnreducedOperad

namespace Operad

/-- The operad `P`: `P(0) = ∗ = P(1)`, `P(k) = ∅` for `k > 1`, with its unique structure; its
monad is `X ↦ X₊` and `T[P] ≅ T_*`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 30, prose (unnumbered).
Catalogue: ht-con-the-operad-p-with-free-algebra-functor-x-x-and-t-p-t. -/
def pointed : Operad.{u} where
  ops n := {_x : PUnit.{u + 1} // n ≤ 1}
  uniqueZero := { default := ⟨⟨⟩, Nat.zero_le 1⟩, uniq := fun _ ↦ Subtype.ext rfl }
  one := ⟨⟨⟩, le_rfl⟩
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.le.trans x.2⟩
  comp js c d := ⟨⟨⟩, (Finset.sum_le_sum fun i _ ↦ (d i).2).trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      using c.2)⟩
  continuous_relabel _ := continuous_of_const fun _ _ ↦ Subtype.ext rfl
  continuous_comp _ := continuous_of_const fun _ _ ↦ Subtype.ext rfl
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := Subtype.ext rfl
  comp_one _ := Subtype.ext rfl
  comp_assoc _ _ _ _ _ := Subtype.ext rfl
  comp_relabel_left _ _ _ _ := Subtype.ext rfl
  comp_relabel_right _ _ _ _ _ := Subtype.ext rfl

/-- The *Barratt–Eccles operad* of a finite group `G`, as the `G`-operad of object sets
`Map(G, Σₙ)` (discrete) of the categorical operad `Oₙ = i_*(Map(G, Σₙ))`: pointwise the
associative operad (`Σₙ` on the target, `γ` the block-sum embeddings), `(g·f)(h) = f(g⁻¹h)`.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
Definition 5.7.
Catalogue: ht-def-barratt-eccles-operad. -/
def barrattEccles (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] :
    GOperad.{0} G where
  ops n := G → Equiv.Perm (Fin n)
  top _ := ⊥
  one _ := associative.one
  relabel e f g := associative.relabel e (f g)
  comp js f p g := associative.comp js (f g) fun i ↦ p i g
  continuous_relabel _ := continuous_bot
  continuous_comp _ := by
    let _ : ∀ n, TopologicalSpace (G → Equiv.Perm (Fin n)) := fun _ ↦ ⊥
    have : ∀ n, DiscreteTopology (G → Equiv.Perm (Fin n)) := fun _ ↦ ⟨rfl⟩
    exact continuous_of_discreteTopology
  relabel_refl _ := funext fun _ ↦ associative.relabel_refl _
  relabel_trans _ _ _ := funext fun _ ↦ associative.relabel_trans _ _ _
  one_comp _ := funext fun _ ↦ associative.one_comp _
  comp_one _ := funext fun _ ↦ associative.comp_one _
  comp_assoc _ _ _ _ _ := funext fun _ ↦ associative.comp_assoc _ _ _ _ _
  comp_relabel_left _ _ _ _ := funext fun _ ↦ associative.comp_relabel_left _ _ _ _
  comp_relabel_right _ _ _ _ _ := funext fun _ ↦ associative.comp_relabel_right _ _ _ _ _
  action _ := { smul := fun g f h ↦ f (g⁻¹ * h)
                one_smul := fun f ↦ funext fun h ↦
                  show f (1⁻¹ * h) = f h by rw [inv_one, one_mul]
                mul_smul := fun a b f ↦ funext fun h ↦
                  show f ((a * b)⁻¹ * h) = f (b⁻¹ * (a⁻¹ * h)) by rw [mul_inv_rev, mul_assoc] }
  continuous_smul _ := by
    let _ : ∀ n, TopologicalSpace (G → Equiv.Perm (Fin n)) := fun _ ↦ ⊥
    have : ∀ n, DiscreteTopology (G → Equiv.Perm (Fin n)) := fun _ ↦ ⟨rfl⟩
    exact continuous_of_discreteTopology
  smul_one _ := rfl
  smul_relabel _ _ _ _ _ := rfl
  smul_comp _ _ _ _ _ := rfl

/-- The category `Oₙ = i_*(Map(G, Σₙ))` of the categorical Barratt–Eccles operad: the chaotic
category (`i_*`, right adjoint to the object set) on `Map(G, Σₙ)`.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, norms, and transfers,
Definition 5.7.
Catalogue: ht-def-barratt-eccles-operad. -/
abbrev barrattEcclesCat (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (n : ℕ) : Type :=
  Codiscrete ((barrattEccles G).ops n)

end Operad
