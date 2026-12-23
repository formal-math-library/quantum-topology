import Canon.AlgebraicTopology.Operad.Bimodule
import Canon.Lemmas.ComplementaryLemmas.OperadBimodule
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab

namespace SigmaObject.CompMonoid.Sanity

universe u

open CategoryTheory Opposite Topology ComplementaryLemmas.OperadBimodule
open scoped BigOperators

variable {A : SigmaObject.{u}} (hA : A.CompMonoid)

/-- `A` as an `A`-bimodule, both actions the multiplication `μ`. -/
def regular : Bimodule hA A where
  left := hA.mul
  right := hA.mul
  left_one := hA.one_mul
  right_one := hA.mul_one
  left_assoc := hA.mul_assoc
  right_assoc := hA.mul_assoc
  left_right := hA.mul_assoc

/-- The empty Σ-object. -/
def empty : SigmaObject.{u} where
  obj _ := PEmpty
  relabel _ x := x.elim
  continuous_relabel _ := continuous_of_const fun x ↦ x.elim
  relabel_refl x := x.elim
  relabel_trans _ _ x := x.elim

/-- `A` with `ℓ = r = μ` is an `A`-bimodule. -/
theorem regular_isBimodule : ∃ B : Bimodule hA A, B.left = hA.mul ∧ B.right = hA.mul :=
  ⟨regular hA, rfl, rfl⟩

/-- The left action `A ∘ M → M` of a bimodule is surjective in every arity (split by `η`). -/
theorem left_surjective {M : SigmaObject.{u}} (B : Bimodule hA M) (n : ℕ) :
    Function.Surjective (B.left.app n) := fun m ↦
  ⟨(A.composition M).relabel ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin n).symm.trans
      finSigmaFinEquiv).symm (compositionMk (fun _ : Fin 1 ↦ n) (hA.one.app 1 ⟨⟨⟩, rfl⟩)
        (fun _ ↦ m) (.refl _)), by
    rw [B.left.map_relabel, B.left_one, ← M.relabel_trans, Equiv.self_trans_symm, M.relabel_refl]⟩

/-- The right action `M ∘ A → M` of a bimodule is surjective in every arity (split by `η`). -/
theorem right_surjective {M : SigmaObject.{u}} (B : Bimodule hA M) (n : ℕ) :
    Function.Surjective (B.right.app n) := fun m ↦
  ⟨(M.composition A).relabel ((Equiv.sigmaUnique (Fin n) fun _ ↦ Fin 1).symm.trans
      finSigmaFinEquiv).symm (compositionMk (fun _ ↦ 1) m
        (fun _ ↦ hA.one.app 1 ⟨⟨⟩, rfl⟩) (.refl _)), by
    rw [B.right.map_relabel, B.right_one, ← M.relabel_trans, Equiv.self_trans_symm,
      M.relabel_refl]⟩

/-- A map of Σ-objects out of a Σ-object that is empty in every arity. -/
def homOfIsEmpty {C D : SigmaObject.{u}} (h : ∀ n, IsEmpty (C.obj n)) : C ⟶ D :=
  ⟨fun n ↦ ⟨fun x ↦ ((h n).false x).elim, continuous_of_const fun x ↦ ((h n).false x).elim⟩,
    fun _ x ↦ ((h _).false x).elim⟩

theorem composition_empty_isEmpty (h : IsEmpty (A.obj 0)) (n : ℕ) :
    IsEmpty ((A.composition empty.{u}).obj n) :=
  ⟨fun x ↦ Quot.ind (β := fun _ ↦ False) (fun z ↦ by
    obtain ⟨⟨⟨k, js⟩, ρ⟩, a, d⟩ := z
    cases k with
    | zero => exact h.false a
    | succ k => exact PEmpty.elim (d 0)) x⟩

/-- The empty Σ-object as an `A`-bimodule when `A[0]` is empty. -/
def emptyBimodule (h : IsEmpty (A.obj 0)) : Bimodule hA empty.{u} where
  left := homOfIsEmpty (composition_empty_isEmpty h)
  right := homOfIsEmpty fun _ ↦ ⟨fun x ↦ Quot.ind (β := fun _ ↦ False)
    (fun z ↦ PEmpty.elim z.2.1) x⟩
  left_one _ := Subsingleton.elim (α := PEmpty) _ _
  right_one _ := Subsingleton.elim (α := PEmpty) _ _
  left_assoc := by intro _ _ _ _ _ _; exact Subsingleton.elim (α := PEmpty) _ _
  right_assoc := by intro _ _ _ _ _ _; exact Subsingleton.elim (α := PEmpty) _ _
  left_right := by intro _ _ _ _ _ _; exact Subsingleton.elim (α := PEmpty) _ _

/-- Degenerate: the empty Σ-object carries an `A`-bimodule structure iff `A[0]` is empty
(`ℓ` sends `A[0]` into `M[0]`). -/
theorem nonempty_bimodule_empty_iff : Nonempty (Bimodule hA empty.{u}) ↔ IsEmpty (A.obj 0) :=
  ⟨fun ⟨B⟩ ↦ ⟨fun a ↦ PEmpty.elim (B.left.app 0 (compositionMk (fun i : Fin 0 ↦ i.elim0) a
    (fun i ↦ i.elim0) (finCongr (by simp))))⟩, fun h ↦ ⟨emptyBimodule hA h⟩⟩

theorem compositionMap_id_id (C D : SigmaObject.{u}) :
    compositionMap (𝟙 C) (𝟙 D) = 𝟙 (C.composition D) :=
  SigmaObject.Hom.ext (funext fun _ ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind; rfl)

/-- A map of bimodules out of the regular bimodule `A` is determined by its value on `η`. -/
theorem regular_hom_ext {M : SigmaObject.{u}} {B : Bimodule hA M} (f g : (regular hA).Hom B)
    (h : f.hom.app 1 (hA.one.app 1 ⟨⟨⟩, rfl⟩) = g.hom.app 1 (hA.one.app 1 ⟨⟨⟩, rfl⟩)) :
    f = g := by
  have key : ∀ (φ : (regular hA).Hom B) {k : ℕ} (c : A.obj k),
      φ.hom.app k c = M.relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans
        finSigmaFinEquiv).symm (B.left.app _ (compositionMk (fun _ ↦ 1) c
          (fun _ ↦ φ.hom.app 1 (hA.one.app 1 ⟨⟨⟩, rfl⟩)) (.refl _))) := by
    intro φ k c
    have h1 := congrArg (fun ψ ↦ ψ.app _ (compositionMk (fun _ ↦ 1) c
      (fun _ ↦ hA.one.app 1 ⟨⟨⟩, rfl⟩) (.refl _))) φ.left_hom
    change φ.hom.app _ (hA.mul.app _ _) = B.left.app _ _ at h1
    rw [hA.mul_one, φ.hom.map_relabel] at h1
    calc φ.hom.app k c = M.relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans
          finSigmaFinEquiv).symm (M.relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans
          finSigmaFinEquiv) (φ.hom.app k c)) := by
          rw [← M.relabel_trans, Equiv.self_trans_symm, M.relabel_refl]
      _ = _ := congrArg _ h1
  exact Bimodule.Hom.ext (SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun c ↦ by
    rw [key f c, key g c, h]))

/-- Degenerate: the free bimodule on the empty Σ-object is empty in every arity `n ≠ 0`
(`A ∘ ∅ ∘ A = A[0]` in arity `0`). -/
theorem freeBimodule_empty_obj (F : FreeBimodule hA empty.{u}) {n : ℕ} (hn : n ≠ 0) :
    IsEmpty (F.M.obj n) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨z, -⟩ := (F.isHomeomorph n).bijective.2 x
  refine Quot.ind (β := fun _ ↦ False) (fun z ↦ ?_) z
  obtain ⟨⟨⟨k, js⟩, ρ⟩, a, d⟩ := z
  cases k with
  | zero => exact hn (by simpa using (Fin.equiv_iff_eq.mp ⟨ρ⟩).symm)
  | succ k => exact Quot.ind (β := fun _ ↦ False) (fun w ↦ w.2.1.elim) (d 0)

/-- Non-instance: `A` itself is never the free `A`-bimodule on `∅`, since `η ∈ A[1]`. -/
theorem regular_not_free_empty : ¬ ∃ F : FreeBimodule hA empty.{u}, F.M = A := by
  rintro ⟨F, hF⟩
  have h := freeBimodule_empty_obj hA F one_ne_zero
  rw [hF] at h
  exact h.false (hA.one.app 1 ⟨⟨⟩, rfl⟩)

theorem compositionMap_comp_compositionMap {C C' C'' D D' D'' : SigmaObject.{u}} (φ : C ⟶ C')
    (φ' : C' ⟶ C'') (ψ : D ⟶ D') (ψ' : D' ⟶ D'') :
    compositionMap φ ψ ≫ compositionMap φ' ψ' = compositionMap (φ ≫ φ') (ψ ≫ ψ') :=
  SigmaObject.Hom.ext (funext fun _ ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind; rfl)

/-- Characterisation (universal property, uniqueness half): two maps of bimodules out of a free
bimodule `F` on `K` that agree on the generators `ι : K → F` are equal. -/
theorem freeBimodule_hom_ext {K N : SigmaObject.{u}} (F : FreeBimodule hA K)
    {BN : Bimodule hA N} (f g : F.bimod.Hom BN) (h : F.ι ≫ f.hom = F.ι ≫ g.hom) : f = g := by
  have key : ∀ φ : F.bimod.Hom BN,
      (compositionMap (𝟙 A) (compositionMap F.ι (𝟙 A) ≫ F.bimod.right) ≫ F.bimod.left) ≫ φ.hom =
        compositionMap (𝟙 A) (compositionMap (F.ι ≫ φ.hom) (𝟙 A) ≫ BN.right) ≫ BN.left := by
    intro φ
    rw [Category.assoc, φ.left_hom, ← Category.assoc, compositionMap_comp_compositionMap,
      Category.comp_id, Category.assoc, φ.right_hom, ← Category.assoc,
      compositionMap_comp_compositionMap, Category.comp_id]
  have hfg := (key f).trans ((congrArg (fun ψ ↦ compositionMap (𝟙 A)
    (compositionMap ψ (𝟙 A) ≫ BN.right) ≫ BN.left) h).trans (key g).symm)
  refine Bimodule.Hom.ext (SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun x ↦ ?_))
  obtain ⟨z, rfl⟩ := (F.isHomeomorph n).bijective.2 x
  exact congrArg (fun ψ : _ ⟶ N ↦ ψ.app n z) hfg

/-- For every bimodule `M` and every `A`-algebra `X` the space `M ∘_A (X)` is an `A`-algebra through
the left action on `M`. -/
theorem nonempty_inducedAlgebra {M : SigmaObject.{u}} (B : Bimodule hA M) {X : TopCat.{u}}
    (θ : hA.Algebra X) : Nonempty (B.InducedAlgebra θ) :=
  ⟨inducedAlgebra B θ⟩

/-- `[a; y] ↦ θ(a; y)`, the map `A ∘_A (X) → X` of the regular bimodule. -/
def regularCounit {X : TopCat.{u}} (θ : hA.Algebra X) : C((regular hA).induced θ, X) :=
  ⟨Quot.lift (Quot.lift (fun z : Σ n, A.obj n × (Fin n → X) ↦ θ.act z.2.1 z.2.2) (by
      rintro ⟨n, c, y⟩ ⟨n', c', y'⟩ ⟨e, h, h'⟩
      change c = A.relabel e c' at h
      change y' = y ∘ e at h'
      change θ.act c y = θ.act c' y'
      rw [h, θ.act_relabel, h'])) (by
      rintro _ _ ⟨k, js, m, a, y, rfl, rfl⟩
      exact θ.act_mul js m a y),
    (isQuotientMap_inducedMk (regular hA) θ).continuous_iff.2 (continuous_sigma fun n ↦
      (WithGeneratedByTopology.continuous_from_iff _).2 (θ.continuous_act n))⟩

theorem regularCounit_mk {X : TopCat.{u}} (θ : hA.Algebra X) {n : ℕ} (a : A.obj n) (y : Fin n → X) :
    regularCounit hA θ (Quot.mk _ (analyticMk A a y)) = θ.act a y :=
  rfl

/-- `x ↦ [η; x]`, the map `X → A ∘_A (X)` of the regular bimodule. -/
def regularUnit {X : TopCat.{u}} [UCompactlyGeneratedSpace.{u} X]
    (θ : hA.Algebra X) : C(X, (regular hA).induced θ) :=
  ⟨fun x ↦ inducedMk (regular hA) θ 1
      (WithGeneratedByTopology.equiv.symm (hA.one.app 1 ⟨⟨⟩, rfl⟩, fun _ ↦ x)),
    ((isQuotientMap_inducedMk (regular hA) θ).continuous.comp continuous_sigmaMk).comp
      ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun K : CompHaus.{u} ↦ (K : Type u))
        fun x : X ↦ (hA.one.app 1 ⟨⟨⟩, rfl⟩, fun _ : Fin 1 ↦ x)).2 (by fun_prop))⟩

variable {X Y : TopCat.{u}} [UCompactlyGeneratedSpace.{u} X]

theorem regularCounit_unit (θ : hA.Algebra X) (x : X) :
    regularCounit hA θ (regularUnit hA θ x) = x :=
  θ.act_one _

theorem regularUnit_counit (θ : hA.Algebra X) (w : (regular hA).induced θ) :
    regularUnit hA θ (regularCounit hA θ w) = w := by
  induction w using Quot.ind with | mk w => ?_
  induction w using Quot.ind with | mk w => ?_
  obtain ⟨n, c, y⟩ := w
  have hE := hA.one_mul c
  set E := (Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin n).symm.trans finSigmaFinEquiv
  have h1 : Quot.mk ((regular hA).inducedRel θ) (analyticMk A (hA.mul.app _
      (compositionMk (fun _ : Fin 1 ↦ n) (hA.one.app 1 ⟨⟨⟩, rfl⟩) (fun _ ↦ c) (.refl _)))
        (y ∘ E.symm)) =
      Quot.mk _ (analyticMk A (hA.one.app 1 ⟨⟨⟩, rfl⟩) fun i ↦
        θ.act c fun l ↦ (y ∘ E.symm) (finSigmaFinEquiv ⟨i, l⟩)) :=
    Quot.sound ⟨1, fun _ ↦ n, _, fun _ ↦ c, y ∘ E.symm, rfl, rfl⟩
  have h2 : (fun i : Fin 1 ↦ θ.act c fun l ↦ (y ∘ E.symm) (finSigmaFinEquiv ⟨i, l⟩)) =
      fun _ ↦ θ.act c y := by
    funext i; congr 1; funext l; simp [E, Equiv.uniqueSigma_apply]
  rw [h2] at h1
  refine h1.symm.trans (congrArg (Quot.mk _) (Quot.sound ⟨E, ?_, ?_⟩))
  · exact hE
  · funext l; simp

/-- `A ∘_A (X) ≃ X` as spaces (a homeomorphism) for compactly generated `X`, the bimodule
`A` induces the identity on `A`-algebras. -/
theorem induced_regular_equiv (θ : hA.Algebra X) : Nonempty ((regular hA).induced θ ≃ₜ X) :=
  ⟨{ toFun := regularCounit hA θ
     invFun := regularUnit hA θ
     left_inv := regularUnit_counit hA θ
     right_inv := regularCounit_unit hA θ
     continuous_toFun := (regularCounit hA θ).continuous
     continuous_invFun := (regularUnit hA θ).continuous }⟩

/-- Every `k`-tuple of points of `M ∘_A (X)` is a tuple of generators `[mᵢ; y|ᵢ]` cut from one
concatenated `y`. -/
theorem induced_tuple_mk {M : SigmaObject.{u}} (B : Bimodule hA M) {X : TopCat.{u}}
    (θ : hA.Algebra X) {k : ℕ} (w : Fin k → B.induced θ) :
    ∃ (js : Fin k → ℕ) (m : ∀ i, M.obj (js i)) (y : Fin (∑ i, js i) → X),
      w = fun i ↦ Quot.mk (B.inducedRel θ)
        (analyticMk M (m i) fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩)) := by
  choose p hp using fun i ↦ exists_induced_eq B θ (w i)
  exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2.1, concat p, funext fun i ↦ (hp i).trans (by
    simp only [concat_apply]
    rfl)⟩

/-- Characterisation: the `A`-algebra structure on `M ∘_A (X)` induced by `ℓ` is unique. -/
theorem inducedAlgebra_unique {M : SigmaObject.{u}} (B : Bimodule hA M) {X : TopCat.{u}}
    (θ : hA.Algebra X) (S S' : B.InducedAlgebra θ) : S.toAlgebra = S'.toAlgebra := by
  have h : ∀ {k : ℕ} (a : A.obj k) (w : Fin k → B.induced θ), S.act a w = S'.act a w := by
    intro k a w
    obtain ⟨js, m, y, rfl⟩ := induced_tuple_mk hA B θ w
    exact (S.act_mk js a m y).trans (S'.act_mk js a m y).symm
  obtain ⟨⟨act, _, _, _, _⟩, _⟩ := S
  obtain ⟨⟨act', _, _, _, _⟩, _⟩ := S'
  obtain rfl : @act = @act' := funext fun k ↦ funext fun a ↦ funext fun w ↦ h a w
  rfl

/-- Test (as algebras): for every induced algebra structure of the regular bimodule on
`A ∘_A (X)`, `X` compactly generated, `[a; y] ↦ θ(a; y)` is a homeomorphism and a map of
`A`-algebras `A ∘_A (X) → X`. -/
theorem induced_regular_algebraHom (θ : hA.Algebra X) (S : (regular hA).InducedAlgebra θ) :
    ∃ f : S.toAlgebra.Hom θ, IsHomeomorph f.hom := by
  refine ⟨⟨regularCounit hA θ, fun a w ↦ ?_⟩, ?_⟩
  · obtain ⟨js, m, y, rfl⟩ := induced_tuple_mk hA (regular hA) θ w
    rw [S.act_mk]
    exact θ.act_mul js a m y
  · exact (Homeomorph.mk ⟨regularCounit hA θ, regularUnit hA θ, regularUnit_counit hA θ,
      regularCounit_unit hA θ⟩ (regularCounit hA θ).continuous
        (regularUnit hA θ).continuous).isHomeomorph

omit [UCompactlyGeneratedSpace.{u} X]

/-- The identity map of an `A`-algebra. -/
def algebraHomId (θ : hA.Algebra X) : θ.Hom θ :=
  ⟨ContinuousMap.id X, fun _ _ ↦ rfl⟩

/-- `M ∘_A (–)` preserves identities: `M ∘_A (id_X) = id`. -/
theorem inducedMap_id {M : SigmaObject.{u}} (B : Bimodule hA M) (θ : hA.Algebra X) :
    B.inducedMap (algebraHomId hA θ) = ContinuousMap.id _ :=
  ContinuousMap.ext fun w ↦ by
    obtain ⟨p, rfl⟩ := exists_induced_eq B θ w
    rfl

/-- Degenerate: a bimodule with every `M[n]` empty induces the empty space. -/
theorem induced_isEmpty {M : SigmaObject.{u}} (B : Bimodule hA M) (hM : ∀ n, IsEmpty (M.obj n))
    (θ : hA.Algebra X) : IsEmpty (B.induced θ) :=
  ⟨fun w ↦ (exists_induced_eq B θ w).elim fun p _ ↦ (hM p.1).false p.2.1⟩

/-- Degenerate: `hom(X, Y)[0] = map(X⁰, Y) ≃ Y`. -/
theorem hom_zero_equiv (X Y : TopCat.{u}) : Nonempty ((hom X Y).obj 0 ≃ Y) :=
  ⟨{ toFun := fun f ↦ f Fin.elim0
     invFun := fun y ↦ ⟨fun _ ↦ y, continuous_const.continuousGeneratedBy⟩
     left_inv := fun f ↦ ContinuousMapGeneratedBy.ext (funext fun _ ↦
       congrArg f (Subsingleton.elim _ _))
     right_inv := fun _ ↦ rfl }⟩

/-- For `X` locally compact Hausdorff, `hom(X, Y)[n]` is the space of continuous maps `Xⁿ → Y` with
the compact-open topology. -/
def homHomeomorph (X Y : TopCat.{u}) [LocallyCompactSpace X] [T2Space X] (n : ℕ) :
    (hom X Y).obj n ≃ₜ C(Fin n → X, Y) where
  toFun f := ⟨f, continuous_from_uCompactlyGeneratedSpace _ fun S g ↦ f.prop (i := S) g⟩
  invFun f := ⟨f, f.continuous.continuousGeneratedBy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ContinuousMap.continuous_compactOpen.2 fun K hK U hU ↦ by
    have := isCompact_iff_compactSpace.1 hK
    have h := ContinuousMapGeneratedBy.continuous_precomp (X := fun K : CompHaus.{u} ↦ (K : Type u))
      (T := Y) (i := CompHaus.of K) ⟨Subtype.val, continuous_subtype_val⟩
    simpa [Set.MapsTo] using (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU).preimage h
  continuous_invFun := ContinuousMapGeneratedBy.continuous_iff.2 fun S g ↦
    ContinuousMap.continuous_precomp g

/-- Agreement: for `X` locally compact Hausdorff, `hom(X, X)` is the Σ-object underlying Rezk's
endomorphism operad `End(X)`. -/
theorem exists_hom_self_iso_end (X : TopCat.{u}) [LocallyCompactSpace X] [T2Space X] :
    ∃ e : hom X X ≅ (UnreducedOperad.End X).toSigmaObject, ∀ n f,
      e.hom.app n f = homHomeomorph X X n f :=
  ⟨⟨⟨fun n ↦ ⟨_, (homHomeomorph X X n).continuous⟩, fun _ _ ↦ rfl⟩,
    ⟨fun n ↦ ⟨_, (homHomeomorph X X n).symm.continuous⟩, fun _ _ ↦ rfl⟩, rfl, rfl⟩, fun _ _ ↦ rfl⟩

/-- For all `A`-algebras `X` and `Y` the Σ-object `hom(X, Y)` is an `A`-bimodule. -/
theorem nonempty_homBimodule (θX : hA.Algebra X) (θY : hA.Algebra Y) :
    Nonempty (HomBimodule θX θY) :=
  ⟨homBimodule θX θY⟩

/-- Two maps out of `C ∘ D` agree once they agree on the generators `[c; d₁, …, dₖ]`. -/
theorem composition_hom_ext {C D E : SigmaObject.{u}} {φ ψ : C.composition D ⟶ E}
    (h : ∀ {k : ℕ} (js : Fin k → ℕ) (c : C.obj k) (d : ∀ i, D.obj (js i)),
      φ.app _ (compositionMk js c d (.refl _)) = ψ.app _ (compositionMk js c d (.refl _))) :
    φ = ψ := by
  refine SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun z ↦ ?_)
  induction z using Quot.ind with | mk z => ?_
  obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
  change φ.app n ((C.composition D).relabel ρ (compositionMk js c d (.refl _))) =
    ψ.app n ((C.composition D).relabel ρ (compositionMk js c d (.refl _)))
  rw [φ.map_relabel, ψ.map_relabel, h]

/-- The actions on `hom(X, Y)` are determined by the algebras. -/
theorem homBimodule_unique {θX : hA.Algebra X} {θY : hA.Algebra Y} (H H' : HomBimodule θX θY) :
    H.left = H'.left ∧ H.right = H'.right :=
  ⟨composition_hom_ext fun js a f ↦ ContinuousMapGeneratedBy.ext (funext fun x ↦
      (H.left_apply js a f x).trans (H'.left_apply js a f x).symm),
    composition_hom_ext fun js f a ↦ ContinuousMapGeneratedBy.ext (funext fun x ↦
      (H.right_apply js f a x).trans (H'.right_apply js f a x).symm)⟩

theorem continuous_app_compositionMk {C D E : SigmaObject.{u}} (φ : C.composition D ⟶ E) {k : ℕ}
    (js : Fin k → ℕ) : Continuous fun z : C.obj k × (∀ i, D.obj (js i)) ↦
      φ.app _ (compositionMk js z.1 z.2 (.refl _)) :=
  (φ.app _).continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_id))

/-- A bimodule is one in compactly generated spaces. -/
theorem exists_kBimodule {M : SigmaObject.{u}} (B : Bimodule hA M) :
    ∃ K : KBimodule hA M, K.left = discreteMap B.left ∧ K.right = discreteMap B.right :=
  ⟨{ left := discreteMap B.left
     right := discreteMap B.right
     left_one := B.left_one
     right_one := B.right_one
     left_assoc := B.left_assoc
     right_assoc := B.right_assoc
     left_right := B.left_right
     kContinuous_left js := (continuous_app_compositionMk B.left js).continuousGeneratedBy
     kContinuous_right js := (continuous_app_compositionMk B.right js).continuousGeneratedBy },
    rfl, rfl⟩

/-- A map `C ∘ D → E` of the discrete Σ-objects is one of the Σ-objects when it is continuous on
generators. -/
def homOfDiscrete {C D E : SigmaObject.{u}}
    (φ : (discrete C).composition (discrete D) ⟶ discrete E)
    (h : ∀ {k : ℕ} (js : Fin k → ℕ), Continuous[_, E.top _] fun z : C.obj k × (∀ i, D.obj (js i)) ↦
      φ.app _ (compositionMk (C := discrete C) js z.1 z.2 (.refl _))) : C.composition D ⟶ E where
  app n := ⟨φ.app n, continuous_coinduced_dom.2 (continuous_sigma fun x ↦
    ((E.continuous_relabel x.2).comp (h x.1.2)).congr fun z ↦
      (φ.map_relabel x.2 (compositionMk (C := discrete C) x.1.2 z.1 z.2 (.refl _))).symm)⟩
  map_relabel := φ.map_relabel

theorem discreteMap_homOfDiscrete {C D E : SigmaObject.{u}}
    (φ : (discrete C).composition (discrete D) ⟶ discrete E)
    (h : ∀ {k : ℕ} (js : Fin k → ℕ), Continuous[_, E.top _] fun z : C.obj k × (∀ i, D.obj (js i)) ↦
      φ.app _ (compositionMk (C := discrete C) js z.1 z.2 (.refl _))) :
    φ = discreteMap (homOfDiscrete φ h) :=
  SigmaObject.Hom.ext (funext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl)

/-- A bimodule in compactly generated spaces is a bimodule when the ordinary products of its spaces
with those of the operad are compactly generated. -/
theorem exists_bimodule {M : SigmaObject.{u}} (K : KBimodule hA M)
    (hl : ∀ {k : ℕ} (js : Fin k → ℕ), UCompactlyGeneratedSpace.{u} (A.obj k × ∀ i, M.obj (js i)))
    (hr : ∀ {k : ℕ} (js : Fin k → ℕ), UCompactlyGeneratedSpace.{u} (M.obj k × ∀ i, A.obj (js i))) :
    ∃ B : Bimodule hA M, K.left = discreteMap B.left ∧ K.right = discreteMap B.right := by
  have l {k : ℕ} (js : Fin k → ℕ) := continuous_from_uCompactlyGeneratedSpace _ fun S g ↦
    K.kContinuous_left js (i := S) g
  have r {k : ℕ} (js : Fin k → ℕ) := continuous_from_uCompactlyGeneratedSpace _ fun S g ↦
    K.kContinuous_right js (i := S) g
  exact ⟨{ left := homOfDiscrete K.left l
           right := homOfDiscrete K.right r
           left_one := K.left_one
           right_one := K.right_one
           left_assoc := K.left_assoc
           right_assoc := K.right_assoc
           left_right := K.left_right },
    discreteMap_homOfDiscrete _ l, discreteMap_homOfDiscrete _ r⟩

section Adjunction

variable {hA} {M : SigmaObject.{u}} {B : Bimodule hA M} {θX : hA.Algebra X} {θY : hA.Algebra Y}

/-- The map `[m; y] ↦ φ(m)(y)` on `M ∘_A (X)` of a map of bimodules `φ : M → hom(X, Y)`. -/
def ofBimoduleMap (φ : M ⟶ hom X Y) (H : HomBimodule θX θY)
    (h : ∀ {k : ℕ} (js : Fin k → ℕ) (m : M.obj k) (a : ∀ i, A.obj (js i)),
      φ.app _ (B.right.app _ (compositionMk js m a (.refl _))) =
        H.right.app _ (compositionMk (D := discrete A) js (φ.app _ m) a (.refl _))) :
    C(B.induced θX, Y) :=
  ⟨Quot.lift (Quot.lift (fun z : Σ n, M.obj n × (Fin n → X) ↦ φ.app z.1 z.2.1 z.2.2) (by
      rintro ⟨n, c, y⟩ ⟨n', c', y'⟩ ⟨e, h, h'⟩
      change c = M.relabel e c' at h
      change y' = y ∘ e at h'
      change φ.app n c y = φ.app n' c' y'
      rw [h, φ.map_relabel, h']
      rfl)) (by
      rintro _ _ ⟨k, js, m, a, y, rfl, rfl⟩
      change φ.app _ (B.right.app _ (compositionMk js m a (.refl _))) y = φ.app _ m _
      rw [h]
      exact H.right_apply js (φ.app _ m) a y),
    (isQuotientMap_inducedMk B θX).continuous_iff.2 (continuous_sigma fun n ↦
      (WithGeneratedByTopology.continuous_from_iff _).2 (ContinuousMapGeneratedBy.ev.prop.comp
        (Continuous.continuousGeneratedBy (g := fun z : M.obj n × (Fin n → X) ↦
          (z.2, φ.app n z.1)) (by fun_prop))))⟩

variable [∀ n, UCompactlyGeneratedSpace.{u} (M.obj n)]

/-- The map `m ↦ (y ↦ f[m; y])` of Σ-objects `M → hom(X, Y)` of a map `f : M ∘_A (X) → Y`. -/
def toHom (f : C(B.induced θX, Y)) : M ⟶ hom X Y where
  app n :=
    let c := ContinuousMapGeneratedBy.curryEquiv (X := fun K : CompHaus.{u} ↦ (K : Type u))
      (Y := Fin n → X) (Z := M.obj n) (T := Y)
      ⟨fun z ↦ f (Quot.mk _ (analyticMk M z.2 z.1)),
        (f.continuous.comp ((isQuotientMap_inducedMk B θX).continuous.comp
          continuous_sigmaMk)).continuousGeneratedBy.comp
          ((WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy _ (M.obj n × _)).prop.comp
            continuous_swap.continuousGeneratedBy)⟩
    ⟨c, (IsGeneratedBy.continuous_iff (fun K : CompHaus.{u} ↦ (K : Type u)) _).2 c.prop⟩
  map_relabel e _ := ContinuousMapGeneratedBy.ext (funext fun _ ↦
    congrArg f (congrArg (Quot.mk _) (analyticMk_eq_iff.2 ⟨e, rfl, rfl⟩)))

/-- Rezk's adjunction (23.3): maps of `A`-algebras `M ∘_A (X) → Y` are maps of `A`-bimodules
`M → hom(X, Y)`, for bimodules `M` of compactly generated spaces. -/
theorem exists_adjunction (S : B.InducedAlgebra θX) (H : HomBimodule θX θY) :
    ∃ e : S.toAlgebra.Hom θY ≃ {φ : M ⟶ hom X Y //
        (∀ {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (m : ∀ i, M.obj (js i)),
          φ.app _ (B.left.app _ (compositionMk js a m (.refl _))) =
            H.left.app _ (compositionMk (C := discrete A) js a (fun i ↦ φ.app _ (m i)) (.refl _))) ∧
        ∀ {k : ℕ} (js : Fin k → ℕ) (m : M.obj k) (a : ∀ i, A.obj (js i)),
          φ.app _ (B.right.app _ (compositionMk js m a (.refl _))) =
            H.right.app _ (compositionMk (D := discrete A) js (φ.app _ m) a (.refl _))},
      ∀ f n m x, (e f).1.app n m x = f.hom (Quot.mk _ (analyticMk M m x)) := by
  refine ⟨{ toFun f := ⟨toHom f.hom, fun js a m ↦ ContinuousMapGeneratedBy.ext (funext fun x ↦ ?_),
              fun js m a ↦ ContinuousMapGeneratedBy.ext (funext fun x ↦ ?_)⟩
            invFun φ := ⟨ofBimoduleMap φ.1 H φ.2.2, fun a w ↦ ?_⟩
            left_inv f := Algebra.Hom.ext (ContinuousMap.ext fun w ↦ ?_)
            right_inv φ := Subtype.ext (SigmaObject.Hom.ext (funext fun n ↦
              ContinuousMap.ext fun m ↦ rfl)) }, fun _ _ _ _ ↦ rfl⟩
  · refine Eq.trans ?_ (H.left_apply js a (fun i ↦ (toHom f.hom).app _ (m i)) x).symm
    exact (congrArg f.hom (S.act_mk js a m x).symm).trans (f.hom_act a _)
  · refine Eq.trans ?_ (H.right_apply js ((toHom f.hom).app _ m) a x).symm
    exact congrArg f.hom (Quot.sound ⟨_, js, m, a, x, rfl, rfl⟩)
  · obtain ⟨js, m, y, rfl⟩ := induced_tuple_mk hA B θX w
    rw [S.act_mk]
    exact (congrArg (fun g : (hom X Y).obj _ ↦ g y) (φ.2.1 js a m)).trans
      (H.left_apply js a (fun i ↦ φ.1.app _ (m i)) y)
  · obtain ⟨p, rfl⟩ := exists_induced_eq B θX w
    rfl

end Adjunction

end SigmaObject.CompMonoid.Sanity

namespace SigmaObject.CompMonoid.Sanity

universe u

open CategoryTheory Opposite Topology ComplementaryLemmas.OperadBimodule
open scoped BigOperators

/-- The Σ-object of the commutative operad `Com`: a point in every arity. -/
def comSeq : SigmaObject.{0} where
  obj _ := PUnit
  relabel _ := id
  continuous_relabel _ := continuous_id
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

/-- The commutative operad `Com` as a `∘`-monoid. -/
def comMonoid : comSeq.CompMonoid where
  one := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩
  mul := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ _ _ := rfl

/-- The space `𝔹 = {f, t}` (discrete). -/
def boolTop : TopCat.{0} := TopCat.of Bool

instance : DiscreteTopology boolTop := inferInstanceAs (DiscreteTopology Bool)

instance (n : ℕ) : DiscreteTopology (comSeq.obj n) := inferInstanceAs (DiscreteTopology PUnit)

/-- `y₁ ∧ ⋯ ∧ yₖ`. -/
def allTrue {k : ℕ} (y : Fin k → Bool) : Bool :=
  decide (∀ i, y i = true)

theorem allTrue_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (y : Fin n → Bool) :
    allTrue (y ∘ e) = allTrue y :=
  decide_eq_decide.mpr ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

theorem allTrue_sigma {k : ℕ} (js : Fin k → ℕ) (y : Fin (∑ i, js i) → Bool) :
    allTrue y = allTrue fun i ↦ allTrue fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩) := by
  refine decide_eq_decide.mpr ⟨fun h i ↦ decide_eq_true fun l ↦ h _, fun h m ↦ ?_⟩
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  exact of_decide_eq_true (h i) l

/-- `({f, t}, ∧)` as an algebra over `Com`: `θ(∗; y₁, …, yₖ) = y₁ ∧ ⋯ ∧ yₖ`. -/
def boolAlg : comMonoid.Algebra boolTop where
  act _ y := allTrue y
  continuous_act _ := continuous_of_discreteTopology.continuousGeneratedBy
  act_relabel e _ y := (allTrue_comp_equiv e y).symm
  act_one y := by
    have key : ∀ b : Fin 1 → Bool, allTrue b = b 0 := fun b ↦ by
      cases h : b 0 <;> simp [allTrue, Fin.forall_fin_one, h]
    exact key y
  act_mul js _ _ y := allTrue_sigma js y

/-- The induced `Com`-algebra structure on `Com ∘_Com (𝔹)` (regular bimodule, `X = ({f, t}, ∧)`):
`θ'(∗; [∗; y₁], …, [∗; yₖ]) = [∗; y₁, …, yₖ]`, i.e. `∧` on `Com ∘_Com (𝔹) ≅ 𝔹`. -/
noncomputable def boolInduced : (regular comMonoid).InducedAlgebra boolAlg :=
  inducedAlgebra (regular comMonoid) boolAlg

/-- The coequalizer identifies something: in `Com ∘_Com (𝔹)`, `[μ(∗; ∗); t, t]` (arity `2`) and
`[∗; θ(∗; t, t)]` (arity `1`) are distinct points of `F_Com(𝔹)` with the same image. -/
theorem not_injective_quot_inducedRel :
    ¬ Function.Injective (Quot.mk ((regular comMonoid).inducedRel boolAlg)) := fun h ↦ by
  have e := congrArg (Quot.lift (fun z : Σ n, comSeq.obj n × (Fin n → boolTop) ↦ z.1)
    fun _ _ ⟨e, _, _⟩ ↦ (Fin.equiv_iff_eq.mp ⟨e⟩).symm)
    (h (Quot.sound ⟨1, fun _ ↦ 2, PUnit.unit, fun _ ↦ PUnit.unit, fun _ ↦ true, rfl, rfl⟩))
  change ∑ _i : Fin 1, 2 = 1 at e
  simp at e

section hom

variable {A : SigmaObject.{u}} {hA : A.CompMonoid} {X : TopCat.{u}}

/-- The operation `θ(a; –)` of an `A`-algebra. -/
def actMap (θ : hA.Algebra X) {n : ℕ} (a : A.obj n) : (hom X X).obj n :=
  ⟨θ.act a, (θ.continuous_act n).comp (f := fun x ↦ (a, x))
    (Continuous.prodMk_right a).continuousGeneratedBy⟩

/-- The map of `A`-bimodules `A → hom(X, X)`, `a ↦ θ(a; –)`, of an `A`-algebra `X`. -/
def actHom (θ : hA.Algebra X) :
    (regular (discreteMonoid hA)).Hom (homBimodule θ θ).toBimodule where
  hom := ⟨fun _ ↦ ⟨actMap θ, continuous_of_discreteTopology⟩, fun e a ↦
    ContinuousMapGeneratedBy.ext (funext fun y ↦ θ.act_relabel e a y)⟩
  left_hom := composition_hom_ext fun js a b ↦
    ContinuousMapGeneratedBy.ext (funext fun x ↦ θ.act_mul js a b x)
  right_hom := composition_hom_ext fun js a b ↦
    ContinuousMapGeneratedBy.ext (funext fun x ↦ θ.act_mul js a b x)

end hom

/-- `hom(𝔹, 𝔹) = End(𝔹)` as a `Com`-bimodule over the algebra `({f, t}, ∧)` (Rezk §23.2,
example 3, `X = Y = 𝔹`). -/
def boolHomBimodule : CompMonoid.HomBimodule boolAlg boolAlg :=
  homBimodule boolAlg boolAlg

/-- The `Com`-bimodule `End(𝔹) = hom(𝔹, 𝔹)`, `ℓ[∗; f₁, …, fₖ] = f₁ ∧ ⋯ ∧ fₖ` on blocks and
`r[f; ∗, …, ∗] = f(∧, …, ∧)` (Rezk §23.2, example 3). -/
def boolEndBimodule :
    CompMonoid.Bimodule (discreteMonoid comMonoid) (discrete (hom boolTop boolTop)) :=
  boolHomBimodule.toBimodule

/-- The bimodule map `Com → End(𝔹)`, `∗ ↦ ∧`, of the algebra `({f, t}, ∧)`. -/
def boolActHom : (regular (discreteMonoid comMonoid)).Hom boolEndBimodule :=
  actHom boolAlg

/-- `y₁ ∨ ⋯ ∨ yₖ`. -/
def anyTrue {k : ℕ} (y : Fin k → Bool) : Bool :=
  decide (∃ i, y i = true)

theorem anyTrue_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (y : Fin n → Bool) :
    anyTrue (y ∘ e) = anyTrue y :=
  decide_eq_decide.mpr ⟨fun ⟨i, h⟩ ↦ ⟨e i, h⟩, fun ⟨i, h⟩ ↦ ⟨e.symm i, by simpa using h⟩⟩

theorem anyTrue_sigma {k : ℕ} (js : Fin k → ℕ) (y : Fin (∑ i, js i) → Bool) :
    anyTrue y = anyTrue fun i ↦ anyTrue fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩) := by
  refine decide_eq_decide.mpr ⟨fun ⟨m, h⟩ ↦ ?_, fun ⟨i, h⟩ ↦ ?_⟩
  · obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
    exact ⟨i, decide_eq_true ⟨l, h⟩⟩
  · obtain ⟨l, hl⟩ := of_decide_eq_true h
    exact ⟨_, hl⟩

theorem not_allTrue {k : ℕ} (y : Fin k → Bool) : (!allTrue y) = anyTrue fun i ↦ !y i := by
  unfold allTrue anyTrue
  by_cases h : ∀ i, y i = true
  · rw [decide_eq_true h]
    exact (decide_eq_false fun ⟨i, hi⟩ ↦ by simp [h i] at hi).symm
  · rw [decide_eq_false h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (decide_eq_true ⟨i, by simpa using hi⟩).symm

/-- `({f, t}, ∨)` as an algebra over `Com`: `θ(∗; y₁, …, yₖ) = y₁ ∨ ⋯ ∨ yₖ`. -/
def boolOrAlg : comMonoid.Algebra boolTop where
  act _ y := anyTrue y
  continuous_act _ := continuous_of_discreteTopology.continuousGeneratedBy
  act_relabel e _ y := (anyTrue_comp_equiv e y).symm
  act_one y := by
    have key : ∀ b : Fin 1 → Bool, anyTrue b = b 0 := fun b ↦ by
      cases h : b 0 <;> simp [anyTrue, Fin.exists_fin_one, h]
    exact key y
  act_mul js _ _ y := anyTrue_sigma js y

/-- The `Com`-algebra map `¬ : ({f, t}, ∧) → ({f, t}, ∨)` (De Morgan). -/
def boolNotHom : boolAlg.Hom boolOrAlg where
  hom := ⟨fun b : Bool ↦ !b, continuous_of_discreteTopology⟩
  hom_act _ y := not_allTrue y

/-- Negation is a map of `Com`-algebras from `({f, t}, ∧)` to `({f, t}, ∨)`. -/
theorem exists_algebraHom_not : ∃ f : boolAlg.Hom boolOrAlg, ∀ b, f.hom b = !b :=
  ⟨boolNotHom, fun _ ↦ rfl⟩

/-- Non-instance: negation is not a map of `Com`-algebras `({f, t}, ∧) → ({f, t}, ∧)`: it does not
preserve the nullary operation `θ(∗) = t`. -/
theorem not_exists_algebraHom_not_self : ¬ ∃ f : boolAlg.Hom boolAlg, ∀ b, f.hom b = !b := by
  rintro ⟨f, hf⟩
  have h := f.hom_act (n := 0) PUnit.unit Fin.elim0
  have e : ∀ y : Fin 0 → Bool, allTrue y = true := fun _ ↦ decide_eq_true fun i ↦ i.elim0
  change f.hom (allTrue (Fin.elim0 : Fin 0 → Bool)) = allTrue (f.hom ∘ Fin.elim0) at h
  rw [e, e] at h
  exact Bool.false_ne_true ((hf true).symm.trans h)

/-- Maps of `Com`-algebras need not be injective: the constant map at `t` is an endomorphism of
`({f, t}, ∧)`, since `t ∧ ⋯ ∧ t = t`. -/
theorem exists_algebraHom_not_injective :
    ∃ f : boolAlg.Hom boolAlg, ¬ Function.Injective f.hom :=
  ⟨⟨ContinuousMap.const _ true, fun {n} _ _ ↦
    (decide_eq_true (p := ∀ _i : Fin n, (true : Bool) = true) fun _ ↦ rfl).symm⟩,
    fun h ↦ Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)⟩

/-- Two `Com`-bimodule structures on `hom(𝔹, 𝔹)` with the same left action (`Y = (𝔹, ∧)`) and
different right actions (`X = (𝔹, ∧)`, resp. `X = (𝔹, ∨)`). -/
theorem boolEnd_right_ne :
    boolHomBimodule.right ≠ (homBimodule boolOrAlg boolAlg).right := by
  intro h
  let f : (hom boolTop boolTop).obj 1 :=
    ⟨fun y ↦ y 0, continuous_of_discreteTopology.continuousGeneratedBy⟩
  let x : Fin (∑ _i : Fin 1, 2) → Bool := fun m ↦ decide (m = finSigmaFinEquiv ⟨0, 0⟩)
  have h1 := congrArg (fun ψ : (discrete (hom boolTop boolTop)).composition (discrete comSeq) ⟶
    discrete (hom boolTop boolTop) ↦ ContinuousMapGeneratedBy.toFun (ψ.app _
      (compositionMk (fun _ : Fin 1 ↦ 2) f (fun _ ↦ PUnit.unit) (.refl _))) x) h
  replace h1 := ((boolHomBimodule.right_apply (fun _ : Fin 1 ↦ 2) f (fun _ ↦ PUnit.unit)
    x).symm.trans h1).trans ((homBimodule boolOrAlg boolAlg).right_apply (fun _ : Fin 1 ↦ 2) f
      (fun _ ↦ PUnit.unit) x)
  change allTrue (fun l ↦ x (finSigmaFinEquiv ⟨0, l⟩)) =
    anyTrue (fun l ↦ x (finSigmaFinEquiv ⟨0, l⟩)) at h1
  simp [x, allTrue, anyTrue, Fin.forall_fin_two] at h1

/-- Non-instance: the identity of `hom(𝔹, 𝔹)` is not a map of `Com`-bimodules from the bimodule
built on `X = (𝔹, ∧)` to the one built on `X = (𝔹, ∨)`: it commutes with `ℓ` but not with `r`. -/
theorem not_exists_bimoduleHom_id :
    ¬ ∃ f : boolEndBimodule.Hom (homBimodule boolOrAlg boolAlg).toBimodule,
      f.hom = 𝟙 (discrete (hom boolTop boolTop)) := by
  rintro ⟨f, hf⟩
  have h := f.right_hom
  rw [hf, compositionMap_id_id, Category.comp_id, Category.id_comp] at h
  exact boolEnd_right_ne h

end SigmaObject.CompMonoid.Sanity

namespace UnreducedOperad.Sanity

universe u

open CategoryTheory Opposite Topology ComplementaryLemmas.OperadBimodule
open scoped BigOperators

/-- The identity map of an operad. -/
def idHom (B : UnreducedOperad.{u}) : B.Hom B :=
  ⟨fun _ ↦ .id _, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The trivial coefficient system `id : B → B` (every fibre the zero group). -/
def trivialSystem (B : UnreducedOperad.{u}) : B.CoefficientSystem where
  N := B
  p := idHom B
  zero := idHom B
  neg := idHom B
  add x _ := x
  p_zero _ _ := rfl
  p_neg _ _ := rfl
  p_add _ _ _ := rfl
  continuousOn_add _ := continuous_fst.continuousOn
  relabel_add _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ _ := rfl
  add_assoc _ _ _ _ _ := rfl
  add_comm _ _ h := h
  zero_add _ := rfl
  neg_add_cancel _ := rfl

/-- Degenerate: every operad `B` carries the trivial coefficient system `B → B`. -/
theorem trivialSystem_exists (B : UnreducedOperad.{u}) : ∃ N : B.CoefficientSystem, N.N = B :=
  ⟨{ trivialSystem B with }, rfl⟩

/-- Fibrewise cancellation: `x + y = x + z` with `x, y, z` over one point forces `y = z`. -/
theorem add_left_cancel {B : UnreducedOperad.{u}} (N : B.CoefficientSystem) {n : ℕ}
    {x y z : N.N.ops n} (hy : N.p.app n x = N.p.app n y) (hz : N.p.app n x = N.p.app n z)
    (h : N.add x y = N.add x z) : y = z := by
  have key : ∀ w, N.p.app n x = N.p.app n w → N.add (N.neg.app n x) (N.add x w) = w := by
    intro w hw
    rw [← N.add_assoc _ _ _ (N.p_neg n x) hw, N.neg_add_cancel, hw]
    exact N.zero_add w
  rw [← key y hy, ← key z hz, h]

/-- The unit of `N` is the zero of its fibre: `1 + 1 = 1` in `N[1]`. -/
theorem add_one_one {B : UnreducedOperad.{u}} (N : B.CoefficientSystem) :
    N.add N.N.one N.N.one = N.N.one := by
  rw [← N.zero.map_one]
  simpa only [N.p_zero] using N.zero_add (N.zero.app 1 B.one)

/-- Degenerate: Quillen cohomology with trivial coefficients vanishes in every degree. -/
theorem quillenCohomology_trivial {A B : UnreducedOperad.{u}} [∀ n, DiscreteTopology (A.ops n)]
    (f : A.Hom B) (r : A.CofibrantResolution) (s : ℕ) :
    Limits.IsZero (quillenCohomology f r (trivialSystem B) s) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  have : Subsingleton (QuillenCochain (r.res.level (op (SimplexCategory.mk s))) (trivialSystem B)
      ((r.π.app (op (SimplexCategory.mk s))).comp f)) :=
    ⟨fun g h ↦ QuillenCochain.ext (funext fun n ↦ ContinuousMap.ext fun x ↦
      (g.over n x).trans (h.over n x).symm)⟩
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (QuillenCochain
    (r.res.level (op (SimplexCategory.mk s))) (trivialSystem B)
    ((r.π.app (op (SimplexCategory.mk s))).comp f)))

/-- The commutative operad `Com` as an (unreduced) operad: a point in every arity. -/
def comOp : UnreducedOperad.{0} where
  ops _ := PUnit
  one := PUnit.unit
  relabel _ := id
  comp _ _ _ := PUnit.unit
  continuous_relabel _ := continuous_id
  continuous_comp _ := continuous_const
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  comp_assoc _ _ _ _ _ := rfl
  comp_relabel_left _ _ _ _ := rfl
  comp_relabel_right _ _ _ _ _ := rfl

theorem sum_finSigmaFinEquiv {M : Type*} [AddCommMonoid M] {k : ℕ} (js : Fin k → ℕ)
    (e : Fin (∑ i, js i) → M) :
    ∑ m, e m = ∑ i, ∑ l, e (finSigmaFinEquiv ⟨i, l⟩) :=
  (Equiv.sum_comp finSigmaFinEquiv e).symm.trans (Fintype.sum_sigma _)

/-- The operad `ℤ`: `ℤ` (discrete) in every arity, trivial `Σ`-action, unit `0`,
`γ(c; d₁, …, dₖ) = c + d₁ + ⋯ + dₖ`. -/
def intOp : UnreducedOperad.{0} where
  ops _ := ℤ
  one := (0 : ℤ)
  relabel _ := id
  comp _ c d := (c : ℤ) + ∑ i, (d i : ℤ)
  continuous_relabel _ := continuous_id
  continuous_comp _ := by
    change Continuous fun p : ℤ × (_ → ℤ) ↦ p.1 + ∑ i, p.2 i
    exact continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    change (0 : ℤ) + ∑ _i : Fin 1, (c : ℤ) = c
    simp
  comp_one c := by
    change (c : ℤ) + ∑ _i : Fin _, (0 : ℤ) = c
    simp
  comp_assoc js ls c d e := by
    change ((c : ℤ) + ∑ i, (d i : ℤ)) + ∑ m, (e m : ℤ) =
      (c : ℤ) + ∑ i, ((d i : ℤ) + ∑ l, (e (finSigmaFinEquiv ⟨i, l⟩) : ℤ))
    rw [Finset.sum_add_distrib, add_assoc, sum_finSigmaFinEquiv js (fun m ↦ (e m : ℤ))]
  comp_relabel_left σ js c d := by
    change (c : ℤ) + ∑ i, (d i : ℤ) = (c : ℤ) + ∑ i, (d (σ i) : ℤ)
    rw [Equiv.sum_comp σ (fun i ↦ (d i : ℤ))]
  comp_relabel_right _ _ _ _ _ := rfl

instance (n : ℕ) : AddCommGroup (intOp.ops n) := inferInstanceAs (AddCommGroup ℤ)

instance (n : ℕ) : DiscreteTopology (intOp.ops n) := inferInstanceAs (DiscreteTopology ℤ)

/-- The identity map of `Com`. -/
def comId : comOp.Hom comOp :=
  ⟨fun _ ↦ .id _, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The coefficient system `ℤ → Com` for `Com`: the projection `p`, zero section `∗ ↦ 0`,
inverse `x ↦ −x`, fibrewise addition `+` (each fibre the group `ℤ`). -/
def intSystem : comOp.CoefficientSystem where
  N := intOp
  p := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  zero := ⟨fun _ ↦ ContinuousMap.const _ (0 : ℤ), rfl, fun _ _ ↦ rfl, fun js _ _ ↦ by
    change (0 : ℤ) = 0 + ∑ _i : Fin _, (0 : ℤ)
    simp⟩
  neg := ⟨fun _ ↦ ⟨fun x ↦ -x, continuous_of_discreteTopology⟩, neg_zero, fun _ _ ↦ rfl,
    fun js c d ↦ by
      revert c d
      intro (c : ℤ) (d : ∀ _, ℤ)
      change -(c + ∑ i, d i) = -c + ∑ i, -d i
      rw [Finset.sum_neg_distrib, neg_add]⟩
  add x y := x + y
  p_zero _ _ := rfl
  p_neg _ _ := rfl
  p_add _ _ _ := rfl
  continuousOn_add _ := continuous_of_discreteTopology.continuousOn
  relabel_add _ _ _ _ := rfl
  comp_add js c c' d d' _ _ := by
    revert c c' d d'
    intro (c : ℤ) (c' : ℤ) (d : ∀ _, ℤ) (d' : ∀ _, ℤ) _ _
    change (c + c') + ∑ i, (d i + d' i) = (c + ∑ i, d i) + (c' + ∑ i, d' i)
    rw [Finset.sum_add_distrib]
    abel
  add_assoc x y z _ _ := add_assoc x y z
  add_comm x y _ := add_comm x y
  zero_add x := zero_add x
  neg_add_cancel x := neg_add_cancel x

/-- The Quillen cochain `Com → ℤ` over `Com`, `x ↦ arity(x) − 1` (additive under `γ`:
`Σ jᵢ − 1 = (k − 1) + Σ (jᵢ − 1)`). -/
def arityCochain : UnreducedOperad.QuillenCochain comOp intSystem comId where
  app n := (ContinuousMap.const (comOp.ops n) ((n : ℤ) - 1) : C(comOp.ops n, ℤ))
  map_one := by
    change ((1 : ℕ) : ℤ) - 1 = 0
    simp
  map_relabel e _ := by
    obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
    rfl
  map_comp js _ _ := by
    change ((∑ i, js i : ℕ) : ℤ) - 1 = ((_ : ℕ) : ℤ) - 1 + ∑ i, (((js i : ℕ) : ℤ) - 1)
    push_cast
    rw [Finset.sum_sub_distrib]
    simp
  over _ _ := rfl

/-- The operad `ℝ`: `ℝ` (usual topology) in every arity, trivial `Σ`-action, unit `0`,
`γ(c; d₁, …, dₖ) = c + d₁ + ⋯ + dₖ`. -/
def realOp : UnreducedOperad.{0} where
  ops _ := ℝ
  one := (0 : ℝ)
  relabel _ := id
  comp _ c d := (c : ℝ) + ∑ i, (d i : ℝ)
  continuous_relabel _ := continuous_id
  continuous_comp _ := by
    change Continuous fun p : ℝ × (_ → ℝ) ↦ p.1 + ∑ i, p.2 i
    fun_prop
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    change (0 : ℝ) + ∑ _i : Fin 1, (c : ℝ) = c
    simp
  comp_one c := by
    change (c : ℝ) + ∑ _i : Fin _, (0 : ℝ) = c
    simp
  comp_assoc js ls c d e := by
    change ((c : ℝ) + ∑ i, (d i : ℝ)) + ∑ m, (e m : ℝ) =
      (c : ℝ) + ∑ i, ((d i : ℝ) + ∑ l, (e (finSigmaFinEquiv ⟨i, l⟩) : ℝ))
    rw [Finset.sum_add_distrib, add_assoc, sum_finSigmaFinEquiv js (fun m ↦ (e m : ℝ))]
  comp_relabel_left σ js c d := by
    change (c : ℝ) + ∑ i, (d i : ℝ) = (c : ℝ) + ∑ i, (d (σ i) : ℝ)
    rw [Equiv.sum_comp σ (fun i ↦ (d i : ℝ))]
  comp_relabel_right _ _ _ _ _ := rfl

instance (n : ℕ) : AddCommGroup (realOp.ops n) := inferInstanceAs (AddCommGroup ℝ)

/-- Coefficient systems need not be discrete: `ℝ → Com`, each fibre the group `ℝ` with its usual
(non-discrete) topology, is a coefficient system (Rezk uses discrete operads; the notion here is
stated for topological operads). The system is built in the proof itself. -/
theorem exists_coefficientSystem_not_discrete :
    ∃ (B : UnreducedOperad.{0}) (N : B.CoefficientSystem), ¬ DiscreteTopology (N.N.ops 1) := by
  refine ⟨comOp,
    { N := realOp
      p := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      zero := ⟨fun _ ↦ ContinuousMap.const _ (0 : ℝ), rfl, fun _ _ ↦ rfl, fun js _ _ ↦ by
        change (0 : ℝ) = 0 + ∑ _i : Fin _, (0 : ℝ)
        simp⟩
      neg := ⟨fun _ ↦ ⟨fun x : ℝ ↦ -x, (continuous_neg : Continuous fun x : ℝ ↦ -x)⟩, neg_zero,
        fun _ _ ↦ rfl,
        fun js c d ↦ by
          revert c d
          intro (c : ℝ) (d : ∀ _, ℝ)
          change -(c + ∑ i, d i) = -c + ∑ i, -d i
          rw [Finset.sum_neg_distrib, neg_add]⟩
      add x y := (x : ℝ) + y
      p_zero _ _ := rfl
      p_neg _ _ := rfl
      p_add _ _ _ := rfl
      continuousOn_add _ := (continuous_add : Continuous fun z : ℝ × ℝ ↦ z.1 + z.2).continuousOn
      relabel_add _ _ _ _ := rfl
      comp_add js c c' d d' _ _ := by
        revert c c' d d'
        intro (c : ℝ) (c' : ℝ) (d : ∀ _, ℝ) (d' : ∀ _, ℝ) _ _
        change (c + c') + ∑ i, (d i + d' i) = (c + ∑ i, d i) + (c' + ∑ i, d' i)
        rw [Finset.sum_add_distrib]
        abel
      add_assoc x y z _ _ := add_assoc (x : ℝ) y z
      add_comm x y _ := add_comm (x : ℝ) y
      zero_add x := zero_add (x : ℝ)
      neg_add_cancel x := neg_add_cancel (x : ℝ) },
    fun h ↦ ?_⟩
  exact not_isOpen_singleton (0 : ℝ) (@isOpen_discrete (realOp.ops 1) _ h {(0 : ℝ)})

theorem isWeakHomotopyEquiv_id (X : Type) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨?_, fun n x ↦ ⟨?_, ?_⟩⟩
  · convert Function.bijective_id
    funext q
    rcases q with ⟨a⟩
    rfl
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact hab
  · rintro ⟨b⟩
    exact ⟨Quot.mk _ b, rfl⟩

/-- The operad `P` of pointed spaces, free on one nullary generator `∗`: `P[0] = {∗}`,
`P[1] = {1}`, `P[n] = ∅` for `n ≥ 2`. -/
def ptOp : UnreducedOperad.{0} where
  ops n := {_x : PUnit.{1} // n ≤ 1}
  one := ⟨⟨⟩, le_rfl⟩
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans_le x.2⟩
  comp js c d := ⟨⟨⟩, by
    obtain ⟨-, hc⟩ := c
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · simp
    · simpa using (d 0).2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := Subsingleton.elim _ _
  comp_one _ := Subsingleton.elim _ _
  comp_assoc _ _ _ _ _ := Subsingleton.elim _ _
  comp_relabel_left _ _ _ _ := Subsingleton.elim _ _
  comp_relabel_right _ _ _ _ _ := Subsingleton.elim _ _

instance (n : ℕ) : DiscreteTopology (ptOp.ops n) :=
  inferInstanceAs (DiscreteTopology {_x : PUnit.{1} // n ≤ 1})

instance (n : ℕ) : Subsingleton (ptOp.ops n) :=
  inferInstanceAs (Subsingleton {_x : PUnit.{1} // n ≤ 1})

/-- The value of `P → D` in arity `n ≤ 1`: `d₀` in arity `0`, the unit in arity `1`. -/
def ptFun (D : UnreducedOperad.{0}) (d₀ : D.ops 0) (n : ℕ) (hn : n ≤ 1) : D.ops n :=
  if h : n = 0 then D.relabel (finCongr h.symm) d₀ else
    D.relabel (finCongr (by omega)) D.one

theorem ptFun_pos {D : UnreducedOperad.{0}} {d₀ : D.ops 0} {n : ℕ} (hn : n ≤ 1) (h : n = 0) :
    ptFun D d₀ n hn = D.relabel (finCongr h.symm) d₀ :=
  dif_pos h

theorem ptFun_neg {D : UnreducedOperad.{0}} {d₀ : D.ops 0} {n : ℕ} (hn : n ≤ 1) (h : n ≠ 0) :
    ptFun D d₀ n hn = D.relabel (finCongr (by omega)) D.one :=
  dif_neg h

theorem ptFun_zero {D : UnreducedOperad.{0}} {d₀ : D.ops 0} (hn : 0 ≤ 1) :
    ptFun D d₀ 0 hn = d₀ := by
  rw [ptFun_pos hn rfl, finCongr_refl, D.relabel_refl]

theorem ptFun_one {D : UnreducedOperad.{0}} {d₀ : D.ops 0} (hn : 1 ≤ 1) :
    ptFun D d₀ 1 hn = D.one := by
  rw [ptFun_neg hn one_ne_zero, finCongr_refl, D.relabel_refl]

/-- The operad map `P → D` sending the generator `∗` to `d₀ ∈ D[0]`. -/
def ptHom (D : UnreducedOperad.{0}) (d₀ : D.ops 0) : ptOp.Hom D where
  app n := ⟨fun x ↦ ptFun D d₀ n x.2, continuous_of_discreteTopology⟩
  map_one := ptFun_one (D := D) (d₀ := d₀) le_rfl
  map_relabel {m n} e c := by
    obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
    obtain ⟨⟨⟩, hc⟩ := c
    change ptFun D d₀ m hc = D.relabel e (ptFun D d₀ m hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · obtain rfl : e = Equiv.refl _ := Equiv.ext fun i ↦ i.elim0
      rw [D.relabel_refl]
    · obtain rfl : e = Equiv.refl _ := Equiv.ext fun _ ↦ Subsingleton.elim _ _
      rw [D.relabel_refl]
  map_comp js c d := by
    obtain ⟨⟨⟩, hc⟩ := c
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · obtain rfl : js = fun _ ↦ 1 := funext fun i ↦ i.elim0
      change ptFun D d₀ _ (ptOp.comp (fun _ ↦ 1) ⟨⟨⟩, hc⟩ d).2 =
        D.comp (fun _ ↦ 1) (ptFun D d₀ 0 hc) fun i ↦ ptFun D d₀ _ (d i).2
      rw [ptFun_pos _ (by simp)]
      refine Eq.trans ?_ ((D.comp_one d₀).symm.trans ?_)
      · exact congrArg (D.relabel · d₀) (Equiv.ext fun i ↦ i.elim0)
      · congr 1
        · exact (ptFun_zero _).symm
        · funext i
          exact i.elim0
    · obtain ⟨j, rfl⟩ : ∃ j, js = fun _ ↦ j :=
        ⟨js 0, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]⟩
      change ptFun D d₀ _ (ptOp.comp (fun _ ↦ j) ⟨⟨⟩, hc⟩ d).2 =
        D.comp (fun _ ↦ j) (ptFun D d₀ 1 hc) fun i ↦ ptFun D d₀ _ (d i).2
      rw [ptFun_one]
      refine Eq.trans ?_ ((D.one_comp (ptFun D d₀ j (d 0).2)).symm.trans ?_)
      · have hj := (d 0).2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · rw [ptFun_pos _ (by simp), ptFun_zero]
          exact congrArg (D.relabel · d₀) (Equiv.ext fun i ↦ i.elim0)
        · rw [ptFun_neg _ (by simp), ptFun_one]
          exact congrArg (D.relabel · D.one) (Equiv.ext fun i ↦ Fin.ext (by
            have h1 := (i : Fin 1).2
            simp))
      · congr 1

theorem ptHom_zero (D : UnreducedOperad.{0}) (d₀ : D.ops 0) (x : ptOp.ops 0) :
    (ptHom D d₀).app 0 x = d₀ := by
  change ptFun D d₀ 0 x.2 = d₀
  exact ptFun_zero _

theorem ptHom_one (D : UnreducedOperad.{0}) (d₀ : D.ops 0) (x : ptOp.ops 1) :
    (ptHom D d₀).app 1 x = D.one := by
  change ptFun D d₀ 1 x.2 = D.one
  exact ptFun_one _

/-- The constant simplicial operad on `P`. -/
def ptConst : SimplicialOperad.{0} :=
  ⟨fun _ ↦ ptOp, fun _ _ ↦ inferInstance, fun _ ↦ ⟨fun _ ↦ .id _, rfl, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- The generator `∗ ∈ P[0]`. -/
def ptGen : ptOp.ops 0 := ⟨⟨⟩, zero_le_one⟩

/-- The constant simplicial operad on `P`, free on the `Σ`-free generator `∗ ∈ P[0]` in every
degree, with `π` the identity: a cofibrant resolution of the operad of pointed spaces. Degenerate
witness: every structure map and the augmentation are identities (see `intervalResolution`). -/
def ptResolution : ptOp.CofibrantResolution where
  res := ptConst
  π := 𝟙 ptConst
  weakEquivalence_π n := by
    have : SimplicialOperad.Hom.arity (𝟙 ptConst : ptConst ⟶ ptConst) n = 𝟙 _ := by
      ext; rfl
    have h2 : (SSet.toTop.map (SimplicialOperad.Hom.arity
        (𝟙 ptConst : ptConst ⟶ ptConst) n)).hom = ContinuousMap.id _ := by
      simp only [this, CategoryTheory.Functor.map_id, TopCat.hom_id]
    exact h2 ▸ isWeakHomotopyEquiv_id _
  gens _ k := {_x | k = 0}
  isFreeGenerators := ⟨fun _ k σ _ hk ↦ ⟨hk, fun _ ↦ by
      have hk' : k = 0 := hk
      subst hk'
      exact Equiv.ext fun i ↦ i.elim0⟩, fun _ _ _ _ h ↦ h⟩
  isFree m D h _ := by
    refine ⟨ptHom D (h 0 ⟨ptGen, rfl⟩), fun k x ↦ ?_, fun φ hφ ↦ ?_⟩
    · obtain ⟨x, hk⟩ := x
      have hk' : k = 0 := hk
      subst hk'
      exact (ptHom_zero D _ x).trans
        (congrArg (h 0) (Subtype.ext (Subsingleton.elim (α := ptOp.ops 0) _ _)))
    · obtain ⟨app, h1, h2, h3⟩ := φ
      congr
      funext n
      refine ContinuousMap.ext fun x ↦ ?_
      obtain ⟨⟨⟩, hx⟩ := x
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
      · exact ((hφ 0 ⟨⟨⟨⟩, hx⟩, rfl⟩).trans (congrArg (h 0)
          (Subtype.ext (Subsingleton.elim (α := ptOp.ops 0) _ _)))).trans (ptHom_zero D _ _).symm
      · exact ((congrArg (app 1) (Subsingleton.elim (α := ptOp.ops 1) _ _)).trans h1).trans
          (ptHom_one D _ _).symm

section interval

open Simplicial

/-- The operations of the operad freely generated by a set `S` of nullary operations,
`some s` in arity `0` and `none` (the unit) in arity `1`. -/
def NullaryOps (S : Type) (n : ℕ) : Type :=
  {x : Option S // x.elim 1 (fun _ ↦ 0) = n}

instance (S : Type) (n : ℕ) : TopologicalSpace (NullaryOps S n) := ⊥

instance (S : Type) (n : ℕ) : DiscreteTopology (NullaryOps S n) := ⟨rfl⟩

theorem nullaryOps_arity {S : Type} {k : ℕ} (c : NullaryOps S k) (hc : c.1 = none) : k = 1 := by
  obtain ⟨x, h⟩ := c
  subst hc
  exact h.symm

/-- The operad freely generated by a set `S` of nullary operations: `S` in arity `0`, the unit in
arity `1`, nothing in higher arity; `γ(1; d) = d` and `γ(s) = s`. -/
def nullaryOp (S : Type) : UnreducedOperad.{0} where
  ops := NullaryOps S
  one := ⟨none, rfl⟩
  relabel e x := ⟨x.1, x.2.trans (Fin.equiv_iff_eq.mp ⟨e⟩)⟩
  comp {k} js c d := ⟨c.1.elim (if h : 0 < k then (d ⟨0, h⟩).1 else none) some, by
    obtain ⟨_ | s, hc⟩ := c
    · obtain rfl : k = 1 := hc.symm
      exact (d 0).2.trans (Fin.sum_univ_one js).symm
    · obtain rfl : k = 0 := hc.symm
      simp⟩
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one {k} c := by
    obtain ⟨_ | s, hc⟩ := c
    · obtain rfl : k = 1 := hc.symm
      rfl
    · rfl
  comp_assoc {k} js ls c d e := by
    apply Subtype.ext
    obtain ⟨_ | s, hc⟩ := c
    · obtain rfl : k = 1 := hc.symm
      dsimp only [Option.elim]
      rw [dif_pos zero_lt_one, dif_pos zero_lt_one]
      cases hd : (d ⟨0, zero_lt_one⟩).1 with
      | some t => rfl
      | none =>
        have h1 : js ⟨0, zero_lt_one⟩ = 1 := nullaryOps_arity _ hd
        have h2 : 0 < ∑ i, js i :=
          lt_of_lt_of_eq (by omega : 0 < js ⟨0, zero_lt_one⟩) (Fin.sum_univ_one js).symm
        rw [dif_pos h2, dif_pos (by omega)]
        exact congrArg (fun m ↦ (e m).1) (Fin.ext (by simp [finSigmaFinEquiv_apply]))
    · rfl
  comp_relabel_left {k k'} e js c d := by
    apply Subtype.ext
    obtain ⟨_ | s, hc⟩ := c
    · obtain rfl : k = 1 := hc.symm
      obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
      dsimp only [Option.elim]
      rw [dif_pos zero_lt_one, dif_pos zero_lt_one]
      exact congrArg (fun i ↦ (d i).1) (Subsingleton.elim _ _)
    · rfl
  comp_relabel_right _ _ _ _ _ := rfl

instance (S : Type) (n : ℕ) : DiscreteTopology ((nullaryOp S).ops n) :=
  inferInstanceAs (DiscreteTopology (NullaryOps S n))

/-- The operad map `F(S) → F(T)` induced by a map of generators `g : S → T`. -/
def nullaryMap {S T : Type} (g : S → T) : (nullaryOp S).Hom (nullaryOp T) where
  app n := ⟨fun x ↦ ⟨x.1.map g, by obtain ⟨_ | s, h⟩ := x <;> exact h⟩,
    continuous_of_discreteTopology⟩
  map_one := rfl
  map_relabel _ _ := rfl
  map_comp {k} js c d := by
    apply Subtype.ext
    obtain ⟨_ | s, hc⟩ := c
    · obtain rfl : k = 1 := hc.symm
      rfl
    · rfl

/-- The simplicial operad freely generated in arity `0` by the simplicial set `Δ[1]`: in degree
`m` the operad `F(Δ[1]_m)`, with `θ^*` induced by the simplicial structure of `Δ[1]`. -/
def intervalRes : SimplicialOperad.{0} where
  level m := nullaryOp (Δ[1].obj m)
  discrete _ _ := inferInstanceAs (DiscreteTopology (NullaryOps _ _))
  map θ := nullaryMap (Δ[1].map θ)
  map_id m n x := by
    apply Subtype.ext
    obtain ⟨_ | s, h⟩ := x
    · rfl
    · exact congrArg some (Functor.map_id_apply Δ[1] m s)
  map_comp f g n x := by
    apply Subtype.ext
    obtain ⟨_ | s, h⟩ := x
    · rfl
    · exact congrArg some (Functor.map_comp_apply Δ[1] f g s)

/-- The operad map `F(S) → P` collapsing every generator onto `∗`. -/
def nullaryToPt (S : Type) : (nullaryOp S).Hom ptOp where
  app n := ⟨fun x ↦ ⟨⟨⟩, by obtain ⟨_ | s, h⟩ := x <;> (subst h; simp)⟩,
    continuous_of_discreteTopology⟩
  map_one := Subsingleton.elim _ _
  map_relabel _ _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

/-- The value `o` of an operation of `F(S)` of arity `n`, sent into `D`: the generator
`s ↦ d s` in arity `0`, the unit in arity `1`. -/
def nullaryLiftFun (D : UnreducedOperad.{0}) {S : Type} (g : S → D.ops 0) (o : Option S) (n : ℕ)
    (h : o.elim 1 (fun _ ↦ 0) = n) : D.ops n :=
  match o, h with
  | none, h => D.relabel (finCongr h) D.one
  | some s, h => D.relabel (finCongr h) (g s)

theorem nullaryLiftFun_congr (D : UnreducedOperad.{0}) {S : Type} (g : S → D.ops 0)
    {o o' : Option S} (ho : o = o') {n : ℕ} (h : o.elim 1 (fun _ ↦ 0) = n)
    (h' : o'.elim 1 (fun _ ↦ 0) = n) : nullaryLiftFun D g o n h = nullaryLiftFun D g o' n h' := by
  subst ho
  rfl

theorem nullaryLiftFun_relabel (D : UnreducedOperad.{0}) {S : Type} (g : S → D.ops 0)
    (o : Option S) {n n' : ℕ} (e : Fin n ≃ Fin n') (h : o.elim 1 (fun _ ↦ 0) = n)
    (h' : o.elim 1 (fun _ ↦ 0) = n') :
    D.relabel e (nullaryLiftFun D g o n h) = nullaryLiftFun D g o n' h' := by
  cases o with
  | none =>
    obtain rfl : n = 1 := h.symm
    obtain rfl : n' = 1 := h'.symm
    exact (D.relabel_trans _ _ _).symm.trans
      (congrArg (D.relabel · D.one) (Equiv.ext fun _ ↦ Subsingleton.elim _ _))
  | some s =>
    obtain rfl : n = 0 := h.symm
    obtain rfl : n' = 0 := h'.symm
    exact (D.relabel_trans _ _ _).symm.trans
      (congrArg (D.relabel · (g s)) (Equiv.ext fun i ↦ i.elim0))

/-- The operad map `F(S) → D` sending each generator `s` to `g s ∈ D[0]`. -/
def nullaryLift (D : UnreducedOperad.{0}) {S : Type} (g : S → D.ops 0) :
    (nullaryOp S).Hom D where
  app n := ⟨fun x ↦ nullaryLiftFun D g x.1 n x.2, continuous_of_discreteTopology⟩
  map_one := by
    change D.relabel (finCongr rfl) D.one = D.one
    rw [finCongr_refl, D.relabel_refl]
  map_relabel e c := (nullaryLiftFun_relabel D g c.1 e c.2 _).symm
  map_comp {k} js c d := by
    obtain ⟨_ | s, hc⟩ := c
    · obtain rfl : k = 1 := hc.symm
      obtain ⟨j, rfl⟩ : ∃ j, js = fun _ ↦ j :=
        ⟨js 0, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]⟩
      have hd : (fun i ↦ nullaryLiftFun D g (d i).1 j (d i).2) =
          fun _ ↦ nullaryLiftFun D g (d 0).1 j (d 0).2 := by
        funext i
        obtain rfl := Fin.fin_one_eq_zero i
        rfl
      have hv : ((nullaryOp S).comp (fun _ : Fin 1 ↦ j) ⟨none, hc⟩ d).1 = (d 0).1 := rfl
      have h1 : nullaryLiftFun D g none 1 hc = D.one := by
        exact (congrArg (fun e : Fin 1 ≃ Fin 1 ↦ D.relabel e D.one)
          (Equiv.ext fun _ ↦ Subsingleton.elim _ _)).trans (D.relabel_refl _)
      show nullaryLiftFun D g _ _ ((nullaryOp S).comp (fun _ : Fin 1 ↦ j) ⟨none, hc⟩ d).2 =
        D.comp (fun _ ↦ j) (nullaryLiftFun D g none 1 hc) fun i ↦
          nullaryLiftFun D g (d i).1 j (d i).2
      rw [nullaryLiftFun_congr D g hv _
        ((d 0).2.trans (Fin.sum_univ_one (fun _ : Fin 1 ↦ j)).symm), hd, h1, D.one_comp]
      exact (nullaryLiftFun_relabel D g _ _ _ _).symm
    · obtain rfl : k = 0 := hc.symm
      obtain rfl : js = fun _ ↦ 1 := funext fun i ↦ i.elim0
      have hd : (fun i ↦ nullaryLiftFun D g (d i).1 1 (d i).2) = fun _ ↦ D.one :=
        funext fun i ↦ i.elim0
      show nullaryLiftFun D g (some s) _ _ = D.comp _ (nullaryLiftFun D g (some s) 0 rfl)
        fun i ↦ nullaryLiftFun D g (d i).1 1 (d i).2
      rw [hd, D.comp_one]
      exact (nullaryLiftFun_relabel D g _ _ _ _).symm

/-- A map from a nonempty subsingleton space to a subsingleton space is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquiv_of_subsingleton {Z Z' : Type} [TopologicalSpace Z]
    [TopologicalSpace Z'] (hZ : Subsingleton Z) (z₀ : Z) (hZ' : Subsingleton Z') (f : C(Z, Z')) :
    f.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ ↦ ?_, fun b ↦ ⟨.mk z₀, ?_⟩⟩,
    fun n z ↦ ⟨fun a b _ ↦ ?_, fun b ↦ ⟨Quotient.mk _ GenLoop.const, ?_⟩⟩⟩
  · induction a
    induction b
    exact congrArg _ (Subsingleton.elim _ _)
  · induction b
    exact congrArg ZerothHomotopy.mk (Subsingleton.elim _ _)
  · exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) z)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) z) a b fun _ _ ↦
        congrArg _ (Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (f z)) b fun _ ↦
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

/-- A map between empty spaces is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_isEmpty {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    (hZ : IsEmpty Z) (hZ' : IsEmpty Z') (f : C(Z, Z')) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a _ _ ↦ ?_, fun b ↦ ?_⟩, fun _ z ↦ isEmptyElim z⟩
  · induction a with | mk x => exact isEmptyElim x
  · induction b with | mk y => exact isEmptyElim y

/-- Every `n`-loop in a space homeomorphic to a standard simplex is homotopic rel boundary
to the constant loop (straight-line homotopy in the simplex). -/
theorem genLoop_homotopic_const {Z : Type} [TopologicalSpace Z] {k : ℕ}
    (e : Z ≃ₜ stdSimplex ℝ (Fin (k + 1))) (n : ℕ) (x : Z) (γ : GenLoop (Fin n) Z x) :
    GenLoop.Homotopic GenLoop.const γ := by
  let v : Fin (k + 1) → ℝ := e x
  refine ⟨{ toFun := fun p ↦ e.symm ⟨(1 - (p.1 : ℝ)) • v + (p.1 : ℝ) • (e (γ.1 p.2) : _ → ℝ),
              convex_stdSimplex ℝ _ (e x).2 (e (γ.1 p.2)).2 (sub_nonneg.2 p.1.2.2) p.1.2.1
                (sub_add_cancel 1 _)⟩
            continuous_toFun := ?_
            map_zero_left := fun y ↦ ?_
            map_one_left := fun y ↦ ?_
            prop' := fun t y hy ↦ ?_ }⟩
  · refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (e.continuous.comp (γ.1.continuous.comp continuous_snd))))
  · show e.symm _ = x
    conv_rhs => rw [← e.symm_apply_apply x]
    congr 1
    apply Subtype.ext
    simp [v]
    rfl
  · show e.symm _ = γ.1 y
    conv_rhs => rw [← e.symm_apply_apply (γ.1 y)]
    congr 1
    apply Subtype.ext
    simp
    rfl
  · have hγ : γ.1 y = x := γ.2 y hy
    show e.symm _ = x
    conv_rhs => rw [← e.symm_apply_apply x]
    congr 1
    apply Subtype.ext
    change (1 - (t : ℝ)) • v + (t : ℝ) • (e (γ.1 y) : _ → ℝ) = v
    rw [hγ, ← add_smul, sub_add_cancel, one_smul]

/-- A map from a space homeomorphic to a standard simplex to a subsingleton space is a
weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_homeomorph {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    {k : ℕ} (e : Z ≃ₜ stdSimplex ℝ (Fin (k + 1))) (hZ' : Subsingleton Z') (f : C(Z, Z')) :
    f.IsWeakHomotopyEquiv := by
  have : PathConnectedSpace Z := e.symm.surjective.pathConnectedSpace e.symm.continuous
  refine ⟨⟨fun a b _ ↦ ?_, fun b ↦ ⟨.mk (Classical.arbitrary Z), ?_⟩⟩,
    fun n z ↦ ⟨fun a b _ ↦ ?_, fun b ↦ ⟨Quotient.mk _ GenLoop.const, ?_⟩⟩⟩
  · induction a with
    | mk y => induction b with
      | mk w => exact ZerothHomotopy.sound (PathConnectedSpace.somePath y w)
  · induction b
    exact congrArg ZerothHomotopy.mk (Subsingleton.elim _ _)
  · exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) z)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) z) a b fun γ δ ↦
        (Quotient.sound (genLoop_homotopic_const e n z γ)).symm.trans
          (Quotient.sound (genLoop_homotopic_const e n z δ))
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (f z)) b fun _ ↦
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))

/-- The realization of a simplicial set without simplices is empty. -/
theorem toTop_isEmpty (X : SSet.{0}) (h : ∀ m, IsEmpty (X.obj m)) :
    IsEmpty (SSet.toTop.obj X) := by
  let g : X ⟶ TopCat.toSSet.obj (TopCat.of PEmpty) :=
    { app m := TypeCat.ofHom fun x ↦ (h m).elim x
      naturality _ _ _ := by ext x; exact (h _).elim x }
  exact ⟨fun x ↦ (((sSetTopAdj.homEquiv _ _).symm g).hom x).elim⟩

instance (m : SimplexCategoryᵒᵖ) : Subsingleton (Δ[0].obj m) :=
  ⟨fun _ _ ↦ SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The realization of a simplicial set with exactly one simplex in each degree is the
point `|Δ[0]|`. -/
theorem toTop_homeomorph_point (X : SSet.{0}) (hs : ∀ m, Subsingleton (X.obj m))
    (x : ∀ m, X.obj m) :
    Nonempty (SSet.toTop.obj X ≃ₜ SimplexCategory.toTop.{0}.obj ⦋0⦌) := by
  let i : X ≅ Δ[0] :=
    { hom := { app m := TypeCat.ofHom fun _ ↦ SSet.stdSimplex.const 0 0 m
               naturality _ _ _ := by ext; exact Subsingleton.elim _ _ }
      inv := { app m := TypeCat.ofHom fun _ ↦ x m
               naturality _ _ _ := by ext; exact (hs _).elim _ _ }
      hom_inv_id := SSet.hom_ext fun m ↦ by ext; exact (hs m).elim _ _
      inv_hom_id := SSet.hom_ext fun m ↦ by ext; exact Subsingleton.elim _ _ }
  exact ⟨TopCat.homeoOfIso (SSet.toTop.mapIso i ≪≫ SSet.toTopSimplex.app ⦋0⦌)⟩

/-- The generator of a nullary operation of `F(S)`. -/
def nullaryVal {S : Type} (x : NullaryOps S 0) : S :=
  match x with
  | ⟨some s, _⟩ => s
  | ⟨none, h⟩ => absurd h one_ne_zero

/-- The simplicial set of nullary operations of `intervalRes` is `Δ[1]`. -/
def intervalArityZeroIso : intervalRes.arity 0 ≅ Δ[1] where
  hom := { app m := TypeCat.ofHom fun x ↦ nullaryVal x
           naturality _ _ _ := by
             ext x
             obtain ⟨_ | s, h⟩ := x
             · exact absurd h one_ne_zero
             · rfl }
  inv := { app m := TypeCat.ofHom fun s ↦ (⟨some s, rfl⟩ : NullaryOps _ 0)
           naturality _ _ _ := rfl }
  hom_inv_id := SSet.hom_ext fun m ↦ by
    ext x
    obtain ⟨_ | s, h⟩ := x
    · exact absurd h one_ne_zero
    · rfl
  inv_hom_id := rfl

theorem nullaryOps_one_subsingleton (S : Type) : Subsingleton (NullaryOps S 1) :=
  ⟨by
    rintro ⟨_ | s, h⟩ ⟨_ | t, h'⟩
    · rfl
    · exact absurd h' zero_ne_one
    · exact absurd h zero_ne_one
    · exact absurd h zero_ne_one⟩

/-- The augmentation `π : intervalRes → P` collapsing `Δ[1]` onto `∗`. -/
def intervalπ : intervalRes ⟶ ptConst :=
  ⟨fun _ ↦ nullaryToPt _, fun _ _ _ ↦ Subsingleton.elim (α := ptOp.ops _) _ _⟩

/-- The cofibrant resolution of the operad `P` of pointed spaces by the simplicial operad freely
generated in arity `0` by `Δ[1]` (generators `Δ[1]_m` in degree `m`, closed under degeneracies,
`Σ`-free), with `π` collapsing `Δ[1]` onto `∗`: `|Δ[1]| → ∗` in arity `0`, a point in arity `1`,
empty above. Neither the augmentation nor the simplicial structure is an identity. -/
def intervalResolution : ptOp.CofibrantResolution where
  res := intervalRes
  π := intervalπ
  weakEquivalence_π n := by
    match n with
    | 0 =>
      obtain ⟨e'⟩ := toTop_homeomorph_point (ptConst.arity 0)
        (fun _ ↦ inferInstanceAs (Subsingleton (ptOp.ops 0))) fun _ ↦ ptGen
      exact isWeakHomotopyEquiv_of_homeomorph
        ((TopCat.homeoOfIso (SSet.toTop.mapIso intervalArityZeroIso ≪≫
          SSet.toTopSimplex.app ⦋1⦌)).trans Homeomorph.ulift) e'.injective.subsingleton _
    | 1 =>
      obtain ⟨e⟩ := toTop_homeomorph_point (intervalRes.arity 1)
        (fun _ ↦ nullaryOps_one_subsingleton _) fun _ ↦ ⟨none, rfl⟩
      obtain ⟨e'⟩ := toTop_homeomorph_point (ptConst.arity 1)
        (fun _ ↦ inferInstanceAs (Subsingleton (ptOp.ops 1))) fun _ ↦ ptOp.one
      exact isWeakHomotopyEquiv_of_subsingleton e.injective.subsingleton (e.symm default)
        e'.injective.subsingleton _
    | n + 2 =>
      refine isWeakHomotopyEquiv_of_isEmpty (toTop_isEmpty _ fun _ ↦ ⟨fun x ↦ ?_⟩)
        (toTop_isEmpty (ptConst.arity (n + 2)) fun _ ↦ ⟨fun x ↦ ?_⟩) _
      · obtain ⟨_ | s, h⟩ := x
        · exact absurd h (by simp)
        · exact absurd h (by simp)
      · exact absurd x.2 (by omega)
  gens _ k := {_x | k = 0}
  isFreeGenerators := ⟨fun _ k σ _ hk ↦ ⟨hk, fun _ ↦ by
      have hk' : k = 0 := hk
      subst hk'
      exact Equiv.ext fun i ↦ i.elim0⟩, fun _ _ _ _ h ↦ h⟩
  isFree m D h _ := by
    have h0 : ∀ {s} (hx : (some s : Option (Δ[1].obj m)).elim 1 (fun _ ↦ 0) = 0) (d : D.ops 0),
        D.relabel (finCongr hx) d = d := fun _ d ↦
      (congrArg (fun e : Fin 0 ≃ Fin 0 ↦ D.relabel e d) (Equiv.ext fun i ↦ i.elim0)).trans
        (D.relabel_refl d)
    refine ⟨nullaryLift D fun s ↦ h 0 ⟨⟨some s, rfl⟩, rfl⟩, fun k x ↦ ?_, fun φ hφ ↦ ?_⟩
    · obtain ⟨⟨_ | s, hx⟩, hk⟩ := x
      · have hk' : k = 0 := hk
        subst hk'
        exact absurd hx one_ne_zero
      · have hk' : k = 0 := hk
        subst hk'
        exact h0 hx _
    · obtain ⟨app, h1, h2, h3⟩ := φ
      congr
      funext n
      refine ContinuousMap.ext fun x ↦ ?_
      obtain ⟨_ | s, hx⟩ := x
      · obtain rfl : n = 1 := hx.symm
        exact h1.trans ((congrArg (fun e : Fin 1 ≃ Fin 1 ↦ D.relabel e D.one)
          (Equiv.ext fun _ ↦ Subsingleton.elim _ _)).trans (D.relabel_refl _)).symm
      · obtain rfl : n = 0 := hx.symm
        exact (hφ 0 ⟨⟨some s, hx⟩, rfl⟩).trans (h0 hx _).symm

end interval

/-- The map `P → Com` of the operad of pointed spaces to the commutative operad. -/
def ptToCom : ptOp.Hom comOp :=
  ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The cosimplicial group of cochains of `P → Com` (constant resolution) with coefficients `ℤ`. -/
noncomputable abbrev ptCochains : CosimplicialObject AddCommGrpCat.{0} :=
  quillenCochains ptResolution.res (fun m ↦ (ptResolution.π.app m).comp ptToCom)
    (fun θ n x ↦ congrArg (ptToCom.app n) (ptResolution.π.naturality θ n x)) intSystem

/-- The alternating coface complex of `ptCochains`. -/
noncomputable abbrev ptComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{0}).obj ptCochains

theorem ptComplex_d_zero (g : ptComplex.X 0) : (ptComplex.d 0 1).hom g = 0 := by
  refine (congrArg (fun φ ↦ AddCommGrpCat.Hom.hom φ g) (CochainComplex.of_d _
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD ptCochains) 0)).trans ?_
  simp only [Nat.reduceAdd, Int.reduceNeg, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    Fin.sum_univ_succ, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Finset.univ_unique, Fin.default_eq_zero,
    Fin.val_succ, Fin.val_eq_zero, zero_add, pow_one, neg_smul, Finset.sum_neg_distrib,
    Finset.sum_singleton, Fin.succ_zero_eq_one]
  refine QuillenCochain.ext (funext fun n ↦ ContinuousMap.ext fun x ↦ ?_)
  change (show ℤ from g.app n x) + -(show ℤ from g.app n x) = 0
  exact add_neg_cancel _

theorem ptComplex_d_one (g : ptComplex.X 1) (hg : (ptComplex.d 1 2).hom g = 0) : g = 0 := by
  replace hg := (congrArg (fun φ ↦ AddCommGrpCat.Hom.hom φ g) (CochainComplex.of_d _
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD ptCochains) 1)).symm.trans hg
  simp only [Nat.reduceAdd, Int.reduceNeg, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    Fin.sum_univ_succ, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one,
    Fin.succ_zero_eq_one, neg_smul, Finset.univ_unique, Fin.default_eq_zero, Fin.val_eq_zero,
    even_two, Even.neg_pow, one_pow, Finset.sum_singleton, Fin.succ_one_eq_two] at hg
  refine QuillenCochain.ext (funext fun n ↦ ContinuousMap.ext fun x ↦ ?_)
  have h := congrArg (fun c : ptComplex.X 2 ↦ c.app n x) hg
  change (show ℤ from g.app n x) + (-(show ℤ from g.app n x) + (show ℤ from g.app n x)) = 0 at h
  change (show ℤ from g.app n x) = (0 : ℤ)
  rwa [add_neg_cancel_left] at h

/-- The cochain of `P → Com` in degree `0` given by the operad map `P → ℤ`, `∗ ↦ 1`. -/
def ptCochainOne : ptComplex.X 0 :=
  ⟨ptHom intOp (1 : ℤ), fun _ _ ↦ rfl⟩

/-- `H⁰(P, ℤ) ≠ 0` for the free operad `P` on one nullary generator over `Com`, coefficients `ℤ`:
with the constant resolution `d⁰ = δ⁰ − δ¹ = 0`, so `H⁰` is the group of cochains `≅ ℤ`. -/
theorem quillenCohomology_pt_zero_ne :
    ¬ Limits.IsZero (quillenCohomology ptToCom ptResolution intSystem 0) := by
  intro hz
  have hex := (ptComplex.exactAt_iff' 0 0 1 (by simp) (by simp)).mp
    ((ptComplex.exactAt_iff_isZero_homology 0).mpr hz)
  obtain ⟨g, hg⟩ := (ShortComplex.ab_exact_iff _).mp hex ptCochainOne (ptComplex_d_zero _)
  have h0 : ptComplex.d 0 0 = 0 := ptComplex.shape 0 0 (by simp)
  change (ptComplex.d 0 0).hom g = ptCochainOne at hg
  rw [h0] at hg
  have h1 : (0 : ℤ) = 1 :=
    (congrArg (fun c : ptComplex.X 0 ↦ c.app 0 ptGen) hg).trans (ptHom_zero intOp _ ptGen)
  exact absurd h1 (by decide)

/-- `H¹(P, ℤ) = 0`: with the constant resolution `d¹ = δ⁰ − δ¹ + δ² = id`, so every `1`-cocycle is
zero. -/
theorem quillenCohomology_pt_one :
    Limits.IsZero (quillenCohomology ptToCom ptResolution intSystem 1) := by
  refine (ptComplex.exactAt_iff_isZero_homology 1).mp
    ((ptComplex.exactAt_iff' 0 1 2 (by simp) (by simp)).mpr
      ((ShortComplex.ab_exact_iff _).mpr fun g hg ↦ ⟨0, ?_⟩))
  rw [ptComplex_d_one g hg, map_zero]
  rfl

end UnreducedOperad.Sanity

namespace SigmaObject.CompMonoid.Sanity

universe u

open CategoryTheory Opposite Topology ComplementaryLemmas.OperadBimodule
open scoped BigOperators

/-- A point in arity `0`, empty in every other arity. -/
def ptZeroSeq : SigmaObject.{0} where
  obj n := {_x : PUnit.{1} // n = 0}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (ptZeroSeq.obj n) :=
  inferInstanceAs (DiscreteTopology {_x : PUnit.{1} // n = 0})

instance (n : ℕ) : Subsingleton (ptZeroSeq.obj n) :=
  inferInstanceAs (Subsingleton {_x : PUnit.{1} // n = 0})

theorem sum_eq_zero_of_fin_zero {k : ℕ} (js : Fin k → ℕ) (hk : k = 0) : ∑ i, js i = 0 := by
  subst hk
  simp

/-- `ℕ` (discrete) in arity `0`, empty in every other arity. -/
def natZeroSeq : SigmaObject.{0} where
  obj n := {_m : ℕ // n = 0}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (natZeroSeq.obj n) :=
  inferInstanceAs (DiscreteTopology {_m : ℕ // n = 0})

/-- The left `Com`-action on `natZeroSeq`, `[∗; m₁, …, mₖ] ↦ m₁ + ⋯ + mₖ`. -/
def natZeroLeft : comSeq.composition natZeroSeq ⟶ natZeroSeq where
  app n := ⟨Quot.lift (fun a ↦ (⟨∑ i, (a.2.2 i).1, (Fin.equiv_iff_eq.mp ⟨a.1.2⟩).symm.trans
      (Finset.sum_eq_zero fun i _ ↦ (a.2.2 i).2)⟩ : natZeroSeq.obj n)) (by
      rintro ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ ⟨e, ⟨σ, τ, -, -, hd⟩, -⟩
      refine Subtype.ext ?_
      change ∑ i, (d i).1 = ∑ i, (d' i).1
      rw [← Equiv.sum_comp σ (fun i ↦ (d i).1)]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg Subtype.val (hd i)),
    continuous_quot_lift _ (continuous_sigma fun _ ↦ continuous_of_discreteTopology)⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- The right `Com`-action on `natZeroSeq`, `[m; ] ↦ m` (only `k = 0` occurs). -/
def natZeroRight : natZeroSeq.composition comSeq ⟶ natZeroSeq where
  app n := ⟨Quot.lift (fun a ↦ (⟨a.2.1.1, (Fin.equiv_iff_eq.mp ⟨a.1.2⟩).symm.trans
      (sum_eq_zero_of_fin_zero _ a.2.1.2)⟩ : natZeroSeq.obj n)) (by
      rintro _ _ ⟨e, ⟨σ, τ, -, hc, -⟩, -⟩
      exact Subtype.ext ((congrArg Subtype.val hc : _) :)),
    continuous_quot_lift _ (continuous_sigma fun _ ↦ continuous_of_discreteTopology)⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- `ℕ` in arity `0` as a `Com`-bimodule. -/
def natZeroBimodule : Bimodule comMonoid natZeroSeq where
  left := natZeroLeft
  right := natZeroRight
  left_one m := Subtype.ext (by
    change ∑ _i : Fin 1, m.1 = m.1
    simp)
  right_one _ := Subtype.ext rfl
  left_assoc js ls _ _ e := Subtype.ext (by
    change ∑ m, (e m).1 = ∑ i, ∑ l, (e (finSigmaFinEquiv ⟨i, l⟩)).1
    exact UnreducedOperad.Sanity.sum_finSigmaFinEquiv js fun m ↦ (e m).1)
  right_assoc _ _ _ _ _ := Subtype.ext rfl
  left_right _ _ _ _ _ := Subtype.ext rfl

/-- The generator `ι : ptZeroSeq → natZeroSeq`, `∗ ↦ 1`. -/
def natZeroGen : ptZeroSeq ⟶ natZeroSeq :=
  ⟨fun _ ↦ ⟨fun x ↦ ⟨1, x.2⟩, continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩

instance ptZeroComp_subsingleton (j : ℕ) :
    Subsingleton ((ptZeroSeq.composition comSeq).obj j) := by
  refine ⟨fun z z' ↦ ?_⟩
  induction z using Quot.ind with | mk z => ?_
  induction z' using Quot.ind with | mk z' => ?_
  obtain ⟨⟨⟨k, js⟩, ρ⟩, ⟨⟨⟩, hk⟩, a⟩ := z
  obtain ⟨⟨⟨k', js'⟩, ρ'⟩, ⟨⟨⟩, hk'⟩, a'⟩ := z'
  change k = 0 at hk
  change k' = 0 at hk'
  subst hk hk'
  refine Quot.sound ⟨ρ'.trans ρ.symm, ⟨Equiv.refl _, fun i ↦ i.elim0, ?_,
    Subsingleton.elim _ _, fun i ↦ i.elim0⟩, ?_⟩
  · exact Equiv.ext fun x ↦ absurd x.2 (by simp)
  · exact Equiv.ext fun x ↦ by simp

theorem ptZeroComp_arity {j : ℕ} (w : (ptZeroSeq.composition comSeq).obj j) : j = 0 :=
  Quot.ind (β := fun _ ↦ j = 0) (fun a ↦ (Fin.equiv_iff_eq.mp ⟨a.1.2⟩).symm.trans
    (sum_eq_zero_of_fin_zero _ a.2.1.2)) w

/-- The comparison `Com ∘ (K ∘ Com) → natZeroSeq`, `[∗; [k₁; ∗], …, [kₘ; ∗]] ↦ m`. -/
abbrev natZeroComparison (n : ℕ) :=
  (compositionMap (𝟙 comSeq) (compositionMap natZeroGen (𝟙 comSeq) ≫ natZeroBimodule.right) ≫
    natZeroBimodule.left).app n

theorem natZeroComparison_mk {n k : ℕ} (js : Fin k → ℕ) (ρ : Fin (∑ i, js i) ≃ Fin n)
    (c : comSeq.obj k) (d : ∀ i, (ptZeroSeq.composition comSeq).obj (js i)) :
    (natZeroComparison n (compositionMk js c d ρ)).1 = k := by
  have h1 : ∀ j (w : (ptZeroSeq.composition comSeq).obj j),
      ((compositionMap natZeroGen (𝟙 comSeq) ≫ natZeroBimodule.right).app j w).1 = 1 :=
    fun j w ↦ Quot.ind (β := fun w ↦
      ((compositionMap natZeroGen (𝟙 comSeq) ≫ natZeroBimodule.right).app j w).1 = 1)
      (fun _ ↦ rfl) w
  change ∑ i, ((compositionMap natZeroGen (𝟙 comSeq) ≫ natZeroBimodule.right).app _ (d i)).1 = k
  simp [h1]

/-- The free `Com`-bimodule on a point in arity `0`, `ℕ` in arity `0`, `ι(∗) = 1`. -/
def natZeroFree : FreeBimodule comMonoid ptZeroSeq where
  M := natZeroSeq
  bimod := natZeroBimodule
  ι := natZeroGen
  isHomeomorph n := ⟨ContinuousMap.continuous _, fun _ _ ↦ isOpen_discrete _, by
    refine ⟨fun z z' h ↦ ?_, fun y ↦ ?_⟩
    · induction z using Quot.ind with | mk z => ?_
      induction z' using Quot.ind with | mk z' => ?_
      obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
      obtain ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ := z'
      have hk : k = k' := (natZeroComparison_mk js ρ c d).symm.trans
        ((congrArg Subtype.val h).trans (natZeroComparison_mk js' ρ' c' d'))
      subst hk
      have hjs : ∀ i, js i = 0 := fun i ↦ ptZeroComp_arity (d i)
      have hjs' : ∀ i, js' i = 0 := fun i ↦ ptZeroComp_arity (d' i)
      refine Quot.sound ⟨ρ'.trans ρ.symm, ⟨Equiv.refl _,
        fun i ↦ finCongr ((hjs' i).trans (hjs i).symm), ?_, rfl,
        fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      · exact Equiv.ext fun x ↦ absurd x.2 (by simp [hjs'])
      · exact Equiv.ext fun x ↦ by simp
    · obtain ⟨m, rfl⟩ := y
      let pt : (ptZeroSeq.composition comSeq).obj 0 :=
        compositionMk (fun i : Fin 0 ↦ i.elim0) ⟨⟨⟩, rfl⟩ (fun i ↦ i.elim0) (finCongr (by simp))
      exact ⟨compositionMk (fun _ : Fin m ↦ 0) PUnit.unit (fun _ ↦ pt) (finCongr (by simp)),
        Subtype.ext (natZeroComparison_mk _ _ _ _)⟩⟩

/-- Test (Rezk §23.2, example 2, `A = Com`, `K` a point in arity `0`): a free `Com`-bimodule on
a point in arity `0` exists, and every one is `ℕ` (discrete) in arity `0`, the free commutative
monoid on one generator. -/
theorem freeBimodule_ptZero :
    Nonempty (FreeBimodule comMonoid ptZeroSeq) ∧
      ∀ F : FreeBimodule comMonoid ptZeroSeq, Nonempty (F.M.obj 0 ≃ₜ ℕ) :=
  ⟨⟨natZeroFree⟩, fun F ↦ ⟨((F.isHomeomorph 0).homeomorph).symm.trans
    (((natZeroFree.isHomeomorph 0).homeomorph).trans (show natZeroSeq.obj 0 ≃ₜ ℕ from
      { toFun := Subtype.val
        invFun := fun m ↦ ⟨m, rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }))⟩⟩

end SigmaObject.CompMonoid.Sanity
