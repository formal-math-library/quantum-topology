import Canon.Hopf.FDRep.Induce
import Canon.Hopf.FDRep.Restrict
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for induced representations

The induced representation is spanned by the classes, with the relation `b φ(a) ⊗ x = b ⊗ a x`:
along the identity it gives `X` back, from the ground field it is all of `B ⊗ X`, of the regular
representation it is the regular one, and a free basis multiplies the dimension by its length.
Homomorphisms out of it are the intertwiners `x ↦ f (1 ⊗ x)`, inducing twice is inducing along
the composite, a permuted free basis gives the character formula of the fixed points, and the
trivial character of the subgroup of order three of the symmetric group on three letters induces
to the character `2, 0, 2`.
-/

namespace Hopf.FDRep.InduceSanity

universe u v

open CategoryTheory TensorProduct

section Induce

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [FiniteDimensional k B] (φ : A →ₐ[k] B)

omit [FiniteDimensional k B] in
/-- Value. The classes are balanced over `A`: `b φ(a) ⊗ x = b ⊗ a x`. -/
theorem inducedMk_relation (X : FDRep k A) (b : B) (a : A) (x : X.V) :
    inducedMk φ X (b * φ a) x = inducedMk φ X b (X.ρ a x) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(b, a, x), rfl⟩)

/-- Value. In the induced representation `b φ(a) ⊗ x = b ⊗ a x`. -/
theorem induce_obj_relation (X : FDRep k A) (b : B) (a : A) (x : X.V) :
    ((induce φ).obj X).ρ b (inducedMk φ X (φ a) x) = inducedMk φ X b (X.ρ a x) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(b, a, x), rfl⟩)

/-- Value. `B` acts by left multiplication. -/
theorem induce_obj_ρ (X : FDRep k A) (b c : B) (x : X.V) :
    ((induce φ).obj X).ρ b (inducedMk φ X c x) = inducedMk φ X (b * c) x :=
  rfl

/-- Property. The classes span: two morphisms out of the induced representation that agree on
the classes are equal. -/
theorem induce_hom_ext {X : FDRep k A} {M : FDRep k B} {f g : (induce φ).obj X ⟶ M}
    (h : ∀ b x, underlyingMap f (inducedMk φ X b x) = underlyingMap g (inducedMk φ X b x)) :
    f = g :=
  hom_ext (inducedSpace_ext φ h)

/-- Value. On morphisms induction is `b ⊗ x ↦ b ⊗ f x`. -/
theorem induce_map_mk {X Y : FDRep k A} (f : X ⟶ Y) (b : B) (x : X.V) :
    underlyingMap ((induce φ).map f) (inducedMk φ X b x) =
      inducedMk φ Y b (underlyingMap f x) :=
  rfl

omit [FiniteDimensional k B] in
/-- The map `b ⊗ x ↦ b x` for the identity of `B`. -/
theorem inducedRelations_id_le_ker (X : FDRep k B) :
    inducedRelations (AlgHom.id k B) X ≤ LinearMap.ker (TensorProduct.lift X.ρ.toLinearMap) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  simp [map_mul]

omit [FiniteDimensional k B] in
/-- Degenerate case. Along the identity `x ↦ 1 ⊗ x` is bijective, so `B ⊗_B X` is not `B ⊗ X`. -/
theorem inducedMk_one_id_bijective (X : FDRep k B) :
    Function.Bijective (inducedMk (AlgHom.id k B) X 1) := by
  let g := (inducedRelations (AlgHom.id k B) X).liftQ (TensorProduct.lift X.ρ.toLinearMap)
    (inducedRelations_id_le_ker X)
  let u : X.V →ₗ[k] InducedSpace (AlgHom.id k B) X := inducedMk (AlgHom.id k B) X 1
  have hu : ∀ z, u (g z) = z := LinearMap.congr_fun (inducedSpace_ext (AlgHom.id k B)
    (f := u ∘ₗ g) (g := LinearMap.id) fun b x => by
      change inducedMk (AlgHom.id k B) X 1 (X.ρ b x) = inducedMk (AlgHom.id k B) X b x
      rw [← inducedMk_relation, one_mul]
      rfl)
  have gu : ∀ x, g (u x) = x := fun x => by
    change X.ρ 1 x = x
    rw [map_one]
    rfl
  exact ⟨Function.LeftInverse.injective (g := g) gu, Function.RightInverse.surjective hu⟩

/-- Example. From the ground field induction is the whole of `B ⊗ X`. -/
theorem finrank_induce_ofId (X : FDRep k k) :
    Module.finrank k ((induce (Algebra.ofId k B)).obj X).V =
      Module.finrank k B * Module.finrank k X.V := by
  have h : inducedRelations (Algebra.ofId k B) X = ⊥ := by
    refine le_bot_iff.1 (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨b, a, x⟩, rfl⟩
    have ha : X.ρ a x = a • x := by
      rw [← mul_one a, ← smul_eq_mul, map_smul, map_one]
      simp
    simp [ha, Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def, smul_tmul]
  change Module.finrank k (InducedSpace (Algebra.ofId k B) X) = _
  rw [(Submodule.quotEquivOfEqBot _ h).finrank_eq, Module.finrank_tensorProduct]

omit [FiniteDimensional k B] in
/-- The map `b ⊗ a ↦ b φ(a)`. -/
theorem inducedRelations_regular_le_ker [Module.Finite k A] {A' : FDRep k A}
    (e : A'.V ≃ₗ[k] A) (he : ∀ a z, e (A'.ρ a z) = a * e z) :
    inducedRelations φ A' ≤ LinearMap.ker
      (TensorProduct.lift ((LinearMap.mul k B).compl₂ (φ.toLinearMap ∘ₗ e.toLinearMap))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  simp [he, mul_assoc]

/-- Example. The representation induced from the regular one is the regular one, through
`b ↦ b ⊗ 1`. -/
theorem induce_regular_bijective [Module.Finite k A] {A' : FDRep k A} (e : A'.V ≃ₗ[k] A)
    (he : ∀ a z, e (A'.ρ a z) = a * e z) :
    Function.Bijective fun b : B => ((induce φ).obj A').ρ b (inducedMk φ A' 1 (e.symm 1)) := by
  have h1 : (fun b : B => ((induce φ).obj A').ρ b (inducedMk φ A' 1 (e.symm 1))) =
      fun b => inducedMk φ A' b (e.symm 1) := funext fun b =>
    (inducedObj_ρ_inducedMk φ A' b 1 (e.symm 1)).trans (by rw [mul_one])
  rw [h1]
  let g := (inducedRelations φ A').liftQ
    (TensorProduct.lift ((LinearMap.mul k B).compl₂ (φ.toLinearMap ∘ₗ e.toLinearMap)))
    (inducedRelations_regular_le_ker φ e he)
  let u : B →ₗ[k] InducedSpace φ A' := (inducedMk φ A').flip (e.symm 1)
  have hu : ∀ z, u (g z) = z := LinearMap.congr_fun (inducedSpace_ext φ
    (f := u ∘ₗ g) (g := LinearMap.id) fun b x => by
      change inducedMk φ A' (b * φ (e x)) (e.symm 1) = inducedMk φ A' b x
      rw [inducedMk_relation]
      congr 1
      exact e.injective (by rw [he, e.apply_symm_apply, mul_one]))
  have gu : ∀ b, g (u b) = b := fun b => by
    change b * φ (e (e.symm 1)) = b
    rw [e.apply_symm_apply, map_one, mul_one]
  exact ⟨Function.LeftInverse.injective (g := g) gu, Function.RightInverse.surjective hu⟩

/-- Example. If `B` is free as a right `A`-module on `s₁, …, sₙ`, induction multiplies the
dimension by `n`. -/
theorem finrank_induce_of_free {n : ℕ} (s : Fin n → B)
    (hs : Function.Bijective fun a : Fin n → A => ∑ i, s i * φ (a i)) (X : FDRep k A) :
    Module.finrank k ((induce φ).obj X).V = n * Module.finrank k X.V := by
  let Φ : (Fin n → A) →ₗ[k] B :=
    ∑ i, LinearMap.mulLeft k (s i) ∘ₗ φ.toLinearMap ∘ₗ LinearMap.proj i
  have hΦ : ∀ a, Φ a = ∑ i, s i * φ (a i) := fun a => by simp [Φ]
  let L : (Fin n → A) ≃ₗ[k] B := LinearEquiv.ofBijective Φ (by
    rw [show ⇑Φ = fun a : Fin n → A => ∑ i, s i * φ (a i) from funext hΦ]
    exact hs)
  have hL : ∀ (b : B) (a : A) (i : Fin n), L.symm (b * φ a) i = L.symm b i * a := by
    intro b a i
    have h : L (fun j => L.symm b j * a) = b * φ a := by
      change Φ _ = _
      conv_rhs => rw [← L.apply_symm_apply b]
      change Φ _ = Φ (L.symm b) * φ a
      simp only [hΦ, map_mul, Finset.sum_mul, mul_assoc]
    rw [← h, L.symm_apply_apply]
  let g₀ : B →ₗ[k] X.V →ₗ[k] Fin n → X.V :=
    LinearMap.mk₂ k (fun b x i => X.ρ (L.symm b i) x) (fun b c x => by ext; simp)
      (fun r b x => by ext; simp) (fun b x y => by ext; simp) (fun r b x => by ext; simp)
  let g : InducedSpace φ X →ₗ[k] Fin n → X.V :=
    (inducedRelations φ X).liftQ (TensorProduct.lift g₀) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      ext i
      simp [g₀, hL])
  let u : (Fin n → X.V) →ₗ[k] InducedSpace φ X :=
    ∑ i, inducedMk φ X (s i) ∘ₗ LinearMap.proj i
  have hug : u ∘ₗ g = LinearMap.id := inducedSpace_ext φ fun b x => by
    calc u (fun i => X.ρ (L.symm b i) x) = inducedMk φ X (L (L.symm b)) x := by
          change _ = inducedMk φ X (Φ _) x
          simp [u, hΦ, map_sum, inducedMk_relation]
      _ = inducedMk φ X b x := by rw [L.apply_symm_apply]
  have hsymm : ∀ j i, L.symm (s j) i = (Pi.single j 1 : Fin n → A) i := fun j i => by
    have h : L (Pi.single j 1) = s j := by
      change Φ _ = _
      rw [hΦ, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [← h, L.symm_apply_apply]
  have hgu : g ∘ₗ u = LinearMap.id := LinearMap.ext fun x => funext fun i => by
    have h : ∀ j, g (inducedMk φ X (s j) (x j)) i = X.ρ (L.symm (s j) i) (x j) := fun j => rfl
    simp only [LinearMap.comp_apply, u, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      LinearMap.proj_apply, h, hsymm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  change Module.finrank k (InducedSpace φ X) = _
  rw [(LinearEquiv.ofLinearMap g u hgu hug).finrank_eq, Module.finrank_pi_fintype]
  simp

omit [FiniteDimensional k B] in
/-- The map `b ⊗ x ↦ b g(x)` of an intertwiner `g` into a restriction. -/
theorem inducedRelations_le_ker_lift {X : FDRep k A} {M : FDRep k B} (g : X.V →ₗ[k] M.V)
    (hg : ∀ a x, g (X.ρ a x) = M.ρ (φ a) (g x)) :
    inducedRelations φ X ≤
      LinearMap.ker (TensorProduct.lift (M.ρ.toLinearMap.compl₂ g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  simp [hg, map_mul]

/-- Property. Frobenius reciprocity: for every `g : X → M` with `g (a x) = φ(a) g(x)` exactly one
morphism `f` out of the induced representation has `f (1 ⊗ x) = g x`, and it is `b ⊗ x ↦ b g(x)`. -/
theorem existsUnique_induce_hom {X : FDRep k A} {M : FDRep k B} (g : X.V →ₗ[k] M.V)
    (hg : ∀ a x, g (X.ρ a x) = M.ρ (φ a) (g x)) :
    (∃! f : (induce φ).obj X ⟶ M, ∀ x, underlyingMap f (inducedMk φ X 1 x) = g x) ∧
      ∀ f : (induce φ).obj X ⟶ M, (∀ x, underlyingMap f (inducedMk φ X 1 x) = g x) →
        ∀ b x, underlyingMap f (inducedMk φ X b x) = M.ρ b (g x) := by
  have key : ∀ f : (induce φ).obj X ⟶ M, (∀ x, underlyingMap f (inducedMk φ X 1 x) = g x) →
      ∀ b x, underlyingMap f (inducedMk φ X b x) = M.ρ b (g x) := fun f hf b x => by
    have h : underlyingMap f (((induce φ).obj X).ρ b (inducedMk φ X 1 x)) =
        M.ρ b (underlyingMap f (inducedMk φ X 1 x)) := IsRepHom.apply f.2 _ _
    rw [induce_obj_ρ, mul_one, hf] at h
    exact h
  refine ⟨⟨⟨(inducedRelations φ X).liftQ (TensorProduct.lift (M.ρ.toLinearMap.compl₂ g))
      (inducedRelations_le_ker_lift φ g hg), fun b => inducedSpace_ext φ fun c x => ?_⟩,
    fun x => ?_, fun f hf => induce_hom_ext φ fun b x => (key f hf b x).trans ?_⟩, key⟩
  · change M.ρ (b * c) (g x) = M.ρ b (M.ρ c (g x))
    rw [map_mul]; rfl
  · change M.ρ 1 (g x) = g x
    rw [map_one]; rfl
  · rfl

/-- Property. The value of a morphism out of the induced representation at `1 ⊗ x` intertwines
`a` with `φ(a)`. -/
theorem induce_hom_one_intertwines {X : FDRep k A} {M : FDRep k B} (f : (induce φ).obj X ⟶ M)
    (a : A) (x : X.V) :
    underlyingMap f (inducedMk φ X 1 (X.ρ a x)) =
      M.ρ (φ a) (underlyingMap f (inducedMk φ X 1 x)) := by
  have h : underlyingMap f (((induce φ).obj X).ρ (φ a) (inducedMk φ X 1 x)) =
      M.ρ (φ a) (underlyingMap f (inducedMk φ X 1 x)) := IsRepHom.apply f.2 _ _
  rw [induce_obj_ρ, mul_one] at h
  rw [← h, ← inducedMk_relation, one_mul]

/-- Property. Induction is transitive: `C ⊗_B (B ⊗_A X)` is `C ⊗_A X` by
`c ⊗ (b ⊗ x) ↦ c ψ(b) ⊗ x`, as representations of `C`. -/
theorem exists_induce_induce_iso {C : Type u} [Ring C] [Algebra k C] [FiniteDimensional k C]
    (ψ : B →ₐ[k] C) (X : FDRep k A) :
    ∃ e : (induce ψ).obj ((induce φ).obj X) ≅ (induce (ψ.comp φ)).obj X, ∀ c b x,
      underlyingMap e.hom (inducedMk ψ ((induce φ).obj X) c (inducedMk φ X b x)) =
        inducedMk (ψ.comp φ) X (c * ψ b) x := by
  let Y : FDRep k C := (induce (ψ.comp φ)).obj X
  obtain ⟨⟨f₀, hf₀, -⟩, hv₀⟩ := existsUnique_induce_hom φ (M := (restrict ψ).obj Y)
    (inducedMk (ψ.comp φ) X 1) (fun a x => by
      change inducedMk (ψ.comp φ) X 1 (X.ρ a x) = inducedMk (ψ.comp φ) X (ψ (φ a) * 1) x
      rw [← inducedMk_relation, one_mul, mul_one, AlgHom.comp_apply])
  obtain ⟨⟨f₁, hf₁, -⟩, hv₁⟩ := existsUnique_induce_hom ψ (X := (induce φ).obj X) (M := Y)
    (underlyingMap f₀) (fun b z => IsRepHom.apply f₀.2 b z)
  let Z : FDRep k C := (induce ψ).obj ((induce φ).obj X)
  obtain ⟨⟨f₂, hf₂, -⟩, hv₂⟩ := existsUnique_induce_hom (ψ.comp φ) (X := X) (M := Z)
    (inducedMk ψ ((induce φ).obj X) 1 ∘ₗ inducedMk φ X 1) (fun a x => by
      change inducedMk ψ ((induce φ).obj X) 1 (inducedMk φ X 1 (X.ρ a x)) =
        inducedMk ψ ((induce φ).obj X) (ψ (φ a) * 1) (inducedMk φ X 1 x)
      rw [mul_one]
      have h := inducedMk_relation ψ ((induce φ).obj X) 1 (φ a) (inducedMk φ X 1 x)
      rw [one_mul] at h
      refine Eq.trans (congrArg (inducedMk ψ ((induce φ).obj X) 1) ?_) h.symm
      exact ((induce_obj_ρ φ X (φ a) 1 x).trans
        (by rw [mul_one, ← inducedMk_relation φ X 1 a x, one_mul])).symm)
  have hval : ∀ c b x, underlyingMap f₁ (inducedMk ψ ((induce φ).obj X) c (inducedMk φ X b x)) =
      inducedMk (ψ.comp φ) X (c * ψ b) x := fun c b x => by
    refine (hv₁ f₁ hf₁ c _).trans ((congrArg (Y.ρ c) (hv₀ f₀ hf₀ b x)).trans ?_)
    change inducedMk (ψ.comp φ) X (c * (ψ b * 1)) x = _
    rw [mul_one]
  refine ⟨⟨f₁, f₂, ?_, induce_hom_ext _ fun c x => ?_⟩, hval⟩
  · refine induce_hom_ext _ fun c z => ?_
    have h : underlyingMap f₂ ∘ₗ underlyingMap f₁ ∘ₗ inducedMk ψ ((induce φ).obj X) c =
        inducedMk ψ ((induce φ).obj X) c := inducedSpace_ext φ fun b x => by
      change underlyingMap f₂ (underlyingMap f₁ (inducedMk ψ ((induce φ).obj X) c (inducedMk φ X b x))) =
        inducedMk ψ ((induce φ).obj X) c (inducedMk φ X b x)
      rw [hval, hv₂ f₂ hf₂]
      change inducedMk ψ ((induce φ).obj X) (c * ψ b * 1) (inducedMk φ X 1 x) = _
      rw [mul_one]
      refine (inducedMk_relation ψ ((induce φ).obj X) c b (inducedMk φ X 1 x)).trans
        (congrArg (inducedMk ψ ((induce φ).obj X) c) ?_)
      exact (induce_obj_ρ φ X b 1 x).trans (by rw [mul_one])
    exact LinearMap.congr_fun h z
  · change underlyingMap f₁ (underlyingMap f₂ (inducedMk (ψ.comp φ) X c x)) = _
    rw [hv₂ f₂ hf₂]
    change underlyingMap f₁ (inducedMk ψ ((induce φ).obj X) (c * 1) (inducedMk φ X 1 x)) = _
    rw [hval, mul_one, map_one, mul_one]
    rfl

/-- Value. The character formula: if `b` carries a free basis to itself, `b sᵢ = s (σ i) φ(cᵢ)`,
its trace on the induced representation is the sum of the traces of the `cᵢ` at the fixed
points of `σ`. -/
theorem trace_induce_of_free {n : ℕ} (s : Fin n → B)
    (hs : Function.Bijective fun a : Fin n → A => ∑ i, s i * φ (a i)) (X : FDRep k A) (b : B)
    (σ : Fin n → Fin n) (c : Fin n → A) (hb : ∀ i, b * s i = s (σ i) * φ (c i)) :
    LinearMap.trace k ((induce φ).obj X).V (((induce φ).obj X).ρ b) =
      ∑ i, if σ i = i then LinearMap.trace k X.V (X.ρ (c i)) else 0 := by
  classical
  let u : (Fin n → X.V) →ₗ[k] InducedSpace φ X :=
    ∑ i, inducedMk φ X (s i) ∘ₗ LinearMap.proj i
  have hu : ∀ x, u x = ∑ i, inducedMk φ X (s i) (x i) := fun x => by simp [u]
  have hfin : Module.finrank k (Fin n → X.V) = Module.finrank k (InducedSpace φ X) := by
    have h := finrank_induce_of_free φ s hs X
    change Module.finrank k (InducedSpace φ X) = _ at h
    rw [h, Module.finrank_pi_fintype]
    simp
  have hsurj : Function.Surjective u := fun z => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero u⟩
    | add p q hp hq =>
      obtain ⟨p', hp⟩ := hp
      obtain ⟨q', hq⟩ := hq
      exact ⟨p' + q', by rw [map_add, hp, hq, Submodule.Quotient.mk_add]⟩
    | tmul d x =>
      obtain ⟨a, rfl⟩ := hs.2 d
      refine ⟨fun i => X.ρ (a i) x, ?_⟩
      change _ = inducedMk φ X (∑ i, s i * φ (a i)) x
      simp [hu, map_sum, inducedMk_relation]
  let e : (Fin n → X.V) ≃ₗ[k] InducedSpace φ X := LinearEquiv.ofBijective u
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj, hsurj⟩
  let T : (Fin n → X.V) →ₗ[k] (Fin n → X.V) :=
    ∑ i, LinearMap.single k (fun _ => X.V) (σ i) ∘ₗ X.ρ (c i) ∘ₗ LinearMap.proj i
  have hT : ((induce φ).obj X).ρ b = e.conj T := LinearMap.ext fun z => by
    obtain ⟨x, rfl⟩ := e.surjective z
    change ((induce φ).obj X).ρ b (u x) = e (T (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply]
    change (inducedObj φ X).ρ b (u x) = u (T x)
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hu, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inducedObj_ρ_inducedMk, hb, inducedMk_relation, hu, Finset.sum_eq_single (σ i)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hT]
  change LinearMap.trace k (InducedSpace φ X) (e.conj T) = _
  rw [LinearMap.trace_conj', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  by_cases h : σ i = i
  · rw [if_pos h, h]
    congr 1
    ext x
    simp
  · rw [if_neg h]
    convert map_zero (LinearMap.trace k X.V)
    ext x
    simp [Ne.symm h]

end Induce

section SymmetricGroup

open MonoidAlgebra

/-- The subgroup of order three of the symmetric group on three letters, as a homomorphism. -/
def rotationHom : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3) where
  toFun a := finRotate 3 ^ (Multiplicative.toAdd a).val
  map_one' := rfl
  map_mul' := by decide

/-- Example. In the symmetric group on three letters the coset representatives `e, (12)` of the
subgroup of order three are a free basis of the group algebra. -/
theorem rotation_free :
    Function.Bijective fun a : Fin 2 → MonoidAlgebra ℚ (Multiplicative (ZMod 3)) =>
      ∑ i, single (![1, Equiv.swap 0 1] i : Equiv.Perm (Fin 3)) (1 : ℚ) *
        mapDomainAlgHom ℚ ℚ rotationHom (a i) := by
  let Φ : (Fin 2 → MonoidAlgebra ℚ (Multiplicative (ZMod 3))) →ₗ[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
    ∑ i, LinearMap.mulLeft ℚ (single (![1, Equiv.swap 0 1] i : Equiv.Perm (Fin 3)) (1 : ℚ)) ∘ₗ
      (mapDomainAlgHom ℚ ℚ rotationHom).toLinearMap ∘ₗ LinearMap.proj i
  have hΦ : (⇑Φ) = fun a => ∑ i, single (![1, Equiv.swap 0 1] i : Equiv.Perm (Fin 3)) (1 : ℚ) *
      mapDomainAlgHom ℚ ℚ rotationHom (a i) := funext fun a => by simp [Φ]
  rw [← hΦ]
  have hsurj : Function.Surjective Φ := fun w => by
    induction w using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero Φ⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha, hb]⟩
    | single g r =>
      obtain ⟨i, h, rfl⟩ : ∃ i h, (![1, Equiv.swap 0 1] i : Equiv.Perm (Fin 3)) *
          rotationHom h = g := by revert g; decide
      refine ⟨Pi.single i (single h r), ?_⟩
      rw [hΦ]
      dsimp only
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp [single_mul_single]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [Module.finrank_pi_fintype, Module.finrank_eq_card_basis (MonoidAlgebra.basis _ ℚ),
    Module.finrank_eq_card_basis (MonoidAlgebra.basis _ ℚ)]
  simp [Fintype.card_perm]
  rfl

/-- Example. The trivial character of the subgroup of order three of the symmetric group on
three letters induces to the character `2, 0, 2` at the identity, a transposition and a
three-cycle: the sum of the trivial character and the sign. -/
theorem trace_induce_rotation :
    let X : FDRep ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :=
      { V := ℚ, ρ := (Algebra.lmul ℚ ℚ).comp (lift ℚ ℚ (Multiplicative (ZMod 3)) 1) }
    let χ := fun g : Equiv.Perm (Fin 3) => LinearMap.trace ℚ _
      (((induce (mapDomainAlgHom ℚ ℚ rotationHom)).obj X).ρ (single g 1))
    χ 1 = 2 ∧ χ (Equiv.swap 0 1) = 0 ∧ χ (finRotate 3) = 2 := by
  intro X χ
  let r : Fin 2 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1]
  have key : ∀ (g : Equiv.Perm (Fin 3)) (σ : Fin 2 → Fin 2)
      (h : Fin 2 → Multiplicative (ZMod 3)), (∀ i, g * r i = r (σ i) * rotationHom (h i)) →
      χ g = ∑ i, if σ i = i then (1 : ℚ) else 0 := fun g σ h hh => by
    refine (trace_induce_of_free (mapDomainAlgHom ℚ ℚ rotationHom)
      (fun i => single (r i) (1 : ℚ)) rotation_free X (single g 1) σ
      (fun i => single (h i) 1) fun i => by simp [single_mul_single, hh]).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : X.ρ (single (h i) (1 : ℚ)) = LinearMap.id := by
      change Algebra.lmul ℚ ℚ (lift ℚ ℚ (Multiplicative (ZMod 3)) 1 (single (h i) 1)) = _
      rw [lift_single, one_smul]
      exact LinearMap.ext fun y => one_mul y
    rw [h1, LinearMap.trace_id]
    simp [X]
  refine ⟨?_, ?_, ?_⟩
  · rw [key 1 id 1 (by decide)]; simp
  · rw [key (Equiv.swap 0 1) ![1, 0] 1 (by decide), Fin.sum_univ_two]; simp
  · rw [key (finRotate 3) id ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 2] (by decide)]; simp

end SymmetricGroup

end Hopf.FDRep.InduceSanity
