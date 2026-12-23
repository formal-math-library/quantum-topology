import Canon.AlgebraicTopology.Operad.Endomorphism

universe u

open CategoryTheory

/-- A *Σ-object* (symmetric sequence of spaces): spaces `C[n]`, `n ≥ 0`, with a continuous right
`Σₙ`-action, written as relabelling along bijections `Fin m ≃ Fin n`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-def-symmetric-sequence-3. -/
structure SigmaObject : Type (u + 1) where
  /-- The space `C[n]`. -/
  obj : ℕ → Type u
  /-- The topology on `C[n]`. -/
  [top : ∀ n, TopologicalSpace (obj n)]
  /-- Relabelling along a bijection (the symmetric-group action). -/
  relabel : ∀ {m n : ℕ}, (Fin m ≃ Fin n) → obj m → obj n
  continuous_relabel : ∀ {m n : ℕ} (e : Fin m ≃ Fin n), Continuous (relabel e)
  relabel_refl : ∀ {n : ℕ} (c : obj n), relabel (.refl _) c = c
  relabel_trans : ∀ {l m n : ℕ} (e : Fin l ≃ Fin m) (f : Fin m ≃ Fin n) (c : obj l),
    relabel (e.trans f) c = relabel f (relabel e c)

attribute [instance] SigmaObject.top

/-- The Σ-object underlying an operad, forgetting unit and composition.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-def-symmetric-sequence-3. -/
def UnreducedOperad.toSigmaObject (C : UnreducedOperad.{u}) : SigmaObject.{u} where
  obj := C.ops
  relabel := C.relabel
  continuous_relabel := C.continuous_relabel
  relabel_refl := by intros; rw [C.relabel_refl]
  relabel_trans := by intros; rw [C.relabel_trans]

namespace SigmaObject

/-- A *map of Σ-objects*: continuous `Σₙ`-equivariant maps `C[n] → D[n]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-def-symmetric-sequence-3. -/
@[ext]
structure Hom (C D : SigmaObject.{u}) where
  /-- The component `C[n] → D[n]`. -/
  app : ∀ n, C(C.obj n, D.obj n)
  map_relabel : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.obj m),
    app n (C.relabel e c) = D.relabel e (app m c)

/-- The category of Σ-objects.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-def-symmetric-sequence-3. -/
instance : Category SigmaObject.{u} where
  Hom := Hom
  id _ := ⟨fun _ ↦ .id _, fun _ _ ↦ rfl⟩
  comp φ ψ := ⟨fun n ↦ (ψ.app n).comp (φ.app n), fun e c ↦ by
    simp only [ContinuousMap.comp_apply, φ.map_relabel, ψ.map_relabel]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The *functor `F_C` of a Σ-object*, `F_C(X) = ⊔_{n ≥ 0} C[n] ×_{Σₙ} Xⁿ`, the orbit space of
`C[n] × Xⁿ` under `(cσ, y) ~ (c, σy)`; a map of Σ-objects gives a natural transformation.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-functor-f-c-associated-to-a-object-c-on-spaces. -/
def analytic : SigmaObject.{u} ⥤ TopCat.{u} ⥤ TopCat.{u} where
  obj C :=
    { obj X := TopCat.of (Quot fun a b : Σ n, C.obj n × (Fin n → X) ↦
        ∃ e : Fin b.1 ≃ Fin a.1, a.2.1 = C.relabel e b.2.1 ∧ b.2.2 = a.2.2 ∘ e)
      map f := TopCat.ofHom ⟨Quot.map (Sigma.map id fun _ p ↦ (p.1, fun i ↦ f (p.2 i)))
          fun _ _ ⟨e, h, h'⟩ ↦ ⟨e, h, congrArg (fun y ↦ fun i ↦ f (y i)) h'⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.sigma_map fun _ ↦
          continuous_fst.prodMk (continuous_pi fun i ↦ f.hom.continuous.comp
            ((continuous_apply i).comp continuous_snd))))⟩
      map_id _ := by ext x; induction x using Quot.ind; rfl
      map_comp _ _ := by ext x; induction x using Quot.ind; rfl }
  map φ :=
    { app X := TopCat.ofHom ⟨Quot.map (Sigma.map id fun n p ↦ (φ.app n p.1, p.2))
          fun _ _ ⟨e, h, h'⟩ ↦
          ⟨e, (congrArg (φ.app _) h).trans (φ.map_relabel e _), h'⟩,
        continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.sigma_map fun n ↦
          ((φ.app n).continuous.comp continuous_fst).prodMk continuous_snd))⟩
      naturality _ _ _ := by ext x; induction x using Quot.ind; rfl }
  map_id _ := by ext X x; induction x using Quot.ind; rfl
  map_comp _ _ := by ext X x; induction x using Quot.ind; rfl

/-- The class `[c; y] ∈ F_C(X)` of `(c, y) ∈ C[n] × Xⁿ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-functor-f-c-associated-to-a-object-c-on-spaces. -/
def analyticMk (C : SigmaObject.{u}) {X : TopCat.{u}} {n : ℕ} (c : C.obj n) (y : Fin n → X) :
    (analytic.obj C).obj X :=
  Quot.mk _ ⟨n, c, y⟩

/-- The *unit Σ-object* `I`: `I[1]` a point, `I[n] = ∅` for `n ≠ 1`; `F_I` is the identity.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-def-unit-object-i. -/
def unit : SigmaObject.{u} where
  obj n := {_x : PUnit.{u + 1} // n = 1}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

/-- The Σ-object `[d] ↦ ⊔ᵢ P i ×_{~} Iso(Fin (ar i), Fin d)`, `(q, ρ) ~ (p, e ρ)` whenever
`r e p q` (`q` is `p` moved along `e`), `Σ_d` acting on `ρ`; the shape of `⊗` and `∘`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-tensor-product-c-d-of-objects. -/
def ofRaw {ι : Type} (ar : ι → ℕ) (P : ι → Type u) [∀ i, TopologicalSpace (P i)]
    (r : ∀ {i j : ι}, (Fin (ar i) ≃ Fin (ar j)) → P i → P j → Prop) : SigmaObject.{u} where
  obj d := Quot fun a b : Σ x : (Σ i, Fin (ar i) ≃ Fin d), P x.1 ↦
    ∃ e : Fin (ar b.1.1) ≃ Fin (ar a.1.1), r e b.2 a.2 ∧ b.1.2 = e.trans a.1.2
  relabel σ := Quot.map (Sigma.map (fun x ↦ ⟨x.1, x.2.trans σ⟩) fun _ ↦ id)
    fun _ _ ⟨e, h, h'⟩ ↦ ⟨e, h, congrArg (·.trans σ) h'⟩
  continuous_relabel _ := continuous_quot_lift _
    (continuous_quot_mk.comp (Continuous.sigma_map fun _ ↦ continuous_id))
  relabel_refl x := by induction x using Quot.ind; rfl
  relabel_trans _ _ x := by induction x using Quot.ind; rfl

/-- The *tensor product* `(C ⊗ D)[d] = ⊔_{m+n=d} (C[m] × D[n]) ×_{Σₘ×Σₙ} Σ_d`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-tensor-product-c-d-of-objects. -/
def tensor (C D : SigmaObject.{u}) : SigmaObject.{u} :=
  ofRaw (ι := ℕ × ℕ) (fun i ↦ i.1 + i.2) (fun i ↦ C.obj i.1 × D.obj i.2) fun {i j} e p q ↦
    ∃ (f : Fin i.1 ≃ Fin j.1) (g : Fin i.2 ≃ Fin j.2),
      e = finSumFinEquiv.symm.trans ((f.sumCongr g).trans finSumFinEquiv) ∧
      q = (C.relabel f p.1, D.relabel g p.2)

/-- The class `[c, d; ρ] ∈ (C ⊗ D)[k]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-tensor-product-c-d-of-objects. -/
def tensorMk {C D : SigmaObject.{u}} {m n k : ℕ} (c : C.obj m) (d : D.obj n)
    (ρ : Fin (m + n) ≃ Fin k) : (C.tensor D).obj k :=
  Quot.mk _ ⟨⟨(m, n), ρ⟩, (c, d)⟩

/-- The *composition product* `C ∘ D = ⊔ₘ C[m] ×_{Σₘ} D^{⊗m}`, so that
`(C ∘ D)[d] = ⊔_{m, i₁+⋯+iₘ = d} (C[m] × D[i₁] × ⋯ × D[iₘ]) ×_{Σₘ ≀ (Σ_{i₁}×⋯×Σ_{iₘ})} Σ_d`,
`Σₘ` permuting the blocks.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-composition-product-c-d-of-objects. -/
def composition (C D : SigmaObject.{u}) : SigmaObject.{u} :=
  ofRaw (ι := Σ k : ℕ, Fin k → ℕ) (fun x ↦ ∑ i, x.2 i) (fun x ↦ C.obj x.1 × ∀ i, D.obj (x.2 i))
    fun {x y} e p q ↦ ∃ (f : Fin x.1 ≃ Fin y.1) (τ : ∀ i, Fin (x.2 i) ≃ Fin (y.2 (f i))),
      e = finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongr (β₂ := fun i ↦ Fin (y.2 i)) f τ).trans finSigmaFinEquiv) ∧
      q.1 = C.relabel f p.1 ∧ ∀ i, q.2 (f i) = D.relabel (τ i) (p.2 i)

/-- The class `[c; d₁, …, dₖ; ρ] ∈ (C ∘ D)[n]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-composition-product-c-d-of-objects. -/
def compositionMk {C D : SigmaObject.{u}} {k n : ℕ} (js : Fin k → ℕ) (c : C.obj k)
    (d : ∀ i, D.obj (js i)) (ρ : Fin (∑ i, js i) ≃ Fin n) : (C.composition D).obj n :=
  Quot.mk _ ⟨⟨⟨k, js⟩, ρ⟩, (c, d)⟩

/-- The *action of `∘` on maps*: `φ : C → C'` and `ψ : D → D'` give `φ ∘ ψ : C ∘ D → C' ∘ D'`,
`[c; d₁, …, dₖ; ρ] ↦ [φ c; ψ d₁, …, ψ dₖ; ρ]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.3, unnumbered.
Catalogue: ht-con-composition-product-c-d-of-objects. -/
def compositionMap {C C' D D' : SigmaObject.{u}} (φ : C ⟶ C') (ψ : D ⟶ D') :
    C.composition D ⟶ C'.composition D' where
  app n := ⟨Quot.map (Sigma.map id fun x p ↦ (φ.app x.1.1 p.1, fun i ↦ ψ.app _ (p.2 i)))
      fun _ _ ⟨e, ⟨f, τ, he, h, h'⟩, hρ⟩ ↦ ⟨e, ⟨f, τ, he,
        (congrArg (φ.app _) h).trans (φ.map_relabel f _),
        fun i ↦ (congrArg (ψ.app _) (h' i)).trans (ψ.map_relabel (τ i) _)⟩, hρ⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.sigma_map fun _ ↦
      ((φ.app _).continuous.comp continuous_fst).prodMk (continuous_pi fun i ↦
        (ψ.app _).continuous.comp ((continuous_apply i).comp continuous_snd))))⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- A *monoid for `∘`*: maps of Σ-objects `η : I → C`, `μ : C ∘ C → C`, the unit and associativity
diagrams evaluated on the generators `[c; d₁, …, dₖ]` (writing `γ(c; d) = μ[c; d]`):
`γ(η; c) = c`, `γ(c; η, …, η) = c`, `γ(γ(c; d); e) = γ(c; γ(d₁; e), …)` up to block reindexing.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-def-monoid-in-the-category-of-objects. -/
structure CompMonoid (C : SigmaObject.{u}) where
  /-- The unit `η : I ⟶ C`. -/
  one : unit ⟶ C
  /-- The multiplication `μ : C ∘ C ⟶ C`. -/
  mul : C.composition C ⟶ C
  one_mul : ∀ {j : ℕ} (c : C.obj j),
    mul.app _ (compositionMk (fun _ : Fin 1 ↦ j) (one.app 1 ⟨⟨⟩, by decide⟩) (fun _ ↦ c)
        (.refl _)) =
      C.relabel ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin j).symm.trans finSigmaFinEquiv) c
  mul_one : ∀ {k : ℕ} (c : C.obj k),
    mul.app _ (compositionMk (fun _ ↦ 1) c (fun _ ↦ one.app 1 ⟨⟨⟩, by decide⟩) (.refl _)) =
      C.relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv) c
  mul_assoc : ∀ {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (c : C.obj k)
      (d : ∀ i, C.obj (js i)) (e : ∀ m, C.obj (ls m)),
    mul.app _ (compositionMk ls (mul.app _ (compositionMk js c d (.refl _))) e (.refl _)) =
      C.relabel ((finSigmaFinEquiv (n := fun i ↦
        ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans ((Equiv.sigmaCongrRight fun i ↦
        (finSigmaFinEquiv (n := fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
        ((Equiv.sigmaAssoc fun i l ↦ Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
        ((Equiv.sigmaCongrLeft (β := fun m ↦ Fin (ls m)) finSigmaFinEquiv).trans
        finSigmaFinEquiv))))
      (mul.app _ (compositionMk (fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) c (fun i ↦
        mul.app _ (compositionMk (fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩)) (d i)
          (fun l ↦ e (finSigmaFinEquiv ⟨i, l⟩)) (.refl _))) (.refl _)))

/-- A *map of `∘`-monoids* `(C, η, μ) → (D, η', μ')`: a map of Σ-objects `f : C → D` with
`η ≫ f = η'` and `μ ≫ f = (f ∘ f) ≫ μ'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-def-monoid-in-the-category-of-objects. -/
@[ext]
structure CompMonoid.Hom {C D : SigmaObject.{u}} (M : C.CompMonoid) (N : D.CompMonoid) where
  /-- The underlying map of Σ-objects. -/
  hom : C ⟶ D
  one_hom : M.one ≫ hom = N.one
  mul_hom : M.mul ≫ hom = compositionMap hom hom ≫ N.mul

/-- A Σ-object with a `∘`-monoid structure (a Σ-object-monoid).
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-def-monoid-in-the-category-of-objects. -/
structure CompMonoidCat : Type (u + 1) where
  /-- The underlying Σ-object. -/
  X : SigmaObject.{u}
  /-- The `∘`-monoid structure. -/
  mon : X.CompMonoid

/-- The category of `∘`-monoids and their maps.
See more: Rezk, Notes on the Hopkins–Miller theorem, §11.4, unnumbered.
Catalogue: ht-def-monoid-in-the-category-of-objects. -/
instance : Category CompMonoidCat.{u} where
  Hom A B := CompMonoid.Hom A.mon B.mon
  id A := ⟨𝟙 A.X, Category.comp_id _, Hom.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind; rfl⟩
  comp {A _ C} f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.one_hom, g.one_hom],
    Hom.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦ by
      induction x using Quot.ind with
      | mk a =>
        exact (congrArg (g.hom.app n) (congrArg (fun φ ↦ Hom.app φ n (Quot.mk _ a))
          f.mul_hom)).trans (congrArg (fun φ ↦ Hom.app φ n
            ((compositionMap f.hom f.hom).app n (Quot.mk _ a))) g.mul_hom)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end SigmaObject
