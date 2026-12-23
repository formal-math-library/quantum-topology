import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict.StringDiagram
import Canon.Lemmas.ComplementaryLemmas.CrossingCharge.Equations
import Canon.Lemmas.RefinedNotions.StringDiagram.Discrete
import Canon.Lemmas.RefinedNotions.StringDiagram.Examples

/-!
# Tests for the string diagrams of unbiased semistrict symmetric monoidal 2-categories

* Every 1-cell between the tensor products of two words labels a string (`exists_wire`), and there
  is a diagram between two rows of strings exactly when there is a 2-cell between their composites
  (`nonempty_diagram_iff`): a cup (`exists_cup`), another bracketing (`exists_assoc`), an ordinary
  string that passes one marked string of two (`exists_slide`).
* Figure 2.45, axiom (USS.1): `eval_X_assoc`, `eval_X_unit`. Figure 2.47, Lemma 2.35:
  `eval_X_XInv`, `eval_frobenius`.
* Figure 2.46, axioms (USS.3) and (USS.5): `eval_interchange`, `eval_pass_eq`. Axiom (USS.4):
  `exists_regroup`. The canonical isomorphism `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}`: `exists_blockIso`.
* A diagram tensored with an object stands for its 2-cell tensored with an identity
  (`eval_tensorLeft`, `eval_tensorRight`).
* The examples of the source: a diagram like that of Figure 2.43 (`isIso_eval_typical`), and the two
  sides of the axiom (SM4), Figure 2.49 (`eval_shuffle`).
* With the vectors of the plane as objects and the integers as 2-cells, two diagrams that end the
  strings `β^τ, β^τ` have the values `2 a²`, with `a` the area that the two vectors span, and `0`
  (`val_exchange_exchange`).
* In a 2-category without 1-cells between different objects no string joins different regions
  (`isEmpty_wire`), and in one without 2-cells between different 1-cells no diagram joins different
  labels (`isEmpty_diagram`).
-/

namespace RefinedNotions.StringDiagramTests

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {U : CategoryTheory.TensorUnit S} {π : Pentagonator S} {ν : TwoUnitors U}
  (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

/-- Every 1-cell between the tensor products of two words labels a string. -/
theorem exists_wire (a b : Σ n, Fin n → M) (f : tensorPow S U a.2 ⟶ tensorPow S U b.2) :
    ∃ p : UnbiasedWire S U a b, p.eval E = f :=
  ⟨.arc f, rfl⟩

variable {E}

/-- There is a diagram from the strings `p` to the strings `q` exactly when there is a 2-cell
between their composites. -/
theorem nonempty_diagram_iff {a b : Σ n, Fin n → M} (p q : UnbiasedWire S U a b) :
    Nonempty (UnbiasedDiagram E p q) ↔ Nonempty (p.eval E ⟶ q.eval E) :=
  ⟨fun ⟨d⟩ => ⟨d.eval⟩, fun ⟨φ⟩ => ⟨.coupon φ⟩⟩

/-- A 2-cell `1 ⟶ f` is drawn as a cup: its coupon has no string above. -/
theorem exists_cup (a : Σ n, Fin n → M) (f : tensorPow S U a.2 ⟶ tensorPow S U a.2)
    (φ : 𝟙 (tensorPow S U a.2) ⟶ f) :
    ∃ d : UnbiasedDiagram E (.id a) (.arc f), d.eval = φ :=
  ⟨.coupon φ, rfl⟩

/-- Strings may be bracketed in another way, by a diagram that stands for the associator. -/
theorem exists_assoc {a b c d : Σ n, Fin n → M} (p : UnbiasedWire S U a b)
    (q : UnbiasedWire S U b c) (r : UnbiasedWire S U c d) :
    ∃ D : UnbiasedDiagram E (.comp (.comp p q) r) (.comp p (.comp q r)), D.eval = (α_ _ _ _).hom :=
  ⟨.coupon (α_ _ _ _).hom, rfl⟩

/-- In the strings `⊗f, β^σ, β^τ` the first passes the second alone. -/
theorem exists_slide {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) :
    ∃ d : UnbiasedDiagram E
      (.comp (.arc (a := ⟨n, x⟩) (b := ⟨n, y⟩) (tensorPowHom S U f))
        (.comp (.braid σ y (y ∘ σ) rfl) (.braid τ (y ∘ σ) ((y ∘ σ) ∘ τ) rfl)))
      (.comp (.braid σ x (x ∘ σ) rfl)
        (.comp (.arc (a := ⟨n, x ∘ σ⟩) (b := ⟨n, y ∘ σ⟩) (tensorPowHom S U fun i => f (σ i)))
          (.braid τ (y ∘ σ) ((y ∘ σ) ∘ τ) rfl))),
      d.eval = (α_ _ _ _).inv ≫ (E.braidNat σ f).hom ▷ E.braid τ (y ∘ σ) ≫ (α_ _ _ _).hom := by
  refine ⟨.vcomp (.coupon (q := .comp (.comp (.arc (a := ⟨n, x⟩) (b := ⟨n, y⟩) (tensorPowHom S U f))
      (.braid σ y (y ∘ σ) rfl)) (.braid τ (y ∘ σ) ((y ∘ σ) ∘ τ) rfl)) (α_ _ _ _).inv)
    (.vcomp (.whiskerRight _ (.braidNat σ f (fun i => f (σ i)) rfl rfl fun _ => HEq.rfl))
      (.coupon (α_ _ _ _).hom)), ?_⟩
  exact congrArg (fun η => (α_ _ _ _).inv ≫ η ▷ E.braid τ (y ∘ σ) ≫ (α_ _ _ _).hom)
    (Category.comp_id (E.braidNat σ f).hom)

variable (E)

/-- The associativity of Figure 2.45: of three strings `β`, it does not matter which two are
joined first. -/
theorem eval_X_assoc {n : ℕ} (σ σ' σ'' ρ : Equiv.Perm (Fin n)) (hρ : ρ = σ * σ' * σ'')
    (hρ' : ρ = σ * (σ' * σ'')) (x y z t : Fin n → M) (hy : y = x ∘ σ) (hz : z = y ∘ σ')
    (ht : t = z ∘ σ'') :
    (UnbiasedDiagram.vcomp (.whiskerRight (.braid σ'' z t ht) (.X σ σ' (σ * σ') x y z hy hz rfl))
      (.X (σ * σ') σ'' ρ x z t (by subst hz hy; rfl) ht hρ)).eval (E := E) =
    (UnbiasedDiagram.vcomp (.coupon (α_ _ _ _).hom)
      (.vcomp (.whiskerLeft (.braid σ x y hy) (.X σ' σ'' (σ' * σ'') y z t hz ht rfl))
        (.X σ (σ' * σ'') ρ x y t hy (by subst ht hz; rfl) hρ'))).eval (E := E) := by
  subst ht hz hy
  refine eq_of_heq (HEq.trans ?_ ((E.X_assoc σ σ' σ'' x).trans ?_))
  · subst hρ; rfl
  · subst hρ'; rfl

/-- The unit laws of Figure 2.45: a string `β^e` that begins at `X^e` and is joined to `β^σ` from
either side may be left out. -/
theorem eval_X_unit {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → M) (hy : y = x ∘ σ) :
    (UnbiasedDiagram.vcomp (.whiskerLeft (.braid σ x y hy) (.Xe 1 y rfl))
      (.X σ 1 σ x y y hy rfl (mul_one σ).symm)).eval (E := E) = (ρ_ _).hom ∧
    (UnbiasedDiagram.vcomp (.whiskerRight (.braid σ x y hy) (.Xe 1 x rfl))
      (.X 1 σ σ x x y rfl hy (one_mul σ).symm)).eval (E := E) = (λ_ _).hom := by
  subst hy
  exact ⟨E.X_right_unit σ x, E.X_left_unit σ x⟩

/-- The first relations of Figure 2.47: joining and splitting `β^σ, β^{σ'}` in either order is
nothing. -/
theorem eval_X_XInv {n : ℕ} (σ σ' ρ : Equiv.Perm (Fin n)) (x y z : Fin n → M) (h : y = x ∘ σ)
    (h' : z = y ∘ σ') (hρ : ρ = σ * σ') :
    (UnbiasedDiagram.vcomp (.X σ σ' ρ x y z h h' hρ) (.XInv σ σ' ρ x y z h h' hρ)).eval (E := E) =
      𝟙 _ ∧
    (UnbiasedDiagram.vcomp (.XInv σ σ' ρ x y z h h' hρ) (.X σ σ' ρ x y z h h' hρ)).eval (E := E) =
      𝟙 _ := by
  exact ⟨UnbiasedDiagram.eval_X_comp_XInv σ σ' ρ h h' hρ,
    UnbiasedDiagram.eval_XInv_comp_X σ σ' ρ h h' hρ⟩

/-- The Frobenius relation of Lemma 2.35: splitting `β^{σσ'}` and then joining `β^{σ'}` to
`β^{σ''}` is joining `β^{σσ'}` to `β^{σ''}` and then splitting off `β^σ`. -/
theorem eval_frobenius {n : ℕ} (σ σ' σ'' ρ : Equiv.Perm (Fin n)) (hρ : ρ = σ * σ' * σ'')
    (hρ' : ρ = σ * (σ' * σ'')) (x y z t : Fin n → M) (hy : y = x ∘ σ) (hz : z = y ∘ σ')
    (ht : t = z ∘ σ'') :
    (UnbiasedDiagram.vcomp (.whiskerRight (.braid σ'' z t ht)
        (.XInv σ σ' (σ * σ') x y z hy hz rfl)) (.vcomp (.coupon (α_ _ _ _).hom)
        (.whiskerLeft (.braid σ x y hy) (.X σ' σ'' (σ' * σ'') y z t hz ht rfl)))).eval (E := E) =
    (UnbiasedDiagram.vcomp (.X (σ * σ') σ'' ρ x z t (by subst hz hy; rfl) ht hρ)
      (.XInv σ (σ' * σ'') ρ x y t hy (by subst ht hz; rfl) hρ')).eval (E := E) := by
  have h := eval_X_assoc E σ σ' σ'' ρ hρ hρ' x y z t hy hz ht
  have h₁ := (eval_X_XInv E σ σ' (σ * σ') x y z hy hz rfl).2
  have h₂ := (eval_X_XInv E σ (σ' * σ'') ρ x y t hy (by subst ht hz; rfl) hρ').1
  simp only [UnbiasedDiagram.eval, UnbiasedWire.eval] at h h₁ h₂ ⊢
  have key : ∀ {C : Type v} [Category.{w} C] {a b c d e : C} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c}
      {k : c ⟶ d} {l : a ⟶ e} {m : d ⟶ e} {m' : e ⟶ d}, f' ≫ l = g ≫ k ≫ m → f ≫ f' = 𝟙 a →
      m ≫ m' = 𝟙 d → f ≫ g ≫ k = l ≫ m' := by
    intro C _ a b c d e f f' g k l m m' h h₁ h₂
    rw [← Category.comp_id k, ← h₂, ← Category.assoc k, ← Category.assoc g, ← h, Category.assoc,
      ← Category.assoc f, h₁, Category.id_comp]
  exact key h ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ _) h₁).trans
    (id_whiskerRight _ _))) h₂

/-- The first relation of Figure 2.46, axiom (USS.3): the interchanger `φ⊗`, drawn as a coupon
between `β^{σ⊔id}, β^{id⊔σ'}` and `β^{id⊔σ'}, β^{σ⊔id}`, may be replaced by joining and
splitting. -/
theorem eval_interchange {n k : ℕ} (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin k))
    (l r ρ : Equiv.Perm (Fin (n + k))) (hl : l = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
    (hr : r = finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) (hρ : ρ = l * r) (hρ' : ρ = r * l)
    (x y y' z : Fin (n + k) → M) (hy : y = x ∘ l) (hz : z = y ∘ r) (hy' : y' = x ∘ r)
    (hz' : z = y' ∘ l)
    (φ : (UnbiasedWire.comp (.braid l x y hy) (.braid r y z hz)).eval E ⟶
      (UnbiasedWire.comp (.braid r x y' hy') (.braid l y' z hz')).eval E)
    (hφ : HEq φ (S.tensorNat (idNat (E.braid σ fun i => x (Fin.castAdd k i)))
      (idNat (E.braid σ' fun i => x (Fin.natAdd n i))).symm).hom) :
    (UnbiasedDiagram.coupon φ).eval =
      (UnbiasedDiagram.vcomp (.X l r ρ x y z hy hz hρ)
        (.XInv r l ρ x y' z hy' hz' hρ')).eval := by
  have h : φ ≫ (UnbiasedDiagram.X (E := E) r l ρ x y' z hy' hz' hρ').eval =
      (UnbiasedDiagram.X (E := E) l r ρ x y z hy hz hρ).eval := by
    subst hl hr hy hz hy' hρ
    have hc : ∀ z h, HEq ((UnbiasedWire.comp
        (.braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x _ rfl)
        (.braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) _ z h)).eval E)
        (E.braid (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x ≫
          E.braid (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) _) := by rintro _ rfl; rfl
    exact (eq_of_heq (E.X_interchange σ σ' x (hc _ hz') φ hφ (congr_arg_heq (E.braid · x) hρ') _
      (UnbiasedDiagram.eval_X_heq _ _ _ _ _ _))).symm
  have h' := (eval_X_XInv E r l ρ x y' z hy' hz' hρ').1
  change φ = (UnbiasedDiagram.X l r ρ x y z hy hz hρ).eval ≫
    (UnbiasedDiagram.XInv r l ρ x y' z hy' hz' hρ').eval
  rw [← h, Category.assoc]
  exact (Category.comp_id φ).symm.trans (congrArg (φ ≫ ·) h'.symm)

/-- (USS.4): the string `β^ρ` at the letters, where `ρ` moves whole blocks, may be read as `β^σ` at
the blocks, by a diagram that stands for an identity. -/
theorem exists_regroup {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (xs : ∀ i, Fin (m i) → M) :
    ∃ (d : UnbiasedDiagram E (StringDiagram.blockString E.isGrayMonoid σ (fun _ => 1) xs)
      (.braid σ (fun i => tensorPow S U (xs i)) _ rfl)) (e : _), d.eval = eqToHom e :=
  ⟨StringDiagram.regroup E σ xs, _, StringDiagram.eval_regroup E σ xs⟩

/-- The canonical isomorphism `⊗ⁿ β^{τᵢ} ≅ β^{⊔τᵢ}` is a diagram from an ordinary string to a marked
one. -/
theorem exists_blockIso {n : ℕ} {m : Fin n → ℕ} (τ : ∀ i, Equiv.Perm (Fin (m i)))
    (xs : ∀ i, Fin (m i) → M) :
    ∃ d : UnbiasedDiagram E (.arc (a := ⟨n, fun i => tensorPow S U (xs i)⟩)
        (b := ⟨n, fun i => tensorPow S U (xs i ∘ τ i)⟩)
        (tensorPowHom S U fun i => E.braid (τ i) (xs i)))
      (StringDiagram.blockString E.isGrayMonoid 1 τ xs),
      d.eval = (E.blockIso m τ xs (StringDiagram.eval_blockString_heq E 1 τ xs)).hom :=
  ⟨StringDiagram.blockCoupon E τ xs, StringDiagram.eval_blockCoupon E τ xs⟩

/-- The second relation of Figure 2.46, axiom (USS.5): the coupon at which `⊗ⁿ β^{τᵢ}` passes `β^σ`
has the value of the diagram that joins both to one string `β` at the letters and splits it the
other way. -/
theorem eval_pass_eq {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → M) :
    (StringDiagram.pass E σ τ xs).eval = (StringDiagram.passLetters E σ τ xs).eval :=
  StringDiagram.eval_pass_eq E σ τ xs

/-- A diagram of the kind of Figure 2.43, with the coupons `(X^e)⁻¹`, `β^γ_{(f)}`, `X^{ρ,ρ'}`,
`(X^{σ,τ})⁻¹`, `φ⊗`, `ϕ` and `ϕ'`. All but the last two are invertible, so that its value is
invertible if these are. -/
theorem isIso_eval_typical {n k : ℕ} {σ : Equiv.Perm (Fin n)} {σ' : Equiv.Perm (Fin k)}
    {γ l r ρ ρ' τ : Equiv.Perm (Fin (n + k))} {x y w w' w₁ w₂ t : Fin (n + k) → M}
    {b c : Σ n, Fin n → M} (hl : l = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
    (hr : r = finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) (hτ : ρ * ρ' = r * τ)
    (hw : w = (y ∘ γ) ∘ l) (hw' : w' = w ∘ ρ) (ht : t = w' ∘ ρ') (hw₁ : w₁ = w ∘ r)
    (ht' : t = w₁ ∘ τ) (hw₂ : w₂ = (y ∘ γ) ∘ r) (hw₁' : w₁ = w₂ ∘ l) (f₁ : ∀ i, x i ⟶ y i)
    (f₂ : tensorPow S U (y ∘ γ) ⟶ tensorPow S U b.2) (f₃ : tensorPow S U b.2 ⟶ tensorPow S U w)
    (f₄ : tensorPow S U x ⟶ tensorPow S U c.2) (f₅ : tensorPow S U c.2 ⟶ tensorPow S U y)
    (ϕ : f₂ ≫ f₃ ⟶ (UnbiasedWire.braid l (y ∘ γ) w hw).eval E)
    (ϕ' : tensorPowHom S U f₁ ⟶ f₄ ≫ f₅) (hϕ : IsIso ϕ) (hϕ' : IsIso ϕ') :
    IsIso (StringDiagram.typical hl hr hτ hw hw' ht hw₁ ht' hw₂ hw₁' f₁ f₂ f₃ f₄ f₅ ϕ ϕ').eval := by
  have comm := StringDiagram.sum_mul_comm hl hr
  have h₁ := StringDiagram.isIso_eval_X (E := E) hw' ht rfl
  have h₂ : IsIso (UnbiasedDiagram.XInv r τ _ w w₁ t hw₁ ht' hτ : UnbiasedDiagram E _ _).eval :=
    ⟨_, UnbiasedDiagram.eval_XInv_comp_X _ _ _ _ _ _, UnbiasedDiagram.eval_X_comp_XInv _ _ _ _ _ _⟩
  have h₃ := StringDiagram.isIso_eval_X (E := E) hw₂ hw₁' comm
  have h₄ := StringDiagram.isIso_eval_X (E := E) hw hw₁ rfl
  rw [← StringDiagram.eval_interchanger_comp_X hl hr hw hw₁ hw₂ hw₁' rfl comm] at h₄
  have h₅ := IsIso.of_isIso_comp_right (StringDiagram.interchanger hl hr hw hw₁ hw₂ hw₁').eval
    (UnbiasedDiagram.X (E := E) r l _ _ _ _ hw₂ hw₁' comm).eval
  have left {a b c : M} {f : a ⟶ b} {g h : b ⟶ c} {η : g ⟶ h} : IsIso η → IsIso (f ◁ η) :=
    fun _ => inferInstance
  have right {a b c : M} {f g : a ⟶ b} {h : b ⟶ c} {η : f ⟶ g} : IsIso η → IsIso (η ▷ h) :=
    fun _ => inferInstance
  have comp {a b : M} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} :
      IsIso η → IsIso θ → IsIso (η ≫ θ) := IsIso.comp_isIso'
  exact comp (right (E.Xe x).isIso_inv) <| left <| comp
    (right (comp (comp inferInstance (E.braidNat γ f₁).isIso_inv) (right hϕ'))) <| left <|
    comp (right hϕ) <| comp (left (comp h₁ h₂)) <| comp (Iso.isIso_inv (α_ _ _ _)) (right h₅)

/-- Figure 2.49, the two sides of the axiom (SM4): the string `β^ρ` is opened into four, with
`β^{σ⊔id}` and `β^{id⊔σ'}` in the middle in either order, and the interchanger `φ⊗` turns one order
into the other. -/
theorem eval_shuffle {n k : ℕ} (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin k))
    (l r μ μ' ρ : Equiv.Perm (Fin (n + k))) (hl : l = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
    (hr : r = finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) (x x₁ x₂ x₂' x₃ x₄ : Fin (n + k) → M)
    (h₁ : x₁ = x ∘ μ) (h₂ : x₂ = x₁ ∘ l) (h₃ : x₃ = x₂ ∘ r) (h₂' : x₂' = x₁ ∘ r)
    (h₃' : x₃ = x₂' ∘ l) (h₄ : x₄ = x₃ ∘ μ') (hρ : ρ = μ * l * (r * μ'))
    (hρ' : ρ = μ * r * (l * μ')) :
    ((StringDiagram.openFour h₁ h₂ h₃ h₄ hρ).vcomp (.whiskerRight _ (.whiskerLeft _
      (StringDiagram.interchanger hl hr h₂ h₃ h₂' h₃')))).eval (E := E) =
      (StringDiagram.openFour h₁ h₂' h₃' h₄ hρ').eval :=
  StringDiagram.eval_shuffle hl hr h₁ h₂ h₃ h₂' h₃' h₄ hρ hρ'

variable {E}

/-- A diagram tensored with `z` on the left stands for its 2-cell tensored with `1_{1_z}`: for the
marked coupons this is axiom (USS.2). -/
theorem eval_tensorLeft (z : M) {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b}
    (d : UnbiasedDiagram E p q) : (d.tensorLeft z).eval = eqToHom (p.eval_tensorLeft E z) ≫
      S.tensor.map₂ (𝟙 (𝟙 z) ×ₘ d.eval) ≫ eqToHom (q.eval_tensorLeft E z).symm :=
  d.eval_tensorLeft z

/-- A diagram tensored with `z` on the right stands for its 2-cell tensored with `1_{1_z}`. -/
theorem eval_tensorRight (z : M) {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b}
    (d : UnbiasedDiagram E p q) :
    HEq (d.tensorRight z).eval (S.tensor.map₂ (f := p.eval E ×ₘ 𝟙 z) (g := q.eval E ×ₘ 𝟙 z)
      (d.eval ×ₘ 𝟙 (𝟙 z))) :=
  d.eval_tensorRight_heq z

end General

section Values

/-- The exchange of two letters. -/
theorem pair_comp_swap {M : Type u} (x y : M) : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

open ComplementaryLemmas.CrossingCharge in
/-- Two strings `β^τ` of the exchange `τ` can be joined by `X^{τ,τ}` and then ended by `(X^e)⁻¹`.
With the vectors of the plane as objects and the integers as 2-cells, this diagram has the value
`2 a²` on two vectors that span the oriented area `a`: it is not the one in which an identity coupon
ends both strings. -/
theorem val_exchange_exchange (x y : DiscDeloop (ℤ × ℤ) ℤ) :
    DiscDeloop.val ℤ (UnbiasedDiagram.vcomp (E := unbiased planePairing square)
      (.X (Equiv.swap 0 1) (Equiv.swap 0 1) 1 ![x, y] ![y, x] ![x, y] (pair_comp_swap x y)
        (pair_comp_swap y x) (Equiv.swap_mul_self 0 1).symm) (.XeInv 1 ![x, y] rfl)).eval =
      2 * area x.pt y.pt ^ 2 ∧
    DiscDeloop.val ℤ (UnbiasedDiagram.coupon (E := unbiased planePairing square)
      (p := .comp (.braid (Equiv.swap 0 1) ![x, y] ![y, x] (pair_comp_swap x y))
        (.braid (Equiv.swap 0 1) ![y, x] ![x, y] (pair_comp_swap y x))) (q := .id ⟨2, ![x, y]⟩)
      (eqToHom (Subsingleton.elim _ _))).eval = 0 := by
  refine ⟨?_, DiscDeloop.val_eqToHom _⟩
  have hX := val_eq_of_heq (UnbiasedDiagram.eval_X_heq (E := unbiased planePairing square)
    (Equiv.swap 0 1) (Equiv.swap 0 1) 1 (x := ![x, y]) (y := ![y, x]) (z := ![x, y])
    (pair_comp_swap x y) (pair_comp_swap y x) (Equiv.swap_mul_self 0 1).symm)
  refine (congrArg₂ (· + ·) hX (DiscDeloop.val_inv _)).trans ?_
  change xVal planePairing square _ _ _ + -0 = _
  rw [xVal_swap, twistVal, crossing_planePairing, crossing_planePairing]
  change area x.pt y.pt ^ 2 + area y.pt x.pt ^ 2 + -0 = _
  ring

/-- In the 2-category with two objects, the group `ℤ/2`, and no 1-cells between them, no string
leads from the empty word to the letter `1`. -/
theorem isEmpty_wire : IsEmpty (UnbiasedWire
    (StringDiagram.Graded.tensorAssociator (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
    (StringDiagram.Graded.tensorUnit _ _) ⟨0, Fin.elim0⟩
    ⟨1, fun _ => StringDiagram.Graded.obj (Multiplicative.ofAdd 1)⟩) :=
  not_nonempty_iff.1 fun h => absurd (StringDiagram.Graded.nonempty_wire_iff.1 h) (by decide)

/-- If every 2-cell is an identity, no diagram begins without strings and ends in one string with a
non-trivial label in `ℤ/2`. -/
theorem isEmpty_diagram
    (a : Σ n, Fin n → StringDiagram.Graded (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :
    IsEmpty (UnbiasedDiagram (StringDiagram.Graded.unbiased _ _) (.id a)
      (.arc (StringDiagram.Graded.hom rfl (Multiplicative.ofAdd 1)))) :=
  StringDiagram.Graded.isEmpty_diagram a (by decide)

end Values

end RefinedNotions.StringDiagramTests
