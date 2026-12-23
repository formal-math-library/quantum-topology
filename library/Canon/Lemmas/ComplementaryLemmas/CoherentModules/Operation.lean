import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Over

/-!
# Operations in two variables over the simplex category

Let `q : 𝒜 ⥤ Δᵒᵖ` and `R : 𝒳 ⥤ 𝒜` be such that an object of `𝒳` over `[j + n]` is a pair of an
object of `𝒜` over `[n]` and an object of `𝒳` over `[j]`.  For `j = 1` and `R` the identity this is
the situation of the homotopy category of a monoidal infinity-category, for `j = 0` that of an
infinity-category tensored over it.  A tensor product is given by an object that stands for the pair
of the two variables; its values at arrows are then arrows, and the associator is the arrow through
which the values at three arrows factor.  So the pentagon is an equality of values at four arrows.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.HasPairs`: Segal's condition.
* `ComplementaryLemmas.CoherentModules.Operation`, `ComplementaryLemmas.CoherentModules.Operation.Value`: tensor
  products and their values.
* `ComplementaryLemmas.CoherentModules.Operation.exists_isAssociator`: the associator.
* `ComplementaryLemmas.CoherentModules.Operation.pentagon`: the pentagon.
-/

universe v w v' w' u

open CategoryTheory InfinityCat InfinityCat.HomotopyAction

namespace ComplementaryLemmas

namespace CoherentModules

variable {𝒜 : Type w} [Category.{v} 𝒜] {𝒳 : Type w'} [Category.{v'} 𝒳]

/-- The inclusion of the first `n + 1` vertices. -/
def inl (n j : ℕ) (i : Fin (n + 1)) : Fin (j + n + 1) := ⟨i, by omega⟩

/-- The inclusion of the last `j + 1` vertices. -/
def inr (n j : ℕ) (i : Fin (j + 1)) : Fin (j + n + 1) := ⟨n + i, by omega⟩

/-- Segal's condition for pairs of an object of `𝒜` and of an object of `𝒳` over `[j]`. -/
structure HasPairs (q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ) (R : 𝒳 ⥤ 𝒜) (j : ℕ) : Prop where
  exists_pair : ∀ {n : ℕ} (w : 𝒜) (m : 𝒳), q.obj w = ordinal n → (R ⋙ q).obj m = ordinal j →
    ∃ (V : 𝒳) (l : R.obj V ⟶ w) (ρ : V ⟶ m), IsCoOver q (inl n j) l ∧ IsCoOver (R ⋙ q) (inr n j) ρ
  exists_lift : ∀ {n b : ℕ} {V m : 𝒳} {w : 𝒜} {l : R.obj V ⟶ w} {ρ : V ⟶ m},
    IsCoOver q (inl n j) l → IsCoOver (R ⋙ q) (inr n j) ρ →
      ∀ {θ : Fin (j + n + 1) → Fin (b + 1)}, Monotone θ → ∀ {U : 𝒳} {f : R.obj U ⟶ w} {g : U ⟶ m},
        IsOver q (θ ∘ inl n j) f → IsOver (R ⋙ q) (θ ∘ inr n j) g →
          ∃ k : U ⟶ V, IsOver (R ⋙ q) θ k ∧ R.map k ≫ l = f ∧ k ≫ ρ = g
  hom_ext : ∀ {n : ℕ} {V m : 𝒳} {w : 𝒜} {l : R.obj V ⟶ w} {ρ : V ⟶ m},
    IsCoOver q (inl n j) l → IsCoOver (R ⋙ q) (inr n j) ρ → ∀ {U : 𝒳} {k k' : U ⟶ V},
      R.map k ≫ l = R.map k' ≫ l → k ≫ ρ = k' ≫ ρ → k = k'
  isCoOver : ∀ {n b : ℕ} {V m : 𝒳} {w : 𝒜} {l : R.obj V ⟶ w} {ρ : V ⟶ m},
    IsCoOver q (inl n j) l → IsCoOver (R ⋙ q) (inr n j) ρ →
      ∀ {θ : Fin (j + n + 1) → Fin (b + 1)} {U : 𝒳} {k : U ⟶ V}, IsOver (R ⋙ q) θ k →
        IsCoOver q (θ ∘ inl n j) (R.map k ≫ l) → IsCoOver (R ⋙ q) (θ ∘ inr n j) (k ≫ ρ) →
          IsCoOver (R ⋙ q) θ k

/-- An operation in two variables, given by the object that stands for the pair of the variables. -/
structure Operation (R : 𝒳 ⥤ 𝒜) (a : 𝒜) (m y : 𝒳) where
  /-- The pair. -/
  top : 𝒳
  /-- The first variable. -/
  left : R.obj top ⟶ a
  /-- The second variable. -/
  right : top ⟶ m
  /-- The value. -/
  value : top ⟶ y

namespace Operation

variable {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} {R : 𝒳 ⥤ 𝒜} {a a' : 𝒜} {m m' y y' : 𝒳} {j b : ℕ}

/-- The value of an operation at two arrows out of the same object. -/
def Value (E : Operation R a m y) {V : 𝒳} (f : R.obj V ⟶ a) (g : V ⟶ m) (h : V ⟶ y) : Prop :=
  ∃ k : V ⟶ E.top, R.map k ≫ E.left = f ∧ k ≫ E.right = g ∧ k ≫ E.value = h

variable (q j) in
/-- The operation is the tensor product of its two variables. -/
structure IsTensor (E : Operation R a m y) : Prop where
  left : IsCoOver q (inl 1 j) E.left
  right : IsCoOver (R ⋙ q) (inr 1 j) E.right
  value : IsCoOver (R ⋙ q) (Fin.cons 0 fun i => i.succ.succ : Fin (j + 1) → Fin (j + 1 + 1)) E.value

/-- A value put before a monotone family. -/
theorem monotone_cons {i : Fin (b + 1)} {μ : Fin (j + 1) → Fin (b + 1)} (h : i ≤ μ 0)
    (hμ : Monotone μ) : Monotone (Fin.cons i μ : Fin (j + 1 + 1) → Fin (b + 1)) := by
  intro k l
  refine Fin.cases (fun _ => ?_) (fun k hk => ?_) k
  · refine Fin.cases le_rfl (fun l => ?_) l
    exact h.trans (hμ (Fin.zero_le l))
  · revert hk
    refine Fin.cases (fun hk => absurd hk (by simp)) (fun l hl => ?_) l
    exact hμ (Fin.succ_le_succ_iff.1 hl)

/-- The first two values of a family with a value put before it. -/
theorem cons_comp_inl (i : Fin (b + 1)) (μ : Fin (j + 1) → Fin (b + 1)) :
    (Fin.cons i μ : Fin (j + 1 + 1) → Fin (b + 1)) ∘ inl 1 j = ![i, μ 0] := by
  funext k
  fin_cases k <;> rfl

/-- The last values of a family with a value put before it. -/
theorem cons_comp_inr (i : Fin (b + 1)) (μ : Fin (j + 1) → Fin (b + 1)) :
    (Fin.cons i μ : Fin (j + 1 + 1) → Fin (b + 1)) ∘ inr 1 j = μ := by
  funext k
  change (Fin.cons i μ : Fin (j + 1 + 1) → Fin (b + 1)) _ = _
  rw [show inr 1 j k = k.succ from Fin.ext (Nat.add_comm _ _), Fin.cons_succ]

variable {E : Operation R a m y} {V : 𝒳} {f : R.obj V ⟶ a} {g : V ⟶ m} {h h' : V ⟶ y}

/-- The value of a tensor product exists. -/
theorem IsTensor.exists_value (hE : E.IsTensor q j) (hR : HasPairs q R j) {i : Fin (b + 1)}
    {μ : Fin (j + 1) → Fin (b + 1)} (hf : IsOver q ![i, μ 0] f) (hg : IsOver (R ⋙ q) μ g) :
    ∃ h : V ⟶ y, E.Value f g h := by
  obtain ⟨k, -, h₁, h₂⟩ := hR.exists_lift hE.left hE.right
    (monotone_cons (show i ≤ μ 0 from hf.1 (Fin.zero_le 1)) hg.1) (f := f) (g := g)
    (by rwa [cons_comp_inl]) (by rwa [cons_comp_inr])
  exact ⟨_, k, h₁, h₂, rfl⟩

/-- The value of a tensor product is unique. -/
theorem IsTensor.value_unique (hE : E.IsTensor q j) (hR : HasPairs q R j) (hh : E.Value f g h)
    (hh' : E.Value f g h') : h = h' := by
  obtain ⟨k, h₁, h₂, rfl⟩ := hh
  obtain ⟨k', h₁', h₂', rfl⟩ := hh'
  rw [hR.hom_ext hE.left hE.right (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)]

/-- The value of a tensor product at cocartesian arrows is cocartesian. -/
theorem IsTensor.isCoOver_value (hE : E.IsTensor q j) (hR : HasPairs q R j) {i : Fin (b + 1)}
    {μ : Fin (j + 1) → Fin (b + 1)} (hf : IsCoOver q ![i, μ 0] f) (hg : IsCoOver (R ⋙ q) μ g)
    (hh : E.Value f g h) :
    IsCoOver (R ⋙ q) (Fin.cons i fun k => μ k.succ : Fin (j + 1) → Fin (b + 1)) h := by
  obtain ⟨k, hk, h₁, h₂⟩ := hR.exists_lift hE.left hE.right
    (monotone_cons (show i ≤ μ 0 from hf.1 (Fin.zero_le 1)) hg.1) (f := f) (g := g)
    (by rw [cons_comp_inl]; exact hf.isOver) (by rw [cons_comp_inr]; exact hg.isOver)
  rw [hE.value_unique hR hh ⟨k, h₁, h₂, rfl⟩]
  refine IsCoOver.comp (hR.isCoOver hE.left hE.right hk ?_ ?_) hE.value fun k => ?_
  · rwa [cons_comp_inl, h₁]
  · rwa [cons_comp_inr, h₂]
  · refine Fin.cases rfl (fun _ => rfl) k

/-- The value of an operation at the pair of its variables. -/
theorem value_self (E : Operation R a m y) : E.Value E.left E.right E.value :=
  ⟨𝟙 _, by simp, by simp, by simp⟩

/-- The value is natural in the source. -/
theorem Value.comp (hh : E.Value f g h) {U : 𝒳} (k : U ⟶ V) :
    E.Value (R.map k ≫ f) (k ≫ g) (k ≫ h) := by
  obtain ⟨l, rfl, rfl, rfl⟩ := hh
  exact ⟨k ≫ l, by simp, by simp, by simp⟩


section Associator

variable {a b ab : 𝒜} {m x y z : 𝒳} (P : Operation (𝟭 𝒜) a b ab) (E₁ : Operation R ab m x)
  (E₂ : Operation R b m y) (E₃ : Operation R a y z)

variable (q j) in
/-- The arrow from `(a b) m` to `a (b m)` through which the values factor. -/
structure IsAssociator (β : x ⟶ z) : Prop where
  isOver : IsOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) β
  comp_eq : ∀ {V : 𝒳} {n : ℕ} {i₀ i₁ : Fin (n + 1)} {μ : Fin (j + 1) → Fin (n + 1)}
    {fa : R.obj V ⟶ a} {fb : R.obj V ⟶ b} {fm : V ⟶ m} {fab : R.obj V ⟶ ab} {u : V ⟶ x}
    {v : V ⟶ y} {w : V ⟶ z}, IsOver q ![i₀, i₁] fa → IsOver q ![i₁, μ 0] fb →
      IsOver (R ⋙ q) μ fm → P.Value fa fb fab → E₁.Value fab fm u → E₂.Value fb fm v →
        E₃.Value fa v w → u ≫ β = w

variable {P E₁ E₂ E₃} (hA : HasPairs q (𝟭 𝒜) 1) (hR : HasPairs q R j) (hP : P.IsTensor q 1)
  (h₁ : E₁.IsTensor q j) (h₂ : E₂.IsTensor q j) (h₃ : E₃.IsTensor q j)
include hR hP h₁ h₂ h₃

/-- There is a universal object with arrows to the three variables. -/
theorem exists_triple (hm : (R ⋙ q).obj m = ordinal j) :
    ∃ (V : 𝒳) (l : R.obj V ⟶ P.top) (ρ : V ⟶ m) (u : V ⟶ x) (v : V ⟶ y) (w : V ⟶ z),
      IsCoOver q (inl 2 j) l ∧ IsCoOver (R ⋙ q) (inr 2 j) ρ ∧ E₁.Value (l ≫ P.value) ρ u ∧
        E₂.Value (l ≫ P.right) ρ v ∧ E₃.Value (l ≫ P.left) v w ∧
          IsCoOver (R ⋙ q) (Fin.cons 0 fun k => inr 2 j k.succ) u ∧
            IsCoOver (R ⋙ q) (Fin.cons 0 fun k => inr 2 j k.succ) w := by
  obtain ⟨V, l, ρ, hl, hρ⟩ := hR.exists_pair (n := 2) P.top m
    hP.left.isOver.source hm
  have hfa : IsCoOver q ![0, 1] (l ≫ P.left) := hl.comp hP.left (by intro i; fin_cases i <;> rfl)
  have hfb : IsCoOver q ![1, inr 2 j 0] (l ≫ P.right) :=
    hl.comp hP.right (by intro i; fin_cases i <;> rfl)
  have hfab : IsCoOver q ![0, inr 2 j 0] (l ≫ P.value) :=
    hl.comp hP.value (by intro i; fin_cases i <;> rfl)
  obtain ⟨u, hu⟩ := h₁.exists_value hR hfab.isOver hρ.isOver
  obtain ⟨v, hv⟩ := h₂.exists_value hR hfb.isOver hρ.isOver
  have hv' := h₂.isCoOver_value hR hfb hρ hv
  obtain ⟨w, hw⟩ := h₃.exists_value hR hfa.isOver hv'.isOver
  exact ⟨V, l, ρ, u, v, w, hl, hρ, hu, hv, hw, h₁.isCoOver_value hR hfab hρ hu,
    h₃.isCoOver_value hR (μ := Fin.cons 1 fun k => inr 2 j k.succ) hfa hv' hw⟩

include hA

omit h₁ h₂ h₃ in
/-- The universal object: arrows to the three variables factor through it. -/
theorem exists_triple_lift {V : 𝒳} {l : R.obj V ⟶ P.top} {ρ : V ⟶ m}
    (hl : IsCoOver q (inl 2 j) l) (hρ : IsCoOver (R ⋙ q) (inr 2 j) ρ) {U : 𝒳} {n : ℕ}
    {i₀ i₁ : Fin (n + 1)} {μ : Fin (j + 1) → Fin (n + 1)} {fa : R.obj U ⟶ a} {fb : R.obj U ⟶ b}
    {fm : U ⟶ m} (hfa : IsOver q ![i₀, i₁] fa) (hfb : IsOver q ![i₁, μ 0] fb)
    (hfm : IsOver (R ⋙ q) μ fm) :
    ∃ k : U ⟶ V, R.map k ≫ l ≫ P.left = fa ∧ R.map k ≫ l ≫ P.right = fb ∧ k ≫ ρ = fm := by
  have m₁ : i₁ ≤ μ 0 := hfb.1 (Fin.zero_le 1)
  have m₀ : i₀ ≤ i₁ := hfa.1 (Fin.zero_le 1)
  obtain ⟨kP, hkP, e₁, e₂⟩ := hA.exists_lift (θ := Fin.cons i₀ ![i₁, μ 0]) hP.left hP.right
    (monotone_cons m₀ hfb.1) (f := fa) (g := fb) (hfa.congr (by intro i; fin_cases i <;> rfl))
    (hfb.congr (by intro i; fin_cases i <;> rfl))
  obtain ⟨k, -, e₃, e₄⟩ := hR.exists_lift (θ := Fin.cons i₀ (Fin.cons i₁ μ)) hl hρ
    (monotone_cons m₀ (monotone_cons m₁ hfm.1)) (f := kP) (g := fm)
    (hkP.congr (by intro i; fin_cases i <;> rfl))
    (hfm.congr fun i => by
      change _ = (Fin.cons i₀ (Fin.cons i₁ μ) : Fin (j + 2 + 1) → Fin (n + 1)) _
      rw [show inr 2 j i = i.succ.succ from Fin.ext (Nat.add_comm _ _), Fin.cons_succ,
        Fin.cons_succ])
  refine ⟨k, ?_, ?_, e₄⟩
  · rw [← Category.assoc, e₃]; exact e₁
  · rw [← Category.assoc, e₃]; exact e₂

/-- An arrow through which the values at the universal object factor is an associator. -/
theorem isAssociator_of_triple {V : 𝒳} {l : R.obj V ⟶ P.top} {ρ : V ⟶ m} {u : V ⟶ x} {v : V ⟶ y}
    {w : V ⟶ z} (hl : IsCoOver q (inl 2 j) l) (hρ : IsCoOver (R ⋙ q) (inr 2 j) ρ)
    (hu : E₁.Value (l ≫ P.value) ρ u) (hv : E₂.Value (l ≫ P.right) ρ v)
    (hw : E₃.Value (l ≫ P.left) v w) {β : x ⟶ z}
    (hβ : IsOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) β) (e : u ≫ β = w) :
    IsAssociator q j P E₁ E₂ E₃ β := by
  refine ⟨hβ, fun {U n i₀ i₁ μ fa fb fm fab u' v' w'} hfa hfb hfm hab hu' hv' hw' => ?_⟩
  obtain ⟨k, rfl, rfl, rfl⟩ := exists_triple_lift hA hR hP hl hρ hfa hfb hfm
  have e₁ : fab = R.map k ≫ l ≫ P.value := hP.value_unique hA hab
    ⟨R.map k ≫ l, Category.assoc _ _ _, Category.assoc _ _ _, Category.assoc _ _ _⟩
  subst e₁
  rw [h₁.value_unique hR hu' (hu.comp k), Category.assoc, e]
  have e₂ : v' = k ≫ v := h₂.value_unique hR hv' (hv.comp k)
  subst e₂
  exact h₃.value_unique hR (hw.comp k) hw'

/-- The associator exists. -/
theorem exists_isAssociator (hm : (R ⋙ q).obj m = ordinal j) :
    ∃ β : x ⟶ z, IsIso β ∧ IsAssociator q j P E₁ E₂ E₃ β := by
  obtain ⟨V, l, ρ, u, v, w, hl, hρ, hu, hv, hw, hu', hw'⟩ := exists_triple hR hP h₁ h₂ h₃ hm
  obtain ⟨β, hβ, e⟩ := hu'.exists_fac hw'.isOver (monotone_id (α := Fin (j + 1))) fun _ => rfl
  have hβ' : IsCoOver (R ⋙ q) id β := hu'.of_comp (by rwa [e]) hβ fun _ => rfl
  exact ⟨β, hβ'.isIso, isAssociator_of_triple hA hR hP h₁ h₂ h₃ hl hρ hu hv hw hβ e⟩

/-- An arrow through which the values at some object with cocartesian arrows to the variables factor
is an associator. -/
theorem isAssociator_of_comp_eq {V : 𝒳} {n : ℕ} {i₀ i₁ : Fin (n + 1)}
    {μ : Fin (j + 1) → Fin (n + 1)}
    {fa : R.obj V ⟶ a} {fb : R.obj V ⟶ b} {fm : V ⟶ m} {fab : R.obj V ⟶ ab} {u : V ⟶ x}
    {v : V ⟶ y} {w : V ⟶ z} (hfa : IsCoOver q ![i₀, i₁] fa) (hfb : IsCoOver q ![i₁, μ 0] fb)
    (hfm : IsCoOver (R ⋙ q) μ fm) (hab : P.Value fa fb fab) (hu : E₁.Value fab fm u)
    (hv : E₂.Value fb fm v) (hw : E₃.Value fa v w) {β : x ⟶ z}
    (hβ : IsOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) β) (e : u ≫ β = w) :
    IsAssociator q j P E₁ E₂ E₃ β := by
  obtain ⟨β', -, hβ'⟩ := exists_isAssociator hA hR hP h₁ h₂ h₃ hfm.isOver.target
  have hab' : IsCoOver q ![i₀, μ 0] fab :=
    (hP.isCoOver_value hA (μ := ![i₁, μ 0]) hfa hfb hab).congr (by intro i; fin_cases i <;> rfl)
  have hu' := h₁.isCoOver_value hR hab' hfm hu
  rwa [hu'.hom_ext hβ hβ'.isOver
    (e.trans (hβ'.comp_eq hfa.isOver hfb.isOver hfm.isOver hab hu hv hw).symm)]

end Associator


variable (q j) in
/-- The operation `E'` at the arrows `f` and `g` is, up to the operation `E`, the arrow `h`. -/
structure IsMap (E : Operation R a m y) (E' : Operation R a' m' y') (f : a ⟶ a') (g : m ⟶ m')
    (h : y ⟶ y') : Prop where
  isOver : IsOver (R ⋙ q) (id : Fin (j + 1) → Fin (j + 1)) h
  value : E'.Value (E.left ≫ f) (E.right ≫ g) (E.value ≫ h)

/-- The values of an operation at arrows followed by fixed ones. -/
theorem Value.map {E : Operation R a m y} {E' : Operation R a' m' y'} {f : a ⟶ a'} {g : m ⟶ m'}
    {h : y ⟶ y'} (hh : IsMap q j E E' f g h) {V : 𝒳} {x : R.obj V ⟶ a} {z : V ⟶ m} {v : V ⟶ y}
    (hv : E.Value x z v) : E'.Value (x ≫ f) (z ≫ g) (v ≫ h) := by
  obtain ⟨k, rfl, rfl, rfl⟩ := hv
  simpa using hh.value.comp k

section Pentagon

variable {a b c ab bc abc abc' : 𝒜} {m cm bcm abcm abcm' mc x x' y' : 𝒳}
  {Pab : Operation (𝟭 𝒜) a b ab} {Pbc : Operation (𝟭 𝒜) b c bc} {P₁ : Operation (𝟭 𝒜) ab c abc}
  {P₂ : Operation (𝟭 𝒜) a bc abc'} {α : abc ⟶ abc'} {Ecm : Operation R c m cm}
  {Ebcm : Operation R b cm bcm} {Ea : Operation R a bcm abcm} {Eab : Operation R ab cm abcm'}
  {Eabc : Operation R abc m x} {Eabc' : Operation R abc' m x'} {Ebc : Operation R bc m mc}
  {Ea' : Operation R a mc y'} {β₁ : x ⟶ abcm'} {β₂ : abcm' ⟶ abcm} {γ₁ : x ⟶ x'} {β₃ : x' ⟶ y'}
  {β₄ : mc ⟶ bcm} {γ₂ : y' ⟶ abcm}

/-- The pentagon. -/
theorem pentagon (hA : HasPairs q (𝟭 𝒜) 1) (hR : HasPairs q R j) (hPab : Pab.IsTensor q 1)
    (hPbc : Pbc.IsTensor q 1) (hP₁ : P₁.IsTensor q 1) (hP₂ : P₂.IsTensor q 1)
    (hEcm : Ecm.IsTensor q j) (hEbcm : Ebcm.IsTensor q j) (hEa : Ea.IsTensor q j)
    (hEab : Eab.IsTensor q j) (hEabc : Eabc.IsTensor q j) (hEbc : Ebc.IsTensor q j)
    (hEa' : Ea'.IsTensor q j) (hα : IsAssociator q 1 Pab P₁ Pbc P₂ α)
    (h₁ : IsAssociator q j P₁ Eabc Ecm Eab β₁) (h₂ : IsAssociator q j Pab Eab Ebcm Ea β₂)
    (k₁ : IsMap q j Eabc Eabc' α (𝟙 m) γ₁) (h₃ : IsAssociator q j P₂ Eabc' Ebc Ea' β₃)
    (h₄ : IsAssociator q j Pbc Ebc Ecm Ebcm β₄) (k₂ : IsMap q j Ea' Ea (𝟙 a) β₄ γ₂)
    (hm : (R ⋙ q).obj m = ordinal j) : β₁ ≫ β₂ = γ₁ ≫ β₃ ≫ γ₂ := by
  obtain ⟨W, l', ρ', hl', hρ'⟩ := hA.exists_pair (n := 2) Pab.top c hPab.left.isOver.source
    hPbc.right.isOver.target
  obtain ⟨V, l, fm, hl, hfm⟩ := hR.exists_pair (n := 3) W m hl'.isOver.source hm
  have ha : IsCoOver q ![0, 1] (l ≫ l' ≫ Pab.left) :=
    hl.comp (hl'.comp (θ'' := ![0, 1]) hPab.left (by intro i; fin_cases i <;> rfl))
      (by intro i; fin_cases i <;> rfl)
  have hb : IsCoOver q ![1, 2] (l ≫ l' ≫ Pab.right) :=
    hl.comp (hl'.comp (θ'' := ![1, 2]) hPab.right (by intro i; fin_cases i <;> rfl))
      (by intro i; fin_cases i <;> rfl)
  have hc : IsCoOver q ![2, inr 3 j 0] (l ≫ ρ') := hl.comp hρ' (by intro i; fin_cases i <;> rfl)
  have hab : Pab.Value (l ≫ l' ≫ Pab.left) (l ≫ l' ≫ Pab.right) (l ≫ l' ≫ Pab.value) :=
    ⟨l ≫ l', Category.assoc _ _ _, Category.assoc _ _ _, Category.assoc _ _ _⟩
  have hab' : IsCoOver q ![0, 2] (l ≫ l' ≫ Pab.value) :=
    (hPab.isCoOver_value hA (μ := ![1, 2]) ha hb hab).congr (by intro i; fin_cases i <;> rfl)
  obtain ⟨fbc, hbc⟩ := hPbc.exists_value hA (μ := ![2, inr 3 j 0]) hb.isOver hc.isOver
  have hbc' : IsCoOver q ![1, inr 3 j 0] fbc :=
    (hPbc.isCoOver_value hA (μ := ![2, inr 3 j 0]) hb hc hbc).congr
      (by intro i; fin_cases i <;> rfl)
  obtain ⟨fabc, habc⟩ := hP₁.exists_value hA (μ := ![2, inr 3 j 0]) hab'.isOver hc.isOver
  have habc' : IsCoOver q ![0, inr 3 j 0] fabc :=
    (hP₁.isCoOver_value hA (μ := ![2, inr 3 j 0]) hab' hc habc).congr
      (by intro i; fin_cases i <;> rfl)
  obtain ⟨fabc', h₂'⟩ := hP₂.exists_value hA (μ := ![1, inr 3 j 0]) ha.isOver hbc'.isOver
  have eα : fabc ≫ α = fabc' :=
    hα.comp_eq (μ := ![2, inr 3 j 0]) ha.isOver hb.isOver hc.isOver hab habc hbc h₂'
  obtain ⟨ucm, hucm⟩ := hEcm.exists_value hR hc.isOver hfm.isOver
  have hucm' := hEcm.isCoOver_value hR hc hfm hucm
  obtain ⟨ubcm, hubcm⟩ := hEbcm.exists_value hR
    (μ := Fin.cons 2 fun k => inr 3 j k.succ) hb.isOver hucm'.isOver
  have hubcm' := hEbcm.isCoOver_value hR (μ := Fin.cons 2 fun k => inr 3 j k.succ) hb hucm' hubcm
  obtain ⟨uabcm, huabcm⟩ := hEa.exists_value hR
    (μ := Fin.cons 1 fun k => inr 3 j k.succ) ha.isOver hubcm'.isOver
  obtain ⟨uab, huab⟩ := hEab.exists_value hR
    (μ := Fin.cons 2 fun k => inr 3 j k.succ) hab'.isOver hucm'.isOver
  obtain ⟨u, hu⟩ := hEabc.exists_value hR habc'.isOver hfm.isOver
  obtain ⟨ubc, hubc⟩ := hEbc.exists_value hR hbc'.isOver hfm.isOver
  have hubc' := hEbc.isCoOver_value hR hbc' hfm hubc
  obtain ⟨w, hw⟩ := hEa'.exists_value hR
    (μ := Fin.cons 1 fun k => inr 3 j k.succ) ha.isOver hubc'.isOver
  have hu' := hu.map k₁
  have hw' := hw.map k₂
  rw [eα, Category.comp_id] at hu'
  have e₁ := h₁.comp_eq hab'.isOver hc.isOver hfm.isOver habc hu hucm huab
  have e₂ := h₂.comp_eq (μ := Fin.cons 2 fun k => inr 3 j k.succ) ha.isOver hb.isOver hucm'.isOver
    hab huab hubcm huabcm
  have e₃ := h₃.comp_eq ha.isOver hbc'.isOver hfm.isOver h₂' hu' hubc hw
  have e₄ := h₄.comp_eq hb.isOver hc.isOver hfm.isOver hbc hubc hucm hubcm
  rw [e₄, Category.comp_id] at hw'
  refine (hEabc.isCoOver_value hR habc' hfm hu).hom_ext (h₁.isOver.comp h₂.isOver fun _ => rfl)
    (k₁.isOver.comp (h₃.isOver.comp k₂.isOver fun _ => rfl) fun _ => rfl) ?_
  rw [← Category.assoc, e₁, e₂, ← Category.assoc, ← Category.assoc, e₃,
    hEa.value_unique hR hw' huabcm]

end Pentagon


/-- An arrow lies over a map if its image does. -/
theorem isOver_map {V W : 𝒳} {n l : ℕ} {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W}
    (h : IsOver (R ⋙ q) θ φ) : IsOver q θ (R.map φ) :=
  haveI := h.2
  ⟨h.1, CategoryTheory.SegalAction.isHomLift_map (r := R) (ordHom ⟨θ, h.1⟩) φ⟩

end Operation

end CoherentModules

end ComplementaryLemmas
