/-
Changing the palette and the choice of a state sum over labellings.
-/
import Canon.Lemmas.DouglasReutter.Locality.Sum

/-!
# The choice and the palette of a state sum

On a complex with the faces of its simplices, the sum over labellings sees a choice only at the
edges and triangles of the complex, and on a triangle only for objects that its edges may carry.
It does not see the palette from which the choice is made, nor the labels outside the complex:
a label that leaves a smaller palette gives some edge or triangle the weight zero.

* `DouglasReutter.Locality.complexSum_congr_choice`: the dependence on the choice.
* `DouglasReutter.Locality.Choice.map`: the same choice from a larger palette.
* `DouglasReutter.Locality.complexSum_map`: the independence of the palette.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω ω' : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type*} [LinearOrder V] (σ : Finset V → ℤˣ)

/-- A palette contained in another one. -/
structure Palette.Le (ω ω' : Palette M) : Prop where
  obj : ω.obj ⊆ ω'.obj
  hom : ∀ A X Y, ω.hom A X Y ⊆ ω'.hom A X Y

/-- The choice with the same sets from a larger palette. -/
def Choice.map (R : Choice ω V) (hle : ω.Le ω') : Choice ω' V :=
  ⟨R.obj, R.hom, fun e => (R.obj_subset e).trans hle.obj,
    fun t A X Y => (R.hom_subset t A X Y).trans (hle.hom A X Y)⟩

omit [IsAlgClosed k] in
/-- A choice stays complete in a larger palette. -/
theorem Choice.IsComplete.map {R : Choice ω V} (hR : R.IsComplete) (hle : ω.Le ω') :
    (R.map hle).IsComplete :=
  hR

/-- An edge weight that is not zero comes from an object that the edge may carry. -/
theorem mem_of_edgeWeight_ne_zero {E : Set B} {l : Label ω k} (hl : edgeWeight h S E l ≠ 0)
    {A : B} (hA : IsObj l A) : A ∈ E := by
  match l, hl, hA with
  | .inl a, hl, (hA : a.1 = A) =>
    by_contra hn
    exact hl (if_neg fun hm => hn (hA ▸ hm))

/-- **The dependence on the choice.** -/
theorem complexSum_congr_choice {R R' : Choice ω V} {D : Finset (Finset V)}
    (hD : ∀ s ∈ D, ∀ t ⊆ s, 2 ≤ t.card → t ∈ D)
    (hobj : ∀ e ∈ D, e.card = 2 → R.obj e = R'.obj e)
    (hhom : ∀ x y z : V, x < y → y < z → {x, y, z} ∈ D → ∀ A ∈ R.obj {x, y},
      ∀ X ∈ R.obj {y, z}, ∀ Y ∈ R.obj {x, z}, R.hom {x, y, z} A X Y = R'.hom {x, y, z} A X Y)
    (f₀ : Finset V → Label ω k) :
    complexSum h S R σ D f₀ = complexSum h S R' σ D f₀ := by
  classical
  have := finite_label (ω := ω) (k := k)
  refine sumOver_congr fun f _ => ?_
  by_cases hedge : ∀ e ∈ D, e.card = 2 → edgeWeight h S (R.obj e) (f e) ≠ 0
  · refine Finset.prod_congr rfl fun s hs => ?_
    unfold weight
    split_ifs with h1 h2 h3 h4 h5
    · rfl
    · rw [hobj s hs h2]
    · have hv : ∀ i, s.orderEmbOfFin h3 i ∈ s := Finset.orderEmbOfFin_mem s h3
      have hlt : ∀ i j : Fin 3, i < j → s.orderEmbOfFin h3 i < s.orderEmbOfFin h3 j :=
        fun i j hij => (s.orderEmbOfFin h3).strictMono hij
      have he : ({s.orderEmbOfFin h3 0, s.orderEmbOfFin h3 1, s.orderEmbOfFin h3 2} :
          Finset V) = s := by
        conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s h3]
        rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl, Finset.image_insert,
          Finset.image_insert, Finset.image_singleton]
      have hA : ∀ i j : Fin 3, i < j → ∀ {A : B},
          IsObj (f {s.orderEmbOfFin h3 i, s.orderEmbOfFin h3 j}) A →
          A ∈ R.obj {s.orderEmbOfFin h3 i, s.orderEmbOfFin h3 j} := fun i j hij A hA => by
        have hc := Finset.card_pair (hlt i j hij).ne
        exact mem_of_edgeWeight_ne_zero h S (hedge _
          (hD s hs _ (by simp [Finset.insert_subset_iff, hv]) hc.ge) hc) hA
      simp only
      match hl : f s with
      | .inl _ => rfl
      | .inr (.inr _) => rfl
      | .inr (.inl ⟨A, X, Y, g⟩) =>
        simp only [triWeight]
        refine if_congr (and_congr_right fun ha => and_congr_right fun hb =>
          and_congr_right fun hc => ?_) rfl rfl
        have := hhom _ _ _ (hlt 0 1 (by decide)) (hlt 1 2 (by decide)) (he.symm ▸ hs) A
          (hA 0 1 (by decide) ha) X (hA 1 2 (by decide) hb) Y (hA 0 2 (by decide) hc)
        rw [he] at this
        rw [this]
    all_goals rfl
  · push Not at hedge
    obtain ⟨e, he, hc, hw⟩ := hedge
    have hz : ∀ R'' : Choice ω V, R''.obj e = R.obj e → weight h S R'' σ f e = 0 := fun R'' hR =>
      by rw [weight, if_neg (by omega), if_pos hc, hR, hw]
    rw [Finset.prod_eq_zero he (hz R rfl), Finset.prod_eq_zero he (hz R' (hobj e he hc).symm)]

/-- The state on a tetrahedron in a larger palette. -/
def TetLabel.map (τ : TetLabel ω) (hle : ω.Le ω') : TetLabel ω' :=
  ⟨τ.o₀₁, τ.o₁₂, τ.o₂₃, τ.o₀₂, τ.o₁₃, τ.o₀₃, ⟨_, hle.hom _ _ _ τ.t₀₁₂.2⟩,
    ⟨_, hle.hom _ _ _ τ.t₀₂₃.2⟩, ⟨_, hle.hom _ _ _ τ.t₁₂₃.2⟩, ⟨_, hle.hom _ _ _ τ.t₀₁₃.2⟩⟩

/-- The state on a 4-simplex in a larger palette. -/
def PentLabel.map (Q : PentLabel ω) (hle : ω.Le ω') : PentLabel ω' :=
  ⟨Q.o₀₁, Q.o₀₂, Q.o₀₃, Q.o₀₄, Q.o₁₂, Q.o₁₃, Q.o₁₄, Q.o₂₃, Q.o₂₄, Q.o₃₄,
    ⟨_, hle.hom _ _ _ Q.t₀₁₂.2⟩, ⟨_, hle.hom _ _ _ Q.t₀₁₃.2⟩, ⟨_, hle.hom _ _ _ Q.t₀₁₄.2⟩,
    ⟨_, hle.hom _ _ _ Q.t₀₂₃.2⟩, ⟨_, hle.hom _ _ _ Q.t₀₂₄.2⟩, ⟨_, hle.hom _ _ _ Q.t₀₃₄.2⟩,
    ⟨_, hle.hom _ _ _ Q.t₁₂₃.2⟩, ⟨_, hle.hom _ _ _ Q.t₁₂₄.2⟩, ⟨_, hle.hom _ _ _ Q.t₁₃₄.2⟩,
    ⟨_, hle.hom _ _ _ Q.t₂₃₄.2⟩⟩

variable (k) in
/-- The labels of a larger palette. -/
def Label.map (hle : ω.Le ω') : Label ω k → Label ω' k
  | .inl a => .inl ⟨a.1, hle.obj a.2⟩
  | .inr (.inl ⟨A, X, Y, f⟩) => .inr (.inl ⟨A, X, Y, ⟨f.1, hle.hom A X Y f.2⟩⟩)
  | .inr (.inr ⟨τ, i⟩) => .inr (.inr ⟨τ.map hle, i⟩)

omit [IsAlgClosed k] in
/-- A label in a larger palette comes from one label at most. -/
theorem Label.map_injective (hle : ω.Le ω') : Function.Injective (Label.map k hle) := by
  rintro (⟨a, ha⟩ | ⟨A, X, Y, f, hf⟩ | ⟨τ, i⟩) (⟨b, hb⟩ | ⟨A', X', Y', g, hg⟩ | ⟨τ', j⟩) hab <;>
    simp only [Label.map, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hab
  · obtain rfl := congrArg Subtype.val hab
    rfl
  · cases hab
    rfl
  · obtain ⟨a, b, c, d, e, g, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, ⟨f₄, h₄⟩⟩ := τ
    obtain ⟨a', b', c', d', e', g', ⟨g₁, k₁⟩, ⟨g₂, k₂⟩, ⟨g₃, k₃⟩, ⟨g₄, k₄⟩⟩ := τ'
    cases hab
    rfl

omit [IsAlgClosed k] in
/-- A 1-morphism that a triangle label names. -/
theorem mem_of_map_eq_ofTri (hle : ω.Le ω') {l : Label ω k} {A X Y : B} {f : ω'.hom A X Y}
    (hl : Label.map k hle l = Label.ofTri f) : f.1 ∈ ω.hom A X Y := by
  rcases l with ⟨a, ha⟩ | ⟨A', X', Y', g, hg⟩ | ⟨τ, i⟩ <;>
    simp only [Label.map, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hl
  cases hl
  exact hg

omit [IsAlgClosed k] in
/-- A state on a tetrahedron that a label of the smaller palette names has its 1-morphisms there. -/
theorem mem_of_map_eq_ofTet (hle : ω.Le ω') {l : Label ω k} {τ : TetLabel ω'}
    {i : Fin (Module.finrank k (τ.left ⟶ τ.right))} (hl : Label.map k hle l = Label.ofTet τ i) :
    τ.t₀₁₂.1 ∈ ω.hom _ _ _ ∧ τ.t₀₂₃.1 ∈ ω.hom _ _ _ ∧ τ.t₁₂₃.1 ∈ ω.hom _ _ _ ∧
      τ.t₀₁₃.1 ∈ ω.hom _ _ _ := by
  rcases l with ⟨a, ha⟩ | ⟨A', X', Y', g, hg⟩ | ⟨τ₀, j⟩ <;>
    simp only [Label.map, reduceCtorEq, Sum.inr.injEq] at hl
  cases hl
  exact ⟨τ₀.t₀₁₂.2, τ₀.t₀₂₃.2, τ₀.t₁₂₃.2, τ₀.t₀₁₃.2⟩

omit [IsAlgClosed k] in
/-- The faces of a state on a 4-simplex determine it. -/
theorem PentLabel.ext_faces {Q Q' : PentLabel ω} (h₀ : Q.face₀ = Q'.face₀)
    (h₂ : Q.face₂ = Q'.face₂) (h₃ : Q.face₃ = Q'.face₃) (h₁ : Q.face₁ = Q'.face₁) : Q = Q' := by
  obtain ⟨a, b, c, d, e, f, g, i, j, l, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := Q
  obtain ⟨a', b', c', d', e', f', g', i', j', l', u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈, u₉, u₁₀⟩ := Q'
  simp only [PentLabel.face₀, PentLabel.face₁, PentLabel.face₂, PentLabel.face₃,
    TetLabel.mk.injEq] at h₀ h₁ h₂ h₃
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h07, h08, h09, h10⟩ := h₀
  obtain ⟨rfl, -, -, rfl, -, rfl, h27, h28, h29, h20⟩ := h₂
  obtain ⟨-, -, -, rfl, -, -, h37, h38, h39, h30⟩ := h₃
  obtain ⟨-, -, -, -, -, -, h17, h18, h19, h16⟩ := h₁
  cases h07; cases h09; cases h08; cases h10; cases h27; cases h28; cases h29; cases h20
  cases h37; cases h38; cases h17
  rfl

/-- The weight of a 4-simplex on five labelled faces. -/
theorem pentWeight_eq (ε : Bool) {f : Fin 5 → Label ω k} (Q : PentLabel ω)
    (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
    (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
    (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
    (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
    (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right)))
    (hf : f = ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃,
      .ofTet Q.face₄ c₄]) :
    pentWeight h S ε f = pentValue h S ε Q c₀ c₁ c₂ c₃ c₄ := by
  have key : ∀ (Q' : PentLabel ω) d₀ d₁ d₂ d₃ d₄, f = ![.ofTet Q'.face₀ d₀, .ofTet Q'.face₁ d₁,
      .ofTet Q'.face₂ d₂, .ofTet Q'.face₃ d₃, .ofTet Q'.face₄ d₄] →
      pentValue h S ε Q' d₀ d₁ d₂ d₃ d₄ = pentValue h S ε Q c₀ c₁ c₂ c₃ c₄ := by
    intro Q' d₀ d₁ d₂ d₃ d₄ hd
    rw [hf] at hd
    have hi : ∀ i, _ := congrFun hd
    have e₀ := hi 0
    have e₁ := hi 1
    have e₂ := hi 2
    have e₃ := hi 3
    have e₄ := hi 4
    simp only [Matrix.cons_val, Sum.inr.injEq, Sigma.mk.injEq] at e₀ e₁ e₂ e₃ e₄
    obtain rfl := PentLabel.ext_faces e₀.1 e₂.1 e₃.1 e₁.1
    simp only [heq_eq_eq, true_and] at e₀ e₁ e₂ e₃ e₄
    rw [e₀, e₁, e₂, e₃, e₄]
  have hex : ∃ (Q : PentLabel ω) (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
      (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
      (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
      (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
      (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right))),
      f = ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃,
        .ofTet Q.face₄ c₄] := ⟨Q, c₀, c₁, c₂, c₃, c₄, hf⟩
  rw [pentWeight, dif_pos hex]
  exact key _ _ _ _ _ _ hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- The weight of a 4-simplex whose faces carry no state is zero. -/
theorem pentWeight_eq_zero (ε : Bool) {f : Fin 5 → Label ω k}
    (hf : ∀ (Q : PentLabel ω) c₀ c₁ c₂ c₃ c₄, f ≠ ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁,
      .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃, .ofTet Q.face₄ c₄]) :
    pentWeight h S ε f = 0 :=
  dif_neg fun ⟨Q, c₀, c₁, c₂, c₃, c₄, hQ⟩ => hf Q c₀ c₁ c₂ c₃ c₄ hQ

/-- The 10j symbol does not see the palette. -/
theorem pentValue_map (ε : Bool) (Q : PentLabel ω) (hle : ω.Le ω')
    (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
    (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
    (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
    (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
    (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right))) :
    pentValue h S ε (Q.map hle) c₀ c₁ c₂ c₃ c₄ = pentValue h S ε Q c₀ c₁ c₂ c₃ c₄ := by
  cases ε <;> rfl

omit [IsAlgClosed k] in
/-- The labels of the faces of a state in the larger palette. -/
theorem map_faces (Q : PentLabel ω) (hle : ω.Le ω')
    (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
    (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
    (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
    (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
    (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right))) (i : Fin 5) :
    Label.map k hle (![Label.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁, .ofTet Q.face₂ c₂,
        .ofTet Q.face₃ c₃, .ofTet Q.face₄ c₄] i) =
      ![Label.ofTet (Q.map hle).face₀ c₀, .ofTet (Q.map hle).face₁ c₁,
        .ofTet (Q.map hle).face₂ c₂, .ofTet (Q.map hle).face₃ c₃,
        .ofTet (Q.map hle).face₄ c₄] i := by
  fin_cases i <;> rfl

/-- The weights of the larger palette. -/
theorem weight_map (R : Choice ω V) (hle : ω.Le ω') (f : Finset V → Label ω k) (s : Finset V) :
    weight h S (R.map hle) σ (Label.map k hle ∘ f) s = weight h S R σ f s := by
  have hobj : ∀ (l : Label ω k) (A : B), IsObj (Label.map k hle l) A ↔ IsObj l A := by
    rintro (a | ⟨A', X, Y, g⟩ | ⟨τ, i⟩) A <;> rfl
  classical
  unfold weight
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  · simp only [Function.comp_apply, Choice.map]
    rcases hl : f s with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩
    · exact if_congr Iff.rfl rfl rfl
    · rfl
    · rfl
  · simp only [Function.comp_apply, Choice.map]
    rcases hl : f s with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩
    · rfl
    · exact if_congr (and_congr (hobj _ _) (and_congr (hobj _ _) (and_congr (hobj _ _) Iff.rfl)))
        rfl rfl
    · rfl
  · simp only [Function.comp_apply]
    rcases hl : f s with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩
    · rfl
    · rfl
    · have hinj := Label.map_injective (k := k) hle
      exact if_congr (and_congr (hinj.eq_iff' rfl) (and_congr (hinj.eq_iff' rfl)
        (and_congr (hinj.eq_iff' rfl) (hinj.eq_iff' rfl)))) rfl rfl
  · set ε := decide (σ s = 1)
    simp only [Function.comp_apply]
    by_cases hex : ∃ (Q : PentLabel ω) (c₀ : Fin (Module.finrank k (Q.face₀.left ⟶ Q.face₀.right)))
        (c₁ : Fin (Module.finrank k (Q.face₁.left ⟶ Q.face₁.right)))
        (c₂ : Fin (Module.finrank k (Q.face₂.left ⟶ Q.face₂.right)))
        (c₃ : Fin (Module.finrank k (Q.face₃.left ⟶ Q.face₃.right)))
        (c₄ : Fin (Module.finrank k (Q.face₄.left ⟶ Q.face₄.right))),
        (fun i => f (s.erase (s.orderEmbOfFin h5 i))) = ![.ofTet Q.face₀ c₀, .ofTet Q.face₁ c₁,
          .ofTet Q.face₂ c₂, .ofTet Q.face₃ c₃, .ofTet Q.face₄ c₄]
    · obtain ⟨Q, c₀, c₁, c₂, c₃, c₄, hQ⟩ := hex
      rw [pentWeight_eq h S ε Q c₀ c₁ c₂ c₃ c₄ hQ, ← pentValue_map h S ε Q hle c₀ c₁ c₂ c₃ c₄]
      exact pentWeight_eq h S ε (Q.map hle) _ _ _ _ _
        (funext fun i => (congrArg (Label.map k hle) (congrFun hQ i)).trans
          (map_faces Q hle c₀ c₁ c₂ c₃ c₄ i))
    · refine (pentWeight_eq_zero h S (ω := ω') ε fun Q' d₀ d₁ d₂ d₃ d₄ hd => ?_).trans
        (pentWeight_eq_zero h S (ω := ω) ε fun Q c₀ c₁ c₂ c₃ c₄ hQ =>
          hex ⟨Q, c₀, c₁, c₂, c₃, c₄, hQ⟩).symm
      have m₀ := mem_of_map_eq_ofTet hle (congrFun hd 0)
      have m₁ := mem_of_map_eq_ofTet hle (congrFun hd 1)
      have m₂ := mem_of_map_eq_ofTet hle (congrFun hd 2)
      have m₃ := mem_of_map_eq_ofTet hle (congrFun hd 3)
      obtain ⟨Q, rfl⟩ : ∃ Q : PentLabel ω, Q.map hle = Q' :=
        ⟨⟨Q'.o₀₁, Q'.o₀₂, Q'.o₀₃, Q'.o₀₄, Q'.o₁₂, Q'.o₁₃, Q'.o₁₄, Q'.o₂₃, Q'.o₂₄, Q'.o₃₄,
          ⟨_, m₃.1⟩, ⟨_, m₂.1⟩, ⟨_, m₂.2.2.2⟩, ⟨_, m₁.1⟩, ⟨_, m₁.2.2.2⟩, ⟨_, m₁.2.1⟩, ⟨_, m₀.1⟩,
          ⟨_, m₀.2.2.2⟩, ⟨_, m₀.2.1⟩, ⟨_, m₀.2.2.1⟩⟩, rfl⟩
      exact hex ⟨Q, d₀, d₁, d₂, d₃, d₄, funext fun i => Label.map_injective hle
        ((congrFun hd i).trans (map_faces Q hle d₀ d₁ d₂ d₃ d₄ i).symm)⟩
  · rfl

/-- **The sum does not see the palette, nor the labels outside the complex.** -/
theorem complexSum_map (R : Choice ω V) (hle : ω.Le ω') {D : Finset (Finset V)}
    (hD : ∀ s ∈ D, ∀ t ⊆ s, 2 ≤ t.card → t ∈ D) (f₀ : Finset V → Label ω k)
    (f₀' : Finset V → Label ω' k) :
    complexSum h S (R.map hle) σ D f₀' = complexSum h S R σ D f₀ := by
  classical
  have := finite_label (ω := ω) (k := k)
  have := finite_label (ω := ω') (k := k)
  -- only the labels of the faces with two to four vertices matter
  have hloc : ∀ {ρ : Palette M} (R : Choice ρ V) (f g : Finset V → Label ρ k),
      (∀ t ∈ labelled D, f t = g t) →
        ∏ s ∈ D, weight h S R σ f s = ∏ s ∈ D, weight h S R σ g s := fun R f g hfg =>
    Finset.prod_congr rfl fun s hs => weight_congr h S R
      (fun t ht h2 h4 => hfg t (Finset.mem_filter.2 ⟨hD s hs t ht h2, h2, h4⟩)) fun _ => rfl
  let G : (labelled D → Label ω' k) → k := fun g =>
    ∏ s ∈ D, weight h S (R.map hle) σ (fun a => if ha : a ∈ labelled D then g ⟨a, ha⟩ else f₀' a) s
  let e : (labelled D → Label ω k) → (labelled D → Label ω' k) := fun g a => Label.map k hle (g a)
  have he : Function.Injective e := fun a b hab =>
    funext fun x => Label.map_injective hle (congrFun hab x)
  have hsupp : Function.support G ⊆ Set.range e := by
    intro g hg
    set f : Finset V → Label ω' k := fun a => if ha : a ∈ labelled D then g ⟨a, ha⟩ else f₀' a
      with hf_def
    have hw : ∀ s ∈ D, weight h S (R.map hle) σ f s ≠ 0 := fun s hs h0 =>
      hg (Finset.prod_eq_zero hs h0)
    have himg₂ : ∀ s ∈ D, 2 ≤ s.card → s.card ≤ 3 → ∃ l, Label.map k hle l = f s := by
      intro s hs h2 h3
      have := hw s hs
      unfold weight at this
      rw [if_neg (by omega)] at this
      rcases Nat.lt_or_ge s.card 3 with hc | hc
      · rw [if_pos (by omega)] at this
        rcases hl : f s with a | ⟨A, X, Y, t⟩ | ⟨τ, i⟩ <;> rw [hl] at this
        · by_cases ha : a.1 ∈ R.obj s
          · exact ⟨.inl ⟨a.1, R.obj_subset s ha⟩, rfl⟩
          · exact absurd (if_neg ha) this
        · exact absurd rfl this
        · exact absurd rfl this
      · rw [if_neg (by omega), dif_pos (by omega : s.card = 3)] at this
        rcases hl : f s with a | ⟨A, X, Y, t⟩ | ⟨τ, i⟩ <;> rw [hl] at this
        · exact absurd rfl this
        · by_cases ht : t.1 ∈ R.hom s A X Y
          · exact ⟨.inr (.inl ⟨A, X, Y, t.1, R.hom_subset s A X Y ht⟩), rfl⟩
          · exact absurd (if_neg fun hh => ht hh.2.2.2) this
        · exact absurd rfl this
    have himg : ∀ a : labelled D, ∃ l, Label.map k hle l = g a := by
      rintro ⟨s, hs⟩
      have hfs : f s = g ⟨s, hs⟩ := dif_pos hs
      obtain ⟨hsD, h2, h4⟩ := Finset.mem_filter.1 hs
      rw [← hfs]
      rcases Nat.lt_or_ge s.card 4 with hc | hc
      · exact himg₂ s hsD h2 (by omega)
      have hc4 : s.card = 4 := by omega
      have := hw s hsD
      unfold weight at this
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos hc4] at this
      have hmem : ∀ i, s.erase (s.orderEmbOfFin hc4 i) ∈ D ∧
          (s.erase (s.orderEmbOfFin hc4 i)).card = 3 := fun i => by
        have hcard := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hc4 i)
        exact ⟨hD s hsD _ (Finset.erase_subset _ _) (by omega), by omega⟩
      rcases hl : f s with a | ⟨A, X, Y, t⟩ | ⟨τ, i⟩ <;> simp only [hl] at this
      · exact absurd rfl this
      · exact absurd rfl this
      · simp only [tetWeight, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
        obtain ⟨ha, hb, hc', hd⟩ := this
        obtain ⟨la, hla⟩ := himg₂ _ (hmem 0).1 (by rw [(hmem 0).2]; omega) (hmem 0).2.le
        obtain ⟨lb, hlb⟩ := himg₂ _ (hmem 1).1 (by rw [(hmem 1).2]; omega) (hmem 1).2.le
        obtain ⟨lc, hlc⟩ := himg₂ _ (hmem 2).1 (by rw [(hmem 2).2]; omega) (hmem 2).2.le
        obtain ⟨ld, hld⟩ := himg₂ _ (hmem 3).1 (by rw [(hmem 3).2]; omega) (hmem 3).2.le
        obtain ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, ⟨t₁, _⟩, ⟨t₂, _⟩, ⟨t₃, _⟩, ⟨t₄, _⟩⟩ := τ
        exact ⟨.inr (.inr ⟨⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃,
          ⟨t₁, mem_of_map_eq_ofTri hle (hld.trans hd)⟩,
          ⟨t₂, mem_of_map_eq_ofTri hle (hlb.trans hb)⟩,
          ⟨t₃, mem_of_map_eq_ofTri hle (hla.trans ha)⟩,
          ⟨t₄, mem_of_map_eq_ofTri hle (hlc.trans hc')⟩⟩, i⟩), rfl⟩
    choose l hl using himg
    exact ⟨l, funext hl⟩
  calc complexSum h S (R.map hle) σ D f₀' = ∑ᶠ g, G g := rfl
    _ = ∑ᶠ g ∈ Set.range e, G g := by
      rw [← finsum_mem_univ]
      exact finsum_mem_inter_support_eq' G _ _ fun x hx => iff_of_true trivial (hsupp hx)
    _ = ∑ᶠ g, G (e g) := finsum_mem_range he
    _ = complexSum h S R σ D f₀ := finsum_congr fun g => by
      refine (hloc _ _ (Label.map k hle ∘ fun a =>
        if ha : a ∈ labelled D then g ⟨a, ha⟩ else f₀ a) fun t ht => ?_).trans
          (Finset.prod_congr rfl fun s _ => weight_map h S σ R hle _ s)
      simp only [Function.comp_apply, dif_pos ht, e]

end DouglasReutter.Locality
