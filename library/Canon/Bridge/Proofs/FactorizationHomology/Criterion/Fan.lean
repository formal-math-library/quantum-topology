/-
Families of cocones on small boundaries that come from morphisms out of one vertex.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Fill

/-!
# Fans

Morphisms `f j : E ⟶ E'`, one for every vertex `j + 1` of a simplex of dimension `n ≤ 3`, with
isomorphisms between them, give data on the boundary of `Δ[n]`: the identity on the vertices
other than `0`.  A cocone at `E` and one at `E'` with isomorphisms along the `f j` give a family.

* `FactorizationHomology.Bridge.Fan`: these data, with `Fan.boundary` and `Fan.family`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

variable {k : Type w} [CommRing k] {K : SSet.{w + 2}} {P : CellMap k K} {E E' : PrOp.Fam.{w} k}

/-- Morphisms out of `E`, one for each vertex after the first, with isomorphisms between them. -/
structure Fan (E E' : PrOp.Fam.{w} k) (n : ℕ) where
  /-- The morphism to a vertex. -/
  f : Fin n → (E ⟶ E')
  isUnary : ∀ j, IsUnaryHom (f j)
  /-- The isomorphism at two vertices. -/
  c : ∀ {j l : Fin n}, j ≤ l → (j = l ∨ 2 < n) → (f l ⟶ f j ≫ 𝟙 E')
  c_self : ∀ j, c (le_refl j) (Or.inl rfl) = eqToHom (Category.comp_id (f j)).symm

namespace Fan

variable {n : ℕ} (S : Fan E E' n)

/-- The family at a vertex. -/
def obj (_ : Fan E E' n) : Fin (n + 1) → PrOp.Fam.{w} k :=
  Fin.cases E fun _ => E'

/-- The morphism between two vertices. -/
def map : ∀ {i j : Fin (n + 1)}, i ≤ j → (S.obj i ⟶ S.obj j) := fun {i j} =>
  Fin.cases (motive := fun i => i ≤ j → (S.obj i ⟶ S.obj j))
    (Fin.cases (motive := fun j => 0 ≤ j → (E ⟶ S.obj j)) (fun _ => 𝟙 E) (fun l _ => S.f l) j)
    (fun i => Fin.cases (motive := fun j => i.succ ≤ j → (E' ⟶ S.obj j))
      (fun h => absurd h (not_le.2 (Fin.succ_pos i))) (fun _ _ => 𝟙 E') j) i

theorem map_refl : ∀ (i : Fin (n + 1)), S.map (le_refl i) = 𝟙 (S.obj i) := fun i => by
  induction i using Fin.cases <;> rfl

/-- The isomorphism at three vertices of which two neighbours are equal, or at any three when
`n` exceeds two. -/
def cell : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l), (i = j ∨ j = l ∨ 2 < n) →
    (S.map (h.trans h') ⟶ S.map h ≫ S.map h') := fun {i j l} =>
  Fin.cases (motive := fun i => ∀ (h : i ≤ j) (h' : j ≤ l), (i = j ∨ j = l ∨ 2 < n) →
      (S.map (h.trans h') ⟶ S.map h ≫ S.map h'))
    (Fin.cases (motive := fun j => ∀ (h : (0 : Fin (n + 1)) ≤ j) (h' : j ≤ l),
        ((0 : Fin (n + 1)) = j ∨ j = l ∨ 2 < n) → (S.map (h.trans h') ⟶ S.map h ≫ S.map h'))
      (fun _ _ _ => eqToHom (Category.id_comp _).symm)
      (fun j => Fin.cases (motive := fun l => ∀ (h : (0 : Fin (n + 1)) ≤ j.succ) (h' : j.succ ≤ l),
          ((0 : Fin (n + 1)) = j.succ ∨ j.succ = l ∨ 2 < n) →
            (S.map (h.trans h') ⟶ S.map h ≫ S.map h'))
        (fun _ h' _ => absurd h' (not_le.2 (Fin.succ_pos j)))
        (fun _ _ h' hn => S.c (Fin.succ_le_succ_iff.1 h')
          ((hn.resolve_left (Fin.succ_ne_zero j).symm).imp_left fun e => Fin.succ_injective _ e)) l)
      j)
    (fun i => Fin.cases (motive := fun j => ∀ (h : i.succ ≤ j) (h' : j ≤ l),
        (i.succ = j ∨ j = l ∨ 2 < n) → (S.map (h.trans h') ⟶ S.map h ≫ S.map h'))
      (fun h _ _ => absurd h (not_le.2 (Fin.succ_pos i)))
      (fun j => Fin.cases (motive := fun l => ∀ (h : i.succ ≤ j.succ) (h' : j.succ ≤ l),
          (i.succ = j.succ ∨ j.succ = l ∨ 2 < n) → (S.map (h.trans h') ⟶ S.map h ≫ S.map h'))
        (fun _ h' _ => absurd h' (not_le.2 (Fin.succ_pos j)))
        (fun _ _ _ _ => eqToHom (Category.id_comp _).symm) l) j) i

theorem cell_refl_left {i j : Fin (n + 1)} (h : i ≤ j) :
    ∃ e, S.cell (le_refl i) h (Or.inl rfl) = eqToHom e := by
  induction i using Fin.cases with
  | zero => exact ⟨(Category.id_comp _).symm, rfl⟩
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
    | succ j => exact ⟨(Category.id_comp _).symm, rfl⟩

theorem cell_refl_right {i j : Fin (n + 1)} (h : i ≤ j) :
    ∃ e, S.cell h (le_refl j) (Or.inr (Or.inl rfl)) = eqToHom e := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact ⟨(Category.id_comp _).symm, rfl⟩
    | succ j => exact ⟨(Category.comp_id _).symm, S.c_self j⟩
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
    | succ j => exact ⟨(Category.id_comp _).symm, rfl⟩

theorem isUnary_map {i j : Fin (n + 1)} (h : i ≤ j) : IsUnaryHom (S.map h) := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact isUnaryHom_id _
    | succ j => exact S.isUnary j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
    | succ j => exact isUnaryHom_id _

theorem eq_or_eq_or_eq {n : ℕ} (hn : n ≤ 3) {a b c d : (∂Δ[n] : SSet.{w + 2}) _⦋0⦌}
    {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₂₃ : SSet.Edge c d} {e₀₂ : SSet.Edge a c}
    {e₁₃ : SSet.Edge b d} (h₃ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (h₀ : SSet.Edge.CompStruct e₁₂ e₂₃ e₁₃) (τ : (∂Δ[n] : SSet.{w + 2}) _⦋3⦌)
    (t₀ : (∂Δ[n] : SSet.{w + 2}).δ 0 τ = h₀.simplex)
    (t₃ : (∂Δ[n] : SSet.{w + 2}).δ 3 τ = h₃.simplex) :
    boundaryPos a = boundaryPos b ∨ boundaryPos b = boundaryPos c ∨
      boundaryPos c = boundaryPos d := by
  by_contra hne
  simp only [not_or] at hne
  have l₀ : boundaryPos a ≤ boundaryPos b := simplexPos_le (e₀₁.map (∂Δ[n]).ι)
  have l₁ : boundaryPos b ≤ boundaryPos c := simplexPos_le (e₁₂.map (∂Δ[n]).ι)
  have l₂ : boundaryPos c ≤ boundaryPos d := simplexPos_le (e₂₃.map (∂Δ[n]).ι)
  have p₀ : τ.1 0 = boundaryPos a :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋2⦌ => s.1 0) t₃).trans
      ((congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 0) h₃.d₂).trans
        (congrArg boundaryPos e₀₁.src_eq))
  have p₁ : τ.1 1 = boundaryPos b :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋2⦌ => s.1 1) t₃).trans
      ((congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 1) h₃.d₂).trans
        (congrArg boundaryPos e₀₁.tgt_eq))
  have p₂ : τ.1 2 = boundaryPos c :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋2⦌ => s.1 2) t₃).trans
      ((congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 1) h₃.d₀).trans
        (congrArg boundaryPos e₁₂.tgt_eq))
  have p₃ : τ.1 3 = boundaryPos d :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋2⦌ => s.1 2) t₀).trans
      ((congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 1) h₀.d₀).trans
        (congrArg boundaryPos e₂₃.tgt_eq))
  refine τ.2 fun q => ?_
  rcases (show q = boundaryPos a ∨ q = boundaryPos b ∨ q = boundaryPos c ∨ q = boundaryPos d by
    omega) with rfl | rfl | rfl | rfl
  exacts [⟨0, p₀⟩, ⟨1, p₁⟩, ⟨2, p₂⟩, ⟨3, p₃⟩]

theorem eq_or_eq_or_two_lt {n : ℕ} {a b c : (∂Δ[n] : SSet.{w + 2}) _⦋0⦌}
    {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    boundaryPos a = boundaryPos b ∨ boundaryPos b = boundaryPos c ∨ 2 < n := by
  by_contra hne
  simp only [not_or] at hne
  have l₀ : boundaryPos a ≤ boundaryPos b := simplexPos_le (e₀₁.map (∂Δ[n]).ι)
  have l₁ : boundaryPos b ≤ boundaryPos c := simplexPos_le (e₁₂.map (∂Δ[n]).ι)
  have p₀ : t.simplex.1 0 = boundaryPos a :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 0) t.d₂).trans
      (congrArg boundaryPos e₀₁.src_eq)
  have p₁ : t.simplex.1 1 = boundaryPos b :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 1) t.d₂).trans
      (congrArg boundaryPos e₀₁.tgt_eq)
  have p₂ : t.simplex.1 2 = boundaryPos c :=
    (congrArg (fun s : (∂Δ[n] : SSet.{w + 2}) _⦋1⦌ => s.1 1) t.d₀).trans
      (congrArg boundaryPos e₁₂.tgt_eq)
  refine t.simplex.2 fun q => ?_
  rcases (show q = boundaryPos a ∨ q = boundaryPos b ∨ q = boundaryPos c by omega)
    with rfl | rfl | rfl
  exacts [⟨0, p₀⟩, ⟨1, p₁⟩, ⟨2, p₂⟩]

/-- The equation of four vertices of which two neighbours are equal. -/
theorem cocycle_of_eq {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m)
    (he : i = j ∨ j = l ∨ l = m) (q₀ : j = l ∨ l = m ∨ 2 < n) (q₁ : i = l ∨ l = m ∨ 2 < n)
    (q₂ : i = j ∨ j = m ∨ 2 < n) (q₃ : i = j ∨ j = l ∨ 2 < n) (x : (S.obj i).total) :
    cellApp (S.cell (h₁.trans h₂) h₃ q₁) x ≫
        (Hom.functor (S.map h₃)).map (cellApp (S.cell h₁ h₂ q₃) x) =
      cellApp (S.cell h₁ (h₂.trans h₃) q₂) x ≫
        cellApp (S.cell h₂ h₃ q₀) ((Hom.functor (S.map h₁)).obj x) := by
  rcases he with rfl | rfl | rfl
  · exact OrderData.cocycle_left (S.map_refl _) (S.cell h₂ h₃ q₀) (S.cell_refl_left h₂)
      (S.cell_refl_left (h₂.trans h₃)) x
  · exact OrderData.cocycle_middle (S.map_refl _) (S.cell h₁ h₃ q₁) (S.cell_refl_right h₁)
      (S.cell_refl_left h₃) x
  · exact OrderData.cocycle_right (S.map_refl _) (S.cell h₁ h₂ q₃)
      (S.cell_refl_right (h₁.trans h₂)) (S.cell_refl_right h₂) x

/-- The data on the boundary. -/
@[implicit_reducible] def boundary (hn : n ≤ 3) : CellMap k (∂Δ[n] : SSet.{w + 2}) where
  obj v := S.obj (boundaryPos v)
  map e := S.map (simplexPos_le (e.map (∂Δ[n]).ι))
  cell {_ _ _ e₀₁ e₁₂ _} t := S.cell (simplexPos_le (e₀₁.map (∂Δ[n]).ι))
    (simplexPos_le (e₁₂.map (∂Δ[n]).ι)) (eq_or_eq_or_two_lt t)
  map_id v := S.map_refl (boundaryPos v)
  cell_idComp e := (S.cell_refl_left (simplexPos_le (e.map (∂Δ[n]).ι))).2
  cell_compId e := (S.cell_refl_right (simplexPos_le (e.map (∂Δ[n]).ι))).2
  cocycle {_ _ _ _ e₀₁ e₁₂ e₂₃ _ _ _} h₃ h₀ _ _ τ t₀ _ _ t₃ x :=
    S.cocycle_of_eq (simplexPos_le (e₀₁.map (∂Δ[n]).ι)) (simplexPos_le (e₁₂.map (∂Δ[n]).ι))
      (simplexPos_le (e₂₃.map (∂Δ[n]).ι)) (eq_or_eq_or_eq hn h₃ h₀ τ t₀ t₃) _ _ _ _ x

theorem isUnary_boundary (hn : n ≤ 3) (hE : E.1 = 1) (hE' : E'.1 = 1) :
    (S.boundary.{w} hn).IsUnary :=
  ⟨fun v => by
    change (S.obj (boundaryPos v)).1 = 1
    induction boundaryPos v using Fin.cases <;> assumption,
    fun _ i => S.isUnary_map _ i⟩

/-! ### Families -/

variable (G : EdgeCocone P E) (G' : EdgeCocone P E')

/-- The cocone at a vertex. -/
def cone (_ : Fan E E' n) : ∀ i : Fin (n + 1), EdgeCocone P (Fin.cases E (fun _ => E') i) :=
  Fin.cases G fun _ => G'

variable {G G'} (θ : ∀ j, G.postcomp (S.f j) (S.isUnary j) ⟶ G')

/-- The isomorphism at two vertices. -/
def nu : ∀ {i j : Fin (n + 1)} (h : i ≤ j) (a : K _⦋0⦌),
    (S.cone G G' i).leg a ≫ S.map h ⟶ (S.cone G G' j).leg a := fun {i j} =>
  Fin.cases (motive := fun i => ∀ (h : i ≤ j) (a : K _⦋0⦌),
      (S.cone G G' i).leg a ≫ S.map h ⟶ (S.cone G G' j).leg a)
    (Fin.cases (motive := fun j => ∀ (h : (0 : Fin (n + 1)) ≤ j) (a : K _⦋0⦌),
        G.leg a ≫ S.map h ⟶ (S.cone G G' j).leg a)
      (fun _ _ => eqToHom (Category.comp_id _)) (fun l _ a => (θ l).app a) j)
    (fun i => Fin.cases (motive := fun j => ∀ (h : i.succ ≤ j) (a : K _⦋0⦌),
        G'.leg a ≫ S.map h ⟶ (S.cone G G' j).leg a)
      (fun h _ => absurd h (not_le.2 (Fin.succ_pos i)))
      (fun _ _ _ => eqToHom (Category.comp_id _)) j) i

theorem nu_comm {i j : Fin (n + 1)} (h : i ≤ j) {a b : K _⦋0⦌} (e : SSet.Edge a b)
    (x : (P.obj a).total) :
    cellApp (S.nu θ h a) x ≫ cellApp ((S.cone G G' j).cell e) x =
      (Hom.functor (S.map h)).map (cellApp ((S.cone G G' i).cell e) x) ≫
        cellApp (S.nu θ h b) ((Hom.functor (P.map e)).obj x) := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      exact CoconeFamily.comm_self_aux rfl (Category.comp_id _) (Category.comp_id _) _ x
    | succ j => exact ((θ j).comm e x).trans (congrArg (· ≫ _) (cellApp_whiskerRight _ _ x))
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
    | succ j =>
      exact CoconeFamily.comm_self_aux rfl (Category.comp_id _) (Category.comp_id _) _ x

theorem nu_self (i : Fin (n + 1)) (a : K _⦋0⦌) : ∃ e, S.nu θ (le_refl i) a = eqToHom e := by
  induction i using Fin.cases <;> exact ⟨Category.comp_id _, rfl⟩

/-- The isomorphisms of the fan agree with those of the cocones where the boundary has a
triangle. -/
def IsCompatible : Prop :=
  ∀ (hn : 2 < n) {j l : Fin n} (h : j ≤ l) (a : K _⦋0⦌),
    PrOp.Fam.whiskerLeft (G.leg a) (S.c h (Or.inr hn)) ≫
      PrOp.Fam.whiskerRight ((θ j).app a) (𝟙 E') ≫
      eqToHom (Category.comp_id (G'.leg a)) = (θ l).app a

theorem nu_comp_of_eq {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (he : i = j ∨ j = l)
    (a : K _⦋0⦌) :
    PrOp.Fam.whiskerLeft ((S.cone G G' i).leg a) (S.cell h h' (he.imp_right Or.inl)) ≫
      PrOp.Fam.whiskerRight (S.nu θ h a) (S.map h') ≫ S.nu θ h' a = S.nu θ (h.trans h') a := by
  rcases he with rfl | rfl
  · exact CoconeFamily.comp_self_left (S.map_refl i) (S.cell_refl_left h')
      (S.nu_self θ i a) _
  · exact CoconeFamily.comp_self_right (S.map_refl j) (S.cell_refl_right h)
      (S.nu_self θ j a) _

theorem nu_comp {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (hn : i = j ∨ j = l ∨ 2 < n)
    (hθ : S.IsCompatible θ) (a : K _⦋0⦌) :
    PrOp.Fam.whiskerLeft ((S.cone G G' i).leg a) (S.cell h h' hn) ≫
      PrOp.Fam.whiskerRight (S.nu θ h a) (S.map h') ≫ S.nu θ h' a = S.nu θ (h.trans h') a := by
  rcases hn with he | he | hn
  · exact S.nu_comp_of_eq θ h h' (Or.inl he) a
  · exact S.nu_comp_of_eq θ h h' (Or.inr he) a
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact S.nu_comp_of_eq θ h h' (Or.inl rfl) a
    | succ j =>
      induction l using Fin.cases with
      | zero => exact absurd h' (not_le.2 (Fin.succ_pos j))
      | succ l => exact hθ hn (Fin.succ_le_succ_iff.1 h') a
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
    | succ j =>
      induction l using Fin.cases with
      | zero => exact absurd h' (not_le.2 (Fin.succ_pos j))
      | succ l =>
        exact CoconeFamily.comp_self_left (C := eqToHom (Category.id_comp (𝟙 E')).symm)
          (u := 𝟙 E') rfl ⟨_, rfl⟩ (θ := eqToHom (Category.comp_id (G'.leg a))) ⟨_, rfl⟩
          (eqToHom (Category.comp_id (G'.leg a)))

/-- The family of cocones on the boundary. -/
def family (hn : n ≤ 3) (hθ : S.IsCompatible θ) : CoconeFamily P (S.boundary.{w} hn) where
  cone v := S.cone G G' (boundaryPos v)
  nu f a := S.nu θ (simplexPos_le (f.map (∂Δ[n]).ι)) a
  comm f _ _ e x := S.nu_comm θ (simplexPos_le (f.map (∂Δ[n]).ι)) e x
  comp_nu {_ _ _ f₀₁ f₁₂ _} s a := S.nu_comp θ (simplexPos_le (f₀₁.map (∂Δ[n]).ι))
    (simplexPos_le (f₁₂.map (∂Δ[n]).ι)) (eq_or_eq_or_two_lt s) hθ a

end Fan

end FactorizationHomology.Bridge

end
