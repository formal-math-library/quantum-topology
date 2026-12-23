import Canon.AlgebraicTopology.Quasicategory.Enriched.Simplicial
import Canon.AlgebraicTopology.Quasicategory.Enriched.Simplicial.Sanity

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite CategoryTheory.Multicategory
  CategoryTheory.SimplicialCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Enriched.Simplicial

section Laws

variable {C : Type u} [EnrichedCategory SSet.{v} C]

/-- Precomposing a chain with `g ≫ h` is precomposing with `h`, then with `g`. -/
theorem precomp_comp {k : SimplexCategoryᵒᵖ} {s s' s'' : C} (g : lv k s ⟶ lv k s')
    (h : lv k s' ⟶ lv k s'') : ∀ {Xs : List (C × C)} {t : C} (f : Chain C k s'' Xs t),
      Chain.precomp (g ≫ h) f = Chain.precomp g (Chain.precomp h f)
  | [], _, f => Category.assoc (obj := EnrichedLevel C k) g h f
  | _ :: _, _, _ => _root_.Prod.ext (Category.assoc _ _ _) rfl

/-- Precomposing the first chain of a splice is precomposing the splice. -/
theorem append_precomp {k : SimplexCategoryᵒᵖ} {s s' b t : C} (g : lv k s ⟶ lv k s') :
    ∀ {Xs Ys : List (C × C)} (f : Chain C k s' Xs b) (r : Chain C k b Ys t),
      Chain.append (Chain.precomp g f) r = Chain.precomp g (Chain.append f r)
  | [], _, f, r => precomp_comp g f r
  | _ :: _, _, _, _ => rfl

/-- Precomposing a chain with an identity does nothing. -/
theorem precomp_id {k : SimplexCategoryᵒᵖ} {s : C} :
    ∀ {Xs : List (C × C)} {t : C} (f : Chain C k s Xs t), Chain.precomp (𝟙 (lv k s)) f = f
  | [], _, f => Category.id_comp (obj := EnrichedLevel C k) f
  | _ :: _, _, _ => _root_.Prod.ext (Category.id_comp _) rfl

/-- Chains with the same first factor and heterogeneously equal tails are equal. -/
theorem chain_cons_heq {k : SimplexCategoryᵒᵖ} {s t : C} {p : C × C} {Xs Xs' : List (C × C)}
    (h : Xs = Xs') (a : lv k s ⟶ lv k p.1) {x : Chain C k p.2 Xs t} {y : Chain C k p.2 Xs' t}
    (hxy : HEq x y) :
    HEq (show Chain C k s (p :: Xs) t from (a, x)) (show Chain C k s (p :: Xs') t from (a, y)) := by
  subst h; cases eq_of_heq hxy; rfl

/-- Splicing with the identity chain `b → b` does nothing (up to `Xs ++ [] = Xs`). -/
theorem append_id {k : SimplexCategoryᵒᵖ} {b : C} : ∀ {s : C} {Xs : List (C × C)}
    (f : Chain C k s Xs b),
      HEq (Chain.append (Ys := []) (t := b) f (show Chain C k b [] b from 𝟙 (lv k b))) f
  | _, [], f => heq_of_eq (Category.comp_id (obj := EnrichedLevel C k) f)
  | _, _ :: Xs, f => chain_cons_heq (List.append_nil Xs) f.1 (append_id f.2)

/-- Splicing chains is associative (up to associativity of `++`). -/
theorem append_assoc {k : SimplexCategoryᵒᵖ} : ∀ {s a b t : C} {X Y Z : List (C × C)}
    (f : Chain C k s X a) (g : Chain C k a Y b) (h : Chain C k b Z t),
      HEq (Chain.append f (Chain.append g h)) (Chain.append (Chain.append f g) h)
  | _, _, _, _, [], _, _, f, g, h => heq_of_eq (append_precomp f g h).symm
  | _, _, _, _, _ :: X, Y, Z, f, g, h =>
    chain_cons_heq (List.append_assoc X Y Z).symm f.1 (append_assoc f.2 g h)

/-- Composition in `O_C` commutes with precomposing the output chain. -/
theorem comp_precomp {k : SimplexCategoryᵒᵖ} {s s' t : C} (g : lv k s ⟶ lv k s') :
    ∀ {Xs Ys : List (C × C)} (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) Xs Ys)
      (α : Chain C k s' Ys t),
      chainComp k (Z := (s, t)) ρ (Chain.precomp g α) =
        Chain.precomp g (chainComp k (Z := (s', t)) ρ α)
  | _, _, .nil, _ => rfl
  | _, _, .cons ψ ρ, α => by
    show Chain.append (Chain.precomp (g ≫ α.1) ψ) (chainComp k (Z := (_, _)) ρ α.2) =
      Chain.precomp g (Chain.append (Chain.precomp α.1 ψ) (chainComp k (Z := (_, _)) ρ α.2))
    rw [precomp_comp, append_precomp]

/-- Composition in `O_C` only depends on the row up to heterogeneous equality. -/
theorem comp_congr {k : SimplexCategoryᵒᵖ} {Z : C × C} {A A' B : List (C × C)}
    (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A B)
    (ρ' : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A' B)
    (h : A = A') (hρ : HEq ρ ρ') (ω : Chain C k Z.1 B Z.2) :
    HEq (chainComp k ρ ω) (chainComp k ρ' ω) := by
  subst h; cases eq_of_heq hρ; rfl

/-- Composing a concatenated row with a spliced chain is splicing the composites. -/
theorem comp_append {k : SimplexCategoryᵒᵖ} : ∀ {s b t : C} {A B A' B' : List (C × C)}
    (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A B)
    (ρ' : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A' B')
    (α : Chain C k s B b) (β : Chain C k b B' t),
      chainComp k (Z := (s, t)) (ρ.append ρ') (Chain.append α β) =
        Chain.append (chainComp k (Z := (s, b)) ρ α) (chainComp k (Z := (b, t)) ρ' β)
  | _, _, _, _, _, _, _, .nil, ρ', α, β => comp_precomp α ρ' β
  | _, _, _, _, _, _, _, .cons ψ ρ, ρ', α, β => eq_of_heq <| by
    refine (comp_congr _ (Row.cons ψ (ρ.append ρ')) (List.append_assoc _ _ _)
      (by simp only [Row.append]; exact cast_heq _ _) _).trans ?_
    show HEq (Chain.append (Chain.precomp α.1 ψ)
      (chainComp k (Z := (_, _)) (ρ.append ρ') (Chain.append α.2 β))) _
    rw [comp_append ρ ρ' α.2 β]
    exact append_assoc _ _ _

/-- The associativity law of `O_C`. -/
theorem comp_assoc (k : SimplexCategoryᵒᵖ) : ∀ {Ws Xs Ys : List (C × C)} {Z : C × C}
    (σ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) Xs Ys) (τ : Rows σ Ws) (ω : Chain C k Z.1 Ys Z.2),
      chainComp k τ.flatten (chainComp k σ ω) = chainComp k (τ.map (chainComp k)) ω
  | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, .cons (ψ := ψ) (σ := σ) τ r, ω => by
    show chainComp k (Z := (_, _)) (τ.append r.flatten)
        (Chain.append (Chain.precomp ω.1 ψ) (chainComp k (Z := (_, _)) σ ω.2)) =
      Chain.append (Chain.precomp ω.1 (chainComp k (Z := (_, _)) τ ψ))
        (chainComp k (Z := (_, _)) (r.map (chainComp k)) ω.2)
    rw [comp_append, comp_precomp]
    exact congrArg (Chain.append _) (comp_assoc k (Z := (_, _)) σ r ω.2)

/-- Simplicial operators act on a precomposite factorwise. -/
theorem map_precomp {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {s s' : C} (g : lv k s ⟶ lv k s') :
    ∀ {Xs : List (C × C)} {t : C} (f : Chain C k s' Xs t),
      Chain.map θ (Chain.precomp g f) =
        Chain.precomp (C := C) (k := k') ((levelMap C θ).map g) (Chain.map θ f)
  | [], _, f => (levelMap C θ).map_comp g f
  | _ :: _, _, _ => _root_.Prod.ext ((levelMap C θ).map_comp _ _) rfl

/-- Simplicial operators act on a splice factorwise. -/
theorem map_append {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') : ∀ {s b t : C}
    {Xs Ys : List (C × C)} (f : Chain C k s Xs b) (r : Chain C k b Ys t),
      Chain.map θ (Chain.append f r) = Chain.append (Chain.map θ f) (Chain.map θ r)
  | _, _, _, [], _, f, r => map_precomp θ f r
  | _, _, _, _ :: _, _, f, r => _root_.Prod.ext rfl (map_append θ f.2 r)

/-- Composition in `O_C` commutes with the simplicial operators. -/
theorem map_chainComp {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') : ∀ {Xs Ys : List (C × C)}
    {Z : C × C} (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) Xs Ys) (ω : Chain C k Z.1 Ys Z.2),
      Chain.map θ (chainComp k ρ ω) =
        chainComp k' (ρ.map fun ψ ↦ Chain.map θ ψ) (Chain.map θ ω)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons ψ ρ, ω => by
    show Chain.map θ (Chain.append (Chain.precomp ω.1 ψ) (chainComp k (Z := (_, _)) ρ ω.2)) =
      Chain.append (Chain.precomp (C := C) (k := k') ((levelMap C θ).map ω.1) (Chain.map θ ψ))
        (chainComp k' (Z := (_, _)) (ρ.map fun ψ ↦ Chain.map θ ψ) (Chain.map θ ω.2))
    rw [map_append, map_precomp]
    exact congrArg (Chain.append _) (map_chainComp θ (Z := (_, _)) ρ ω.2)

variable (C) in
/-- Gepner–Haugseng's simplicial multicategory `O_C` of a simplicial category `C`, with its laws:
the operations `SimplicialCategory.multicategory C`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4. -/
def oc : SimplicialMulticategory.{u, v} where
  toData := multicategory C
  map_id θ _ := _root_.Prod.ext ((levelMap C θ).map_id _) ((levelMap C θ).map_id _)
  map_comp θ _ _ _ ρ ω := map_chainComp θ ρ ω
  ids_comp k Ys _ ω := multicategory_ids_comp k Ys ω
  comp_id k _ _ ψ := by
    exact HEq.trans (heq_of_eq (congrArg (Chain.append · _) (precomp_id ψ))) (append_id ψ)
  assoc k _ _ _ _ σ τ ω := comp_assoc k σ τ ω

end Laws

/-- Three objects `0, 1, 2`. -/
def Tri : Type := Fin 3

/-- The simplicial groupoid on three objects with every mapping space the simplicial abelian
group `[k] ↦ ℤ^{k+1}` (`SimplicialSanity.vertexFun`), composing pointwise. -/
instance triEnriched : EnrichedCategory SSet.{0} Tri where
  Hom _ _ := SimplicialSanity.vertexFun
  id _ := { app _ := ↾fun _ _ ↦ 1, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p i ↦ p.1 i * p.2 i, naturality _ _ _ := rfl }
  id_comp _ _ := by ext k f; funext i; exact one_mul (f i)
  comp_id _ _ := by ext k f; funext i; exact mul_one (f i)
  assoc _ _ _ _ := by ext k ⟨f, g, h⟩; funext i; exact mul_assoc (f i) (g i) (h i)

/-- `Tri` is a simplicial groupoid: each `k`-simplex `f` has the pointwise inverse `f⁻¹`. -/
theorem tri_isSimplicialGroupoid : IsSimplicialGroupoid Tri where
  isIso {k _ _} f := ⟨⟨(fun i ↦ (f i)⁻¹ : SimplicialSanity.vertexFun.obj k),
    funext fun i ↦ mul_inv_cancel (f i), funext fun i ↦ inv_mul_cancel (f i)⟩⟩

/-- The operations of Gepner–Haugseng's `O_Tri`: objects the nine pairs `(a, b)` of objects of
`Tri`, multimorphisms `O((x₀,y₁),…,(xₙ₋₁,yₙ);(s,t))_k = (ℤ^{k+1})^{n+1}`, composition splicing.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4. -/
def ocTriData : SimplicialMulticategory.Data.{0, 0} := multicategory Tri

/-- Gepner–Haugseng's simplicial multicategory `O_Tri`, all laws proved (`oc Tri`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4. -/
def ocTri : SimplicialMulticategory.{0, 0} := oc Tri

/-- The object `(0, 1, 2)` of `D(Tri)`: a sequence of three distinct objects of `Tri`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.2. -/
def triSeq : EdgewiseSubdivision Tri := ⟨2, fun i ↦ show Tri from i⟩

/-- Non-degeneracy of `O_Tri`: its binary multimorphisms `((0,1),(1,2)) → (0,2)` have two
distinct vertices. -/
theorem ocTri_mul_nontrivial :
    ∃ x y : (ocTri.Mul [((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))]
      ((0 : Fin 3), (2 : Fin 3))).obj (op ⦋0⦌), x ≠ y :=
  ⟨(fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1), (fun _ ↦ Multiplicative.ofAdd 1, fun _ ↦ 1, fun _ ↦ 1),
    fun h ↦ absurd (congrFun (congrArg _root_.Prod.fst h) 0) (by decide)⟩

/-- Non-degeneracy of `triSeq`: its three entries are distinct objects. -/
theorem triSeq_injective : Function.Injective triSeq.obj := fun _ _ h ↦ h

end HT.Witnesses.AlgebraicTopology.Quasicategory.Enriched.Simplicial
