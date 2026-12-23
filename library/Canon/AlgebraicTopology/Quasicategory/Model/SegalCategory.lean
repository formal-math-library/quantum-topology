import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated
import Mathlib.Data.Set.Card

universe v v' u u'

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject SSet.{u})

/-- A *Segal precategory*: a bisimplicial set whose space `X_0` is `0`-skeletal, i.e. discrete on
its vertices `X_{0,0}`: every `(0, n)`-simplex is the total degeneracy of a vertex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.2.4.
See more: Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013, Definition 4.1;
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500; Joyal–Tierney,
Quasi-categories vs Segal spaces, arXiv:math/0607820.
Catalogue: ht-def-segal-precategory. -/
def IsSegalPrecategory : Prop :=
  ∀ n : ℕ, Function.Surjective
    ((X.obj (op ⦋0⦌)).map (SimplexCategory.isTerminalZero.from ⦋n⦌).op)

/-- A *Segal category* (Riehl–Verity's variant): a Segal precategory that is Reedy fibrant and
whose inner-horn maps `X_n ⟶ {Λ[n, k], X}` are trivial fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.2.4.
See more: Bergner–Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013, Definition 4.2;
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886.
Catalogue: ht-def-segal-category. -/
def IsFibrantSegalCategory : Prop :=
  X.IsSegalPrecategory ∧
    X.IsSegalObjectFor SSet.modelCategoryQuillen.J.rlp SSet.trivialFibrations

/-- The simplices of `X_m` whose vertices `x|_i ∈ X_{0,n}` (`i : [0] → [m]`) all lie in the image
of the vertices `X_{0,0}`: the pullback of `X_m ⟶ (X_0)^{m+1}` along
`X_{0,0}^{m+1} ↪ (X_0)^{m+1}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma E.2.5.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Proposition 5.9; before
Theorem 5.5.
Catalogue: ht-con-discretization-functor. -/
def vertexDiscrete (m : SimplexCategoryᵒᵖ) : Subfunctor (X.obj m) where
  obj n := {x | ∀ i : ⦋0⦌ ⟶ m.unop, (X.map i.op).app n x ∈
    Set.range ((X.obj (op ⦋0⦌)).map (SimplexCategory.isTerminalZero.from n.unop).op)}
  map {n n'} g x hx i := by
    obtain ⟨v, hv⟩ := hx i
    refine ⟨v, ?_⟩
    rw [NatTrans.naturality_apply, ← hv, ← Functor.map_comp_apply]
    exact congrArg (fun k ↦ (X.obj (op ⦋0⦌)).map k v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The *discretization* `disc X ⊆ X`, the pullback of `X ⟶ cosk_0 X_0` along
`cosk_0 X_{0,0} ⟶ cosk_0 X_0`: `disc(X)_m` is `vertexDiscrete X m`; right adjoint to the
inclusion of Segal precategories.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma E.2.5.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Proposition 5.9; before
Theorem 5.5.
Catalogue: ht-con-discretization-functor. -/
def discretization : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} where
  obj X :=
    { obj m := (X.vertexDiscrete m).toFunctor
      map {m m'} f := Subfunctor.lift ((X.vertexDiscrete m).ι ≫ X.map f) (by
        rintro n _ ⟨x, rfl⟩ i
        have h := x.2 (i ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, NatTrans.comp_app_apply] at h)
      map_id m := by
        rw [← cancel_mono (X.vertexDiscrete m).ι]
        simp only [Subfunctor.lift_ι, CategoryTheory.Functor.map_id, Category.comp_id,
          Category.id_comp]
      map_comp {_ _ m₃} f g := by
        rw [← cancel_mono (X.vertexDiscrete m₃).ι]
        exact congrArg ((X.vertexDiscrete _).ι ≫ ·) (X.map_comp f g) }
  map {X Y} φ :=
    { app m := Subfunctor.lift ((X.vertexDiscrete m).ι ≫ φ.app m) (by
        rintro n _ ⟨x, rfl⟩ i
        obtain ⟨v, hv⟩ := x.2 i
        refine ⟨(φ.app (op ⦋0⦌)).app _ v,
          ((NatTrans.naturality_apply (φ.app (op ⦋0⦌)) _ v).symm.trans
            (congrArg (fun y ↦ (φ.app (op ⦋0⦌)).app n y) hv)).trans
            ((NatTrans.comp_app_apply _ _ _ _).symm.trans ?_)⟩
        rw [NatTrans.congr_app (φ.naturality i.op) n]; rfl)
      naturality _ m' f := by
        rw [← cancel_mono (Y.vertexDiscrete m').ι]
        exact congrArg ((X.vertexDiscrete _).ι ≫ ·) (φ.naturality f) }

/-- The inclusion `disc X ↪ X`, natural in `X`: the top edge of the pullback square of
Lemma E.2.5 and the counit of the adjunction (inclusion of Segal precategories) ⊣ `disc`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Lemma E.2.5.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Proposition 5.9; before
Theorem 5.5.
Catalogue: ht-con-discretization-functor. -/
def discretizationι : discretization.{u} ⟶ 𝟭 (SimplicialObject SSet.{u}) where
  app X :=
    { app m := (X.vertexDiscrete m).ι
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

end CategoryTheory.SimplicialObject

namespace SSet

/-- `ran A`, the right Kan extension of `A` along `diag : Δᵒᵖ → Δᵒᵖ × Δᵒᵖ`:
`(ran A)_{m,n} = Hom(Δ[m] ⊗ Δ[n], A)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition E.2.6(iii).
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Lemma 5.8; Lemma 5.10
and its proof.
Catalogue: ht-con-nerve-of-a-quasi-category-segal-category-form. -/
def diagRan : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv (C := SimplexCategory)
    (D := SimplexCategory)).inverse ⋙ (stdSimplex.prod stdSimplex ⋙ tensor SSet).op) ⋙
      Functor.curry

/-- The nerve `𝒬𝒞𝒶𝓉 → 𝒮ℯℊ𝒶𝓁`, `disc ∘ ran`: its `(m, n)`-simplices are the maps
`Δ[m] ⊗ Δ[n] ⟶ A` constant on `{i} ⊗ Δ[n]` for every vertex `i` of `Δ[m]`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition E.2.6(iii).
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Lemma 5.8; Lemma 5.10
and its proof.
Catalogue: ht-con-nerve-of-a-quasi-category-segal-category-form. -/
def segalNerve : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  diagRan ⋙ SimplicialObject.discretization

end SSet

namespace CategoryTheory

/-- An object `[n](c_1, …, c_n)` of the wreath product `Δ ≀ C`; `obj i` is `c_{i+1}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1; Rezk, A cartesian presentation of weak n-categories, arXiv:0901.3602.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
structure SimplexWreath (C : Type u) where
  /-- The length `n` of `[n]`. -/
  len : ℕ
  /-- The label `c_{i+1}` of the edge `i → i + 1` of `[n]`. -/
  obj : Fin len → C

namespace SimplexWreath

variable {C : Type u} [Category.{v} C]

/-- A morphism `(α; f) : [n](c) ⟶ [m](c')` of `Δ ≀ C`: `α : [n] → [m]` in `Δ` and
`f_{i,j} : c_i ⟶ c'_j` for all `i`, `j` with `α(i−1) < j ≤ α(i)` (here `α i ≤ j < α (i + 1)`,
0-based).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1; Rezk, A cartesian presentation of weak n-categories, arXiv:0901.3602.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
structure Hom (X Y : SimplexWreath C) where
  /-- The simplicial operator `α`. -/
  base : Fin (X.len + 1) →o Fin (Y.len + 1)
  /-- The components `f_{i,j}`. -/
  fiber (i : Fin X.len) (j : Fin Y.len) : (base i.castSucc : ℕ) ≤ j →
    (j : ℕ) < base i.succ → (X.obj i ⟶ Y.obj j)

/-- For `β : [m] → [p]` and `β a ≤ k < β b`, the unique `j` with `β j ≤ k < β (j + 1)`;
`a ≤ j < b`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
def midIndex {m p : ℕ} (β : Fin (m + 1) →o Fin (p + 1)) (a b : Fin (m + 1)) (k : Fin p)
    (h₁ : (β a : ℕ) ≤ k) (h₂ : (k : ℕ) < β b) :
    {j : Fin m // (a : ℕ) ≤ j ∧ (j : ℕ) < b ∧ ∀ j' : Fin m,
      (β j'.castSucc : ℕ) ≤ k ∧ (k : ℕ) < β j'.succ ↔ j' = j} := by
  have hmono (t t' : Fin (m + 1)) (h : (t : ℕ) ≤ t') : (β t : ℕ) ≤ β t' :=
    Fin.le_iff_val_le_val.1 (β.monotone (Fin.le_iff_val_le_val.2 h))
  have hab : (a : ℕ) < b := Nat.lt_of_not_le fun h ↦ by have := hmono b a h; omega
  let S := Finset.univ.filter fun s : Fin (m + 1) ↦ (a : ℕ) ≤ s ∧ (k : ℕ) < β s
  have hb : b ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hab.le, h₂⟩
  let s := S.min' ⟨b, hb⟩
  obtain ⟨hs₁, hs₂⟩ : (a : ℕ) ≤ s ∧ (k : ℕ) < β s := (Finset.mem_filter.1 (S.min'_mem _)).2
  have hsb : (s : ℕ) ≤ b := Fin.le_iff_val_le_val.1 (S.min'_le b hb)
  have hmin (t : Fin (m + 1)) (h : (a : ℕ) ≤ t) (h' : (t : ℕ) < s) : (β t : ℕ) ≤ k :=
    Nat.le_of_not_lt fun h'' ↦ Nat.lt_irrefl (t : ℕ) (Nat.lt_of_lt_of_le h'
      (Fin.le_iff_val_le_val.1 (S.min'_le t (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h''⟩))))
  have has : (a : ℕ) < s := Nat.lt_of_not_le fun h ↦ by have := hmono s a h; omega
  have hbm := b.isLt
  let j : Fin m := ⟨s - 1, by omega⟩
  have hj : (j : ℕ) = s - 1 := rfl
  have hF₁ : (β j.castSucc : ℕ) ≤ k := hmin _ (by rw [Fin.val_castSucc]; omega)
    (by rw [Fin.val_castSucc]; omega)
  have hF₂ : (k : ℕ) < β j.succ := (Fin.ext (by rw [Fin.val_succ]; omega) : j.succ = s) ▸ hs₂
  refine ⟨j, by omega, by omega, fun j' ↦
    ⟨fun ⟨hj₁, hj₂⟩ ↦ Fin.ext ?_, by rintro rfl; exact ⟨hF₁, hF₂⟩⟩⟩
  rcases Nat.lt_trichotomy j' j with h | h | h
  · have := hmono j'.succ j.castSucc (by rw [Fin.val_succ, Fin.val_castSucc]; omega); omega
  · exact h
  · have := hmono j.succ j'.castSucc (by rw [Fin.val_succ, Fin.val_castSucc]; omega); omega

/-- The identity `(id; id) : [n](c) ⟶ [n](c)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1; Rezk, A cartesian presentation of weak n-categories, arXiv:0901.3602.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
def Hom.id (X : SimplexWreath C) : Hom X X :=
  ⟨OrderHom.id, fun i j h₁ h₂ ↦ eqToHom (congrArg X.obj (Fin.ext (by
    change (i : ℕ) ≤ j at h₁; change (j : ℕ) < i + 1 at h₂; omega)))⟩

/-- The component `c_i ⟶ c''_k` of `(β; g) ∘ (α; f)`: `g_{j,k} ∘ f_{i,j}` for the `j` with
`β(j−1) < k ≤ β(j)`, with the proof that any such `j` gives it.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
def Hom.compFiber {X Y Z : SimplexWreath C} (f : Hom X Y) (g : Hom Y Z) (i : Fin X.len)
    (k : Fin Z.len) (h₁ : ((g.base.comp f.base) i.castSucc : ℕ) ≤ k)
    (h₂ : (k : ℕ) < (g.base.comp f.base) i.succ) :
    {φ : X.obj i ⟶ Z.obj k //
      ∀ j p₁ p₂ q₁ q₂, φ = f.fiber i j p₁ p₂ ≫ g.fiber j k q₁ q₂} :=
  let J := midIndex g.base (f.base i.castSucc) (f.base i.succ) k h₁ h₂
  ⟨f.fiber i J.1 J.2.1 J.2.2.1 ≫ g.fiber J.1 k ((J.2.2.2 J.1).2 rfl).1 ((J.2.2.2 J.1).2 rfl).2,
    fun j _ _ q₁ q₂ ↦ by obtain rfl := (J.2.2.2 j).1 ⟨q₁, q₂⟩; rfl⟩

/-- The composite `(β; g) ∘ (α; f) = (βα; g ∘ f)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1; Rezk, A cartesian presentation of weak n-categories, arXiv:0901.3602.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
def Hom.comp {X Y Z : SimplexWreath C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨g.base.comp f.base, fun i k h₁ h₂ ↦ (f.compFiber g i k h₁ h₂).1⟩

/-- The category `Δ ≀ C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1; Rezk, A cartesian presentation of weak n-categories, arXiv:0901.3602.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
instance : Category (SimplexWreath C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := by
    obtain ⟨b, φ⟩ := f
    refine congrArg (Hom.mk b)
      (funext fun i ↦ funext fun k ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
    exact ((Hom.compFiber (Hom.id X) ⟨b, φ⟩ i k h₁ h₂).2 i le_rfl (Nat.lt_succ_self _) h₁
      h₂).trans (by simp only [Hom.id, eqToHom_refl, Category.id_comp])
  comp_id {X Y} f := by
    obtain ⟨b, φ⟩ := f
    refine congrArg (Hom.mk b)
      (funext fun i ↦ funext fun k ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
    exact ((Hom.compFiber ⟨b, φ⟩ (Hom.id Y) i k h₁ h₂).2 k h₁ h₂ le_rfl
      (Nat.lt_succ_self _)).trans (by simp only [Hom.id, eqToHom_refl, Category.comp_id])
  assoc {W X Y Z} f g h := by
    obtain ⟨b, φ⟩ := f
    refine congrArg (Hom.mk _)
      (funext fun i ↦ funext fun l ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
    obtain ⟨k, hk₁, hk₂, hk⟩ := midIndex h.base ((g.base.comp b) i.castSucc)
      ((g.base.comp b) i.succ) l h₁ h₂
    obtain ⟨j, hj₁, hj₂, hj⟩ := midIndex g.base (b i.castSucc) (b i.succ) k hk₁ hk₂
    obtain ⟨⟨hk₃, hk₄⟩, ⟨hj₃, hj₄⟩⟩ := And.intro ((hk k).2 rfl) ((hj j).2 rfl)
    have e₁ : g.base j.castSucc ≤ k.castSucc :=
      Fin.le_iff_val_le_val.2 (by rw [Fin.val_castSucc]; exact hj₃)
    have e₂ : k.succ ≤ g.base j.succ := Fin.le_iff_val_le_val.2 (by rw [Fin.val_succ]; omega)
    have P : ((Hom.comp g h).base j.castSucc : ℕ) ≤ l :=
      (Fin.le_iff_val_le_val.1 (h.base.monotone e₁)).trans hk₃
    have Q : (l : ℕ) < (Hom.comp g h).base j.succ :=
      hk₄.trans_le (Fin.le_iff_val_le_val.1 (h.base.monotone e₂))
    calc _ = (φ i j hj₁ hj₂ ≫ g.fiber j k hj₃ hj₄) ≫ h.fiber k l hk₃ hk₄ :=
          ((Hom.compFiber (Hom.comp ⟨b, φ⟩ g) h i l h₁ h₂).2 k hk₁ hk₂ hk₃ hk₄).trans
            (congrArg (· ≫ _) ((Hom.compFiber ⟨b, φ⟩ g i k hk₁ hk₂).2 j hj₁ hj₂ hj₃ hj₄))
      _ = φ i j hj₁ hj₂ ≫ (Hom.compFiber g h j l P Q).1 := (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((Hom.compFiber g h j l P Q).2 k hj₃ hj₄ hk₃ hk₄).symm)
      _ = _ := ((Hom.compFiber ⟨b, φ⟩ (Hom.comp g h) i l h₁ h₂).2 j hj₁ hj₂ P Q).symm

/-- The action `Δ ≀ F : Δ ≀ C ⥤ Δ ≀ D` of a functor `F : C ⥤ D`: `[n](c) ↦ [n](F c)` and
`(α; f_{i,j}) ↦ (α; F f_{i,j})`, the 1-cell part of the 2-functor `Δ ≀ − : 𝒞𝒶𝓉 → 𝒞𝒶𝓉`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Rezk, A cartesian presentation of weak n-categories, arXiv:0901.3602, §3.2.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
def map {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : SimplexWreath C ⥤ SimplexWreath D where
  obj X := ⟨X.len, fun i ↦ F.obj (X.obj i)⟩
  map {X Y} f :=
    let f' : Hom X Y := f
    ⟨f'.base, fun i j h₁ h₂ ↦ F.map (f'.fiber i j h₁ h₂)⟩
  map_id X := congrArg (Hom.mk _)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
      simp only [CategoryStruct.id, Hom.id, eqToHom_map])
  map_comp _ _ := congrArg (Hom.mk _)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ F.map_comp _ _)

/-- The action `Δ ≀ α : Δ ≀ F ⟶ Δ ≀ G` of a natural transformation `α : F ⟶ G`: its component at
`[n](c)` is `(id; α_{c_i}) : [n](F c) ⟶ [n](G c)`, the 2-cell part of the 2-functor
`Δ ≀ − : 𝒞𝒶𝓉 → 𝒞𝒶𝓉`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition E.3.1.
See more: Barwick–Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 6.1.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
def mapNatTrans {D : Type u'} [Category.{v'} D] {F G : C ⥤ D} (α : F ⟶ G) :
    map F ⟶ map G where
  app X := ⟨OrderHom.id, fun i j h₁ h₂ ↦ α.app (X.obj i) ≫ eqToHom (congrArg
    (fun k ↦ G.obj (X.obj k))
    (Fin.ext (by change (i : ℕ) ≤ j at h₁; change (j : ℕ) < i + 1 at h₂; omega)))⟩
  naturality X Y f := by
    refine congrArg (Hom.mk _)
      (funext fun i ↦ funext fun k ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
    refine ((Hom.compFiber (Y := (map F).obj Y) _ _ i k h₁ h₂).2 k h₁ h₂ le_rfl
      (Nat.lt_succ_self _)).trans (Eq.trans ?_ ((Hom.compFiber (Y := (map G).obj X) _ _ i k h₁
        h₂).2 i le_rfl (Nat.lt_succ_self _) h₁ h₂).symm)
    change F.map _ ≫ α.app _ ≫ 𝟙 _ = (α.app _ ≫ 𝟙 _) ≫ G.map _
    rw [Category.comp_id, Category.comp_id]
    exact α.naturality _

end SimplexWreath

/-- Joyal's category `Θ_n`, the `n`-fold wreath product of the simplex category `Δ` with itself:
`Θ_1` is `Δ`, and `Θ_n` is the wreath product `Δ ≀ Θ_{n-1}` for `n ≥ 2`. An object of the wreath
product `Δ ≀ C` is a tuple `[k](c_1, …, c_k)` of objects of `C`, and a morphism from
`[k](c_1, …, c_k)` to `[m](c'_1, …, c'_m)` is a map `α : [k] → [m]` of `Δ` together with a
morphism `c_i ⟶ c'_j` of `C` for each pair `(i, j)` with `α (i - 1) < j ≤ α i`: this is the
category `CategoryTheory.SimplexWreath C`.

See more: ayala-francis-cobordism-hypothesis p.11
See more: ayala-francis-cobordism-hypothesis p.5
See more: ayala-francis-cobordism-hypothesis p.11
Convention: for `n = 0`, outside the range `n ≥ 1` of the definition, the value is the terminal category with one object and one morphism, the `Θ_0` of the cited book; `Θ_1 = Δ` is then equivalent to `Δ ≀ Θ_0`. -/
def thetaCat (n : ℕ) : Cat.{0, 0} :=
  match n with
  | 0 => Cat.of (Discrete PUnit)
  | 1 => Cat.of SimplexCategory
  | n + 2 => Cat.of (SimplexWreath (thetaCat (n + 1)))

end CategoryTheory

namespace SSet.Stratified

open MorphismProperty

/-- The marked simplex `Δ[r]_t`: the standard simplex `Δ[r]` with its degenerate simplices and
its top nondegenerate `r`-simplex thin.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.3.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Proposition 1.3.4.
Catalogue: ht-def-n-complicial-set. -/
def topThinSimplex (r : ℕ) : Stratified.{u} where
  toSSet := Δ[r]
  thin m := {x | x ∈ Δ[r].degenerate (m + 1) ∨ Function.Surjective x}
  degenerate_subset _ _ hx := Or.inl hx

/-- The entire inclusion `Δ[r] ↪ Δ[r]_t` of the minimally marked simplex, the identity of
`Δ[r]`, which marks the top simplex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 548.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.3, Examples 3.3.3–3.3.6; Verity,
Weak complicial sets I, arXiv:math/0604414.
Catalogue: ht-def-n-complicial-set. -/
def topThinExtension (r : ℕ) : minimal Δ[r] ⟶ topThinSimplex.{u} r :=
  ⟨𝟙 _, fun _ _ h ↦ Or.inl h⟩

/-- The marking `Δ[3]_eq` of the `2`-out-of-`6` `3`-simplex, as a set of vertex sets
`T ⊆ {0, 1, 2, 3}`: the edges `{0, 2}` and `{1, 3}` and every simplex of dimension `> 1`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise D.4.iii.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.2, before Proposition 3.2.1;
Proposition 3.2.1; Lurie, Kerodon, Definition 5.4.6.1.
Catalogue: ht-def-n-complicial-set. -/
def eqMarking : Set (Set ℕ) := {T | 3 ≤ T.ncard ∨ T = {0, 2} ∨ T = {1, 3}}

/-- The marking `Δ[3]_♯` as a set of vertex sets `T ⊆ {0, 1, 2, 3}`: every simplex of
dimension `> 0`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise D.4.iii.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.2, before Proposition 3.2.1;
Proposition 3.2.1; Lurie, Kerodon, Definition 5.4.6.1.
Catalogue: ht-def-n-complicial-set. -/
def sharpMarking : Set (Set ℕ) := {T | 2 ≤ T.ncard}

/-- The join `Δ[a − 1] ⋆ Δ[3]_E ⋆ Δ[b − 1]` for a marking `E` of `Δ[3]` (`a`, `b` count the
vertices of the outer factors, so `j = a − 1 ≥ −1`, `k = b − 1 ≥ −1`): the simplex
`Δ[a + b + 3]` in which a simplex is thin if it is degenerate or the set of its vertices in the
middle block `{a, …, a + 3}`, shifted to `{0, …, 3}`, lies in `E`. The outer factors are
minimally marked, and a simplex of a join is thin iff one of its components is.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.2.17.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definitions 3.2.5, 3.2.7;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Definition 6.1.9.
Catalogue: ht-def-n-complicial-set. -/
def saturationSimplex (a b : ℕ) (E : Set (Set ℕ)) : Stratified.{u} where
  toSSet := Δ[a + b + 3]
  thin m := {x | x ∈ Δ[a + b + 3].degenerate (m + 1) ∨
    {v | v < 4 ∧ a + v ∈ Set.range fun i ↦ (x i : ℕ)} ∈ E}
  degenerate_subset _ _ hx := Or.inl hx

/-- The saturation map `Δ[j] ⋆ Δ[3]_eq ⋆ Δ[k] ↪ Δ[j] ⋆ Δ[3]_♯ ⋆ Δ[k]` (`j = a − 1`,
`k = b − 1`), an entire inclusion.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 548.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.3, Examples 3.3.3–3.3.6; Verity,
Weak complicial sets I, arXiv:math/0604414.
Catalogue: ht-def-n-complicial-set. -/
def saturationExtension (a b : ℕ) :
    saturationSimplex.{u} a b eqMarking ⟶ saturationSimplex.{u} a b sharpMarking :=
  ⟨𝟙 _, fun _ _ h ↦ h.imp_right fun h ↦
    (show ∀ T : Set ℕ, T ∈ eqMarking → T ∈ sharpMarking from fun _ hT ↦ by
      rcases hT with hT | rfl | rfl
      · exact le_trans (by norm_num) hT
      · exact (Set.ncard_pair (by norm_num)).ge
      · exact (Set.ncard_pair (by norm_num)).ge) _ h⟩

/-- Verity's class `J_n` (`0 ≤ n ≤ ∞`): the complicial horn extensions, the complicial thinness
extensions, the maps `Δ[r] ↪ Δ[r]_t` for `r > n`, and the saturation maps.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 548.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.3, Examples 3.3.3–3.3.6; Verity,
Weak complicial sets I, arXiv:math/0604414.
Catalogue: ht-def-n-complicial-set. -/
def complicialJ (n : ℕ∞) : MorphismProperty Stratified.{u} :=
  complicialHornExtensions ⊔ complicialThinnessExtensions ⊔
    ofHoms (fun r : {r : ℕ // n < r} ↦ topThinExtension.{u} r.1) ⊔
    ofHoms (fun p : ℕ × ℕ ↦ saturationExtension.{u} p.1 p.2)

/-- An *`n`-complicial set* (`0 ≤ n ≤ ∞`): a marked simplicial set with the extension property
against every map of `J_n`, i.e. a fibrant object of Verity's model structure for `J_n`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 548.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.3, Examples 3.3.3–3.3.6; Verity,
Weak complicial sets I, arXiv:math/0604414.
Catalogue: ht-def-n-complicial-set. -/
def IsVerityNComplicial (n : ℕ∞) (X : Stratified.{u}) : Prop :=
  ∀ ⦃A B : Stratified.{u}⦄ (j : A ⟶ B), complicialJ n j →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, j ≫ g = f

/-- The *`n`-complicial isofibrations* (`0 ≤ n ≤ ∞`): the maps between `n`-complicial sets with
the right lifting property against the maps of `J_n`, the fibrations between fibrant objects of
Verity's model structure for `J_n`. Not claimed: the model structure itself.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 548.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §3.3, Examples 3.3.3–3.3.6; Verity,
Weak complicial sets I, arXiv:math/0604414.
Catalogue: ht-def-n-complicial-set. -/
def complicialIsofibration (n : ℕ∞) : MorphismProperty Stratified.{u} := fun X Y p ↦
  X.IsVerityNComplicial n ∧ Y.IsVerityNComplicial n ∧ (complicialJ n).rlp p

end SSet.Stratified
