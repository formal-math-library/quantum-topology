import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

namespace CategoryTheory.Presheaf

open Limits Opposite Simplicial

universe u v w₁ w₂

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- The pairs of a multi-index `α : Fin (m + 1) → I` and a family `g k : W ⟶ U (α k)` whose
composites `g k ≫ f (α k)` agree: the degreewise description of the Čech nerve of `f`.
Catalogue: qt-con-ech-nerve. -/
abbrev CechFamily (f : ∀ i, U i ⟶ V) (W : C) (m : ℕ) : Type v :=
  Σ α : Fin (m + 1) → I, { g : ∀ k, W ⟶ U (α k) // ∀ k l, g k ≫ f (α k) = g l ≫ f (α l) }

/-- Maps from the representable `Y(W)` to `∐ᵢ Y(U i)` are pairs of an index `i` and a map
`W ⟶ U i`. Catalogue: qt-con-ech-nerve. -/
noncomputable def yonedaSigmaHomEquiv (W : C) :
    (yoneda.obj W ⟶ ∐ fun i => yoneda.obj (U i)) ≃ Σ i, (W ⟶ U i) :=
  yonedaEquiv.trans ((sigmaObjIso (fun i => yoneda.obj (U i)) (op W)).toEquiv.trans
    (Types.coproductIso fun i => (yoneda.obj (U i)).obj (op W)).toEquiv)

/-- The map `Y(h) ≫ ι_i : Y(W) ⟶ ∐ⱼ Y(U j)` corresponds to the pair `(i, h)`.
Catalogue: qt-con-ech-nerve. -/
theorem yonedaSigmaHomEquiv_apply_map_ι {W : C} (i : I) (h : W ⟶ U i) :
    yonedaSigmaHomEquiv W (yoneda.map h ≫ Sigma.ι (fun j => yoneda.obj (U j)) i) = ⟨i, h⟩ := by
  simp only [yonedaSigmaHomEquiv, Equiv.trans_apply, Iso.toEquiv_fun, yonedaEquiv_comp,
    yonedaEquiv_yoneda_map]
  have h1 := ConcreteCategory.congr_hom
    (ι_comp_sigmaObjIso_hom (fun i => yoneda.obj (U i)) (op W) i) h
  have h2 := ConcreteCategory.congr_hom
    (Types.coproductIso_ι_comp_hom (fun i => (yoneda.obj (U i)).obj (op W)) i) h
  exact (congrArg (Types.coproductIso fun i => (yoneda.obj (U i)).obj (op W)).hom h1).trans h2

/-- The inverse of `yonedaSigmaHomEquiv` sends `(i, h)` to `Y(h) ≫ ι_i`.
Catalogue: qt-con-ech-nerve. -/
theorem yonedaSigmaHomEquiv_symm_apply {W : C} (s : Σ i, (W ⟶ U i)) :
    (yonedaSigmaHomEquiv W).symm s =
      yoneda.map s.2 ≫ Sigma.ι (fun j => yoneda.obj (U j)) s.1 := by
  rw [Equiv.symm_apply_eq, yonedaSigmaHomEquiv_apply_map_ι]

/-- Composing a map `φ : Y(W) ⟶ ∐ᵢ Y(U i)` with `∐ᵢ Y(U i) ⟶ Y(V)` gives the image under
Yoneda of `g ≫ f i`, where `(i, g)` is the pair of `φ`. Catalogue: qt-con-ech-nerve. -/
theorem comp_cechNerveArrow_hom {W : C} (f : ∀ i, U i ⟶ V)
    (φ : yoneda.obj W ⟶ ∐ fun i => yoneda.obj (U i)) :
    φ ≫ (cechNerveArrow f).hom =
      yoneda.map ((yonedaSigmaHomEquiv W φ).2 ≫ f (yonedaSigmaHomEquiv W φ).1) := by
  obtain ⟨s, rfl⟩ := (yonedaSigmaHomEquiv W).symm.surjective φ
  rw [Equiv.apply_symm_apply, yonedaSigmaHomEquiv_symm_apply]
  simp [cechNerveArrow]

/-- Maps `X ⟶ P ×_B ⋯ ×_B P` into a wide pullback of copies of one arrow `a : P ⟶ B`, indexed
by an inhabited `J`, are the families `ψ j : X ⟶ P` whose composites with `a` all agree.
Catalogue: qt-con-ech-nerve. -/
noncomputable def homWidePullbackEquiv {D : Type w₁} [Category.{w₂} D] {J : Type} {P B : D}
    (X : D) (a : P ⟶ B) (j₀ : J) [HasWidePullback B (fun _ : J => P) fun _ => a] :
    (X ⟶ widePullback B (fun _ : J => P) fun _ => a) ≃
      { ψ : J → (X ⟶ P) // ∀ k l, ψ k ≫ a = ψ l ≫ a } where
  toFun φ := ⟨fun k => φ ≫ WidePullback.π (fun _ : J => a) k, fun k l => by
    simp only [Category.assoc, WidePullback.π_arrow]⟩
  invFun ψ := WidePullback.lift (ψ.1 j₀ ≫ a) ψ.1 fun k => ψ.2 k j₀
  left_inv φ := by
    apply WidePullback.hom_ext
    · intro k
      rw [WidePullback.lift_π]
    · rw [WidePullback.lift_base, Category.assoc, WidePullback.π_arrow]
  right_inv ψ := by
    apply Subtype.ext
    funext k
    exact WidePullback.lift_π (fun _ : J => a) _ _ _ k

/-- Reindexing compatible families along an order map `θ : ⦋n⦌ ⟶ ⦋m⦌`: `(α, g)` goes to
`(α ∘ θ, g ∘ θ)`. Catalogue: qt-con-ech-nerve. -/
def CechFamily.reindex (f : ∀ i, U i ⟶ V) (W : C) {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    CechFamily f W m → CechFamily f W n :=
  fun s => ⟨fun k => s.1 (θ.toOrderHom k), fun k => s.2.1 (θ.toOrderHom k),
    fun _ _ => s.2.2 _ _⟩

/-- Restricting compatible families along `h : W' ⟶ W`: `(α, g)` goes to `(α, h ≫ g)`.
Catalogue: qt-con-ech-nerve. -/
def CechFamily.restrict (f : ∀ i, U i ⟶ V) {W W' : C} (h : W' ⟶ W) (m : ℕ) :
    CechFamily f W m → CechFamily f W' m :=
  fun s => ⟨s.1, fun k => h ≫ s.2.1 k, fun k l => by simp only [Category.assoc, s.2.2 k l]⟩

/-- The degree-`m` simplices of the Čech nerve of `f` at `W` are the pairs of a multi-index
`α : Fin (m + 1) → I` and a family `g k : W ⟶ U (α k)` whose composites `g k ≫ f (α k)`
are all equal. Catalogue: qt-con-ech-nerve. -/
noncomputable def cechNerveDegreeEquiv (f : ∀ i, U i ⟶ V) (W : C) (m : ℕ) :
    ((cechNerve f).obj (op W)) _⦋m⦌ ≃
      Σ α : Fin (m + 1) → I,
        { g : ∀ k, W ⟶ U (α k) // ∀ k l, g k ≫ f (α k) = g l ≫ f (α l) } :=
  (yonedaEquiv (F := (cechNerveArrow f).cechNerve.obj (op ⦋m⦌))).symm.trans <|
    (homWidePullbackEquiv (yoneda.obj W) (cechNerveArrow f).hom (0 : Fin (m + 1))).trans <|
    (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => yonedaSigmaHomEquiv W)
      (q := fun s : Fin (m + 1) → Σ i, (W ⟶ U i) =>
        ∀ k l, (s k).2 ≫ f (s k).1 = (s l).2 ≫ f (s l).1)
      fun ψ => forall₂_congr fun k l => by
        refine (Eq.congr (comp_cechNerveArrow_hom f (ψ k))
          (comp_cechNerveArrow_hom f (ψ l))).trans ?_
        exact yoneda.map_injective.eq_iff).trans
    { toFun := fun s => ⟨fun k => (s.1 k).1, fun k => (s.1 k).2, s.2⟩
      invFun := fun t => ⟨fun k => ⟨t.1 k, t.2.1 k⟩, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two compatible families are equal as soon as their index-and-map pairs agree at every
position. Catalogue: qt-con-ech-nerve. -/
theorem CechFamily.ext_of_pairs {f : ∀ i, U i ⟶ V} {W : C} {m : ℕ} {s t : CechFamily f W m}
    (H : ∀ k, (⟨s.1 k, s.2.1 k⟩ : Σ i, (W ⟶ U i)) = ⟨t.1 k, t.2.1 k⟩) : s = t := by
  obtain ⟨α, g, hg⟩ := s
  obtain ⟨β, g', hg'⟩ := t
  obtain rfl : α = β := funext fun k => congrArg Sigma.fst (H k)
  obtain rfl : g = g' := funext fun k => eq_of_heq (Sigma.mk.inj (H k)).2
  rfl

/-- The `k`-th component of a degree-`m` simplex of the Čech nerve at `W`, as a pair of an
index `i` and a map `W ⟶ U i`. Catalogue: qt-con-ech-nerve. -/
noncomputable def cechNerveDegreePair (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    (x : ((cechNerve f).obj (op W)) _⦋m⦌) (k : Fin (m + 1)) : Σ i, (W ⟶ U i) :=
  yonedaSigmaHomEquiv W
    ((yonedaEquiv (F := (cechNerveArrow f).cechNerve.obj (op ⦋m⦌))).symm x ≫
      WidePullback.π _ k)

/-- The `k`-th index and map of `cechNerveDegreeEquiv f W m x` form the `k`-th component of
`x`. Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreeEquiv_pair (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    (x : ((cechNerve f).obj (op W)) _⦋m⦌) (k : Fin (m + 1)) :
    (⟨(cechNerveDegreeEquiv f W m x).1 k, (cechNerveDegreeEquiv f W m x).2.1 k⟩ :
      Σ i, (W ⟶ U i)) = cechNerveDegreePair f x k :=
  rfl

/-- Precomposing `Y(h)` changes the pair of a map `Y(W) ⟶ ∐ᵢ Y(U i)` from `(i, g)` to
`(i, h ≫ g)`. Catalogue: qt-con-ech-nerve. -/
theorem yonedaSigmaHomEquiv_map_comp {W W' : C} (h : W' ⟶ W)
    (φ : yoneda.obj W ⟶ ∐ fun i => yoneda.obj (U i)) :
    yonedaSigmaHomEquiv W' (yoneda.map h ≫ φ) =
      ⟨(yonedaSigmaHomEquiv W φ).1, h ≫ (yonedaSigmaHomEquiv W φ).2⟩ := by
  obtain ⟨s, rfl⟩ := (yonedaSigmaHomEquiv W).symm.surjective φ
  rw [Equiv.apply_symm_apply, yonedaSigmaHomEquiv_symm_apply, ← Category.assoc,
    ← Functor.map_comp, yonedaSigmaHomEquiv_apply_map_ι]

/-- Restriction along `h : W' ⟶ W` acts on components by precomposition with `h`.
Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreePair_restrict (f : ∀ i, U i ⟶ V) {W W' : C} (h : W' ⟶ W) {m : ℕ}
    (x : ((cechNerve f).obj (op W)) _⦋m⦌) (k : Fin (m + 1)) :
    cechNerveDegreePair f (((cechNerve f).map h.op).app (op ⦋m⦌) x) k =
      ⟨(cechNerveDegreePair f x k).1, h ≫ (cechNerveDegreePair f x k).2⟩ := by
  unfold cechNerveDegreePair
  erw [yonedaEquiv_symm_map h.op x]
  exact (congrArg (yonedaSigmaHomEquiv W') (Category.assoc _ _ _)).trans
    (yonedaSigmaHomEquiv_map_comp h _)

/-- A simplicial operator `θ : ⦋n⦌ ⟶ ⦋m⦌` acts on components by reindexing along `θ`.
Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreePair_reindex (f : ∀ i, U i ⟶ V) {W : C} {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (x : ((cechNerve f).obj (op W)) _⦋m⦌) (k : Fin (n + 1)) :
    cechNerveDegreePair f (((cechNerve f).obj (op W)).map θ.op x) k =
      cechNerveDegreePair f x (θ.toOrderHom k) := by
  unfold cechNerveDegreePair
  erw [← yonedaEquiv_symm_naturality_right W ((cechNerveArrow f).cechNerve.map θ.op) x]
  exact congrArg (yonedaSigmaHomEquiv W) ((Category.assoc _ _ _).trans
    (congrArg (fun g => _ ≫ g) (WidePullback.lift_π _ _ _ _ _)))

/-- Naturality in `W`: restricting a degree-`m` simplex of the Čech nerve along `h : W' ⟶ W`
precomposes its compatible family with `h` and keeps its multi-index.
Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreeEquiv_restrict (f : ∀ i, U i ⟶ V) {W W' : C} (h : W' ⟶ W) (m : ℕ)
    (x : ((cechNerve f).obj (op W)) _⦋m⦌) :
    cechNerveDegreeEquiv f W' m (((cechNerve f).map h.op).app (op ⦋m⦌) x) =
      CechFamily.restrict f h m (cechNerveDegreeEquiv f W m x) :=
  CechFamily.ext_of_pairs fun k => (cechNerveDegreeEquiv_pair f _ k).trans
    ((cechNerveDegreePair_restrict f h x k).trans
      (congrArg (fun p : Σ i, (W ⟶ U i) => (⟨p.1, h ≫ p.2⟩ : Σ i, (W' ⟶ U i)))
        (cechNerveDegreeEquiv_pair f x k).symm))

/-- Naturality in `⦋m⦌`: a simplicial operator `θ : ⦋n⦌ ⟶ ⦋m⦌` sends the simplex with
multi-index `α` and family `g` to the one with multi-index `α ∘ θ` and family `g ∘ θ`.
Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreeEquiv_reindex (f : ∀ i, U i ⟶ V) (W : C) {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (x : ((cechNerve f).obj (op W)) _⦋m⦌) :
    cechNerveDegreeEquiv f W n (((cechNerve f).obj (op W)).map θ.op x) =
      CechFamily.reindex f W θ (cechNerveDegreeEquiv f W m x) :=
  CechFamily.ext_of_pairs fun k => (cechNerveDegreeEquiv_pair f _ k).trans
    ((cechNerveDegreePair_reindex f θ x k).trans
      (cechNerveDegreeEquiv_pair f x (θ.toOrderHom k)).symm)

/-- The face `d_k` deletes the `k`-th index: the multi-index of `d_k x` is `α ∘ succAbove k`.
Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreeEquiv_δ_fst (f : ∀ i, U i ⟶ V) (W : C) {n : ℕ} (k : Fin (n + 2))
    (x : ((cechNerve f).obj (op W)) _⦋n + 1⦌) :
    (cechNerveDegreeEquiv f W n (((cechNerve f).obj (op W)).δ k x)).1 =
      (cechNerveDegreeEquiv f W (n + 1) x).1 ∘ k.succAbove := by
  rw [SimplicialObject.δ, cechNerveDegreeEquiv_reindex]
  rfl

/-- The degeneracy `s_k` duplicates the `k`-th index: the multi-index of `s_k x` is
`α ∘ predAbove k`. Catalogue: qt-con-ech-nerve. -/
theorem cechNerveDegreeEquiv_σ_fst (f : ∀ i, U i ⟶ V) (W : C) {n : ℕ} (k : Fin (n + 1))
    (x : ((cechNerve f).obj (op W)) _⦋n⦌) :
    (cechNerveDegreeEquiv f W (n + 1) (((cechNerve f).obj (op W)).σ k x)).1 =
      (cechNerveDegreeEquiv f W n x).1 ∘ k.predAbove := by
  rw [SimplicialObject.σ, cechNerveDegreeEquiv_reindex]
  rfl

end CategoryTheory.Presheaf
