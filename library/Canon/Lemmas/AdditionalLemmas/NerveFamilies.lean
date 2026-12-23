import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Families of morphisms in the nerve of a category

Let `K` be a simplicial set.  A `K`-family of morphisms `x → y` of `C` is an edge of `Fun(K, C)`
between the constant diagrams at `x` and `y`; up to homotopy these are the maps from `K` to the
mapping space.  In the nerve of a category all mapping spaces are discrete, so a `K`-family is a
morphism for every vertex of `K`, the same one for the two ends of every edge, and a property of
single morphisms that has a unique solution has a unique solution for families.

## Main results

* `AdditionalLemmas.NerveFamilies.edge_ext`: a family of morphisms is determined by its members.
* `AdditionalLemmas.NerveFamilies.existsUnique_family`: unique factorisations of single morphisms are
  unique factorisations of families.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet

namespace AdditionalLemmas.NerveFamilies

/-! ### Simplices of the function complex -/

section Values

variable {K C : SSet.{u}}

/-- The value at the simplex `κ` of `K` of a simplex of `Fun(K, C)`. -/
abbrev val {n m : SimplexCategoryᵒᵖ} (α : ((ihom K).obj C).obj n) (θ : n ⟶ m) (κ : K.obj m) :
    C.obj m :=
  Functor.HomObj.app α m θ κ

/-- Simplices of `C` are the values of simplices of `Fun(K, C)`, compatibly with faces and
degeneracies. -/
theorem map_val {n m m' : SimplexCategoryᵒᵖ} (α : ((ihom K).obj C).obj n) (θ : n ⟶ m)
    (κ : K.obj m) (ψ : m ⟶ m') : C.map ψ (val α θ κ) = val α (θ ≫ ψ) (K.map ψ κ) :=
  (ConcreteCategory.congr_hom (Functor.HomObj.naturality α ψ θ) κ).symm

/-- A simplex of `Fun(K, C)` is determined by its values. -/
theorem val_ext {n : SimplexCategoryᵒᵖ} {α β : ((ihom K).obj C).obj n}
    (h : ∀ m (θ : n ⟶ m) κ, val α θ κ = val β θ κ) : α = β :=
  Functor.functorHom_ext fun m θ => by ext κ; exact h m θ κ

/-- Evaluation of diagrams at the vertex `k` of `K`. -/
def eval (k : K _⦋0⦌) : (ihom K).obj C ⟶ C where
  app n := ↾fun α => val α (𝟙 n) (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op k)
  naturality n n' ψ := by
    ext α
    change val α (ψ ≫ 𝟙 n') _ = C.map ψ (val α (𝟙 n) _)
    rw [map_val, Category.comp_id, Category.id_comp, ← Functor.map_comp_apply]
    rfl

/-- A constant diagram has its value at every vertex. -/
theorem const_eval (k : K _⦋0⦌) : curry (snd K C) ≫ eval k = 𝟙 C := by
  ext n x
  exact Functor.map_id_apply C n x

end Values

/-! ### Families of morphisms of a nerve -/

section Nerve

variable {K : SSet.{u}} {D : Type u} [Category.{u} D]

/-- Two triangles of a nerve with the same short edges are equal. -/
theorem nerve_two_ext {s t : (nerve D) _⦋2⦌} (h₂ : (nerve D).δ 2 s = (nerve D).δ 2 t)
    (h₀ : (nerve D).δ 0 s = (nerve D).δ 0 t) : s = t := by
  have key : ∀ {f g : ⦋1⦌ ⟶ ⦋2⦌}, f = g → (nerve D).map g.op s = (nerve D).map g.op t →
      (nerve D).map f.op s = (nerve D).map f.op t := by
    rintro f _ rfl h
    exact h
  refine (Nerve.strictSegal D).spineInjective (Path.ext' fun i => ?_)
  change (nerve D).map (SimplexCategory.mkOfSucc i).op s =
    (nerve D).map (SimplexCategory.mkOfSucc i).op t
  fin_cases i
  · exact key (by ext j; fin_cases j <;> rfl) h₂
  · exact key (by ext j; fin_cases j <;> rfl) h₀

/-- The values of an edge of `Fun(K, C)` at the ends of the interval are those of its ends. -/
theorem val_const_congr {C : SSet.{u}} {α β : ((ihom K).obj C) _⦋1⦌}
    (h : ∀ i, ((ihom K).obj C).δ i α = ((ihom K).obj C).δ i β) {m : SimplexCategoryᵒᵖ}
    (i : Fin 2) (κ : K.obj m) :
    val α (SimplexCategory.const m.unop ⦋1⦌ i).op κ =
      val β (SimplexCategory.const m.unop ⦋1⦌ i).op κ := by
  have key : ∀ γ : ((ihom K).obj C) _⦋1⦌, val γ (SimplexCategory.const m.unop ⦋1⦌ i).op κ =
      val (((ihom K).obj C).δ i.rev γ) (SimplexCategory.const m.unop ⦋0⦌ 0).op κ := fun γ => by
    change _ = val γ (_ ≫ _) κ
    congr 1
    apply Quiver.Hom.unop_inj
    ext j
    fin_cases i <;> rfl
  rw [key, key, h]

/-- The faces of the triangles that are the values of an edge of `Fun(K, C)`. -/
theorem δ_val {C : SSet.{u}} (α : ((ihom K).obj C) _⦋1⦌) (κ : K _⦋1⦌) (i : Fin 3) (a b : Fin 2)
    {θ ψ : ⦋1⦌ ⟶ ⦋1⦌} (h₁ : SimplexCategory.δ i ≫ SimplexCategory.σ a = θ)
    (h₂ : SimplexCategory.δ i ≫ SimplexCategory.σ b = ψ) :
    C.δ i (val α (SimplexCategory.σ a).op (K.map (SimplexCategory.σ b).op κ)) =
      val α θ.op (K.map ψ.op κ) := by
  subst h₁ h₂
  refine (map_val _ _ _ _).trans ?_
  rw [← Functor.map_comp_apply]
  rfl

/-- The value of an edge of `Fun(K, C)` at the degenerate edge on the vertex `i` of `κ`. -/
theorem val_degenerate {C : SSet.{u}} (α : ((ihom K).obj C) _⦋1⦌) (κ : K _⦋1⦌) (i : Fin 2) :
    val α (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op (K.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ i).op κ) =
      (eval (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op κ)).app _ α := by
  change _ = val α (𝟙 _) (K.map _ (K.map _ κ))
  rw [← Functor.map_comp_apply]
  rfl

/-- An edge of `Fun(K, N D)` is determined by its ends and by its values at the vertices of `K`. -/
theorem edge_ext {α β : ((ihom K).obj (nerve D)) _⦋1⦌}
    (h : ∀ i, ((ihom K).obj (nerve D)).δ i α = ((ihom K).obj (nerve D)).δ i β)
    (hk : ∀ k : K _⦋0⦌, (eval k).app _ α = (eval k).app _ β) : α = β := by
  have hid : ∀ κ : K _⦋1⦌, val α (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op κ = val β (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op κ := by
    intro κ
    have h₁ : ∀ γ : ((ihom K).obj (nerve D)) _⦋1⦌, (nerve D).δ 1
        (val γ (SimplexCategory.σ 0).op (K.map (SimplexCategory.σ 1).op κ)) =
        val γ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op κ := fun γ => by
      refine (δ_val γ κ 1 0 1 (θ := 𝟙 _) (ψ := 𝟙 _) ?_ ?_).trans ?_
      · ext j; fin_cases j <;> rfl
      · ext j; fin_cases j <;> rfl
      · exact congrArg _ (Functor.map_id_apply K _ κ)
    rw [← h₁, ← h₁]
    refine congrArg _ (nerve_two_ext ?_ ?_)
    · have h₂ : ∀ γ : ((ihom K).obj (nerve D)) _⦋1⦌, (nerve D).δ 2
          (val γ (SimplexCategory.σ 0).op (K.map (SimplexCategory.σ 1).op κ)) =
          val γ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op (K.map (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op κ) :=
        fun γ => δ_val γ κ 2 0 1 (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
      rw [h₂, h₂]
      exact val_const_congr h 0 _
    · have h₀ : ∀ γ : ((ihom K).obj (nerve D)) _⦋1⦌, (nerve D).δ 0
          (val γ (SimplexCategory.σ 0).op (K.map (SimplexCategory.σ 1).op κ)) =
          val γ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op (K.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op κ) :=
        fun γ => δ_val γ κ 0 0 1 (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
      rw [h₀, h₀, val_degenerate, val_degenerate, hk]
  have hone : ∀ (θ : ⦋1⦌ ⟶ ⦋1⦌) (κ : K _⦋1⦌), val α θ.op κ = val β θ.op κ := by
    intro θ κ
    have h01 : θ.toOrderHom 0 ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (Fin.zero_le 1)
    have hcases : θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨ θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 ∨
        θ = 𝟙 _ := by
      have hext : ∀ ψ : ⦋1⦌ ⟶ ⦋1⦌, θ.toOrderHom 0 = ψ.toOrderHom 0 →
          θ.toOrderHom 1 = ψ.toOrderHom 1 → θ = ψ := fun ψ h₀ h₁ => by
        ext j
        fin_cases j
        exacts [congrArg Fin.val h₀, congrArg Fin.val h₁]
      obtain hx | hx : θ.toOrderHom 0 = (0 : Fin 2) ∨ θ.toOrderHom 0 = (1 : Fin 2) :=
        Fin.exists_fin_two.1 ⟨_, rfl⟩
      · obtain hy | hy : θ.toOrderHom 1 = (0 : Fin 2) ∨ θ.toOrderHom 1 = (1 : Fin 2) :=
          Fin.exists_fin_two.1 ⟨_, rfl⟩
        exacts [Or.inl (hext _ hx hy), Or.inr (Or.inr (hext _ hx hy))]
      · refine Or.inr (Or.inl (hext _ hx (le_antisymm (Fin.le_last _) ?_)))
        exact hx.symm.le.trans h01
    obtain rfl | rfl | rfl := hcases
    exacts [val_const_congr h _ κ, val_const_congr h _ κ, hid κ]
  refine val_ext fun m θ κ => ?_
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ m => ?_
  obtain ⟨θ, rfl⟩ : ∃ φ : ⦋m⦌ ⟶ ⦋1⦌, θ = φ.op := ⟨θ.unop, rfl⟩
  cases m with
  | zero =>
    rw [SimplexCategory.eq_const_of_zero θ]
    exact val_const_congr h _ κ
  | succ m =>
    refine (Nerve.strictSegal D).spineInjective (Path.ext' fun i => ?_)
    change (nerve D).map (SimplexCategory.mkOfSucc i).op _ =
      (nerve D).map (SimplexCategory.mkOfSucc i).op _
    rw [map_val, map_val]
    exact hone _ _

/-- In a triangle of a nerve whose first edge is degenerate the other two edges are equal. -/
theorem δ_one_eq_of_first {T : (nerve D) _⦋2⦌} {b : (nerve D) _⦋1⦌}
    (h₂ : (nerve D).δ 2 T = (nerve D).σ 0 ((nerve D).δ 1 b)) (h₀ : (nerve D).δ 0 T = b) :
    (nerve D).δ 1 T = b := by
  have hT : T = (nerve D).σ 0 b := nerve_two_ext
    (h₂.trans (SSet.δ_comp_σ_of_gt_apply (S := nerve D) (i := 1) (j := 0) (by decide) b).symm)
    (h₀.trans (SSet.δ_comp_σ_self_apply (S := nerve D) 0 b).symm)
  rw [hT]
  exact SSet.δ_comp_σ_succ_apply (S := nerve D) 0 b

/-- In a triangle of a nerve whose last edge is degenerate the other two edges are equal. -/
theorem δ_one_eq_of_last {T : (nerve D) _⦋2⦌} {a : (nerve D) _⦋1⦌}
    (h₂ : (nerve D).δ 2 T = a) (h₀ : (nerve D).δ 0 T = (nerve D).σ 0 ((nerve D).δ 0 a)) :
    (nerve D).δ 1 T = a := by
  have hT : T = (nerve D).σ 1 a := nerve_two_ext
    (h₂.trans (SSet.δ_comp_σ_succ_apply (S := nerve D) 1 a).symm)
    (h₀.trans (SSet.δ_comp_σ_of_le_apply (S := nerve D) (i := 0) (j := 0) (by decide) a).symm)
  rw [hT]
  exact SSet.δ_comp_σ_self_apply (S := nerve D) 1 a

/-- The value at a vertex of an edge of `Fun(K, C)` whose end `i` is constant. -/
theorem δ_eval {C : SSet.{u}} {α : ((ihom K).obj C) _⦋1⦌} {x : C _⦋0⦌} {i : Fin 2}
    (hx : ((ihom K).obj C).δ i α = (curry (snd K C)).app _ x) (k : K _⦋0⦌) :
    C.δ i ((eval k).app _ α) = x := by
  refine (SSet.δ_naturality_apply (eval k) i α).symm.trans ?_
  rw [hx]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (const_eval k) (op ⦋0⦌)) x

/-- The value at the end `i` of the interval of an edge of `Fun(K, C)` whose end there is
constant. -/
theorem val_const_eq {C : SSet.{u}} {α : ((ihom K).obj C) _⦋1⦌} {x : C _⦋0⦌} {i : Fin 2}
    (hx : ((ihom K).obj C).δ i.rev α = (curry (snd K C)).app _ x) (κ : K _⦋1⦌) :
    val α (SimplexCategory.const ⦋1⦌ ⦋1⦌ i).op κ = C.σ 0 x := by
  have h : val α (SimplexCategory.const ⦋1⦌ ⦋1⦌ i).op κ =
      val (((ihom K).obj C).δ i.rev α) (SimplexCategory.σ 0).op κ := by
    change _ = val α (_ ≫ _) κ
    congr 1
    apply Quiver.Hom.unop_inj
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, hx]
  rfl

/-- A family of morphisms has equal values at the two ends of an edge of `K`. -/
theorem eval_const_eq {α : ((ihom K).obj (nerve D)) _⦋1⦌} {x y : (nerve D) _⦋0⦌}
    (hx : ((ihom K).obj (nerve D)).δ 1 α = (curry (snd K (nerve D))).app _ x)
    (hy : ((ihom K).obj (nerve D)).δ 0 α = (curry (snd K (nerve D))).app _ y) (κ : K _⦋1⦌) :
    (eval (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op κ)).app _ α =
      (eval (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op κ)).app _ α := by
  have h₁ := δ_one_eq_of_first
    (T := val α (SimplexCategory.σ 0).op (K.map (SimplexCategory.σ 1).op κ))
    (b := (eval (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op κ)).app _ α)
    ((δ_val α κ 2 0 1 (θ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (ψ := 𝟙 _)
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)).trans
        ((val_const_eq (i := 0) hx _).trans (congrArg ((nerve D).σ 0) (δ_eval hx _).symm)))
    ((δ_val α κ 0 0 1 (θ := 𝟙 _) (ψ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)).trans (val_degenerate α κ 1))
  have h₂ := δ_one_eq_of_last
    (T := val α (SimplexCategory.σ 1).op (K.map (SimplexCategory.σ 0).op κ))
    (a := (eval (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op κ)).app _ α)
    ((δ_val α κ 2 1 0 (θ := 𝟙 _) (ψ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)).trans (val_degenerate α κ 0))
    ((δ_val α κ 0 1 0 (θ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (ψ := 𝟙 _)
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)).trans
        ((val_const_eq (i := 1) hy _).trans (congrArg ((nerve D).σ 0) (δ_eval hy _).symm)))
  refine h₂.symm.trans (Eq.trans ?_ h₁)
  exact (δ_val α κ 1 1 0 (θ := 𝟙 _) (ψ := 𝟙 _) (by ext j; fin_cases j <;> rfl)
    (by ext j; fin_cases j <;> rfl)).trans
      (δ_val α κ 1 0 1 (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)).symm

end Nerve

/-! ### Families with given members -/

section Family

variable {K C : SSet.{u}} {x y : C _⦋0⦌} (c : K _⦋0⦌ → Edge x y)
  (hc : ∀ κ : K _⦋1⦌, c (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op κ) =
    c (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op κ))

include hc in
/-- A function that agrees on the ends of every edge agrees on the vertices of every simplex. -/
theorem eq_of_simplex {m : SimplexCategory} (κ : K.obj (op m)) (j : Fin (m.len + 1)) :
    c (K.map (SimplexCategory.const ⦋0⦌ m j).op κ) =
      c (K.map (SimplexCategory.const ⦋0⦌ m 0).op κ) := by
  have h := hc (K.map (SimplexCategory.mkOfLe (0 : Fin (m.len + 1)) j (Fin.zero_le j)).op κ)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at h
  exact h.symm

/-- The family of morphisms `x → y` whose member at the vertex `k` is `c k`. -/
noncomputable def family : Edge ((curry (snd K C)).app _ x) ((curry (snd K C)).app _ y) :=
  Edge.mk (Functor.HomObj.mk
    (fun m θ => ↾fun κ => C.map θ (c (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op κ)).edge)
    (fun {m m'} ψ θ => by
      ext κ
      change C.map (θ ≫ ψ) (c (K.map _ (K.map ψ κ))).edge = C.map ψ (C.map θ _)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      exact congrArg (fun e : Edge x y => C.map (θ ≫ ψ) e.edge)
        (eq_of_simplex c hc (m := m.unop) κ (ψ.unop.toOrderHom 0))))
    (val_ext fun _ θ _ => (Functor.map_comp_apply C _ θ _).trans (congrArg (C.map θ) (c _).src_eq))
    (val_ext fun _ θ _ => (Functor.map_comp_apply C _ θ _).trans (congrArg (C.map θ) (c _).tgt_eq))

/-- The members of `family c` are the morphisms `c k`. -/
theorem eval_family (k : K _⦋0⦌) : (eval k).app _ (family c hc).edge = (c k).edge := by
  refine (Functor.map_id_apply C _ _).trans (congrArg (fun k => (c k).edge) ?_)
  refine (Functor.map_comp_apply K _ _ k).symm.trans ?_
  exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => K.map f.op k) (Subsingleton.elim _ (𝟙 _))).trans
    (Functor.map_id_apply K _ k)

end Family

/-! ### Unique factorisations -/

section Homotopy

open Truncated

/-- The class of an edge in the homotopy category. -/
abbrev cls {E : SSet.{u}} {x y : E _⦋0⦌} (e : SSet.Edge x y) :
    HomotopyCategory.mk (V := (truncation 2).obj E) x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk e.toTruncated

/-- Composable edges of a quasicategory have a composite. -/
theorem exists_composite {E : SSet.{u}} [Quasicategory E] {x y z : E _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge y z) : ∃ e'' : SSet.Edge x z, cls e ≫ cls e' = cls e'' := by
  have key : ∀ {n : ℕ} (i : Fin (n + 2)) (t : E _⦋n + 1⦌),
      stdSimplex.δ i ≫ yonedaEquiv.symm t = yonedaEquiv.symm (E.δ i t) := fun i t =>
    yonedaEquiv.injective (by simp only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply])
  obtain ⟨T, hT⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc (yonedaEquiv.symm e.edge) (yonedaEquiv.symm e'.edge)
      ((key 0 _).trans ((congrArg _ (e.tgt_eq.trans e'.src_eq.symm)).trans (key 1 _).symm)))
  obtain ⟨T, rfl⟩ := yonedaEquiv.symm.surjective T
  have h₂ : E.δ 2 T = e.edge := yonedaEquiv.symm.injective <| (key 2 T).symm.trans <| by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hT, IsPushout.inl_desc]
  have h₀ : E.δ 0 T = e'.edge := yonedaEquiv.symm.injective <| (key 0 T).symm.trans <| by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hT, IsPushout.inr_desc]
  exact ⟨SSet.Edge.mk (E.δ 1 T)
    ((SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm.trans
      ((congrArg (E.δ 1) h₂).trans e.src_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl T).trans
      ((congrArg (E.δ 0) h₀).trans e'.tgt_eq)),
    HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk T h₂ h₀ rfl).toTruncated⟩

/-- In a quasicategory every morphism of the homotopy category is the class of an edge. -/
theorem cls_surjective {E : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (m : HomotopyCategory.mk (V := (truncation 2).obj E) x ⟶ HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y, cls e = m := by
  let W : MorphismProperty ((truncation 2).obj E).HomotopyCategory := fun a b f =>
    ∃ e : Truncated.Edge (X := (truncation 2).obj E) a.as.as b.as.as, HomotopyCategory.homMk e = f
  have : W.IsMultiplicative :=
    { id_mem := fun a => ⟨Truncated.Edge.id _, HomotopyCategory.homMk_id _⟩
      comp_mem := fun {a b c} f g ⟨e, he⟩ ⟨e', he'⟩ => by
        subst he he'
        obtain ⟨e'', h⟩ := exists_composite (SSet.Edge.ofTruncated e) (SSet.Edge.ofTruncated e')
        exact ⟨e''.toTruncated, h.symm⟩ }
  exact ((HomotopyCategory.morphismProperty_eq_top fun e => ⟨e, rfl⟩).symm.le m trivial : W m)

variable {K : SSet.{u}} {D : Type u} [Category.{u} D]

/-- Edges of a nerve with the same class are equal. -/
theorem cls_injective {x y : (nerve D) _⦋0⦌} {e e' : SSet.Edge x y} (h : cls e = cls e') :
    e = e' := by
  have h' := congrArg (HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve D)))).map h
  exact nerve.homEquiv.injective ((HomotopyCategory.descOfTruncation_map_homMk _ _).symm.trans
    (h'.trans (HomotopyCategory.descOfTruncation_map_homMk _ _)))

/-- Morphisms of the homotopy category of `Fun(K, N D)` are determined by their values at the
vertices of `K`. -/
theorem ho_ext {α β : ((ihom K).obj (nerve D)) _⦋0⦌}
    {φ ψ : HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj (nerve D))) α ⟶
      HomotopyCategory.mk β}
    (h : ∀ k : K _⦋0⦌, (hoFunctor.map (eval k)).toFunctor.map φ =
      (hoFunctor.map (eval k)).toFunctor.map ψ) : φ = ψ := by
  obtain ⟨e, rfl⟩ := cls_surjective φ
  obtain ⟨e', rfl⟩ := cls_surjective ψ
  refine congrArg cls (SSet.Edge.ext (edge_ext (fun i => ?_) fun k => ?_))
  · fin_cases i
    exacts [e.tgt_eq.trans e'.tgt_eq.symm, e.src_eq.trans e'.src_eq.symm]
  · exact congrArg SSet.Edge.edge (cls_injective (h k))

/-- A commutative square of classes stays one when its edges are replaced by equal edges. -/
theorem square_congr {E : SSet.{u}} {s p a b s' p' a' b' : E _⦋0⦌} {g : SSet.Edge s p}
    {u : SSet.Edge p b} {w : SSet.Edge s a} {f : SSet.Edge a b} (g' : SSet.Edge s' p')
    (u' : SSet.Edge p' b') (w' : SSet.Edge s' a') (f' : SSet.Edge a' b') (hg : g.edge = g'.edge)
    (hu : u.edge = u'.edge) (hw : w.edge = w'.edge) (hf : f.edge = f'.edge)
    (h : cls g ≫ cls u = cls w ≫ cls f) : cls g' ≫ cls u' = cls w' ≫ cls f' := by
  obtain rfl : s = s' := g.src_eq.symm.trans ((congrArg (E.δ 1) hg).trans g'.src_eq)
  obtain rfl : p = p' := g.tgt_eq.symm.trans ((congrArg (E.δ 0) hg).trans g'.tgt_eq)
  obtain rfl : a = a' := w.tgt_eq.symm.trans ((congrArg (E.δ 0) hw).trans w'.tgt_eq)
  obtain rfl : b = b' := u.tgt_eq.symm.trans ((congrArg (E.δ 0) hu).trans u'.tgt_eq)
  obtain rfl := SSet.Edge.ext hg
  obtain rfl := SSet.Edge.ext hu
  obtain rfl := SSet.Edge.ext hw
  obtain rfl := SSet.Edge.ext hf
  exact h

/-- A commutative triangle of classes stays one when its edges are replaced by equal edges. -/
theorem triangle_congr {E : SSet.{u}} {s p m s' p' m' : E _⦋0⦌} {g : SSet.Edge s p}
    {v : SSet.Edge p m} {z : SSet.Edge s m} (g' : SSet.Edge s' p') (v' : SSet.Edge p' m')
    (z' : SSet.Edge s' m') (hg : g.edge = g'.edge) (hv : v.edge = v'.edge) (hz : z.edge = z'.edge)
    (h : cls g ≫ cls v = cls z) : cls g' ≫ cls v' = cls z' := by
  obtain rfl : s = s' := g.src_eq.symm.trans ((congrArg (E.δ 1) hg).trans g'.src_eq)
  obtain rfl : p = p' := g.tgt_eq.symm.trans ((congrArg (E.δ 0) hg).trans g'.tgt_eq)
  obtain rfl : m = m' := z.tgt_eq.symm.trans ((congrArg (E.δ 0) hz).trans z'.tgt_eq)
  obtain rfl := SSet.Edge.ext hg
  obtain rfl := SSet.Edge.ext hv
  obtain rfl := SSet.Edge.ext hz
  exact h

/-- The member at the vertex `k` of a family of morphisms. -/
noncomputable def member {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : SSet.Edge ((curry (snd K C)).app _ x) ((curry (snd K C)).app _ y)) (k : K _⦋0⦌) :
    SSet.Edge x y :=
  SSet.Edge.mk ((eval k).app _ e.edge) (δ_eval e.src_eq k) (δ_eval e.tgt_eq k)

/-- The members of a constant family. -/
theorem eval_map_const {C : SSet.{u}} {x y : C _⦋0⦌} (e : SSet.Edge x y) (k : K _⦋0⦌) :
    (eval k).app _ (e.map (curry (snd K C))).edge = e.edge :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (const_eval k) (op ⦋1⦌)) e.edge

/-- Let `b ← p → m` and `a ← s → m` be morphisms of a category, and `p → N`.  If every member of a
family of morphisms `h : s → N` comes from exactly one morphism `f : a → b`, through some
`s → p` that makes the diagram commute, then the family comes from exactly one family `f`. -/
theorem existsUnique_family {s a b p m N : (nerve D) _⦋0⦌} (u : SSet.Edge p b)
    (v : SSet.Edge p m) (ev : SSet.Edge p N) (w : SSet.Edge s a) (z : SSet.Edge s m)
    (h : SSet.Edge ((curry (snd K (nerve D))).app _ s) ((curry (snd K (nerve D))).app _ N))
    (H : ∀ k : K _⦋0⦌, ∃! f : HomotopyCategory.mk (V := (truncation 2).obj (nerve D)) a ⟶
        HomotopyCategory.mk b,
      ∃ g : HomotopyCategory.mk (V := (truncation 2).obj (nerve D)) s ⟶ HomotopyCategory.mk p,
        g ≫ cls u = cls w ≫ f ∧ g ≫ cls v = cls z ∧ g ≫ cls ev = cls (member h k)) :
    ∃! f : HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj (nerve D)))
        ((curry (snd K (nerve D))).app _ a) ⟶
          HomotopyCategory.mk ((curry (snd K (nerve D))).app _ b),
      ∃ g : HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj (nerve D)))
          ((curry (snd K (nerve D))).app _ s) ⟶
            HomotopyCategory.mk ((curry (snd K (nerve D))).app _ p),
        g ≫ cls (u.map (curry (snd K (nerve D)))) = cls (w.map (curry (snd K (nerve D)))) ≫ f ∧
          g ≫ cls (v.map (curry (snd K (nerve D)))) = cls (z.map (curry (snd K (nerve D)))) ∧
          g ≫ cls (ev.map (curry (snd K (nerve D)))) = cls h := by
  have H' : ∀ t : {h' : SSet.Edge s N // ∃ k, h' = member h k}, ∃ (f : SSet.Edge a b)
      (g : SSet.Edge s p), cls g ≫ cls u = cls w ≫ cls f ∧ cls g ≫ cls v = cls z ∧
        cls g ≫ cls ev = cls t.1 := by
    rintro ⟨_, k, rfl⟩
    obtain ⟨f, ⟨g, hg⟩, -⟩ := H k
    obtain ⟨f, rfl⟩ := cls_surjective f
    obtain ⟨g, rfl⟩ := cls_surjective g
    exact ⟨f, g, hg⟩
  choose F G hG using H'
  have hm : ∀ κ : K _⦋1⦌, member h (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op κ) =
      member h (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op κ) := fun κ =>
    SSet.Edge.ext (eval_const_eq h.src_eq h.tgt_eq κ)
  let f := family (fun k => F ⟨member h k, k, rfl⟩) fun κ => congrArg F (Subtype.ext (hm κ))
  let g := family (fun k => G ⟨member h k, k, rfl⟩) fun κ => congrArg G (Subtype.ext (hm κ))
  have hf : ∀ k, (eval k).app _ f.edge = (F ⟨member h k, k, rfl⟩).edge := eval_family _ _
  have hg : ∀ k, (eval k).app _ g.edge = (G ⟨member h k, k, rfl⟩).edge := eval_family _ _
  refine ⟨cls f, ⟨cls g, ho_ext fun k => ?_, ho_ext fun k => ?_, ho_ext fun k => ?_⟩, ?_⟩
  · refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (Functor.map_comp _ _ _).symm)
    exact square_congr (g.map (eval k)) ((u.map _).map (eval k)) ((w.map _).map (eval k))
      (f.map (eval k)) (hg k).symm (eval_map_const u k).symm (eval_map_const w k).symm
      (hf k).symm (hG _).1
  · refine (Functor.map_comp _ _ _).trans ?_
    exact triangle_congr (g.map (eval k)) ((v.map _).map (eval k)) ((z.map _).map (eval k))
      (hg k).symm (eval_map_const v k).symm (eval_map_const z k).symm (hG _).2.1
  · refine (Functor.map_comp _ _ _).trans ?_
    exact triangle_congr (g.map (eval k)) ((ev.map _).map (eval k)) (h.map (eval k))
      (hg k).symm (eval_map_const ev k).symm rfl (hG _).2.2
  · rintro f' ⟨g', h₁, h₂, h₃⟩
    obtain ⟨f', rfl⟩ := cls_surjective f'
    obtain ⟨g', rfl⟩ := cls_surjective g'
    refine congrArg cls (SSet.Edge.ext (edge_ext (fun i => ?_) fun k => ?_))
    · fin_cases i
      exacts [f'.tgt_eq.trans f.tgt_eq.symm, f'.src_eq.trans f.src_eq.symm]
    · have k₁ := (Functor.map_comp (hoFunctor.map (eval k)).toFunctor _ _).symm.trans
        ((congrArg (hoFunctor.map (eval k)).toFunctor.map h₁).trans (Functor.map_comp _ _ _))
      have k₂ := (Functor.map_comp (hoFunctor.map (eval k)).toFunctor _ _).symm.trans
        (congrArg (hoFunctor.map (eval k)).toFunctor.map h₂)
      have k₃ := (Functor.map_comp (hoFunctor.map (eval k)).toFunctor _ _).symm.trans
        (congrArg (hoFunctor.map (eval k)).toFunctor.map h₃)
      have e₁ : cls (member f' k) = cls (F ⟨member h k, k, rfl⟩) :=
        (H k).unique ⟨cls (member g' k),
          square_congr (member g' k) u w (member f' k) rfl (eval_map_const u k)
            (eval_map_const w k) rfl k₁,
          triangle_congr (member g' k) v z rfl (eval_map_const v k)
            (eval_map_const z k) k₂,
          triangle_congr (member g' k) ev (member h k) rfl (eval_map_const ev k) rfl k₃⟩
          ⟨_, hG ⟨member h k, k, rfl⟩⟩
      exact (congrArg SSet.Edge.edge (cls_injective e₁)).trans (hf k).symm

end Homotopy

end AdditionalLemmas.NerveFamilies
