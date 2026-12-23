import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement.Prism
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# A diagram is a deformation retract of its diagram of prism families

A simplex `x` of `F j` gives the prism family whose map on an arrow `j ⟶ j₀` and a chain
`j₀ ⟶ ⋯ ⟶ jₖ` is constant at the image of `x` in `F jₖ`. At every object this is the inclusion of a
deformation retract: the retraction takes the value of a family on the chain with the one vertex
`j`, and the deformation puts `j` in front of every chain.

## Main results

* `ComparisonTheorems.InjectiveReplacement.isWeakEquivalence_unit_app`: the map from a diagram to its
  diagram of prism families is a weak homotopy equivalence at every object.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

noncomputable section

namespace ComparisonTheorems.InjectiveReplacement

/-- A shape with one more vertex in front. -/
abbrev cone (K : SimplexCategory) : SimplexCategory := ⦋K.len + 1⦌

/-- The face of a cone without the vertex in front. -/
def coneSucc (K : SimplexCategory) : K ⟶ cone K :=
  SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩

/-- The vertex in front of a cone. -/
def coneVertex (K : SimplexCategory) : ⦋0⦌ ⟶ cone K :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The cone on an operator. -/
def coneMap {K' K : SimplexCategory} (θ : K' ⟶ K) : cone K' ⟶ cone K :=
  SimplexCategory.Hom.mk ⟨fun x => match x with
    | ⟨0, _⟩ => 0
    | ⟨x + 1, h⟩ => (θ.toOrderHom ⟨x, Nat.lt_of_succ_lt_succ h⟩).succ, by
      rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩ h
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd h (by simp)
      · exact Fin.succ_le_succ_iff.2 (θ.toOrderHom.monotone (Nat.le_of_succ_le_succ h))⟩

/-- The operator into a cone that is `σ` where `t` is one, and the vertex in front where `t` is
zero. -/
def coneLift {K L : SimplexCategory} (t : L ⟶ ⦋1⦌) (σ : L ⟶ K) : L ⟶ cone K :=
  SimplexCategory.Hom.mk ⟨fun x => if t.toOrderHom x = 0 then 0 else (σ.toOrderHom x).succ, by
    intro x y h
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · refine absurd ?_ h₁
      exact Fin.le_zero_iff.1 ((t.toOrderHom.monotone h).trans h₂.le)
    · exact Fin.succ_le_succ_iff.2 (σ.toOrderHom.monotone h)⟩

/-- Operators into a cone are natural in the operator on its base. -/
theorem coneLift_coneMap {K K' L : SimplexCategory} (t : L ⟶ ⦋1⦌) (τ : L ⟶ K') (θ : K' ⟶ K) :
    coneLift t τ ≫ coneMap θ = coneLift t (τ ≫ θ) := by
  ext x : 3
  change (coneMap θ).toOrderHom (if t.toOrderHom x = 0 then 0 else (τ.toOrderHom x).succ) =
    if t.toOrderHom x = 0 then 0 else (θ.toOrderHom (τ.toOrderHom x)).succ
  split_ifs
  · rfl
  · rfl

instance {K K' : SimplexCategory} (θ : K' ⟶ K) [Mono θ] : Mono (coneMap θ) := by
  have h := SimplexCategory.mono_iff_injective.1 (inferInstance : Mono θ)
  refine SimplexCategory.mono_iff_injective.2 ?_
  rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩ hxy
  · rfl
  · exact absurd hxy.symm (Fin.succ_ne_zero _)
  · exact absurd hxy (Fin.succ_ne_zero _)
  · exact congrArg Fin.succ (h (Fin.succ_injective _ hxy))

instance (K : SimplexCategory) : Mono (coneSucc K) :=
  SimplexCategory.mono_iff_injective.2 (Fin.succ_injective _)

instance (K : SimplexCategory) : Mono (coneVertex K) :=
  SimplexCategory.mono_iff_injective.2 fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _

variable {J : Type u} [SmallCategory J] {A F : J ⥤ SSet.{u}}

/-- The arrow from the object in front of a chain to an object of the chain. -/
theorem precomp_map_succ {n : ℕ} (c : ComposableArrows J n) {j : J} (f : j ⟶ c.left)
    (x : Fin (n + 1)) : (c.precomp f).map (homOfLE (Fin.zero_le x.succ)) =
      f ≫ c.map (homOfLE (Fin.zero_le x)) := by
  obtain ⟨_ | x, hx⟩ := x
  · exact ((congrArg (f ≫ ·) (c.map_id _)).trans (Category.comp_id f)).symm
  · rfl

/-- The restriction of a chain with an object in front along the cone on an operator. -/
theorem restrict_coneMap {K K' : SimplexCategory} (θ : K' ⟶ K) (c : ComposableArrows J K.len)
    {j : J} (f : j ⟶ c.left) :
    restrict (coneMap θ) (c.precomp f) = (restrict θ c).precomp (f ≫ leftMap θ c) := by
  refine ComposableArrows.ext_succ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact precomp_map_succ c f (θ.toOrderHom 0)

/-- The restriction of a chain with an object in front to this object. -/
theorem restrict_coneVertex {K : SimplexCategory} (c : ComposableArrows J K.len)
    {j : J} (f : j ⟶ c.left) : restrict (coneVertex K) (c.precomp f) = ComposableArrows.mk₀ j :=
  ComposableArrows.ext₀ rfl

/-- The values of a prism family on equal chains, moved to one object. -/
theorem Prism.map_val_congr {j : J} {N K L : SimplexCategory} (φ : Prism (free j N) F)
    {c c' : ComposableArrows J K.len} (h : c = c') (σ : L ⟶ K) {k : J} {r : c.right ⟶ k}
    {r' : c'.right ⟶ k} (hr : HEq r r') {f : j ⟶ c.left} {f' : j ⟶ c'.left} (hf : HEq f f')
    (ν : L ⟶ N) :
    (F.map r).app (op L) (φ.val K c L σ (free.mk f ν)) =
      (F.map r').app (op L) (φ.val K c' L σ (free.mk f' ν)) := by
  subst h
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hf
  rfl

/-- The prism family whose map on an arrow `f : j ⟶ j₀` and a chain `j₀ ⟶ ⋯ ⟶ jₖ` is the map of
the family `φ` on the chain `j ⟶ j₀ ⟶ ⋯ ⟶ jₖ`, read on the simplices that are at `j` where `t` is
zero. -/
def shift {j : J} {N : SimplexCategory} (t : N ⟶ ⦋1⦌) (φ : Prism (free j N) F) :
    Prism (free j N) F where
  val K c L σ x := φ.val (cone K) (c.precomp x.1) L (coneLift (x.2 ≫ t) σ) (free.mk (𝟙 j) x.2)
  map_val {K L L'} c ρ σ x :=
    φ.map_val (c.precomp x.1) ρ (coneLift (x.2 ≫ t) σ) (free.mk (𝟙 j) x.2)
  restrict_val {K K' L} θ _ c τ x := by
    rw [← coneLift_coneMap]
    refine (φ.restrict_val (coneMap θ) (c.precomp x.1) (coneLift (x.2 ≫ t) τ)
      (free.mk (𝟙 j) x.2)).trans ?_
    exact φ.map_val_congr (restrict_coneMap θ c x.1) _ HEq.rfl
      (heq_of_eq (Category.comp_id (𝟙 j))) _

variable (F) in
/-- The prism family from a diagram to itself that is constant on every prism. -/
def constPrism : Prism F F where
  val K c L _ a := (F.map c.hom).app (op L) a
  map_val c ρ σ a := (NatTrans.naturality_apply (F.map c.hom) ρ.op a).symm
  restrict_val {K K' L} θ _ c τ a := by
    have h : F.map c.hom =
        F.map (leftMap θ c) ≫ F.map (restrict θ c).hom ≫ F.map (rightMap θ c) := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map ((c.map_comp _ _).trans (congrArg _ (c.map_comp _ _)))
    rw [h]
    rfl

variable (F) in
/-- The map from a diagram to its diagram of prism families, with constant prisms as values. -/
def unit : F ⟶ replacement F := (constPrism F).transpose

/-- The value of a prism family on the chain with one vertex. -/
def eval (j : J) : (replacement F).obj j ⟶ F.obj j where
  app N := ↾fun φ => (Prism.ofSimplex φ).val ⦋0⦌ (ComposableArrows.mk₀ j) N.unop
    (SimplexCategory.const N.unop ⦋0⦌ 0) (free.mk (𝟙 j) (𝟙 N.unop))
  naturality N N' ν := ConcreteCategory.hom_ext _ _ fun φ => by
    refine Eq.trans ?_ ((Prism.ofSimplex φ).map_val (ComposableArrows.mk₀ j) ν.unop _ _).symm
    exact congrArg (Prism.val _ _ _ _ _) (congrArg₂ Prod.mk (Category.comp_id _)
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The value on the chain with one vertex is a retraction of the constant families. -/
theorem unit_eval (j : J) : (unit F).app j ≫ eval j = 𝟙 (F.obj j) :=
  SSet.hom_ext fun N => ConcreteCategory.hom_ext _ _ fun x => by
    change (F.map (𝟙 j)).app N ((F.map (𝟙 j)).app N ((F.obj j).map (𝟙 N) x)) = x
    simp

/-- The deformation of prism families into constant ones. -/
def contraction (j : J) : (replacement F).obj j ⊗ (Δ[1] : SSet.{u}) ⟶ (replacement F).obj j where
  app N := ↾fun x => shift (SSet.stdSimplex.objEquiv x.2) x.1
  naturality N N' ν := ConcreteCategory.hom_ext _ _ fun x => by
    refine Prism.ext (A := free j N'.unop) fun K c L σ y => ?_
    let t := SSet.stdSimplex.objEquiv x.2
    refine Eq.trans ?_ (congrArg (fun f => (shift t x.1).val K c L σ
      (free.mk f (y.2 ≫ ν.unop))) (Category.id_comp y.1)).symm
    exact congrArg (fun f => (Prism.ofSimplex x.1).val (cone K) (c.precomp y.1) L
      (coneLift ((y.2 ≫ ν.unop) ≫ t) σ) (free.mk f (y.2 ≫ ν.unop))) (Category.comp_id (𝟙 j))

/-- The deformation ends at the identity. -/
theorem contraction_one (j : J) : SSet.ι₁ ≫ contraction (F := F) j = 𝟙 _ :=
  SSet.hom_ext fun N => ConcreteCategory.hom_ext _ _ fun φ => by
    refine Prism.ext (A := free j N.unop) fun K c L σ x => ?_
    refine ((Prism.ofSimplex φ).restrict_val (coneSucc K) (c.precomp x.1) σ
      (free.mk (𝟙 j) x.2)).trans ?_
    have hr : F.map (rightMap (coneSucc K) (c.precomp x.1)) = 𝟙 _ :=
      (congrArg F.map (c.map_id _)).trans (F.map_id _)
    rw [hr]
    exact congrArg (fun f => (Prism.ofSimplex φ).val K c L σ (free.mk f x.2))
      (Category.id_comp x.1)

/-- The deformation begins at constant families. -/
theorem contraction_zero (j : J) : SSet.ι₀ ≫ contraction (F := F) j = eval j ≫ (unit F).app j :=
  SSet.hom_ext fun N => ConcreteCategory.hom_ext _ _ fun φ => by
    refine Prism.ext (A := free j N.unop) fun K c L σ x => ?_
    obtain ⟨f, ν⟩ : (j ⟶ c.left) × (L ⟶ N.unop) := x
    refine ((Prism.ofSimplex φ).restrict_val (coneVertex K) (c.precomp f)
      (SimplexCategory.const L ⦋0⦌ 0) (free.mk (𝟙 j) ν)).trans ?_
    have hr : (rightMap (coneVertex K) (c.precomp f) : j ⟶ c.right) = f ≫ c.hom :=
      precomp_map_succ c f (Fin.last _)
    refine ((Prism.ofSimplex φ).map_val_congr (restrict_coneVertex c f) _ (heq_of_eq hr)
      (heq_of_eq (Category.comp_id (𝟙 j))) ν).trans ?_
    let y : (F.obj j).obj (op L) := (Prism.ofSimplex φ).val ⦋0⦌ (ComposableArrows.mk₀ j) L
      (SimplexCategory.const L ⦋0⦌ 0) (free.mk (𝟙 j) ν)
    refine (congrArg (fun g => g.app (op L) y) (F.map_comp f c.hom)).trans ?_
    refine congrArg (fun y => (F.map c.hom).app (op L) ((F.map f).app (op L) y)) ?_
    refine Eq.trans ?_ ((Prism.ofSimplex φ).map_val (ComposableArrows.mk₀ j) ν _ _).symm
    exact congrArg (fun f => (Prism.ofSimplex φ).val ⦋0⦌ (ComposableArrows.mk₀ j) L
      (SimplexCategory.const L ⦋0⦌ 0) (free.mk (𝟙 j) f)) (Category.comp_id ν).symm

/-- **The map from a diagram to its diagram of prism families is a weak homotopy equivalence** at
every object. -/
theorem isWeakEquivalence_unit_app (F : J ⥤ SSet.{u}) (j : J) :
    HigherCat.IsWeakEquivalence ((unit F).app j) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ (eval j) (by rw [unit_eval])
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (HigherCat.homotopyOfEnds (contraction j) (contraction_zero j) (contraction_one j)))

end ComparisonTheorems.InjectiveReplacement
