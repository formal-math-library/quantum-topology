import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Enriched.Equivalence

section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}
theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp

/-- Simplices of `N(∫F)` are determined by their image in `N(C)` and their first vertex. -/
theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex of `N(C)` to `N(∫F)` with prescribed first vertex. -/
def liftSimplex {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

theorem liftSimplex_π {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp

/-- The vertex `0` of the horn `Λ[n+2, 0]`. -/
def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp, by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp at hi⟩⟩

/-- Prepending the vertex `0` to a simplex of `Λ[n+2, 0]`. -/
def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b => simpa using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa using hi'⟩⟩

variable (F) in
/-- The map `N(∫F) ⟶ N(C)` (ulifted). -/
abbrev elemProj : uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve C) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

/-- Every edge of `N(∫F) ⟶ N(C)` is coCartesian (it is a left fibration). -/
theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : C)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp [SimplexCategory.δ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

end Elements

/-- The bar construction of `(ℤ, +)`, GR's `A⊗ : Δᵒᵖ → Set` for the discrete monoidal category
`ℤ`: `[n] ↦ ℤⁿ`, written as normalised partial sums `v : [n] → ℤ`, `v 0 = 0`; `f : [m] → [n]`
acts by `v ↦ v ∘ f - v (f 0)`. -/
def barZ : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := {v : Fin (n.unop.len + 1) → ℤ // v 0 = 0}
  map f := TypeCat.ofHom fun v =>
    ⟨fun j => v.1 (f.unop.toOrderHom j) - v.1 (f.unop.toOrderHom 0), sub_self _⟩
  map_id n := by
    ext v j
    change v.1 j - v.1 0 = v.1 j
    simp [v.2]
  map_comp f g := by
    ext v j
    change v.1 (f.unop.toOrderHom (g.unop.toOrderHom j)) -
        v.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) =
      (v.1 (f.unop.toOrderHom (g.unop.toOrderHom j)) - v.1 (f.unop.toOrderHom 0)) -
        (v.1 (f.unop.toOrderHom (g.unop.toOrderHom 0)) - v.1 (f.unop.toOrderHom 0))
    ring

/-- `A⊗ = N(∫ barZ) ⟶ N(Δᵒᵖ)`, the discrete monoidal category `(ℤ, +)`. -/
abbrev qZ : uliftFunctor.{0}.obj (nerve barZ.Elements) ⟶ deltaOpNerve.{0} := elemProj barZ

/-- The unit `0 ∈ (ℤ, +)` on the bar construction: `[n] ↦ (0, …, 0) ∈ ℤⁿ`. -/
def unitZ : SimplexCategoryᵒᵖ ⥤ barZ.Elements where
  obj c := ⟨c, ⟨0, rfl⟩⟩
  map f := ⟨f, Subtype.ext (funext fun _ => sub_self 0)⟩

/-- The unit algebra `N(Δᵒᵖ) ⟶ A⊗` of `(ℤ, +)`, a section of `qZ`. -/
def unitSection : deltaOpNerve.{0} ⟶ uliftFunctor.{0}.obj (nerve barZ.Elements) :=
  uliftFunctor.map (nerveMap unitZ)

theorem unitSection_qZ : unitSection ≫ qZ = 𝟙 _ := rfl

/-- The unit object functor `I_V : Δᵒᵖ → V^⊗` of the discrete monoidal category `V = (ℤ, +)`:
`[n] ↦ (0, …, 0) ∈ ℤⁿ`, a section of `qZ` carrying every edge to a coCartesian edge.
The unit algebra `I_V` of GH Example 3.1.12. Catalogue: ht-def-trivial-v-category-e-s. -/
def zUnitSection : MonoidalUnitSection qZ where
  sec := unitSection
  sec_comp := unitSection_qZ
  isCocartesian _ := isCocartesianEdge_elemProj _

section Generic

universe u

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

theorem operatorsOnSpaceMap_id (S : SSet.{u}) : operatorsOnSpaceMap (𝟙 S) = 𝟙 _ := by
  ext n x
  all_goals first
    | rfl
    | (simp only [op_unop, operatorsOnSpaceMap, TypeCat.hom_ofHom,
        TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, NatTrans.id_app]
       simp)

theorem operatorsOnSpaceMap_comp {S T W : SSet.{u}} (f : S ⟶ T) (g : T ⟶ W) :
    operatorsOnSpaceMap (f ≫ g) = operatorsOnSpaceMap f ≫ operatorsOnSpaceMap g := by
  ext n x
  all_goals first
    | rfl
    | (simp only [op_unop, operatorsOnSpaceMap, NatTrans.comp_app, TypeCat.hom_ofHom,
        TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Option.map_eq_some_iff, comp_apply,
        Option.map_map, Function.comp_apply]; try rfl)

theorem hom_ext' {C D : CategoricalAlgebraOnSpace q} {F G : C.Hom D} (h : F.map = G.map)
    (h' : F.trans = G.trans) : F = G := by
  obtain ⟨m, t, _, _, _⟩ := F
  obtain ⟨m', t', _, _, _⟩ := G
  obtain rfl : m = m' := h
  obtain rfl : t = t' := h'
  rfl

theorem precompTrivial_id (I : MonoidalUnitSection q) {S : SSet.{u}} [S.KanComplex]
    {C : CategoricalAlgebraOnSpace q} (G : (trivialCategory I S).Hom C) :
    CategoricalAlgebraOnSpace.Hom.precompTrivial I (𝟙 S) G = G :=
  hom_ext' (Category.id_comp _) (by
    change operatorsOnSpaceMap (𝟙 S) ▷ Δ[1] ≫ G.trans = G.trans
    rw [operatorsOnSpaceMap_id]
    exact (congrArg (· ≫ G.trans) (MonoidalCategory.id_whiskerRight _ _)).trans
      (Category.id_comp _))

theorem precompTrivial_comp (I : MonoidalUnitSection q) {S T W : SSet.{u}} [S.KanComplex]
    [T.KanComplex] [W.KanComplex] (f : S ⟶ T) (g : T ⟶ W) {C : CategoricalAlgebraOnSpace q}
    (G : (trivialCategory I W).Hom C) :
    CategoricalAlgebraOnSpace.Hom.precompTrivial I (f ≫ g) G =
      CategoricalAlgebraOnSpace.Hom.precompTrivial I f
        (CategoricalAlgebraOnSpace.Hom.precompTrivial I g G) :=
  hom_ext' (Category.assoc _ _ _) (by
    change operatorsOnSpaceMap (f ≫ g) ▷ Δ[1] ≫ G.trans =
      operatorsOnSpaceMap f ▷ Δ[1] ≫ operatorsOnSpaceMap g ▷ Δ[1] ≫ G.trans
    rw [operatorsOnSpaceMap_comp, MonoidalCategory.comp_whiskerRight]
    exact Category.assoc _ _ _)

/-- `E_φ : E_m → E_n` on spaces of objects, for `φ : [m] → [n]`. -/
abbrev finMap {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (m + 1))) : SSet.{u}) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (n + 1))) :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾fun i : ULift.{u} (Fin (m + 1)) =>
    ULift.up (φ.toOrderHom i.down))

/-- The simplicial set `[n] ↦ {V-functors E_n → C}`, `φ` acting by precomposition with `E_φ`. -/
def functorLevels (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q) :
    SimplexCategoryᵒᵖ ⥤ Type u where
  obj k := (finTrivialCategory I k.unop.len).Hom C
  map θ := ↾fun G => CategoricalAlgebraOnSpace.Hom.precompTrivial I (finMap θ.unop) G
  map_id k := by
    ext G
    exact precompTrivial_id I G
  map_comp θ θ' := by
    ext G
    exact precompTrivial_comp I (finMap θ'.unop) (finMap θ.unop) G

/-- The discrete simplicial space of V-functors `E_n → C`. -/
def functorEquivalenceSpaces (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q) :
    SimplicialObject SSet.{u} :=
  functorLevels I C ⋙ Functor.const SimplexCategoryᵒᵖ

end Generic

/-- The trivial V-∞-category `E_{a,b}` on two objects, for `V = (ℤ, +)`. -/
def zTwoPointCat : CategoricalAlgebraOnSpace qZ :=
  trivialCategory zUnitSection ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{0} Bool))

/-- `ι_•E_{a,b}` for `V = (ℤ, +)`: level `n` is the set of V-functors `E_n → E_{a,b}`.
The simplicial space `ι_•C` of GH Definition 5.1.13. Catalogue:
ht-def-space-of-n-composable-equivalences-nc. -/
def zEquivalenceSpaces :=
  EquivalenceSpaces zUnitSection zTwoPointCat

namespace NerveTools

section Arrows
variable {D : Type} [Category.{0} D]

theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp

theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

/-- `f : x ⟶ y` is coCartesian for `P` in the strong (1-categorical) sense. -/
def IsStrongCocart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

/-- The simplex of `Λ[n+2, 0]` given by `g`, which misses a vertex `j ≠ 0`. -/
def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The arrow `k → k'` of `σ` on a horn simplex `t`. -/
def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa [Fin.ext_iff] using congrArg Fin.val h

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

/-- A vertex `j ≠ 0` of `Λ[n+2, 0]` different from `a` and `b`, when `a ≠ 1`. -/
def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

/-- The vertex `a` of the horn. -/
def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

/-- The object of `σ` at the vertex `a`. -/
def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The edge `a → b` of the horn. -/
def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

/-- The morphism `V a ⟶ V b` of `σ` on the edge `a → b`. -/
def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ 0) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    A σ a b hab ⟨j, h0, ha, hb⟩ ≫ A σ b c hbc ⟨j, h0, hb, hc⟩ =
      A σ a c (hab.trans hbc) ⟨j, h0, ha, hc⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp a b c hab hbc) ⟨j, h0, fun k => by
    fin_cases k; exacts [ha.symm, hb.symm, hc.symm]⟩
  have h01 := ar_eq_A σ T 0 1 (by decide) ⟨j, h0, ha, hb⟩
  have h12 := ar_eq_A σ T 1 2 (by decide) ⟨j, h0, hb, hc⟩
  have h02 := ar_eq_A σ T 0 2 (by decide) ⟨j, h0, ha, hc⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((σ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
    have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
  have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A strongly `P`-coCartesian morphism gives a `N(P)`-coCartesian edge of the nerve. -/
theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm01 : ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', one_ne_two'.symm⟩
  have hA01 : IsStrongCocart P (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine hf.of_arrow ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1)
      hm01).symm.trans ?_)
    have he : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) hm01 :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [← he, hσ]
    rfl
  let β : ∀ b, (1 : Fin (n + 3)) ≤ b → (P.obj (V σ 1) ⟶ P.obj (V σ b)) := fun b hb =>
    eqToHom (PV 1) ≫ G.map (homOfLE hb) ≫ eqToHom (PV b).symm
  have hmb : ∀ b : Fin (n + 3), ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ b := fun b =>
    ⟨jOf b, jOf_ne_zero b, jOf_ne_zero b, jOf_ne b⟩
  have hex : ∀ b (hb : (1 : Fin (n + 3)) ≤ b), ∃! h : V σ 1 ⟶ V σ b,
      A σ 0 1 (Fin.zero_le 1) hm01 ≫ h = A σ 0 b (Fin.zero_le b) (hmb b) ∧
        P.map h = β b hb := by
    intro b hb
    refine hA01 _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (hPA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if ha : a = 1 then eqToHom (congrArg (V σ) ha) ≫ H b (ha ▸ hab) ≫ 𝟙 _
    else A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩
  have L1 : ∀ b hb, L 1 b hb = H b hb := fun b hb => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have L2 : ∀ a b hab (ha : a ≠ 1), L a b hab =
      A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩ := fun a b hab ha => by
    simp only [L, dif_neg ha]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases ha : a = 1
    · subst ha
      rw [L1]
      refine ((hH b hab).2 _ ⟨A_comp σ 0 1 b (Fin.zero_le 1) hab j hj0 hj0 hja hjb,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab ha]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases ha : a = 1
    · subst ha
      rw [L1, (hH b hab).1.2, arrow_conj]
    · rw [L2 a b hab ha]; exact hPA _ _ _ _
  have key0 : ∀ b c (hbc : b ≤ c), A σ 0 b (Fin.zero_le b) (hmb b) ≫ L b c hbc =
      A σ 0 c (Fin.zero_le c) (hmb c) := by
    intro b c hbc
    by_cases hb : b = 1
    · subst hb
      rw [L1]; exact (hH c hbc).1.1
    · rw [L2 b c hbc hb]
      exact A_comp σ 0 b c _ hbc (jOf c) (jOf_ne_zero c) (jOf_ne_zero c) (jOf_ne_of hb hbc)
        (jOf_ne c)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = 1
        · subst ha
          rw [L1]
          refine ((hH 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases ha : a = 1
        · subst ha
          rw [L1, L1]
          refine ((hH c _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hH b hab).1.1]; exact key0 b c hbc
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) _ ?_ (PL b c hbc)).trans ?_
            · rw [← L1 b hab]; exact PL 1 b hab
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = 1
          · subst hb
            obtain rfl := eq_zero_of_le_one ha hab
            rw [L2 0 c _ ha, L2 0 1 _ ha, L1]
            exact (hH c hbc).1.1.symm
          · rw [L2 a b hab ha, L2 b c hbc hb, L2 a c _ ha]
            exact (A_comp σ a b c hab hbc (jOf c) (jOf_ne_zero c) (jOf_ne_of ha (hab.trans hbc))
              (jOf_ne_of hb hbc) (jOf_ne c)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm l) ?_ ?_)
  · ext m t
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨d⟩ := m
    obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    show (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext (fun k => (obj_eq σ t k).symm) (fun k k' φ => ?_)
    have hjk : ∀ k, j ≠ t.1 k := fun k h => hj ⟨k, h.symm⟩
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (LA (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 (leOfHom φ)) j hj0 (hjk k)
        (hjk k'))).trans (ar_eq_A σ t k k' (leOfHom φ) ⟨j, hj0, hjk k, hjk k'⟩).symm)
    exact h
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun a => PV a) (fun a b φ => ?_)
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (PL a b (leOfHom φ))
    exact h

end Lift

section Transfer

/-- `X ≅ ULift X`, forward. -/
def up (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

/-- `X ≅ ULift X`, backward. -/
def down (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (X : SSet.{0}) : up X ≫ down X = 𝟙 X := rfl

theorem down_up (X : SSet.{0}) : down X ≫ up X = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (h : IsCocartesianEdge p e) : IsCocartesianEdge (p ≫ up Y) e := by
  intro n σ τ he sq
  have w : σ ≫ p = Λ[n + 2, 0].ι ≫ τ ≫ down Y := by
    rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, up_down, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ down Y) he ⟨w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk l.l l.fac_left (by
    rw [← Category.assoc, l.fac_right, Category.assoc, down_up, Category.comp_id]))

end Transfer

section NerveExt
variable {D : Type} [Category.{0} D]

/-- Maps into a nerve agreeing on edges are equal. -/
theorem nerve_hom_ext {X : SSet.{0}} {f g : X ⟶ nerve D}
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h0 : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v := fun v => by
    have := congrArg ((nerve D).δ 0) (h (X.σ 0 v))
    simp only [SimplicialObject.δ] at this
    rwa [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← SimplicialObject.δ,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl, SSet.δ_comp_σ_self_apply] at this
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m => ?_
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    exact Path.ext₀ (congrArg (fun y => ((Nerve.strictSegal D).spineEquiv 0 y).vertex 0) (h0 x))
  | succ m =>
    refine Path.ext' fun i => ?_
    change (nerve D).map _ (f.app _ x) = (nerve D).map _ (g.app _ x)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _

/-- Maps `Δ[m] ⟶ N(D)` agreeing on a subcomplex containing the spine are equal. -/
theorem nerve_simplex_ext {m : ℕ} {f g : Δ[m] ⟶ nerve D} (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ i : Fin m, stdSimplex.objMk (SimplexCategory.mkOfSucc i).toOrderHom ∈ S.obj _)
    (hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌)) (h : S.ι ≫ f = S.ι ≫ g) : f = g := by
  have key : ∀ {d : ℕ} (t : Δ[m] _⦋d⦌), t ∈ S.obj _ → f.app _ t = g.app _ t := fun t ht =>
    congrArg (fun φ => φ.app _ ⟨t, ht⟩) h
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    refine Path.ext₀ ?_
    show (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (key _ ?_)
    convert hS0 using 1
    exact stdSimplex.obj₀Equiv.injective (Fin.ext (by simp))
  | succ m =>
    refine Path.ext' fun i => ?_
    show (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact key _ (hS i)

end NerveExt

section Inner

theorem vertex_mem_horn {n : ℕ} (i j : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm j ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  have : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_contra hne
    push Not at hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    have h2 := hne ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  obtain ⟨k, hki, hkj⟩ := this
  refine ⟨k, hki, fun ⟨a, ha⟩ => hkj ?_⟩
  rw [← ha]; rfl

theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc j).toOrderHom ∈ (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ k, k ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc j).toOrderHom) →
      k = j.castSucc ∨ k = j.succ := by
    rintro k ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin (n + 3), k ≠ i → (k : ℕ) = j ∨ (k : ℕ) = j + 1 := fun k hk => by
    rcases hr k (hne k hk) with h | h <;> simp [h]
  have hi0 : (0 : ℕ) < i := h0
  have hin : (i : ℕ) < n + 2 := hn
  rcases Nat.lt_or_ge (n + 3) 4 with h | h
  · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    simp at a b; omega
  · by_cases hi1 : (i : ℕ) = 1
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨3, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega

/-- The nerve of any functor, read in `SSet.{0}` through `ULift`, is an inner fibration. -/
theorem innerFibrations_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E] (F : D ⥤ E) :
    innerFibrations (nerveMap F ≫ up (nerve E)) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling h0 hn σ
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk σ' hσ'.symm ?_)
  have : σ' ≫ nerveMap F = τ ≫ down _ := by
    refine nerve_simplex_ext _ (spine_mem_horn h0 hn) (vertex_mem_horn i 0) ?_
    rw [← Category.assoc, ← hσ', ← Category.assoc, ← sq.w, Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  rw [← Category.assoc, this, Category.assoc, down_up, Category.comp_id]

end Inner

section Sub
variable {D : Type} [Category.{0} D] {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex}
  (φ : (S : SSet.{0}) ⟶ nerve D)

/-- The simplex of `S` given by `g`. -/
def ss {e : ℕ} (g : ⦋e⦌ ⟶ ⦋d⦌) (h : stdSimplex.objMk g.toOrderHom ∈ S.obj (op ⦋e⦌)) :
    (S : SSet.{0}) _⦋e⦌ := ⟨_, h⟩

/-- The arrow `k → k'` of `φ` on a simplex `t` of `S`. -/
def sAr {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') : Arrow D :=
  Arrow.mk ((φ.app _ t).map (homOfLE h))

theorem sAr_eq_of {e e' : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (t' : (S : SSet.{0}) _⦋e'⦌)
    (k k' : Fin (e + 1)) (h : k ≤ k') (l l' : Fin (e' + 1)) (h' : l ≤ l')
    (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') : sAr φ t k k' h = sAr φ t' l l' h' := by
  have hm : ∀ {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k'),
      sAr φ ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t) 0 1 (Fin.zero_le _) =
        sAr φ t k k' h := fun t k k' h => by
    unfold sAr; rw [NatTrans.naturality_apply]; rfl
  have he : (S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (S : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [← hm t, ← hm t', he]

variable (hV : ∀ a : Fin (d + 1),
  stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋d⦌ a).toOrderHom ∈ S.obj (op ⦋0⦌))

/-- The object of `φ` at the vertex `a`. -/
def sV (a : Fin (d + 1)) : D := (φ.app _ (ss _ (hV a))).obj 0

theorem sObj_eq {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k : Fin (e + 1)) :
    (φ.app _ t).obj k = sV φ hV (t.1 k) :=
  congrArg Arrow.left (sAr_eq_of φ t (ss _ (hV (t.1 k))) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The morphism `sV a ⟶ sV b` of `φ` on the edge `a → b`. -/
def sA (a b : Fin (d + 1)) (hab : a ≤ b)
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sV φ hV a ⟶ sV φ hV b :=
  eqToHom (sObj_eq φ hV (ss _ hm) 0).symm ≫ (φ.app _ (ss _ hm)).map (homOfLE (Fin.zero_le 1)) ≫
    eqToHom (sObj_eq φ hV (ss _ hm) 1)

theorem sAr_eq_A {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k')
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sAr φ t k k' h = Arrow.mk (sA φ hV (t.1 k) (t.1 k') _ hm) :=
  (sAr_eq_of φ t (ss _ hm) k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem sA_self (a : Fin (d + 1))
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sA φ hV a a le_rfl hm = 𝟙 _ :=
  arrow_eq ((sAr_eq_A φ hV (ss _ (hV a)) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((φ.app _ (ss _ (hV a))).map_id 0)))

theorem sA_comp (a b c : Fin (d + 1)) (hab : a ≤ b) (hbc : b ≤ c)
    (hT : stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
      S.obj (op ⦋2⦌)) (h₁ h₂ h₃) :
    sA φ hV a b hab h₁ ≫ sA φ hV b c hbc h₂ = sA φ hV a c (hab.trans hbc) h₃ := by
  let T := ss _ hT
  have h01 := sAr_eq_A φ hV T 0 1 (by decide) h₁
  have h12 := sAr_eq_A φ hV T 1 2 (by decide) h₂
  have h02 := sAr_eq_A φ hV T 0 2 (by decide) h₃
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((φ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem sA_congr {a a' b b' : Fin (d + 1)} (ha : a = a') (hb : b = b') (hab hm hab' hm') :
    Arrow.mk (sA φ hV a b hab hm) = Arrow.mk (sA φ hV a' b' hab' hm') := by
  subst ha hb; rfl

theorem mem_face {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') :
    stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌) := by
  convert ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t).2 using 1
  exact DFunLike.ext _ _ fun i => by fin_cases i <;> rfl

end Sub

section Realize
variable {D E : Type} [Category.{0} D] [Category.{0} E]

theorem composable_ext {m : ℕ} {F G : ComposableArrows D m}
    (h : ∀ a b (hab : a ≤ b), Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (G.map (homOfLE hab))) :
    F = G :=
  CategoryTheory.Functor.ext (fun a => congrArg Arrow.left (h a a le_rfl)) fun a b φ => by
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h a b (leOfHom φ))
    exact h'

theorem arrow_idx {m : ℕ} (F : ComposableArrows D m) {a a' b b' : Fin (m + 1)} (ha : a = a')
    (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    Arrow.mk (F.map (homOfLE h)) = Arrow.mk (F.map (homOfLE h')) := by
  subst ha hb; rfl

theorem arrow_comp_eqToHom {X Y Y' : D} (f : X ⟶ Y) (q : Y = Y') :
    Arrow.mk (f ≫ eqToHom q) = Arrow.mk f := by
  subst q; simp

theorem realize {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex} (φ : (S : SSet.{0}) ⟶ nerve D) (hV)
    (F : ComposableArrows D d)
    (hF : ∀ a b hab hm, Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (sA φ hV a b hab hm)) :
    S.ι ≫ SSet.yonedaEquiv.symm F = φ := by
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨e⟩ := m
  show (_ : ComposableArrows D e) = _
  exact composable_ext fun a b hab =>
    (hF _ _ _ (mem_face t a b hab)).trans (sAr_eq_A φ hV t a b hab _).symm

theorem realize_base (P : D ⥤ E) {m : ℕ} (F : ComposableArrows D m) (G : ComposableArrows E m)
    (h : ∀ a b (hab : a ≤ b),
      Arrow.mk (P.map (F.map (homOfLE hab))) = Arrow.mk (G.map (homOfLE hab))) :
    SSet.yonedaEquiv.symm F ≫ nerveMap P = SSet.yonedaEquiv.symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows E m) = _
  exact composable_ext h

theorem realize_delta {k : ℕ} (F : ComposableArrows D (k + 2)) (G : ComposableArrows D (k + 1))
    (h : ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (F.map (homOfLE
      (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (G.map (homOfLE hab))) :
    stdSimplex.δ (Fin.last (k + 2)) ≫ (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 2⦌)).symm F =
      (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 1⦌)).symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows D (k + 1)) = _
  exact composable_ext fun a b hab => (arrow_idx F (Fin.succAbove_last_apply a)
    (Fin.succAbove_last_apply b) _ _).trans (h a b hab)

end Realize

section RelLim
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- `f i : x ⟶ X i` is a `P`-relative product cone. -/
def IsRelProd {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i) : Prop :=
  ∀ (y : D) (β : P.obj y ⟶ P.obj x) (g : ∀ i, y ⟶ X i), (∀ i, P.map (g i) = β ≫ P.map (f i)) →
    ∃! h : y ⟶ x, P.map h = β ∧ ∀ i, h ≫ f i = g i

theorem mem_bd {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 1⦌) (j : Fin (k + 2)) (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (boundary.{0} (k + 1)).obj (op ⦋e⦌) :=
  (mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨l, hl⟩ => hj l hl⟩

theorem mem_hn {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 2⦌) (j : Fin (k + 3)) (hj0 : j ≠ Fin.last _)
    (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋e⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨j, hj0, fun ⟨l, hl⟩ => hj l hl⟩

theorem hVB (k : ℕ) (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋0⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp [Fin.ext_iff])
    · exact h0 h

theorem hVH (k : ℕ) (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ a).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp [Fin.ext_iff]) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp [Fin.ext_iff])
    · exact h0 h

theorem hmBself {k : ℕ} (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋1⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp [Fin.ext_iff])
      · exact h0 h

theorem hmHself {k : ℕ} (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp [Fin.ext_iff]) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp [Fin.ext_iff])
      · exact h0 h

/-- The algebraic core of `isDiscreteRelativeLimit_nerve`. -/
theorem relLim_core {n k : ℕ} {x : D} {X : Fin n → D} {f : ∀ i, x ⟶ X i} (hf : IsRelProd P f)
    (ω₀ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve D)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve D))
    (G₀ : ComposableArrows E (k + 1)) (G : Fin n → ComposableArrows E (k + 2))
    (hx : sV ω₀ (hVB k) (Fin.last _) = x)
    (he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i))
    (hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc b.castSucc
      hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm))
    (hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)))
    (hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)))
    (hG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) =
      Arrow.mk (G₀.map (homOfLE hab))) :
    ∃ Ω : ComposableArrows D (k + 1),
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
        Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm)) ∧
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b),
        Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab))) ∧
      ∀ i, ∃ Sg : ComposableArrows D (k + 2),
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b) hm,
          Arrow.mk (Sg.map (homOfLE hab)) = Arrow.mk (sA (σ i) (hVH k) a b hab hm)) ∧
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b),
          Arrow.mk (P.map (Sg.map (homOfLE hab))) = Arrow.mk ((G i).map (homOfLE hab))) ∧
        ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (Sg.map (homOfLE
          (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (Ω.map (homOfLE hab)) := by
  set L := Fin.last (k + 1)
  set W := sV ω₀ (hVB k)
  have hL0 : L.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last _
  have h0L : (0 : Fin (k + 3)) ≠ L.castSucc := fun h => by simp [Fin.ext_iff, L] at h
  have h0l : (0 : Fin (k + 3)) ≠ Fin.last _ := fun h => by simp [Fin.ext_iff] at h
  have hmB : ∀ a b (hab : a ≤ b), b ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_bd _ L fun l => by
      fin_cases l
      · exact fun h => hb (le_antisymm (Fin.le_last _) (h ▸ hab))
      · exact hb
  have hmHl : ∀ a : Fin (k + 3), stdSimplex.objMk (SimplexCategory.mkOfLe a (Fin.last _)
      (Fin.le_last _)).toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a =>
    mem_hn _ (if a = L.castSucc then 0 else L.castSucc) (by split_ifs; exacts [h0l, hL0])
      fun l => by
        fin_cases l
        · change a ≠ _; split_ifs with h
          · exact fun h' => h0L (h'.symm.trans h)
          · exact fun h' => h h'
        · change Fin.last _ ≠ _; split_ifs; exacts [h0l.symm, hL0.symm]
  have hmH : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b < L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_hn _ L.castSucc hL0 fun l => by
      fin_cases l
      · exact (lt_of_le_of_lt hab hb).ne
      · exact hb.ne
  have hTB : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), c ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋2⦌) := fun a b c hab hbc hc =>
    mem_bd _ L fun l => by
      have hc' : c < L := Fin.lt_last_iff_ne_last.2 hc
      fin_cases l
      · exact (lt_of_le_of_lt (hab.trans hbc) hc').ne
      · exact (lt_of_le_of_lt hbc hc').ne
      · exact hc
  have hTH : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (k + 3)), j ≠ Fin.last _ → j ≠ a →
      j ≠ b → j ≠ c → stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋2⦌) := fun a b c hab hbc j hj ha hb hc =>
    mem_hn _ j hj fun l => by
      fin_cases l
      · exact ha.symm
      · exact hb.symm
      · exact hc.symm
  have hPV : ∀ a, P.obj (W a) = G₀.obj a := fun a =>
    congrArg Arrow.left (hB a a le_rfl (hmBself a))
  have hWH : ∀ i a, W a = sV (σ i) (hVH k) a.castSucc := fun i a =>
    (congrArg Arrow.left (hc i a a le_rfl (hmBself a) le_rfl (hmHself _))).symm
  have hXH : ∀ i, sV (σ i) (hVH k) (Fin.last _) = X i := fun i =>
    congrArg Arrow.right (he i (Fin.le_last _) (hmHl _))
  have hxH : ∀ i, sV (σ i) (hVH k) L.castSucc = x := fun i =>
    congrArg Arrow.left (he i (Fin.le_last _) (hmHl _))
  have hmHcs : ∀ (a b : Fin (k + 2)) (hab : a.castSucc ≤ b.castSucc) (j : Fin (k + 2)), j ≠ a →
      j ≠ b → stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab j ha hb =>
    mem_hn _ j.castSucc (Fin.castSucc_ne_last _) fun l => by
      fin_cases l
      · exact fun h => ha (Fin.castSucc_injective _ h).symm
      · exact fun h => hb (Fin.castSucc_injective _ h).symm
  have hlt : ∀ b : Fin (k + 3), b ≠ Fin.last _ → b ≠ L.castSucc → b < L.castSucc := by
    intro b h1 h2
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc, L] at h1 h2
    rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last, L]; omega
  have hne : ∀ a : Fin (k + 3), a ≤ L.castSucc → a ≠ Fin.last _ := fun a ha h =>
    hL0 (le_antisymm (Fin.le_last _) (h ▸ ha))
  let gg : ∀ a i, W a ⟶ X i := fun a i => eqToHom (hWH i a) ≫
    sA (σ i) (hVH k) a.castSucc (Fin.last _) (Fin.le_last _) (hmHl _) ≫ eqToHom (hXH i)
  let β : ∀ a, P.obj (W a) ⟶ P.obj x := fun a => eqToHom (hPV a) ≫
    G₀.map (homOfLE (Fin.le_last a)) ≫ eqToHom ((hPV L).symm.trans (congrArg P.obj hx))
  have hg : ∀ a i, P.map (gg a i) = β a ≫ P.map (f i) := fun a i => by
    refine arrow_eq ((arrow_map P (arrow_conj _ _ _)).trans ((hH i _ _ _ _).trans ?_))
    refine Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_comp
      ((G i).map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))))
      ((G i).map (homOfLE (Fin.le_last L.castSucc))) _ _
      ((hG i a L (Fin.le_last a) _).trans (arrow_conj _ _ _).symm)
      ((hH i _ _ (Fin.le_last _) (hmHl _)).symm.trans (arrow_map P (he i _ _))))
  choose hA hAspec using fun a => hf (W a) (β a) (fun i => gg a i) (hg a)
  have K2 : ∀ a hm, hA a = sA ω₀ (hVB k) a L (Fin.le_last a) hm ≫ eqToHom hx := fun a hm => by
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hm
    have hja : j ≠ a := fun h => hj ⟨0, h.symm⟩
    have hjL : j ≠ L := fun h => hj ⟨1, h.symm⟩
    refine ((hAspec a).2 _ ⟨?_, fun i => ?_⟩).symm
    · exact arrow_eq ((arrow_map P (arrow_comp_eqToHom _ _)).trans
        ((hB _ _ _ _).trans (arrow_conj _ _ _).symm))
    · refine arrow_eq ((arrow_comp _ _ _ _ ((arrow_comp_eqToHom _ _).trans
        (hc i a L _ hm (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))
          (hmHcs _ _ _ j hja hjL)).symm) (he i (Fin.le_last _) (hmHl _)).symm).trans ?_)
      refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ j.castSucc
        (Fin.castSucc_ne_last _) (fun h => hja (Fin.castSucc_injective _ h))
        (fun h => hjL (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)) _ _
        (hmHl _))).trans ?_
      exact (arrow_conj _ _ _).symm
  let Ωm : ∀ a b : Fin (k + 2), a ≤ b → (W a ⟶ W b) := fun a b hab =>
    if hb : b = L then hA a ≫ eqToHom (hx.symm.trans (congrArg W hb.symm))
    else sA ω₀ (hVB k) a b hab (hmB a b hab hb)
  have ΩmL : ∀ a hab, Arrow.mk (Ωm a L hab) = Arrow.mk (hA a) := fun a hab => by
    simp only [Ωm]; rw [dif_pos trivial]; exact arrow_comp_eqToHom _ _
  have ΩmB : ∀ a b hab (hb : b ≠ L), Ωm a b hab = sA ω₀ (hVB k) a b hab (hmB a b hab hb) :=
    fun a b hab hb => by simp only [Ωm]; rw [dif_neg hb]
  have Ω_id : ∀ a, Ωm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = L
    · subst ha
      exact arrow_eq ((ΩmL _ _).trans ((congrArg Arrow.mk (K2 _ (hmBself _))).trans
        ((arrow_comp_eqToHom _ _).trans (congrArg Arrow.mk (sA_self _ _ _ _)))))
    · rw [ΩmB a a le_rfl ha]; exact sA_self _ _ _ _
  have Ω_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Ωm a c (hab.trans hbc) = Ωm a b hab ≫ Ωm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = L
    · subst hc'
      by_cases hb : b = L
      · subst hb; rw [Ω_id, Category.comp_id]
      · have haL : a.castSucc ≠ L.castSucc := fun h =>
          hb (le_antisymm (Fin.le_last _) ((Fin.castSucc_injective _ h) ▸ hab))
        have key : sA ω₀ (hVB k) a b hab (hmB a b hab hb) ≫ hA b = hA a := by
          refine (hAspec a).2 _ ⟨?_, fun i => ?_⟩
          · rw [P.map_comp, (hAspec b).1.1]
            refine arrow_eq ((arrow_comp _ _ _ _ (hB _ _ _ _) (arrow_conj _ _ _)).trans ?_)
            exact (Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_conj _ _ _).symm)
          · rw [Category.assoc, (hAspec b).1.2 i]
            refine arrow_eq ((arrow_comp _ _ _ _ (hc i a b hab _
              (Fin.castSucc_le_castSucc_iff.2 hab) (hmHcs _ _ _ L (Ne.symm (fun h =>
                haL (congrArg Fin.castSucc h))) (Ne.symm hb))).symm (arrow_conj _ _ _)).trans ?_)
            refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ L.castSucc hL0
              (Ne.symm haL) (fun h => hb (Fin.castSucc_injective _ h).symm) hL0) _ _
              (hmHl _))).trans ?_
            exact (arrow_conj _ _ _).symm
        simp only [Ωm]; rw [dif_pos trivial, dif_pos trivial, dif_neg hb, ← key, Category.assoc]
    · have hb : b ≠ L := (lt_of_le_of_lt hbc (Fin.lt_last_iff_ne_last.2 hc')).ne
      rw [ΩmB a c _ hc', ΩmB a b hab hb, ΩmB b c hbc hc']
      exact (sA_comp _ _ _ _ _ hab hbc (hTB a b c hab hbc hc') _ _ _).symm
  let Ω : ComposableArrows D (k + 1) :=
    { obj := W
      map := fun {a b} φ => Ωm a b (leOfHom φ)
      map_id := Ω_id
      map_comp := fun {a b c} φ ψ => Ω_comp a b c (leOfHom φ) (leOfHom ψ) }
  have Ω1 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
      Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro a b hab hm
    change Arrow.mk (Ωm a b hab) = _
    by_cases hb : b = L
    · subst hb
      exact (ΩmL _ _).trans ((congrArg Arrow.mk (K2 a hm)).trans (arrow_comp_eqToHom _ _))
    · rw [ΩmB a b hab hb]
  have Ω2 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b),
      Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro a b hab
    change Arrow.mk (P.map (Ωm a b hab)) = _
    by_cases hb : b = L
    · subst hb
      exact (arrow_map P (ΩmL _ _)).trans ((congrArg Arrow.mk (hAspec a).1.1).trans
        (arrow_conj _ _ _))
    · rw [ΩmB a b hab hb]; exact hB _ _ _ _
  refine ⟨Ω, Ω1, Ω2, fun i => ?_⟩
  let V := sV (σ i) (hVH k)
  have memS : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b ≠ L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb => by
    by_cases hbl : b = Fin.last _
    · subst hbl; exact hmHl a
    · exact hmH a b hab (hlt b hbl hb)
  let Sm : ∀ a b : Fin (k + 3), a ≤ b → (V a ⟶ V b) := fun a b hab =>
    if hb : b = L.castSucc then
      eqToHom ((congrArg V (Fin.castSucc_castPred a (hne a (hb ▸ hab)))).symm.trans
        (hWH i _).symm) ≫ hA (a.castPred (hne a (hb ▸ hab))) ≫
          eqToHom ((hxH i).symm.trans (congrArg V hb.symm))
    else sA (σ i) (hVH k) a b hab (memS a b hab hb)
  have SmL : ∀ a hab, Arrow.mk (Sm a L.castSucc hab) = Arrow.mk (hA (a.castPred (hne a hab))) :=
    fun a hab => by simp only [Sm]; rw [dif_pos trivial]; exact arrow_conj _ _ _
  have SmB : ∀ a b hab (hb : b ≠ L.castSucc),
      Sm a b hab = sA (σ i) (hVH k) a b hab (memS a b hab hb) :=
    fun a b hab hb => by simp only [Sm]; rw [dif_neg hb]
  have hv' : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk (Sm a.castSucc b.castSucc hab') = Arrow.mk (Ωm a b hab) := by
    intro a b hab hab'
    by_cases hb : b = L
    · subst hb
      refine (SmL _ _).trans (Eq.trans ?_ (ΩmL a hab).symm)
      rw [Fin.castPred_castSucc]
    · rw [SmB _ _ _ (fun h => hb (Fin.castSucc_injective _ h)), ΩmB a b hab hb]
      exact hc i a b hab _ hab' _
  have Sm_id : ∀ a, Sm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = Fin.last _
    · rw [SmB a a le_rfl (fun h => hL0 (h.symm.trans ha))]; exact sA_self _ _ _ _
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
      exact arrow_eq ((hv' a' a' le_rfl le_rfl).trans ((congrArg Arrow.mk (Ω_id a')).trans
        (congrArg (fun Z => Arrow.mk (𝟙 Z)) (hWH i a'))))
  have Sm_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Sm a c (hab.trans hbc) = Sm a b hab ≫ Sm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = Fin.last _
    · subst hc'
      by_cases hb : b = Fin.last _
      · subst hb; rw [Sm_id, Category.comp_id]
      · rw [SmB a _ _ hL0.symm, SmB b _ hbc hL0.symm]
        by_cases hb' : b = L.castSucc
        · subst hb'
          refine arrow_eq (Eq.symm ?_)
          refine (arrow_comp _ _ _ _ (SmL a hab) (he i _ _)).trans ?_
          refine (congrArg Arrow.mk ((hAspec _).1.2 i)).trans ((arrow_conj _ _ _).trans ?_)
          exact sA_congr _ _ (Fin.castSucc_castPred _ _) rfl _ _ _ _
        · have hbl := hlt b hb hb'
          rw [SmB a b hab hb']
          exact (sA_comp _ _ _ _ _ hab hbc (hTH _ _ _ _ _ L.castSucc hL0
            (lt_of_le_of_lt hab hbl).ne' hbl.ne' hL0) _ _ _).symm
    · obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hc'
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : b = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hbc)))
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : a = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hab.trans hbc)))
      have hab₀ := Fin.castSucc_le_castSucc_iff.1 hab
      have hbc₀ := Fin.castSucc_le_castSucc_iff.1 hbc
      refine arrow_eq ((hv' a' c' (hab₀.trans hbc₀) _).trans ?_)
      rw [Ω_comp a' b' c' hab₀ hbc₀]
      exact arrow_comp _ _ _ _ (hv' a' b' hab₀ hab).symm (hv' b' c' hbc₀ hbc).symm
  let Sg : ComposableArrows D (k + 2) :=
    { obj := V
      map := fun {a b} φ => Sm a b (leOfHom φ)
      map_id := Sm_id
      map_comp := fun {a b c} φ ψ => Sm_comp a b c (leOfHom φ) (leOfHom ψ) }
  refine ⟨Sg, fun a b hab hm => ?_, fun a b hab => ?_, fun a b hab => hv' a b hab _⟩
  · change Arrow.mk (Sm a b hab) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 hm
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj0
      have hm' := mem_bd (SimplexCategory.mkOfLe a' L (Fin.le_last a')) j' fun l => by
        fin_cases l
        · exact fun h => hj ⟨0, congrArg Fin.castSucc h⟩
        · exact fun h => hj ⟨1, congrArg Fin.castSucc h⟩
      exact (hv' a' L (Fin.le_last a') hab).trans ((Ω1 a' L _ hm').trans
        (hc i a' L _ hm' _ hm).symm)
    · rw [SmB a b hab hb]
  · change Arrow.mk (P.map (Sm a b hab)) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      exact (arrow_map P (hv' a' L (Fin.le_last a') hab)).trans ((Ω2 a' L (Fin.le_last a')).trans
        (hG i a' L (Fin.le_last a') hab).symm)
    · rw [SmB a b hab hb]; exact hH _ _ _ _ _

theorem up_cancel {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f ≫ up Y = g ≫ up Y) : f = g := by
  have := congrArg (· ≫ down Y) h
  simpa only [Category.assoc, up_down, Category.comp_id] using this

set_option maxHeartbeats 1000000 in
/-- The nerve of a `P`-relative product cone is a `p`-limit cone. -/
theorem isDiscreteRelativeLimit_nerve {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i)
    (hf : IsRelProd P f) :
    IsDiscreteRelativeLimit (nerveMap P ≫ up (nerve E)) (ComposableArrows.mk₀ x)
      (fun i => ComposableArrows.mk₁ (f i)) := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨G₀, rfl⟩ : ∃ G₀, SSet.yonedaEquiv.symm G₀ ≫ up (nerve E) = τ₀ :=
    ⟨SSet.yonedaEquiv (τ₀ ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩
  choose G hG using fun i => (⟨SSet.yonedaEquiv (τ i ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩ :
    ∃ G, SSet.yonedaEquiv.symm G ≫ up (nerve E) = τ i)
  obtain rfl : τ = fun i => SSet.yonedaEquiv.symm (G i) ≫ up (nerve E) :=
    funext fun i => (hG i).symm
  have hτ₀' : ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm G₀ = ω₀ ≫ nerveMap P :=
    up_cancel (by simpa only [Category.assoc] using hτ₀)
  have hτ' : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ SSet.yonedaEquiv.symm (G i) =
      σ i ≫ nerveMap P := fun i => up_cancel (by simpa only [Category.assoc] using hτ i)
  have hττ' : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ SSet.yonedaEquiv.symm (G i) =
      SSet.yonedaEquiv.symm G₀ := fun i => up_cancel (by simpa only [Category.assoc] using hττ i)
  have hx : sV ω₀ (hVB k) (Fin.last _) = x :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) (hω _
      (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; rfl)))
  have he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i) := fun i hle hm => by
    have hq : (σ i).app _ (ss _ hm) = ComposableArrows.mk₁ (f i) := by
      refine Eq.trans ?_ (hσe i)
      congr 1
      exact Subtype.ext (DFunLike.ext _ _ fun l => by fin_cases l <;> rfl)
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm.trans
      (congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1)))) hq)
  have hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc
      b.castSucc hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro i a b hab hm hab' hm'
    have ht : (stdSimplex.δ (Fin.last (k + 2))).app _ (ss _ hm).1 =
        stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab').toOrderHom :=
      DFunLike.ext _ _ fun l => by fin_cases l <;> exact Fin.succAbove_last_apply _
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm') 0 1 (Fin.zero_le 1) hm').symm.trans
      ((congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1))))
        (hσω i _ (ss _ hm) (ss _ hm') ht.symm)).trans
          (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm))
  have hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)) := fun a b hab hm =>
    (arrow_map P (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1)))) hτ₀'.symm)
  have hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)) := fun i a b hab hm =>
    (arrow_map P (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1))))
          (hτ' i).symm)
  have hGG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro i a b hab hab'
    have h := congrArg SSet.yonedaEquiv (hττ' i)
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact (arrow_idx (G i) (Fin.succAbove_last_apply a).symm (Fin.succAbove_last_apply b).symm
      hab' _).trans (congrArg (fun z : ComposableArrows E (k + 1) =>
        Arrow.mk (z.map (homOfLE hab))) h)
  obtain ⟨Ω, hΩ1, hΩ2, hS⟩ := relLim_core P hf ω₀ σ G₀ G hx he hc hB hH hGG
  refine ⟨SSet.yonedaEquiv.symm Ω, realize ω₀ (hVB k) Ω hΩ1,
    by rw [← Category.assoc, realize_base P Ω G₀ hΩ2], fun i => ?_⟩
  obtain ⟨Sg, h1, h2, h3⟩ := hS i
  exact ⟨SSet.yonedaEquiv.symm Sg, realize (σ i) (hVH k) Sg h1,
    by rw [← Category.assoc, realize_base P Sg (G i) h2], realize_delta Sg Ω h3⟩

end RelLim

end NerveTools

namespace TruncSpaces

open NerveTools

/-- `i` lies in the `j`-th interval `[g(j), g(j+1))` of `g : [m] → [n]`. -/
def In {a b : SimplexCategory} (g : a ⟶ b) (j : Fin a.len) (i : Fin b.len) : Prop :=
  (g.toOrderHom j.castSucc : ℕ) ≤ i ∧ (i : ℕ) < g.toOrderHom j.succ

instance {a b : SimplexCategory} (g : a ⟶ b) (j : Fin a.len) (i : Fin b.len) :
    Decidable (In g j i) := by
  unfold In; infer_instance

/-- Every `i ∈ [g(a), g(b))` lies in some interval `[g(j), g(j+1))` with `a ≤ j < b`. -/
theorem exists_interval {m n : ℕ} (g : Fin (m + 1) →o Fin (n + 1)) (i : ℕ) :
    ∀ (b a : Fin (m + 1)), a ≤ b → (g a : ℕ) ≤ i → i < g b →
      ∃ j : Fin m, a ≤ j.castSucc ∧ j.succ ≤ b ∧ (g j.castSucc : ℕ) ≤ i ∧ i < g j.succ := by
  intro b
  induction b using Fin.induction with
  | zero =>
    intro a hab h1 h2
    obtain rfl : a = 0 := le_antisymm hab (Fin.zero_le _)
    omega
  | succ b ih =>
    intro a hab h1 h2
    have hab' : a ≤ b.castSucc := by
      by_contra hc
      have : a = b.succ := by
        rw [Fin.le_def] at hab
        rw [Fin.le_def] at hc
        ext; simp only [Fin.coe_castSucc, Fin.val_succ] at hab hc ⊢; omega
      subst this; omega
    by_cases hi : i < g b.castSucc
    · obtain ⟨j, h1', h2', h3, h4⟩ := ih a hab' h1 hi
      exact ⟨j, h1', h2'.trans (Fin.castSucc_le_succ b), h3, h4⟩
    · exact ⟨b, hab', le_rfl, by omega, h2⟩

/-- A sequence all of whose steps in `[a, b]` vanish is constant on `[a, b]`. -/
theorem eq_of_steps {N : ℕ} (v : Fin (N + 1) → ℤ) (a : Fin (N + 1)) :
    ∀ b : Fin (N + 1), a ≤ b →
      (∀ i : Fin N, (a : ℕ) ≤ i → (i : ℕ) < b → v i.succ = v i.castSucc) → v b = v a := by
  intro b
  induction b using Fin.induction with
  | zero =>
    intro hab _
    obtain rfl : a = 0 := le_antisymm hab (Fin.zero_le _)
    rfl
  | succ b ih =>
    intro hab hs
    by_cases ha : a = b.succ
    · rw [ha]
    · have hab' : a ≤ b.castSucc := by
        rw [Fin.le_def] at hab ⊢
        have : (a : ℕ) ≠ b.succ := fun h => ha (Fin.ext h)
        simp only [Fin.coe_castSucc, Fin.val_succ] at hab this ⊢; omega
      have hab'' : (a : ℕ) ≤ b := by rw [Fin.le_def] at hab'; simpa using hab'
      rw [hs b hab'' (by simp), ih hab' fun i h1 h2 => hs i h1 (by
        simp only [Fin.coe_castSucc, Fin.val_succ] at h2 ⊢; omega)]

/-- An object `([n], (c₁, …, cₙ))` of `Bool^⊗ → Δᵒᵖ`: `cᵢ = ⊤` stands for the point, `cᵢ = ⊥`
for the empty space. -/
structure Obj where
  /-- The object `[n]` of `Δᵒᵖ`. -/
  n : ℕ
  /-- The tuple of (−1)-truncated spaces. -/
  c : Fin n → Bool

/-- `f : [m] → [n]` underlies a morphism `x ⟶ y`: `⋀_{i ∈ [f j, f (j+1))} xᵢ ≤ y_j`. -/
def Good (x y : Obj) (f : (op ⦋x.n⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋y.n⦌) : Prop :=
  ∀ j, (∀ i, In f.unop j i → x.c i = true) → y.c j = true

theorem in_id {a : SimplexCategory} (j : Fin a.len) : In (𝟙 a) j j :=
  ⟨by simp, by simp⟩

theorem in_comp {a b c : SimplexCategory} (g : a ⟶ b) (f : b ⟶ c) {k : Fin a.len}
    {j : Fin b.len} {i : Fin c.len} (hj : In g k j) (hi : In f j i) : In (g ≫ f) k i := by
  obtain ⟨h1, h2⟩ := hj
  obtain ⟨h3, h4⟩ := hi
  have m1 : f.toOrderHom (g.toOrderHom k.castSucc) ≤ f.toOrderHom j.castSucc :=
    f.toOrderHom.monotone (by rw [Fin.le_def]; simpa using h1)
  have m2 : f.toOrderHom j.succ ≤ f.toOrderHom (g.toOrderHom k.succ) :=
    f.toOrderHom.monotone (by rw [Fin.le_def]; simp only [Fin.val_succ]; omega)
  rw [Fin.le_def] at m1 m2
  constructor
  · simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    omega
  · simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    omega

instance : Category Obj where
  Hom x y := {f : (op ⦋x.n⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋y.n⦌ // Good x y f}
  id x := ⟨𝟙 _, fun j h => h j (in_id j)⟩
  comp f g := ⟨f.1 ≫ g.1, fun k h => g.2 k fun j hj => f.2 j fun i hi => h i (in_comp _ _ hj hi)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The projection `Bool^⊗ ⥤ Δᵒᵖ`. -/
def P : Obj ⥤ SimplexCategoryᵒᵖ where
  obj x := op ⦋x.n⦌
  map f := f.1

/-- The product functor `(cᵢ) ↦ ⋀ cᵢ`. -/
def Pr : Obj ⥤ Bool where
  obj x := decide (∀ i, x.c i = true)
  map {x y} f := homOfLE (by
    rw [Bool.le_iff_imp]
    intro h
    simp only [decide_eq_true_eq] at h ⊢
    exact fun j => f.2 j fun i _ => h i)

/-- A morphism whose target labels are the products of the source labels over the intervals is
strongly coCartesian. -/
theorem isStrongCocart_of {x y : Obj} (h : x ⟶ y)
    (hy : ∀ j, y.c j = true → ∀ i, In h.1.unop j i → x.c i = true) : IsStrongCocart P h := by
  intro z g β hβ
  refine ⟨⟨β, fun k hk => g.2 k fun i hi => ?_⟩, ⟨Subtype.ext hβ, rfl⟩,
    fun h' hh => Subtype.ext hh.2⟩
  have e : g.1 = h.1 ≫ β := hβ.symm
  rw [e] at hi
  obtain ⟨hi1, hi2⟩ := hi
  change (h.1.unop.toOrderHom (β.unop.toOrderHom k.castSucc) : ℕ) ≤ i at hi1
  change (i : ℕ) < h.1.unop.toOrderHom (β.unop.toOrderHom k.succ) at hi2
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_interval h.1.unop.toOrderHom i
    (β.unop.toOrderHom k.succ) (β.unop.toOrderHom k.castSucc)
    (β.unop.toOrderHom.monotone (Fin.castSucc_le_succ k)) hi1 hi2
  refine hy j (hk j ⟨?_, ?_⟩) i ⟨hj3, hj4⟩
  · exact Fin.le_def.mp hj1
  · exact Nat.lt_of_succ_le (Fin.le_def.mp hj2)

/-- The coCartesian transport `φ_! x`, `(φ_! x)_j = ⋀_{i ∈ [φ j, φ (j+1))} xᵢ`. -/
def pushObj (x : Obj) {c : SimplexCategoryᵒᵖ} (φ : (op ⦋x.n⦌ : SimplexCategoryᵒᵖ) ⟶ c) : Obj :=
  ⟨c.unop.len, fun j => decide (∀ i, In φ.unop j i → x.c i = true)⟩

/-- The coCartesian morphism `x ⟶ φ_! x` over `φ`. -/
def pushHom (x : Obj) {c : SimplexCategoryᵒᵖ} (φ : (op ⦋x.n⦌ : SimplexCategoryᵒᵖ) ⟶ c) :
    x ⟶ pushObj x φ :=
  ⟨φ, fun _ h => by simp only [pushObj, decide_eq_true_eq]; exact h⟩

theorem isStrongCocart_pushHom (x : Obj) {c : SimplexCategoryᵒᵖ}
    (φ : (op ⦋x.n⦌ : SimplexCategoryᵒᵖ) ⟶ c) : IsStrongCocart P (pushHom x φ) :=
  isStrongCocart_of _ fun _ hj => by simp only [pushObj, decide_eq_true_eq] at hj; exact hj

/-- The total space of `S^⊗` (restricted to (−1)-truncated spaces). -/
abbrev total : SSet.{0} := nerve Obj

/-- `S^⊗ ⟶ N(Δᵒᵖ)`. -/
abbrev proj : total ⟶ deltaOpNerve.{0} := nerveMap P ≫ up (nerve SimplexCategoryᵒᵖ)

/-- A simplex of `N(Δᵒᵖ)`, read in `ULift`. -/
def dSimplex {k : ℕ} (z : ComposableArrows SimplexCategoryᵒᵖ k) : deltaOpNerve.{0} _⦋k⦌ :=
  ULift.up z

/-- The edge of `N(Obj)` given by a morphism. -/
abbrev edge {x y : Obj} (f : x ⟶ y) : total _⦋1⦌ := ComposableArrows.mk₁ f

theorem proj_edge {x y : Obj} (f : x ⟶ y) :
    proj.app _ (edge f) = ULift.up (ComposableArrows.mk₁ (P.map f)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm))

theorem pr_push_le {X Y : Obj} (h : X ⟶ Y) : Pr.obj (pushObj X (P.map h)) ≤ Pr.obj Y := by
  obtain ⟨m, -, -⟩ := isStrongCocart_pushHom X (P.map h) h (𝟙 _) (Category.comp_id _)
  exact leOfHom (Pr.map m)

theorem horn_edge_eq : horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) =
    (horn₂₀.ι₀₁).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) :=
  Subtype.ext (by decide)

theorem comp_app_apply' {A B D : SSet.{0}} (f : A ⟶ B) (g : B ⟶ D) {n : SimplexCategoryᵒᵖ}
    (x : A.obj n) : (f ≫ g).app _ x = g.app _ (f.app _ x) := rfl

theorem yonedaEquiv_symm_comp'' {A B : SSet.{0}} {n : ℕ} (x : A _⦋n⦌) (f : A ⟶ B) :
    SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (f.app _ x) :=
  SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- The target of a coCartesian edge `h` is `⋀`-equivalent to the transport along `P(h)`. -/
theorem pr_target {X Y : Obj} (h : X ⟶ Y) (hc : IsCocartesianEdge proj (edge h)) :
    Pr.obj Y = Pr.obj (pushObj X (P.map h)) := by
  refine le_antisymm ?_ (pr_push_le h)
  let g := pushHom X (P.map h)
  have w : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (edge h) =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (edge g) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  let σ : (Λ[2, 0] : SSet.{0}) ⟶ total := horn₂₀.isPushout.desc _ _ w
  let τ : Δ[2] ⟶ deltaOpNerve.{0} :=
    SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₂ (P.map h) (𝟙 (P.obj Y))))
  have hτ : ∀ i, stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm ((deltaOpNerve.{0}).δ i
      (ULift.up (ComposableArrows.mk₂ (P.map h) (𝟙 (P.obj Y))))) := fun i =>
    stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have sq : CommSq σ Λ[2, 0].ι proj τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, hτ, yonedaEquiv_symm_comp'',
        proj_edge]
      exact congrArg (fun z : ComposableArrows SimplexCategoryᵒᵖ 1 =>
        SSet.yonedaEquiv.symm (dSimplex z)) (nerve.δ₂_mk₂_eq _ _).symm
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, hτ, yonedaEquiv_symm_comp'',
        proj_edge]
      refine congrArg (fun z : ComposableArrows SimplexCategoryᵒᵖ 1 =>
        SSet.yonedaEquiv.symm (dSimplex z))
        ((nerve.δ₁_mk₂_eq _ _).trans ?_).symm
      rw [Category.comp_id]
      rfl⟩
  have hσ : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = edge h := by
    rw [horn_edge_eq, ← comp_app_apply' horn₂₀.ι₀₁ σ, horn₂₀.isPushout.inl_desc,
      SSet.yonedaEquiv_symm_app_id]
  obtain ⟨⟨l⟩⟩ := hc 0 σ τ hσ sq
  let s : ComposableArrows Obj 2 := SSet.yonedaEquiv l.l
  have hl : l.l = SSet.yonedaEquiv.symm s := (Equiv.symm_apply_apply _ _).symm
  have h01 : stdSimplex.δ 2 ≫ l.l = SSet.yonedaEquiv.symm (edge h) := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, l.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ w
  have h02 : stdSimplex.δ 1 ≫ l.l = SSet.yonedaEquiv.symm (edge g) := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, l.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ w
  rw [hl, stdSimplex.δ_comp_yonedaEquiv_symm] at h01 h02
  have e1 : Pr.obj Y = Pr.obj (s.obj 1) := by
    have := congrArg (fun t : ComposableArrows Obj 1 => Pr.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective h01)
    exact this.symm
  have e2 : Pr.obj (pushObj X (P.map h)) = Pr.obj (s.obj 2) := by
    have := congrArg (fun t : ComposableArrows Obj 1 => Pr.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective h02)
    exact this.symm
  rw [e1, e2]
  exact leOfHom (Pr.map (s.map' 1 2))

/-- Every edge of `N(Δᵒᵖ)` lifts, from any vertex over its source, to a coCartesian edge. -/
theorem cocartesianLift (x : total _⦋0⦌) (e : deltaOpNerve.{0} _⦋1⦌)
    (hx : (deltaOpNerve.{0} : SSet.{0}).δ 1 e = proj.app _ x) :
    ∃ e' : total _⦋1⦌, total.δ 1 e' = x ∧ proj.app _ e' = e ∧ IsCocartesianEdge proj e' := by
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨e⟩ := e
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hb : b = P.obj a := congrArg (fun z : deltaOpNerve.{0} _⦋0⦌ => z.down.obj 0) hx
  subst hb
  exact ⟨edge (pushHom a φ), ComposableArrows.ext₀ rfl, proj_edge _,
    isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (isStrongCocart_pushHom a φ))⟩

theorem innerFibrations_proj : innerFibrations proj := innerFibrations_nerveMap P

/-- `S^⊗ ⟶ N(Δᵒᵖ)` is a coCartesian fibration. -/
theorem isCocartesianFibration_proj : IsCocartesianFibration proj :=
  ⟨innerFibrations_proj, fun x g hg => cocartesianLift x g hg⟩

/-- Along an edge over `ρⁱ : [n] → [1]` the target has one label and `P(h)` is the interval
`[i, i + 1]`. -/
theorem rho_facts {n : ℕ} (i : Fin n) {a b : Obj} (h : a ⟶ b)
    (H : Arrow.mk (P.map h) = Arrow.mk (SimplexCategory.subinterval (n := n) i 1 (by omega)).op) :
    a.n = n ∧ b.n = 1 ∧ ∀ j : Fin b.n, (h.1.unop.toOrderHom j.castSucc : ℕ) = i ∧
      (h.1.unop.toOrderHom j.succ : ℕ) = i + 1 := by
  obtain ⟨an, ac⟩ := a
  obtain ⟨bn, bc⟩ := b
  obtain ⟨h1, h2, h3⟩ := (Arrow.mk_eq_mk_iff _ _).1 H
  have e1 : an = n := congrArg (fun c : SimplexCategoryᵒᵖ => c.unop.len) h1
  have e2 : bn = 1 := congrArg (fun c : SimplexCategoryᵒᵖ => c.unop.len) h2
  subst e1 e2
  have h3' : h.1 = (SimplexCategory.subinterval (i : ℕ) 1 (Nat.succ_le_of_lt i.2)).op :=
    h3.trans (by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])
  refine ⟨rfl, rfl, fun j => ?_⟩
  rw [h3']
  fin_cases j
  constructor
  · show ((0 : Fin 2) : ℕ) + i.1 = i.1
    omega
  · show ((1 : Fin 2) : ℕ) + i.1 = i.1 + 1
    omega

theorem arrow_eqToHom_comp' {D : Type} [Category.{0} D] {X X' Y : D} (f : X ⟶ Y) (p : X' = X) :
    Arrow.mk (eqToHom p ≫ f) = Arrow.mk f := by
  subst p; simp

theorem pr_eq_true_iff (a : Obj) : Pr.obj a = true ↔ ∀ j, a.c j = true := by
  simp [Pr]

/-- Cones of coCartesian lifts of the `ρⁱ` are `P`-relative products (the Segal condition). -/
theorem isRelProd_of {n : ℕ} {x : Obj} {X : Fin n → Obj} (f : ∀ i, x ⟶ X i) (hn : x.n = n)
    (hρ : ∀ i, Arrow.mk (P.map (f i)) =
      Arrow.mk (SimplexCategory.subinterval (n := n) i 1 (by omega)).op)
    (hpr : ∀ i, Pr.obj (X i) = Pr.obj (pushObj x (P.map (f i)))) : IsRelProd P f := by
  intro y β g hg
  refine ⟨⟨β, fun k hk => ?_⟩, ⟨rfl, fun i => Subtype.ext (hg i).symm⟩,
    fun h hh => Subtype.ext hh.1⟩
  let i : Fin n := Fin.cast hn k
  obtain ⟨-, h1, hv⟩ := rho_facts i (f i) (hρ i)
  have hall : ∀ j, (X i).c j = true := fun j => (g i).2 j fun l hl => hk l (by
    have e : (g i).1 = β ≫ (f i).1 := hg i
    have c1 : (f i).1.unop.toOrderHom j.castSucc = k.castSucc := Fin.ext (hv j).1
    have c2 : (f i).1.unop.toOrderHom j.succ = k.succ := Fin.ext (hv j).2
    rw [e] at hl
    obtain ⟨l1, l2⟩ := hl
    change (β.unop.toOrderHom ((f i).1.unop.toOrderHom j.castSucc) : ℕ) ≤ l at l1
    change (l : ℕ) < β.unop.toOrderHom ((f i).1.unop.toOrderHom j.succ) at l2
    rw [c1] at l1
    rw [c2] at l2
    exact ⟨l1, l2⟩)
  have hP := (pr_eq_true_iff _).1 ((hpr i).symm.trans ((pr_eq_true_iff _).2 hall))
  have j0 : Fin (X i).n := ⟨0, by omega⟩
  have hin : In (P.map (f i)).unop j0 k := by
    obtain ⟨v1, v2⟩ := hv j0
    constructor
    · change ((f i).1.unop.toOrderHom j0.castSucc : ℕ) ≤ k
      rw [v1]
      exact le_rfl
    · change (k : ℕ) < (f i).1.unop.toOrderHom j0.succ
      rw [v2]
      exact Nat.lt_succ_self _
  have := hP j0
  simp only [pushObj, decide_eq_true_eq] at this
  exact this k hin

/-- The Segal condition: coCartesian lifts `x → xᵢ` of the `ρⁱ` form a `proj`-limit cone. -/
theorem isDiscreteRelativeLimit_proj {n : ℕ} (x : total _⦋0⦌) (e : Fin n → total _⦋1⦌)
    (hx : proj.app _ x = deltaOpVertex n)
    (he : ∀ i, total.δ 1 (e i) = x ∧ proj.app _ (e i) = deltaOpRho n i ∧
      IsCocartesianEdge proj (e i)) :
    IsDiscreteRelativeLimit proj x e := by
  have hL : ∀ i, (e i).obj 0 = x.obj 0 := fun i => congrArg (fun s => s.obj 0) (he i).1
  let f : ∀ i, x.obj 0 ⟶ (e i).obj 1 := fun i => eqToHom (hL i).symm ≫ (e i).hom
  have he' : ∀ i, e i = ComposableArrows.mk₁ (f i) := fun i => by
    change e i = ComposableArrows.mk₁ (eqToHom (hL i).symm ≫ (e i).hom)
    rw [ComposableArrows.mk₁_eqToHom_comp]
    exact (ComposableArrows.mk₁_hom _).symm
  have hx' : x = ComposableArrows.mk₀ (x.obj 0) := ComposableArrows.ext₀ rfl
  have hn : (x.obj 0).n = n :=
    congrArg (fun s : deltaOpNerve.{0} _⦋0⦌ => (s.down.obj 0).unop.len) hx
  have hρ : ∀ i, Arrow.mk (P.map (f i)) =
      Arrow.mk (SimplexCategory.subinterval (n := n) i 1 (by omega)).op := fun i => by
    have := congrArg (fun s : deltaOpNerve.{0} _⦋1⦌ => Arrow.mk s.down.hom) (he i).2.1
    refine Eq.trans ?_ this
    simp only [f, Functor.map_comp, eqToHom_map]
    exact arrow_eqToHom_comp' _ _
  have hpr : ∀ i, Pr.obj ((e i).obj 1) = Pr.obj (pushObj (x.obj 0) (P.map (f i))) := fun i =>
    pr_target (f i) (by have := (he i).2.2; rwa [he' i] at this)
  have H := isDiscreteRelativeLimit_nerve P f (isRelProd_of f hn hρ hpr)
  have key : ∀ x' e', x' = ComposableArrows.mk₀ (x.obj 0) →
      e' = (fun i => ComposableArrows.mk₁ (f i)) → IsDiscreteRelativeLimit proj x' e' := by
    rintro _ _ rfl rfl
    exact H
  exact key x e hx' (funext he')

theorem in_rho {n : ℕ} (i : Fin n) (j : Fin 1) (l : Fin n) :
    In (SimplexCategory.subinterval (n := n) i 1 (by omega)) j l ↔ l = i := by
  fin_cases j
  constructor
  · rintro ⟨h1, h2⟩
    change ((0 : Fin 2) : ℕ) + i ≤ l at h1
    change (l : ℕ) < ((1 : Fin 2) : ℕ) + i at h2
    ext
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod] at h1 h2
    omega
  · rintro rfl
    constructor
    · change ((0 : Fin 2) : ℕ) + l ≤ l
      simp
    · change (l : ℕ) < ((1 : Fin 2) : ℕ) + l
      simp

theorem obj_ext_one {a b : Obj} (ha : a.n = 1) (hb : b.n = 1) (h : Pr.obj a = Pr.obj b) :
    a = b := by
  obtain ⟨an, ac⟩ := a
  obtain ⟨bn, bc⟩ := b
  change an = 1 at ha
  change bn = 1 at hb
  subst ha hb
  have h' : ac 0 = bc 0 := by simpa [Pr, Fin.forall_fin_one] using h
  rw [show ac = bc from funext fun j => by fin_cases j; exact h']

/-- For `c₁, …, cₙ` over `[1]`, the object `(c₁, …, cₙ)` over `[n]` with its coCartesian lifts of
the `ρⁱ`. -/
theorem exists_segal_cone (n : ℕ) (c : Fin n → total _⦋0⦌)
    (hc : ∀ i, proj.app _ (c i) = deltaOpVertex 1) :
    ∃ (x : total _⦋0⦌) (e : Fin n → total _⦋1⦌), proj.app _ x = deltaOpVertex n ∧ ∀ i,
      total.δ 1 (e i) = x ∧ total.δ 0 (e i) = c i ∧ proj.app _ (e i) = deltaOpRho n i ∧
        IsCocartesianEdge proj (e i) := by
  have hc1 : ∀ i, ((c i).obj 0).n = 1 := fun i =>
    congrArg (fun s : deltaOpNerve.{0} _⦋0⦌ => (s.down.obj 0).unop.len) (hc i)
  let x' : Obj := ⟨n, fun i => Pr.obj ((c i).obj 0)⟩
  have hobj : ∀ i : Fin n, pushObj x' (SimplexCategory.subinterval (n := n) i 1 (by omega)).op =
      (c i).obj 0 := by
    intro i
    refine obj_ext_one rfl (hc1 i) ?_
    change Pr.obj (pushObj x' (SimplexCategory.subinterval (n := n) i 1 (by omega)).op) =
      x'.c i
    rw [Bool.eq_iff_iff, pr_eq_true_iff]
    constructor
    · intro h
      have := h ⟨0, Nat.zero_lt_one⟩
      simp only [pushObj, decide_eq_true_eq] at this
      exact this i ((in_rho i _ i).2 rfl)
    · intro h j
      simp only [pushObj, decide_eq_true_eq]
      intro l hl
      rw [(in_rho i j l).1 hl]
      exact h
  exact ⟨ComposableArrows.mk₀ x', fun i => edge (pushHom x'
      (SimplexCategory.subinterval (n := n) i 1 (by omega)).op),
    ULift.ext _ _ (ComposableArrows.ext₀ rfl), fun i => ⟨ComposableArrows.ext₀ rfl,
      ComposableArrows.ext₀ (hobj i), (proj_edge _).trans rfl,
      isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ (isStrongCocart_pushHom _ _))⟩⟩

/-- `S^⊗` (restricted to (−1)-truncated spaces) is a planar ∞-operad. -/
theorem isPlanarInfinityOperad_proj : IsPlanarInfinityOperad proj :=
  ⟨innerFibrations_proj, fun x g _ hg => cocartesianLift x g hg,
    fun _ x e hx he => isDiscreteRelativeLimit_proj x e hx he,
    fun n c hc => exists_segal_cone n c hc⟩

/-- The image under a functor into `Obj` of an edge carried to a strongly coCartesian morphism is
a coCartesian edge. -/
theorem isCocartesianEdge_of_functor {D : Type} [Category.{0} D] (F : D ⥤ Obj)
    (s : ComposableArrows D 1) (hs : IsStrongCocart P (F.map s.hom)) :
    IsCocartesianEdge proj ((nerveMap F).app (op ⦋1⦌) s) := by
  have h : (nerveMap F).app (op ⦋1⦌) s = edge (F.map s.hom) := ComposableArrows.ext₁ rfl rfl (by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ hs)

/-- The unit `[n] ↦ (*, …, *)` of `S^⊗`. -/
def unitFun : SimplexCategoryᵒᵖ ⥤ Obj where
  obj c := ⟨c.unop.len, fun _ => true⟩
  map f := ⟨f, fun _ _ => rfl⟩

/-- The unit `U = Map_V(0, -)`: `(a₁, …, aₙ) ∈ ℤⁿ ↦ (Map(0, a₁), …, Map(0, aₙ))`, with
`Map(0, a) = *` if `a = 0` and `∅` otherwise. -/
def Ufun : barZ.Elements ⥤ Obj where
  obj e := ⟨e.1.unop.len, fun j => decide (e.2.1 j.succ = e.2.1 j.castSucc)⟩
  map {e e'} f := ⟨f.1, fun j hj => by
    simp only [decide_eq_true_eq] at hj ⊢
    have hv : ∀ t, e'.2.1 t =
        e.2.1 (f.1.unop.toOrderHom t) - e.2.1 (f.1.unop.toOrderHom 0) := fun t =>
      (congrArg (fun w => w.1 t) f.2).symm
    rw [hv, hv, eq_of_steps e.2.1 _ _ (f.1.unop.toOrderHom.monotone (Fin.castSucc_le_succ j))
      (fun i h1 h2 => hj i ⟨h1, h2⟩)]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end TruncSpaces

open TruncSpaces NerveTools in
/-- The unit object functor `[n] ↦ (*, …, *)` of `S^⊗`; every edge is coCartesian. -/
def truncUnitSection : MonoidalUnitSection TruncSpaces.proj where
  sec := down (nerve SimplexCategoryᵒᵖ) ≫ nerveMap unitFun
  sec_comp := rfl
  isCocartesian e := isCocartesianEdge_of_functor unitFun e.down
    (isStrongCocart_of _ fun _ _ _ _ => rfl)

open TruncSpaces NerveTools in
/-- `U = Map_V(0, -) : V^⊗ → S^⊗` for `V = (ℤ, +)`. -/
def mapFromUnit : uliftFunctor.{0}.obj (nerve barZ.Elements) ⟶ TruncSpaces.total :=
  down (nerve barZ.Elements) ≫ nerveMap Ufun

theorem mapFromUnit_proj : mapFromUnit ≫ TruncSpaces.proj = qZ := rfl

open TruncSpaces NerveTools in
/-- `U` carries a morphism over an inert map to a strongly coCartesian morphism. -/
theorem isStrongCocart_Ufun_inert {a b : barZ.Elements} (φ : a ⟶ b) (k : ℕ)
    (hk : k + b.1.unop.len ≤ a.1.unop.len) (hf : φ.1.unop = SimplexCategory.subinterval k _ hk) :
    IsStrongCocart TruncSpaces.P (Ufun.map φ) := by
  refine isStrongCocart_of _ fun j hj i hi => ?_
  change In φ.1.unop j i at hi
  rw [hf] at hi
  obtain ⟨h1, h2⟩ := hi
  change (j : ℕ) + k ≤ i at h1
  change (i : ℕ) < (j : ℕ) + 1 + k at h2
  have hj2 : b.2.1 j.succ = b.2.1 j.castSucc := of_decide_eq_true hj
  show decide _ = true
  apply decide_eq_true
  have hv : ∀ t, b.2.1 t =
      a.2.1 (φ.1.unop.toOrderHom t) - a.2.1 (φ.1.unop.toOrderHom 0) := fun t =>
    (congrArg (fun w => w.1 t) φ.2).symm
  have hj' := sub_left_inj.mp ((hv j.succ).symm.trans (hj2.trans (hv j.castSucc)))
  have a1 : φ.1.unop.toOrderHom j.succ = i.succ := Fin.ext (by
    rw [hf]; change (j : ℕ) + 1 + k = i + 1; omega)
  have a2 : φ.1.unop.toOrderHom j.castSucc = i.castSucc := Fin.ext (by
    rw [hf]; change (j : ℕ) + k = i; omega)
  exact (congrArg a.2.1 a1).symm.trans (hj'.trans (congrArg a.2.1 a2))

open TruncSpaces in
/-- `U` carries inert edges to coCartesian edges: it is lax monoidal. -/
theorem mapFromUnit_inert (e : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋1⦌)
    (he : IsPlanarInertEdge qZ e) : IsCocartesianEdge TruncSpaces.proj (mapFromUnit.app _ e) := by
  obtain ⟨k, hk, hf⟩ := he.1
  exact isCocartesianEdge_of_functor Ufun e.down (isStrongCocart_Ufun_inert e.down.hom k hk hf)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Enriched.Equivalence
