import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic
import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic.Sanity

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Enriched.Basic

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

/-- `Δ[0]` has one simplex in each degree. -/
theorem stdSimplex_zero_ext (n : SimplexCategory) (a b : (Δ[0] : SSet.{0}).obj (op n)) :
    a = b :=
  SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem mem_largestWith_zero {X : SSet.{0}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌}
    (h : R s) : s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hs (t : (Δ[0] : SSet.{0}) _⦋0⦌) : (SSet.yonedaEquiv.symm s).app _ t = s := by
    rw [stdSimplex_zero_ext _ t (SSet.yonedaEquiv (𝟙 _)), ← yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  refine (show Subcomplex.range (SSet.yonedaEquiv.symm s) ≤ Subcomplex.largestWith X 0 R from
    le_sSup ?_) (op ⦋0⦌) ⟨SSet.yonedaEquiv (𝟙 _), hs _⟩
  rintro _ ⟨t, rfl⟩
  rw [hs]
  exact h

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A S C : SSet.{0}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
theorem toHom_vertexOfHom {A S C : SSet.{0}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- `Δ[0]` is a Kan complex. -/
instance kanComplex_stdSimplex_zero : (Δ[0] : SSet.{0}).KanComplex := by
  have : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance

/-- The unit algebra of `(ℤ, +)` as a `Δ_Sᵒᵖ`-algebra on the point: `Δ_{*}ᵒᵖ → Δᵒᵖ → V^⊗`. -/
def zUnitAlgebra : (enrichedCategoriesOn (Δ[0] : SSet.{0}) qZ) _⦋0⦌ :=
  ⟨vertexOfHom (operatorsOnSpace Δ[0] ≫ unitSection) (by
      rw [Category.assoc, unitSection_qZ, Category.comp_id]),
    mem_largestWith_zero
    (R := fun v => ∀ e, IsPlanarInertEdge (operatorsOnSpace (Δ[0] : SSet.{0})) e →
      IsPlanarInertEdge qZ ((relativeFunctorSpace.toHom v).app _ e))
    fun e he => by rw [toHom_vertexOfHom]; exact ⟨he.1, isCocartesianEdge_elemProj _⟩⟩

/-- `[0]_V` for the discrete monoidal category `V = (ℤ, +)`: the one-object V-∞-category on the
unit `0` with its (unique) associative algebra structure, whose endomorphism object is the unit
(Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Example 2.4.6). -/
def zUnitCategory : CategoricalAlgebraOnSpace qZ :=
  ⟨Δ[0], inferInstance, zUnitAlgebra⟩

/-- The identity V-functor `[0]_V ⟶ [0]_V` for `V = (ℤ, +)`: the identity of the space of objects
and the constant transformation at the unit algebra (Gepner–Haugseng, p. 17). -/
def zUnitCategoryId : zUnitCategory.Hom zUnitCategory where
  map := 𝟙 _
  trans := fst _ _ ≫ zUnitCategory.toHom
  trans_zero := by rw [ι₀_fst_assoc]
  trans_one := by rw [ι₁_fst_assoc, SSet.operatorsOnSpaceMap_id, Category.id_comp]
  trans_over := by rw [Category.assoc, CategoricalAlgebraOnSpace.toHom_comp_proj]

/-- `[0]_V` is the unit V-∞-category: a point of objects, every edge to a coCartesian edge. -/
theorem isUnit_zUnitCategory : zUnitCategory.IsUnit :=
  ⟨⟨Iso.refl _⟩, fun _ => isCocartesianEdge_elemProj _⟩

/-- The object `[0]_V ⟶ [0]_V` (the identity V-functor) of the one-object V-∞-category `[0]_V`
for `V = (ℤ, +)` (Gepner–Haugseng, Definition 5.1.1). -/
def zUnitObject : zUnitCategory.Object :=
  ⟨zUnitCategory, isUnit_zUnitCategory, zUnitCategoryId⟩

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

/-- `ULift X ≅ X`. -/
def downIso (X : SSet.{0}) : uliftFunctor.{0}.obj X ≅ X where
  hom := NerveTools.down X
  inv := NerveTools.up X

/-- `qZ` is an inner fibration (it is the nerve of a functor). -/
theorem innerFibrations_qZ : innerFibrations qZ := by
  have : IsIso (NerveTools.down (nerve barZ.Elements)) := ⟨NerveTools.up _, rfl, rfl⟩
  exact MorphismProperty.RespectsIso.precomp _ (NerveTools.down (nerve barZ.Elements)) _
    (NerveTools.innerFibrations_nerveMap (CategoryOfElements.π barZ))

/-- Relative limit cones transfer along an isomorphism of total spaces. -/
theorem isDiscreteRelativeLimit_precomp {O O' S : SSet.{0}} (i : O' ≅ O) (p : O ⟶ S)
    (x : O' _⦋0⦌) {n : ℕ} (e : Fin n → O' _⦋1⦌)
    (h : IsDiscreteRelativeLimit p (i.hom.app _ x) (fun j => i.hom.app _ (e j))) :
    IsDiscreteRelativeLimit (i.hom ≫ p) x e := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨ω, h1, h2, h3⟩ := h k (ω₀ ≫ i.hom) (fun j => σ j ≫ i.hom) τ₀ τ
    (fun v hv => congrArg (i.hom.app _) (hω v hv)) (fun j => congrArg (i.hom.app _) (hσe j))
    (fun j m s t ht => congrArg (i.hom.app _) (hσω j m s t ht))
    (by rw [hτ₀, Category.assoc]) (fun j => by rw [hτ j, Category.assoc]) hττ
  refine ⟨ω ≫ i.inv, by rw [← Category.assoc, h1, Category.assoc, i.hom_inv_id,
    Category.comp_id], by rw [Category.assoc, i.inv_hom_id_assoc, h2], fun j => ?_⟩
  obtain ⟨σ', a, b, c⟩ := h3 j
  exact ⟨σ' ≫ i.inv, by rw [← Category.assoc, a, Category.assoc, i.hom_inv_id,
    Category.comp_id], by rw [Category.assoc, i.inv_hom_id_assoc, b], by rw [← Category.assoc, c]⟩

/-- The Segal coordinates of `barZ`: `ρⁱ(v) = (0, v(i+1) - v(i))`. -/
theorem barZ_rho_val {n : ℕ} (i : Fin n) (v : barZ.obj (op ⦋n⦌)) :
    (barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op v).1 1 =
      v.1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - v.1 ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
  have e1 : ((SimplexCategory.subinterval (n := n) i 1 (by omega)).toOrderHom 1 : Fin (n + 1)) =
      ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
    ext
    show ((1 : Fin 2) : ℕ) + i.1 = i.1 + 1
    omega
  have e0 : ((SimplexCategory.subinterval (n := n) i 1 (by omega)).toOrderHom 0 : Fin (n + 1)) =
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
    ext
    show ((0 : Fin 2) : ℕ) + i.1 = i.1
    omega
  change v.1 _ - v.1 _ = _
  rw [← e1, ← e0]
  rfl

/-- The Segal maps of `barZ` are injective: `v ∈ ℤⁿ` is determined by its `n` coordinates. -/
theorem barZ_segal_inj {n : ℕ} (u v : barZ.obj (op ⦋n⦌))
    (h : ∀ i : Fin n, barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op u =
      barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op v) : u = v := by
  have key : ∀ (j : ℕ) (hj : j < n + 1), u.1 ⟨j, hj⟩ = v.1 ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; exact u.2.trans v.2.symm
    | succ j ih =>
      intro hj
      have h1 : u.1 ⟨j + 1, hj⟩ - u.1 ⟨j, Nat.lt_of_succ_lt hj⟩ =
          v.1 ⟨j + 1, hj⟩ - v.1 ⟨j, Nat.lt_of_succ_lt hj⟩ :=
        (barZ_rho_val ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u).symm.trans
          ((congrArg (fun w => w.1 1) (h ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).trans
            (barZ_rho_val ⟨j, Nat.lt_of_succ_lt_succ hj⟩ v))
      have h2 := ih (Nat.lt_of_succ_lt hj)
      linarith
  exact Subtype.ext (funext fun j => key j.1 j.2)

/-- The Segal injectivity of `barZ`, for maps only equal to the `ρⁱ` as arrows. -/
theorem barZ_segal_inj' {n : ℕ} {c : SimplexCategoryᵒᵖ} (hc : c = op ⦋n⦌)
    {d : Fin n → SimplexCategoryᵒᵖ} (φ : ∀ i, c ⟶ d i)
    (hφ : ∀ i, Arrow.mk (φ i) =
      Arrow.mk (SimplexCategory.subinterval (n := n) i 1 (by omega)).op)
    (u v : barZ.obj c) (h : ∀ i, barZ.map (φ i) u = barZ.map (φ i) v) : u = v := by
  subst hc
  refine barZ_segal_inj u v fun i => ?_
  obtain ⟨h1, h2, h3⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hφ i)
  have h4 := h i
  rw [h3] at h4
  simp only [eqToHom_refl, Category.id_comp, FunctorToTypes.map_comp_apply] at h4
  have h5 := congrArg (barZ.map (eqToHom h2)) h4
  simpa only [← FunctorToTypes.map_comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] using h5

/-- In `∫F`, a cone whose legs are jointly injective on fibres is a `π`-relative product. -/
theorem isRelProd_elements {C : Type} [Category.{0} C] {F : C ⥤ Type} {n : ℕ} {x : F.Elements}
    {X : Fin n → F.Elements} (f : ∀ i, x ⟶ X i)
    (hinj : ∀ u v : F.obj x.1, (∀ i, F.map (f i).1 u = F.map (f i).1 v) → u = v) :
    NerveTools.IsRelProd (CategoryOfElements.π F) f := by
  intro y β g hg
  have hβ : F.map β y.2 = x.2 := hinj _ _ fun i =>
    (FunctorToTypes.map_comp_apply F β (f i).1 y.2).symm.trans
      ((congrArg (fun φ => F.map φ y.2) (hg i).symm).trans ((g i).2.trans (f i).2.symm))
  refine ⟨⟨β, hβ⟩, ⟨rfl, fun i => CategoryOfElements.ext _ _ _ (hg i).symm⟩,
    fun h hh => CategoryOfElements.ext _ _ _ hh.1⟩

/-- Every edge of `N(Δᵒᵖ)` lifts, from any vertex over its source, to a coCartesian edge. -/
theorem exists_lift_qZ (x : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋0⦌)
    (g : deltaOpNerve.{0} _⦋1⦌) (hg : deltaOpNerve.δ 1 g = qZ.app _ x) :
    ∃ f, (uliftFunctor.{0}.obj (nerve barZ.Elements)).δ 1 f = x ∧ qZ.app _ f = g ∧
      IsCocartesianEdge qZ f := by
  have h : (x.down.obj 0).1 = g.down.obj 0 := (congrArg (fun s => s.down.obj 0) hg).symm
  let f : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋1⦌ :=
    ULift.up (liftSimplex g.down (x.down.obj 0) h)
  have hf : qZ.app _ f = g := ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨f, ?_, hf, isCocartesianEdge_elemProj _⟩
  apply ULift.ext
  apply simplex_eq
  · have e1 := NatTrans.naturality_apply qZ (SimplexCategory.δ (1 : Fin 2)).op f
    rw [hf] at e1
    exact congrArg ULift.down (e1.trans hg)
  · exact liftSimplex_obj_zero _ _ _

theorem arrow_eqToHom_comp {D : Type} [Category.{0} D] {X X' Y : D} (f : X ⟶ Y) (p : X' = X) :
    Arrow.mk (eqToHom p ≫ f) = Arrow.mk f := by
  subst p; simp

/-- The Segal condition: coCartesian lifts `x → xᵢ` of the `ρⁱ` form a `qZ`-limit cone. -/
theorem isDiscreteRelativeLimit_qZ {n : ℕ} (x : (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋0⦌)
    (e : Fin n → (uliftFunctor.{0}.obj (nerve barZ.Elements)) _⦋1⦌)
    (hx : qZ.app _ x = deltaOpVertex n)
    (he : ∀ i, (uliftFunctor.{0}.obj (nerve barZ.Elements)).δ 1 (e i) = x ∧
      qZ.app _ (e i) = deltaOpRho n i) :
    IsDiscreteRelativeLimit qZ x e := by
  have hL : ∀ i, (e i).down.obj 0 = x.down.obj 0 := fun i =>
    congrArg (fun s => s.down.obj 0) (he i).1
  let f : ∀ i, x.down.obj 0 ⟶ (e i).down.obj 1 := fun i =>
    eqToHom (hL i).symm ≫ (e i).down.hom
  have hc : (x.down.obj 0).1 = op ⦋n⦌ := congrArg (fun s => s.down.obj 0) hx
  have H := NerveTools.isDiscreteRelativeLimit_nerve (CategoryOfElements.π barZ) f
    (isRelProd_elements f fun u v huv => barZ_segal_inj' hc (fun i => (f i).1) (fun i => by
      have := congrArg (fun s => Arrow.mk s.down.hom) (he i).2
      refine Eq.trans ?_ this
      simp only [f, CategoryOfElements.comp_val, eqToHom_val']
      exact arrow_eqToHom_comp _ _) u v huv)
  refine isDiscreteRelativeLimit_precomp (downIso _)
    (nerveMap (CategoryOfElements.π barZ) ≫ NerveTools.up _) x e ?_
  have e1 : (downIso _).hom.app _ x = ComposableArrows.mk₀ (x.down.obj 0) :=
    ComposableArrows.ext₀ rfl
  have e2 : (fun i => (downIso _).hom.app _ (e i)) = fun i => ComposableArrows.mk₁ (f i) :=
    funext fun i => by
      change (e i).down = ComposableArrows.mk₁ (eqToHom (hL i).symm ≫ (e i).down.hom)
      rw [ComposableArrows.mk₁_eqToHom_comp]
      exact (ComposableArrows.mk₁_hom _).symm
  rw [e1, e2]
  exact H

/-- The partial sums `[n] → ℤ` of `a : Fin n → ℤ`. -/
def partialSums {n : ℕ} (a : Fin n → ℤ) : barZ.obj (op ⦋n⦌) :=
  ⟨fun j => ∑ l ∈ Finset.range j.1, if h : l < n then a ⟨l, h⟩ else 0, by simp⟩

theorem partialSums_rho {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    (barZ.map (SimplexCategory.subinterval (n := n) i 1 (by omega)).op (partialSums a)).1 1 =
      a i := by
  rw [barZ_rho_val]
  simp [partialSums, Finset.sum_range_succ, i.2]

/-- The element of `barZ(c)` of an object of `∫ barZ` over `c`. -/
def toFibZ {c : SimplexCategoryᵒᵖ} (e : barZ.Elements) (h : e.1 = c) : barZ.obj c :=
  barZ.map (eqToHom h) e.2

theorem mk_toFibZ {c : SimplexCategoryᵒᵖ} (e : barZ.Elements) (h : e.1 = c) :
    (⟨c, toFibZ e h⟩ : barZ.Elements) = e := by
  obtain ⟨d, x⟩ := e
  subst h
  simp [toFibZ]

/-- `(ℤ, +)` is a planar ∞-operad: `qZ : N(∫ barZ) ⟶ N(Δᵒᵖ)` satisfies the Segal conditions. -/
theorem isPlanarInfinityOperad_qZ : IsPlanarInfinityOperad qZ := by
  refine ⟨innerFibrations_qZ, fun x g _ hg => exists_lift_qZ x g hg,
    fun n x e hx he => isDiscreteRelativeLimit_qZ x e hx fun i => ⟨(he i).1, (he i).2.1⟩,
    fun n c hc => ?_⟩
  have hc1 : ∀ i, ((c i).down.obj 0).1 = op ⦋1⦌ := fun i =>
    congrArg (fun s => s.down.obj 0) (hc i)
  let a : Fin n → ℤ := fun i => (toFibZ ((c i).down.obj 0) (hc1 i)).1 1
  let x' : barZ.Elements := ⟨op ⦋n⦌, partialSums a⟩
  refine ⟨ULift.up (ComposableArrows.mk₀ x'),
    fun i => ULift.up (liftSimplex (deltaOpRho.{0} n i).down x' rfl),
    ULift.ext _ _ (ComposableArrows.ext₀ rfl), fun i => ⟨?_, ?_,
      ULift.ext _ _ (liftSimplex_π _ _ _), isCocartesianEdge_elemProj _⟩⟩
  · exact ULift.ext _ _ (ComposableArrows.ext₀ (liftSimplex_obj_zero _ _ _))
  · refine ULift.ext _ _ (ComposableArrows.ext₀ ?_)
    refine Eq.trans ?_ (mk_toFibZ ((c i).down.obj 0) (hc1 i))
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    fin_cases j
    · exact ((barZ.map _ _).2).trans (toFibZ ((c i).down.obj 0) (hc1 i)).2.symm
    · exact (partialSums_rho a i).trans rfl

/-- `(ℤ, +)` is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCocartesianFibration_qZ : IsCocartesianFibration qZ :=
  ⟨innerFibrations_qZ, fun x g hg => exists_lift_qZ x g hg⟩

/-- An object of `Algcat,co`: the discrete monoidal category `V = (ℤ, +)` (a monoidal ∞-category
`V^⊗ = N(∫ barZ) ⟶ N(Δᵒᵖ)`, the bar construction of the monoid `ℤ`) with the V-∞-category
`[0]_V` (Gepner–Haugseng, Definition 4.3.8, on Example 2.4.6). -/
def zMonoidalCategoricalAlgebra : MonoidalCategoricalAlgebra.{0} where
  proj := qZ
  monoidal := ⟨isPlanarInfinityOperad_qZ, isCocartesianFibration_qZ⟩
  cat := zUnitCategory

end HT.Witnesses.AlgebraicTopology.Quasicategory.Enriched.Basic
