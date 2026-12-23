import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.ModelCategory

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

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

/-- Pushing an `n`-tuple along a based map, summing over fibres. -/
def push {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℕ) (j : Fin Y) : ℕ :=
  ∑ i : Fin X, if f.hom.toFun (some i) = some j then a i else 0

theorem push_id (X : FinPointed) (a : Fin X → ℕ) : push (𝟙 X) a = a := by
  funext j
  simp [push]

theorem push_comp {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ) :
    push (f ≫ g) a = push g (push f a) := by
  funext l
  have hn : g.hom.toFun none = none := g.hom.map_point
  simp only [push]
  have : ∀ k : Fin Y, (if g.hom.toFun (some k) = some l then
      ∑ i, (if f.hom.toFun (some i) = some k then a i else 0) else 0) =
      ∑ i, if g.hom.toFun (some k) = some l ∧ f.hom.toFun (some i) = some k then a i else 0 := by
    intro k
    split_ifs with h
    · exact Finset.sum_congr rfl fun i _ => by simp [h]
    · exact (Finset.sum_eq_zero fun i _ => by simp [h]).symm
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some l then a i else 0) = _
  cases h : f.hom.toFun (some i) with
  | none => simp [hn]
  | some k0 =>
    rw [Finset.sum_eq_single k0 (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp

/-- The commutative monoid `(ℕ, +)` as a Γ-set `⟨n⟩ ↦ ℕⁿ` (Segal's `HN`). -/
def natGamma : FinPointed ⥤ Type where
  obj X := Fin X → ℕ
  map f := TypeCat.ofHom (push f)
  map_id X := by ext a; exact congrFun (push_id X a) _
  map_comp f g := by ext a; exact congrFun (push_comp f g a) _

/-- `(ℕ, +)^⊗ = N(∫ HN)`. -/
abbrev natTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve natGamma.Elements)

/-- `(ℕ, +)^⊗ ⟶ N(Fin∗)`. -/
abbrev natProj : natTotal ⟶ finPointedNerve.{0} := elemProj natGamma

/-- The object `a ∈ ℕ` of the underlying category, over `⟨1⟩`. -/
def unitObj (a : ℕ) : natGamma.Elements := ⟨FinPointed.of 1, fun _ => a⟩

/-- The object `(a, b)` over `⟨2⟩`. -/
def pairObj (a b : ℕ) : natGamma.Elements := ⟨FinPointed.of 2, ![a, b]⟩

/-- The sum of the entries of an object. -/
def total (e : natGamma.Elements) : ℕ := ∑ i, e.2 i

theorem total_unitObj (a : ℕ) : total (unitObj a) = a := by
  change ∑ _i : Fin 1, a = a
  simp

theorem eq_unitObj (e : natGamma.Elements) (h : e.1 = FinPointed.of 1) :
    e = unitObj (total e) := by
  obtain ⟨X, a⟩ := e
  change X = (1 : ℕ) at h
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  fin_cases i
  exact (Fin.sum_univ_one (a : Fin 1 → ℕ)).symm

/-- The constant simplicial set on `ℕ`. -/
abbrev natConst : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj ℕ

/-- The constant `k`-simplex at an object. -/
def constSimplex (e : natGamma.Elements) (k : SimplexCategoryᵒᵖ) : natTotal.obj k :=
  ULift.up ((Functor.const _).obj e)

/-- `ℕ ⟶ (ℕ, +)^⊗`, `a ↦ a ∈ C^⊗_⟨1⟩`. -/
def unitMap : natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun a => constSimplex (unitObj a) k
  naturality _ _ _ := rfl

theorem unitMap_proj : unitMap ≫ natProj = toUnit _ ≫ const (finStarVertex 1) := by
  ext k a
  rfl

theorem fst_underlying (k : SimplexCategoryᵒᵖ) (u : (underlyingCategory natProj).obj k) :
    (underlyingι natProj).app k u =
      constSimplex (unitObj (total (((underlyingι natProj).app k u).down.obj 0))) k := by
  have hc := congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natProj)
    (g := const (X := Δ[0]) (finStarVertex.{0} 1)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact eq_unitObj _ (Functor.congr_obj hc 0)

/-- The edge of `(ℕ, +)^⊗` named by a morphism. -/
abbrev edgeOf {x y : natGamma.Elements} (f : x ⟶ y) : natTotal _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

theorem edgeOf_app_zero {x y : natGamma.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app k a) =
        constSimplex x k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  exact (ComposableArrows.mk₁ f).map_id 0

theorem edgeOf_app_one {x y : natGamma.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]).app k a) =
        constSimplex y k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  exact (ComposableArrows.mk₁ f).map_id 1

theorem edgeOf_proj {x y : natGamma.Elements} (f : x ⟶ y) :
    natProj.app _ (edgeOf f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π natGamma) f)

/-- `ρ : C ⟶ ℕ`: the underlying category of `(ℕ, +)^⊗` is the discrete category on `ℕ`. -/
def under : underlyingCategory natProj ⟶ natConst where
  app k := TypeCat.ofHom fun u => total (((underlyingι natProj).app k u).down.obj 0)
  naturality k k' θ := by
    ext u
    change total (((underlyingι natProj).app k' ((underlyingCategory natProj).map θ u)).down.obj 0)
      = total (((underlyingι natProj).app k u).down.obj 0)
    rw [NatTrans.naturality_apply, fst_underlying k u]
    exact total_unitObj _

theorem underlyingι_eq : underlyingι natProj = under ≫ unitMap := by
  ext k u
  exact fst_underlying k u

/-- `(a, b) ↦ (a, b) ∈ C^⊗_⟨2⟩`. -/
def pairMap : natConst ⊗ natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun x => constSimplex (pairObj x.1 x.2) k
  naturality _ _ _ := rfl

/-- `(a, b) ↦ a + b`. -/
def addMap : natConst ⊗ natConst ⟶ natConst where
  app _ := TypeCat.ofHom fun (x : ℕ × ℕ) => x.1 + x.2
  naturality _ _ _ := rfl

/-- `(a, b) ↦ a + b ∈ C`. -/
def tensorMap : natConst ⊗ natConst ⟶ underlyingCategory natProj :=
  pullback.lift (addMap ≫ unitMap) (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

/-- The homotopy `(C × C) × Δ¹ ⟶ C^⊗` whose edge at `(a, b)` is `ε a b`. -/
def transMap (ε : ℕ → ℕ → natTotal _⦋1⦌) : (natConst ⊗ natConst) ⊗ Δ[1] ⟶ natTotal where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (ε ((fst (natConst ⊗ natConst) Δ[1] ≫ fst _ _).app k x)
      ((fst (natConst ⊗ natConst) Δ[1] ≫ snd _ _).app k x))).app k
      ((snd (natConst ⊗ natConst) Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst (natConst ⊗ natConst) Δ[1] ≫ fst _ _) θ x
    have h2 := NatTrans.naturality_apply (fst (natConst ⊗ natConst) Δ[1] ≫ snd _ _) θ x
    have h3 := NatTrans.naturality_apply (snd (natConst ⊗ natConst) Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (ε _ _)).app k' _ = natTotal.map θ _
    erw [h1, h2, h3]
    exact NatTrans.naturality_apply _ θ _

/-- The constant map `(a, b) ↦ o a b`. -/
def objMap (o : ℕ → ℕ → natGamma.Elements) : natConst ⊗ natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun (x : ℕ × ℕ) => constSimplex (o x.1 x.2) k
  naturality _ _ _ := rfl

theorem transMap_zero {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap src := by
  ext k x
  exact edgeOf_app_zero (φ _ _) k x

theorem transMap_one {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap tgt := by
  ext k x
  exact edgeOf_app_one (φ _ _) k x

theorem transMap_proj {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : ∀ a b, natProj.app _ (edgeOf (φ a b)) = finStarEdge g) :
    transMap (fun a b => edgeOf (φ a b)) ≫ natProj =
      snd _ _ ≫ SSet.yonedaEquiv.symm (finStarEdge g) := by
  have h (a b : ℕ) : SSet.yonedaEquiv.symm (edgeOf (φ a b)) ≫ natProj =
      SSet.yonedaEquiv.symm (finStarEdge g) := by
    rw [yonedaEquiv_symm_comp, hg]
  ext k x
  exact congrArg (fun f => f.app k ((snd (natConst ⊗ natConst) Δ[1]).app k x)) (h _ _)

theorem lift_const_lift {A : SSet.{0}} (L : A ⟶ natConst ⊗ natConst) (v : Δ[1] _⦋0⦌) :
    lift (𝟙 A) (const v) ≫ lift (fst _ _ ≫ L) (snd _ _) = L ≫ lift (𝟙 _) (const v) := by
  ext : 1 <;> simp

/-- The coCartesian transport along `φ`, pulled back along `L`. -/
theorem transport {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : ∀ a b, natProj.app _ (edgeOf (φ a b)) = finStarEdge g)
    {A : SSet.{0}} (L : A ⟶ natConst ⊗ natConst) :
    IsCocartesianTransport natProj (finStarEdge g) (L ≫ objMap src) (L ≫ objMap tgt)
      (lift (fst _ _ ≫ L) (snd _ _) ≫ transMap (fun a b => edgeOf (φ a b))) := by
  refine ⟨?_, ?_, ?_, fun _ => isCocartesianEdge_elemProj _⟩
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_zero]
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_one]
  · rw [Category.assoc, transMap_proj φ g hg, ← Category.assoc, lift_snd]

/-- `ρ¹ : (a, b) ⟶ a` over `⟨2⟩ → ⟨1⟩`. -/
def fstHom (a b : ℕ) : pairObj a b ⟶ unitObj a :=
  ⟨FinPointed.proj 2 0, by
    funext j
    fin_cases j
    change push (FinPointed.proj 2 0) ![a, b] 0 = a
    simp [push, FinPointed.proj, FinPointed.ofPartial]⟩

/-- `ρ² : (a, b) ⟶ b` over `⟨2⟩ → ⟨1⟩`. -/
def sndHom (a b : ℕ) : pairObj a b ⟶ unitObj b :=
  ⟨FinPointed.proj 2 1, by
    funext j
    fin_cases j
    change push (FinPointed.proj 2 1) ![a, b] 0 = b
    simp [push, FinPointed.proj, FinPointed.ofPartial]⟩

/-- The multiplication `(a, b) ⟶ a + b` over the fold `⟨2⟩ → ⟨1⟩`. -/
def addHom (a b : ℕ) : pairObj a b ⟶ unitObj (a + b) :=
  ⟨FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0, by
    funext j
    fin_cases j
    change push (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0) ![a, b] 0 = a + b
    simp [push, FinPointed.ofPartial, Fin.sum_univ_two]⟩

/-- `(x, y) ↦ (ρ x, ρ y)`. -/
abbrev underPair : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶
    natConst ⊗ natConst :=
  lift (fst _ _ ≫ under) (snd _ _ ≫ under)

/-- The tensor functor of the symmetric monoidal category `(ℕ, +)^⊗`: `(a, b)` over `⟨2⟩`, and
`a ⊗ b = a + b`. -/
def inhabitant_TensorFunctor : TensorFunctor natProj where
  pair := underPair ≫ objMap pairObj
  tensor := underPair ≫ tensorMap
  transport_fst := ⟨_, by
    have h := transport fstHom (FinPointed.proj 2 0) (fun a b => edgeOf_proj _) underPair
    convert h using 1
    rw [underlyingι_eq]
    ext k x
    rfl⟩
  transport_snd := ⟨_, by
    have h := transport sndHom (FinPointed.proj 2 1) (fun a b => edgeOf_proj _) underPair
    convert h using 1
    rw [underlyingι_eq]
    ext k x
    rfl⟩
  transport_tensor := ⟨_, by
    have h := transport addHom (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)
      (fun a b => edgeOf_proj _) underPair
    convert h using 1
    rw [Category.assoc, tensorMap, pullback.lift_fst]
    ext k x
    rfl⟩

/-- The multiplication `x₁x₂ : ⟨2⟩ → ⟨1⟩` of `Assoc^⊗` (Lurie, *Higher Algebra*, Definition
4.1.1.6): the fold map of `Fin∗`, with the fibre over `1` ordered `(1, 2)`. -/
def assMul : Ass.Hom 2 1 :=
  ⟨FinPointed.ofPartial fun _ => some 0, fun _ => [0, 1], fun _ => by decide, fun i j => by
    simp only [show i ∈ ([0, 1] : List (Fin 2)) by fin_cases i <;> decide, true_iff]
    exact congrArg some (Subsingleton.elim _ _)⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

end
