import Canon.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory
import Canon.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory.Sanity

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory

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

/-- The vertex `c` of `N(C)` (ulifted). -/
abbrev vtx (c : C) : (uliftFunctor.{0}.obj (nerve C)) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ c)

variable (F) in
/-- The discrete simplicial set on `F(c)`. -/
abbrev cst (c : C) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (F.obj c)

variable (F) in
/-- `F(c) ⟶ N(∫F)`, `x ↦` the constant simplex at `(c, x)`. -/
def constIn (c : C) : cst F c ⟶ uliftFunctor.{0}.obj (nerve F.Elements) where
  app _ := TypeCat.ofHom fun x => ULift.up ((Functor.const _).obj ⟨c, x⟩)
  naturality _ _ _ := rfl

/-- The element of `F(c)` of an object of `∫F` over `c`. -/
def toFib {c : C} (e : F.Elements) (h : e.1 = c) : F.obj c := F.map (eqToHom h) e.2

theorem mk_toFib {c : C} (e : F.Elements) (h : e.1 = c) :
    (⟨c, toFib e h⟩ : F.Elements) = e := by
  obtain ⟨d, x⟩ := e
  subst h
  simp [toFib]

theorem constIn_injective (c : C) (k : SimplexCategoryᵒᵖ) {x y : F.obj c}
    (h : (constIn F c).app k x = (constIn F c).app k y) : x = y := by
  have h1 := congrArg (fun s => s.down.obj 0) h
  change (⟨c, x⟩ : F.Elements) = ⟨c, y⟩ at h1
  exact eq_of_heq (Sigma.mk.inj h1).2

variable (F) in
/-- `F(c)` as the fibre of `N(∫F)` over `c`: the object at vertex `0`. -/
def underFun (c : C) {k : SimplexCategoryᵒᵖ} (s : (fiber (elemProj F) (vtx c)).obj k) : F.obj c :=
  toFib (((pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c))).app k s).down.obj 0)
    (Functor.congr_obj (congrArg (fun φ => (φ.app k s).down) (pullback.condition
      (f := elemProj F) (g := const (X := Δ[0]) (vtx c)))) 0)

theorem fst_eq (c : C) {k : SimplexCategoryᵒᵖ} (s : (fiber (elemProj F) (vtx c)).obj k) :
    (pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c))).app k s =
      (constIn F c).app k (underFun F c s) := by
  have hc := congrArg (fun φ => (φ.app k s).down) (pullback.condition (f := elemProj F)
    (g := const (X := Δ[0]) (vtx c)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact (mk_toFib _ _).symm

variable (F) in
/-- The fibre of `N(∫F) ⟶ N(C)` over `c` is discrete: `C_c ⟶ F(c)`. -/
def under (c : C) : fiber (elemProj F) (vtx c) ⟶ cst F c where
  app _ := TypeCat.ofHom fun s => underFun F c s
  naturality k k' θ := by
    ext s
    apply constIn_injective c k'
    change (constIn F c).app k' (underFun F c _) = (constIn F c).app k' (underFun F c s)
    rw [← fst_eq]
    exact (NatTrans.naturality_apply (pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c))) θ
      s).trans
      (by rw [fst_eq])

theorem fiberι_eq (c : C) :
    pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c)) = under F c ≫ constIn F c := by
  ext k s
  exact fst_eq c s

variable (F) in
/-- `F(c) ⟶ C_c`. -/
def unitPt (c : C) : cst F c ⟶ fiber (elemProj F) (vtx c) :=
  pullback.lift (constIn F c) (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

theorem unitPt_under (c : C) : unitPt F c ≫ under F c = 𝟙 _ := by
  ext k x
  apply constIn_injective c k
  change (constIn F c).app k (underFun F c _) = _
  rw [← fst_eq]
  change (unitPt F c ≫ pullback.fst _ _).app k x = _
  rw [unitPt, pullback.lift_fst]
  rfl

@[reassoc]
theorem under_unitPt (c : C) : under F c ≫ unitPt F c = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, unitPt, pullback.lift_fst, ← fiberι_eq, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable (F) in
/-- The fibre `C_c ≅ F(c)`. -/
def fibIso (c : C) : fiber (elemProj F) (vtx c) ≅ cst F c where
  hom := under F c
  inv := unitPt F c
  hom_inv_id := under_unitPt c
  inv_hom_id := unitPt_under c

/-- An edge of `N(∫F)` over `g : c ⟶ c'` from `(c, x)` ends at `(c', F(g) x)`. -/
theorem edge_target {c c' : C} (g : c ⟶ c') (L : ComposableArrows F.Elements 1)
    (hL : L ⋙ CategoryOfElements.π F = ComposableArrows.mk₁ g) (x : F.obj c) (x' : F.obj c')
    (h0 : L.obj 0 = ⟨c, x⟩) (h1 : L.obj 1 = ⟨c', x'⟩) : x' = F.map g x := by
  have hL' := simplex_eq L (liftSimplex (ComposableArrows.mk₁ g) (L.obj 0)
    (by rw [h0]; rfl)) (hL.trans (liftSimplex_π _ _ _).symm) (liftSimplex_obj_zero _ _ _).symm
  have h2 := (congrArg (fun L => L.obj 1) hL').symm.trans h1
  simp only [liftSimplex] at h2
  have h3 := (Sigma.mk.inj h2).2
  rw [← eq_of_heq h3]
  have key : ∀ (e : F.Elements) (h : e.1 = c), e = ⟨c, x⟩ → F.map (eqToHom h ≫ g) e.2 =
      F.map g x := by
    rintro _ h rfl
    simp
  exact key _ _ h0

/-- A coCartesian transport between discrete fibres is `F(g)` on vertices. -/
theorem transport_vertex {c c' : C} (g : c ⟶ c') {Y : SSet.{0}} (Φ₀ : Y ⟶ cst F c)
    (Φ₁ : Y ⟶ cst F c') (H : Y ⊗ Δ[1] ⟶ uliftFunctor.{0}.obj (nerve F.Elements))
    {F₀ F₁ : Y ⟶ uliftFunctor.{0}.obj (nerve F.Elements)}
    (hH : IsCocartesianTransportOver (elemProj F) (ULift.up (ComposableArrows.mk₁ g)) F₀ F₁ H)
    (h₀ : F₀ = Φ₀ ≫ constIn F c) (h₁ : F₁ = Φ₁ ≫ constIn F c') (y : Y _⦋0⦌) :
    Φ₁.app _ y = F.map g (Φ₀.app _ y) := by
  subst h₀ h₁
  let z : (Y ⊗ Δ[1]) _⦋1⦌ := (Y.map (⦋1⦌.const ⦋0⦌ 0).op y, SSet.yonedaEquiv (𝟙 Δ[1]))
  have hz (i : Fin 2) : (Y ⊗ Δ[1]).map (⦋0⦌.const ⦋1⦌ i).op z =
      (y, (const (X := Y) (stdSimplex.obj₀Equiv.symm i)).app _ y) := by
    refine Prod.ext ?_ ?_
    · change Y.map _ (Y.map _ y) = y
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (⦋0⦌.const ⦋1⦌ i ≫ ⦋1⦌.const ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply]
    · apply stdSimplex.obj₀Equiv.injective
      rfl
  have hp : (elemProj F).app _ (H.app _ z) = ULift.up (ComposableArrows.mk₁ g) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH.2.2.1 _) z).trans ?_
    let e₁ : (uliftFunctor.{0}.obj (nerve C)) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ g)
    have e := SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e₁)
    rw [Category.id_comp, Equiv.apply_symm_apply] at e
    exact e.symm
  have hv (i : Fin 2) : (H.app _ z).down.obj i =
      ((H.app _ ((Y ⊗ Δ[1]).map (⦋0⦌.const ⦋1⦌ i).op z)).down.obj 0) := by
    rw [NatTrans.naturality_apply]; rfl
  refine edge_target g (H.app _ z).down (congrArg ULift.down hp) _ _ ?_ ?_
  · rw [hv, hz]
    exact congrArg (fun s => s.down.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH.1 _) y)
  · rw [hv, hz]
    exact congrArg (fun s => s.down.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH.2.1 _) y)

end Elements

section Inner

/-- `X ≅ ULift X`, forward. -/
def up (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

/-- `X ≅ ULift X`, backward. -/
def down (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (X : SSet.{0}) : up X ≫ down X = 𝟙 X := rfl

theorem down_up (X : SSet.{0}) : down X ≫ up X = 𝟙 _ := rfl

variable {D : Type} [Category.{0} D]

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

/-- `N(∫F) ⟶ N(C)` (ulifted) is an inner fibration. -/
theorem innerFibrations_elemProj {C : Type} [Category.{0} C] (F : C ⥤ Type) :
    innerFibrations (elemProj F) := by
  have : IsIso (down (nerve F.Elements)) := ⟨up _, rfl, rfl⟩
  exact MorphismProperty.RespectsIso.precomp _ (down (nerve F.Elements)) _
    (innerFibrations_nerveMap (CategoryOfElements.π F))

end Inner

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

/-- `A^{+,⊗} = A⊗ ∘ φᵒᵖ`: `(ℤ, +)` acting on itself (GR I, Ch. 1, §3.5.6). -/
abbrev selfZ : DeltaPlusᵒᵖ ⥤ Type := DeltaPlus.toSimplex.op ⋙ barZ

/-- `A⊗ = N(∫ barZ) ⟶ N(Δᵒᵖ)`, the discrete monoidal category `(ℤ, +)`. -/
abbrev qZ : uliftFunctor.{0}.obj (nerve barZ.Elements) ⟶ deltaOpNerve.{0} := elemProj barZ

/-- `A^{+,⊗} = N(∫ selfZ) ⟶ N(Δ+ᵒᵖ)`. -/
abbrev pZ : uliftFunctor.{0}.obj (nerve selfZ.Elements) ⟶ deltaPlusOpNerve.{0} := elemProj selfZ

/-- `∫ barZ ⥤ ∫ selfZ`, over `Δ ⥤ Δ+` (`φ ∘ incl = 𝟭`). -/
def inclZ : barZ.Elements ⥤ selfZ.Elements where
  obj e := ⟨op (DeltaPlus.incl.obj e.1.unop), e.2⟩
  map f := ⟨DeltaPlus.incl.op.map f.1, f.2⟩

/-- `A⊗ ⟶ A^{+,⊗}`. -/
abbrev rZ : uliftFunctor.{0}.obj (nerve barZ.Elements) ⟶
    uliftFunctor.{0}.obj (nerve selfZ.Elements) :=
  uliftFunctor.map (nerveMap inclZ)

/-- Back from `∫ selfZ` to `∫ barZ` on objects, through `φ`. -/
def backZ (e : selfZ.Elements) : barZ.Elements := ⟨op (DeltaPlus.toSimplex.obj e.1.unop), e.2⟩

theorem inclZ_backZ (e : selfZ.Elements) (c : SimplexCategoryᵒᵖ)
    (h : e.1 = op (DeltaPlus.incl.obj c.unop)) : inclZ.obj (backZ e) = e := by
  obtain ⟨⟨a⟩, x⟩ := e
  cases a with
  | bare n => rfl
  | plusPt n => exact absurd (congrArg unop h) (by simp [DeltaPlus.incl])

theorem isPullback_rZ : IsPullback rZ qZ pZ deltaPlusIncl.{0} := by
  refine IsPullback.of_forall_isPullback_app fun k => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x; rfl
  · rintro x y ⟨h₁, h₂⟩
    apply ULift.ext
    apply simplex_eq
    · exact congrArg ULift.down h₂
    · exact congrArg (fun s => backZ (s.down.obj 0)) h₁
  · intro y z h
    have h0 : (backZ (y.down.obj 0)).1 = z.down.obj 0 :=
      congrArg (fun s : deltaPlusOpNerve.{0}.obj k =>
        op (DeltaPlus.toSimplex.obj (s.down.obj 0).unop)) h
    refine ⟨ULift.up (liftSimplex z.down _ h0), ?_, ULift.ext _ _ (liftSimplex_π _ _ _)⟩
    apply ULift.ext
    apply simplex_eq
    · exact (congrArg (fun L => L ⋙ DeltaPlus.incl.op) (liftSimplex_π z.down _ h0)).trans
        (congrArg ULift.down h).symm
    · exact (congrArg inclZ.obj (liftSimplex_obj_zero _ _ _)).trans
        (inclZ_backZ _ (z.down.obj 0) (Functor.congr_obj (congrArg ULift.down h) 0))

theorem isCocartesianFibration_pZ : IsCocartesianFibration pZ := by
  refine ⟨innerFibrations_elemProj selfZ, fun x g hg => ?_⟩
  have h : (x.down.obj 0).1 = g.down.obj 0 := (congrArg (fun s => s.down.obj 0) hg).symm
  let f : (uliftFunctor.{0}.obj (nerve selfZ.Elements)) _⦋1⦌ :=
    ULift.up (liftSimplex g.down (x.down.obj 0) h)
  have hf : pZ.app _ f = g := ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨f, ?_, hf, isCocartesianEdge_elemProj _⟩
  apply ULift.ext
  apply simplex_eq
  · have e1 := NatTrans.naturality_apply pZ (SimplexCategory.δ (1 : Fin 2)).op f
    rw [hf] at e1
    exact congrArg ULift.down (e1.trans hg)
  · exact liftSimplex_obj_zero _ _ _

/-- An isomorphism is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso' {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := by
  intro A
  let e : SimplicialCategory.sHom A X ≅ SimplicialCategory.sHom A Y :=
    { hom := eHomWhiskerLeft SSet A f
      inv := eHomWhiskerLeft SSet A (inv f)
      hom_inv_id := by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
      inv_hom_id := by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id] }
  exact (Cat.equivOfIso (hoFunctor.mapIso e)).isEquivalence_functor

/-- A map of discrete simplicial sets is its map of vertices. -/
theorem cst_app_eq {S T : Type} (f : (Functor.const SimplexCategoryᵒᵖ).obj S ⟶
    (Functor.const SimplexCategoryᵒᵖ).obj T) (k : SimplexCategoryᵒᵖ) (x : S) :
    f.app k x = f.app (op ⦋0⦌) x := by
  induction k using Opposite.rec with | op k => ?_
  exact NatTrans.naturality_apply f (k.const ⦋0⦌ 0).op x

theorem selfZ_map_val {a b : DeltaPlus} (f : a ⟶ b) (x : selfZ.obj (op b)) (j) :
    (selfZ.map f.op x).1 j = x.1 ((DeltaPlus.toSimplex.map f).toOrderHom j) -
      x.1 ((DeltaPlus.toSimplex.map f).toOrderHom 0) := rfl

/-- The sets `barZ([n])`. -/
abbrev V (n : ℕ) : Type := {v : Fin (n + 1) → ℤ // v 0 = 0}

theorem unitIncl_val (n : ℕ) (x : V (n + 1)) (j : Fin (n + 1)) :
    (selfZ.map (DeltaPlus.unitIncl n).op x).1 j = x.1 j.castSucc := by
  change x.1 j.castSucc - x.1 (0 : Fin (n + 1)).castSucc = _
  have h0 : x.1 0 = 0 := x.2
  simp [h0]

theorem segalEdge_val (n : ℕ) (x : selfZ.obj (op (.plusPt n))) :
    (selfZ.map (DeltaPlus.segalEdge n).op x).1 1 =
      x.1 (Fin.last (n + 1)) - x.1 (Fin.last n).castSucc := by
  change x.1 ((DeltaPlus.toSimplex.map (DeltaPlus.segalEdge n)).toOrderHom 1) -
    x.1 ((DeltaPlus.toSimplex.map (DeltaPlus.segalEdge n)).toOrderHom 0) = _
  rw [DeltaPlus.toSimplex_map_segalEdge]
  rfl

/-- The Segal map of `A` acting on itself on vertices: `ℤⁿ⁺¹ → ℤⁿ × ℤ`. -/
def segalFun (n : ℕ) (x : selfZ.obj (op (.plusPt n))) :
    selfZ.obj (op (.bare n)) × selfZ.obj (op (.plusPt 0)) :=
  (selfZ.map (DeltaPlus.unitIncl n).op x, selfZ.map (DeltaPlus.segalEdge n).op x)

/-- `segalFun` in coordinates. -/
def segalFun' (n : ℕ) (x : V (n + 1)) : V n × V 1 :=
  (⟨fun j => x.1 j.castSucc, x.2⟩,
    ⟨![0, x.1 (Fin.last (n + 1)) - x.1 (Fin.last n).castSucc], rfl⟩)

theorem segalFun_eq (n : ℕ) : (segalFun n : V (n + 1) → V n × V 1) = segalFun' n := by
  funext x
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) (Subtype.ext (funext fun j => ?_))
  · exact unitIncl_val n x j
  · fin_cases j
    · exact sub_self _
    · exact segalEdge_val n x

theorem segalFun'_bijective (n : ℕ) : Function.Bijective (segalFun' n) := by
  constructor
  · intro x y h
    have h1 (j : Fin (n + 1)) : x.1 j.castSucc = y.1 j.castSucc :=
      congrFun (congrArg (fun w => w.1.1) h) j
    have h2 := congrArg (fun w => w.2.1 1) h
    simp only [segalFun', Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    refine Subtype.ext (funext fun j => ?_)
    induction j using Fin.lastCases with
    | last => have := h1 (Fin.last n); linarith
    | cast j => exact h1 j
  · rintro ⟨⟨w, hw⟩, ⟨m, hm⟩⟩
    refine ⟨⟨Fin.lastCases (w (Fin.last n) + m 1) w, ?_⟩, ?_⟩
    · change Fin.lastCases (w (Fin.last n) + m 1) w (0 : Fin (n + 1)).castSucc = (0 : ℤ)
      rw [Fin.lastCases_castSucc]
      exact hw
    · refine Prod.ext (Subtype.ext (funext fun j => ?_)) (Subtype.ext (funext fun j => ?_))
      · show Fin.lastCases (motive := fun _ => ℤ) (w (Fin.last n) + m 1) w j.castSucc = w j
        exact Fin.lastCases_castSucc j
      · fin_cases j
        · exact hm.symm
        · change Fin.lastCases (motive := fun _ => ℤ) (w (Fin.last n) + m 1) w (Fin.last (n + 1))
            - Fin.lastCases (motive := fun _ => ℤ) (w (Fin.last n) + m 1) w
              (Fin.last n).castSucc = m 1
          rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          ring

theorem segalFun_bijective (n : ℕ) : Function.Bijective (segalFun n) := by
  have := segalFun'_bijective n
  rwa [← segalFun_eq] at this

/-- The Segal map on discrete fibres. -/
def segalMap (n : ℕ) : cst selfZ (op (.plusPt n)) ⟶
    cst selfZ (op (.bare n)) ⊗ cst selfZ (op (.plusPt 0)) where
  app _ := TypeCat.ofHom (segalFun n)
  naturality _ _ _ := rfl

instance (n : ℕ) : IsIso (segalMap n) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (segalMap n) fun k => ?_
  exact (isIso_iff_bijective _).2 (segalFun_bijective n)

theorem segal_pZ (n : ℕ)
    (F : fiber pZ (deltaPlusVertex (.plusPt n)) ⟶ fiber pZ (deltaPlusVertex (.bare n)))
    (G : fiber pZ (deltaPlusVertex (.plusPt n)) ⟶ fiber pZ (deltaPlusVertex (.plusPt 0)))
    (hF : ∃ H, IsCocartesianTransportOver pZ (deltaPlusEdge (DeltaPlus.unitIncl n))
      (fiberι pZ (.plusPt n)) (F ≫ fiberι pZ (.bare n)) H)
    (hG : ∃ H, IsCocartesianTransportOver pZ (deltaPlusEdge (DeltaPlus.segalEdge n))
      (fiberι pZ (.plusPt n)) (G ≫ fiberι pZ (.plusPt 0)) H) :
    IsCategoricalEquivalence (lift F G) := by
  obtain ⟨H, hH⟩ := hF
  obtain ⟨K, hK⟩ := hG
  have vF := transport_vertex (DeltaPlus.unitIncl n).op (under selfZ _) (F ≫ under selfZ _) H hH
    (fiberι_eq _) (by rw [Category.assoc, ← fiberι_eq])
  have vG := transport_vertex (DeltaPlus.segalEdge n).op (under selfZ _) (G ≫ under selfZ _) K hK
    (fiberι_eq _) (by rw [Category.assoc, ← fiberι_eq])
  have hu (x) : (under selfZ (op (.plusPt n))).app (op ⦋0⦌)
      ((unitPt selfZ (op (.plusPt n))).app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitPt_under _) _) x
  have hM : lift (unitPt selfZ _ ≫ F ≫ under selfZ _) (unitPt selfZ _ ≫ G ≫ under selfZ _) =
      segalMap n := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      ext k x
      exact (cst_app_eq _ k x).trans ((vF _).trans (congrArg _ (hu x)))
    · rw [lift_snd]
      ext k x
      exact (cst_app_eq _ k x).trans ((vG _).trans (congrArg _ (hu x)))
  have e : lift F G = (fibIso selfZ _).hom ≫
      lift (unitPt selfZ _ ≫ F ≫ under selfZ _) (unitPt selfZ _ ≫ G ≫ under selfZ _) ≫
      ((fibIso selfZ _).inv ⊗ₘ (fibIso selfZ _).inv) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [fibIso, under_unitPt_assoc, under_unitPt]
  rw [hM] at e
  rw [e]
  exact isCategoricalEquivalence_of_isIso' _

/-- `(ℤ, +)` acting on itself: GR's `A^{+,⊗} = A⊗ ∘ φᵒᵖ` for the discrete monoidal category
`A⊗ = N(∫ barZ) ⟶ N(Δᵒᵖ)` of the monoid `(ℤ, +)` (Gaitsgory–Rozenblyum, A study in derived
algebraic geometry I, Ch. 1, §3.5.6: `A` acting on itself; the module of §3.4.2).
Catalogue: ht-def-module-category. -/
def zModule : SSet.ModuleCategory qZ where
  total := uliftFunctor.{0}.obj (nerve selfZ.Elements)
  p := pZ
  restrict := rZ
  isModuleCategory := ⟨isPullback_rZ, isCocartesianFibration_pZ, segal_pZ⟩

section Transport
variable {C : Type} [Category.{0} C] {F : C ⥤ Type} {c₁ c₂ : C}

/-- The edge of `N(∫F)` named by a morphism. -/
abbrev edgeOf {x y : F.Elements} (f : x ⟶ y) : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

/-- The constant simplex at an object of `∫F`. -/
def constSimplex (e : F.Elements) (k : SimplexCategoryᵒᵖ) :
    (uliftFunctor.{0}.obj (nerve F.Elements)).obj k :=
  ULift.up ((Functor.const _).obj e)

theorem edgeOf_app_zero {x y : F.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app k a) =
        constSimplex x k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  change (ComposableArrows.mk₁ f).map (𝟙 0) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]
  exact (ComposableArrows.mk₁ f).map_id 0

theorem edgeOf_app_one {x y : F.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]).app k a) =
        constSimplex y k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  change (ComposableArrows.mk₁ f).map (𝟙 1) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]
  exact (ComposableArrows.mk₁ f).map_id 1

theorem edgeOf_proj {x y : F.Elements} (f : x ⟶ y) :
    (elemProj F).app _ (edgeOf f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π F) f)

variable (c₁ c₂) in
/-- `(x, y) ↦ o(x, y) ∈ N(∫F)`. -/
def objMap (o : F.obj c₁ → F.obj c₂ → F.Elements) :
    cst F c₁ ⊗ cst F c₂ ⟶ uliftFunctor.{0}.obj (nerve F.Elements) where
  app k := TypeCat.ofHom fun (x : F.obj c₁ × F.obj c₂) => constSimplex (o x.1 x.2) k
  naturality _ _ _ := rfl

/-- The homotopy `(F(c₁) × F(c₂)) × Δ¹ ⟶ N(∫F)` whose edge at `(a, b)` is `ε a b`. -/
def transMap (ε : F.obj c₁ → F.obj c₂ → (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    (cst F c₁ ⊗ cst F c₂) ⊗ Δ[1] ⟶ uliftFunctor.{0}.obj (nerve F.Elements) where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (ε ((fst (cst F c₁ ⊗ cst F c₂) Δ[1] ≫ fst _ _).app k x)
      ((fst (cst F c₁ ⊗ cst F c₂) Δ[1] ≫ snd _ _).app k x))).app k
      ((snd (cst F c₁ ⊗ cst F c₂) Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst (cst F c₁ ⊗ cst F c₂) Δ[1] ≫ fst _ _) θ x
    have h2 := NatTrans.naturality_apply (fst (cst F c₁ ⊗ cst F c₂) Δ[1] ≫ snd _ _) θ x
    have h3 := NatTrans.naturality_apply (snd (cst F c₁ ⊗ cst F c₂) Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (ε _ _)).app k' _ = _
    erw [h1, h2, h3]
    exact NatTrans.naturality_apply _ θ _

theorem transMap_zero {src tgt : F.obj c₁ → F.obj c₂ → F.Elements}
    (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap c₁ c₂ src := by
  ext k x
  exact edgeOf_app_zero (φ _ _) k x

theorem transMap_one {src tgt : F.obj c₁ → F.obj c₂ → F.Elements}
    (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap c₁ c₂ tgt := by
  ext k x
  exact edgeOf_app_one (φ _ _) k x

theorem transMap_proj {src tgt : F.obj c₁ → F.obj c₂ → F.Elements}
    (φ : ∀ a b, src a b ⟶ tgt a b) {d d' : C} (g : d ⟶ d')
    (hg : ∀ a b, (elemProj F).app _ (edgeOf (φ a b)) = ULift.up (ComposableArrows.mk₁ g)) :
    transMap (fun a b => edgeOf (φ a b)) ≫ elemProj F =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ g)) := by
  have h (a b) : SSet.yonedaEquiv.symm (edgeOf (φ a b)) ≫ elemProj F =
      SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ g)) := by
    rw [yonedaEquiv_symm_comp, hg]
  ext k x
  exact congrArg (fun f => f.app k ((snd (cst F c₁ ⊗ cst F c₂) Δ[1]).app k x)) (h _ _)

theorem lift_const_lift {A : SSet.{0}} (L : A ⟶ cst F c₁ ⊗ cst F c₂) (v : Δ[1] _⦋0⦌) :
    lift (𝟙 A) (const v) ≫ lift (fst _ _ ≫ L) (snd _ _) = L ≫ lift (𝟙 _) (const v) := by
  ext : 1 <;> simp

/-- The coCartesian transport along `φ`, pulled back along `L`. -/
theorem transport {src tgt : F.obj c₁ → F.obj c₂ → F.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {d d' : C} (g : d ⟶ d')
    (hg : ∀ a b, (elemProj F).app _ (edgeOf (φ a b)) = ULift.up (ComposableArrows.mk₁ g))
    {A : SSet.{0}}
    (L : A ⟶ cst F c₁ ⊗ cst F c₂) :
    IsCocartesianTransportOver (elemProj F) (ULift.up (ComposableArrows.mk₁ g))
      (L ≫ objMap c₁ c₂ src) (L ≫ objMap c₁ c₂ tgt)
      (lift (fst _ _ ≫ L) (snd _ _) ≫ transMap (fun a b => edgeOf (φ a b))) := by
  refine ⟨?_, ?_, ?_, fun _ => isCocartesianEdge_elemProj _⟩
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_zero]
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_one]
  · rw [Category.assoc, transMap_proj φ g hg, ← Category.assoc, lift_snd]
    rfl

end Transport

theorem actionEdge_val (x : selfZ.obj (op (.plusPt 1))) :
    (selfZ.map DeltaPlus.actionEdge.op x).1 1 = x.1 2 - x.1 0 := by
  change x.1 ((DeltaPlus.toSimplex.map DeltaPlus.actionEdge).toOrderHom 1) -
    x.1 ((DeltaPlus.toSimplex.map DeltaPlus.actionEdge).toOrderHom 0) = _
  rw [DeltaPlus.toSimplex_map_actionEdge]
  rfl

/-- `(a, m) ∈ A^{+,⊗}([1]+) = ℤ²`, as partial sums `(0, a, a + m)`. -/
def pairObj (a : V 1) (m : V 1) : selfZ.Elements :=
  ⟨op (.plusPt 1), (⟨![0, a.1 1, a.1 1 + m.1 1], rfl⟩ : V 2)⟩

/-- `a + m`. -/
def addZ (a m : V 1) : V 1 := ⟨![0, a.1 1 + m.1 1], rfl⟩

/-- `(a, m) ⟶ a` over `[1] → [1]+`. -/
def fstHom (a m : V 1) : pairObj a m ⟶ (⟨op (.bare 1), a⟩ : selfZ.Elements) :=
  ⟨(DeltaPlus.unitIncl 1).op, Subtype.ext (funext fun j => by
    fin_cases j
    · exact (unitIncl_val 1 _ _).trans a.2.symm
    · exact unitIncl_val 1 _ _)⟩

/-- `(a, m) ⟶ m` over the Segal map `[0]+ → [1]+`, `0 ↦ 1`. -/
def sndHom (a m : V 1) : pairObj a m ⟶ (⟨op (.plusPt 0), m⟩ : selfZ.Elements) :=
  ⟨(DeltaPlus.segalEdge 1).op, Subtype.ext (funext fun j => by
    fin_cases j
    · exact (sub_self _).trans m.2.symm
    · refine (segalEdge_val 1 _).trans ?_
      change a.1 1 + m.1 1 - a.1 1 = m.1 1
      ring)⟩

/-- `(a, m) ⟶ a + m` over the action map `[0]+ → [1]+`, `0 ↦ 0`. -/
def actHom (a m : V 1) : pairObj a m ⟶ (⟨op (.plusPt 0), addZ a m⟩ : selfZ.Elements) :=
  ⟨DeltaPlus.actionEdge.op, Subtype.ext (funext fun j => by
    fin_cases j
    · exact sub_self _
    · refine (actionEdge_val _).trans ?_
      change a.1 1 + m.1 1 - 0 = a.1 1 + m.1 1
      ring)⟩

/-- `A × M ⟶ ℤ × ℤ` on the discrete fibres. -/
abbrev underPair : fiber pZ (deltaPlusVertex (.bare 1)) ⊗ fiber pZ (deltaPlusVertex (.plusPt 0)) ⟶
    cst selfZ (op (.bare 1)) ⊗ cst selfZ (op (.plusPt 0)) :=
  lift (fst _ _ ≫ under selfZ _) (snd _ _ ≫ under selfZ _)

/-- `(a, m) ↦ a + m` on discrete fibres. -/
def addMap : cst selfZ (op (.bare 1)) ⊗ cst selfZ (op (.plusPt 0)) ⟶ cst selfZ (op (.plusPt 0))
    where
  app _ := TypeCat.ofHom fun (x : V 1 × V 1) => addZ x.1 x.2
  naturality _ _ _ := rfl

theorem fstHom_val (a m : V 1) : (fstHom a m).1 = (DeltaPlus.unitIncl 1).op := rfl

theorem tgtFst_eq : fst _ _ ≫ fiberι pZ (.bare 1) =
    underPair ≫ objMap _ _ (fun (a : V 1) (_ : V 1) => (⟨op (.bare 1), a⟩ : selfZ.Elements)) := by
  rw [show fiberι pZ (.bare 1) = _ from fiberι_eq (F := selfZ) (op (.bare 1))]
  rfl

theorem transportFst : IsCocartesianTransportOver pZ (deltaPlusEdge (DeltaPlus.unitIncl 1))
    (underPair ≫ objMap _ _ pairObj) (fst _ _ ≫ fiberι pZ (.bare 1))
    (lift (fst _ _ ≫ underPair) (snd _ _) ≫ transMap (fun a b => edgeOf (fstHom a b))) := by
  rw [tgtFst_eq]
  convert transport fstHom (DeltaPlus.unitIncl 1).op (fun a b => (edgeOf_proj _).trans
    (congrArg (fun g => ULift.up (ComposableArrows.mk₁ g)) (fstHom_val a b))) underPair using 2
  congr 1

theorem sndHom_val (a m : V 1) : (sndHom a m).1 = (DeltaPlus.segalEdge 1).op := rfl

theorem tgtSnd_eq : snd _ _ ≫ fiberι pZ (.plusPt 0) =
    underPair ≫ objMap _ _ (fun (_ : V 1) (m : V 1) => (⟨op (.plusPt 0), m⟩ : selfZ.Elements)) := by
  rw [show fiberι pZ (.plusPt 0) = _ from fiberι_eq (F := selfZ) (op (.plusPt 0))]
  rfl

theorem transportSnd : IsCocartesianTransportOver pZ (deltaPlusEdge (DeltaPlus.segalEdge 1))
    (underPair ≫ objMap _ _ pairObj) (snd _ _ ≫ fiberι pZ (.plusPt 0))
    (lift (fst _ _ ≫ underPair) (snd _ _) ≫ transMap (fun a b => edgeOf (sndHom a b))) := by
  rw [tgtSnd_eq]
  convert transport sndHom (DeltaPlus.segalEdge 1).op (fun a b => (edgeOf_proj _).trans
    (congrArg (fun g => ULift.up (ComposableArrows.mk₁ g)) (sndHom_val a b))) underPair using 2
  congr 1

theorem actHom_val (a m : V 1) : (actHom a m).1 = DeltaPlus.actionEdge.op := rfl

theorem tgtAct_eq : (underPair ≫ addMap ≫ unitPt selfZ _) ≫ fiberι pZ (.plusPt 0) =
    underPair ≫ objMap _ _ (fun (a m : V 1) => (⟨op (.plusPt 0), addZ a m⟩ : selfZ.Elements)) := by
  rw [Category.assoc, Category.assoc]
  erw [pullback.lift_fst]
  rfl

theorem transportAct : IsCocartesianTransportOver pZ (deltaPlusEdge DeltaPlus.actionEdge)
    (underPair ≫ objMap _ _ pairObj) ((underPair ≫ addMap ≫ unitPt selfZ _) ≫ fiberι pZ (.plusPt 0))
    (lift (fst _ _ ≫ underPair) (snd _ _) ≫ transMap (fun a b => edgeOf (actHom a b))) := by
  rw [tgtAct_eq]
  convert transport actHom DeltaPlus.actionEdge.op (fun a b => (edgeOf_proj _).trans
    (congrArg (fun g => ULift.up (ComposableArrows.mk₁ g)) (actHom_val a b))) underPair using 2
  congr 1

/-- The action functor `A × M ⟶ M`, `(a, m) ↦ a + m`, of `(ℤ, +)` acting on itself, with
`(a, m) ∈ A^{+,⊗}([1]+)` and its coCartesian transports over `[1] → [1]+`, `0 ↦ 1` and `0 ↦ 0`
(GR, Ch. 1, §3.4.3). The structure records the pair map, the action map and the three
coCartesian transports.
Catalogue: ht-con-action-functor. -/
def zModuleAction : SSet.ModuleAction zModule where
  pair := underPair ≫ objMap _ _ pairObj
  act := underPair ≫ addMap ≫ unitPt selfZ _
  transport_fst := ⟨_, transportFst⟩
  transport_snd := ⟨_, transportSnd⟩
  transport_act := ⟨_, transportAct⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory
