import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal
import Mathlib.GroupTheory.Perm.Fin

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Tate.Diagonal

open Fin.NatCast in
/-- The rotation `finRotate (n+1)` moves `i` by `k` under its `k`-th power. -/
theorem finRotate_pow_apply (n k : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1) ^ k) i = i + (k : Fin (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ,
      add_assoc]

open Fin.NatCast in
/-- The regular free `C_n`-set (`n ≥ 2`): `C_n = ⟨finRotate n⟩` acting on `Fin n` by rotation,
freely and transitively, with the single orbit `Fin 1`. -/
def regularFreeOrbit (n : ℕ) :
    SSet.FreeOrbitPresentation (FinPointed.cyclicGroup.{0} (n + 2)) (n + 2) 1 where
  act := FinPointed.cyclicRotation (n + 2)
  free g i h := by
    obtain ⟨⟨σ, hσ⟩⟩ := g
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers).2 hσ
    have hi : finRotate (n + 2) i ≠ i := by
      rw [← Equiv.Perm.mem_support, support_finRotate]
      exact Finset.mem_univ _
    have h1 : finRotate (n + 2) ^ k = 1 := (isCycle_finRotate.pow_eq_one_iff' hi).2 h
    exact ULift.ext _ _ (Subtype.ext h1)
  orbit _ := 0
  orbit_surjective j := ⟨0, Subsingleton.elim _ _⟩
  orbit_eq_iff i j := by
    refine ⟨fun _ => ⟨ULift.up ⟨finRotate (n + 2) ^ (j - i).val,
      Subgroup.npow_mem_zpowers _ _⟩, ?_⟩, fun _ => rfl⟩
    change (finRotate (n + 2) ^ (j - i).val) i = j
    rw [finRotate_pow_apply, Fin.cast_val_eq_self, add_sub_cancel]

/-- The regular free `C_3`-set `C_3`: rotation of `Fin 3`, one orbit. -/
def regularFreeOrbitThree :
    SSet.FreeOrbitPresentation (FinPointed.cyclicGroup.{0} 3) 3 1 :=
  regularFreeOrbit 1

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

/-- The object `(a, …, a)` over `⟨n⟩`. -/
def tupleObj (n a : ℕ) : natGamma.Elements := ⟨FinPointed.of n, fun _ => a⟩

section Power
variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n))

/-- The permutation `ρ g` of `⟨n⟩`. -/
abbrev permMap (g : G) : FinPointed.of n ⟶ FinPointed.of n :=
  (FinPointed.permFunctor ρ).map (X := SingleObj.star G) (Y := SingleObj.star G) g

theorem push_perm (g : G) (a : ℕ) :
    push (permMap ρ g) (fun _ : Fin n => a) = fun _ => a := by
  funext j
  change ∑ i : Fin n, (if some (ρ g i) = some j then a else 0) = a
  simp [← Equiv.eq_symm_apply]

theorem push_fold (a : ℕ) : push (FinPointed.fold n) (fun _ : Fin n => a) = fun _ => n * a := by
  funext j
  change ∑ _i : Fin n, (if some (0 : Fin 1) = some j then a else 0) = n * a
  simp [Subsingleton.elim (0 : Fin 1) j]

theorem push_proj (i : Fin n) (a : ℕ) :
    push (FinPointed.proj n i) (fun _ : Fin n => a) = fun _ => a := by
  funext j
  change ∑ k : Fin n, (if (if k = i then some (0 : Fin 1) else none) = some j then a else 0) = a
  simp [Subsingleton.elim (0 : Fin 1) j]

theorem perm_fold (g : G) : permMap ρ g ≫ FinPointed.fold n =
    FinPointed.fold n :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by cases x <;> rfl))

/-- `g ↦ ((a, …, a) ⟶ (a, …, a))`: the permutation action lifted to `(ℕ, +)^⊗`. -/
def tupleFunctor (a : ℕ) : SingleObj G ⥤ natGamma.Elements where
  obj _ := tupleObj n a
  map g := ⟨(FinPointed.permFunctor ρ).map g, push_perm ρ g a⟩
  map_id _ := CategoryOfElements.ext _ _ _ ((FinPointed.permFunctor ρ).map_id _)
  map_comp f g := CategoryOfElements.ext _ _ _ ((FinPointed.permFunctor ρ).map_comp f g)

/-- `BG × ℕ ⟶ (ℕ, +)^⊗`, `(∗, a) ↦ (a, …, a)`, `g` acting by `ρ g`. -/
def tupleMap : nerve (SingleObj G) ⊗ natConst ⟶ natTotal where
  app _ := TypeCat.ofHom fun x => ULift.up (x.1 ⋙ tupleFunctor ρ x.2)
  naturality _ _ _ := rfl

/-- `ℕ ⟶ ℕ`, `a ↦ n · a`. -/
def mulMap (n : ℕ) : natConst ⟶ natConst where
  app _ := TypeCat.ofHom fun (a : ℕ) => n * a
  naturality _ _ _ := rfl

/-- `ℕ ⟶ C`, `a ↦ a ∈ C^⊗_⟨1⟩`. -/
def unitLift : natConst ⟶ underlyingCategory natProj :=
  pullback.lift unitMap (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

/-- The fold `⟨n⟩ ⟶ ⟨1⟩` as an arrow of `Fin∗`, with `G` acting on its source by `ρ`. -/
def foldBase : SingleObj G ⥤ ComposableArrows FinPointed 1 where
  obj _ := ComposableArrows.mk₁ (FinPointed.fold n)
  map g := ComposableArrows.homMk₁ ((FinPointed.permFunctor ρ).map g) (𝟙 _)
    (by rw [Category.comp_id]; exact (perm_fold ρ g).symm)
  map_id _ := ComposableArrows.hom_ext₁ ((FinPointed.permFunctor ρ).map_id _) rfl
  map_comp f g := ComposableArrows.hom_ext₁ ((FinPointed.permFunctor ρ).map_comp f g)
    (Category.comp_id _).symm

/-- A functor to `∫ HN` from a functor to `Fin∗` and a compatible choice of elements. -/
def liftElements {D : Type} [Category.{0} D] (P : D ⥤ FinPointed)
    (v : ∀ d, Fin (P.obj d) → ℕ) (hv : ∀ {d d' : D} (f : d ⟶ d'), push (P.map f) (v d) = v d') :
    D ⥤ natGamma.Elements where
  obj d := ⟨P.obj d, v d⟩
  map f := ⟨P.map f, hv f⟩
  map_id d := CategoryOfElements.ext _ _ _ (P.map_id d)
  map_comp f g := CategoryOfElements.ext _ _ _ (P.map_comp f g)

theorem foldBase_push₀₀ (g : G) (φ : (0 : Fin 2) ⟶ 0) (a : ℕ) :
    push (((foldBase ρ).map (X := SingleObj.star G) (Y := SingleObj.star G) g).app 0 ≫
      (ComposableArrows.mk₁ (FinPointed.fold n)).map φ)
      (fun _ => a) = fun _ => a := by
  change push (permMap ρ g ≫ 𝟙 _) _ = _
  rw [Category.comp_id]
  exact push_perm ρ g a

theorem foldBase_push₀₁ (g : G) (φ : (0 : Fin 2) ⟶ 1) (a : ℕ) :
    push (((foldBase ρ).map (X := SingleObj.star G) (Y := SingleObj.star G) g).app 0 ≫
      (ComposableArrows.mk₁ (FinPointed.fold n)).map φ)
      (fun _ => a) = fun _ => n * a := by
  change push (permMap ρ g ≫ FinPointed.fold n) (fun _ : Fin n => a) = _
  rw [perm_fold, push_fold]
  rfl

theorem foldBase_push₁₁ (g : G) (φ : (1 : Fin 2) ⟶ 1) (a : ℕ) :
    push (((foldBase ρ).map (X := SingleObj.star G) (Y := SingleObj.star G) g).app 1 ≫
      (ComposableArrows.mk₁ (FinPointed.fold n)).map φ)
      (fun _ => a) = fun _ => a := by
  change push (𝟙 _ ≫ 𝟙 _) _ = _
  rw [Category.comp_id]
  exact push_id _ _

theorem foldBase_push (a : ℕ) {d d' : SingleObj G × Fin 2} (f : d ⟶ d') :
    push ((Functor.uncurry.obj (foldBase ρ)).map f) (fun _ => ![a, n * a] d.2) =
      fun _ => ![a, n * a] d'.2 := by
  obtain ⟨⟨⟩, i⟩ := d
  obtain ⟨⟨⟩, j⟩ := d'
  obtain ⟨g, φ⟩ := f
  have hij : i ≤ j := leOfHom φ
  fin_cases i <;> fin_cases j
  · exact foldBase_push₀₀ ρ g φ a
  · exact foldBase_push₀₁ ρ g φ a
  · exact absurd hij (by decide)
  · exact foldBase_push₁₁ ρ g φ (n * a)

/-- The fold homotopy `(a, …, a) ⟶ n · a`, `G`-equivariantly. -/
def foldFunctor (a : ℕ) : SingleObj G × Fin 2 ⥤ natGamma.Elements :=
  liftElements (Functor.uncurry.obj (foldBase ρ)) (fun d _ => ![a, n * a] d.2)
    (foldBase_push ρ a)

/-- `(BG × ℕ) × Δ¹ ⟶ (ℕ, +)^⊗`: at `(∗, a)` the fold `(a, …, a) ⟶ n · a`. -/
def foldMap : (nerve (SingleObj G) ⊗ natConst) ⊗ Δ[1] ⟶ natTotal where
  app _ := TypeCat.ofHom fun x => ULift.up
    (x.1.1.prod' (stdSimplex.asOrderHom x.2).monotone.functor ⋙ foldFunctor ρ x.1.2)
  naturality _ _ _ := rfl

/-- `ℕ ⟶ (ℕ, +)^⊗`, `a ↦ o a`. -/
def objMap1 (o : ℕ → natGamma.Elements) : natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun (a : ℕ) => constSimplex (o a) k
  naturality _ _ _ := rfl

/-- The homotopy `ℕ × Δ¹ ⟶ (ℕ, +)^⊗` whose edge at `a` is `ε a`. -/
def transMap1 (ε : ℕ → natTotal _⦋1⦌) : natConst ⊗ Δ[1] ⟶ natTotal where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (ε ((fst natConst Δ[1]).app k x))).app k ((snd natConst Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst natConst Δ[1]) θ x
    have h2 := NatTrans.naturality_apply (snd natConst Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (ε _)).app k' _ = natTotal.map θ _
    erw [h1, h2]
    exact NatTrans.naturality_apply _ θ _

omit [Group G] in
/-- The coCartesian transport along `φ`, pulled back along `L`. -/
theorem transport1 {src tgt : ℕ → natGamma.Elements} (φ : ∀ a, src a ⟶ tgt a)
    {l m : ℕ} (g : FinPointed.of l ⟶ FinPointed.of m)
    (hg : ∀ a, natProj.app _ (edgeOf (φ a)) = finStarEdge g)
    {A : SSet.{0}} (L : A ⟶ natConst) :
    IsCocartesianTransport natProj (finStarEdge g) (L ≫ objMap1 src) (L ≫ objMap1 tgt)
      (lift (fst _ _ ≫ L) (snd _ _) ≫ transMap1 (fun a => edgeOf (φ a))) := by
  refine ⟨?_, ?_, ?_, fun _ => isCocartesianEdge_elemProj _⟩
  · ext k x
    exact edgeOf_app_zero (φ (L.app k x)) k x
  · ext k x
    exact edgeOf_app_one (φ (L.app k x)) k x
  · have h (a : ℕ) : SSet.yonedaEquiv.symm (edgeOf (φ a)) ≫ natProj =
        SSet.yonedaEquiv.symm (finStarEdge g) := by
      rw [yonedaEquiv_symm_comp, hg]
    ext k x
    exact congrArg (fun f => f.app k ((snd A Δ[1]).app k x)) (h _)

omit [Group G] in
/-- `ρⁱ : (a, …, a) ⟶ a` over `⟨n⟩ → ⟨1⟩`. -/
def projHom (i : Fin n) (a : ℕ) : tupleObj n a ⟶ unitObj a :=
  ⟨FinPointed.proj n i, push_proj i a⟩

omit [Group G] in
theorem elem_map_eq {X Y : natGamma.Elements} (f g : X ⟶ Y) (h₁ : X = X) (h₂ : Y = Y)
    (h : f.1 = g.1) : f = eqToHom h₁ ≫ g ≫ eqToHom h₂ := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact CategoryOfElements.ext _ _ _ h

omit [Group G] in
theorem finPointed_map_eq {X Y : FinPointed} (f g : X ⟶ Y) (h₁ : X = X) (h₂ : Y = Y)
    (h : f = g) : f = eqToHom h₁ ≫ g ≫ eqToHom h₂ := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, h]

theorem tupleMap_star :
    lift (const (nerveEquiv.symm (SingleObj.star G))) (𝟙 (underlyingCategory natProj)) ≫
      (nerve (SingleObj G) ◁ under) ≫ tupleMap ρ = under ≫ objMap1 (tupleObj n) := by
  ext k a
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j φ => ?_)
  exact elem_map_eq _ _ _ _ ((FinPointed.permFunctor ρ).map_id _)

theorem foldMap_zero :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((nerve (SingleObj G) ◁ under) ▷ Δ[1]) ≫ foldMap ρ =
      (nerve (SingleObj G) ◁ under) ≫ tupleMap ρ := by
  ext k x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j φ => ?_)
  refine elem_map_eq _ _ _ _ ?_
  change permMap ρ _ ≫ 𝟙 _ = _
  exact Category.comp_id _

theorem foldMap_one :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      ((nerve (SingleObj G) ◁ under) ▷ Δ[1]) ≫ foldMap ρ =
      snd _ _ ≫ under ≫ mulMap n ≫ unitMap := by
  ext k x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j φ => ?_)
  refine elem_map_eq _ _ _ _ ?_
  change 𝟙 _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The equivariant `n`-fold power `X ↦ X^{⊗n}` of `(ℕ, +)^⊗`, `G` permuting the factors
through `ρ`: `tuple` is `a ↦ (a, …, a)` over `⟨n⟩`, `tensor` is `a ↦ n · a`. -/
def natPower : EquivariantTensorProduct natProj ρ (fun _ => 𝟙 (underlyingCategory natProj)) where
  tuple := (nerve (SingleObj G) ◁ under) ≫ tupleMap ρ
  tensor := snd _ _ ≫ under ≫ mulMap n ≫ unitLift
  invariant _ _ := rfl
  tuple_proj := by
    ext k x
    rfl
  tuple_equiv _ _ := isCocartesianEdge_elemProj _
  componentTransport i :=
    lift (fst _ _ ≫ under) (snd _ _) ≫ transMap1 (fun a => edgeOf (projHom i a))
  componentTransport_spec i := by
    have h := transport1 (projHom i) (FinPointed.proj n i) (fun a => edgeOf_proj _) under
    convert h using 1
    · exact tupleMap_star ρ
    · rw [Category.id_comp, underlyingι_eq]
      rfl
  foldTransport := ((nerve (SingleObj G) ◁ under) ▷ Δ[1]) ≫ foldMap ρ
  foldTransport_spec := ⟨by
      exact foldMap_zero ρ, by
      rw [Category.assoc, Category.assoc, Category.assoc, unitLift, pullback.lift_fst]
      exact foldMap_one ρ, fun b => ⟨by
        apply ULift.ext
        refine ComposableArrows.ext₁ rfl rfl ?_
        refine finPointed_map_eq _ _ _ _ ?_
        change permMap ρ _ ≫ FinPointed.fold n = _
        exact perm_fold ρ _, isCocartesianEdge_elemProj _⟩⟩

/-- For the trivial action the tuple `(∗, a) ↦ (a, …, a)` ignores the `BG` coordinate. -/
theorem tupleMap_one_trivial :
    (nerve (SingleObj G) ◁ under) ≫ tupleMap (1 : G →* Equiv.Perm (Fin n)) =
      snd _ _ ≫ lift (const (baseVertex G)) (𝟙 _) ≫ (nerve (SingleObj G) ◁ under) ≫
        tupleMap (1 : G →* Equiv.Perm (Fin n)) := by
  ext k x
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j φ => ?_)
  refine elem_map_eq _ _ _ _ ?_
  exact InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by cases y <;> rfl))

end Power

/-- The `C_3`-equivariant cube `X ↦ X^{⊗3}` of `(ℕ, +)^⊗`, `C_3` rotating the three factors:
`a ↦ (a, a, a) ↦ 3a`. -/
def inhabitant_EquivariantTensorProduct :
    EquivariantTensorProduct natProj (FinPointed.cyclicRotation.{0} 3)
      (fun _ => 𝟙 (underlyingCategory natProj)) :=
  natPower (FinPointed.cyclicRotation 3)

section NerveToolsSection

open MonoidalClosed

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

/-- `X ≅ ULift X`, the inverse direction. -/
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

end NerveToolsSection

section NatSymmetricMonoidal

open NerveTools

/-- `(ℕ, +)^⊗ ⟶ N(Fin∗)` is the nerve of `π : ∫ HN ⥤ Fin∗`, read through `ULift`. -/
theorem natProj_eq : natProj = down (nerve natGamma.Elements) ≫
    (nerveMap (CategoryOfElements.π natGamma) ≫ up (nerve FinPointed)) := by
  ext k x
  rfl

/-- Inner fibrations are stable under precomposition with `down`. -/
theorem innerFibrations_down_comp {X S : SSet.{0}} {p : X ⟶ S} (h : innerFibrations p) :
    innerFibrations (down X ≫ p) := by
  intro A B i hi
  refine ⟨fun {σ τ} sq => ?_⟩
  have sq' : CommSq (σ ≫ down X) i p τ := ⟨(Category.assoc _ _ _).trans sq.w⟩
  obtain ⟨⟨l⟩⟩ := (h i hi).sq_hasLift sq'
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk (l.l ≫ up X)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, down_up, Category.comp_id])
    (by rw [Category.assoc, ← Category.assoc (up X), up_down, Category.id_comp, l.fac_right]))

/-- Discrete relative limits are stable under precomposition with `down`. -/
theorem isDiscreteRelativeLimit_down_comp {X S : SSet.{0}} {p : X ⟶ S}
    {x : (uliftFunctor.{0}.obj X) _⦋0⦌} {n : ℕ} {e : Fin n → (uliftFunctor.{0}.obj X) _⦋1⦌}
    (h : IsDiscreteRelativeLimit p x.down fun i => (e i).down) :
    IsDiscreteRelativeLimit (down X ≫ p) x e := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨ω, h1, h2, h3⟩ := h k (ω₀ ≫ down X) (fun i => σ i ≫ down X) τ₀ τ
    (fun v hv => congrArg ULift.down (hω v hv)) (fun i => congrArg ULift.down (hσe i))
    (fun i m s t ht => congrArg ULift.down (hσω i m s t ht))
    (hτ₀.trans (Category.assoc _ _ _).symm) (fun i => (hτ i).trans (Category.assoc _ _ _).symm)
    hττ
  refine ⟨ω ≫ up X, by rw [← Category.assoc, h1, Category.assoc, down_up, Category.comp_id],
    by rw [Category.assoc, ← Category.assoc (up X), up_down, Category.id_comp, h2], fun i => ?_⟩
  obtain ⟨σ', h1', h2', h3'⟩ := h3 i
  exact ⟨σ' ≫ up X, by rw [← Category.assoc, h1', Category.assoc, down_up, Category.comp_id],
    by rw [Category.assoc, ← Category.assoc (up X), up_down, Category.id_comp, h2'],
    by rw [← Category.assoc, h3']⟩

/-- The object `(v₀, …, vₙ₋₁)` over `⟨n⟩`. -/
abbrev elemOf (n : ℕ) (v : Fin n → ℕ) : natGamma.Elements := ⟨FinPointed.of n, v⟩

theorem push_proj_apply {n : ℕ} (j : Fin n) (a : Fin n → ℕ) (k : Fin 1) :
    push (FinPointed.proj n j) a k = a j := by
  change ∑ l : Fin n, (if (if l = j then some (0 : Fin 1) else none) = some k then a l else 0) =
    a j
  simp [Subsingleton.elim (0 : Fin 1) k]

/-- The Segal condition: in `∫ HN`, arrows `x ⟶ yᵢ` over the `ρⁱ : ⟨n⟩ ⟶ ⟨1⟩` form a
`π`-relative product cone. -/
theorem relProd_nat {n : ℕ} (v : Fin n → ℕ) {w : Fin n → Fin 1 → ℕ}
    (f : ∀ i, elemOf n v ⟶ elemOf 1 (w i))
    (hf : ∀ i, (f i).1 = FinPointed.proj n i) :
    IsRelProd (CategoryOfElements.π natGamma) f := by
  intro y β g hg
  have hv : push β y.2 = v := by
    funext (j : Fin n)
    have e1 : push (g j).1 y.2 = w j := (g j).2
    have e2 : push (f j).1 v = w j := (f j).2
    have hgj : (g j).1 = β ≫ FinPointed.proj n j := by rw [← hf j]; exact hg j
    rw [hgj] at e1
    replace e1 : push (FinPointed.proj n j) (push β y.2) = w j :=
      (push_comp (Y := FinPointed.of n) β (FinPointed.proj n j) y.2).symm.trans e1
    rw [hf j] at e2
    have := congrFun (e1.trans e2.symm) 0
    rwa [push_proj_apply, push_proj_apply] at this
  exact ⟨⟨β, hv⟩, ⟨rfl, fun i => CategoryOfElements.ext _ _ _ (hg i).symm⟩,
    fun h hh => CategoryOfElements.ext _ _ _ hh.1⟩

/-- Every edge of `N(Fin∗)` out of the image of a vertex lifts to `(ℕ, +)^⊗`. -/
theorem natProj_lift (x : natTotal _⦋0⦌) (g : finPointedNerve.{0} _⦋1⦌)
    (hg : finPointedNerve.{0}.δ 1 g = natProj.app _ x) :
    ∃ f : natTotal _⦋1⦌, natTotal.δ 1 f = x ∧ natProj.app _ f = g ∧
      IsCocartesianEdge natProj f := by
  obtain ⟨x⟩ := x
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hb : b = a.1 := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  subst hb
  exact ⟨edgeOf (⟨φ, rfl⟩ : a ⟶ ⟨c, push φ a.2⟩), ULift.ext _ _ (ComposableArrows.ext₀ rfl),
    edgeOf_proj _, isCocartesianEdge_elemProj _⟩

/-- The coCartesian lifts `x ⟶ xᵢ` of the `ρⁱ` form a `natProj`-limit cone. -/
theorem natProj_relLim (n : ℕ) (x : natTotal _⦋0⦌) (e : Fin n → natTotal _⦋1⦌)
    (hx : natProj.app _ x = finStarVertex n)
    (he : ∀ i, natTotal.δ 1 (e i) = x ∧
      natProj.app _ (e i) = finStarEdge (FinPointed.proj n i)) :
    IsDiscreteRelativeLimit natProj x e := by
  obtain ⟨x⟩ := x
  obtain ⟨⟨X, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hX : X = n := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => (z.down.obj 0 : ℕ)) hx
  subst hX
  have key : ∀ i, ∃ (w : Fin 1 → ℕ)
      (f : elemOf X v ⟶ elemOf 1 w),
      f.1 = FinPointed.proj X i ∧ e i = ULift.up (ComposableArrows.mk₁ f) := by
    intro i
    obtain ⟨h1, h2⟩ := he i
    generalize e i = ε at h1 h2 ⊢
    obtain ⟨ε⟩ := ε
    obtain ⟨b, ⟨C, w⟩, φ, rfl⟩ := ComposableArrows.mk₁_surjective ε
    have hb : b = elemOf X v := congrArg (fun z : natTotal _⦋0⦌ => z.down.obj 0) h1
    subst hb
    have h2' := (edgeOf_proj φ).symm.trans h2
    have hC : C = FinPointed.of 1 :=
      congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 1 : ℕ)) h2'
    subst hC
    exact ⟨w, φ, arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom)
      h2'), rfl⟩
  choose w f hf he' using key
  obtain rfl : e = fun i => ULift.up (ComposableArrows.mk₁ (f i)) := funext he'
  rw [natProj_eq]
  exact isDiscreteRelativeLimit_down_comp
    (isDiscreteRelativeLimit_nerve (CategoryOfElements.π natGamma) f (relProd_nat v f hf))

/-- `ρⁱ : (a₀, …, aₙ₋₁) ⟶ aᵢ` over `⟨n⟩ → ⟨1⟩`. -/
def projElem {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    elemOf n a ⟶ unitObj (a i) :=
  ⟨FinPointed.proj n i, funext fun k => push_proj_apply i a k⟩

/-- Objects `c₁, …, cₙ` over `⟨1⟩` are the targets of the `ρⁱ` out of `(c₁, …, cₙ)`. -/
theorem natProj_segal (n : ℕ) (c : Fin n → natTotal _⦋0⦌)
    (hc : ∀ i, natProj.app _ (c i) = finStarVertex 1) :
    ∃ (x : natTotal _⦋0⦌) (e : Fin n → natTotal _⦋1⦌), natProj.app _ x = finStarVertex n ∧
      ∀ i, natTotal.δ 1 (e i) = x ∧ natTotal.δ 0 (e i) = c i ∧
        natProj.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
          IsCocartesianEdge natProj (e i) := by
  let a : Fin n → ℕ := fun i => total ((c i).down.obj 0)
  refine ⟨ULift.up (ComposableArrows.mk₀ (elemOf n a)), fun i => edgeOf (projElem a i),
    rfl, fun i => ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ?_, edgeOf_proj (projElem a i),
      isCocartesianEdge_elemProj _⟩⟩
  have h1 : (c i).down.obj 0 = unitObj (a i) :=
    eq_unitObj _ (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i))
  exact ULift.ext _ _ (ComposableArrows.ext₀ h1.symm)

/-- `(ℕ, +)^⊗ ⟶ N(Fin∗)` is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_natProj : IsSymmetricMonoidalInfinityCategory natProj := by
  have hi : innerFibrations natProj := by
    rw [natProj_eq]
    exact innerFibrations_down_comp (innerFibrations_nerveMap _)
  exact ⟨⟨hi, natProj_lift⟩, hi, fun x g _ hx => natProj_lift x g hx,
    fun n x e hx he => natProj_relLim n x e hx fun i => ⟨(he i).1, (he i).2.1⟩, natProj_segal⟩

end NatSymmetricMonoidal

/-- The functor `I : (S, (X_s)_{s ∈ S̄}) ↦ ⊗_{s ∈ S̄} X_s` (Nikolaus–Scholze, pp. 76–77) on the
symmetric monoidal category `(ℕ, +)^⊗`, at a finite free `C_2`-set with two orbits
(`S = C_2 ⊔ C_2`, `S̄ = {1, 2}`), for the family `X₁ = X₂ = X` (`A = C`): `a ↦ (a, a) ↦ a + a`,
with `C_2` acting trivially on the factors. -/
def inhabitant_OrbitTensorProduct :
    SSet.OrbitTensorProduct natProj (FinPointed.cyclicGroup.{0} 2) (m := 2)
      (fun _ => 𝟙 (underlyingCategory natProj)) :=
  { natPower (1 : FinPointed.cyclicGroup.{0} 2 →* Equiv.Perm (Fin 2)) with
    symmetricMonoidal := isSymmetricMonoidal_natProj
    tuple_trivial := tupleMap_one_trivial }
