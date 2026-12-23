/-
The prism pushing a chain to its last object.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Elements

/-!
# The prism of a chain

For a chain `b` of objects of `I` the prism `prismBase b` goes from the chain at time `0` to its
last object at time `1`.  Arrows out of it have sources which compose with the chain, and arrows
out of the last object give arrows out of the prism.  A map of the prism to the nerve of `I` is
determined by its values over the boundary and at time `1`, if it is trivial at the last vertex.

## Main results

* `InfinityCat.Rectification.prismBase`, `toSources`, `prismPush`.
* `InfinityCat.Rectification.prism_hom_ext`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {k : ℕ}

/-- A chain of arrows with its sources moved along a natural transformation. -/
def reSource {d : ℕ} {d' : ComposableArrows I d} (c : ComposableArrows (Arrow I) d)
    (τ : d' ⟶ c ⋙ Arrow.leftFunc) : ComposableArrows (Arrow I) d where
  obj l := Arrow.mk (τ.app l ≫ (c.obj l).hom)
  map {l l'} g := Arrow.homMk (d'.map g) (c.map g).right (by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (c.obj l').hom) (τ.naturality g)).trans ((Category.assoc _ _ _).trans
        ((congrArg (τ.app l ≫ ·) (Arrow.w (c.map g))).trans (Category.assoc _ _ _).symm))))
  map_id l := Arrow.hom_ext _ _ (d'.map_id l) (congrArg (fun φ => φ.right) (c.map_id l))
  map_comp g h := Arrow.hom_ext _ _ (d'.map_comp g h)
    (congrArg (fun φ => φ.right) (c.map_comp g h))

/-- Equal chains agree on arrows up to transport. -/
theorem eqToHom_naturality {d : ℕ} {F G : ComposableArrows I d} (h : F = G) {l l' : Fin (d + 1)}
    (g : l ⟶ l') :
    F.map g ≫ eqToHom (Functor.congr_obj h l') = eqToHom (Functor.congr_obj h l) ≫ G.map g := by
  subst h
  simp

/-- Two chains of arrows with the same sources and targets agree when their arrows do. -/
theorem chain_ext {d : ℕ} {c c' : ComposableArrows (Arrow I) d}
    (hl : c ⋙ Arrow.leftFunc = c' ⋙ Arrow.leftFunc)
    (hr : c ⋙ Arrow.rightFunc = c' ⋙ Arrow.rightFunc)
    (hh : ∀ l, (c.obj l).hom = eqToHom (Functor.congr_obj hl l) ≫ (c'.obj l).hom ≫
      eqToHom (Functor.congr_obj hr l).symm) : c = c' := by
  refine CategoryTheory.Functor.ext (fun l => Arrow.ext (Functor.congr_obj hl l)
    (Functor.congr_obj hr l) (hh l)) fun l l' g => ?_
  refine Arrow.hom_ext _ _ ?_ ?_
  · refine (Functor.congr_hom hl g).trans ?_
    exact (congrArg₂ (fun a b => a ≫ (c'.map g).left ≫ b) (arrow_eqToHom_left _)
      (arrow_eqToHom_left _)).symm
  · refine (Functor.congr_hom hr g).trans ?_
    exact (congrArg₂ (fun a b => a ≫ (c'.map g).right ≫ b) (arrow_eqToHom_right _)
      (arrow_eqToHom_right _)).symm

/-- The vertex of the chain under a vertex of the prism. -/
def prismVertex (e : Fin 2) (a : Fin (k + 1)) : Fin (k + 1) :=
  if e = 0 then a else Fin.last k

/-- The vertices under the prism grow with it. -/
theorem prismVertex_mono {e e' : Fin 2} {a a' : Fin (k + 1)} (he : e ≤ e') (ha : a ≤ a') :
    prismVertex e a ≤ prismVertex e' a' := by
  fin_cases e <;> fin_cases e' <;> simp_all [prismVertex, Fin.le_last]

/-- The vertices under the prism lie between the given ones and the last. -/
theorem le_prismVertex (e : Fin 2) (a : Fin (k + 1)) : a ≤ prismVertex e a := by
  fin_cases e <;> simp [prismVertex, Fin.le_last]

/-- The vertices under a simplex of the prism. -/
def prismMonotone {Δ : SimplexCategoryᵒᵖ} (z : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).obj Δ) :
    Fin (Δ.unop.len + 1) →o Fin (k + 1) where
  toFun l := prismVertex (stdSimplex.asOrderHom z.2 l) (stdSimplex.asOrderHom z.1 l)
  monotone' _ _ h := prismVertex_mono ((stdSimplex.asOrderHom z.2).monotone h)
    ((stdSimplex.asOrderHom z.1).monotone h)

/-- The prism from a chain to its last object. -/
def prismBase (b : ComposableArrows I k) : (Δ[k] : SSet.{u}) ⊗ Δ[1] ⟶ nerve I where
  app _ := ↾fun z ↦ b.whiskerLeft (prismMonotone z).monotone.functor
  naturality _ _ _ := rfl

/-- At time `0` the prism is the chain. -/
theorem ι₀_prismBase (b : ComposableArrows I k) :
    ι₀ ≫ prismBase b = SSet.yonedaEquiv.symm b :=
  rfl

/-- The transformation from the chain into the sources of arrows out of the prism. -/
def toSources (b : ComposableArrows I k) {Δ : SimplexCategoryᵒᵖ}
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).obj Δ) (c : ComposableArrows (Arrow I) Δ.unop.len)
    (h : b.whiskerLeft (prismMonotone z).monotone.functor = c ⋙ Arrow.leftFunc) :
    b.whiskerLeft (stdSimplex.asOrderHom z.1).monotone.functor ⟶ c ⋙ Arrow.leftFunc where
  app l := b.map (homOfLE (le_prismVertex (stdSimplex.asOrderHom z.2 l)
    (stdSimplex.asOrderHom z.1 l))) ≫ eqToHom (Functor.congr_obj h l)
  naturality l l' g := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _) ?_).trans
      ((Category.assoc _ _ _).trans ((congrArg
        (b.map (homOfLE (le_prismVertex (stdSimplex.asOrderHom z.2 l)
          (stdSimplex.asOrderHom z.1 l))) ≫ ·) (eqToHom_naturality h g)).trans
            (Category.assoc _ _ _).symm)))
    exact (b.map_comp _ _).symm.trans (b.map_comp
      (homOfLE (le_prismVertex (stdSimplex.asOrderHom z.2 l) (stdSimplex.asOrderHom z.1 l)))
      ((prismMonotone z).monotone.functor.map g))

/-- The transformation from the vertices under the prism to the last object. -/
def toLast (b : ComposableArrows I k) {Δ : SimplexCategoryᵒᵖ}
    (z : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).obj Δ)
    (c : ComposableArrows (Under (b.obj (Fin.last k))) Δ.unop.len) :
    b.whiskerLeft (prismMonotone z).monotone.functor ⟶
      (c ⋙ underArrow (b.obj (Fin.last k))) ⋙ Arrow.leftFunc where
  app l := b.map (homOfLE (Fin.le_last _))
  naturality l l' g := by
    show b.map (homOfLE _) ≫ b.map (homOfLE _) = b.map (homOfLE _) ≫ 𝟙 _
    rw [Category.comp_id, ← b.map_comp]
    rfl

/-- Arrows out of the last object give arrows out of the prism. -/
def prismPush (b : ComposableArrows I k) :
    ((Δ[k] : SSet.{u}) ⊗ Δ[1]) ⊗ nerve (Under (b.obj (Fin.last k))) ⟶
      (arrOver (prismBase b) : SSet.{u}) where
  app _ := ↾fun z ↦ ⟨(z.1, reSource (z.2 ⋙ underArrow _) (toLast b z.1 z.2)), rfl⟩
  naturality _ _ _ := rfl

/-- Maps into the nerve of a category agreeing on edges are equal. -/
theorem nerve_hom_ext {X : SSet.{u}} {f g : X ⟶ nerve I}
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h₀ : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v := fun v => by
    rw [← δ_comp_σ_self_apply (i := 0) v, δ_naturality_apply, δ_naturality_apply, h]
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨⟨m⟩⟩ := Δ
  have key : ∀ (a b : Fin (m + 1)) (hab : a ≤ b),
      (nerve I).map (SimplexCategory.mkOfLe a b hab).op (f.app _ x) =
        (nerve I).map (SimplexCategory.mkOfLe a b hab).op (g.app _ x) := fun a b hab => by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h]
  refine ComposableArrows.ext (fun i => ?_) fun i hi => ?_
  · exact congrArg (fun c : ComposableArrows I 1 => c.left) (key i i le_rfl)
  · change i < m at hi
    exact Functor.congr_hom
      (key ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.le_def.2 (Nat.le_succ i)))
      (homOfLE (Fin.zero_le (1 : Fin 2)))

/-- A triangle of the nerve is determined by its first and last edges. -/
theorem nerve_triangle_ext {t t' : (nerve I) _⦋2⦌} (h₂ : (nerve I).δ 2 t = (nerve I).δ 2 t')
    (h₀ : (nerve I).δ 0 t = (nerve I).δ 0 t') : t = t' := by
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  obtain ⟨y₀, y₁, y₂, f', g', rfl⟩ := ComposableArrows.mk₂_surjective t'
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h₂
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at h₀
  obtain ⟨rfl, rfl, hf⟩ := (mk₁_eq_mk₁_iff f f').1 h₂
  obtain ⟨_, rfl, hg⟩ := (mk₁_eq_mk₁_iff g g').1 h₀
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  subst hf
  rw [hg]
  simp
  rfl

/-- The first edge of a triangle of the nerve whose last edge is degenerate is its long edge. -/
theorem nerve_δ_two_eq_δ_one {t : (nerve I) _⦋2⦌} {c : (nerve I) _⦋0⦌}
    (h : (nerve I).δ 0 t = (nerve I).σ 0 c) : (nerve I).δ 2 t = (nerve I).δ 1 t := by
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  obtain ⟨z, rfl⟩ := ComposableArrows.mk₀_surjective c
  rw [nerve.δ₀_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  obtain ⟨rfl, rfl, hg⟩ := (mk₁_eq_mk₁_iff g (𝟙 z)).1 h
  simp only [eqToHom_refl, Category.comp_id] at hg
  subst hg
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, Category.comp_id]

/-- Maps of a prism into the nerve agree when they do over the boundary and at time `1` and are
trivial at the last vertex. -/
theorem prism_hom_ext {G G' : (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve I}
    (hb : (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ G =
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ G')
    (h₁ : ι₁ ≫ G = ι₁ ≫ G') {c : (nerve I) _⦋0⦌}
    (hlast : G'.app _ ((Δ[k + 1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))),
      unitEdge) = (nerve I).σ 0 c) : G = G' := by
  have hbd : ∀ {Δ} (x : (Δ[k + 1] : SSet.{u}).obj Δ) (e : (Δ[1] : SSet.{u}).obj Δ),
      x ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj Δ →
        G.app Δ (x, e) = G'.app Δ (x, e) := fun x e hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hb _)
      ((⟨x, hx⟩, e) : ((∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj _)
  have hvert : ∀ v : (Δ[k + 1] : SSet.{u}) _⦋0⦌,
      v ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _ := fun v => by
    rw [boundary_obj_eq_univ 0 (k + 1)]; trivial
  have hdeg : ∀ v : (Δ[k + 1] : SSet.{u}) _⦋0⦌,
      (Δ[k + 1] : SSet.{u}).σ 0 v ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _ :=
    fun v => (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).map _ (hvert v)
  refine nerve_hom_ext fun z => ?_
  obtain ⟨x, e⟩ := z
  by_cases hx : x ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)
  · exact hbd x e hx
  obtain rfl : k = 0 := by
    by_contra hk
    refine hx ?_
    rw [boundary_obj_eq_univ 1 (k + 1) (by omega)]
    trivial
  -- the edge at time one and the diagonal
  have top : G.app _ (x, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1)) =
      G'.app _ (x, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1)) := by
    have e₁ : (x, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1)) =
        (ι₁ : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌) x :=
      Prod.ext rfl (by ext i : 1; fin_cases i <;> rfl)
    rw [e₁]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) x
  have hx' : x = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    have h₀ : ∀ c : Fin 2, ∃ l, stdSimplex.asOrderHom x l = c := fun c => by
      by_contra h
      exact hx fun hs => h (hs c)
    have key : ∀ f : Fin 2 →o Fin 2, (∀ c, ∃ l, f l = c) → ∀ i, f i = i := fun f hf i => by
      have h0 := Fin.exists_fin_two.1 (hf 0)
      have h1 := Fin.exists_fin_two.1 (hf 1)
      have hm : f 0 ≤ f 1 := f.monotone (Fin.zero_le _)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
    exact stdSimplex.ext _ _ fun i => key _ h₀ i
  have diag : G.app _ (x, unitEdge) = G'.app _ (x, unitEdge) := by
    let T : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌ :=
      ((Δ[1] : SSet.{u}).σ 0 x, (Δ[1] : SSet.{u}).σ 1 unitEdge)
    have hT : G.app _ T = G'.app _ T := by
      refine nerve_triangle_ext ?_ ?_ <;> rw [← δ_naturality_apply, ← δ_naturality_apply]
      · refine hbd _ _ ?_
        show (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 x) ∈ _
        rw [show (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 x) = _ from
          δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) x]
        exact hdeg _
      · have e₁ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 0 T =
            (x, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1)) :=
          Prod.ext (δ_comp_σ_self_apply (i := 0) x) (by ext i : 1; fin_cases i <;> rfl)
        rw [e₁, top]
    have e₁ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 1 T = (x, unitEdge) :=
      Prod.ext (δ_comp_σ_succ_apply (i := 0) x) (by ext i : 1; fin_cases i <;> rfl)
    rw [← e₁, δ_naturality_apply, δ_naturality_apply, hT]
  rcases (show ∀ e : (Δ[1] : SSet.{u}) _⦋1⦌, e = unitEdge ∨
      e = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1) ∨
      e = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) from fun e => by
    have hm : stdSimplex.asOrderHom e 0 ≤ stdSimplex.asOrderHom e 1 :=
      (stdSimplex.asOrderHom e).monotone (Fin.zero_le _)
    generalize ha : stdSimplex.asOrderHom e 0 = a at hm
    generalize hb' : stdSimplex.asOrderHom e 1 = b at hm
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd hm (by decide)
        | (refine Or.inl (stdSimplex.ext _ _ fun i => ?_); fin_cases i <;> [exact ha; exact hb'])
        | (refine Or.inr (Or.inl (stdSimplex.ext _ _ fun i => ?_))
           fin_cases i <;> [exact ha; exact hb'])
        | (refine Or.inr (Or.inr (stdSimplex.ext _ _ fun i => ?_))
           fin_cases i <;> [exact ha; exact hb'])) e
    with rfl | rfl | rfl
  · exact diag
  · exact top
  -- the edge at time zero, by the triangle through the last vertex
  let T : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 x, (Δ[1] : SSet.{u}).σ 0 unitEdge)
  have hside : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 0 T =
      ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (Fin.last 1)), unitEdge) := by
    subst hx'
    exact Prod.ext (by ext i : 1; fin_cases i <;> rfl) (by ext i : 1; fin_cases i <;> rfl)
  have e₂ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 2 T =
      (x, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) :=
    Prod.ext (δ_comp_σ_succ_apply (i := 1) x) (by ext i : 1; fin_cases i <;> rfl)
  have e₁ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).δ 1 T = (x, unitEdge) :=
    Prod.ext (δ_comp_σ_self_apply (i := 1) x) (by ext i : 1; fin_cases i <;> rfl)
  have s' : (nerve I).δ 0 (G'.app _ T) = (nerve I).σ 0 c := by
    rw [← δ_naturality_apply, hside, hlast]
  have s : (nerve I).δ 0 (G.app _ T) = (nerve I).σ 0 c := by
    rw [← δ_naturality_apply, hside, hbd _ _ (hdeg _), hlast]
  rw [← e₂, δ_naturality_apply, δ_naturality_apply, nerve_δ_two_eq_δ_one s,
    nerve_δ_two_eq_δ_one s', ← δ_naturality_apply, ← δ_naturality_apply, e₁, diag]

end

end InfinityCat.Rectification
