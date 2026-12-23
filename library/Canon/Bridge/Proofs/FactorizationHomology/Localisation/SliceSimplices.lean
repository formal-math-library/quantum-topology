/-
Simplices of the part of an operadic nerve over an object that come from prisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SlicePrism
import Canon.Bridge.Proofs.FactorizationHomology.Nerve.UnderTriangle
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OperadicNerveOver

/-!
# Prisms in the part of a full simplicial subset over an object

Let `Q` be a set of vertices of an operadic nerve and `m` an object of the underlying
∞-category.  A monotone map of `Fin (n + 1) × Fin 2` to the vertices of a simplex of the
underlying ∞-category gives an `n`-simplex of the part over `m` of the full simplicial subset
of `Q`.

* `prismSimplex`, `map_prismSimplex`, `cocone_app_prismSimplex`: these simplices, their faces
  and their values on the tautological cocone.
* `EdgeClosed`: predicates on edges with the closure properties of commuting squares.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve

theorem map_comp_yonedaEquiv_symm {W : SSet.{w}} {n l : ℕ} (g : ⦋n⦌ ⟶ ⦋l⦌) (τ : W _⦋l⦌) :
    SSet.stdSimplex.map g ≫ (SSet.yonedaEquiv.symm τ : Δ[l] ⟶ W) = SSet.yonedaEquiv.symm (W.map g.op τ) := by
  refine (Equiv.eq_symm_apply _).2 ?_
  refine (SSet.yonedaEquiv_naturality g (SSet.yonedaEquiv.symm τ)).symm.trans ?_
  rw [Equiv.apply_symm_apply]

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (Q : Set ((OperadicNerve U hC) _⦋0⦌)) (m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌)

/-- The part over `m` of the simplicial subset spanned by `Q`. -/
abbrev fullOver : SSet.{w + 2} :=
  (subcomplexOver (proj U hC) (fullSubcomplex _ Q) m : SSet.{w + 2})

variable {Q} {n l : ℕ}

/-- The position of the vertices at one end of a prism. -/
abbrev endShape (f : Fin (n + 1) × Fin 2 →o Fin (l + 1)) (ε : Fin 2) : ⦋n⦌ ⟶ ⦋l⦌ :=
  SimplexCategory.Hom.mk (f.comp (OrderHom.id.prod (OrderHom.const _ ε)))

variable {m} in
theorem ι₁_prism {f : Fin (n + 1) × Fin 2 →o Fin (l + 1)}
    {τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌}
    (htop : (underlying (proj U hC) : SSet.{w + 2}).map (endShape f 1).op τ =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op m) :
    ι₁ ≫ prismMap f ≫ SSet.yonedaEquiv.symm τ = const m := by
  rw [← Category.assoc, ι₁_prismMap, map_comp_yonedaEquiv_symm, htop,
    ← map_comp_yonedaEquiv_symm, const_eq_yonedaEquiv_symm, comp_const]

/-- The simplex over `m` of a prism. -/
def prismSimplex (f : Fin (n + 1) × Fin 2 →o Fin (l + 1))
    (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌)
    (htop : (underlying (proj U hC) : SSet.{w + 2}).map (endShape f 1).op τ =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op m)
    (hbot : ∀ i, ((underlying (proj U hC) : SSet.{w + 2}).map
      (SimplexCategory.const ⦋0⦌ ⦋l⦌ (f (i, 0))).op τ).1 ∈ Q) :
    fullOver Q m _⦋n⦌ :=
  ⟨sliceSimplex m (prismMap f ≫ SSet.yonedaEquiv.symm τ) (ι₁_prism htop), fun v => by
    have e : (altSliceOver.forget (SSet.yonedaEquiv.symm m)).app _
        (sliceSimplex m (prismMap f ≫ SSet.yonedaEquiv.symm τ) (ι₁_prism htop)) =
          (underlying (proj U hC) : SSet.{w + 2}).map (endShape f 0).op τ := by
      rw [forget_app_sliceSimplex, ← Category.assoc, ι₀_prismMap, map_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply]
    refine Set.mem_of_eq_of_mem ?_ (hbot (v.toOrderHom 0))
    refine (congrArg (fun z : (underlying (proj U hC) : SSet.{w + 2}) _⦋n⦌ =>
      ((underlying (proj U hC) : SSet.{w + 2}).map v.op z).1) e).trans (congrArg Subtype.val ?_)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g : ⦋0⦌ ⟶ ⦋l⦌ => (underlying (proj U hC) : SSet.{w + 2}).map g.op τ)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl)))⟩

variable {m}

/-- A prism on a face is a prism on the simplex. -/
theorem prismSimplex_face {l' : ℕ} (f : Fin (n + 1) × Fin 2 →o Fin (l + 1)) (g : ⦋l⦌ ⟶ ⦋l'⦌)
    (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l'⦌) {htop : _} {hbot : _} {htop' : _}
    {hbot' : _} :
    prismSimplex (Q := Q) m f ((underlying (proj U hC) : SSet.{w + 2}).map g.op τ) htop hbot =
      prismSimplex m (g.toOrderHom.comp f) τ htop' hbot' := by
  refine Subtype.ext (sliceSimplex_congr m _ (ι₁_prism htop) (hG' := ι₁_prism htop') ?_)
  rw [← map_comp_yonedaEquiv_symm, ← Category.assoc, prismMap_comp]

/-- Operators act on prisms. -/
theorem map_prismSimplex {n' : ℕ} (g : ⦋n'⦌ ⟶ ⦋n⦌) (f : Fin (n + 1) × Fin 2 →o Fin (l + 1))
    (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌) {htop : _} {hbot : _} {htop' : _}
    {hbot' : _} :
    (fullOver Q m).map g.op (prismSimplex m f τ htop hbot) =
      prismSimplex m (f.comp (g.toOrderHom.prodMap OrderHom.id)) τ htop' hbot' := by
  refine Subtype.ext ((map_sliceSimplex m _ (ι₁_prism htop) g).trans
    (sliceSimplex_congr m _ _ (hG' := ι₁_prism htop') ?_))
  rw [← Category.assoc, whiskerRight_prismMap]

/-- The top of a face of a prism is at the vertex. -/
theorem ι₁_top_face {n' : ℕ} {f : Fin (n + 1) × Fin 2 →o Fin (l + 1)}
    {τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌}
    (htop : (underlying (proj U hC) : SSet.{w + 2}).map (endShape f 1).op τ =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op m)
    (g : ⦋n'⦌ ⟶ ⦋n⦌) :
    (underlying (proj U hC) : SSet.{w + 2}).map
        (endShape (f.comp (g.toOrderHom.prodMap OrderHom.id)) 1).op τ =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋n'⦌ ⦋0⦌ 0).op m := by
  have e := congrArg ((underlying (proj U hC) : SSet.{w + 2}).map g.op) htop
  rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp] at e
  exact e

/-- A face of a prism as the prism of a face. -/
theorem δ_prismSimplex_eq {l' : ℕ} (f : Fin (n + 2) × Fin 2 →o Fin (l + 1))
    (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌) (i : Fin (n + 2))
    (f' : Fin (n + 1) × Fin 2 →o Fin (l' + 1)) (g : ⦋l'⦌ ⟶ ⦋l⦌)
    (h : ∀ x, f ((SimplexCategory.δ i).toOrderHom x.1, x.2) = g.toOrderHom (f' x))
    {τ' : (underlying (proj U hC) : SSet.{w + 2}) _⦋l'⦌}
    (hτ : (underlying (proj U hC) : SSet.{w + 2}).map g.op τ = τ') {htop : _} {hbot : _}
    {htop' : _} {hbot' : _} :
    (fullOver Q m).δ i (prismSimplex m f τ htop hbot) = prismSimplex m f' τ' htop' hbot' := by
  subst hτ
  refine Subtype.ext ((map_sliceSimplex m _ (ι₁_prism htop) (SimplexCategory.δ i)).trans
    (sliceSimplex_congr m _ _ (hG' := ι₁_prism htop') ?_))
  rw [← Category.assoc, whiskerRight_prismMap, ← map_comp_yonedaEquiv_symm, ← Category.assoc,
    prismMap_comp]
  exact congrArg (fun F => prismMap F ≫ SSet.yonedaEquiv.symm τ) (OrderHom.ext _ _ (funext h))

/-- The position of a vertex of a cylinder in a prism. -/
abbrev cylShape (f : Fin (n + 1) × Fin 2 →o Fin (l + 1)) (ε : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n⦌ ⟶ ⦋l⦌ :=
  SimplexCategory.Hom.mk (f.comp (OrderHom.id.prod ε.toOrderHom))

/-- The tautological cocone on prisms. -/
theorem cocone_app_prismSimplex (f : Fin (n + 1) × Fin 2 →o Fin (l + 1))
    (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌) {htop : _} {hbot : _}
    (ε : ⦋n⦌ ⟶ ⦋1⦌) :
    (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m).app _
        ((prismSimplex m f τ htop hbot, SSet.stdSimplex.objEquiv.symm ε) :
          (fullOver Q m ⊗ Δ[1]).obj (op ⦋n⦌)) =
      (underlying (proj U hC) : SSet.{w + 2}).map (cylShape f ε).op τ :=
  rfl

/-! ### Edges -/

/-- A predicate on edges with the closure properties of commuting squares. -/
structure EdgeClosed {K : SSet.{w + 2}} (S : K _⦋1⦌ → Prop) : Prop where
  degenerate : ∀ v, S (K.σ 0 v)
  trans : ∀ t : K _⦋2⦌, S (K.δ 2 t) → S (K.δ 0 t) → S (K.δ 1 t)
  cancel : ∀ t : K _⦋2⦌, S (K.δ 0 t) → S (K.δ 1 t) → S (K.δ 2 t)

/-- The shape of an edge from the long edge of a triangle to its last edge. -/
def lowerShape : Fin 2 × Fin 2 →o Fin 3 :=
  ⟨fun x => if x.2 = 0 then x.1.castSucc else 2, by decide⟩

/-- The shape of an edge from the first edge of a triangle to its long edge. -/
def upperShape : Fin 2 × Fin 2 →o Fin 3 :=
  ⟨fun x => if x.2 = 0 then 0 else x.1.succ, by decide⟩

/-- The shape of a triangle with one end at a vertex. -/
def coneShape : Fin 3 × Fin 2 →o Fin 4 :=
  ⟨fun x => if x.2 = 0 then x.1.castSucc else 3, by decide⟩

theorem map_top_of_edge {x y : Fin (l + 1)} (hxy : x ≤ y)
    {τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌}
    (h : (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.mkOfLe x y hxy).op τ =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op m)
    (g : ⦋n⦌ ⟶ ⦋1⦌) {g' : ⦋n⦌ ⟶ ⦋l⦌} (hg : g ≫ SimplexCategory.mkOfLe x y hxy = g') :
    (underlying (proj U hC) : SSet.{w + 2}).map g'.op τ =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op m := by
  subst hg
  rw [op_comp, Functor.map_comp_apply, h, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun i : ⦋n⦌ ⟶ ⦋0⦌ => (underlying (proj U hC) : SSet.{w + 2}).map i.op m)
    (Subsingleton.elim _ _)

variable (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

theorem edgeAt_underTriangle {N₀ N₁ N₂ : C} (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂) {h : N₀ ⟶ N₂}
    (γ : Path h (f ≫ g)) :
    (underlying (proj U hC) : SSet.{w + 2}).map
        (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)).op (underTriangle hinj f g γ) =
        (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (underlying (proj U hC) : SSet.{w + 2}).map
        (SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)).op (underTriangle hinj f g γ) =
        (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
      (underlying (proj U hC) : SSet.{w + 2}).map
        (SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)).op (underTriangle hinj f g γ) =
        (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ h) :=
  ⟨(map_op_congr _ (show SimplexCategory.mkOfLe (n := 2) 0 1 _ = SimplexCategory.δ 2 from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))).trans
      (δ_two_underTriangle hinj f g γ),
    (map_op_congr _ (show SimplexCategory.mkOfLe (n := 2) 1 2 _ = SimplexCategory.δ 0 from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))).trans
      (δ_zero_underTriangle hinj f g γ),
    (map_op_congr _ (show SimplexCategory.mkOfLe (n := 2) 0 2 _ = SimplexCategory.δ 1 from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))).trans
      (δ_one_underTriangle hinj f g γ)⟩

end FactorizationHomology.Bridge

end
