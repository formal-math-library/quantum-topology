import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homeomorph.Lemmas

open CategoryTheory Opposite

namespace Operad

/-- The interval `(2xᵢ − 1, 2yᵢ − 1) ⊆ (−1, 1)` swept by the `i`-th coordinate of a little cube.
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
def LittleCube.coordInterval {n : ℕ} (c : LittleCube n) (i : Fin n) : Set ℝ :=
  Set.Ioo (2 * c.lo i - 1) (2 * c.hi i - 1)

/-- The midpoint `xᵢ + yᵢ − 1 ∈ (−1, 1)` of `coordInterval c i` (it names the component `λ`).
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
def LittleCube.coordMid {n : ℕ} (c : LittleCube n) (i : Fin n) : ℝ := c.lo i + c.hi i - 1

/-- Precomposition `d ↦ d ∘ c` with a fixed little cube `c`, continuous in `d`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def LittleCube.precomp {n : ℕ} (c : LittleCube n) : C(LittleCube n, LittleCube n) where
  toFun d := d.comp c
  continuous_toFun := by
    have h : Continuous fun d : LittleCube n ↦ (d.lo, d.hi) := continuous_induced_dom
    have hlo : ∀ i, Continuous fun d : LittleCube n ↦ d.lo i := fun i ↦
      (continuous_apply i).comp (continuous_fst.comp h)
    have hhi : ∀ i, Continuous fun d : LittleCube n ↦ d.hi i := fun i ↦
      (continuous_apply i).comp (continuous_snd.comp h)
    refine continuous_induced_rng.2 (show Continuous fun d : LittleCube n ↦
      ((d.comp c).lo, (d.comp c).hi) from .prodMk (continuous_pi fun i ↦ ?_)
        (continuous_pi fun i ↦ ?_)) <;>
      exact (((hhi i).sub (hlo i)).mul continuous_const).add (hlo i)

/-- Precomposition `v ↦ v ∘ u : Map(⟨m⟩, ⟨n⟩) → Map(⟨l⟩, ⟨n⟩)` in `tE⊗_k`, a continuous map.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def LittleCubesTensor.Hom.precomp {k l m n : ℕ} (u : Hom k l m) : C(Hom k m n, Hom k l n) where
  toFun v := u.comp v
  continuous_toFun := by
    have hv : Continuous fun v : Hom k m n ↦ fun b ↦ Equiv.optionEquivSumPUnit.{0} _ (v.1 b) :=
      continuous_induced_dom
    refine continuous_induced_rng.2 (continuous_pi fun a ↦ ?_)
    change Continuous fun v : Hom k m n ↦ Equiv.optionEquivSumPUnit.{0} _
      ((u.1 a).bind fun p ↦ (v.1 p.1).map fun q ↦ (q.1, q.2.comp p.2))
    rcases u.1 a with _ | ⟨b, c⟩
    · exact continuous_const
    · refine ((Continuous.sumMap (f := fun q : Fin n × LittleCube k ↦ (q.1, c.precomp q.2))
        (continuous_fst.prodMk (c.precomp.continuous.comp continuous_snd)) continuous_id).comp
          ((continuous_apply b).comp hv)).congr fun v ↦ ?_
      change Sum.map _ _ (Equiv.optionEquivSumPUnit.{0} _ (v.1 b)) =
        Equiv.optionEquivSumPUnit.{0} _ ((v.1 b).map _)
      rcases v.1 b with _ | ⟨j, d⟩ <;> rfl

/-- Composition `(c, d) ↦ c ∘ d` of little cubes, jointly continuous.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def LittleCube.compMap (n : ℕ) : C(LittleCube n × LittleCube n, LittleCube n) where
  toFun p := p.1.comp p.2
  continuous_toFun := by
    have h0 : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
    have hlo : Continuous fun c : LittleCube n ↦ c.lo := continuous_fst.comp h0
    have hhi : Continuous fun c : LittleCube n ↦ c.hi := continuous_snd.comp h0
    exact continuous_induced_rng.2 <|
      .prodMk (continuous_pi fun i ↦ by simp only [LittleCube.comp]; fun_prop)
        (continuous_pi fun i ↦ by simp only [LittleCube.comp]; fun_prop)

/-- Composition `Map(⟨l⟩, ⟨m⟩) × Map(⟨m⟩, ⟨n⟩) → Map(⟨l⟩, ⟨n⟩)` in `tE⊗_k`, jointly continuous.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def LittleCubesTensor.Hom.compMap (k l m n : ℕ) : C(Hom k l m × Hom k m n, Hom k l n) where
  toFun p := p.1.comp p.2
  continuous_toFun := by
    have hbind : ∀ {α β Z : Type} [TopologicalSpace α] [TopologicalSpace β]
        [TopologicalSpace Z] (a : Z → Option α) (h : α → Z → Option β),
        Continuous (fun z ↦ Equiv.optionEquivSumPUnit.{0} _ (a z)) →
        Continuous (fun p : α × Z ↦ Equiv.optionEquivSumPUnit.{0} _ (h p.1 p.2)) →
        Continuous fun z ↦ Equiv.optionEquivSumPUnit.{0} _ ((a z).bind fun x ↦ h x z) := by
      intro α β Z _ _ _ a h ha hh
      refine ((hh.sumElim (continuous_const (y := (Sum.inr PUnit.unit : β ⊕ PUnit)))).comp
        (Homeomorph.sumProdDistrib.continuous.comp (ha.prodMk continuous_id))).congr fun z ↦ ?_
      change Sum.elim _ _ (Homeomorph.sumProdDistrib (Equiv.optionEquivSumPUnit.{0} _ (a z), z)) = _
      rcases a z with _ | x <;> rfl
    have hmap : ∀ {α β Z : Type} [TopologicalSpace α] [TopologicalSpace β]
        [TopologicalSpace Z] (a : Z → Option α) (h : α → Z → β),
        Continuous (fun z ↦ Equiv.optionEquivSumPUnit.{0} _ (a z)) →
        Continuous (fun p : α × Z ↦ h p.1 p.2) →
        Continuous fun z ↦ Equiv.optionEquivSumPUnit.{0} _ ((a z).map fun x ↦ h x z) := by
      intro α β Z _ _ _ a h ha hh
      exact (hbind a (fun x z ↦ some (h x z)) ha (continuous_inl.comp hh)).congr fun z ↦ by
        rcases a z with _ | x <;> rfl
    have hH : ∀ a b, Continuous fun v : Hom k a b ↦
        fun i ↦ Equiv.optionEquivSumPUnit.{0} _ (v.1 i) := fun _ _ ↦ continuous_induced_dom
    refine continuous_induced_rng.2 (continuous_pi fun a ↦ ?_)
    change Continuous fun p : Hom k l m × Hom k m n ↦
      Equiv.optionEquivSumPUnit.{0} _ ((p.1.1 a).bind fun q ↦ (p.2.1 q.1).map
        fun r ↦ (r.1, r.2.comp q.2))
    refine hbind _ (fun (q : Fin m × LittleCube k) (p : Hom k l m × Hom k m n) ↦
        (p.2.1 q.1).map fun r ↦ (r.1, r.2.comp q.2))
      ((continuous_apply a).comp ((hH _ _).comp continuous_fst)) ?_
    have hj : Continuous fun y : Fin m × (LittleCube k × (Hom k l m × Hom k m n)) ↦
        Equiv.optionEquivSumPUnit.{0} _ ((y.2.2.2.1 y.1).map fun r ↦ (r.1, r.2.comp y.2.1)) :=
      continuous_prod_of_discrete_left.2 fun j ↦ hmap
        (fun x : LittleCube k × (Hom k l m × Hom k m n) ↦ x.2.2.1 j)
        (fun (r : Fin n × LittleCube k) x ↦ (r.1, r.2.comp x.1))
        ((continuous_apply j).comp ((hH _ _).comp (continuous_snd.comp continuous_snd)))
        ((continuous_fst.comp continuous_fst).prodMk ((LittleCube.compMap k).continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))))
    exact hj.comp (Homeomorph.prodAssoc (Fin m) (LittleCube k) _).continuous

/-- An object `(⟨m₁⟩, …, ⟨m_b⟩)` of the topological category `W` modelling `E_k⊗ ≀ E_{k'}⊗`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
structure WreathModel (k k' : ℕ) where
  /-- The length `b`. -/
  len : ℕ
  /-- The entries `⟨mᵢ⟩`. -/
  obj : Fin len → ℕ

namespace WreathModel

variable {k k' : ℕ}

/-- The data of a morphism: `i ↦ ∗` or `(β(i), cube of i, ⟨mᵢ⟩ → ⟨m'_{β(i)}⟩)`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
abbrev HomData (X Y : WreathModel k k') : Type :=
  ∀ i : Fin X.len,
    Option (Σ j : Fin Y.len, LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Y.obj j))

/-- The image `(β, {cubes})` of morphism data in `tE⊗_k`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def outerData {X Y : WreathModel k k'} (φ : HomData X Y) (i : Fin X.len) :
    Option (Fin Y.len × LittleCube k) :=
  (φ i).map fun p ↦ (p.1, p.2.1)

/-- `Map_W(W, W')`: data whose image in `tE⊗_k` is a morphism (cubes of a fibre disjoint).
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def Hom (X Y : WreathModel k k') : Type :=
  {φ : HomData X Y // ∀ a b j c d, a ≠ b → outerData φ a = some (j, c) →
    outerData φ b = some (j, d) → Disjoint c.openBox d.openBox}

/-- `Map_W(W, W')` with the topology of `⊔_β (fibre over β) × ∏ Map_{tE⊗_{k'}}(⟨mᵢ⟩, ⟨m'ⱼ⟩)`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
instance (X Y : WreathModel k k') : TopologicalSpace (Hom X Y) :=
  .induced (fun φ i ↦ Equiv.optionEquivSumPUnit.{0} _ (φ.1 i)) inferInstance

/-- The image `⟨b⟩ → ⟨b'⟩` in `tE⊗_k` of a morphism of `W`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def Hom.outer {X Y : WreathModel k k'} (f : Hom X Y) : LittleCubesTensor.Hom k X.len Y.len :=
  ⟨outerData f.1, f.2⟩

/-- The identity: `i ↦ (i, unit cube, id)`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def Hom.id (X : WreathModel k k') : Hom X X :=
  ⟨fun i ↦ some ⟨i, LittleCube.unit, LittleCubesTensor.Hom.id k' (X.obj i)⟩,
    fun _ _ _ _ _ hab ha hb ↦ (hab ((congrArg Prod.fst (Option.some.inj ha)).trans
      (congrArg Prod.fst (Option.some.inj hb)).symm)).elim⟩

/-- The data of the composite: cubes composed as in `tE⊗_k`, fibre maps as in `tE⊗_{k'}`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def compData {X Y Z : WreathModel k k'} (f : Hom X Y) (g : Hom Y Z) : HomData X Z :=
  fun i ↦ (f.1 i).bind fun p ↦ (g.1 p.1).map fun q ↦ ⟨q.1, q.2.1.comp p.2.1, p.2.2.comp q.2.2⟩

/-- The composite of morphisms of `W`; its image in `tE⊗_k` is the composite of the images.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def Hom.comp {X Y Z : WreathModel k k'} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨compData f g, by
    have h : ∀ i, outerData (compData f g) i = (f.outer.comp g.outer).1 i := fun i ↦ by
      simp only [outerData, compData, Hom.outer, LittleCubesTensor.Hom.comp]
      rcases f.1 i with _ | ⟨j, c, u⟩; · rfl
      simp only [Option.bind_some, Option.map_some]
      rcases g.1 j with _ | ⟨l, d, v⟩ <;> rfl
    exact fun a b j c d hab ha hb ↦
      (f.outer.comp g.outer).2 a b j c d hab ((h a).symm.trans ha) ((h b).symm.trans hb)⟩

/-- Precomposition `g ↦ g ∘ f : Map_W(Y, Z) → Map_W(X, Z)`, a continuous map (cubes and fibre maps
are precomposed continuously).
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def Hom.precomp {X Y Z : WreathModel k k'} (f : Hom X Y) : C(Hom Y Z, Hom X Z) where
  toFun g := f.comp g
  continuous_toFun := by
    have hg : Continuous fun g : Hom Y Z ↦ fun j ↦ Equiv.optionEquivSumPUnit.{0} _ (g.1 j) :=
      continuous_induced_dom
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    change Continuous fun g : Hom Y Z ↦ Equiv.optionEquivSumPUnit.{0} _ (compData f g i)
    unfold compData
    rcases f.1 i with _ | ⟨j, c, u⟩
    · exact continuous_const
    · refine ((Continuous.sumMap (f := fun q : Σ l : Fin Z.len, LittleCube k ×
          LittleCubesTensor.Hom k' (Y.obj j) (Z.obj l) ↦
            (⟨q.1, c.precomp q.2.1, LittleCubesTensor.Hom.precomp u q.2.2⟩ : Σ l : Fin Z.len,
              LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Z.obj l)))
        (continuous_sigma fun l ↦ continuous_sigmaMk.comp
          ((c.precomp.continuous.comp continuous_fst).prodMk
            ((LittleCubesTensor.Hom.precomp u).continuous.comp continuous_snd))) continuous_id).comp
              ((continuous_apply j).comp hg)).congr fun g ↦ ?_
      change Sum.map _ _ (Equiv.optionEquivSumPUnit.{0} _ (g.1 j)) =
        Equiv.optionEquivSumPUnit.{0} _ ((g.1 j).map _)
      rcases g.1 j with _ | ⟨l, d, v⟩ <;> rfl

/-- `W` as a category (hom-sets topologised below).
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
instance : Category (WreathModel k k') where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := Subtype.ext <| funext fun i ↦ by
    change Option.map _ (f.1 i) = f.1 i
    rcases f.1 i with _ | ⟨l, d, v⟩; · rfl
    exact congrArg some (Sigma.ext rfl (heq_of_eq (Prod.ext (LittleCube.ext (funext fun _ ↦ by
      simp only [LittleCube.comp, LittleCube.unit, Pi.zero_apply, mul_zero, zero_add])
      (funext fun _ ↦ by simp only [LittleCube.comp, LittleCube.unit, Pi.one_apply, mul_one,
        sub_add_cancel])) (@Category.id_comp (LittleCubesTensor k') _ (X.obj i) (Y.obj l) v))))
  comp_id {X Y} f := Subtype.ext <| funext fun i ↦ by
    change Option.bind (f.1 i) _ = f.1 i
    rcases f.1 i with _ | ⟨j, c, u⟩; · rfl
    exact congrArg some (Sigma.ext rfl (heq_of_eq (Prod.ext (LittleCube.ext (funext fun _ ↦ by
      simp only [LittleCube.comp, LittleCube.unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul,
        add_zero]) (funext fun _ ↦ by simp only [LittleCube.comp, LittleCube.unit, Pi.one_apply,
        Pi.zero_apply, sub_zero, one_mul, add_zero]))
      (@Category.comp_id (LittleCubesTensor k') _ (X.obj i) (Y.obj j) u))))
  assoc {W X Y Z} f g h := Subtype.ext <| funext fun i ↦ by
    change Option.bind (Option.bind (f.1 i) _) _ = Option.bind (f.1 i) _
    rcases f.1 i with _ | ⟨j, c, u⟩; · rfl
    change Option.bind (Option.map _ (g.1 j)) _ = Option.map _ (Option.bind (g.1 j) _)
    rcases g.1 j with _ | ⟨l, d, v⟩; · rfl
    change Option.map _ (h.1 l) = Option.map _ (Option.map _ (h.1 l))
    rcases h.1 l with _ | ⟨r, e, w⟩; · rfl
    exact congrArg some (Sigma.ext rfl (heq_of_eq (Prod.ext (LittleCube.ext
      (funext fun _ ↦ by simp only [LittleCube.comp]; ring)
      (funext fun _ ↦ by simp only [LittleCube.comp]; ring))
      (@Category.assoc (LittleCubesTensor k') _ (W.obj i) (X.obj j) (Y.obj l) (Z.obj r) u v w))))

/-- The topology of `Map_W` on the hom-sets `X ⟶ Y` of `W`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
instance (X Y : WreathModel k k') : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace (Hom X Y))

/-- Composition `Map_W(X, Y) × Map_W(Y, Z) → Map_W(X, Z)`, jointly continuous (cubes composed as in
`tE⊗_k`, fibre maps as in `tE⊗_{k'}`, both jointly continuous).
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def compMap (X Y Z : WreathModel k k') : C((X ⟶ Y) × (Y ⟶ Z), X ⟶ Z) where
  toFun p := p.1 ≫ p.2
  continuous_toFun := by
    have hbind : ∀ {α β Z : Type} [TopologicalSpace α] [TopologicalSpace β]
        [TopologicalSpace Z] (a : Z → Option α) (h : α → Z → Option β),
        Continuous (fun z ↦ Equiv.optionEquivSumPUnit.{0} _ (a z)) →
        Continuous (fun p : α × Z ↦ Equiv.optionEquivSumPUnit.{0} _ (h p.1 p.2)) →
        Continuous fun z ↦ Equiv.optionEquivSumPUnit.{0} _ ((a z).bind fun x ↦ h x z) := by
      intro α β Z _ _ _ a h ha hh
      refine ((hh.sumElim (continuous_const (y := (Sum.inr PUnit.unit : β ⊕ PUnit)))).comp
        (Homeomorph.sumProdDistrib.continuous.comp (ha.prodMk continuous_id))).congr fun z ↦ ?_
      change Sum.elim _ _ (Homeomorph.sumProdDistrib (Equiv.optionEquivSumPUnit.{0} _ (a z), z)) = _
      rcases a z with _ | x <;> rfl
    have hmap : ∀ {α β Z : Type} [TopologicalSpace α] [TopologicalSpace β]
        [TopologicalSpace Z] (a : Z → Option α) (h : α → Z → β),
        Continuous (fun z ↦ Equiv.optionEquivSumPUnit.{0} _ (a z)) →
        Continuous (fun p : α × Z ↦ h p.1 p.2) →
        Continuous fun z ↦ Equiv.optionEquivSumPUnit.{0} _ ((a z).map fun x ↦ h x z) := by
      intro α β Z _ _ _ a h ha hh
      exact (hbind a (fun x z ↦ some (h x z)) ha (continuous_inl.comp hh)).congr fun z ↦ by
        rcases a z with _ | x <;> rfl
    have hH : ∀ A B : WreathModel k k', Continuous fun v : A ⟶ B ↦
        fun i ↦ Equiv.optionEquivSumPUnit.{0} _ (v.1 i) := fun _ _ ↦ continuous_induced_dom
    refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    change Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ Equiv.optionEquivSumPUnit.{0} _
      ((p.1.1 i).bind fun q ↦ (p.2.1 q.1).map fun r ↦ (⟨r.1, r.2.1.comp q.2.1, q.2.2.comp r.2.2⟩ :
        Σ l : Fin Z.len, LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Z.obj l)))
    refine hbind _ (fun (q : Σ j : Fin Y.len, LittleCube k ×
        LittleCubesTensor.Hom k' (X.obj i) (Y.obj j)) (p : (X ⟶ Y) × (Y ⟶ Z)) ↦ (p.2.1 q.1).map
        fun r ↦ (⟨r.1, r.2.1.comp q.2.1, q.2.2.comp r.2.2⟩ : Σ l : Fin Z.len,
          LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Z.obj l)))
      ((continuous_apply i).comp ((hH _ _).comp continuous_fst)) ?_
    have hj : Continuous fun y : Σ j : Fin Y.len, (LittleCube k ×
        LittleCubesTensor.Hom k' (X.obj i) (Y.obj j)) × ((X ⟶ Y) × (Y ⟶ Z)) ↦
          Equiv.optionEquivSumPUnit.{0} _ ((y.2.2.2.1 y.1).map fun r ↦
            (⟨r.1, r.2.1.comp y.2.1.1, y.2.1.2.comp r.2.2⟩ :
              Σ l : Fin Z.len, LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Z.obj l))) := by
      refine continuous_sigma fun j ↦ hmap (fun x : (LittleCube k ×
        LittleCubesTensor.Hom k' (X.obj i) (Y.obj j)) × ((X ⟶ Y) × (Y ⟶ Z)) ↦ x.2.2.1 j)
        (fun (r : Σ l : Fin Z.len, LittleCube k × LittleCubesTensor.Hom k' (Y.obj j) (Z.obj l))
          x ↦ (⟨r.1, r.2.1.comp x.1.1, x.1.2.comp r.2.2⟩ :
            Σ l : Fin Z.len, LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Z.obj l)))
        ((continuous_apply j).comp ((hH _ _).comp (continuous_snd.comp continuous_snd))) ?_
      have hl : Continuous fun y : Σ l : Fin Z.len, (LittleCube k ×
          LittleCubesTensor.Hom k' (Y.obj j) (Z.obj l)) × ((LittleCube k ×
            LittleCubesTensor.Hom k' (X.obj i) (Y.obj j)) × ((X ⟶ Y) × (Y ⟶ Z))) ↦
            (⟨y.1, y.2.1.1.comp y.2.2.1.1, y.2.2.1.2.comp y.2.1.2⟩ :
              Σ l : Fin Z.len, LittleCube k × LittleCubesTensor.Hom k' (X.obj i) (Z.obj l)) :=
        continuous_sigma fun l ↦ continuous_sigmaMk.comp (((LittleCube.compMap k).continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
          ((LittleCubesTensor.Hom.compMap k' _ _ _).continuous.comp ((continuous_snd.comp
            (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_fst))))
      exact hl.comp Homeomorph.sigmaProdDistrib.continuous
    exact hj.comp Homeomorph.sigmaProdDistrib.continuous

/-- `W` as a topological category (`EnrichedOrdinaryCategory TopCat`): `X ⟶[TopCat] Y` is
`Map_W(X, Y)`, composition the jointly continuous `compMap`, and the points of `Map_W(X, Y)` are
the morphisms `X ⟶ Y`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
instance : EnrichedOrdinaryCategory TopCat.{0} (WreathModel k k') where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ ↦ 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom (compMap X Y Z)
  id_comp X Y := TopCat.ext fun p ↦ Category.id_comp (obj := WreathModel k k') p
  comp_id X Y := TopCat.ext fun p ↦ Category.comp_id (obj := WreathModel k k') p
  assoc W X Y Z := by ext p; exact Category.assoc (obj := WreathModel k k') p.1 p.2.1 p.2.2
  homEquiv {X Y} :=
    { toFun f := TopCat.ofHom ⟨fun _ ↦ f, continuous_const⟩
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext ⟨⟩; rfl }
  homEquiv_id _ := by ext ⟨⟩; rfl
  homEquiv_comp _ _ := by ext ⟨⟩; rfl

/-- The induced map `⟨m₁ + ⋯ + m_b⟩° → ⟨m'₁ + ⋯ + m'_{b'}⟩` of `Fin∗` (indices as `Σ i, ⟨mᵢ⟩°`).
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def totalMap {X Y : WreathModel k k'} (f : Hom X Y) (x : Σ i, Fin (X.obj i)) :
    Option (Σ j, Fin (Y.obj j)) :=
  (f.1 x.1).bind fun p ↦ (p.2.2.1 x.2).map fun q ↦ ⟨p.1, q.1⟩

/-- The total map of a composite is the composite of the total maps in `Fin∗`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
theorem totalMap_comp {X Y Z : WreathModel k k'} (f : Hom X Y) (g : Hom Y Z)
    (x : Σ i, Fin (X.obj i)) : totalMap (f.comp g) x = (totalMap f x).bind (totalMap g) := by
  obtain ⟨i, a⟩ := x
  simp only [totalMap, Hom.comp, compData]
  rcases f.1 i with _ | ⟨j, c, u⟩; · rfl
  rcases hgj : g.1 j with _ | ⟨r, e, v⟩ <;> rcases hua : u.1 a with _ | ⟨l, d⟩ <;>
    simp only [LittleCubesTensor.Hom.comp, ne_eq, Option.bind_some, Option.bind_none,
      Option.map_some, Option.map_none, Option.map_map, Function.comp_def, hgj, hua, totalMap]

/-- Morphisms inducing active maps `⟨b⟩ → ⟨b'⟩` and `⟨Σ mᵢ⟩ → ⟨Σ m'ⱼ⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def activeMorphisms (k k' : ℕ) : MorphismProperty (WreathModel k k') :=
  fun _ _ (f : Hom _ _) ↦ ∀ i, ∃ p, f.1 i = some p ∧ ∀ a, p.2.2.1 a ≠ none

/-- Active morphisms of `W` contain identities and are closed under composition.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (k k' : ℕ) : (activeMorphisms k k').IsMultiplicative where
  id_mem _ _ := ⟨_, rfl, fun _ ↦ Option.some_ne_none _⟩
  comp_mem {X Y Z} f g hf hg i := by
    obtain ⟨⟨j, c, u⟩, hfi, hu⟩ := hf i
    obtain ⟨⟨l, d, v⟩, hgj, hv⟩ := hg j
    refine ⟨⟨l, d.comp c, u.comp v⟩, ?_, (LittleCubesTensor.activeMorphisms k').comp_mem
      (X := X.obj i) (Y := Y.obj j) (Z := Z.obj l) u v hu hv⟩
    change Option.bind (f.1 i) _ = _
    rw [hfi]
    change Option.map _ (g.1 j) = _
    rw [hgj]
    rfl

/-- The topological category `W₀` of morphisms active on `⟨b⟩` and bijective on `⟨Σ mᵢ⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def zeroMorphisms (k k' : ℕ) : MorphismProperty (WreathModel k k') :=
  fun X Y f ↦ activeMorphisms k k' f ∧
    ∃ e : (Σ i, Fin (X.obj i)) ≃ Σ j, Fin (Y.obj j), ∀ x, totalMap f x = some (e x)

/-- Morphisms of `W₀` contain identities and are closed under composition.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (k k' : ℕ) : (zeroMorphisms k k').IsMultiplicative where
  id_mem X := ⟨(activeMorphisms k k').id_mem X, Equiv.refl _, fun _ ↦ rfl⟩
  comp_mem {X Y Z} f g hf hg := by
    obtain ⟨hfa, e, he⟩ := hf
    obtain ⟨hga, e', he'⟩ := hg
    exact ⟨(activeMorphisms k k').comp_mem f g hfa hga, e.trans e', fun x ↦
      (totalMap_comp f g x).trans (by simp only [he, Option.bind_some, he', Equiv.trans_apply])⟩

/-- The wide subcategory of `W` of active morphisms.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
abbrev Active (k k' : ℕ) : Type := WideSubcategory (activeMorphisms k k')

/-- `Map^act_W(X, Y)` with the subspace topology.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (X Y : Active k k') : TopologicalSpace (X ⟶ Y) := .induced (fun f ↦ f.hom) inferInstance

/-- The topological category `W₀`: the wide subcategory of `W` of morphisms active on `⟨b⟩` and
bijective on `⟨Σ mᵢ⟩°`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
abbrev Active₀ (k k' : ℕ) : Type := WideSubcategory (zeroMorphisms k k')

/-- `Map_{W₀}(X, Y)` with the subspace topology.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (X Y : Active₀ k k') : TopologicalSpace (X ⟶ Y) := .induced (fun f ↦ f.hom) inferInstance

/-- `W₀` as a topological category (`EnrichedOrdinaryCategory TopCat`): composition restricted
from `compMap` on `W`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance : EnrichedOrdinaryCategory TopCat.{0} (Active₀ k k') where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ ↦ 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p ↦ p.1 ≫ p.2, continuous_induced_rng.2
    ((compMap X.obj Y.obj Z.obj).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.hom)).prodMap
        (continuous_induced_dom (f := fun f : Y ⟶ Z ↦ f.hom))))⟩
  id_comp X Y := TopCat.ext fun p ↦ Category.id_comp p
  comp_id X Y := TopCat.ext fun p ↦ Category.comp_id p
  assoc W X Y Z := by
    ext p; exact Category.assoc (obj := WreathModel k k') p.1.hom p.2.1.hom p.2.2.hom
  homEquiv {X Y} :=
    { toFun f := TopCat.ofHom ⟨fun _ ↦ f, continuous_const⟩
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext ⟨⟩; rfl }
  homEquiv_id _ := by ext ⟨⟩; rfl
  homEquiv_comp _ _ := by ext ⟨⟩; rfl

/-- The inclusion `W₀ → Active` (morphisms of `W₀` are active).
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def Active₀.toActive (k k' : ℕ) : Active₀ k k' ⥤ Active k k' where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, f.property.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The one-term sequence `(⟨n⟩)`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def single (k k' n : ℕ) : WreathModel k k' := ⟨1, fun _ ↦ n⟩

/-- `T : Activeᵒᵖ → Top`: `T(W)` is the summand of `Map_W(W, ⟨n⟩)` of maps active on `⟨b⟩ → ⟨1⟩`
and `⟨Σ mᵢ⟩ → ⟨n⟩`, with the subspace topology; `T(α)` is precomposition with `α`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def tFunctor (k k' n : ℕ) : (Active k k')ᵒᵖ ⥤ TopCat where
  obj W := TopCat.of (W.unop ⟶ ⟨single k k' n⟩)
  map α := TopCat.ofHom ⟨fun f ↦ α.unop ≫ f, continuous_induced_rng.2
    ((Hom.precomp α.unop.hom).continuous.comp continuous_induced_dom)⟩
  map_id _ := TopCat.ext fun f ↦ Category.id_comp f
  map_comp α β := TopCat.ext fun f ↦ Category.assoc β.unop α.unop f

/-- Lurie's `T : W₀ᵒᵖ → Top`: `T` restricted along `W₀ → Active`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def tFunctor₀ (k k' n : ℕ) : (Active₀ k k')ᵒᵖ ⥤ TopCat :=
  (Active₀.toActive k k').op ⋙ tFunctor k k' n

/-- The action `Map_{W₀}(W, W') × T(W') → T(W)`, `(α, f) ↦ T(α)(f) = f ∘ α`, jointly continuous:
with it `T` is a topological functor on `W₀`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def tAction (k k' n : ℕ) (X Y : Active₀ k k') :
    C((X ⟶ Y) × (tFunctor₀ k k' n).obj (op Y), (tFunctor₀ k k' n).obj (op X)) where
  toFun p := (tFunctor₀ k k' n).map p.1.op p.2
  continuous_toFun := continuous_induced_rng.2
    ((compMap X.obj Y.obj (single k k' n)).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.hom)).prodMap
        (continuous_induced_dom (f := fun f : (⟨Y.obj⟩ : Active k k') ⟶ ⟨single k k' n⟩ ↦
          f.hom))))

end WreathModel

namespace LittleCubesTensor

/-- The underlying map `⟨m⟩° → ⟨n⟩` of `Fin∗` of a morphism of `tE⊗_k`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def Hom.base {k m n : ℕ} (f : Hom k m n) (a : Fin m) : Option (Fin n) := (f.1 a).map Prod.fst

/-- The topological subcategory `E ⊆ tE⊗_k` of morphisms inducing bijections in `Fin∗`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def equivMorphisms (k : ℕ) : MorphismProperty (LittleCubesTensor k) :=
  fun m n (f : Hom k m n) ↦ ∃ e : Fin m ≃ Fin n, ∀ a, f.base a = some (e a)

/-- Morphisms of `E` contain identities and are closed under composition.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (k : ℕ) : (equivMorphisms k).IsMultiplicative where
  id_mem _ := ⟨Equiv.refl _, fun _ ↦ rfl⟩
  comp_mem {X Y Z} (f : Hom k X Y) (g : Hom k Y Z) hf hg := by
    have hb : ∀ x, (f.comp g).base x = (f.base x).bind g.base := fun x ↦ by
      simp only [Hom.base, Hom.comp]
      rcases f.1 x with _ | ⟨j, c⟩; · rfl
      simp only [Option.bind_some, Option.map_some, Hom.base]
      rcases g.1 j with _ | ⟨l, d⟩ <;> rfl
    obtain ⟨e, he⟩ := hf
    obtain ⟨e', he'⟩ := hg
    exact ⟨e.trans e', fun x ↦ (hb x).trans (by
      simp only [he, Option.bind_some, he', Equiv.trans_apply])⟩

/-- The topological category `E`: the wide subcategory of `tE⊗_k` of morphisms inducing
bijections in `Fin∗`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
abbrev Envelope₀ (k : ℕ) : Type := WideSubcategory (equivMorphisms k)

/-- `Map_E(X, Y)` with the subspace topology.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (k : ℕ) (X Y : Envelope₀ k) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f ↦ f.hom) inferInstance

/-- `E` as a topological category (`EnrichedOrdinaryCategory TopCat`): composition restricted
from `Hom.compMap` on `tE⊗_k`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
instance (k : ℕ) : EnrichedOrdinaryCategory TopCat.{0} (Envelope₀ k) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ ↦ 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p ↦ p.1 ≫ p.2, by
    let (m l : LittleCubesTensor k) : TopologicalSpace (Hom k m l) :=
      instTopologicalSpaceHom k m l
    exact continuous_induced_rng.2 ((Hom.compMap k X.obj Y.obj Z.obj).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.hom)).prodMap
        (continuous_induced_dom (f := fun f : Y ⟶ Z ↦ f.hom))))⟩
  id_comp X Y := TopCat.ext fun p ↦ Category.id_comp p
  comp_id X Y := TopCat.ext fun p ↦ Category.comp_id p
  assoc W X Y Z := by
    ext p; exact Category.assoc (obj := LittleCubesTensor k) p.1.hom p.2.1.hom p.2.2.hom
  homEquiv {X Y} :=
    { toFun f := TopCat.ofHom ⟨fun _ ↦ f, continuous_const⟩
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext ⟨⟩; rfl }
  homEquiv_id _ := by ext ⟨⟩; rfl
  homEquiv_comp _ _ := by ext ⟨⟩; rfl

/-- The inclusion `E → Env(E_k)` (morphisms of `E` are active).
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def Envelope₀.toEnvelope (k : ℕ) : Envelope₀ k ⥤ Envelope k where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, fun a ha ↦ by
    obtain ⟨e, he⟩ := f.property
    have := he a
    simp only [Hom.base, ha, Option.map_none, reduceCtorEq] at this⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `U : Env(E_k)ᵒᵖ → Top`, `U(E) = Map^act_{tE⊗_k}(E, ⟨n⟩)` with the subspace topology, on the
active subcategory `Env(E_k) ⊇ E`; `U(α)` is precomposition with `α`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def uFunctor (k n : ℕ) : (Envelope k)ᵒᵖ ⥤ TopCat where
  obj E := TopCat.of (E.unop ⟶ ⟨n⟩)
  map α := TopCat.ofHom ⟨fun f ↦ α.unop ≫ f, by
    let (m : LittleCubesTensor k) (l : ℕ) : TopologicalSpace (Hom k m l) :=
      instTopologicalSpaceHom k m l
    exact continuous_induced_rng.2
      ((Hom.precomp (n := n) α.unop.hom).continuous.comp continuous_induced_dom)⟩
  map_id _ := TopCat.ext fun f ↦ Category.id_comp f
  map_comp α β := TopCat.ext fun f ↦ Category.assoc β.unop α.unop f

/-- Lurie's `U : Eᵒᵖ → Top`: `U` restricted along `E → Env(E_k)`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def uFunctor₀ (k n : ℕ) : (Envelope₀ k)ᵒᵖ ⥤ TopCat :=
  (Envelope₀.toEnvelope k).op ⋙ uFunctor k n

/-- The action `Map_E(E, E') × U(E') → U(E)`, `(α, f) ↦ U(α)(f) = f ∘ α`, jointly continuous:
with it `U` is a topological functor on `E`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def uAction (k n : ℕ) (X Y : Envelope₀ k) :
    C((X ⟶ Y) × (uFunctor₀ k n).obj (op Y), (uFunctor₀ k n).obj (op X)) where
  toFun p := (uFunctor₀ k n).map p.1.op p.2
  continuous_toFun := by
    let (m l : LittleCubesTensor k) : TopologicalSpace (Hom k m l) :=
      instTopologicalSpaceHom k m l
    let (m : LittleCubesTensor k) (l : ℕ) : TopologicalSpace (Hom k m l) :=
      instTopologicalSpaceHom k m l
    exact continuous_induced_rng.2 ((Hom.compMap k X.obj Y.obj n).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.hom)).prodMap
        (continuous_induced_dom (f := fun f : (⟨Y.obj⟩ : Envelope k) ⟶ ⟨(n : ℕ)⟩ ↦ f.hom))))

end LittleCubesTensor

namespace WreathModel

/-- The functor `tE⊗_k × tE⊗_{k'} → W`, `(⟨b⟩, ⟨m⟩) ↦ (⟨m⟩, …, ⟨m⟩)` (`b` copies), sending
`(α, g)` to `i ↦ (α(i), cube of i, g)`; on nerves it gives `θ₀ : E_k⊗ × E_{k'}⊗ → E_k⊗ ≀ E_{k'}⊗`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def ofProd (k k' : ℕ) : LittleCubesTensor k × LittleCubesTensor k' ⥤ WreathModel k k' where
  obj X := ⟨X.1, fun _ ↦ X.2⟩
  map {X Y} f := (⟨fun i ↦ ((f.1 : LittleCubesTensor.Hom k X.1 Y.1).1 i).map
      fun p ↦ ⟨p.1, p.2, f.2⟩, fun a b j c d hab ha hb ↦ by
    simp only [outerData, Option.map_map, Function.comp_def, Prod.mk.eta, Option.map_id'] at ha hb
    exact (f.1 : LittleCubesTensor.Hom k X.1 Y.1).2 a b j c d hab ha hb⟩ : Hom _ _)
  map_id X := Subtype.ext <| funext fun _ ↦ rfl
  map_comp {X Y Z} f g := Subtype.ext <| funext fun i ↦ by
    change Option.map _ (Option.bind (f.1.1 i) _) = Option.bind (Option.map _ (f.1.1 i)) _
    rcases f.1.1 i with _ | ⟨j, c⟩; · rfl
    change Option.map _ (Option.map _ (g.1.1 j)) = Option.map _ (Option.map _ (g.1.1 j))
    rcases g.1.1 j with _ | ⟨l, d⟩ <;> rfl

/-- The functor `θ : W → tE⊗_{k'+k}`, `(⟨m₁⟩, …, ⟨m_b⟩) ↦ ⟨m₁ + ⋯ + m_b⟩` (indices `Σ i, ⟨mᵢ⟩°`
via `finSigmaFinEquiv`): `(i, a)` goes to `(β(i), gᵢ(a))` with cube `d × c`, `c` the cube of `i`
and `d` that of `a` in `gᵢ` (the `E_k`-coordinates last). Its nerve is `θ : N(W) → E_{k+k'}⊗`.
See more: Lurie, Higher Algebra, Construction 5.1.2.10.
Catalogue: ht-con-topological-category-model-w-for-the-wreath-product-e1-ek. -/
def totalFunctor (k k' : ℕ) : WreathModel k k' ⥤ LittleCubesTensor (k' + k) where
  obj X := (∑ i, X.obj i : ℕ)
  map {X Y} f := (⟨fun a ↦ ((f : Hom X Y).1 (finSigmaFinEquiv.symm a).1).bind fun p ↦
      (p.2.2.1 (finSigmaFinEquiv.symm a).2).map
        fun q ↦ (finSigmaFinEquiv ⟨p.1, q.1⟩, q.2.prod p.2.1), by
    have fst : ∀ (d : LittleCube k') (c : LittleCube k), (d.prod c).openBox ⊆
        (fun x i ↦ x (Fin.castAdd k i)) ⁻¹' d.openBox := fun d c x hx ↦
      Set.mem_univ_pi.2 fun i ↦ by
        simpa only [Set.mem_Ioo, LittleCube.prod, Fin.append_left] using
          Set.mem_univ_pi.1 hx (Fin.castAdd k i)
    have snd : ∀ (d : LittleCube k') (c : LittleCube k), (d.prod c).openBox ⊆
        (fun x i ↦ x (Fin.natAdd k' i)) ⁻¹' c.openBox := fun d c x hx ↦
      Set.mem_univ_pi.2 fun i ↦ by
        simpa only [Set.mem_Ioo, LittleCube.prod, Fin.append_right] using
          Set.mem_univ_pi.1 hx (Fin.natAdd k' i)
    have key : ∀ (x y : Σ i, Fin (X.obj i)) J C D, x ≠ y →
        ((f : Hom X Y).1 x.1).bind (fun p ↦ (p.2.2.1 x.2).map
          fun q ↦ (finSigmaFinEquiv ⟨p.1, q.1⟩, q.2.prod p.2.1)) = some (J, C) →
        ((f : Hom X Y).1 y.1).bind (fun p ↦ (p.2.2.1 y.2).map
          fun q ↦ (finSigmaFinEquiv ⟨p.1, q.1⟩, q.2.prod p.2.1)) = some (J, D) →
        Disjoint C.openBox D.openBox := by
      rintro ⟨i, s⟩ ⟨i', s'⟩ J C D hne ha hb
      obtain ⟨⟨j, c, u⟩, hfi, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨⟨j', c', u'⟩, hfi', hb⟩ := Option.bind_eq_some_iff.1 hb
      obtain ⟨⟨l, d⟩, hus, ha⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨⟨l', d'⟩, hus', hb⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨hJ, rfl⟩ := Prod.mk.inj ha
      obtain ⟨hJ', rfl⟩ := Prod.mk.inj hb
      obtain ⟨rfl, hll⟩ := Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective (hJ.trans hJ'.symm))
      obtain rfl := eq_of_heq hll
      by_cases hii : i = i'
      · subst hii
        rw [hfi] at hfi'
        obtain ⟨-, hcu⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hfi')
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hcu)
        have hss : s ≠ s' := fun h ↦ hne (by rw [h])
        exact ((u.2 s s' l d d' hss hus hus').preimage _).mono (fst _ _) (fst _ _)
      · exact ((f.2 i i' j c c' hii (by simp only [outerData, hfi, Option.map_some])
          (by simp only [outerData, hfi', Option.map_some])).preimage _).mono (snd _ _) (snd _ _)
    exact fun a b J C D hab ↦ key _ _ J C D (finSigmaFinEquiv.symm.injective.ne hab)⟩ :
      LittleCubesTensor.Hom (k' + k) (∑ i, X.obj i) (∑ j, Y.obj j))
  map_id X := Subtype.ext <| funext fun a ↦ by
    change some (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm a).1, (finSigmaFinEquiv.symm a).2⟩,
      LittleCube.unit.prod LittleCube.unit) = some (a, LittleCube.unit)
    rw [Sigma.eta, Equiv.apply_symm_apply]
    refine congrArg some (Prod.ext rfl ?_)
    ext i <;> cases i using Fin.addCases <;>
      simp only [LittleCube.prod, LittleCube.unit, Fin.append_left, Fin.append_right,
        Pi.zero_apply, Pi.one_apply]
  map_comp {X Y Z} f g := Subtype.ext <| funext fun a ↦ by
    obtain ⟨⟨i, s⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    change Option.bind (compData f g _) _ =
      Option.bind (Option.bind (f.1 _) _) _
    rw [Equiv.symm_apply_apply]
    simp only [compData]
    rcases f.1 i with _ | ⟨j, c, u⟩; · rfl
    simp only [Option.bind_some]
    rcases hua : u.1 s with _ | ⟨l, e⟩
    · simp only [Option.map_none, Option.bind_none]
      rcases g.1 j with _ | ⟨r, d, v⟩; · rfl
      simp only [Option.map_some, Option.bind_some, LittleCubesTensor.Hom.comp, hua,
        Option.bind_none, Option.map_none]
    · simp only [Option.map_some, Option.bind_some]
      rw [Equiv.symm_apply_apply]
      rcases g.1 j with _ | ⟨r, d, v⟩; · rfl
      simp only [Option.map_some, Option.bind_some, LittleCubesTensor.Hom.comp, hua]
      rcases v.1 l with _ | ⟨t, e'⟩; · rfl
      simp only [Option.map_some]
      refine congrArg some (Prod.ext rfl ?_)
      ext m <;> cases m using Fin.addCases <;>
        simp only [LittleCube.prod, LittleCube.comp, Fin.append_left, Fin.append_right]

/-- `ξ : W → tE⊗_{k+1}` for `W = E₁ ≀ E_k`: `θ` with outer `E₁` (its coordinate last).
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
abbrev xi (k : ℕ) : WreathModel 1 k ⥤ LittleCubesTensor (k + 1) := totalFunctor 1 k

/-- `θ` restricted to `W₀ → E`: a morphism of `W₀` induces a bijection `⟨Σ mᵢ⟩° ≃ ⟨Σ m'ⱼ⟩°`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def totalFunctor₀ (k k' : ℕ) : Active₀ k k' ⥤ LittleCubesTensor.Envelope₀ (k' + k) where
  obj X := ⟨(totalFunctor k k').obj X.obj⟩
  map {X Y} f := ⟨(totalFunctor k k').map f.hom, by
    obtain ⟨-, e, he⟩ := f.property
    refine ⟨finSigmaFinEquiv.symm.trans (e.trans finSigmaFinEquiv), fun a ↦ ?_⟩
    have h : (((totalFunctor k k').map f.hom).1 a).map Prod.fst =
        (totalMap f.hom (finSigmaFinEquiv.symm a)).map finSigmaFinEquiv := by
      change Option.map _ (Option.bind (f.hom.1 _) _) = Option.map _ (Option.bind (f.hom.1 _) _)
      rcases f.hom.1 (finSigmaFinEquiv.symm a).1 with _ | ⟨j, c, u⟩; · rfl
      change Option.map _ (Option.map _ (u.1 _)) = Option.map _ (Option.map _ (u.1 _))
      rcases u.1 (finSigmaFinEquiv.symm a).2 with _ | ⟨l, d⟩ <;> rfl
    exact h.trans (by rw [he]; rfl)⟩
  map_id X := WideSubcategory.hom_ext _ ((totalFunctor k k').map_id X.obj)
  map_comp f g := WideSubcategory.hom_ext _ ((totalFunctor k k').map_comp f.hom g.hom)

/-- `ξ₀ : W₀ → E`, the restriction of `ξ`.
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
abbrev xi₀ (k : ℕ) : Active₀ 1 k ⥤ LittleCubesTensor.Envelope₀ (k + 1) := totalFunctor₀ 1 k

/-- The natural transformation `T → U ∘ ξ₀` of functors `W₀ᵒᵖ → Top`, `f ↦ ξ(f)` (`ξ` of an active
morphism is active, `ξ(⟨n⟩) = ⟨n⟩`, and `ξ` is continuous on mapping spaces).
See more: Lurie, Higher Algebra, Notation 5.1.2.14.
Catalogue: ht-not-sing-functor-active-morphism-summands-and-the-functors-t-u-c. -/
def tToU (k n : ℕ) :
    tFunctor₀ 1 k n ⟶ (xi₀ k).op ⋙ LittleCubesTensor.uFunctor₀ (k + 1) n where
  app W := TopCat.ofHom ⟨fun (f : (⟨W.unop.obj⟩ : Active 1 k) ⟶ ⟨single 1 k n⟩) ↦
    (⟨(xi k).map f.hom, fun a ↦ by
      obtain ⟨⟨j, c, u⟩, hfi, hu⟩ := f.property (finSigmaFinEquiv.symm a).1
      change Option.bind (f.hom.1 _) _ ≠ none
      rw [hfi, Option.bind_some]
      change Option.map _ (u.1 _) ≠ none
      rcases hua : u.1 (finSigmaFinEquiv.symm a).2 with _ | ⟨l, d⟩
      · exact absurd hua (hu _)
      · exact Option.some_ne_none _⟩ :
      (⟨(xi k).obj W.unop.obj⟩ : LittleCubesTensor.Envelope (k + 1)) ⟶ ⟨(n : ℕ)⟩), by
    have hc : ∀ m, Continuous fun c : LittleCube m ↦ (c.lo, c.hi) := fun _ ↦
      continuous_induced_dom
    have hlo : ∀ m, Continuous fun c : LittleCube m ↦ c.lo := fun m ↦ continuous_fst.comp (hc m)
    have hhi : ∀ m, Continuous fun c : LittleCube m ↦ c.hi := fun m ↦ continuous_snd.comp (hc m)
    have hprod : Continuous fun r : LittleCube k × LittleCube 1 ↦ r.1.prod r.2 :=
      continuous_induced_rng.2 (show Continuous fun r : LittleCube k × LittleCube 1 ↦
        (Fin.append r.1.lo r.2.lo, Fin.append r.1.hi r.2.hi) from
        ((Fin.continuous_append k 1).comp (((hlo k).comp continuous_fst).prodMk
          ((hlo 1).comp continuous_snd))).prodMk ((Fin.continuous_append k 1).comp
            (((hhi k).comp continuous_fst).prodMk ((hhi 1).comp continuous_snd))))
    refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun a ↦ ?_))
    change Continuous fun f : (⟨W.unop.obj⟩ : Active 1 k) ⟶ ⟨single 1 k n⟩ ↦
      Equiv.optionEquivSumPUnit.{0} _ ((f.hom.1 (finSigmaFinEquiv.symm a).1).bind fun p ↦
        (p.2.2.1 (finSigmaFinEquiv.symm a).2).map
          fun q ↦ (finSigmaFinEquiv ⟨p.1, q.1⟩, q.2.prod p.2.1))
    generalize finSigmaFinEquiv.symm a = x
    obtain ⟨i, s⟩ := x
    have h₁ : Continuous fun f : (⟨W.unop.obj⟩ : Active 1 k) ⟶ ⟨single 1 k n⟩ ↦ f.hom :=
      continuous_induced_dom
    have h₂ : Continuous fun g : Hom W.unop.obj (single 1 k n) ↦
        fun i ↦ Equiv.optionEquivSumPUnit.{0} _ (g.1 i) := continuous_induced_dom
    have h₃ : ∀ l, Continuous fun u : LittleCubesTensor.Hom k (W.unop.obj.obj i) l ↦
        fun s ↦ Equiv.optionEquivSumPUnit.{0} _ (u.1 s) := fun _ ↦ continuous_induced_dom
    refine ((Continuous.sumElim (f := fun p : Σ j : Fin (single 1 k n).len, LittleCube 1 ×
        LittleCubesTensor.Hom k (W.unop.obj.obj i) ((single 1 k n).obj j) ↦
          Equiv.optionEquivSumPUnit.{0} _ ((p.2.2.1 s).map
            fun q ↦ (finSigmaFinEquiv ⟨p.1, q.1⟩, q.2.prod p.2.1)))
        (g := fun _ ↦ Sum.inr PUnit.unit) (continuous_sigma fun j ↦ ?_) continuous_const).comp
          ((continuous_apply i).comp (h₂.comp h₁))).congr fun f ↦ ?_
    · refine ((Continuous.sumMap (f := fun r : LittleCube 1 × (Fin ((single 1 k n).obj j) ×
          LittleCube k) ↦ (finSigmaFinEquiv ⟨j, r.2.1⟩, r.2.2.prod r.1)) (g := fun _ ↦ PUnit.unit)
        (((continuous_of_discreteTopology (f := fun t : Fin ((single 1 k n).obj j) ↦
          finSigmaFinEquiv (⟨j, t⟩ : Σ j, Fin ((single 1 k n).obj j)))).comp
            (continuous_fst.comp continuous_snd)).prodMk
          (hprod.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
            continuous_const).comp (Homeomorph.prodSumDistrib.continuous.comp
              (continuous_fst.prodMk ((continuous_apply s).comp
                ((h₃ _).comp continuous_snd))))).congr fun x ↦ ?_
      change Sum.map _ _ (Homeomorph.prodSumDistrib (x.1, Equiv.optionEquivSumPUnit.{0} _
        (x.2.1 s))) = Equiv.optionEquivSumPUnit.{0} _ ((x.2.1 s).map _)
      rcases x.2.1 s with _ | ⟨l, d⟩ <;> rfl
    · change Sum.elim _ _ (Equiv.optionEquivSumPUnit.{0} _ (f.hom.1 i)) =
        Equiv.optionEquivSumPUnit.{0} _ ((f.hom.1 i).bind _)
      rcases f.hom.1 i with _ | p <;> rfl⟩
  naturality W W' g := by
    ext f
    exact WideSubcategory.hom_ext _ ((xi k).map_comp g.unop.hom f.hom)

end WreathModel

/-- An object `(I, ∼)` of `P`: `I ⊆ (−1, 1)` a finite union of open intervals, `∼` a convex
equivalence relation on `π₀(I)`, recorded as a relation on the points of `I`.
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
@[ext] structure PartitionedInterval where
  /-- The set `I`. -/
  carrier : Set ℝ
  subset_Ioo : carrier ⊆ Set.Ioo (-1) 1
  finite_union : ∃ s : Finset (ℝ × ℝ), carrier = ⋃ p ∈ s, Set.Ioo p.1 p.2
  /-- `rel x y` iff `x, y ∈ I` and `[x] ∼ [y]`. -/
  rel : ℝ → ℝ → Prop
  mem_of_rel : ∀ x y, rel x y → x ∈ carrier ∧ y ∈ carrier
  rel_of_mem_component : ∀ x ∈ carrier, ∀ y ∈ connectedComponentIn carrier x, rel x y
  rel_symm : ∀ x y, rel x y → rel y x
  rel_trans : ∀ x y z, rel x y → rel y z → rel x z
  convex : ∀ x y z, x < y → y < z → y ∈ carrier → rel x z → rel x y

/-- `(I, ∼) ≤ (I', ∼')` iff `I ⊆ I'` and `[x] ∼' [y]` implies `[x] ∼ [y]` for `x, y ∈ I`.
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
instance : PartialOrder PartitionedInterval where
  le P Q := P.carrier ⊆ Q.carrier ∧ ∀ x y, x ∈ P.carrier → y ∈ P.carrier → Q.rel x y → P.rel x y
  le_refl _ := ⟨subset_rfl, fun _ _ _ _ h ↦ h⟩
  le_trans _ _ _ hPQ hQR := ⟨hPQ.1.trans hQR.1, fun x y hx hy h ↦
    hPQ.2 x y hx hy (hQR.2 x y (hPQ.1 hx) (hPQ.1 hy) h)⟩
  le_antisymm P Q hPQ hQP := by
    have hc : P.carrier = Q.carrier := hPQ.1.antisymm hQP.1
    refine PartitionedInterval.ext hc (funext fun x ↦ funext fun y ↦ propext ⟨fun h ↦ ?_, ?_⟩)
    · have := P.mem_of_rel x y h
      exact hQP.2 x y (hc ▸ this.1) (hc ▸ this.2) h
    · intro h
      have := Q.mem_of_rel x y h
      exact hPQ.2 x y (hc ▸ this.1) (hc ▸ this.2) h

/-- `T_{I,∼}(W) ⊆ T(W)`, `W = (⟨m₁⟩, …, ⟨m_b⟩)` in `E₁ ≀ E_k`: the `f = (c, g₁, …, g_b)` with
every cube `cₐ` in `I`, and `gₐ`, `gₐ'` of disjoint images whenever `a ≠ a'`, `λ(a) ∼ λ(a')`
(the sets of the subfunctor `WreathModel.intervalSubfunctor`).
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
def WreathModel.intervalSubset {k : ℕ} (P : PartitionedInterval) (n : ℕ)
    (W : WreathModel.Active 1 k) : Set ((WreathModel.tFunctor 1 k n).obj (op W)) :=
  {f | (∀ i p, f.hom.1 i = some p → p.2.1.coordInterval 0 ⊆ P.carrier) ∧
    ∀ i i' p p', i ≠ i' → f.hom.1 i = some p → f.hom.1 i' = some p' →
      P.rel (p.2.1.coordMid 0) (p'.2.1.coordMid 0) →
      ∀ a a' l d d', p.2.2.1 a = some (l, d) → p'.2.2.1 a' = some (l, d') →
        Disjoint d.openBox d'.openBox}

/-- `U_{I,∼}(E) ⊆ U(E)`, `E = ⟨m⟩` in `tE⊗_{k+1}`: the `f` with `p₁ ∘ f` (last coordinate) in
`I`, and `{i} × 2^{k+1}`, `{j} × 2^{k+1}` of disjoint images under `p₀ ∘ f` when `i ≠ j`,
`λ(i) ∼ λ(j)` (the sets of the subfunctor `LittleCubesTensor.intervalSubfunctor`).
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
def LittleCubesTensor.intervalSubset {k : ℕ} (P : PartitionedInterval) (n : ℕ)
    (E : Envelope (k + 1)) : Set ((uFunctor (k + 1) n).obj (op E)) :=
  {f | (∀ a j d, f.hom.1 a = some (j, d) → d.coordInterval (Fin.last k) ⊆ P.carrier) ∧
    ∀ a a' j d d', a ≠ a' → f.hom.1 a = some (j, d) → f.hom.1 a' = some (j, d') →
      P.rel (d.coordMid (Fin.last k)) (d'.coordMid (Fin.last k)) →
      Disjoint (Set.univ.pi fun i : Fin k ↦ Set.Ioo (d.lo i.castSucc) (d.hi i.castSucc))
        (Set.univ.pi fun i : Fin k ↦ Set.Ioo (d'.lo i.castSucc) (d'.hi i.castSucc))}

/-- The subfunctor `T_{I,∼}` of the underlying set-valued functor `T ⋙ forget` of `T : W₀ᵒᵖ → Top`,
`T_{I,∼}(W) = intervalSubset P n W`:
precomposition with a morphism of `W₀` (bijective on `⟨Σ mᵢ⟩°`) preserves both conditions. On all
active morphisms of `W` it would not: merging two blocks can make fibre maps overlap.
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
def WreathModel.intervalSubfunctor {k : ℕ} (P : PartitionedInterval) (n : ℕ) :
    Subfunctor (WreathModel.tFunctor₀ 1 k n ⋙ forget TopCat) where
  obj W := WreathModel.intervalSubset P n ⟨W.unop.obj⟩
  map {W W'} g f hf := by
    obtain ⟨-, e, he⟩ := g.unop.property
    have hI : ∀ c d : LittleCube 1, (c.comp d).coordInterval 0 ⊆ c.coordInterval 0 :=
      fun c d x hx ↦ by
        simp only [LittleCube.coordInterval, LittleCube.comp, Set.mem_Ioo] at hx ⊢
        have hw := sub_pos.2 (c.lo_lt_hi 0)
        constructor <;> nlinarith [mul_nonneg hw.le (d.zero_le_lo 0),
          mul_le_mul_of_nonneg_left (d.hi_le_one 0) hw.le]
    have hmid : ∀ c : LittleCube 1, c.coordMid 0 ∈ c.coordInterval 0 := fun c ↦ by
      simp only [LittleCube.coordMid, LittleCube.coordInterval, Set.mem_Ioo]
      constructor <;> linarith [c.lo_lt_hi 0]
    have hrel : ∀ c d : LittleCube 1, c.coordInterval 0 ⊆ P.carrier →
        P.rel (c.coordMid 0) ((c.comp d).coordMid 0) := fun c d hc ↦
      P.rel_of_mem_component _ (hc (hmid c)) _ ((isPreconnected_Ioo.subset_connectedComponentIn
        (hmid c) hc) (hI c d (hmid _)))
    have hsub : ∀ c d : LittleCube k, (c.comp d).openBox ⊆ c.openBox := fun c d x hx ↦
      Set.mem_univ_pi.2 fun i ↦ by
        have := Set.mem_univ_pi.1 hx i; simp only [LittleCube.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (c.lo_lt_hi i)
        constructor <;> nlinarith [mul_nonneg hw.le (d.zero_le_lo i),
          mul_le_mul_of_nonneg_left (d.hi_le_one i) hw.le]
    refine ⟨fun i p hp ↦ ?_, fun i i' p p' hii hp hp' hr a a' l d d' hd hd' ↦ ?_⟩
    · obtain ⟨⟨j, c, u⟩, -, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨⟨z, c₁, v⟩, hfj, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact (hI _ _).trans (hf.1 j _ hfj)
    · obtain ⟨⟨j, c, u⟩, hgi, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨⟨z, c₁, v⟩, hfj, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨⟨j', c', u'⟩, hgi', hp'⟩ := Option.bind_eq_some_iff.1 hp'
      obtain ⟨⟨z', c₁', v'⟩, hfj', rfl⟩ := Option.map_eq_some_iff.1 hp'
      obtain ⟨⟨b, e₁⟩, hua, hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain ⟨⟨l₁, e₂⟩, hvb, hd⟩ := Option.map_eq_some_iff.1 hd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      obtain ⟨⟨b', e₁'⟩, hua', hd'⟩ := Option.bind_eq_some_iff.1 hd'
      obtain ⟨⟨l₂, e₂'⟩, hvb', hd'⟩ := Option.map_eq_some_iff.1 hd'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd'
      refine Disjoint.mono (hsub _ _) (hsub _ _) ?_
      by_cases hjj : j = j'
      · subst hjj
        rw [hfj] at hfj'
        obtain ⟨rfl, hcv⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hfj')
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hcv)
        refine v.2 b b' _ e₂ e₂' (fun hbb ↦ hii ?_) hvb hvb'
        have hg₁ : g.unop.hom.1 i = some ⟨j, c, u⟩ := hgi
        have hg₂ : g.unop.hom.1 i' = some ⟨j, c', u'⟩ := hgi'
        have hu₁ : u.1 a = some (b, e₁) := hua
        have hu₂ : u'.1 a' = some (b', e₁') := hua'
        have h1 := he ⟨i, a⟩
        have h2 := he ⟨i', a'⟩
        simp only [totalMap, hg₁, hg₂, Option.bind_some, hu₁, hu₂] at h1 h2
        subst hbb
        exact congrArg Sigma.fst (e.injective (Option.some.inj (h1.symm.trans h2)))
      · exact hf.2 j j' _ _ hjj hfj hfj' (P.rel_trans _ _ _ (hrel c₁ c (hf.1 j _ hfj))
          (P.rel_trans _ _ _ hr (P.rel_symm _ _ (hrel c₁' c' (hf.1 j' _ hfj'))))) b b' _ e₂ e₂'
          hvb hvb'

/-- The subfunctor `U_{I,∼}` of the underlying set-valued functor `U ⋙ forget` of `U : Eᵒᵖ → Top`,
`U_{I,∼}(E) = intervalSubset P n E`:
precomposition with a morphism of `E` (bijective over `Fin∗`) preserves both conditions.
See more: Lurie, Higher Algebra, Construction 5.1.2.15.
Catalogue: ht-con-poset-of-partitioned-interval-data-and-subfunctors-t-i-u-i. -/
def LittleCubesTensor.intervalSubfunctor {k : ℕ} (P : PartitionedInterval) (n : ℕ) :
    Subfunctor (uFunctor₀ (k + 1) n ⋙ forget TopCat) where
  obj E := intervalSubset P n ⟨E.unop.obj⟩
  map {E E'} g f hf := by
    obtain ⟨e, he⟩ := g.unop.property
    have hlo : ∀ (c d : LittleCube (k + 1)) i,
        c.lo i ≤ (c.comp d).lo i ∧ (c.comp d).hi i ≤ c.hi i := fun c d i ↦ by
      have hw := sub_pos.2 (c.lo_lt_hi i)
      simp only [LittleCube.comp]
      constructor <;> nlinarith [mul_nonneg hw.le (d.zero_le_lo i),
        mul_le_mul_of_nonneg_left (d.hi_le_one i) hw.le]
    have hI : ∀ c d : LittleCube (k + 1),
        (c.comp d).coordInterval (Fin.last k) ⊆ c.coordInterval (Fin.last k) := fun c d ↦
      Set.Ioo_subset_Ioo (by linarith [(hlo c d (Fin.last k)).1])
        (by linarith [(hlo c d (Fin.last k)).2])
    have hmid : ∀ c : LittleCube (k + 1), c.coordMid (Fin.last k) ∈ c.coordInterval (Fin.last k) :=
      fun c ↦ by
        simp only [LittleCube.coordMid, LittleCube.coordInterval, Set.mem_Ioo]
        constructor <;> linarith [c.lo_lt_hi (Fin.last k)]
    have hrel : ∀ c d : LittleCube (k + 1), c.coordInterval (Fin.last k) ⊆ P.carrier →
        P.rel (c.coordMid (Fin.last k)) ((c.comp d).coordMid (Fin.last k)) := fun c d hc ↦
      P.rel_of_mem_component _ (hc (hmid c)) _ ((isPreconnected_Ioo.subset_connectedComponentIn
        (hmid c) hc) (hI c d (hmid _)))
    have hpr : ∀ c d : LittleCube (k + 1),
        (Set.univ.pi fun i : Fin k ↦ Set.Ioo ((c.comp d).lo i.castSucc) ((c.comp d).hi i.castSucc))
          ⊆ Set.univ.pi fun i : Fin k ↦ Set.Ioo (c.lo i.castSucc) (c.hi i.castSucc) := fun c d ↦
      Set.pi_mono fun i _ ↦ Set.Ioo_subset_Ioo (hlo c d _).1 (hlo c d _).2
    refine ⟨fun a j d h ↦ ?_, fun a a' j d d' hne ha ha' hr ↦ ?_⟩
    · obtain ⟨⟨b, c⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨j₁, d₁⟩, hfb, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (hI _ _).trans (hf.1 b _ d₁ hfb)
    · obtain ⟨⟨b, c⟩, hga, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨⟨j₁, d₁⟩, hfb, ha⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
      obtain ⟨⟨b', c'⟩, hga', ha'⟩ := Option.bind_eq_some_iff.1 ha'
      obtain ⟨⟨j₂, d₂⟩, hfb', ha'⟩ := Option.map_eq_some_iff.1 ha'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha'
      have hg₁ : g.unop.hom.1 a = some (b, c) := hga
      have hg₂ : g.unop.hom.1 a' = some (b', c') := hga'
      have h1 : b = e a :=
        Option.some.inj ((congrArg (Option.map Prod.fst) hg₁).symm.trans (he a))
      have h2 : b' = e a' :=
        Option.some.inj ((congrArg (Option.map Prod.fst) hg₂).symm.trans (he a'))
      have hbb : b ≠ b' := fun h ↦ hne (e.injective (h1.symm.trans (h.trans h2)))
      exact (hf.2 b b' _ d₁ d₂ hbb hfb hfb' (P.rel_trans _ _ _ (hrel d₁ c (hf.1 b _ d₁ hfb))
        (P.rel_trans _ _ _ hr (P.rel_symm _ _ (hrel d₂ c' (hf.1 b' _ d₂ hfb')))))).mono
          (hpr _ _) (hpr _ _)

namespace LittleCubesTensor

/-- An object `(⟨m⟩, ρ)` of `J_a` and of `E_a`: `ρ : ⟨a⟩ → ⟨m⟩` injective.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
structure Marked (k a : ℕ) where
  /-- The object `⟨m⟩`. -/
  card : ℕ
  /-- The injection `ρ`. -/
  mark : Fin a ↪ Fin card

/-- Morphisms of `E_a = tE⊗_k ×_{Fin∗} J_a`: morphisms over a bijection `α` with `α ∘ ρ = ρ'`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.Hom {k a : ℕ} (X Y : Marked k a) : Type :=
  {f : LittleCubesTensor.Hom k X.card Y.card //
    (∃ e : Fin X.card ≃ Fin Y.card, ∀ x, f.base x = some (e x)) ∧
      ∀ r, f.base (X.mark r) = some (Y.mark r)}

/-- `E_a` as a category (hom-sets topologised below).
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
instance (k a : ℕ) : Category (Marked k a) where
  Hom := Marked.Hom
  id X := ⟨Hom.id k X.card, ⟨Equiv.refl _, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  comp {X Y Z} f g := ⟨f.1.comp g.1, by
    have hb : ∀ x, (f.1.comp g.1).base x = (f.1.base x).bind g.1.base := fun x ↦ by
      simp only [Hom.base, Hom.comp]
      rcases f.1.1 x with _ | ⟨j, c⟩; · rfl
      simp only [Option.bind_some, Option.map_some, Hom.base]
      rcases g.1.1 j with _ | ⟨l, d⟩ <;> rfl
    obtain ⟨⟨e, he⟩, hm⟩ := f.2
    obtain ⟨⟨e', he'⟩, hm'⟩ := g.2
    exact ⟨⟨e.trans e', fun x ↦ by simp only [hb, he, Option.bind_some, he', Equiv.trans_apply]⟩,
      fun r ↦ by simp only [hb, hm, Option.bind_some, hm']⟩⟩
  id_comp f := Subtype.ext (@Category.id_comp (LittleCubesTensor k) _ _ _ f.1)
  comp_id f := Subtype.ext (@Category.comp_id (LittleCubesTensor k) _ _ _ f.1)
  assoc f g h := Subtype.ext (@Category.assoc (LittleCubesTensor k) _ _ _ _ _ f.1 g.1 h.1)

/-- `Map_{E_a}(X, Y)` with the subspace topology of `Map_{tE⊗_k}(⟨m⟩, ⟨m'⟩)`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
instance (k a : ℕ) (X Y : Marked k a) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f : Marked.Hom X Y ↦ f.1) inferInstance

/-- The topological category `E_a` (`EnrichedOrdinaryCategory TopCat`): composition restricted
from `Hom.compMap` on `tE⊗_k`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
instance (k a : ℕ) : EnrichedOrdinaryCategory TopCat.{0} (Marked k a) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ ↦ 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p ↦ p.1 ≫ p.2, continuous_induced_rng.2
    ((Hom.compMap k X.card Y.card Z.card).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.1)).prodMap
        (continuous_induced_dom (f := fun f : Y ⟶ Z ↦ f.1))))⟩
  id_comp X Y := TopCat.ext fun p ↦ Category.id_comp p
  comp_id X Y := TopCat.ext fun p ↦ Category.comp_id p
  assoc W X Y Z := by ext p; exact Category.assoc p.1 p.2.1 p.2.2
  homEquiv {X Y} :=
    { toFun f := TopCat.ofHom ⟨fun _ ↦ f, continuous_const⟩
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext ⟨⟩; rfl }
  homEquiv_id _ := by ext ⟨⟩; rfl
  homEquiv_comp _ _ := by ext ⟨⟩; rfl

/-- The forgetful functor `E_a → Env(E_k)` (morphisms of `E_a` are active).
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.toEnvelope (k a : ℕ) : Marked k a ⥤ Envelope k where
  obj X := ⟨X.card⟩
  map f := ⟨f.1, fun x hx ↦ by
    obtain ⟨⟨e, he⟩, -⟩ := f.2
    have := he x
    simp only [Hom.base, ne_eq, hx, Option.map_none, reduceCtorEq] at this⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `U^a(⟨m⟩, ρ) = Map^act_{tE⊗_k}(⟨m⟩, ⟨1⟩)`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.uFunctor (k a : ℕ) : (Marked k a)ᵒᵖ ⥤ TopCat :=
  (Marked.toEnvelope k a).op ⋙ LittleCubesTensor.uFunctor k 1

/-- The action `Map_{E_a}(X, Y) × U^a(Y) → U^a(X)`, `(α, f) ↦ U^a(α)(f) = f ∘ α`, jointly
continuous: with it `U^a` is a topological functor on `E_a`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.uAction (k a : ℕ) (X Y : Marked k a) :
    C((X ⟶ Y) × (Marked.uFunctor k a).obj (op Y), (Marked.uFunctor k a).obj (op X)) where
  toFun p := (Marked.uFunctor k a).map p.1.op p.2
  continuous_toFun := by
    let (m : LittleCubesTensor k) (l : ℕ) : TopologicalSpace (LittleCubesTensor.Hom k m l) :=
      instTopologicalSpaceHom k m l
    exact continuous_induced_rng.2 ((Hom.compMap k X.card Y.card 1).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.1)).prodMap
        (continuous_induced_dom (f := fun f : (⟨Y.card⟩ : Envelope k) ⟶ ⟨(1 : ℕ)⟩ ↦ f.hom))))

/-- `ρ` as the active morphism `⟨a⟩ → ⟨m⟩` of `tE⊗_k` with unit cubes.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.markHom {k a : ℕ} (X : Marked k a) : (⟨a⟩ : Envelope k) ⟶ ⟨X.card⟩ :=
  ⟨(⟨fun r ↦ some (X.mark r, LittleCube.unit), fun _ _ _ _ _ h hr hr' ↦ absurd
    (X.mark.injective ((congrArg Prod.fst (Option.some.inj hr)).trans
      (congrArg Prod.fst (Option.some.inj hr')).symm)) h⟩ : LittleCubesTensor.Hom k a X.card),
    fun _ ↦ Option.some_ne_none _⟩

/-- `U₀^a = Map^act(⟨a⟩, ⟨1⟩)` and the map `U^a(⟨m⟩, ρ) → U₀^a`, composition with `ρ`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.uRestrict {k a : ℕ} (X : Marked k a) :
    (Marked.uFunctor k a).obj (op X) ⟶ (LittleCubesTensor.uFunctor k 1).obj (op ⟨a⟩) :=
  (LittleCubesTensor.uFunctor k 1).map X.markHom.op

/-- The objectwise set of HA Remark 5.1.3.10 behind `Û_{I,∼}(E, ρ)`: `f ∈ U_{I,∼}(E)` with
`p(r) ∈ f({ρ(r)} × 2^{k+1})`. Only a set: it is not stable under the action of `E_a` on `U^a`, so
it is not the subfunctor `Û_{I,∼} ⊆ Û` (whose functoriality is that of `Ũ^a`, not declared).
See more: Lurie, Higher Algebra, Construction 5.1.3.11 and Remark 5.1.3.10.
Catalogue: ht-con-subfunctors-t-hat-i-and-u-hat-i-indexed-by-the-poset-p. -/
def Marked.hatIntervalSubset {k a : ℕ} (P : PartitionedInterval) (p : Fin a → Fin (k + 1) → ℝ)
    (X : Marked (k + 1) a) : Set ((Marked.uFunctor (k + 1) a).obj (op X)) :=
  {f | f ∈ intervalSubset P 1 ⟨X.card⟩ ∧
    ∀ r j d, f.hom.1 (X.mark r) = some (j, d) → p r ∈ d.openBox}

end LittleCubesTensor

namespace WreathModel

/-- An object `(W, ρ)` of `J'_a` and of `W_a`: `ρ : ⟨a⟩° → ⟨Σ mᵢ⟩°` inducing an injection into
`⟨b⟩°`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
structure Marked (k k' a : ℕ) extends WreathModel k k' where
  /-- The marking `ρ`. -/
  mark : Fin a → Σ i : Fin len, Fin (obj i)
  mark_fst_injective : Function.Injective fun r ↦ (mark r).1

/-- Morphisms of `W_a = W ×_{N(Fin∗)_q} J'_a`: morphisms of `W₀` with `α ∘ ρ = ρ'`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.Hom {k k' a : ℕ} (X Y : Marked k k' a) : Type :=
  {f : WreathModel.Hom X.toWreathModel Y.toWreathModel // (activeMorphisms k k' f ∧
    ∃ e : (Σ i, Fin (X.obj i)) ≃ Σ j, Fin (Y.obj j), ∀ x, totalMap f x = some (e x)) ∧
      ∀ r, totalMap f (X.mark r) = some (Y.mark r)}

/-- `W_a` as a category (hom-sets topologised below).
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
instance (k k' a : ℕ) : Category (Marked k k' a) where
  Hom := Marked.Hom
  id X := ⟨Hom.id _, ⟨(activeMorphisms k k').id_mem _, Equiv.refl _, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  comp {X Y Z} f g := ⟨f.1.comp g.1, (zeroMorphisms k k').comp_mem f.1 g.1 f.2.1 g.2.1,
    fun r ↦ (totalMap_comp f.1 g.1 _).trans (by rw [f.2.2 r, Option.bind_some, g.2.2 r])⟩
  id_comp f := Subtype.ext (Category.id_comp (obj := WreathModel k k') f.1)
  comp_id f := Subtype.ext (Category.comp_id (obj := WreathModel k k') f.1)
  assoc f g h := Subtype.ext (Category.assoc (obj := WreathModel k k') f.1 g.1 h.1)

/-- `Map_{W_a}(X, Y)` with the subspace topology of `Map_W(W, W')`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
instance (k k' a : ℕ) (X Y : Marked k k' a) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f : Marked.Hom X Y ↦ f.1) inferInstance

/-- The topological category `W_a` (`EnrichedOrdinaryCategory TopCat`): composition restricted
from `compMap` on `W`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
instance (k k' a : ℕ) : EnrichedOrdinaryCategory TopCat.{0} (Marked k k' a) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ ↦ 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p ↦ p.1 ≫ p.2, continuous_induced_rng.2
    ((compMap X.toWreathModel Y.toWreathModel Z.toWreathModel).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.1)).prodMap
        (continuous_induced_dom (f := fun f : Y ⟶ Z ↦ f.1))))⟩
  id_comp X Y := TopCat.ext fun p ↦ Category.id_comp p
  comp_id X Y := TopCat.ext fun p ↦ Category.comp_id p
  assoc W X Y Z := by ext p; exact Category.assoc p.1 p.2.1 p.2.2
  homEquiv {X Y} :=
    { toFun f := TopCat.ofHom ⟨fun _ ↦ f, continuous_const⟩
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext ⟨⟩; rfl }
  homEquiv_id _ := by ext ⟨⟩; rfl
  homEquiv_comp _ _ := by ext ⟨⟩; rfl

/-- The forgetful functor `W_a → W` (into the active morphisms).
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.toActive (k k' a : ℕ) : Marked k k' a ⥤ Active k k' where
  obj X := ⟨X.toWreathModel⟩
  map f := ⟨f.1, f.2.1.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `T^a(W, ρ)`: the summand of `Map_W(W, ⟨1⟩)` of maps active on `⟨b⟩` and on `⟨Σ mᵢ⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.tFunctor (k a : ℕ) : (Marked 1 k a)ᵒᵖ ⥤ TopCat :=
  (Marked.toActive 1 k a).op ⋙ WreathModel.tFunctor 1 k 1

/-- The action `Map_{W_a}(X, Y) × T^a(Y) → T^a(X)`, `(α, f) ↦ T^a(α)(f) = f ∘ α`, jointly
continuous: with it `T^a` is a topological functor on `W_a`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.tAction (k a : ℕ) (X Y : Marked 1 k a) :
    C((X ⟶ Y) × (Marked.tFunctor k a).obj (op Y), (Marked.tFunctor k a).obj (op X)) where
  toFun p := (Marked.tFunctor k a).map p.1.op p.2
  continuous_toFun := continuous_induced_rng.2
    ((compMap X.toWreathModel Y.toWreathModel (single 1 k 1)).continuous.comp
      ((continuous_induced_dom (f := fun f : X ⟶ Y ↦ f.1)).prodMap
        (continuous_induced_dom (f := fun f : (⟨Y.toWreathModel⟩ : Active 1 k) ⟶
          ⟨single 1 k 1⟩ ↦ f.hom))))

/-- `(⟨1⟩, …, ⟨1⟩)` (`a` terms); `T(⟨1⟩^a) ≅ Rect(⟨a⟩° × 2¹, 2¹) × Rect(2^k, 2^k)^a = T₀^a`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def ones (k k' a : ℕ) : WreathModel k k' := ⟨a, fun _ ↦ 1⟩

/-- `ρ` as an active morphism `(⟨1⟩, …, ⟨1⟩) → W` of `W` with unit cubes.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.markHom {k k' a : ℕ} (X : Marked k k' a) :
    (⟨ones k k' a⟩ : Active k k') ⟶ ⟨X.toWreathModel⟩ :=
  ⟨(⟨fun r ↦ some ⟨(X.mark r).1, LittleCube.unit, ⟨fun _ ↦ some ((X.mark r).2, LittleCube.unit),
      fun s s' _ _ _ h _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) s s') h⟩⟩,
    fun _ _ _ _ _ h hr hr' ↦ absurd (X.mark_fst_injective ((congrArg Prod.fst
      (Option.some.inj hr)).trans (congrArg Prod.fst (Option.some.inj hr')).symm)) h⟩ :
        WreathModel.Hom (ones k k' a) X.toWreathModel),
    fun _ ↦ ⟨_, rfl, fun _ ↦ Option.some_ne_none _⟩⟩

/-- The map `T^a(W, ρ) → T₀^a = T(⟨1⟩^a)`, composition with `ρ`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.tRestrict {k a : ℕ} (X : Marked 1 k a) :
    (Marked.tFunctor k a).obj (op X) ⟶ (WreathModel.tFunctor 1 k 1).obj (op ⟨ones 1 k a⟩) :=
  (WreathModel.tFunctor 1 k 1).map X.markHom.op

/-- `ξ₀ : W_a → E_a`, the restriction of `ξ`: `(W, ρ) ↦ (⟨Σ mᵢ⟩, ρ)` (indices `Σ i, ⟨mᵢ⟩°` via
`finSigmaFinEquiv`), `f ↦ ξ(f)`; the base of `ξ(f)` is the total map of `f`, as in `xi₀`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4 and Proposition 5.1.3.6.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.xi₀ (k a : ℕ) : Marked 1 k a ⥤ LittleCubesTensor.Marked (k + 1) a where
  obj X := ⟨∑ i, X.obj i, ⟨fun r ↦ finSigmaFinEquiv (X.mark r), fun r s h ↦
    X.mark_fst_injective (congrArg Sigma.fst (finSigmaFinEquiv.injective h))⟩⟩
  map {X Y} f := by
    have hb : ∀ a', ((xi k).map f.1 :
        LittleCubesTensor.Hom (k + 1) (∑ i, X.obj i) (∑ j, Y.obj j)).base a' =
        (totalMap f.1 (finSigmaFinEquiv.symm a')).map finSigmaFinEquiv := fun a' ↦ by
      change Option.map _ (Option.bind (f.1.1 _) _) = Option.map _ (Option.bind (f.1.1 _) _)
      rcases f.1.1 (finSigmaFinEquiv.symm a').1 with _ | ⟨j, c, u⟩; · rfl
      change Option.map _ (Option.map _ (u.1 _)) = Option.map _ (Option.map _ (u.1 _))
      rcases u.1 (finSigmaFinEquiv.symm a').2 with _ | ⟨l, d⟩ <;> rfl
    exact ⟨(xi k).map f.1, by
        obtain ⟨-, e, he⟩ := f.2.1
        exact ⟨finSigmaFinEquiv.symm.trans (e.trans finSigmaFinEquiv),
          fun a' ↦ (hb a').trans (by rw [he]; rfl)⟩,
      fun r ↦ by
        change LittleCubesTensor.Hom.base _ (finSigmaFinEquiv (X.mark r)) = _
        exact (hb _).trans (by rw [Equiv.symm_apply_apply, f.2.2 r]; rfl)⟩
  map_id X := Subtype.ext ((xi k).map_id X.toWreathModel)
  map_comp f g := Subtype.ext ((xi k).map_comp f.1 g.1)

/-- The natural transformation `T^a → U^a ∘ ξ₀` of functors `W_aᵒᵖ → Top`, `f ↦ ξ(f)`: the
components of `tToU` (at `n = 1`) at the underlying objects of `W₀`.
See more: Lurie, Higher Algebra, Notation 5.1.3.4 and Proposition 5.1.3.6.
Catalogue: ht-not-indexing-categories-j-a-j-a-w-a-e-a-and-the-functors-t-a-u-a. -/
def Marked.tToU (k a : ℕ) :
    Marked.tFunctor k a ⟶ (Marked.xi₀ k a).op ⋙ LittleCubesTensor.Marked.uFunctor (k + 1) a where
  app X := (WreathModel.tToU k 1).app (op ⟨X.unop.toWreathModel⟩)
  naturality X Y g := (WreathModel.tToU k 1).naturality (Quiver.Hom.op
    (⟨g.unop.1, g.unop.2.1⟩ : (⟨Y.unop.toWreathModel⟩ : Active₀ 1 k) ⟶ ⟨X.unop.toWreathModel⟩))

/-- The objectwise set of HA Remark 5.1.3.10 behind `T̂_{I,∼}(W, ρ)`: `f ∈ T_{I,∼}(W)` with `p(r)`
in the cube `f({ρ(r)} × 2^{k+1})` (inner cube × outer interval, the `E₁`-coordinate last). Only a
set: it is not stable under the action of `W_a` on `T^a`, so it is not the subfunctor
`T̂_{I,∼} ⊆ T̂` (whose functoriality is that of `T̃^a`, not declared).
See more: Lurie, Higher Algebra, Construction 5.1.3.11 and Remark 5.1.3.10.
Catalogue: ht-con-subfunctors-t-hat-i-and-u-hat-i-indexed-by-the-poset-p. -/
def Marked.hatIntervalSubset {k a : ℕ} (P : PartitionedInterval) (p : Fin a → Fin (k + 1) → ℝ)
    (X : Marked 1 k a) : Set ((Marked.tFunctor k a).obj (op X)) :=
  {f | f ∈ intervalSubset P 1 ⟨X.toWreathModel⟩ ∧ ∀ r q, f.hom.1 (X.mark r).1 = some q →
    ∀ l d, q.2.2.1 (X.mark r).2 = some (l, d) → p r ∈ (d.prod q.2.1).openBox}

end WreathModel

end Operad
