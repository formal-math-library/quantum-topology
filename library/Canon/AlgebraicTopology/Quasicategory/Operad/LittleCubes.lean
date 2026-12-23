import Canon.AlgebraicTopology.Operad.Colored
import Canon.AlgebraicTopology.Operad.LittleCubes
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Enriched.EnrichedCat
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Logic.Equiv.Option
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# The topological category of little cubes

For `k ≥ 0` the category `tE⊗_k` has the objects `⟨n⟩`; a morphism `⟨m⟩ → ⟨n⟩` is a map of
pointed finite sets with a rectilinear embedding of the cubes over each point of `⟨n⟩°`, recorded
by the corners of little cubes in the unit cube.  Spaces of morphisms are topologised by the
corners and composition composes the embeddings.

## Main definitions

* `Operad.LittleCubesTensor k`: the category `tE⊗_k`, enriched in spaces.
* `Operad.LittleCubesTensor.stabilization`, `Operad.LittleCubesTensor.smashFunctor`: the functors
  that raise the dimension.
* `Operad.LittleCubesTensor.activeMorphisms`, `Operad.LittleCubesTensor.Envelope`: the active
  morphisms and the category that they form.
* `Operad.IsGenericRect`, `Operad.LittleCubesTensor.Hom.IsGeneric`: generic embeddings.
* `SimplicialColoredOperad.tensorMap`, `SimplicialColoredOperad.strictExt`,
  `SimplicialColoredOperad.ExtChain`: strict extensions of active morphisms of a unital
  simplicial operad.
-/

universe u v

open CategoryTheory Simplicial

namespace Operad

namespace LittleCubesTensor

/-- A morphism `⟨m⟩ → ⟨n⟩` of `tE⊗_k`: `α : ⟨m⟩ → ⟨n⟩` in `Fin∗` with a rectilinear embedding
`2^k × α⁻¹{j} → 2^k` for each `j ∈ ⟨n⟩°` (cubes of a fibre with pairwise disjoint interiors).
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
def Hom (k m n : ℕ) : Type :=
  {φ : Fin m → Option (Fin n × LittleCube k) // ∀ a b j c d, a ≠ b → φ a = some (j, c) →
    φ b = some (j, d) → Disjoint c.openBox d.openBox}

/-- `Hom(⟨m⟩, ⟨n⟩)` topologised as `⊔_α ∏_j Rect(2^k × α⁻¹{j}, 2^k)`, i.e. inside `(2^k ⊔ ∗)^m`.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
instance (k m n : ℕ) : TopologicalSpace (Hom k m n) :=
  .induced (fun φ a ↦ Equiv.optionEquivSumPUnit.{0} _ (φ.1 a)) inferInstance

/-- The identity of `⟨n⟩`: `α = id`, each embedding `2^k × {j} → 2^k` the identity.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
def Hom.id (k n : ℕ) : Hom k n n :=
  ⟨fun a ↦ some (a, LittleCube.unit), fun _ _ _ _ _ hab ha hb ↦ (hab ((congrArg Prod.fst
    (Option.some.inj ha)).trans (congrArg Prod.fst (Option.some.inj hb)).symm)).elim⟩

/-- The composite of `f : ⟨l⟩ → ⟨m⟩` and `g : ⟨m⟩ → ⟨n⟩`: `β ∘ α`, the cube of `a` being the
cube of `α a` composed with that of `a` (the embedding `g ∘ f`).
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
def Hom.comp {k l m n : ℕ} (f : Hom k l m) (g : Hom k m n) : Hom k l n :=
  ⟨fun a ↦ (f.1 a).bind fun p ↦ (g.1 p.1).map fun q ↦ (q.1, q.2.comp p.2), by
    have sub : ∀ c d : LittleCube k, (c.comp d).openBox ⊆ c.openBox := fun c d x hx ↦
      Set.mem_univ_pi.2 fun i ↦ by
        have := Set.mem_univ_pi.1 hx i; simp only [LittleCube.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (c.lo_lt_hi i)
        constructor <;> nlinarith [mul_nonneg hw.le (d.zero_le_lo i),
          mul_le_mul_of_nonneg_left (d.hi_le_one i) hw.le]
    have back : ∀ c d : LittleCube k, (c.comp d).openBox ⊆
        (fun x i ↦ (x i - c.lo i) / (c.hi i - c.lo i)) ⁻¹' d.openBox := fun c d x hx ↦
      Set.mem_univ_pi.2 fun i ↦ by
        have := Set.mem_univ_pi.1 hx i; simp only [LittleCube.comp, Set.mem_Ioo] at this ⊢
        have hw := sub_pos.2 (c.lo_lt_hi i)
        rw [lt_div_iff₀ hw, div_lt_iff₀ hw]; constructor <;> linarith
    intro a b j c d hab ha hb
    obtain ⟨⟨i, c₁⟩, hfa, hga⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨⟨i', d₁⟩, hfb, hgb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨⟨j₁, c₂⟩, hc₂, hc⟩ := Option.map_eq_some_iff.1 hga
    obtain ⟨⟨j₂, d₂⟩, hd₂, hd⟩ := Option.map_eq_some_iff.1 hgb
    simp only [Prod.mk.injEq] at hc hd
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨rfl, rfl⟩ := hd
    by_cases hii : i = i'
    · subst hii
      rw [hc₂] at hd₂
      obtain rfl : c₂ = d₂ := (Prod.mk.inj (Option.some.inj hd₂)).2
      exact ((f.2 a b i c₁ d₁ hab hfa hfb).preimage _).mono (back _ _) (back _ _)
    · exact (g.2 i i' _ c₂ d₂ hii hc₂ hd₂).mono (sub _ _) (sub _ _)⟩

/-- The identity is a left unit for the composition of `tE⊗_k`.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem Hom.id_comp {k m n : ℕ} (f : Hom k m n) : (Hom.id k m).comp f = f :=
  Subtype.ext <| funext fun a ↦ by
    change Option.map _ (f.1 a) = f.1 a
    rcases f.1 a with _ | ⟨j, c⟩; · rfl
    exact congrArg some (Prod.ext rfl (LittleCube.ext (funext fun i ↦ by
      simp only [LittleCube.comp, LittleCube.unit, Pi.zero_apply, mul_zero, zero_add, Pi.one_apply,
        mul_one, sub_add_cancel]) (funext fun i ↦ by
      simp only [LittleCube.comp, LittleCube.unit, Pi.zero_apply, mul_zero, zero_add, Pi.one_apply,
        mul_one, sub_add_cancel])))

/-- The identity is a right unit for the composition of `tE⊗_k`.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem Hom.comp_id {k m n : ℕ} (f : Hom k m n) : f.comp (Hom.id k n) = f :=
  Subtype.ext <| funext fun a ↦ by
    change Option.bind (f.1 a) _ = f.1 a
    rcases f.1 a with _ | ⟨j, c⟩; · rfl
    exact congrArg some (Prod.ext rfl (LittleCube.ext (funext fun i ↦ by
      simp only [LittleCube.comp, LittleCube.unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul,
        add_zero]) (funext fun i ↦ by
      simp only [LittleCube.comp, LittleCube.unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul,
        add_zero])))

/-- The composition of `tE⊗_k` is associative.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem Hom.comp_assoc {k l m n o : ℕ} (f : Hom k l m) (g : Hom k m n) (h : Hom k n o) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Subtype.ext <| funext fun a ↦ by
    change Option.bind (Option.bind (f.1 a) _) _ = Option.bind (f.1 a) _
    rcases f.1 a with _ | ⟨i, c⟩; · rfl
    change Option.bind (Option.map _ (g.1 i)) _ = Option.map _ (Option.bind (g.1 i) _)
    rcases g.1 i with _ | ⟨j, d⟩; · rfl
    change Option.map _ (h.1 j) = Option.map _ (Option.map _ (h.1 j))
    rcases h.1 j with _ | ⟨l, e⟩; · rfl
    exact congrArg some (Prod.ext rfl (LittleCube.ext (funext fun _ ↦ by
      simp only [LittleCube.comp]; ring) (funext fun _ ↦ by simp only [LittleCube.comp]; ring)))

/-- Composition of little cubes is jointly continuous. -/
theorem _root_.Operad.LittleCube.continuous_comp' (k : ℕ) :
    Continuous fun p : LittleCube k × LittleCube k ↦ p.1.comp p.2 := by
  have h0 : Continuous fun c : LittleCube k ↦ (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube k ↦ c.lo := continuous_fst.comp h0
  have hhi : Continuous fun c : LittleCube k ↦ c.hi := continuous_snd.comp h0
  exact continuous_induced_rng.2 <|
    .prodMk (continuous_pi fun i ↦ by simp only [LittleCube.comp]; fun_prop)
      (continuous_pi fun i ↦ by simp only [LittleCube.comp]; fun_prop)

/-- The composite of morphisms depends jointly continuously on the pair: for each source point
the target point is locally constant and the cube is a composite of cubes. -/
theorem Hom.continuous_comp (k l m n : ℕ) :
    Continuous fun p : Hom k l m × Hom k m n ↦ p.1.comp p.2 := by
  let Ψ : LittleCube k × ((Fin n × LittleCube k) ⊕ PUnit.{1}) →
      (Fin n × LittleCube k) ⊕ PUnit.{1} :=
    Sum.elim (fun x ↦ Sum.inl (x.2.1, x.2.2.comp x.1)) (fun _ ↦ Sum.inr PUnit.unit) ∘
      Homeomorph.prodSumDistrib
  have hΨ : Continuous Ψ :=
    (Continuous.sumElim (continuous_inl.comp (continuous_snd.fst.prodMk
      ((LittleCube.continuous_comp' k).comp (continuous_snd.snd.prodMk continuous_fst))))
      continuous_const).comp (Homeomorph.continuous _)
  let Φ : ((Fin m × LittleCube k) ⊕ PUnit.{1}) × (Fin m → (Fin n × LittleCube k) ⊕ PUnit.{1}) →
      (Fin n × LittleCube k) ⊕ PUnit.{1} :=
    Sum.elim (fun x ↦ Ψ (x.1.2, x.2 x.1.1)) (fun _ ↦ Sum.inr PUnit.unit) ∘
      Homeomorph.sumProdDistrib
  have hev : Continuous fun x : Fin m × (LittleCube k × (Fin m → (Fin n × LittleCube k) ⊕
      PUnit.{1})) ↦ Ψ (x.2.1, x.2.2 x.1) :=
    continuous_prod_of_discrete_left.2 fun i ↦
      hΨ.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hΦ : Continuous Φ :=
    (Continuous.sumElim (hev.comp (Homeomorph.prodAssoc _ _ _).continuous)
      continuous_const).comp (Homeomorph.continuous _)
  refine continuous_induced_rng.2 (continuous_pi fun a ↦ ?_)
  have h1 : Continuous fun f : Hom k l m ↦ fun b ↦ Equiv.optionEquivSumPUnit.{0} _ (f.1 b) :=
    continuous_induced_dom
  have h2 : Continuous fun g : Hom k m n ↦ fun i ↦ Equiv.optionEquivSumPUnit.{0} _ (g.1 i) :=
    continuous_induced_dom
  have hin : Continuous fun p : Hom k l m × Hom k m n ↦
      (Equiv.optionEquivSumPUnit.{0} _ (p.1.1 a),
        fun i ↦ Equiv.optionEquivSumPUnit.{0} _ (p.2.1 i)) :=
    ((continuous_apply a).comp (h1.comp continuous_fst)).prodMk (h2.comp continuous_snd)
  refine (hΦ.comp hin).congr fun p ↦ ?_
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := p
  change Φ (Equiv.optionEquivSumPUnit.{0} _ (f a),
      fun i ↦ Equiv.optionEquivSumPUnit.{0} _ (g i)) =
    Equiv.optionEquivSumPUnit.{0} _
      ((f a).bind fun q ↦ (g q.1).map fun r ↦ (r.1, r.2.comp q.2))
  rcases f a with _ | ⟨i, c⟩
  · rfl
  · change Ψ (c, Equiv.optionEquivSumPUnit.{0} _ (g i)) =
      Equiv.optionEquivSumPUnit.{0} _ ((g i).map fun r ↦ (r.1, r.2.comp c))
    rcases g i with _ | ⟨j, d⟩ <;> rfl

end LittleCubesTensor

/-- The topological category `tE⊗_k` of little `k`-cubes, as a category enriched in spaces.
Its objects are the natural numbers, `n` for `⟨n⟩`. The space of morphisms `⟨m⟩ → ⟨n⟩` consists
of the maps `α` of pointed finite sets with, for each `j ∈ ⟨n⟩°`, a rectilinear embedding of the
cubes indexed by `α⁻¹{j}` in one cube, topologised by the corners of the cubes; composition
composes the maps of pointed sets and the embeddings. The ∞-operad `E⊗_k` is its homotopy
coherent nerve.

See more: lurie-ha p.758
See more: lurie-ha p.759
Convention: a rectilinear embedding of a cube is recorded as a little cube in the unit cube (0, 1)^k with corners lo < hi; moved to (-1, 1)^k by t ↦ 2t - 1 it is x ↦ a x + b, a = hi - lo, b = hi + lo - 1. This is the topological category of (1)-(4); the ∞-operad uses its homotopy coherent nerve. -/
def LittleCubesTensor (k : ℕ) : EnrichedCat.{0, 1, 0} TopCat.{0} where
  α := ℕ
  str :=
    { Hom := fun m n ↦ TopCat.of (LittleCubesTensor.Hom k m n)
      id := fun n ↦ TopCat.ofHom ⟨fun _ ↦ LittleCubesTensor.Hom.id k n, continuous_const⟩
      comp := fun l m n ↦ TopCat.ofHom
        ⟨fun p ↦ p.1.comp p.2, LittleCubesTensor.Hom.continuous_comp k l m n⟩
      id_comp := fun m n ↦ by ext f; exact LittleCubesTensor.Hom.id_comp f
      comp_id := fun m n ↦ by ext f; exact LittleCubesTensor.Hom.comp_id f
      assoc := fun l m n o ↦ by ext p; exact LittleCubesTensor.Hom.comp_assoc p.1 p.2.1 p.2.2 }

namespace LittleCubesTensor

/-- `tE⊗_k` as a category; its hom-sets `X ⟶ Y` carry the topology above (instance below).
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
instance (k : ℕ) : Category (LittleCubesTensor k) where
  Hom m n := Hom k m n
  id n := Hom.id k n
  comp f g := Hom.comp f g
  id_comp f := Hom.id_comp f
  comp_id f := Hom.comp_id f
  assoc f g h := Hom.comp_assoc f g h

/-- The topology of `Hom(⟨m⟩, ⟨n⟩)` on the hom-sets `X ⟶ Y` of `tE⊗_k`, for objects `X Y` (which
instance search does not unfold to `ℕ`), so that `tE⊗_k` has topologised hom-sets.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-def-operad-of-little-k-cubes. -/
instance (k : ℕ) (X Y : LittleCubesTensor k) : TopologicalSpace (X ⟶ Y) :=
  instTopologicalSpaceHom k X Y

/-- The stabilized cubes of a morphism over one point have disjoint interiors. -/
theorem Hom.disjoint_stabilize {k m n : ℕ} (f : Hom k m n) :
    ∀ a b j c d, a ≠ b → (f.1 a).map (fun p ↦ (p.1, p.2.stabilize)) = some (j, c) →
      (f.1 b).map (fun p ↦ (p.1, p.2.stabilize)) = some (j, d) →
      Disjoint c.openBox d.openBox := by
  intro a b j c d hab ha hb
  obtain ⟨⟨j₁, c₁⟩, hfa, hc⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨⟨j₂, d₁⟩, hfb, hd⟩ := Option.map_eq_some_iff.1 hb
  simp only [Prod.mk.injEq] at hc hd
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨rfl, rfl⟩ := hd
  have sub : ∀ c : LittleCube k, c.stabilize.openBox ⊆ Fin.init ⁻¹' c.openBox := fun c x hx ↦
    Set.mem_univ_pi.2 fun i ↦ by
      simpa only [Fin.init, Set.mem_Ioo, LittleCube.stabilize, Fin.snoc_castSucc] using
        Set.mem_univ_pi.1 hx i.castSucc
  exact ((f.2 a b _ c₁ d₁ hab hfa hfb).preimage Fin.init).mono (sub _) (sub _)

/-- The stabilization functor `tE⊗_k → tE⊗_{k+1}`: the identity on objects, a rectilinear
embedding `f` going to `f × id_{(−1, 1)}` (the new coordinate last, May's `c × 1`).
See more: Lurie, Higher Algebra, p. 762, unnumbered
(between Proposition 5.1.1.4 and Corollary 5.1.1.5).
Catalogue: ht-con-stabilization-map-of-little-n-cubes-operads. -/
def stabilization (k : ℕ) : LittleCubesTensor k ⥤ LittleCubesTensor (k + 1) where
  obj n := n
  map {m n} f := (⟨fun a ↦ ((f : Hom k m n).1 a).map fun p ↦ (p.1, p.2.stabilize),
    Hom.disjoint_stabilize f⟩ : Hom _ _ _)
  map_id n := Subtype.ext <| funext fun a ↦ congrArg some (Prod.ext rfl (by
    ext i <;> cases i using Fin.lastCases <;> simp only [LittleCube.stabilize, LittleCube.unit,
      Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, Pi.one_apply]))
  map_comp f g := Subtype.ext <| funext fun a ↦ by
    change Option.map _ (Option.bind (f.1 a) _) = Option.bind (Option.map _ (f.1 a)) _
    rcases f.1 a with _ | ⟨i, c⟩; · rfl
    simp only [Option.map_some, Option.bind_some]
    rcases g.1 i with _ | ⟨j, d⟩; · rfl
    exact congrArg some (Prod.ext rfl (by
      ext l <;> cases l using Fin.lastCases <;> simp only [LittleCube.stabilize, LittleCube.comp,
        Fin.snoc_last, Fin.snoc_castSucc, sub_zero, mul_zero, mul_one, add_zero]))

/-- The active morphisms of `tE⊗_k`: those whose image in `Fin∗` is active (no `a ∈ ⟨m⟩°` goes
to the base point). They are the morphisms of `Env(E_k)`: the category `Envelope k` that they
form, and its symmetric monoidal product by disjoint union, are built on this class.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
def activeMorphisms (k : ℕ) : MorphismProperty (LittleCubesTensor k) :=
  fun m n (f : Hom k m n) ↦ ∀ a, f.1 a ≠ none

/-- The identity of `⟨n⟩` is active.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem activeMorphisms_id (k : ℕ) (n : LittleCubesTensor k) : activeMorphisms k (𝟙 n) :=
  fun _ ↦ Option.some_ne_none _

/-- A composite of active morphisms is active.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem activeMorphisms_comp {k : ℕ} {l m n : LittleCubesTensor k} (f : l ⟶ m) (g : m ⟶ n)
    (hf : activeMorphisms k f) (hg : activeMorphisms k g) : activeMorphisms k (f ≫ g) := by
  intro a
  change Option.bind (f.1 a) _ ≠ none
  rcases hfa : f.1 a with _ | ⟨i, c⟩
  · exact absurd hfa (hf a)
  change Option.map _ (g.1 i) ≠ none
  rcases hgi : g.1 i with _ | ⟨j, d⟩
  · exact absurd hgi (hg i)
  exact Option.some_ne_none _

/-- Active morphisms contain identities and are closed under composition.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
instance (k : ℕ) : (activeMorphisms k).IsMultiplicative where
  id_mem n := activeMorphisms_id k n
  comp_mem f g hf hg := activeMorphisms_comp f g hf hg

/-- `Env(E_k)`, the underlying category of the symmetric monoidal envelope `Env(E_k)⊗`: objects
`⟨n⟩ ↔ ⊔_{Fin n} 2^k`, morphisms the embeddings rectilinear on each component (the active
morphisms of `tE⊗_k`); the monoidal product, disjoint union, is `⟨m⟩ ⊔ ⟨n⟩ = ⟨m + n⟩`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
abbrev Envelope (k : ℕ) : Type := WideSubcategory (activeMorphisms k)

/-- See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
instance (k : ℕ) (X Y : Envelope k) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f ↦ f.hom) inferInstance

/-- The disjoint union `f ⊔ g : ⟨m + m'⟩ → ⟨n + n'⟩` of `f : ⟨m⟩ → ⟨n⟩` and `g : ⟨m'⟩ → ⟨n'⟩`:
`⟨m⟩° ⊔ ⟨m'⟩° ≃ ⟨m + m'⟩°` by `finSumFinEquiv`, targets shifted by `Fin.castAdd` / `Fin.natAdd`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
def Hom.sum {k m n m' n' : ℕ} (f : Hom k m n) (g : Hom k m' n') : Hom k (m + m') (n + n') :=
  ⟨fun a ↦ Sum.elim (fun a ↦ (f.1 a).map fun p ↦ (Fin.castAdd n' p.1, p.2))
    (fun a ↦ (g.1 a).map fun p ↦ (Fin.natAdd n p.1, p.2)) (finSumFinEquiv.symm a), by
    have hne : ∀ (x : Fin n) (y : Fin n'), Fin.castAdd n' x ≠ Fin.natAdd n y := fun x y h ↦ by
      have := congrArg Fin.val h; change (x : ℕ) = n + y at this; omega
    intro a b j c d hab ha hb
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
        Sum.elim_inr, Option.map_eq_some_iff, Prod.mk.injEq] at ha hb <;>
      obtain ⟨⟨j₁, c₁⟩, hfa, rfl, rfl⟩ := ha <;> obtain ⟨⟨j₂, d₁⟩, hfb, hj, rfl⟩ := hb
    · obtain rfl := Fin.castAdd_injective _ _ hj
      exact f.2 _ _ _ _ _ (fun h ↦ hab (congrArg _ h)) hfa hfb
    · exact absurd hj.symm (hne _ _)
    · exact absurd hj (hne _ _)
    · obtain rfl := Fin.natAdd_injective _ _ hj
      exact g.2 _ _ _ _ _ (fun h ↦ hab (congrArg _ h)) hfa hfb⟩

/-- The disjoint union of two active morphisms is active.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem activeMorphisms_sum {k m n m' n' : ℕ} (f : Hom k m n) (g : Hom k m' n')
    (hf : activeMorphisms k (X := m) (Y := n) f) (hg : activeMorphisms k (X := m') (Y := n') g) :
    activeMorphisms k (X := Nat.add m m') (Y := Nat.add n n') (f.sum g) := by
  have hf' : ∀ a, f.1 a ≠ none := hf
  have hg' : ∀ a, g.1 a ≠ none := hg
  intro a
  induction a using Fin.addCases <;>
    simp only [Hom.sum, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inl, Sum.elim_inr, ne_eq, Option.map_eq_none_iff, hf', hg', not_false_eq_true]

/-- The disjoint union of two identities is the identity.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem Hom.sum_id (k m n : ℕ) : (Hom.id k m).sum (Hom.id k n) = Hom.id k (m + n) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases <;>
    simp only [Hom.sum, Hom.id, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Option.map_some]

/-- The disjoint union is compatible with composition.
See more: Lurie, Higher Algebra, Remark 5.1.0.5.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem Hom.sum_comp {k l m n l' m' n' : ℕ} (f : Hom k l m) (g : Hom k m n) (f' : Hom k l' m')
    (g' : Hom k m' n') : (f.comp g).sum (f'.comp g') = (f.sum f').comp (g.sum g') := by
  refine Subtype.ext (funext fun a ↦ ?_)
  induction a using Fin.addCases with
  | left a =>
    simp only [Hom.sum, Hom.comp, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    rcases f.1 a with _ | ⟨i, c⟩; · rfl
    simp only [Option.bind_some, Option.map_some, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl, Option.map_map]
    rfl
  | right a =>
    simp only [Hom.sum, Hom.comp, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
    rcases f'.1 a with _ | ⟨i, c⟩; · rfl
    simp only [Option.bind_some, Option.map_some, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr, Option.map_map]
    rfl

/-- The closed cube `∏ᵢ [xᵢ, yᵢ]`, the image of the closed unit cube `2̄^k` under a little cube.
See more: Lurie, Higher Algebra, proof of Theorem 5.1.1.1, p. 766, unnumbered.
See more: Lurie, Higher Algebra, proof of Theorem 5.1.1.1, unnumbered.
Catalogue: ht-def-generic-rectilinear-embedding-and-generic-active-morphism. -/
def _root_.Operad.LittleCube.closedBox {k : ℕ} (c : LittleCube k) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (c.lo i) (c.hi i)

/-- A rectilinear embedding `f ∈ Rect(2^k × ⟨n⟩°, 2^k)` is *generic* if it extends to an
embedding `2̄^k × ⟨n⟩° → 2^k` of closed cubes: the closed cubes are pairwise disjoint and lie in
the open cube.
See more: Lurie, Higher Algebra, proof of Theorem 5.1.1.1, p. 766, unnumbered.
See more: Lurie, Higher Algebra, proof of Theorem 5.1.1.1, unnumbered.
Catalogue: ht-def-generic-rectilinear-embedding-and-generic-active-morphism. -/
def _root_.Operad.IsGenericRect {k n : ℕ} (f : (littleCubes k).ops n) : Prop :=
  (∀ r, (f.1 r).closedBox ⊆ LittleCube.unit.openBox) ∧
    Pairwise fun r s ↦ Disjoint (f.1 r).closedBox (f.1 s).closedBox

/-- An active morphism of `Sing tE⊗_k` is *generic* if each of its rectilinear embeddings extends
to an embedding `2̄^k × α⁻¹{j} → 2^k` of closed cubes: closed cubes of a fibre are disjoint and lie
in the open cube.
See more: Lurie, Higher Algebra, proof of Theorem 5.1.1.1, p. 766, unnumbered.
See more: Lurie, Higher Algebra, proof of Theorem 5.1.1.1, unnumbered.
Catalogue: ht-def-generic-rectilinear-embedding-and-generic-active-morphism. -/
def Hom.IsGeneric {k m n : ℕ} (f : Hom k m n) : Prop :=
  ∀ a, ∃ j c, f.1 a = some (j, c) ∧ c.closedBox ⊆ LittleCube.unit.openBox ∧
    ∀ b d, a ≠ b → f.1 b = some (j, d) → Disjoint c.closedBox d.closedBox

/-- The product `c × c' ⊆ 2^{k+k'}` of little cubes (corners concatenated).
See more: Lurie, Higher Algebra, Construction 5.1.2.1.
Catalogue: ht-con-bifunctor-of-little-cubes-operads-e-k-x-e-k-to-e-k-k. -/
def _root_.Operad.LittleCube.prod {k k' : ℕ} (c : LittleCube k) (c' : LittleCube k') :
    LittleCube (k + k') where
  lo := Fin.append c.lo c'.lo
  hi := Fin.append c.hi c'.hi
  zero_le_lo i := by
    cases i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, c.zero_le_lo, c'.zero_le_lo]
  lo_lt_hi i := by
    cases i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, c.lo_lt_hi, c'.lo_lt_hi]
  hi_le_one i := by
    cases i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, c.hi_le_one, c'.hi_le_one]

/-- The products of the cubes of two morphisms over one point have disjoint interiors. -/
theorem Hom.disjoint_smash {k k' m n m' n' : ℕ} (f : Hom k m n) (g : Hom k' m' n') :
    ∀ a b j c d, a ≠ b →
      ((f.1 (finProdFinEquiv.symm a).1).bind fun p ↦ (g.1 (finProdFinEquiv.symm a).2).map
        fun q ↦ (finProdFinEquiv (p.1, q.1), p.2.prod q.2)) = some (j, c) →
      ((f.1 (finProdFinEquiv.symm b).1).bind fun p ↦ (g.1 (finProdFinEquiv.symm b).2).map
        fun q ↦ (finProdFinEquiv (p.1, q.1), p.2.prod q.2)) = some (j, d) →
      Disjoint c.openBox d.openBox := by
  have fst : ∀ (c : LittleCube k) (c' : LittleCube k'), (c.prod c').openBox ⊆
      (fun x i ↦ x (Fin.castAdd k' i)) ⁻¹' c.openBox := fun c c' x hx ↦
    Set.mem_univ_pi.2 fun i ↦ by
      simpa only [Set.mem_Ioo, LittleCube.prod, Fin.append_left] using
        Set.mem_univ_pi.1 hx (Fin.castAdd k' i)
  have snd : ∀ (c : LittleCube k) (c' : LittleCube k'), (c.prod c').openBox ⊆
      (fun x i ↦ x (Fin.natAdd k i)) ⁻¹' c'.openBox := fun c c' x hx ↦
    Set.mem_univ_pi.2 fun i ↦ by
      simpa only [Set.mem_Ioo, LittleCube.prod, Fin.append_right] using
        Set.mem_univ_pi.1 hx (Fin.natAdd k i)
  intro a b j c d hab ha hb
  obtain ⟨⟨i, c₁⟩, hfa, hga⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨⟨i', d₁⟩, hfb, hgb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨⟨l, c₂⟩, hc₂, hc⟩ := Option.map_eq_some_iff.1 hga
  obtain ⟨⟨l', d₂⟩, hd₂, hd⟩ := Option.map_eq_some_iff.1 hgb
  simp only [Prod.mk.injEq] at hc hd
  obtain ⟨hj, rfl⟩ := hc
  obtain ⟨hj', rfl⟩ := hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (hj.trans hj'.symm))
  by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
  · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun h2 ↦
      hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
    exact ((g.2 _ _ _ c₂ d₂ h2 hc₂ hd₂).preimage _).mono (snd _ _) (snd _ _)
  · exact ((f.2 _ _ _ c₁ d₁ h1 hfa hfb).preimage _).mono (fst _ _) (fst _ _)

/-- `ρ(α, β) = (α ∧ β, {f_j × f'_{j'}})` for `α : ⟨m⟩ → ⟨n⟩` in `tE⊗_k`, `β : ⟨m'⟩ → ⟨n'⟩` in
`tE⊗_{k'}`; `⟨m⟩ ∧ ⟨m'⟩ = ⟨mm'⟩` via `finProdFinEquiv`, `(a, a')` going to the base point when one
of `a`, `a'` does.
See more: Lurie, Higher Algebra, Construction 5.1.2.1.
Catalogue: ht-con-bifunctor-of-little-cubes-operads-e-k-x-e-k-to-e-k-k. -/
def Hom.smash {k k' m n m' n' : ℕ} (f : Hom k m n) (g : Hom k' m' n') :
    Hom (k + k') (m * m') (n * n') :=
  ⟨fun a ↦ (f.1 (finProdFinEquiv.symm a).1).bind fun p ↦ (g.1 (finProdFinEquiv.symm a).2).map
    fun q ↦ (finProdFinEquiv (p.1, q.1), p.2.prod q.2),
    Hom.disjoint_smash f g⟩

/-- `ρ` of two identities is the identity.
See more: Lurie, Higher Algebra, Construction 5.1.2.1.
Catalogue: ht-con-bifunctor-of-little-cubes-operads-e-k-x-e-k-to-e-k-k. -/
theorem Hom.smash_id (k k' m m' : ℕ) :
    Hom.smash (Hom.id k m) (Hom.id k' m') = Hom.id (k + k') (m * m') := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change some (finProdFinEquiv ((finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2),
    LittleCube.unit.prod LittleCube.unit) = some (a, LittleCube.unit)
  rw [Prod.mk.eta, Equiv.apply_symm_apply]
  refine congrArg some (Prod.ext rfl ?_)
  ext i <;> cases i using Fin.addCases <;>
    simp only [LittleCube.prod, LittleCube.unit, Fin.append_left, Fin.append_right,
      Pi.zero_apply, Pi.one_apply]

/-- `ρ` is compatible with composition.
See more: Lurie, Higher Algebra, Construction 5.1.2.1.
Catalogue: ht-con-bifunctor-of-little-cubes-operads-e-k-x-e-k-to-e-k-k. -/
theorem Hom.smash_comp {k k' l m n l' m' n' : ℕ} (f : Hom k l m) (g : Hom k m n)
    (f' : Hom k' l' m') (g' : Hom k' m' n') :
    (f.comp g).smash (f'.comp g') = (f.smash f').comp (g.smash g') := by
  refine Subtype.ext (funext fun a ↦ ?_)
  simp only [Hom.smash, Hom.comp]
  rcases f.1 (finProdFinEquiv.symm a).1 with _ | ⟨i, c⟩; · rfl
  rcases f'.1 (finProdFinEquiv.symm a).2 with _ | ⟨i', c'⟩
  · simp only [Option.bind_some, Option.map_none, Option.bind_none]
    rcases g.1 i with _ | ⟨j, d⟩ <;> rfl
  simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply, Option.map_map]
  rcases g.1 i with _ | ⟨j, d⟩; · rfl
  rcases g'.1 i' with _ | ⟨j', d'⟩; · rfl
  refine congrArg some (Prod.ext rfl ?_)
  ext l <;> cases l using Fin.addCases <;>
    simp only [Function.comp_apply, LittleCube.prod, LittleCube.comp, Fin.append_left,
      Fin.append_right]

/-- The functor `ρ : tE⊗_k × tE⊗_{k'} → tE⊗_{k+k'}`, `(⟨m⟩, ⟨m'⟩) ↦ ⟨mm'⟩`, `(α, β) ↦ ρ(α, β)`
(`Hom.smash`), covering the smash product of `Fin∗`.
See more: Lurie, Higher Algebra, Construction 5.1.2.1.
Catalogue: ht-con-bifunctor-of-little-cubes-operads-e-k-x-e-k-to-e-k-k. -/
def smashFunctor (k k' : ℕ) :
    LittleCubesTensor k × LittleCubesTensor k' ⥤ LittleCubesTensor (k + k') where
  obj X := Nat.mul X.1 X.2
  map f := Hom.smash (k := k) (k' := k') f.1 f.2
  map_id X := Hom.smash_id k k' X.1 X.2
  map_comp f g := Hom.smash_comp f.1 g.1 f.2 g.2

end LittleCubesTensor
end Operad

namespace SimplicialColoredOperad

variable (O : SimplicialColoredOperad.{u, v}) [Unique O.Color]

/-- The mapping simplicial set `Map_{O⊗}(⟨m⟩, ⟨n⟩) = ⊔_α ∏_{1≤i≤n} Mul_O(α⁻¹{i}, {i})` of the
simplicial category `O⊗` of a simplicial operad, `α` ranging over maps `⟨m⟩ → ⟨n⟩` of `Fin∗`.
See more: Lurie, Higher Algebra, Notation 5.1.1.8.
Catalogue: ht-not-active-morphisms-in-the-simplicial-category-o-dagger-associa. -/
def tensorMap (m n : ℕ) : SSet.{v} where
  obj d := Σ α : Fin m → Option (Fin n),
    ∀ i, (O.Mul {a // α a = some i} (fun _ ↦ default) default).obj d
  map g := TypeCat.ofHom fun x ↦ ⟨x.1, fun i ↦ (O.Mul _ _ _).map g (x.2 i)⟩
  map_id d := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    refine Sigma.ext ?_ (heq_of_eq (funext fun i ↦ ?_))
    · rfl
    change (O.Mul _ _ _).map (𝟙 d) (x.2 i) = x.2 i
    simp only [CategoryTheory.Functor.map_id, id_apply]
  map_comp g h := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    refine Sigma.ext ?_ (heq_of_eq (funext fun i ↦ ?_))
    · rfl
    change (O.Mul _ _ _).map (g ≫ h) (x.2 i) = (O.Mul _ _ _).map h ((O.Mul _ _ _).map g (x.2 i))
    simp only [Functor.map_comp, comp_apply]

/-- `Map^act_{O⊗}(⟨m⟩, ⟨n⟩)`: the summand of active `α` (no `a ∈ ⟨m⟩°` goes to the base point).
See more: Lurie, Higher Algebra, Notation 5.1.1.8.
Catalogue: ht-not-active-morphisms-in-the-simplicial-category-o-dagger-associa. -/
def activeMap (m n : ℕ) : (O.tensorMap m n).Subcomplex where
  obj _ := {x | ∀ a, x.1 a ≠ none}
  map _ _ hx := hx

/-- A simplicial operad is *unital* if `Mul_O(∅, {0}) ≅ Δ⁰`.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, unnumbered clause.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, continued.
Catalogue: ht-def-unital-operad-3. -/
def IsUnital : Prop := Nonempty (O.Mul Empty (fun _ ↦ default) default ≅ Δ[0])

variable {O}

/-- The component over `b ∈ ⟨m+1⟩°` of the unique lift `ĩ` of `⟨m⟩ ↪ ⟨m+1⟩` to `O⊗`: the
identity if `b ≤ m`, the nullary operation (`ι : Mul_O(∅, {0}) ≅ Δ⁰`) if `b = m + 1`.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, p. 764, unnumbered clause.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, continued.
Catalogue: ht-con-space-of-strict-extensions-ext-f. -/
noncomputable def inclLift (ι : O.Mul Empty (fun _ ↦ default) default ≅ Δ[0]) {m : ℕ}
    (b : Fin (m + 1)) (d : SimplexCategoryᵒᵖ) :
    (O.Mul {a : Fin m // a.castSucc = b} (fun _ ↦ default) default).obj d :=
  if h : b = Fin.last m then
    (O.level d).relabel (@Equiv.equivEmpty _ ⟨fun a ↦ Fin.castSucc_ne_last a.1 (a.2.trans h)⟩)
      (ι.inv.app d (SSet.stdSimplex.const 0 0 d))
  else (O.level d).relabel (@Equiv.equivPUnit _ ⟨⟨⟨b.castPred h, Fin.castSucc_castPred b h⟩⟩,
    fun a ↦ Subtype.ext (Fin.castSucc_injective m (a.2.trans (Fin.castSucc_castPred b h).symm))⟩)
      ((O.level d).id default)

/-- `{a ∈ ⟨m⟩° | α(a) = i} ≃ ⊔_{b ∈ α⁻¹{i}} ĩ⁻¹{b}`, for `α : ⟨m+1⟩ → ⟨n⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, p. 764, unnumbered clause.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, continued.
Catalogue: ht-con-space-of-strict-extensions-ext-f. -/
def fibreEquiv {m n : ℕ} (α : Fin (m + 1) → Option (Fin n)) (i : Fin n) :
    {a : Fin m // α a.castSucc = some i} ≃
      Σ b : {b // α b = some i}, {a : Fin m // a.castSucc = b.1} where
  toFun a := ⟨⟨a.1.castSucc, a.2⟩, a.1, rfl⟩
  invFun p := ⟨p.2.1, (congrArg α p.2.2).trans p.1.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨b, hb⟩, a, ha⟩; obtain rfl : a.castSucc = b := ha; rfl

/-- `θ : Map_{O⊗}(⟨m+1⟩, ⟨n⟩) → Map_{O⊗}(⟨m⟩, ⟨n⟩)`, composition with `ĩ` (restricted to the
active summands it is Lurie's `θ`).
See more: Lurie, Higher Algebra, Notation 5.1.1.8, p. 764, unnumbered clause.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, continued.
Catalogue: ht-con-space-of-strict-extensions-ext-f. -/
noncomputable def restrictLast (ι : O.Mul Empty (fun _ ↦ default) default ≅ Δ[0]) (m n : ℕ) :
    O.tensorMap (m + 1) n ⟶ O.tensorMap m n where
  app d := TypeCat.ofHom fun x ↦ ⟨x.1 ∘ Fin.castSucc, fun i ↦ (O.level d).relabel
    (fibreEquiv x.1 i) ((O.level d).comp (X := fun _ _ ↦ default) (Y := fun _ ↦ default)
      (fun b ↦ inclLift ι b.1 d) (x.2 i))⟩
  naturality d d' g := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    refine Sigma.ext ?_ (heq_of_eq (funext fun i ↦ ?_))
    · rfl
    change (O.level d').relabel (fibreEquiv x.1 i) ((O.level d').comp (X := fun _ _ ↦ default)
      (Y := fun _ ↦ default) (fun b ↦ inclLift ι b.1 d') ((O.Mul _ _ _).map g (x.2 i))) =
      (O.Mul _ _ _).map g ((O.level d).relabel (fibreEquiv x.1 i) ((O.level d).comp
        (X := fun _ _ ↦ default) (Y := fun _ ↦ default) (fun b ↦ inclLift ι b.1 d) (x.2 i)))
    refine Eq.trans ?_ (O.map_relabel (X := fun _ ↦ default) g (fibreEquiv x.1 i) _).symm
    refine congrArg ((O.level d').relabel (fibreEquiv x.1 i)) (Eq.trans ?_ (O.map_comp
      (X := fun _ _ ↦ default) (Y := fun _ ↦ default) g _ (x.2 i)).symm)
    refine congrArg (fun φ ↦ (O.level d').comp (X := fun _ _ ↦ default) (Y := fun _ ↦ default) φ
      ((O.Mul _ _ _).map g (x.2 i))) (funext fun b ↦ ?_)
    have : Subsingleton (Δ[0].obj d') :=
      ⟨fun x y ↦ SSet.stdSimplex.objEquiv.injective (by
        ext; simp only [Nat.reduceAdd, Fin.val_eq_zero])⟩
    unfold inclLift
    split_ifs
    · exact ((O.map_relabel (X := fun _ ↦ default) g _ _).trans (congrArg _
        ((ι.app d').toEquiv.injective (Subsingleton.elim _ _)))).symm
    · exact ((O.map_relabel (X := fun _ ↦ default) g _ _).trans
        (congrArg _ (O.map_id g default))).symm

/-- The space of strict extensions `Ext_Δ(f) = θ⁻¹{f} ⊆ Map^act_{O⊗}(⟨m+1⟩, ⟨n⟩)` of an active
morphism `f : ⟨m⟩ → ⟨n⟩` of `O⊗`, for `O` unital (witnessed by `ι`).
See more: Lurie, Higher Algebra, Notation 5.1.1.8, p. 764, unnumbered clause.
See more: Lurie, Higher Algebra, Notation 5.1.1.8, continued.
Catalogue: ht-con-space-of-strict-extensions-ext-f. -/
noncomputable def strictExt (ι : O.Mul Empty (fun _ ↦ default) default ≅ Δ[0]) {m n : ℕ}
    (f : (O.activeMap m n).toSSet _⦋0⦌) : (O.activeMap (m + 1) n).toSSet.Subcomplex :=
  (SSet.Subcomplex.ofSimplex f.1).preimage ((O.activeMap (m + 1) n).ι ≫ restrictLast ι m n)

variable (O)

/-- The input of Construction 5.1.1.9: active morphisms `⟨m₀⟩ → ⋯ → ⟨mₙ⟩` of `O⊗` (an
`n`-simplex `σ` of `N(O)⊗`) and a proper nonempty downward-closed `S ⊆ [n]` (as `Ext(σ, S)`
requires, HA Definition 3.3.1.4), so `S = {0, …, j − 1}` with `1 ≤ j ≤ n`.
See more: Lurie, Higher Algebra, Construction 5.1.1.9.
Catalogue: ht-con-the-simplicial-set-ext-s-attached-to-a-chain-of-active-morph. -/
structure ExtChain (n : ℕ) where
  /-- The objects `⟨m_i⟩`. -/
  obj : Fin (n + 1) → ℕ
  /-- The active morphisms `f_i : ⟨m_{i-1}⟩ → ⟨m_i⟩`. -/
  hom (i : Fin n) : (O.activeMap (obj i.castSucc) (obj i.succ)).toSSet _⦋0⦌
  /-- The subset `S ⊆ [n]`. -/
  S : Finset (Fin (n + 1))
  nonempty : S.Nonempty
  ne_univ : S ≠ Finset.univ
  downward_closed : ∀ a ∈ S, ∀ b ≤ a, b ∈ S

variable {O} in
/-- The functor `ψ : C[Δⁿ × Δ^{k+1}] → O⊗` of Construction 5.1.1.9 on objects:
`ψ(n', k') = ⟨m_{n'}⟩` if `k' = 0` or `n' ∉ S`, `⟨m_{n'} + 1⟩` otherwise.
See more: Lurie, Higher Algebra, Construction 5.1.1.9.
Catalogue: ht-con-the-simplicial-set-ext-s-attached-to-a-chain-of-active-morph. -/
def ExtChain.psiObj {n : ℕ} (σ : O.ExtChain n) (k : ℕ) (p : Fin (n + 1) × Fin (k + 2)) : ℕ :=
  if p.2 = 0 ∨ p.1 ∉ σ.S then σ.obj p.1 else σ.obj p.1 + 1

end SimplicialColoredOperad
