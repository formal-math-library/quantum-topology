import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.ComplementaryLemmas.ContinuousFunctor.Evaluation
import Canon.Topology.Homotopy.Basic
import Canon.Topology.PointedTop.Equivalence
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Shrink


universe w u v u₁ u₂ u₃

open CategoryTheory Topology OnePoint
open scoped Matrix

noncomputable section

namespace PointedTop

instance (X Y : PointedTop.{u}) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace {f : C(X, Y) // f X.base = Y.base})

def const (X Y : PointedTop.{u}) : X ⟶ Y := ⟨ContinuousMap.const X Y.base, rfl⟩

def ofFamily {Y : Type w} [TopologicalSpace Y] {K L : PointedTop.{u}} (f : Y → K → L)
    (hf : Continuous fun p : Y × K => f p.1 p.2) (hb : ∀ y, f y K.base = L.base) :
    C(Y, K ⟶ L) :=
  ⟨fun y => ⟨⟨f y, hf.comp (continuous_const.prodMk continuous_id)⟩, hb y⟩,
    (ContinuousMap.curry ⟨_, hf⟩).continuous.subtype_mk _⟩

structure Pairing (K : PointedTop.{u₁}) (L : PointedTop.{u₂}) (M : PointedTop.{u₃}) where
  toFun : K → L → M
  continuous_toFun : Continuous fun p : K × L => toFun p.1 p.2
  base_left : ∀ l, toFun K.base l = M.base
  base_right : ∀ k, toFun k L.base = M.base

namespace Pairing
variable {K : PointedTop.{u₁}} {L : PointedTop.{u₂}} {M : PointedTop.{u₃}}

def slice {K M : PointedTop.{u₁}} (φ : Pairing K L M) : C(L, K ⟶ M) :=
  ofFamily (fun l k => φ.toFun k l) (φ.continuous_toFun.comp continuous_swap) φ.base_left

def swap (φ : Pairing K L M) : Pairing L K M :=
  ⟨fun l k => φ.toFun k l, φ.continuous_toFun.comp continuous_swap, φ.base_right,
    φ.base_left⟩

def postcomp (φ : Pairing K L M) {N : PointedTop.{u₃}} (g : M ⟶ N) : Pairing K L N :=
  ⟨fun k l => g.1 (φ.toFun k l), g.1.continuous.comp φ.continuous_toFun,
    fun l => by rw [φ.base_left, g.2], fun k => by rw [φ.base_right, g.2]⟩

end Pairing

/-- A based space is a *finite based CW-space* when its underlying space can be given the
structure of a finite CW complex: the space is Hausdorff, and there is a CW structure on the set
of all its points which has finitely many cells.  Only the existence of such a structure is
asked; no structure is chosen, and the base point plays no role.

See more: standard textbooks
Convention: a finite CW complex is taken in the classical sense, a Hausdorff space with a CW structure; Mathlib's `Topology.CWComplex` on the set of all points of a space does not ask the space to be Hausdorff, so the Hausdorff property is asked beside it. -/
def IsFiniteCW : ObjectProperty PointedTop.{u} := fun X =>
  T2Space X ∧ ∃ _ : CWComplex (Set.univ : Set X), RelCWComplex.Finite (Set.univ : Set X)

/-- The category `CW` of **finite based CW-spaces**: the full subcategory of the category
`PointedTop` of based spaces on the finite based CW-spaces (`PointedTop.IsFiniteCW`).  An object
is a based space whose underlying space can be given the structure of a finite CW complex, and
the morphisms between two objects are all the based continuous maps.

See more: standard textbooks -/
abbrev FiniteCW := IsFiniteCW.{u}.FullSubcategory

/-- The based space underlying an object of the category of finite based CW-spaces. -/
def FiniteCW.space (X : FiniteCW.{u}) : PointedTop.{u} := X.obj

/-- A *continuous functor* `F` from the based spaces with the property `P` to based spaces. It
carries constant maps to constant maps, and it carries continuous families of based maps to
continuous families: if `T` is a compact Hausdorff space and `f t : K ⟶ L`, for `t` in `T`, are
based maps such that `f t k` is continuous in `(t, k)`, then `F (f t) x` is continuous in `(t, x)`.

In the source all spaces are compactly generated, and `f ↦ F f` is to be continuous for the
compact-open topologies. On the finite based CW-spaces, and for compactly generated values, the two
conditions agree (`ContinuousFunctorOn.toCompactOpenFunctorOn`,
`CompactOpenFunctorOn.toContinuousFunctorOn`). Here the values are arbitrary based spaces. It is not
asked that `F f x` be continuous in `(f, x)` for the product topology: this fails for the functor
which sends `K` to a wedge of countably many copies of `K`.
See more: Schwede, Symmetric spectra, I.7.3 (p. 147). -/
structure ContinuousFunctorOn (P : ObjectProperty PointedTop.{u}) extends
    P.FullSubcategory ⥤ PointedTop.{v} where
  /-- The functor carries continuous families of maps to continuous families. -/
  continuous_map : ∀ (K L : P.FullSubcategory) {T : Type u} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] (f : T → (K.obj ⟶ L.obj)), (Continuous fun p : T × K.obj => (f p.1).1 p.2) →
      Continuous fun p : T × obj K => (map (ObjectProperty.homMk (f p.1))).1 p.2
  /-- The functor carries constant maps to constant maps. -/
  map_const : ∀ K L : P.FullSubcategory,
    map (ObjectProperty.homMk (const K.obj L.obj)) = const (obj K) (obj L)

/-- A functor `F` from the based spaces with the property `P` to based spaces which carries constant
maps to constant maps and for which `f ↦ F f` is continuous for the compact-open topologies.
See more: Schwede, Symmetric spectra, I.7.3 (p. 147). -/
structure CompactOpenFunctorOn (P : ObjectProperty PointedTop.{u}) extends
    P.FullSubcategory ⥤ PointedTop.{v} where
  continuous_map : ∀ K L : P.FullSubcategory,
    Continuous fun f : K.obj ⟶ L.obj => map (ObjectProperty.homMk f)
  map_const : ∀ K L : P.FullSubcategory,
    map (ObjectProperty.homMk (const K.obj L.obj)) = const (obj K) (obj L)

/-- A continuous functor is continuous for the compact-open topologies if the spaces of maps are
compactly generated. -/
def ContinuousFunctorOn.toCompactOpenFunctorOn {P : ObjectProperty PointedTop.{u}}
    [∀ K : P.FullSubcategory, LocallyCompactSpace K.obj]
    [∀ K L : P.FullSubcategory, UCompactlyGeneratedSpace.{u} (K.obj ⟶ L.obj)]
    (F : ContinuousFunctorOn.{u, v} P) : CompactOpenFunctorOn.{u, v} P where
  toFunctor := F.toFunctor
  map_const := F.map_const
  continuous_map K L := continuous_from_uCompactlyGeneratedSpace _ fun _ s =>
    (ofFamily _ (F.continuous_map K L s (continuous_eval.comp
      ((continuous_subtype_val.comp (s.continuous.comp continuous_fst)).prodMk continuous_snd)))
        fun t => (F.map (ObjectProperty.homMk (s t))).2).continuous

/-- A functor which is continuous for the compact-open topologies is a continuous functor if its
values are compactly generated. -/
def CompactOpenFunctorOn.toContinuousFunctorOn {P : ObjectProperty PointedTop.{u}}
    (F : CompactOpenFunctorOn.{u, v} P) [∀ K, UCompactlyGeneratedSpace.{w} (F.obj K)] :
    ContinuousFunctorOn.{u, v} P where
  toFunctor := F.toFunctor
  continuous_map K L _ _ _ _ f hf := ComplementaryLemmas.continuous_uncurry_of_uCompactlyGenerated.{w}
    (φ := fun t => (F.map (ObjectProperty.homMk (f t))).1)
    (continuous_subtype_val.comp ((F.continuous_map K L).comp
      (ofFamily _ hf fun t => (f t).2).continuous))
  map_const := F.map_const

end PointedTop

open PointedTop in
/-- A continuous functor carries continuous families of based maps over a locally compact Hausdorff
space to continuous families. -/
theorem ComplementaryLemmas.continuous_map_family {P : ObjectProperty PointedTop.{u}}
    (F : ContinuousFunctorOn.{u, v} P) (K L : P.FullSubcategory) {T : Type w} [TopologicalSpace T]
    [Small.{u} T] [LocallyCompactSpace T] [T2Space T] (f : T → (K.obj ⟶ L.obj))
    (hf : Continuous fun p : T × K.obj => (f p.1).1 p.2) :
    Continuous fun p : T × F.obj K => (F.map (ObjectProperty.homMk (f p.1))).1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  obtain ⟨C, hC, hCt⟩ := exists_compact_mem_nhds t
  have := isCompact_iff_compactSpace.1 hC
  let e := Shrink.homeomorph.{u} C
  have : CompactSpace (Shrink.{u} C) := e.compactSpace
  have : T2Space (Shrink.{u} C) := e.t2Space
  have h : Continuous fun p : C × F.obj K => (F.map (ObjectProperty.homMk (f p.1))).1 p.2 :=
    ((F.continuous_map K L (fun s => f (e.symm s)) (hf.comp
      ((continuous_subtype_val.comp e.symm.continuous).prodMap continuous_id))).comp
        (e.continuous.prodMap continuous_id)).congr fun p => by
          simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, e.symm_apply_apply]
  rw [ContinuousAt, nhds_prod_eq, ← map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hCt) hCt,
    ← Filter.map_id (f := 𝓝 x), Filter.prod_map_map_eq, Filter.tendsto_map'_iff, ← nhds_prod_eq]
  exact h.tendsto (⟨t, mem_of_mem_nhds hCt⟩, x)

namespace PointedTop

def ContinuousFunctorOn.app {P : ObjectProperty PointedTop.{u}}
    (F : ContinuousFunctorOn.{u, v} P) (K L : P.FullSubcategory) (f : K.obj ⟶ L.obj) :
    F.obj K → F.obj L :=
  (F.map (ObjectProperty.homMk f)).1

def ContinuousFunctorOn.assembly {P : ObjectProperty PointedTop.{u}}
    (F : ContinuousFunctorOn.{u, v} P) {K M : P.FullSubcategory} {L : PointedTop.{w}}
    [Small.{u} L] [LocallyCompactSpace L] [T2Space L] (φ : Pairing K.obj L M.obj) :
    Pairing (F.obj K) L (F.obj M) where
  toFun x l := (F.map (ObjectProperty.homMk (φ.slice l))).1 x
  continuous_toFun := (ComplementaryLemmas.continuous_map_family F K M φ.slice
    (φ.continuous_toFun.comp continuous_swap)).comp continuous_swap
  base_left l := (F.map _).2
  base_right x := by
    show (F.map (ObjectProperty.homMk (φ.slice L.base))).1 x = _
    rw [show φ.slice L.base = const K.obj M.obj from
        Subtype.ext (ContinuousMap.ext φ.base_right),
      F.map_const]
    rfl

/-- A *continuous triple* on based spaces: a monad `T` on the category of all based spaces which
is pointed, in that it carries constant maps to constant maps, and continuous, in that for all `K`
and `L` the map `f ↦ T f` from the based maps `K ⟶ L` to the based maps `T K ⟶ T L` is continuous
for the compact-open topologies. The unit and the multiplication of the monad are natural based
maps. For a pairing `K ∧ L → M` such a triple gives `T K ∧ T L → T M`, the assembly map applied
twice followed by the multiplication (`PointedTop.ContinuousTriple.mulMap`).

See more: standard textbooks
See more: standard textbooks -/
structure ContinuousTriple where
  /-- The triple. -/
  toMonad : Monad PointedTop.{u}
  /-- `f ↦ T f` is continuous for the compact-open topologies. -/
  continuous_map : ∀ K L : PointedTop.{u}, Continuous fun f : K ⟶ L => toMonad.map f
  /-- `T` carries constant maps to constant maps. -/
  map_const : ∀ K L : PointedTop.{u}, toMonad.map (const K L) = const _ _

namespace ContinuousTriple

/-- For a point `y` of `T L` and a pairing `K ∧ L → M`, the based map `k ↦ T (l ↦ k ∧ l) y` from
`K` to `T M`. -/
def assemblySlice (T : ContinuousTriple.{u}) {K L M : PointedTop.{u}} (φ : Pairing K L M)
    (y : T.toMonad.obj L) : K ⟶ T.toMonad.obj M :=
  ⟨(⟨fun f : T.toMonad.obj L ⟶ T.toMonad.obj M => f.1 y,
      (continuous_eval_const y).comp continuous_subtype_val⟩ : C(_, T.toMonad.obj M)).comp
      ((⟨_, T.continuous_map L M⟩ : C(L ⟶ M, T.toMonad.obj L ⟶ T.toMonad.obj M)).comp
        φ.swap.slice),
    by
      show (T.toMonad.map (φ.swap.slice K.base)).1 y = _
      rw [show φ.swap.slice K.base = const L M from
        Subtype.ext (ContinuousMap.ext φ.base_left), T.map_const]
      rfl⟩

/-- The multiplication `T K ∧ T L → T (K ∧ T L) → T (T M) → T M` of a triple along a pairing
`K ∧ L → M`, as a function of the two points. -/
def mulMap (T : ContinuousTriple.{u}) {K L M : PointedTop.{u}} (φ : Pairing K L M)
    (x : T.toMonad.obj K) (y : T.toMonad.obj L) : T.toMonad.obj M :=
  (T.toMonad.μ.app M).1 ((T.toMonad.map (T.assemblySlice φ y)).1 x)

theorem mulMap_base_left (T : ContinuousTriple.{u}) {K L M : PointedTop.{u}}
    (φ : Pairing K L M) (y : T.toMonad.obj L) :
    T.mulMap φ (T.toMonad.obj K).base y = (T.toMonad.obj M).base := by
  simp only [mulMap, (T.toMonad.map (T.assemblySlice φ y)).2]
  exact (T.toMonad.μ.app M).2

theorem mulMap_base_right (T : ContinuousTriple.{u}) {K L M : PointedTop.{u}}
    (φ : Pairing K L M) (x : T.toMonad.obj K) :
    T.mulMap φ x (T.toMonad.obj L).base = (T.toMonad.obj M).base := by
  have h : T.assemblySlice φ (T.toMonad.obj L).base = const K (T.toMonad.obj M) :=
    Subtype.ext (ContinuousMap.ext fun k => (T.toMonad.map (φ.swap.slice k)).2)
  simp only [mulMap, h, T.map_const]
  exact (T.toMonad.μ.app M).2

/-- `mulMap` is continuous along maps out of locally compact spaces, so on the compactly generated
topology of the product. -/
theorem continuous_mulMap_comp (T : ContinuousTriple.{u}) {K L M : PointedTop.{u}}
    (φ : Pairing K L M) {C C' : Type*} [TopologicalSpace C] [TopologicalSpace C']
    [LocallyCompactSpace C] [LocallyCompactSpace C']
    (p : C(C, T.toMonad.obj K)) (q : C(C', T.toMonad.obj L)) :
    Continuous fun c : C × C' => T.mulMap φ (p c.1) (q c.2) := by
  have h₁ : Continuous fun d : K × C' => (T.toMonad.map (φ.swap.slice d.1)).1 (q d.2) :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun k => (T.toMonad.map (φ.swap.slice k)).1.comp q,
        (ContinuousMap.continuous_precomp q).comp
          (continuous_subtype_val.comp ((T.continuous_map L M).comp φ.swap.slice.continuous))⟩
  have h₂ : Continuous fun c' : C' => T.assemblySlice φ (q c') :=
    ((ContinuousMap.curry ⟨fun d : C' × K => (T.toMonad.map (φ.swap.slice d.2)).1 (q d.1),
      h₁.comp continuous_swap⟩).continuous).subtype_mk _
  have h₃ : Continuous fun d : C' × C =>
      (T.toMonad.map (T.assemblySlice φ (q d.1))).1 (p d.2) :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun c' => (T.toMonad.map (T.assemblySlice φ (q c'))).1.comp p,
        (ContinuousMap.continuous_precomp p).comp
          (continuous_subtype_val.comp ((T.continuous_map K _).comp h₂))⟩
  exact (T.toMonad.μ.app M).1.continuous.comp (h₃.comp continuous_swap)

/-- The multiplication as a pairing, on based spaces whose values under `T` are locally
compact. -/
def mul (T : ContinuousTriple.{u}) {K L M : PointedTop.{u}} (φ : Pairing K L M)
    [LocallyCompactSpace (T.toMonad.obj K)] [LocallyCompactSpace (T.toMonad.obj L)] :
    Pairing (T.toMonad.obj K) (T.toMonad.obj L) (T.toMonad.obj M) where
  toFun := T.mulMap φ
  continuous_toFun := T.continuous_mulMap_comp φ (.id _) (.id _)
  base_left := T.mulMap_base_left φ
  base_right := T.mulMap_base_right φ

end ContinuousTriple

/-- A functor of two variables from the based spaces with the property `P` to based spaces which is
*continuous in each variable*: in each variable it carries constant maps to constant maps and
continuous families of based maps to continuous families, as in `ContinuousFunctorOn`.
See more: Schwede, Symmetric spectra, I.7.3 (p. 149). -/
structure BiContinuousFunctor (P : ObjectProperty PointedTop.{u}) extends
    P.FullSubcategory × P.FullSubcategory ⥤ PointedTop.{v} where
  /-- The functor carries continuous families of maps of the first variable to continuous families.
  -/
  continuous_left : ∀ (K K' L : P.FullSubcategory) {T : Type u} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (f : T → (K.obj ⟶ K'.obj)),
    (Continuous fun p : T × K.obj => (f p.1).1 p.2) → Continuous fun p : T × obj (K, L) =>
      (map (X := (K, L)) (Y := (K', L)) (ObjectProperty.homMk (f p.1), 𝟙 L)).1 p.2
  /-- The functor carries continuous families of maps of the second variable to continuous
  families. -/
  continuous_right : ∀ (K L L' : P.FullSubcategory) {T : Type u} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (f : T → (L.obj ⟶ L'.obj)),
    (Continuous fun p : T × L.obj => (f p.1).1 p.2) → Continuous fun p : T × obj (K, L) =>
      (map (X := (K, L)) (Y := (K, L')) (𝟙 K, ObjectProperty.homMk (f p.1))).1 p.2
  map_const_left : ∀ K K' L : P.FullSubcategory,
    map (X := (K, L)) (Y := (K', L)) (ObjectProperty.homMk (const _ _), 𝟙 L) = const _ _
  map_const_right : ∀ K L L' : P.FullSubcategory,
    map (X := (K, L)) (Y := (K, L')) (𝟙 K, ObjectProperty.homMk (const _ _)) = const _ _

structure Diagonalization {P : ObjectProperty PointedTop.{u}}
    (F : ContinuousFunctorOn.{u, v} P) where
  G : BiContinuousFunctor.{u, v} P
  iso : F.toFunctor ≅ Functor.diag _ ⋙ G.toFunctor

def IsDiagonalizable {P : ObjectProperty PointedTop.{u}} (F : ContinuousFunctorOn.{u, v} P) :
    Prop :=
  Nonempty (Diagonalization F)

end PointedTop

namespace MatrixGroupSpectrum
open PointedTop

def sphereSmash {𝕜 : Type} (n m k : ℕ) (h : n + m = k) :
    OnePoint (Fin n → 𝕜) → OnePoint (Fin m → 𝕜) → OnePoint (Fin k → 𝕜)
  | OnePoint.some u, OnePoint.some v =>
    OnePoint.some (Sum.elim u v ∘ (finSumFinEquiv.trans (finCongr h)).symm)
  | _, _ => ∞

def sphere (𝕜 : Type) [RCLike 𝕜] :
    MatrixGroupSpectrum.{0} 𝕜 fun n => Matrix.unitaryGroup (Fin n) 𝕜 :=
  have cpr : ∀ {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X]
      [TopologicalSpace Y] {F : W × OnePoint X → OnePoint Y} {f : W × X → Y}
      (hf : Continuous f) (hF : ∀ w (x : X), F (w, (x : OnePoint X)) = f (w, x))
      (hF' : ∀ w, F (w, ∞) = ∞)
      (hK : ∀ K : Set Y, IsCompact K →
        ∃ K' : Set X, IsClosed K' ∧ IsCompact K' ∧ ∀ w x, f (w, x) ∈ K → x ∈ K'),
      Continuous F := by
    intro W X Y _ _ _ F f hf hF hF' hK
    rw [continuous_iff_continuousAt]
    rintro ⟨w, x⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF', hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K', hK'c, hK'k, hK'⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK'c, hK'k⟩)]
      rintro ⟨w', x'⟩ hx
      induction x' using OnePoint.rec with
      | infty => exact Or.inr (hF' w')
      | coe x' =>
        refine Or.inl ⟨f (w', x'), fun h => ?_, (hF w' x').symm⟩
        rcases hx with ⟨y, hy, hyx⟩ | hx
        · exact hy (by rw [OnePoint.coe_injective hyx]; exact hK' w' x' h)
        · exact OnePoint.coe_ne_infty x' hx
    | coe x =>
      have hc : ContinuousAt (F ∘ Prod.map id ((↑) : X → OnePoint X)) (w, x) := by
        have : F ∘ Prod.map id ((↑) : X → OnePoint X) = (↑) ∘ f :=
          funext fun p => hF p.1 p.2
        rw [this]
        exact (continuous_coe.comp hf).continuousAt
      exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff).mp hc
  have cpp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] {F : OnePoint X × OnePoint Y → OnePoint Z} {f : X × Y → Z}
      (hf : Continuous f)
      (hF : ∀ (x : X) (y : Y), F ((x : OnePoint X), (y : OnePoint Y)) = f (x, y))
      (hF₁ : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞)
      (hK : ∀ K : Set Z, IsCompact K → ∃ K₁ : Set X, ∃ K₂ : Set Y,
        IsClosed K₁ ∧ IsCompact K₁ ∧ IsClosed K₂ ∧ IsCompact K₂ ∧
          ∀ x y, f (x, y) ∈ K → x ∈ K₁ ∧ y ∈ K₂),
      Continuous F := by
    intro X Y Z _ _ _ F f hf hF hF₁ hF₂ hK
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b⟩
    induction a using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₁, hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
      rintro ⟨a', b'⟩ ha
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
          rcases ha with ⟨x', hx', hxx⟩ | ha
          · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
          · exact OnePoint.coe_ne_infty x ha
    | coe x =>
      induction b using OnePoint.rec with
      | infty =>
        rw [ContinuousAt, hF₂, hasBasis_nhds_infty.tendsto_right_iff]
        rintro s ⟨-, hs⟩
        obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
        rintro ⟨a', b'⟩ hb
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ a')
        | coe y =>
          induction a' using OnePoint.rec with
          | infty => exact Or.inr (hF₁ _)
          | coe x' =>
            refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
            rcases hb with ⟨y', hy', hyy⟩ | hb
            · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
            · exact OnePoint.coe_ne_infty y hb
      | coe y =>
        have hc : ContinuousAt (F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y))
            (x, y) := by
          have : F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y) =
              (↑) ∘ f :=
            funext fun p => hF p.1 p.2
          rw [this]
          exact (continuous_coe.comp hf).continuousAt
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff).mp hc
  { X := fun n => OnePoint (Fin n → 𝕜)
    base := fun _ => ∞
    act := fun n A => OnePoint.map (A : Matrix (Fin n) (Fin n) 𝕜).mulVec
    σ := sphereSmash
    act_one := fun n x => by
      induction x using OnePoint.rec <;>
        simp only [OneMemClass.coe_one, OnePoint.map_infty, OnePoint.map_some,
          Matrix.one_mulVec]
    act_mul := fun n A B x => by
      induction x using OnePoint.rec <;>
        simp only [Submonoid.coe_mul, OnePoint.map_infty, OnePoint.map_some,
          Matrix.mulVec_mulVec]
    act_base := fun _ _ => rfl
    continuous_act := fun n => by
      have : CompactSpace (Matrix.unitaryGroup (Fin n) 𝕜) := isCompact_iff_compactSpace.mp <|
        IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_closedBall (0 : 𝕜) 1)
          ((isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const).inter
            (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const))
          fun U hU i _ j _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)
      have hg : Continuous fun p : Matrix.unitaryGroup (Fin n) 𝕜 × (Fin n → 𝕜) =>
          star (p.1 : Matrix (Fin n) (Fin n) 𝕜) *ᵥ p.2 :=
        (continuous_subtype_val.comp continuous_fst).star.matrix_mulVec continuous_snd
      refine cpr ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd)
        (fun _ _ => rfl) (fun _ => rfl) fun K hK => ?_
      have hK' := (isCompact_univ.prod hK).image hg
      refine ⟨_, hK'.isClosed, hK',
        fun A y hy => ⟨(A, (A : Matrix _ _ 𝕜) *ᵥ y), ⟨trivial, hy⟩, ?_⟩⟩
      simp only [Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem A.2, Matrix.one_mulVec]
    continuous_σ := fun n m k h => by
      have hf : Continuous fun p : (Fin n → 𝕜) × (Fin m → 𝕜) =>
          Sum.elim p.1 p.2 ∘ (finSumFinEquiv.trans (finCongr h)).symm :=
        continuous_pi fun i => by
          simp only [Function.comp_apply]
          cases (finSumFinEquiv.trans (finCongr h)).symm i with
          | inl j => exact (continuous_apply j).comp continuous_fst
          | inr j => exact (continuous_apply j).comp continuous_snd
      refine cpp hf (fun _ _ => rfl) (fun _ => rfl)
        (fun x => by induction x using OnePoint.rec <;> rfl) fun K hK => ?_
      have h1 : Continuous fun w : Fin k → 𝕜 => fun j : Fin n =>
          w (finSumFinEquiv.trans (finCongr h) (Sum.inl j)) :=
        continuous_pi fun j => continuous_apply _
      have h2 : Continuous fun w : Fin k → 𝕜 => fun j : Fin m =>
          w (finSumFinEquiv.trans (finCongr h) (Sum.inr j)) :=
        continuous_pi fun j => continuous_apply _
      exact ⟨_, _, (hK.image h1).isClosed, hK.image h1, (hK.image h2).isClosed, hK.image h2,
        fun u v hw =>
          ⟨⟨_, hw, funext fun j => by
              simp only [Equiv.symm_trans, finCongr_symm, Equiv.coe_trans, Equiv.trans_apply,
                finSumFinEquiv_apply_left, finCongr_apply, Function.comp_apply, Fin.cast_cast,
                Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]⟩,
            ⟨_, hw, funext fun j => by
              simp only [Equiv.symm_trans, finCongr_symm, Equiv.coe_trans, Equiv.trans_apply,
                finSumFinEquiv_apply_right, finCongr_apply, Function.comp_apply, Fin.cast_cast,
                Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]⟩⟩⟩
    σ_base := fun _ _ _ _ _ => rfl
    σ_infty := fun _ _ _ _ x => by induction x using OnePoint.rec <;> rfl
    σ_zero := fun n x => by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe u =>
        refine congrArg OnePoint.some (funext fun i => ?_)
        have : (finSumFinEquiv.trans (finCongr (rfl : n + 0 = n))).symm i = Sum.inl i :=
          (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
        simp only [Function.comp_apply, this, Sum.elim_inl]
    σ_assoc := fun n m p k l h₁ h₂ x a b => by
      subst h₁ h₂
      induction x using OnePoint.rec with
      | infty => rfl
      | coe u =>
        refine congrArg OnePoint.some (funext fun I => ?_)
        have key : ∀ (I : Fin (n + m + p)) (q : Fin n ⊕ Fin (m + p)),
            (finSumFinEquiv.trans (finCongr (Nat.add_assoc n m p).symm) q : ℕ) = I →
            (finSumFinEquiv.trans (finCongr (Nat.add_assoc n m p).symm)).symm I = q :=
          fun I q hq => (Equiv.symm_apply_eq _).2 (Fin.ext hq.symm)
        simp only [Function.comp_apply, finCongr_refl, Equiv.trans_refl]
        induction I using Fin.addCases with
        | left i =>
          induction i using Fin.addCases with
          | left i =>
            rw [key _ (Sum.inl i)] <;>
              simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Function.comp_apply,
                Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
                Fin.val_castAdd]
          | right j =>
            rw [key _ (Sum.inr (Fin.castAdd p j))] <;>
              simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Function.comp_apply,
                finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Fin.append_left,
                Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
                Fin.val_natAdd, Fin.val_castAdd]
        | right j =>
          rw [key _ (Sum.inr (Fin.natAdd m j))] <;>
            simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Fin.append_right,
              Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
              Fin.val_natAdd]
          omega
    σ_equivariant := fun n m k h A B C hC x v => by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe u =>
        induction v using OnePoint.rec with
        | infty => rfl
        | coe w =>
          refine congrArg OnePoint.some ?_
          simp only [hC, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
            Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
            Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
            add_zero, zero_add] }

variable {𝕜 : Type} [CommRing 𝕜] [TopologicalSpace 𝕜]
  {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) 𝕜)}

def level (X : MatrixGroupSpectrum.{u} 𝕜 G) (n : ℕ) : PointedTop.{u} := ⟨X.X n, X.base n⟩

instance _root_.ComplementaryLemmas.compactSpace_sphere_level {𝕜 : Type} [RCLike 𝕜] (n : ℕ) :
    CompactSpace ((sphere 𝕜).level n) :=
  inferInstanceAs (CompactSpace (OnePoint (Fin n → 𝕜)))

instance _root_.ComplementaryLemmas.t2Space_sphere_level {𝕜 : Type} [RCLike 𝕜] (n : ℕ) :
    T2Space ((sphere 𝕜).level n) :=
  inferInstanceAs (T2Space (OnePoint (Fin n → 𝕜)))

def levelMap {X Y : MatrixGroupSpectrum.{u} 𝕜 G} (f : X ⟶ Y) (n : ℕ) :
    X.level n ⟶ Y.level n :=
  ⟨⟨f.f n, f.continuous_f n⟩, f.f_base n⟩

def actFamily (X : MatrixGroupSpectrum.{u} 𝕜 G) (n : ℕ) : C(G n, X.level n ⟶ X.level n) :=
  ofFamily (K := X.level n) (L := X.level n) (X.act n) (X.continuous_act n) (X.act_base n)

def σPairing (X : MatrixGroupSpectrum.{u} 𝕜 G) (n m k : ℕ) (h : n + m = k) :
    Pairing (X.level n) ⟨OnePoint (Fin m → 𝕜), ∞⟩ (X.level k) :=
  ⟨X.σ n m k h, X.continuous_σ n m k h, X.σ_base n m k h, X.σ_infty n m k h⟩

variable [T2Space 𝕜] [LocallyCompactSpace 𝕜] [∀ n, LocallyCompactSpace (G n)]

def onSpectrum {P : ObjectProperty PointedTop.{u}} (F : ContinuousFunctorOn.{u, v} P)
    (X : MatrixGroupSpectrum.{u} 𝕜 G) (hX : ∀ n, P (X.level n)) :
    MatrixGroupSpectrum.{v} 𝕜 G :=
  have hc : ∀ {a b c : ℕ} (f : X.level a ⟶ X.level b) (g : X.level b ⟶ X.level c)
      (x : F.obj ⟨_, hX a⟩), F.app ⟨_, hX a⟩ ⟨_, hX c⟩ (f ≫ g) x =
        F.app ⟨_, hX b⟩ ⟨_, hX c⟩ g (F.app ⟨_, hX a⟩ ⟨_, hX b⟩ f x) := by
    intro a b c f g x
    exact congrArg (fun φ : F.obj ⟨_, hX a⟩ ⟶ F.obj ⟨_, hX c⟩ => φ.1 x)
      (F.map_comp (ObjectProperty.homMk (X := ⟨_, hX a⟩) (Y := ⟨_, hX b⟩) f)
        (ObjectProperty.homMk (X := ⟨_, hX b⟩) (Y := ⟨_, hX c⟩) g))
  { X := fun n => F.obj ⟨X.level n, hX n⟩
    base := fun n => (F.obj ⟨X.level n, hX n⟩).base
    act := fun n A => F.app ⟨_, hX n⟩ ⟨_, hX n⟩ (X.actFamily n A)
    σ := fun n m k h x v => F.app ⟨_, hX n⟩ ⟨_, hX k⟩ ((X.σPairing n m k h).slice v) x
    act_one := fun n x => by
      rw [show X.actFamily n 1 = 𝟙 (X.level n) from
        Subtype.ext (ContinuousMap.ext (X.act_one n))]
      exact congrArg (fun φ : F.obj ⟨_, hX n⟩ ⟶ F.obj ⟨_, hX n⟩ => φ.1 x)
        (F.map_id ⟨_, hX n⟩)
    act_mul := fun n A B x => by
      rw [show X.actFamily n (A * B) = X.actFamily n B ≫ X.actFamily n A from
        Subtype.ext (ContinuousMap.ext (X.act_mul n A B)), hc]
    act_base := fun n A =>
      (F.map (ObjectProperty.homMk (X := ⟨_, hX n⟩) (Y := ⟨_, hX n⟩) (X.actFamily n A))).2
    continuous_act := fun n =>
      ComplementaryLemmas.continuous_map_family F ⟨_, hX n⟩ ⟨_, hX n⟩ (X.actFamily n) (X.continuous_act n)
    continuous_σ := fun n m k h =>
      (F.assembly (K := ⟨_, hX n⟩) (M := ⟨_, hX k⟩) (X.σPairing n m k h)).continuous_toFun
    σ_base := fun n m k h =>
      (F.assembly (K := ⟨_, hX n⟩) (M := ⟨_, hX k⟩) (X.σPairing n m k h)).base_left
    σ_infty := fun n m k h =>
      (F.assembly (K := ⟨_, hX n⟩) (M := ⟨_, hX k⟩) (X.σPairing n m k h)).base_right
    σ_zero := fun n x => by
      dsimp only
      rw [show (X.σPairing n 0 n rfl).slice ((0 : Fin 0 → 𝕜) : OnePoint (Fin 0 → 𝕜)) =
        𝟙 (X.level n) from Subtype.ext (ContinuousMap.ext (X.σ_zero n))]
      exact congrArg (fun φ : F.obj ⟨_, hX n⟩ ⟶ F.obj ⟨_, hX n⟩ => φ.1 x)
        (F.map_id ⟨_, hX n⟩)
    σ_assoc := fun n m p k l h₁ h₂ x a b => by
      dsimp only
      rw [← hc]
      exact congrArg (fun f => F.app ⟨_, hX n⟩ ⟨_, hX l⟩ f x)
        (Subtype.ext (ContinuousMap.ext fun y => X.σ_assoc n m p k l h₁ h₂ y a b))
    σ_equivariant := fun n m k h A B C hC x v => by
      dsimp only
      rw [← hc, ← hc]
      exact congrArg (fun f => F.app ⟨_, hX n⟩ ⟨_, hX k⟩ f x)
        (Subtype.ext (ContinuousMap.ext fun y => X.σ_equivariant n m k h A B C hC y v)) }

def onSpectrumMap {P : ObjectProperty PointedTop.{u}} (F : ContinuousFunctorOn.{u, v} P)
    {X Y : MatrixGroupSpectrum.{u} 𝕜 G} (hX : ∀ n, P (X.level n)) (hY : ∀ n, P (Y.level n))
    (f : X ⟶ Y) : onSpectrum F X hX ⟶ onSpectrum F Y hY :=
  have hc : ∀ {K L M : P.FullSubcategory} (a : K.obj ⟶ L.obj) (b : L.obj ⟶ M.obj)
      (x : F.obj K), F.app K M (a ≫ b) x = F.app L M b (F.app K L a x) := fun a b x =>
    congrArg (fun φ => φ.1 x) (F.map_comp (ObjectProperty.homMk a) (ObjectProperty.homMk b))
  { f := fun n => F.app ⟨_, hX n⟩ ⟨_, hY n⟩ (levelMap f n)
    continuous_f := fun n =>
      (F.map (ObjectProperty.homMk (X := ⟨_, hX n⟩) (Y := ⟨_, hY n⟩) (levelMap f n))).1.continuous
    f_base := fun n =>
      (F.map (ObjectProperty.homMk (X := ⟨_, hX n⟩) (Y := ⟨_, hY n⟩) (levelMap f n))).2
    f_act := fun n A (x : F.obj ⟨_, hX n⟩) => by
      show F.app ⟨_, hX n⟩ ⟨_, hY n⟩ (levelMap f n)
          (F.app ⟨_, hX n⟩ ⟨_, hX n⟩ (X.actFamily n A) x) =
        F.app ⟨_, hY n⟩ ⟨_, hY n⟩ (Y.actFamily n A)
          (F.app ⟨_, hX n⟩ ⟨_, hY n⟩ (levelMap f n) x)
      rw [← hc, ← hc]
      exact congrArg (fun g => F.app ⟨_, hX n⟩ ⟨_, hY n⟩ g x)
        (Subtype.ext (ContinuousMap.ext fun y => f.f_act n A y))
    f_σ := fun n m k h (x : F.obj ⟨_, hX n⟩) v => by
      show F.app ⟨_, hX k⟩ ⟨_, hY k⟩ (levelMap f k)
          (F.app ⟨_, hX n⟩ ⟨_, hX k⟩ ((X.σPairing n m k h).slice v) x) =
        F.app ⟨_, hY n⟩ ⟨_, hY k⟩ ((Y.σPairing n m k h).slice v)
          (F.app ⟨_, hX n⟩ ⟨_, hY n⟩ (levelMap f n) x)
      rw [← hc, ← hc]
      exact congrArg (fun g => F.app ⟨_, hX n⟩ ⟨_, hY k⟩ g x)
        (Subtype.ext (ContinuousMap.ext fun y => f.f_σ n m k h y v)) }

/-- The unitary groups are locally compact. -/
instance _root_.ComplementaryLemmas.locallyCompactSpace_unitaryGroup {𝕜 : Type} [RCLike 𝕜] (n : ℕ) :
    LocallyCompactSpace (Matrix.unitaryGroup (Fin n) 𝕜) :=
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  (isClosed_unitary
    (R := Matrix (Fin n) (Fin n) 𝕜)).isClosedEmbedding_subtypeVal.locallyCompactSpace

def evS {𝕜 : Type} [RCLike 𝕜] {P : ObjectProperty PointedTop.{0}}
    (F : ContinuousFunctorOn.{0, v} P) (hS : ∀ n, P ((sphere 𝕜).level n)) :
    MatrixGroupSpectrum.{v} 𝕜 fun n => Matrix.unitaryGroup (Fin n) 𝕜 :=
  onSpectrum F (sphere 𝕜) hS

def evSMap {𝕜 : Type} [RCLike 𝕜] {P : ObjectProperty PointedTop.{0}}
    {F F' : ContinuousFunctorOn.{0, v} P} (α : F.toFunctor ⟶ F'.toFunctor)
    (hS : ∀ n, P ((sphere 𝕜).level n)) : evS F hS ⟶ evS F' hS where
  f n := (α.app ⟨_, hS n⟩).1
  continuous_f n := (α.app ⟨_, hS n⟩).1.continuous
  f_base n := (α.app ⟨_, hS n⟩).2
  f_act n A x := congrArg (fun φ : F.obj ⟨_, hS n⟩ ⟶ F'.obj ⟨_, hS n⟩ => φ.1 x)
    (α.naturality (ObjectProperty.homMk (X := ⟨_, hS n⟩) (Y := ⟨_, hS n⟩)
      ((sphere 𝕜).actFamily n A)))
  f_σ n m k h x v := congrArg (fun φ : F.obj ⟨_, hS n⟩ ⟶ F'.obj ⟨_, hS k⟩ => φ.1 x)
    (α.naturality (ObjectProperty.homMk (X := ⟨_, hS n⟩) (Y := ⟨_, hS k⟩)
      (((sphere 𝕜).σPairing n m k h).slice v)))

def evSSymmetric {P : ObjectProperty PointedTop.{0}} (F : ContinuousFunctorOn.{0, v} P)
    (hS : ∀ n, P ((sphere ℝ).level n)) :=
  OrthogonalSpectrum.toSymmetric.obj (evS F hS)

def sphereMul (𝕜 : Type) [RCLike 𝕜] (T : ContinuousTriple.{0}) (p q : ℕ) :
    T.toMonad.obj ((sphere 𝕜).level p) → T.toMonad.obj ((sphere 𝕜).level q) →
      T.toMonad.obj ((sphere 𝕜).level (p + q)) :=
  T.mulMap ((sphere 𝕜).σPairing p q (p + q) rfl)

end MatrixGroupSpectrum

namespace CategoryTheory

def SimplicialObject.finitePointed : ObjectProperty (SimplicialObject Pointed.{u}) := fun K =>
  SSet.Finite (K ⋙ forget Pointed)

instance : EnrichedCategory SSet.{u} SimplicialObject.finitePointed.{u}.FullSubcategory where
  Hom K L := K.obj ⟶[SSet.{u}] L.obj
  id K := eId SSet.{u} K.obj
  comp K L M := eComp SSet.{u} K.obj L.obj M.obj
  id_comp K L := e_id_comp SSet.{u} K.obj L.obj
  comp_id K L := e_comp_id SSet.{u} K.obj L.obj
  assoc K L M N := e_assoc SSet.{u} K.obj L.obj M.obj N.obj

structure PointedSimplicialFunctor extends
    EnrichedFunctor SSet.{u} SimplicialObject.finitePointed.{u}.FullSubcategory
      (SimplicialObject Pointed.{u}) where
  obj_point : ∀ K : SimplicialObject.finitePointed.{u}.FullSubcategory,
    (∀ n, Subsingleton (K.obj.obj n)) → ∀ n, Subsingleton ((obj K).obj n)

namespace SimplicialObject
open MonoidalCategory

structure Pairing (K L M : SimplicialObject Pointed.{u}) where
  toFun : ∀ n : SimplexCategoryᵒᵖ, K.obj n → L.obj n → M.obj n
  naturality : ∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (k : K.obj n) (l : L.obj n),
    toFun m ((K.map f).toFun k) ((L.map f).toFun l) = (M.map f).toFun (toFun n k l)
  base_left : ∀ n l, toFun n (K.obj n).point l = (M.obj n).point
  base_right : ∀ n k, toFun n k (L.obj n).point = (M.obj n).point

def Pairing.slice {K L M : SimplicialObject Pointed.{u}} (φ : Pairing K L M)
    (n : SimplexCategoryᵒᵖ) (l : L.obj n) : (K ⟶[SSet.{u}] M).obj n where
  app c f := ⟨fun k => φ.toFun c k ((L.map f).toFun l), φ.base_left c _⟩
  naturality {c d} g f := by
    ext k
    change φ.toFun d ((K.map g).toFun k) ((L.map (f ≫ g)).toFun l) =
      (M.map g).toFun (φ.toFun c k ((L.map f).toFun l))
    rw [← φ.naturality, L.map_comp]
    rfl

def zeroSimplex (K L : SimplicialObject Pointed.{u}) (n : SimplexCategoryᵒᵖ) :
    (K ⟶[SSet.{u}] L).obj n where
  app c _ := ⟨fun _ => (L.obj c).point, rfl⟩
  naturality {c d} g f := by
    ext k
    exact ((L.map g).map_point).symm

def finitePointedPoint : finitePointed.{u}.FullSubcategory :=
  ⟨(Functor.const _).obj (Pointed.of PUnit.unit),
    by exact (inferInstance : SSet.Finite (𝟙_ SSet.{u}))⟩

end SimplicialObject

open _root_.CategoryTheory.SimplicialObject in
def PointedSimplicialFunctor.assembly (F : PointedSimplicialFunctor.{u})
    {K M : finitePointed.{u}.FullSubcategory} {L : SimplicialObject Pointed.{u}}
    (φ : SimplicialObject.Pairing K.obj L M.obj) :
    SimplicialObject.Pairing (F.obj K) L (F.obj M) where
  toFun n x l := (((F.map K M).app n (φ.slice n l)).app n (𝟙 n)).toFun x
  naturality {n m} g x l := by
    have h1 : φ.slice m ((L.map g).toFun l) =
        (K.obj ⟶[SSet.{u}] M.obj).map g (φ.slice n l) := by
      refine Functor.functorHom_ext fun c f => Pointed.Hom.ext (funext fun k => ?_)
      change φ.toFun c k ((L.map f).toFun ((L.map g).toFun l)) =
        φ.toFun c k ((L.map (g ≫ f)).toFun l)
      rw [L.map_comp]
      rfl
    have h2 := ConcreteCategory.congr_hom ((F.map K M).naturality g) (φ.slice n l)
    change (((F.map K M).app m (φ.slice m ((L.map g).toFun l))).app m (𝟙 m)).toFun
      (((F.obj K).map g).toFun x) = ((F.obj M).map g).toFun
        ((((F.map K M).app n (φ.slice n l)).app n (𝟙 n)).toFun x)
    rw [h1, show (F.map K M).app m ((K.obj ⟶[SSet.{u}] M.obj).map g (φ.slice n l)) =
      (F.obj K ⟶[SSet.{u}] F.obj M).map g ((F.map K M).app n (φ.slice n l)) from h2]
    have h3 := congrArg (fun q => q.toFun x)
      (((F.map K M).app n (φ.slice n l)).naturality g (𝟙 n))
    change ((((F.map K M).app n (φ.slice n l))).app m (g ≫ 𝟙 m)).toFun _ = _
    rw [show (ConcreteCategory.hom ((Opposite.unop (coyoneda.rightOp.obj n)).map g)) (𝟙 n) =
        g ≫ 𝟙 m by
      simp only [Functor.rightOp_obj, Functor.flip_obj_obj, yoneda_obj_obj, Functor.flip_obj_map,
        yoneda_map_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Category.id_comp,
        Category.comp_id]] at h3
    exact h3
  base_left n l := (((F.map K M).app n (φ.slice n l)).app n (𝟙 n)).map_point
  base_right n x := by
    have e : (zeroSimplex K.obj finitePointedPoint.obj n).comp
        (zeroSimplex finitePointedPoint.obj M.obj n) = zeroSimplex K.obj M.obj n :=
      Functor.functorHom_ext fun c f => Pointed.Hom.ext rfl
    have h : (F.map K M).app n ((zeroSimplex K.obj finitePointedPoint.obj n).comp
        (zeroSimplex finitePointedPoint.obj M.obj n)) =
        ((F.map K finitePointedPoint).app n (zeroSimplex K.obj finitePointedPoint.obj n)).comp
          ((F.map finitePointedPoint M).app n (zeroSimplex finitePointedPoint.obj M.obj n)) :=
      congrArg (fun g => g.app n ⟨zeroSimplex K.obj finitePointedPoint.obj n,
        zeroSimplex finitePointedPoint.obj M.obj n⟩) (F.map_comp K finitePointedPoint M)
    have hs : φ.slice n (L.obj n).point = zeroSimplex K.obj M.obj n :=
      Functor.functorHom_ext fun c f => Pointed.Hom.ext (funext fun k => by
        change φ.toFun c k ((L.map f).toFun (L.obj n).point) = _
        rw [(L.map f).map_point, φ.base_right]
        rfl)
    have := F.obj_point finitePointedPoint (fun _ => inferInstanceAs (Subsingleton PUnit)) n
    change (((F.map K M).app n (φ.slice n (L.obj n).point)).app n (𝟙 n)).toFun x = _
    rw [hs, ← e, h]
    change (((F.map finitePointedPoint M).app n
        (zeroSimplex finitePointedPoint.obj M.obj n)).app n (𝟙 n)).toFun
      ((((F.map K finitePointedPoint).app n
        (zeroSimplex K.obj finitePointedPoint.obj n)).app n (𝟙 n)).toFun x) = _
    rw [Subsingleton.elim ((((F.map K finitePointedPoint).app n
        (zeroSimplex K.obj finitePointedPoint.obj n)).app n (𝟙 n)).toFun x)
      ((F.obj finitePointedPoint).obj n).point]
    exact Pointed.Hom.map_point _

end CategoryTheory
