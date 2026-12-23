import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.SimplicialSet.Cone
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
/-!
# Cartesian and coCartesian edges, and simplicial sets with several markings

Cartesian and coCartesian edges of a map of simplicial sets, biCartesian fibrations, and simplicial
sets over a base with a family of markings, with their tensor products and mapping spaces, and
categorical patterns.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

variable {X S : SSet.{u}}

/-- The *`p`-Cartesian edges*: edges `e` such that for every `n ≥ 2` every right horn
`σ : Λ[n, n] ⟶ X` with edge `{n - 1, n}` equal to `e`, over an `n`-simplex `τ` of `S`, extends to
an `n`-simplex of `X` over `τ` (the edges satisfying `SSet.IsCartesianEdge p`).
See more: Lurie, Higher Algebra, Definition 4.7.4.1.
Catalogue: ht-def-bicartesian-fibration. -/
def cartesianEdges (p : X ⟶ S) : Set (X _⦋1⦌) :=
  {e | IsCartesianEdge p e}

/-- The *`p`-coCartesian edges*: edges `e` such that for every `n ≥ 2` every left horn
`σ : Λ[n, 0] ⟶ X` with edge `{0, 1}` equal to `e`, over an `n`-simplex `τ` of `S`, extends to an
`n`-simplex of `X` over `τ` (the edges satisfying `SSet.IsCocartesianEdge p`).
See more: Lurie, Higher Algebra, Definition 4.7.4.1.
Catalogue: ht-def-bicartesian-fibration. -/
def cocartesianEdges (p : X ⟶ S) : Set (X _⦋1⦌) :=
  {e | IsCocartesianEdge p e}

/-- A map `p : X ⟶ S` is a biCartesian fibration if it is both a Cartesian and a coCartesian
fibration: an inner fibration in which every edge `f` of `S` has a `p`-Cartesian lift with any given
target over the target of `f`, and a `p`-coCartesian lift with any given source over the source of
`f`.
See more: Lurie, Higher Algebra, Definition 4.7.4.1.
Catalogue: ht-def-bicartesian-fibration. -/
structure IsBicartesianFibration (p : X ⟶ S) : Prop where
  innerFibration : InnerFibration p
  exists_cartesian (f : S _⦋1⦌) (y : X _⦋0⦌) (hy : p.app _ y = S.δ 0 f) :
    ∃ e ∈ cartesianEdges p, X.δ 0 e = y ∧ p.app _ e = f
  exists_cocartesian (f : S _⦋1⦌) (x : X _⦋0⦌) (hx : p.app _ x = S.δ 1 f) :
    ∃ e ∈ cocartesianEdges p, X.δ 1 e = x ∧ p.app _ e = f

/-- A simplicial set `obj` with a map `hom` to `S` and, for each `i : ι`, a set `marked i` of edges
containing every degenerate edge. For `ι = Fin 2` these are the objects `(X, E, E')` of
`(Set⁺⁺_Δ)_{/S}`; for `ι = Unit` the objects of `(Set⁺_Δ)_{/S}`.
See more: Lurie, Higher Algebra, Definition 4.7.4.2.
Catalogue: ht-def-category-of-doubly-marked-simplicial-sets-over-s. -/
structure MarkedOver (S : SSet.{u}) (ι : Type) where
  /-- The underlying simplicial set. -/
  obj : SSet.{u}
  /-- The map to the base. -/
  hom : obj ⟶ S
  /-- The marked edges, a set of them for each index. -/
  marked : ι → Set (obj _⦋1⦌)
  degenerate_subset (i : ι) : obj.degenerate 1 ⊆ marked i

namespace MarkedOver

variable {ι κ : Type}

/-- A morphism of marked simplicial sets over `S`: a map over `S` carrying each marking into the
corresponding marking.
See more: Lurie, Higher Algebra, Definition 4.7.4.2.
Catalogue: ht-def-category-of-doubly-marked-simplicial-sets-over-s. -/
@[ext]
structure Hom (M N : MarkedOver S ι) where
  /-- The underlying map of simplicial sets. -/
  hom : M.obj ⟶ N.obj
  w : hom ≫ N.hom = M.hom
  map_mem (i : ι) (e : M.obj _⦋1⦌) : e ∈ M.marked i → hom.app _ e ∈ N.marked i

/-- The category of marked simplicial sets over `S`.
See more: Lurie, Higher Algebra, Definition 4.7.4.2.
Catalogue: ht-def-category-of-doubly-marked-simplicial-sets-over-s. -/
instance : Category (MarkedOver S ι) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, fun _ _ h => h⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w],
    fun i e h => g.map_mem i _ (f.map_mem i e h)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- Forgetting markings along `j : κ → ι`: `(X, (E_i)_i) ↦ (X, (E_{j k})_k)`.
See more: Lurie, Higher Algebra, Remark 4.7.4.7.
Catalogue: ht-con-forgetful-functors-and-left-adjoints-between-marked-and-doub. -/
def restrict (j : κ → ι) : MarkedOver S ι ⥤ MarkedOver S κ where
  obj M := ⟨M.obj, M.hom, fun k => M.marked (j k), fun k => M.degenerate_subset (j k)⟩
  map f := ⟨f.hom, f.w, fun k => f.map_mem (j k)⟩

/-- The left adjoint of `restrict j`: the `i`-th marking consists of the degenerate edges and the
edges marked by some `k` with `j k = i`.
See more: Lurie, Higher Algebra, Remark 4.7.4.7.
Catalogue: ht-con-forgetful-functors-and-left-adjoints-between-marked-and-doub. -/
def extend (j : κ → ι) : MarkedOver S κ ⥤ MarkedOver S ι where
  obj M := ⟨M.obj, M.hom, fun i => {e | e ∈ M.obj.degenerate 1 ∨ ∃ k, j k = i ∧ e ∈ M.marked k},
    fun _ _ h => Or.inl h⟩
  map f := ⟨f.hom, f.w, fun _ e h => h.elim (fun hd => Or.inl (degenerate_app_apply hd _))
    (fun ⟨k, hk, he⟩ => Or.inr ⟨k, hk, f.map_mem k e he⟩)⟩

/-- The adjunction `extend j ⊣ restrict j` (`π* ⊣ π`, `π'* ⊣ π'` for `j` constant).
See more: Lurie, Higher Algebra, Remark 4.7.4.7.
Catalogue: ht-con-forgetful-functors-and-left-adjoints-between-marked-and-doub. -/
def extendAdjunction (j : κ → ι) : extend (S := S) j ⊣ restrict j :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ N =>
        { toFun := fun f => ⟨f.hom, f.w, fun k e h => f.map_mem (j k) e (Or.inr ⟨k, rfl, h⟩)⟩
          invFun := fun g => ⟨g.hom, g.w, fun i e h => h.elim
            (fun hd => N.degenerate_subset i (degenerate_app_apply hd _))
            (fun ⟨k, hk, he⟩ => hk ▸ g.map_mem k e he)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The tensoring `K ⊗ (X, (E_i)) = (K × X, (φ⁻¹ E_i))`, `φ : K × X ⟶ X` the projection.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
@[reducible, simps]
def tensor (K : SSet.{u}) (M : MarkedOver S ι) : MarkedOver S ι where
  obj := K ⊗ M.obj
  hom := snd K M.obj ≫ M.hom
  marked i := {e | (snd K M.obj).app _ e ∈ M.marked i}
  degenerate_subset i _ h := M.degenerate_subset i (degenerate_app_apply h _)

/-- The tensoring `K ↦ K ⊗ M` as a functor of `K`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
@[simps]
def tensorLeft (M : MarkedOver S ι) : SSet.{u} ⥤ MarkedOver S ι where
  obj K := tensor K M
  map g := ⟨g ▷ M.obj, by simp only [tensor, whiskerRight_snd_assoc], fun i e h => by
    change (g ▷ M.obj ≫ snd _ _).app _ e ∈ M.marked i; rwa [whiskerRight_snd]⟩
  map_id K := Hom.ext (by change 𝟙 K ▷ M.obj = 𝟙 _; simp only [id_whiskerRight])
  map_comp g g' := Hom.ext (by
    change (g ≫ g') ▷ M.obj = g ▷ M.obj ≫ g' ▷ M.obj; simp only [comp_whiskerRight])

/-- The map `K ⊗ M ⟶ K ⊗ N` induced by `f : M ⟶ N`, natural in `K`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def tensorNat {M N : MarkedOver S ι} (f : M ⟶ N) : tensorLeft M ⟶ tensorLeft N where
  app K := ⟨K ◁ f.hom, by simp only [tensorLeft, tensor, whiskerLeft_snd_assoc, f.w],
    fun i e h => by
      change (K ◁ f.hom ≫ snd _ _).app _ e ∈ N.marked i; rw [whiskerLeft_snd]
      exact f.map_mem i _ h⟩
  naturality K L g := Hom.ext (whisker_exchange g f.hom).symm

/-- The mapping space `Map(M, N)`, whose `n`-simplices are the maps `Δ[n] ⊗ M ⟶ N`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def mapping (M N : MarkedOver S ι) : SSet.{u} :=
  stdSimplex.op ⋙ (tensorLeft M).op ⋙ yoneda.obj N

/-- Precomposition `Map(N, Z) ⟶ Map(M, Z)` with `f : M ⟶ N`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def mappingPrecomp {M N : MarkedOver S ι} (f : M ⟶ N) (Z : MarkedOver S ι) :
    mapping N Z ⟶ mapping M Z :=
  Functor.whiskerLeft stdSimplex.op (Functor.whiskerRight (NatTrans.op (tensorNat f)) _)

/-- The `n`-simplices of `Map(M, N)` are the maps `Δ[n] ⊗ M ⟶ N` (definitionally); faces and
degeneracies act by precomposition with `θ ⊗ M`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def mappingObjEquiv (M N : MarkedOver S ι) (n : SimplexCategory) :
    (mapping M N).obj (op n) ≃ (tensor (stdSimplex.obj n) M ⟶ N) :=
  Equiv.refl _

/-- The projection `K ⊗ M ⟶ M`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
@[simps]
def tensorProj (K : SSet.{u}) (M : MarkedOver S ι) : tensor K M ⟶ M :=
  ⟨snd K M.obj, rfl, fun _ _ h => h⟩

/-- The graph `K ⊗ M ⟶ K ⊗ N`, `(k, x) ↦ (k, φ (k, x))`, of `φ : K ⊗ M ⟶ N`; composing with it
is composition through the diagonal of `K`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
@[simps]
def tensorGraph {K : SSet.{u}} {M N : MarkedOver S ι} (φ : tensor K M ⟶ N) :
    tensor K M ⟶ tensor K N where
  hom := lift (fst _ _) φ.hom
  w := by rw [tensor_hom, lift_snd_assoc, φ.w, tensor_hom]
  map_mem i e he := φ.map_mem i e he

/-- Postcomposition `Map(M, N) ⟶ Map(M, Z)` with `g : N ⟶ Z`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def mappingPostcomp (M : MarkedOver S ι) {N Z : MarkedOver S ι} (g : N ⟶ Z) :
    mapping M N ⟶ mapping M Z :=
  Functor.whiskerLeft (stdSimplex.op ⋙ (tensorLeft M).op) (yoneda.map g)

/-- Composition `Map(M, N) ⊗ Map(N, Z) ⟶ Map(M, Z)`, `(φ, ψ) ↦ ψ ∘ (pr, φ)`: an `n`-simplex
`Δ[n] ⊗ M ⟶ Z` through the diagonal `Δ[n] ⟶ Δ[n] ⊗ Δ[n]`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def mappingComp (M N Z : MarkedOver S ι) : mapping M N ⊗ mapping N Z ⟶ mapping M Z where
  app n := TypeCat.ofHom fun (x : (mapping M N).obj n × (mapping N Z).obj n) =>
    (tensorGraph (x.1 : tensor _ M ⟶ N) ≫ (x.2 : tensor _ N ⟶ Z) :)
  naturality n n' a := by
    have natural {K L : SSet.{u}} (g : K ⟶ L) (φ : tensor L M ⟶ N) (ψ : tensor L N ⟶ Z) :
        tensorGraph ((tensorLeft M).map g ≫ φ) ≫ (tensorLeft N).map g ≫ ψ =
          (tensorLeft M).map g ≫ tensorGraph φ ≫ ψ := by
      apply Hom.ext
      change lift (fst _ _) (g ▷ M.obj ≫ φ.hom) ≫ g ▷ N.obj ≫ ψ.hom =
        g ▷ M.obj ≫ lift (fst _ _) φ.hom ≫ ψ.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    ext x
    exact natural (stdSimplex.map a.unop) x.1 x.2

/-- The identity vertex of `Map(M, M)`: in degree `n` the projection `Δ[n] ⊗ M ⟶ M`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def mappingId (M : MarkedOver S ι) : 𝟙_ SSet.{u} ⟶ mapping M M where
  app n := TypeCat.ofHom fun _ => (tensorProj (stdSimplex.obj n.unop) M :)
  naturality n n' a := by
    ext x
    exact (Hom.ext (whiskerRight_snd _ _)).symm

/-- The section `M ⟶ Δ[0] ⊗ M` of the projection.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def tensorZeroSection (M : MarkedOver S ι) : M ⟶ tensor Δ[0] M :=
  ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _), rfl, fun _ _ h => h⟩

/-- Morphisms `M ⟶ N` are the vertices of `Map(M, N)`: `f ↦ (Δ[0] ⊗ M ⟶ M ⟶ N)`.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
def homEquivVertex (M N : MarkedOver S ι) : (M ⟶ N) ≃ (mapping M N) _⦋0⦌ where
  toFun f := (tensorProj Δ[0] M ≫ f :)
  invFun φ := tensorZeroSection M ≫ (φ : tensor Δ[0] M ⟶ N)
  left_inv _ := Hom.ext (lift_snd_assoc _ _ _)
  right_inv φ := by
    have proj_section_comp (φ : tensor Δ[0] M ⟶ N) :
        tensorProj Δ[0] M ≫ (tensorZeroSection M ≫ φ) = φ := by
      apply Hom.ext
      change snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ φ.hom = φ.hom
      rw [← Category.assoc, ← Category.id_comp φ.hom]
      congr 1
      ext : 1
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [comp_lift, IsTerminal.comp_from, Category.comp_id, lift_snd, tensor_obj,
          Category.id_comp]
    exact proj_section_comp φ

/-- `(Set⁺⁺_Δ)_{/S}` (any markings) is a simplicial category: `sHom M N` is `Map(M, N)`,
composition `mappingComp` goes through the diagonal of `Δ[n]`, and the identity is the
projection vertex `mappingId`.
Of the structure in the source only the enrichment is realised by this instance: no tensoring
bijection `(K ⟶ Map(M, N)) ≃ (K ⊗ M ⟶ N)` and no cotensor `N^K` are declared in this module. Not
claimed: tensored, cotensored.
See more: Lurie, Higher Algebra, Remark 4.7.4.3.
Catalogue: ht-con-simplicial-tensoring-and-mapping-spaces-on-doubly-marked-sim. -/
instance : SimplicialCategory (MarkedOver S ι) where
  Hom := mapping
  id := mappingId
  comp := mappingComp
  homEquiv := (homEquivVertex _ _).trans (SSet.unitHomEquiv _).symm
  id_comp M N := by
    have graph_proj_comp {K : SSet.{u}} (φ : tensor K M ⟶ N) :
        tensorGraph (tensorProj K M) ≫ φ = φ := by
      apply Hom.ext
      change lift (fst _ _) (snd _ _) ≫ φ.hom = φ.hom
      rw [lift_fst_snd, Category.id_comp]
    ext n φ
    exact graph_proj_comp (K := stdSimplex.obj n.unop) φ
  comp_id M N := by
    ext n φ
    exact Hom.ext (lift_snd (fst (stdSimplex.obj n.unop) M.obj) _)
  assoc W M N Z := by
    have graph_assoc {K : SSet.{u}} (φ : tensor K W ⟶ M) (ψ : tensor K M ⟶ N)
        (χ : tensor K N ⟶ Z) :
        tensorGraph (tensorGraph φ ≫ ψ) ≫ χ = tensorGraph φ ≫ tensorGraph ψ ≫ χ := by
      apply Hom.ext
      change lift (fst _ _) (lift (fst _ _) φ.hom ≫ ψ.hom) ≫ χ.hom =
        lift (fst _ _) φ.hom ≫ lift (fst _ _) ψ.hom ≫ χ.hom
      rw [← Category.assoc]
      congr 1
    ext n x
    exact graph_assoc (K := stdSimplex.obj n.unop) x.1 x.2.1 x.2.2
  homEquiv_id M := by
    have reindex {K L : SSet.{u}} (g : K ⟶ L) :
        (tensorLeft M).map g ≫ tensorProj L M ≫ 𝟙 M = tensorProj K M ≫ 𝟙 M := by
      apply Hom.ext
      change g ▷ M.obj ≫ snd _ _ ≫ 𝟙 M.obj = snd _ _ ≫ 𝟙 M.obj
      rw [whiskerRight_snd_assoc]
    ext n x
    exact (reindex (stdSimplex.map _)).trans (Category.comp_id _)
  homEquiv_comp {M N Z} f g := by
    have reindex {K L : SSet.{u}} (g' : K ⟶ L) :
        (tensorLeft M).map g' ≫ tensorProj L M ≫ f ≫ g = tensorProj K M ≫ f ≫ g := by
      apply Hom.ext
      change g' ▷ M.obj ≫ snd _ _ ≫ (f ≫ g).hom = snd _ _ ≫ (f ≫ g).hom
      rw [whiskerRight_snd_assoc]
    have graph_proj_comp {K : SSet.{u}} :
        tensorGraph (tensorProj K M ≫ f) ≫ tensorProj K N ≫ g = tensorProj K M ≫ f ≫ g := by
      apply Hom.ext
      change lift (fst _ _) (snd _ _ ≫ f.hom) ≫ snd _ _ ≫ g.hom = snd _ _ ≫ f.hom ≫ g.hom
      rw [lift_snd_assoc, Category.assoc]
    ext n x
    exact (reindex (stdSimplex.map _)).trans graph_proj_comp.symm

end MarkedOver

/-- The category `(Set⁺⁺_Δ)_{/S}` of doubly marked simplicial sets over `S`: `marked 0` is `E`,
`marked 1` is `E'`.
See more: Lurie, Higher Algebra, Definition 4.7.4.2.
Catalogue: ht-def-category-of-doubly-marked-simplicial-sets-over-s. -/
abbrev DoublyMarkedOver (S : SSet.{u}) := MarkedOver S (Fin 2)

namespace DoublyMarkedOver

/-- The forgetful functor `π : (X, E, E') ↦ (X, E)`; its left adjoint is `MarkedOver.extend`.
See more: Lurie, Higher Algebra, Remark 4.7.4.7.
Catalogue: ht-con-forgetful-functors-and-left-adjoints-between-marked-and-doub. -/
abbrev forgetCartesian : DoublyMarkedOver S ⥤ MarkedOver S Unit :=
  MarkedOver.restrict fun _ => 0

/-- The forgetful functor `π' : (X, E, E') ↦ (X, E')`; its left adjoint is `MarkedOver.extend`.
See more: Lurie, Higher Algebra, Remark 4.7.4.7.
Catalogue: ht-con-forgetful-functors-and-left-adjoints-between-marked-and-doub. -/
abbrev forgetCocartesian : DoublyMarkedOver S ⥤ MarkedOver S Unit :=
  MarkedOver.restrict fun _ => 1

/-- `(X, E, E')` is *`S`-bifibered* if `p : X ⟶ S` is a biCartesian fibration, `E` is the set of
`p`-Cartesian edges and `E'` the set of `p`-coCartesian edges.
See more: Lurie, Higher Algebra, §4.7.4, unnumbered (immediately following Definition 4.7.4.2).
See more: Lurie, Higher Algebra, Definition 4.7.4.2.
Catalogue: ht-def-s-bifibered-object. -/
def IsBifibered (M : DoublyMarkedOver S) : Prop :=
  IsBicartesianFibration M.hom ∧ M.marked 0 = cartesianEdges M.hom ∧
    M.marked 1 = cocartesianEdges M.hom

/-- `f : M ⟶ N` is a *biCartesian equivalence* if for every `S`-bifibered `Z` precomposition
`Map(N, Z) ⟶ Map(M, Z)` is a homotopy equivalence (these are Kan complexes, HA 4.7.4.4).
See more: Lurie, Higher Algebra, Definition 4.7.4.5.
Catalogue: ht-def-bicartesian-equivalence. -/
def IsBicartesianEquivalence {M N : DoublyMarkedOver S} (f : M ⟶ N) : Prop :=
  ∀ Z : DoublyMarkedOver S, Z.IsBifibered →
    ∃ g : MarkedOver.mapping M Z ⟶ MarkedOver.mapping N Z,
      Nonempty (SSet.Homotopy (MarkedOver.mappingPrecomp f Z ≫ g) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (g ≫ MarkedOver.mappingPrecomp f Z) (𝟙 _))

end DoublyMarkedOver

/-- A *categorical pattern* on `S`: marked edges `M_S` and marked 2-simplices `T` containing the
degenerate ones, and diagrams `p_α : K_α^◁ ⟶ S` on the left cones `K_α^◁ = Δ⁰ ⋆ K_α` (cone point
initial) carrying every edge into `M_S` and every 2-simplex into `T`.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 1).
See more: Lurie, Higher Algebra, p. 236, within the proof of Proposition 2.2.6.20.
Catalogue: ht-def-categorical-pattern-2. -/
structure CategoricalPattern (S : SSet.{u}) where
  /-- The marked edges of the base. -/
  markedEdges : Set (S _⦋1⦌)
  /-- The marked 2-simplices of the base. -/
  markedTriangles : Set (S _⦋2⦌)
  degenerate_subset_markedEdges : S.degenerate 1 ⊆ markedEdges
  degenerate_subset_markedTriangles : S.degenerate 2 ⊆ markedTriangles
  /-- The indices of the diagrams. -/
  Index : Type u
  /-- The simplicial sets on whose left cones the diagrams are defined. -/
  diagramBase : Index → SSet.{u}
  /-- The diagrams in the base. -/
  diagram (α : Index) : leftCone (diagramBase α) ⟶ S
  diagram_edge_mem (α : Index) (e : leftCone (diagramBase α) _⦋1⦌) :
    (diagram α).app _ e ∈ markedEdges
  diagram_triangle_mem (α : Index) (t : leftCone (diagramBase α) _⦋2⦌) :
    (diagram α).app _ t ∈ markedTriangles

namespace CategoricalPattern

/-- A marked simplicial set `(X, M)` over `S` lies over `P` if every marked edge maps into `M_S`.
See more: Lurie, Higher Algebra, Definition B.0.19 (part 2).
Catalogue: ht-def-marked-simplicial-set-over-a-categorical-pattern. -/
def compatible (P : CategoricalPattern S) : ObjectProperty (MarkedOver S Unit) :=
  fun M => ∀ e ∈ M.marked (), M.hom.app _ e ∈ P.markedEdges

/-- The category `(Set⁺_Δ)_{/P}` of the marked simplicial sets over `S` that are compatible with `P`
(a full subcategory).
See more: Lurie, Higher Algebra, Definition B.0.19 (part 2).
Catalogue: ht-def-marked-simplicial-set-over-a-categorical-pattern. -/
abbrev MarkedOver (P : CategoricalPattern S) := P.compatible.FullSubcategory

/-- The mapping space `Map_S(X, Y)` in `(Set⁺_Δ)_{/P}`: `n`-simplices are the maps
`Δ[n]♯ × X ⟶ Y` (the full subcategory contains `Δ[n]♯ × X`).
See more: Lurie, Higher Algebra, Remark B.0.25.
Catalogue: ht-con-mapping-space-map-s-x-y-for-marked-simplicial-sets-over-a-ca. -/
def mapping {P : CategoricalPattern S} (X Y : P.MarkedOver) : SSet.{u} :=
  SSet.MarkedOver.mapping X.obj Y.obj

end CategoricalPattern

end SSet
