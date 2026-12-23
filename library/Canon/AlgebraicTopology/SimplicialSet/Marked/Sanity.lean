import Canon.AlgebraicTopology.SimplicialSet.Marked
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet.Marked

/-- The nondegenerate edge `0 → 1` of `Δ¹`. -/
def edge01 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (by decide)

/-- The edge `0 → 1` of `Δ¹` is not degenerate. -/
theorem edge01_not_degenerate : edge01.{u} ∉ (Δ[1] : SSet.{u}).degenerate 1 := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate, stdSimplex.mem_nonDegenerate_iff_strictMono,
    Fin.strictMono_iff_lt_succ]
  decide

/-- Every edge of `Δ⁰` is degenerate. -/
theorem stdSimplex_zero_degenerate (e : (Δ[0] : SSet.{u}) _⦋1⦌) : e ∈ Δ[0].degenerate 1 :=
  Set.eq_univ_iff_forall.1 ((Δ[0] : SSet.{u}).degenerate_eq_univ_of_hasDimensionLT (0 + 1) 1) e

/-- The vertex `k` of `Δ¹` as a map `(Δ⁰)♭ ⟶ (Δ¹)♯`. -/
noncomputable def vertex (k : Fin 2) : flat Δ[0] ⟶ sharp (Δ[1] : SSet.{u}) :=
  ⟨const (stdSimplex.obj₀Equiv.symm k), fun _ _ ↦ trivial⟩

/-- The projection `Δ⁰ × (Δ¹)♭ ⟶ (Δ¹)♭`, an edge of `Map((Δ⁰)♭, (Δ¹)♭)`. -/
def projFlat : (map (flat Δ[0]) (flat (Δ[1] : SSet.{u}))).toSSet _⦋1⦌ :=
  show prod (flat Δ[0]) (flat Δ[1]) ⟶ flat Δ[1] from ⟨snd _ _, fun _ h ↦ h.2⟩

/-- The projection `Δ⁰ × (Δ¹)♭ ⟶ (Δ¹)♯`, an edge of `Map((Δ⁰)♭, (Δ¹)♯)`. -/
def projSharp : (map (flat Δ[0]) (sharp (Δ[1] : SSet.{u}))).toSSet _⦋1⦌ :=
  show prod (flat Δ[0]) (flat Δ[1]) ⟶ sharp Δ[1] from ⟨snd _ _, fun _ _ ↦ trivial⟩

/-- Every nondegenerate edge of `Δ¹` is `0 → 1`. -/
theorem eq_edge01_of_not_degenerate (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h : e ∉ Δ[1].degenerate 1) : e = edge01 := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate, stdSimplex.mem_nonDegenerate_iff_strictMono,
    Fin.strictMono_iff_lt_succ] at h
  have h0 : e 0 < e 1 := h 0
  apply stdSimplex.ext
  intro i
  fin_cases i
  · change e 0 = (0 : Fin 2)
    revert h0; generalize e 0 = a; generalize e 1 = b; revert a b; decide
  · change e 1 = (1 : Fin 2)
    revert h0; generalize e 0 = a; generalize e 1 = b; revert a b; decide

/-- `Δ²` with the degenerate edges and the face `0 → 1` marked. -/
def face01Marked : Marked.{u} where
  toSSet := Δ[2]
  marked := Δ[2].degenerate 1 ∪ {(stdSimplex.map (SimplexCategory.δ 2)).app _ edge01}
  degenerate_subset := Set.subset_union_left

/-- There is no map of marked simplicial sets `(Δ¹)♯ ⟶ (Δ¹)♭` over the identity of `Δ¹`: maps
must carry marked edges to marked edges.
Catalogue: ht-def-marked-simplicial-set. -/
theorem not_exists_sharp_to_flat_id :
    ¬ ∃ f : sharp (Δ[1] : SSet.{u}) ⟶ flat Δ[1], f.hom = 𝟙 _ := by
  rintro ⟨f, hf⟩
  have h := f.map_marked edge01 trivial
  rw [hf] at h
  exact edge01_not_degenerate h

/-- Inhabitant of `Hom`: the face `δ² : Δ¹ ⟶ Δ²` is a map of marked simplicial sets
`(Δ¹)♯ ⟶ Δ²` (face `0 → 1` marked): it sends the edge `0 → 1` to the marked face.
Catalogue: ht-def-marked-simplicial-set. -/
example : Hom (sharp (Δ[1] : SSet.{u})) face01Marked where
  hom := stdSimplex.map (SimplexCategory.δ 2)
  map_marked e _ := by
    by_cases h : e ∈ (Δ[1] : SSet.{u}).degenerate 1
    · exact Or.inl (degenerate_app_apply h _)
    · exact Or.inr (congrArg _ (eq_edge01_of_not_degenerate e h))

/-- Inhabitant of `Hom`: the face `δ² : (Δ¹)♭ ⟶ (Δ²)♭` preserves degenerate edges.
Catalogue: ht-def-marked-simplicial-set. -/
example : Hom (flat (Δ[1] : SSet.{u})) (flat Δ[2]) :=
  ⟨stdSimplex.map (SimplexCategory.δ 2), fun _ h ↦ degenerate_app_apply h _⟩

/-- The forgetful functor `sSet⁺ ⥤ sSet` is faithful: marking is a property of a map.
Catalogue: ht-def-marked-simplicial-set. -/
theorem forget_faithful : (forget.{u}).Faithful := ⟨fun h ↦ Hom.ext h⟩

/-- The edge `0 → 1` of `Δ¹` is marked in `(Δ¹)♯` but not in `(Δ¹)♭`.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edge01_sharp_not_flat :
    edge01.{u} ∈ (sharp Δ[1]).marked ∧ edge01.{u} ∉ (flat Δ[1]).marked :=
  ⟨trivial, edge01_not_degenerate⟩

/-- The core of `X♯` is all of `X`.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem mem_core_sharp (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) : x ∈ (sharp X).core.obj (op ⦋n⦌) :=
  fun _ ↦ trivial

/-- The core of `(Δ¹)♭` does not contain the edge `0 → 1`.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edge01_not_mem_core_flat : edge01.{u} ∉ (flat Δ[1]).core.obj (op ⦋1⦌) :=
  fun h ↦ by
    have h₁ := h (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id] at h₁
    exact edge01_not_degenerate h₁

/-- The core has the same vertices as `X`.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem mem_core_of_vertex (X : Marked.{u}) (x : X.toSSet _⦋0⦌) : x ∈ X.core.obj (op ⦋0⦌) :=
  fun f ↦ X.degenerate_subset ⟨0, Nat.zero_lt_one, f, x, rfl⟩

/-- `(−)♯ ⊣ core`: maps `K♯ ⟶ X` are the maps `K ⟶ core X`; naturality in `X` is `coreFunctor.map`.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem sharpFunctor_adj_coreFunctor : Nonempty (sharpFunctor.{u} ⊣ coreFunctor) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv K X :=
        { toFun f := Subcomplex.lift f.hom <| by
            rintro _ _ ⟨x, rfl⟩ g
            exact NatTrans.naturality_apply f.hom g.op x ▸ f.map_marked _ trivial
          invFun g := ⟨g ≫ X.core.ι, fun e _ ↦ by
            have h := (g.app _ e).2 (𝟙 _)
            simp only [op_id, CategoryTheory.Functor.map_id] at h
            exact h⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }⟩

/-- Every map `e ⟶ [1]` in `Δ⁺` sends the edge `0 → 1` to a degenerate edge (maps out of `e`
factor through `[0]`).
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
theorem markedSimplexCategory_from_e
    (f : MarkedSimplexCategory.e.{u} ⟶ MarkedSimplexCategory.mk 1) :
    (Hom.hom f.hom).app _ edge01 ∈ (Δ[1] : SSet.{u}).degenerate 1 :=
  f.hom.map_marked edge01 trivial

/-- The identity of `Δ¹` is a map `[1] ⟶ e` in `Δ⁺`.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
theorem markedSimplexCategory_to_e :
    ∃ f : MarkedSimplexCategory.mk.{u} 1 ⟶ MarkedSimplexCategory.e, Hom.hom f.hom = 𝟙 _ :=
  ⟨⟨⟨𝟙 _, fun _ _ ↦ trivial⟩⟩, rfl⟩

/-- The composite `[1] ⟶ e ⟶ [0]` of the exported maps is `s⁰`.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
theorem toE_comp_fromE :
    (MarkedSimplexCategory.toE.{u} ≫ MarkedSimplexCategory.fromE).hom.hom =
      stdSimplex.map (SimplexCategory.σ 0) :=
  rfl

/-- The presheaf of `X` on `Δ⁺` has the `n`-simplices of `X` at `[n]` (`[n]` represents `(Δⁿ)♭`).
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
theorem toPresheaf_obj_some (X : Marked.{u}) (n : ℕ) :
    Nonempty ((toPresheaf.obj X).obj (op (MarkedSimplexCategory.mk.{u} n)) ≃
      X.toSSet _⦋n⦌) :=
  ⟨{ toFun f := yonedaEquiv (Hom.hom f)
     invFun x := (⟨yonedaEquiv.symm x, fun _ h ↦ X.degenerate_subset (degenerate_app_apply h _)⟩ :
       flat Δ[n] ⟶ X)
     left_inv _ := Hom.ext (yonedaEquiv.symm_apply_apply _)
     right_inv _ := yonedaEquiv.apply_symm_apply _ }⟩

/-- An edge of a product is marked iff both components are.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
theorem prod_marked_edge01 :
    ((edge01, edge01) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌) ∉ (prod (sharp Δ[1]) (flat Δ[1])).marked ∧
      ((edge01, edge01) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌) ∈
        (prod (sharp Δ[1]) (sharp Δ[1])).marked :=
  ⟨fun h ↦ edge01_not_degenerate h.2, ⟨trivial, trivial⟩⟩

/-- The projection is an unmarked edge of `Map((Δ⁰)♭, (Δ¹)♭)` and a marked edge of
`Map((Δ⁰)♭, (Δ¹)♯)`.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
theorem proj_marked_iff :
    projFlat.{u} ∉ (map (flat Δ[0]) (flat Δ[1])).marked ∧
      projSharp.{u} ∈ (map (flat Δ[0]) (sharp Δ[1])).marked :=
  ⟨fun h ↦ edge01_not_degenerate
      (h (stdSimplex.const 0 0 _, edge01) (stdSimplex_zero_degenerate _)),
    fun _ _ ↦ trivial⟩

/-- `Map♯((Δ⁰)♭, (Δ¹)♭)` does not contain the projection, `Map♯((Δ⁰)♭, (Δ¹)♯)` does.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
theorem mapSharp_proj :
    (∀ x : (mapSharp (flat Δ[0]) (flat (Δ[1] : SSet.{u}))) _⦋1⦌, x.1 ≠ projFlat) ∧
      ∃ x : (mapSharp (flat Δ[0]) (sharp (Δ[1] : SSet.{u}))) _⦋1⦌, x.1 = projSharp :=
  ⟨fun x hx ↦ proj_marked_iff.1 (by simpa [hx] using x.2 (𝟙 _)),
    ⟨⟨projSharp, fun _ _ _ ↦ trivial⟩, rfl⟩⟩

/-- `Map((Δ⁰)♭, −)` postcomposes: along `𝟙 : (Δ¹)♭ ⟶ (Δ¹)♯` it sends the unmarked edge `projFlat`
to the marked edge `projSharp`.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
theorem mapFunctor_obj_map_projFlat :
    ((mapFunctor.obj (op (flat Δ[0]))).map
      (⟨𝟙 _, fun _ _ ↦ trivial⟩ : flat (Δ[1] : SSet.{u}) ⟶ sharp Δ[1])).hom.app _ projFlat =
      projSharp :=
  rfl

/-- `Map(−, Y)` precomposes: along `f : X' ⟶ X`, an `n`-simplex `α : X × (Δⁿ)♭ ⟶ Y` goes to
`(f × (Δⁿ)♭) ≫ α`.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
theorem mapFunctor_map_app {X X' Y : Marked.{u}} (f : X' ⟶ X) (n : ℕ)
    (α : (map X Y).toSSet _⦋n⦌) :
    Hom.hom (X := prod X' (flat Δ[n])) (((mapFunctor.map f.op).app Y).hom.app _ α) =
      f.hom ▷ _ ≫ Hom.hom (X := prod X (flat Δ[n])) α :=
  rfl

/-- The two vertices of `(Δ¹)♯` are homotopic as maps from `(Δ⁰)♭`.
Catalogue: ht-def-simplicial-homotopy-in-sset-for-the-preferred-sharp-enrichme. -/
theorem homotopy_vertex : Nonempty (Homotopy (vertex.{u} 0) (vertex 1)) :=
  ⟨{ h := ⟨snd _ _, fun _ _ ↦ trivial⟩
     h₀ := ι₀_snd _
     h₁ := ι₁_snd _ }⟩

/-- A homotopy `X × (Δ¹)♯ ⟶ Y` is a marked edge of `Map(X, Y)`.
Catalogue: ht-def-simplicial-homotopy-in-sset-for-the-preferred-sharp-enrichme. -/
theorem Homotopy.exists_marked_edge {X Y : Marked.{u}} {f g : X ⟶ Y} (H : Homotopy f g) :
    ∃ α : (map X Y).toSSet _⦋1⦌,
      α ∈ (map X Y).marked ∧ Hom.hom (X := prod X (flat Δ[1])) α = H.h.hom :=
  ⟨show prod X (flat Δ[1]) ⟶ Y from ⟨H.h.hom, fun e he ↦ H.h.map_marked e ⟨he.1, trivial⟩⟩,
    fun e he ↦ H.h.map_marked e ⟨he, trivial⟩, rfl⟩

/-- Degenerate case: the constant homotopy from `f` to `f`.
Catalogue: ht-def-simplicial-homotopy-in-sset-for-the-preferred-sharp-enrichme. -/
theorem homotopy_refl {X Y : Marked.{u}} (f : X ⟶ Y) : Nonempty (Homotopy f f) :=
  ⟨{ h := Hom.mk (fst _ _ ≫ f.hom) (fun _ he => f.map_marked _ he.1)
     h₀ := rfl
     h₁ := rfl }⟩

/-- Non-instance: into `(Δ¹)♭` a homotopy from `(Δ⁰)♭` is constant on the vertex (the marked edge
`(s⁰ v, 0 → 1)` of `Δ⁰ × (Δ¹)♯` must go to a degenerate edge), so the two vertices of `(Δ¹)♭` are
not homotopic.
Catalogue: ht-def-simplicial-homotopy-in-sset-for-the-preferred-sharp-enrichme. -/
theorem homotopy_into_flat_const
    (f g : flat (Δ[0] : SSet.{u}) ⟶ flat Δ[1]) (H : Homotopy f g) :
    f.hom.app _ (stdSimplex.obj₀Equiv.symm 0) = g.hom.app _ (stdSimplex.obj₀Equiv.symm 0) := by
  set v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ :=
    ((Δ[0] : SSet.{u}).map (SimplexCategory.σ 0).op v, edge01)
  have hd : H.h.hom.app _ e ∈ (Δ[1] : SSet.{u}).degenerate 1 :=
    H.h.map_marked e ⟨stdSimplex_zero_degenerate _, trivial⟩
  obtain ⟨m, hm, φ, w, hw⟩ := hd
  obtain rfl : m = 0 := by lia
  have face : ∀ (i : Fin 2),
      (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op (H.h.hom.app _ e) =
        H.h.hom.app _ (((Δ[0] : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.δ i).op e) :=
    fun i => (NatTrans.naturality_apply H.h.hom _ e).symm
  have e1 : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.δ 1).op e = ι₀.app _ v :=
    Prod.ext (stdSimplex.ext _ _ (fun _ => Subsingleton.elim (α := Fin 1) _ _))
      (stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))
  have e0 : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).map (SimplexCategory.δ 0).op e = ι₁.app _ v :=
    Prod.ext (stdSimplex.ext _ _ (fun _ => Subsingleton.elim (α := Fin 1) _ _))
      (stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))
  have hf : H.h.hom.app _ (ι₀.app _ v) = f.hom.app _ v := by
    rw [← H.h₀]; rfl
  have hg : H.h.hom.app _ (ι₁.app _ v) = g.hom.app _ v := by
    rw [← H.h₁]; rfl
  have hconst : ∀ y : (Δ[1] : SSet.{u}) _⦋1⦌, y = H.h.hom.app _ e → y 0 = y 1 := by
    rintro y rfl
    rw [← hw]
    exact congrArg (fun j => (w : (Δ[1] : SSet.{u}) _⦋0⦌) j)
      (Subsingleton.elim (α := Fin 1) _ _)
  have k1 : f.hom.app _ v = (Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op (H.h.hom.app _ e) :=
    ((face 1).trans ((congrArg (fun x => H.h.hom.app _ x) e1).trans hf)).symm
  have k0 : g.hom.app _ v = (Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op (H.h.hom.app _ e) :=
    ((face 0).trans ((congrArg (fun x => H.h.hom.app _ x) e0).trans hg)).symm
  have hc : ((Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op (H.h.hom.app _ e)) 0 =
      ((Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op (H.h.hom.app _ e)) 0 :=
    hconst _ rfl
  apply stdSimplex.ext
  intro i
  fin_cases i
  exact (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋0⦌ => y 0) k1).trans
    (hc.trans (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋0⦌ => y 0) k0).symm)

/-- Every edge of `M¹ = (Δ¹)♯` is marked, in particular `0 → 1`.
Catalogue: ht-con-the-cosimplicial-marked-simplicial-sets-m-m-and-the-canonica. -/
theorem sharpSimplex_edge01 : edge01.{u} ∈ (sharpSimplex.obj ⦋1⦌).marked := trivial

/-- `i : M ⟶ M̃` is a pointwise monomorphism.
Catalogue: ht-con-the-cosimplicial-marked-simplicial-sets-m-m-and-the-canonica. -/
theorem sharpSimplexι_mono (n : ℕ) : Mono (sharpSimplexι.{u}.app ⦋n⦌).hom := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨d⟩⟩
  rw [mono_iff_injective]
  intro x y hxy
  exact stdSimplex.ext x y fun k ↦
    ULift.up_injective (congrFun (congrArg Codiscrete.equivFun hxy) k)

/-- `K̃ ≅ Δ̃ⁿ` when `K = Δⁿ`.
Catalogue: ht-con-k-the-weighted-colimit-of-with-weight-a-simplicial-set-k. -/
theorem codiscreteRealization_stdSimplex (n : ℕ) :
    Nonempty (codiscreteRealization Δ[n] ≅ codiscreteSimplex.{u}.obj ⦋n⦌) :=
  ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (colimitOfDiagramTerminal
    (Functor.Elements.isInitialOfRepresentableBy
      ((Functor.RepresentableBy.equivUliftYonedaIso (Δ[n] : SSet.{u}) ⦋n⦌).symm
        (Iso.refl _))).op _)⟩

/-- Degenerate case: for empty `K` the realisation `K̃` is empty.
Catalogue: ht-con-k-the-weighted-colimit-of-with-weight-a-simplicial-set-k. -/
theorem codiscreteRealization_empty (K : SSet.{u}) (hK : ∀ n, IsEmpty (K.obj n))
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((codiscreteRealization K).obj n) := by
  let c : Cocone (CategoryOfElements.πOp K ⋙ codiscreteSimplex) :=
    { pt := K
      ι := { app := fun j => ((hK _).false j.unop.2).elim
             naturality := fun j _ _ => ((hK _).false j.unop.2).elim } }
  exact ⟨fun x => (hK n).false ((colimit.desc _ c).app n x)⟩

/-- `K ↦ K̃` on a map `f : K ⟶ L` sends the summand of a simplex `x` of `K` to that of `f x`.
Catalogue: ht-con-k-the-weighted-colimit-of-with-weight-a-simplicial-set-k. -/
theorem codiscreteRealizationFunctor_map_ι {K L : SSet.{u}} (f : K ⟶ L) (j : K.Elementsᵒᵖ) :
    colimit.ι (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u}) j ≫
        codiscreteRealizationFunctor.map f =
      colimit.ι (CategoryOfElements.πOp L ⋙ codiscreteSimplex) (op ⟨j.unop.1, f.app _ j.unop.2⟩) :=
  colimit.ι_pre (CategoryOfElements.πOp L ⋙ codiscreteSimplex) (CategoryOfElements.map f).op j

/-- Any two vertices of `(Δⁿ)~` are joined by an edge, in either direction.
Catalogue: ht-con-k-the-weighted-colimit-of-with-weight-a-simplicial-set-k. -/
theorem codiscreteRealization_stdSimplex_edge (n : ℕ)
    (x y : (codiscreteRealization (Δ[n] : SSet.{u})) _⦋0⦌) : Nonempty (Edge x y) := by
  obtain ⟨φ⟩ := codiscreteRealization_stdSimplex.{u} n
  exact ⟨((nerve.homEquiv.symm (Codiscrete.iso _ _).hom :
    Edge (φ.hom.app _ x) (φ.hom.app _ y)).map φ.inv).ofEq
      (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) x) φ.hom_inv_id)
      (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) y) φ.hom_inv_id)⟩

/-- Inhabitant of `Hom`: the face `δ² : Δ¹ ⟶ Δ²` as a map of marked simplicial sets
`(Δ¹)♯ ⟶ Δ²` with the face `0 → 1` marked; it carries the non-degenerate marked edge `0 → 1`
to the marked face.
Catalogue: ht-def-marked-simplicial-set. -/
def faceHom_prepWitness : Hom (sharp (Δ[1] : SSet.{u})) face01Marked where
  hom := stdSimplex.map (SimplexCategory.δ 2)
  map_marked e _ := by
    by_cases h : e ∈ (Δ[1] : SSet.{u}).degenerate 1
    · exact Or.inl (degenerate_app_apply h _)
    · exact Or.inr (congrArg _ (eq_edge01_of_not_degenerate e h))

/-- The minimum map `Δ¹ × Δ¹ ⟶ Δ¹`, `(a, b) ↦ min a b`, computed pointwise on simplices. -/
def minMap_prepWitness : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app m := ↾fun (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv p.1).toOrderHom i)
        ((stdSimplex.objEquiv p.2).toOrderHom i),
        fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- The constant map `(Δ¹)♯ ⟶ (Δ¹)♯` at the vertex `0`. -/
noncomputable def constZero_prepWitness : sharp (Δ[1] : SSet.{u}) ⟶ sharp Δ[1] :=
  ⟨const (stdSimplex.obj₀Equiv.symm 0), fun _ _ ↦ trivial⟩

/-- Inhabitant of `Homotopy`: the contraction of `(Δ¹)♯` onto its vertex `0`,
`(a, t) ↦ min a t`, a homotopy from the constant map at `0` to the identity
(Riehl, CHT, Remark 17.4.3).
Catalogue: ht-def-simplicial-homotopy-in-sset-for-the-preferred-sharp-enrichme. -/
noncomputable def contract_prepWitness :
    Homotopy constZero_prepWitness.{u} (𝟙 (sharp Δ[1])) where
  h := ⟨minMap_prepWitness, fun _ _ ↦ trivial⟩
  h₀ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact min_eq_right ((show _ = (0 : Fin 2) from rfl).trans_le (Fin.zero_le _))
  h₁ := by
    ext m x
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact min_eq_left (Fin.le_last (n := 1) _)

/-- The top simplex of `Δ²`, the identity of `[2]`. -/
def top2 : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The adjunction `(−)♯ ⊣ core` for edge markings: a map `K♯ ⟶ X` is a map `K ⟶ core X`, and a
map `K ⟶ core X`, followed by the inclusion, carries every edge of `K` to a marked edge.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def sharpCoreAdjunction : sharpFunctor.{u} ⊣ coreFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv K X :=
        { toFun f := Subcomplex.lift f.hom <| by
            rintro _ _ ⟨x, rfl⟩ g
            exact NatTrans.naturality_apply f.hom g.op x ▸ f.map_marked _ trivial
          invFun g := ⟨g ≫ X.core.ι, fun e _ ↦ by
            have h := (g.app _ e).2 (𝟙 _)
            simp only [op_id, CategoryTheory.Functor.map_id] at h
            exact h⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- The core is determined by the marked edges: in `Δ²` with the face `0 → 1` marked, that face
lies in the core, and the top triangle does not, since its edge `1 → 2` is neither degenerate
nor marked.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem face01Marked_core :
    (stdSimplex.map (SimplexCategory.δ 2)).app _ edge01.{u} ∈ face01Marked.core.obj (op ⦋1⦌) ∧
      top2.{u} ∉ face01Marked.core.obj (op ⦋2⦌) := by
  refine ⟨fun f ↦ ?_, fun h ↦ ?_⟩
  · exact NatTrans.naturality_apply faceHom_prepWitness.hom f.op edge01 ▸
      faceHom_prepWitness.map_marked _ trivial
  · have h₁ := h (SimplexCategory.δ 0)
    have e : face01Marked.toSSet.map (SimplexCategory.δ 0).op top2 =
        stdSimplex.edge 2 1 2 (by decide) :=
      stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    rw [e] at h₁
    rcases h₁ with h₁ | h₁
    · have hn : stdSimplex.edge.{u} 2 1 2 (by decide) ∈ (Δ[2] : SSet.{u}).nonDegenerate 1 := by
        rw [stdSimplex.mem_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
        decide
      exact (mem_nonDegenerate_iff_notMem_degenerate _ _).1 hn h₁
    · have h₀ := congrArg (fun y : (Δ[2] : SSet.{u}) _⦋1⦌ ↦ y 0) h₁
      change (1 : Fin 3) = 0 at h₀
      exact absurd h₀ (by decide)

end SSet.Marked
