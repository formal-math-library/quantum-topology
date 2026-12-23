import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Sanity
import Canon.InfinityCat.OperadAlgebra.Sanity
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.SSet.HornStdSimplex
import Canon.Lemmas.SSet.VertexFullSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

universe u

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {A C D K O Q S : SSet.{u}}

/-- A vertex of `Fun_S(A, C)` names a functor over `S`: its composite with `q` is `f`.
Catalogue: qt-def-algebras-over-an-operad. -/
theorem relativeFunctorSpace.toHom_comp {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The vertices of `Fun_S(A, C)` are exactly the functors over `S`: every `g : A ⟶ C` with
`g ≫ q = f` is the functor of exactly one vertex. -/
theorem relativeFunctorSpace.existsUnique_toHom {f : A ⟶ S} {q : C ⟶ S} (g : A ⟶ C)
    (hg : g ≫ q = f) :
    ∃! v : (relativeFunctorSpace f q) _⦋0⦌, relativeFunctorSpace.toHom v = g := by
  have hc : curry (fst A Δ[0] ≫ g) ≫ (ihom A).map q =
      𝟙 _ ≫ const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
    rw [Category.id_comp, ← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
      Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hg]
  refine ⟨yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ g)) (𝟙 _) hc), ?_, fun w hw => ?_⟩
  · change relativeFunctorSpace.toHom
      (yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ g)) (𝟙 _) hc)) = g
    rw [relativeFunctorSpace.toHom, homOfVertex, ← SSet.yonedaEquiv_comp,
      Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp]
    have h1 : uncurry (yonedaEquiv.symm ((pullback.fst ((ihom A).map q) _).app _ w)) =
        fst A Δ[0] ≫ g := by
      rw [← hw, relativeFunctorSpace.toHom, homOfVertex, ← Category.assoc]
      have : fst A Δ[0] ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 _ := by
        ext : 1
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [this, Category.id_comp]
    rw [← h1, curry_uncurry]

/-- The homotopy `A ⊗ Δ[1] ⟶ C` named by an edge of `Fun_S(A, C)`. -/
def relativeFunctorSpace.toHomotopy {f : A ⟶ S} {q : C ⟶ S}
    (e : (relativeFunctorSpace f q) _⦋1⦌) : A ⊗ Δ[1] ⟶ C :=
  uncurry (yonedaEquiv.symm ((pullback.fst ((ihom A).map q) _).app _ e))

/-- An edge of `Fun_S(A, C)` is a homotopy over `S`: its composite with `q` is `f` at every
time. -/
theorem relativeFunctorSpace.toHomotopy_comp {f : A ⟶ S} {q : C ⟶ S}
    (e : (relativeFunctorSpace f q) _⦋1⦌) :
    relativeFunctorSpace.toHomotopy e ≫ q = fst A Δ[1] ≫ f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm e ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHomotopy, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hc,
    ← comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]

/-- Every homotopy over `S` is the homotopy of exactly one edge: the edges of `Fun_S(A, C)` are
the maps `A ⊗ Δ[1] ⟶ C` over `S`, so the space is neither discrete nor its core. -/
theorem relativeFunctorSpace.existsUnique_toHomotopy {f : A ⟶ S} {q : C ⟶ S}
    (H : A ⊗ Δ[1] ⟶ C) (hH : H ≫ q = fst A Δ[1] ≫ f) :
    ∃! e : (relativeFunctorSpace f q) _⦋1⦌, relativeFunctorSpace.toHomotopy e = H := by
  have hc : curry H ≫ (ihom A).map q = stdSimplex.isTerminalObj₀.from Δ[1] ≫
      const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
    rw [← curry_natural_right, hH, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      ← curry_natural_left, whiskerLeft_fst_assoc]
  refine ⟨yonedaEquiv (pullback.lift (curry H) (stdSimplex.isTerminalObj₀.from Δ[1]) hc), ?_,
    fun w hw => ?_⟩
  · change relativeFunctorSpace.toHomotopy (yonedaEquiv
      (pullback.lift (curry H) (stdSimplex.isTerminalObj₀.from Δ[1]) hc)) = H
    rw [relativeFunctorSpace.toHomotopy, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply,
      pullback.lift_fst, uncurry_curry]
  · apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullback.lift_fst, SSet.yonedaEquiv_symm_comp, ← hw,
      relativeFunctorSpace.toHomotopy, curry_uncurry]

/-- The two ends of the homotopy of an edge are the functors of its two end vertices. -/
theorem relativeFunctorSpace.ι_toHomotopy {f : A ⟶ S} {q : C ⟶ S}
    (e : (relativeFunctorSpace f q) _⦋1⦌) :
    ι₀ ≫ relativeFunctorSpace.toHomotopy e =
        relativeFunctorSpace.toHom ((relativeFunctorSpace f q).δ 1 e) ∧
      ι₁ ≫ relativeFunctorSpace.toHomotopy e =
        relativeFunctorSpace.toHom ((relativeFunctorSpace f q).δ 0 e) := by
  have key : ∀ i : Fin 2, relativeFunctorSpace.toHom ((relativeFunctorSpace f q).δ i e) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ i) ≫
        relativeFunctorSpace.toHomotopy e := by
    intro i
    rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.toHomotopy]
    have h1 : (pullback.fst ((ihom A).map q) _).app _ ((relativeFunctorSpace f q).δ i e) =
        ((ihom A).obj C).δ i ((pullback.fst ((ihom A).map q) _).app _ e) :=
      NatTrans.naturality_apply _ _ _
    rw [h1, ← stdSimplex.δ_comp_yonedaEquiv_symm, uncurry_natural_left, ← Category.assoc]
    congr 1
  have hδ : ∀ i : Fin 2, stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ i =
      const (stdSimplex.obj₀Equiv.{u}.symm (i.succAbove 0)) := by
    intro i
    rw [← comp_const (stdSimplex.isTerminalObj₀.from A), ← SSet.yonedaEquiv_symm_zero]
    congr 1
    rw [Equiv.eq_symm_apply]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  refine ⟨?_, ?_⟩
  · rw [key 1, hδ 1]
    rfl
  · rw [key 0, hδ 0]
    rfl

/-- A vertex lies in the subcomplex of marked-edge-preserving functors exactly when its functor
carries every edge of `IA` into `IC`.
Catalogue: qt-def-algebras-over-an-operad. -/
theorem mem_edgePreservingFunctors_iff {f : A ⟶ S} {q : C ⟶ S} {IA : A _⦋1⦌ → Prop}
    {IC : C _⦋1⦌ → Prop} (v : (relativeFunctorSpace f q) _⦋0⦌) :
    v ∈ (edgePreservingFunctors f q IA IC).obj (op ⦋0⦌) ↔
      ∀ e, IA e → IC ((relativeFunctorSpace.toHom v).app _ e) := by
  constructor
  · intro hv
    simp only [edgePreservingFunctors, Subcomplex.largestWith, Subfunctor.sSup_obj,
      Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    exact hB v hvB
  · intro h
    have hle : Subcomplex.ofSimplex v ≤ edgePreservingFunctors f q IA IC := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simpa using h
    exact hle _ (Subcomplex.mem_ofSimplex_obj v)

/-- A simplex of any dimension lies in the subcomplex exactly when each of its vertices is a
functor that carries every edge of `IA` into `IC`: the simplices of `Map♭_S` are those of the
full subcomplex on the maps of marked simplicial sets. -/
theorem mem_edgePreservingFunctors_simplex_iff {f : A ⟶ S} {q : C ⟶ S} {IA : A _⦋1⦌ → Prop}
    {IC : C _⦋1⦌ → Prop} {n : ℕ} (x : (relativeFunctorSpace f q) _⦋n⦌) :
    x ∈ (edgePreservingFunctors f q IA IC).obj (op ⦋n⦌) ↔
      ∀ (g : ⦋0⦌ ⟶ ⦋n⦌) e, IA e →
        IC ((relativeFunctorSpace.toHom ((relativeFunctorSpace f q).map g.op x)).app _ e) := by
  refine ⟨fun hx g => (mem_edgePreservingFunctors_iff _).1
    ((edgePreservingFunctors f q IA IC).map g.op hx), fun h => ?_⟩
  have hle : Subcomplex.ofSimplex x ≤ edgePreservingFunctors f q IA IC := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    exact h g
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- The universal property of `Map♭_S`: a map `φ` from `K` to the maps over `S` lands in the
subcomplex exactly when, at every vertex of `K`, it gives a map of marked simplicial sets. -/
theorem range_le_edgePreservingFunctors_iff {f : A ⟶ S} {q : C ⟶ S} {IA : A _⦋1⦌ → Prop}
    {IC : C _⦋1⦌ → Prop} (φ : K ⟶ relativeFunctorSpace f q) :
    Subcomplex.range φ ≤ edgePreservingFunctors f q IA IC ↔
      ∀ (k : K _⦋0⦌) e, IA e → IC ((relativeFunctorSpace.toHom (φ.app _ k)).app _ e) := by
  refine ⟨fun h k => (mem_edgePreservingFunctors_iff _).1 (h _ ⟨k, rfl⟩), fun h => ?_⟩
  refine le_sSup fun s hs => ?_
  obtain ⟨k, rfl⟩ := hs
  exact h k

/-- The source's notion is given back over `N(Fin∗)`: the objects of `Alg_O(P)` are the maps over
`N(Fin∗)` that carry each edge with inert image that is coCartesian to an edge of the same kind.
Catalogue: qt-def-algebras-over-an-operad. -/
theorem mem_inertPreservingFunctors_isInertOver_iff (p : O ⟶ finPointedNerve.{u})
    (q : C ⟶ finPointedNerve.{u}) (v : (relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (inertPreservingFunctors p q).obj (op ⦋0⦌) ↔
      relativeFunctorSpace.toHom v ≫ q = p ∧
        ∀ e, FinPointed.inert (p.app _ e).down.hom ∧ IsCocartesianEdge p e →
          FinPointed.inert (q.app _ ((relativeFunctorSpace.toHom v).app _ e)).down.hom ∧
            IsCocartesianEdge q ((relativeFunctorSpace.toHom v).app _ e) := by
  rw [inertPreservingFunctors, mem_edgePreservingFunctors_iff]
  exact ⟨fun h => ⟨relativeFunctorSpace.toHom_comp v, fun e he => h e he⟩, fun h e he => h.2 e he⟩

/-- With no marked source edges every functor over `S` qualifies: the subcomplex is all of
`Fun_S(A, C)`.
Catalogue: qt-def-algebras-over-an-operad. -/
theorem edgePreservingFunctors_of_empty (f : A ⟶ S) (q : C ⟶ S) (IC : C _⦋1⦌ → Prop) :
    edgePreservingFunctors f q (fun _ => False) IC = ⊤ :=
  top_le_iff.1 (le_sSup fun _ _ _ h => h.elim)

/-- Every symmetric monoidal functor is lax: `Fun^⊗(V, D) ⊆ Alg_V(D)` (AFT Remark 1.14).
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem symmetricMonoidalFunctors_le_operadAlgebras (p : O ⟶ finPointedNerve.{u})
    (q : C ⟶ finPointedNerve.{u}) : symmetricMonoidalFunctors p q ≤ operadAlgebras p q :=
  sSup_le_sSup fun B hB s hs e he => by
    have hq : q.app _ ((relativeFunctorSpace.toHom s).app _ e) = p.app _ e := by
      rw [← NatTrans.comp_app_apply, relativeFunctorSpace.toHom_comp]
    exact ⟨by rw [hq]; exact he.1, hB s hs e he.2⟩

/-- `Fun^⊗(V, D)` agrees with `SSet.IsSymmetricMonoidalFunctor` (functors over `N(Fin∗)`
preserving all coCartesian edges).
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem mem_symmetricMonoidalFunctors_iff (p : O ⟶ finPointedNerve.{u})
    (q : C ⟶ finPointedNerve.{u}) (v : (relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (symmetricMonoidalFunctors p q).obj (op ⦋0⦌) ↔
      IsSymmetricMonoidalFunctor p q (relativeFunctorSpace.toHom v) := by
  rw [symmetricMonoidalFunctors, mem_edgePreservingFunctors_iff]
  exact ⟨fun h => ⟨relativeFunctorSpace.toHom_comp v, fun e _ he => h e he⟩,
    fun h e he => h.2 e trivial he⟩

/-- Over `D = N(Fin∗)`, `Alg^nu_{O/D}(C)` agrees with the nonunital algebras of
`Operad.Basic` (`SSet.IsNonunitalAlgebra`: maps `(O^⊗)_nu → C^⊗` over `N(Fin∗)` carrying inert
edges to inert edges).
Catalogue: qt-def-nonunital-o-algebra-objects-for-a-general-operad-o. -/
theorem mem_nonunitalAlgebras_iff (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u})
    (v : (relativeFunctorSpace ((nonunitalSuboperad (p ≫ 𝟙 _)).ι ≫ p) q) _⦋0⦌) :
    v ∈ (nonunitalAlgebras p q (𝟙 _)).obj (op ⦋0⦌) ↔
      IsNonunitalAlgebra (p ≫ 𝟙 _) (q ≫ 𝟙 _) (relativeFunctorSpace.toHom v) := by
  rw [nonunitalAlgebras, mem_edgePreservingFunctors_iff]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rw [← Category.assoc, ← Category.assoc, relativeFunctorSpace.toHom_comp]

/-- The nonunital cut: the functors underlying `Alg^nu_{O/D}(C)` see no nullary operation. Each
edge of their source `(O^⊗)_nu` lies over a surjection of `Fin∗`, hence so does its image in `C^⊗`.
Catalogue: qt-def-nonunital-o-algebra-objects-for-a-general-operad-o. -/
theorem nonunitalAlgebras_source_surjective (f : O ⟶ D) (q : C ⟶ D)
    (pD : D ⟶ finPointedNerve.{u})
    (v : (relativeFunctorSpace ((nonunitalSuboperad (f ≫ pD)).ι ≫ f) q) _⦋0⦌)
    (e : (nonunitalSuboperad (f ≫ pD) : SSet.{u}) _⦋1⦌) :
    FinPointed.surjective
      (pD.app _ (q.app _ ((relativeFunctorSpace.toHom v).app _ e))).down.hom := by
  have hq : q.app _ ((relativeFunctorSpace.toHom v).app _ e) = f.app _ e.1 := by
    rw [← NatTrans.comp_app_apply, relativeFunctorSpace.toHom_comp]; rfl
  have he := e.2
  simp only [nonunitalSuboperad, Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at he
  obtain ⟨_, ⟨B, hB, rfl⟩, heB⟩ := he
  rw [hq]
  exact hB _ heB

/-- An edge of `O^⊗` over the nullary `⟨0⟩ → ⟨1⟩` is not an edge of `(O^⊗)_nu`, so
`Alg^nu_{O/D}(C)` imposes no condition on it.
Catalogue: qt-def-nonunital-o-algebra-objects-for-a-general-operad-o. -/
theorem not_mem_nonunitalSuboperad_of_nullary (f : O ⟶ D) (pD : D ⟶ finPointedNerve.{u})
    (e : O _⦋1⦌) (he : (f ≫ pD).app _ e =
      finStarEdge (FinPointed.ofPartial Fin.elim0 : FinPointed.of 0 ⟶ FinPointed.of 1)) :
    e ∉ (nonunitalSuboperad (f ≫ pD)).obj (op ⦋1⦌) := fun h => by
  simp only [nonunitalSuboperad, Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at h
  obtain ⟨_, ⟨B, hB, rfl⟩, heB⟩ := h
  have hs := hB e heB
  rw [he] at hs
  obtain ⟨x, hx⟩ := hs (some (0 : Fin 1))
  rcases x with _ | x
  · change none = _ at hx; cases hx
  · exact x.elim0

/-- A vertex of the hom-Kan complex of `Cat_∞^⊗` names a symmetric monoidal functor
(`SSet.IsSymmetricMonoidalFunctor` of `Lax`): a functor over `N(Fin∗)` preserving coCartesian edges.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem SymmetricMonoidalQCat.isSymmetricMonoidalFunctor_of_mem_homCore
    (X Y : SymmetricMonoidalQCat.{u})
    (w : (EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.carrier Y.carrier) _⦋0⦌)
    (hw : w ∈ (SymmetricMonoidalQCat.homCore X Y).obj (op ⦋0⦌)) :
    IsSymmetricMonoidalFunctor X.proj Y.proj (vertexMap w.1) := by
  refine ⟨?_, fun e _ he => ?_⟩
  · ext m x
    exact hw.1 m (SimplexCategory.const m.unop ⦋0⦌ 0).op x
  · have h := hw.2 (𝟙 _) e he
    rwa [op_id, Functor.map_id_apply] at h

/-- `δ⁰ : [0] → [1]` (image `{1}`) is inert in `Δ`.
Catalogue: qt-def-a-algebra-objects-via-a-fibration-of-operads. -/
theorem isInert_δ_zero : SimplexCategory.IsInert (SimplexCategory.δ (n := 0) 0) :=
  ⟨1, by simp, by ext i; fin_cases i; rfl⟩

/-- `δ¹ : [1] → [2]` (image `{0, 2}`) is injective but not inert.
Catalogue: qt-def-a-algebra-objects-via-a-fibration-of-operads. -/
theorem not_isInert_δ_one : ¬ SimplexCategory.IsInert (SimplexCategory.δ (n := 1) 1) := by
  rintro ⟨j, h, hj⟩
  have h0 : (0 : ℕ) = 0 + j := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => ((g.toOrderHom 0 : Fin 3) : ℕ)) hj
  have h1 : (2 : ℕ) = 1 + j := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => ((g.toOrderHom 1 : Fin 3) : ℕ)) hj
  omega

/-- Every vertex of the pointwise structure `D` names a diagram `K → C^⊗` lying over the constant
diagram at its image in `O^⊗`.
Catalogue: qt-con-pointwise-o-monoidal-structure-on-a-functor-category. -/
theorem pointwiseFunctorOperad_vertex (p : C ⟶ O) (K : SSet.{u})
    (d : (pointwiseFunctorOperad p K).left _⦋0⦌) :
    ∃ F : K ⟶ C, F ≫ p = const ((pointwiseFunctorOperad p K).hom.app _ d) := by
  let d' : (pullback ((ihom K).map p) (curry (snd K O))) _⦋0⦌ := d
  have hc := congrArg (fun φ => yonedaEquiv.symm d' ≫ φ) (pullback.condition
    (f := (ihom K).map p) (g := curry (snd K O)))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp] at hc
  refine ⟨lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
    uncurry (yonedaEquiv.symm ((pullback.fst ((ihom K).map p) (curry (snd K O))).app _ d')), ?_⟩
  rw [Category.assoc, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hc,
    ← SSet.yonedaEquiv_symm_comp, ← curry_natural_left, uncurry_curry, whiskerLeft_snd,
    lift_snd_assoc, SSet.yonedaEquiv_symm_zero, comp_const]
  rfl

/-- Conversely every diagram `F : K → C^⊗` over a constant diagram at `x` gives a vertex of `D`
over `x`.
Catalogue: qt-con-pointwise-o-monoidal-structure-on-a-functor-category. -/
theorem pointwiseFunctorOperad_exists_vertex (p : C ⟶ O) (K : SSet.{u}) (x : O _⦋0⦌)
    (F : K ⟶ C) (hF : F ≫ p = const x) :
    ∃ d, (pointwiseFunctorOperad p K).hom.app _ d = x := by
  have h : curry (fst K Δ[0] ≫ F) ≫ (ihom K).map p = yonedaEquiv.symm x ≫ curry (snd K O) := by
    rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd, Category.assoc, hF,
      SSet.yonedaEquiv_symm_zero, comp_const, comp_const]
  refine ⟨yonedaEquiv (pullback.lift _ _ h), ?_⟩
  change (pullback.snd ((ihom K).map p) (curry (snd K O))).app _
    (yonedaEquiv (pullback.lift _ _ h)) = x
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- `ρ¹, ρ² : ⟨2⟩ → ⟨1⟩` split `⟨2⟩`.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem isSplitting_proj :
    FinPointed.IsSplitting (FinPointed.proj 2 0) (FinPointed.proj 2 1) := by
  refine ⟨fun j => ?_, fun j => ?_, by decide⟩
  · rw [Fin.fin_one_eq_zero j]
    refine ⟨some 0, by decide, fun y hy => ?_⟩
    revert y hy
    decide
  · rw [Fin.fin_one_eq_zero j]
    refine ⟨some 1, by decide, fun y hy => ?_⟩
    revert y hy
    decide

/-- `id, id : ⟨1⟩ → ⟨1⟩` do not split `⟨1⟩`: the point is kept by both.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem not_isSplitting_id :
    ¬ FinPointed.IsSplitting (𝟙 (FinPointed.of 1)) (𝟙 (FinPointed.of 1)) :=
  fun h => h.2.2 0 rfl

/-- In a splitting `(α, β)` both transformations are split, each a complement to the other.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem IsOperadSplitting.isSplitInert {q : O ⟶ finPointedNerve.{u}} {α β : K ⊗ Δ[1] ⟶ O}
    (h : IsOperadSplitting q α β) : IsSplitInert q α ∧ IsSplitInert q β := by
  refine ⟨⟨β, h⟩, ⟨α, h.1.symm, h.2.2.1, h.2.1, fun k => ?_⟩⟩
  obtain ⟨a, b, c, f, g, hs, hf, hg⟩ := h.2.2.2 k
  exact ⟨a, c, b, g, f, ⟨hs.2.1, hs.1, fun i => (hs.2.2 i).symm⟩, hg, hf⟩

universe v

/-- The universe lift of a strict Segal simplicial set is strict Segal (spines are
computed levelwise); hence `N(Fin∗) = uliftFunctor.obj (nerve FinPointed)` is a quasi-category.
Catalogue: qt-def-symmetric-monoidal-functor. -/
instance isStrictSegal_uliftFunctor_obj (X : SSet.{u}) [IsStrictSegal X] :
    IsStrictSegal ((uliftFunctor : SSet.{u} ⥤ SSet.{max u v}).obj X) where
  segal n := by
    constructor
    · intro a b h
      refine ULift.ext a b ((IsStrictSegal.segal (X := X) n).1 (Truncated.Path.ext ?_ ?_))
      · funext i
        exact congrArg ULift.down (congrArg (fun p => Truncated.Path.vertex p i) h)
      · funext i
        exact congrArg ULift.down (congrArg (fun p => Truncated.Path.arrow p i) h)
    · intro p
      obtain ⟨Δ, hΔ⟩ := (IsStrictSegal.segal (X := X) n).2
        (Truncated.Path₁.mk (fun i => ULift.down (p.vertex i)) (fun i => ULift.down (p.arrow i))
          (fun i => congrArg ULift.down (p.arrow_src i))
          (fun i => congrArg ULift.down (p.arrow_tgt i)))
      refine ⟨ULift.up Δ, Truncated.Path.ext ?_ ?_⟩
      · funext i
        exact ULift.ext _ _ (congrArg (fun q => Truncated.Path.vertex q i) hΔ)
      · funext i
        exact ULift.ext _ _ (congrArg (fun q => Truncated.Path.arrow q i) hΔ)

namespace SymmetricMonoidalQCat

/-- Every edge is `𝟙`-coCartesian (as `SymmetricMonoidalBasicSanity.isCocartesianEdge_id`,
restated so that this file needs no further import).
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- `𝟙 : N(Fin∗) ⟶ N(Fin∗)` is a symmetric monoidal ∞-category, the commutative ∞-operad
`Comm^⊗` (HA Example 2.1.1.18; the proof of `SymmetricMonoidalBasicSanity.isSymmetricMonoidal_id`).
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem isSymmetricMonoidal_id :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{u}) := by
  refine ⟨⟨MorphismProperty.id_mem _ _,
    fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

/-- `N(Fin∗)` is strict Segal (the lift of the nerve of `Fin∗`), hence a quasi-category.
Catalogue: qt-def-symmetric-monoidal-functor. -/
instance isStrictSegal_finPointedNerve : IsStrictSegal finPointedNerve.{u} :=
  isStrictSegal_uliftFunctor_obj (nerve FinPointed)

/-- `N(Fin∗)` as an object of `QCat`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def commQCat : QCat.{u} := ⟨finPointedNerve.{u}, inferInstance⟩

/-- The commutative ∞-operad `Comm^⊗ = N(Fin∗)` over itself as an object of `Cat_∞^⊗`: the unit
(terminal) symmetric monoidal ∞-category. DEGENERATE: `proj = 𝟙`, so every fibre is a point and
the underlying ∞-category is `Δ⁰` (`comm_fibre_subsingleton`); HA Example 2.1.1.18.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def comm : SymmetricMonoidalQCat.{u} := ⟨commQCat, 𝟙 _, isSymmetricMonoidal_id⟩

/-- The structure map of `comm` is the identity of `N(Fin∗)`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem comm_proj : comm.{u}.proj = 𝟙 finPointedNerve.{u} := rfl

/-- `comm` is degenerate: two vertices of its `C^⊗` over the same object of `Fin∗` coincide
(every fibre is a point).
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem comm_fibre_subsingleton (x y : finPointedNerve.{u} _⦋0⦌)
    (h : comm.{u}.proj.app _ x = comm.{u}.proj.app _ y) : x = y := h

end SymmetricMonoidalQCat

namespace SymmetricMonoidalQCat.OrNerve

/-- The Γ-set `⟨n⟩ ↦ Set (Fin n)` of the commutative monoid `({⊥, ⊤}, ∨)`; a based map acts
by image.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def orGamma : FinPointed ⥤ Type where
  obj n := Set (Fin n)
  map f := TypeCat.ofHom fun S => {j | ∃ i ∈ S, f.hom.toFun (some i) = some j}
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    ext j
    change (∃ i ∈ S, some i = some j) ↔ j ∈ S
    simp only [Option.some.injEq, exists_eq_right]
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun S => ?_
    ext k
    change (∃ i ∈ S, g.hom.toFun (f.hom.toFun (some i)) = some k) ↔
      ∃ j, (∃ i ∈ S, f.hom.toFun (some i) = some j) ∧ g.hom.toFun (some j) = some k
    constructor
    · rintro ⟨i, hi, h⟩
      rcases hf : f.hom.toFun (some i) with _ | j
      · rw [hf] at h
        exact absurd (g.hom.map_point.symm.trans h)
          (by simp only [reduceCtorEq, not_false_eq_true])
      · exact ⟨j, ⟨i, hi, hf⟩, by rwa [hf] at h⟩
    · rintro ⟨j, ⟨i, hi, hij⟩, hjk⟩
      exact ⟨i, hi, by rw [hij]; exact hjk⟩

/-- The action of `orGamma` on a based map.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem orGamma_map_apply {X Y : FinPointed} (f : X ⟶ Y) (S : Set (Fin X)) :
    (orGamma.map f S : Set (Fin Y)) = {j | ∃ i ∈ S, f.hom.toFun (some i) = some j} := rfl

/-- The category of elements `∫ orGamma`, over `Fin∗`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
abbrev OrE : Type := orGamma.Elements

/-- The `val` of an `eqToHom` of elements.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem eqToHom_val {e e' : OrE} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

/-- Cancelling `eqToHom`s around a morphism.
Catalogue: qt-def-symmetric-monoidal-functor. -/
private theorem eqToHom_cancel {C : Type*} [Category C] {a b c d : C} (x : b ⟶ c) (p : a = b)
    (q : c = d) (r : d = c) (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r =
      eqToHom p' ≫ x := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Two morphisms of elements from one source over one map have one target.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem tgt_eq {e t t' : OrE} (g : e ⟶ t) (g' : e ⟶ t') (h : t.1 = t'.1)
    (hg : g.1 ≫ eqToHom h = g'.1) : t = t' := by
  obtain ⟨c, x⟩ := t
  obtain ⟨c', x'⟩ := t'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hg
  have h1 := g.2
  have h2 := g'.2
  rw [hg] at h1
  exact Functor.Elements.ext _ _ rfl (by
    simpa only [eqToHom_refl, CategoryTheory.Functor.map_id, id_apply] using h1.symm.trans h2)

/-- A simplex of `N(∫ orGamma)` is fixed by its image in `N(Fin∗)` and its first vertex.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem simplex_eq {m : ℕ} (L L' : ComposableArrows OrE m)
    (hπ : L ⋙ CategoryOfElements.π orGamma = L' ⋙ CategoryOfElements.π orGamma)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    tgt_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map, CategoryOfElements.π_map] at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val]
        exact eqToHom_cancel _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j f =>
    (CategoryOfElements.π orGamma).map_injective ?_
  have := Functor.congr_hom hπ f
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex `G` of `N(Fin∗)` to `N(∫ orGamma)` from `S` over its first
vertex.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def liftCA {m : ℕ} (G : ComposableArrows FinPointed m) (S : orGamma.obj (G.obj 0)) :
    ComposableArrows OrE m where
  obj i := ⟨G.obj i, orGamma.map (G.map (homOfLE (Fin.zero_le i))) S⟩
  map {i j} f := ⟨G.map f, by
    change orGamma.map (G.map f) (orGamma.map (G.map (homOfLE (Fin.zero_le i))) S) = _
    rw [← Functor.map_comp_apply, ← G.map_comp]
    rfl⟩
  map_id i := Subtype.ext (G.map_id i)
  map_comp f g := Subtype.ext (G.map_comp f g)

/-- `liftCA G S` lies over `G`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem liftCA_π {m : ℕ} (G : ComposableArrows FinPointed m) (S : orGamma.obj (G.obj 0)) :
    liftCA G S ⋙ CategoryOfElements.π orGamma = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    simp only [Functor.comp_obj, Functor.comp_map, CategoryOfElements.π_map]; rfl)

/-- `liftCA G S` starts at `(G 0, S)`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem liftCA_obj_zero {m : ℕ} (G : ComposableArrows FinPointed m) (S : orGamma.obj (G.obj 0)) :
    (liftCA G S).obj 0 = ⟨G.obj 0, S⟩ := by
  change (⟨G.obj 0, orGamma.map (G.map (𝟙 _)) S⟩ : OrE) = _
  rw [G.map_id, Functor.map_id_apply]

/-- Maps into `N(∫ orGamma)` that agree over `N(Fin∗)` and on vertices are equal.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem hom_ext_of_vertices {A : SSet.{0}} {f g : A ⟶ nerve OrE}
    (hπ : f ≫ nerveMap (CategoryOfElements.π orGamma) =
      g ≫ nerveMap (CategoryOfElements.π orGamma))
    (hv : ∀ v : A _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  apply SSet.hom_ext
  intro n
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  induction n using Opposite.rec with | op n => ?_
  apply simplex_eq
  · exact congrArg (fun φ => φ.app (op n) a) hπ
  · have h := hv (A.map (SimplexCategory.const ⦋0⦌ n 0).op a)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
    exact congrArg (fun L : ComposableArrows OrE 0 => L.obj 0) h

/-- Agreement at the source of an edge spreads to its target.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem agree_tgt {A : SSet.{0}} {f g : A ⟶ nerve OrE}
    (hπ : f ≫ nerveMap (CategoryOfElements.π orGamma) =
      g ≫ nerveMap (CategoryOfElements.π orGamma))
    (e : A _⦋1⦌) (h : f.app _ (A.δ 1 e) = g.app _ (A.δ 1 e)) :
    f.app _ (A.δ 0 e) = g.app _ (A.δ 0 e) := by
  have he : f.app _ e = g.app _ e := by
    apply simplex_eq
    · exact congrArg (fun φ => φ.app (op ⦋1⦌) e) hπ
    · change f.app _ (A.map (SimplexCategory.δ 1).op e) =
        g.app _ (A.map (SimplexCategory.δ 1).op e) at h
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
      exact congrArg (fun L : ComposableArrows OrE 0 => L.obj 0) h
  change f.app _ (A.map (SimplexCategory.δ 0).op e) = g.app _ (A.map (SimplexCategory.δ 0).op e)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he]

/-- `N(Fin∗)` into its universe lift.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def upN : nerve FinPointed ⟶ finPointedNerve.{0} where
  app _ := TypeCat.ofHom ULift.up
  naturality _ _ _ := rfl

/-- The structure map `N(∫ orGamma) ⟶ N(Fin∗)`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def orProj : nerve OrE ⟶ finPointedNerve.{0} :=
  nerveMap (CategoryOfElements.π orGamma) ≫ upN

/-- `upN` is a monomorphism.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem upN_cancel {X : SSet.{0}} {f g : X ⟶ nerve FinPointed} (h : f ≫ upN = g ≫ upN) :
    f = g := by
  apply SSet.hom_ext
  intro n
  exact ConcreteCategory.hom_ext _ _ fun a =>
    congrArg ULift.down (congrArg (fun φ => φ.app n a) h)

/-- Maps from a subcomplex of `Δ[m]` into `N(∫ orGamma)`, agreeing over `N(Fin∗)` and at
one vertex from which every vertex is reached by a path of at most two edges, are equal.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem hom_ext_of_anchor {m : ℕ} {A : (Δ[m] : SSet.{0}).Subcomplex}
    {f g : (A : SSet.{0}) ⟶ nerve OrE} (hπ : f ≫ orProj = g ≫ orProj)
    (v₀ : (A : SSet.{0}) _⦋0⦌) (h₀ : f.app _ v₀ = g.app _ v₀)
    (reach : ∀ v : (A : SSet.{0}) _⦋0⦌, ∃ e e' : (A : SSet.{0}) _⦋1⦌,
      e.1 0 = v₀.1 0 ∧ e.1 1 = e'.1 0 ∧ e'.1 1 = v.1 0) : f = g := by
  have hπ' : f ≫ nerveMap (CategoryOfElements.π orGamma) =
      g ≫ nerveMap (CategoryOfElements.π orGamma) := by
    apply upN_cancel
    simpa only [orProj, Category.assoc] using hπ
  refine hom_ext_of_vertices hπ' fun v => ?_
  obtain ⟨e, e', h1, h2, h3⟩ := reach v
  have hs : (A : SSet.{0}).δ 1 e = v₀ :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exact h1)
  have hm : (A : SSet.{0}).δ 0 e = (A : SSet.{0}).δ 1 e' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exact h2)
  have ht : (A : SSet.{0}).δ 0 e' = v :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exact h3)
  rw [← ht]
  refine agree_tgt hπ' e' ?_
  rw [← hm]
  refine agree_tgt hπ' e ?_
  rw [hs]
  exact h₀

/-- The vertex `k` of a simplex of `N(Fin∗)` named by `τ : Δ[m] ⟶ N(Fin∗)`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
private theorem base_vertex {m : ℕ} (τ : Δ[m] ⟶ finPointedNerve.{0}) (x : Δ[m] _⦋0⦌) :
    (τ.app _ x).down.obj 0 = (yonedaEquiv τ).down.obj (x 0) := by
  have hx : x = Δ[m].map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (x 0)).op (yonedaEquiv (𝟙 Δ[m])) :=
    DFunLike.ext _ _ fun i => by fin_cases i; rfl
  rw [hx, NatTrans.naturality_apply]
  rfl

/-- A map from a subcomplex of `Δ[m]` into `N(∫ orGamma)` over `τ`, anchored at a vertex
over the vertex `0` from which every vertex is reached, extends over `τ`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem exists_fill {m : ℕ} {A : (Δ[m] : SSet.{0}).Subcomplex}
    (σ : (A : SSet.{0}) ⟶ nerve OrE) (τ : Δ[m] ⟶ finPointedNerve.{0})
    (hsq : σ ≫ orProj = A.ι ≫ τ) (v₀ : (A : SSet.{0}) _⦋0⦌) (hv₀ : v₀.1 0 = 0)
    (reach : ∀ v : (A : SSet.{0}) _⦋0⦌, ∃ e e' : (A : SSet.{0}) _⦋1⦌,
      e.1 0 = v₀.1 0 ∧ e.1 1 = e'.1 0 ∧ e'.1 1 = v.1 0) :
    ∃ Φ : Δ[m] ⟶ nerve OrE, A.ι ≫ Φ = σ ∧ Φ ≫ orProj = τ := by
  let G : ComposableArrows FinPointed m := (yonedaEquiv τ).down
  obtain ⟨⟨a, S⟩, hS⟩ := ComposableArrows.mk₀_surjective (σ.app _ v₀)
  have ha : a = G.obj 0 := by
    have h := congrArg (fun φ => (φ.app _ v₀).down.obj 0) hsq
    simp only [orProj] at h
    change ((σ.app _ v₀).obj 0).1 = (τ.app _ v₀.1).down.obj 0 at h
    rw [hS, base_vertex, hv₀] at h
    exact h
  subst ha
  let Φ : Δ[m] ⟶ nerve OrE := yonedaEquiv.symm (liftCA G S)
  have hΦ : Φ ≫ orProj = τ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have h1 : SSet.yonedaEquiv Φ = (liftCA G S : (nerve OrE) _⦋m⦌) :=
      Equiv.apply_symm_apply _ _
    rw [h1]
    exact congrArg ULift.up (liftCA_π G S)
  refine ⟨Φ, ?_, hΦ⟩
  refine hom_ext_of_anchor (by rw [Category.assoc, hΦ, hsq]) v₀ ?_ reach
  rw [hS]
  refine ComposableArrows.ext₀ ?_
  change (liftCA G S).obj (v₀.1 0) = _
  exact (congrArg (fun k => (liftCA G S).obj k) hv₀).trans (liftCA_obj_zero G S)

/-- Three vertices with a repetition span at most `n + 2` (in fact two).
Catalogue: qt-def-symmetric-monoidal-functor. -/
private theorem card_le_of_rep {n : ℕ} {a b c : Fin (n + 3)} (h : a = b ∨ b = c ∨ a = c) :
    Finset.card {a, b, c} ≤ n + 2 := by
  rcases h with rfl | rfl | rfl
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega)
  · rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)]
    exact Finset.card_le_two.trans (by omega)
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
    exact Finset.card_le_two.trans (by omega)

/-- Every edge of `N(∫ orGamma)` is `orProj`-coCartesian.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem isCocartesianEdge_orProj (e : (nerve OrE) _⦋1⦌) : IsCocartesianEdge orProj e := by
  intro n σ τ _ sq
  have hmem : ∀ k : Fin (n + 3), stdSimplex.obj₀Equiv.symm k ∈
      (Λ[n + 2, (0 : Fin (n + 3))] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    intro k
    rw [horn_obj_zero]
    trivial
  obtain ⟨Φ, h1, h2⟩ := exists_fill σ τ sq.w ⟨_, hmem 0⟩ rfl fun v =>
    ⟨horn.edge (n + 2) 0 0 0 le_rfl (card_le_of_rep (Or.inl rfl)),
      horn.edge (n + 2) 0 0 (v.1 0) (Fin.zero_le _) (card_le_of_rep (Or.inl rfl)), rfl, rfl, rfl⟩
  exact ⟨⟨{ l := Φ, fac_left := h1, fac_right := h2 }⟩⟩

/-- `orProj` is an inner fibration.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem innerFibrations_orProj : innerFibrations orProj := by
  intro X Y i hi
  obtain @⟨n, i, h0, hn⟩ := hi
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := exists_fill σ τ sq.w ⟨stdSimplex.obj₀Equiv.symm 0, by
      rw [horn_obj_zero]; trivial⟩ rfl fun v => by
    by_cases hk : v.1 0 < i
    · by_cases hk0 : v.1 0 = 0
      · refine ⟨horn.edge (n + 2) i 0 0 le_rfl (card_le_of_rep (Or.inr (Or.inl rfl))),
          horn.edge (n + 2) i 0 0 le_rfl (card_le_of_rep (Or.inr (Or.inl rfl))), rfl, rfl, ?_⟩
        exact hk0.symm
      · refine ⟨horn.edge (n + 2) i 0 0 le_rfl (card_le_of_rep (Or.inr (Or.inl rfl))),
          horn.edge (n + 2) i 0 (v.1 0) (Fin.zero_le _) (Finset.card_le_three.trans ?_),
          rfl, rfl, rfl⟩
        have h1 : (v.1 0 : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        have h2 : (v.1 0 : ℕ) < i := hk
        have h3 : (i : ℕ) < n + 2 := hn
        omega
    · exact ⟨horn.edge (n + 2) i 0 i (Fin.zero_le _) (card_le_of_rep (Or.inr (Or.inr rfl))),
        horn.edge (n + 2) i i (v.1 0) (not_lt.1 hk) (card_le_of_rep (Or.inl rfl)), rfl, rfl, rfl⟩
  exact ⟨⟨{ l := Φ, fac_left := h1, fac_right := h2 }⟩⟩

/-- Every edge of `N(Fin∗)` out of `orProj(x)` lifts to a coCartesian edge out of `x`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem orProj_lift (x : (nerve OrE) _⦋0⦌) (g : finPointedNerve.{0} _⦋1⦌)
    (h : finPointedNerve.δ 1 g = orProj.app _ x) :
    ∃ e : (nerve OrE) _⦋1⦌, (nerve OrE).δ 1 e = x ∧ orProj.app _ e = g ∧
      IsCocartesianEdge orProj e := by
  obtain ⟨⟨a, S⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  let G : ComposableArrows FinPointed 1 := g.down
  have ha : a = G.obj 0 :=
    (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) h).symm
  subst ha
  exact ⟨liftCA G S, ComposableArrows.ext₀ (liftCA_obj_zero G S),
    congrArg ULift.up (liftCA_π G S), isCocartesianEdge_orProj _⟩

/-- The Segal map of `orGamma` is injective: a subset of `Fin n` is fixed by its images
under the `ρⁱ`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem segal_inj {n : ℕ} {A B : Set (Fin n)}
    (h : ∀ i, orGamma.map (FinPointed.proj n i) A = orGamma.map (FinPointed.proj n i) B) :
    A = B := by
  have hp : ∀ (i k : Fin n), (FinPointed.proj n i).hom.toFun (some k) =
      if k = i then some 0 else none := fun _ _ => rfl
  ext i
  have hi := Set.ext_iff.1 (h i) 0
  simp only [orGamma_map_apply, Set.mem_ofPred_eq, hp] at hi
  constructor
  · intro ha
    obtain ⟨k, hk, hki⟩ := hi.1 ⟨i, ha, by simp only [↓reduceIte, Fin.isValue]⟩
    by_cases hk' : k = i
    · exact hk' ▸ hk
    · simp only [hk', ↓reduceIte, Fin.isValue, reduceCtorEq] at hki
  · intro hb
    obtain ⟨k, hk, hki⟩ := hi.2 ⟨i, hb, by simp only [↓reduceIte, Fin.isValue]⟩
    by_cases hk' : k = i
    · exact hk' ▸ hk
    · simp only [hk', ↓reduceIte, Fin.isValue, reduceCtorEq] at hki

/-- An object `(c, S)` of `∫ orGamma`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def mkE (c : FinPointed) (S : orGamma.obj c) : OrE := ⟨c, S⟩

/-- The `ρⁱ : (S₁, …, Sₙ) ⟶ Sᵢ` of `∫ orGamma`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def projHom {n : ℕ} (T : Fin n → Set (Fin 1)) (i : Fin n) :
    mkE (FinPointed.of n) {k | (0 : Fin 1) ∈ T k} ⟶ mkE (FinPointed.of 1) (T i) :=
  ⟨FinPointed.proj n i, by
    have hp : ∀ k : Fin n, (FinPointed.proj n i).hom.toFun (some k) =
        if k = i then some 0 else none := fun _ => rfl
    change orGamma.map (FinPointed.proj n i) {k | (0 : Fin 1) ∈ T k} = T i
    refine Set.ext fun j => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [orGamma_map_apply, Set.mem_ofPred_eq, hp]
    constructor
    · rintro ⟨k, hk, hki⟩
      by_cases hk' : k = i
      · exact hk' ▸ hk
      · simp only [hk', ↓reduceIte, Fin.isValue, reduceCtorEq] at hki
    · intro h
      exact ⟨i, h, by simp only [↓reduceIte, Fin.isValue]⟩⟩

/-- The Segal condition: objects `c₁, …, cₙ` over `⟨1⟩` are the targets of coCartesian
lifts of the `ρⁱ` out of one object over `⟨n⟩`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem orProj_segal (n : ℕ) (c : Fin n → (nerve OrE) _⦋0⦌)
    (hc : ∀ i, orProj.app _ (c i) = finStarVertex 1) :
    ∃ (x : (nerve OrE) _⦋0⦌) (e : Fin n → (nerve OrE) _⦋1⦌),
      orProj.app _ x = finStarVertex n ∧ ∀ i, (nerve OrE).δ 1 (e i) = x ∧
        (nerve OrE).δ 0 (e i) = c i ∧ orProj.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
          IsCocartesianEdge orProj (e i) := by
  have key : ∀ i, ∃ T : Set (Fin 1),
      c i = ComposableArrows.mk₀ (mkE (FinPointed.of 1) T) := by
    intro i
    obtain ⟨⟨a, T⟩, hT⟩ := ComposableArrows.mk₀_surjective (c i)
    have h := hc i
    rw [hT] at h
    have ha : a = FinPointed.of 1 :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) h
    subst ha
    exact ⟨T, hT⟩
  choose T hT using key
  obtain rfl : c = _ := funext hT
  refine ⟨ComposableArrows.mk₀ (mkE (FinPointed.of n) {k | (0 : Fin 1) ∈ T k}),
    fun i => ComposableArrows.mk₁ (projHom T i), rfl, fun i =>
      ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl, ?_, isCocartesianEdge_orProj _⟩⟩
  exact congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by
    simp only [Fin.isValue, ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map]; rfl))

/-- The edge `mk₁ g` of `N(∫ orGamma)` lies over `mk₁ g.1`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem mk₁_π {u v : OrE} (g : u ⟶ v) :
    ComposableArrows.mk₁ g ⋙ CategoryOfElements.π orGamma = ComposableArrows.mk₁ g.1 :=
  ComposableArrows.ext₁ rfl rfl (by
    simp only [Nat.reduceAdd, Functor.comp_obj, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Functor.comp_map, homOfLE_leOfHom, ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map]
    rfl)

/-- The target of an edge of `N(∫ orGamma)` from `(c, Y)` over `f` is `(d, f Y)`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem edge_tgt (L : ComposableArrows OrE 1) {c d : FinPointed} (Y : orGamma.obj c)
    (f : c ⟶ d) (h0 : L.obj 0 = mkE c Y)
    (hπ : L ⋙ CategoryOfElements.π orGamma = ComposableArrows.mk₁ f) :
    L.obj 1 = mkE d (orGamma.map f Y) := by
  let g : mkE c Y ⟶ mkE d (orGamma.map f Y) := ⟨f, rfl⟩
  have h := simplex_eq L (ComposableArrows.mk₁ g) (hπ.trans (mk₁_π g).symm) h0
  exact congrArg (fun L : ComposableArrows OrE 1 => L.obj 1) h

/-- An object over `⟨n⟩` is fixed by the targets of its edges over the `ρⁱ`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem segal_elem (t : OrE) {n : ℕ} (X : Set (Fin n)) (ht : t.1 = FinPointed.of n)
    (h : ∀ i : Fin n, ∃ L : ComposableArrows OrE 1, L.obj 0 = t ∧
      L.obj 1 = mkE (FinPointed.of 1) (orGamma.map (FinPointed.proj n i) X) ∧
      L ⋙ CategoryOfElements.π orGamma = ComposableArrows.mk₁ (FinPointed.proj n i)) :
    t = mkE (FinPointed.of n) X := by
  obtain ⟨c, T⟩ := t
  change c = FinPointed.of n at ht
  subst ht
  have hT : T = X := by
    apply segal_inj
    intro i
    obtain ⟨L, hL0, hL1, hLπ⟩ := h i
    have h2 := (edge_tgt L T (FinPointed.proj c i) hL0 hLπ).symm.trans hL1
    exact eq_of_heq (Sigma.mk.inj_iff.1 h2).2
  rw [hT]
  rfl

/-- The source of the edge `a → b` of `Δ[m]`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
private theorem δ_one_edge {m : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b) :
    Δ[m].δ 1 (stdSimplex.edge m a b hab) = stdSimplex.obj₀Equiv.symm a :=
  DFunLike.ext _ _ fun i => by fin_cases i; rfl

/-- The target of the edge `a → b` of `Δ[m]`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
private theorem δ_zero_edge {m : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b) :
    Δ[m].δ 0 (stdSimplex.edge m a b hab) = stdSimplex.obj₀Equiv.symm b :=
  DFunLike.ext _ _ fun i => by fin_cases i; rfl

/-- The vertex `j` of the map `Δ[m] ⟶ N(∫ orGamma)` named by a simplex `L`.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem yonedaEquiv_symm_vertex {m : ℕ} (L : ComposableArrows OrE m) (j : Fin (m + 1)) :
    (SSet.yonedaEquiv.symm L : Δ[m] ⟶ nerve OrE).app _ (stdSimplex.obj₀Equiv.symm j) =
      ComposableArrows.mk₀ (L.obj j) :=
  ComposableArrows.ext₀ rfl

/-- Maps `Δ[m] ⟶ N(∫ orGamma)` agreeing over `N(Fin∗)` and at the vertex `0` are equal.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem simplex_hom_ext {m : ℕ} {f g : Δ[m] ⟶ nerve OrE} (hπ : f ≫ orProj = g ≫ orProj)
    (h0 : f.app _ (stdSimplex.obj₀Equiv.symm 0) = g.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    f = g := by
  have hπ' : f ≫ nerveMap (CategoryOfElements.π orGamma) =
      g ≫ nerveMap (CategoryOfElements.π orGamma) := by
    apply upN_cancel
    simpa only [orProj, Category.assoc] using hπ
  refine hom_ext_of_vertices hπ' fun v => ?_
  have hv : v = stdSimplex.obj₀Equiv.symm (v 0) := (stdSimplex.obj₀Equiv.symm_apply_apply v).symm
  have h := agree_tgt hπ' (stdSimplex.edge m 0 (v 0) (Fin.zero_le _)) (by rw [δ_one_edge]; exact h0)
  rwa [δ_zero_edge, ← hv] at h

/-- The coCartesian lifts `x ⟶ xᵢ` of the `ρⁱ` form an `orProj`-limit cone.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem orProj_relLim (n : ℕ) (x : (nerve OrE) _⦋0⦌) (e : Fin n → (nerve OrE) _⦋1⦌)
    (hx : orProj.app _ x = finStarVertex n)
    (he : ∀ i, (nerve OrE).δ 1 (e i) = x ∧
      orProj.app _ (e i) = finStarEdge (FinPointed.proj n i)) :
    IsDiscreteRelativeLimit orProj x e := by
  intro k ω₀ σ τ₀ τ hxω hleg hcomp h1 h2 h3
  obtain ⟨⟨b, X⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hb : FinPointed.of n = b :=
    (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx).symm
  subst hb
  have hmemB : ∀ j : Fin (k + 2), stdSimplex.obj₀Equiv.symm j ∈
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun j => by
    rw [boundary_obj_eq_univ 0 (k + 1)]
    trivial
  have hmemH : ∀ j : Fin (k + 3), stdSimplex.obj₀Equiv.symm j ∈
      (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun j => by
    rw [horn_obj_zero]
    trivial
  let b₀ : (∂Δ[k + 1] : SSet.{0}) _⦋0⦌ := ⟨_, hmemB 0⟩
  let G₀ : ComposableArrows FinPointed (k + 1) := (SSet.yonedaEquiv τ₀).down
  obtain ⟨⟨a, S⟩, hS⟩ := ComposableArrows.mk₀_surjective (ω₀.app _ b₀)
  have ha : a = G₀.obj 0 := by
    have h := congrArg (fun φ => (φ.app _ b₀).down.obj 0) h1
    change (τ₀.app _ b₀.1).down.obj 0 = ((ω₀.app _ b₀).obj 0).1 at h
    rw [hS, base_vertex] at h
    exact h.symm
  subst ha
  let ω : Δ[k + 1] ⟶ nerve OrE := SSet.yonedaEquiv.symm (liftCA G₀ S)
  have hωp : ω ≫ orProj = τ₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have h1' : SSet.yonedaEquiv ω = (liftCA G₀ S : (nerve OrE) _⦋k + 1⦌) :=
      Equiv.apply_symm_apply _ _
    rw [h1']
    exact congrArg ULift.up (liftCA_π G₀ S)
  have hω0 : ω.app _ b₀.1 = ω₀.app _ b₀ := by
    rw [hS, yonedaEquiv_symm_vertex, liftCA_obj_zero]
  have hπB : (∂Δ[k + 1].ι ≫ ω) ≫ nerveMap (CategoryOfElements.π orGamma) =
      ω₀ ≫ nerveMap (CategoryOfElements.π orGamma) := by
    apply upN_cancel
    simp only [Category.assoc]
    change ∂Δ[k + 1].ι ≫ ω ≫ orProj = ω₀ ≫ orProj
    rw [hωp, h1]
  let v₀ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) _⦋0⦌ := ⟨_, hmemH 0⟩
  have fill : ∀ i, ∃ σ' : Δ[k + 2] ⟶ nerve OrE, σ' ≫ orProj = τ i ∧
      stdSimplex.δ (Fin.last (k + 2)) ≫ σ' = ω ∧
      σ'.app _ v₀.1 = (σ i).app _ v₀ := by
    intro i
    let Gi : ComposableArrows FinPointed (k + 2) := (SSet.yonedaEquiv (τ i)).down
    obtain ⟨⟨a', S'⟩, hS'⟩ := ComposableArrows.mk₀_surjective ((σ i).app _ v₀)
    have ha' : a' = Gi.obj 0 := by
      have h := congrArg (fun φ => (φ.app _ v₀).down.obj 0) (h2 i)
      change (τ i |>.app _ v₀.1).down.obj 0 = (((σ i).app _ v₀).obj 0).1 at h
      rw [hS', base_vertex] at h
      exact h.symm
    subst ha'
    let σ' : Δ[k + 2] ⟶ nerve OrE := SSet.yonedaEquiv.symm (liftCA Gi S')
    have hσp : σ' ≫ orProj = τ i := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      have h1' : SSet.yonedaEquiv σ' = (liftCA Gi S' : (nerve OrE) _⦋k + 2⦌) :=
        Equiv.apply_symm_apply _ _
      rw [h1']
      exact congrArg ULift.up (liftCA_π Gi S')
    have hσ0 : σ'.app _ v₀.1 = (σ i).app _ v₀ := by
      rw [hS', yonedaEquiv_symm_vertex, liftCA_obj_zero]
    refine ⟨σ', hσp, ?_, hσ0⟩
    refine simplex_hom_ext (by rw [Category.assoc, hσp, h3, hωp]) ?_
    have hc := hcomp i _ b₀ v₀ (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
    have hδ : (stdSimplex.δ (Fin.last (k + 2))).app _ (stdSimplex.obj₀Equiv.symm 0) = v₀.1 :=
      DFunLike.ext _ _ fun j => by fin_cases j; rfl
    change σ'.app _ ((stdSimplex.δ (Fin.last (k + 2))).app _ (stdSimplex.obj₀Equiv.symm 0)) =
      ω.app _ b₀.1
    rw [hδ, hσ0, hc, hω0]
  choose σ' hσp hσδ hσ0 using fill
  have hπH : ∀ i, (Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' i) ≫
      nerveMap (CategoryOfElements.π orGamma) = σ i ≫ nerveMap (CategoryOfElements.π orGamma) := by
    intro i
    apply upN_cancel
    simp only [Category.assoc]
    change Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' i ≫ orProj = σ i ≫ orProj
    rw [hσp, h2]
  let eH : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) _⦋1⦌ :=
    horn.edge (k + 2) (Fin.last (k + 2)) 0 (Fin.last (k + 2)) (Fin.zero_le _)
      (card_le_of_rep (Or.inr (Or.inr rfl)))
  have hH1 : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).δ 1 eH = v₀ :=
    Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
  let vL : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) _⦋0⦌ := ⟨_, hmemH (Fin.last (k + 2))⟩
  have hH0 : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).δ 0 eH = vL :=
    Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
  have htop : ∀ i, (σ' i).app _ vL.1 = (σ i).app _ vL := by
    intro i
    have h := agree_tgt (hπH i) eH (by rw [hH1]; exact hσ0 i)
    rwa [hH0] at h
  let legH : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) _⦋1⦌ :=
    horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      (Fin.le_last _) (card_le_of_rep (Or.inr (Or.inr rfl)))
  have hlegH : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).δ 0 legH = vL :=
    Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
  have hlast : ω.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) =
      ComposableArrows.mk₀ (mkE (FinPointed.of n) X) := by
    rw [yonedaEquiv_symm_vertex]
    congr 1
    apply segal_elem
    · have h := congrArg (fun φ => (φ.app _
        (⟨_, hmemB (Fin.last (k + 1))⟩ : (∂Δ[k + 1] : SSet.{0}) _⦋0⦌)).down.obj 0) h1
      change (τ₀.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)))).down.obj 0 =
        ((ω₀.app _ ⟨_, hmemB (Fin.last (k + 1))⟩).obj 0).1 at h
      rw [base_vertex, hxω ⟨_, hmemB (Fin.last (k + 1))⟩ rfl] at h
      exact h
    · intro i
      let ed := stdSimplex.edge (k + 2) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
        (Fin.le_last _)
      refine ⟨(σ' i).app _ ed, ?_, ?_, ?_⟩
      · have h := congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))))
          (hσδ i)
        change (σ' i).app _ ((stdSimplex.δ (Fin.last (k + 2))).app _
          (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)))) = ω.app _ _ at h
        have hv : (stdSimplex.δ (Fin.last (k + 2))).app _
            (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) = Δ[k + 2].δ 1 ed :=
          DFunLike.ext _ _ fun j => by fin_cases j; exact Fin.succAbove_last_apply _
        rw [hv] at h
        change (σ' i).app _ (Δ[k + 2].map (SimplexCategory.δ 1).op ed) = _ at h
        rw [NatTrans.naturality_apply, yonedaEquiv_symm_vertex] at h
        exact congrArg (fun L : ComposableArrows OrE 0 => L.obj 0) h
      · have h0 : (e i).obj 0 = mkE (FinPointed.of n) X :=
          congrArg (fun L : ComposableArrows OrE 0 => L.obj 0) (he i).1
        have hπ : e i ⋙ CategoryOfElements.π orGamma =
            ComposableArrows.mk₁ (FinPointed.proj n i) := congrArg ULift.down (he i).2
        rw [← edge_tgt (e i) X (FinPointed.proj n i) h0 hπ]
        have hv : Δ[k + 2].δ 0 ed = vL.1 := DFunLike.ext _ _ fun j => by fin_cases j; rfl
        have ht := htop i
        rw [← hv, ← hlegH] at ht
        change (σ' i).app _ (Δ[k + 2].map (SimplexCategory.δ 0).op ed) =
          (σ i).app _ ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}).map (SimplexCategory.δ 0).op
            legH) at ht
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at ht
        have hl : (σ i).app _ legH = e i := hleg i
        rw [hl] at ht
        exact congrArg (fun L : ComposableArrows OrE 0 => L.obj 0) ht
      · have hτ : (τ i).app _ ed = finStarEdge (FinPointed.proj n i) := by
          have h := congrArg (fun φ => φ.app _ legH) (h2 i)
          have hl : (σ i).app _ legH = e i := hleg i
          change (τ i).app _ ed = orProj.app _ ((σ i).app _ legH) at h
          rw [h, hl]
          exact (he i).2
        exact congrArg ULift.down ((congrArg (fun φ => φ.app _ ed) (hσp i)).trans hτ)
  have hωv : ∀ v : (∂Δ[k + 1] : SSet.{0}) _⦋0⦌, ω.app _ v.1 = ω₀.app _ v := by
    intro v
    by_cases hj0 : v.1 0 = 0
    · have hv : v = b₀ := Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; exact hj0)
      rw [hv]
      exact hω0
    by_cases hjl : v.1 0 = Fin.last (k + 1)
    · have hvl : v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) :=
        DFunLike.ext _ _ fun j => by fin_cases j; exact hjl
      rw [hxω v hvl, hvl, hlast]
      rfl
    · let eB : (∂Δ[k + 1] : SSet.{0}) _⦋1⦌ :=
        ⟨stdSimplex.edge (k + 1) 0 (v.1 0) (Fin.zero_le _),
          (mem_boundary_iff_notMem_range _).2 ⟨Fin.last (k + 1), by
            rintro ⟨a, ha⟩
            fin_cases a
            · exact absurd ha (Fin.last_pos).ne
            · exact hjl ha⟩⟩
      have hB1 : (∂Δ[k + 1] : SSet.{0}).δ 1 eB = b₀ :=
        Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
      have hB0 : (∂Δ[k + 1] : SSet.{0}).δ 0 eB = v :=
        Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; rfl)
      have h := agree_tgt hπB eB (by rw [hB1]; exact hω0)
      rwa [hB0] at h
  have hω : ∂Δ[k + 1].ι ≫ ω = ω₀ := hom_ext_of_vertices hπB hωv
  refine ⟨ω, hω, hωp, fun i => ⟨σ' i, ?_, hσp i, hσδ i⟩⟩
  refine hom_ext_of_vertices (hπH i) fun v => ?_
  by_cases hjl : v.1 0 = Fin.last (k + 2)
  · have hv : v = vL := Subtype.ext (DFunLike.ext _ _ fun j => by fin_cases j; exact hjl)
    rw [hv]
    exact htop i
  · let j' : Fin (k + 2) := (v.1 0).castPred hjl
    let s : (∂Δ[k + 1] : SSet.{0}) _⦋0⦌ := ⟨_, hmemB j'⟩
    have hvs : v.1 = (stdSimplex.δ (Fin.last (k + 2))).app _ s.1 := by
      refine DFunLike.ext _ _ fun a => ?_
      obtain rfl : a = 0 := Fin.fin_one_eq_zero a
      have ht : ((stdSimplex.δ (Fin.last (k + 2))).app _ s.1 : Δ[k + 2] _⦋0⦌) 0 =
          (Fin.last (k + 2)).succAbove j' := rfl
      calc v.1 0 = j'.castSucc := (Fin.castSucc_castPred _ hjl).symm
        _ = (Fin.last (k + 2)).succAbove j' := (Fin.succAbove_last_apply j').symm
        _ = _ := ht.symm
    have hc := hcomp i _ s v hvs
    change (σ' i).app _ v.1 = _
    rw [hc, hvs, ← hωv s]
    exact congrArg (fun φ => φ.app _ s.1) (hσδ i)

/-- `N(∫ orGamma) ⟶ N(Fin∗)` is a symmetric monoidal ∞-category.
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem isSymmetricMonoidal_orProj : IsSymmetricMonoidalInfinityCategory orProj :=
  ⟨⟨innerFibrations_orProj, orProj_lift⟩, innerFibrations_orProj,
    fun x g _ hx => orProj_lift x g hx,
    fun n x e hx he => orProj_relLim n x e hx fun i => ⟨(he i).1, (he i).2.1⟩, orProj_segal⟩

/-- `N(∫ orGamma)` as a quasi-category.
Catalogue: qt-def-symmetric-monoidal-functor. -/
def orQCat : QCat.{0} := ⟨nerve OrE, inferInstance⟩

end SymmetricMonoidalQCat.OrNerve

namespace SymmetricMonoidalQCat

/-- The operadic nerve `N(∫ Γ) ⟶ N(Fin∗)` of the commutative monoid `({⊥, ⊤}, ∨)`
(`Γ⟨n⟩ = Set (Fin n)`, a based map acting by image) as an object of `Cat_∞^⊗`; constructed, with
no printed source. Two distinct vertices (`∅`, `Set.univ`) lie over one vertex of `N(Fin∗)` (two
distinct objects: `orNerve_nondegenerate`; the discreteness is not proved here).
Catalogue: qt-def-symmetric-monoidal-functor. -/
def orNerve : SymmetricMonoidalQCat.{0} :=
  ⟨OrNerve.orQCat, OrNerve.orProj, OrNerve.isSymmetricMonoidal_orProj⟩

/-- `orNerve` is not degenerate: two distinct vertices of `C^⊗` lie over one vertex of `N(Fin∗)`
(the opposite of `comm_fibre_subsingleton`).
Catalogue: qt-def-symmetric-monoidal-functor. -/
theorem orNerve_nondegenerate :
    ∃ x y : orNerve.carrier.obj _⦋0⦌, orNerve.proj.app _ x = orNerve.proj.app _ y ∧ x ≠ y := by
  refine ⟨ComposableArrows.mk₀ (OrNerve.mkE (FinPointed.of 1) (∅ : Set (Fin 1))),
    ComposableArrows.mk₀ (OrNerve.mkE (FinPointed.of 1) (Set.univ : Set (Fin 1))), rfl,
    fun h => ?_⟩
  have h' := congrArg (fun L : ComposableArrows OrNerve.OrE 0 => L.obj 0) h
  exact Set.empty_ne_univ (eq_of_heq (Sigma.mk.inj_iff.1 h').2)

end SymmetricMonoidalQCat

end SSet

end

end

namespace AliasAgreement.AssocAlg

open CategoryTheory Simplicial Opposite

/-- An associative algebra object in the sense of `SSet.IsAssociativeAlgebra` (a map
`N(Assoc^⊗) → C^⊗` over `N(Fin∗)` carrying inert edges to inert edges) is exactly an object of the
general `O`-algebra formalism `Alg_O(C)` (`SSet.operadAlgebras`) specialised to `O^⊗ = Assoc^⊗`.
Concretely, a vertex `v` of the relative functor space lies in `SSet.operadAlgebras` exactly when
the underlying map `SSet.relativeFunctorSpace.toHom v` satisfies `SSet.IsAssociativeAlgebra`. -/
theorem assocAlgebra_agreement (C : SSet.{u}) (q : C ⟶ SSet.finPointedNerve.{u})
    (v : (SSet.relativeFunctorSpace SSet.assProj.{u} q) _⦋0⦌) :
    v ∈ (SSet.operadAlgebras SSet.assProj.{u} q).obj (op ⦋0⦌) ↔
      SSet.IsAssociativeAlgebra q (SSet.relativeFunctorSpace.toHom v) := by
  rw [SSet.operadAlgebras, SSet.inertPreservingFunctors, SSet.mem_edgePreservingFunctors_iff]
  exact ⟨fun h => ⟨SSet.relativeFunctorSpace.toHom_comp v, h⟩, fun h => h.2⟩

end AliasAgreement.AssocAlg

namespace SSet

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

variable {K O : SSet.{u}}

/-- Dictionary to the printed factor order `Δ¹ × K` (Lurie, p. 429): the component at `k` of
`α' : Δ¹ × K → O^⊗`, read through the braiding `K × Δ¹ ≅ Δ¹ × K`, is the edge
`Δ¹ → Δ¹ × K → O^⊗` through `k`.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem natTransComponent_braiding (α' : Δ[1] ⊗ K ⟶ O) (k : K _⦋0⦌) :
    natTransComponent ((β_ K Δ[1]).hom ≫ α') k = yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ α') := by
  rw [natTransComponent, ← Category.assoc, lift_braiding_hom]

/-- The component `α_k` runs from `p(k)` to `p₀(k)`: its source (the face `δ 1`, vertex `0`) is
`(ι₀ ≫ α)(k)` and its target (the face `δ 0`, vertex `1`) is `(ι₁ ≫ α)(k)`.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem natTransComponent_δ (α : K ⊗ Δ[1] ⟶ O) (k : K _⦋0⦌) :
    O.δ (1 : Fin 2) (natTransComponent α k) = (ι₀ ≫ α).app _ k ∧
      O.δ (0 : Fin 2) (natTransComponent α k) = (ι₁ ≫ α).app _ k := by
  have hR : ∀ g : K ⟶ O, g.app _ k = yonedaEquiv (const (X := Δ[0]) k ≫ g) := fun g => by
    rw [const_comp, yonedaEquiv_const]
  constructor
  · rw [natTransComponent, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, hR,
      ← Category.assoc, ← Category.assoc]
    congr 2
  · rw [natTransComponent, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, hR,
      ← Category.assoc, ← Category.assoc]
    congr 2

/-- At `K = Δ⁰` and `α = snd : Δ⁰ × Δ¹ → Δ¹` the component is the nondegenerate edge `0 → 1` of
`Δ¹` itself: neither degenerate nor reversed.
Catalogue: qt-def-split-inert-natural-transformation-and-its-complement. -/
theorem natTransComponent_snd (k : Δ[0] _⦋0⦌) :
    natTransComponent (snd Δ[0] Δ[1]) k = yonedaEquiv (𝟙 Δ[1]) := by
  rw [natTransComponent, lift_snd]

end SSet

namespace SSet

open CategoryTheory Simplicial Opposite

/-- The vertices of `N(Δ^op)` are the objects `[n]` of the simplex category: sending a vertex to
the number `n` is a bijection onto the natural numbers. -/
theorem deltaOpNerve_vertex_bijective :
    Function.Bijective fun v : deltaOpNerve.{u} _⦋0⦌ => (v.down.obj 0).unop.len := by
  constructor
  · intro v w h
    apply ULift.ext
    apply ComposableArrows.ext₀
    exact Opposite.unop_injective (SimplexCategory.ext h)
  · intro n
    exact ⟨⟨ComposableArrows.mk₀ (op ⦋n⦌)⟩, rfl⟩

/-- The face `δ 1` of an edge of `N(Δ^op)` is its source. -/
theorem deltaOpNerve_δ_one (e : deltaOpNerve.{u} _⦋1⦌) :
    ((deltaOpNerve.{u}).δ 1 e).down.obj 0 = e.down.left :=
  rfl

/-- The face `δ 0` of an edge of `N(Δ^op)` is its target. -/
theorem deltaOpNerve_δ_zero (e : deltaOpNerve.{u} _⦋1⦌) :
    ((deltaOpNerve.{u}).δ 0 e).down.obj 0 = e.down.right :=
  rfl

/-- Every map `α : [n] → [m]` of the simplex category is an edge of `N(Δ^op)` from `[m]` to
`[n]`, and every edge arises in this way: edges point against the maps of `Δ`. -/
theorem deltaOpNerve_edge_iff (e : deltaOpNerve.{u} _⦋1⦌) (m n : ℕ) :
    (e.down.left = op ⦋m⦌ ∧ e.down.right = op ⦋n⦌) ↔
      ∃ α : ⦋n⦌ ⟶ ⦋m⦌, e = ⟨ComposableArrows.mk₁ α.op⟩ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨e⟩ := e
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    change X = op ⦋m⦌ at h1
    change Y = op ⦋n⦌ at h2
    subst h1 h2
    exact ⟨f.unop, rfl⟩
  · rintro ⟨α, rfl⟩
    exact ⟨rfl, rfl⟩

/-- There is exactly one edge of `N(Δ^op)` from `[0]` to `[1]`: the map `[1] → [0]` of `Δ`. -/
theorem deltaOpNerve_existsUnique_edge_zero_one :
    ∃! e : deltaOpNerve.{u} _⦋1⦌, e.down.left = op ⦋0⦌ ∧ e.down.right = op ⦋1⦌ := by
  refine ⟨⟨ComposableArrows.mk₁ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op⟩, ⟨rfl, rfl⟩, fun e he => ?_⟩
  obtain ⟨α, rfl⟩ := (deltaOpNerve_edge_iff e 0 1).mp he
  rw [SimplexCategory.eq_const_to_zero α]

/-- There are two distinct edges of `N(Δ^op)` from `[1]` to `[0]`, the two vertices `[0] → [1]`
of the interval: the nerve is that of `Δ^op` and not of `Δ`. -/
theorem deltaOpNerve_not_existsUnique_edge_one_zero :
    ¬ ∃! e : deltaOpNerve.{u} _⦋1⦌, e.down.left = op ⦋1⦌ ∧ e.down.right = op ⦋0⦌ := by
  rintro ⟨e, -, huniq⟩
  have h0 := huniq ⟨ComposableArrows.mk₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op⟩ ⟨rfl, rfl⟩
  have h1 := huniq ⟨ComposableArrows.mk₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op⟩ ⟨rfl, rfl⟩
  have h := h0.trans h1.symm
  have h' : (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    exact eq_of_heq (congr_arg_heq (fun F : ComposableArrows SimplexCategoryᵒᵖ 1 => F.hom)
      (congrArg ULift.down h))
  have h'' := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) (Quiver.Hom.op_inj h')
  simp [SimplexCategory.const] at h''

/-- The vertex `[0]` of `N(Δ^op)` is initial: to every vertex `[n]` there is exactly one edge
from it, the unique map `[n] → [0]` of the simplex category. In the nerve of `Δ` itself no
vertex has this property, since `Δ` has no initial object. -/
theorem deltaOpNerve_exists_initial_vertex :
    ∃ v : deltaOpNerve.{u} _⦋0⦌, ∀ w : deltaOpNerve.{u} _⦋0⦌,
      ∃! e : deltaOpNerve.{u} _⦋1⦌, (deltaOpNerve.{u}).δ 1 e = v ∧ (deltaOpNerve.{u}).δ 0 e = w := by
  refine ⟨⟨ComposableArrows.mk₀ (op ⦋0⦌)⟩, fun w => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w = ⟨ComposableArrows.mk₀ (op ⦋n⦌)⟩ :=
    ⟨(w.down.obj 0).unop.len, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  subst hn
  refine ⟨⟨ComposableArrows.mk₁ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op⟩,
    ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩,
    fun e he => ?_⟩
  have h1 : e.down.left = op ⦋0⦌ :=
    (deltaOpNerve_δ_one e).symm.trans (congrArg (fun x : deltaOpNerve.{u} _⦋0⦌ => x.down.obj 0) he.1)
  have h2 : e.down.right = op ⦋n⦌ :=
    (deltaOpNerve_δ_zero e).symm.trans (congrArg (fun x : deltaOpNerve.{u} _⦋0⦌ => x.down.obj 0) he.2)
  obtain ⟨α, rfl⟩ := (deltaOpNerve_edge_iff e 0 n).mp ⟨h1, h2⟩
  rw [SimplexCategory.eq_const_to_zero α]

/-- In the lowest universe `N(Δ^op)` is isomorphic to Mathlib's nerve of `Δ^op`, and so it is a
quasicategory. -/
theorem deltaOpNerve_quasicategory : Quasicategory deltaOpNerve.{0} := by
  let e : deltaOpNerve.{0} ≅ nerve SimplexCategoryᵒᵖ :=
    NatIso.ofComponents (fun n => Equiv.ulift.toIso) (fun f => rfl)
  constructor
  intro n i σ₀ h0 hn
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (S := nerve SimplexCategoryᵒᵖ) (σ₀ ≫ e.hom) h0 hn
  refine ⟨σ ≫ e.inv, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, e.hom_inv_id, Category.comp_id]

end SSet

namespace SSet.SplitInertSanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

variable {K K' O O' : SSet.{u}}

/-! ### Components of a transformation `K ⊗ Δ[1] ⟶ O` -/

/-- An edge `e` of `O`, seen as a transformation `Δ[0] ⊗ Δ[1] ⟶ Δ[1] ⟶ O` of diagrams over a
point, has the single component `e`. -/
theorem natTransComponent_snd_comp (e : O _⦋1⦌) (k : Δ[0] _⦋0⦌) :
    natTransComponent (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e) k = e := by
  rw [natTransComponent, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- The identity transformation of a diagram `p : K ⟶ O`, the map `K ⊗ Δ[1] ⟶ K ⟶ O`, has the
degenerate edge at `p k` as its component at `k`. -/
theorem natTransComponent_fst_comp (p : K ⟶ O) (k : K _⦋0⦌) :
    natTransComponent (fst K Δ[1] ≫ p) k = O.σ 0 (p.app _ k) := by
  rw [natTransComponent, lift_fst_assoc, const_comp]
  have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  change O.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (p.app _ k) = _
  rw [h]
  rfl

/-- Restricting a transformation along a map `f : K' ⟶ K` of the indexing simplicial sets
restricts its components. -/
theorem natTransComponent_whiskerRight (f : K' ⟶ K) (α : K ⊗ Δ[1] ⟶ O) (k : K' _⦋0⦌) :
    natTransComponent (f ▷ Δ[1] ≫ α) k = natTransComponent α (f.app _ k) := by
  rw [natTransComponent, natTransComponent, ← Category.assoc, lift_whiskerRight, const_comp]

/-- Composing a transformation with a map `g : O ⟶ O'` applies `g` to its components. -/
theorem natTransComponent_comp (α : K ⊗ Δ[1] ⟶ O) (g : O ⟶ O') (k : K _⦋0⦌) :
    natTransComponent (α ≫ g) k = g.app _ (natTransComponent α k) := by
  rw [natTransComponent, natTransComponent, ← Category.assoc, yonedaEquiv_comp]

/-! ### Inert transformations -/

/-- Over the commutative operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` every edge is coCartesian, so a
transformation is inert exactly when each of its components is an inert map of pointed sets. -/
theorem isInertNatTrans_id_iff (α : K ⊗ Δ[1] ⟶ finPointedNerve.{u}) :
    IsInertNatTrans (𝟙 _) α ↔ ∀ k, FinPointed.inert (natTransComponent α k).down.hom :=
  forall_congr' fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩⟩⟩

/-- Example: the transformation over a point with component `ρ¹ : ⟨2⟩ → ⟨1⟩` is inert. -/
theorem isInertNatTrans_proj :
    IsInertNatTrans (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 2 0))) :=
  (isInertNatTrans_id_iff _).2 fun k => by
    rw [natTransComponent_snd_comp]
    exact isSplitting_proj.1

/-- The fold map `⟨2⟩ → ⟨1⟩` is not inert, as the point `1` has two preimages. -/
theorem not_inert_fold : ¬ FinPointed.inert (FinPointed.fold 2) := by
  intro h
  obtain ⟨i, -, hi⟩ := h 0
  have h₀ : (some 0 : Option (Fin 2)) = i := hi (some 0) rfl
  have h₁ : (some 1 : Option (Fin 2)) = i := hi (some 1) rfl
  exact absurd (h₀.trans h₁.symm) (by decide)

/-- Non-example: the transformation over a point with component the fold map `⟨2⟩ → ⟨1⟩`, which
is active, is not inert. -/
theorem not_isInertNatTrans_fold :
    ¬ IsInertNatTrans (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.fold 2))) := by
  intro h
  have h' := (isInertNatTrans_id_iff _).1 h (stdSimplex.obj₀Equiv.symm 0)
  rw [natTransComponent_snd_comp] at h'
  exact not_inert_fold h'

/-- Non-example for the coCartesian clause. Over the projection `Δ[1] ⊗ N(Fin∗) ⟶ N(Fin∗)` the
transformation over a point with component `(0 → 1, id_⟨n⟩)` is not inert: the component lies
over an identity, which is an inert map, but it is not coCartesian. -/
theorem not_isInertNatTrans_snd (n : ℕ) :
    ¬ IsInertNatTrans (snd Δ[1] finPointedNerve.{u})
      (lift (snd Δ[0] Δ[1]) (const (finStarVertex n))) := by
  intro h
  have h' := (h (stdSimplex.obj₀Equiv.symm 0)).2
  rw [natTransComponent, comp_lift, lift_snd, comp_const] at h'
  exact HornStdSimplex.not_isCocartesianEdge_snd _ h'

/-- Example over the projection `Δ[m] ⊗ N(Fin∗) ⟶ N(Fin∗)`: a transformation that stays at one
vertex `x` of `Δ[m]` and whose components in `N(Fin∗)` are inert maps is inert. -/
theorem isInertNatTrans_snd_lift_const {m : ℕ} (x : (Δ[m] : SSet.{u}) _⦋0⦌)
    (a : K ⊗ Δ[1] ⟶ finPointedNerve.{u}) (ha : IsInertNatTrans (𝟙 _) a) :
    IsInertNatTrans (snd Δ[m] finPointedNerve.{u}) (lift (const x) a) := by
  intro k
  have hc : natTransComponent (lift (const x) a) k =
      yonedaEquiv (lift (const x) (lift (const k) (𝟙 Δ[1]) ≫ a)) := by
    rw [natTransComponent, comp_lift, comp_const]
  refine ⟨?_, ?_⟩
  · rw [hc, ← yonedaEquiv_comp, lift_snd]
    exact (ha k).1
  · rw [hc]
    refine HornStdSimplex.isCocartesianEdge_snd _ ?_
    rw [← yonedaEquiv_comp, lift_fst]
    rfl

/-- A transformation of diagrams indexed by a simplicial set without vertices is inert: there
is no component to test. -/
theorem isInertNatTrans_of_isEmpty [IsEmpty (K _⦋0⦌)] (q : O ⟶ finPointedNerve.{u})
    (α : K ⊗ Δ[1] ⟶ O) : IsInertNatTrans q α :=
  fun k => isEmptyElim k

/-- Inertness is tested one vertex at a time: `α` is inert exactly when its restriction along
each vertex `Δ[0] ⟶ K` is. -/
theorem isInertNatTrans_iff_forall_vertex (q : O ⟶ finPointedNerve.{u}) (α : K ⊗ Δ[1] ⟶ O) :
    IsInertNatTrans q α ↔
      ∀ k : K _⦋0⦌, IsInertNatTrans q (yonedaEquiv.symm k ▷ Δ[1] ≫ α) := by
  have hk : ∀ (k : K _⦋0⦌) (j : (Δ[0] : SSet.{u}) _⦋0⦌), (yonedaEquiv.symm k).app _ j = k := by
    intro k j
    have hj : j = yonedaEquiv (𝟙 Δ[0]) :=
      stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
    rw [hj, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  constructor
  · intro h k j
    rw [natTransComponent_whiskerRight, hk]
    exact h k
  · intro h k
    have h' := h k (yonedaEquiv (𝟙 Δ[0]))
    rwa [natTransComponent_whiskerRight, hk] at h'

/-! ### Splittings and split inert transformations -/

/-- The source's form of a splitting of `⟨a⟩`: for inert `f : ⟨a⟩ → ⟨b⟩` and `g : ⟨a⟩ → ⟨c⟩`, with
`s j` the sole element of `f⁻¹{j}` and `t j` the sole element of `g⁻¹{j}`, the pair splits `⟨a⟩`
exactly when `s ⊔ t : ⟨b⟩° ⊔ ⟨c⟩° → ⟨a⟩°` is bijective. -/
theorem isSplitting_iff_bijective {a b c : FinPointed} (f : a ⟶ b) (g : a ⟶ c)
    (hf : FinPointed.inert f) (hg : FinPointed.inert g) (s : Fin b → Fin a) (t : Fin c → Fin a)
    (hs : ∀ j, f.hom.toFun (some (s j)) = some j) (ht : ∀ j, g.hom.toFun (some (t j)) = some j) :
    FinPointed.IsSplitting f g ↔ Function.Bijective (Sum.elim s t) := by
  have hfu : ∀ i j, f.hom.toFun (some i) = some j → i = s j := fun i j h =>
    Option.some_injective _ ((hf j).unique h (hs j))
  have hgu : ∀ i j, g.hom.toFun (some i) = some j → i = t j := fun i j h =>
    Option.some_injective _ ((hg j).unique h (ht j))
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨?_, fun i => ?_⟩
    · rintro (j | j) (j' | j') hjj'
      · exact congrArg Sum.inl (Option.some_injective _ (by
          rw [← hs j, ← hs j']
          exact congrArg (fun i => f.hom.toFun (some i)) hjj'))
      · refine absurd ?_ (h (s j))
        rw [hs j, show s j = t j' from hjj', ht j']
        rfl
      · refine absurd ?_ (h (s j'))
        rw [hs j', ← show t j = s j' from hjj', ht j]
        rfl
      · exact congrArg Sum.inr (Option.some_injective _ (by
          rw [← ht j, ← ht j']
          exact congrArg (fun i => g.hom.toFun (some i)) hjj'))
    · cases hfi : f.hom.toFun (some i) with
      | some j => exact ⟨Sum.inl j, (hfu i j hfi).symm⟩
      | none =>
        cases hgi : g.hom.toFun (some i) with
        | some j => exact ⟨Sum.inr j, (hgu i j hgi).symm⟩
        | none => exact absurd (by rw [hfi, hgi]; rfl) (h i)
  · rintro ⟨hinj, hsurj⟩
    refine ⟨hf, hg, fun i => ?_⟩
    obtain ⟨j | j, rfl⟩ := hsurj i
    · rw [Sum.elim_inl, hs j]
      cases hgi : g.hom.toFun (some (s j)) with
      | some j' => exact absurd (hinj (show Sum.elim s t (Sum.inl j) = Sum.elim s t (Sum.inr j')
          from hgu _ _ hgi)) (by simp)
      | none => simp
    · rw [Sum.elim_inr, ht j]
      cases hfi : f.hom.toFun (some (t j)) with
      | some j' => exact absurd (hinj (show Sum.elim s t (Sum.inr j) = Sum.elim s t (Sum.inl j')
          from hfu _ _ hfi)) (by simp)
      | none => simp

/-- Example: over a point of the commutative operad, the transformations with components
`ρ¹, ρ² : ⟨2⟩ → ⟨1⟩` form a splitting. -/
theorem isOperadSplitting_proj :
    IsOperadSplitting (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 2 0)))
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 2 1))) := by
  refine ⟨?_, isInertNatTrans_proj, (isInertNatTrans_id_iff _).2 fun k => ?_,
    fun k => ⟨_, _, _, FinPointed.proj 2 0, FinPointed.proj 2 1, isSplitting_proj, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Category.assoc, ι₀_snd, const_comp, const_comp]
    rfl
  · rw [natTransComponent_snd_comp]
    exact isSplitting_proj.2.1
  · rw [natTransComponent_snd_comp]
    rfl
  · rw [natTransComponent_snd_comp]
    rfl

/-- Example: the transformation over a point with component `ρ¹ : ⟨2⟩ → ⟨1⟩` is split inert,
the one with component `ρ²` being a complement. -/
theorem isSplitInert_proj :
    IsSplitInert (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 2 0))) :=
  ⟨_, isOperadSplitting_proj⟩

/-- A split inert transformation is inert. -/
theorem isInertNatTrans_of_isSplitInert {q : O ⟶ finPointedNerve.{u}} {α : K ⊗ Δ[1] ⟶ O}
    (h : IsSplitInert q α) : IsInertNatTrans q α := by
  obtain ⟨β, hβ⟩ := h
  exact hβ.2.1

/-- The coCartesian clause, read off the notion: each component of a split inert transformation
over `q` is a `q`-coCartesian edge lying over an inert map of pointed sets. -/
theorem isCocartesianEdge_of_isSplitInert {q : O ⟶ finPointedNerve.{u}} {α : K ⊗ Δ[1] ⟶ O}
    (h : IsSplitInert q α) (k : K _⦋0⦌) :
    IsCocartesianEdge q (natTransComponent α k) ∧
      FinPointed.inert (q.app _ (natTransComponent α k)).down.hom :=
  ⟨(isInertNatTrans_of_isSplitInert h k).2, (isInertNatTrans_of_isSplitInert h k).1⟩

/-- Non-example: the transformation over a point with component the fold map `⟨2⟩ → ⟨1⟩` is
not split inert. -/
theorem not_isSplitInert_fold :
    ¬ IsSplitInert (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.fold 2))) :=
  fun h => not_isInertNatTrans_fold (isInertNatTrans_of_isSplitInert h)

/-- The two transformations of a splitting have the same source: their components at a vertex
start at the same vertex of `O`. -/
theorem δ_one_natTransComponent_of_isOperadSplitting {q : O ⟶ finPointedNerve.{u}}
    {α β : K ⊗ Δ[1] ⟶ O} (h : IsOperadSplitting q α β) (k : K _⦋0⦌) :
    O.δ (1 : Fin 2) (natTransComponent α k) = O.δ (1 : Fin 2) (natTransComponent β k) := by
  rw [(natTransComponent_δ α k).1, (natTransComponent_δ β k).1, h.1]

/-- Being a complement is symmetric: if `β` is a complement to `α`, then `α` is a complement to
`β`. -/
theorem isOperadSplitting_symm {q : O ⟶ finPointedNerve.{u}} {α β : K ⊗ Δ[1] ⟶ O}
    (h : IsOperadSplitting q α β) : IsOperadSplitting q β α := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, fun k => ?_⟩
  obtain ⟨a, b, c, f, g, hs, hf, hg⟩ := h.2.2.2 k
  exact ⟨a, c, b, g, f, ⟨hs.2.1, hs.1, fun i => (hs.2.2 i).symm⟩, hg, hf⟩

/-! ### Inert, with complements at each vertex, but not split

The complement has to be natural. Over `N(Fin∗)` take the square with the fold `⟨2⟩ → ⟨1⟩` on top,
`ρ¹ : ⟨2⟩ → ⟨1⟩` and `⟨1⟩ → ⟨0⟩` on the sides and `⟨1⟩ → ⟨0⟩` below, read as a transformation of
diagrams indexed by `Δ[1]`. -/

/-- The inert map `⟨1⟩ → ⟨0⟩`. -/
def forgetOne : FinPointed.of 1 ⟶ FinPointed.of 0 := FinPointed.ofPartial ![none]

/-- The square of `Fin∗` under `foldSquare`. -/
def foldSquareFunctor : Fin 2 × Fin 2 ⥤ FinPointed :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (ComposableArrows.homMk₁
    (F := ComposableArrows.mk₁ (FinPointed.proj 2 0)) (G := ComposableArrows.mk₁ forgetOne)
    (FinPointed.fold 2) forgetOne
    (show FinPointed.proj 2 0 ≫ forgetOne = FinPointed.fold 2 ≫ forgetOne by
      apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext i
      revert i
      decide)))

/-- The transformation of diagrams indexed by `Δ[1]` given by the square. -/
def foldSquare : Δ[1] ⊗ Δ[1] ⟶ finPointedNerve.{u} where
  app _ := TypeCat.ofHom fun p => ULift.up
    ((Functor.prod' (stdSimplex.objEquiv p.1).toOrderHom.monotone.functor
      (stdSimplex.objEquiv p.2).toOrderHom.monotone.functor) ⋙ foldSquareFunctor)
  naturality _ _ _ := rfl

/-- The components of the square are its two sides, both inert. -/
theorem natTransComponent_foldSquare :
    natTransComponent foldSquare.{u} (stdSimplex.obj₀Equiv.symm 0) =
        finStarEdge (FinPointed.proj 2 0) ∧
      natTransComponent foldSquare.{u} (stdSimplex.obj₀Equiv.symm 1) = finStarEdge forgetOne :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm),
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩

/-- The square is inert. -/
theorem isInertNatTrans_foldSquare : IsInertNatTrans (𝟙 _) foldSquare.{u} := by
  refine (isInertNatTrans_id_iff _).2 fun k => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases i
  · erw [natTransComponent_foldSquare.1]
    exact isSplitting_proj.1
  · erw [natTransComponent_foldSquare.2]
    exact fun j => j.elim0

/-- A map out of `⟨a⟩` that keeps exactly what `f` forgets. -/
theorem isSome_of_isSplitting {a b c : FinPointed} {f : a ⟶ b} {g : a ⟶ c}
    (h : FinPointed.IsSplitting f g) (i : Fin a) :
    (g.hom.toFun (some i)).isSome = !(f.hom.toFun (some i)).isSome := by
  have := h.2.2 i
  revert this
  cases (g.hom.toFun (some i)).isSome <;> cases (f.hom.toFun (some i)).isSome <;> simp

/-- Non-example: each component of the square is inert, so has a complement, but the square is
not split inert. A natural complement would send the point `1` of `⟨2⟩`, which `ρ¹` keeps, to the
base point, and also, through the fold, to a point kept by the complement of `⟨1⟩ → ⟨0⟩`. -/
theorem not_isSplitInert_foldSquare :
    ¬ IsSplitInert (𝟙 _) foldSquare.{u} := by
  rintro ⟨β, hι, -, -, hs⟩
  obtain ⟨a₀, b₀, c₀, f₀, g₀, hs₀, hf₀, hg₀⟩ := hs (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨a₁, b₁, c₁, f₁, g₁, hs₁, hf₁, hg₁⟩ := hs (stdSimplex.obj₀Equiv.symm 1)
  rw [natTransComponent_foldSquare.1] at hf₀
  rw [natTransComponent_foldSquare.2] at hf₁
  have hf₀' : ComposableArrows.mk₁ (FinPointed.proj 2 0) = ComposableArrows.mk₁ f₀ :=
    congrArg ULift.down hf₀
  have hf₁' : ComposableArrows.mk₁ forgetOne = ComposableArrows.mk₁ f₁ :=
    congrArg ULift.down hf₁
  obtain rfl : FinPointed.of 2 = a₀ :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 0) hf₀'
  obtain rfl : FinPointed.of 1 = b₀ :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 1) hf₀'
  obtain rfl : FinPointed.proj 2 0 = f₀ :=
    (Arrow.mk_inj _ _).1 (congrArg (fun x : ComposableArrows FinPointed 1 => Arrow.mk x.hom) hf₀')
  obtain rfl : FinPointed.of 1 = a₁ :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 0) hf₁'
  obtain rfl : FinPointed.of 0 = b₁ :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 1) hf₁'
  -- the two triangles of the square
  let σ : ∀ (x y : Fin 3 →o Fin 2), ComposableArrows FinPointed 2 := fun x y =>
    (β.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk x),
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk y))).down
  let lo : Fin 3 →o Fin 2 := ⟨![0, 0, 1], by decide⟩
  let hi : Fin 3 →o Fin 2 := ⟨![0, 1, 1], by decide⟩
  obtain ⟨x₁, y₁, z₁, u₁, v₁, e₁⟩ := ComposableArrows.mk₂_surjective (σ hi lo)
  obtain ⟨x₂, y₂, z₂, u₂, v₂, e₂⟩ := ComposableArrows.mk₂_surjective (σ lo hi)
  have face : ∀ (i : Fin 3) (x y : Fin 3 →o Fin 2),
      (σ x y).whiskerLeft (SimplexCategory.δ i).toOrderHom.monotone.functor =
        (β.app (op ⦋1⦌) ((Δ[1] ⊗ Δ[1] : SSet.{u}).δ i
          (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk x),
            stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk y)))).down := fun i x y => by
    exact (congrArg ULift.down (ConcreteCategory.congr_hom
      (β.naturality (SimplexCategory.δ i).op) _)).symm
  have htop : ComposableArrows.mk₁ u₁ = ComposableArrows.mk₁ (FinPointed.fold 2) := by
    refine Eq.trans ?_ ((congrArg ULift.down
      (congrArg (fun φ : Δ[1] ⟶ finPointedNerve.{u} => yonedaEquiv φ) hι)).symm.trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
    refine Eq.trans ?_ ((face 2 hi lo).trans ?_)
    · rw [e₁]; exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg (fun p => (β.app (op ⦋1⦌) p).down) (Prod.ext ?_ ?_) <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
  have hright : ComposableArrows.mk₁ v₁ = ComposableArrows.mk₁ g₁ := by
    refine Eq.trans ?_ (((face 0 hi lo).trans ?_).trans (congrArg ULift.down hg₁))
    · rw [e₁]; exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg (fun p => (β.app (op ⦋1⦌) p).down) (Prod.ext ?_ ?_) <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
  have hleft : ComposableArrows.mk₁ u₂ = ComposableArrows.mk₁ g₀ := by
    refine Eq.trans ?_ (((face 2 lo hi).trans ?_).trans (congrArg ULift.down hg₀))
    · rw [e₂]; exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg (fun p => (β.app (op ⦋1⦌) p).down) (Prod.ext ?_ ?_) <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
  have hdiag : ComposableArrows.mk₁ (u₁ ≫ v₁) = ComposableArrows.mk₁ (u₂ ≫ v₂) := by
    refine Eq.trans ?_ (((face 1 hi lo).trans ?_).trans ((face 1 lo hi).symm.trans ?_))
    · rw [e₁]; exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg (fun p => (β.app (op ⦋1⦌) p).down) (Prod.ext ?_ ?_) <;>
        (apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl)
    · rw [e₂]; exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have obj := fun {a b c d : FinPointed} {p : a ⟶ b} {q : c ⟶ d}
      (h : ComposableArrows.mk₁ p = ComposableArrows.mk₁ q) (i : Fin 2) =>
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj i) h
  obtain rfl : x₁ = FinPointed.of 2 := obj htop 0
  obtain rfl : y₁ = FinPointed.of 1 := obj htop 1
  obtain rfl : z₁ = c₁ := obj hright 1
  obtain rfl : x₂ = FinPointed.of 2 := obj hleft 0
  obtain rfl : y₂ = c₀ := obj hleft 1
  obtain rfl : z₁ = z₂ := obj hdiag 1
  have arrow := fun {a b : FinPointed} {p q : a ⟶ b}
      (h : ComposableArrows.mk₁ p = ComposableArrows.mk₁ q) =>
    show p = q from
      (Arrow.mk_inj _ _).1 (congrArg (fun x : ComposableArrows FinPointed 1 => Arrow.mk x.hom) h)
  obtain rfl := arrow htop
  obtain rfl := arrow hright
  obtain rfl := arrow hleft
  have h := congrArg (fun φ : FinPointed.of 2 ⟶ z₁ => (φ.hom.toFun (some 0)).isSome) (arrow hdiag)
  have k₀ : u₂.hom.toFun (some 0) = none :=
    Option.not_isSome_iff_eq_none.1 (by rw [isSome_of_isSplitting hs₀ 0]; decide)
  have k₁ : (v₁.hom.toFun (some 0)).isSome = true := by
    rw [isSome_of_isSplitting hs₁ 0]
    obtain rfl := arrow hf₁'
    decide
  change (v₁.hom.toFun (some 0)).isSome = (v₂.hom.toFun (u₂.hom.toFun (some 0))).isSome at h
  rw [k₀, k₁] at h
  exact absurd (h.trans (congrArg Option.isSome v₂.hom.map_point)) (by simp)

/-- A transformation of diagrams indexed by a simplicial set without vertices is split inert,
and is a complement to itself. -/
theorem isSplitInert_of_isEmpty [IsEmpty (K _⦋0⦌)] (q : O ⟶ finPointedNerve.{u})
    (α : K ⊗ Δ[1] ⟶ O) : IsSplitInert q α :=
  ⟨α, rfl, isInertNatTrans_of_isEmpty q α, isInertNatTrans_of_isEmpty q α, fun k => isEmptyElim k⟩

/-- Two maps of pointed sets out of a nonempty `⟨a⟩` that give the same edge of
`N(Fin∗)` do not split `⟨a⟩`, since they keep the same points. -/
theorem not_isSplitting_of_mk₁_eq {a b c : FinPointed} (f : a ⟶ b) (g : a ⟶ c)
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) (i : Fin a) :
    ¬ FinPointed.IsSplitting f g := by
  obtain rfl : b = c := congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 1) h
  obtain rfl : f = g := by
    have h' := congrArg (fun x : ComposableArrows FinPointed 1 => Arrow.mk x.hom) h
    exact (Arrow.mk_inj _ _).1 h'
  exact fun hs => hs.2.2 i rfl

/-- Non-example: over a point of the commutative operad, `ρ¹ : ⟨2⟩ → ⟨1⟩` is not a complement
to itself, although the two transformations are inert with the same source. -/
theorem not_isOperadSplitting_proj_self :
    ¬ IsOperadSplitting (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 2 0)))
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 2 0))) := by
  intro h
  obtain ⟨a, b, c, f, g, hs, hf, hg⟩ := h.2.2.2 (stdSimplex.obj₀Equiv.symm 0)
  have hfg : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
    congrArg ULift.down (hf.symm.trans hg)
  rw [natTransComponent_snd_comp] at hf
  obtain rfl : FinPointed.of 2 = a :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => x.down.obj 0) hf
  exact not_isSplitting_of_mk₁_eq f g hfg 0 hs

/-- The inert map `⟨3⟩ → ⟨2⟩` that forgets the point `1` and keeps the points `2` and `3`. -/
def dropFirst : FinPointed.of 3 ⟶ FinPointed.of 2 := FinPointed.ofPartial ![none, some 0, some 1]

/-- `ρ¹ : ⟨3⟩ → ⟨1⟩` and the map `⟨3⟩ → ⟨2⟩` that forgets the point `1` split `⟨3⟩`. -/
theorem isSplitting_proj_dropFirst : FinPointed.IsSplitting (FinPointed.proj 3 0) dropFirst := by
  refine ⟨fun j => ?_, fun j => ?_, by decide⟩
  · rw [Fin.fin_one_eq_zero j]
    refine ⟨some 0, by decide, fun y hy => ?_⟩
    revert y hy
    decide
  · fin_cases j
    · refine ⟨some 1, by decide, fun y hy => ?_⟩
      revert y hy
      decide
    · refine ⟨some 2, by decide, fun y hy => ?_⟩
      revert y hy
      decide

/-- Example with a complement of another size: over a point of the commutative operad the
transformations with components `ρ¹ : ⟨3⟩ → ⟨1⟩` and the map `⟨3⟩ → ⟨2⟩` that forgets the point
`1` form a splitting. -/
theorem isOperadSplitting_proj_dropFirst :
    IsOperadSplitting (𝟙 _)
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 3 0)))
      (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} dropFirst)) := by
  refine ⟨?_, (isInertNatTrans_id_iff _).2 fun k => ?_, (isInertNatTrans_id_iff _).2 fun k => ?_,
    fun k => ⟨_, _, _, FinPointed.proj 3 0, dropFirst, isSplitting_proj_dropFirst, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Category.assoc, ι₀_snd, const_comp, const_comp]
    rfl
  · rw [natTransComponent_snd_comp]
    exact isSplitting_proj_dropFirst.1
  · rw [natTransComponent_snd_comp]
    exact isSplitting_proj_dropFirst.2.1
  · rw [natTransComponent_snd_comp]
    rfl
  · rw [natTransComponent_snd_comp]
    rfl

/-- Example and non-example for the half "onto" of a splitting. Over a point of the commutative
operad the transformation with component `ρ¹ : ⟨3⟩ → ⟨1⟩` is split inert, a complement having
the component `⟨3⟩ → ⟨2⟩` that forgets the point `1`. The transformation with component
`ρ² : ⟨3⟩ → ⟨1⟩` is no complement to it, although both are inert with the same source and keep
different points: both forget the point `3`. -/
theorem isSplitInert_proj_three :
    IsSplitInert (𝟙 _)
        (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 3 0))) ∧
      ¬ IsOperadSplitting (𝟙 _)
        (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 3 0)))
        (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm (finStarEdge.{u} (FinPointed.proj 3 1))) := by
  refine ⟨⟨_, isOperadSplitting_proj_dropFirst⟩, fun h => ?_⟩
  obtain ⟨a, b, c, f, g, hsp, hf, hg⟩ := h.2.2.2 (stdSimplex.obj₀Equiv.symm 0)
  rw [natTransComponent_snd_comp] at hf hg
  have hf' : ComposableArrows.mk₁ (FinPointed.proj 3 0) = ComposableArrows.mk₁ f :=
    congrArg ULift.down hf
  have hg' : ComposableArrows.mk₁ (FinPointed.proj 3 1) = ComposableArrows.mk₁ g :=
    congrArg ULift.down hg
  obtain rfl : FinPointed.of 3 = a :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 0) hf'
  obtain rfl : FinPointed.of 1 = b :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 1) hf'
  obtain rfl : FinPointed.of 1 = c :=
    congrArg (fun x : ComposableArrows FinPointed 1 => x.obj 1) hg'
  obtain rfl : FinPointed.proj 3 0 = f :=
    (Arrow.mk_inj _ _).1 (congrArg (fun x : ComposableArrows FinPointed 1 => Arrow.mk x.hom) hf')
  obtain rfl : FinPointed.proj 3 1 = g :=
    (Arrow.mk_inj _ _).1 (congrArg (fun x : ComposableArrows FinPointed 1 => Arrow.mk x.hom) hg')
  exact hsp.2.2 2 (by decide)

/-! ### Inert but not split

`Subcomplex.fullAt (finStarVertex 1)` consists of the simplices of `N(Fin∗)` all of whose vertices
are `⟨1⟩`: it is the nerve of the monoid of endomorphisms of `⟨1⟩`, the identity and the zero
map. Its inclusion into `N(Fin∗)` is not an ∞-operad, and it separates the two notions. -/

/-- Among the endomorphisms of `⟨1⟩`, the identity transformation of a diagram has the
identity of `⟨1⟩` as the image of its components. -/
theorem fullAt_ι_app_natTransComponent
    (p : K ⟶ (Subcomplex.fullAt (finStarVertex.{u} 1) : SSet.{u})) (k : K _⦋0⦌) :
    (Subcomplex.fullAt (finStarVertex.{u} 1)).ι.app _ (natTransComponent (fst K Δ[1] ≫ p) k) =
      finStarEdge (𝟙 (FinPointed.of 1)) := by
  rw [natTransComponent_fst_comp]
  have hv : (p.app _ k).1 = finStarVertex 1 := Subcomplex.fullAt_vertex _ _
  change finPointedNerve.σ 0 (p.app _ k).1 = _
  rw [hv]
  exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)

/-- Inert but not split, first half: among the endomorphisms of `⟨1⟩`, the identity
transformation of any diagram is inert. -/
theorem isInertNatTrans_fullAt_ι
    (p : K ⟶ (Subcomplex.fullAt (finStarVertex.{u} 1) : SSet.{u})) :
    IsInertNatTrans (Subcomplex.fullAt (finStarVertex.{u} 1)).ι (fst K Δ[1] ≫ p) := by
  intro k
  refine ⟨?_, Subcomplex.isCocartesianEdge_fullAt_ι _ _⟩
  rw [fullAt_ι_app_natTransComponent]
  exact fun j => ⟨some j, rfl, fun _ h => h⟩

/-- Inert but not split, second half: that transformation is not split inert as soon as the
indexing simplicial set has a vertex. A complement would have components over inert maps
`⟨1⟩ → ⟨1⟩` that forget the point `1`, and there is none: the inert map forgetting `1` is
`⟨1⟩ → ⟨0⟩`. -/
theorem not_isSplitInert_fullAt_ι
    (p : K ⟶ (Subcomplex.fullAt (finStarVertex.{u} 1) : SSet.{u})) (k : K _⦋0⦌) :
    ¬ IsSplitInert (Subcomplex.fullAt (finStarVertex.{u} 1)).ι (fst K Δ[1] ≫ p) := by
  rintro ⟨β, hβ⟩
  obtain ⟨a, b, c, f, g, hs, hf, hg⟩ := hβ.2.2.2 k
  rw [fullAt_ι_app_natTransComponent] at hf
  obtain rfl : FinPointed.of 1 = a :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => x.down.obj 0) hf
  obtain rfl : FinPointed.of 1 = b :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => x.down.obj 1) hf
  obtain rfl : 𝟙 (FinPointed.of 1) = f :=
    (Arrow.mk_inj _ _).1 (congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => Arrow.mk x.down.hom) hf)
  have hc : finPointedNerve.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
      ((Subcomplex.fullAt (finStarVertex.{u} 1)).ι.app _ (natTransComponent β k)) =
        finStarVertex 1 :=
    (natTransComponent β k).2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  rw [hg] at hc
  obtain rfl : c = FinPointed.of 1 :=
    congrArg (fun x : finPointedNerve.{u} _⦋0⦌ => x.down.obj 0) hc
  obtain ⟨i, hi, -⟩ := hs.2.1 0
  have h0 := hs.2.2 0
  cases i with
  | none => exact absurd (g.hom.map_point.symm.trans hi) (by simp)
  | some j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hi] at h0
    exact h0 rfl

/-! ### Over an ∞-operad

The source fixes an ∞-operad `q : O^⊗ ⟶ N(Fin∗)`, and the notions above are stated for every map
`q` to `N(Fin∗)`. Over an ∞-operad inert maps of pointed sets have coCartesian lifts, so that an
inert transformation of diagrams indexed by a point has a complement. -/

/-- An inert map `f : ⟨a⟩ → ⟨b⟩` has a complement, an inert map out of `⟨a⟩` that keeps
exactly the points that `f` forgets. -/
theorem exists_isSplitting {a b : FinPointed} (f : a ⟶ b) (hf : FinPointed.inert f) :
    ∃ (c : FinPointed) (g : a ⟶ c), FinPointed.IsSplitting f g := by
  classical
  let e := Fintype.equivFin {i : Fin a // f.hom.toFun (some i) = none}
  refine ⟨FinPointed.of (Fintype.card {i : Fin a // f.hom.toFun (some i) = none}),
    FinPointed.ofPartial fun i => if h : f.hom.toFun (some i) = none then some (e ⟨i, h⟩) else none,
    hf, fun j => ⟨some (e.symm j).1, ?_, ?_⟩, fun i => ?_⟩
  · change (if h : f.hom.toFun (some (e.symm j).1) = none then some (e ⟨(e.symm j).1, h⟩)
      else none) = some j
    rw [dif_pos (e.symm j).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  · rintro (_ | i) hi
    · exact absurd hi (by simp [FinPointed.ofPartial])
    · change (if h : f.hom.toFun (some i) = none then some (e ⟨i, h⟩) else none) = some j at hi
      by_cases h : f.hom.toFun (some i) = none
      · rw [dif_pos h] at hi
        rw [← Option.some_injective _ hi, Equiv.symm_apply_apply]
      · rw [dif_neg h] at hi
        exact absurd hi (by simp)
  · change (f.hom.toFun (some i)).isSome ≠
      (if h : f.hom.toFun (some i) = none then some (e ⟨i, h⟩) else none).isSome
    by_cases h : f.hom.toFun (some i) = none
    · rw [dif_pos h, h]
      simp
    · rw [dif_neg h, Option.isSome_none, Ne, Bool.eq_false_iff, Ne, Option.isSome_iff_ne_none]
      exact fun h' => h' h

/-- The source's setting. Over an ∞-operad `q` an inert transformation of diagrams indexed by a
point is split: its component `e` lies over an inert map `f`, the inert map `g` that keeps the
points forgotten by `f` has a `q`-coCartesian lift with the source of `e`, and this lift is the
component of a complement. -/
theorem isSplitInert_of_isInfinityOperad {q : O ⟶ finPointedNerve.{u}} (hq : IsInfinityOperad q)
    (α : Δ[0] ⊗ Δ[1] ⟶ O) (hα : IsInertNatTrans q α) : IsSplitInert q α := by
  have hk : ∀ k : (Δ[0] : SSet.{u}) _⦋0⦌, k = yonedaEquiv (𝟙 Δ[0]) := fun k =>
    stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨c, g, hfg⟩ := exists_isSplitting _ (hα (yonedaEquiv (𝟙 Δ[0]))).1
  obtain ⟨e', hsrc, hover, hcocart⟩ := hq.2.1
    (O.δ 1 (natTransComponent α (yonedaEquiv (𝟙 Δ[0])))) (ULift.up (ComposableArrows.mk₁ g))
    hfg.2.1 (by
      rw [SSet.δ_naturality_apply]
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  refine ⟨snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e', ?_, hα, fun k => ?_, fun k => ?_⟩
  · apply yonedaEquiv.injective
    rw [← Category.id_comp (ι₀ ≫ α), ← Category.id_comp (ι₀ ≫ snd Δ[0] Δ[1] ≫ _),
      yonedaEquiv_comp, yonedaEquiv_comp, ← (natTransComponent_δ α _).1,
      ← (natTransComponent_δ _ _).1, natTransComponent_snd_comp, hsrc]
  · rw [natTransComponent_snd_comp]
    refine ⟨?_, hcocart⟩
    rw [hover]
    exact hfg.2.1
  · rw [hk k, natTransComponent_snd_comp]
    exact ⟨_, _, _, _, g, hfg, ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm), hover⟩

/-- The source's setting, as a characterisation: over an ∞-operad a transformation of diagrams
indexed by a point is split inert exactly when it is inert. -/
theorem isSplitInert_iff_isInertNatTrans_of_isInfinityOperad {q : O ⟶ finPointedNerve.{u}}
    (hq : IsInfinityOperad q) (α : Δ[0] ⊗ Δ[1] ⟶ O) : IsSplitInert q α ↔ IsInertNatTrans q α :=
  ⟨isInertNatTrans_of_isSplitInert, isSplitInert_of_isInfinityOperad hq α⟩

/-- Wider than the source, which fixes an ∞-operad. The inclusion of the endomorphisms of `⟨1⟩`
into `N(Fin∗)` is not an ∞-operad: over it the identity transformation of a point is inert and
not split, which does not happen over an ∞-operad. -/
theorem not_isInfinityOperad_fullAt_ι :
    ¬ IsInfinityOperad (Subcomplex.fullAt (finStarVertex.{u} 1)).ι := fun hq =>
  not_isSplitInert_fullAt_ι (K := Δ[0])
    (yonedaEquiv.symm ⟨finStarVertex 1, (Subcomplex.mem_fullAt_iff _ _).2 fun φ => by
      obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
      exact Functor.map_id_apply _ _ _⟩) (yonedaEquiv (𝟙 Δ[0]))
    (isSplitInert_of_isInfinityOperad hq _ (isInertNatTrans_fullAt_ι _))

/-- The coCartesian clause decides. Over the projection `Δ[1] ⊗ N(Fin∗) ⟶ N(Fin∗)` take the
transformation over a point with component `(0 → 1, id_⟨n⟩)`. Its image in `N(Fin∗)`, with
component `id_⟨n⟩`, is split inert over the commutative operad; the transformation itself is
not split inert, since its component is not coCartesian for the projection. -/
theorem not_isSplitInert_snd (n : ℕ) :
    IsSplitInert (𝟙 _) (lift (snd Δ[0] Δ[1]) (const (finStarVertex.{u} n)) ≫
        snd Δ[1] finPointedNerve.{u}) ∧
      ¬ IsSplitInert (snd Δ[1] finPointedNerve.{u})
        (lift (snd Δ[0] Δ[1]) (const (finStarVertex n))) := by
  refine ⟨?_, fun h => not_isInertNatTrans_snd n (isInertNatTrans_of_isSplitInert h)⟩
  rw [lift_snd]
  refine isSplitInert_of_isInfinityOperad SymmetricMonoidalQCat.isSymmetricMonoidal_id.2 _
    ((isInertNatTrans_id_iff _).2 fun k => ?_)
  have hc : natTransComponent (const (finStarVertex.{u} n) : Δ[0] ⊗ Δ[1] ⟶ _) k =
      finStarEdge (𝟙 (FinPointed.of n)) := by
    rw [← comp_const (fst Δ[0] Δ[1]) (finStarVertex.{u} n), natTransComponent_fst_comp]
    exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)
  rw [hc]
  exact fun j => ⟨some j, rfl, fun _ h => h⟩

end SSet.SplitInertSanity

namespace SSet.AlgebraExamples

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HornStdSimplex

/-- The inert map `⟨2⟩ → ⟨1⟩` forgetting the point `2`, as an edge of `N(Fin∗)`. -/
abbrev rho : finPointedNerve.{u} _⦋1⦌ := finStarEdge (FinPointed.proj 2 0)

/-- The underlying map of pointed sets of `rho` is not injective. -/
theorem not_injective_proj : ¬ Function.Injective (FinPointed.proj 2 0).hom.toFun := fun h =>
  absurd (h (show (FinPointed.proj 2 0).hom.toFun (some 1) = (FinPointed.proj 2 0).hom.toFun none
    from by decide)) (by simp)

/-- The edge `(ρ, ρ)` of `N(Fin∗) ⊗ N(Fin∗)` is not coCartesian for the second projection: a
filler of the horn with edges `(ρ, ρ)` and `(id, ρ)` would factor the identity of `⟨2⟩` through
`ρ`. -/
theorem not_isCocartesianEdge_rho_rho :
    ¬ IsCocartesianEdge (snd finPointedNerve.{u} finPointedNerve.{u})
      ((lift (𝟙 _) (𝟙 _) : finPointedNerve.{u} ⟶ _).app _ rho) := by
  intro hc
  set a : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} := yonedaEquiv.symm rho with ha
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ a = const (finStarVertex.{u} 2) := by
    rw [ha, stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]
    exact congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have hw : stdSimplex.δ (1 : Fin 2) ≫ lift a a =
      stdSimplex.δ (1 : Fin 2) ≫ lift (const (finStarVertex.{u} 2)) a := by
    rw [comp_lift, comp_lift, hδ, comp_const]
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (snd _ _)
      (SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ a) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, lift_snd, CosimplicialObject.δ,
        ← Category.assoc]
      erw [← Functor.map_comp]
      rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ from by
        ext i : 3
        fin_cases i <;> rfl]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, lift_snd, CosimplicialObject.δ,
        ← Category.assoc]
      erw [← Functor.map_comp]
      rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ from by
        ext i : 3
        fin_cases i <;> rfl]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, ha]
        apply yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp, comp_lift, Category.comp_id]) sq
  obtain ⟨s, hs⟩ : ∃ s, l ≫ fst _ _ = yonedaEquiv.symm s :=
    ⟨_, (yonedaEquiv.symm_apply_apply _).symm⟩
  have h₂ : finPointedNerve.{u}.δ (2 : Fin 3) s = rho := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs]
    have := congrArg (fun φ => horn₂₀.ι₀₁ ≫ φ ≫ fst _ _) hl
    rwa [Category.assoc, horn.ι_ι_assoc, horn₂₀.isPushout.inl_desc_assoc, lift_fst] at this
  have h₁ : finPointedNerve.{u}.δ (1 : Fin 3) s = finStarEdge (𝟙 (FinPointed.of 2)) := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs]
    have := congrArg (fun φ => horn₂₀.ι₀₂ ≫ φ ≫ fst _ _) hl
    rw [Category.assoc, horn.ι_ι_assoc, horn₂₀.isPushout.inr_desc_assoc, lift_fst] at this
    rw [this]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)
  have i₂ : ¬ Function.Injective (finPointedNerve.{u}.δ (2 : Fin 3) s).down.hom.hom.toFun := by
    rw [h₂]
    exact not_injective_proj
  have i₁ : Function.Injective (finPointedNerve.{u}.δ (1 : Fin 3) s).down.hom.hom.toFun := by
    rw [h₁]
    exact fun _ _ h => h
  apply i₂
  let S : ComposableArrows FinPointed 2 := s.down
  change Function.Injective (S.map' 0 2).hom.toFun at i₁
  change Function.Injective (S.map' 0 1).hom.toFun
  rw [S.map'_comp 0 1 2] at i₁
  exact fun x y h => i₁ (congrArg (S.map' 1 2).hom.toFun h)

/-- The diagonal is a map over `N(Fin∗)` from the commutative operad to `N(Fin∗) ⊗ N(Fin∗)`
that is no algebra: it carries the inert `ρ` to an edge that is not coCartesian. -/
theorem diag_not_mem_inertPreservingFunctors :
    ∃ v : (relativeFunctorSpace (𝟙 finPointedNerve.{u})
        (snd finPointedNerve.{u} finPointedNerve.{u})) _⦋0⦌,
      relativeFunctorSpace.toHom v = lift (𝟙 _) (𝟙 _) ∧
      v ∉ (inertPreservingFunctors (𝟙 finPointedNerve.{u}) (snd _ _)).obj (op ⦋0⦌) := by
  obtain ⟨v, hv, -⟩ := relativeFunctorSpace.existsUnique_toHom
    (f := 𝟙 finPointedNerve.{u}) (q := snd finPointedNerve.{u} finPointedNerve.{u})
    (lift (𝟙 _) (𝟙 _)) (lift_snd _ _)
  refine ⟨v, hv, fun h => not_isCocartesianEdge_rho_rho ?_⟩
  have h' := (mem_edgePreservingFunctors_iff v).1 h rho
    ⟨isSplitting_proj.1,
      fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩⟩
  rw [hv] at h'
  exact h'.2

/-- The commutative algebras: the identity of the commutative operad, which also has edges that
are not inert, and, at each vertex `x` of `Δ[1]`, the section `(x, id)` of
`Δ[1] ⊗ N(Fin∗) ⟶ N(Fin∗)` are algebras. -/
theorem exists_mem_inertPreservingFunctors (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (∃ v : (relativeFunctorSpace (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})) _⦋0⦌,
      relativeFunctorSpace.toHom v = 𝟙 _ ∧
      v ∈ (inertPreservingFunctors (𝟙 finPointedNerve.{u}) (𝟙 _)).obj (op ⦋0⦌) ∧
      ¬ IsInertOver (𝟙 finPointedNerve.{u}) (finStarEdge (FinPointed.fold 2))) ∧
    ∃ v : (relativeFunctorSpace (𝟙 finPointedNerve.{u})
        (snd (Δ[1] : SSet.{u}) finPointedNerve.{u})) _⦋0⦌,
      relativeFunctorSpace.toHom v = lift (const x) (𝟙 _) ∧
      v ∈ (inertPreservingFunctors (𝟙 finPointedNerve.{u}) (snd _ _)).obj (op ⦋0⦌) := by
  obtain ⟨v, hv, -⟩ := relativeFunctorSpace.existsUnique_toHom
    (f := 𝟙 finPointedNerve.{u}) (q := 𝟙 finPointedNerve.{u}) (𝟙 _) (Category.id_comp _)
  obtain ⟨w, hw, -⟩ := relativeFunctorSpace.existsUnique_toHom
    (f := 𝟙 finPointedNerve.{u}) (q := snd (Δ[1] : SSet.{u}) finPointedNerve.{u})
    (lift (const x) (𝟙 _)) (lift_snd _ _)
  refine ⟨⟨v, hv, (mem_edgePreservingFunctors_iff v).2 fun e he => by rw [hv]; exact he,
    fun h => SplitInertSanity.not_inert_fold h.1⟩, w, hw,
    (mem_edgePreservingFunctors_iff w).2 fun e he => ?_⟩
  rw [hw]
  refine ⟨he.1, isCocartesianEdge_snd _ ?_⟩
  rfl

/-- The unit algebra in the monoid `({⊥, ⊤}, ∨)`: every `⟨n⟩` goes to the empty set of points. -/
def orUnitFunctor : FinPointed ⥤ SymmetricMonoidalQCat.OrNerve.OrE where
  obj n := SymmetricMonoidalQCat.OrNerve.mkE n (∅ : Set (Fin n))
  map f := ⟨f, by
    change {j | ∃ i ∈ (∅ : Set _), _} = (∅ : Set _)
    simp⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The map of nerves of `orUnitFunctor`. -/
def orUnit : finPointedNerve.{0} ⟶ nerve SymmetricMonoidalQCat.OrNerve.OrE where
  app _ := TypeCat.ofHom fun L => L.down ⋙ orUnitFunctor
  naturality _ _ _ := rfl

/-- Algebras in an ∞-operad that is no point over `N(Fin∗)`. In the ∞-operad of the monoid
`({⊥, ⊤}, ∨)` the unit is an algebra of the commutative operad, and this operad has two different
algebras in itself, the identity and the one with all values the unit. -/
theorem exists_ne_mem_inertPreservingFunctors :
    (∃ u : (relativeFunctorSpace (𝟙 finPointedNerve.{0})
        SymmetricMonoidalQCat.OrNerve.orProj) _⦋0⦌,
      relativeFunctorSpace.toHom u = orUnit ∧
      u ∈ (inertPreservingFunctors (𝟙 _) SymmetricMonoidalQCat.OrNerve.orProj).obj (op ⦋0⦌)) ∧
    ∃ v w : (relativeFunctorSpace SymmetricMonoidalQCat.OrNerve.orProj
        SymmetricMonoidalQCat.OrNerve.orProj) _⦋0⦌,
      v ≠ w ∧
      v ∈ (inertPreservingFunctors SymmetricMonoidalQCat.OrNerve.orProj
        SymmetricMonoidalQCat.OrNerve.orProj).obj (op ⦋0⦌) ∧
      w ∈ (inertPreservingFunctors SymmetricMonoidalQCat.OrNerve.orProj
        SymmetricMonoidalQCat.OrNerve.orProj).obj (op ⦋0⦌) ∧
      relativeFunctorSpace.toHom v = 𝟙 _ ∧
      relativeFunctorSpace.toHom w = SymmetricMonoidalQCat.OrNerve.orProj ≫ orUnit := by
  have hsec : orUnit ≫ SymmetricMonoidalQCat.OrNerve.orProj = 𝟙 _ := by
    ext n L
    rfl
  have hmem : ∀ {O : SSet.{0}} (p : O ⟶ finPointedNerve.{0})
      (v : (relativeFunctorSpace p SymmetricMonoidalQCat.OrNerve.orProj) _⦋0⦌),
      v ∈ (inertPreservingFunctors p SymmetricMonoidalQCat.OrNerve.orProj).obj (op ⦋0⦌) :=
    fun p v => (mem_edgePreservingFunctors_iff v).2 fun e he =>
      ⟨by rw [← NatTrans.comp_app_apply, relativeFunctorSpace.toHom_comp]; exact he.1,
        SymmetricMonoidalQCat.OrNerve.isCocartesianEdge_orProj _⟩
  obtain ⟨u, hu, -⟩ := relativeFunctorSpace.existsUnique_toHom orUnit hsec
  obtain ⟨v, hv, -⟩ := relativeFunctorSpace.existsUnique_toHom
    (f := SymmetricMonoidalQCat.OrNerve.orProj) (q := SymmetricMonoidalQCat.OrNerve.orProj)
    (𝟙 _) (Category.id_comp _)
  obtain ⟨w, hw, -⟩ := relativeFunctorSpace.existsUnique_toHom
    (f := SymmetricMonoidalQCat.OrNerve.orProj) (q := SymmetricMonoidalQCat.OrNerve.orProj)
    (SymmetricMonoidalQCat.OrNerve.orProj ≫ orUnit)
    (by rw [Category.assoc, hsec, Category.comp_id])
  refine ⟨⟨u, hu, hmem _ u⟩, v, w, fun h => ?_, hmem _ v, hmem _ w, hv, hw⟩
  subst h
  have h := congrArg
    (fun φ : nerve SymmetricMonoidalQCat.OrNerve.OrE ⟶ nerve SymmetricMonoidalQCat.OrNerve.OrE =>
      (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SymmetricMonoidalQCat.OrNerve.mkE (FinPointed.of 1)
        (Set.univ : Set (Fin 1))))).obj 0) (hv.symm.trans hw)
  exact (Set.empty_ne_univ : (∅ : Set (Fin 1)) ≠ Set.univ) (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm

/-- The algebras are the maps of ∞-operads of the library's other model of `N(Fin∗)`, the nerve of
the category of finite sets and partial functions: a vertex lies in `Alg_O(P)` exactly when its
functor is such a map, the structure maps being read through `InfinityCat.nfinIso`. -/
theorem mem_inertPreservingFunctors_iff_isOperadMap {O C : SSet.{u}}
    (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u})
    (v : (relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (inertPreservingFunctors p q).obj (op ⦋0⦌) ↔
      InfinityCat.IsOperadMap (p ≫ InfinityCat.nfinIso.inv) (q ≫ InfinityCat.nfinIso.inv)
        (relativeFunctorSpace.toHom v) := by
  have key : ∀ {T : SSet.{u}} (r : T ⟶ finPointedNerve.{u}) (e : T _⦋1⦌),
      IsInertOver r e ↔ InfinityCat.IsInertEdgeOver (r ≫ InfinityCat.nfinIso.inv) e := by
    intro T r e
    obtain ⟨r', rfl⟩ : ∃ r' : T ⟶ InfinityCat.NFin.{u}, r' ≫ InfinityCat.nfinIso.hom = r :=
      ⟨r ≫ InfinityCat.nfinIso.inv, by simp⟩
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact and_congr (InfinityCat.inert_nfinIso_hom_iff (r'.app _ e))
      ⟨fun h => InfinityCat.isCoCartesianEdge_of_iso (Iso.refl T) InfinityCat.nfinIso
          (Category.id_comp _) h,
        fun h => InfinityCat.isCocartesianEdge_of_iso (Iso.refl T) InfinityCat.nfinIso
          (Category.id_comp _) h⟩
  rw [mem_inertPreservingFunctors_isInertOver_iff]
  refine and_congr ⟨fun h => by rw [← Category.assoc, h], fun h => ?_⟩
    (forall_congr' fun e => imp_congr (key p e) (key q _))
  rwa [← Category.assoc, cancel_mono] at h

/-- The two ∞-categories of algebras have the same objects: a vertex lies in `Alg_O(P)` exactly
when the vertex of its functor lies in `InfinityCat.operadAlgebras`. -/
theorem mem_inertPreservingFunctors_iff_mem_operadAlgebras {O C : SSet.{u}}
    (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u})
    (v : (relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (inertPreservingFunctors p q).obj (op ⦋0⦌) ↔
      InfinityCat.homVertexEquiv O C (relativeFunctorSpace.toHom v) ∈
        (InfinityCat.operadAlgebras (p ≫ InfinityCat.nfinIso.inv)
          (q ≫ InfinityCat.nfinIso.inv)).obj (op ⦋0⦌) :=
  (mem_inertPreservingFunctors_iff_isOperadMap p q v).trans
    (InfinityCat.homVertexEquiv_mem_operadAlgebras_iff _ _ _).symm

open MonoidalClosed

variable {A C K S : SSet.{u}}

/-- The functor at a vertex of a family `ψ : K ⟶ Fun_S(A, C)` is the transpose of `ψ`
restricted to that vertex. -/
theorem toHom_app_family {f : A ⟶ S} {q : C ⟶ S} (ψ : K ⟶ relativeFunctorSpace f q)
    (k : K _⦋0⦌) :
    relativeFunctorSpace.toHom (ψ.app _ k) =
      lift (𝟙 A) (const k) ≫ uncurry (ψ ≫ pullback.fst ((ihom A).map q) _) := by
  rw [relativeFunctorSpace.toHom, homOfVertex, ← NatTrans.comp_app_apply,
    ← yonedaEquiv_symm_comp, uncurry_natural_left, ← Category.assoc]
  congr 1

/-- Restricted to a vertex `k`, an edge `e` of `A` is read as `(e, s₀ k)`. -/
theorem lift_app_vertex (H : A ⊗ K ⟶ C) (k : K _⦋0⦌) (e : A _⦋1⦌) :
    (lift (𝟙 A) (const k) ≫ H).app _ e = H.app _ (e, K.σ 0 k) := by
  rw [NatTrans.comp_app_apply]
  refine congrArg (H.app _) (Prod.ext rfl ?_)
  change K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k = K.map (SimplexCategory.σ 0).op k
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]

/-- A map from `K` to `Map♭_S(X, Y)` is transposed to a map `X ⊗ K ⟶ Y` over `S` that is a map
of marked simplicial sets on `X × K♭`, whose marked edges are the `(e, degenerate edge)`. -/
theorem uncurry_edgePreservingFunctors {f : A ⟶ S} {q : C ⟶ S} {IA : A _⦋1⦌ → Prop}
    {IC : C _⦋1⦌ → Prop} (φ : K ⟶ (edgePreservingFunctors f q IA IC : SSet.{u})) :
    uncurry (φ ≫ (edgePreservingFunctors f q IA IC).ι ≫ pullback.fst ((ihom A).map q) _) ≫ q =
        fst A K ≫ f ∧
      ∀ e k, IA e → IC ((uncurry (φ ≫ (edgePreservingFunctors f q IA IC).ι ≫
        pullback.fst ((ihom A).map q) _)).app _ (e, K.σ 0 k)) := by
  refine ⟨?_, fun e k he => ?_⟩
  · rw [← uncurry_natural_right, Category.assoc, Category.assoc, pullback.condition]
    simp only [comp_const]
    rw [← comp_const (stdSimplex.isTerminalObj₀.from K),
      ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry,
      whiskerLeft_fst_assoc]
  · have h := (mem_edgePreservingFunctors_iff _).1 (φ.app _ k).2 e he
    rw [show (φ.app _ k).1 = (φ ≫ (edgePreservingFunctors f q IA IC).ι).app _ k from rfl,
      toHom_app_family, Category.assoc, lift_app_vertex] at h
    exact h

/-- The universal property `Hom(K, Map♭_S(X, Y)) ≅ Hom_S(X × K♭, Y)`: every map of marked
simplicial sets on `X × K♭` over `S` is the transpose of exactly one map from `K`. -/
theorem existsUnique_uncurry_edgePreservingFunctors {f : A ⟶ S} {q : C ⟶ S}
    {IA : A _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} (H : A ⊗ K ⟶ C) (hH : H ≫ q = fst A K ≫ f)
    (hE : ∀ e k, IA e → IC (H.app _ (e, K.σ 0 k))) :
    ∃! φ : K ⟶ (edgePreservingFunctors f q IA IC : SSet.{u}),
      uncurry (φ ≫ (edgePreservingFunctors f q IA IC).ι ≫ pullback.fst ((ihom A).map q) _) =
        H := by
  have hc : curry H ≫ (ihom A).map q = stdSimplex.isTerminalObj₀.from K ≫
      const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
    rw [← curry_natural_right, hH, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      ← curry_natural_left, whiskerLeft_fst_assoc]
  let ψ : K ⟶ relativeFunctorSpace f q := pullback.lift (curry H) _ hc
  have hψ : uncurry (ψ ≫ pullback.fst ((ihom A).map q) _) = H := by
    rw [pullback.lift_fst, uncurry_curry]
  have hle : Subcomplex.range ψ ≤ edgePreservingFunctors f q IA IC :=
    (range_le_edgePreservingFunctors_iff ψ).2 fun k e he => by
      rw [toHom_app_family, hψ, lift_app_vertex]
      exact hE e k he
  refine ⟨Subcomplex.lift ψ hle, ?_, fun φ hφ => ?_⟩
  · change uncurry _ = H
    rw [← Category.assoc, Subcomplex.lift_ι, hψ]
  · apply (cancel_mono (edgePreservingFunctors f q IA IC).ι).1
    rw [Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullback.lift_fst, ← hφ, curry_uncurry, Category.assoc]

/-- `Map♭`, not `Map♯`: with the degenerate edges marked, the nondegenerate edge of `Δ[1]` is
an edge of `Map♭(Δ[0]♭, Δ[1]♭)`, although its component at the point is not marked. -/
theorem exists_edge_component_not_marked :
    ∃ φ : (Δ[1] : SSet.{u}) ⟶ (edgePreservingFunctors
        (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (· ∈ Set.range ((Δ[0] : SSet.{u}).σ 0)) (· ∈ Set.range ((Δ[1] : SSet.{u}).σ 0)) :
          SSet.{u}),
      (uncurry (φ ≫ Subcomplex.ι _ ≫ pullback.fst _ _)).app (op ⦋1⦌)
          ((Δ[0] : SSet.{u}).σ 0 (yonedaEquiv (𝟙 _)), yonedaEquiv (𝟙 _)) ∉
        Set.range ((Δ[1] : SSet.{u}).σ 0) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_uncurry_edgePreservingFunctors
    (f := stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
    (q := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
    (IA := (· ∈ Set.range ((Δ[0] : SSet.{u}).σ 0)))
    (IC := (· ∈ Set.range ((Δ[1] : SSet.{u}).σ 0)))
    (snd Δ[0] Δ[1]) (stdSimplex.isTerminalObj₀.hom_ext _ _) fun e k _ => ⟨k, rfl⟩
  refine ⟨φ, ?_⟩
  rw [hφ]
  rintro ⟨v, hv⟩
  have h0 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋1⦌ => x 0) hv
  have h1 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋1⦌ => x 1) hv
  exact absurd (h0.symm.trans h1 : (0 : Fin 2) = 1) (by decide)

/-- `Map♭_S(X, Y)` is an ∞-category when `Y ⟶ S` is an inner fibration: it is a full subcomplex
of a fibre of `Fun(X, Y) ⟶ Fun(X, S)`. -/
theorem quasicategory_edgePreservingFunctors {f : A ⟶ S} {q : C ⟶ S} [InnerFibration q]
    (IA : A _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) :
    Quasicategory (edgePreservingFunctors f q IA IC : SSet.{u}) := by
  have : Quasicategory (relativeFunctorSpace f q) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.pullback_snd ((ihom A).map q) _ (mem_innerFibrations _)⟩
  refine ⟨fun n i σ₀ h0 hn => ?_⟩
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn
    (σ₀ ≫ (edgePreservingFunctors f q IA IC).ι)
  have hle : Subcomplex.range σ ≤ edgePreservingFunctors f q IA IC :=
    (range_le_edgePreservingFunctors_iff σ).2 fun y => by
      have hy : y ∈ (SSet.horn (n + 2) i).obj (op ⦋0⦌) := by
        rw [SSet.horn_obj_zero]; trivial
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hσ
      exact (mem_edgePreservingFunctors_iff _).1
        (h ▸ (σ₀.app (op ⦋0⦌) ⟨y, hy⟩).2)
  exact ⟨Subcomplex.lift σ hle, (cancel_mono (edgePreservingFunctors f q IA IC).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, hσ])⟩

/-- `Alg_O(P)` is an ∞-category when `P` is an ∞-operad. -/
theorem quasicategory_inertPreservingFunctors {O P : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    {q : P ⟶ finPointedNerve.{u}} (hq : IsInfinityOperad q) :
    Quasicategory (inertPreservingFunctors p q : SSet.{u}) := by
  have : InnerFibration q := ⟨hq.1⟩
  exact quasicategory_edgePreservingFunctors _ _

/-- Algebras between two different ∞-operads: the inclusion `E₀^⊗ ⟶ Comm^⊗` is an algebra,
and the unit of the monoid `({⊥, ⊤}, ∨)` gives an `E₀`-algebra and an associative algebra in the
∞-operad of that monoid. -/
theorem exists_inertPreservingFunctors_ezero_assoc :
    IsInfinityOperad (arrowsSubcomplex.{0} FinPointed.idle).ι ∧
    IsInfinityOperad SymmetricMonoidalQCat.OrNerve.orProj ∧
    Quasicategory (inertPreservingFunctors (arrowsSubcomplex.{0} FinPointed.idle).ι
      SymmetricMonoidalQCat.OrNerve.orProj : SSet.{0}) ∧
    (∃ v : (relativeFunctorSpace (arrowsSubcomplex.{0} FinPointed.idle).ι
        (𝟙 finPointedNerve.{0})) _⦋0⦌,
      relativeFunctorSpace.toHom v = (arrowsSubcomplex.{0} FinPointed.idle).ι ∧
      v ∈ (inertPreservingFunctors (arrowsSubcomplex.{0} FinPointed.idle).ι (𝟙 _)).obj
        (op ⦋0⦌)) ∧
    (∃ w : (relativeFunctorSpace (arrowsSubcomplex.{0} FinPointed.idle).ι
        SymmetricMonoidalQCat.OrNerve.orProj) _⦋0⦌,
      relativeFunctorSpace.toHom w = (arrowsSubcomplex.{0} FinPointed.idle).ι ≫ orUnit ∧
      w ∈ (inertPreservingFunctors (arrowsSubcomplex.{0} FinPointed.idle).ι
        SymmetricMonoidalQCat.OrNerve.orProj).obj (op ⦋0⦌)) ∧
    ∃ w : (relativeFunctorSpace assProj.{0} SymmetricMonoidalQCat.OrNerve.orProj) _⦋0⦌,
      relativeFunctorSpace.toHom w = assProj.{0} ≫ orUnit ∧
      w ∈ (inertPreservingFunctors assProj.{0} SymmetricMonoidalQCat.OrNerve.orProj).obj
        (op ⦋0⦌) := by
  have hsec : orUnit ≫ SymmetricMonoidalQCat.OrNerve.orProj = 𝟙 _ := by
    ext n L
    rfl
  have hmem : ∀ {O : SSet.{0}} (p : O ⟶ finPointedNerve.{0}), ∃ w : (relativeFunctorSpace p
      SymmetricMonoidalQCat.OrNerve.orProj) _⦋0⦌, relativeFunctorSpace.toHom w = p ≫ orUnit ∧
      w ∈ (inertPreservingFunctors p SymmetricMonoidalQCat.OrNerve.orProj).obj (op ⦋0⦌) := by
    intro O p
    obtain ⟨w, hw, -⟩ := relativeFunctorSpace.existsUnique_toHom (f := p)
      (q := SymmetricMonoidalQCat.OrNerve.orProj) (p ≫ orUnit)
      (by rw [Category.assoc, hsec, Category.comp_id])
    refine ⟨w, hw, (mem_edgePreservingFunctors_iff w).2 fun e he => ?_⟩
    rw [hw]
    refine ⟨?_, SymmetricMonoidalQCat.OrNerve.isCocartesianEdge_orProj _⟩
    rw [← NatTrans.comp_app_apply, Category.assoc, hsec, Category.comp_id]
    exact he.1
  obtain ⟨v, hv, -⟩ := relativeFunctorSpace.existsUnique_toHom
    (f := (arrowsSubcomplex.{0} FinPointed.idle).ι) (q := 𝟙 finPointedNerve.{0})
    (arrowsSubcomplex.{0} FinPointed.idle).ι (Category.comp_id _)
  have hor := SymmetricMonoidalQCat.OrNerve.isSymmetricMonoidal_orProj.2
  refine ⟨OperadBasicSanity.isInfinityOperad_ezero, hor, quasicategory_inertPreservingFunctors _ hor,
    ⟨v, hv, (mem_edgePreservingFunctors_iff v).2 fun e he => ?_⟩, hmem _, hmem _⟩
  rw [hv]
  exact ⟨he.1, fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩⟩

end SSet.AlgebraExamples
