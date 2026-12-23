import Canon.AlgebraicTopology.Spectrum.Thom.Trivialization
import Canon.AlgebraicTopology.Spectrum.SModule.Central.Sanity
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  AugmentedSimplexCategory SSet

noncomputable section

namespace SSet.TrivializationSanity

/-- A simplicial operator `[0] ⟶ [0]` acts as the identity on vertices. -/
theorem map_zero_self (C : SSet.{w}) (f : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋0⦌) (x : C _⦋0⦌) :
    C.map f x = x := by
  rw [show f = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- The identity `c ⟶ c` (the degenerate edge) as a vertex of the slice `C_{/c}`. -/
def overSliceId (C : SSet.{w}) (c : C _⦋0⦌) : (C.overSlice c : SSet.{w}) _⦋0⦌ :=
  ⟨(C.σ 0 c : C _⦋1⦌), by
    have e : C.map (inr' ⦋0⦌ ⦋0⦌).op (C.map (SimplexCategory.σ 0).op c) = c :=
      (C.map_comp_apply (SimplexCategory.σ 0).op (inr' ⦋0⦌ ⦋0⦌).op c).symm.trans
        (map_zero_self C _ c)
    exact e⟩

/-- The identity vertex of `C_{/c}` lies over `c`. -/
theorem overSliceProj_overSliceId (C : SSet.{w}) (c : C _⦋0⦌) :
    (overSliceProj C c).app _ (overSliceId C c) = c :=
  (C.map_comp_apply (SimplexCategory.σ 0).op (inl' ⦋0⦌ ⦋0⦌).op c).symm.trans (map_zero_self C _ c)

/-- A map `f : C ⟶ D` with `f c = d` induces `C_{/c} ⟶ D_{/d}`. -/
def overSliceMap {C D : SSet.{w}} (f : C ⟶ D) {c : C _⦋0⦌} {d : D _⦋0⦌} (h : f.app _ c = d) :
    (C.overSlice c : SSet.{w}) ⟶ D.overSlice d where
  app n := TypeCat.ofHom fun σ ↦ ⟨f.app _ σ.1, by
    have hσ : C.map (inr' n.unop ⦋0⦌).op σ.1 = c := σ.2
    exact (NatTrans.naturality_apply f (inr' n.unop ⦋0⦌).op σ.1).symm.trans
      ((congrArg (f.app _) hσ).trans h)⟩
  naturality n m θ := by
    ext σ
    apply Subtype.ext
    exact NatTrans.naturality_apply f (SimplexCategory.joinZero.map θ.unop).op σ.1

/-- An isomorphism `e : C ≅ D` with `e c = d` induces `C_{/c} ≅ D_{/d}`. -/
def overSliceIso {C D : SSet.{w}} (e : C ≅ D) {c : C _⦋0⦌} {d : D _⦋0⦌} (h : e.hom.app _ c = d) :
    (C.overSlice c : SSet.{w}) ≅ D.overSlice d where
  hom := overSliceMap e.hom h
  inv := overSliceMap e.inv (by rw [← h]; exact congrArg (fun g : C ⟶ C => g.app _ c) e.hom_inv_id)
  hom_inv_id := by
    ext n σ
    apply Subtype.ext
    exact congrArg (fun g : C ⟶ C => g.app (Opposite.op (SimplexCategory.joinZero.obj n.unop)) σ.1)
      e.hom_inv_id
  inv_hom_id := by
    ext n σ
    apply Subtype.ext
    exact congrArg (fun g : D ⟶ D => g.app (Opposite.op (SimplexCategory.joinZero.obj n.unop)) σ.1)
      e.inv_hom_id

/-- Any two maps into `(Δ⁰)^op` agree (it is terminal). -/
theorem op_point_hom_ext {Z : SSet.{w}} (a b : Z ⟶ (Δ[0] : SSet.{w}).op) : a = b := by
  ext n z
  exact opObjEquiv.injective (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- The vertex of `(Δ⁰)^op`. -/
def opPoint : (Δ[0] : SSet.{w}).op _⦋0⦌ := opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)

/-- The constant-diagram map `D ⟶ Fun((Δ⁰)^op, D)` is an isomorphism, with inverse the
evaluation at the point. -/
def constIso (D : SSet.{w}) : D ≅ (ihom (Δ[0] : SSet.{w}).op).obj D where
  hom := curry (snd _ D)
  inv := evalAt D opPoint
  hom_inv_id := by
    unfold evalAt
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]
    simp only [lift_snd]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev]
    unfold evalAt
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (const opPoint) (snd (Δ[0] : SSet.{w}).op ((ihom (Δ[0] : SSet.{w}).op).obj D)) =
        𝟙 _ from CartesianMonoidalCategory.hom_ext _ _ (op_point_hom_ext _ _) (by simp),
      Category.id_comp]

/-- The degenerate edge of a vertex is an equivalence. -/
theorem isEquivalenceEdge_id (Y : SSet.{w}) (y : Y _⦋0⦌) :
    IsEquivalenceEdge (Edge.id y).edge := by
  unfold IsEquivalenceEdge
  have key : ∀ {A B : Arrow (Truncated.HomotopyCategory ((truncation 2).obj Y))},
      A = B → IsIso B.hom → IsIso A.hom := by
    rintro _ _ rfl h; exact h
  refine key (Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' (Edge.id y).edge).toTruncated
    (Truncated.Edge.id (X := (truncation 2).obj Y) y) rfl) ?_
  dsimp only [Arrow.mk_hom]
  erw [Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) y]
  exact IsIso.id _

/-- The degenerate edge `a ⟶ b` for equal vertices `a = b`. -/
def edgeOfEq {Y : SSet.{w}} {a b : Y _⦋0⦌} (h : a = b) : Edge a b :=
  Edge.mk (Edge.id a).edge (Edge.id a).src_eq ((Edge.id a).tgt_eq.trans h)

/-- The degenerate edge of an equality is an equivalence. -/
theorem isEquivalenceEdge_edgeOfEq {Y : SSet.{w}} {a b : Y _⦋0⦌} (h : a = b) :
    IsEquivalenceEdge (edgeOfEq h).edge :=
  isEquivalenceEdge_id Y a

/-- Post-composition `Fun(K, X) ⟶ Fun(K, Y)` sends the vertex `p` to `p ≫ q`. -/
theorem ihom_map_diagramVertex {K X Y : SSet.{w}} (p : K ⟶ X) (q : X ⟶ Y) :
    ((ihom K).map q).app _ (diagramVertex p) = diagramVertex (p ≫ q) := by
  unfold diagramVertex
  rw [← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- Evaluating the vertex `p` of `Fun(K, X)` at `k` gives `p(k)`. -/
theorem evalAt_diagramVertex {K X : SSet.{w}} (p : K ⟶ X) (k : K _⦋0⦌) :
    (evalAt X k).app _ (diagramVertex p) = p.app _ k := by
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  unfold evalAt
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
    ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc, lift_fst,
    yonedaEquiv_comp, yonedaEquiv_const]

/-- The vertex of the constant map `K ⟶ Y` at `y` is the constant diagram at `y`. -/
theorem diagramVertex_const {K Y : SSet.{w}} (y : Y _⦋0⦌) :
    diagramVertex (SSet.const y : K ⟶ Y) = (curry (snd K Y)).app _ y := by
  have h : (curry (snd K Y)).app _ y = yonedaEquiv (SSet.const y ≫ curry (snd K Y)) := by
    rw [yonedaEquiv_comp, yonedaEquiv_const]
  rw [h, ← curry_natural_left, whiskerLeft_snd, comp_const]
  unfold diagramVertex
  rw [comp_const]

/-- Every vertex of `Fun(K, X)` is the vertex of a map `K ⟶ X`. -/
theorem diagramVertex_surjective {K X : SSet.{w}} (v : ((ihom K).obj X) _⦋0⦌) :
    ∃ p : K ⟶ X, diagramVertex p = v := by
  refine ⟨lift (𝟙 K) (const v) ≫ (ihom.ev K).app X, ?_⟩
  have h : fst K Δ[0] ≫ lift (𝟙 K) (const v) = K ◁ (const v : Δ[0] ⟶ (ihom K).obj X) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  unfold diagramVertex
  rw [← Category.assoc, h, ← uncurry_eq, curry_uncurry, yonedaEquiv_const]

/-- Distinct maps `K ⟶ X` give distinct vertices of `Fun(K, X)`. -/
theorem diagramVertex_injective {K X : SSet.{w}} {p q : K ⟶ X}
    (h : diagramVertex p = diagramVertex q) : p = q := by
  have h' := congrArg (fun c => lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ c)
    (curry_injective (yonedaEquiv.injective h))
  simpa using h'

/-- Any two maps out of `A ⊗ B` with `A` having no simplices agree. -/
theorem hom_ext_of_isEmpty {A B Y : SSet.{w}} (hA : ∀ n, IsEmpty (A.obj n)) (a b : A ⊗ B ⟶ Y) :
    a = b := by
  ext n x
  exact (hA n).elim x.1

/-- Any two simplices of `Fun(A, Y)` agree when `A` has no simplices. -/
theorem ihom_obj_subsingleton {A Y : SSet.{w}} (hA : ∀ n, IsEmpty (A.obj n)) (k : ℕ)
    (s t : ((ihom A).obj Y) _⦋k⦌) : s = t := by
  apply yonedaEquiv.symm.injective
  rw [← curry_uncurry (yonedaEquiv.symm s), ← curry_uncurry (yonedaEquiv.symm t),
    hom_ext_of_isEmpty hA (uncurry (yonedaEquiv.symm s))]

end SSet.TrivializationSanity

namespace CoordinateFree.LSmashStructure.SAlgebra.TrivializationSanity

open ModInfinityCategory SSet.TrivializationSanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

/-- Agreement: the point-case `R-triv = R_{Δ⁰}-triv` is isomorphic to the categorical
`R-triv = R-line_{/R}` of §1 *over* `R-line`, i.e. compatibly with the two maps `ι`.
Catalogue: ht-not-notation-r-triv-for-the-terminal-object. -/
theorem pointTrivializedLines_iso_over :
    ∃ e : 𝓜.pointTrivializedLines ≅ 𝓜.trivializedLines,
      e.hom ≫ 𝓜.trivializedLinesForget = 𝓜.pointTrivializedLinesι := by
  refine ⟨(overSliceIso (c := 𝓜.unitLine) (d := 𝓜.trivialBundle Δ[0])
    (constIso (𝓜.lines : SSet)) rfl).symm, ?_⟩
  ext n σ
  exact (NatTrans.naturality_apply (evalAt (𝓜.lines : SSet) opPoint) (inl' n.unop ⦋0⦌).op
    σ.1).symm

/-- `R` with its identity trivialization, the base point of the point-case `R-triv`, lies
over `R` under the point-case `ι`.
Catalogue: ht-not-notation-r-triv-for-the-terminal-object. -/
theorem pointTrivializedLinesι_id :
    𝓜.pointTrivializedLinesι.app _ (overSliceId _ (𝓜.trivialBundle Δ[0])) = 𝓜.unitLine := by
  show (evalAt (𝓜.lines : SSet) opPoint).app _
    ((overSliceProj _ (𝓜.trivialBundle Δ[0])).app _ (overSliceId _ _)) = _
  rw [overSliceProj_overSliceId]
  exact congrArg (fun g => g.app (Opposite.op ⦋0⦌) 𝓜.unitLine)
    (constIso (𝓜.lines : SSet)).hom_inv_id

/-- The trivial bundle (constant at `R`) has a trivialization: the lift constant at `R`
with its identity trivialization.
Catalogue: ht-def-trivialization-of-a-map-to-r-line. -/
theorem trivialBundle_trivialization (X : SSet) :
    Nonempty (LineBundle.Trivialization (SSet.const 𝓜.unitLine : 𝓜.LineBundle X)) := by
  refine ⟨⟨SSet.const (overSliceId _ _), edgeOfEq ?_, isEquivalenceEdge_edgeOfEq _⟩⟩
  rw [const_comp]
  exact congrArg (fun y => diagramVertex (SSet.const (X := X.op) y))
    (overSliceProj_overSliceId _ _)

/-- Characterisation (converse): an equivalence `RX ⟶ f` in `Fun(X^op, R-line)` gives a
trivialization of `f`: the lift constant at `R` with its identity trivialization, and that
(in general non-degenerate) equivalence as the homotopy.
Catalogue: ht-def-trivialization-of-a-map-to-r-line. -/
theorem Trivialization.exists_of_edge_trivialBundle {X : SSet} (f : 𝓜.LineBundle X)
    (e : Edge (𝓜.trivialBundle X) (diagramVertex f)) (he : IsEquivalenceEdge e.edge) :
    ∃ t : LineBundle.Trivialization f, t.homotopy.edge = e.edge := by
  refine ⟨⟨SSet.const (overSliceId _ 𝓜.unitLine), Edge.mk e.edge (e.src_eq.trans ?_) e.tgt_eq,
    he⟩, rfl⟩
  rw [const_comp]
  refine Eq.symm ((congrArg (fun y => diagramVertex (SSet.const (X := X.op) y))
    (overSliceProj_overSliceId _ _)).trans ?_)
  rw [diagramVertex_const]
  rfl

/-- Characterisation (forward), stated and not proved: a bundle with a trivialization is
equivalent to the trivial bundle `RX`, by an equivalence `f ⟶ RX` in `Fun(X^op, R-line)`.
Catalogue: ht-def-trivialization-of-a-map-to-r-line. -/
def TrivializationImpliesEquivTrivialBundle : Prop :=
  ∀ (X : SSet) (f : 𝓜.LineBundle X), Nonempty (LineBundle.Trivialization f) →
    ∃ e : Edge (diagramVertex f) (𝓜.trivialBundle X), IsEquivalenceEdge e.edge

/-- Degenerate case: over the empty simplicial set every bundle has at most one trivialization
(`Fun(∅^op, -)` is a point).
Catalogue: ht-def-trivialization-of-a-map-to-r-line. -/
theorem trivialization_empty_subsingleton
    (f : 𝓜.LineBundle ((⊥ : (Δ[0] : SSet).Subcomplex) : SSet)) :
    Subsingleton (LineBundle.Trivialization f) := by
  have hE : ∀ n, IsEmpty ((((⊥ : (Δ[0] : SSet).Subcomplex) : SSet)).op.obj n) :=
    fun n => ⟨fun a => by simpa using (opObjEquiv a).2⟩
  constructor
  rintro ⟨l₁, h₁, e₁⟩ ⟨l₂, h₂, e₂⟩
  obtain rfl : l₁ = l₂ := by
    ext n a
    exact (hE n).elim a
  obtain rfl : h₁ = h₂ := Edge.ext (ihom_obj_subsingleton hE 1 _ _)
  rfl

/-- A strict factorization `g` of `f` through `ι` is a point of `Triv(f)`.
Catalogue: ht-def-space-of-trivializations-triv-f. -/
theorem diagramVertex_mem_trivializationSpace {X : SSet} {f : 𝓜.LineBundle X}
    (g : X.op ⟶ 𝓜.trivializedLines) (hg : g ≫ 𝓜.trivializedLinesForget = f) :
    diagramVertex g ∈ (LineBundle.trivializationSpace f).obj (Opposite.op ⦋0⦌) := by
  show (𝓜.trivializedLinesPostcomp X).app _ (diagramVertex g) ∈
    (Subcomplex.ofSimplex (diagramVertex f)).obj _
  rw [trivializedLinesPostcomp, ihom_map_diagramVertex, hg]
  exact Subcomplex.mem_ofSimplex_obj _

/-- Every point of `Triv(f)` is a strict factorization of `f` through `ι : R-triv ⟶ R-line`.
Catalogue: ht-def-space-of-trivializations-triv-f. -/
theorem exists_fac_of_mem_trivializationSpace {X : SSet} {f : 𝓜.LineBundle X}
    {v : ((ihom X.op).obj 𝓜.trivializedLines) _⦋0⦌}
    (hv : v ∈ (LineBundle.trivializationSpace f).obj (Opposite.op ⦋0⦌)) :
    ∃ g : X.op ⟶ 𝓜.trivializedLines, g ≫ 𝓜.trivializedLinesForget = f ∧ diagramVertex g = v := by
  obtain ⟨g, rfl⟩ := diagramVertex_surjective v
  refine ⟨g, diagramVertex_injective ?_, rfl⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hv
  rw [trivializedLinesPostcomp] at hφ
  rw [← ihom_map_diagramVertex, ← hφ]
  exact map_zero_self _ _ _

/-- Agreement of Definition 2.16 with (2.15): every point of `Triv(f)` is the lift of a
trivialization of `f` (with the identity homotopy).
Catalogue: ht-def-space-of-trivializations-triv-f. -/
theorem exists_trivialization_of_mem_trivializationSpace {X : SSet} {f : 𝓜.LineBundle X}
    {v : ((ihom X.op).obj 𝓜.trivializedLines) _⦋0⦌}
    (hv : v ∈ (LineBundle.trivializationSpace f).obj (Opposite.op ⦋0⦌)) :
    ∃ t : LineBundle.Trivialization f, diagramVertex t.lift = v := by
  obtain ⟨g, hg, rfl⟩ := exists_fac_of_mem_trivializationSpace 𝓜 hv
  exact ⟨⟨g, edgeOfEq (congrArg diagramVertex hg), isEquivalenceEdge_edgeOfEq _⟩, rfl⟩

/-- Degenerate case: over the empty simplicial set `Triv(f)` is all of `Fun(∅^op, R-triv)`, a
point (every simplex of `Fun(∅^op, R-line)` is a degeneracy of `f`).
Catalogue: ht-def-space-of-trivializations-triv-f. -/
theorem trivializationSpace_empty_eq_top
    (f : 𝓜.LineBundle ((⊥ : (Δ[0] : SSet).Subcomplex) : SSet)) :
    LineBundle.trivializationSpace f = ⊤ := by
  have hE : ∀ n, IsEmpty ((((⊥ : (Δ[0] : SSet).Subcomplex) : SSet)).op.obj n) :=
    fun n => ⟨fun a => by simpa using (opObjEquiv a).2⟩
  rw [eq_top_iff]
  rintro ⟨n⟩ s -
  induction n using SimplexCategory.rec with | _ k => ?_
  show (𝓜.trivializedLinesPostcomp _).app _ s ∈ (Subcomplex.ofSimplex (diagramVertex f)).obj _
  rw [ihom_obj_subsingleton hE k ((𝓜.trivializedLinesPostcomp _).app _ s)
    ((lineBundles 𝓜 _).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op (diagramVertex f))]
  exact ⟨_, rfl⟩

/-- Agreement: `Triv(f)` is isomorphic to the fibre `SSet.fiber ι_* f` (the pullback of `ι_*`
along the vertex `f : Δ⁰ ⟶ Fun(X^op, R-line)`), compatibly with the inclusions into
`Fun(X^op, R-triv)`.
Catalogue: ht-def-space-of-trivializations-triv-f. -/
theorem trivializationSpace_iso_fiber {X : SSet} (f : 𝓜.LineBundle X) :
    ∃ e : (LineBundle.trivializationSpace f : SSet) ≅
        SSet.fiber (𝓜.trivializedLinesPostcomp X) (diagramVertex f),
      e.hom ≫ Limits.pullback.fst _ _ = Subcomplex.ι _ := by
  have hT : (LineBundle.trivializationSpace f).ι ≫ 𝓜.trivializedLinesPostcomp X =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (diagramVertex f) := by
    ext ⟨n⟩ ⟨s, hs⟩
    induction n using SimplexCategory.rec with | _ k => ?_
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
    refine hφ.symm.trans ?_
    exact congrArg (fun ψ => (𝓜.lineBundles X).map ψ (diagramVertex f))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hF : Subcomplex.range (Limits.pullback.fst (𝓜.trivializedLinesPostcomp X)
      (SSet.const (X := Δ[0]) (diagramVertex f))) ≤ LineBundle.trivializationSpace f := by
    rintro n _ ⟨y, rfl⟩
    show (Limits.pullback.fst _ _ ≫ 𝓜.trivializedLinesPostcomp X).app _ y ∈
      (Subcomplex.ofSimplex (diagramVertex f)).obj _
    rw [Limits.pullback.condition]
    exact ⟨_, rfl⟩
  refine ⟨{ hom := Limits.pullback.lift _ _ hT
            inv := Subcomplex.lift _ hF
            hom_inv_id := ?_
            inv_hom_id := ?_ }, Limits.pullback.lift_fst _ _ _⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι,
      Limits.pullback.lift_fst, Category.id_comp]
  · refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Limits.pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]

end CoordinateFree.LSmashStructure.SAlgebra.TrivializationSanity

namespace CoordinateFree.TrivializationDegenerate

open LSmashStructure SAlgebra ModInfinityCategory SSet.TrivializationSanity CentralDegenerate

/-- Maps of modules over the trivial S-algebra are unique. -/
instance mod_subsingleton (M N : trivialSAlgebra.Mod) : Subsingleton (M ⟶ N) :=
  ⟨fun _ _ => InducedCategory.hom_ext (ModuleSpectrum.Hom.ext (Subsingleton.elim _ _))⟩

/-- Every map of modules over the trivial S-algebra is an isomorphism. -/
instance mod_isIso {M N : trivialSAlgebra.Mod} (f : M ⟶ N) : IsIso f :=
  ⟨⟨ObjectProperty.homMk ⟨algHom _ _, Subsingleton.elim _ _⟩,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Every map out of the nerve of trivial-S-algebra modules inverts weak equivalences. -/
theorem invertsWeakEquivalences {D : SSet} (F : nerve trivialSAlgebra.Mod ⟶ D) :
    InvertsWeakEquivalences trivialSAlgebra F := fun _ _ _ _ => inferInstance

/-- The degenerate `R`-mod: the nerve of modules over the trivial S-algebra, `loc = 𝟙`. -/
def modInfinityCategory : trivialSAlgebra.ModInfinityCategory where
  carrier := nerve trivialSAlgebra.Mod
  quasicategory := inferInstance
  loc := 𝟙 _
  inverts := invertsWeakEquivalences _
  full D _ := by
    rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact inferInstanceAs (𝟭 _).Full
  faithful D _ := by
    rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact inferInstanceAs (𝟭 _).Faithful
  essImage D _ G := by
    rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact iff_of_true ⟨_, ⟨Iso.refl _⟩⟩ (invertsWeakEquivalences _)

/-- Degenerate witness: the trivial bundle over `Δ⁰` in the degenerate `R`-mod, with the identity
trivialization. This is `trivialBundle_trivialization` at the trivial `LSmashStructure`.
Catalogue: ht-def-trivialization-of-a-map-to-r-line. -/
def witness :
    LineBundle.Trivialization
      (SSet.const modInfinityCategory.unitLine :
        modInfinityCategory.LineBundle Δ[0]) :=
  ⟨SSet.const (overSliceId _ _), edgeOfEq (by
    rw [const_comp]
    exact congrArg (fun y => diagramVertex (SSet.const (X := (Δ[0] : SSet).op) y))
      (overSliceProj_overSliceId _ _)), isEquivalenceEdge_edgeOfEq _⟩

end CoordinateFree.TrivializationDegenerate

