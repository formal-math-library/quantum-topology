import Canon.DerivedGeometry.Derivation.AlgebraMaps
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.InfinityCat.ArrowsToFinal
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare
import Canon.Lemmas.LanglandsTheory.RightAdjointUnique
import Canon.Lemmas.FurtherNotions.DerivationExamples.StrictInitial
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Tests of the infinity-category of maps of animated algebras

* Its objects are the edges of the infinity-category of animated algebras, its maps are the
  squares, and it is an infinity-category.
* A map `A ⟶ B` of ordinary algebras is an object with source `A` and target `B`, and its maps to
  another one are the commutative squares.  The identities of `k[x]` and `k` join no two different
  points of the line.
* The identity of `k[x]` has an endomorphism that is not homotopic to its identity.
* A square is an equivalence exactly when it is so at the source and at the target, and every
  object is the end of one that is not.
* The map from `k` to the zero algebra has at most one map to any other object.  It is neither
  initial nor final.
-/

namespace DerivedGeometry.AlgebraMapsSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk homMk_comp_homMk homMk_id)

variable {k : Type u} [CommRing k]

/-- An object of the maps of algebras is a map of algebras, an edge. -/
theorem bijective_edge_of_map :
    Function.Bijective fun f : (animatedAlgebraMaps k) _⦋0⦌ =>
      (SSet.yonedaEquiv (SSet.homOfVertex f) : (animatedAlgebras k) _⦋1⦌) := by
  refine SSet.yonedaEquiv.bijective.comp ⟨fun f g h => ?_, fun F => ?_⟩
  · rw [← SSet.diagramVertex_homOfVertex_eq f, ← SSet.diagramVertex_homOfVertex_eq g, h]
  · exact ⟨_, SSet.homOfVertex_diagramVertex_eq F⟩

/-- A map between maps of algebras is a square of algebras. -/
theorem bijective_square_of_edge :
    Function.Bijective fun q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k =>
      (SSet.yonedaEquiv (curry q) : (animatedAlgebraMaps k) _⦋1⦌) :=
  SSet.yonedaEquiv.bijective.comp
    ⟨fun _ _ h => curry_injective h, fun g => ⟨uncurry g, curry_uncurry g⟩⟩

/-- The maps of algebras form an infinity-category. -/
theorem quasicategory_animatedAlgebraMaps : SSet.Quasicategory (animatedAlgebraMaps k) := by
  have := animatedAlgebras.quasicategory k
  infer_instance

variable (k) in
/-- The functor that takes a map of algebras to its source, for `i = 0`, or to its target. -/
noncomputable abbrev endpoint (i : Fin 2) : animatedAlgebraMaps k ⟶ animatedAlgebras k :=
  SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)

/-- A map of commutative algebras, as a map of animated algebras. -/
noncomputable abbrev ofHom {A B : CommAlgCat.{u} k} (f : A ⟶ B) : (animatedAlgebraMaps k) _⦋0⦌ :=
  SSet.diagramVertex (SSet.yonedaEquiv.symm (ofAlgebraEdge k f).edge)

/-- The source and the target of a map `A ⟶ B` of commutative algebras are `A` and `B`. -/
theorem endpoint_ofHom {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    (endpoint k 0).app _ (ofHom f) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A) ∧
      (endpoint k 1).app _ (ofHom f) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B) := by
  constructor
  · rw [SSet.evalAt_app_diagramVertex, SSet.yonedaEquiv_symm_app_vertex_zero, SSet.Edge.src_eq]
  · rw [SSet.evalAt_app_diagramVertex, SSet.yonedaEquiv_symm_app_vertex_one, SSet.Edge.tgt_eq]

/-- The composite of two maps of commutative algebras, in the homotopy category of animated
algebras. -/
theorem homMk_ofAlgebraEdge_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) :
    homMk (ofAlgebraEdge k f).toTruncated ≫ homMk (ofAlgebraEdge k g).toTruncated =
      homMk (ofAlgebraEdge k (f ≫ g)).toTruncated := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact homMk_map_comp (animatedAlgebras.ofAlgebraFunctor k) s

/-- The ends of a square of animated algebras, seen as a map between maps of algebras, and its
maps of sources and of targets are its four sides. -/
theorem ends_and_sides (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
    {e : (animatedAlgebraMaps k) _⦋1⦌} (he : SSet.yonedaEquiv (curry z) = e) :
    SSet.yonedaEquiv (SSet.homOfVertex ((animatedAlgebraMaps k).δ 1 e)) =
        z.app _ (unitSquareEdge 0 0 1 0).edge ∧
      SSet.yonedaEquiv (SSet.homOfVertex ((animatedAlgebraMaps k).δ 0 e)) =
        z.app _ (unitSquareEdge 0 1 1 1).edge ∧
      (endpoint k 0).app _ e = z.app _ (unitSquareEdge 0 0 0 1).edge ∧
      (endpoint k 1).app _ e = z.app _ (unitSquareEdge 1 0 1 1).edge := by
  subst he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_symm_app_vertex_zero, Equiv.symm_apply_apply, homOfVertex_curry,
      SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i <;> rfl
  · rw [← SSet.yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply, homOfVertex_curry,
      SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i <;> rfl
  · rw [← SSet.yonedaEquiv_comp, SSet.curry_comp_evalAt, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i <;> rfl
  · rw [← SSet.yonedaEquiv_comp, SSet.curry_comp_evalAt, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i <;> rfl

/-- **Maps between maps of commutative algebras are commutative squares.**  For `f : A ⟶ B` and
`g : C ⟶ D` two maps `a : A ⟶ C` and `b : B ⟶ D` are the sides of a map from `f` to `g` exactly
when the square commutes. -/
theorem exists_edge_ofHom_iff {A B C D : CommAlgCat.{u} k} (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C)
    (b : B ⟶ D) :
    (∃ e : SSet.Edge (ofHom f) (ofHom g),
      (endpoint k 0).app _ e.edge = (ofAlgebraEdge k a).edge ∧
        (endpoint k 1).app _ e.edge = (ofAlgebraEdge k b).edge) ↔ f ≫ b = a ≫ g := by
  have := animatedAlgebras.quasicategory k
  constructor
  · rintro ⟨e, ha, hb⟩
    let z := uncurry (SSet.yonedaEquiv.symm e.edge)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ends_and_sides z (e := e.edge)
      (by rw [curry_uncurry, Equiv.apply_symm_apply])
    rw [e.src_eq, SSet.homOfVertex_diagramVertex_eq, Equiv.apply_symm_apply] at h₁
    rw [e.tgt_eq, SSet.homOfVertex_diagramVertex_eq, Equiv.apply_symm_apply] at h₂
    let π := animatedAlgebras.piZero k
    let d := ((unitSquareEdge 0 0 1 1).map z).ofEq
      (((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
        ((congrArg _ h₁.symm).trans (ofAlgebraEdge k f).src_eq))
      (((unitSquareEdge 0 1 1 1).map z).tgt_eq.symm.trans
        ((congrArg _ h₂.symm).trans (ofAlgebraEdge k g).tgt_eq))
    have hd := (homEquiv_map_comp_of_compStruct z π (unitSquareTriangle 1 0) (ofAlgebraEdge k f)
        (ofAlgebraEdge k b) d h₁.symm (h₄.symm.trans hb) rfl).trans
      (homEquiv_map_comp_of_compStruct z π (unitSquareTriangle 0 1) (ofAlgebraEdge k a)
        (ofAlgebraEdge k g) d (h₃.symm.trans ha) h₂.symm rfl).symm
    obtain ⟨c, hc⟩ := exists_piZero_ofAlgebraFunctor_iso k
    rw [← cancel_epi (c A).hom, ← Category.assoc, ← hc f, Category.assoc, ← hc b, ← Category.assoc,
      hd, Category.assoc, hc g, ← Category.assoc, hc a, Category.assoc]
  · intro h
    obtain ⟨z, h₁, h₂, h₃, h₄⟩ := exists_square_of_homMk_eq (ofAlgebraEdge k f) (ofAlgebraEdge k b)
      (ofAlgebraEdge k a) (ofAlgebraEdge k g) (by
        rw [homMk_ofAlgebraEdge_comp, homMk_ofAlgebraEdge_comp, h])
    obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_and_sides z rfl
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv (curry z)) ?_ ?_, e₃.trans h₃, e₄.trans h₂⟩
    · rw [← SSet.diagramVertex_homOfVertex_eq ((animatedAlgebraMaps k).δ 1 _)]
      exact congrArg SSet.diagramVertex (SSet.yonedaEquiv.injective
        ((e₁.trans h₁).trans (Equiv.apply_symm_apply _ _).symm))
    · rw [← SSet.diagramVertex_homOfVertex_eq ((animatedAlgebraMaps k).δ 0 _)]
      exact congrArg SSet.diagramVertex (SSet.yonedaEquiv.injective
        ((e₂.trans h₄).trans (Equiv.apply_symm_apply _ _).symm))

/-- The point `x = a` of the line, as a map `k[x] ⟶ k`. -/
noncomputable abbrev pointHom (a : k) : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (Polynomial.aeval a)

/-- The identities of `k[x]` and of `k` are the sides of a map from the point `x = a` of the line to
the point `x = b` only if `a = b`. -/
theorem exists_edge_pointHom_iff (a b : k) :
    (∃ e : SSet.Edge (ofHom (pointHom a)) (ofHom (pointHom b)),
      (endpoint k 0).app _ e.edge = (ofAlgebraEdge k (𝟙 (CommAlgCat.of k (Polynomial k)))).edge ∧
        (endpoint k 1).app _ e.edge = (ofAlgebraEdge k (𝟙 (CommAlgCat.of k k))).edge) ↔ a = b := by
  rw [exists_edge_ofHom_iff, Category.comp_id, Category.id_comp]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) Polynomial.X
  exact (Polynomial.aeval_X a).symm.trans (h'.trans (Polynomial.aeval_X b))

/-- A map of algebras has endomorphisms that are not homotopic to the identity, such as `x ↦ 0` on
the identity of `k[x]`. -/
theorem exists_endomorphism_not_homotopic_id [Nontrivial k] :
    ∃ (f : (animatedAlgebraMaps k) _⦋0⦌) (e : SSet.Edge f f),
      ¬ Nonempty (SSet.Edge.CompStruct e (SSet.Edge.id f) (SSet.Edge.id f)) := by
  let P := CommAlgCat.of k (MvPolynomial (Fin 1) k)
  let a : P ⟶ P := CommAlgCat.ofHom (MvPolynomial.aeval fun _ => 0)
  obtain ⟨e, ha, -⟩ := (exists_edge_ofHom_iff (𝟙 P) (𝟙 P) a a).2
    ((Category.id_comp a).trans (Category.comp_id a).symm)
  refine ⟨_, e, fun ⟨t⟩ => ?_⟩
  have hid : (endpoint k 0).app _ (SSet.Edge.id (ofHom (𝟙 P))).edge =
      (ofAlgebraEdge k (𝟙 P)).edge := by
    rw [SSet.Edge.id_edge, SSet.σ_naturality_apply, (endpoint_ofHom (𝟙 P)).1, ofAlgebraEdge,
      nerve.edgeMk_id]
    exact (SSet.σ_naturality_apply _ _ _).symm
  have h := homEquiv_map_comp_of_compStruct (endpoint k 0) (animatedAlgebras.piZero k) t
    (ofAlgebraEdge k a) (ofAlgebraEdge k (𝟙 P)) (ofAlgebraEdge k (𝟙 P)) ha hid hid
  obtain ⟨c, hc⟩ := exists_piZero_ofAlgebraFunctor_iso k
  have ha' : a = 𝟙 P := by
    rw [← cancel_epi (c P).hom, ← hc a, ← hc (𝟙 P), ← h, Category.assoc, hc (𝟙 P), Category.comp_id]
  have h₀ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ha') (MvPolynomial.X 0)
  exact MvPolynomial.X_ne_zero (R := k) (0 : Fin 1) (h₀.symm.trans (MvPolynomial.aeval_X _ _))

/-- A map between maps of algebras is invertible exactly when it is so at both ends. -/
theorem isInvertibleEdge_maps_iff {f g : (animatedAlgebraMaps k) _⦋0⦌} (e : SSet.Edge f g) :
    (animatedAlgebraMaps k).IsInvertibleEdge e.edge ↔
      ∀ i : Fin 2, (animatedAlgebras k).IsInvertibleEdge ((endpoint k i).app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  refine ⟨fun h i => h.map fun I => (I.map (endpoint k i)).ofEq rfl,
    fun h => InfinityCat.isInvertibleEdge_of_components e fun v => ?_⟩
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  exact h i

/-- Every map of algebras over a nontrivial ring is the end of a square that is not an equivalence:
there is no strict initial object. -/
theorem exists_not_isInvertibleEdge_maps [Nontrivial k] (f : (animatedAlgebraMaps k) _⦋0⦌) :
    ∃ e : (animatedAlgebraMaps k) _⦋1⦌, (animatedAlgebraMaps k).δ 0 e = f ∧
      ¬ (animatedAlgebraMaps k).IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  let f' := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.homOfVertex f))
  obtain ⟨C, e, he⟩ := exists_edge_not_isInvertibleEdge ((animatedAlgebras k).δ 1 f'.edge)
  obtain ⟨d, ⟨σ⟩⟩ := InfinityCat.exists_compStruct e f'
  obtain ⟨z, -, -, h₃, h₄⟩ := exists_square_of_homMk_eq d (SSet.Edge.id _) e f'
    ((congrArg (homMk d.toTruncated ≫ ·) (homMk_id _)).trans
      ((Category.comp_id _).trans (homMk_comp_homMk σ.toTruncated).symm))
  obtain ⟨-, e₂, e₃, -⟩ := ends_and_sides z rfl
  refine ⟨SSet.yonedaEquiv (curry z), ?_, fun ⟨I⟩ => he ⟨(I.map (endpoint k 0)).ofEq
    (e₃.trans h₃)⟩⟩
  rw [← SSet.diagramVertex_homOfVertex_eq ((animatedAlgebraMaps k).δ 0 _),
    ← SSet.diagramVertex_homOfVertex_eq f]
  exact congrArg SSet.diagramVertex (SSet.yonedaEquiv.injective (e₂.trans h₄))

/-- A map of animated algebras between ordinary ones gives a map of algebras. -/
theorem nonempty_hom_of_edge {A B : CommAlgCat.{u} k}
    (e : SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B))) :
    Nonempty (A ⟶ B) := by
  obtain ⟨c, -⟩ := exists_piZero_ofAlgebraFunctor_iso k
  exact ⟨(c A).inv ≫ nerve.homEquiv (e.map (animatedAlgebras.piZero k)) ≫ (c B).hom⟩

/-- The map from `k` to the zero algebra has at most one map, up to homotopy, to any other map of
algebras.  It has none to the identity of `k`, and the identity of the zero algebra has none to
it. -/
theorem exists_rigid_map [Nontrivial k] : ∃ f g h : (animatedAlgebraMaps k) _⦋0⦌,
    (∀ (x : (animatedAlgebraMaps k) _⦋0⦌) (e e' : SSet.Edge f x),
      Nonempty (SSet.Edge.CompStruct e (SSet.Edge.id x) e')) ∧
    IsEmpty (SSet.Edge f g) ∧ IsEmpty (SSet.Edge h f) := by
  let K := CommAlgCat.of k k
  let Z := CommAlgCat.of k PUnit.{u + 1}
  let f : K ⟶ Z := CommAlgCat.ofHom (Algebra.ofId k PUnit)
  have hZK : IsEmpty (Z ⟶ K) := ⟨fun φ => zero_ne_one ((map_zero φ.hom).symm.trans
    ((congrArg φ.hom (Subsingleton.elim (0 : Z) 1)).trans (map_one φ.hom)))⟩
  refine ⟨ofHom f, ofHom (𝟙 K), ofHom (𝟙 Z), fun x e e' => ?_, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · have hZ : Subsingleton ((animatedAlgebras.piZeroChain
        ((endpoint k 1).app _ (ofHom f))).obj (0 : Fin 1)) := by
      rw [(endpoint_ofHom f).2]
      obtain ⟨c⟩ := nonempty_piZero_ofAlgebraFunctor_equiv Z
      exact c.subsingleton
    have hK : IsStronglyInitial ((endpoint k 0).app _ (ofHom f)) := by
      rw [(endpoint_ofHom f).1]
      exact isStronglyInitial_ofAlgebraFunctor_ground k
    obtain ⟨c⟩ := hK.nonempty_compStruct (e.map (endpoint k 0))
      ((SSet.Edge.id x).map (endpoint k 0)) (e'.map (endpoint k 0))
    exact LanglandsTheory.nonempty_compStruct_of_isFinalOver (isFinalOver_evalAt_zero
      (isStronglyFinal_of_subsingleton_piZero (subsingleton_piZero_of_edge
        (e.map (endpoint k 1)) hZ))) _ _ _ c
  · exact (nonempty_hom_of_edge ((e.map (endpoint k 1)).ofEq (endpoint_ofHom f).2
      (endpoint_ofHom (𝟙 K)).2)).elim hZK.false
  · exact (nonempty_hom_of_edge ((e.map (endpoint k 0)).ofEq (endpoint_ofHom (𝟙 Z)).1
      (endpoint_ofHom f).1)).elim hZK.false

end DerivedGeometry.AlgebraMapsSanity
