import Canon.InfinityCat.LeftProjectionMap
import Canon.InfinityCat.ProjectionMap.Sanity
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionFormula

/-!
# Tests of projection maps of left adjoints

For join-semilattices with the join as tensor product, a join-preserving map `φ` with lower
adjoint `lam` has at `M` and `N` the left projection map `lam (M ⊔ φ N) ≤ lam M ⊔ N`: it exists,
its two ends do not depend on the choices, and it is invertible exactly when the two elements are
equal.  So the left projection formula holds for the diagonal `{0 < 1} → {0 < 1}²`, whose lower
adjoint is the join, and fails for the first projection `{0 < 1}² → {0 < 1}`.  For the identity
functor of sets with disjoint union, which is not thin, left projection maps are bijections.

In general the formula does not depend on the chosen left adjoint; it holds for equivalences and
for functors whose source has duals, and passes to composites.
-/

namespace InfinityCat.LeftProjectionMapSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SymmetricMonoidalInfinityCategory JoinFam ProjectionMapSanity

universe w

variable {L L' : Type w} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- A lower adjoint of a join-preserving map is left adjoint to its functor of underlying
infinity-categories. -/
theorem nonempty_lowerAdjunction {φ : L →o L'} {lam : L' →o L} (gc : GaloisConnection lam φ)
    (h0 : φ ⊥ = ⊥) (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    Nonempty (Adjunction (upperMap lam)
      (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))) := by
  rw [← underlyingFunctor_eq φ h0 h2]
  let a : Adjunction (nerveQCatMap (memberMap lam)) (nerveQCatMap (memberMap φ)) :=
    { unit := nerveHomotopy (memberAdjunction gc).unit
      counit := nerveHomotopy (memberAdjunction gc).counit
      ι₀_unit := ι₀_nerveHomotopy _
      ι₁_unit := ι₁_nerveHomotopy _
      ι₀_counit := ι₀_nerveHomotopy _
      ι₁_counit := ι₁_nerveHomotopy _
      left_triangle := (exists_prisms_of_adjunction (memberAdjunction gc)).1
      right_triangle := (exists_prisms_of_adjunction (memberAdjunction gc)).2 }
  obtain ⟨b⟩ := Adjunction.nonempty_comp
    (Adjunction.ofIso (ofUnderlying L') (toUnderlying L') (fibreIso (L := L') 1).inv_hom_id
      (fibreIso (L := L') 1).hom_inv_id) a
  obtain ⟨c⟩ := Adjunction.nonempty_comp b
    (Adjunction.ofIso (toUnderlying L) (ofUnderlying L) (fibreIso (L := L) 1).hom_inv_id
      (fibreIso (L := L) 1).inv_hom_id)
  exact ⟨c⟩

variable {φ : L →o L'} {lam : L' →o L} (gc : GaloisConnection lam φ) (h0 : φ ⊥ = ⊥)
  (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
  (adj : Adjunction (upperMap lam)
    (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2)))

/-- The component of the unit at an element is the inequality `a ≤ φ (lam a)`. -/
theorem exists_unit_eq (a : L') :
    ∃ h : a ≤ φ (lam a), ((TwoCells.componentEdge (f := 𝟙 _)
        (g := upperMap lam ≫ underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))
        adj.unit adj.ι₀_unit adj.ι₁_unit (pt a)).map
          (underlying (proj L')).ι).edge = ComposableArrows.mk₁ (pointHom h) := by
  have htgt : (upperMap lam ≫
      underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2)).hom.app _ (pt a) =
        pt (φ (lam a)) :=
    (congrArg ((underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2)).hom.app _)
      (upperMap_pt lam a)).trans (Subtype.ext (nerveMap_app_mk₀ (mapMonotone φ) (point (lam a))))
  let E := TwoCells.componentEdge (f := 𝟙 _)
    (g := upperMap lam ≫ underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))
    adj.unit adj.ι₀_unit adj.ι₁_unit (pt a)
  obtain ⟨h, he⟩ := exists_map_ι_eq (L := L') (a := a) (b := φ (lam a))
    (Edge.mk E.edge E.src_eq (E.tgt_eq.trans htgt))
  exact ⟨h, congrArg Edge.edge he⟩

/-- The two ends of a left projection map do not depend on the choices: they are the two joins. -/
theorem eq_of_isLeftProjectionMap {M : L'} {N : L} {P : (underlyingQCat (joinCat L')).obj _⦋0⦌}
    {Q : (underlyingQCat (joinCat L)).obj _⦋0⦌} {d : Edge ((upperMap lam).hom.app _ P) Q}
    (hd : IsLeftProjectionMap (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj (pt M) (pt N)
      d) :
    P = pt (M ⊔ φ N) ∧ Q = pt (lam M ⊔ N) := by
  obtain ⟨y, s₀, s₁, t', x, r₀, r₁, t, -, -, -, -, hD, hC, -⟩ := hd
  obtain ⟨p, rfl⟩ := exists_eq_pt P
  obtain ⟨q, rfl⟩ := exists_eq_pt Q
  have hN : (nerveMap (mapMonotone φ)).app _ (pt N).1 = (pt (φ N)).1 :=
    nerveMap_app_mk₀ (mapMonotone φ) (point N)
  exact ⟨congrArg pt (eq_sup_of_isTensorTriple (L := L') (r₀ := s₀)
      (r₁ := Edge.mk s₁.edge s₁.src_eq (s₁.tgt_eq.trans hN)) (t := t') hD),
    congrArg pt (eq_sup_of_isTensorTriple (L := L) (a := lam M)
      (r₀ := Edge.mk r₀.edge r₀.src_eq (r₀.tgt_eq.trans (congrArg Subtype.val (upperMap_pt lam M))))
      (r₁ := r₁) (t := t) hC)⟩

include gc in
/-- The inequality `lam (M ⊔ φ N) ≤ lam M ⊔ N` is a left projection map. -/
theorem exists_isLeftProjectionMap (M : L') (N : L) :
    ∃ d : Edge ((upperMap lam).hom.app _ (pt (M ⊔ φ N))) (pt (lam M ⊔ N)),
      IsLeftProjectionMap (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj (pt M) (pt N) d := by
  have hη : M ⊔ φ N ≤ φ (lam M ⊔ N) :=
    (sup_le_sup (gc.le_u_l M) le_rfl).trans (h2 _ _).ge
  have hle : lam (M ⊔ φ N) ≤ lam M ⊔ N := (gc _ _).2 hη
  obtain ⟨d, hd⟩ : ∃ d : Edge ((upperMap lam).hom.app _ (pt (M ⊔ φ N))) (pt (lam M ⊔ N)),
      d.edge = (ptEdge hle).edge :=
    ⟨Edge.mk (ptEdge hle).edge ((ptEdge hle).src_eq.trans (upperMap_pt lam _).symm)
      (ptEdge hle).tgt_eq, rfl⟩
  refine ⟨d, ?_⟩
  have hv : ∀ i j, (some i : Option (Fin 2)) = some j →
      ![M, φ N] i ≤ (fun a => φ (![lam M, N] a)) j := by
    intro i j h
    obtain rfl := Option.some_injective _ h
    fin_cases i
    · exact gc.le_u_l M
    · exact le_rfl
  let v : pair M (φ N) ⟶ (mapMonotone φ).obj (pair (lam M) N) := ⟨some, hv⟩
  let e : point (M ⊔ φ N) ⟶ (mapMonotone φ).obj (point (lam M ⊔ N)) := ⟨some, fun _ _ _ => hη⟩
  let c : pair M (φ N) ⟶ (mapMonotone φ).obj (point (lam M)) :=
    v ≫ (mapMonotone φ).map (fstHom (lam M) N)
  refine ⟨ComposableArrows.mk₀ (pair M (φ N)), nerve.edgeMk (fstHom M (φ N)),
    Edge.mk (nerve.edgeMk (sndHom M (φ N))).edge (nerve.edgeMk (sndHom M (φ N))).src_eq
      ((nerve.edgeMk (sndHom M (φ N))).tgt_eq.trans
        (nerveMap_app_mk₀ (mapMonotone φ) (point N)).symm),
    nerve.edgeMk (joinHom M (φ N)),
    ComposableArrows.mk₀ (pair (lam M) N),
    Edge.mk (nerve.edgeMk (fstHom (lam M) N)).edge (nerve.edgeMk (fstHom (lam M) N)).src_eq
      ((nerve.edgeMk (fstHom (lam M) N)).tgt_eq.trans
        (congrArg Subtype.val (upperMap_pt lam M).symm)),
    nerve.edgeMk (sndHom (lam M) N), nerve.edgeMk (joinHom (lam M) N),
    Edge.mk (nerve.edgeMk v).edge (nerve.edgeMk v).src_eq
      ((nerve.edgeMk v).tgt_eq.trans (nerveMap_app_mk₀ (mapMonotone φ) _).symm),
    Edge.mk (nerve.edgeMk c).edge (nerve.edgeMk c).src_eq
      ((nerve.edgeMk c).tgt_eq.trans ((nerveMap_app_mk₀ (mapMonotone φ) _).symm.trans
        (congrArg (fun z => (nerveMap (mapMonotone φ)).app _ (Subtype.val z))
          (upperMap_pt lam M).symm))),
    Edge.mk (nerve.edgeMk e).edge (nerve.edgeMk e).src_eq
      ((nerve.edgeMk e).tgt_eq.trans (nerveMap_app_mk₀ (mapMonotone φ) _).symm),
    Edge.mk (nerve.edgeMk (joinHom M (φ N) ≫ e)).edge (nerve.edgeMk _).src_eq
      ((nerve.edgeMk (joinHom M (φ N) ≫ e)).tgt_eq.trans
        (nerveMap_app_mk₀ (mapMonotone φ) _).symm),
    isTensorTriple_pair M (φ N), isTensorTriple_pair (lam M) N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (nerveMap_app_mk₁ (index L') v).trans
      (congrArg (fun s => s.edge) (nerve.edgeMk_id (FinPtd.of.{w} 2)))
  · obtain ⟨h, hh⟩ := exists_unit_eq h0 h2 adj M
    exact nonempty_compStruct_of_eq (fstHom M (φ N)) (pointHom h) c rfl hh rfl
      (funext fun i => by fin_cases i <;> rfl)
  · exact nonempty_compStruct_of_eq v ((mapMonotone φ).map (fstHom (lam M) N)) c rfl
      (nerveMap_app_mk₁ (mapMonotone φ) (fstHom (lam M) N)) rfl rfl
  · exact nonempty_compStruct_of_eq v ((mapMonotone φ).map (sndHom (lam M) N)) (sndHom M (φ N))
      rfl (nerveMap_app_mk₁ (mapMonotone φ) (sndHom (lam M) N)) rfl
      (funext fun i => by fin_cases i <;> rfl)
  · obtain ⟨h, hh⟩ := exists_unit_eq h0 h2 adj (M ⊔ φ N)
    have hd' : (((d.map (underlying (joinCat L).proj).ι).map (nerveMap (mapMonotone φ)))).edge =
        ComposableArrows.mk₁ ((mapMonotone φ).map (pointHom hle)) :=
      (congrArg ((nerveMap (mapMonotone φ)).app (op ⦋1⦌)) (congrArg Subtype.val hd)).trans
        (nerveMap_app_mk₁ (mapMonotone φ) (pointHom hle))
    exact nonempty_compStruct_of_eq (pointHom h) ((mapMonotone φ).map (pointHom hle)) e
      hh hd' rfl (funext fun i => rfl)
  · exact nonempty_compStruct_of_eq (joinHom M (φ N)) e (joinHom M (φ N) ≫ e) rfl rfl rfl rfl
  · exact nonempty_compStruct_of_eq v ((mapMonotone φ).map (joinHom (lam M) N))
      (joinHom M (φ N) ≫ e) rfl (nerveMap_app_mk₁ (mapMonotone φ) (joinHom (lam M) N)) rfl
      (funext fun i => by fin_cases i <;> rfl)

/-- A left projection map is invertible exactly when the two joins agree. -/
theorem isInvertibleEdge_leftProjectionMap_iff {M : L'} {N : L}
    {P : (underlyingQCat (joinCat L')).obj _⦋0⦌} {Q : (underlyingQCat (joinCat L)).obj _⦋0⦌}
    {d : Edge ((upperMap lam).hom.app _ P) Q}
    (hd : IsLeftProjectionMap (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj (pt M) (pt N)
      d) : IsInvertibleEdge d ↔ lam (M ⊔ φ N) = lam M ⊔ N := by
  obtain ⟨hP, hQ⟩ := eq_of_isLeftProjectionMap h0 h2 adj hd
  exact isInvertibleEdge_iff ((congrArg ((upperMap lam).hom.app _) hP).trans (upperMap_pt lam _))
    hQ d

include gc in
/-- The left projection formula holds exactly when `lam` commutes with joining with `φ`. -/
theorem satisfiesLeftProjectionFormula_iff :
    SatisfiesLeftProjectionFormula (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) adj ↔
      ∀ M N, lam (M ⊔ φ N) = lam M ⊔ N := by
  constructor
  · intro h M N
    obtain ⟨d, hd⟩ := exists_isLeftProjectionMap gc h0 h2 adj M N
    exact (isInvertibleEdge_leftProjectionMap_iff h0 h2 adj hd).1 ((h _ _).2 _ _ d hd)
  · intro h M N
    obtain ⟨M, rfl⟩ := exists_eq_pt M
    obtain ⟨N, rfl⟩ := exists_eq_pt N
    exact ⟨⟨_, _, exists_isLeftProjectionMap gc h0 h2 adj M N⟩, fun _ _ _ hd =>
      (isInvertibleEdge_leftProjectionMap_iff h0 h2 adj hd).2 (h M N)⟩

/-- The diagonal of truth values preserves joins. -/
theorem diagHom_sup : ∀ x y, diagHom (x ⊔ y) = diagHom x ⊔ diagHom y := by decide

/-- For the diagonal `{0 < 1} → {0 < 1}²` with lower adjoint the join the left projection formula
holds. -/
theorem exists_satisfiesLeftProjectionFormula_diag :
    ∃ adj : Adjunction (upperMap orHom)
        (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone diagHom rfl diagHom_sup)),
      SatisfiesLeftProjectionFormula
        (isSymmetricMonoidalFunctor_mapMonotone diagHom rfl diagHom_sup) adj := by
  obtain ⟨adj⟩ := nonempty_lowerAdjunction galoisConnection_orHom rfl diagHom_sup
  exact ⟨adj, (satisfiesLeftProjectionFormula_iff galoisConnection_orHom rfl diagHom_sup adj).2
    (by decide)⟩

/-- The first of a pair of truth values. -/
def fstBool : Bool × Bool →o Bool := OrderHom.fst

/-- The pair of a truth value and the least one. -/
def inlBool : Bool →o Bool × Bool where
  toFun x := (x, false)
  monotone' := by decide

/-- The inclusion of the first factor is lower adjoint to the first projection. -/
theorem galoisConnection_inlBool : GaloisConnection inlBool fstBool := by
  unfold GaloisConnection
  decide

/-- For the first projection `{0 < 1}² → {0 < 1}` the left projection formula fails: its lower
adjoint forgets the second member of `N`. -/
theorem not_satisfiesLeftProjectionFormula_fst
    (adj : Adjunction (upperMap inlBool)
      (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone fstBool rfl fun _ _ => rfl))) :
    ¬ SatisfiesLeftProjectionFormula
      (isSymmetricMonoidalFunctor_mapMonotone fstBool rfl fun _ _ => rfl) adj := fun h =>
  absurd ((satisfiesLeftProjectionFormula_iff galoisConnection_inlBool rfl (fun _ _ => rfl) adj).1 h
    false (false, true)) (by decide)

/-- The adjunction of the first projection exists, so the failure is not vacuous. -/
theorem nonempty_adjunction_fst :
    Nonempty (Adjunction (upperMap inlBool)
      (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone fstBool rfl fun _ _ => rfl))) :=
  nonempty_lowerAdjunction galoisConnection_inlBool rfl fun _ _ => rfl

/-- The map from the truth values to the one-element semilattice. -/
def toPoint : Bool →o PUnit.{1} where
  toFun _ := ⟨⟩
  monotone' _ _ _ := le_rfl

/-- The least truth value. -/
def ofPoint : PUnit.{1} →o Bool where
  toFun _ := false
  monotone' _ _ _ := le_rfl

/-- The least truth value is lower adjoint to the map to the point. -/
theorem galoisConnection_ofPoint : GaloisConnection ofPoint toPoint :=
  fun _ b => ⟨fun _ => le_rfl, fun _ => Bool.false_le b⟩

/-- For the functor from the truth values to the point the left projection formula fails, though
over the point every map is an equivalence: `L (M ⊗ R N)` is `0` and `L M ⊗ N` is `N`. -/
theorem exists_not_satisfiesLeftProjectionFormula_toPoint :
    ∃ adj : Adjunction (upperMap ofPoint)
        (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone toPoint rfl fun _ _ => rfl)),
      ¬ SatisfiesLeftProjectionFormula
        (isSymmetricMonoidalFunctor_mapMonotone toPoint rfl fun _ _ => rfl) adj := by
  obtain ⟨adj⟩ := nonempty_lowerAdjunction galoisConnection_ofPoint rfl fun _ _ => rfl
  exact ⟨adj, fun h => absurd ((satisfiesLeftProjectionFormula_iff galoisConnection_ofPoint rfl
    (fun _ _ => rfl) adj).1 h ⟨⟩ true) (by decide)⟩

/-! ### All symmetric monoidal functors -/

section General

universe u

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g)

/-- The left projection formula does not depend on the chosen left adjoint. -/
theorem satisfiesLeftProjectionFormula_congr {L L' : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction L (underlyingFunctor hf)) (adj' : Adjunction L' (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj ↔ SatisfiesLeftProjectionFormula hf adj' :=
  Operators.satisfiesLeftProjectionFormula_congr hf adj adj'

/-- An equivalence satisfies the left projection formula. -/
theorem satisfiesLeftProjectionFormula_of_isEquivalence
    (h : InfinityCat.IsEquivalence (underlyingMap f hf.1))
    {L : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction L (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj :=
  Operators.satisfiesLeftProjectionFormula_of_isEquivalence hf h adj

/-- The identity is a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor_id (C : SymmetricMonoidalInfinityCategory.{u}) :
    IsSymmetricMonoidalFunctor C C (𝟙 C.total) :=
  ⟨Category.id_comp _, fun _ he => he⟩

/-- The identity functor satisfies the left projection formula. -/
theorem satisfiesLeftProjectionFormula_id (C : SymmetricMonoidalInfinityCategory.{u})
    {L : underlyingQCat C ⟶ underlyingQCat C}
    (adj : Adjunction L (underlyingFunctor (isSymmetricMonoidalFunctor_id C))) :
    SatisfiesLeftProjectionFormula (isSymmetricMonoidalFunctor_id C) adj :=
  satisfiesLeftProjectionFormula_of_isEquivalence _
    (by
      have h : underlyingMap (𝟙 C.total) (isSymmetricMonoidalFunctor_id C).1 = 𝟙 _ :=
        (cancel_mono (underlying C.proj).ι).1 (by simp [underlyingMap])
      rw [h]
      exact isEquivalence_of_isIso _) adj

/-- A composite of two functors that satisfy the left projection formula satisfies it. -/
theorem satisfiesLeftProjectionFormula_comp (hfg : IsSymmetricMonoidalFunctor C E (f ≫ g))
    {L : underlyingQCat D ⟶ underlyingQCat C} {adj : Adjunction L (underlyingFunctor hf)}
    {L' : underlyingQCat E ⟶ underlyingQCat D} {adj' : Adjunction L' (underlyingFunctor hg)}
    {L'' : underlyingQCat E ⟶ underlyingQCat C} (adj'' : Adjunction L'' (underlyingFunctor hfg))
    (h : SatisfiesLeftProjectionFormula hf adj) (h' : SatisfiesLeftProjectionFormula hg adj') :
    SatisfiesLeftProjectionFormula hfg adj'' :=
  Operators.satisfiesLeftProjectionFormula_comp hf hg hfg adj'' h h'

/-- If every object of the source has a dual, as for modules of finite rank over a ring, the left
projection formula holds. -/
theorem satisfiesLeftProjectionFormula_of_isDualisable
    (hC : ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌, IsDualisable C.proj x)
    {L : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction L (underlyingFunctor hf)) :
    SatisfiesLeftProjectionFormula hf adj :=
  Operators.satisfiesLeftProjectionFormula_of_isDualisable hf hC adj

end General

/-! ### Sets with disjoint union -/

/-- The identity functor of sets is its own left adjoint, with constant unit and counit. -/
noncomputable def setIdLeftAdjunction :
    Adjunction (𝟙 (underlyingQCat setCat)) (underlyingFunctor isSymmetricMonoidalFunctor_setId) :=
  Adjunction.ofIso _ _
    ((Category.id_comp _).trans
      ((cancel_mono (underlying setCat.proj).ι).1 (by simp [underlyingMap])))
    ((Category.comp_id _).trans
      ((cancel_mono (underlying setCat.proj).ι).1 (by simp [underlyingMap])))

/-- The unit of the identity adjunction of sets has identities as components. -/
theorem componentEdge_unit_setId (T : Type) (z : (underlyingQCat setCat).obj _⦋0⦌)
    (hz : z.1 = ComposableArrows.mk₀ (TypeFam.single.obj T)) :
    ((TwoCells.componentEdge (f := 𝟙 _)
      (g := 𝟙 _ ≫ underlyingFunctor isSymmetricMonoidalFunctor_setId) setIdLeftAdjunction.unit
      setIdLeftAdjunction.ι₀_unit setIdLeftAdjunction.ι₁_unit z).map
        (underlying setCat.proj).ι).edge = ComposableArrows.mk₁ (𝟙 (TypeFam.single.obj T)) := by
  have h : SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
      fst (underlyingQCat setCat).obj Δ[1]) = ((underlyingQCat setCat).obj).σ 0 z :=
    component_fst_comp (𝟙 _) z
  refine (congrArg Subtype.val h).trans ?_
  change (nerve TypeFam).σ 0 z.1 = _
  rw [hz]
  exact (congrArg Edge.edge (nerve.edgeMk_id (TypeFam.single.obj T))).symm

/-- With sets under disjoint union the left projection maps of the identity functor are
bijections. -/
theorem bijective_leftProjectionMap_setId {A B : Type}
    {M N P Q : (underlyingQCat setCat).obj _⦋0⦌} (d : Edge P Q)
    (hd : IsLeftProjectionMap isSymmetricMonoidalFunctor_setId setIdLeftAdjunction M N d)
    (φ : A ⟶ B) (hφ : d.edge.1 = ComposableArrows.mk₁ (TypeFam.single.map φ)) :
    Function.Bijective φ := by
  obtain ⟨y, s₀, s₁, t', x, r₀, r₁, t, v, c, e, m, ⟨⟨hs₀, ks₀⟩, ⟨hs₁, ks₁⟩, ⟨ht', kt'⟩⟩,
    ⟨⟨hr₀, kr₀⟩, ⟨hr₁, kr₁⟩, ⟨ht, kt⟩⟩, hv, hc, hvr₀, hvr₁, he, hm, hvm⟩ := hd
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective y
  have single_of : ∀ (z : (underlyingQCat setCat).obj _⦋0⦌),
      ∃ T : Type, z.1 = ComposableArrows.mk₀ (TypeFam.single.obj T) := fun z => by
    obtain ⟨T, hT⟩ := TypeFam.exists_of_mem_fibre_zero z.1 z.2
    exact ⟨T 0, hT.trans (congrArg ComposableArrows.mk₀
      (congrArg (TypeFam.mk 1) (funext fun i => congrArg T (Subsingleton.elim i 0))))⟩
  obtain ⟨M, pM⟩ := M
  obtain ⟨N, pN⟩ := N
  obtain ⟨P, pP⟩ := P
  obtain ⟨Q, pQ⟩ := Q
  obtain ⟨TM, hM⟩ := single_of ⟨M, pM⟩
  obtain ⟨TN, hN⟩ := single_of ⟨N, pN⟩
  dsimp only at hM hN
  subst hM hN
  have hP : P = ComposableArrows.mk₀ (TypeFam.single.obj A) :=
    (congrArg Subtype.val d.src_eq).symm.trans
      ((congrArg ((nerve TypeFam).δ 1) hφ).trans (ComposableArrows.ext₀ rfl))
  have hQ : Q = ComposableArrows.mk₀ (TypeFam.single.obj B) :=
    (congrArg Subtype.val d.tgt_eq).symm.trans
      ((congrArg ((nerve TypeFam).δ 0) hφ).trans (ComposableArrows.ext₀ rfl))
  subst hP hQ
  obtain ⟨fr₀, rfl⟩ := nerve.edgeMk_surjective r₀
  obtain ⟨fr₁, rfl⟩ := nerve.edgeMk_surjective r₁
  obtain ⟨ft, rfl⟩ := nerve.edgeMk_surjective t
  obtain ⟨fs₀, rfl⟩ := nerve.edgeMk_surjective s₀
  obtain ⟨fs₁, rfl⟩ := nerve.edgeMk_surjective s₁
  obtain ⟨ft', rfl⟩ := nerve.edgeMk_surjective t'
  obtain ⟨fv, rfl⟩ := nerve.edgeMk_surjective v
  obtain ⟨fc, rfl⟩ := nerve.edgeMk_surjective c
  obtain ⟨fe, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨fm, rfl⟩ := nerve.edgeMk_surjective m
  have h₁ := comp_eq_of_compStruct (f := fs₀) (g := 𝟙 _) (k := fc) rfl
    (componentEdge_unit_setId TM ⟨_, pM⟩ rfl) rfl hc
  have h₂ := comp_eq_of_compStruct (f := fv) (g := fr₀) (k := fc) rfl rfl rfl hvr₀
  have h₃ := comp_eq_of_compStruct (f := fv) (g := fr₁) (k := fs₁) rfl rfl rfl hvr₁
  have h₄ : 𝟙 _ ≫ TypeFam.single.map φ = fe := by
    refine comp_eq_of_compStruct ?_ ?_ rfl he
    exacts [componentEdge_unit_setId A ⟨_, pP⟩ rfl, hφ]
  have h₅ := comp_eq_of_compStruct (f := ft') (g := fe) (k := fm) rfl rfl rfl hm
  have h₆ := comp_eq_of_compStruct (f := fv) (g := ft) (k := fm) rfl rfl rfl hvm
  rw [Category.comp_id] at h₁
  rw [Category.id_comp] at h₄
  subst h₁ h₄
  replace h₅ := h₅.trans h₆.symm
  clear h₆
  obtain ⟨n, X⟩ := X
  obtain ⟨n', Y⟩ := Y
  obtain rfl : n = 2 := congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 0).down) hr₀
  obtain rfl : n' = 2 := congrArg (fun s : ComposableArrows FinPtd.{1} 1 => (s.obj 0).down) hs₀
  have q : ∀ {W : TypeFam} {T : Type} (g : W ⟶ TypeFam.single.obj T) (α : TypeFam.index.obj W ⟶
      TypeFam.index.obj (TypeFam.single.obj T)),
      setCat.proj.app _ (nerve.edgeMk g).edge = ComposableArrows.mk₁ α → g.1.1 = α :=
    fun g α h => mk₁_injective ((nerveMap_app_mk₁ TypeFam.index g).symm.trans h)
  have member : ∀ (i : Fin 2) {T : Type} (g : (⟨2, X⟩ : TypeFam) ⟶ TypeFam.single.obj T)
      (g' : (⟨2, Y⟩ : TypeFam) ⟶ TypeFam.single.obj T),
      fv ≫ g = g' → g.1.1 = FinPtd.rho.{1} 2 i →
      IsCoCartesianEdge TypeFam.proj (ComposableArrows.mk₁ g) →
      IsCoCartesianEdge TypeFam.proj (ComposableArrows.mk₁ g') →
      ∀ b : X i, ∃! y, fv.1.2 y = some ⟨i, b⟩ := by
    intro i T g g' hgg' hgi hg hg' b
    subst hgg'
    obtain ⟨z, hz⟩ : ∃ z, g.1.2 ⟨i, b⟩ = some z := Option.isSome_iff_exists.1 (by
      have := g.2 ⟨i, b⟩
      rw [hgi] at this
      cases h : g.1.2 ⟨i, b⟩ with
      | none => rw [h] at this; simp [FinPtd.rho] at this
      | some _ => rfl)
    obtain ⟨y, hy, hy'⟩ := existsUnique_of_isCoCartesianEdge _ hg' z
    obtain ⟨x, hx, hxz⟩ := Option.bind_eq_some_iff.1 hy
    obtain rfl := (existsUnique_of_isCoCartesianEdge g hg z).unique hxz hz
    refine ⟨y, hx, fun y' hy'' => hy' y' ?_⟩
    change (fv.1.2 y').bind g.1.2 = some z
    rw [hy'']
    exact hz
  have hall : ∀ x : (⟨2, X⟩ : TypeFam).total, ∃! y, fv.1.2 y = some x := fun x => by
    obtain ⟨i, b⟩ := x
    change Fin 2 at i
    fin_cases i
    exacts [member 0 fr₀ fs₀ h₂ (q fr₀ _ hr₀) kr₀ ks₀ b,
      member 1 fr₁ fs₁ h₃ (q fr₁ _ hr₁) kr₁ ks₁ b]
  have htot : ∀ z, ∃! y, (fv ≫ ft).1.2 y = some z := fun z => by
    obtain ⟨x, hx, hx'⟩ := existsUnique_of_isCoCartesianEdge ft kt z
    obtain ⟨y, hy, hy'⟩ := hall x
    refine ⟨y, (congrArg (Option.bind · ft.1.2) hy).trans hx, fun y' h' => ?_⟩
    obtain ⟨x', hx₁, hx₂⟩ := Option.bind_eq_some_iff.1 h'
    obtain rfl := hx' x' hx₂
    exact hy' y' hx₁
  rw [← h₅] at htot
  have ht₁ := existsUnique_of_isCoCartesianEdge ft' kt'
  constructor
  · intro a a' haa'
    obtain ⟨x, hx, -⟩ := ht₁ ⟨(0 : Fin 1), a⟩
    obtain ⟨x', hx', -⟩ := ht₁ ⟨(0 : Fin 1), a'⟩
    obtain rfl : x = x' := (htot ⟨(0 : Fin 1), φ a⟩).unique
      ((congrArg (Option.bind · (TypeFam.single.map φ).1.2) hx).trans rfl)
      (((congrArg (Option.bind · (TypeFam.single.map φ).1.2) hx').trans rfl).trans
        (by rw [haa']; rfl))
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  · intro b
    obtain ⟨x, hx, -⟩ := htot ⟨(0 : Fin 1), b⟩
    obtain ⟨⟨_, a⟩, ha, ha'⟩ := Option.bind_eq_some_iff.1 hx
    exact ⟨a, eq_of_heq (Sigma.mk.inj (Option.some.inj ha')).2⟩

/-- The identity of `Bool ⊕ Bool` is a left projection map of the identity functor of sets at
`Bool` and `Bool`. -/
theorem exists_isLeftProjectionMap_setId :
    ∃ (M N P : (underlyingQCat setCat).obj _⦋0⦌) (d : Edge P P)
      (φ : (Σ _ : Fin 2, Bool) ⟶ (Σ _ : Fin 2, Bool)),
      IsLeftProjectionMap isSymmetricMonoidalFunctor_setId setIdLeftAdjunction M N d ∧
        d.edge.1 = ComposableArrows.mk₁ (TypeFam.single.map φ) := by
  have mem : ∀ T : Type, ComposableArrows.mk₀ (TypeFam.single.obj T) ∈
      (fibre TypeFam.proj (NFin.pt 1)).obj (op ⦋0⦌) :=
    fun T => TypeFam.range_nerveMap_single_le _
      ⟨ComposableArrows.mk₀ T, nerveMap_app_mk₀ TypeFam.single T⟩
  let b : Fin 2 → Type := fun _ => Bool
  let φ : (Σ _ : Fin 2, Bool) ⟶ (Σ _ : Fin 2, Bool) := 𝟙 _
  let p : (TypeFam.fam 2).obj b ⟶ TypeFam.single.obj ((Σ _ : Fin 2, Bool)) := TypeFam.foldHom b
  let k := TypeFam.single.map φ
  refine ⟨⟨_, mem Bool⟩, ⟨_, mem Bool⟩, ⟨_, mem ((Σ _ : Fin 2, Bool))⟩,
    Edge.mk ⟨ComposableArrows.mk₁ k, TypeFam.range_nerveMap_single_le _
      ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ TypeFam.single φ⟩⟩
      (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl)),
    φ, ?_, rfl⟩
  have pr : setCat.IsTensorTriple (w := ComposableArrows.mk₀ (TypeFam.single.obj
      ((Σ _ : Fin 2, Bool)))) (nerve.edgeMk (TypeFam.evalHom 0 b))
      (nerve.edgeMk (TypeFam.evalHom 1 b)) (nerve.edgeMk p) :=
    ⟨⟨nerveMap_app_mk₁ TypeFam.index _, TypeFam.isCoCartesianEdge_evalHom 0 b⟩,
      ⟨nerveMap_app_mk₁ TypeFam.index _, TypeFam.isCoCartesianEdge_evalHom 1 b⟩,
      ⟨nerveMap_app_mk₁ TypeFam.index _, TypeFam.isCoCartesianEdge_foldHom b⟩⟩
  refine ⟨_, nerve.edgeMk (TypeFam.evalHom 0 b), nerve.edgeMk (TypeFam.evalHom 1 b),
    nerve.edgeMk p, _, nerve.edgeMk (TypeFam.evalHom 0 b), nerve.edgeMk (TypeFam.evalHom 1 b),
    nerve.edgeMk p, nerve.edgeMk (𝟙 ((TypeFam.fam 2).obj b)),
    nerve.edgeMk (TypeFam.evalHom 0 b), nerve.edgeMk k, nerve.edgeMk (p ≫ k),
    pr, pr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (nerveMap_app_mk₁ TypeFam.index _).trans
      (congrArg Edge.edge (nerve.edgeMk_id (FinPtd.of.{1} 2)))
  · exact nonempty_compStruct_of_hom rfl (componentEdge_unit_setId _ _ rfl) rfl (Category.comp_id _)
  · exact (nerve.nonempty_compStruct_iff _ _ _).2 (Category.id_comp _)
  · exact (nerve.nonempty_compStruct_iff _ _ _).2 (Category.id_comp _)
  · exact nonempty_compStruct_of_hom (componentEdge_unit_setId _ _ rfl) rfl rfl (Category.id_comp k)
  · exact (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  · exact (nerve.nonempty_compStruct_iff _ _ _).2
      ((Category.id_comp p).trans (Category.comp_id p).symm |>.trans
        (congrArg (p ≫ ·) (TypeFam.single.map_id _).symm))

end InfinityCat.LeftProjectionMapSanity
