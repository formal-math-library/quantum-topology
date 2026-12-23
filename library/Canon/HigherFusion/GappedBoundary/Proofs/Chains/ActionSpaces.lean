/-
The spaces over which the loops at the target of an arrow act on its endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ActionMaps
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.TensorComplete

/-!
# Witnesses with chosen loops

The witnesses of composites with arrows from `x` to itself, together with a chosen chain that
their part at `x` is homotopic to, form complete fold Segal spaces that are pairs of an arrow
and such a chain. The arrows with a chosen contraction of their target map into them, and all
the base points match on the nose.

* `HigherFusion.WitnessSpace`, `TripleWitness`, `ArrowOver`: the spaces.
* `HigherFusion.isPairSpan_witness`, `isPairSpan_triple`, `isWeakEquivalence_arrowOverFst`.
* `HigherFusion.exists_arrowOver`: every arrow has a contraction of its target.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Generic

variable {m : ℕ} {A B C : NUpleSimplicialSpace.{u} m}

variable (A) in
/-- An object of a space as a map from the point, by its degenerate images. -/
def spacePoint (a : A.Obj) :
    (Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ A where
  app k := SSet.const ((A.map (toZero k.unop).op).app (op ⦋0⦌) a)
  naturality k k' φ := by
    have h : toZero k'.unop = φ.unop ≫ toZero k.unop := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, A.map_comp]
    exact (SSet.const_comp ((A.map (toZero k.unop).op).app (op ⦋0⦌) a) (A.map φ)).symm

/-- Maps carry the points of objects to those of their images. -/
theorem spacePoint_comp (a : A.Obj) (g : A ⟶ B) :
    spacePoint A a ≫ g = spacePoint B (objMap g a) := by
  ext k : 2
  refine (SSet.const_comp ((A.map (toZero k.unop).op).app (op ⦋0⦌) a) (g.app k)).trans ?_
  exact congrArg SSet.const
    (congrArg (fun t => t.app (op ⦋0⦌) a) (g.naturality (toZero k.unop).op))

/-- The point of an object has that object as its value. -/
theorem objMap_spacePoint (a : A.Obj) (z : (Δ[0] : SSet.{u}) _⦋0⦌) :
    objMap (spacePoint A a) z = a := by
  have h : toZero (zeroIndex m) = 𝟙 _ := hom_zeroIndex_ext _ _
  refine (const_app_vertex _ z).trans ?_
  exact (congrArg (fun t => (A.map (Quiver.Hom.op t)).app (op ⦋0⦌) a) h).trans
    (congrArg (fun t => t.app (op ⦋0⦌) a) (A.map_id _))

/-- The second projection of a levelwise homotopy fibre product. -/
def hoPullbackSnd {F G H : NUpleSimplicialSpace.{u} m} (f : F ⟶ H) (g : G ⟶ H) :
    hoPullbackFunctor f g ⟶ G where
  app j := hoPullback.snd (f.app j) (g.app j)
  naturality _ _ φ := hoPullback.map_snd _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The second projection is natural in the cospan. -/
theorem map_hoPullbackSnd {F G H F' G' H' : NUpleSimplicialSpace.{u} m} {f : F ⟶ H} {g : G ⟶ H}
    {f' : F' ⟶ H'} {g' : G' ⟶ H'} (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H')
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackSnd f' g' = hoPullbackSnd f g ≫ b := by
  ext j : 2
  exact hoPullback.map_snd (a.app j) (b.app j) (c.app j)
    (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app])

/-- Over an isomorphism the first projection is a levelwise weak equivalence. -/
theorem isWeakEquivalence_fst_id (p : A ⟶ B) (hA : ∀ k, SSet.KanComplex (A.obj k))
    (hB : ∀ k, SSet.KanComplex (B.obj k)) (k : (Fin m → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.fst p (𝟙 B)).app k) :=
  have := hA k
  have := hB k
  have : IsIso ((𝟙 B : B ⟶ B).app k) := inferInstance
  isWeakEquivalence_hoPullback_fst_of_isIso _ _

/-- Points of a complete space with a chosen image and a path to it form a complete space. -/
theorem isCompleteNFoldSegal_withImage (p : A ⟶ B) (hA : IsCompleteNFoldSegal A)
    (hB : IsCompleteNFoldSegal B) : IsCompleteNFoldSegal (hoPullbackFunctor p (𝟙 B)) :=
  have kA : ∀ k, SSet.KanComplex (A.obj k) := fun k => hA.2.1 k.unop
  have kB : ∀ k, SSet.KanComplex (B.obj k) := fun k => hB.2.1 k.unop
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence _ (isWeakEquivalence_fst_id p kA kB)
    (fun k => have := kA k; have := kB k; kanComplex_hoPullback (p.app k) ((𝟙 B : B ⟶ B).app k))
    kA).2 hA

/-- If two maps are jointly a weak equivalence, so are their versions on the points with a chosen
image under the second. -/
theorem isWeakEquivalence_lift_withImage (α : A ⟶ C) (p : A ⟶ B)
    (hA : ∀ k, SSet.KanComplex (A.obj k)) (hB : ∀ k, SSet.KanComplex (B.obj k))
    (k : (Fin m → SimplexCategory)ᵒᵖ) (h : IsWeakEquivalence ((lift α p).app k)) :
    IsWeakEquivalence
      ((lift (hoPullbackFunctor.fst p (𝟙 B) ≫ α) (hoPullbackSnd p (𝟙 B))).app k) := by
  let σ : A ⟶ hoPullbackFunctor p (𝟙 B) :=
    hoPullbackFunctor.lift (a := 𝟙 A) (b := p)
        ((Category.id_comp p).trans (Category.comp_id p).symm)
  have hf : σ ≫ hoPullbackFunctor.fst p (𝟙 B) = 𝟙 A := by
    ext j : 2
    exact hoPullback.lift_fst (a := (𝟙 A : A ⟶ A).app j) (b := p.app j) (by simp)
  have hs : σ ≫ hoPullbackSnd p (𝟙 B) = p := by
    ext j : 2
    exact hoPullback.lift_snd (a := (𝟙 A : A ⟶ A).app j) (b := p.app j) (by simp)
  have hσ : IsWeakEquivalence (σ.app k) :=
    (isWeakEquivalence_fst_id p hA hB k).of_comp_right (by
      rw [← NatTrans.comp_app, hf]; exact isWeakEquivalence_id _)
  refine hσ.of_comp_left ?_
  rw [← NatTrans.comp_app, comp_lift, reassoc_of% hf, hs]
  exact h

end Generic

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (u x : X.Obj)

/-- The witnesses of a composite with an arrow at the target, with a chosen arrow homotopic to
the second. -/
abbrev WitnessSpace : NUpleSimplicialSpace.{u} (n + 1) :=
  hoPullbackFunctor (X.compSecond u x x) (𝟙 (X.homSpace x x))

/-- The triples ending at the target twice, with a chosen chain homotopic to the last face. -/
abbrev TripleWitness : NUpleSimplicialSpace.{u} (n + 1) :=
  hoPullbackFunctor (tripleLast u x) (𝟙 (endChainSpace X x ⦋2⦌))

/-- The arrows with a contraction of their target. -/
abbrev ArrowOver : NUpleSimplicialSpace.{u} (n + 1) :=
  hoPullbackFunctor (targetChain u x)
    (spacePoint (endChainSpace X x ⦋0⦌) (idChain X x ⦋0⦌))

/-- The first arrow. -/
def witnessFirst : WitnessSpace u x ⟶ X.homSpace u x :=
  hoPullbackFunctor.fst _ _ ≫ X.compFirst u x x

/-- The chosen arrow at the target. -/
def witnessSecond : WitnessSpace u x ⟶ X.homSpace x x :=
  hoPullbackSnd _ _

/-- The composite arrow. -/
def witnessComposite : WitnessSpace u x ⟶ X.homSpace u x :=
  hoPullbackFunctor.fst _ _ ≫ X.compComposite u x x

/-- The chosen chain at the target. -/
def tripleChain : TripleWitness u x ⟶ endChainSpace X x ⦋2⦌ :=
  hoPullbackSnd _ _

/-- The face that omits the last arrow. -/
def tripleWitness₃ : TripleWitness u x ⟶ WitnessSpace u x :=
  hoPullbackFunctor.map (X.tripleFace₃ u x x x) (chainEdge x (SimplexCategory.δ (2 : Fin 3)))
    (chainEdge x (SimplexCategory.δ (2 : Fin 3))) (tripleFace₃_comp_second u x).symm
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The face that composes the last two arrows. -/
def tripleWitness₂ : TripleWitness u x ⟶ WitnessSpace u x :=
  hoPullbackFunctor.map (X.tripleFace₂ u x x x) (chainEdge x (SimplexCategory.δ (1 : Fin 3)))
    (chainEdge x (SimplexCategory.δ (1 : Fin 3))) (tripleFace₂_comp_second u x).symm
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The face that composes the first two arrows. -/
def tripleWitness₁ : TripleWitness u x ⟶ WitnessSpace u x :=
  hoPullbackFunctor.map (X.tripleFace₁ u x x x) (chainEdge x (SimplexCategory.δ (0 : Fin 3)))
    (chainEdge x (SimplexCategory.δ (0 : Fin 3))) (tripleFace₁_comp_second u x).symm
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- An arrow with a contraction of its target, composed with the identity. -/
def overWitness : ArrowOver u x ⟶ WitnessSpace u x :=
  hoPullbackFunctor.map (arrowWitness u x) (spacePoint (X.homSpace x x) (X.idHom x))
    (chainEdge x (SimplexCategory.σ (0 : Fin 1))) (arrowWitness_comp_second u x).symm
    (by rw [spacePoint_comp, objMap_chainEdge_idChain, Category.comp_id])

/-- An arrow with a contraction of its target, composed with two identities. -/
def overTriple : ArrowOver u x ⟶ TripleWitness u x :=
  hoPullbackFunctor.map (arrowTriple u x)
    (spacePoint (endChainSpace X x ⦋2⦌) (idChain X x ⦋2⦌))
    (endChainsMap x (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) (arrowTriple_comp_last u x).symm
    (by rw [spacePoint_comp, objMap_endChainsMap_idChain, Category.comp_id])

/-- The arrow underneath. -/
def arrowOverFst : ArrowOver u x ⟶ X.homSpace u x :=
  hoPullbackFunctor.fst _ _

/-- The composite of two degeneracies, on chains. -/
theorem const_comp_chainEdge (f : ⦋1⦌ ⟶ ⦋2⦌) :
    endChainsMap x (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ chainEdge x f =
      chainEdge (Y := X) x (SimplexCategory.σ (0 : Fin 1)) := by
  rw [endChainsMap_comp_chainEdge]
  exact congrArg (chainEdge x) (Subsingleton.elim _ _)

theorem overTriple_comp_face₃ : overTriple u x ≫ tripleWitness₃ u x = overWitness u x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ (arrowTriple_comp_face₃ u x) ?_ (const_comp_chainEdge x _))
  rw [spacePoint_comp, objMap_chainEdge_idChain]

theorem overTriple_comp_face₂ : overTriple u x ≫ tripleWitness₂ u x = overWitness u x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ (arrowTriple_comp_face₂ u x) ?_ (const_comp_chainEdge x _))
  rw [spacePoint_comp, objMap_chainEdge_idChain]

theorem overTriple_comp_face₁ : overTriple u x ≫ tripleWitness₁ u x = overWitness u x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ (arrowTriple_comp_face₁ u x) ?_ (const_comp_chainEdge x _))
  rw [spacePoint_comp, objMap_chainEdge_idChain]

theorem overWitness_comp_first : overWitness u x ≫ witnessFirst u x = arrowOverFst u x := by
  rw [overWitness, witnessFirst, reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)),
    arrowWitness_comp_first, Category.comp_id]
  rfl

theorem overWitness_comp_composite :
    overWitness u x ≫ witnessComposite u x = arrowOverFst u x := by
  rw [overWitness, witnessComposite,
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)),
    arrowWitness_comp_composite, Category.comp_id]
  rfl

theorem overWitness_comp_second : overWitness u x ≫ witnessSecond u x =
    toPoint (ArrowOver u x) ≫ spacePoint (X.homSpace x x) (X.idHom x) := by
  refine (map_hoPullbackSnd _ _ _ _ _).trans (congrArg (· ≫ _) ?_)
  ext j : 2
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem overTriple_comp_chain : overTriple u x ≫ tripleChain u x =
    toPoint (ArrowOver u x) ≫ spacePoint (endChainSpace X x ⦋2⦌) (idChain X x ⦋2⦌) := by
  refine (map_hoPullbackSnd _ _ _ _ _).trans (congrArg (· ≫ _) ?_)
  ext j : 2
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem tripleWitness₃_second : tripleWitness₃ u x ≫ witnessSecond u x =
    tripleChain u x ≫ chainEdge x (SimplexCategory.δ (2 : Fin 3)) :=
  map_hoPullbackSnd _ _ _ _ _

theorem tripleWitness₂_second : tripleWitness₂ u x ≫ witnessSecond u x =
    tripleChain u x ≫ chainEdge x (SimplexCategory.δ (1 : Fin 3)) :=
  map_hoPullbackSnd _ _ _ _ _

theorem tripleWitness₁_second : tripleWitness₁ u x ≫ witnessSecond u x =
    tripleChain u x ≫ chainEdge x (SimplexCategory.δ (0 : Fin 3)) :=
  map_hoPullbackSnd _ _ _ _ _

theorem tripleWitness_first :
    tripleWitness₃ u x ≫ witnessFirst u x = tripleWitness₂ u x ≫ witnessFirst u x := by
  rw [tripleWitness₃, tripleWitness₂, witnessFirst,
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)),
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)), tripleFace_first]

theorem tripleWitness_left :
    tripleWitness₃ u x ≫ witnessComposite u x = tripleWitness₁ u x ≫ witnessFirst u x := by
  rw [tripleWitness₃, tripleWitness₁, witnessFirst, witnessComposite,
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)),
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)), tripleFace_left]

theorem tripleWitness_total :
    tripleWitness₁ u x ≫ witnessComposite u x = tripleWitness₂ u x ≫ witnessComposite u x := by
  rw [tripleWitness₁, tripleWitness₂, witnessComposite,
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)),
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)), tripleFace_total]

section Complete

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (u x : X.Obj)
  (hX : IsCompleteNFoldSegal X)

include hX

/-- The witnesses of composites with an arrow at the target form a complete space. -/
theorem isCompleteNFoldSegal_targetWitness : IsCompleteNFoldSegal (X.compSpace u x x) :=
  have h := isPairSpan_comp hX u x x
  have hAB := h.fst_complete.tensor h.snd_complete
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence _ h.weak h.segal.kanComplex_level
    hAB.1.kanComplex_level).2 hAB

/-- The witnesses with chosen arrows form a complete space. -/
theorem isCompleteNFoldSegal_witness : IsCompleteNFoldSegal (WitnessSpace u x) :=
  isCompleteNFoldSegal_withImage _ (isCompleteNFoldSegal_targetWitness u x hX)
    (isCompleteNFoldSegal_homSpace hX x x)

/-- The chosen arrows and witnesses are pairs of an arrow and an arrow at the target. -/
theorem isPairSpan_witness : IsPairSpan (witnessFirst u x) (witnessSecond u x) :=
  have hW := isPairSpan_comp hX u x x
  ⟨(isCompleteNFoldSegal_witness u x hX).1, hW.fst_complete, hW.snd_complete, fun k =>
    isWeakEquivalence_lift_withImage _ _ hW.segal.kanComplex_level
      hW.snd_complete.1.kanComplex_level k (hW.weak k)⟩

/-- Triples ending at the target twice are pairs of their first arrow and their last face. -/
theorem isWeakEquivalence_lift_first_last (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (X.tripleFace₃ u x x x ≫ X.compFirst u x x)
      (tripleLast u x)).app K) := by
  let S := X.curry ⋙ (evaluation _ _).obj K
  have h : IsSegalSpace S := hX.1.1.isSegalSpace_curry_comp_evaluation K.unop
  let p : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun o =>
    (X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) o
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := h.1 3
  have h₁ : IsWeakEquivalence ((lift (X.tripleFace₃ u x x x ≫ X.compFirst u x x)
      (X.tripleFace₀ u x x x)).app K) :=
    tetraSpace.isWeakEquivalence_lift_edge_face₀ S (p u) (p x) (p x) (p x) (h.2 1 2)
  let c : X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌) ⟶
      ∏ᶜ fun _ : Fin 3 => X.curry.obj (op ⦋0⦌) :=
    Pi.lift ![fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _]
  have : IsIso c := ⟨lift (Pi.π _ 0) (lift (Pi.π _ 1) (Pi.π _ 2)), by
    ext : 1
    · simp [c]
    · ext : 1 <;> simp [c], by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c]⟩
  have hv : lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ c = 𝟙 _ ≫ chainVertices X ⦋2⦌ := by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c, chainVertices]
  have hb : lift (X.objPoint x) (lift (X.objPoint x) (X.objPoint x)) ≫ c =
      𝟙 _ ≫ Pi.lift fun _ => X.objPoint x := by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c]
  let J : X.compSpace x x x ⟶ endChainSpace X x ⦋2⦌ :=
    hoPullbackFunctor.map (𝟙 _) (𝟙 _) c hv hb
  have : IsIso (c.app K) := inferInstance
  have : IsIso (J.app K) := hoPullback.isIso_map _ _ _
    (congrArg (fun t => NatTrans.app t K) hv) (congrArg (fun t => NatTrans.app t K) hb)
  have hJ : tripleLast u x = X.tripleFace₀ u x x x ≫ J := by
    refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
    refine hoPullbackFunctor.map_congr _ _ (Category.comp_id _).symm (Category.comp_id _).symm ?_
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c]
  have h₂ := h₁.comp (isWeakEquivalence_of_isIso (𝟙 ((X.homSpace u x).obj K) ⊗ₘ J.app K))
  have e : (lift (X.tripleFace₃ u x x x ≫ X.compFirst u x x) (X.tripleFace₀ u x x x)).app K ≫
      (𝟙 ((X.homSpace u x).obj K) ⊗ₘ J.app K) =
        (lift (X.tripleFace₃ u x x x ≫ X.compFirst u x x) (tripleLast u x)).app K := by
    rw [hJ]
    change lift ((X.tripleFace₃ u x x x ≫ X.compFirst u x x).app K)
      ((X.tripleFace₀ u x x x).app K) ≫ _ = lift _ ((X.tripleFace₀ u x x x ≫ J).app K)
    rw [lift_map, Category.comp_id]
    rfl
  rwa [e] at h₂

/-- The triples ending at the target twice form a complete space. -/
theorem isCompleteNFoldSegal_tripleSpace :
    IsCompleteNFoldSegal (X.tripleSpace u x x x) := by
  have hA := isCompleteNFoldSegal_homSpace hX u x
  have hB := isCompleteNFoldSegal_endChainSpace hX x 2
  have hT : IsNFoldSegal (X.tripleSpace u x x x) :=
    isNFoldSegal_hoPullbackFunctor _ _ (hX.1.curry_obj ⦋3⦌)
      (isNFoldSegal_tensor (hX.1.curry_obj ⦋0⦌) (isNFoldSegal_tensor (hX.1.curry_obj ⦋0⦌)
        (isNFoldSegal_tensor (hX.1.curry_obj ⦋0⦌) (hX.1.curry_obj ⦋0⦌))))
      isNFoldSegal_const_point
  have hAB := hA.tensor hB
  exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence _
    (isWeakEquivalence_lift_first_last u x hX) hT.kanComplex_level
    hAB.1.kanComplex_level).2 hAB

/-- The triples with chosen chains form a complete space. -/
theorem isCompleteNFoldSegal_triple : IsCompleteNFoldSegal (TripleWitness u x) :=
  isCompleteNFoldSegal_withImage _ (isCompleteNFoldSegal_tripleSpace u x hX)
    (isCompleteNFoldSegal_endChainSpace hX x 2)

/-- The triples with chosen chains are pairs of an arrow and a chain of two at the target. -/
theorem isPairSpan_triple :
    IsPairSpan (tripleWitness₃ u x ≫ witnessFirst u x) (tripleChain u x) := by
  have hT := isCompleteNFoldSegal_tripleSpace u x hX
  have hB := isCompleteNFoldSegal_endChainSpace hX x 2
  refine ⟨(isCompleteNFoldSegal_triple u x hX).1, isCompleteNFoldSegal_homSpace hX u x, hB,
    fun k => ?_⟩
  have h := isWeakEquivalence_lift_withImage _ (tripleLast u x) hT.1.kanComplex_level
    hB.1.kanComplex_level k (isWeakEquivalence_lift_first_last u x hX k)
  rw [← Category.assoc] at h
  rw [tripleWitness₃, witnessFirst,
    reassoc_of% (hoPullbackFunctor.map_fst (F' := X.compSpace u x x)), ← Category.assoc]
  exact h

/-- The arrows with a contraction of their target are the arrows. -/
theorem isWeakEquivalence_arrowOverFst (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((arrowOverFst u x).app K) := by
  have := (isCompleteNFoldSegal_homSpace hX u x).1.kanComplex_level K
  have := (isNFoldSegal_endChainSpace hX.1 x ⦋0⦌).kanComplex_level K
  refine isWeakEquivalence_hoPullback_fst_of_toUnit ?_ _ _
  have h := isWeakEquivalence_toPoint_endChainSpace_zero x K
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  exact (isWeakEquivalence_toUnit_iff h).2 (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{u})))

/-- The arrows with a contraction of their target form a complete space. -/
theorem isCompleteNFoldSegal_arrowOver : IsCompleteNFoldSegal (ArrowOver u x) := by
  have hA := isCompleteNFoldSegal_homSpace hX u x
  have hT : IsNFoldSegal (ArrowOver u x) :=
    isNFoldSegal_hoPullbackFunctor _ _ hA.1 (isNFoldSegal_endChainSpace hX.1 x ⦋0⦌)
      isNFoldSegal_const_point
  exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence _
    (isWeakEquivalence_arrowOverFst u x hX) hT.kanComplex_level hA.1.kanComplex_level).2 hA

/-- Every arrow has a contraction of its target. -/
theorem exists_arrowOver (f : (X.homSpace u x).Obj) :
    ∃ h : (ArrowOver u x).Obj, objMap (arrowOverFst u x) h = f := by
  let K : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op (zeroIndex (n + 1))
  have := (isNFoldSegal_endChainSpace hX.1 x ⦋0⦌).kanComplex_level K
  have hs : Subsingleton (SSet.π₀ ((endChainSpace X x ⦋0⦌).obj K)) :=
    ⟨fun a b => (IsWeakEquivalence.bijective_mapπ₀
      (isWeakEquivalence_toPoint_endChainSpace_zero x K)).1
        (subsingleton_π₀_stdSimplex_zero.{u}.elim _ _)⟩
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ (hs.elim
    (SSet.π₀.mk (objMap (targetChain u x) f))
    (SSet.π₀.mk (((endChainSpace X x ⦋0⦌).map (toZero (zeroIndex (n + 1))).op).app (op ⦋0⦌)
      (idChain X x ⦋0⦌))))
  exact exists_vertex_hoFiber_of_edge ((targetChain u x).app K) e

end Complete

end HigherFusion
