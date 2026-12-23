import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathClass
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Power
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# The edges with given ends

An edge at one label is attached along its ends, the part of `corep(⟨1⟩, [1])` of the faces with
one vertex or without the label.  Maps of a target extend over such an edge, up to homotopy, by
the morphisms of the homotopy category between the values at the two ends.

## Main definitions

* `CobordismLow.DimensionOne.endsPart`, `cornerMap`: the ends of an edge and their two points.
* `CobordismLow.DimensionOne.endAt`: the value at an end.

## Main results

* `CobordismLow.DimensionOne.exists_bijective_edgeClass`: the components of the extensions over
  an edge attached along its ends are the morphisms.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open NUpleSimplicialSpace SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G : Diagram}

/-- The faces of an edge at one end or without the label. -/
def endFaces : LowerSet (Face 1 1) where
  carrier := {F | (0 : Fin 1) ∉ F.2 ∨ F.1 ⊆ {0} ∨ F.1 ⊆ {1}}
  lower' _ _ h hF := hF.imp (fun hF h' ↦ hF (h.2 h')) (Or.imp h.1.trans h.1.trans)

/-- Membership in the faces of the ends. -/
theorem mem_endFaces {F : Face 1 1} :
    F ∈ endFaces ↔ (0 : Fin 1) ∉ F.2 ∨ F.1 ⊆ {0} ∨ F.1 ⊆ {1} :=
  Iff.rfl

/-- The ends of an edge at one label. -/
abbrev endsPart : Sub (corep (Index.mk 1 1)) :=
  part endFaces

/-- The inclusion of one vertex. -/
def pointEmb {k : ℕ} (j : Fin (k + 1)) : Fin (0 + 1) ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ j) fun a b h ↦ absurd (Fin.ext (by omega) : a = b) h.ne

/-- The inclusion of one vertex is the constant map. -/
theorem faceHom_pointEmb (r : ℕ) {k : ℕ} (j : Fin (k + 1)) :
    faceHom (pointEmb j) (Function.Embedding.refl (Fin r)) =
      vertexIndex r (SimplexCategory.const ⦋0⦌ ⦋k⦌ j) :=
  faceHom_refl _ _ fun _ ↦ rfl

/-- The vertices of a map through the inclusion of one vertex. -/
theorem subset_singleton_of_pointEmb {p r k : ℕ} {d : Index} (j : Fin (k + 1)) (l : Fin p ↪ Fin r)
    (g : Index.mk p 0 ⟶ d) : (face (faceHom (pointEmb j) l ≫ g)).1 ⊆ {j} := fun x hx ↦ by
  rw [face_faceHom_comp] at hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
  exact Finset.mem_singleton_self _

/-- An end of an edge. -/
noncomputable def cornerMap (j : Fin 2) : corep (Index.mk 1 0) ⟶ endsPart.toDiagram :=
  Sub.lift (faceMap (pointEmb j) (Function.Embedding.refl (Fin 1))) endsPart fun {d _} z ↦ by
    refine Or.inr ?_
    have h := subset_singleton_of_pointEmb (d := d) j (Function.Embedding.refl (Fin 1)) z
    fin_cases j
    · exact Or.inl h
    · exact Or.inr h

/-- An end in the edge is the map of its vertex. -/
theorem cornerMap_ι (j : Fin 2) :
    cornerMap j ≫ endsPart.ι = corepMap (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) :=
  congrArg corepMap (faceHom_pointEmb 1 j)

/-- The two ends are local in the ends. -/
theorem isLocal_corners : IsLocal (sigmaDesc cornerMap) := by
  let id' := Function.Embedding.refl (Fin 1)
  let T : LowerSet (Face 1 1) := ⟨{F | F.1 ⊆ {0} ∨ F.1 ⊆ {1}}, fun _ _ h hF ↦
    hF.imp h.1.trans h.1.trans⟩
  have hT : T ≤ endFaces := fun F hF ↦ Or.inr hF
  have hmem : ∀ {d : Index} {l} (z : ((sigmaDiagram fun _ : Fin 2 ↦ corep (Index.mk 1 0)).obj d).obj
      l), (part T).Mem (((sigmaDesc fun j ↦ faceMap (pointEmb j) id').app d).app l z) := by
    rintro d l ⟨j, x⟩
    have h := subset_singleton_of_pointEmb (d := d) j id' x
    revert h
    fin_cases j
    · exact fun h ↦ Or.inl h
    · exact fun h ↦ Or.inr h
  let e := Sub.lift (sigmaDesc fun j ↦ faceMap (pointEmb j) id') (part T) hmem
  have : IsIso e := by
    refine Sub.isIso_lift _ _ _ (fun {d l} ↦ ?_) fun {d l} z hz ↦ ?_
    · rintro ⟨j, x⟩ ⟨j', x'⟩ h
      have hj : j = j' := congrArg (fun f : Index.mk 1 1 ⟶ d ↦ vertexMap f 0) h
      subst hj
      exact congrArg (Sigma.mk j) (faceHom_comp_injective (d := d) (pointEmb j) id' h)
    · have key : ∀ j : Fin 2, (face (d := d) z).1 ⊆ {j} →
          ∃ y, (((sigmaDesc fun j ↦ faceMap (pointEmb j) id').app d).app l) y = z := fun j hj ↦ by
        obtain ⟨g, hg⟩ := exists_faceHom_comp (d := d) (pointEmb j) id' (f := z)
          ⟨fun a ha ↦ Finset.mem_map.2
              ⟨0, Finset.mem_univ _, (Finset.mem_singleton.1 (hj ha)).symm⟩,
            fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
        exact ⟨⟨j, g⟩, hg⟩
      exact hz.elim (key 0) (key 1)
  have hl : IsLocal (Sub.homOfLE (part_mono hT)) := isLocal_part_of_boundary hT fun F hF hFs _ ↦ by
    have h0 : F.2.card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun β ↦
      Subsingleton.elim 0 β ▸ hF.resolve_right hFs)
    refine isLocal_boundary ?_ _
    omega
  exact (congrArg IsLocal (show e ≫ Sub.homOfLE (part_mono hT) = sigmaDesc cornerMap from
    sigma_hom_ext fun j ↦ rfl)).mp ((isLocal_of_isIso e).comp hl)

/-- The value at an end. -/
noncomputable abbrev endAt (w : (mapSpace endsPart.toDiagram G) _⦋0⦌) (j : Fin 2) :
    (atLabels G 1).Obj :=
  (mapSpace.precomp (cornerMap j) G ≫ (evalLevel G (Index.mk 1 0)).hom).app _ w

/-- A level at one label is the level of the slice at zero. -/
noncomputable def levelSliceIso (G : Diagram) (k : ℕ) :
    G.obj (Index.mk 1 k) ≅ (atLabels G 1).zeroSlice _⦋k⦌ :=
  (atLabels G 1).mapIso (consIndexIso k).op

/-- An object in the slice at zero is the object moved to the index of points. -/
theorem objZero_eq_levelSliceIso (x : (atLabels G 1).Obj) :
    (atLabels G 1).objZero x = (levelSliceIso G 0).hom.app _ x := by
  refine congrArg (fun u ↦ ((atLabels G 1).map (Quiver.Hom.op u)).app (op ⦋0⦌) x) ?_
  funext i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c ↦
    Subsingleton.elim (α := Fin 1) _ _))

/-- Moving an edge to the slice and then taking a vertex is taking the vertex and then moving. -/
theorem levelSliceIso_vertex (j : Fin 2) :
    (levelSliceIso G 1).hom ≫ (atLabels G 1).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      G.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ (levelSliceIso G 0).hom := by
  change (atLabels G 1).map _ ≫ (atLabels G 1).map _ =
    (atLabels G 1).map (Quiver.Hom.op fun _ ↦ SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫
      (atLabels G 1).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (Quiver.Hom.unop_inj ?_)
  funext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- Two simplicial sets have their product as the product of the pair. -/
theorem isIso_lift_π (P : Fin 2 → SSet.{0}) :
    IsIso (CartesianMonoidalCategory.lift (Pi.π P 0) (Pi.π P 1)) :=
  ⟨Pi.lift (Fin.cases (fst _ _) (Fin.cases (snd _ _) fun i ↦ i.elim0)),
    Pi.hom_ext _ _ (Fin.forall_fin_two.2
      ⟨((Category.assoc _ _ _).trans (congrArg _ (Pi.lift_π _ _))).trans
          ((lift_fst _ _).trans (Category.id_comp _).symm),
        ((Category.assoc _ _ _).trans (congrArg _ (Pi.lift_π _ _))).trans
          ((lift_snd _ _).trans (Category.id_comp _).symm)⟩),
    CartesianMonoidalCategory.hom_ext _ _
      (((Category.assoc _ _ _).trans (congrArg _ (lift_fst _ _))).trans
        ((Pi.lift_π _ _).trans (Category.id_comp _).symm))
      (((Category.assoc _ _ _).trans (congrArg _ (lift_snd _ _))).trans
        ((Pi.lift_π _ _).trans (Category.id_comp _).symm))⟩

/-- The components of the extensions of a map over an edge attached along its ends are the
morphisms between the values at the ends. -/
theorem exists_bijective_edgeClass (hG : IsTarget G) {V W : Diagram}
    {a : endsPart.toDiagram ⟶ V} {i : V ⟶ W} {φ : corep (Index.mk 1 1) ⟶ W}
    (sq : IsPushout a endsPart.ι i φ) (u : (mapSpace V G) _⦋0⦌) {x y : (atLabels G 1).Obj}
    (hx : endAt ((mapSpace.precomp a G).app _ u) 0 = x)
    (hy : endAt ((mapSpace.precomp a G).app _ u) 1 = y) :
    ∃ c : SSet.π₀ (pullback (mapSpace.precomp i G) (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) : SSet) →
        (hoCat.mk x ⟶ hoCat.mk y), Function.Bijective c ∧
      ∀ v hs ht, c (SSet.π₀.mk v) = edgeClass
        ((pullback.fst _ _ ≫ mapSpace.precomp φ G ≫ (evalLevel G (Index.mk 1 1)).hom).app _ v)
        hs ht := by
  let X := atLabels G 1
  let w := (mapSpace.precomp a G).app _ u
  let F : SSet.{0} := pullback (mapSpace.precomp i G) (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)
  let ψ : F ⟶ mapSpace (corep (Index.mk 1 1)) G := pullback.fst _ _ ≫ mapSpace.precomp φ G
  have sq' : IsPullback ψ (pullback.snd _ _) (mapSpace.precomp endsPart.ι G)
      (SSet.const w : (Δ[0] : SSet.{0}) ⟶ _) := by
    have h := (IsPullback.of_hasPullback (mapSpace.precomp i G)
      (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)).paste_horiz
        (Canon.mapSpace.isPullback_precomp sq G).flip
    rwa [SSet.const_comp] at h
  have := hG.kanComplex
  have := hG.fibration_precomp endsPart.ι
  have hk : ∀ k : ℕ, SSet.KanComplex (X.zeroSlice _⦋k⦌) := fun k ↦ by
    have := hG.kanComplex_obj (Index.mk 1 k)
    exact isFibrant_of_fibration (levelSliceIso G k).inv
  have := hk 1
  have := hk 0
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := Canon.kanComplex_point
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌) := Canon.kanComplex_tensor
  have h := IsHomotopyPullback.of_isWeakEquivalence_lift sq'.w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq')
  let ω (j : Fin 2) : mapSpace endsPart.toDiagram G ⟶ X.zeroSlice _⦋0⦌ :=
      mapSpace.precomp (cornerMap j) G ≫ (evalLevel G (Index.mk 1 0)).hom ≫
    (levelSliceIso G 0).hom
  let γ : mapSpace endsPart.toDiagram G ⟶ X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌ :=
    CartesianMonoidalCategory.lift (ω 0) (ω 1)
  let ε := (evalLevel G (Index.mk 1 1)).hom ≫ (levelSliceIso G 1).hom
  have hγ : Canon.IsWeakEquivalence γ := by
    let P : Fin 2 → SSet.{0} := fun _ ↦ mapSpace (corep (Index.mk 1 0)) G
    let κ := Pi.lift fun j : Fin 2 ↦
      mapSpace.precomp (sigmaι (X := fun _ : Fin 2 ↦ corep (Index.mk 1 0)) j) G
    have : IsIso κ := isIso_mapSpace_sigma _ G
    have := isIso_lift_π P
    let ev : mapSpace (corep (Index.mk 1 0)) G ⟶ X.zeroSlice _⦋0⦌ :=
        (evalLevel G (Index.mk 1 0)).hom ≫ (levelSliceIso G 0).hom
    have h := ((hG.isWeakEquivalence_precomp _ isLocal_corners).comp
      (Canon.IsWeakEquivalence.of_isIso κ)).comp (Canon.IsWeakEquivalence.of_isIso
        (CartesianMonoidalCategory.lift (Pi.π P 0) (Pi.π P 1) ≫ (ev ⊗ₘ ev)))
    refine (congrArg Canon.IsWeakEquivalence ?_).mp h
    have hc : ∀ j, mapSpace.precomp (sigmaDesc cornerMap) G ≫ κ ≫ Pi.π P j =
        mapSpace.precomp (cornerMap j) G := fun j ↦ by
      rw [Pi.lift_π]
      exact (Canon.mapSpace.precomp_comp _ _ G).symm
    have hj : ∀ j, (mapSpace.precomp (sigmaDesc cornerMap) G ≫ κ) ≫ Pi.π P j ≫ ev = ω j :=
      fun j ↦ by
        rw [← Category.assoc, Category.assoc _ κ, hc]
    rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift, hj, hj]
  have hend : ∀ j, (mapSpace.precomp endsPart.ι G) ≫ ω j =
      ε ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op := fun j ↦ by
    simp only [ω, ε, Category.assoc]
    rw [levelSliceIso_vertex, ← reassoc_of% precomp_evalLevel]
    rw [← Category.assoc, ← Canon.mapSpace.precomp_comp, cornerMap_ι]
  have hzero : ∀ j, ∀ z, endAt w j = z → SSet.const w ≫ ω j =
      (SSet.const (X.objZero z) : (Δ[0] : SSet.{0}) ⟶ _) := fun j z hz ↦ by
    subst hz
    rw [SSet.const_comp, objZero_eq_levelSliceIso]
    rfl
  have hp : mapSpace.precomp endsPart.ι G ≫ γ =
      ε ≫ CartesianMonoidalCategory.lift
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, hend, hend]
  have hw : SSet.const w ≫ γ = 𝟙 (Δ[0] : SSet.{0}) ≫ CartesianMonoidalCategory.lift
      (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) := by
    rw [CartesianMonoidalCategory.comp_lift, hzero 0 x hx, hzero 1 y hy, Category.id_comp]
  have w' : (ψ ≫ ε) ≫ CartesianMonoidalCategory.lift
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      pullback.snd _ _ ≫ CartesianMonoidalCategory.lift
        (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) := by
    rw [Category.assoc, ← hp, reassoc_of% sq'.w, hw, Category.id_comp]
  have h' := ((isHomotopyPullback_iff_of_isWeakEquivalence (a' := ψ ≫ ε)
    (b' := pullback.snd _ _) (isWeakEquivalence_of_isIso (𝟙 F)) (isWeakEquivalence_of_isIso ε)
    (isWeakEquivalence_of_isIso (𝟙 _)) ((Bridge.isWeakEquivalence_iff _).1 hγ)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    hp hw sq'.w w').1 h).isWeakEquivalence_lift
  refine ⟨fun c ↦ classHom (SSet.mapπ₀ (hoPullback.lift w') c),
    (classHom_bijective (X := X) ?_ x y).comp h'.bijective_mapπ₀, fun v hs ht ↦ ?_⟩
  · exact IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op (NatIso.pi'
      (Fin.cases (Iso.refl _) fun j ↦ j.elim0) :
        Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0 ≅ constIndex)) X)
      (hG.isSegalSpace_levels 1)
  refine (congrArg classHom (SSet.mapπ₀_mk _ _)).trans
    (Eq.trans ?_ (classHom_mk_point _ _ _))
  refine congrArg (fun t ↦ classHom (SSet.π₀.mk t)) (SSet.yonedaEquiv.symm.injective ?_)
  refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
  refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ((hoPullback.comp_lift _ _).trans
    (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  rfl

end CobordismLow.DimensionOne
