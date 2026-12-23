import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm
import Canon.CobordismGeneral.Assembly.Proofs.Steps
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Factorisation
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Universal
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Fibrewise

/-!
# A pairs form across a universal pairing

Let a piece with two labels be composed, after folding them, with a pairing, the first label
staying in the component of a degenerate edge.  The classes of the composite edge are then the
folds of the classes of the second label followed by the pairing, so a universal pairing carries
the pairs form of the second label to that of the composite.  Running this in every power makes
it a weak equivalence.

## Main results

* `CobordismProgram.Walls.isPairsForm_transposedEdge`: the pairs form of the composite edge.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory
open CobordismLow CobordismLow.DimensionOne CobordismLow.Local CobordismGeneral.Values
open CobordismLow.Slices (elementMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

section Values

variable {G V H : DimensionOne.Diagram} {d d' : DimensionOne.Index}

/-- The value of a map at a vertex. -/
abbrev vertexValue (x : (V.obj d) _⦋0⦌) (u : (mapSpace V G) _⦋0⦌) : (G.obj d) _⦋0⦌ :=
  valueAt (elementMap x) u

/-- Maps of indices act on values at vertices. -/
theorem map_vertexValue (k : d ⟶ d') (x : (V.obj d) _⦋0⦌) (u : (mapSpace V G) _⦋0⦌) :
    (G.map k).app _ (vertexValue x u) = vertexValue ((V.map k).app _ x) u :=
  (map_valueAt k _ u).trans (congrArg (valueAt · u) (Slices.corepMap_elementMap k x))

/-- The values of a restriction at vertices. -/
theorem vertexValue_precomp (a : V ⟶ H) (x : (V.obj d) _⦋0⦌) (z : (mapSpace H G) _⦋0⦌) :
    vertexValue x ((mapSpace.precomp a G).app _ z) = vertexValue ((a.app d).app _ x) z :=
  (valueAt_precomp _ a z).trans (congrArg (valueAt · z) (Local.elementMap_comp x a))

/-- A value is the value at the image of the identity. -/
theorem valueAt_eq_vertexValue (f : corep d ⟶ V) (u : (mapSpace V G) _⦋0⦌) :
    valueAt f u = vertexValue ((f.app d).app _ (𝟙 d)) u :=
  (evalCorep_precomp_eq_vertexNatTrans f u).trans
    ((evalCorep_precomp_eq_vertexNatTrans (elementMap _) u).trans
      (congrArg _ (Slices.elementMap_app_id _))).symm

/-- An edge in the component of a degenerate one gives an isomorphism. -/
theorem isIso_edgeClass_of_π₀_eq (hG : IsTarget G) {e : (G.obj (DimensionOne.Index.mk 1 1)) _⦋0⦌}
    {P : (G.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (h : SSet.π₀.mk e = SSet.π₀.mk
      ((G.map (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1)))).app _ P))
    {x y : (atLabels G 1).Obj} (hs : edgeStart e = x) (ht : edgeEnd e = y) :
    IsIso (edgeClass e hs ht) := by
  have hk : ∀ k : ℕ, SSet.KanComplex ((atLabels G 1).zeroSlice _⦋k⦌) := fun k ↦ by
    have := hG.kanComplex_obj (DimensionOne.Index.mk 1 k)
    exact isFibrant_of_fibration (levelSliceIso G k).inv
  have h' := congrArg (SSet.mapπ₀ (levelSliceIso G 1).hom) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  refine hoCat.isIso_homOfEdge_of_isInvertible _ _ _ _
    ((isInvertible_congr_of_π₀_mk_eq hk (h'.trans (congrArg SSet.π₀.mk ?_))).2
      (isInvertible_degenerate _ ((atLabels G 1).objZero P)))
  exact (map_sliceSimplex (SimplexCategory.σ (0 : Fin 1)) P).symm.trans
    (congrArg _ (sliceSimplex_zero P))

/-- The ends of an attached edge are the values at the vertices which attach it. -/
theorem endAt_attach {a : V ⟶ H} [Mono a] {s : (H.obj (DimensionOne.Index.mk 1 1)) _⦋0⦌}
    {v : endsPart.toDiagram ⟶ V} (w : v ≫ a = endsPart.ι ≫ elementMap s) (j : Fin 2)
    {x : (V.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (h : (H.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app _ s = (a.app _).app _ x)
    (u : (mapSpace V G) _⦋0⦌) :
    endAt ((mapSpace.precomp v G).app _ u) j = vertexValue x u := by
  have e : cornerMap j ≫ v = elementMap x := by
    rw [← cancel_mono a, Category.assoc, w, ← Category.assoc, cornerMap_ι,
      Slices.corepMap_elementMap, h, Local.elementMap_comp]
  exact (valueAt_precomp (cornerMap j) v u).trans (congrArg (valueAt · u) e)

/-- The pairs form of all caps is a weak equivalence onto the maps out of the pushout. -/
theorem isPairsForm_univ_iff {O N B T : DimensionOne.Diagram} {v : O ⟶ N} {i : O ⟶ B}
    {a : N ⟶ T} {c : B ⟶ T} (w : v ≫ a = i ≫ c) :
    IsPairsForm (Z := G) w Set.univ ↔
      Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc a c w) G) := by
  have := CobordismGeneral.Assembly.isIso_componentsSubcomplex_ι
    (pullback (mapSpace.precomp v G) (mapSpace.precomp i G))
    (S := SSet.mapπ₀ (pullback.snd (mapSpace.precomp v G) (mapSpace.precomp i G)) ⁻¹' Set.univ)
    Set.preimage_univ
  let κ : mapSpace (pushout v i) G ⟶ pullback (mapSpace.precomp v G) (mapSpace.precomp i G) :=
    pullback.lift (mapSpace.precomp (pushout.inl v i) G) (mapSpace.precomp (pushout.inr v i) G)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, pushout.condition])
  have : IsIso κ := by
    have h := Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout v i) G
    rw [show κ = h.isoPullback.hom from pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)]
    infer_instance
  have e : pairsMap w G = mapSpace.precomp (pushout.desc a c w) G ≫ κ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Canon.mapSpace.precomp_comp,
        pushout.inl_desc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Canon.mapSpace.precomp_comp,
        pushout.inr_desc]
  constructor
  · rintro ⟨h, hw⟩
    have hw' := hw.comp (Canon.IsWeakEquivalence.of_isIso
      (Canon.componentsSubcomplex _ _).ι)
    rw [Canon.componentsLift_ι, e] at hw'
    exact (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso κ)).1 hw'
  · intro hw
    have h : ∀ z, SSet.π₀.mk ((pairsMap w G).app (op ⦋0⦌) z) ∈
        SSet.mapπ₀ (pullback.snd (mapSpace.precomp v G) (mapSpace.precomp i G)) ⁻¹' Set.univ :=
      fun _ ↦ Set.mem_univ _
    refine ⟨h, (Canon.IsWeakEquivalence.comp_iff_left
      (.of_isIso (Canon.componentsSubcomplex _ _).ι)).1 ?_⟩
    rw [Canon.componentsLift_ι, e]
    exact hw.comp (.of_isIso κ)

/-- A map restricting to a weak equivalence does so into every power. -/
theorem isWeakEquivalence_precomp_power (hG : IsTarget G) {f : V ⟶ H}
    (hf : Canon.IsWeakEquivalence (mapSpace.precomp f G)) (L : SSet.{0}) :
    Canon.IsWeakEquivalence (mapSpace.precomp f (G ⋙ ihom L)) := by
  have := hG.kanComplex
  refine (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso (powerMapIso G L V).hom)).1 ?_
  rw [precomp_powerMapIso]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (Local.isWeakEquivalence_ihom_map L hf)

end Values

section Edge

variable {G V H : DimensionOne.Diagram} {a : V ⟶ H}
  {y : (H.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌}
  {y₂ : (H.obj (DimensionOne.Index.mk 2 1)) _⦋0⦌}
  (hy : (H.map (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1)).app (op ⦋0⦌) y₂ =
    (H.map (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)))).app (op ⦋0⦌) y)
  {p : dualBase ⟶ V}
  (he : (a.app _).app (op ⦋0⦌) ((p.app _).app (op ⦋0⦌)
      ((dualBase.arrow.app (DimensionOne.Index.mk 1 1)).app (op ⦋0⦌) (𝟙 _))) =
    (H.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) y)
  (hT : (a.app _).app (op ⦋0⦌) ((p.app _).app (op ⦋0⦌)
      ((dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))) =
    (H.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) y₂)
  {S : (V.obj (DimensionOne.Index.mk 2 0)) _⦋0⦌}
  (hS : (a.app _).app (op ⦋0⦌) S =
    (H.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) y₂)
  {l : (V.obj (DimensionOne.Index.mk 1 1)) _⦋0⦌}
  (hl : (a.app _).app (op ⦋0⦌) l =
    (H.map (labelsIndex (SegalGamma.segalMorphism 2 0) 1)).app (op ⦋0⦌) y₂)

include hy he hT hS hl

/-- Over given values off the piece, the class of the composite edge is a bijective function of
the class of the second label, so restriction to the composite edge is bijective on components
when restriction to the second label is a weak equivalence. -/
theorem bijective_mapπ₀_composite [Mono a] (hG : IsTarget G)
    {P : (V.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (hP : SSet.π₀.mk l = SSet.π₀.mk
      ((V.map (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1)))).app (op ⦋0⦌) P))
    {vc vs : endsPart.toDiagram ⟶ V}
    (wc : vc ≫ a = endsPart.ι ≫ elementMap
      ((H.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app (op ⦋0⦌) y₂))
    (ws : vs ≫ a = endsPart.ι ≫ elementMap
      ((H.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌) y))
    (hc : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc a _ wc) G))
    (u : (mapSpace V G) _⦋0⦌)
    (hu : IsUniversalArrow (levelsOf G) (pairingHom ((mapSpace.precomp p G).app (op ⦋0⦌) u)))
    {t : (Δ[0] : SSet.{0}) ⟶ mapSpace V G} (ht : t = SSet.const u)
    (r : pullback (mapSpace.precomp a G) t ⟶
      pullback (mapSpace.precomp (pushout.inl vs endsPart.ι) G) t)
    (hr : r ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (pushout.desc a _ ws) G) :
    Function.Bijective (SSet.mapπ₀ r) := by
  subst ht
  let fold : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.ofFun (m' := 1) ![1, 1]
  let q := (mapSpace.precomp p G).app (op ⦋0⦌) u
  let S' := vertexValue S u
  let U' := objMap ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![])) (pairingUnit q)
  have hT' : pairingPoints q = vertexValue ((p.app _).app _
      ((dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))) u :=
    (valueAt_precomp dualBase.points p u).trans (valueAt_eq_vertexValue _ u)
  have he' : pairingArrow q = vertexValue ((p.app _).app _
      ((dualBase.arrow.app (DimensionOne.Index.mk 1 1)).app (op ⦋0⦌) (𝟙 _))) u :=
    (valueAt_precomp dualBase.arrow p u).trans (valueAt_eq_vertexValue _ u)
  -- the arrow of the pairing and the identification of the first labels
  have hf : IsUniversalArrow (levelsOf G)
      (edgeClass (pairingArrow q) (edgeStart_pairingArrow q) (edgeEnd_pairingArrow q)) := by
    have e : pairingHom q =
        edgeClass (pairingArrow q) (edgeStart_pairingArrow q) (edgeEnd_pairingArrow q) :=
      hoCat.homOfEdge_congr _ (levelEdge_eq_sliceSimplex _) _ _ _ _
    exact e ▸ hu
  have nat : ∀ {d d' : DimensionOne.Index} (k : d ⟶ d') (x : (V.obj d) _⦋0⦌),
      (a.app d').app (op ⦋0⦌) ((V.map k).app _ x) = (H.map k).app _ ((a.app d).app _ x) :=
    fun k x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality k) _) x
  have lend : ∀ j : Fin 2, ∀ x : (V.obj (DimensionOne.Index.mk 2 0)) _⦋0⦌,
      (a.app _).app (op ⦋0⦌) x =
        (H.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌) y₂ →
      (G.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app _ (vertexValue l u) =
        objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0)) (vertexValue x u) := by
    intro j x hx
    refine ((map_vertexValue _ l u).trans (congrArg (vertexValue · u) ?_)).trans
      (map_vertexValue (labelsIndex (SegalGamma.segalMorphism 2 0) 0) x u).symm
    refine (mono_iff_injective ((a.app _).app (op ⦋0⦌))).1 inferInstance ?_
    rw [nat, nat, hl, hx]
    exact map_vertexIndex_labelsIndex (G := H) (SegalGamma.segalMorphism 2 0) j y₂
  have hls := lend 0 S hS
  have hlt : edgeEnd (vertexValue l u) =
      objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0)) (pairingPoints q) :=
    (lend 1 _ hT).trans (congrArg _ hT'.symm)
  have : IsIso (edgeClass (vertexValue l u) hls hlt) := by
    refine isIso_edgeClass_of_π₀_eq hG (P := vertexValue P u) ?_ hls hlt
    have h := congrArg (SSet.mapπ₀ ((vertexNatTrans u).app _)) hP
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    have hv : ∀ {d : DimensionOne.Index} (x : (V.obj d) _⦋0⦌),
        vertexValue x u = ((vertexNatTrans u).app d).app (op ⦋0⦌) x := fun x ↦
      (evalCorep_precomp_eq_vertexNatTrans (elementMap x) u).trans
        (congrArg _ (Slices.elementMap_app_id x))
    rw [map_vertexValue, hv, hv]
    exact h
  obtain ⟨F, hF, hF'⟩ := exists_bijective_fold hG.isSymmetricMonoidal hf (hoCat.mk S')
    (@asIso _ _ _ _ (edgeClass (vertexValue l u) hls hlt) this)
  -- the ends of the two edges
  have endc : ∀ j : Fin 2, ∀ x : (V.obj (DimensionOne.Index.mk 2 0)) _⦋0⦌,
      (a.app _).app (op ⦋0⦌) x =
        (H.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌) y₂ →
      endAt ((mapSpace.precomp vc G).app _ u) j =
        objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 1)) (vertexValue x u) := by
    intro j x hx
    refine (endAt_attach wc j
      (x := (V.map (labelsIndex (SegalGamma.segalMorphism 2 1) 0)).app _ x) ?_ u).trans
      (map_vertexValue _ x u).symm
    rw [nat, hx]
    exact map_vertexIndex_labelsIndex (G := H) (SegalGamma.segalMorphism 2 1) j y₂
  have hv : ∀ (j j' : Fin 3) (i i' : Fin 2),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.δ j =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ i' ≫ SimplexCategory.δ j' →
      (H.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌)
          ((H.map (vertexIndex 1 (SimplexCategory.δ j))).app _ y) =
        (H.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i'))).app _
          ((H.map (vertexIndex 1 (SimplexCategory.δ j'))).app _ y) := fun j j' i i' h ↦ by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← Functor.map_comp, DimensionOne.vertexIndex_comp, DimensionOne.vertexIndex_comp, h]
  have ends₀ : endAt ((mapSpace.precomp vs G).app _ u) 0 =
      objMap ((levelsOf G).map fold) S' := by
    refine (endAt_attach ws 0 (x := (V.map (labelsIndex fold 0)).app _ S) ?_ u).trans
      (map_vertexValue _ S u).symm
    rw [hv 1 2 0 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))), ← hy,
      nat, hS]
    exact map_vertexIndex_labelsIndex (G := H) fold 0 y₂
  have ends₁ : endAt ((mapSpace.precomp vs G).app _ u) 1 = U' := by
    refine (endAt_attach ws 1 (x := (V.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app _
      ((p.app _).app _ ((dualBase.arrow.app (DimensionOne.Index.mk 1 1)).app (op ⦋0⦌) (𝟙 _))))
      ?_ u).trans ((map_vertexValue _ _ u).symm.trans
        ((congrArg _ he'.symm).trans (edgeEnd_pairingArrow q)))
    rw [hv 1 0 1 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))), nat, he]
  obtain ⟨cA, hcA, hcA'⟩ :=
    exists_bijective_edgeClass hG (IsPushout.of_hasPushout vs endsPart.ι) u ends₀ ends₁
  obtain ⟨cC, hcC, hcC'⟩ :=
    exists_bijective_edgeClass hG (IsPushout.of_hasPushout vc endsPart.ι) u (endc 0 S hS)
      ((endc 1 _ hT).trans (congrArg _ hT'.symm))
  -- the restriction to the second label over the same values
  have := hG.fibration_precomp a
  have : Mono (pushout.inl vc endsPart.ι) :=
    Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout vc endsPart.ι)
  have := hG.fibration_precomp (pushout.inl vc endsPart.ι)
  have hk := hG.kanComplex
  have := hk V
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := Canon.kanComplex_point
  have wp : mapSpace.precomp (pushout.desc a _ wc) G ≫
      mapSpace.precomp (pushout.inl vc endsPart.ι) G = mapSpace.precomp a G := by
    rw [← Canon.mapSpace.precomp_comp, pushout.inl_desc]
  have hb := ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.pullback_map_left hc wp
    (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _))).bijective_mapπ₀
  let rC := pullback.map (mapSpace.precomp a G) (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)
    (mapSpace.precomp (pushout.inl vc endsPart.ι) G) (SSet.const u)
    (mapSpace.precomp (pushout.desc a _ wc) G) (𝟙 _) (𝟙 _) (by simp [wp]) (by simp)
  have hrC : rC ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (pushout.desc a _ wc) G := pullback.lift_fst _ _ _
  have key : cA ∘ SSet.mapπ₀ r = F ∘ cC ∘ SSet.mapπ₀ rC := by
    funext c
    obtain ⟨v, rfl⟩ := c.mk_surjective
    change cA (SSet.mapπ₀ r (SSet.π₀.mk v)) = F (cC (SSet.mapπ₀ rC (SSet.π₀.mk v)))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    set z := (pullback.fst (mapSpace.precomp a G)
      (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)).app _ v
    have hz : (mapSpace.precomp a G).app _ z = u := precomp_fst_app a u v
    have inV : ∀ {d : DimensionOne.Index} (x : (V.obj d) _⦋0⦌),
        vertexValue ((a.app d).app _ x) z = vertexValue x u := fun x ↦ by
      rw [← vertexValue_precomp, hz]
    let e := vertexValue y₂ z
    have hs : edgeStart e = S' := (map_vertexValue _ y₂ z).trans (by rw [← hS, inV])
    have ht : edgeEnd e = pairingPoints q :=
      (map_vertexValue _ y₂ z).trans (by rw [← hT, inV, hT'])
    have h₀ : (hoCat.map ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).map
        (edgeClass e hs ht) = edgeClass (vertexValue l u) hls hlt :=
      (map_edgeClass_label _ e hs ht).trans (edgeClass_congr
        ((map_vertexValue _ y₂ z).trans (by rw [← hl, inV])) _ _)
    have hA := valueAt_restriction hr (pushout.inr vs endsPart.ι) v
    rw [pushout.inr_desc] at hA
    have hC := valueAt_restriction hrC (pushout.inr vc endsPart.ι) v
    rw [pushout.inr_desc] at hC
    have tri : ∀ j, (G.map (vertexIndex 1 (SimplexCategory.δ (j : Fin 3)))).app _
        (vertexValue y z) = vertexValue ((H.map (vertexIndex 1 (SimplexCategory.δ j))).app _ y) z :=
      fun j ↦ map_vertexValue _ y z
    have t₀ : (G.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app _ (vertexValue y z) =
        pairingArrow q := by rw [tri, ← he, inV, he']
    have t₂ : (G.map (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)))).app _ (vertexValue y z) =
        (G.map (labelsIndex fold 1)).app _ e := by
      rw [tri, ← hy, map_vertexValue]
    have hs₁ : edgeStart ((G.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app _ e) =
        objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 1)) S' :=
      (map_vertexIndex_labelsIndex _ 0 e).trans (congrArg _ hs)
    have ht₁ : edgeEnd ((G.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app _ e) =
        objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 1)) (pairingPoints q) :=
      (map_vertexIndex_labelsIndex _ 1 e).trans (congrArg _ ht)
    have eC : (G.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app _ e = _ :=
      (map_vertexValue _ y₂ z).trans hC.symm
    have eA : (G.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app _ (vertexValue y z) = _ :=
      (tri 1).trans hA.symm
    have hsA : edgeStart ((G.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app _
        (vertexValue y z)) = objMap ((levelsOf G).map fold) S' := by
      rw [tri]
      refine (map_vertexValue _ _ z).trans ?_
      rw [hv 1 2 0 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))), ← hy]
      exact ((congrArg (vertexValue · z) (map_vertexIndex_labelsIndex (G := H) fold 0 y₂)).trans
        (map_vertexValue _ _ z).symm).trans (congrArg _ ((map_vertexValue _ _ z).symm.trans hs))
    have htA : edgeEnd ((G.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app _
        (vertexValue y z)) = U' := by
      rw [tri]
      refine (map_vertexValue _ _ z).trans ?_
      rw [hv 1 0 1 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))),
        ← map_vertexValue, ← tri, t₀]
      exact edgeEnd_pairingArrow q
    rw [hcA' _ (eA ▸ hsA) (eA ▸ htA), hcC' _ (eC ▸ hs₁) (eC ▸ ht₁),
      edgeClass_congr eA.symm, edgeClass_congr eC.symm]
    refine Eq.trans ?_ (congrArg F (map_edgeClass_label (SegalGamma.segalMorphism 2 1) e hs ht))
    refine Eq.trans ?_ (hF' (edgeClass e hs ht) h₀).symm
    refine Eq.trans ?_ (congrArg (· ≫ _) (map_edgeClass_label fold e hs ht)).symm
    exact (edgeClass_comp_of_triangle _ t₂ t₀ rfl _ _ (edgeStart_pairingArrow q)
      (edgeEnd_pairingArrow q) hsA htA).symm
  exact (Function.Bijective.of_comp_iff' hcA _).1 (key ▸ hF.comp (hcC.comp hb))

/-- Into a target, the composite edge has the pairs form when the pairing is universal on
dualisable points and the second label has the pairs form. -/
theorem isPairsForm_composite [Mono a] (hG : IsTarget G) (hA : IsSymmetricMonoidal (levelsOf G))
    {P : (V.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (hP : SSet.π₀.mk l = SSet.π₀.mk
      ((V.map (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1)))).app (op ⦋0⦌) P))
    (huniv : ∀ Z : (mapSpace V G) _⦋0⦌,
      IsUniversalArrow (levelsOf G) (pairingHom ((mapSpace.precomp p G).app (op ⦋0⦌) Z)) ∧
        IsDualizable hA (objMap ((levelsOf G).map Labels.pr₀)
          (pairingPoints ((mapSpace.precomp p G).app (op ⦋0⦌) Z))))
    {vc vs : endsPart.toDiagram ⟶ V}
    (wc : vc ≫ a = endsPart.ι ≫ elementMap
      ((H.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app (op ⦋0⦌) y₂))
    (ws : vs ≫ a = endsPart.ι ≫ elementMap
      ((H.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌) y))
    (hc : IsPairsForm (Z := G) wc Set.univ) :
    IsPairsForm (Z := G) ws Set.univ := by
  rw [isPairsForm_univ_iff] at hc ⊢
  have := hG.kanComplex V
  have := hG.fibration_precomp a
  have : Mono (pushout.inl vs endsPart.ι) :=
    Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout vs endsPart.ι)
  have := hG.fibration_precomp (pushout.inl vs endsPart.ι)
  refine Canon.IsWeakEquivalence.of_fibres (p := mapSpace.precomp a G)
    (p' := mapSpace.precomp (pushout.inl vs endsPart.ι) G)
    (by rw [← Canon.mapSpace.precomp_comp, pushout.inl_desc]) fun u ↦ ?_
  refine isWeakEquivalence_restriction_of_powers (i := pushout.inl vs endsPart.ι) (i' := a)
    (s := SSet.const u) (pushout.desc a _ ws) (pushout.inl_desc _ _ _) _
    (pullback.lift_fst _ _ _) fun L rL hrL ↦ ?_
  obtain ⟨hu, hd⟩ := huniv u
  have hu' := isUniversalArrow_postcomp (constPower G L)
    ((mapSpace.precomp p G).app (op ⦋0⦌) u) hA (hG.power L).isSymmetricMonoidal hu hd
  exact bijective_mapπ₀_composite hy he hT hS hl (hG.power L) hP wc ws
    (isWeakEquivalence_precomp_power hG hc L)
    ((mapSpace.postcomp V (constPower G L)).app (op ⦋0⦌) u) hu'
    (SSet.const_comp _ _) rL hrL

end Edge

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **The pairs form across a universal pairing.** If a piece with two labels has its first label
in the component of a degenerate edge, is composed after folding with a universal pairing on
dualisable points, and has the pairs form along its second label, the composite edge has the
pairs form. -/
theorem isPairsForm_transposedEdge (hC : IsSymmetricMonoidalComplete C)
    {V H : DimensionOne.Diagram} (a : V ⟶ H) [Mono a]
    (y : (H.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌) (y₂ : (H.obj (DimensionOne.Index.mk 2 1)) _⦋0⦌)
    (hy : (H.map (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1)).app (op ⦋0⦌) y₂ =
      (H.map (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)))).app (op ⦋0⦌) y)
    (p : dualBase ⟶ V)
    (he : (a.app _).app (op ⦋0⦌) ((p.app _).app (op ⦋0⦌)
        ((dualBase.arrow.app (DimensionOne.Index.mk 1 1)).app (op ⦋0⦌) (𝟙 _))) =
      (H.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) y)
    (hT : (a.app _).app (op ⦋0⦌) ((p.app _).app (op ⦋0⦌)
        ((dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))) =
      (H.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) y₂)
    (S : (V.obj (DimensionOne.Index.mk 2 0)) _⦋0⦌)
    (hS : (a.app _).app (op ⦋0⦌) S =
      (H.map (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) y₂)
    (l : (V.obj (DimensionOne.Index.mk 1 1)) _⦋0⦌)
    (hl : (a.app _).app (op ⦋0⦌) l =
      (H.map (labelsIndex (SegalGamma.segalMorphism 2 0) 1)).app (op ⦋0⦌) y₂)
    (P : (V.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌)
    (hP : SSet.π₀.mk l = SSet.π₀.mk
      ((V.map (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1)))).app (op ⦋0⦌) P))
    (huniv : ∀ Z : (mapSpace V (Local.model C)) _⦋0⦌,
      IsUniversalArrow (levelsOf (Local.model C))
          (pairingHom ((mapSpace.precomp p (Local.model C)).app (op ⦋0⦌) Z)) ∧
        IsDualizable (isSymmetricMonoidal_model hC)
          (objMap ((levelsOf (Local.model C)).map Labels.pr₀)
            (pairingPoints ((mapSpace.precomp p (Local.model C)).app (op ⦋0⦌) Z))))
    {vc vs : endsPart.toDiagram ⟶ V}
    (wc : vc ≫ a = endsPart.ι ≫ elementMap
      ((H.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app (op ⦋0⦌) y₂))
    (ws : vs ≫ a = endsPart.ι ≫ elementMap
      ((H.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌) y))
    (hc : IsPairsForm (Z := Local.model C) wc Set.univ) :
    IsPairsForm (Z := Local.model C) ws Set.univ := by
  exact isPairsForm_composite hy he hT hS hl (isTarget_model hC) (isSymmetricMonoidal_model hC)
    hP huniv wc ws hc

end CobordismProgram.Walls
