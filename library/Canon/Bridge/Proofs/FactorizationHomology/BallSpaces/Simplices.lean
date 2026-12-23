import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.DiscInverse
import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.Equivalence
import Canon.FactorizationHomology.FramedOperad

/-!
# Continuous families of discs as simplices of spaces of morphisms

The simplices of the singular simplicial set of the space of morphisms from balls to open pieces
of a framed submanifold are the continuous families of framed discs, so the families smooth along
fibres are weakly equivalent to it.

## Main definitions

* `Canon.ContinuousDiscs.toHom`: the map to the singular simplicial set.

## Main results

* `Canon.ContinuousDiscs.isIso_toHom`;
* `Canon.DiscsInOpens.isWeakEquivalence_toHom`.
-/

noncomputable section

open CategoryTheory Opposite Set Topology Simplicial TopologicalSpace
open scoped unitInterval
open FactorizationHomology (FrFam Piece Emb1)

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}
  (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- The family of balls indexed by a finite pointed set. -/
abbrev SegalGamma.balls (n : ℕ) (X : SegalGamma) : FrFam.{0} n :=
  FrFam.of fun _ : Fin X.card ↦ Sum.inr (FactorizationHomology.FramedManifold.ball n)

/-- The family of framed manifolds of the members of a tuple of open subsets. -/
abbrev OpenTuple.pieces (U : OpenTuple M.carrier) : FrFam.{0} n :=
  FrFam.of fun j ↦ Sum.inr (M.openPiece L hL (U.member j))

namespace ContinuousDiscs

variable {X : SegalGamma} {U : OpenTuple M.carrier} {l : ℕ} (d : ContinuousDiscs M X U l)

/-- A disc of a family at a point of the simplex, in its member. -/
def framedDisc (i : Fin X.card) (j : Fin U.index.card) (h : d.map.toFun i = some j)
    (s : TopologicalSimplex l) : FramedDisc M (U.member j) where
  toFun := ⟨fun x ↦ ⟨(d.disc i (by simp [h])).toFun (x, s), d.inside i _ j h x s⟩,
    ((d.disc i (by simp [h])).toFun.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  homotopy := (d.disc i (by simp [h])).homotopy.comp ⟨fun q ↦ ((q.1, s), q.2), by fun_prop⟩
  smooth := (d.disc i (by simp [h])).smooth s
  injective x y hxy := (d.disc i (by simp [h])).injective s (congrArg Subtype.val hxy)
  det_ne_zero q := (d.disc i (by simp [h])).det_ne_zero _
  homotopy_zero x := (d.disc i (by simp [h])).homotopy_zero _
  homotopy_one x a := (d.disc i (by simp [h])).homotopy_one x s a

theorem continuous_framedDisc (i : Fin X.card) (j : Fin U.index.card)
    (h : d.map.toFun i = some j) :
    Continuous fun s ↦ (d.framedDisc i j h s).toEmb1 L hL :=
  FramedDisc.continuous_toEmb1 L hL
    (((d.disc i (by simp [h])).toFun.continuous.comp continuous_swap).subtype_mk _)
    ((d.disc i (by simp [h])).homotopy.continuous.comp
      (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))

open scoped Classical in
/-- The embeddings of a member in the members of the target at a point of the simplex. -/
def emb (i : Fin X.card) (s : TopologicalSimplex l) (j : Fin U.index.card) :
    Option (Emb1 ((SegalGamma.balls n X).piece i) ((U.pieces L hL).piece j)) :=
  if h : d.map.toFun i = some j then some ((d.framedDisc i j h s).toEmb1 L hL) else none

theorem emb_eq (i : Fin X.card) (s : TopologicalSimplex l) (j : Fin U.index.card)
    (h : d.map.toFun i = some j) :
    d.emb L hL i s j = some ((d.framedDisc i j h s).toEmb1 L hL) :=
  dif_pos h

/-- The morphism of a family at a point of the simplex. -/
def homAt (s : TopologicalSimplex l) : SegalGamma.balls n X ⟶ U.pieces L hL :=
  ⟨fun i ↦ FrFam.Slot.ofOption (Y := U.pieces L hL) (d.map.toFun i) (d.emb L hL i s),
    FrFam.Slot.isDisjoint_ofOption _ _ fun i i' j ε ε' hne hi hi' hε hε' ↦ by
      rw [d.emb_eq L hL i s j hi] at hε
      rw [d.emb_eq L hL i' s j hi'] at hε'
      obtain rfl := Option.some.inj hε
      obtain rfl := Option.some.inj hε'
      rw [FramedDisc.range_toEmb1_map, FramedDisc.range_toEmb1_map]
      refine disjoint_image_of_injective (M.openPieceHomeomorph L hL _).injective
        (disjoint_left.2 ?_)
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact d.disjoint i i' (by simp [hi]) (by simp [hi']) hne (hi.trans hi'.symm) x y s
        (congrArg Subtype.val hy).symm⟩

theorem homAt_eq_inr (i : Fin X.card) (s : TopologicalSimplex l) (j : Fin U.index.card)
    (h : d.map.toFun i = some j) :
    (d.homAt L hL s).1 i = Sum.inr ⟨j, (d.framedDisc i j h s).toEmb1 L hL⟩ := by
  show FrFam.Slot.ofOption (Y := U.pieces L hL) (d.map.toFun i) _ = _
  rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (d.emb_eq L hL i s j h)

theorem homAt_eq_inl (i : Fin X.card) (s : TopologicalSimplex l) (h : d.map.toFun i = none) :
    (d.homAt L hL s).1 i = Sum.inl PUnit.unit := by
  show FrFam.Slot.ofOption (Y := U.pieces L hL) (d.map.toFun i) _ = _
  rw [h]
  rfl

theorem continuous_homAt : Continuous (d.homAt L hL) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  rcases h : d.map.toFun i with _ | j
  · exact continuous_const.congr fun s ↦ rfl
  · refine ((continuous_inr (X := PUnit.{1}) (Y := Σ j, Emb1 ((SegalGamma.balls n X).piece i)
        ((U.pieces L hL).piece j))).comp
      (continuous_sigmaMk.comp (d.continuous_framedDisc L hL i j h))).congr
      fun s ↦ ?_
    exact (FrFam.Slot.ofOption_some_of_eq_some (Y := U.pieces L hL) (e := d.emb L hL i s)
      (d.emb_eq L hL i s j h)).symm

theorem index_homAt (s : TopologicalSimplex l) :
    FrFam.Hom.index (d.homAt L hL s) = d.map.toFun :=
  funext fun i ↦ FrFam.Slot.index_ofOption _ _ fun j h ↦ by
    rw [d.emb_eq L hL i s j h]
    exact Option.some_ne_none _

/-- The continuous family of morphisms of a family. -/
def homFamily : C(TopologicalSimplex l, SegalGamma.balls n X ⟶ U.pieces L hL) :=
  ⟨d.homAt L hL, d.continuous_homAt L hL⟩

variable (X U)

theorem homFamily_injective :
    Function.Injective (homFamily (X := X) (U := U) (l := l) L hL) := by
  intro d d' e
  have hm : d.map = d'.map := SegalGamma.Hom.ext (by
    rw [← d.index_homAt L hL (stdSimplex.vertex 0), ← d'.index_homAt L hL (stdSimplex.vertex 0)]
    exact congrArg (fun c : C(TopologicalSimplex l,
      SegalGamma.balls n X ⟶ U.pieces L hL) ↦
      FrFam.Hom.index (c (stdSimplex.vertex 0))) e)
  refine ext hm fun i h h' ↦ ?_
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
  have hj' : d'.map.toFun i = some j := by rw [← hm]; exact hj
  have hs : ∀ s, d.framedDisc i j hj s = d'.framedDisc i j hj' s := fun s ↦ by
    have := congrArg (fun c : C(TopologicalSimplex l,
      SegalGamma.balls n X ⟶ U.pieces L hL) ↦ (c s).1 i) e
    change (d.homAt L hL s).1 i = (d'.homAt L hL s).1 i at this
    rw [d.homAt_eq_inr L hL i s j hj, d'.homAt_eq_inr L hL i s j hj'] at this
    exact FramedDisc.toEmb1_injective L hL (eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2)
  exact ContinuousDisc.ext_apply
    (fun x s ↦ congrArg (fun D : FramedDisc M (U.member j) ↦ (D.toFun x).1) (hs s))
    fun x s t ↦ congrArg (fun D : FramedDisc M (U.member j) ↦ D.homotopy (x, t)) (hs s)

theorem homFamily_surjective :
    Function.Surjective (homFamily (X := X) (U := U) (l := l) L hL) := by
  intro c
  have : PreconnectedSpace (TopologicalSimplex l) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (l + 1))).isPreconnected
  let m : X ⟶ U.index := ⟨FrFam.Hom.index (c (stdSimplex.vertex 0))⟩
  have hidx : ∀ s i, ((c s).1 i).index = m.toFun i := fun s i ↦
    congrFun (((FrFam.isLocallyConstant_hom_index _ _).comp_continuous
      c.continuous).apply_eq_of_preconnectedSpace s (stdSimplex.vertex 0)) i
  have hsome : ∀ i j, m.toFun i = some j → ∀ s, ∃ e : FramedDisc M (U.member j),
      (c s).1 i = Sum.inr ⟨j, e.toEmb1 L hL⟩ := fun i j hj s ↦ by
    have h := (hidx s i).trans hj
    rcases hc : (c s).1 i with u | ⟨j', e⟩
    · rw [hc] at h
      exact (Option.some_ne_none j h.symm).elim
    · rw [hc] at h
      obtain rfl : j' = j := Option.some.inj h
      obtain ⟨D, rfl⟩ := FramedDisc.exists_toEmb1_eq L hL e
      exact ⟨D, rfl⟩
  choose F hF using hsome
  have hcont : ∀ i j h, Continuous fun s ↦ (F i j h s).toEmb1 L hL := fun i j h ↦ by
    have hi : IsInducing fun e : Emb1 ((SegalGamma.balls n X).piece i) ((U.pieces L hL).piece j) ↦
        (Sum.inr ⟨j, e⟩ : FrFam.Slot ((SegalGamma.balls n X).piece i) (U.pieces L hL)) :=
      ((IsOpenEmbedding.inr (X := PUnit.{1})).comp (@IsOpenEmbedding.sigmaMk _
        (fun j ↦ Emb1 ((SegalGamma.balls n X).piece i) ((U.pieces L hL).piece j))
        _ j)).isInducing
    refine (hi.continuous_iff (f := fun s ↦ (F i j h s).toEmb1 L hL)).2 ?_
    exact ((continuous_apply i).comp (continuous_subtype_val.comp c.continuous)).congr
      fun s ↦ hF i j h s
  let tgt : ∀ i, m.toFun i ≠ none → Fin U.index.card := fun i h ↦
    (m.toFun i).get (Option.isSome_iff_ne_none.2 h)
  have htgt : ∀ i h, m.toFun i = some (tgt i h) := fun i h ↦ (Option.some_get _).symm
  let D : ∀ i, m.toFun i ≠ none → ContinuousDisc M (TopologicalSimplex l) := fun i h ↦
    { toFun := ⟨fun q ↦ ((F i _ (htgt i h) q.2).toFun q.1).1, continuous_subtype_val.comp
        ((FramedDisc.continuous_uncurry_toFun (hcont i _ (htgt i h))).comp continuous_swap)⟩
      homotopy := ⟨fun q ↦ (F i _ (htgt i h) q.1.2).homotopy (q.1.1, q.2),
        (FramedDisc.continuous_uncurry_homotopy (hcont i _ (htgt i h))).comp
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd))⟩
      smooth := fun s ↦ (F i _ (htgt i h) s).smooth
      injective := fun s x y e ↦ (F i _ (htgt i h) s).injective (Subtype.ext e)
      det_ne_zero := fun q ↦ (F i _ (htgt i h) q.1.2).det_ne_zero _
      homotopy_zero := fun p ↦ (F i _ (htgt i h) p.2).homotopy_zero _
      homotopy_one := fun x s a ↦ (F i _ (htgt i h) s).homotopy_one x a }
  have hval : ∀ i j (hj : m.toFun i = some j) (h : m.toFun i ≠ none) x s,
      (D i h).toFun (x, s) = ((F i j hj s).toFun x).1 := fun i j hj h x s ↦ by
    obtain rfl : j = tgt i h := Option.some.inj (hj.symm.trans (htgt i h))
    rfl
  have hvalH : ∀ i j (hj : m.toFun i = some j) (h : m.toFun i ≠ none) x s t,
      (D i h).homotopy ((x, s), t) = (F i j hj s).homotopy (x, t) := fun i j hj h x s t ↦ by
    obtain rfl : j = tgt i h := Option.some.inj (hj.symm.trans (htgt i h))
    rfl
  refine ⟨{ map := m
            disc := D
            inside := fun i h j hj x s ↦ by
              rw [hval i j hj h x s]
              exact ((F i j hj s).toFun x).2
            disjoint := fun i i' h h' hne he x y s hxy ↦ ?_ },
    ContinuousMap.ext fun s ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    have hj' : m.toFun i' = some j := he ▸ hj
    rw [hval i j hj h x s, hval i' j hj' h' y s] at hxy
    have hd := (c s).2 i i' j _ _ hne (hF i j hj s) (hF i' j hj' s)
    rw [FramedDisc.range_toEmb1_map, FramedDisc.range_toEmb1_map] at hd
    exact disjoint_left.1 hd ⟨_, ⟨x, rfl⟩, rfl⟩
      ⟨_, ⟨y, rfl⟩, congrArg _ (Subtype.ext hxy.symm)⟩
  · show FrFam.Slot.ofOption (Y := U.pieces L hL) (m.toFun i) _ = (c s).1 i
    rcases hj : m.toFun i with _ | j
    · have h := (hidx s i).trans hj
      rcases hc : (c s).1 i with u | ⟨j', e⟩
      · rfl
      · rw [hc] at h
        exact (Option.some_ne_none j' h).elim
    · rw [hF i j hj s]
      refine FrFam.Slot.ofOption_some_of_eq_some ((emb_eq L hL _ i s j hj).trans ?_)
      refine congrArg (fun e : FramedDisc M (U.member j) ↦ some (e.toEmb1 L hL)) ?_
      exact FramedDisc.ext
        (ContinuousMap.ext fun x ↦ Subtype.ext (hval i j hj (by simp [hj]) x s))
        (ContinuousMap.ext fun q ↦ hvalH i j hj (by simp [hj]) q.1 s q.2)

variable (M) (P : (X ⟶ U.index) → Prop)

/-- Continuous families of discs as simplices of the space of morphisms. -/
def toHom : space M X U P ⟶
    TopCat.toSSet.obj (TopCat.of (SegalGamma.balls n X ⟶ U.pieces L hL)) where
  app K := ↾fun d ↦ (TopCat.toSSetObjEquiv _ K).symm (d.1.homFamily L hL)
  naturality _ K' _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    (TopCat.toSSetObjEquiv _ K').injective (ContinuousMap.ext fun _ ↦ rfl)

/-- The continuous families over all maps of pointed sets are all the simplices. -/
theorem isIso_toHom : IsIso (toHom M L hL X U fun _ ↦ True) := by
  have : ∀ K, IsIso ((toHom M L hL X U fun _ ↦ True).app K) := fun K ↦
    (CategoryTheory.isIso_iff_bijective _).2
      ⟨fun d d' e ↦ Subtype.ext (homFamily_injective L hL X U
          ((TopCat.toSSetObjEquiv _ K).symm.injective e)),
        fun c ↦ by
          obtain ⟨d, hd⟩ := homFamily_surjective L hL X U (TopCat.toSSetObjEquiv _ K c)
          exact ⟨⟨d, trivial⟩, (congrArg _ hd).trans (Equiv.symm_apply_apply _ c)⟩⟩
  exact NatIso.isIso_of_isIso_app _

end ContinuousDiscs

namespace DiscsInOpens

variable (M) (X : SegalGamma) (U : OpenTuple M.carrier)

/-- The spaces of families of discs in open subsets are weakly equivalent to the singular
simplicial sets of the spaces of morphisms from balls to the open pieces. -/
theorem isWeakEquivalence_toHom :
    IsWeakEquivalence (toContinuousMap M X U (fun _ ↦ True) ≫
      ContinuousDiscs.toHom M L hL X U fun _ ↦ True) :=
  have := ContinuousDiscs.isIso_toHom M L hL X U
  (isWeakEquivalence_toContinuousMap M X U _).comp (IsWeakEquivalence.of_isIso _)

end DiscsInOpens

end Canon
