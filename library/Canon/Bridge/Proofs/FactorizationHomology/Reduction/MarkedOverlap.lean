/-
The overlap of a punctured surface and a marked plane in the reading of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMemberPairings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadLayers
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingLayers

/-!
# The standard overlap

In the reading of a symmetric monoidal map, a punctured surface, a punctured plane and the marked
plane form an overlap of two gluings, and with a second punctured plane its three layers.

* `FactorizationHomology.Bridge.keepTwo`: keeping two members of a family.
* `quadPairing`: four members as pairs of pairs.
* `markedOverlap`: the overlap; `markedRingLayers`: its layers, whose three layers are the standard
  ones.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor

/-- The components of keeping two members. -/
def keepTwoComponent (X : coveringClass.{w + 1}.Wide) (i j : Fin X.fam.1) :
    ∀ l, Fam.Component X.fam (markedPair (X.fam.2 i) (X.fam.2 j)).fam l := fun l =>
  if h : l = i then Sum.inr ⟨(0 : Fin 2), eqToHom (congrArg X.fam.2 h)⟩
  else if h' : l = j then Sum.inr ⟨(1 : Fin 2), eqToHom (congrArg X.fam.2 h')⟩
    else Sum.inl PUnit.unit

theorem index_eq_of_keepTwo {X : coveringClass.{w + 1}.Wide} {i j : Fin X.fam.1} {l : Fin X.fam.1}
    {m : Fin 2} {f} (h : keepTwoComponent X i j l = Sum.inr ⟨m, f⟩) :
    l = if m = 0 then i else j := by
  unfold keepTwoComponent at h
  split_ifs at h with h₁ h₂
  · obtain ⟨rfl, -⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact h₁.trans (if_pos rfl).symm
  · obtain ⟨rfl, -⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact h₂.trans (if_neg (by decide)).symm

/-- Keeping two members of a family, in the given order. -/
def keepTwo (X : coveringClass.{w + 1}.Wide) (i j : Fin X.fam.1) (h : j ≠ i) :
    X ⟶ markedPair (X.fam.2 i) (X.fam.2 j) :=
  ⟨⟨keepTwoComponent X i j, fun _ _ f _ => injective_markedForget_map f,
      fun l l' m f f' hne h₁ h₂ => absurd ((index_eq_of_keepTwo h₁).trans
        (index_eq_of_keepTwo h₂).symm) hne⟩,
    fun m q _ => by
      fin_cases m
      exacts [⟨i, 𝟙 _, dif_pos rfl, q, MarkedPointSurface.forget.map_id_apply _ q⟩,
        ⟨j, 𝟙 _, (dif_neg h).trans (dif_pos rfl), q,
          MarkedPointSurface.forget.map_id_apply _ q⟩]⟩

theorem keepTwo_inertTo_zero (X : coveringClass.{w + 1}.Wide) (i j : Fin X.fam.1) (h : j ≠ i) :
    keepTwo X i j h ≫ inertTo (markedPair (X.fam.2 i) (X.fam.2 j)) (0 : Fin 2) = inertTo X i :=
  markedHom_ext fun l => by
    rw [comp_inertTo_apply, inertTo_val X i]
    change Fam.compComponent (keepTwoComponent X i j l) _ = _
    by_cases h₁ : l = i
    · subst h₁
      rw [keepTwoComponent, dif_pos rfl]
      exact (comp_member_self _).trans (Fam.memberHom_apply_self X.fam l).symm
    · rw [keepTwoComponent, dif_neg h₁]
      refine Eq.trans ?_ (Fam.memberHom_apply_of_ne X.fam h₁).symm
      by_cases h₂ : l = j
      · rw [dif_pos h₂]
        exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
      · rw [dif_neg h₂]
        rfl

theorem keepTwo_inertTo_one (X : coveringClass.{w + 1}.Wide) (i j : Fin X.fam.1) (h : j ≠ i) :
    keepTwo X i j h ≫ inertTo (markedPair (X.fam.2 i) (X.fam.2 j)) (1 : Fin 2) = inertTo X j :=
  markedHom_ext fun l => by
    rw [comp_inertTo_apply, inertTo_val X j]
    change Fam.compComponent (keepTwoComponent X i j l) _ = _
    by_cases h₂ : l = j
    · subst h₂
      rw [keepTwoComponent, dif_neg h, dif_pos rfl]
      exact (comp_member_self _).trans (Fam.memberHom_apply_self X.fam l).symm
    · rw [keepTwoComponent]
      refine Eq.trans ?_ (Fam.memberHom_apply_of_ne X.fam h₂).symm
      by_cases h₁ : l = i
      · rw [dif_pos h₁]
        exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
      · rw [dif_neg h₁, dif_neg h₂]
        rfl

theorem inr_id_comp {T : coveringClass.{w + 1}.Wide} {i : Fin T.fam.1}
    {D : MarkedPointSurface.{w + 1}} (f : T.fam.2 i ⟶ D) :
    (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component T.fam (markedOne D).fam i) =
      Sum.inr ⟨(0 : Fin 1), 𝟙 _ ≫ f⟩ := by
  rw [Category.id_comp]

/-- A morphism of a pair, after exchanging the two. -/
theorem crossHom_pairTo {A B D : MarkedPointSurface.{w + 1}} (f : A ⟶ D) (g : B ⟶ D)
    (hd hc hd' hc') : crossHom A B ≫ pairTo g f hd hc = pairTo f g hd' hc' :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_pairTo_one g f hd hc _ (Category.id_comp f)
    · exact comp_pairTo_zero g f hd hc _ (Category.id_comp g)

/-- Four functors which are jointly an equivalence into a product over four indices are one into
the product of the pairs of the first two and of the last two, the last one first. -/
theorem isEquivalence_pairs_of_pi' {A : Type*} [Category A] {C : Fin 4 → Type*}
    [∀ i, Category (C i)] (F : ∀ i, A ⥤ C i) [(Functor.pi' F).IsEquivalence] :
    ((Functor.prod' (F 0) (F 1)).prod' (Functor.prod' (F 3) (F 2))).IsEquivalence := by
  let E : (∀ i, C i) ⥤ (C 0 × C 1) × C 3 × C 2 :=
    (Functor.prod' (Pi.eval C 0) (Pi.eval C 1)).prod' (Functor.prod' (Pi.eval C 3) (Pi.eval C 2))
  have : E.Faithful := ⟨fun {x y f g} h => funext fun i => by
    fin_cases i
    exacts [congrArg (fun p => p.1.1) h, congrArg (fun p => p.1.2) h,
      congrArg (fun p => p.2.2) h, congrArg (fun p => p.2.1) h]⟩
  have : E.Full := ⟨fun {x y} f =>
    ⟨Fin.cons f.1.1 (Fin.cons f.1.2 (Fin.cons f.2.2 (Fin.cons f.2.1 finZeroElim))), rfl⟩⟩
  have : E.EssSurj := ⟨fun p =>
    ⟨Fin.cons p.1.1 (Fin.cons p.1.2 (Fin.cons p.2.2 (Fin.cons p.2.1 finZeroElim))),
      ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := { }
  exact inferInstanceAs (Functor.pi' F ⋙ E).IsEquivalence

/-- Two functors are jointly an equivalence when they are so after equivalences into products. -/
theorem isEquivalence_prod'_of_pairs {T P Q A B C D : Type*} [Category T] [Category P] [Category Q]
    [Category A] [Category B] [Category C] [Category D] (G : T ⥤ P) (H : T ⥤ Q) {g₀ : P ⥤ A}
    {g₁ : P ⥤ B} {h₀ : Q ⥤ C} {h₁ : Q ⥤ D} {p₀ : T ⥤ A} {p₁ : T ⥤ B} {q₀ : T ⥤ C} {q₁ : T ⥤ D}
    (e₀ : G ⋙ g₀ ≅ p₀) (e₁ : G ⋙ g₁ ≅ p₁) (f₀ : H ⋙ h₀ ≅ q₀) (f₁ : H ⋙ h₁ ≅ q₁)
    [(g₀.prod' g₁).IsEquivalence] [(h₀.prod' h₁).IsEquivalence]
    [((p₀.prod' p₁).prod' (q₀.prod' q₁)).IsEquivalence] : (G.prod' H).IsEquivalence := by
  let K := (g₀.prod' g₁).prod (h₀.prod' h₁)
  have : K.IsEquivalence :=
    ((g₀.prod' g₁).asEquivalence.prod (h₀.prod' h₁).asEquivalence).isEquivalence_functor
  let e : G.prod' H ⋙ K ≅ (p₀.prod' p₁).prod' (q₀.prod' q₁) :=
    NatIso.ofComponents
      (fun x => Iso.prod (Iso.prod (e₀.app x) (e₁.app x)) (Iso.prod (f₀.app x) (f₁.app x)))
      fun {x y} f => Prod.ext (Prod.ext (e₀.hom.naturality f) (e₁.hom.naturality f))
        (Prod.ext (f₀.hom.naturality f) (f₁.hom.naturality f))
  have : (G.prod' H ⋙ K).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right (G.prod' H) K

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

section Quad

variable (A B C D : MarkedPointSurface.{w + 1})

include h hG in
theorem isEquivalence_quadPicks :
    (((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedPair A B, trivial⟩)
        (keepTwo (markedQuad A B C D) (0 : Fin 4) (1 : Fin 4)
          (show (1 : Fin 4) ≠ 0 by decide))).prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedPair D C, trivial⟩)
        (keepTwo (markedQuad A B C D) (3 : Fin 4) (2 : Fin 4)
          (show (2 : Fin 4) ≠ 3 by decide)))).IsEquivalence := by
  have := isEquivalence_markedPicks h hG ⟨markedQuad A B C D, trivial⟩
  have : ((((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩)
        (Y := ⟨markedOne A, trivial⟩) (inertTo (markedQuad A B C D) (0 : Fin 4))).prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne B, trivial⟩)
        (inertTo (markedQuad A B C D) (1 : Fin 4)))).prod'
      (((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne D, trivial⟩)
        (inertTo (markedQuad A B C D) (3 : Fin 4))).prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne C, trivial⟩)
        (inertTo (markedQuad A B C D) (2 : Fin 4))))).IsEquivalence :=
    isEquivalence_pairs_of_pi' fun i : Fin 4 =>
      ((markedReading 𝔾).map ⟨markedQuad A B C D, trivial⟩
        (memberSingle ⟨markedQuad A B C D, trivial⟩ i)).obj ⟨inertTo (markedQuad A B C D) i⟩
  have := isEquivalence_pairPicks h hG A B
  have := isEquivalence_pairPicks h hG D C
  exact isEquivalence_prod'_of_pairs _ _
    ((markedReading 𝔾).mapComp (D := ⟨markedQuad A B C D, trivial⟩)
      (D' := ⟨markedPair A B, trivial⟩) (D'' := ⟨markedOne A, trivial⟩) _
      (inertTo (markedPair A B) (0 : Fin 2)) (inertTo (markedQuad A B C D) (0 : Fin 4))
      (keepTwo_inertTo_zero (markedQuad A B C D) (0 : Fin 4) (1 : Fin 4) _)).symm
    ((markedReading 𝔾).mapComp (D := ⟨markedQuad A B C D, trivial⟩)
      (D' := ⟨markedPair A B, trivial⟩) (D'' := ⟨markedOne B, trivial⟩) _
      (inertTo (markedPair A B) (1 : Fin 2)) (inertTo (markedQuad A B C D) (1 : Fin 4))
      (keepTwo_inertTo_one (markedQuad A B C D) (0 : Fin 4) (1 : Fin 4) _)).symm
    ((markedReading 𝔾).mapComp (D := ⟨markedQuad A B C D, trivial⟩)
      (D' := ⟨markedPair D C, trivial⟩) (D'' := ⟨markedOne D, trivial⟩) _
      (inertTo (markedPair D C) (0 : Fin 2)) (inertTo (markedQuad A B C D) (3 : Fin 4))
      (keepTwo_inertTo_zero (markedQuad A B C D) (3 : Fin 4) (2 : Fin 4) _)).symm
    ((markedReading 𝔾).mapComp (D := ⟨markedQuad A B C D, trivial⟩)
      (D' := ⟨markedPair D C, trivial⟩) (D'' := ⟨markedOne C, trivial⟩) _
      (inertTo (markedPair D C) (1 : Fin 2)) (inertTo (markedQuad A B C D) (2 : Fin 4))
      (keepTwo_inertTo_one (markedQuad A B C D) (3 : Fin 4) (2 : Fin 4) _)).symm

/-- Four marked surfaces stand for pairs of the first two and of the last two, the last one
first. -/
def quadPairing :
    (markedReading 𝔾).Pairing ⟨markedPair A B, trivial⟩ ⟨markedPair D C, trivial⟩
      ⟨markedQuad A B C D, trivial⟩ where
  fst := keepTwo (markedQuad A B C D) (0 : Fin 4) (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide)
  snd := keepTwo (markedQuad A B C D) (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide)
  base_ext f g h₀ h₁ := inertTo_jointly_mono fun j => by
    fin_cases j
    exacts [along _ _ h₀ (keepTwo_inertTo_zero (markedQuad A B C D) (0 : Fin 4) (1 : Fin 4) _),
      along _ _ h₀ (keepTwo_inertTo_one (markedQuad A B C D) (0 : Fin 4) (1 : Fin 4) _),
      along _ _ h₁ (keepTwo_inertTo_one (markedQuad A B C D) (3 : Fin 4) (2 : Fin 4) _),
      along _ _ h₁ (keepTwo_inertTo_zero (markedQuad A B C D) (3 : Fin 4) (2 : Fin 4) _)]
  isEquivalence := isEquivalence_quadPicks h hG A B C D
where
  along {U X Y Z : coveringClass.{w + 1}.Wide} (f g : U ⟶ X) {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
      (e : f ≫ p = g ≫ p) (hr : p ≫ q = r) : f ≫ r = g ≫ r := by
    rw [← hr, ← Category.assoc, e, Category.assoc]

end Quad

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The punctured surface, a punctured plane and the marked plane, between two gluings. -/
def markedOverlap : RingOverlap (markedReading 𝔾) where
  left₀ := ⟨markedOne (unmarked S'), trivial⟩
  ring := ⟨markedOne (unmarked puncturedPlane), trivial⟩
  right₀ := ⟨markedOne markedPlane, trivial⟩
  besideOut := ⟨markedPair (unmarked S') (unmarked puncturedPlane), trivial⟩
  besideIn := ⟨markedPair markedPlane (unmarked puncturedPlane), trivial⟩
  pairOut := pairPairing h hG (unmarked S') (unmarked puncturedPlane)
  pairIn := pairPairing h hG markedPlane (unmarked puncturedPlane)
  attachOut := glueOut hr
  attachIn := glueIn
  both := ⟨markedPair (unmarked S') markedPlane, trivial⟩
  fst := inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2)
  snd := inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2)
  three := ⟨markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane, trivial⟩
  pickLeft := inertTo (markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane) (0 : Fin 3)
  pickRing := inertTo (markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane) (1 : Fin 3)
  pickRight :=
    inertTo (markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane) (2 : Fin 3)
  toOut := keepFirstTwo (unmarked S') (unmarked puncturedPlane) markedPlane
  toIn := keepLastTwo (unmarked S') (unmarked puncturedPlane) markedPlane ≫
    crossHom (unmarked puncturedPlane) markedPlane
  toOut_fst := keepFirstTwo_inertTo_zero _ _ _
  toOut_snd := keepFirstTwo_inertTo_one _ _ _
  toIn_fst := (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (crossHom_inertTo_zero _ _)).trans (keepLastTwo_inertTo_one _ _ _))
  toIn_snd := (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (crossHom_inertTo_one _ _)).trans (keepLastTwo_inertTo_zero _ _ _))
  left := glueInBesideSurface S'
  right := glueOutBesideMarked hr
  left_fst := joinLast_inertTo_zero _ _ _ _ _
  left_snd := by
    refine (joinLast_inertTo_one _ _ _ _ _ (disjoint_markedEnd_ringIn _ squeeze_lt_innerRadial).symm
      fun _ hq => Or.inr ⟨ModelDisk.ofPlane 0,
        (toContinuousMap_planeRadial_zero extendsToOrigin_innerRadial).trans
          (Finset.mem_singleton.1 hq).symm⟩).trans ?_
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) (crossHom_pairTo _ _ (disjoint_markedEnd_ringIn _ squeeze_lt_innerRadial)
      (fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0,
        (toContinuousMap_planeRadial_zero extendsToOrigin_innerRadial).trans
          (Finset.mem_singleton.1 hq).symm⟩) _ _).symm
  right_fst := joinFirst_inertTo_zero _ _ _ _ _
    (disjoint_radialPush_ringOut hr IncreasingMap.fixesNonpos_squeeze squeeze_lt_innerRadial)
    fun _ hq => absurd hq (Finset.notMem_empty _)
  right_snd := joinFirst_inertTo_one _ _ _ _ _

/-- The standard four members. -/
abbrev standardQuad (S' : Surface.{w + 1} false) : coveringClass.{w + 1}.Wide :=
  markedQuad (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) markedPlane

/-- The standard three members. -/
abbrev standardTriple (S' : Surface.{w + 1} false) : coveringClass.{w + 1}.Wide :=
  markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane

theorem quadLeft_inertTo_zero (S' : Surface.{w + 1} false) (b a₁ a₂ : IncreasingMap)
    (hb h₁ h₂) :
    quadLeft S' b a₁ a₂ hb h₁ h₂ ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      inertTo (standardQuad S') (0 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_self _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem quadRight_inertTo_one (β a₁ a₂ : IncreasingMap) (hβ h₁ h₂) :
    quadRight hr β a₁ a₂ hβ h₁ h₂ ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      inertTo (standardQuad S') (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    · exact comp_member_self _

/-- Two punctured planes between the punctured surface and the marked plane, in layers. -/
def markedRingLayers : RingLayers (markedOverlap h hG hr) where
  rings := ⟨markedPair (unmarked puncturedPlane) (unmarked puncturedPlane), trivial⟩
  pairRings := pairPairing h hG (unmarked puncturedPlane) (unmarked puncturedPlane)
  glueRings := glueR
  four := ⟨markedQuad (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane) markedPlane,
    trivial⟩
  pairFour := quadPairing h hG (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)
    markedPlane
  toRings := keepTwo (markedQuad (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)
    markedPlane) (1 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 1 by decide)
  toRings_fst := (keepTwo_inertTo_zero (standardQuad S') (1 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 1 by decide)).trans
    (keepTwo_inertTo_one (standardQuad S') (0 : Fin 4) (1 : Fin 4)
      (show (1 : Fin 4) ≠ 0 by decide)).symm
  toRings_snd := (keepTwo_inertTo_one (standardQuad S') (1 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 1 by decide)).trans
    (keepTwo_inertTo_one (standardQuad S') (3 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 3 by decide)).symm
  first := quadFirst S'
  first_left := Eq.trans (show quadFirst S' ≫ inertTo (standardTriple S') (0 : Fin 3) =
      inertTo (standardQuad S') (0 : Fin 4)
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply, inertTo_val]
      fin_cases i
      · exact comp_member_self _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 0 by decide) _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 0 by decide) _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 0 by decide) _)
    (keepTwo_inertTo_zero (standardQuad S') (0 : Fin 4) (1 : Fin 4)
      (show (1 : Fin 4) ≠ 0 by decide)).symm
  first_ring := Eq.trans (show quadFirst S' ≫ inertTo (standardTriple S') (1 : Fin 3) =
      inertTo (standardQuad S') (1 : Fin 4)
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply, inertTo_val]
      fin_cases i
      · exact comp_member_ne (show (0 : Fin 3) ≠ 1 by decide) _
      · exact comp_member_self _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 1 by decide) _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 1 by decide) _)
    (keepTwo_inertTo_one (standardQuad S') (0 : Fin 4) (1 : Fin 4)
      (show (1 : Fin 4) ≠ 0 by decide)).symm
  first_marked := show quadFirst S' ≫ inertTo (standardTriple S') (2 : Fin 3) =
      keepTwo (standardQuad S') (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide) ≫
      glueIn
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply]
      fin_cases i
      · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _
      · exact (comp_member_self _).trans (inr_id_comp _)
      · exact (comp_member_self _).trans (inr_id_comp _)
  second := quadSecond hr
  second_left := show quadSecond hr ≫ inertTo (standardTriple S') (0 : Fin 3) =
      keepTwo (standardQuad S') (0 : Fin 4) (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide) ≫
      glueOut hr
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply]
      fin_cases i
      · exact (comp_member_self _).trans (inr_id_comp _)
      · exact (comp_member_self _).trans (inr_id_comp _)
      · exact comp_member_ne (show (1 : Fin 3) ≠ 0 by decide) _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 0 by decide) _
  second_ring := Eq.trans (show quadSecond hr ≫ inertTo (standardTriple S') (1 : Fin 3) =
      inertTo (standardQuad S') (2 : Fin 4)
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply, inertTo_val]
      fin_cases i
      · exact comp_member_ne (show (0 : Fin 3) ≠ 1 by decide) _
      · exact comp_member_ne (show (0 : Fin 3) ≠ 1 by decide) _
      · exact comp_member_self _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 1 by decide) _)
    (keepTwo_inertTo_one (standardQuad S') (3 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 3 by decide)).symm
  second_marked := Eq.trans (show quadSecond hr ≫ inertTo (standardTriple S') (2 : Fin 3) =
      inertTo (standardQuad S') (3 : Fin 4)
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply, inertTo_val]
      fin_cases i
      · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_self _)
    (keepTwo_inertTo_zero (standardQuad S') (3 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 3 by decide)).symm
  middle := quadMiddle S'
  middle_left := Eq.trans (show quadMiddle S' ≫ inertTo (standardTriple S') (0 : Fin 3) =
      inertTo (standardQuad S') (0 : Fin 4)
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply, inertTo_val]
      fin_cases i
      · exact comp_member_self _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 0 by decide) _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 0 by decide) _
      · exact comp_member_ne (show (2 : Fin 3) ≠ 0 by decide) _)
    (keepTwo_inertTo_zero (standardQuad S') (0 : Fin 4) (1 : Fin 4)
      (show (1 : Fin 4) ≠ 0 by decide)).symm
  middle_ring := show quadMiddle S' ≫ inertTo (standardTriple S') (1 : Fin 3) =
      keepTwo (standardQuad S') (1 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 1 by decide) ≫
      glueR
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply]
      fin_cases i
      · exact comp_member_ne (show (0 : Fin 3) ≠ 1 by decide) _
      · exact (comp_member_self _).trans (inr_id_comp _)
      · exact (comp_member_self _).trans (inr_id_comp _)
      · exact comp_member_ne (show (2 : Fin 3) ≠ 1 by decide) _
  middle_marked := Eq.trans (show quadMiddle S' ≫ inertTo (standardTriple S') (2 : Fin 3) =
      inertTo (standardQuad S') (3 : Fin 4)
      from markedHom_ext fun i => by
      rw [comp_inertTo_apply, inertTo_val]
      fin_cases i
      · exact comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _
      · exact comp_member_self _)
    (keepTwo_inertTo_zero (standardQuad S') (3 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 3 by decide)).symm
  first_right := quadFirst_right hr
  leftPath := (quadLeftPath S'
      (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
      squeeze_comp_inner_lt_inner_comp squeeze_lt_squeeze_comp_inner extendsToOrigin_innerRadial
      inner_comp_squeeze_lt_innerRadial squeeze_comp_lt_inner_comp).cast quadFirst_left
        quadMiddle_left
  leftPath_fst t := (quadLeft_inertTo_zero S' _ _ _ _
      (mix_lt_mix squeeze_comp_inner_lt_inner_comp inner_comp_squeeze_lt_innerRadial t)
      (mix_lt_mix squeeze_lt_squeeze_comp_inner squeeze_comp_lt_inner_comp t)).trans
    (keepTwo_inertTo_zero (standardQuad S') (0 : Fin 4) (1 : Fin 4)
      (show (1 : Fin 4) ≠ 0 by decide)).symm
  rightPath := (quadRightPath hr
      (IncreasingMap.fixesNonpos_squeeze.comp IncreasingMap.fixesNonpos_squeeze)
      squeeze_comp_lt_inner_comp inner_comp_squeeze_lt_innerRadial IncreasingMap.fixesNonpos_squeeze
      squeeze_lt_squeeze_comp_inner squeeze_comp_inner_lt_inner_comp).cast (quadSecond_right hr)
        (quadMiddle_right hr)
  rightPath_snd t := (quadRight_inertTo_one hr _ _ _ _
      (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner t)
      (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp t)).trans
    (keepTwo_inertTo_zero (standardQuad S') (3 : Fin 4) (2 : Fin 4)
      (show (2 : Fin 4) ≠ 3 by decide)).symm

end FactorizationHomology.Bridge

end
