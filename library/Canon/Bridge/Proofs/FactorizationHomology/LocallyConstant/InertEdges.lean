import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.BijectiveEdges
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Crossing
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.BoxOperad.Algebras
import Canon.Lemmas.InfinityCat.CoCartesianUlift
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Inert edges of boxes and of little cubes

A morphism of little cubes over an inert map of pointed sets forgets some cubes and then shrinks
each remaining one inside its cube, and shrinking is homotopic to the identity; so its edge is
coCartesian.  Up to such homotopies these edges are the readings of the inert edges of families of
boxes, which forget some boxes and keep the others.

## Main results

* `InfinityCat.LittleCubesOperad.isCoCartesianEdge_of_isInert`: inert index maps give coCartesian
  edges.
* `FactorizationHomology.isInertEdgeOver_boxTupleToCubes`: readings of inert edges are inert.
* `FactorizationHomology.exists_inert_boxTuplesEdge`: inert edges of little cubes are homotopic to
  such readings.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CoherentNerve

noncomputable section

namespace InfinityCat

variable {n : ℕ}

namespace LittleCubesOperad

theorem liftProj_eq :
    liftProj.{u} n = SSet.uliftFunctor.{u, 0}.map (proj n) ≫ NFin.liftIso.hom :=
  rfl

end LittleCubesOperad

namespace CubeFam

/-- The simplices over a map of pointed sets have it as map of pointed sets at every point. -/
theorem index_eq_of_over {a b : CubeFam n} {γ : (indexFunctor n).obj a ⟶ (indexFunctor n).obj b}
    {d : SimplexCategoryᵒᵖ} {x : (SimplicialCategory.sHom a b).obj d}
    (hx : Over (indexFunctor n) γ x) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Hom.index (TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d x t) = γ := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
  have key : ∀ (a b : ℕ) (x : (TopCat.toSSet.obj (TopCat.of (Hom n a b))).obj d)
      (t t' : stdSimplex ℝ (Fin (d.unop.len + 1))),
      Hom.index (TopCat.toSSetObjEquiv (TopCat.of (Hom n a b)) d x t) =
        Hom.index (TopCat.toSSetObjEquiv (TopCat.of (Hom n a b)) d x t') := fun a b x t t' =>
    ((isLocallyConstant_hom_index (k := n) a b).comp_continuous
      (TopCat.toSSetObjEquiv (TopCat.of (Hom n a b)) d x).continuous).apply_eq_of_preconnectedSpace
      t t'
  have h := hx 0
  rw [homEquiv'_symm_eq] at h
  exact (key a b x t _).trans h

/-- A section of an inert map of pointed sets, as a morphism that renumbers. -/
def inertSection {a b : ℕ} (i : Fin b → Fin a) (hi : Function.Injective i) : Hom n b a :=
  ⟨fun j => Sum.inr ⟨i j, RectEmb.id n⟩, fun _ _ _ _ _ hne h h' =>
    absurd (hi ((Sigma.mk.inj (Sum.inr.inj h)).1.trans
      (Sigma.mk.inj (Sum.inr.inj h')).1.symm)) hne⟩

/-- Along a map of pointed sets that identifies no two cubes, any family of cubes is disjoint. -/
theorem isDisjoint_elim {a b : ℕ} {α : Fin a → Option (Fin b)}
    (hα : ∀ p q j, α p = some j → α q = some j → p = q) (d : Fin a → RectEmb n) :
    Slot.IsDisjoint fun p =>
      ((α p).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, d p⟩ : Slot n b) := by
  have key : ∀ p j c,
      ((α p).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, d p⟩ : Slot n b) = Sum.inr ⟨j, c⟩ →
        α p = some j := fun p j c h => by
    rcases hp : α p with _ | j'
    · simp [hp] at h
    · rw [hp] at h
      exact congrArg some (Sigma.mk.inj (Sum.inr.inj h)).1
  exact fun p q j c c' hne h h' => absurd (hα p q j (key p j c h) (key q j c' h')) hne

/-- The morphism that forgets cubes along a map of pointed sets that identifies no two cubes. -/
def forgetting {a b : ℕ} (α : Fin a → Option (Fin b))
    (hα : ∀ p q j, α p = some j → α q = some j → p = q) : Hom n a b :=
  ⟨fun p => (α p).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, RectEmb.id n⟩,
    isDisjoint_elim hα fun _ => RectEmb.id n⟩

theorem index_forgetting {a b : ℕ} (α : Fin a → Option (Fin b))
    (hα : ∀ p q j, α p = some j → α q = some j → p = q) :
    Hom.index (forgetting (n := n) α hα) = α :=
  funext fun p => by
    show Slot.index ((α p).elim _ _) = α p
    rcases α p with _ | j <;> rfl

/-- Forgetting cubes is strictly coCartesian. -/
theorem isStrictlyCoCartesian_forgetting {a b : CubeFam n} (α : Fin a → Option (Fin b))
    (hα : ∀ p q j, α p = some j → α q = some j → p = q) (i : Fin b → Fin a)
    (hi : ∀ j, α (i j) = some j) :
    IsStrictlyCoCartesian (indexFunctor n)
      (forgetting α hα : @Quiver.Hom (CubeFam n) _ a b) := by
  have hinj : Function.Injective i := fun j j' h =>
    Option.some_injective _ ((hi j).symm.trans ((congrArg α h).trans (hi j')))
  let e : @Quiver.Hom (CubeFam n) _ a b := forgetting α hα
  let s : @Quiver.Hom (CubeFam n) _ b a := inertSection i hinj
  have hse : s ≫ e = 𝟙 _ := Subtype.ext (funext fun j => by
    show Slot.comp e.1 (Sum.inr ⟨i j, RectEmb.id n⟩) = Sum.inr ⟨j, RectEmb.id n⟩
    rw [Slot.comp_inr_inr _ _ _ (show e.1 (i j) = Sum.inr ⟨j, RectEmb.id n⟩ by
      show (α (i j)).elim _ _ = _
      rw [hi]; rfl), RectEmb.id_comp])
  intro Z β d x hx
  have hG : (indexFunctor n).map e = α := index_forgetting α hα
  refine ⟨sComp (constSimplex s d) x, ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have h := (over_constSimplex (indexFunctor n) s d).sComp hx
    have he : (indexFunctor n).map s ≫ (indexFunctor n).map e ≫ β = β := by
      rw [← Category.assoc, ← (indexFunctor n).map_comp, hse, CategoryTheory.Functor.map_id,
        Category.id_comp]
    exact he ▸ h
  · refine (TopCat.toSSetObjEquiv (TopCat.of ((a : CubeFam n) ⟶ Z)) d).injective
      (ContinuousMap.ext fun t => ?_)
    rw [toSSetObjEquiv_sComp, toSSetObjEquiv_sComp, toSSetObjEquiv_constSimplex,
      toSSetObjEquiv_constSimplex]
    have hX := congrFun (index_eq_of_over hx t)
    refine Subtype.ext (funext fun p => ?_)
    show Slot.comp (_ : @Quiver.Hom (CubeFam n) _ b Z).1 ((α p).elim _ _) = _
    rcases hp : α p with _ | j
    · have hXp := hX p
      rw [hG] at hXp
      change _ = (α p).bind β at hXp
      rw [hp] at hXp
      rcases hslot : (TopCat.toSSetObjEquiv (TopCat.of ((a : CubeFam n) ⟶ Z)) d x t).1 p
        with v | ⟨j, c⟩
      · rfl
      · exact absurd (show (some j : Option (Fin (Z : ℕ))) = none from
          (congrArg Slot.index hslot).symm.trans hXp) (Option.some_ne_none j)
    · obtain rfl : p = i j := hα p (i j) j hp (hi j)
      show Slot.comp _ (Sum.inr ⟨j, RectEmb.id n⟩) = _
      have hid : ∀ {m : ℕ} (g : Fin m → Slot n Z) (q : Fin m),
          Slot.comp g (Sum.inr ⟨q, RectEmb.id n⟩) = g q := fun g q => by
        rcases hg : g q with v | ⟨j, c⟩
        · exact Slot.comp_inr_inl _ _ _ hg
        · rw [Slot.comp_inr_inr _ _ _ hg, RectEmb.comp_id]
      exact (hid _ _).trans (hid _ _)
  · rw [← hy.2]
    refine Eq.trans ?_ (sComp_assoc (constSimplex s d) (constSimplex e d) y)
    rw [sComp_constSimplex, hse, constSimplex_id, sId_comp]

end CubeFam

namespace LittleCubesOperad

/-- **Inert index maps give coCartesian edges.** -/
theorem isCoCartesianEdge_of_isInert {a b : ℕ} (f : CubeFam.Hom n a b)
    (hf : FinPtd.IsInert ((CubeFam.indexFunctor n).map (f : @Quiver.Hom (CubeFam n) _ a b))) :
    IsCoCartesianEdge (proj n) (edge f) := by
  let α := CubeFam.Hom.index f
  have hf' : ∀ j : Fin b, ∃! i : Fin a, α i = some j := hf
  choose i hi huniq using hf' 
  have hα : ∀ p q j, α p = some j → α q = some j → p = q := fun p q j hp hq =>
    (huniq j p hp).trans (huniq j q hq).symm
  have hslot : ∀ j, ∃ c : RectEmb n, f.1 (i j) = Sum.inr ⟨j, c⟩ := fun j => by
    have h : (f.1 (i j)).index = some j := hi j
    rcases hs : f.1 (i j) with v | ⟨j', c⟩
    · rw [hs] at h
      exact absurd h (by simp [CubeFam.Slot.index])
    · rw [hs] at h
      obtain rfl : j' = j := Option.some_injective _ h
      exact ⟨c, rfl⟩
  choose c hc using hslot
  have hdisj : ∀ d : Fin b → RectEmb n,
      CubeFam.Slot.IsDisjoint fun j => (Sum.inr ⟨j, d j⟩ : CubeFam.Slot n b) :=
    fun d j j' q c c' hne h h' => absurd ((Sigma.mk.inj (Sum.inr.inj h)).1.trans
      (Sigma.mk.inj (Sum.inr.inj h')).1.symm) hne
  let g : @Quiver.Hom (CubeFam n) _ b b := ⟨fun j => Sum.inr ⟨j, c j⟩, hdisj c⟩
  let e : @Quiver.Hom (CubeFam n) _ a b := CubeFam.forgetting α hα
  have hfe : e ≫ g = f := Subtype.ext (funext fun p => by
    show CubeFam.Slot.comp g.1 ((α p).elim _ _) = f.1 p
    rcases hp : α p with _ | j
    · rcases hs : f.1 p with v | ⟨j, c'⟩
      · rfl
      · exact absurd hp (by simp [α, CubeFam.Hom.index, CubeFam.Slot.index, hs])
    · obtain rfl : p = i j := huniq j p hp
      show CubeFam.Slot.comp g.1 (Sum.inr ⟨j, RectEmb.id n⟩) = _
      refine Eq.trans ?_ (hc j).symm
      rw [CubeFam.Slot.comp_inr_inr _ _ _ (show g.1 j = Sum.inr ⟨j, c j⟩ from rfl),
        RectEmb.comp_id])
  have hjoin : Joined (CubeFam.Hom.id n b) g := by
    refine Joined.symm ⟨⟨⟨fun t => ⟨fun j => Sum.inr ⟨j, (c j).toIdentity t⟩, hdisj _⟩,
      Continuous.subtype_mk (continuous_pi fun j => continuous_inr.comp
        ((continuous_sigmaMk (i := j)).comp (c j).continuous_toIdentity)) _⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (funext fun j => congrArg
        (fun d => (Sum.inr ⟨j, d⟩ : CubeFam.Slot n b)) (c j).toIdentity_zero)
    · exact Subtype.ext (funext fun j => congrArg
        (fun d => (Sum.inr ⟨j, d⟩ : CubeFam.Slot n b)) (c j).toIdentity_one)
  obtain ⟨γ, hγ, hγ'⟩ := (FactorizationHomology.exists_edge_toSSet_iff_joined
    (TopCat.of (CubeFam.Hom n b b)) _ _).2 hjoin
  have h := (CubeFam.isStrictlyCoCartesian_forgetting α hα i hi).isHomotopyCoCartesian_comp
    (CubeFam.indexFunctor n) (CubeFam.isConstantOnEdges_indexFunctor n) g (𝟙 _)
    γ (hγ.trans (CubeFam.homEquiv'_eq (k := n) (m := b) (n := b) _).symm)
    ((hγ'.trans (CubeFam.homEquiv'_eq (k := n) (m := b) (n := b) g).symm).trans
      (congrArg _ (Category.comp_id g).symm))
    γ (hγ.trans (CubeFam.homEquiv'_eq (k := n) (m := b) (n := b) _).symm)
    ((hγ'.trans (CubeFam.homEquiv'_eq (k := n) (m := b) (n := b) g).symm).trans
      (congrArg _ (Category.id_comp g).symm))
  rw [hfe] at h
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian _
    (CubeFam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) _ h

/-- An edge over an inert map is inert, in any universe. -/
theorem isInertEdgeOver_liftProj {e : (lift.{u} n) _⦋1⦌}
    (he : NFin.IsInertEdge ((liftProj.{u} n).app _ e)) : IsInertEdgeOver (liftProj.{u} n) e := by
  refine ⟨he, ?_⟩
  obtain ⟨a, b, f, hf⟩ := exists_eq_edge e.down
  obtain ⟨e⟩ := e
  obtain rfl : e = edge f := hf
  rw [liftProj_eq]
  refine isCoCartesianEdge_uliftFunctor _ (isCoCartesianEdge_of_isInert f ?_)
  change FinPtd.IsInert (ComposableArrows.hom ((proj n).app (op ⦋1⦌) (edge f) ⋙
    liftFinPtd.{u} : ComposableArrows FinPtd.{u} 1)) at he
  rw [show (proj n).app (op ⦋1⦌) (edge f) = _ from
    CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor n) 1
      (ComposableArrows.mk₁ (X₀ := (a : CubeFam n)) (X₁ := (b : CubeFam n)) f)] at he
  exact he

end LittleCubesOperad

end InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

/-- The reading of an inert edge of families of boxes is inert. -/
theorem isInertEdgeOver_boxTupleToCubes {d : (boxTuples.{u} n) _⦋1⦌}
    (hd : IsInertEdgeOver (boxTuplesProj.{u} n) d) :
    IsInertEdgeOver (LittleCubesOperad.liftProj.{u} n) ((boxTupleToCubes n).app _ d) := by
  refine LittleCubesOperad.isInertEdgeOver_liftProj ?_
  have h := hd.1
  rw [← boxTupleToCubes_comp_liftProj] at h
  exact h

namespace BoxTuple

/-- The structure map of families of boxes, in the universe `0`. -/
def projection (n : ℕ) : BoxTuple n ⥤ FinPtd.{0} where
  obj U := FinPtd.of U.card
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

theorem boxTuplesProj_eq :
    boxTuplesProj.{u} n =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (projection n)) ≫ NFin.liftIso.hom :=
  rfl

/-- A morphism of families of boxes that forgets some boxes and keeps the others is coCartesian. -/
theorem isCoCartesianEdge_of_keeps {U V : BoxTuple n} (f : U ⟶ V) (i : Fin V.card → Fin U.card)
    (hi : ∀ j, f.1 (i j) = some j) (hbox : ∀ j, V.box j = U.box (i j)) :
    IsCoCartesianEdge (nerveMap (projection n)) (ComposableArrows.mk₁ f) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro W g w hw
  change (fun a => (f.1 a).bind w) = g.1 at hw
  have hg : ∀ j, g.1 (i j) = w j := fun j => by
    rw [← hw]
    show (f.1 (i j)).bind w = w j
    rw [hi]
    rfl
  refine ⟨⟨w, fun j b hb => ?_, fun j j' b hb hb' hne => ?_⟩,
    ⟨rfl, hom_ext hw⟩, fun h hh => hom_ext hh.1⟩
  · rw [hbox]
    exact g.2.1 (i j) b ((hg j).trans hb)
  · rw [hbox, hbox]
    refine g.2.2 (i j) (i j') b ((hg j).trans hb) ((hg j').trans hb') fun e => hne ?_
    exact Option.some_injective _ ((hi j).symm.trans ((congrArg f.1 e).trans (hi j')))

/-- The morphism that forgets boxes along an inert map of pointed sets, from equal boxes. -/
def forgetting {a b : ℕ} (z : RnBox n) (α : Fin a → Option (Fin b))
    (hα : ∀ p q j, α p = some j → α q = some j → p = q) :
    of (fun _ : Fin a => z) ⟶ of fun _ : Fin b => z :=
  ⟨α, fun _ _ _ => le_rfl, fun p q j hp hq hne => absurd (hα p q j hp hq) hne⟩

end BoxTuple

/-- **Inert edges of little cubes are homotopic to readings of inert edges of boxes.** -/
theorem exists_inert_boxTuplesEdge {e : (LittleCubesOperad.lift.{u} n) _⦋1⦌}
    (he : IsInertEdgeOver (LittleCubesOperad.liftProj.{u} n) e) :
    ∃ (d : (boxTuples.{u} n) _⦋1⦌) (S : (LittleCubesOperad.lift.{u} n) _⦋2⦌),
      IsInertEdgeOver (boxTuplesProj.{u} n) d ∧
        (LittleCubesOperad.lift.{u} n).δ 0 S =
          (LittleCubesOperad.lift.{u} n).σ 0 ((LittleCubesOperad.lift.{u} n).δ 0 e) ∧
        (LittleCubesOperad.lift.{u} n).δ 1 S = e ∧
        (LittleCubesOperad.lift.{u} n).δ 2 S = (boxTupleToCubes n).app _ d := by
  obtain ⟨he, -⟩ := he
  obtain ⟨a, b, f, hf⟩ := LittleCubesOperad.exists_eq_edge e.down
  obtain ⟨e⟩ := e
  obtain rfl : e = LittleCubesOperad.edge f := hf
  change FinPtd.IsInert (ComposableArrows.hom ((LittleCubesOperad.proj n).app (op ⦋1⦌)
    (LittleCubesOperad.edge f) ⋙ LittleCubesOperad.liftFinPtd.{u} :
      ComposableArrows FinPtd.{u} 1)) at he
  rw [show (LittleCubesOperad.proj n).app (op ⦋1⦌) (LittleCubesOperad.edge f) = _ from
    CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor n) 1
      (ComposableArrows.mk₁ (X₀ := (a : CubeFam n)) (X₁ := (b : CubeFam n)) f)] at he
  let α := CubeFam.Hom.index f
  have hinert : ∀ j : Fin b, ∃! i, α i = some j := he
  choose i hi huniq using hinert
  have hα : ∀ p q j, α p = some j → α q = some j → p = q := fun p q j hp hq =>
    (huniq j p hp).trans (huniq j q hq).symm
  let z : RnBox n := ⟨0, 1, fun _ => one_pos⟩
  let m := BoxTuple.forgetting z α hα
  let f' : CubeFam.Hom n a b := (BoxTuple.toCubeFam n).map m
  have hjoin : Joined f f' := by
    have hf' : ∀ p, f'.1 p = (α p).elim (Sum.inl PUnit.unit)
        fun j => Sum.inr ⟨j, RectEmb.id n⟩ := fun p => by
      rcases hp : α p with _ | j
      · exact BoxTuple.slot_of_eq_none m hp
      · exact (BoxTuple.slot_of_eq_some m hp).trans (by rw [RnBox.emb_refl]; rfl)
    choose c hc using fun p => show ∃ c : RectEmb n, f.1 p =
        (α p).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, c⟩ from by
      rcases hs : f.1 p with v | ⟨j, c⟩
      · exact ⟨RectEmb.id n, by simp [α, CubeFam.Hom.index, CubeFam.Slot.index, hs]⟩
      · exact ⟨c, by simp [α, CubeFam.Hom.index, CubeFam.Slot.index, hs]⟩
    refine ⟨⟨⟨fun t => ⟨fun p => (α p).elim (Sum.inl PUnit.unit)
      fun j => Sum.inr ⟨j, (c p).toIdentity t⟩,
        CubeFam.isDisjoint_elim hα fun p => (c p).toIdentity t⟩,
        Continuous.subtype_mk (continuous_pi fun p => ?_) _⟩, ?_, ?_⟩⟩
    · rcases α p with _ | j
      · exact continuous_const
      · exact continuous_inr.comp ((continuous_sigmaMk (i := j)).comp (c p).continuous_toIdentity)
    · refine Subtype.ext (funext fun p => Eq.trans ?_ (hc p).symm)
      show (α p).elim _ _ = _
      rw [RectEmb.toIdentity_zero]
    · refine Subtype.ext (funext fun p => Eq.trans ?_ (hf' p).symm)
      show (α p).elim _ _ = _
      rw [RectEmb.toIdentity_one]
  obtain ⟨S, h₀, h₁, h₂⟩ := (LittleCubesOperad.exists_two_simplex_iff_joined f f').2 hjoin
  refine ⟨boxTuplesEdge m, ULift.up S, ⟨?_, ?_⟩, congrArg ULift.up (h₀.trans ?_),
    congrArg ULift.up h₁, congrArg ULift.up (h₂.trans ?_)⟩
  · exact fun j => ⟨i j, hi j, huniq j⟩
  · rw [BoxTuple.boxTuplesProj_eq]
    exact isCoCartesianEdge_uliftFunctor _
      (BoxTuple.isCoCartesianEdge_of_keeps m i hi fun _ => rfl)
  · refine ((LittleCubesOperad.σ_zero_vertex b).symm.trans (congrArg _ ?_))
    exact (LittleCubesOperad.δ_zero_edge f).symm
  · refine congrArg ((LittleCubesOperad.ofNerve n).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end FactorizationHomology

end
