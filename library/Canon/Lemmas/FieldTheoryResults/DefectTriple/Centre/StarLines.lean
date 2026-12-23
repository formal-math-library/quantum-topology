/-
The star of projections of a small family with a module point.
-/
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.SpanDiagram.PositionStar
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallTracks

/-!
# The two projections of a small family with a module point

A small family with a module point maps to its family of algebra colours and to the module
colour.  The two maps form a star, an inert partition over every base, so in a symmetric monoidal
∞-category families with coCartesian edges along the star extend from its two leaves (compare
Lurie, *Higher algebra*, 4.2.2.9).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.pointStar`: the star, with its values at centre, leaves and rays.
* `FieldTheoryResults.DefectTriple.exists_starTransports`: the transports along the rays.
* `FieldTheoryResults.DefectTriple.hasMarkedExtensions_pointStar`: extension from the leaves.
* `FieldTheoryResults.DefectTriple.exists_pointStar_extension`: the same from maps at the two leaves.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_pointStar_centre`: edges at the centre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct)
open SSet.Truncated (HomotopyCategory)

variable (x : SmallFamily.{u}) {i : Fin x.obj.obj.points.1} (hi : i ∈ x.obj.obj.points.2)

/-- The targets of the two projections of a small family. -/
def starTarget : Fin 2 → SmallFamily.{u} :=
  ![⟨dropModules.obj x.obj, isSmall_dropModules x.property⟩, smallModule]

/-- The two projections of a small family with a module point. -/
def starProjection : ∀ j, x ⟶ starTarget x j :=
  Fin.cons (ObjectProperty.homMk (toDropModules x.obj))
    (Fin.cons (ObjectProperty.homMk (toModule x.obj hi)) finZeroElim)

/-- The star of the two projections. -/
def pointStar : Star.{u} 2 ⟶ nerve SmallFamily.{u} where
  app _ := ↾fun s => (s : ComposableArrows _ _) ⋙ WidePushoutShape.wideSpan x
    (fun j : ULift.{u} (Fin 2) => starTarget x j.down) fun j => starProjection x hi j.down
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The centre of the star. -/
theorem pointStar_centre :
    (pointStar x hi).app _ (Star.centre 2) = nerveEquiv.symm x :=
  ComposableArrows.ext₀ rfl

/-- The leaves of the star. -/
theorem pointStar_leaf (j : Fin 2) :
    (pointStar x hi).app _ (Star.leaf j) = nerveEquiv.symm (starTarget x j) :=
  ComposableArrows.ext₀ rfl

/-- The rays of the star. -/
theorem pointStar_rayEdge (j : Fin 2) :
    (pointStar x hi).app _ (Star.rayEdge j).edge =
      ComposableArrows.mk₁ (starProjection x hi j) := by
  let F := WidePushoutShape.wideSpan x (fun j : ULift.{u} (Fin 2) => starTarget x j.down)
    fun j => starProjection x hi j.down
  let f : @Quiver.Hom (WidePushoutShape (ULift.{u} (Fin 2))) _ none (some (ULift.up j)) :=
    WidePushoutShape.Hom.init (ULift.up j)
  have h : (Star.rayEdge.{u} j).edge = ComposableArrows.mk₁ f :=
    Star.simplex_ext fun k => by fin_cases k <;> rfl
  rw [h]
  change ComposableArrows.mk₁ _ ⋙ F = _
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {E L V Q : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **The transports along the rays over a vertex of the base.**  The two projections are an
inert partition, so their associated functors are jointly an equivalence. -/
theorem exists_starTransports [IsSymmetricMonoidal q] (t : L ⟶ E) (p : E ⟶ NFin.{u})
    (z : L _⦋0⦌) {v : NFin.{u} _⦋0⦌} {w : Fin 2 → NFin.{u} _⦋0⦌} (e : ∀ j, Edge v (w j))
    (he : ∀ j, (e j).edge =
      (smallProj t p).app _ ((pointStar x hi).app _ (Star.rayEdge j).edge, L.σ 0 z)) :
    ∃ F : ∀ j, (fibre q v : SSet.{u}) ⟶ fibre q (w j),
      (∀ j, IsAssociatedFunctor q (e j) (F j)) ∧ IsEquivalence (Pi.lift F) := by
  let b : FinPtd.{u} := nerveEquiv (p.app _ (t.app _ z))
  let α : ∀ j, FinPtd.of.{u} (x.obj.obj.card * b.card) ⟶
      FinPtd.of ((starTarget x j).obj.obj.card * b.card) := fun j =>
    FinPtd.smash.{u}.map (((starProjection x hi j).hom.hom.1.2, 𝟙 b) :
      (FinPtd.of.{u} x.obj.obj.card, b) ⟶ (FinPtd.of.{u} (starTarget x j).obj.obj.card, b))
  obtain ⟨hdrop, hmod, hpart⟩ := isInert_partition x.obj b
  have hα : ∀ j, FinPtd.IsInert (α j) := Fin.forall_fin_two.2 ⟨hdrop, hmod i hi⟩
  have hα' : ∀ z, ∃! j, α j z ≠ none := fun z => by
    obtain ⟨o, ho, hou⟩ := hpart z
    have hiu : ∀ j : {j // j ∈ x.obj.obj.points.2}, j = ⟨i, hi⟩ := fun j =>
      Subtype.ext (x.property j.1 i (iff_of_true j.2 hi))
    rcases o with _ | j
    · refine ⟨0, Option.isSome_iff_ne_none.1 ho,
        Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => ?_⟩⟩
      exact absurd (hou (some ⟨i, hi⟩) (Option.isSome_iff_ne_none.2 h)) (by simp)
    · obtain rfl := hiu j
      refine ⟨1, Option.isSome_iff_ne_none.1 ho, Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => rfl⟩⟩
      exact absurd (hou none (Option.isSome_iff_ne_none.2 h)) (by simp)
  have he' : ∀ j, (e j).edge = ComposableArrows.mk₁ (α j) := fun j => by
    refine (he j).trans (Eq.trans ?_ (splitProj_app_edge p (starProjection x hi j).hom (t.app _ z)))
    change (splitProj p).app _ (smallInclusion.app _ ((pointStar x hi).app _ (Star.rayEdge j).edge),
      t.app _ (L.σ 0 z)) = _
    rw [pointStar_rayEdge, σ_naturality_apply, CategoryTheory.nerveMap_app_mk₁]
    rfl
  refine IsSymmetricMonoidal.exists_partition (p := q) inferInstance (α := α) hα hα' e ?_
    (fun j => ?_) he'
  · exact ((e 0).src_eq.symm.trans (congrArg (NFin.{u}.δ 1) (he' 0))).trans
      (ComposableArrows.ext₀ rfl)
  · exact ((e j).tgt_eq.symm.trans (congrArg (NFin.{u}.δ 0) (he' j))).trans
      (ComposableArrows.ext₀ rfl)

/-- **Families extend from the leaves of the star.** -/
theorem hasMarkedExtensions_pointStar [IsSymmetricMonoidal q] [Quasicategory L] (t : L ⟶ E)
    (p : E ⟶ NFin.{u}) (P : Q.Subcomplex) (c : Q ⟶ L) :
    HasMarkedExtensions q ((Star.points Star.leaf).unionProd P)
      (markProd Set.univ (∅ : Set (Q _⦋1⦌)))
      (Star.{u} 2 ◁ c ≫ pointStar x hi ▷ L ≫ smallProj t p) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine hasMarkedExtensions_of_forall_vertex IsSymmetricMonoidal.isCoCartesianFibration
    (fun z => ?_) P c
  obtain ⟨F, hF, hE⟩ := exists_starTransports x hi (q := q) t p z
    (fun j => (Star.rayEdge j).map
      (lift (𝟙 (Star.{u} 2)) (SSet.const z) ≫ pointStar x hi ▷ L ≫ smallProj t p))
    fun j => congrArg (fun a => (smallProj t p).app (op ⦋1⦌)
      ((pointStar x hi).app _ (Star.rayEdge j).edge, a))
        (const_app_one z (Star.rayEdge j).edge)
  exact Star.isStablyExtendable_leaves IsSymmetricMonoidal.isCoCartesianFibration F hF hE

/-- **Families on the star from the two leaves and a part of the parameters.** -/
theorem exists_pointStar_extension [IsSymmetricMonoidal q] [Quasicategory L] (t : L ⟶ E)
    (p : E ⟶ NFin.{u}) (P : Q.Subcomplex) (c : Q ⟶ L) (l : Fin 2 → (Q ⟶ V))
    (m : Star.{u} 2 ⊗ (P : SSet.{u}) ⟶ V)
    (hl : ∀ j, l j ≫ q = lift (SSet.const (Star.leaf j)) (𝟙 Q) ≫
      Star.{u} 2 ◁ c ≫ pointStar x hi ▷ L ≫ smallProj t p)
    (hm : m ≫ q = Star.{u} 2 ◁ (P.ι ≫ c) ≫ pointStar x hi ▷ L ≫ smallProj t p)
    (hc : ∀ j, lift (SSet.const (Star.leaf j)) (𝟙 (P : SSet.{u})) ≫ m = P.ι ≫ l j)
    (hray : ∀ j r, IsCoCartesianEdge q (m.app _ ((Star.rayEdge j).edge, (P : SSet.{u}).σ 0 r))) :
    ∃ G : Star.{u} 2 ⊗ Q ⟶ V,
      G ≫ q = Star.{u} 2 ◁ c ≫ pointStar x hi ▷ L ≫ smallProj t p ∧
      (∀ j, lift (SSet.const (Star.leaf j)) (𝟙 Q) ≫ G = l j) ∧ Star.{u} 2 ◁ P.ι ≫ G = m ∧
      ∀ j y, IsCoCartesianEdge q (G.app _ ((Star.rayEdge j).edge, Q.σ 0 y)) := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  let at' : ∀ j, Q ⟶ Star.{u} 2 ⊗ Q := fun j => lift (SSet.const (Star.leaf j)) (𝟙 Q)
  have : ∀ j, Mono (at' j) := fun j => SplitMono.mono ⟨snd _ _, lift_snd _ _⟩
  obtain ⟨g, hg₀, hg₁⟩ := exists_map_on_union (at' 0) (at' 1) (l 0) (l 1) fun d a b hab => by
    have := congrArg (fun z => (z : ComposableArrows _ _).obj 0) (congrArg Prod.fst hab :)
    exact absurd (ULift.up.inj (Option.some.inj this)) (by decide)
  have hg : ∀ j d a hmem, g.app d ⟨(at' j).app d a, hmem⟩ = (l j).app d a :=
    Fin.forall_fin_two.2 ⟨hg₀, hg₁⟩
  let P' : (Star.{u} 2 ⊗ Q).Subcomplex := Subcomplex.range (Star.{u} 2 ◁ P.ι)
  have := SSet.mono_whiskerLeft (Star.{u} 2) P.ι
  let m' : (P' : SSet.{u}) ⟶ V := inv (Subcomplex.toRange (Star.{u} 2 ◁ P.ι)) ≫ m
  have hm' : ∀ d z hmem, m'.app d ⟨(Star.{u} 2 ◁ P.ι).app d z, hmem⟩ = m.app d z := fun d z _ =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (Star.{u} 2 ◁ P.ι)) m) d) z
  let A : (Star.{u} 2 ⊗ Q).Subcomplex := (Star.points Star.leaf).unionProd P
  have hA : ∀ d, ∀ z ∈ A.obj d, (∃ j a, (at' j).app d a = z) ∨
      ∃ a, (Star.{u} 2 ◁ P.ι).app d a = z := fun d z hz => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
    · exact Or.inr ⟨(z.1, ⟨z.2, h⟩), rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, z.1 ∈ (Subcomplex.ofSimplex (Star.leaf.{u} j)).obj d := by
        simpa [Star.points, Subfunctor.iSup_obj] using h
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hj
      obtain rfl : θ = SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
      exact Or.inl ⟨j, z.2, Prod.ext hθ rfl⟩
  obtain ⟨f, hfl, hfm⟩ := InfinityCat.exists_glue
    (Subcomplex.range (at' 0) ⊔ Subcomplex.range (at' 1)) P' A
    (fun d z hz => by
      rcases hA d z hz with ⟨j, a, rfl⟩ | ha
      · revert j
        exact Fin.forall_fin_two.2
          ⟨fun _ => Or.inl (Or.inl ⟨a, rfl⟩), fun _ => Or.inl (Or.inr ⟨a, rfl⟩)⟩
      · exact Or.inr ha)
    g m' fun d z hz hz' => by
      obtain ⟨⟨s, r⟩, rfl⟩ := id hz'
      refine Eq.trans ?_ (hm' d (s, r) hz').symm
      obtain ⟨j, hj⟩ : ∃ j, ∃ a, (at' j).app d a = (Star.{u} 2 ◁ P.ι).app d (s, r) :=
        hz.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
      obtain ⟨a, ha⟩ := hj
      obtain rfl : a = r.1 := (congrArg Prod.snd ha :)
      obtain rfl : s = ((SSet.const (Star.leaf j) : Q ⟶ Star.{u} 2).app d r.1) :=
        (congrArg Prod.fst ha :).symm
      exact (hg j d r.1 _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hc j) d) r).symm
  have hfat : ∀ j d a (hmem : (at' j).app d a ∈ A.obj d),
      f.app d ⟨(at' j).app d a, hmem⟩ = (l j).app d a := fun j d a hmem => by
    refine (hfl d _ hmem ?_).trans (hg j d a _)
    revert j
    exact Fin.forall_fin_two.2 ⟨fun _ => Or.inl ⟨a, rfl⟩, fun _ => Or.inr ⟨a, rfl⟩⟩
  have hfP : ∀ d a (hmem : (Star.{u} 2 ◁ P.ι).app d a ∈ A.obj d),
      f.app d ⟨(Star.{u} 2 ◁ P.ι).app d a, hmem⟩ = m.app d a := fun d a hmem =>
    (hfm d _ hmem ⟨a, rfl⟩).trans (hm' d a _)
  obtain ⟨G, hGA, hGq, hGe⟩ := hasMarkedExtensions_pointStar x hi t p P c f (by
      ext d ⟨z, hz⟩
      rcases hA d z hz with ⟨j, a, rfl⟩ | ⟨a, rfl⟩
      · exact (congrArg (q.app d) (hfat j d a _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (hl j) d) a :)
      · exact (congrArg (q.app d) (hfP d a _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hm d) a :))
    (by
      rintro ⟨⟨s, y⟩, hz⟩ (⟨-, y', hy⟩ | h')
      · obtain rfl : y = Q.σ 0 y' := hy
        rcases hA _ (s, Q.σ 0 y') hz with ⟨j, a, ha⟩ | ⟨⟨s', r⟩, ha⟩
        · obtain rfl : a = Q.σ 0 y' := (congrArg Prod.snd ha :)
          have e : (at' j).app _ (Q.σ 0 y') = (s, Q.σ 0 y') := ha
          have := hfat j _ (Q.σ 0 y') (e ▸ hz)
          refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ hq ((l j).app _ y'))
          exact (congrArg (f.app _) (Subtype.ext e.symm)).trans
            (this.trans (σ_naturality_apply (l j) 0 y'))
        · obtain rfl : s' = s := (congrArg Prod.fst ha :)
          have hr : r = (P : SSet.{u}).σ 0 ((P : SSet.{u}).δ 0 r) := Subtype.ext (by
            have e : r.1 = Q.σ 0 y' := (congrArg Prod.snd ha :)
            change r.1 = Q.σ 0 (Q.δ 0 r.1)
            rw [e]
            exact congrArg (Q.σ 0) (δ_comp_σ_self_apply (S := Q) (0 : Fin 1) y').symm)
          refine (congrArg (IsCoCartesianEdge q) ((congrArg (f.app _)
            (Subtype.ext ha.symm)).trans (hfP _ (s', r) (ha.symm ▸ hz)))).mpr ?_
          rw [hr]
          rcases Star.edge_cases s' with ⟨o, rfl⟩ | ⟨j, rfl⟩
          · exact (σ_naturality_apply m 0 ((o, (P : SSet.{u}).δ 0 r) :
              (Star.{u} 2 ⊗ (P : SSet.{u})) _⦋0⦌)).symm ▸ isCoCartesianEdge_σ hq _
          · exact hray j _
      · exact absurd h'.1 (Set.notMem_empty _))
  refine ⟨G, hGq, fun j => ?_, ?_, fun j y => hGe _ (Or.inl ⟨Set.mem_univ _, y, rfl⟩)⟩
  · ext d a
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGA d) ⟨(at' j).app d a,
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)⟩ :).trans (hfat j d a _)
    exact le_iSup (fun j => Subcomplex.ofSimplex (Star.leaf.{u} j)) j d
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩)
  · ext d ⟨s, r⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGA d)
      ⟨(s, r.1), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl r.2)⟩ :).trans (hfP d (s, r) _)

/-- **An edge at the centre is coCartesian when it is at both leaves.** -/
theorem isCoCartesianEdge_pointStar_centre [IsSymmetricMonoidal q] (t : L ⟶ E) (p : E ⟶ NFin.{u})
    (c : Q ⟶ L) (G : Star.{u} 2 ⊗ Q ⟶ V)
    (hG : G ≫ q = Star.{u} 2 ◁ c ≫ pointStar x hi ▷ L ≫ smallProj t p)
    (hray : ∀ j y, IsCoCartesianEdge q (G.app _ ((Star.rayEdge j).edge, Q.σ 0 y))) (e : Q _⦋1⦌)
    (hleaf : ∀ j, IsCoCartesianEdge q (G.app _ ((Star.{u} 2).σ 0 (Star.leaf j), e))) :
    IsCoCartesianEdge q (G.app _ ((Star.{u} 2).σ 0 (Star.centre 2), e)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let b : Q _⦋0⦌ := Q.δ 0 e
  let ray : ∀ j, Edge (X := Star.{u} 2 ⊗ Q) ((Star.centre 2, b) : (Star.{u} 2 ⊗ Q) _⦋0⦌)
      ((Star.leaf j, b) : (Star.{u} 2 ⊗ Q) _⦋0⦌) :=
    fun j => pairEdge (Star.rayEdge j) (Edge.id b)
  let eC := (pairEdge (Edge.id (Star.centre.{u} 2)) (Edge.mk' e)).map G
  change IsCoCartesianEdge q eC.edge
  obtain ⟨F, hF, hE⟩ := exists_starTransports x hi (q := q) t p (c.app _ b)
    (fun j => ((ray j).map G).map q) fun j => by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG _) (ray j).edge).trans ?_
      exact congrArg (fun a => (smallProj t p).app (op ⦋1⦌)
        ((pointStar x hi).app _ (Star.rayEdge j).edge, a)) (σ_naturality_apply c 0 b)
  refine IsCoCartesianEdge.of_pi_lift hq eC hF hE fun j =>
    ⟨_, (ray j).map G, (pairEdge (Star.rayEdge j) (Edge.mk' e)).map G, hray j b, rfl,
      ⟨(pairCompStruct (Edge.CompStruct.idComp (Star.rayEdge j))
        (Edge.CompStruct.compId (Edge.mk' e))).map G⟩, ?_⟩
  let r := (pairEdge (Star.rayEdge j) (Edge.id (Q.δ 1 e))).map G
  let l := (pairEdge (Edge.id (Star.leaf.{u} j)) (Edge.mk' e)).map G
  exact IsCoCartesianEdge.comp_of_homMk_eq hq.1
    (HomotopyCategory.homMk_comp_homMk ((pairCompStruct (Edge.CompStruct.compId (Star.rayEdge j))
      (Edge.CompStruct.idComp (Edge.mk' e))).map G).toTruncated)
    (f := r) (g := l) (hray j _) (hleaf j)

end FieldTheoryResults.DefectTriple

end
