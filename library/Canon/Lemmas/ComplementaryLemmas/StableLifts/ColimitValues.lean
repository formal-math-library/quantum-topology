import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.StableLift
import Canon.Lemmas.ComplementaryLemmas.StableLifts.NerveFamilies
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.WeakPushout
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve

/-!
# Values of colimits of functors between derived categories

The value of a colimit of functors at an object has a map from the value of each functor of the
diagram. These maps are compatible with the maps to the functors under the diagram, and a map from a
compact object to a filtered colimit comes from one of them.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open SSet.Truncated (HomotopyCategory)

universe w u v u₁ v₁ u₂ v₂

noncomputable section

namespace ComplementaryLemmas.StableLift

section Legs

variable {T : SSet.{u}} {J : Type u} [SmallCategory J] {φ : nerve J ⟶ T} {h : nerve J ⊗ Δ[1] ⟶ T}
  {y : T _⦋0⦌}

/-- The map from a value of a diagram to its colimit. -/
def leg (h₀ : ι₀ ≫ h = φ) (h₁ : ι₁ ≫ h = SSet.const y) (j : J) :
    Edge (φ.app _ (nerveEquiv.symm j)) y :=
  (MapEdge.component h h₀ h₁ (nerveEquiv.symm j)).ofEq rfl (SSet.const_app_vertex y _)

/-- A map from a compact object to a filtered colimit comes from one of the values. -/
theorem exists_comp_leg [Quasicategory T] [IsFiltered J] (hJ : ∀ n, Small.{w} ((nerve J).obj n))
    (h₀ : ι₀ ≫ h = φ) (hh : IsColimitCocone h y) {k : T _⦋0⦌}
    (hk : SSet.IsCardinalCompact.{w} Cardinal.aleph0 k) (f : hoObj k ⟶ hoObj y) :
    ∃ (j : J) (g : hoObj k ⟶ hoObj (φ.app _ (nerveEquiv.symm j))),
      g ≫ HomotopyCategory.homMk (leg h₀ hh.1 j).toTruncated = f := by
  subst h₀
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨j, g, l, hl, hg⟩ := hh.exists_factor_of_isCardinalCompact hk hJ
    SatakeTheory.IndCompletion.isCardinalFiltered_nerve
    ⟨nerveEquiv.symm (IsFiltered.nonempty (C := J)).some⟩ e
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective j
  obtain rfl : leg rfl hh.1 j = l := Edge.ext hl.symm
  exact ⟨j, _, hg⟩

variable {I : Type u} [SmallCategory I] {D : nerve I ⟶ T} {H : J ⥤ I}

/-- The arrow from an index to the vertex of a cocone of indices. -/
def coconeEdge (c : Cocone H) (j : J) : Edge ((nerveMap H).app (Opposite.op ⦋0⦌)
    (nerveEquiv.symm j)) (nerveEquiv.symm c.pt : (nerve I) _⦋0⦌) :=
  nerve.homEquiv.symm (c.ι.app j)

/-- A cocone of indices gives a map out of the colimit. -/
theorem exists_leg_comp [Quasicategory T] (h₀ : ι₀ ≫ h = nerveMap H ≫ D) (hh : IsColimitCocone h y)
    (c : Cocone H) : ∃ d : Edge y (D.app _ (nerveEquiv.symm c.pt)), ∀ j,
      HomotopyCategory.homMk (leg h₀ hh.1 j).toTruncated ≫ HomotopyCategory.homMk d.toTruncated =
        HomotopyCategory.homMk ((coconeEdge c j).map D).toTruncated := by
  have c₀ : ι₀ ≫ nerveHomotopy c.ι ≫ D = nerveMap H ≫ D := ι₀_nerveHomotopy_assoc _ _
  have c₁ : ι₁ ≫ nerveHomotopy c.ι ≫ D = SSet.const (D.app _ (nerveEquiv.symm c.pt)) := by
    rw [← Category.assoc, ι₁_nerveHomotopy, nerveMap_const]
    exact const_comp _ _
  obtain ⟨d, hd⟩ := hh.exists_cls_comp_constCls_eq h₀ hh.1 (MapEdge.cls _ c₀ c₁)
  exact ⟨d, fun j => homMk_leg_comp h h₀ hh.1 _ c₀ c₁ hd (nerveEquiv.symm j) _
    (congrArg (D.app _) (component_nerveHomotopy c.ι j))⟩

end Legs

section Conjugation

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {P : C ⥤ D} {F : D ⥤ E}
  {Q : C ⥤ E} (θ : P ⋙ F ≅ Q)

/-- A factorisation of an arrow, moved along an isomorphism of functors. -/
theorem inv_comp_map_comp_hom {x y : C} {e : x ⟶ y} {z : D} {l : P.obj x ⟶ z} {d : z ⟶ P.obj y}
    (h : l ≫ d = P.map e) : (θ.inv.app x ≫ F.map l) ≫ F.map d ≫ θ.hom.app y = Q.map e := by
  have h' := θ.hom.naturality e
  rw [Functor.comp_map, ← h, F.map_comp, Category.assoc] at h'
  rw [Category.assoc, h', Iso.inv_hom_id_app_assoc]

/-- A composite through a value, moved along an isomorphism of functors. -/
theorem map_comp_hom_inv {x : C} {y z : D} (g : y ⟶ P.obj x) (l : P.obj x ⟶ z) :
    (F.map g ≫ θ.hom.app x) ≫ θ.inv.app x ≫ F.map l = F.map (g ≫ l) := by
  simp

end Conjugation

/-- A family of functors, restricted to one object. -/
def uncurryIso {X : Type*} [Category* X] {I A B : Type*} [Category* I] [Category* A] [Category* B]
    (G : I ⥤ A ⥤ B) {P P' : X ⥤ I} {Q : X ⥤ A} {a : A} (p : P ≅ P')
    (q : Q ≅ (Functor.const X).obj a) : Functor.prod' P Q ⋙ Functor.uncurry.obj G ≅
      P' ⋙ G ⋙ (evaluation A B).obj a :=
  NatIso.ofComponents
    (fun x => (G.mapIso (p.app x)).app (Q.obj x) ≪≫ (G.obj (P'.obj x)).mapIso (q.app x))
    fun {x y} f => by
      have h₁ : (G.map (P.map f)).app (Q.obj x) ≫ (G.map (p.hom.app y)).app (Q.obj x) =
          (G.map (p.hom.app x)).app (Q.obj x) ≫ (G.map (P'.map f)).app (Q.obj x) := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← G.map_comp, ← G.map_comp, p.hom.naturality]
      have h₂ : Q.map f ≫ q.hom.app y = q.hom.app x := by simp
      simp [reassoc_of% h₁, ← Functor.map_comp, h₂]

variable {I : Type u} [Category.{v} I] {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
  [Category.{v₂} B] {G : I ⥤ A ⥤ B} (L : StableLift.{w} G)

/-- The lift at one object of the source. -/
def atObject (x : L.source _⦋0⦌) : nerve (AsSmall.{max w u v} I) ⟶ L.target :=
  lift (SSet.const x) (𝟙 _) ≫ L.family

/-- The lift at one object gives the values of the functors. -/
theorem nonempty_atObject_iso (X : A) :
    Nonempty ((hoFunctor.map (L.atObject (L.sourceEquiv.inverse.obj X).as.as)).toFunctor ⋙
      L.targetEquiv.functor ≅ (hoNerve (AsSmall.{max w u v} I) ⋙ AsSmall.down) ⋙ G ⋙
        (evaluation A B).obj X) := by
  let x : L.source _⦋0⦌ := (L.sourceEquiv.inverse.obj X).as.as
  let N := nerve (AsSmall.{max w u v} I)
  have comp {X Y Z : SSet.{max w u v}} (f : X ⟶ Y) (g : Y ⟶ Z) : (hoFunctor.map f).toFunctor ⋙
      (hoFunctor.map g).toFunctor ≅ (hoFunctor.map (f ≫ g)).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm
  let s := lift (SSet.const x) (𝟙 N)
  have p : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (snd L.source N)).toFunctor ≅ 𝟭 _ :=
    comp _ _ ≪≫ eqToIso (by rw [lift_snd, hoFunctor.map_id]; rfl)
  have q : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (fst L.source N)).toFunctor ≅
      (Functor.const _).obj (hoObj x) :=
    comp _ _ ≪≫ eqToIso (by rw [lift_fst]; exact SatakeTheory.mapHomotopyCategory_const x)
  exact ⟨Functor.isoWhiskerRight (comp s L.family).symm L.targetEquiv.functor ≪≫
    Functor.isoWhiskerLeft (hoFunctor.map s).toFunctor L.iso ≪≫
    uncurryIso G (Functor.isoWhiskerRight p ((nerveAdjunction.counit.app
      (Cat.of (AsSmall.{max w u v} I))).toFunctor ⋙ AsSmall.down) ≪≫ Functor.isoWhiskerRight
        (eqToIso (counit_toFunctor (AsSmall.{max w u v} I))) AsSmall.down)
      (Functor.isoWhiskerRight q L.sourceEquiv.functor ≪≫ Functor.constComp _ _ _ ≪≫
        (Functor.const _).mapIso (L.sourceEquiv.counitIso.app X))⟩

variable {J : Type} [SmallCategory J] (H : J ⥤ I)

/-- **The value of a colimit of functors**, with the maps from the values of the functors. -/
theorem exists_legs (X : A) : ∃ l : ∀ j, (G.obj (H.obj j)).obj X ⟶ (L.colimit H).obj X,
    (∀ c : Cocone H, ∃ d : (L.colimit H).obj X ⟶ (G.obj c.pt).obj X,
      ∀ j, l j ≫ d = (G.map (c.ι.app j)).app X) ∧
    (IsFiltered J → ∀ k : L.target _⦋0⦌, SSet.IsCardinalCompact.{0} Cardinal.aleph0 k →
      ∀ f : L.targetEquiv.functor.obj (hoObj k) ⟶ (L.colimit H).obj X,
        ∃ (j : J) (g : L.targetEquiv.functor.obj (hoObj k) ⟶ (G.obj (H.obj j)).obj X),
          g ≫ l j = f) := by
  have := L.isStable_target.quasicategory
  let x : L.source _⦋0⦌ := (L.sourceEquiv.inverse.obj X).as.as
  obtain ⟨h₀, hF⟩ := (L.exists_isColimitCocone H).choose_spec.choose_spec
  let F := (L.exists_isColimitCocone H).choose_spec.choose
  have hv : (evalAt L.target x).app _ F = (homOfVertex F).app _ x := by
    have h : homOfVertex F = lift (𝟙 _) (SSet.const F) ≫ (ihom.ev L.source).app L.target := by
      rw [homOfVertex, SSet.yonedaEquiv_symm_zero, MonoidalClosed.uncurry_eq,
        lift_whiskerLeft_assoc, comp_const]
    rw [h]
    change ((ihom.ev L.source).app L.target).app (Opposite.op ⦋0⦌) ((SSet.const x).app _ F, F) =
      ((ihom.ev L.source).app L.target).app (Opposite.op ⦋0⦌) (x, (SSet.const F).app _ x)
    rw [SSet.const_app_vertex, SSet.const_app_vertex]
  have hx := hF.evalAt (fun y => by
    rw [← Category.assoc, h₀]
    exact InfinityCat.hasColimitsOfShape_of_isCocomplete.{0} L.hasSmallColimits
      (small_nerve_asSmall J) _) x
  rw [hv] at hx
  let H' : AsSmall.{max w u v} J ⥤ AsSmall.{max w u v} I := AsSmall.down ⋙ H ⋙ AsSmall.up
  have h₀' : ι₀ ≫ (L.exists_isColimitCocone H).choose ≫ evalAt L.target x =
      nerveMap H' ≫ L.atObject x := by
    rw [← Category.assoc, h₀, diagram, Category.assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
    rfl
  obtain ⟨θ⟩ := L.nonempty_atObject_iso X
  let y : L.target _⦋0⦌ := (homOfVertex F).app _ x
  let P := (hoFunctor.map (L.atObject x)).toFunctor
  let n (j : J) : (hoFunctor.obj (nerve (AsSmall.{max w u v} I)) : Type _) :=
    hoObj ((nerveMap H').app _ (nerveEquiv.symm (AsSmall.up.obj j)))
  let l (j : J) : P.obj (n j) ⟶ hoObj y :=
    HomotopyCategory.homMk (leg h₀' hx.1 (AsSmall.up.obj j)).toTruncated
  refine ⟨fun j => θ.inv.app (n j) ≫ L.targetEquiv.functor.map (l j), fun c => ?_,
    fun _ k hk f => ?_⟩
  · let c' : Cocone H' :=
      { pt := AsSmall.up.obj c.pt
        ι := Functor.whiskerRight (Functor.whiskerLeft AsSmall.down c.ι) AsSmall.up }
    obtain ⟨d, hd⟩ := exists_leg_comp h₀' hx c'
    refine ⟨L.targetEquiv.functor.map (HomotopyCategory.homMk d.toTruncated) ≫
      θ.hom.app (hoObj (nerveEquiv.symm c'.pt)), fun j => ?_⟩
    let e := HomotopyCategory.homMk (coconeEdge c' (AsSmall.up.obj j)).toTruncated
    have he : (hoNerve (AsSmall.{max w u v} I)).map e = c'.ι.app (AsSmall.up.obj j) :=
      (hoNerve_map _).trans (Equiv.apply_symm_apply _ _)
    have he' : AsSmall.down.map ((hoNerve (AsSmall.{max w u v} I)).map e) = c.ι.app j :=
      congrArg (AsSmall.down.{v, u, max w u v}).map he
    have h : l j ≫ HomotopyCategory.homMk d.toTruncated = P.map e := hd _
    exact (inv_comp_map_comp_hom θ (e := e) h).trans (congrArg (fun f => (G.map f).app X) he')
  · obtain ⟨f, rfl⟩ : ∃ f' : hoObj k ⟶ hoObj y, L.targetEquiv.functor.map f' = f :=
      L.targetEquiv.functor.map_surjective f
    have : IsFiltered (AsSmall.{max w u v} J) := IsFiltered.of_equivalence AsSmall.equiv
    obtain ⟨⟨j⟩, g, rfl⟩ := exists_comp_leg (small_nerve_asSmall J) h₀' hx hk f
    exact ⟨j, L.targetEquiv.functor.map g ≫ θ.hom.app (n j),
      map_comp_hom_inv (x := n j) θ g (l j)⟩

end ComplementaryLemmas.StableLift
