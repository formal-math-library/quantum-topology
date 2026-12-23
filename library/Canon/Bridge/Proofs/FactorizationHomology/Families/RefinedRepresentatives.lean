/-
Cocones on representatives refined along a morphism.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares

/-!
# Refined representatives

Let representatives over `M` and over `N` have the same indices, with morphisms `u j` between them
over `f₀ : M ⟶ N`, and let every map over `N` lift to one over `M`.  When composition with the
functor of every `u j` is bijective between a class of functors, the cocones at `N` with legs in
this class are the cocones at `M` whose legs factor through these functors.

* `DiskFunctor.Refinement`: such morphisms.
* `DiskFunctor.Refinement.map_ext`, `exists_map`: maps of cocones at `N`.
* `DiskFunctor.Refinement.exists_cocone`: cocones at `N`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE v u vC uC uJ

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {M N : C} {J : Type uJ}

/-- Morphisms between representatives with the same indices over a morphism, along which the maps
over the target lift. -/
structure Refinement (R : Representatives P M J) (R' : Representatives P N J) (f₀ : M ⟶ N) where
  /-- The morphism at an index. -/
  hom : ∀ j, (R.obj j).1 ⟶ (R'.obj j).1
  hom_incl : ∀ j, hom j ≫ R'.incl j = R.incl j ≫ f₀
  exists_lift : ∀ {i j} (a : (R'.obj i).1 ⟶ (R'.obj j).1), a ≫ R'.incl j = R'.incl i →
    ∃ b : (R.obj i).1 ⟶ (R.obj j).1, b ≫ R.incl j = R.incl i
  exists_push : ∀ {i j} (b : (R.obj i).1 ⟶ (R.obj j).1), b ≫ R.incl j = R.incl i →
    ∃ a : (R'.obj i).1 ⟶ (R'.obj j).1, a ≫ R'.incl j = R'.incl i

namespace Refinement

variable {R : Representatives P M J} {R' : Representatives P N J} {f₀ : M ⟶ N}
  (T : Refinement R R' f₀)

section Lift

variable {i j l : J} {a : (R'.obj i).1 ⟶ (R'.obj j).1} (w : a ≫ R'.incl j = R'.incl i)

/-- The lift of a map over the target. -/
def lift : (R.obj i).1 ⟶ (R.obj j).1 :=
  (T.exists_lift a w).choose

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem lift_incl : T.lift w ≫ R.incl j = R.incl i :=
  (T.exists_lift a w).choose_spec

include w in
omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem comp_hom {b : (R.obj i).1 ⟶ (R.obj j).1} (hb : b ≫ R.incl j = R.incl i) :
    b ≫ T.hom j = T.hom i ≫ a := by
  have := R'.mono j
  rw [← cancel_mono (R'.incl j), Category.assoc, T.hom_incl, ← Category.assoc, hb,
    ← T.hom_incl, Category.assoc, w]

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem lift_lift {b : (R'.obj j).1 ⟶ (R'.obj l).1} (w' : b ≫ R'.incl l = R'.incl j)
    {c : (R'.obj i).1 ⟶ (R'.obj l).1} (w'' : c ≫ R'.incl l = R'.incl i) :
    T.lift w ≫ T.lift w' = T.lift w'' := by
  have := R.mono l
  rw [← cancel_mono (R.incl l), Category.assoc, lift_incl, lift_incl, lift_incl]

end Lift

variable (F : DiskFunctor.{v, u} hC P) {E : Type uE} [Category.{vE} E]

/-- The functor of the morphism at an index. -/
abbrev homMap (j : J) : F.obj (R.obj j) ⥤ F.obj (R'.obj j) :=
  (F.map (R.obj j) (R'.obj j)).obj ⟨T.hom j⟩

/-- The comparison of a map over the source with a map over the target. -/
abbrev liftSquare {i j : J} {a : (R'.obj i).1 ⟶ (R'.obj j).1} (w : a ≫ R'.incl j = R'.incl i)
    {b : (R.obj i).1 ⟶ (R.obj j).1} (hb : b ≫ R.incl j = R.incl i) :
    (F.map (R.obj i) (R.obj j)).obj ⟨b⟩ ⋙ T.homMap F j ≅
      T.homMap F i ⋙ (F.map (R'.obj i) (R'.obj j)).obj ⟨a⟩ :=
  F.square b (T.hom j) (T.hom i) a (T.comp_hom w hb)

variable {F}

/-- The comparisons of a cocone at the target are compatible with those squares. -/
theorem cell_square (G : F.SliceCocone N E) {i j : J} {a : (R'.obj i).1 ⟶ (R'.obj j).1}
    (w : a ≫ R'.incl j = R'.incl i) {b : (R.obj i).1 ⟶ (R.obj j).1}
    (hb : b ≫ R.incl j = R.incl i) (wb : b ≫ R.incl j ≫ f₀ = R.incl i ≫ f₀)
    (x : F.obj (R.obj i)) :
    (G.cell (T.hom i) (R'.incl i) (R.incl i ≫ f₀) (T.hom_incl i)).hom.app x ≫
        (G.cell a (R'.incl j) (R'.incl i) w).hom.app ((T.homMap F i).obj x) =
      (G.cell b (R.incl j ≫ f₀) (R.incl i ≫ f₀) wb).hom.app x ≫
        (G.cell (T.hom j) (R'.incl j) (R.incl j ≫ f₀) (T.hom_incl j)).hom.app _ ≫
          (G.leg _ (R'.incl j)).map ((T.liftSquare F w hb).hom.app x) := by
  have hq : (b ≫ T.hom j) ≫ R'.incl j = R.incl i ≫ f₀ := by
    rw [Category.assoc, T.hom_incl, wb]
  have h₁ := G.cell_comp b (T.hom j) (b ≫ T.hom j) _ _ _ rfl (T.hom_incl j) wb hq x
  have h₂ := G.cell_comp (T.hom i) a (b ≫ T.hom j) _ _ _ (T.comp_hom w hb).symm w
    (T.hom_incl i) hq x
  rw [reassoc_of% h₁, h₂, ← Functor.map_comp]
  refine congrArg (_ ≫ ·) ((G.leg _ (R'.incl j)).congr_map ?_)
  simp only [liftSquare, square_app, Iso.hom_inv_id_app_assoc]

variable (Good : ∀ j, (F.obj (R'.obj j) ⥤ E) → Prop)
  (hbij : ∀ j {B B'}, Good j B → Good j B' →
    Function.Bijective fun η : B ⟶ B' => Functor.whiskerLeft (T.homMap F j) η)

include hbij in
/-- Maps of cocones at the target are determined at the source. -/
theorem map_ext {G G' : F.SliceCocone N E} (hG : ∀ j, Good j (G.leg (R'.obj j) (R'.incl j)))
    (hG' : ∀ j, Good j (G'.leg (R'.obj j) (R'.incl j))) {m m' : G ⟶ G'}
    (h : ∀ j, m.app (R.obj j) (R.incl j ≫ f₀) = m'.app (R.obj j) (R.incl j ≫ f₀)) : m = m' := by
  refine (R'.restriction F E).map_injective (Representatives.Cocone.hom_ext fun j =>
    (hbij j (hG j) (hG' j)).1 ?_)
  refine (cancel_epi (G.cell (T.hom j) (R'.incl j) (R.incl j ≫ f₀) (T.hom_incl j)).hom).1 ?_
  exact (m.comm _ _ _ (T.hom_incl j)).symm.trans ((congrArg (· ≫ _) (h j)).trans
    (m'.comm _ _ _ (T.hom_incl j)))

variable (hcomp : ∀ {i j} (a : (R'.obj i).1 ⟶ (R'.obj j).1), a ≫ R'.incl j = R'.incl i →
  ∀ {B}, Good j B → Good i ((F.map (R'.obj i) (R'.obj j)).obj ⟨a⟩ ⋙ B))

include hbij hcomp in
/-- Maps at the source come from maps of cocones at the target. -/
theorem exists_map {G G' : F.SliceCocone N E} (hG : ∀ j, Good j (G.leg (R'.obj j) (R'.incl j)))
    (hG' : ∀ j, Good j (G'.leg (R'.obj j) (R'.incl j)))
    (n : (R.restriction F E).obj (PathCocone.precompCocone G f₀) ⟶
      (R.restriction F E).obj (PathCocone.precompCocone G' f₀)) :
    ∃ m : G ⟶ G', ∀ j, m.app (R.obj j) (R.incl j ≫ f₀) = n.app j := by
  let c (G : F.SliceCocone N E) (j : J) :=
    G.cell (T.hom j) (R'.incl j) (R.incl j ≫ f₀) (T.hom_incl j)
  choose p hp using fun j =>
    (hbij j (hG j) (hG' j)).2 ((c G j).inv ≫ n.app j ≫ (c G' j).hom)
  simp only at hp
  have hpx : ∀ j x, (p j).app ((T.homMap F j).obj x) =
      (c G j).inv.app x ≫ (n.app j).app x ≫ (c G' j).hom.app x := fun j x =>
    NatTrans.congr_app (hp j) x
  have hsq : ∀ {i j : J} (a : (R'.obj i).1 ⟶ (R'.obj j).1) (w : a ≫ R'.incl j = R'.incl i),
      p i ≫ (G'.cell a _ _ w).hom = (G.cell a _ _ w).hom ≫
        Functor.whiskerLeft ((F.map (R'.obj i) (R'.obj j)).obj ⟨a⟩) (p j) := by
    intro i j a w
    refine (hbij i (hG i) (hcomp a w (hG' j))).1 (NatTrans.ext (funext fun x => ?_))
    change (p i).app _ ≫ (G'.cell a _ _ w).hom.app _ = (G.cell a _ _ w).hom.app _ ≫ (p j).app _
    have hb := T.lift_incl w
    have wb : T.lift w ≫ R.incl j ≫ f₀ = R.incl i ≫ f₀ := by rw [← Category.assoc, hb]
    have hn : (n.app i).app x ≫ (G'.cell (T.lift w) _ _ wb).hom.app x =
        (G.cell (T.lift w) _ _ wb).hom.app x ≫ (n.app j).app _ :=
      NatTrans.congr_app (n.comm (T.lift w) hb) x
    exact map_paste ((c G i).app x) ((c G' i).app x) ((c G j).app _) (hpx i x)
      (T.cell_square G w hb wb x) (T.cell_square G' w hb wb x) hn (hpx j _)
      ((p j).naturality _)
  obtain ⟨m, hm⟩ := (R'.restriction F E).map_surjective
    (X := G) (Y := G') ⟨p, fun a w => hsq a w⟩
  refine ⟨m, fun j => ?_⟩
  have hmj : m.app (R'.obj j) (R'.incl j) = p j :=
    congrArg (fun t : (R'.restriction F E).obj G ⟶ (R'.restriction F E).obj G' => t.app j) hm
  refine (cancel_mono (c G' j).hom).1 ?_
  refine (m.comm (T.hom j) _ _ (T.hom_incl j)).trans ?_
  rw [hmj, hp j]
  exact (c G j).hom_inv_id_assoc _
where
  map_paste {A : Type uE} [Category.{vE} A] {a₀ b₀ a₁ b₁ x₀ x₁ g g' h h' : A}
      (ci : a₀ ≅ b₀) (ci' : a₁ ≅ b₁) {pi : b₀ ⟶ b₁} {ni : a₀ ⟶ a₁} {A' : b₁ ⟶ h'}
      {A₀ : b₀ ⟶ h} {B₀ : a₀ ⟶ x₀} (cj : x₀ ≅ g) {s : g ⟶ h} {B₁ : a₁ ⟶ x₁} {cj' : x₁ ⟶ g'}
      {s' : g' ⟶ h'} {nj : x₀ ⟶ x₁} {pj₀ : g ⟶ g'} {pj : h ⟶ h'}
      (hi : pi = ci.inv ≫ ni ≫ ci'.hom) (hG : ci.hom ≫ A₀ = B₀ ≫ cj.hom ≫ s)
      (hG' : ci'.hom ≫ A' = B₁ ≫ cj' ≫ s') (hn : ni ≫ B₁ = B₀ ≫ nj)
      (hj : pj₀ = cj.inv ≫ nj ≫ cj') (hs : s ≫ pj = pj₀ ≫ s') :
      pi ≫ A' = A₀ ≫ pj := by
    subst hi hj
    rw [← cancel_epi ci.hom, reassoc_of% hG, hs]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hG', reassoc_of% hn]

variable (hiso : ∀ j {B B'}, Good j B → (B ≅ B') → Good j B')

include hbij hcomp hiso in
/-- A cocone at the source whose legs factor comes from a cocone at the target. -/
theorem exists_cocone (ψ : R.Cocone F E)
    (h : ∀ j, ∃ B, Good j B ∧ Nonempty (T.homMap F j ⋙ B ≅ ψ.app j)) :
    ∃ G : F.SliceCocone N E, (∀ j, Good j (G.leg (R'.obj j) (R'.incl j))) ∧
      Nonempty ((R.restriction F E).obj (PathCocone.precompCocone G f₀) ≅ ψ) := by
  choose B hB hβ using h
  let β (j : J) : T.homMap F j ⋙ B j ≅ ψ.app j := (hβ j).some
  have hθ : ∀ {i j : J} (a : (R'.obj i).1 ⟶ (R'.obj j).1) (w : a ≫ R'.incl j = R'.incl i),
      ∃ θ : B i ≅ (F.map (R'.obj i) (R'.obj j)).obj ⟨a⟩ ⋙ B j,
        ∀ x, θ.hom.app ((T.homMap F i).obj x) = (β i).hom.app x ≫
          (ψ.iso (T.lift w) (T.lift_incl w)).hom.app x ≫ (β j).inv.app _ ≫
            (B j).map ((T.liftSquare F w (T.lift_incl w)).hom.app x) := by
    intro i j a w
    let e := β i ≪≫ ψ.iso (T.lift w) (T.lift_incl w) ≪≫ Functor.isoWhiskerLeft _ (β j).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (T.liftSquare F w (T.lift_incl w)) (B j) ≪≫
          Functor.associator _ _ _
    obtain ⟨η, hη⟩ := (hbij i (hB i) (hcomp a w (hB j))).2 e.hom
    obtain ⟨η', hη'⟩ := (hbij i (hcomp a w (hB j)) (hB i)).2 e.inv
    simp only at hη hη'
    refine ⟨⟨η, η', (hbij i (hB i) (hB i)).1 ?_,
      (hbij i (hcomp a w (hB j)) (hcomp a w (hB j))).1 ?_⟩,
      fun x => (NatTrans.congr_app hη x).trans ?_⟩
    · simp [Functor.whiskerLeft_comp, hη, hη']
    · simp [Functor.whiskerLeft_comp, hη, hη']
    · simp [e]
  choose θ hθ using @hθ
  let ψ' : R'.Cocone F E :=
    { app := B
      iso := fun a w => @θ _ _ a w
      iso_comp := fun {i j l} a b c hc ha hb hc' y => by
        have key : (@θ i j a ha).hom ≫ Functor.whiskerLeft _ (@θ j l b hb).hom =
            (@θ i l c hc').hom ≫ Functor.whiskerRight (F.mapComp a b c hc).hom (B l) ≫
              (Functor.associator _ _ _).hom := by
          refine (hbij i (hB i) (hcomp a ha (hcomp b hb (hB l)))).1
            (NatTrans.ext (funext fun x => ?_))
          change (@θ i j a ha).hom.app _ ≫ (@θ j l b hb).hom.app _ =
            (@θ i l c hc').hom.app _ ≫ (B l).map _ ≫ 𝟙 _
          rw [Category.comp_id, @hθ i j a ha x, @hθ i l c hc' x, Category.assoc, Category.assoc,
            Category.assoc]
          erw [(@θ j l b hb).hom.naturality, @hθ j l b hb _]
          simp only [Category.assoc]
          erw [Iso.inv_hom_id_app_assoc]
          rw [ψ.iso_comp_assoc (T.lift ha) (T.lift hb) (T.lift hc') (T.lift_lift ha hb hc')
            (T.lift_incl ha) (T.lift_incl hb) (T.lift_incl hc') x]
          refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
          erw [(β l).inv.naturality_assoc]
          refine congrArg (_ ≫ ·) ?_
          refine (congrArg (_ ≫ ·) ((B l).map_comp _ _).symm).trans
            (((B l).map_comp _ _).symm.trans (Eq.trans ?_ ((B l).map_comp _ _)))
          exact (B l).congr_map (F.square_paste (T.lift ha) (T.lift hb) (T.lift hc')
            (T.lift_lift ha hb hc') a b c hc (T.hom i) (T.hom j) (T.hom l) _ _ _ x)
        exact (NatTrans.congr_app key y).trans (congrArg (_ ≫ ·) (Category.comp_id _)) }
  let G := (R'.restriction F E).objPreimage ψ'
  let i₀ := (R'.restriction F E).objObjPreimageIso ψ'
  let ι (j : J) : G.leg (R'.obj j) (R'.incl j) ≅ B j :=
    ⟨i₀.hom.app j, i₀.inv.app j,
      congrArg (fun t : (R'.restriction F E).obj G ⟶ (R'.restriction F E).obj G => t.app j)
        i₀.hom_inv_id,
      congrArg (fun t : ψ' ⟶ ψ' => t.app j) i₀.inv_hom_id⟩
  refine ⟨G, fun j => hiso j (hB j) (ι j).symm,
    ⟨Representatives.Cocone.isoMk (fun j => G.cell (T.hom j) (R'.incl j) _ (T.hom_incl j) ≪≫
      Functor.isoWhiskerLeft (T.homMap F j) (ι j) ≪≫ β j) fun {i j} b w => ?_⟩⟩
  have wb : b ≫ R.incl j ≫ f₀ = R.incl i ≫ f₀ := by rw [← Category.assoc, w]
  obtain ⟨a, ha⟩ := T.exists_push b w
  obtain rfl : b = T.lift ha := (R.mono j).right_cancellation _ _ (w.trans (T.lift_incl ha).symm)
  refine NatTrans.ext (funext fun x => ?_)
  have hi := NatTrans.congr_app (i₀.hom.comm a ha) ((T.homMap F i).obj x)
  have hj := (ι j).hom.naturality ((T.liftSquare F ha (T.lift_incl ha)).hom.app x)
  exact cocone_paste ((G.cell (T.hom i) _ _ (T.hom_incl i)).app x)
    ((β j).app _) hi (hθ a ha x) (T.cell_square G ha w wb x) hj

where
  cocone_paste {A : Type uE} [Category.{vE} A] {r₀ g₀ g₁ b₀ q₀ q₁ x₀ y₀ y₁ z₀ : A}
      (ci : r₀ ≅ g₀) {ii : g₀ ⟶ b₀} {βi : b₀ ⟶ q₀} {ψa : q₀ ⟶ q₁} (βj : y₀ ≅ q₁) {Bs : y₀ ⟶ y₁}
      {θ : b₀ ⟶ y₁} {A₀ : g₀ ⟶ g₁} {ij : g₁ ⟶ y₁} {B₀ : r₀ ⟶ x₀} {cj : x₀ ⟶ z₀} {s : z₀ ⟶ g₁}
      {ij₀ : z₀ ⟶ y₀} [IsIso Bs] (hi : ii ≫ θ = A₀ ≫ ij)
      (hθ : θ = βi ≫ ψa ≫ βj.inv ≫ Bs) (hG : ci.hom ≫ A₀ = B₀ ≫ cj ≫ s)
      (hj : s ≫ ij = ij₀ ≫ Bs) :
      (ci.hom ≫ ii ≫ βi) ≫ ψa = B₀ ≫ cj ≫ ij₀ ≫ βj.hom := by
    rw [← cancel_mono (βj.inv ≫ Bs)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← hθ, hi, reassoc_of% hG, hj]

end Refinement

end FactorizationHomology.Bridge.DiskFunctor

end
